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
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d2d1d0cec798918e8b8885827f7e7d7c797876747371706f6e6a69645e5a4a1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100282120cbd326cdcf2375cc24c9c622ca25c33dc82cc5c4272ba8b22ac22f2dbdc12932bf312ec036babcbbb430be38b651b53c4c373334aeb3af773f3ab73e3b436da335b9b8a6ad56b17bb0394281ac4d9f416c944487ab6146aa8340a4899268675c638a459395539a5da55b808f9c9ba96b60a7a149484b8c965f4f8d65725584866266599d995254584e9750a2907a9ea04757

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
private theorem branch0 : ClosedState 0 238 (0x80040284010000000000000000000000000, 0x120124b3118400000000000000000000000000) :=
(br 123
(br 143
(k 8 13 0x997eca7a06e0b1302c6eca230b2e0744c990a868354394cb6262596c34f437058961a365a26ca643a90c8534b3b0c4073085a6e27711c45f1521818681b92eac06460901f562996cc5541106cb61a01dc42d8aa580706b8854dc164601c9c24e5947c0b81e99bf26c654c8e818b61d09c6e0b97118517e078896e14429c444a6067a22d841a650c9324e3701ac2370349dc4068640d614b0f0dc0d0393a18be3d21c2257970b1f63)
(k 9 18 0x5f2e18506a12370961137973d017911ea38130d0f464012b3710a3d111a84b1800c8cc3160d32b881a8630878460d30833263287a5801808d8449c10d058c8f651946c659871c30cf90c0d1c2c4d86e4cc63d80d1c143d95c170730b888e652b984ec8600d747b0d4431b03b90466c239a92eae3188a08280b808384402a09a93848030705e1c0080c64390080c8d2cc7438c406ba01802ca360540e3280bd80725a38396508c046c0ee42586876010353b2339650140191a58ca232e25c9601c708c2a710306412231147412ac6a010e43620ae81812238180e190a86f4e9d9182a12ca04b188cd9b8f8723d0f44c076147a2e0607a2e19032f1326a10c3c30878724613818b8642d1c2fc38d88e0d035044306c3819af0348e82063e1da640f8e2060e61170035f1521c470d818f8280e0fa64d49c240d2668c08eba1b391706c4c8c0d2388e8208fdee30e3e0f82a03974962e208fa386c0cdcb4010f85a262326c36ae07802461f0707c1f168bcec2d0f61063c60683ec62208804bc3911c3f365a0a088b4111f022aa0101e1531008390f111f07cb43403c44112b18aa80d310081e15111f651d485088780781dec04223ec6963187c63010c78c2146c043ef60728e1f232d1944711aa98cbb2598c23651f11375b))
(br 138
(k 9 15 0x8b2b87c0855c5c358193421411881a2290abcccf89a558d9741b2da38bc538f8052403248bd5cec5b5482d1317838843c238345c4706924544cb18ec210f16c5b2686924557c0f94e79730ec15794d039714e0f0aa48476b3981e15490316c1ec602961094e4481836114516898132d47022088840d045d088fb18030105cb41702e36028a5e04482a789168a68d4508e134116aa91246a2808990aac65f718b11cec710d1f6b2343d1700c8d11a714e213d44a658c170260601af8a9689746888b40f65ecc2312aa304062a0725e9c1dcb888f80b818a83e22235fe9c2f11c2f1bbd0701490042a97c02548540c7c5a8e0d844822f805ac344106b0708878fb18c6168a81eaa2288e0aa9c6c0c052424010051c2d06c1d88cbaa805247900822aa155fc622da91e45a2a0a954ff4e260b8040115132f34e5ee60a0763e378745f142086c1ce6021e40c8a1fd55342aa981b75050027903af7300c151e8e636620da6968985a1d9163b411f00206018f8be2f40cbd31132d070262e01bc80602e68e008021e1e8188b6b1f0be3e9ac600c228a630be7a01899680606d7cb4541c43e340f44cb89a11135500a1e0be0a1fba314be2e0fcb01126df80e5cbe763e0f4411fc711d1a1d8f888138d731665d9ecb97ab308a380a23a9dfc054b1b0301490b)
(br 143
(k 9 15 0x381707230d5acae0983e923595d94ec18e1c642f84de48c110e8131d0d04d4d0ed61e116c6d60dab8ae130386a18f21f0072b08c7ce411556506a2b5316c446b064ac1d8c790f38a3e0fa482379188aa231f653b0bef216c3d23550f8850e0895b283f888865c2127c1e1c552b630f0ac1f0b97c561a17c063e9206c7a0cc29587203790d4192daa8ae763eca2a960ac2b0765096220763035163790444118362c2315cf83b883e24c58f21f1119484ec1fe2c1f0845e74240715484350c4907d940d87d241f652303eca121160671790be430b818f8261706d7c8b1d2d0d153707496490b4340910c4e2c15b28d41e95744261aa64e8d40f98c64318795a58860f065320f0f4aa1f43d7098688916057973a1e319161a0b84a183938433d0747a3609d0c2721d6864c50a9d8f83e5589c56320e476562af210d2e3f8c46d541d1050e03a99e8031c8c6bc6cb40d94cb5e44c5f80c7a360b4f463d58b46d5421aa88c08f97c542071ba587a2306c1c11e39b968fa4855832bb055c6165c63df90a1ed58883dab064570ae636aa0acdc23ab09672e6055c44e8d94cac0de48f15c541ece9182a1a919c83107866fd547d9415c9635065bca6067a04d54136515c5e141103c07378c81bc8974b0d50497551f630b)
(br 153
(k 9 19 0x578199408aa88c0a8182822032a93cd87b550082e190081905258a818aa12c0c5446e43d2a87c076147a2e1f056441f1585c642309855e41305c05af8c918f22b6e062a84c862709d1c1a2e5c40613bd0161513193104e0985d5c39682d5f078064218806312d1310ebe2bc0c5c031785e03170123450542d2282a060e03e0e5a38842068a16aab780085d145a0e16aa93848160680e9c08d1a9d5443845c4016500a161d8d69c0c8cc10f772622fcbe46090ec43088e97e6cbb258d471170250cbe39b9031507c05232bc0c1f04c064616608c41d01b6ebe062a5a0891e190b0069c2181908190b1317c01858b8030b0123453706e1f04c0d048dc262a5a62172caf6029780ad81e8438f576602eac2a29f1cc787c108c432f8875e2a063e07c2e7a0545c5f304547c070dc54170b3d8703e460b9e8540cb42f80c8caa014bc05a3d7d4e062fa9d15fc05a9caa231f29c468a01c16460380e2ea739c073faf958a81a580a488e6509803cbc5cf4990a85c178be0c380e1502e2a26625a03cf4046ca433dab0261511b29c88819230571190c720a2ae206f22c40c1105b280332a585e6511e4b2b030b230166226018721746858466e0f48ba32b14256ca962a020782b1907a480f2b6501e0e150986e10d5b298816518982a0b65011475651bf80f192b816461e8164b0f2b65115573)
(br 158
(br 93
(k 7 13 0xf479c6240f2d2cc4b1381444650101a2db1888b767a238a6c412d0456f0614410881591d99ec22b60d60f1195d99cb8e7b04e1e2312046560ac3c2b2341c104c7a625a8e12c440e55622cae6f2168924e1a89c860aa9e6c631d09c6ac70e4b51d040c8e81915029a90c05271101521c8868860d13b88713513b29881149016ee8f65011f)
(k 9 15 0x1142280c5cb46b0c8dc930790c9c2d178742c53cc85c17010c8285ac515e2f45064865a1626624c74f430a00e9c8253b982f055b06f328a4c85cb44494606c61ac1f120781d38a60b4505cb684f4171cc2b898f01899890934610dac1e7a06c621806430de64f5141ecc8162e5a8e02e9c4c82ad93207a642f03a7732641e032d7903426109e88287099243d03a104c5e0b2582b6517d0826032f9e89658824571217b996219064122e0e42cb12fa59581a3808860bc0c5c2f5f00c1315e3a060597c2d08ae090785e5183e857cf44300c5c4881e7a32095f472d06a7204a1936be10c2c1b4e028ca16561952d6c391095c430905e0f390745e074ee62990c414383206be5af2027bc0d43e081a090c8186e570068f6224dc424e45700c64122e588250c7c541305cf403cbe8e2e8a11c0f059eaf8062f12cf401dd806968e2a076bc5e058062a0197d8233d21c8829b5f2bc5e068e0a64923e58642cf45cb42096cac2f5f00c0b6517d085b2b2f835b29597e84f41760b258184dcc0b0ac480b6b3d2b0b605a297841248a81afa380838c480c540b6ec9692031904706a08b5c437dc4960bc51ab29c8872fa48be0b57e1dc40d0bae2448a8657c0c5c9f0280647b285808f8018785e2582c1d05e8818caf8731cd045e68b140c5417f440c642b2d816e61a8fb29c82b0f81808062d137923))
(k 8 13 0x5389a18767104d0cd40108926fe411681113436b0b4120445a7a1f0854f1a92099e51ae618c7c5a09399a95e03c3f4e82538087f209e9e43e22d60a3982da908a4938731fd26cc53a480802a0d68882d0d2e8d4631128c11bb49d70e60232826f223721686aa7410934e02111f370b4538aa1f09b8c981141156321f2d3b14c22a70f6b14e260ab88bc7917b981a1ac58e21f15a98f21f15888721f04d569dac14008180a0f83e5a77160b81fcf458cb3a1595465159c5e403328fcf9d90e24dd82888723b1741a49018b832aa1244171c10880c7e9c2f968f2608447c3b0b96b883e01650041ae8af81f07c46ecba353b03e011d1703153723))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch8 : ClosedState 0 238 (0x80040086010000000000000000000000000, 0x120124b3318400000000000000000000000000) :=
(br 128
(br 99
(k 7 11 0x38c06f2010f7324b8a6f20682234041266008060120bc82e43c48179503093f0cc0c939f85853308a632f21e66c009ec4a081a093c80279030a737127e0027b3600c6998887e03e26343f0463404299ea5c3d00624fc25241e8fc3d1f808681189112ae8200a64110f3e86bc8428bd682e9900a54fc1f8441495070f095b)
(br 134
(k 7 11 0x10a3d1905b7d8915198062d2d806591100c5a112dbebc8981f1f8892ab607c44fa3a1f80a0d192702759110ab2ccb889f56de55401cb8fc03309ec2c86806c27b1d1fab83fd303a279d3a95c3f0d30bb8887b19028f6ae0d5b01)
(br 155
(k 7 11 0x3e8a1988b0e228daf84b8e8111d13890b2331721a2c682247999820d9984aa8033d051dda2818d803448f45caa7e1f81a231a4487c5b07c07451bc7176360603eab2e19c688c88612cc687e5d9dc0e611b0fe35143f00c7703a28d84bf81e81cb912598d4101)
(br 162
(k 8 14 0xf4f282155e40101d547c1f00a28e86600a0c68820b848aa8b073f10c0200f387c01c5df4b43c80444093c92a02060044401033304401034500491110e402063e09cf20922818cc0f85c9cf20ba2be96dc8f20081861033c9982601007bb0103451f47d1d3c8177d452d9b06eb222c24cf377700cf245254041e0e7e363e81f63e5554391730c5a26321c9f47d433cc86aaf20b92aaa12208661dd547e443f04d643f2a02b61dc0486026ed3202d1b1fbbdda28b85a16de48a87220fc240906d145c9922a192e3f0d87f1645075dc040c3f0fc060d968c8a99925c363f033b809223d1f8662d1b46a28664500e6c7e2dc888a820d8365b7d2d791357)
(k 9 14 0x15417c140e06d0e46168a27048b8791107c112bbca9879430617943394a83e20bc808e84e093c8911f4d8085a432ec05146c1c8052a3a049e4fa04ca8f63c8e8f60b8120f2a7e02ae024714517132f24543114fe1fca86e0b1155ddc1f4d8fcbb4507011b930316c8902d64fc0b8d21c851f9c92efa08c5d1e998d0b47e00e24950d96c88220465a16578785224b31a3226c7e418906c0c3f0446d1ab2023a27cde32088662d1b2302be2c0c6c641c050381d078b0d96d841c954fc8d7314c0343410823a1b2d0b224b20319874731f40e01bbc9c5867224683daaa35cd0c7b3e94c0d0403298663614d04031d7d2d57791f43300ebd262d1460205a3206f205dd417199307006020cdd73d846c469f45c7f0106c1b3ebc818368d3ca18360d9e5f4b55c1e8747f0e012845a3f1b06c3a3f8d0b45033750065a0bc9838d866498060e4a8b4fc643f05a8a331b750b2713)))))
(br 123
(k 9 13 0x4e0b6309c422f590bc4e5a1081e021f464b46c2d03a0a0b19014410b02d6404052c9080b81808340881b1939f8478664c9c0113868f85a1f07c9c3f1083e0147836324e060f81f5d3f2e47d0080103b91f1690e013f1b0d005808840cfd8cdc04e076fc644554084449602067e018bc028e89e147a08402965709c6e227eb20a9682258938ba068649c0893beaa803112e84b13d89f808f9287d4b24c2b1298c3c4108828230abe9b868550fa0ae825ab3185e054149564842531c223f1d00e361a1d84c259f9280a5eb24889661251f015b05c990b6c23e039845dc4592c47c1697ab81a2d97b09d82a1047c3a00c981802688f9844ba096c54340163050fcb20b8f836061d8551fd11c454343f0fd6d8cdc03c385c350d8180e55008683f03632709)
(br 138
(k 9 15 0x2a81f5d8b09f291128b21f1642e0631cc895de7c3b8483eba17ad8022c804bd1a921dc962c2d2c86cb73e018b41f0092ab9d85a330f80d1f012640d1f7900c8407c06ee248bdfc042e1ecc8660f5f4b44d150c250772bb7869cc922a87b5b01253b0d65b0d2480279142973cd590928aa588a211328a2143042361d010ba009146c744c3363084530d8023a21452f1749f1d1c62c336326c8d9f0d0f25a09a297b58ae172586f3f808e88d890ea5eb20f4bc011b03210872d1b17c33172c978b31a01c6c971112e8d0dbf9780a2a491a2344c5ef217a2b9855136ae26f24502f3b592245484490883b893f8e88a332f01250366b0d036029263090501c818e9683a05c0ed080818da298c5d0e914c6d60ea22458d7318c030f92e8d6f012345902ba8c60103210661f2c8d8671a00e06368d0145490b)
(br 153
(br 155
(k 7 11 0x2587615370ac1407005a30183d2c4c2f80cdc590183d2c54045aaa85f0fcf6d4150282d640b10c167a0581c6e2a06024200414332c95402818fc04dc240302f135f330f806b5199e816c3afac81625bb8060e078142f0640e0616b202806070b130145)
(k 9 15 0x3e0ad647d2d156d5e41f2a8562d592707c17cb48c5d142d1584846ab02caeee1380ade1202432211d02a86f21090d144303c2ab2074122b6a058840f594501070231f2c8e832091587c051bddc4b07b5011640701453708c0209656438b79046be35218b2028a1145c0215ac9383e2308d144e4302aee0213959b8462715de4118ba286e059161d3713bb8058a8e89c1c06d4010ac0f01590ee0537150993030ba0225bc89d3610c9c4881bc96801858082225a440de47d2c80cb514010cc03199f4b5e4331e4b432198b4ac9c0110c0259c712c7a9124496f2061e6cc027e57a1c4b138f206139ebe96a2c9849bc914fc01a284b9322839935d3f0b006070115c337700d160ef24c804075945043579b1faeb79d64b02c2c42e7433260e4f6a0ccb2960b55c0a0785b2696ba1f8b40a0043c9916c9a5a2ad89803d7122ae4b13118132704c2a5d4b3f0144e150900319064b6e40880c5a4519114027e96108268a2c9387e2a438b0718e0e16ab8145acb8ac15010043300a296a7e2d134b5b056764302e2c958172d71019d918860565a7646219767601cee062e2b161187cb645054469b0022b6a11a28ac0c452c854465a0a6e1a0268a210e824090748a26eeae4e9721a1f4b459451f6d4741c198841a00a2ad80200514752288ed4741c142ec0459006b2023a8a00223165141c76d42c068b24500826740a7e2290c09228ae4c3f5a8ea59450b2d47e15c98662b750507272f))
(br 158
(k 9 15 0x10e553188aba31c0abab601ad4b55d01219b555224aac63a07514120b08a22da8e828b51d16a3a0a4e5e05b52015f3e9ac874900642091d42d0f2705abe7d455308afab60667c125a93979e821968cc9c1f6245c668a1f4740b228664e5e021f6243e8bc7404034490802122a09e1cc62c914120c9144559272f850fa63890422703011f5147d5b09c5f0b5f5154c198b49cbcf6840c8245437ce6243246430228749018084e0c8860221938681d0149551f0fa011d00b152c9ca9855050b49c595a91444a09f40c0f3e96a982d0f2189c23158296a00818725a163a260a90cb5550744353030bf455d174b419bd84e060ac9cb54c3d8b5756c5300823175142ed42d13be8e89c9837aec5896274fa98aa168990c7d37138e93e07a7d2d6c3429819540140c1f13362aadb183208c1a5a2604d6409accfb882d1310878ae0d2aa18455d1147414228e8588a3300c1e5a55074229d02ac9397bc8b55d2a85701031142d270cd6aba2602aba1392d562c3444ae92c5d0b03c9c13824f30a0c99aab18022a9e402ba0cc0226594516a3a320aebb7f01156d48400ac8590107201592ada8e858aa59064332b05272f3f)
(k 8 12 0x1adc40f631ac4c7108402130f15cba762d464e37e4a0b70a335a842a0b9ad5e44d0c4b8031a9263098e6093510420bc899248519b18792b0d6b074595a87c56022d4f47e42045640f0cda822b6737925051e4191775c2a1a1fabc3f398465c2100c6a48331963054760d1580a150d7346494dc3f1b8067341f3a098292888c63989873133347605192535271745d20da80cc983c4dac393e8f21f5d0221adabc8f2191daeaa9286b5f10a1f04e1c74208b44c2b25793903a4a4ba48265987619110d6d495e554141c871898d3e8e83e8916712e2ba0ee347d0b389715d172b0ecf219553723))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch19 : ClosedState 0 238 (0x80040084010000000000000000000000000, 0x120124b331a400000000000000000000000000) :=
(br 129
(br 128
(k 9 14 0x1c4921fab446135901505afb882226aa20c0b55490220b47aa8981149208cc892acf83e33170cc0b8a8cd24dc0a98e243e0f8ccaa19b1e68896399570d190222b85aa98c3b88c1f120a964661139aaa48160a84416ee39965541789022bb751b95c11610fc2d2474639982a335700f15bf1fa483bc4a48175541110d010ce3a0882d54151f882220a857150581e228238854220b3f5502c5511044550b3f6389155121f868aa89631f046910d15c5544ba88c4c0fc4832aac666ba0397111098551163410442a50d5c0d11415903411631f20c11014a30d2bcc899980541682ae1b08802111d13737907e21abd4873313e924248b84c4943575331c137304c0a0b84c3574010c85c5f1357113c692660c23a577118abf892cd7ebe92010595f49430040119c783a5f43130b45)
(br 140
(k 8 12 0x23a208822621bfc58713504cca320d5043420e88ec86d62a068016531b580a0a8684301bb49210341582aec1a92329a81a196ecfd74cc130ca022a460c6151f1d082e6aa0030a260f8d6aaca32974cc2fb590cdb380d1f229e4068f81f0d2484c646b2c87de45412c92be8a5d3300ad60a8aa0a9243061cde4491cc4cca32230ec2e050d00401553c83eba4507c8a3a161941586809e40109a2d198e2289af84b0d1957554cc7308abe00aaa499431d06be8a3f0d211b)
(k 9 16 0x198d421bf1f8bd542580216aa1545533066aa02961a1f908bf5f451b014052114c424d99a282b5522a5c180b888288231088584333022aa96224544117998aa34d545e1a0f8e888283a1602154ec1e1657c5955430aa1e4357172de750b0ab7e25ceb1255aa8881e19ba97829081e298745e860850d5c9617d124219978283e00afd7c378bc485a2b0859211986621431643e550094c6646074f2b72240407c487d04542f21104cc140589884020740441551f02c428a0eccc420091463179082cdb388a2ac8ab21f199d8b20f21066f2451643e1783ea68a2e999d817a98443c673cae04c561a5d4b0561a1e48ae21c47c262c959dc98214907cb2e2130b2f2562a04c7d318fbc8b21345438b07c42378e8661f5d2587e1997a2841054cde4ac160c6304c493102c455408c49549b2092c8b6f01f634124858e81e63a593e0a1a0202a1c551180b1304d8c3d048b0221a82b210e2c410d1f0468b131781f3b0a8699bc80f0bd642f2199b789216082f220aa81e031217ac89263068bccc148443258141d0b01d9f4b1c426de050d01433449043a16920e84233052f45616b042ae20b5813410bc0409bc80454660a00809a9a29e8022115c1d6b2582d95559c0333f1180a5823010b550046500aabc8840999936338cd4cf4f28a0280249898f255654b1d1b08428e2474048921805e40282caa028e808960a844660a0b7910c96548cc1444a985a28980b2a8740421aa875550b2149067211d0748a0a5ec210866066a6d67a8a258392c8eb581d6b2f798373)))
(br 101
(br 123
(k 9 15 0x667d5b0d85e104f56c5b258dc9e8e1b5f01e4a2cbe84a3f671f01c4b1300a8e3f552b00c561780c9e4d1b0b60bd900c174f1b91056170719c9415a689a5b254b00c4741338269a160ceaabe21e841339174f851d02096d844c543942cc8e27e094e4063e014968e1f0542e660e571231700c7c660ccfcb6964a0ac08ede2382e7b8918b806250688c540d00c23b7a2c5b2382b8918f9b9d817030d81583a2e06018957ef40daf8ac34018d8060140cacfcde4423074941b1786655470e8b8aa19cfc2547332b0ce3a0dd9d1d7e146711c0c5f551f195d07c0606cdc4307710d494991544e3c05d3c2ca18170547077110c0706d3c5c0c05de90c4ca386d340d838331b0b4f1309aaa171992ba84b2651c3e9a2651c744c83d34fc9914d0c4f2f8f49971131b0d04a7a428e86c134256747555f06a4d0d134947c4f1b86e058141c9e0141c9ece061e8141606e740e9e261a8dc945c649c1ecc854428e875870af5afa361c9f8b8392e9f8fa671b1f0be3b15033372b1906f7642e086e662e4c87a5f177147071431b4c8e21eaa8a8597d0f50c411f96d0e01c9ee2fa723e1a0f8391f3511c471f5d0e42e0a8723e175d3f0544f171d0ac3e8f8550c24c1c9c0eaba78dc5c6c0c03a1a6457086060e61172f09)
(br 93
(k 9 15 0x4887a1f03e769b521580a189d89998fa0fb7b341e0e0d81b5f0372626960d9ac0b8dbe9b8a8ae2a42abe268c42a1e9989ad82e5f57e4433131b4f07b1caf8ad9c390d45e0595d7838af8a84625e13106b27d685e4a2ace8e188562f673e9f80e5481c17b25488c0e4f24af8fa1b05416ce3506c0b672b9109e0fa6d483e0faf8d45494a309e157d33c881505a684d370ab3c28980295839f40505b3978c8e81554a7843a93889e15251f01fa94f3f0546c4f036622afa07c133f0b0621f190fe24559c12b08895f4f01cfc0cc88772ac66144c6ccd74910fa9e39a68e849c12783f8b07b6e73534da90be2e0f1c45626078be2f2207c4817014acbc078ce0a57463210dc457520e00a0e4f8f00e921cc6c0e4d1477a9e0d8fcdc4c3383978c8191b2682f19071246e1b838ce361f86d344cac2c2f2e4fc1307a262f912e8d999382a06c57041906ebe2ace1a974190dc5c6ccc331ac37ae02b081c2fbb85d3c892c8c13b8d8b86e0ba78ac8868a60394d1c7e014171593ea8172c8f4ce446d247d22407308b9981707272f09)
(br 114
(k 7 11 0xdc2709cba660cc143f0185bc80a5d2309c430909cb613979e832273f07286058727d711379590704e13838b8ba2e87a4e5e66ce3c839790b11cf239270dc072705c3a683ca5893388b93a9805910483d01c9814645f09826b2f20e003371324565e42c9102e1dac84e449c1e85c1b9dacc884832310b6375f135d05e135979331b)
(br 96
(k 8 15 0x3e02c3c17abac45458b88298dce5c5f40d2f59790bc164390e5e7d594504917d8ac938451e87d4c7214dc44efa124f47d7905c9cbc2a120a8591506e2a06054ddf5e4c515c2d1471058cc9c070b8cc1e48a0f8a1e99ac8792eaf982331d40e445d829b8a848d81a0682c6b05835e40d27531e40b451b16447068f81a4e729a548995f0347de42986d24590d14c4c172f45076b21f0b85f3212038e607839621f01c0c55e4298bea514532483a475d0cc75151b090500c2603a92a61b450546b135d0b610f4331b1640f0cc7a2e0dac85979048ac8868791ca9814c2455e5f4af07cf336ba0e46615092282af236061f8160d2705730a986cba168a2682c2ba98aeba611579134f)
(br 84
(k 9 15 0x2f9f45e19cfd74178299c0d81a78c8c26700c1b71231b85e06d7c5e460a17c6d3d14191c5641164dc49ece4e08dbc0d19046968a269388a09c25642713032960c84a1a4ece0363296460681a4619064468a2c848450d4b01b8b0d0c8b2124e0f2609c1b2ea28684b3a0c8255c3f013393f0f8c89c1664d5c2421d7c5d8fc353afa368a0e9f8a1653c132cb08713917918c2230bcfd9c15e729e4d00c9a36262686c722f2317c033917b38c87e610d819070646c8c1d1f91c1f8995c653c21c329e8e1b8d8727eceba0911b1306d3a9eea098e6370dc6c9a0283b38018de781c0e8d8367b399d4f19270232487a67470711d3411c991d3d4c1f919849e13cfd9d740e81806019c5647b221b8460721d3e4c0dc8dc51c038289c238b495f1b0465917d9c6727072f450b0fc0904c9c6c09d9c8ea619c264e2c848daf8ba0c86c9c0d84ac8ba0beea364ece5e66439f45e5717a4f136117c8cbb14c311b5f07c7a1b7d178062689b0e2690e9e371b5f06e360957c7df41b00d9c070b2f1d19003389b919845709e8e13610be8e3f238906ece17c6c3491428983a0e9b93c0c6727928bc6574018c81b5f0693e3704397c6eb64d5dc41b034f0915)
(k 9 13 0xc4e2be368a00b1d391883a4505af8d8723108a5d0b5f851f4725482d7c8a7a324484d0353d4c44b88389a4fa927062be00aa61354ea57cf516641ebe8bc621e8a62f4700e4f2d8de446d7c0dc6df45e3119c9a8513c6e36be19c7efa1866c85675f891d224066700cdc370949f370a17d3c251bb3a38039b339f8ab31018dae8a8279e922362f2708ebe11d7d9c13af8dae9982a17998072f3e83601c6c2789c1d4d22fa2688c4e06a7829a7f78369a1672b23e8fa7a4d8bea455c44d06cba5b2ba789d6f2b814033ea7838239740cdca311914bd030706d3c534d0b06c03c389efa4d5304ee20f3093c27a9a6d4cc8fa0393c82a62f09e377d1b13c0d2ea082561870b6a69b525e8c24f8908b191b370315014532ea780d3093475308baae2d95c353d4c5e2b984ba799467a770d1b15335f79))))))
(br 97
(br 153
(br 156
(k 7 11 0xdc034540ed4030acfc459d00183d18b27e276a0be2bcf13328725f1586a6a983e4502226159bda806af81a6808d1c06d5cc743f02c9588b2a68f616594262202c2b26073fb504e9a32dab9aa8590117ccc32ba88ed42a84c0d01b50cc2a052b3f02197b5735b)
(br 57
(k 8 15 0x86393886e5621aa8880c353e84e125e2980632888e853004740c4f00c54078301c9e0223723e1587c0260e00a78dc540d7c092f3305f030481f4309a7a9883098397a28110adf564090310c7c2b3301eb3110080e4359550b2332b2f3f0420880c7e8608843091b81c0c756410d5d4c071d1380e330b02c1103206163a6e260dc2c092141c098668cddec23d58b20e2144cb26e2202e4c5907049faada86523888088990c42b36a0796556010220b1332daaa8bdcc03da8cc334f1bcdc052784233373f08605b5730cc33052f5b)
(k 9 17 0x2e984862b10d984289da9f47415109f56c068ba276a418fa2a4d937669a05854436a06be11444597d2f13405b280b038defc4ed55459889cc0ccec04b23b8f66483108c85adf965667e2687445c4344788456021085746a611421b78ded5f40a88ed40474452684f418562c8a1abe062996c370589d5594388380e0a0b139786e2f2d82abe00df4592f003190706e062a3330afc18990596a16a1332062abe0aad8b25e860155f030d05f99032c979080f6d6fd945eaa4f90fd89e138dc9fe20b2864f8b6f1590606e2306724283e722a2fd7c1f3902cb505550f2cc1d2d9c8fa22c2ed45581c44355565c4210ac042b2ce8d4c7d108b2190f9c82302c56d404741f09e371bc1e0c648302cac540a9982b6a02be0616ecc2700e9a0c856b36a08b985aab28079d138e616056b24e452d9cc14bf7c04c1d7c371940b1307b50270a5905565597d1982caa93807550bb53f00e555c62c3ea668c4cca331f5141c33229b90a392c8662aac959f807164dd56d44407d5886b209886b36a0e805aab2889c81602e65da3c422b2d44f09c1df472a60830710cddf514017308b377d214e60a9b8e6109bd180da8e89e418acba2a1b93c0413418dc9e04c1df4668a0588c0b1741a6e2b6abe0600cbe8a5b1cc2c0ac141c0773272feb)))
(br 141
(k 8 16 0x590088422358224a462c9127315108b6220561ad62c8562a1125230500a224e2a98c55155645916c59450d04cf88aaee2319beaa00e444c59210f15c1a55006450959430e226228e86b0082b230a8840c667e008cd6c13455d0504c3a163882c5615ce8ea2b050227d8939aa80943028df712742c3f052b592707042333b1650c19868e63a10acc02335b9f00c2d9cc843c8a108cc955c04496242eb58264a6604408b8838cc4d1433055c5cc1584072d8cc298444da4d3e1a0eb2e263042e617ceccc9445198033f198328a0e228ba0eb673050ac1a73064592b072783)
(br 149
(k 9 16 0x21822260aad4e612888289711129b8222a84aa60a0a8ba6611372308466298cc370d31bd9cc631183055df1f67caee23184c2e9ee44c6021e0998c091f22a183f2aae8b7009f8458c14450573aba078c65308e22009fbecf86a58387204a0d11394b0ca250fcdc54252102b08c2b56ca2c8ac0cac506230f0ad592a5888130262b110d08c952d4d5497298dc5320c26970f4b634d0aa077b398ba10be8333b21a7caef61a0fa641e07c1d0d8c0d128543988404010d098e6112508422c61e96c20723e1900ec2094303ce2aa8e0455401004cd7c5501eaa223e866f6be218047e440177d55c4343ecc82a330547d0719bdaf898aa09804fc05004798067c0ce982aa868892841034aefa4d3f0fa7b0f0f80244a8df4fc1c30a08a661090e44d2a82601a30f15447a37d0d11634f)
(br 157
(k 9 17 0x4a01844dd740a9280c22720ac145d159b887392e92808f61cc94047318c826e0e64e379706f12ba4a221b85d252116446d55404554112b5902342411f2284159044823e4525001159762e4c05413981740dc454420f8acc6226e01a1c3f39808b2422b9ac592b1b8a86a27378462b3711259b8304305da8196b120164303b51f516bc5d9b00f03630076a457d23cb59101a3022720980c045ad7ae8425d370bb6a5a8afb503010b150e405af8c872448e594ac5a8983e5f058180918e6450fabe003467ec6060041b220e5f5c47d2f8188f0f034d7862f8cb18fc18a622c34054876a075e023d80c01b7ab8911f1588beac863eb2e8260209dc43f20b18273f7d89056ca1f5c50d64657300dfac355f0a268904c044359b555070062a430075e10c7c03455d6f1144487d8c44144518cf68216044028705004c60050e0b363e0543e720f80964475500c059b2ab1a088309aea2b588631a1c6f4303ec6220a12152111f3b0a8765316485bc07888548a0233e1e8296098041510c38879b2088829288700a388701004051155257361006111054ce42fcd8073910d16bc1f2248a260fa188ae806896ac731665c3f271cc4dc44554082e2a955891c56400d644c868a184aee2031290c7df4036447c3f0a81a1f112e9280a784a2650620a183ec0c04818442504cca2573873904a651909e5f0ec9c943d520ace75605b8c230a72128e2252702cac0d4359550070fa30f8254bd48e4fc2ac28888621882370b13064070f8303634d)
(k 8 14 0x108086b8f1ac230608a79358c1303f0e720116ae25a8cc4d74010449e3e10a6b184226b182215870023eb55d25ed1344a26c0d66ba0af06434f7d00c7120c414d0395ac81a4f2681a25831f390a31f83023321f4f07a3e438ae8d358d4c4c884721f2ec965d08cb2208170e38974a6062a727d2b00ad67d016a61ec60e3e87d07058d35311044fa0cd9aeb1a7c48ba6b0ba4a021b86e5609e258c2e89cc7122e9b9cc944412ac9ce0c2e888b2fa004237205434cad65607827113ec4b1838b2034ba73026273959c496444597d7103c130643c137d89634f001ecd4d65c4592b03d8d34139cc44ae328642609809641c594db555)))))
(br 93
(br 153
(br 102
(k 7 11 0x370dc0a92268cd6a1b815240aa58dd965c4d198335ae386825d982f1d257c591980f0505a480f05995ccc40785434051cc2d240a9b82a964785b2da8080505a4812ca4e16401335f0de19ba8742c75038149ed4bc6f1b9346604da871610282a6e1a4b8314701e638e3f22dce443339ad4052419ac802390ec097f59b52f43)
(br 122
(k 7 10 0xb5052789c064ac9c9e24828079593807b9a48284e014fa30716ce639ad5762b4916ce602a4a78490fc8994dc540ddeed4014882a3ba7e382a7e1a758c24f21989d602638027e0296643751fb9c8a482b27650ec86272f33)
(br 132
(k 8 13 0x18a4ad41d4d16b267e06456624d124276ae617d6a2b193285617015c5642f05ce20a1e064141907f8891057103c0a57460e5a87c71d90cae64d1947c0702da813b5178b8c84b89e3b569a1643e9e0e1a398966e2693ae61e3982958896a248fd643e3981c3c276d64c244021e0a0e099c4590784ed5cdd44f0380e73758f2d4074d03e0fe4c0f6b220998d18924d24dcc9e0fedc0f0507df190b27e2ca480e9a0c427461884dc4672f73164320f01d949f088dd1e276a561620d340e0ca780e021f87f6b22188310f8fc340b2e638fc190b8c5ce4403816ef6a3b9580a480a0ded42c054f1221a86260c8c4930595800c7cf926560985dab281700bbf6a02015247e07912f33)
(k 9 14 0x8b070897e5f098bf54178a85e672e248fab6b503c9e27c583807b5110fc0f19c7d241f8bdf56c542b0fc222fb933910dc9e0708822730dc1a8f83dac88a3b502a1b85a68110b1266f4585854ded6144c0141c0285b7da978e83e518bdcc0dc54370b1301c165f6a0f96c7eb507d6a1847cb221dae389e7d3f8b0b21f07110561e1b82fb95b850269637b5150563b8edbc0bbe0280a37152180707ddf1c229f220267615770541ccd0a95a5998680816153381a220a81a7e3e0623e2ab603843130b037851315b503711b513c223f0fe4434b52d50c4ccd74111c41e0e03c1f7c07c75341d735a823731fccc0d3a95c4dbb034af6a2b2e1cd6a2a8f1300e3e0eccc1f8695c56d404190ce4c269cc443c5b399348b0ed1aec3db5152b4b03b07c462b1d9f110345666153703223350e56a2624846e62b88ed40438a49cc1fafdfc276a561587c661b84c232b80826310795daae81b81cad344d038459a8c8318b2b37b51d0b65))))
(br 141
(k 8 15 0x11ae83624ca190481d5926c23073081a21cf89711741a0926c5d836b1746b06c1a553a4a2389584ec0b68e0e1a4a81cc23a004231241846d5743c953880730c49cc4190da87df8e6b51840f070d2d4130b99ae81e59212d4075aac85f334a8b84a196a1994c4b362dca8925b066c24a2dca8080e0ab380e0881e2524072259dcc1f88d121907b51d07eb211c044918cfd9e24470965ccc2bcda0c0f6a42038cf121fa556c9701d6c10839f998151980433858308c193f07b55d0500e339f80e92010865ec14fc1ed4742cb53982219868166c2b1cc1424d652400a49986c183a111d41e7a122561e24875d41421816d51c0b0ad640119ad4332b053f0727)
(br 149
(br 128
(k 8 13 0x313e81f09be8381a131104c4a12be84a8304a128f98e5fcc0511c0a4a03c7af952331300a4a10a4ba60fe8e681f42cfc7ca868c8852512e922555c0a4a3a1298e111f8974cee0892a3bbd82e232e01c66f612888f92a893fc10d0102a9519cb8337b47054a465402330dc701c2a0351c4a0cb199bd8f92a2548c320a7eba1b87e0a4a92afa0e0b8a63e838be01218a83f0f9893e0507c7eae1f2b221a4b92ee6922f8470f0f8386207c28a97d1f956309)
(k 9 17 0xf838ba03b2885c495419ac0d613b0ba0086839843c1f1948c9a95cf2540f3a0ec07170d042048f838920d619100f52951849a42e219a544d0c078261f8cd3f7d019f0d08c65068f8fd7407c4494c60541f111d0d12e4a632107c7e07cec851e8843c6da14342b251597654d04a2a128882a1111c11251d05c33089d81f110f04b9a0f150d010ec251527c1a4931894ae1e42c20c8b10892994320d309d8b125328ca461281c42b2918687f0892ac41a088c8ca461ec224a1290b0e787875069284a2b651967454650c8ca760c88403c288d944704ccb0a1f010f8f0940c928e884038c88d946501c072100bb83e0f8541f2325190d18c1a188460fe3808239f1103a3846088081f4288d953496741f26984c613614024aaf9b2a960840415198878ce6110646a2118c24319fae83862090462b25010091f97238322133e304c2125389f84a210564a3a106143e1587cb32e1a232a0a42866462e8640a350543494219f454633309432bda0888f896350680d048a83f6533194444321974d1627f09456740a8682815b2884ba961dce8461a04974230d058f08456090e22a130d439537))
(br 89
(k 9 16 0x7d13d9c4f33a482783b519412274d019008b8293c8538812318caf80486de1de2402214026f9117d8c643713b2d183827650d4072706406444d4b1366127c48dc94268020f254b04a026c8043c86de0d4c312070512f129fbe220393c01610be350451e244ee21b8444e5a84464111865c052419c1c9a32c60dc4e9a1383b28589704a0a6a2721d78970d1c50cc4273884eca2ae5c94c69a7d16462010164baf410875e6309c6e53254dc72240b4113c0e620481d344912404af312081b85b298c4a9b8f7e25c6a433101c0737011f44b364d984c682f613cc4070101df4058de5d34fc27d589f1218c141c4f13cdc0c8b83c883b3298d352c53410dc1b9064f9b3e0509c27894f2511a90fcc1548890c01decc4ce449ec444f3f0d15f121d98811af674906e7627834c21ba6cb107125876625c43706f3625b093e249b2693c05278de1464940c9b9361b8ed365c07356515)
(k 9 16 0x1940b4ab88acc62567194c61b928888609486f69b0110c959b11590541613c9444029a82ebc1127984059b02a4acef6951941593c449486b28233844011ec2a2b679301d9461008c2ce11257300c928ab38463d9d447263a88c341ed44dac862014909be304aca68628906259e74d15659e304b137e0dc94866ed44900ad4650849535cc6704211495900a92250453dcc21b509405a48920892b9b0802734f8991086020953c44250aa5402670942537119b19c30a799437138ea05612511731941a12c6e220ab99282625928962522d2a558ac44349c05bfb282406c5854160967444debc11634d0941602c641a0892a6dac2cb8670b0c4ce011504a3e87b090a550a09d4c431b89c84710b1be55342511a6c214db51f4824909c2105cba68129c8371513484c6bcfb6bc620dac2180484dc0ef609d3407b506a2720ad4e402608b8579f59eac032312139740131a081609a5456320681656728c81a373b274d06e0393a6dac288a382a212241b92c2b384e372cbe85921b506f42ae9b837970dd749444051386e1a01404051bc484301590b19c2645814ac028580bd82b670052b0133c4ae8b2fa0080a5627b50dc8b27028882711338221319cac113e8149e258c1c15549530610c4f2213311122a112502213890349dc53c0392f2d0a0567232afce66346044e6d4435902721d4c586e27070642c0b01b164e230bd618e14b32e9a016fe070498825208082505bf84e050702d0444190ac076504e58e2769a38813128c9598d9e1465128070d4359953f)))))
(br 89
(br 149
(k 9 14 0x4d118ba4508802453383024924f8698c451f4250c0698d0ccd842e914128319412c6e22e914831920c043c5d2288a1a1e964250c1c01f8ec21a0ecc4023f5d328c2173189f06b09d86307018b8bea398d850c265411ae8fa631f57c021a3e9748a08a1a0e02361298d344518c4a0d01c0d110f0cc2208a48224a7602c2244be03b18c80719afa288a0d0881b3b3301831844a11b28c631b2815650ecca8304a7611cef221ec203e61a07e024a0a80594188cc038e3f0d5d954b004c618d741c3f1b04408c952c1a0211dc662011fae8020a868021163099505174020c8060c48998d883634d08cca328396500f986812ce8830a988cc021b8e08c048312999fae80d21be803620e2861a651509953704fc7846560c19844a31ebee297c910454d1f2ac623cef2225094ee22129991e478bec4cb0e99de541f838cc2511c101032fa165ec0e1112808e8620695df40d0058c1c431506c4a064a9899b633338c0d3f21a0c6601955d2448f38934fb2a0d8632a860b8228601015c117710d1f49a009f41c0701435363d268883e8049b5200af878995f01c0b1e323d9563094f)
(k 9 14 0x9aca4893922124500d950ce449c03e18c5160c4516a373b0780e9e1a01c344f454925437069183d940441838062a1108604915c42705419835d03ed7d174e44f1983765a301cde0500d466fbe02018720300f548f972704d39710932974650180cacd8018ca457448a78483dbf0d645144b19c9f224e1a9741ac8a2862279240f224f060cc9c1cef975221211e45150c03489944f6a9388603938fa332440d3c2181ea84832650144e12068c4660881a7aecaa996a2d6447d33ca9382a953e99c15b5090ce0e4f0fab28683450dca69b064ce15b50cd2a4e1986e2a952984818338cd149b8e7b04d9527134240d1c330056b161354d146719d156a22a6df8ce22c1c954f010052b3601c04076719d064f334509c6e03a5dae392a0aa546433244552a125d0cd2a02061a2d454530a99c0f062584bc7070f4cc040059c3300a78a63383910052c9cb5338cc0220ed6fc4f19d6aa64190c020e33c745495f16a4dc5086020e00888010059cf6418e402038243446e46701c113783b591016068a9b84f91272d4ce7d1477ebe8a0a8c5590c405371543097105f2306e0bb567190480e3784f071719830dc0b070109e4e2784846058393c07142d57c37831913c568b9b848a8180e03b38370b23651d))
(k 8 14 0x43599ae82e8a05c0417450500b908292842023222a210525c2c050593a48474513b984e1509c17052108b2e176a026ae1a388ed7433094548a3585f1515c5c17618092908281082a48949e6d9c01914462e63114ca33914462e597118c461e08ebe020c87f522e0059c8408c5d142f98c43460208c8b0a3f59017b522a385617109fb38e8332322833bd0c8868401198c6118b8ac33660a8859cfd741411d7c0459918423f672c8b8118ba28632fd180817015905617319fb38e8580ce445c332b930783322c8858177515828e2238582e018acea7a470567022e20b1d4321f9582ac93838173b0781a19ad802672ca444a3b3e0cc432eae25d24bb3a8ce11970ce2ee63a5d00419d08225499cb8ba283a3d0b2330099c965c3347210561))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x80040084010000000000000000000000000, 0x120124b3118400000000000000000000000000) :=
(br 117
branch0
(br 109
branch8
branch19))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x2000000040084010000000000000000000000000, 0x120926b331a402000000000000000000000000) :=
(br 101
(br 132
(k 8 13 0x278091b93f259c036323b67c9064761db8aaa68ce134e3929e06dcc5326725344c4f1b974c90ce4fc90d4d1f1349e2699c4706a7e481d4153d749b2a2f0e0d954ce4f154038dd7c4d345513c262f2a1240ece4f02e060366e62428b89a6813038268dce81d3c5e5425cdd340701d344d551359c5cbc645507d9c19c4cbe36072f22c821303a6b58581a974edf405aa871c905898f53d46724162ece02c5c22f24ec190b55077924e859b8aa0c4ec2f92e69a02d740682c5d353c474982c171262e32ba0645d3654944d2449a3e9347d911b511f47d05c6cbc1f47c0d178daf8e5929ab22e9344a649f4ba7624c0a0e0940e5e4dc9176703c25372a4028385ae8b90700ebece5e04ae6a67b83819374e8329d070b4d552b)
(br 122
(k 7 10 0xa00d0c9e056f09203179501c4edbc7d9c872d836860d8b8a9b8592a95985cc2ba78d4670a9b92a5913cb23e4a89ebaae060dcb63e2d8565b64afe382b5d0552ab7762b8062e2b165144f1170e6e3393c6727ae916c2de3e361afa2a92a610e24303324fa8a0eb22c854dc3b00eb286372b2f)
(br 107
(k 8 12 0x2c5f8517c2f8c84d5f510b1b0611317d642c09a68e4c43eac93c7d0c16446e20285f59018d97b796c0dbe83606c3564bc4a612583e1b03a7e2826250ce3e870daf8ce33828032333806339350a7201d357c4c6d74268d9641b67036070500cad3919d7c648cbc2c5c0f85d845d4f05c711f670e262068640367170bf371353dc47c6c2509462261747d9dac09988c2389b8324f30928e2066fc947d9c0dc3806ce5e03667873707d3c67257d094265884ea4388947d9c7f339469913314d5f06eee172486e21cdc7c16e2548983b059b9283b711286e0dfd40d0771172f0bc577106ee23e0dcc2764f257d59c9)
(br 82
(k 9 14 0xc6c030370e2a88d044c4104c06362f2a05c6c208b8182e06c5c1b23af8589a686219c9f923e062aa27b382833e4b78d8b8ac1241c1433c4e95ac0b84c675f031b0b3240b4921d0405aaac82e0cf921517058182e33d7c2c0b2b131b4d3705c56e60f89e0d8fe48460da78b8564aad8955bbb06f1f4f1bc1f2b371b9100e231707c2eae0625482c95f0ad64279355c1b8a92a49ab9bd3c5c563626fa1b8ce0326e483713230dcce2396e371b4d5500e1181d342c01d342c070a8074d01859b8d80dc0c6c54aa0de1c06469521c019b85b3828b92a02b384d0b19c1554acbc02e961c6205b38154f0549f92fa0593c0b5b0ba8b258a885130a88c2cdd345b0582f932a118bc9a1f6542f8a82a16c557e55740f0aa6a582f151185ece1556d345e8b8546723950bbb0ac7e3e80b4d551f590ceaa0a85c1705f2416ce5e057265e42adca82896178282c19d749abe2a2e8160515c90e662398bd9c734d556b25)
(k 9 13 0x21825315501625c913425671f1552a0fb384f476484a3e9b76be0f8261f18aa8572a0f823370b15b382846610c393360f8c554152a84b920166e61c91f67086de0b4d6b025c9610d8aa1f0c23f92d616c542308cd62a95254b0956f35b0828be5b02e0a9224814de8b6b09d2330af82a556b250b10e19cc22e06cd6ce02b08fb789724872d80a2317116c22325151842f88c03248fb0828c21f24c8c9a360a8fc460d916c23ed6166e76054ce55250aa62128c925a5871846e02d922e119ec37611525675f00b15b39b8162a992ce2ec20a3794a5517caace162b02d840ec552c5515584ce164ad60c4ceaa0615925870ac4acf92e62a8aa2bac9845cc92a9580a82a460a2e0605d5e4602a0a2ec264d2992b30e01724550b0d605552b10eb208723911564828b8aa1502c2515910c11725c95f672f16c232b0ce2e5905c2312ac807174f9705c07593fc516413d5cc223170c26e4f259105cfc545f2c8ac26d84546f2787615375925c97d89)))))
(br 93
(br 132
(br 119
(k 8 14 0x1297876090f812369a0e4bc3e24dc45636d61782b0b97ba8ba32964bcfc434d0591307e246b31710beec4d24c0a5e57460e0946b0f9109f6b27c0a6f5a1c965344d35878d8358dc6eb41e0bc653403c77429a4b0a04b62193b0ec1e43771f01a0735b889a0717014ac0f0292ef80e0326e0785471ccfc89039ee6e3e26a983703a397806f881d3409c5b58130cf89733e09959b8dd188825498dc861b90c1ddc2f129d83c0ffdc0e5e09a6c780e248fc441ffb86e3f072f01c25854d06e07651ee6e5e36320947f4a1fa2d3421a4c6f16362687c1dac1fd286e36070fc459b9946c444e8fc1cbc65096749d074d2b0b02f9f219c416ee3ba3d944919b0a5e63091372f318590a4a321d4d6e2268bcd7762e864d64a3dc64936b0b0f21)
(k 9 17 0x2684d3ed49f8e5036d6373b4d01c9b1f9bbe88837112446b1bb8b38320b9d9c4ca9a7286e4d0d0487671d9194824d1b7dc90230a0bfa4bb1782c4867c90ba11070e219105df24ddf47c66b267c0b9c6141941dc6ec3fa9ac612a860e179b809a4ca85e134d8f03e7e1f924bc3f24ca8633f6486e2f32c28072f1b4d1907c671257cc65e0caac114fd08639f412ae2cbb074d6b0b0452605804226e27a4831e48449200844ff944d88b24ee2400cd8dc22278581bcd93c4427bb8659f247c24c482201592f06f92410dc63113f157927606e627eb203fa3fa900ecdf657419359b27e48f5279f80f9d0dc6bea199b111f7d00b63110d416923e90416208fc45665417648c925b5878c90d1f0c41e3b08944319c8c4b27e1d8ca3bab2ce483fc07f592261909dc93b13c6794214a81e4f11058190983c9e220c8587f41313a0d4f19e522c04c339356220681a194b9522c32167742279ac32cf83d2c9d3585a09162742c648b0d37854d0f511259b83ee483e99f27d44ec4f519351790a2ac44ce31c96b3248b08cb89fc953033166e324421e194b0969f45e4b5a6b99284d8147ea44e80a0e7e03a4858b933c4825038dc2d6e0388ac97818a980238988dc981b11047243cf7192621288cb826651b3717b983e18e7c1e0243d67240692d933e0f1c4c90f59533242e31894646b710943992a587832651bfb88865f50ca63190ca1fd2cee878190f065953bee0e079946e1044c4b3a070b4d2b))
(br 153
(k 8 14 0x19211044dcac0102e350107044026e165e00e0209611227132b788b650b370431d803227107671c99b6f0d0e3921101392828e0399264b79bb2be8f84f2f90c5c433dc641110f24ec7c5602c85c40b3242e088dc2c563226158375f0b2be42165e0bc2c05cb992059bfb8f80b372b654d0bc2f04c6b26b298ab84d0dc044c0f25934c937650dcce5e56e61bc0725a68326afa1bc84b90fc89c40102c0fedc90a9a3226054175a1c964ad73b901a193e824b3ee0882cad34158885616151f653701c070500a464d0880f1dc0e6559af087ea57ad216f0847ab78886f110a86f9f21b9054424f994420e9a6e11ae47f5c85623a1111fc1a8c8864cded6070659da1042659d37bf8ca0e9a015ec9f039bee46f4d370b2fb5)
(br 146
(k 9 15 0x14a0382c03a38323ef6220282c94b516d6a07f486195c47643c91f6f11c431f2b07c459fd281c2c492d8432398e2c7d84b5004ec42da87c00d6c48a99211077127e0027622078ef247c21b56f3245f5a80484b519d6b0a4496d6a022a965a87e508fed69400c5b08592ae8760903d8c3b10c842c3097c540f1d84c56de09fc9133b19257210f0c21daf992262b85154b1162632958592a68070b2bd0ac92b0ac1633e4a48b73385847c1339580b324159d8cfc0843c86fe07025bba10be63bb33dbdfc4fb2859bb21070b4d1347121838ee193883c83269d90c84238945437c1908323f070513e0e6e214460c884fc1c3f4d0bb52f04ab5532d4bcc201e4cca2697838bdc980e5f6a185bc96338ad6af65a9792c28961846aab110a6de4b17a699c831d9892826a5b28ce4d092bc973)
(br 83
(k 9 14 0x49230c80245e5d9292c237005378ba48933287ec9492b5a9bb98864f5d9c40b4aaece29218a144c25959ee2b06456160581657926eca9a25724c909a627eae4a81932ca92a2e7eb6084fed410dbce2bb0d0d40fe81257c9f7651f7d2540787e0a4f955b082736f25d2a10a543d2c9e9a0b0950f6f03e1e964f0ad2a4aa085815adca8288825adca81101aeeb72a9e0b14c22950972a1e0fe553c098ad3411950b1903c118ad342d940b079087f421510d4611104654731b8ff2a05898370b2b0ec8534ab0fbee4928162507e4afa1cc6e4a1185a680e0908617072b0fc08c4e49299209a77924a192cae2432b370224d128462f76177225407245242c4a027d12a2105c2a6af8890b108161081c1644050881a8c88c1c9a1602c6e05af20eb486142687f1932838580705213fb52f)
(br 160
(k 8 14 0x4b8ac647c0f8cb188889351592f364a042d590a56221f9442084614ac056c96540588c0b158cec63782c57127e27adad407f47ede5b0fc9e0efd431278c825bf241916dc454070b1f3711cc602e24471f49615d056b5370dc19119a8f608ad81964b3ad4226b3661257302bc109404670b8ae251c64b3b180b33af8c967634939821372259c4490a3222128a8328921f50dc7fee064fc192307b52f)
(k 9 16 0x2b894670b0ac4a0b33979f62444988c20200ca8a255cabead8b6174dc1b9086e162e9ec1cbed40c837190b109298c378dc843b0b2f4d850ae370894f1b8a86f6a4a22d84254f0b5d174c6054a61b858c92a68f84aadbe8bc9a0b72afa96134345612aba1a9e1f8852a449cd6a5e3f9cd34b11eb6219158788b78e60f8fc15b55d02a02955b05411108565d2a2867d2a569a964a5a8bc5b952fc119508525a1065fcbd344d11a78585b004ce0a82ed5749428ad8338f83e25154aa78b64487d242d75845d01e1f4f11322251511e556df4054160c9094496140b28a381a490658c058c928fa689ab5085194d12e920706536d42cbd7eec128f71a8c8f9b8321451c92c20ca114f985360b27adc292ca815c2899ee0b3dc1656ca192960b130ca964e9bc9d650b2b10a96429942e54953457085923722cd4940092a556c4a92a68436a1a86e0243039ee129a90c541a894dc32a6b7e48fbe84d12a9aae07c552a6afa135bc216556c210a84c56954d0573e229626a553c947327c0a8b896752c12b99a85b5a8a24a2a217d370379295cad340ac4496542eb424812c04f651855b25051475b619518c51470164a3e9a1b81845625451c06f9a4a1287f6a425151f7d5f41))))))
(br 89
(k 9 16 0x41b582e8320ce4ca6e00d6f05d0821c5b782c0b0683857034f0109e676f090cede8ac25a82c9c019031715b522c45c92d4551c650044600fd60c9e222781903115c60c17c0cec024567c96f046066519d156a166eba2189c05ae86f9276648c841a2a882a5109c44e4371389e370913d17242709c15649b9d815830dc4f9232068e14c0ebe22837613b3dc373b670327707921381537278484f530384429b78dc9f928ae213906110a8ce830ae49d89e0dd7c545f0ac189f9232061a10e2baf02c5725953429897929a159bcdc45070048c03876453726e4b38c237a786f5d08838278ef25bc566e02b926e82038ded644379b84f0d1351c03c1da938590aa186e1b9343426a789a6e8e5719c0fe9653cc2df921229841afa88380e371118401c618b0d43ac8bece6e0de12575930a7e4a2b884e418320915370653c0a9ba084e9a0540e9aae04832010710c01004666c444f0256725bc22cec129a11a0c32628083819049b8ada818ce230ec1d9b91854ac3782457860730e6e2b92cafa308029e13c04fd3611cc706238241a9e18c4b062220c095f51151450405dc4072593eec34076513c9565f4513289d0b2501a0592afae8ca1f944940efa634d5b)
(br 81
(k 9 17 0x4e228fd642732c7826a28ec0726b2acab8b7196bc1b875933865e51941c217f4d6b01b216b1a80708694b2029533a48026745114510a96485357c268a8185c487371b08432110de1c15160c450144e1cc6c4e8e4a86e3889c1637210ca680e370ca2af818be04e068ee6029f98654afa2c4b38de0e28bea3d4848a0e870d01ae206a28ec07838770642114420e16ae10e8a112e28a76439ea3605216f61045f54a8711c50c0c71450701b032288aee76117d50d85bc25645c450b845674a936ed860340d451fce6cae23f9cc3c709f844fa887f52bc1f29845ced6432b8b592a4d0ed6443abc6a3f59338fe6f4d6b0b08a4d5f0e2419d85434c2b26e3588a0d05c648721f5084e6450ce5921228bb0a54143f02c5c73671ccb201830caa21baca6939281205534e6ca41c4839828e6029f80a152517896720c83870ddf40b0945d9c399281cdb0f09a0e137d4ecdc038dee422872747e9a16ca2189a6e12488360726b289a7e269dc49fa83c0a0e2e4eb2565b9f4275b8060d2a1a20a3217414840589670c2d620cce95190950667210520cce4e4198483308090602b0888d61b85c14171293b3c4a486121618863285b58ca2119c0c8385274d63)
(k 8 13 0x210d62791832f928ac270420a2a085ac4e01afabd47076a529062302b7627a517007051503c4aa383b5010015f2314405d2809285f28c05215100c1da837058168708816a9af052316a43ad484160c5d141f829ac3e9f939840949d476a038842700bc242027d3f836321c720434a07015f185060434a61013eaf928fa01c140483015840282c8c1e4401c4b72228702c2a030a054230b013e9f8b883b90fce485870fdf4ac09dd42105e15141c531082e0042e8a2521851864323076ab22f8ac251700513838bb984201c9c0a2e13814e6d42b0ac4a0b0ac4a0b975f0560281c5d1dcc1282521f500a060e2f6b220580a2e0282c2a5604a07051705c2a568e02dac1705633f67)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch62 : ClosedState 0 238 (0x80040a04010000000000000000000000000, 0x20124b3198400000000000000000000000000) :=
(br 123
(br 89
(k 9 15 0x1dc520a4154403a04dcc403a05c47601cecc4210680e373b1942c4423056f0ea9607616052f12d1c1c05014dc6c02b68938102e211b05070294b03c78641a6ef601a0e06c095dc41488858ae0a47ac407573b6f3d0050b1952c193cc36050414a5cc8789305a05042705cc88e378363cdc106043c3106c442f2c557b00c5e0eade37b10c88d1c62038166e22760bc8c2336c985147068ba1c48ce4bd02820ec8c320e0a6a0774123e3882071bbdc0847834478e72ca0280a3611876728e0601c0ee841ddc2c070641a830208e845888c2d02821d8641c14bc045714c1c7b0a80e57310894823071bb28d10acc8360e0a9b8682a7b01c441b81c64150886a9c0a687638811b13b350f617712193e573b0701a431deb92636818a454d1589a83795cec5721b8c9806354707050860a11cd4222e84417443511c445d0d82d8805e751cb365110e20a362a6e00e62038dc03534708e0e0a3606cc43b4701c14d4350353421a3994dc0e224e2388e1100e2e93e50a22e3798bdb883b86845043c1ca880d534d034dc543d9080d9f1b81cdea61ec1acb371b058109)
(br 93
(k 9 14 0x220de9c0c08a0822de3a08ad902652aca410606b49bce148290326f38e2131480a110a81c28e8ca2683e04c11cc7839ad07a8ad9e815aa2b6262596d94c4ab18944a42688982515b1c42665b700ade00c44dce7018541b8188a6949e8051903dc40b1b854a702c1b8222260e80937a7044f40c7b0246e061b8a86e0a00c2705d58dd3444a6165c0a26f5a2355949ae028dfaf1e288d43a5607595d42928919c81a9bc4c09171ce0813350486a39015105fb04a6dbc350738d366e52062ac023a86a4673ce0c6b41d014466a097f081395b0f51e11375a0f2b41f562d956071b96c44c4313f8fe092d87a88170786e03fdbcc54c0e440300a6f0a22b816b9bd6805370386e52061abaf3982ab288221c6b41ea272b67a8e1c8a423814a423949c8c78c131c8163552934f4092698df8e20794847189a9b832834c54c0f0f4040fab2acc4a52dec2981e8e6a0c48e6a6e0b0a403f546215297b0c40f29531ec6a8e963d81e6a2b8a6475d09050312c5b0f28c239481808ae120dc162615e4c16018062329057f0c427470344609050f35516d)
(br 91
(k 9 13 0x20a3100103052900c058e83ddc1d310bc09813f8860615902121e0b2205dc40900481395b0f0842e010bc06720a09aa4233900486062184c23390e4860103e1290430d47b784e2d828e81315b8814d4210b8fe8612408143540b7824272581427130341302b61f228e04c2f825305c4262010060a3280c5e162d879c8015d474053882cd4e45c858ae1d43031fcb61f2202cc47f01806460a00c04557c6c37258145b2582c3c239c8cabe0595c8e05829480871059c83c520ddc41e8e1b83c1662238fe0f0d046fe520a6a034dc07869949c0d57072e2079381e0a6a12da0e68c05855d6641cd182a0b7565204576f1021a6e16e046e2a077d13991148473910b8828de408140539413a85d6826378245c108d80a8fda47825a386cdcac1d09a100404de8b9481856910245c0d588ac8109390f3d)
(k 9 15 0x528445e038e802d586a81317b1bcad07829781598bd82a038dc143115e0e0a151d030bade00c7414be145580ded4a26816051c978064bc1c142a063a7b4203a08cbc142c4309abb784e33c063a110b08c752b9da5a682b4b12c05090640bce84a6889bcb83a9d80a132c4b1093b04c3cd40f816f132ea5c8740c7105d1e96270d4148c1c0ad2c6a0aec60404a188d68560958937c23d0337470244b4d12c47351d4240b25a6f38620ea23d50aa6aac5f314b0142b4b016ac626af60e4be3b3508e5335270394d570385893351341ea61aa38760aaf85ded2cbd568542e2b9d816862b81c241acd81c12e20a06da521b89c2b0d42446ca0d91e0415119490265195b41ba709aad8123c0b99130d31eb715a75e739653d01dad269e9028e2b92db4a71c0c46cdb461b994dabe1355b020b8988f69034576eca7a4084e141a9ce07d5a5b695a4d3d0972e25b6c294bd87a4b91ca11bbb057429601cd237e1136b9e12e69c6c0d91f85b4e41500b723d1b02a9a02838ec2812c15b5ec851e8142a3a00e1d9bea824d4b107c0a3948180e172413935470e41cadab8320305c349e9dba82e460e0a11c1c09016b41e820540b5a1ca143d6e0403906143aa09e805071b0b2f01))))
(br 148
(br 97
(k 8 13 0x5336530063201d4ef60787efc05b291e1b1f515f01d4e0b010645f8c8f83c84f40ac1d4e060a6a35ae2430e75a039cc0c9a162d8535b0d3587898a31932862144d44413a7108820066dcc2eb4598c54c215b4d1dc420129c4c52063796c126b0642c420080e9c270a462322096c34d6221eaa1b8b62092e855c323280cac1e078e6061b96c0f41bb16c037b2b41e82aa2b8ad2c04069b94c435b25a698a5506c42be00d54ac510187a850780d540424545b3d93407aa9a81be6d757c1909c3d540d858087ec1e826193511c041c14aa805cc115487a0f5100adf580f551751e1ea8af84c151442c0504011482cca02e18b64d00c0454010f4b23)
(br 89
(k 8 14 0x2c06bbcd8c7315326c09531131419070588424f141c4226c1c8216ee0382c42621ace451358b91e01012a26b17070bc851c291a80d090f0642c446b0482e220b03c362097d381b8246d7c0d1edacbc8414f41abd80a350090c0506af6a600a3d1839be311390c0d0c8821e6a221395c35008c858530514cc40f432103412530246c0c9a88d3aa8e2530642e71070042983818586a010d54c350085e3571074702c44a729e4c4e8d42c2fa74123c17af9ac5c1c148c019095c17a092c8c11d08bc191b6721723071bbd81917a0878962f90c437b10d4c1c29869ba696207aa94e423d85ccb3d90e28ba304a336f6068daf82e412f0915)
(br 153
(k 8 14 0xc4862486f3991828e662160bf5a0f11ad81a0b849b816922a0620788b786862ae01eee31530580d6f11130843737889e8ae2b15c56020f150730b0503d396f110f41cb996c04548d4415bd826de028c4d40509056353704c05079a90dbc4400829366a02a4832236f0b0ae2b010780bbb9940456122a378c41e42aa1080c1e0d01eaa12230feaa2a9b8881e0100c24569c2d8794e02350534711ca6221a5711b7862010945)
(k 9 15 0x108120aa205f4e0a521445216a7130540b98a2853050598222a70b6221e028062a12aa05814622d8a8081615012628a0460a162680217091529052460bc24569e861421058bcb60048a0e2105bb8b6624d8bc12594056c061ed5c56194048c2f095115024de14856aaf65d82c2b7b01c1e65859acd841512f1540908ded456c4428d287255228880b82855441183c06ab825f80c151bc2c6aa201b70557e7323d9aaa0245671051941e23150d44544e66c03854399b010219b0501c5422a25e39844016dc04bc08b79760297db80f110a9ca8adf4807011088a01cbc06021609a160205a8bb8426200e02008e272a2462b05e09512102723048bca4034e0a1780c1314d384d01824562356f78779cb2af808099956c6509a0d6824561c8bf655f235115a13d18e035306a32aa63c353d230708c861e878881e091507a0605dac8c860927bcda3014860605d5252359e9626b0523070e512a908ca42f08c569609e115ab6033d150101e010d03c02d6090444c019581701091504c0f390722a020141c2252466180a030148c1c0d4e43c440297908012308c11e2b29582454f5441c8c5ec31031bd447b2885148d1818de289a80a023d230706e6a0acd50c6f0d504b61e221583c1928ca2032b0dcb6f60205c343d2880e0656122a1883c85542e94c4c86219a83c1203809220249c5c02213d4547))))
(br 143
(br 97
(k 8 12 0x2366068070b034dc6c3a063887a550a62366ca549ec371549c55431129044059d8e82107118546c0389c230641c2ebc0c8384e46150df108c0e14854dc119485b88187ec348742c1904e0b85010703c2a1a046cc55036502c058e8060f5e0449c86a600b138887d580e1a858220727035529df1946514ca4448f109e8061968c44650185886422cc76ca0eaa1a4171e55133104c81c6c3b0ab709c56a65b94c340c3dafadca6ca08807d5888741109c0d4d540f00c2c8c01af807030115294b)
(k 9 16 0x151b0fed234838361dcd6234be50b0a9ea487a54bf8369c8f5a4bf0b31130622fe8c546c312fb68161501cda157b1a41615bf3d6510a01da4496a859e896db7a2187a16ee2b8740e1ea489209069b952e1074f52c540c4b124860e25b682c43088fe4c9eb2876430442c4cc514151089b030b054150118ebf65310110dc18500c01846dc0300c45242c01878ca03312102c0d37153d9704e0e21124ca130b1941a12c349b653d11056ca1a5949216069b8a815130547f348f44434072fc06162102c6e2a0e68c7a22ca623601a0e06084560e18b4b28b73d0f44c18df80d942c0d26c060d21e1a227a045941a131941cc49db55401c2c96ee2a47a962a2a854c412c47447114caa860e089187b17c86066e2a1a054dc03bb8542216078ee4b888581a23154b490461608876620548d2c4e3b85462160e0be2a1a6e03454312709651f099019e8584b3d1502e4b8b1d8c44b31c7f033b00cc42c0e868ae1608caf8e7b0ca0206962a1da644b10d321a09272ac537f4c858320567424dc1d4e86a9d069383b24dd8586e692ad542e967a232e058c4432a49c1b92ece5c4421824dc1ee5d7d2c547c532b8435307034621ef5455310701c970d112714c1d83cd3aa069acd2553101abe34808abd8aa079a4d42327114b6d29))
(br 153
(br 93
(k 9 16 0x26430048692038843b0384de41d9a44c8622ae328576579116f64581916a28e064468e0d085b97923c583876690d33e3a88c339621c5a38d2430d1100c1a11a7351bc75068196eca490da755b81815396501b4e9202124548b0c42a0f657b0e95a58862b1e4d415215e46f43158de1d1ac981831010e8d41118b78986f0e89857119c808ac1901cac73791bc44d5940c8ac55242c0b1e43108d2f740429838e9ae34886698b070901c07538e616f23981c44732d81a656d0cada26073135270217b15a58121a026c400d180dfc6c8589b78061309ce20301d940b138f0d42623ee43eca320e8ca6a573e24815037f0261632e68c88e790a868437b0e8326a560850c589dc0cca2a13166e2b83a35079588c150248410c84dc431583bd81e751580f2b11b8a8a38510f8e94e07944e2da6a1dc1e7f0af1848683f8089c8b2b070042b7b37b98566e188bb43158a8486a27479d4563701c42218ac6e2a128e1d90c566f08c7457159a87615099322cde079a8a7231d0da1e15090d46e15db42a121b7e034462bdf02a7afe01d5c5662e23d8a2a6049c8f63537862c10947085827b12063f92c2aa707a0651398a2032580ee84703ecb78210aa9c0c0773094905)
(br 98
(k 7 12 0x3d0724c3b478e22f019e838280527c0a7a0e2202c967a2a3e0ec4b3d070fe4b3d0f4070b2f0167a060a1fc2c3d0f5952c5404272584b0f05888022f8059425b28ca720e594042c5402d5a72e21c82a02060aa20a2e20381828e607271442764c1ce60613006514e839cd942c0083b010a839cc0c618f4ecb75f654b79)
(k 9 15 0x12c6e0701e4c0b2f0246e4b05a48963a80c6501b483a3e1d8051422b8a88381da29b90a380189c5d1439a48750b1fe9cbc0b36816a71d03011245e01cbc2c0d01b68062fa71ec0600c720e5e422483721034b1f1fc2e142ea5e490b02eb71c4e435b4068fee203972f8de3a839790a8828370e8242f478120717194e43f601872ca963e0b8846d1adb8178282dfc1ab2b69ca8888a2390b82c011c5441c6f0d2de220b1143e05a883e28025780514329ca8b68c503264068a0282d4484c45bc888f01c847dc4258098a420616e76225b85946033a8515f1f07657900b06b788932173fa2804071b8ea160384f8a8e378dc1e430d4756f0b115102c6e5d04453267144c83d381853a305a8c8bc85715a8832bca99d9a445064ec070baaef2d2158ec016927c51ec19069a81a6eda5f9cc732468de46d51074dea3002a2da8a1662260067a1780c0464012b03ee22c50c5fa73c8040c241ca88847f00efe5e020f8017306863260612ae008010d004daae142498b0680958181a03f42753d0bd7539015715b2a5851750f809d8ba80a322b0f0f2061f1d00e497f1d465571fcbce42e2b8ac2b4915d952c042c0f88464190a372028f868e81a190110c3b818b821806ec0c1f7105093715)))
(br 158
(br 98
(k 8 12 0x4785c322fdf3f8328f9c9a232c79484c55428f43e2ee22f48e021f3c9d811c045ccb9a3b0ac4901154b0531e158985d160043e193cc99d9388249368023e194525105e72491d3d21462b6cf684da022a0740c530a606291d93074130a63e7595e42c7b07d746a1aa38010c85435719303e6a8e0615e3a6d2393ec5d074acb1479ab89481d399451c3e2883a3e1692074a4e9010043fee8644e528e018e4358ba387517c5684045f1ca3c4ea27a0b95217270c83d0e87ecec539d91e013902aa7a13d411f2f05)
(k 9 16 0x2704e02d2005a47746122a351474291e28b280e8d6a50cd20b9979b9057264300435796907602298bcd42dd4368583d476911cee271b42c86a22b89c013b2188f6500b481d49a985bc82e3d368da020e94de69c0c711d90d0a16cd4f44c85e0d51711d90d1c3b219b802219a9390a0e9e9b41e8e8a6da62168a058248bc847c6479289582f571e4211f1915bd875019487aa2289d43d037917c8602978ae193d1f1d0ae5e370ad2c853cdc889429783b893285852654b75124570c978dc1e464742c9606020f8ba061b574112ed89488e92122a1e80d7953054428e0c81534bd89995b4378246b7b089451c3509842cadb460e822518136f00c4a8a38a3310a4a3316507615e6e435d3874a728884a71085474f4b70de3500dc9481204dbc6a096b5304c2a04dad4cdf0a948ebc8f6350ac4e328d6093b35df0137b1ce080aa2359eca3221ad4de68c2b048a8de092147043158d7169d371ac15ec0dc3544476b3514c35471384b6818061300cca7a1a83a0d41276065127074120a8e1484c049887594292394c3a06f258944f6289a85b27096d7500a3206474122a188761286538249c650227204a9c0c62764899464d412d1c0b53e3a480ebbd38180b7765011f55))
(k 9 16 0x53884ec861e69c4c791e4696527c698b209751c4479a7350f4de1ec540449148482206d389357073ad0794848320f0aea2fe1ada6a0a2d86d53ad844147911c09056d1ccf205a723c9f028c889a9381211044f2513500509491b2de2258886a26b5a048449253844d75c492383551910446ada14bcdc8de490e8f26a1bc446b1e108541709c888e050abf868226d2b03024923523c32220e824547cdc8f0c8ac0a07d24041e44c45bc0f398da58bc81a4c79274322b2b88b28ea2b2ba49a9b2148c83e8201806391f370a203c57037f3d9723c32571f491d0b0771607ce822477f004298f07c22a703452da7214a981a3f9cc0c6d2955050925b0f16c920a4f8e62905352706d033507454410d475e43c8a4d46f2f07d2444730dafe732902adfc4f2f96753d0fa485200944f4411f2f050b23012e2291241b4f402caae0083cad2c5715dd4292887851491d0a492158513d5725b280858050a8684c211de9c2a538549b4285f49e8a22103c7a85a712451290f44c2c4b12401130b77096421484c7a16620d41ee237a9c21539ea494e520a2580202b980a010ea4858acb805510a8de4b2147144622104e9c4b152fca23285336e616f20ac2c2719473290b0a52c04710048652328022b294b7b1fc57291384b6aa835270da1e96144d44f9a939165301e52016d4b47004732904b65010b15092325f9cc3c49010aae2a2368daf6059b54447005b5cca414350a46a0a2d939165353a597e09a88ca29730b7923a5))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch78 : ClosedState 0 238 (0x80040806010000000000000000000000000, 0x20124b3398400000000000000000000000000) :=
(br 123
(k 9 16 0x2a8546e1ec6aaa0a156143f0a844e4520bc2c1511928522e178fd5414742f2040a7e014a4014bc3c7c0148d6497014fd545208c141e3e76de0c85e088984a0297864e564046165c08814b219850bc32727eaa08948e85b05019052f1f355d0d4ae1f15c94b612a04fc0501575050fc3e0e16812f07aae25852570bd5094254b01c260fce4bc2ddc290955c179f858a85e179c875039794828e812ba9f8253f164051f2f3914ae85725cb86a4b0fd74691e8fdfc4b1303ea82600d5c961e038dd0ddc2f0506e063d0720636409f8a8680814e5c3adeae4c83e0e050ec7f0f0aa58de6e1a08822ae378ea6f5b00c360e9f87c1c14bc1b2b83e221d83c57154b1bc026e334ce36750741d1b0d0822a00865fd5c14942183c340f16c341401808827a0fc04347b571581210f4350d54c7c1ca8404fc350688c0783a07220396cf40b038941a7fab7a00e0b75130dc414b251ec69038e86bb805e4c4a320d49437441f0b61b0ec787e1719930701cb60d8101ac983818a44a460a01ca4370386a4bb201ca43f2dc08760f02928c8520793e6a2a8292918b63501c7434449c03044bc52690ec1fd50345e69113500e9781d086c108ee2ee23b844ec7c1c1501f0e9a8023726060087c2a1a2b96c1f07290505c35037260e0603a061f072903611d70386938035300a3eba07d4c44295b014150d1b3707cb61b084aa013f03c1f2107c1e2e220fc8553034bd0407c6cdc659c9fae8363f01158109)
(br 148
(k 9 14 0x11e0f2723c6a0f13aa8129387908412f23c167ebf0fd2404190d45e8a07873351143c5c9c8c7b10d4c212f6b0b62d97878b62f3d14c412f1f0dc6c341b0fc36be270f83e5b0d8365d3f010a40200cf43c3f0d87f3e68b78caa8486a17878d603c86de1a42034bd14230320f251b01c825e2d87246f61054c366a4e1543c079786c7e1a1a83c8d740bcf43c5d0d8bc2e078f90848887a0f03d74208bf7d893d00c5d2f0f212b4060c80c1c1fc847f0d072e9f806570686e255d1b0107e1b5f3141b5f1906c1f5d0ba36be4207ebebaaa03d9f552b45d043f5d2f0bc018ae217f072e9f8065d1b01091501b1e0f02a9912cccf4253500c3c6c09c0c3c6f1b1bcf6b6fa1a9321eba139f4275917c7a0f0a6be122a4204e063e976a43c2a8602a7a2621424b72d97e364dafa3eac642d938231e430240c3c0f59551ec03b71981eb63e891097b018d825bde980b109548205a5bd83819335d3f0179)
(br 153
(br 160
(k 8 14 0x751148c122b88c45003724e008324e420c88c741c01c9c02326e074f2aa1b8420e021210e84558b004576f1aa28020cbd8d5b4191180e237b1a938ea0b8c88a272a918e87a15004760f0aaa84c98183a07c1e153faa848350486a09b70746a09396d0a63a093703012da221a10914450543404152a89d7f0a808488a093f4907cb23b8083c7f0a87b1ab689c3aaa224017f7b211907460917441d150863a2480bf8186a221a284548a1ec022a420d03c02356d570ab0f7903b5632464a008ae42008d4340aba855751183846de3a2d81a4a750641d0f805d41c4523272f)
(k 9 14 0x6e37858db1e01c9c6f01c04dc6f3f81c26163204c04f601e26da160ec868a228864abadeae1782f69070bc9c8b37091245e12226ae3745086ae4b1d42c751b843576f255d0930b128030b13016d04c2cce8780e12ba8ea075501eea26024e179742f571a5262f271b8493f41d01a074f64aae2712248345725211244a9d22d3a1a142da06285b40d772e92ab8083a08cae00ba81b68f61d0643b09abb6c98bc01490b001c9242320d0312808498c818b9030d128e877170937150d2960b02c8a05aeb781c955b40e4e0d296751adc94dbc3402c75bcbc2eaa8760f210350c150ed540f0a90a58326e07434439d2725110275955054860590c4b1501016da008841edc27219554c2a938aadefa2c8556e0abe90c091f404090f15c122aab26060649d459a8ba2280ebc1a5f40e4d5e442ec98036d1ff588a7503a060f22161f87eea499a8754ec9839380fcb00ed24e058eed28b1a675d43d2f5641e461dcba762ed79324581c9aba58985cbe94c7d8b070fa26ae00903158b370041d01cd44c03dc4d4120780626d2aa4e0a8030f5507434e795dbc4c3f1f40c052c34018c8062609b8846c304c0c3c0cdd6c4460c866ea6b84c34473e2aa246649a246626ae76430540f550541e265884c50ab8a80a582308e7d2c03089a80f550041e273a4e378de320d372579))
(br 158
(k 9 17 0x9cf22286a123c93a980b01016f6aada1a89c867d10c79351e49d54151b43e72023a08c9cba430463a3a88c271d81b6aa87a1d4062ada02521f4748a5d264064508d05e434ba88d2c4334938ba229e9e4a62a801d8ba91405b41900514463a16262e88a6d0482c6b4787e46095d5f1a8124e4307cda1a9383b5979550863a6d0d48a090148a4e43533e8f21f9e5a41d02c96da2a020fc6a1d2704e3a120d4ec020e82455e40e858d40505bdb6aa8184e19d14123393a986d1fb3855748608c742709c24fc0eba8fdb55401b68967f1e814fc1edd405bd81b68127e2a02523e9741ebe975145d11645e40f6afa63511446a63a008f63dbaaab6879451fae858350597469002790b9d8f75016f2464e0d6db16962726119147d3d115e4711d90c7c1180454d296004863e0090d14dcbb0b88a231ac990cd24e2d88aa600a5cf83cb7ae83e7d1d174fc0a808ee1500de422aa5d6d8b0d01d030ea030100c75540e81be9e8298eaa9f4023e920e95d0a119e80bac95614033d012e24f95cec0d431f7708a2c8ed0876431f1113a7e3b8f83e420593f01d5450fc8a34cfc3eee108a129cf8c8a8e8583e3f07ed6338173d2319cfc55008f8c8e846154740eac809f8118e9d8647d740470a1f1d5911e3ece4300a283a8e9e83d7b17482022a96474fc5d064d6751d208f908282a8e8261416476691d75119e80910c75dc43111f0047a090863a0102cf412ee119d03e55751541f67190a1171d2305272f)
(br 163
(k 9 13 0x59028540c0e91412d64982a1a6e0a90c96141ac960625157910c6b3b83a2a262c90c260864b7f2f0a098946f129984305293f1ec12da0e894592104b12dfac89bcae80dc7454f40e8dc55e5f4019e81e0b7700c253f050424b5b818965d079283f4b0cd744de4290fcda10b5818571edac849404dd83581cb9e4da1a12ae9b8031492474099ddac5c492107e52ba163687e1d815b55c3db681d250680642ee12aeb5a58a808371296d7409d64077a151d0fe24d689425032d80801138180103770045474f415166fc12acb980b00c155c6a0480524030a801032fc062a923a7a0c825350e93806130b2e0040c058c816022713074029213928ae0e85249010b150490997124497701012013899ca57414fc0d01827030f0082b85bf8029652024270f02c040c0f12c0494008589bb857358f6ea16049b8a8030104852ba0a4297f6b034216b4b24c664af60ada09d6423055c434271a8246b0f12cfa02358d61601af6d6962a060e6164b59085730b0d657930fcd6d2734b031307ede1390cea3716406a601be8e86e7335257955)
(k 9 15 0x113c822792e9289f35270e4ba160e414392e8586a0527170022943086ba01905e44c5d0880f03007224113793507eba2ebb8ba222acab0187a9bc928f221008641a23248210abd84914bf84ab81e3d8686429090324a466a0a248bade0324aba3c80afe128a868e8322c84a32f26a0285452490937026230d08c141e474dd745d111cc537925cda14e2c94440911829a938f28f1186a570e8391d1b55e4c0c0114c672213874f45d3f0046a1c8e95db4af29bc898031d0465c0e9381e0a80ae9f85d3f054740ada5207e2b81cb808971d2bc03970121490b550090342a983e6d5d04e09850247c3d04c0a15850f8e86a5d0d4ee151d6d550aeee0de491d2122858de2507d748a4b87c1d3d210504a3a4e5e0033517911f8352704842273d06a4e091fa99c83f47b78723a089a825740b03e425d6f17c29970983d3694938e813044f43b1f2707c641102b69a8920d49c0a152909559b67))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch85 : ClosedState 0 238 (0x80040804012000000000000000000000000, 0x20124b339a400000000000000000000000000) :=
(br 93
(br 137
(k 9 14 0x3c2aca7a01e7a26a22683c028dc6c540c044e6ea138543dc41b089287a020388c23250998f682fb28c8ca1e07805d683cf44d4413011c427651c41a8249a4eca13a310988350d41fac370de6cab1b8262c6c3b07a6a26358786e0b1527c81db80f7104432588780a2a4a0ec8c0a86e824bbf130931bbf06cfc940407b88051b255100b4d7702cf41e094961b9302c7a0e06c9c246e04caf49bb8d81dcc0410c749a0115838d6e6359b83637091503850e24483d95ec06c0e6e099942c09a582f3decc40d416270f08cc5c41ac143c945f4489a881dcf9d407234b11231350b013266e06c7437449a8469a098b074120702d35ac0d4cdf0557c58b98443c8f03eac55bd8fc4b3d81dce147b5f010fcab7b3986905bda68768f2f83988160ac2c4b26731ecba6e0bb26733f0c44a8609a511e2f8a8bf415bd88839562bc2c4e0e094d0329)
(br 153
(k 9 15 0x811b93e5740b78134b4d144d493094252b4b09313516f0ac6a6f0ac14dc74570fc060a3703e04243f08d4427534127e1a8949aa3e64e1d9943b03288e215bb8ed642b4088cc4049f8c837510dcecd227160ec040d4d0fa530d4e8127d8b6f1a409930e286349dc5938760de76072601a382871018e806120022b1d47069b91696098ecfa09876023a32848fa530ee2c35bc15c99a43b04da62c71158293d1838ab0f01f46621a80ff23b7847352589136dc03efc031321b7896258349c6e9a458d2070d1cc6f0215a5c814725350320328a380e1a378e60a37251d850969a1d90dbc0f6c8d48613e1a4b274d0eca3310144e3212d026593f98792d586a13218ba378e84e6a4b120684eca1892c4da4d911d0225190746a2526959ba98881e812244c1588d643b1a47703b98dc041e060384486159b898de73818500235195349c4d1bc5db85918b28a22608c1149958e8bfc01d888d020dc7465352689c5a9858e60315c1aa2214e606258680a372502d0216d5d2cab3992ee808061580c26650b064dc45ab8ae0445aba5bd81a2b16cd2ae019942c6e9a2b82c00864892b2505064dc7421d89dcae22c0cdc572fc06be01808ae0424543712a04018a81e07a9928de09815f03c4581db8090f7d011d4121902c4a810f2700c471120a4aea2262d024092ab8de3703c316f810d0371503094321)
(k 9 15 0x694d0049a090700f138ac26044b40824d29a1a53444012044e9a00864d2270907a30a6ba14b98ca48898a5a4032147bb713328f65d02602d27329a50041c14b4a680243118ac27a3810b01cd24d204240f1a5342f8ae04240c5d148948b039352c03006d2521600ca4092e8820939bdc2c0808a87d0301c34a526928b20f1641ce60a8061e1302421285d25210586e2c4462ec7d58375d1281888021dac8ae23030b29094696b12c1a93129b8a6258d21a253715034533e9290882311a46e53030b20306ad68637851ad4c4cca3586b031fc9806d2019b9485d2814b4858160a82e141f859565580da46e22532e189640d128a49759188891637b5818461303c279604e062509d7aca8a9a685191cc5c4591310c1acf8051543030173e1f82a0687260295e6a1bbda384e370d8511c24e1446163708613516f17f8a24d11816373781b5a98be4797c76021dac91e3b0ee8cc48f06346df3b2c4540ca4091f88df41c744d408244b09c13027e01302ee408791e7112c3c4d44051cc9c7e13a684e138291800604fd7c3d948e862011fbe846d609ddc26a3460e09d4cab1eecca40e10dee04188dc03eaca52e5c32a5826810d034cf4fc093a9a68880f290047e07e02529a96528510d4d37013513d078f60255804a29a00944260454533e82a070d062010f0554401268ae6b0f4381215b)))
(br 87
(k 9 17 0x384a0723095348f02c2a334b05484bb025288c4b4d6d0ba2ba58a83b288da0703230dc543423156334b1b8a928018a9b8424a11854fe046c40c880981215b9026605a04812f99ae8253505a3c152105446bada22c9116484fca36e0541621810980b13910146e6d1092f68918111e91a32457cfca304e45cccc6e6c0552e944b05a680b230358ae2e952c548f0d2164083a5a6bd8338105433239b016332302c5695744d14a2fa6bd80601d2ae8a835272bc2c26bda580b9b00c7f4aba46da52084a91d9186e2a4a0955c07910952c0705ae89824f141d646b1dd63262a078548c0a922590bbf174fc4b01e440c4c211560601af8a9284b02c0f222cae898420d8dc4d0da58a92f6d082e9186e0374c6e962a060790c5d231746e2a4a12a3c7712a58d21505ae898864706823130d6270651e230beb166440ebc1b8988621c99161ab2ba0e01c9c96258194437015d08dc94552c172e9a4880ca8c1d644783918ba39a58dc540c258188b030d394dc4c1cd2c6e2a4a370a1284c421509415371b0368e07c7f161a0efa268061b9a6374ba525d34540509c171e054ac9a9652ae91948e807368cc4c151180e9a52118962a0648c2a660790c08295d04e4b131b08534272583815330cc8433108dc09f90213056141b05605f54409c1c4d0212c4d026600e6d8f2329735b)
(br 135
(k 7 14 0x6ea68625974a6260dc0c4a422304c6e2a3a01a2322898b2860988c9c0d371d04889c96a2268a1591ad8384619854232b109e8a2431087c08d20181ea2a6459a8516f051938b3708c8a0e3a039125b0c496a6de1a8741d16c3a0e536f9301a45abb7b4e2834b79f944cc00cdc745429975038a154300e1d049381d07199b958511d2d81e435904a6e8115211b)
(br 147
(k 8 14 0x9444163642824614746b5371930fc4cc98eacca41a0e810a4018344abe3a2a06c3a4a8117c40af8785f030dc947454845b04a36070950c740701d02866a1acbeea0317c7454290d4591d3b0543f0194af9195866710cda411b691236165296c298ce4c2273e642c8636499a4811d46c2e3dbc17c2c05afb6d28963aa74ae1636128467f021e1188a0e1a41db4d45486e2a24dac7e372f85d280318d094c2b34938dc2be98ae2be994e4c2c1c498392c0334845bc2314c1c2c0b00c0b458b371b1d13)
(k 9 15 0x204fc254320412d28e84a9a134dc242589ad6062680613020e9349484a540825a51d08302124d2b151942a47988a57b019491865350dcb6311284a37046f6da974a0d49c11858e88a1a0e1c4171e2d87c091e0999f0d158a99e810b4b10c6e4a9a262dadc763325c9927102b66642044d41b86e4a223a0243b0d070241a25530742c068383a1681c54301a25970160f0327024253b01a190ac8513310ca2c359059289adb8ce8c08ac8ad59511ec0d45b78b203289ad1a98b23f28d445107144cd6c1d92c4e1d894de7c071d4072669c53640307064566e1642837030dd454e8c744c914786746198d20b5911ede129a84a9b46a61e9bcd2258914c669947ad8135905624155b026de352689c4d0d16403150953430bb59ed0331e661284b377b1a8262427204962a3d99ad958662c84a7e1288f6806252044bda338928466b6207144d04a18254d275321b3003128e9340e3320a06122a186512530d3251813d0098b0315c1a09811120a0e9b928a9080641cda2885b28a2667a328ca3331230950205a044aa6094ca7a962a5616cd4071b82d03d619928ca289ec071bee8582bbd82d44ce44331ec19c88c7742e3c058dc6a8f0781944510dc8a510b144ce4405d18ccc4371266a0f270a33e336f25530a20f5303456571d83db4511d9982bb30daca03d95d41d93570b2cc1d1453434b32b0ecf65b57154b135f1b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch92 : ClosedState 0 238 (0x80040804010000000000000000000000000, 0x20124b339a402000000000000000000000000) :=
(br 137
(br 93
(br 132
(k 9 17 0xba120e4b08c95e314c0c29733506a4b03874ce079e8132606478ec268d57c531d01d445c1e1a1a42403432943bbe07c892c091180e370481846092da8ca9481d4983c0c332186a1d0313074530e9a803af0700e072a3a88c569653ab7a2580283268247a361d44c09651283474498592c1915826741a0583f280e1b0740e17d2268241b1d0249a3a894779c8b3f01dccec4b0681d6ddc4d074d406ca974fc0481d344b1ba0c12ba1b825621d07962766a0608c9a3483e54d45688c1f2ab6a28e1d90c1d2b0d4241b0a6694d4b024328f23c12193b35d71a4499d46c743a8641a3606a3c332a6a256acd29a26478b61b1d064d41b5ba688628b484866af0d866b7953d07134cf4b16cd44d1cc666a760f1942c8cc44d9166e3622d2c2334427560c44da43422c36dc1d34104b61e430a4333e1b0601d1c4a8f13a1d9f1927c8c34a681c5ccf80f16361a6a220d421d8bab8807ca9c544350481a39060911812a6a508cba0e08c12060488d4654a41b1a88c0f126373e0f83dc60c346e93675498e8d89b49869a86a33232505)
(br 140
(k 9 16 0x431105c17158c8680d349a8d20226338d262388723498b2822539a3286513691cc22531e048042100825fc0169510f611255451c23bd8d44c35014231e3fa894ebd182689338c4292392a0a1a92c95471ac950d058f21bd818bf9c483173486802350e89809310ab2df8621889994350094b98361946c741b3541888420100a5212255062e239dc06140d5286e2546e44e9883dce8893a6a0510c7b09a512ca32a0a8f6635e520ae2d3aca12c0a015ae952af61114c963512c6b2aa28e0a92a830275f8c690a8191ac5e0c3a0b7e0a9a4864aa3869d72e94ad60af620cee866920c262a20c5cd20aa21b5a1060a150d3284b12e540e8e0a9dc4b472541783050d01a0915657b20c6a4332888f86a0742ddc0e8d82c14291e8746a83110d4108eca50bcf4b03865710d43a173b1e06e0c7102c781d1a9891c2be220c14070ac58b868351d04f8a89804868e084d70107f82802533d8ed28473510c0af60e4990c2a0edc42e0b06d60d92c1a06ddc62478912c1a076502943470f5dc048f10eb40b0050ec4d42180c19581a02c181b4a0543497529b72a0aba4188f2a6a0562c0d051b0903)
(br 144
(k 9 15 0xc41e1a8a6f71206aeb12188f9d8023501fa43b671346a3d8d49a07b70d54cc40390d4c95671d0021510db9e86214e2e243b96f622a022f90d2a358feae6a1fe940e21bb9622a037a03ad64aabde8fe073103b622a7726063d83901d7a54d47a3d80e953500f040e81b38067b7a0099c7a1d87a51010f5ec3d4d0968bf1358ee783a3b0974a1b03836073d6abdc9bb876191ec6a4d135ac119a86476bc191dc98ad0c87e43b939f1fd4633bd0ed0cc489568643987e41e06430a6757b2f404323583aae77262a2601dec3d916a73695039a8268763c4c09af73b1e19350665401dece43309a077b398f1340e06577a0744c0e1ec4c0eea0744c0e320041c07f480c4d5ddc038c826075717afe3480c4c574f839593a388ee7c8cc40713401e91dab9d274874133d7b2b1565065077b14cd457039460f9100e568615c3a3d9acd843158d40c1c258fe5c3f2581ded34498ea0e337b1fc0e072bab7a0e83a24cacd61311bdd2811a5bd823030fe56237b1d951941c01d78d6f625874ae0795008ca469a6201c043b570edac7b069bfefbdb2958a8757b10c35bd97406940e950529)
(br 156
(k 9 16 0xd62b83038ea2b9505c6b15bb81d313b1cc3c00b595c012b15394313b0a803120a86a760e8e33415808ac58d657bd1acbd18854951d573b93030ec0ed5e4c546b1595da4690783d8a8183e24690a8082a47ad02aae773e1d8032b0ecb6ae1e03cac1dc9ab8ade82a0f135a4444c5e83e0103cfe68ee761eb488fdb7503cc10ec1e7a1d98cf9183a00d28021d1b26ab81e022f65b0fc10261d6900626230f3d07f6907bd988be7504e74b62a56ca028548e0ab3895530d91d44010d6577715c46627600877011b4a82805570ec42016b158af380f0a884147718a0c15033b03b4a05462769ad62c46276466697e030f0a95cf83a8adec6c753da6889285b7b03c7b8900c283683268020895bd9c84d3dca86256a60220ef602c180f1c888c5345f20099e050381f2af60b8a2020795c1a38772bc18229a5b22dd47715cec57224be561e135fc8f1369cf294971b4a829e8534d1343628a9898f65113436720234839afd33a94cac15c3c261595c56147228a9ca8e86869351fcab0f00a7e4711c2a057b010aefe2b894ccec0760f470abd80802075f066580ad64180a027b0ad74fe9415098ad061f91c1ac574dec04533a88cd41c650443c7f03844072b804c4ec6515dfc0e3d808a81a651d82a02d29a1a875c62f8462b7f0781a760680a479a08c67aa1aa38760f3102c7bd8761515cca0a80c98760e0616c8e1e1fc1f265b05519529)
(k 9 17 0x88110d06c110db7071fc9306db829129da9ab82e712f45347089d82b8adfca50c00c5cb12b38895ec29068ce29533b156b0a44a710d6091738c98521acae0393bd1ad1c2912889d8a2238086b2b9d94a19a8076b1ac7435878ee0c3b3595cd43a8e9748b1d9a83ba50a62e0e1d02e8b1d839ab585d8306cd55c03cd76c0565d74971b57090300bc182544835d05c0925c86e34a2183bdb58f603c25447b08d45c4118380e12066a8e4a8d2892f8d21e511eeb9b60787aa2d2fe0c85e0c8f3f82f124a86c240c7f3ce0c46e204926331702e063fb88e2178304d2b5853950266c0f54404950db5cd418a478c9b4aa880c25fc091500c190243e44826bbfc1ab86819825ec175d1fd4cd49100651537f570513984a9822245443949b9a98d70d03cd37f4f9a425ecd66c04a9806ba00471437b1a425ae941f91d4cba0e01a2304bd812061182544d40900453090306a097f0243d455e54a400ab81e4b9e90a291980b585711bf8eb126e8081e011e926337511bd80d770350c746cd737c89008bf5fc535717c020f0e8c88c6bbd9ae6ba6c11cb49bf8936b97effc611190d13ed79b570cc8c6c3b2b4023db8fcdfcae216fc64192395352505)))))
(br 85
(br 123
(k 8 13 0x490c5725877541bae92d1c5725897962a13aa50ed7d68154b05918533514c3a964a02a94912fcd936cfc64182483048759c3fa184e1da594a1d0b31174968e0592c54071f9c0dd6c29c980e16053508c56098ef3c2bb1047aa0988cc40a118ac557d2ccc2d88e6a4e1a9b83a070b1461d82f9d226203e451c2a9608d2c1405ec4c8766e6a14c1d329a478ec33060d49c353717414240595d0c039746a4e3725a3816570af5ab14b1505cba43048280906075db060dc97055d093b0463a2e0ed4c1914cee0c02a984876051d39670301a57710782c83078484e0b4301183ad9264185c3cd49c0d012e26a6e07a5a382304b22fe6a14dfc240d1186a12488255e0c05bf83c04911c8aea686170551)
(k 9 15 0x570ed2c4507c78308c352b8542880dc4160e6c053d9068609a502c96310aa681f0726c00ad60e359b9d86a5f48848fc18be0b01a6a6f8c41c9c969a0a88c3d80ebc352bcdc184e99048437f23a8a68464d0249a7e12c9c4b1d958184d4702a8b3a99c94a4506e122a4da94724600a113513a28072b88cd8e60c01844e43b01c9c240ae2c0a7e110d43b2b4c80a9d95819cc1b3ae8d2311d40603fdf6b158245c3f4b7b136063f5d1ac161fa583f12a180c0d04e984bc701abaed28a81e528a85b0f2714a077b2e8283a0507e733102d295e0e16460acae254301c7b0561a8baf6b1ed5e6a126d74aba0bb0c1e05daced2d1c37c5decae3700c4a375d01dc58b895ac56574b1512c358bbd94aba0b060159b1d038592c270542c96060fc2c972e1a81c238c41c9c1d71c1c2c069ac2623312758e3f154b7b4d01))
(br 89
(k 9 14 0x701c3a4b05808251444a420a32894e43100c4a0a02360489a0dc24049b92c34ca0f43a0a4a36be10c741210c740d034dc246c4b4d391500e33390957c0c4ec9c16128280918111d09c05092122431095d670342211d4d740d44eba034146e6c12d180a363a1f80aa20fca3224da0b889606208cc954ce49b0e81b1d050114c0d818a6258dc6c344b251502e4b1b036e2a626d4c9b0e3361de30182e1538a88d8682afc18ae271942c4992a58341b370046617404271b9081825bf0360a0b3f0dc0ce46728aa43b09414e68e6c3dbb8164b034dc5406bb81a65128ae380b770dc162a0b8ae1a1a9282cdaf84b4c878f63b0718f07a88462e0a6a4c9944a0d08e0e4e9a0d8d41b1a84347072710c3971054348e0a12096ae4a00ca26a3d8ed2d1c0d2595c540186aa28e0d05835395)
(k 9 16 0x2307015b2a5afa69360b9c426251d01d6c1c4143426255f8305f1307026255f8333017029a96edc6500a4a10b2d09061709486dd7c3f829a41e1fd7dc4ad130420a4a28cbe2a11653916c068941462be8a0440b3204a2e0a1288871128281a0292889c8eb38261cca272b61ec726205096ca2abe663612d1c0b25d280b571acd82a0981b8ab29ce38a11b8a818e8072708f0696735b02c960d42105ed19cd906911284615655f0734b02c1adcb80a02c1c18b2a5805399ba304b4a0980c1c328384b06723a0395b061391ad80b118cd4b156513506258a814957dec0b17c5f3b34839650b310940b5703a06251715d2c65211505c770d0842e1d475dc94146c04650fe4a1cb2af8060fc4c4a028540e14209f9c8e8653901a6e3aa5a15ed6c3928415b7132ad328950415028d9caf81a4149602178511c7512a09c8e821710989109c4ccaeb428509147351043405071d46ce56d440fc07321cb28724704a720aa23ace4882598858544c15a58ea2b0b651285f10a3c34055112cf63284d45d56cce54151ece4531c8253d210540183c4b425312c46440b2b9c898d82e838963626ad129980b7501825310ee4a0a15e060f0b131b1ac161ec946e3285908761d8165c6b7b4b1da06255d0caea26dec7b2ef68ba7b39030712c9315c0d21ed0240ea5ab9c818574b1bb2803570421a25ab82928d8a8086211028510dad0740b98d781811270292822095d076050328822095d096144149dd402938180a4a09444d427091b396789))))
(br 141
(br 89
(br 160
(k 9 14 0x4e104f48e420f49c02463584616150168b360585466aa0896b6f8f1e841182ab127b3642ce0e83a3a93858891d1507a4e6613924de0f59c285d474013d891992908d8209391866112986827dec348242d7022e914c301154460099d14ba22976339563dd46f6b0448c74ec331e83aaa12474a9248cd04046400ae87b0e48e767a6680a08753587ec67cd1adbc7484230854211a09e8321490dd4548b918e88a198c8aa5d8f6a10bb1750667a4da09180938382a6c95c175bf9dac8435a289c1915932442a249bc0f47b590cc8171d909744e661acec5f1910876211262e11c5fede323a1acec6b0e8c88574232707085072bc1d07d9190a607a9199182e9b0442e23cfc08682a3790843023783b5a0c188312a087a1911821aaf08f614119aa38340429d487e1aa08761907e11bcea8e14c1ca5742e8f4cc8141002835d072195)
(k 9 15 0x955c21670d85d04abca8b20c82554453291e424a84b8812228e8533e8ecf95cec0680a550c1c41a557495198d84257c1b5833049d858849dca9a8320b8488a6527c8410caa0c25c40d05c95c309430341204bb8350903d7d0d004669509779f3b074706c0995024b20e04c183a0967894ae043061a418732a12038ecf9d836954187821554a83b2286c181d0714c594dacd760c831741e54250c44064760e0233a28671bc6c84550d8e8213d254b202339643b005667c863a0eee19c46821b4a8881e06c3c8420838e8a85836830411288c186c343388c23361b0b0223a23c18240459c7402090460e44bb0b82c0b234123c129302e128611eeaee173a0e4e41824830852a1e41a1a380210a543c860b770996f0d04888214ac1824211e8044ab884bb9061744f8690b7a0c0bca84b8a4c9541a1a385d06b781b0605c34244794044431233471f82110ccd1c2ad61090c89150708ede109dc2215075d01a2307270d60d7703419831e8a81a2311410421e1c41e8e1183042177107841115114ca8170701b3fbe4294504419515097b082095310c847120c02860e039042c20878429505808a24ab883c25dc5d038328790c34468201c5c1e122203c19834110aba1c60c42174109155981))
(br 93
(br 132
(k 8 14 0x1502409083681104e60a160280a3602c081b05409087e3a8ea0a36161a4167a1048c143a88c141a44dd405059a63c05190ccf6440291a0ee83808161b17aea119e9b28e1587fca599d1b23551eedd4291e9f817292305071d07e1f99886043b218df3b16c771e0b8b33aeed20e12158925b128cc411286c44345b1988423022d844423316c22332b050ec021d9dd6405190783)
(k 9 18 0x32824662b90972231e838093517442164ec255e54418e8241b3307607c1ab9081d84abca8125d2e4747a0e8d83bb8121d0d676694780209433320c0ec346c0f8325210fa020ec057400a09743b0935950d4d711801c78f624033e1a3e80289b90340c2423146e42880ee67c237d1d074706a8e108b99f07086549111e246c341b038e92a0061e4325475d110463f070d654332986c1043c9654110ac1892830d936238d99a5404346f0a88975088d82b47ba842d7c99ec8e3f054768f7505c7646022c8530a14918c838823f0387e1287e0f0a499bc23072901951d001b58a87667060188c0e8c9f8386a104b61e321c8870a2901955d0e47a8907f01490df2eaf361f8ae4b2a379123306874946c03036f61d750f4fc1c0ed64060f1bc0efeae0328e976f6b8321050446a3f06b3a7a13a05073f01124490660aea579b07319bdba80ade364d81d04843d0f4652ec19d3053f07046de0734c0ce98320eee150e4320a7f2a0281c6c742c210a8443580b5a4a8786646028e02cd64234f840ac28ccf404fc351ac140148eb72a2096c443c20c18a8957125422153d104115b0f650df12050142a7a1be24823847a72b61e0a83e0c84254e4527e1accd2a0f0675a0f2d9f50d1c6b10a541432adadc5b0506c7afa2a021a02a320e029bd1c0c814cc426f07843060842a9539148cc04fd741fbb8770d038f51c23cde478f4ac64330f4072a2e8e16512cd070fd9a66ef261dc7a423b91e543c0d298898516c0e028e4a982297b08501d35b3f0d92a413d150981))
(br 85
(k 9 13 0xd2e81416004149c051bcd68e1503b2e1608814489a85802889e93cdb38ba09114450953198ba091126c3a05466d6199fae85735c884514142984434298466c149e0ca1088459f2bc454fa98e8064509470043f0a8e8583205d9c02ea02e7f3d012305c3d013f08c022388e3b068a2c99c062320d145920d9cfd74140e916442211a84f441a88ea231d470fc03228ea7a2c9fde8ea8e119d08a471e8ad9c0e8b82f8f4939a2e024608cae0c149c1c038e92e0d2bae8074309024ba22008743b2d895741d9a84a3808f263aaec8f42024a0ec2eea0c91838e8031183a5c07ada3ae82811828385ca8270488811064ca0eba088b60a2280a460e4e0880e2a13422980993218388a160cd74118ac1c9c1400ae82454fc3283337b5809060145194154a814048ab61a03c460d6f5d20c22014f40208d460c1c9c03e3e0c2283e0c2a4e81e545c3303a541e1501094781)
(k 9 14 0x2c854092cc2827134703a410589c4c7d0a909e88e15884f5720589dd4cc475c8b115104f416238149dd4470244e0aa482afa7a0602003aa1d0b428a2488b8044e8e0889c1d0b0023a0a1a8747d0104809430b9dc22064741616856514035448a2107a1a091299a383a04998b28a2209404108472515010d054750707515928a88544740b88802428a0a0922a02450148a2ef3c8a056f1d0b00e259d01d1c22108420210998b1038087564149c6c0a87a421a068ac9c150548424109e89c15090ba6a15884f4135a66428132c8f5dc210515c122b42054246c02b582a121087a6606824567c331083d6c6b0153d170d7d47010573596c4c3ca10d91c04210945812040727084bade04502055d229a8420889c0a02ba838e842059a80b02c66217708415bc22858660a6a128ec8cb8d613838019145c1c3a83938e8450719a04d4071a4446606845071d01c66d62e2885c0e195c4771e42de8e1d40e4e014841ade08914d410828151082d08050700a421508ba8224a723a36088061647ab44a6609cccac1d0ea3a4e138584e038e888b8768101c9c161c45c143b40902072705892593b49233510591213d67))))
(br 93
(br 153
(br 88
(k 8 14 0x3456570581a6e9aca16c6e1a0280a6e4a49210644217c8642f7121f96e7d571586e25094bb12a589216ea19195022557210ac4257408dc2501806a20a22c84ae2dc084a0bba2b8dd342d8de042b0312c18680816810280a3700ce4fa638d27fc20fc06fa05dd010ae2b8115c16ea050060a19377b03b430d01c4aae2b835d01c24c76ae2b254b1342c3995893750681851010681a42808c839c28c9d253892b250504206131282e3b094143465128c9b8e8ae17443348ae243d0124ce6ae060a218313b818b82250c0376060a6e1e974172b82e0b9baeaf84901c4958bf1f80fac2bdf37f84ad329899aad3d018109)
(br 151
(k 8 14 0x2fc6a1ede050dc37470ec6e0990c960575250140e0990dbc34370684c372140a6fe1b966a2b0525191d1bc974d1a42bdc859a89a0781e691308e539f356f0d0d4532b1d65074436f1024a1d01e0cd91161a86dfbe1b894436f01a870666ba0de5c4b408784a0a01d0525752b8533ab786a19080525015166e072041a15834960c9d4081c8b370b90d9f02929a837391654c252dc342b06b48966f2e25823f10d3494c8b371d4d27)
(br 160
(k 9 14 0x4a6a128b90c92b9958e906129a8e609544b973931d272443f810184802418d49c1ec48042423048e8561dae81f1d270046f0eae8466c91e23171d2704eee1bf7cec240e4c08c0ca26a053b98900818483e2300456437b0044ea20082e4e09031d470dd1700cac04b9398020612920e1bd7407ee80e6a1d2710c6e731f86e0fdd491bc4f02160fcde0ae05ed74e123cf4771eb98570640894e66a4e01c43377b20c3426e4462e6920087e563787e5633021266448ee923d094073d3f006ee12bfa887e03092ee3d1dc0e7e20406ee01895fd4407741bec834af06002860619124b125750955dbc09c3e1381a3838060d370dc9474071d4ae8600c3e193747408ae1d257b09c2ba18684f0200486de817b204fc3b078044e1747f890ee08897f3143030921)
(k 9 13 0x24a0440894cc812106e026f0b5d2740705894648327534ac9c690698b074903e042425258dc1225a044487566749c931b97412499a49c1c254087643419386e1b89c0eca81093304c37cda6926a603f266fcf371bc6e0cd3a5765755d0dd750101c74074d270b0dc16058dd0c75270044eca02c9d242704c09093f47b0122789030964a0944c566e0e86a4dcb06b12b64ea2005bc3a09024862b1f4f63e81944062c09219a42363944691d81c5938560d048fa371a8ac740241f2763d80da4a2020062d8e60819449e8c1c4486e6f6380869741ab78dd02120566e675d06ade8103b439137097b331c4090f01a960c9b83c041d419c41e4e0084eea038dc6f810d0dc250c851c09034ba960c9941a9d00243478b6f10c0969023010ea251e2c9c352444d650d62434234181991449a9349c4b3788b2b370a273f31d62c9c74419387669090344e1384c48ca0f9bcec1369010dc1a5649e4c6f1b8764e8e3a0f461a8536f5d0642303a69389a4ea4c1c74019a8029a268d42b530acdc740104c466a0c8ad34070acdc749e8c2c3799a6aca1d8814ef19ccd49c04e3c86de835d06a2b811392306139d80727692184998836f4089c07419d8750695d2c47824060481270f092020c938583f9b8df021a0e2df02ae08e03377f09432131))))
(br 149
(br 161
(k 7 11 0x174cc420344705279501a950540d956510a582207436549d3404974142ea54748e4e0e1492a213106f0498caf083dca8781eca254866242270852a13224a9ec199387a27218304e421cca84a08961887a2a1a19884291e8abd83d7b0ad2c0790c6515d30d950181)
(k 9 15 0x9527174071a9389823070050666950280937150460e02ca85544221a07a0c0d0100b064e028a62a1302328563a13a1a6e81090ca81ad26808ca0fa2a7b010d13998328aaf89a37028089c842702604068284e0d04c0f4ca90240b28ca1d9a4f6021a3e9386527014048469029d41d4d958f09c2a569221e0902b5a032a4089c06d6828548544f401425442a24908ae270a21a0a084220a08938780a277501433089391cd8a20f5940d37150571b8ab2908056af35946e02bcf4fc2869388a684e0783702d683c9afe1509c8c34269b8960e869389866118461a4e269bb2809050464d3d944041511b2a589d02d68129a6e08d2c1311868510f03c8c149ca6565c2c4d60235ae9f45440be8e4ad269e908013e9882301269c8f654232681d4d09c053e8e91838021ba0424ea4d15204ea006053484036040481093a8029a072316f6506a3a4e0ed2c3b27028091caf389a334a9ac21118380086ca81d2c10d28fa0910ca8019510a69b8ca891f40421988f4840c452022a0f09817b20403655bc9aca2052a4331254f484951d2550618269ca868ea6938881502672258e9021ea450afe1b2a02408d49183268460e2688805ad2c426810f11ca9382e4087903122683854311ea14297f2043e5424311c83882803035a4d7f20471752946f81ad89215147))
(br 123
(k 8 12 0x4d040508b783500828224e4a3e8a4bf0894556379483fc6f1bc0c397526896051392f380629095dc2a128284a0b1388c29e805298515718814a5bc34a580cf894858290b29d78962709c44353418a98ea10a9a58224e05259704406a4c0ca249ae8a6224a006230706494d4143b0450475788772608a092a589a01c627603824140c2082a88851288d040e224e8e2c807913112c1932858ca0b139bf4c277501206471282e080a4700a4a0204806027a0ea4e8e1501a4e22018d209471282e082a19678512c130ad942c270af261625856179602cd2ee0688ace98966a8126903ae93ba813c9ae84609338189414e4157d3f)
(br 88
(k 8 13 0x122b01206ae018a41f148e60b8481a9803e900ced25ac211ccfa024a21506536b0d6a74a4b8526529bf9a5352c098a404424b80594216b1946414808643f652b0330aa6076ae2bdb03ba54dcb8fc05242c5f944e7724d06494130020625035379d1c01068023b6b0946417268a426140312934008840dac22c3494640b86849e819253283b10b58240c7cdc04b58066e158252b850fb3839804fe2549979b0ac010ec02216b17c861206290705)
(k 9 15 0x138dddc62059706f04b58186e04b5a8a387c1ac99cc6e11cdc0a120c5249e0c311dc632f4a258518577188623e1880ca28e9a0f81f354700486299f51c010250c7dbc3a80c47263f09a86694986b168e4e0f875949f8435d1f930e2290187cd51c920a0084eee0066b260a3f09c3b31028f8023eb78359f22c531acf9d8033b69370ac7108ca409033505144511ac99a4188186aaf3ec59d86a0a4e8f460e1166e053502192ce9b81911c59a8149c066740a6ef637ae86e0508c7e4e1b815ecba0e1b9943f01c290d47214466922c199d37972993a6888621465c1e188fc480e4e338c40533c28f43e2b86f8900b580227772244e6326060081cce1100219393d06f364d0dc9a11850d74a4d539715d9e7e260634a044a203379b0640218d7a6cb8f65d2681c012681cc44d1101c14fca43f0c95c5609864aeee04dbc075709a073f2b0d48cc49711852564d11651774a1380389e9af0c431531f1f8a3448187c00ab893cf45802aeee1feec3b8b1108c166c448043f3b7707e76634a0c8aecacb1dc6245889da6cba48587a1f1121f5324cb8054927014161384b8202a484efba2238169225b115c0a01a0a4a6e0c95c2dfe6c250ca05bf989f8030782ddc1b82dfcc4f694271e8248589f47c41ad4c932e1fa187e974b12e3f490b7f048860c859ba68e20c57cec2509504e606a589c3c3712424160c0ee714331328f8375f0086f77430d13418858147d240501881a99f5bd0c0527470721)))))
(br 89
(br 157
(k 8 13 0x1064180c83395320c4e01070257d33873073e432112c6e0b096c41397d9c13b3a383bb88610893435909d9c1c460367d26430dc7107a301993068386f4309c51bc0e251b90c1989061a89c860110c4608612e306a3930e403014707058253909564970949cbece038dc030906c190828ce430960c091090c0725c4e42ce0dc241a25839108c234181c34ca448dc94e444048282c0d01424dc44864432f908384305090421a01b06be322185c0a126e0665194422bc484490af90c140d372515)
(k 9 14 0x1241939c84e210e426540c60c432b2e10a0d143d049654b0341265391098808950460e44394a9072242044e52a11e54cf22120b8ec9541c881a1201494865c15e0c81091506e4a22418251d7419a54420a0382c592102e55dc0407058840b10828451420cdc12724a9464409418865c0884885068a1d92ae11e8280d1cd8259502c4b621eb1c1c5d22806043d19c7a66124a3060cc6f0609670f70249129e9092a49338163390a545f21251416331244a427b360a41994029b8480965129093231e042574557c650d425830d4251bc1ca9392a4c80a6f06426fa0cce23886232a120c52b06652541e2886fb20dd1e560c844c8792a6a0dcc467110dd1e0c9c328888f0623ca80a1110b384c8821674a82a990f014221ba0454ce40ba481c72380bc26795090ae23313ec1ae8088682409289085d1118a1ac9225f17c859c112f9640470e44bea211c34ae63068aa63e82518d990892333e8160182908098a33029662217dbc313d2044e3b244e23b05092167166423057c3c8105d020537091589))
(k 8 13 0x2282a89024d3f11c4d111354ce41074a7e66ba2e82386a69b81f86a6a58f63f08ef6130239a942781330464d7b288277b1a6f40a153d0d2a273135ed1c218122b025d3f07010046685404f44312c5417c3a2a9627055edd4091392e477b4d09c2a0523e70884b06a381e2306828258e9c805942301c1a223a88d2e0a56826ea2150d3483408780a008791a3938171120c2e8e40878473701c9d0c433a886010f05095195)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch119 : ClosedState 0 238 (0x81040204010000000000000000000000000, 0x20124b3998400000000000000000000000000) :=
(br 123
(br 137
(k 9 14 0xf69a4385c0ca4012ca729a12c0e9a3506c240c7c8720b182605d2c6a1b032d06a4e8381807990786932172c409070f630430783a680f7b1d9a82ca40304c07032d1341b3d85ce20652039050e1a81b1eade80b071d44c4b0241d941ed34160e4b63024261347caad21aee1ec032d190688c119680128d08759d2d070b0b42d410b4056c0d332725a510725a05a8a081f2d096bea30e11a6c38c5838168203c3818aa02cd27234aa87e4072a84809aa3835090090d1b0dc694d4b0766e0923da4d75c7b2d82c0d4d0d31e004aad21a19351308f5b7b1a40b07a2e3c326a0c9161a9a086eab74d126e269350907310520d23001233704817751d5ec13260d1b08c122d024c42d015b01ec6191260f38898680e0d230c76218c3c1c24d401148326e2846a0601dd4010791a88465a8e0c81e0175630b05)
(br 143
(k 8 12 0xc40ca407b1807094b94840ad87554218681e12c6ee12e4b0d04b19880c41e1a12c616c755204b1813ab036649d370494cb88c284334868c6290900caa0e948725baa4280cab01aa806c6ee16decaa42b19880b078c85b632acd25bb1932532e1a14807bb0bb184889e85b88868060492c4594258d2721a5a01a6e4583de809825ee14c49d038640b2301c249f388688948d80101f6936018d949365b0d9c80e2741d94076301e13022185b819f3486bb8a62902594690d1941a0e558a60e5b04c0988d10394a040f1042c6465149186a8125c86699d0384902851499eb61b0b6e2552043cd243530d111f)
(k 9 15 0x7aa34202874911c9a8a3428e23c320a0e51c3602106cc470d818ee066cc143c810413d0b01a386c068443818c40206c0845ecb111862118f1a5ec31089260b34a39d8460a6a3e0f80236bd0710f45c6e4d020a0180402ed91e0d71035a4d4750c88c2c0d81472d07b429700d1322c1c466a8e4392c36018c40d0148d2c294790445ec2383865412851d2c220e40cca360201e3c690d27c760b1902c47329d919a8f801018d8011bbd06c0d1f00636460a00897ae288042e190310419032c4047c0c85c191d8f8181626468e5a6e14402554711c449723c0805370141c013d80c411c4d20e8e11c1cc46336ce20e0a6a0174429b10141c85034e40d53411121cee01a381449b88ee110f36cc39f27dc41506047c0503e329900a38060f804140300a38d80717812d090720243c47823100a0981c343c052311550c409110090f0510462f603c2446158c8f204244660847ab1b1e83d7718c2bd81a0708ce47a5683c470a22022381a097115e8e038881a0884c08782e711d41a38848788c15440100a18c14d4478284d980e63c60974202317b00a0e2726a094702506cc04c098a880740bd863050380f0d02c084888f80a11a387a1f02681119ca3a08239ca144c1f81012d5b)))
(br 98
(br 160
(k 9 13 0x5b261103e3d2d0b62482161694c1d111169d6c14bd8740b2d0b4220b0126c03a708a5229cec0c032dd929c346cdc03088260d4122804452888e034a0b44c010062401372905d4e07c48760b37031b6d08e3d3cd4881790746a36220dc64410f4365a260c804ec3a94878581612cf6a40187b6954291ea28daab01e410b36a38086d011c88a7a5a2e0b83c2602db4a54a1e8d43d3c87c0d382900a38220b3d03c02059ed28135102c046cadcc1c9140f09a8d78a239bd8d6dc455b86a0f03ebe240f0ea48183e6d2ec746a2214a048f0b97976223c849030927b1ebe2d924ac494786d490317eb03c0b1cc8a5e018446c2924b68bef808261b4076c7b114bc5c550f944756c8bc04011ea28581d5528839a3858095a08172484edc17099448a8203c33760c8ec1e162b08a3d4917030cd5f1702d022fef012d07)
(k 9 15 0x2ade41a9eca6961c9e4341f411108296356d29c223c8963e4504405956c2694856ca53994d4238b84b4d1a88a9e05cc16de54c371ad382b8f0ac4c01968b83916a71421b1740838498b1a8a7020b83e0b9682e2b018107470b4015b07232e6f39b2613444239e4b46c924594e111cde4113ca68184d0f88b2a581332cf9a800889e51cca2ec7c02172f02f7a17a025a8e0f805e433260e760a52c3514e6d294b0267a14b68383f42d9cd4c4b1ab686a5b1448a2de136c291715b685a513d07470aa294d1a817159e8291715b68386a4d1cc0105c56aa294dcf4b1101a5da588802b629d2dccb10a2ca2f0fc8a201018bf6c1de400944be170711e5f0076c1d4ef20e43979db134925b25dda9c291711810f17c3526b68653526882023e0a293021cc6c51399028292070121ca540a488a1c8db1e031143e5e020ac3d441e843a008a4370d8760f07408180740a0a89a800c5a48e6371b07c023b0987a2e0f0701745cb1962ee60082e1907cd82e8a0f025a8e124748120436e61d9b9a81f8b0f43f769a220bc2647c09680c9d84cb4dc558dc810703204b53439148320fa773790b))
(br 93
(br 122
(k 7 10 0x64d0c6b64912694794da901a055b0621a051b03e69188d8629a6ada31a94635b0da06374e00f5b51531e69e040c83c1486016c4050f07d52a78f0920a337600c639a03a372676430c6ee1e2e47881cd192e41423816c4321e5606cc4032158c3c3187d88ca3c808c63c033281a6263776907)
(br 143
(k 8 11 0xe0b18e5c45838d840b987ea41b0701c070dba93a5616ee02dcc7a1f194260762c1c132dcea0e16366201c6c3e1e86236548f8c8859714c3a03a056c7c09d581c2928cc5a46c34548072e7a00e1a9d311b2b110c60e0098f9c310046263191565b0f348686e0b349588862039a5d401cd236228b0d00426560602e741d0704c5263752740e0b1973791c456690ac0e02631241a209a52c0d07770641a6741cac0084d040e008e5a434440d558650980a08130d690539d5b8fe4190f07316d)
(k 9 15 0x6c1438a880c0b630701d76690da31839cc142dd43101c14b71e538c60e18c0a0e1632258921611ec44736ce85b6305072b02208b983e933653a056c02a75cc491b22b054e9d5cc2d4e362d844360594e14d58281a2b4ba56d0e61602b03470b4912c289b5242e942c426e6161d415b46c0b2d8791240a3616e7020583c13751a41e2d815d63c248f83c640516da400d044c2c1e560fba020f8820336444470f80a486300d38456c117314eb673a526c11731b0228e0110a2275144d3110f1762b0f055b0561ee6037941b3c9d81b75050314e0620808c40d4ea2c0a223e0e3a09806c15b403a8ad898680dc0dc401c0cdc2cec16c140ee20288205070b0f27c0701d1cf216eb62098773a1cc516d9d1b038114939c08f239d28f2311b02cd20eea16e7c0a38879a4363c028384c9fb11cc3e3a0f0dc0101cc6e43e24dcc79028387858c9a80051d26a4053980980a3a48580ac14dce61600c020a0d44cc5b46c53062e6170201e1fc13903d440ac15440c1f06cdb7a15829463b5480c728e02729522883db63c0328c4c1e560ee8c3e0f1931072d)))
(br 78
(k 9 14 0x6ae61628b6a9c3ca9ce4052d8519582b98750508b6a8802c2e0aeb422fa9cd51644144d56c2b02f15cc15815ec1c868640b34c79ab698805370ace6621ce2f14050f202145d4c5cc01959b8583d0300c020a14c5c0b349c98b696816191582b06a88625a0343c440f00d3ad8e20f004a2650785801c9858cb9c081e4e8585a7900b4806c143ce4072630fdd050b0b4f2290f25a02d20782c9b0c42d015b6901f9170b40087ee8582c7ba8350b6491d17932186a22cb6031ed21a02862011685b720ee740a06163207aa20a0787216023c80402a8c880b0128a0d08da2d802dbd6411b4c5ec3ca1404a2750022d9cd44143c741a4c45c5f0c4a9078182a881e478b81e72025a560e1b5140b0f4443488b6b18c6f20f4116d0102c3d1101c3d116d63410ac764301a2e28cf42b0e51e1ada0236949328f79691a43947ba864790095859880e038d9b44301c6cdb7a218f407058d80b9910c1c0d696d310d20b1a4190715a9988040b39792d4d)
(br 73
(k 9 15 0x1b4010b9583a1207d66369cc44e47515a88089a868251744188a38aa6398886f4e2588baa32988960d116dd706d05090440a6e7502c73368bc520a1fb00c2b512846a0945911b4b434ba86d031495a5d888f990c8ac169157c3a51170ac1145c245726e20c8acec8658875a4089c94402451a52c5139914c4451448a03473c88f03312d9d02cb60585c648f1435e1657a4c5dd40f83f6c229485a311f710916ce628969582838ea090a4ee79b10a44577194c43179530244b94c86133a0c8926332849a80f1915a585b6322956992650c654c803ded23187eb86889a2348b524693118c430e5a41fae224c83daa11189a81a31958ec2b0f0ee1a3298cada52db46515852076ed3a327515e88ea2bb10b1a463750ef0ec7b4868766d85c3c32c7b48760f0b81f62861223d94ac3b02e128614ac40d1d698b024652b0643c86006c449005963da41f009e4521dcf31eca1b4c58c2e741d340882d94070594e0507c794d0b5f0e47308a9d8c390060573630b0f1904fa9bd8b56c07086a60779104b64314c635b0f114d0d104018b9680228d6ad8f20708807650b4d2b08e2e11c5dc43b9445c2d39531e445388ac43a38bc9851db0b878326d879c4560a0e134d429a696c341f1c5b6c6170f32c410356e7c560a220080ce62d904010c8283c447379a70981)
(k 8 12 0x1885b18a4631480b637700e0bc7204c602d8e5dccc4171893202c860f9731630990d04989488c28018b89d07034452c041885809ab01a1444a46ca9058a60d0390406b4a5bb97ec731063522d8ec1e0b19062a6188a46c2094d2e4323c321f02b61a208366212223e2062c0e2741c074386c2ca6061888b1b07076322b4b0c4d7038d90a395b0d065694b0345b8131531179))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch130 : ClosedState 0 238 (0x10080040204010000000000000000000000000, 0x20134b3998400000000000000000000000000) :=
(br 97
(br 131
(k 8 14 0x722902c040b0f14e321a8bc3c1a88871189a8bc2d94018c80e111342d941105a9c3d8c8602c068563013d126358290c1e0e2181444318c95c3787b085872058183e9c4c012b54662208440c0190a9c221e12c8222079082d34390e43c18c64d444538983c0c41010822221908ae169b3612c620211108d862010854e110f044429ab6aa15aa2033d16841394d00a1ec200ce4240f03c210903a7150038a0d43c1c07814d44423c3c041a879c858615100d54055281c35628540c75cd88934110bc6a161a8aa09de5a72e21540c668c8542f0f39a723)
(k 9 17 0x1f4e0c83c2bc55381e427a5388554159a962192c4ac04541921c3d8aa7004548c39298ca0121e28860f21064550f00d3b58352b218854e008a9b98a2131401a7109e954392f871179cd395e2f009dc32562a12188121452c8c4343a98380e21908a7017b2994e2190c3b590e01488c4dc08848478858c727a230087a1143804dc1159804243f60a2122b2336048390e272d609c50069ca1079ac6e07848a639ab213d06a03b885f4e0b3901c1602465888c6d9183c2335391b835179c848aa08f8118fb890c158990c39090e48628cc44cdd4c160c8321e1c8f88718a880405958183c4c190e41e3889a88c519078091838371319ac523048dc0454b4090c4261551008622d0e42d1318a888621b786b9f09110c63201a70433d512100456b46104821539785ec651410bc21d5a882f219bc130ac6220890c42553102655115385a2a021e048221e1796e21a98b3712108a884210adc458c71218a243213104404f404d983c0f049c8a8f8150be9d046f111687a15056cc22a2258b422158a8091ad8067b034440b2dc45040b104452c370442496018842282c63886e860783e03432105855ab208dc8f108488988110442c0b6f43842048a8687ec2118c2cf65b90ac63d8d41672220881e1962858722a2103410540b392d9b0166a0882c113d80c54ac2b4b16841258180ff4a08886a0c9590ded8c631090caa21899561a90c5682371110c265a1ac56e215a1bd98a982a219085643026010f218381e43210ac022af6618c601cd04c11c284672021e15031530d4311072a6152d5b4d))
(br 169
(br 89
(k 9 15 0x254957107b285a5301f1e6a1a3d844012d00401d08b656ec01ca804bc64478b44116af8bc02a08b4d4e439029620b92d7c2c048c552ccc62ec1c222a85808c86f168d4e4028384416af85809181e531bd6e318a366822080c5a02161161491441e2f8c4b428d992e43315303de5dbe0843512bcbecc43311ec232d1780838451bd46cc51312114241b31880f610bc412d39019516f96658459f0d6f115b334e2a92a8a22d2dca8be2100442aa66816543d168a8c82da910842aa0b56e542d150d003afa8b88548cdc2a52c04f60f78adee24310c1196c3a998a2dbd882872d0494b6285f34860206865bc1c80aa862b89c8048c1c6f110867a2abd817050790dbc85ac9f0443c210502f38c785e2e0e5303c445bb88bc7131213d0022da3550642e2096cc3a1050a22f412840d2f5b0f00631351ee745a0f66b426e0b9ec0a0e00d67421e87b676e82598c422b6e32a1c4064200d04b72a16e2f9f2ddc4847717511509)
(br 107
(k 7 10 0x2d08a982d53109b8098b9683c860e03c160216898be0f00c84f4640d0c411189ea98c5438b90c029bd4c4cb5ac5f05e388290a88040101c5308e68bec571078b80f1710ee2a2427a1216974070b496096325a9216be0a43c7a6080c7a21c1c872485af968b89217c3c1c222f80e96018495f2d170b0123)
(br 101
(k 8 13 0x311808462e0188caa11a8b887aa94300c6a019582b0300ad637875103486372d98a98a20c988041728819cd01d70a255911acd1513d03062321e1822e1919a327a720be55891c84dc544050780a0fe10123071544d91a88935db2c8cc20217c1e3228804170e4265f5105cbe039618a02be32460e30817390bc26a22885c048dcc2c0243d2301af80356848ba882480f8464490591803191196c929624b0804d680f9235f1240c5c04372d9840d2d9cc6e3d1917cad1709311505ca20110c1a060c878322b544a129818b806d680d0404244138404410087ad80a151442e01a3086560d05c241519033795)
(br 131
(k 7 12 0x23026a41c0f048a84630878582a421102c04c8cc3ba1e35816c2de0bcf42a0c42e2a4212a2038842f05985bc30a887b0708b59e816210f10e2f07184444212c60141e0e1118417230b01223171501e231700f230708c2c2bc21258d440f31890090f11838231715184078b9185844a4188c6ff4605d680382c22c69229030cd196b233d01)
(k 9 13 0x254e7847a0e6cc3701323432a049fc2b04814620488c5684f544304a2fe1c946ce44a1952dc214ad09eb18e21a804e522389eaa822350d456aa71a1c14848880d8c03878240dc578c0c3530c261c350488a88171505851178788c23158e452060e04888082f6f0e4040c835bc021e0166a05010f46a055123028918388685ac3790844110a8de4206088548cdd0624110d422aa2181a92c3f9c1c610b0d6aa61058880887088068c6b04d6809070042c09110f0140f1844c29010b0891a88aa1e87b66c76301c0f1185808020243d8c44529547a461a8261c1a825c46b308258c445d92c1c222b15a2b2f918580a8c480b0a9a954350481e09770566a0915510d4110f1448708d1954242128412ee7ac62ed0ce1118240917158a893351fd52158add82a960e24c964603958cac21604854163d110103490420f21844c418846acc12ac443e5408a5442aa2a9e80a0b868480e214a87a5e378246f89110f630920f11838732a0681e230703e55ec2308c552a5e0a8ab5544aa43c233d11012dc0931088492f8a80837b590844058f0de1a3d822ded62b3d05404050a84d682208ca811530d01c0d116b14ccb114ab080708978220208ca848783d078041c44808a8153d1123515b)))))
(br 153
(k 9 14 0x12a5a088c47c8ae216822a74a8847c0110a282852a71080a1508c454411010854e1a806122a0f70e0519004213124c2a05030995054220885544a7019b1f05d31288a80ba8c3946023b809a1050a8188703008fca9686f008269c6f0490812228a6e29886420f83e030ad2c040100585142c5302484459940119f1159842ddc2d38c962296918c2de1bd841242228de0f008aa12074e0a1843c6a018481e159a8c25aa2328ac2585a9c56062d0115490123e2d07c5aa20a9169d2a02b4e5e02686542f4503c950503c5546cc0f1780f7707c165449150104c8610c7c0f0fa883e5a2a0f8431f7b07b12ab0f91544840641a09e31f95315b086ee0128b26433111424a84045aee1bd84154036251cb230502d009155e846a0c80109a2b0b7988588a28955dc6f3f954c4845516846a2168042109170b4ae6103c42122b98412ca622a2741765356460b36064658291cd9a805450908a32096f1173)
(br 89
(br 88
(k 8 12 0x108c85f17a0872a24661082ae191b67246119b865391890ca2b6f60a2c29205e729528b0ad878104e48c1c5508ce4866e6a00cdc2d9845d4443312d00e42034de544112aa61a20919c86e9b08485018de54640d52c1c651aa091e592a0f46a72821c838466ef62a90c5f3915ca9188e436556d342bb1402a0934b62ddbb890817a1017711781a092e3da9a6862b72a0ef3e57284a6e21edb9095a48a8d6eee2ea20063114bd83966119b17c711c4af626a088c2a72a2f410d4a64f9c4826298bda687b5f14e544d8397882b7515b3909)
(br 160
(k 8 13 0x970b1081a216b0a6d603c850407d98066c24875480154b58241c61359a2122225d842c104bce40701a73441e104dc3497611041738bda9cded60c482e20f09213d29ce2088052421a0a986a1ac132e356302422a70580cd822632182202b6aa0580b05b52a705b8c785e2e720380e160246034dc00f9f390113910cfb8a9a0821372cd041bc38de710327d054e8424388692e410a2821153095b95)
(k 9 15 0x16d4c170c838321705c63008c83c98352ecd90ea61c8d616918245c1c1eb290b8952530d62e0e214308c011918e029202e02321c91a6858031b80613420c8326e00dc425047b0590d340126adca8009c9e954e226aa50c07882124d9718e1c3d43530e41e0ba190e2f0729a2d1ec132643c53d2a838aa019e8558f179143c4d08a827a864200883422d22cca190aa5aae2cd0585248b004640316aba68593e068780b0050f9406878ae86f60e3885a866e0790c410b01a860be515ce20f00eae86f69a18d3402026cc394d7101c04a6a992e530d0f334af0d435b957716c7107832164302cbf0f1cae20f43214d0653914dc4878a0c9342c268583c7143213d04371548389a161350c8404908432105a6cb82190a0816433da6a980e1c50c856d5408464120e049b8097b2ac433704cb832019ec354d340d14d447128bdadca98817a0ad84bb5a09960d4badbd8d44aa5d2ca64b8052b7612c8cd60052ab61a729a2083d0d5b10ed63d8345e955b6f1a8d6230232a8f5065c394bad86820a9872b61b2a9a1a8bc612dca92a65630b72a652121c5e16dbc0f2a2e12e20038231554a8b695651244adda69762f5b19082534d0047a29c055429b4fce556c344d94dbc974d105ecb6d605e65cabdadb081a3510584173d0534d13ea6b61a0795090f0d48b0025507f89046439234d0b0f66f5b06ab7411bc82a629ada68410c555ec212ab7842414d6b4311)))
(br 73
(br 151
(k 8 13 0x2c954282a21c28098d34bb37905cc710790d146b0480995024adc435049852435450e52a208832b0a0301a86c6454d530566371025242b015412b0131a6816bb1ab98c601459b178391b84163537b048026301ac6a69a2284d435501a2b04a992546ac388ad4407158091ad8854d02a434d5b1340603918b8bb5b2b0d6a606aa683125b1bc6ae6aa0c624235b0d4350973510095344a08090f5b025cc14c0c3295c2a080f8514d6c35358c9b05c86a62345e908c1b94a288211adbd82a91b99a8b6732081751108a9a20a0b8780217450910c214a7572a07854950a885c40d5466b285c655182a43bb2b0102f76108090d957129024965b8692425836dc4b06c2927ac0f35024014529634d97)
(br 160
(k 9 14 0x19619048388a42228863573a70b43515838c2e616218ad2a2540c62388e52a825a168d4868aa6168190708c2d4ee65e038854eb31140415dd836942f35835040111485244a8ad054d6c01806856328c480b392d01c128a3d8126115058828708c121e43b5d3b9806318e22b5110d2a35824ac0d04071b86e6b034d8514ab882b9539412d062208c44d442d438b90d154c2d064161553b99785688c04bc2f0485409a7731bc12a2024462a07ca96adf48730b4a8be0fa71094e2a0041c0bb98820e16288db010c838a8720ba2d39184205a9dcd84532b40118c0282334e31869b885ddd4485ac6b03806822d08d6cac010861c15539a8213180656a2a613424e94e21370c34e0190b584653b5842538d64271370042a710903411bcc2090258d4e1185a48020245409215118c6b04a8878a246b600812a21440246162a8d60487b1d3b982e1b96ea46f185cc2c208bafc37049ac0c0c8bb9d381a61065ac5109214597)
(k 9 14 0x411ac0e219088a16922f05a82a6169149a015b1ccc62d808a68a1152a2e5bd22545c736305d8a0c85886428a114852a522181d2a2697c2c068415825441145c241c4a80e68a2268120ec631908ca134b60e132a1e0085c5b134ae5422b590a18922b985cc5715a68592a0b885140308514048382dcd8c4d10a5554434a8064d0b01d5770248a218c216e6218844395154ae2b0b4d03c21e28864206358dc865a3598514328ca16432b4d5301c01951443c86b603d6c0b73224044d3996d545302e4390a981842868a10c1c43532dd53105704caa682ee610dcc611ccc43c03215502307b99c8e6074e00c92024462ee60b87f032b4d2b4ca435bef0bce74d5f010072a0257c5f1916c6e26625a1b824118dd06242300c24c2921255cc22a85c24465a00824a08c42db700ab826b41e3291ad942e92d9844609735115)))
(br 65
(k 9 15 0x2545cb4aa0782e9a1543c2e12c603c860e1056e544da685808322298c229b81c730b4a968b82d01a0882630194ee73616adaa841399a9ecb62f05a5404141712a825b0d5cd540c8341223c116cac040103d94c2269589a1a0b8010be08784b1888e63786a4b410ac12c69a450569a452b4865aa60443c10c344534136dc8222020996ad988120792a019584aa83504a08722ec7282099b4d064c20918b98a5732dc2e5eb6021346e5b950bec1170105c17130b75aae6105c24130b97c64c4b4540b9682e0483d958c03dcc734d0b4a8082e2298c4511808a41c228c9cc2c0096ca811878b84589191cc8a534e0a134524516a9886008a48a2d21bf84c1c4539887c74d0b0ac5200adca988ca6104c5c56064122b4d2d9ccc40105cc2191b90cc4b404b98022304a69481e09a715a103c15088094e539552a6e4a9542504a7384044a84404116318e9c3c11235b01222150aa0a15a718422153195463045569c3dcc16f8654950580803951cc2c01218dcb752c61762e10c1682560692ea4042b63254c64a8deec06cab894888aa1dc5c0880e8d7656022a2542b157b02c2ae602c1e960b8569746078551e43bb113340b8f1c4160f650b90d8c030552af6078fe1a1fc35ac122252629a06a39878269c14a52689aa60042e61730b310d4010b848170104cc413294d114597)
(k 8 14 0x1cd8c5a4501ec60b9680b130b4b72aa2ee0b54e16ca8b8422b0852a12a203e2407d3b98128a520a0c28a269531056a7033983c4480c87735100e9c2404a8968a84a8482e9ac60493554399342d2a021456c00d2816aae601242fe8a052552116c132a1e018de01ab0a5fc2a8cb985a6988b6730ab2320925cc03a74a8094e0b1cd84456b6f29cd41fd44aa420081eab4e95090516ce622524495b125cc044915446e66a006244903144aa01730900c735531ce603014d1597)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch146 : ClosedState 0 238 (0x180040204010000000000000000000000000, 0x120134b3998400000000000000000000000000) :=
(br 123
(br 89
(k 9 17 0x22288b4060e4766a3d00cb5c51c10dbc44391d9a8f4a4439dc5b2688e88290d4964fe8a387147693b00234bdbb845941e3c478852c0a3b0294b4d168d403473b816221682e880a018442ec4d10b884761d85a4d9d0b028384d16819945464051758626bba193277691342da187ad28e135a5dc0ba21dda41c351ec069a00d7cb454343b1b7868606c0cee2d8d51c2db78873a2221c0c0d5d2d8441744111440600d0c76e28e1a81443268894d88a9288c51c114981c90bb86841ad4ca3818060bd68eca43b65034177b09b1115b266b3a760c4cb3a10e74356c03744e42eef9dd3a765da182b88a8483b032cc06394d16804033d851418f072a203350323b032d0ec051c1714e06653b2748211cedbc9a162214829018b80676de3880c03298f00839711c40cb414568ec0c030e434069cb2a683b032d1523)
(br 137
(k 8 14 0x60840d8c8f5101405292d8159885c0ca2519b6850328c2128819eb185623438c4118ae8532065296f64387f2b3107b714caf8ec1501d1ce40c238540c62aa478937100c543405a38548d445112c8f518738c9334bd944c40cde88e05c39881b19a87f2745421bf954ac3401a88a41405144356c0d0c40ab881828d8a21ec361da991c0ca4c63f8fee23b31144aa2a6a122092c051b08e39350468e961bc700b94828d8d2553501a2b6528d8c460b8ac465296f602e0b9d02d6a8c46a223814470a9a8521ea0829af474b0540a3606020e434b702ea30e04d1c068c390e434a91c8044c8c45a7d260bbd22cf6ee49834145d0b81ae22a4381c875d1440215350ec1a194b47032d)
(k 9 14 0xd435530d4a6c6289e809158f54451538f58e84051dc2a054b08cb8c6550241582644353da100415353951470aa513106c8e0237888551ec04a28e11146740b5a214043100a8dc84702845448501235b0f41e888d40e1b1312c361a28c22031b0c40611850f6031040e22567aca00d9406ce80618855952c3d09994465d544381c970a18a14310a81862154b032234b013560c88cbb3885c261674465c3882c7604bdde8e20b01a141a09310a80710c58236fcf111b29062960ac120d7710c066212c0e5609118502403772fd0a03310099d2596f3c42227ac69a00a15510302a464d21c6a258d54c0c2305c2a07430a2996c171a818260d4d3d0460a1181700944142a07264c8042a0080c460a1a361461c02068140d4b21c0237ae0aa6cc1411822e2f8a826048b8554644a1299e81952510e7db51099c83913010642e150d66cc1410323472d)))
(br 143
(k 9 16 0x9913e699d026d21aee1a434566209856710c5a426c6f2154530a2a8a63477188f8963d80c35e4469481f9d1a435dc191593a1a6212ca4430d7953046e2119d9a486069a8ee09988230d791d11afe1de34b5262ea406bb8e215a19888a630e89f34ded49e81906bb81a623e0ecac2611948462b6531c1911bd81aee0698c58d8361193e56ca0c8ad8c8b0d790707c0b8c824a40915b2803949d8634b0b852133b1905c13329d9185d96c0400b2876172931cbce92e533509194970c46d540989672caf20eb195cf8126ee2c3d9d094304c0e09aa83b071f15b488852148522e32092743d01cfe621a86420760e3e1fc0e9263098080e1331c0601989768b0d88bf9485f6f1e6745e844f25249b11bc310a41163f18b7f17679293298c65319e6741c4eb78aa8de51d898c8018d0d449011f0ca3d010f436aa0d94892651f110716f81b2bc9183c9ff2d2c0098c29989e5967c1cac2c010b44c5d82c2e029207c2d942906aca79149c80e650123194653507492292ece2cb3a1212c4b8d5f07c8412ce486a625a357c436e1d0f20396f49ee2c34bc8963e07d94c465019d0d15)
(br 153
(br 98
(k 8 15 0x79a7052174507305d142280c5ca25b3e0e8e2880ea7037906aca17117102e8a0105a04c065b3e0e8e53bc8456f14e79030ad962c3ca9c0cca32a5cf889d83a8d1a872510980cb422008ec032d00c290173790a2012d5d85a6a1a9bc442d798b0b14452288059439008322e1a8045a76061c804031705a0677162a0b954f201f1d03ef25a077e2ad1e2d035f052fe2d13390be5a00cb45c01845bc0b08a9c74a514c330c550463e2472e222744fec317c56e215030ac5f7f0dabe2b8f290163a7f00cb44d442f8b45c6dbf85ca4261fc492d6f089b4ec392e492aa168b83b0314dd8de0e16150105)
(k 9 15 0x291b4042101a0adaa2124210508a88e65102ee25a6208e162582a4994068c731685a28805b43402a894e12c15b40524a71094eb8a21461c562e12da4040ad445c36959a4068c6d12d269c05a89e40b87219081835b3096356d04888166d0888642a2068166d53a58080721311f0da00d3e78022d5f21c840194816a701bd01c1a3890c073b8b770048d00601a3190b2cc430321470be01a3012864262538843b10ec87637858c824442fc8a346f210045f2d018a4647f0ea3434005fe9c42120a8a04411350ac1e7c450025ad215994027716288045a0b8c91a2d0d1e47b0e8a65aa2012b0508aca0e51ae645d91145a004065a1691a628b463200851032d2b0b0d49b070688a28805dc7b111142ba3318b0025a0585c645b9688a018d0d056d130a4218f0146a561680611bf00c5a79089a8fe2d133904ce202746e31e218143489018b4ad44773c8a4ca058031585a3856220a6ac2901d382bf94e15858573e368ac152c0507c2cda5a02398b4072d8a68d0f968932995b9d185653038340d03c58134686829b909056d0fe3f84a19098aa82d0707c5a3b91dcc2d498b0040107c0cb414368b7a40e944b431008b63414343c8074e72398423e02e06be5a6205c0c046443064ee2e0ecd9431b23e72e22f8041f31bb050915))
(br 158
(k 9 15 0x5100b68a2010e68e79a9b9092730d2057b1ab6b189205b98d21adec15b4040b116d62b05510a30e3c8e4bd0c8b9883947011a75cb68c9d4f93e9d1e4ec2c0096b48191db594c1d865ac00a395858287a28804012d4700532da16bcd48181d16817430a0e886055314c2cf43b0281a1d1a8865b523642d9f6b0b4702c021d90c470b14cba0a5a2986b3b47459ab6a28cb1d9a83c9d81808b435168f8132d1a872d21a0393503a70f86211d7c0cb4130774e075245c0c046454088112880a48b51c169888e11016d007e8c67204c44c746daf614cf2e65b83222da6a125b42b00a396eb8e60443100a8c4a38caf372054d45a1d2ec290ab8ba40aa8884d6a64d8e9e81510a091e6b15a4824a8d190c310a8155118d19a8ae447b16854b5a18adc4f51c2b00442a76b0d4416b0eb9bc80d1b20ad60450cadec8f14434566b2d23c2bb127dacd5b40c1518c646b43032623586444d4a7238346d5392c05bb96a491eca023eaa1584c6a1a88e792b8b1443e290986f16c38445c531be1c6acb3e1b4442d0040111005e40d1c016507c6f11eec56020d5242b1aa39e62f740f9b422062a87c1f0996801169e68c790f8b40352068e23d1c3d113cb2cf9d8a27b0e83d39351683b4b00c5c0454790051c9d1902a920b87c02008541947805e40c438b87c02795d96a39d83a0c9a88e15011bc3a11e3c0675942c032167a26379ec7b110088a399e87ebca4530b403169d8062d190b4707c018ac025a8e1543e01169d8033d009b2bb2d190b490523)
(k 9 14 0x11a920260ad63511c0b53c6a48086f0ee2c8f0cce9a88802b5b189235510d44431c48498d73b31245135828ca130acd616288aa9d0406b414c435e01052cc82ba3c9a86a23968057316c6a4802b6bd897493511d7156a2730d45239113227f51111fc06e4bf0545a6a5bacc821ea3c6a22c62485b62023e0033a1d37888162d0ea482385888e22a79350029723a483a1300888d63c970842aba3c854d43414ccf1102e1ada21057b042cf0504cfe41116f22c220290c854e378fe138b25c142c748b3c83b8b11356b0160a02845ec0b2d0cb8b113c9a95818aa59948b43685ca40536aa826557903054790a955c4ca169241a8b42d1c6d05828570446958826b6601f350b4729c5f098ac2c146f0e85a41350746b4ef215030162602874ac3b0a80f9dc5859a889c8f20e8f4da36a382da979072ca22e21563d7f16d487b6b6d08828de8b029171e4e844f205132ed3a350f444479c84de5942c5d01a65353915510a43213044ac11168b85a32815bc8187acb3e248ac14449d02b69d91a1480c5c54bb2b476de438767c1aa39e44708f286a0e44492d677160b4ec65194ecd43c85c3e76233a2491c249db5852479d050b0123)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch154 : ClosedState 0 238 (0x1080040204010000000000000000000000000, 0x121134b3998400000000000000000000000000) :=
(br 143
(br 99
(k 9 14 0x99082951334dfc1d509b41d5c0f12c04ac3f9e8df1ac205d1e99a30f83d54c286be52cc860e3f8e1a4f4011fe6616fc6d0f8139701d2a3e6de1254426d06402fe693d0312c3ac592cae078515e34572581cf5ccbf01802e62fe14e600819e84b03ca8f8bf0139c6b0bb932691a44c5737bf8a6557300c7f32ab5ce141fcd2cb4642c790a86438d421838d54c3a067a2b9041399116965fabbf87f30a5882aee71a006fc070981b698996651ceb4991fcc468cc94cb83a019fcd21592dce5c97299a8d2527a0e47a823465664b1690044195611f03eb76f196136fc709257751ce765c2107ce632264e796ea45b5a983e63c28f5044122c26a6c31a2210c560e4b12c579b264d207e90b307098c8ac2b71cb152260161032cc4bdb94c0c07d884cc30a68ac42661992c4266169110043255098964b88872831a2a84c57619b7379)
(br 155
(k 7 13 0x757f31c13bf30d58da07aa4c9fc062a558888d30bf8156d1177e118d3515aa956070d316963e266340fb0bb9688b6d1574b1a1e8f9563b854f48b22ddc6c573b84be7156d1669625bb8fe384b0d8c27a6dbd07c7a617701cfe15985a4540c458546c7705c55b413308feee158d2d0466134916974b1f25e34440401d2c7c266fca6f48d264f4b41f1145)
(br 92
(k 9 14 0x732a3102b2a311f132628a0547c5511e723f2a0547c1f554c988153b1883e720c35607778f4c80e3846150d2076d06c15358d550d22a3e08c32390a8fca9561e8f90aab771a454041e8f8a514a306d1a55b6aa91a6d2904bcf2bb08c35607348f98df88d5506c3a531f3c8aa29004ab0a2aa3cf431184ea6b2b80c6bf801852148501229e8352751e5672f20a9847d045514839298d026728f3d3c82a2bb08fb48851e8086230857358d39293ccc8887f0984462308ac544542a3c3134cc9e8087a0d4e462011b0d4a5018d2905415351582b29422158d85010a72e1c94c6c418d31550d6230d4271e72f2e60722bc2349e8316d02ae27aaa1a5332e2b864460a845846c6b118c42a3b6d290c4220c88c542304586ac77188541c5735985a47c55098574e9ac960e1a8ad04d27213fc6121c0f9d2371737903)
(br 85
(k 9 14 0xd62aa34d4e70886a06428de9d0395045143565aec0446c0e75cf447f21cf2111914d0ed643ab8534b61d31fcbb6b21c351bd515c7f09b59884255119cde44686dbd3a531115c367908b0d598e6a854f4f2184a657bb31e746c532fd8e5b81ceb6838ae5db58fe69610033b7525a1c0f8052b8e4e819cc6c00d581e993fa284a8d9b4ec4b0e86d840c1b73bdd5076d64aa1436730ec3643a55b40dfcbf3989869bf1fd2a060db9b09880155308aa13737906d1a2a9fc3d3fa2cb88da91323469d32ec3679184271b5602184fe998525c7c131771e573abfa646e54473c1ca61ab1b41c042b81db43f2a1d93207611503ec2638e4382a860c3560db4de8540f0eda5e40401cee1c0ad08eca819a20988c42192542623cb03d86acab11657ab1b00635fc06d146226434acc8261e6ac05a44400243ab1110c546c1100c68879b15602031b7973af)
(k 9 13 0x2a4369cf082a1915857530a056856e85214acb7693d1b43a10c022bb710c56a67aaa0e8872a90cc42a7a1e8546c2b90dfc1ca595d04bd03e7c860eda5a0d842190641cc2ee0f4052a220ae829934ca8a92a152a988f82581edc720fb21c15579b1d40ead1d62c6c0110c027a1a55c562a039cc8fa4008c88c192b08c56e396284a68273348475610e743a53070042a56760e7140d95c391d9b01617926477189a431992d022724a8b45c2545a699b1d1de958437988b63404ab0de36fe7322c751b0c2fe6957771881b7f11b46622165e544554019a5326234a64b5e499214e61ea14447308cc885a9257847a06020c4235a1912b5231430f40d543980d044c9a40cc5e44680c72428e405dc730191a022a4680e038d83e48d19310c46146808326139792daf13)))))
(br 131
(br 138
(k 9 13 0x1880de45201b18628a037ba21751952c23818a4c73e1e45209b1de8ec1498efc513c8a22a27ba0a1e01ebc5112c0d1c923282928baa3c583aa491f6447155265c11746a2a717e80f22a0d88982b7828a0a48a231132d132524cb18230788994089ca49322488222208287b1df82d4932e28554932cb86216a4844de08cea231622ab8d62a8a6e4cf0f2651499264ab461892e2352a77505138d294229b294318aeca82493da104c52637904405504144cca2080ade349ea4cb896112948211490b4390303ca903290b40f6f892943d4149054708c25f08f4f21ca38510549030c424a8968988a2307854a428bf9169669114c5946c2306cae5784139470500f054126c570291ea4b5244c1def8771e1ff7d1e46522480a1101525d44282a289228d668e9b050f6308b1657658d01)
(br 153
(k 9 13 0x790c4b4a301808290180d8839191587831792c404b3088c4532481a8876658ec4401368294ba8af08818a68e6505c02528a2886f0791546cc79228ab7551110b42e8d010625a790e42d170b634044515c2d2b22437d7a4ba82a8d180631228318d010c43cc6809682e6d458ea2bcb51c5130142baf0ca6a1aa888824ec811ab756f014f20ad9444d40c468986a2b6511ada5262428e4f24280a722615ce594051fc3c06521d51aee1bf645612ebdd4152405548d038021498ac5d4168b8022d3119172ca168395a03194d64c148bc0401188025e5aeaae03d44510c406aa6a0534296248526aaa02562a05439790323c0fd92f2ca4531ab291a168ca022a1a888021a81bcc58a214808022d15052ea221c80cab01799d026a22896603dd0f0bcd4031444c0f290a41e2e25958090e012d0523)
(k 9 14 0x2093a2a7906a1e4d40d055c030aedc0d5ac56c6820a1a8832e538f472b300a41e11e80c6a4829790f4148084de5bc07882727a24cb8061cb281e13637935111162a0a882f33a008f25a0b46a2a799f08e792d1ac5c388ebb11c16a39e8031b16920a4927935110a4131c55a56a20562f9d3aee8786ea39e6ac471e95808fe2f35144723844c04f21782f0ec13d2d052311a926528819504d4f47702cb86b1b661492e8d1300f8d49770f4da8d0932e24b6897498d131b4a4148d09bc808ca148daad657f0b47946d1899891646828926503e4c643502665510f2b0045a0c4d51a010c4025a29924f26d51ad0296d010c4025b72ae15aae169d8392a878045a0a2605c04050f290b48e16bc97ba8a852438721ea243968ea46a48085a194f54465011506a720179004172d5d85e6a1b44c7f290045a5eea0e45213510a4046a0e213179ca0a1c369e44c04b5ac148e942f11cacbd144546279e90c4f2760c6ea8f11898ea190f4f2465e11f04ac149b054bc17d2904f4f201994c63a816941502a4b680a0c872562a2484941052347011e4da188051c5e2380f016d4906d1e9e48c1784c8d448a821144cc42f11c22d28e405496d3c8980ee969b21908e22a9d0415ac3d3caab782f152a83b6b1585e65a99190e0acd8bc31539f14c412f053d04d82a097bc8d62a9588c2aa9cf84163056d3507)))
(br 137
(br 123
(k 8 11 0x588190e4121c0d8c3bc068e18dfc060aeaa20c5d4363181775518733c7f754b1d43131946841c01bf84c031d446a28e03813411041f658c143c1183e84ae1b17c3e0fb18a52c50838965702a086c0c5511c5c0608d2d94032900e2e14a5b1a88080301cc4caa2328093a0529054132b8562b260163caac6821498e1c550071c051543e38948383e1caaa083e29870301c07751040e46a28e6a038541b05cee150564e1c073b8552682063a80601af15c547505130260184e3dd401018c8035512c0e02560e40203a10e2039f4132c76190723472d)
(k 9 15 0x5700784d058dc42b81504e4d4328ca2a473503f9a8040c0f006826a015147052318ca22b0bf41638d1687f2dcba34828996988ca29248920a12424a08289a88d93aa38622351c1402a351d244cb4042b23456e3944043109802925aae2880a1e6394404188996ba8a85a45b580241751447501150a21e438ea925a0b51c04148e94550820a268f0548c551498c639f18c633a56288ea318282665394131c633280a52a34a1d482ae0549010a2ea0154432a898a280a029c8a22e021451cee2e9d51e6b050f00ca2158781e5129c0c2e15a5808a88a0985f4705594f54425f380ca20b8a82e0a0247420a82a3a914c44c2f4864531130ac98310080c2b0f3a8d61945130aca26b5504c062f84d440200c5c028a468e11843550aab96e410082a4969963b0576e159ad1d5420add24149172d1c8c438aa62a61c8ec19158a86503288b48c0316846a2aa8f3e0aa82c62a864556b14406468e0a6a0e1486aaa468f8b4248a88c1710c3a88872901d0e0a8a288ee118ac543cb7228fe0a1196e722a6a07a920a152d0300c49550b44c55468a44b49050ca014ea9607d2328a14b1c81ab8a808532d2880e8a0314594010560365149a8757f8d5505a1aa35946400fa47726008d51acaae154d4ac5428a284551010a48a51351d4939f21914b45314cb44996a29322d758d13311b))
(br 155
(br 138
(k 9 15 0x2208918360652468061b046344d5402f1a64822383b8f8a5f11a2b7e03234447c17c260a82032d11c20cb84c145ba38822e5fc6c00ef5fc822197056f10405111c68e028455f2e0601904223e3a11d041506ef40cb5440a28211470f08e231a1e8ca9907952268e060821e21050a2beee6c9b31a223ec600cf51a00ca4ca00cf51aae4b852174c9e9331a0fdbd007a11681303208e9e8296f0e85237a89ecb829a116851e36f1b06f3d25c3ecc7c10cc8822d1f8d050143d1f11451a51a0187c1c3b6f3741b46de806dbc1c0c088f80da4ec1402ba9a6050f2a452515b8440c0a52f4e690300c0a97453d1d4750eca2de0a360ea0a231afe4b9143e6e8a28e229e87603088f83e118d054112e476f11aea3aa3e788e0f11a1b7f34ba8dd753b054b0274a554d8be6784dd41fce07736aa3e028d8ee151055c3fb96f4765c9d4dd9b130508c34dc9ac1f20d3ba0a2641478d2d01)
(k 9 14 0x1e1c9686a0600c74821a888821101971d46a2d06ad6014e4ad04d9158726a22288445108c4852358ad447a06359d4392b04f84b4051c089a86ac6479ac35a0d8808f8c62080a3e020ea6b05082d68e025b1a25cf43e8d0be8201470548f260022d414708a82018bea2fe23969e801df208b47c0051cb6362c20cb8031fd445b966b3a9e87c148c44809dc01150045111b7828a2319142a88e25445a82106242305712aaa2358ff82510a8054d898544123e12d01471445a44cb8a28916a388c2d1504602453b0820991a88230108c02a31228a288a5a0a7a0837eaa6300914451dc7505027c3363aa38ae2a3051c8c04b636942d01e0aa22ba2803a7288a8d635878d68a0a919422d3a9155c2d0b4bc20a28e81935878325745114a20c9448a5a47420a7a1db74721700454018b405540ecd43b01556b0064d8f544452dcb00c5a7646318041ef1a28564531954208b8d7363d2a80819962cc4c56098ad044da080ee8de42a2115049b2a8867a065d95404b4151c4311c0423e588e76008b42d6f052308c2351151f0712c115fc640322898267fd96f24c8d75770755101003262a9bafe13752d004012d8d1d402de8e5588a036519426320191764462b0a2017f09bb83f88d447f234a22628919680a391a1a8b5440e4aafe15a5818b404562c292a9663e0f978236f0308cb4230462bcb00e7f7511ee878fe2adfdd489236f1d45622d9736465aa21d5bc5a8d0de0719235d4f40f145bc5f0b9691a281c9540ca2fe2351cb40708f7fdd2bcb5d4bc2b00c1569754b01051b))
(br 146
(k 9 14 0x3b14e06af008281e32a9c0d040307814762e4c40254818c9686f0500a3a533d14c35065bc151d141451cd400a39680088e861f1d014d5040ed78378e4151d04b41c0084c14473c95e0a3a22c14d410d1c4431cb95e8e0a08e0a8223889aa362401504d4088165c6ac6011f0351584ce50446898096cdaa9262985341169db790e751acf865411051c0120bc8f23a1a8ec462c1aa28394143804b4f34a0f85a009443e356500602018f9145a768e4f8320080cec7c06404ecb5e41c131fca4752f27cea76190af41478b004415105e828a2080226209796d283c8186f1f2fb108fb223b78c838291876211bc79238ec58851c808841407b1882024580128d7828632882a0b7a362431a08024b46800a398c3f23a02b7c58de005e4463a37a3822527618e34df6f210749610634222a88c762d947c028465c2094d2e0ade0051881846be14314d904f463188447c7420828c63b1a8a2087a1d3c83a020b97c028e062883a05239e40c5ca3885b946916bc8b41312944d828635e791d0148b774701132d61)
(br 101
(k 9 14 0x151f1e83b237900ade1ed0856437953054dd3782886513d03246f2361d90a79012187702d0ca8e8bd02a88a10e82832630a0462e720788d448a5e8640c69313d0022a1440414bd21914c46c1183c062b5103b9b69011a4c5e44c18ae43e45571588c289161c770d9e4041b3a8553ba322988993e571e57415a1e7435b7530aa289e988ae3d152741557791b0644615e84a75e3a07263083e2b0e48c8a823080805751fc1e5601804030a60723720ee1e0aeac37a12a3e53610261e565b8040ace5c4273e0e70406019b05d148f2c00e563c00c5c3f2a03c4c0584012b00d7607dc5cb3a4676018be1d930780f4481ce8be7f07813d96f0519470228e4148d043c8148c04571592a1515fa5d445054288d876bc0c22d780856820b7a1e48c170fca9144a8555d1e0a9e48c04ec0304682724505c3e0201804454105192f)
(br 107
(k 8 13 0x948bd0cd38840c218840cca6271842063aa8a389b71a3802520a1e802362885350ab807aa7a0c95c6ef4850a2a67a019446cc4750ca38e228af98cba0c7621e07d0ba942ae0a4026f1b00614033d19051303e0a010020a360a4140504d4c31028d9e80603422980f54e065113af3182b781300826513100416bc758414804012f0a40ccb002becaa28e28804191e802365200852010328a382e511482917012f0523)
(k 9 17 0x2a955114f2ac60bc04c153aa865132aa558e14630d6dc510d58d4c0108d449d3a80a6ac7427a2dcf44a8f5c54400b08f52ac61c5452a911eaaa382f1c93a08584460ade06419230535001151e8c984463a2ff14e1c25d787ac60f58e14af04c651513aca4736098d6cce685e41194a9c0f6302891d08d4de8e539453a6a85fba0a36060d8c60188d46849d18415bebc15d75461c159843c47230fe8e0788e4796a21447229472746c0c0d8d75400c15d77417232f011bc633529c2f31a9e140318c3c51233da11bc6a1bc0c30b787b181e2309be1390308cbc0437818561e2f4ca02ea07802cb9b1433eca46a28e831217a5402cac78c63211c1584471be062f0be566c02cd8068e0288cbd040411c2f793b2311d848f0c88e741925495290772a8e20979184ad791cec42c20ade056bc0234954c4028180a03362198c8e118f4bd04741908c33962563c324a919d863178c81917ca91829a801bca58ca620d41f6219150cb8a32af8693b10994c40f5057d8c3b3199405841480f2c2f3b0f31eca1e42acaa211d9420814f4bc048c031e85e0203b309e8a6cc778e4827a038e0f483660ecf404bc190308d451c32966012f3b30bb823b0b49880328a38464d8460300a387a8276192f0595a11f))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch170 : ClosedState 0 238 (0x80040204010000000000000000000000000, 0x131134b3998400000000000000000000000000) :=
(br 156
(br 123
(br 137
(k 8 13 0x288db0bba864608b95968313b0bd552b0f05c0fa0a655c012b151d42d0085c64152b01a8aa09cabc98a1104e4b4f1064473e00959aa3818031f0ecd2022a8c9b6ea0540400cf8547c8c269c80c621890a0315012b65334ad32b4805db0bba93e323b8d4694d5706931650c8039f0c5a4043b809959e658d40f3e1e56c6348ac537b041513de08f70a39010a2394103c2a079c81806c11c80968a63b8c43c29b18f662d21ca647b65154d0d03cf61a9eca30e3d98803c8d7c231717a1e152ba111ce41599030ca2b15238f70a1ec3eac470a818081f0e5429903d5006760687988fe99154d29)
(k 9 13 0x6a8e0d574a61b238391131834a647410023203d3e696531bb8616514988ca191da3d08f8360d8693e4f818351cb403eac440f510a36631088f8309ca09680a03c62aa510c215412d0c407b085a2be63f221a07885410f444e4ab31184560a918363d42bd87a11c2888082b0f5103de3b31ec04613d988150c2621e72a206961537b08dbc447d940b864620111e2b30a887a38621100944f401cc262f60143c4614b31ec046937888fb1ad81d54c28f415a08f4b4299eaa9423487669310a8d222a63e0a92e1b012a80a9a54c0c7c340468c6c691a4443b348468c067a08c282b8501e2b85019eaa81a2308cc2763084461310f1841a0308cc2721882272b62a0e43408e7b0b48fb282a194561403214c4188443eae5ca103c0607c29884ccf87888657f4c8a8d8651b0ec1e621d9321e2217c572199151f29064022d8fa649931033621d1100d2b0fe1addcf18461079f770067a01c298862291e9523e221e1e8aeb30686153111f69634d))
(br 143
(br 88
(k 8 11 0xd25f1a4d4560adfcd22d010723e0f9e61c0734808325532c32f2566285a795f1582e3f959a404341f3842e2b3480a48193269398698b4e8347323e32ec2e00b483410bdab92e398aefe690161d31a4010d03602c21c8cd170123072905b348f866918f806f2be34864460cab9a87a1ee145b1ee173406f25672068d2c21097d5c072d9a47ccd1cefc66ab864d43355dfc0656aa621e79a7a368f4310c47ad37e34a347a234618863b62b2fc283d2b030165)
(k 9 14 0x8b7018b004641b4e4a7e2299b50453070d23462790c4f20e18b6855589841923235cc6d0701112905622298562235b69e82b1136aa8be011b5ac5500958380e1cb683901158885f1a8ace5e48d94550020e6d3d0c22b53265b42f9acf4556d073110e3515a981de4971a8ac190e607192bb10ac74458c1f04404438c87c02f21dc7c2746c1c0b83bb80a4811d1086843a95db422fe10b98367905db4791f07291fc018f359840087c44f2462091ae62ab68841b794c5fcc2aeca760d46d2b551b4ee1101154428704404010d790ea0d6d108e62e01adafe5531085e4314c8326a1847923ab038c23c919fc0e1a5d9e4640444a408e88aa6b0c838011107caa42c23c8451a806ac448c23062da0f48c6d0711552b650da561876c2e064be0f3e2b7707a0e3f8f484070adfdb4c43506ab60e2179162ea0d0c91e0d308fe320247864d4553280eda329e9588b187811010ec7c8b004ede45f80c3c8195aa85672368da5b8e445fc2b80c45840e021a4c954351f0ea6b8b07c360e01c7c7a2202921e4ec3100676f352154c5b45515cd48b06cdaae5581c6d7f0d01e7f0d610111290f2089e4d456722b9acc20f8d456722fc44da308d4579aaa620f41c7f0380e14bfb6988aa3d234cf0d1d4ac6d577f23c3d2b07034ea0f8727b9e0fabb08880b287a00e5d0e3e00c5fb2d19e87a556d3106a2b5316c1de45701e2c97008fe561a2cde43f984579e1d3d65116369))
(br 138
(k 8 12 0x228b45c3e108b46524c68a81f490e434cad22848b6e03a8bc60381e8b8290a0b58a20c43c2a1a0aea22aca635b0421e16a3454215382a4af8052104255311f00cca29450111f288228acab60221e05454914451085e4213ca394e920603c4455210c454d2cae72e076158b1b0340b9d8162c45d083a9dac538458c6903c23f3dd4cf1f69110ab2ad8071b2381b06dd48e2223d480e47152911c414588b1869110ab2b980e37d383c11ed9b6ca2a00e8e06088f88ea708e7b4869150a44411a7054901)
(br 153
(k 9 13 0x1c5c653b034ca588fb48793b230ca175112634032d1500e5b1f169440391a280a9e8f8ca4945b308e16bc8380ada248a818450708acada0b452da2a62be0a22aca0a84201d394e468a92088522840c227a8a1ed54fe1499454c5b411b28512a9e6bc2206e72e2388ed232b984401a4d38753b3483892030441c11656d0a401a4d394e01925dc753fb2b681906a48b98b750755092060180e5236b2ba8056d00f66921a0b9cc5100ceada01b9b2ab8a811c5c1e2c731ccda5208b2cf807471b473790304594ec473c88e799d368e6221e36828e605ca41c6d39a2d3aca2a46020185a53805b30b129a10315014902a02b60a51aaa08d94319307822d20c47b4222684a414d0819245405b4151680a0f03c8c2aa21880d541488829116d28403290f50a49651501732b)
(k 9 15 0x12d0a25380cb8561680a394f1a920065ca78d234a4cae618d04620798c63411fcd20f312b194a7290697f0d15a480b68620100594a71582a9448d3680d6ab81e56cae600816c6996056d010d03c738d03c04ad245402a2853456522c2a46d382acae600b0e01291448a01656d03c8e1cca45a510da56022a0b51c7a00b682a49180f34a487665076d362ea13fb6ee8f0b9a41e1a24b581da48f83c641a4ec696503d1669758f0698f6514a479f22da4edac0788ed73e326a194d5261946d8b7f0bb48bd08d8847dd47ce8c631088c8795916bb005a42d09346125b40c04345f078b432cf9a8a70b81808c832122a255b1154643c290beda0f651b40c0451225246d079481e188e77c32ca1fe2c5500b28824765a2ec4013c8c819a958a86a00401471706a521a847a11a80b2cfe68321f1b42d47088083e5e845b42d2a87c3901f2495f014707202f2060063d94ec3d05c56da2f8045606864a42b6547004564f9a888025f298a45f65790f0be2b39019442895878b48b11c6d9c949967c651c959a85a6d2d85a3d36a48922e368e649125b40c6d290ffbedb652b01152307)))))
(br 160
(br 138
(br 131
(k 8 16 0x2344411152369c922344499a7631e407b8a886999234122a5211ca4ec0d8231a92aa5391a09116301eaa3b06d24311480e110f236658eff6451152a76b088184688aa8ab4e932e188deae18b58530e9e9e449470711fc8a8b6f51af188d8391669156344407a36cc553c8191a222a83a0f5146bf8c45b521d406693d468e2690f168a8116b092063a14955fe9c4c9b04c173494b59243d3c8923a1d8768b172ed251c031485a263c9d8c42d1da2c5c6c1c1314869090741d24543d3c8272e098a46c2931876923a0d2ea2645b18ea531a248a4bb46b18488808c60784c045103d7f0120b18f66f104745ef46f07a022d173b0067a0f0e406f20ea88b4071d8ead2022a378d67a1da72f)
(br 155
(k 9 16 0x404a8869012d47004012d1f0d25b1a2a932411f0823a2096a884603235fc09c696808031d034b44701751448d00da40424540f02d1f2faf1443e45410ee630f0bcc6fe1689808c645003ba008e831bfa88b4bc168b8040115a13d1442d131bcd2170b6ec051c551c4b957b7a89426f4507aaf032d0de69dd02f5f34eebf95e472d011bbd07c208f97836178b8be2f1f450823ebf07c690a5fc6c0c4daec6c9b2cd047cbcbb2a47c45178d96809d8360a9057c079dc76018b6ed1cd900dfc5a3602120e01836aa0b3710f1ef180c3d2f1f07c0607cf4bd8c630067a52171dd1a209e8fa2841471fc6c7f209e82e6f1d11c389ecb84a890836632288a17dfc04bc0a412027a008027b2e1f0be216f008be01091b03a709b5da5c74010065c24f42f0420e41348e8f81f2adf81a261047d8c1f09912521d018d11)
(k 9 17 0xba110793b0aa9c423e3ca8c2a892d1c5146c298fca8010de711b51890a9036f0e86237874f664021bc3a36a2a74526c8a5d0c42a365a26008443b1097c9b951f17422008446d14a4510080631008f831130096a3822003be38ca8f25f4a9081a085f008232b161e83c847c088ea2b181b08a898c1c8a40c040111d440a9cbca25043d2cc821e0100c03af089661541106544ad090404ec4a81823361ea0908f83e1422e3c9dd781803c07422e1f954100c9541012d0749b0107483420e842b3414d8f83a53abc3b01a12843aea15e1e01dd37cd8da2978512f00801851e89907b8802d2f2220f5443d7901ef2aa4214e06c651006c6085bd46bc7f010885e238092e0098e34445108ede8d5521418905e2ccbc04ec9b0ab2e9b7b1a446551d0c6831a22318042f3b2988d0d11a3097718b002d2764c9a4340734a466ea40d1785e034e0727a1d4681ea0b187b88be2f171be76de423e002311304c130b8ec051c03208d23b012f07076de04c7602d3525a1692e1445b5ea620a9c425ede05e143b1f15f3699209e8e8831a8ad60a4152f8187137909894e023e00c04b4010020e528a05263751f2282d228ddf8366f039057c2d05a03471f955d0a40e0398c3f36038071b176c736028a0083f2a598f402956341110aa534d8fa341447d1cb32294820878f9158f642103e42a214a2cb84ca28423fc61143e4282be3188e2933441238443d8e7cde4794fa63b69016b09)))
(br 123
(k 9 13 0x50b181ea8d09786a8e1ec446a1aa98193d005ec6a0ed5dbc6c37dc83238919aa38360306c040300852233637846193514e3d3b108668504bc7c1f2e942298f80601808dc98065c8083e19158267123354703a9b0678c0c1d4d8081705c05d43e23412f2d25cd73518c8e0e054289eebd4d04318375c29159b1628e31b5c9b0691c5504d4111054c310080c6c00676e26a8e0e3e0f854150c8051c390d15c1501d1c1a6a0a8046c0cb424552887c112883e5e0207d8c241e87d042f012d15c562315c1b23130823e010ac46388fa8823390096a381f1688e1b0fa8b88681f516307c23a887d04025e6a288b413318296177404bdd42d025c48f158987a47046158c1904402ea16959787813510bc048c024c4028e08b18025e3e0eb6064f6091b025743a8548e6dd764c00bf8aa01152e4822ec9898696851019481f009470cfe0f4062dd74c6b40377150d002a22981b184ab8391055401a887daebaae01c2a3e15c5415710301cd32e8a948480e19004a22900d04b63883918a2290063e76010a406aa128e155ec5a2e9549b5b8a21f413921c133e1c82aaa1764c4d5c5569bf16c1c95455a4510f81eaa2a82a3f2326145fc5d1c8a84b8868094707c0f514100e0f515301e062887a510f415563356d)
(br 158
(br 98
(k 8 16 0x17292a9e45a3687b178b9494e088d86adaaa5b8a5e40caf056e21307cbd040a9580540c5a8e6a149e45a57a2388a4062d098ac5f2c710f85414af8d4262bdd1c4262b178b1766fd10b45c64491a8ac54844823e2d05a3ef25e76721741e261a8ac71138b03c17f4e42f8f07b1e56e207882e227ba0444c031551ee20f148da277ba2a20b54e2637803bb2e96af81b1e97c5d7113510d42f1a8e236065389948362906c0c5d2d0b44c20b7806522d2f174523caa8b0c8260d9487a1f0befe2d1b490e51e1f2f0d4af7417dd85e2fbf904b15e9e5525ade2a84903b1db04c9256762481f492d1adec018a77c5a365091424f587a822dbd1cb3a76114a45f49192f1701)
(br 93
(k 9 16 0xf2897b0e85a891b0e362571e5ac0846eecf212863c8d6a639a2c6c1b092b00c02299e8e603791ba3d7b3796c0300b980151188062a5a36260783e62431a81e561456cda3686da32d310366d7f1683c044c0ee3c6c562dcb4e69b5726cdad606d5c3b29b5b78536b159a8730fb58e82a3b074151b2d02baf1b732ddb4240e4c38818221d7902206018a8d81e0046a723d8d66ae206da52298de005b5edac090f8a2b60ac0c2b2198804b46c288b4c40222544012db90d6de1e0c5c47c4596276d645958240cd51c0e818043e00c5a56019445a028e2e4ea3d0100601d505a0232de006fe2d01091b4903e3a209cd4c36445edb436ae882731ac19116d7b13104e61d04962539e8928e1e561cc3588b6d188e6d098187c7320882da6b2c4ac1cb68e76e6d97e036915a08487907e4df1e2b190f3563)
(br 88
(k 8 14 0x3980f737903c6a3e2f8e226bd10a883889a8968045116803179c8081e2d1f07202d2ea178c406084136d9944882211f01a88a2031d406e6148bc7dec290986ebaad8fe92732f02e26249a6c40c04208ee031717a0626a20077a26625d8772f0980c5c04b55c2240e9c3e05c26625a0b40606c0e9d242d06cae111e818b808c8a2010bc030a0083ddd0c87b98e63153826a21484c0624122a226190f124f60b8d808761051c412fb11e464d40cac310ad44b907835390c4ec863e1888635514771162862b03a53350b4711f5d0045f15e88ec863726398a66a8e0608f62a229dfc045a008da485d75078ba39031c47c39a246d030d47ce4691580d8831890f8be3103212909)
(k 9 15 0xacc45c31790f82e8a0bc5c56a21fcbc0603460482e0608804a401496d07c2480dfc04432cc02039300c02928b4e1151c920a55c450943092065e422158c910d8c4d11a94cf5140342822033d188316f0c4751424818c4b45c6314cc5e43583ecc2215c2d2b718b1d4af298e61ebb8bb58f65980c1b7f18b78b55c046443c312d2bbd511a42d8b5a4e42d0b4bc5e864b46c5c040116892288056c8a00d4435459100cb4f4291680cb7b5a98b614805cc8a2d2f0b4b16b0c9aa386b0f06a62e62980c62012d79a91040220851031882e02365da10c47a188046cba5a089742900b4864112e85dd4713482fb0062fb8b0c8bb5bd8e24714c82c61918c1123cf9c4d2d66ada14acc8f01b6f57993935cea1587b1836730887a6d630da178d8894a281acaf7b320d6f60fbd1e9b4362f121e9b58c17b9bc81801a087b6d7f391b46d411701a713))))
(br 153
(k 8 12 0x2d229541f1685a062a1085f4e0ba625a01155b06226378245246898882d750041206026e40104ba9480b80ba978a27b0ac1498bd808b4ad8d0e23117d9dc5613262ae63991a220d0251b26218631a018c424031480aa8120498804011ce342e9880406132616a3431009ae9303090d1514451310c42e5501044625592675730122c6818c6c99689b68718ac5ba8804622b93150be9d6c1195c122f013c72615403262f2b1573284e6691a72c011884887571542a13263f8545715e241269d7044b69934e58511487ce43155930d6d35)
(k 9 16 0xb421538b634088082a5ab603635b42d026dea60182a02f68d730a273b35b82a1f4111a922901090a26353144022aa700300d18e31e23d04c64780b486811a3576d0069334ca2c6ae01f4e078ac998cadcc510e40173290da1e03db5fd8c24d4091a8a736bd8716d350311b16398e6121e5bc0d4c6f2190d7863853988642098da7307b1856350981d3a08d234bf8b47f1a4b62c3db490a39416d0033924a0d3808862b11234b6898a4893485682c6f61b4f2e6369cc8be31588273458674d8cd445ac15538a6a7131780328a3835b46d3ca4c5e0bcf4adcc350682e358b10e41b31c42e169581a98e21f21c2601171ccac6a222247c510346aaae2224e60601176d0e652530d41fd1390342215a08f6357355089099130e1e9581a08bd3b5918b673000a8cb91d1a920f4f2a2b60436b3100a38f51a5a4688d7f168085b794698b9d491a28ad824b19ea362484318056ce74e009510d2ea08430916988920b44c69b490dfc34040904c737b04988e60d016b6d0322b04820a885a62e21a2f5b0565ee605e028d16a48012f00289133ca884289974c4025ab61890e1551b7e1a024984c02095121c49c3899262e89988130d012d6d0b51a090022d46c98992456bf88d04b698948393d1697b9ab8a8262f14e5ee616c04d44aae2fe0096d4806a1d45c4168a4045db41cc5e827245a76b23a5)))))
(br 138
(k 9 14 0x2574955b16edc7f03a9c28bf90a481f093983e455d26c58a2c33284cc31444ea44d0fca8ca42ae0bc74366b07d869907c8a23515b2244d2908c23510fe181a578bc1b7a1187c6b03470890d453117df00625442b6091f470e60659812063e4d79b1003171052b337a10834c4210984332f2af3e3c9940e96cc41f14805e6bc1d2f0732f1d03e0eba0be9d2ab60f43e4707006521f2153a4ee83600e037a228b58662009ac074d39bcd791e2c2683852008a6f489018b5866200bcd78076b0b446256447d6d1c038080329008123e8e0187de4be7c0332abc9212a06525381c0407578be7ef4c33105a006c442075e2f79573b01c18ad9088c23adca92a3592ab68e1ad54c42103bc868c6299ba3b0703ebd5b954716c131783bcd88782d0fa4966359240c654d08eb662a61682f2d2dd1892060098a6300bc86506e2988f96e1f3ca6838019487ec401a4b98922d925fc069c5d01a3a9a005d49a1f5b9506279068024aa39e4bc744d5389aa1071b04cc6098045a2f0705e7201a703d322688e1e5a188fcaad80e06d3b5cf836148065381cec04ca170b52b337a4c80c5a0d311321d9944c1c73a7795769)
(br 158
(br 154
(k 7 12 0x16c0322a99e8015514e547c45009346c030bd150a268925e20a980353d53d00645531bbd0a5263b3490c3d219343eb6228951f5b5d1a4951d826d243af531a42d3b21b1442169144c21d7a98d9880fada19a4ba2f0d8885ba126810852760686aa289cc53a081934a310cd2064d2d1379)
(br 166
(k 8 12 0xdd219a44c1a4b44c3c6910cd292760bc37ba211541f9565154421e07cf4aa023a23f2a761343d0be547caa760192a3ecad31e2d83e450184c5db705a3692761893401550f190325a950b42e8b0a45b130bde9122563ce595c4130b8362f470885af21e1745e8a62a9d040106c5e8e00bc968aa010447e54ec8c22988625a491a41b0121aa8478b968364711ed262111f9509)
(k 9 15 0x4c148b4a279d10b878021f0197a792d3b231fc2e0ba184865195ac1326255940fa4868cad60043e1795096917e8536b10c34350d4289ab883c861a1ab58863487cec25546507c34009680c69218d2763e132a0f21b1e23ce5942e17ca40f9e4344ab16ac1f3cc7b29c97a0d0f8bb885f470bde4bd068b8791ef8aa2109816c4ef41379dd0f0aa010f9e774ecdd03c3e7621433140fca9db481e1245e0216a547cec8c0f35e2f14d1c3f6693b6b002d2148223e2387d54ec954309b10f21e07de88447178d4ec0087ceda42a81f5b950781d030fb4b28af292551c95650021f952f3b8f0f4aa114744c5e31879d13d0d5543c04cb4ef6464288f29aa600c9aa63601ce8818c802768e498b6169da3ca9a918f2a1178622d06431651d9c8114d96c1fe1da3aa9ab581924c2d01a39d9a85e179696c0051c621a889d88e2f5b1f9509264993d2a84cd3950b7a6d20d96c860781f8216c6a1ed6aa16dc4860f950be891c88a2ee23c8791ef82ac78631118de7443c64367c24869ac12232540d35aa8aa2925465c53923254d64a918bef8d609b109a550b44c0046d27c4645f09203621e4b41aa3844f2063246004012d2324cd5acec492c5ac554a84a189a490ea1c360d18a11cc4268f3b356b06aaa2a83f2aca2a8072a8f1709698b)))
(k 9 13 0xf34e49b98f212248e6098b1069e9445a9e948c499a63c3b349c8133280a1e340c98a98f34e1150ce62236068219a525d4460d8b03479034c5954c23328190f63235248b4f91636079a634344534d51443e4100a38a2625285a8e03c0451319f1d6744c208051c8c750361f6523022231f0446c35342d8b44fd88fb88b62d1aed19d0bc9d4fa3d88f9d82d0108fc335cee744e9de88fb484ca85a4514c22e61045a1273022317f430b4e6493b5503443124ca77160a4ca361a81a651b69218892e14a190a68179d8f81a2f2d0352e148da6ca822004f211a910c7903a773528c5315398a11731b05af23482acb989e43b21c6d4c58824306236d2229a18844311464cd243ad0c422ea0d3a67a008a46d36544d5c1f468531cc86bca74129c06f403168851c0329c041341790d41acf878fe13690e6e279431105b477f168867931108f34f4a29a9c2208a9c132396cf86a2e8d4eca6209e44145a7931e43b8b53d291879130f6f28d29026d234cf868690d0e4aa06c69ac58d267826658b3133d16f2a61483c864218c9f21d68760f19426d2727a0a41b569937c62d211a08f882068e94de4790e4ca3e07d9418bd8d4a42187ded8f1c3490ca44363538d114d6b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch192 : ClosedState 0 238 (0x80048006010000000000000000000000000, 0x20124b3b98400000000000000000000000000) :=
(br 89
(br 122
(k 8 12 0x36062e068a41b033b0b41b032702ee21f80cecdc530046cb69e15c691a49c1cc20056d3c345980e4fb0809d81708366760ed20680627e84041d3cbddc598393c3f24cd4360619c84a42de89841ccd802365b4f0d154031f94203860fc42e21f020a2a81a422d806550baba78210d1482e1b03371543d0a68206420dcb7225d2642f488840d04e6045409c9e7e1393d6c343b48974a429a087ebb02175a4073b106045b4f2f05db3019486a778393cbc9d1bd3bc60c83976045c2d868070f0fc395b4f8116cd2812797809022701c6e7601e043c5b13a528137150a41a07c08281a1f8e23d1cadc080e1cad9792e91294f2111)
(k 9 15 0x1643ca97d23c6ace0e41cd70e4ee259a446c49405058160511e76d20e5e06446043b6180f4b77061775b0ff8220bd3ddedc6188807309d8c2860d8fcb69eee721783c614306cb69e117d0d0100b664787e02978782517bb8522f0501e4a2f113b6f04a220a8459d9288cd80a252f2d9a8a9430bc7e5b0bddc1782d49c99cb4b30bedc8105b772d0df363f11252040a5b2f39015d0721d819a83c0321806725a077624a0d00c64040d0f41e0d96c049e4aee0520e4f750f41bb3969540232408b69e1a094d4290a45cb48c143b0c8321e0b61a86f6066041dce8fa324a0d0100b364d936526e29904230ccd929a889380a0641420818a92822814f05422b60141c018ca7c78723b0e4762206bb80d3ba780e771ede018530156c964a8117f7825112043082876224bdf2e12c945e81411dc2220828408a81504949e3eacd6dec018bddc432788682222b98415bcf408928b67b2040e996f57166291101c9e2f778f02302408141c0d11e23029e12c0b9a4a321e1280c5e13c3416d850c5b4f2f7703c1bbba19663d77964060966cb7569e22408cd1925104395b2f050121))
(br 101
(k 9 15 0x151e9aa153f03767d51b094ee05c1c1e9caba780325278a90e278940c2f278851308ce4959c1474029c8b239871c2851910a3272ce0c8a41b8c9c8dae9021a8320e5e0bc144b01e520ab605875610297a7830a7bb8962a15984149474811dc375f1c9284b1312e04812f0c24b2502a05a12f1d13c2fd51845434bbc27e00b260297a789e15064132b05251f46e0396c7e963f80d1e00c5f27207245dd3cbb258a89e5b3382868be48db815ab2900b565916d5ce5746c04352d86a5b3d004fc338c91e5f01b727203011b14c3a08d2c0e0d5b16c3ead9e80e2592834fc12a58460e21852722589e72021a37ab7a00c022794ba84f004946c340dc0c5c810d8089e0092b38c832292a45213c770a32260dc7e0e8d818031b29172305272042f40a78673d13c031d4aece0a3652003073b052b0f42fbd01cc230a7bb8412f0bc6d641b13c0724cdc6c4f57bd00ed201cbd3ddc810fc366e2a062e0156c2f0642b027e00d3c4f772047f28c0676520a068bc0381151b0109)
(br 149
(k 8 14 0xbc27024becc1e93824014ac26142841a422704c8813d0c88e8262704840d98543cb33d2197ab11005c108c2822138fa3a4a2089d0c4108412c28a474465ead54a901222523e9e82e028fc3c220445c4f4081429110f0985631ec5e3d2e46c178489cfc278e89d2e279a5327a3787a1bc73d8bc66a64f4ff56f42f0bc2720424724fb3f050f47e09d1961d0c88f7bc4407a044a220142a523e8571c2912c944474050a432224e3e8817d7b00d4f40be8a4465c9b26c9415c70122af6375602004125e075046f0e888e1c13868417f09c809f8ba090945e179c808d80555012bb662a85e7282048096309d547446140793c042303c13c620804fc210097828191d05c240109c0a3a7e0a474027a238618c641e8a9082e15278483d4f019959)
(br 83
(k 9 14 0x2e87402409bc02829b0740f00a0a784201370a4295d4083a57409783a41030912e1e35094114f1d06a6e0a8449574111dc5d0514282221e028444108cd9a90e410189e257701d0e410510444749c350a5745d31888e20a846047b03c458c812f15d0211204bc270393c2a05088e81a084c293220424c6210300c508240d8c0081928e8028080a434202928390110a78034f4084979e8ba04976cc3528c242105c42132e028e818178785e9eee15072060a021384e1e23028342109cd4026e2cc0f11290908435272e8723789c4474b7044e404966c6c028229e420c60a08a78a10315213d204392aa78054137ae8a319210322305270f09c96508584a2a0503910a78698c0525111d174827b204c61a5d43aa3251dc2a052f0c22b0508e189f338212cc22605b1a041d06456966109ec62f21ed0050b08b181d612fc1a11dca31e8285570898170234e8c944f05b18ea0b2fc1b712ce1131a47a5e1b83c2a0ee19281d0d237b141e10339013f)
(k 9 14 0x90258c40d09f4049b00ade0884a99f41904834938dc5c1092824559c129a8443a00a42190720424bc068644014949e3a2a9383a045021d39152049e088bb184f3b8b85e1a8e8aaa84c290a318244b4202aae4afa0489e817d00a8121016050c886427d070102b0213425e0ee1109170c8420649c422ece1088b170bc5425554cf40a8480a849c8c882094823a2200513128e8c8158109675512caa1705c258c0f59c740eaa9381e0820a11071b9e823320f4411d155523c3a0dc071ba78b89f327ace4213c840d0860454772147a2203c9e2332c61dc5c8115550903082978e8ee4e408482f0b40a087a2225954c227108368109084120b3f11915a588685042b03954990268484c223da13824a104888691d09e5e0ac08dc24691b824052f41e13901033f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch198 : ClosedState 0 238 (0x80048004010000000000000000000000000, 0x20124b3b9a400000000000000000000000000) :=
(br 101
(br 137
(br 160
(k 9 14 0x4f1b84b1b1c574010b7527c6e0b2f8c84133806e4eaae074640354a88a2e24601206fe0ccce01751305367b90e402063206e760d8481812049db3b88f609338f948020f148ba261da8c3ae209b48032f87c6c018a574290e8d835a30eec8b8c8364b04ce217006e217295d750e42e1b0ce021b4b0ebb700ccf8452ba04c1b29ad21c360f8a9d906326aae0a687391f0ec5406c55c4ae060d94c0fe69471535d2909930410056d9607230d202126a004ce039b93e299d230b00e7249c38cc190488d9cb6a60d4ea1aa767c9d0b19b5a193aa745c8d2ca52976c55288723e29710e402d21982ece325282627710e4523300c7ba8417114402be1046ee2293914282509b819188319148d26701095d4703300adaa82a0a89864391f16c361ca3afae8a52091d6c16ee73d2c07e85f1314d2952511fca4e5776c04672b6aa1444c1f0828ea27206c0cb967295d710cc53930542411e08cc0f1180ad833dca5a750e373e21e4c0fdba08fe930e42409a88137139410bb260936504091b03008ba048d94d9ee55c150780276ce2a2fe4f390e45c9cb38086755198044da4341d19853131c833bd09e3a522e365b06633804669636ea2b402261914cb94b1b29415015b0d17c720319c04013511d6c8ca5438938729db87ea5012dcea931b5725)
(br 88
(k 8 14 0x9312868cd38c895a2e126a0b80dd71286b2676ae02e32365b06cb65d0d1d40de92daba788bdb0b8665b03c0f01a114928028336c4a69458015b0ed4e7ddd3a1a00c831f04c06bf3e1700342a525190942e4604c1d0d12f481341198662906894056c03148ce1a25295072676ae9617d224b2e8980613eacab33131906426291a667e9930332676ae1fc0c0129230b0020b5f2ac4c8b17d2c6a0585e740c17230175d9d017711f05d06066a120067107eaf80613510d37)
(br 169
(k 9 16 0x1740e1981c1709076560b84c99a8b62d8681d3c27a64d21493269398707282015b0d03b7507c699d534d0702e75128e217070f03fe02607870099e44a40b9484c98ea09024ec2341e68539105d0613273e01c261a0969352700227918694a018fc3b232b02e133a1d90c9e2195872d21aba026a20c8ecd20f0e0124ce23b0307762830773e0e3e6e8ec8cd4dc2315834010047c2e03958c8ea17c3e01f10b82ae884fc49464ad4599e094066a07cd192b9309f0ddb0b9260644602b64a064e4060739eb602561e1286429033cf297507c52133b86ed9b6250cd7ca933aa80802018f85c5b25233b04c02104ce33129c866263f84c043409aa8722e15a0d910f1fc4a7245aa44c04ada52c4c804862887dc45265802333b130174f09cf9963b2913c0e3fb2c76533b1eea0e8520980956e439338ab7214922723a2e2a8f872268071d7c64018e4c12f80d083a352593f0e1ca7e75049d0ec3238a1c3e7c1c392886a07066757cdc01292315272671543c2b4e40666323f81e0e1c818bd549c872ce26021fc0c03b3a1fb401498dc660791292b0b)
(k 9 15 0x9170f882b6720350dc9848b84f17190309a7267198ae865489e326e260975a2e01cdc965652064194f1b0664e6a14cba9eae15cd22e118d2561e148ca59282085a1d5c1215c392b0112cae27838245c0902d5e4c0c690ec04399915c56270f0d0ae4b0f15c5c9443e5816f63b05c760b8043e440ba7848ae0ea535d572da780e0d2705a1948090713d5c1900f4b1393c1c6e0d92c1b259b95e4c5c0c270062e9e0d8bb3a073708c2e2b4b00e5d932593d5c4c2708cdc41a7ab8120e83c9c5b4f046369d039b92c45a4e0c9eae2e2580e6e56520c81c8c88c5d3c0b9753d5c078aca40f15e4c5d2c9756f4570a6ae9e07a58278b806f42b430b1740e4b3716c7607866d29613a4b011347e6656570edd42c0ad743f1b8b0ad2cdc2846e278c818e45c0aea40c4b05b3aa89e0768455a51c8580d789807e7c8309ab9d8561e03d547213694b0ac1f28b49b80995403caae07c056d3c345702e1f05ccc57069d404ec5b0f0e43b170982e560986b4a58365b16c340c8042fca5b574f2577))))
(br 122
(br 169
(k 8 14 0x611053c0dcf61c4785ca50e061b93c05c76520e0a4ac174f3791330a407244de0d9c3a828ea4e0a694dc046c6905d3c4e0764fcf0d0fe74dc01808ce2b1909f72520aba5c84eea14614751fe0a0802e08413f549461644612f2b4a4056c0bc985420c5dc417008a4ec1e89f070317696f16d3e0c8ece2038bc98031769270cc8320c2e2a06588e23b831542e019d8a8f9b8b60c80602008eca6e40046429c99bcee0c7c14d41b8297c520a8331e0cc553207f442a02854dc657e0c0cd7c543717e7c02b38ccac65542b13e3219c64ac144280d7c5404031e800dc83e4063d190f4031906a37011497c7a14c6b3e290d4dc0f364c3d1dd44375681b88ee2a01a64038f0c86601948de74335b8660353074f1781)
(k 9 14 0x142a65b09e4303338e24101d3cbc015b1f1321a2f05f179f32e4c1f00c5d3e04fc219485c4f1917c4f349c8520602363793c295d09c9e14b38de018a53d5c745d2b8018ed083817074f2f05e827d5b02f031701c6f01a7e534f57104fab67a2ca6421c3a7d3d03178b906170de068600c5d3ca46f56f46f278dc6f278e8008c23e761c83e0ed2de2d8768b1b37057013f002b63e0feaa7868170f838020fb460e61170047cec2c85c033e8f83b481f4f869bc59009422e1f1bcd216f4c5e74308b83eb73e0e9e5e0fc045105b57039be7c6e2ee22887e1f5517c851f01104072f0d96c3f14dbc3f29ab85953079f06d3a6e2e9f02ee03a1b43590baa61b3390c7c590c86a209764c7c192c8e8010cae9f83e010c8d8183a3f96402b6218046c413387a365b1f0d1c4b60b6a2723e20dbcb61b5907b5cbb8d8fc043da74dc1f2d8021f3f9f0fc6e563302074ce03006ba0ba76ce3a00ad95d085d3b338f8911c40cce7201c0c03830f9225319c06ba56761c6ba0633430ac046ca414069f85393350743b08636072616d0c02520e83eb61b0d0516c365516c0d2f6103a1f8ad431b93031541f430d03e861729574f10617031c4830b818be3b671f1260d1f1fae81c5f47c356c338f80a060b87ca41a366e0683f0dc88666701fe33c2a0a9af83e1f83e5e7aaa0ba363f5f0117c5f1e8c89f57178fcb63777178115))
(br 132
(br 160
(k 8 14 0x6e3f2d83e018a76c071bb89d85571278e2b61e004fc2e838946c4100ad8262d926360e004fc5d1b4f8f7500c015f19c023e06c011980cfc3e0e07c1cdc5d0cc7e1f018da78b83a05c046c66589b8665d80ad9280393c5c4f06cdd9c0c1729d91906a1d0d928021b02666015f0f8664f0992882e2b61a16c641d0f8372605d9d1c1b4f1b60b3b08e7e1b1737030e41901064470d808a1498da7819008d9b839015b17290b6679b8ba9e8e148d952192f54419675f17c063f0d855a146c04a4322e262ecfc498e9a849c3832ce3a078ec42e08a45c0ec98dce4046c4daecbbab0ecbe392a50a39af47015b2523)
(k 9 18 0xa4018cc8219929a9420e7a0640cce3e01c0420504e469333d09a72011f5b17426ad8689a0cad974944f8c80f710d813f0042900c785219c8804340f64c074f1719c023e32360f534ba0593c4a1ea68e8963a88c1c3d0d5b00e3a005d56c1d12c750706ad9e85d0709b3e0e4aa9ae2690d0dcb611a593aba4a7e05d2c00c6447260e0b88c198cce9293e0393dc4b70cd4d3a4a00b4868deade8ce0edd40424c64ea2e699d02e1e1183b758b93035a4d447942333a1610c36040b87a392920c26a30e670a40433a581906c399c0237ae0659c198705c022f85c646c0c0cc3832ce338d8f80ed7c1c64ba4b3f0262f8c8581f2f45c0c0b133b23370f6cd1d8c8cf3b231a46e1d4467696ba43956439d2cf26691d350fc530201d93398703b0e060a44c2ece0b92d061d87ce4046c942a84c72208180e231d0b0641b0202ea2398706f0e06369e0383607371a932004eda4149d83ba8811aa081d32279b80e1d9b8b952011f191d46a5d8d4dc0e464c9c4251067cec810f1c43e860c9046e548e6653c010ed540f9d9cb486a69aa03c0d25910942523551d0264f11a04e44f4188d0382821490c42898655409d4a886a389a42623278463fc10d034a702729a08e14af269c82317292141f289c8a6848305c760f23064860f81c1015b47))
(br 147
(br 87
(k 9 13 0xcee3bd78a4af33828058504756529e1d52c756f0774f6f611dc4b278ac2928ea6f0280b0a07a14613a8a8461724cac14a41bd292c956c6103d020e1d5842530a05ddbc2f4530a9e5b185a4ce0a5e1024f77142825b052f1f0763792c428a9a59c74946114807e7a58d26e3a82d7922258dc517f850dc13428ea2b30c8bf9c8cd056d1c0331e84b955db8250153cb77223f540a4703392dcbe3480aae4f392044b0a0281a8806470a8728500a158503171fc05850946e06561b96c11ae53cb60a09f5a260315ab2900a0a9a496e59c6c04b7b42375f1fc1e03014e5a4691a476a4772f8946e2c8d23703ed02b265b015a6178412bb95a59348997c2503331a40289ec323420288e161f3907c3706b4d486eb96397252f58be14914084c3ae962c0ccc47178570343c2820642b13096b491408957c0a89b4c290a488e80a252044a9e11c4b62d37209eea0b914139673f)
(k 9 14 0xea9b02a299334928de1c078e53c1843c4b75119cada086e0a53c6f0e41030d2155a5040c3baca6453418ac39f841014fcb62f0fc825b4739018f83e0787c873f5907eb223ef45c2f238f8540c550a82a410561cfc1f96c8e157114c945e031fa911c07c360a0e0f86cdc0c470a81585056445c128dd1c42ad8295999480233f055f2f07e1bbd03171480a3e1f87c1a149582a466ece762c8e406330dc4ace0294866150ac1e0b8ac1e0b918382c280b0ba796c4a00a2e0b4f00cdcab1b8ccb64b22198dc0b0145d3c0315452664a15b3c2a3872873840c0a816050540b7eab0a029cb38872081c0737030ab0a6670a44913901472bece2e01805853306e8e0b1d86e0ace567e06f0a2e0b948052b0b9980e3706e06911706e52332b671b02b067088e05290560c0c0b02894371fa587e06a3b2c83054f671f19))
(br 87
(br 157
(k 9 15 0x14806770c21e0a1605814bc07a59f40ac16b42b0f295b0dec20b03216051bceac25e9e184131a958285437814bc754b772500c5e2512c9a15c5d3c4f2d92bb89a17a785f34b3928a80d5b1a4b91dc5776b64a0a1282c612f0162627978964aee278674b25150ac461843c46164f2bc5683c462e2b295b1d4462edd4469e5e12dd41a92eac8cc2258466a56672505a1850094bd3f044f259cc889e27858c28315d3c561a6980e0d30a7978964f0349f4b5b257701a9e0b0d21a3097e987d4b278bc4b25770d24ace2a498232b023cf2b4b250be1734e098213f420e83c22841c697b0869f07418503382209cb397829f8772504aeede039dd3c285dcce4a1294412d594a78a82b08c5ca4ce2f0537615652462e9e0535669750682e1c8725356465d982291704613a14b2b1435642dcb392828d8de0465e7661064d42c230d86115dc8fc4616118fcbc6e8fc46163a88cbd04750bcfce72367050ab0a20c0525d4956144cad00a4bef579043c02f7ae55e30a08d3521043d4614b95480f51af15e96614139911564612c0b5a0f91295b036de34a84bb06ad828be0cc88a161548e4230ed842b824894ad872aaca6e46d2c691781c9730aaa914b5baf072192144cee0a2f8bf0aab1534b3928616f21472290b4d47)
(k 9 16 0x162b89a960b056960b371300a8b4b1721bafce9842d1c571598401c3e17192b8ae7d2c1f0ce32615f1585686170207283053510615194b3083725815267e0dcd4851c8cd2d1c4c2581ec28e259842e2b3f06e43771f815b033025e864771d4460b0a69a74198102c14fc119d42c751182a38ee058ee0a76028c8f8380a812047c61028dd6102c0a3ad9780a4f0968127bb8ee2a0ad04156c770963e90e04592aa7bbad8f803dd58437894ec1e690aa581f020557cdc07c881f0603c96c207c0aa81e0797c148c3b2883cbe2b8217c1e513914805b912c0aea1c8a43e44b92a4a2290f1193615fd6d1c9f2b8dd021031ebe0396c7d3c4b1025ec2608be66aa00e770f5f03cac4b2dae44b0f699101e7203a04394f771fd50dc375b03c0faa97ced2c5f218b71f0f81470bcd275153f03c1f19148d2639a41c696701e96577a47bb8674b150d21296c9bbade8103e4d5b370946e0be2a0fc102b720f295b4b4712c9e14825baa384715a5dce0ad8d23767051b0d))
(k 8 16 0x9e25085b911a097225333ead8153ec88d85e054f56c4f8f0dc1e15d553c3b0ef021faa136a47d67153f02b2236028dc554f03c2a0824d55811529aa69fe22d815814d14c72554f9f05b26c087856ecab2d8761537251766e4f12b3a3af8cf2fd482a597d13c4a3f17b38be0199d1c372d828b63715831f102373f0aa7e1d8cc6f541b9d83d1c55079ae6e0cd6c131b25052b27cae250cf262e2b06c1a0d8395d3c035344a9602e5e0e162f954178395c5d3ddc0708c823392a5882670a5342cdd0681c0a4e40667171185a7a384b05a689d172ba7857ab0fb565524cae2e9e4a2a08c1c4a0aca40d255b214461317a0a1c11d78172327cfcbc1b0bc5d3c06eac0c498dc392df88e1b0d9172f3f05c8c174f0f50a2305617931b2567051d))))))
(br 93
(br 137
(br 160
(k 9 16 0x72a21f8711298e154705045baba3c466218c2d1e1dab8764606128a4252e8574b05976940c3d17ca425851740d4431348a42e866032885ba88d1c11882ae964a0d0fc12b4a8b3ee8080cc6201d7690d0cc9b291c60e8e10466ea19630b7b03aa58089682a23488e0e4103c47319f8c85101a091858e851416581c3938c981ec61297ece324d8b6177a5ae829b9326ca614e2d36824aae3d8e2a21981c0c011456c9b411992918337b046fe330304afe5bc98b7316903c0fd1364a72837e031f3257f0c40f12a0a3c0f511314418b4895275a1a41f9331f31511b88130cdf80c3a0a84afe1cb4a8b3869a8c60d0a4c6a20729e1a1489e8e0ddb035a574511fc2a9f348681aa302a1a72060ec1fb65200c821ec66a031975d29948338c45537c6299054a060a9fc310f510d0030fdb182030f85635709)
(br 140
(k 8 11 0x1451c1911ce8460cd1c7134ce86ad8690d1dc23310c4061180ccd1f3c428c8ca56239f08f0b190688e752c7b238472886ad81a11816574a06a88fd7414bd81a1ecf82b0b34e7d28a2198a5ee74058ec0ca21483e66f68e960233d3a2b0d0fe4f0a8ac356c2401016f601a9a74a4018760b337b034a69db92dca6a262328035f288693e0d03f21f0bce848a8335f1189f4ec7bd82a231057c091ed88191e0a9a4341223514735)
(br 144
(k 8 12 0x33ceb4a6788cea9618dd41c28d68ed5c3aa381c4157057a62b975d69415098a44b03a3a887a528e51cfc044e95829198c8521f9995e793aea15adc1c5d4f475639d077b0ac19066f6579e198fc52ea1ed3a567513eca29b71eca275470701e3abf802277a3ad68b731e519e0676ae9a3f9a4570099e4c3280ee41900a2caf36ee4987e3210ace7e568e0adfc3f2880988030099ef407770ca633f2ad0b7e3203fdec981f4ab85598936fc3902acf0a7e4280252f657a63a0393b363a8462b077b39c031ccd8133280ce4933183f6f4329580600fa47726ae2a820adec7b28a0804ce24d5c0cb949a74297b31007263b0c81e562a3a1d81c077b0cd261d354cb1dcf838180123514735)
(k 9 14 0x34868b6561450406312302a62030b6ee1585572940ad2818d201a145544410762a7e548a4473f05cd2a2ba01b724123a8adee8088e4fb3c0231292741dec079a5dc93145a476fe499a44c131280c762a01e15b4e7bd80242a0a8ad8e8173b1042e209595c3c19008e44fbd878ca253b0130da91e809b286edb4bb80d3a95c3f011fc0e33233b14c0e1e6931056ca299287506b281a5729f302541348e84a2b1da99c8aa6815570af1d0acae2353149891e8c03094460068f625620ab878ae3f83cca562a0fd194290ad9441250ec0f541a53b5e3a1a6fca2a6620c803010c8ed5c2db2916412501958a83b031a5451ce4d41914d6c5d2d8683353025741c3f01944b7310a851011d4520d095d02e125b53574f031f1049a418a8ad86802090e802a20a40434b28a4257409071438b34868760250cd33aa69a0e1a4ea02288e8170c494ec1e0c435a5352c0fb38cc26e4d048b530303c23048b8260b9481ec605dd4122303d5bd19c71079260fcb1d818e20b9c43cd2a28e0483b53d71a44c8f1a62c1c0f23313527))))
(br 149
(br 89
(k 8 12 0xca3c1bcc49aa61e8c4ce5c530c2ca72330bc05740113c64464e26805810109c6e6f21be8489a8f1f49a8f650c418be8ce440454cc43133972123c3f7d26938fa1c88f917d310900f049f98ae97e42050485631c8783266198ee7202209647205504b2049cbe832660282f25b081e438127bb80f08426f0450a1dc231127049ca686a211382a12fa3b84a2f3913c22fa035255aa420a98e4110ad4a686341056a5f42793886426613c7665cd21809e801810ec942e90b889a37934454c27048811f844341202738fd74e40c89c344325330ca3d8c24f3f010d1392265097d31f3)
(br 161
(k 8 14 0x74048b86534085bc3a094708bed487d088e9c83ec88782710d4a689a23be8489a3788f044d393e8e9887f310623a47014310b9a51c0e8241463c37204a3a22474dc12e4470888e629a720e8448efa0223814f61d0540a122a474441d3188e09c7444090e8ad4a685617ae854222581a25110564a0a3a00a834a20504bc1ff4700a3a10d1c431d1701130a08eb4d48bb2e8280a028edc88e40a945e0a2945f822a02854e504474de105669b11944a3a7a030a028d3111d0ac05e1392986f0e98845f4051823a223e98a1ac8421031eca18909e85f1899574219890b788f3bc880a056471c692f90a828f8230a0405f30142a77c110dbf8420434c2ca6915902f6028acb1698f0ad0cf40431002d2328045784010ecd31e433d4d33)
(br 169
(k 9 16 0x25447414bd8520a48c779ca2623789c3115e9f4b13948e888ca079085135272a424511d7d074a614474a5341d83b2569c123c057f05c61313b0fe0a0f91290bc8f148e522a37213837139d902270f294d010c40219404e40920804253d7d15a312900462fa269f4867af6024467b2e907041a9381e1207ae823af3d8e8a647948e484c40d0a48c292104a6804bd9886f0f04a080f129e80e0488ebcc44f7b1d7d0121d025ec118e824232043f1ebf0432e38412333c1f8f8203f1c152190989c823270484e0784e38466140b1d04c1204c5edf407c7984028e918050f090344e6f04846139bc3ebc9b8e03e3c155f0740f097f7b2901e7104119383a9844696ca13c34464e6213948e8258e89f040f09c741d10989c8764087be82a13a043ca40410b78de378689c311d7d01ade3a8e94c883a1ba0534813789d0cf446ac092e8ca093d8090f511d0bc0f08c9c1207a88bf05046f012d58ca584a0d03938e888220dc459406a7a042403b56630d1113c4aa24e9a11894254120534048ca462bc7496ac37b08d5049b82269e81e5d918122511d594846255484625295c86e1b84a6bd84d0f2089c55a589c742684e3b9a43a90ecf41d05c9ca444410352541051041205812f0144089c3c6939b908812e0d29825e129ca0827254d5101851f4ca2f9f4043d2123c3794cb904ba42808108043604ea253d2f33)
(k 9 15 0x50540aa23a39c3ce3096084e0784a8a085d179a99811b280a4a3a1a81504128e86a0541c10246f02ae9785e27bb84a0a408bc4a2aa202104046f2580d3a895dc5d9295828e888fa13874441c94d953411138ca82045f40a3a4a3084a3a2704a182201225051fc93abb4d01282d7dd9edd2223a10c221e3292851772045432e988a681d1128f4a082b3a805088e856863ba892a084a9a030a179d49a3b854f62f011ec052f3a8ca9b1e068844e86667a188044d1886512e088118857071c06ac433d00951591884451044f5354c01088e326f3844c4010267f0105134e7011511e7f3289c7f0923c879cc423560bca20a4d0881e3b01f228662b252258dc1d770a813a88e82414a91e85e150bc170504651489e27510243d31aa78cf651772a4a22a9a328a252279783a7b288bddc7b20544812f1500fab29288bc140440b28820200902376512c9f678693a681288c9b564e08c4ab21a7e21a9a754b08c9b252c828e88c284640842de1089c27109ea6e38620a9480247b2884f5ec01004a4213d2f3397))))
(br 141
(k 8 13 0x58140b02998166f1087240be809023780a6a82668e00a82067d0665975166040a0202bd8ce0116406348e47b850133828e9f82281058de420587233052043b3b858331902cd2760a2ff010440f03c843201810d13a116f02ae8f84119ae882208e81e0119aea388222104744119908348e9f81f111aa0808292806590f8741e8f80e1e5d16474643e9e8c13861505640a61574cc7d10d640d2e82a0b864147614fc111dc0aba3e0203d1c7a1843c027e074c10f009fac91e192e999025d0baee663e429e1a486b21a81ccc1f02e591d81d5da5dc5d0380085ceccc01d6202763e6a8e07c34411d0067e1f074f00383504033f0f01c823f4f770067e008f92601c5c329e668e10a56330fa08021f14c0c61333f158109)
(k 9 15 0x571089d3c152b84494151a8484e65579269e08403ce02eee0265852505c2a127a00a3525049c6149b7d02c9e2522c015185394700c022500a02119b1dc2b0500a3792d94052b25114104a09a3014f6510180405258500a028892cdcbac82a0511c4705278d2b925208082531e0aa40505a0888091502c1312828131282958c80ac9904d24a02ce428e47a2580a16821082a12ce38827713d0ec4f0141c844e620140f761084f0a83c879dc704410141cd30a388ca6769391101262278a80d4f01c9c45f40c0b3b81412bb814040f3104a0a318694f0d1bc0a4b820680541349281a3492d4c28690d1a494e4443100e4e06a788beac9f8720327408d7dd9a6830a01c9c01a172d2cdea6004a629e739c29a3c7062b2a20dea629e73d1dc2a04a88160c832960b13f888c2cb87237a980d252793a069d9382c696994cd30b0853d840c0b65843279090a12c2a20a42c34d853c84299d9382113f39e8160381a073b2785114707f34988221fc0e4209311c4f40c2725acf68626f062fe070448ed2020b81ff310344bce3d0306211039a434692559c10d2ca34928c206385dc6a868944564e49f02c4e1393d64c3a61382d1c2389504122a065a6162711853f4d))))
(br 89
(br 141
(k 9 12 0x102022ea233082929867704450b38280534c7859d88e0f05814641c2330819770b064c302ca2d84787adc085b0f16c231e9e0156c9f0616c3eadb1a38445b07d3d044fa1eb6c702ca2041c0508a79026110c0a4a02844ce774ff3010d010ccd856d1c0d1119c66410386f418880423cee0ccd6c143b91cfa1a208661ab7020cc141e8288a048102ad86f810fb020e029983d335b0d4f211047ee103221a1292d8ee1102c08d2e109452222096c14611856d1dbc0f01a0b063380a7ae89f07308ec0b98f5c288a3222e631d83b48b6106cc0221aeb088334ad852766a8e2090cd203fc8201c5da44f9642ec3074351110b72d904b720b1a38b628a088b887e009056c20b18c766014716606a0b181a02ee20e7c23cfad93e0e221e01b3e17511f822b62b02145dc3eada393a2c96e7c44470056c238681c4584070c3073b80aa44708a8bd822b2034c622015b814f09)
(br 149
(k 9 15 0x138644241c88430241928830d40283f30d0040d2701a86430226a0c83c313506864a29c71b41ea0c03e61a05c1a4e188348643020c842623493f0c61108c50c946d138762ccf462864252f610974270c484191dc044fe61a02e320d2707a8643021087669010560c8300e18022113a1929f966010f4cca9004f4090a47be61e9624b270a47a1343ce508042101db4cc9714c535201e840535ec20934021ec31f6a4331f6a4333e9a486027a7e8e1389621834124e0e15c219f0d0481a96c209a12e214c24012694cfa1a1e13a1c0bb84e010021e1211e136633e30013d21002ea4e2080424fc14010ee04c2c88784e0142e18270f008415309c9efa1204812a69b5225c84a9272a42410843429a027a0788f23c3ecc84190321e1a4e078f55203d1c0f66125222c6598621a8399183336d0e20a03ba82a51c0a0ee281044a63c910434d81278a707e61a23271c4d2139b4827a118c42a6a4d1843c1a5dc227a3087b1b29020501ade9e0a89c7d4f08e4e02cbd086611290cdb4f4274090286328dd022a06a7a680d4f0281a5715832108e7711d3c1cae022e28614a7b78220a268de230208471432bce4c49a48a5df4bf20c6299f3490d843898c346d31aba784f41869381a293189b4f4196621a0cc51cc62971050c41c869bc440f0ae98ee072830d9f112cc554c4ea98341607cc7d01403a3abcc47b2980a4e220de740e23b7bec880a44674dc08cec083121318a4165c315da10951)
(br 137
(k 9 14 0x268c44d630fd9c3b809350a0330c72678840cccc3032c6123b8080a0a9db0e0c064560c0d9c0102f0a392158d34029ab3d1cd8024d13614024e66c09418142a061c82a4f05cda6a88c36300612210ee150908e2b0722a266be2582457258968f0609c6e120353c154b4d144062508e1503128b98cd4250d51c09068ac1e5835419290641929f862060fc4715c540e0d9cec4701c6e362385447419388e8320d8cdcd44d0850666018cc9ac696f601c2506b48ae2e6a4380e0c87018486a830486a831c506068215e0c130ec601d1c4a663187a63090633d5105d1e0495c33da0706ce0aa6025ed52bf0095f1502c961090fcc21990ec02456ad7e0deccc3d0ec21090545c8d837360b077ece09e433267ac4be23814860c3884847024142a762385437048290c1b381883870d41210a460ccc092460d9c0b1a8532f9382c1d34831c4240967024918333055129)
(k 8 12 0x39270c4843b94421319111c04cc238080c8081f08834781a884e1d82322125d174043b02b060642ce0128f2210a8d1cd8489388391212ea886e650cc251bc193877332101491151084974853e80b3af87e650946e3301a6ece422386e224e338488120c949c3d0766306420fe04242704e0d8337076150300e0c259f540f418a2660de0c8309675d531941106e25a10dc4b06ce23c5d2248c199862d54d270ce22310f4038328494833720c4f8f33d500a1b934440c632e3d80a3727c783c028946ece4786276670722424790c3b1710c373b2102a2e219702abe1ec142a760ec84c6448f054772202854051b9d90b3848218f078376700676670602a6c03b900e0c5f1882a1d98e3862150333095d29))))
(br 85
(br 137
(br 91
(k 8 13 0x164f17c2f9605bd8fe994286dbfa14043c67223a84e1a005fcb6ae861b8860b87938575d4f090d47521c3d2c4980e1e6a1a8860e9a5b270b6339a86a12e220c3412866e0e4421a5b04a1aba9e1c97400c790f96ea194fe0246168e025c40f17106071b9b24442c120c2f0b0e17cc617ad119221e318ae4f078bd18fe318780741ab8bc2808ea15c5e4c6e09118250944609397128c4ac6fe30d8e159c3915c5c2b8b9082e020b87a8371430862119ce5c4240c2b63cad3d10a0d7c83173305)
(k 9 15 0x1e85d0d95d3dcabe488427a5fd51fc7a66a657c54052b8ae2b3501424012312c0a0294cd4a529c1928993513c0a1b816b4245291c960f8c1308e261098c79562b109e8233106a8e099886a118ad2c572d7c170557c2fa6989de3f386215354624e052942c258962105db12c6a2e2595817430bad0631e05c0614175680a15015f2301c5f0b8764331270c40688d7c552c8f0b93296169a13876154b0d4144b02e190c95ec8f174048729a681085f3476158aa591e0da1c0e2e008ad2cba163a802460905a10165d010427a1595c425d01431166e052b86e05014557426942790cc88f15c5c241723c155d0b80e35372b2f9d82b2b8245c043b27814860c0c4b2b96c15d69d47b0fbd238f70e028fe0f23e39ec042f886b40592dfc3c097181a2b04bdc283f808242b0fe701f52adbfa33110c27278489e10c1e0e4e4381c2d1cbf02c96f6629a1294c41826978c04a0d5c6a2f8c534b78e12e4c5b4314b5a0392d342c25057b33630544a41884cc9b275363604d2872d50945412ce95f16623a56894460a258d409a525c1502415d40907f82a04a0c720b3637c60d42c9e1511c4f058244f058e98f2825930c53c7511858722b978fce2ace4762746c3a29d1ea8121d0d413460e8421356622b44c12d59c8ec54932aee43a318483a5cc198e14460b7e12c0a42029c5560293c840dc98161b07171d016710a8320a72568645c766a09e0517190ae2e1a8dcacec4b0341405572183126370a8acec028d95c844f0ac54273b06c21710539090367))
(k 9 16 0x4b86c2a044266c2104b181b318062e0a4f11c4702928029e1a1428e4a014053d741a90d1d0203807170ac0a7849986254a6884121343c04010121e9931005408489c3c46444d0089a018f3d04e10dc41e12620481dc31081e4e09971100943113d5917c045351c3c3a2686226a3bd8079365c34449c310093426a3817711350c1e62f62f2b4057510c9e9a13856070540878884c28378e8631d978500d04c8aca16cc05d3c870a0204a5d342123c464e0630bc88793826141d04e091731c2d781e02078129e18cbe4e3197c24030a9a8e138852cb88484e85024bab3660e8241785010501727008793c06938fe0f598480644079949c052783c24027a025c4092b084f5640b98c9c2b102050f6310c1e4f1709134061445446519402054057d1c1852c6e833b1567a8642218363dd506cc49c2193c0a4e278c33d05215107a0a2f8ac839708ebe63010d01447278ea2305855d2f335b))
(k 9 16 0x472688e0203cd2726215d0cd21a6b44a030504701c14d7bc1a51c6904829ac384a2640e697b274da3531c4048b81994392500cca257704a4d391354cc40d0495d962a1c804090e5a61c39410584e0b29a6a381a04879d471031261a4a0a3a0c5c44f25094541c988989a084c49ae20088495fc4d9902406824e4c40b016508e12816ca720fb008726211c2c5706a7a6d1af8eb247bce405014954c8506ce4c425104e4056c212895c09896c4a26a1a52d34269881abd8fc4c4bdeb104a6243da1883505a8839310e5062a00c787f32024e506a21b2256b0d3203f3220a8ae0a0bad511302b3f370ad2c1ee3dd45616ca02857150853d44957c0352c9d37c73d8258a81434ae32b4a88132709dec138144ccaa2ea02827c7035ec4f0290a189e4302a1a57831083641d29ca892ad998ee311f81ca89aa39060d1589302818d805835731c06238060aa26aa64c9944a32ea8ca257714cc48313c84ca2b8645c0c428e42cfc71279a41606895dc6905a38062505511d670c402109459c9a0c582ca02c96217f32a8c0412e94044b12e3cc4cd7c2b0c8840306a88960b8cc629e208fc155c15c561e961a544dc33904670481a8829a81587862d2969aa6008a6a25094d344d3d89a053f19c534d5185032160502e010be501e96050042dfc0509031d0515360a0885e32898828c2a080827094ea834bc71d443257b335b63)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch229 : ClosedState 0 238 (0x80040006012000000000000000000000000, 0x20124bbb98400000000000000000000000000) :=
(br 99
(br 128
(k 8 12 0xb10359130160d3095c0e64990e56439044b6fb121782c5368ab818c806047940308d8ac829a2d9853b110889f4532dca6427d03193d08259368ad41730e6328aae398ad198907a3930ecd05644634114095cb229846243936839812f17e5f4553030fc590fe0453570399090162c8f48444299f56c711e88868162749c1c4308bad8854ccf9932be21504062616ce75a0d21409a0d48e6113e9ef987341229b41eb9c6d8a1ab85e3459a2222be9e80c7d01af8c8b62b97c812f41114ae06164072e2f01c9c44243c10a35b420894fcfa06468427e5b5901)
(k 9 14 0x6e14c74948d074952c0271426d627013a26ee20067a8d04e88d6260a0be142f39008825bc3072136b0481878960e4bd042b0c9b8591e0282c0c0215c14224077a82164b9908200d042c6b4b13d8a3c3c17a289c966182bc309c28033d0084e12ee0a00689b11906442ee2c6f44c2c275e8b1c33d0bc0a2709710130a09c44e27258e180b411f8db27eb024db3509a9809d129882725e061eb20e2ce940907046fc09031ccbf026ccad02ecce5646408c296457028bd41105cc25906f41c2c0c4c1a84e1435730b67313966142739111ac0c42979f46b09c240e9442978b212c4f0a72227d09c7e6d104bc096b03070f551622d9ceb5044e6b36c3403011f41c87b99a20f450fc2f2fcfedcbf53115f40c112cd4cfb1232398fa3ec7c480e050580b3ee89e8186b3201808820d215b62d9ceb443b15715a820d6b0f1303511850d141399e818e6320230ab642845cc04b58187aa8990904cad190af0c142b4acf4298184b8822d89cc642c01139acad192c4320821783b8ed848187acc08060590c0421c5f3eee134087e73214e2264482622978041c4384475cc073a9ac25dc143f398962616b23790c3f229cc2c02f5816962603a0985025c414b13891601770b599961))
(br 148
(br 87
(k 9 14 0x78d62b150f47c4130c6b158840fad642b4540c308188322265a0f8446b030b2ba5b6e1ec91111f2444a2c9622a556582a4f13410313cb22783c4cb4e42730c241304e4444153d8dc156b27818124f3582a13872e969986e4f4d8399b251229e5585d399b251f13c4f158189e2511330dc094f0e426488e53c645d152d1b0e415034129e661f0127209be8033959012ad0f40c1f6279ac4ccc3e820380e4e0a8482a1cac84f0d13b90062a03ea472b20c9ac1a26825a5e0982a42612584b2a95db81e20859c89e1292c2f073d1f30c4a01c5742b74b2dc7216b204ea4be2f9851f4206e3edc05899c9689630a3c1413c785812071597454ccfc3d0983c4b84b583e3f164592ad58883e5e279644f0789969c896258886ca135bd87ead0f9acbccc1e8f9663d330f61a97112b43e5e23c4cb1392d7d5b)
(k 9 16 0x3980505818c8de051bc2ccc13c2b0a72166911527be818be7d4ca283f39c384a360c2062a4f7d15c0a03858d62a0695c469ef62787d19d11f45e53076f333d064460a82e1cba7d04e060ca2a98b241229782a2300c0a1519250820c8540c470e11504bdccd42f923528a590344e061e2c80b27d6962b27213c64b229ae95e29ac97a28051cc2ce42f0d75ab1389cac8be3d0caa4b28b0e00fb5fa9af853452f006b7839a29e32720600ea63201c54534f0d01a9e7203cf4251124481a9a78ca2be8fa56978d63e8bc641b8b0649e7c5d06cf64589e1cbabe0593c448ce89ccd8c55683f22a314e4a69e1a665a04cf45a346240bf3713a25a07b3f17a0c285b04d69de7dcd2d3d390bc372dbe8ad2d02734e47d01e3c5d0282cb44ccc2d80c7a032820620929a820e69fa2419064bc7b0c9f81849c872669e8d41f85317d8819c84998a8a9018ccbc1c70cf40300c658637129a98610a2a822097818483beb563a20b1938969cac95805e827a0f7d03012048f81e06c5f6212062a7203c125e61826cc0078a122a0f03f0ce56484250f62a990983c6b2f410618b068a9681e03731629e1280d20b5985c4f40f80ec47a351505b399ac1b5a7a2b80d3dad130e6af621e720c2fa7a1525a262f8c2fa7b321f448d4ac44c7d4f5704dac3d150c1102422162868203c7e825e02bcf417b115b8500d2f3d024546b0f03c127e0610c432f0d444e41ae14f43d1a82454090f03730b10f035955))
(br 134
(br 128
(k 8 13 0x39590d27245031a482020688a416f7d014333d0e859198990dbc104e5645919b7978336f7d1567205e27771d59551bcea028c93a558c8da4119bb8687ec202222185e720eaa8fa2f0c8085e23050fa3a0e5f4b4330b5f404356c044767c0fcda5b77011b48a3a1f50c77012d0d0863a09884019086627ba14c0c457d19e887761439f6f006333d078457d09cccb4862caa85b0f13827b1750682d09ee89c64067459224d206184b4cc0c9396406420eaa8ee3b8684e320cddd8404146c3300c5a720185a66360cdbc451d114665afa104c25b391dc2a0f228d85a0322bea18fa03165bc033e8eaa8afb70b406168ce44aa0e86619bb82356da72360f8b42d1b0725ab6fa45b0c03130b5365b1f92e0d4377610157)
(k 9 17 0xc1b9589c44e459899140b4ecdce5740d44c1e060ecd41109c0c3c0f01e061b9a41e226aa6b20d5cd661cdbc59399a8881e0dc541e6a06720896415588180aa89b031682d09c99a5742e885bc4e5e07e972e1995ab1392f0742f2d5d0d76e3909878ba3305f6272d20209c19052f3e974130d4ecac8c056826a5e1a8722157358ac045d0b5f4591f4b42b2e9f9b4052c3e8e90c018965d3b1901371505e35590de5e724283b3559b30bc3d078e8394103c72e66a067d006727d0155a50045900d5827caf6202233b00c22be804b44c87260e40c1d83c86722207c0c8afb12034b45d0b44ceccc1aac8868a0fa240d4e624d2b209a2888d20c88ce40c89a2818aa59098261a2c95459018b44c10d08aab842132ac54645904cb4aa56021692239010046a2d2b33050b2aa22514b2c30aede1f464f45711878181a45115f40a8699968982d332b2e4da164aa762c87a746950ab8aec4331680c4c5596c03331900608d5d0ab803332b15014b08c550c88dbc6f084aa074d45464462b9f0422a0d11855012b05370423e190ee3e3e8198666020ba56190b63739078ead36202b200c041103b34d89c8080d65540d1a83a348083c91116c4e25b3a0c802199695828985a078031d16cfa583213350ac03550523271b0fa3a2d0fcb602168ee022a0b44c1f8370cab3b016906c4d8d8e65e550862f391cd54447419899681f06cb6840e9db481dcb9f9980828aa005dc45ab89828ba2f1f47caa1dc7c0600e6c286c46cb6ac2e9f99809d83d1f0763e2d01436f61))
(br 141
(k 9 18 0x26235d0aa82e6092b8d234e281341436b13ab60b44d5c6c21a0824fa5c8888216915f474166e48bb2228c9ac190ec5319d935a08592a8aafa53770b21e229d8c8680355099f01e32093ece87621048ba348491644009f4ba265aae0e1d4742e8256edc04968268a0eb98660906bb7011f22adcf96e2d0ec26d243576104682570025a415b08a1a16d648a0084ccd7413158a90a80ae9684255099b22b1511a090dac01198d88a69034cc4bb5875871d736100443009686155731645916808be6b335d064460cc54b2192b085a6d6821bc3a1adbd04032d134507050012d228e80fe4abb29f054100c661646b03550d46b053941730d86a2c8fc1689a280474d503b6faf35698011c8cc2d0eac83c640f0acb5d43b075654e7c03cec42eb3a1588cd36b1660cd789a282a0838580b730cc02055b0392d0485a0ab63605a02265514d4a1e845ec01088e8390087848b1132d5908a33064565a26551ec3a34848b56674099563c01398b464332c958111d0e4b48c2d450507270b412110fc742d00ad811198056c2d198ee12110eba800802433eb61680475bd840065c4e7e228f66f0ce35044423008b56c08ac90a53031080610615655430b49cc2341391040474146f208fc1d3783a6f1f81dd3419d1911822ea163a8530b19084398840c02c22c8b22d019c82d7d01191d1d41685814649c6114da6321a164741e2d21a28061860fdb391d4cc04032109074f)
(br 162
(k 9 18 0x2c83489855ac0c019c808d615456d60a2d93805aba8d3b592b372311a2d6d2d803008cc552ea08ba5a261c9744155230a82b15436b026d22b1a4a63a018ba66066062a02da96004aab64e0ecd3ae2c80206aa1ac0c540ed64ac8cde946f004fc0a80872fa5a09f442a120196e5a2a8542d13570e4390300826669600d5403230e46601004665a264eda2c954270ecd2b255d70ec0a2a076b256466e360868aa61d026fab615904011f4456cda9622a6c1adbb6874dc2b0d64c2daa8790c5516c4da49c53004fa535b0868a064e466530b5f48b723614cb91b6f06c197d15968052e7c1d9a63c004665913690a8bf4552c8009b9f794ec2a4307a8f1689b4bb88a33018131181de8fa3706dbf942a33160e0893e7104da5ac1b1f82ad65b1ac7e16466263e8cc056da52c1d3582d7d0ead8d6218042d775b9f10c0d9d83e96b5a1bbc581f22beabb7b083d6d299f46d10c3d1307818391f8eacaa87e1c955b40429ac9b4599dc4cce3413138663f1646f07826bc44332d5304e220889d4c4339550ad07899685a66fa168ccfa02b6198868a00df812013f066008e47ee4593f0cc13396d10d14443e8e8275509008fa911b47419f5a44042abb8fc556d098b22818193900c8afa17c73723bba998457d4304c2a468e464468e564911377012d1b02a063b83d919917c72772d036f5db9f40c33910b215b73e96c580877390062db73e809150c1e818b20301234cc8a1ed1a033322c891a43235150445018a61b28e34cc03e36dc3377010327246808065f3b91b8a66457d2d13574f)
(br 78
(br 176
(k 9 14 0x7b99c964021a8358b57021b782ef505ac0c169ccd4160282dac8c3eb582c00d54ba8d0b4110e531bd75ac390e4ba6636a34042cb42aa355c15c0d551ae6788d22bcf074ee5d196b4ba508aae050d49c454ca58273901e0245912d1142b9c818060780cb4040300d2c392fa34b4cdb46c0d818cc5b7d03aaa298e4ba661b40c040d5b43b3e3a8ae74010eab85803008031eea230cc02564fd603a06e64c85e9d8d89c0ccc2bb783d16441ab6834ba8ac6c6b15b6c5a583959036be99549651414c657c19079c818be689c8beba66032271b09c863a0606c0ccc2bcc86515f43b4783c2bdea6ce151f5a444b1ca3d223606025a0e004fa5a08c141649dd4115bcb4641c6c07235d45e8040c008e968c88c2c3e8e80602008cc8b1a0031b8b3322c883a7b4691afa4541072f60ce445e819c8d80d8191644ad397d28d5a458d2d574f)
(k 9 17 0x830a72590083db98581605c5b58181cc394caa0a272302e9682ab88d734b02d9b2dd551ae61643974439c954a616ae8281d392e9545d2d0b0652dae946f1382d011a4cc8a963a8752d2700c020fcea5a661601804053499a5b68d80ecf9c4d20a448ccd21600512330b8b16402335b02d0511672222a41416671a2c80d55cd840368d0fc8b61b6f190822d532a91828331b004661105610de368d004663b88ba88a03168c855008b4fc1b75610b03a4d9d4831a1987482f62d9f028661620804469699ee8b2011980c8a199164453224b23301a6ded0417c802ee5b7a22a44823e86c1b059c94c4122c6968caba781e00f0b390bd0c859c9f47405de864faa68206088aa060e66c04964c8725515474392f5554c0d056411827870f11232692183c0ce42181be94634818ae1e519628f0f018d8723a025a0583aba089320601d98d886fa8a229040a27224025922a58fa1c8096ad91a01806962d390b40f0e40d2c1c96857070dadc72061602da01808cd4165b16169385adb0e0880f0b104d40b25b681aa8b31ae62c8e4fa1f41c1e06368083946b9916440e8580200a35648a731f402450357411640753468191d22d5c06624e46c0c032de3606588ae3272fa5480c1d2d86e44410dc6806c21b55c365b39012d4faf))
(k 9 16 0x3b58a87e230fc2c8d5997e2d39592b10a39879c966b2aa02c4e0589e1ce4051042c4eb705470d8ac9c8080b014d505540b0592b390d555048a2a8d49d4c0aa19f4a5054b272024d86a82aa3a12ce48b138391d45916158293accd839210e4047c2c85404b448b0a28d815309c954551d0562115308721f004b48a0e1a455050727014d2de36121386b0e0895c0f35557301e7b0d8ae3d95a58a8158e52c54041a804567200938020ac023541390b556d14c19049384e167d01e09271b02cc245ab80718624e46c6103c152d577d4304e121507aa8168dcd80eda08916ae16904742d4d8d9b4e4053c7d2b81d1a858390b570b40ed62a1c82a991b06c2d7d574f02d049cac8723d01cda6a1c86c2454ac770fb9a565b8ccfa0e0ad2c3601d07d86c9762760eb701e69b103c760e048760e3672b23582c2b8adb52c0b258382b4b0e8dc3315ce5b437091b1515e7b3eab8da0f86737222fd22ee5a369e0204812d605873753506b16ae0d43a86d62b17c6a2b39848a83a2701cd44f0909c3d641aa08fc0b6d1b46c1ad066cbf3f06cbeda727d01559303)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch240 : ClosedState 0 238 (0x80040006010010000000000000000000000, 0x20124bbb98402000000000000000000000000) :=
(br 87
(br 148
(k 8 13 0x2496c7b3e816a7ab805032baf058bd04ad078cc5a5b00cbc242f0cd562b1781822159f45e55a48180912bd8c209111f49261124ac0e24098880c5e662b45712b7232e01336492dd184143ad0849e6b0d609412f030412f030700c4a5b2b3d03da17b17861896712c7b032b2e80e671580644b3909be308ae2107338adfc2a8842e0e16b3e584d180719159747f2b984842cfc032b84ac230b386e5b1f868492d87e45b571127ece05cfc172481958484a3f5d1b)
(br 128
(k 9 14 0x970ee7f091b1dc720cbfc695614d68970dd59284a7e3faac48d6bb8ee4a074989012362b424ff1a01c12ee3d3f97836339f81c98435dd2495642444eb40e886b6241d4840534c8a4bf83208868ab1b57256d234da06d1b46fe410d2ae610dcae61c71f4c2232206c24612b42644093095db6fe520480a09332f0aeb62b986246eabb692e68255b1dc573d0a44afeda088a45e3b8680d7725330842452452af5a5680d5730bb92c4a18ae1d165243ea081a2f3328caa93223e8614921184820465d2474090240997492f3d07282208611d69250fe0ca085e994a2f25caa2f49164e5dc93068bc1cfc05308955a2a8e4c2ee192b407191fcc2efba0e66c253f0147f8b49210611dc94e66c743b998fe7e01e2c10bf82a4848d8160ee2e0a1a24a945f39192b807af0680a920285c6c770e46d0e0557096d030bc1212a8cce3a034092f1721c5ec27e128640a5d4fb2625570bc05256105c0cc8986ac0e00c5c333eb0bb868fe5f018c21777091b074b67b438255b039dc6c02742a51b1260b0eae0900d4a1a2eda1dc34161dc4c7f29578d2d)
(br 140
(k 7 13 0x33518875a2d02e0b0b43412da1b1dc0daf9dcb6341b3b99cfc111680b96afd183667ad914925d1a1b1f82ddb348680b0b8294ab6d61097676170929032090175a075ac12ee7a02ddcfc1dc5c34960b6da506d0680a92423202848d81d8e884d76202cec0b210da1b491719070319c3607f4a1b3b1925)
(br 144
(k 8 13 0x17a08740e819e8039b168d8ba0cd744252085d4320e46474bcfc019f8b4078971d039b46c983f410fc820e5ed60ed5c768e41c641d9c958ae1a9587615866bcaa0e1ed7c6b172586b7b55a51d4561dab8dc98d22d00f42a515c5619390300c3c56d58a5172466c06eac0f7a72060c96c9898fe0f0ecf762638fc7f0301ca11b1fc76ada52d570d27f056b0cc3f7f078761ed2ec40caca5b43580cf4039701cbc07d2c68c2154ae3f8c9840cf4308194a1f2e15e94c27e529863474970da342f591fc1f1225d84193d1f91636064252814cb02a34642a8d958971a65b1b4a6380c172d07576d49)
(k 9 15 0x213d0e86c2d0906ad607b176d6ba5074065adedb41c6d07f63b091b931b41a9ad046b0d55db40c469745d46b6ab8da8d6b30968989b18635ac1b5b00c2d01981d68bb5d28088b6e55c6db4340865dac1b00e36221235876ad09333ac097f3f06c071101c367eb606c34692b5be2ed634849222b50c06feaeda0a5ad176b308ba0d8ba8da56d570ec3bad092d290f43a97368c209108d83623694c27733bf9f80e0265c098d611106ca58d1731a1d04b096a48821b3381d75074b5841b5b0f45d3f0ccd2c2d61760675490eac25a0e8cc5aba0fc65041cbc035ac0c148e5b6ac032b0bc21909dcf4213b9f85590bdb68b63f2ba52245a44cb821a53f36b38ee1dd0dfc3516811392ab687b08d599c855c2ab6834672119074ac6c971789208dc8d884890932e1bab338437f44bb8eb0928b66d078721266939896d28c1e5a26358c207168ccfc5d1d47ec2068dad8fe3b0fe1a6b1fc1e560e1080a16baab8d9122d0ae0a7e2f87d2b69480d109a46c5a0d87f2d8d06c843a8371c221d97cb47f2b6da30d22b6d0d8445a1e19c5636053f491843bb081cfc1f8680a8b01aee0721491b034d61de4da605571ecac0c84e2d3e358645c127627f8b08bd958381a038c8057757196499fe2e84ac6db40c065fc34889cb68672e916567e0ee5c7b6b0ad241ddedac15b694109d41ab6224d2ce7ec20841a32611b4ad3a1fc3410bab08ac1416868a12d1d2e9261cba83bbf018b4220cbb8322167a16d571b254b)))))
(br 122
(k 9 13 0xcd243333948be079aa4476770d64136d2d6818571d806e252006eee2570d21c369206c0cad15ceca56435876ad5757948d6570d155259c841c8ed643b3b868aa29634e5243911a6676520641c7e2f9546c0cac0181a36b2068725f4917ca59c670da971ad286c0d542c8cc8703a51dc6c5cdc01ac817e6838930357190bd22178ccb452922730e2450e0e5e06ee0cd245f1cab4a4490d874ad5f031d441018cc1cbd5417838da1b14871df03606ee1a1b5546d8700a0636923a8060e5e7206d1a922f9480e5eb20e434521b4e4aa92ce429e2080c1fc496432ce227142ec4d89982dd180e147a224330a7e722f8be2f96ac836245ccbc0c24734e4ad5990a1b1f9c8d60666322e0f99d221e99c0bcb82e5e075a2090a1f670579a3d3319550e6030ba873f21c6e24571970e2f710fcb64110e1bcb4fc51f3903e991040d5c01d68bac803570ae075a00d5dfc00d7e24033971672181)
(br 102
(k 9 14 0x2cc8112cd96ce48939b388114cd954cf2e164b64a362c8257d0db38810353f1448cd86d0ce47c1489e1a1ac1494e5b4611847c40cd9024f417b132da21ca42f219285e8205e0e8141095b5ec7ce487264e44ccb904bd64f42f85eaad62f8c89e12502711f87224da035f179c8870fd057c5f03590f0862f550490d125853c19069bbe849ab0450eda7306c074390e431b6d0be76a1b6aa818da1b4344a364397c3e24370165e0e1b86e4a36038941612a5b084a0d10d0e2f2ac95853c7ce48706ca6495f0e4be5200d7c946103841070b02c0a074f2f590592f1d85e063e2ab68e61786d6417a5e443601b230eda077a0e4be520f9b43436aa83efa921b554fa2b8146e364b56ce3a439040b1b85f44b0a794816124740d414f2f0e6522f8414f2f59678d)
(br 137
(k 9 15 0xd55cd62b0d6f635ad0d435573b224128caa80f468a61c02c934b1d87014190b7b03a50d4322dc8202889aae81e15a24320f96206766b0e159050e06888191717c3256062740c2c02e06d7260af60e2495c3e04b1312c4ab87f04128283a351f1103c930146e1a1f2b8e8930d22494070b1b9a818d88746ab8871d3da3434028d83c2306bd8110d8d890263a01af8ca79c8be09a9436720995a52278689e4aaa09e864b5f06cf6722941a256b553d15403068960312c8b9b1e9cc3826295d0ec72aa0e0b81903392a86e2485c88be551c928d9a80a6c44c4c8695d628636278074a568344aba24894255700aea1a36be5a046921f88c346c0d11a7c69997e5793c4402de8185081898ac0140c4ce46c0d0c90a031302cad54018b806262fcec26ba02c6e0501624bd191d8197e12c4a65749902c6e0636721d8e42b9d81aa9a8321980c522614a2489135d2d1542b1d834c2973577e990d3904c11390ac2d573b298d67)
(k 9 14 0x3d8ec24a7b0be82d871825f178d5904c6e252ac1b06c4cb57c490ac94251b0fbeb380189586bd3621c0d9c23398ce1a0789896147e3e84f43439f644af531f07c1607c34dc1840c239338c05308186cda78379b251b09ea5136a573873ec986e4f1f868fa0f498d3900e0aa4a176b0507c1e3d810ce33550ba7bd856670a533338bb58aa459597a2ad6b392a041983ece0317373507d89671225e094f5f4cc1b0bcfa660bc0cbece2e5a3581599a4a589117370bc671f4cc5c269f1a3e8914f2d0074f1273e06c59bbe8b8162f92ac81e0fc9f12262c9781b27889f494850269e591b033905b121f0e43e5e06c722f9103124592f02f0539252b0bc0fd592aa8e63e95aab42af9690a2f41f905910313671d1916c4a0f99c2f094ad6474251b86e3e6a8d07e25330fc3e37672d07e1185020a144d7cb59c2f12ac84a130261bc09025e25850f9a8b51a663208cd41e1c6ac1e3e2d89437128e83c6c02a043cfc378d0d51a2d0b604354695ac82540cb8723e06e25911b2d469987e0965c3e6a40866260944c335f1b2d67895d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch249 : ClosedState 0 238 (0x80080040006010000000000000000000000000, 0x20124bbb98402010000000000000000000000) :=
(br 128
(br 122
(k 9 16 0x8103e29204ce446c530a41a811b15c530dc0e280e03c08ee1a4e368da1a4ec0c39c81a199655e3423c451152266eeeac208a99cf0d06441d79d8127c228676674ea0e5e3396491368f4e4390067ab22e0d8870d224279181391141cbbac978f8678d138b25e5242439665e01cb82f184a5146c5999c68a3c31ecb63e15f461ada1c8da392907f2961dc8feda1a01a3fe5b7dc93b370236618da5200fa32c82cba4c6d58b90bca42f3d109028bb12c43cb1093223930ed85e21e045e29b18fc31fc498f191fe88fc30c802c8e1ed9a49c06ca45f6628db45e060ca741b0f8f4be3c5c1c30a351e62a4664721a00a1a618d491840e5eee1b4e4451c8fe046d30a48da974694b380833b300e5c15c5e8db430a4ace340de74031eaba045c469b4e5121f9b40e64454b8f44920c6ace8833391b40c3f26db4618d8925c4e2f29225640f0bc640d1b61c5e2e7bc607914b60b84e2f0f8521c5e7a068030e7e00a1c4eda0e224b20215ec4648942a34da1ca24fc6d03996763)
(br 87
(k 9 18 0x3e8c27d659044e308ec4825ab2bc74070293ad819273302c2913c39f4cb45b0821752093a4e5e8a338b633c490861d59de6c8961b3a28218901b56b60699bd8c2250940a0d5b01524765c12ad914591993667459704a08472b201894ccbd041d491240623c9cce6c4ed081a3a8bd625d24ad12ad85e6603b430e33cba2949e8b26305249128e80d308e9dc4914b39ecb8211b9e8726110bfc39f8290f091a11cd798415eb41f225281ab0af1d139c8184e5590928067e3f8ab349c9284a7eb2184aafe25155bc0d036e44a4e663080a138c2578b770eb1fec583d7a045e0173a05ab32c4e8b07291973a3082928ae8b658ea7d5c8691e5080e535e408bc1a42fe143575e219092b785e309285e2506985f412d080e5e523a8a360fa06a4b385b0d12e3a925ff03467c301440cdbd81ab633560cac41981182b61b972258827b1308c2cf86108c82c869c87986adaa81d0d6177251f0aac34ca8ccc29034c6b27e1d4140561184746c957ae34e98280530abe8c7b224585cb482e9bf86a48724912564b93a9985549224aa1b56831a03c9c7b7509c64cb0cf0f3a6e2343f2338b8ee8f0b8364aea0a1089c8b1093a4f1e10ba8f60bf74cf1270b8c838c66ba2c0a1c81ca405251b0641ff2c58360b1aae084f412f9aa87b3216ebcaa1c8f4219caabb81dec3dc5801aadc828e88b4928c36551734655099eb49209ee9836ee67058d0d6d)
(br 102
(k 8 13 0xf8c6b214c7889631caccb2320f9321f672c85212bea288a59633d07a06318c667971e86e24b206c5e725596c3989df1567255b3c883d1907928f81a029280607c48f4aac6daf61488729178f8861bccec9220db14948762c585e82114f43e1b17f893a00c5cdc01de904637f05d91921c362f32c14c390e2c2c5907ac495d45b122452f1f094fc1f9c96459451b0d6f03e0fa283e3d592f07a1b0959c8b120698461450959c7df41f0a40c17bb80d6554290f85203128c80a25750144a1a1f86cdf488947d84e474291cc14d98527b12c618dd42f0d052ea2f0b1327a248bddc057f61598d)
(k 9 14 0x1480d3082ac80d7d03492b267171f50c37ef584461f84a360d89299598d130340d45b0a19c882319f4cf4f85e056c3917872b6179547c44b19f87db91b6f0aa639f0b8c617490664baca48fd5e344695aab2f51f1252720fd0a728d590262307e8d892d869c8520f978359c5c128bc2513590941f39cb8bd9d5474640ea0a0d1d09425458dc252e43414746c01838343313e1a864af67219c3403c3494251919bdaa82e0f034068b866aa0a448641e0ef6c62a84cc61495467177510e2e34aa8ea66670672e41630d03436330a59c05014358d5e35b4434782e63190522f172303223390b33a19630f1641c8079112be8c9981a861181cc0ad9b4345c17034321ec6f604a721704ace12acaa8c8aa12829183e4580e72da349f872b61a3a4e00ade5200b028e9bc6ca4b25e19be80d6f0850394964071f1d2f14232dbc6e24611f184ae233d7d170f41e0f5847d0c4d9490ab229984173094ca4da7a05c52598514cf4533f6f6345))))
(br 148
(k 9 14 0x1721be98c0287286d645b090805058c82e462d894ac9c17859976b210c63223270f0b65d19014562f033192b250630f21868ad6c9c4d9e87c21b09281e435b224435b104b67a0790c7dac85ec0fc3646078cae85e0b05e1e430d03c0a299050dac840d948375e06a99742e35908b235834f58c0d43456f0055d1908c32119282a878146446e64e05cc6321f45c8d14d42b0fc3e3230a285b19159389706b584a0d6103f59c32b0671e974644e566bcd0509c1483f1eb61a0ab56b60350e0e5d3f0d91e3e3200b2e421547c7e1ad61e588563f1845636fe0187d54068855ad6070ccacf50c1acb8fc2c046300831804fc8a7a2e1087c44b1cc839159e9645dc400fb63d59631644e02171322e318042eb33e1e1c8a4b20cf2e0793948590f1f211048a5b298cf2203e165c2907864f4973f630578637b2dfc671ee68b21e06c7f860f27010509)
(br 138
(k 9 16 0x16c4a0118c028a2d8948473036024a235cc0d5b1ec1f2a8e8365b01259f3b02e46dd49401c7d6c3405a42484e34911f87c21928d8e6498d390fc491fc6b186b1f8eae87e2be2c29179d817323139f16d61a5fc7f3b4922c0fd5912ee764a3a1a6340e8d928971d2e47f1a6aceeeb1a921a021298c1f4b8bc5d3f0943b929da2e840406d760e5e04a1783acc28f58c29248fe3b13e1de78dbb92808ea28f63f8081faf318e8bc226cc39cd173887e456306b581ecb808669e8b8e8023aacc6a483b1f1643b1f7b0b276339670c597f1d2accd8934d56fe024a421c47c711c4eca41ea348d7f5911aef32c66184922b347fa1fdd88d490ba7e52d2fe1ff6c1fbf81fbf94efb49d80848288d22ce4c63a4580801318ea28773fb19091ae600897011d63484012281f4683f4ec07ebf936bb051d490b)
(br 153
(k 9 15 0x1a47f051387f13828335508ace022b4b6d25c4e6d2287e450102b7f11c58e9b2191148dbc3f82849b8d73a8577505079a52c4c2e918021d0513811828e8d21482ae82b05c56460a4eb2008fa11828e9748b08c149c7c458d41321beb789c378d64422e844cbb0f4cf4252020a8a2b802d2459383e01c0514339d9fc1f2c8028a0e520a12338ce060191823550ac042e8740509b91194ac807010046a4e0c88c74122c8092167291f05c8600e7b420202484052859c04a514dc9d05602f60083dd44ed59126967086698b07072f6964e26c1c07764462b3b8b376daf0327d6f1a45c9d90d147f162b87f016913814240f348ea3a03dd6340927cd49c04cb8128db70aa29671fc7f449a5322602049cdc9d415b434005a5bc4507c9f3ea28e8451d0513839788a210b11d068b2ba020cc345900624743300885167cec5d1081d2eba83426021e1fc26765d2b82609ab86a1800a28f6da3207564da451bccc45166240d2e9988b422867455756d013b07cda1e1b4ec15dd41b726d01694b0d43b0c88dbcdc1721588db67ded2c350d0041d0d0c93e573a4e1665c6f4507cb2451d12c33551fc85b45cb68da3f8199f13b91d1b413b9350d0011acba29ae1a2184c026b9ab6ab8459d074641c8cc65548c1bac80127332b0525)
(br 158
(k 9 14 0x5e0a023e80a5e8a03cac9c44b18bc2f3b00489630cc8a5e0ace4388a159380513ac84b18164741514120e904464e93a05410eac9397c28032700802634518c8273052c6318ddf51474011089c8a00976c60a1bd15f56c4e89c1905412f21c2d914a41d4901125f4750784e8a5b04e45eb09c0a6a3ac608c7412082323a2105056824e5f427a2449c1cae949242700974fa069255474154961a02275b0820d22974ec2acf8c93e432103a411a9d9a424118e974820e90464412105074127b1a504699d08c149cbc7c870dc698e824ea0aba0d0744e5d812ba0ac67e0144c3384cd4123d8464b219a4d4a48b0d8704cceba09c3cd22e828350a4dc29273b0283f132bc7e52d2ce020826a0bbd974144b174159d8c0d06915e9938e81e690421963057b1a41e0ee2cdc8b270d619630535556d)
(k 9 15 0x18c063a1980814b58949202248ae6b032c908660ea49cc2c3509474dc291646e0525064e625352797002920c8379ca1908fa0c9a938ee1903cd362024a3e08b6b12aeb7892094c70a595d1d3f0526304a82693919b5869251a4c60c92b59a81d86674d4dc388951e028c9a93b681485ae83efa0c83eba148949c094d49c129a89d0e0ada721c9741a82b68250513e0525352755230744505124097397114e70a1b85202014172e92733d0425502c960292378d4122c46412231d37084053480928f8014a425ce343713a4e02674dcec15429010493ce81a5704c5b4b6852270024e84949b86a04885ac4510928026f03e23871d14c992cb18481231b69a9b8191d509121f7d0049d1d14cc6126e025c4c62535279f004120ec04d66e0044a099d024d49da421048270e826441d3d1f81d4479e3a35296d390e4c31c929244bc487f57358247a8a1fe1db4a404971583e020f9089c356d550d62c808293d191d1cc4a4e48829892c9e90899d121c02fe1205c4209876d630500c3a450ba55009490ac67318c02932e10b9eba2497474fc109489701491f0b9b67))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch258 : ClosedState 0 238 (0x10000080040006010000000000000000000000000, 0x820124bbb98402010000000000000000000000) :=
(br 128
(br 102
(k 8 12 0xc681178010bc740c5c7b00c02362096cfe5e4a2d82f0318c452f1140692fede0f801490317d9191643e078045e360f912410103a8d590bc05fc3f1787a48010307c521f80a48024504e338e838f97c7ba836a486c0c0fa496cbc0b9e90e3e417b01b5f033381c87ec0e1c2ddd8062e2501178e8208028a925f1a1a0f82e8a0bc7c0200bfa6401d7834452f171b0043790f1ab23787e2f699280bfa64379e8742f01165131a2e92c22487c1fa48086301ac8033bed902036f017f18c1b010b2362caa89713adb1f1902f6148aac61498c04fc388d8aa1b439b60292061e0928187390070e8d6726ccb3f0fd24b6c66687e037f019909)
(br 87
(k 9 16 0x1d2da346d034cc6d0f0f8c21d185bc1209c6a28ae0d30928d81a57248742aa1d25b449138aada47916c2176f13612b69c8a47449c59fcbb45155b445489b69d7f49091b0309406331e8251f0d07c240cc7c34330f84c088109067224e27cd217936d1b44e4a36f631a04171541917030324684a4bb8ea40924263fac773397606e2d843ba4c68f68d6d0248dc58291b7518c6749bb0ff8674969091fe8320eb08611468f0ffc691ad2928109d37f006817b46a081906d5ce40e8caa98494fc24a34644785d1aea1fd24ea24cbb082e8d194523cad170942e322480ff4dfc4a923fa2deb08e833750fcb641128c9388219ad8251b0f83e33cb8e8822de8cea665d8822e8b1a921a5e43813021d2d8308659c741933939781747984bcfc671f91f025b0ad3bac99c74bc7c338ce2f0eda0695d1e611385e17c9262f071703c8117bf85f04018b9b60ea763dfc6100f1e2e26522ac0f5e2717c2607171904d1e3903412c208a261a2eee361de1c6d2926c45410d0642e22bb832459b41aee26479fc13ab291b8d2d)
(k 9 16 0x168d12d3903a320e8711b2d450b44a4eb23080d2b9cb6cc8169ce1c740b61ce5b443894745a4e178508d978365b0e8a522284ef617b785e1b14c5e48a246c9c0a6443236da5a22c699824c6ac85f4384d842d23393382f0d9685a338d023126372d0d8705a36067207c0d039697b38e8c80687267932d24c390e0e818320d2d0b4cc6c0aee62d87391999e35b4670781a1eaec1a462c8cc6dec2c82339031b0b28233b9978e846530325691c09c91200c6403233900c06deaf998d8412d86446722b48d641b331040c88cea7a038f8eb397969385a06c080f811b43a0e8180d812d5f872cc230f37803871d09d0e01af968d83320b78071b21c7c6106ac99c740d2846c0994964070306ccebe3a5a5e17d0e5a3305a26ae4921c823310474be35145c199263417b38e836064cdec39064cccf1ada2086d458688c0c0cb987d9c9c03006be5200d65dc8136d644913818783309d9e8c81149c8c84aa80c85d5d14573689c3c209e8324e6d7b18453576f0ccda17a280d6d22abc68452d8931ab219d7ca45b4684e3f399483f3980e5c5724af89d543c8703c8a5314d2e273f812d801cba1f455c640f36a3401bf99cfc0f298a67f025b21cbe593f99c97214070e5fd157990963)))
(br 138
(br 122
(k 7 11 0xb200dc59c034c8b20d819d94803770070e38ae9d8f8be1e8931a00cf51afeb200d9c9b1ac3ae70a3f9f87f7335c683f46a49223f46b5bbccb18b21a406b2fe174a41f9980cb29276aa092d38619e520d1b249d902490972949228da3469a49bc06248a51449693f7f07e348d835b4a4c6bf8291b07e368d493b2d01)
(br 102
(k 8 12 0x1146c3f8e9227f228d8085d1f1ec6c1eb3804fca43d009140b0e8fe027ec602e06f60e8f83a8a5e43804031790e0300206fe7a17c6ac8ce1498c043d0bc74cd25816fe020618c5e2e3185ac9f82f1710ccee201cbddc7c00bb83f631791b122e0e85f1b328ad606e5c2446caa2c99cbe5dbc1e954752f0325c5ece3a30c2e5e1332e7e9602c6c0322979a66dbb9fbf8086301114be35240f964ec8922404b38607a1d2f591ec3a22978f44922aac6cd33f017f25)
(k 9 15 0x946ce43f1eb18187226ce73cc60d0531a637387094069245d7c1f97a5a2672398be7ec6ce05b72360b45c4a0b45da6d22f0b635ac1b13635dc9d634b43f9aedc33972f491ec2d0fd785a375b372061f1b0ec7f3f04cb214b396978b22d0fc2cd200cfc7f2d291167ec61f8b4bc168b9362d690d6b0fd86169a44c9b1687e5e7622704720b44c1f019e85acf42ee4a0965c3bb4e344a7e0f9d425c7f764bb481bf86997252f05933dd9d4bcb52474040f8e83e004a4b46c1f2f05e66074345e3e0096b58de178c712098ecb59c891d8262f1496998ee179d98239448c629337f2045e349496809fae81bef40c745a8d1bc45b7c781b17b396948be1d16916de169bd5c4399ef46b0d8d9905f1e1cc667a260bc7e3a3b9ea35643f0e8b31b32c605a8d1301abe8d3d994318c071b073972e8be4439d79245d2f3b03673af1dd8e2dbc318bc1c2c9790a759eb18181a7387092be0f97b38e90e2bc4967071b19d745f03a0e06038e6ea760d2f2d265123301b3231834cdac3b99e2c8b6317b9c68b836074d35f7f3f1d4d33bbf9787e1b17c7609965de348d0d0e968018b6bcba3a2e9f8065c9680614968e9246c7f3b90c06dfc772dbb3b2f070072e018e8967e0ce5cbc2f8d0931a5ad625c744309886ee0b25aee761dced2c6c771dcec1b7f2f250145)))
(br 148
(k 9 16 0x1745d13bd838d4372280116e693886ec16d685ba20048f018e4b59c27229ee68b801450039a4e21251cc7b228bc7e0e16318042e0d86f0e012109202508fe7c66808a62f45170d4943f0b410dc0b3f5d0045e2d5d8b62f1fb980218cce240042e3f9ace0e15734949c1f21785e020d8bc1b012d16c360a61b45172d370d16c2f224327e169bae9862d0583caa1686a2d07838aa5d81cbdcc5c9c1b03c82250bcb54c961fae8ce33af8e66a05fbee2cd0f0065e298bc36be5a2e8a4605ca6196f10e6769a7c1e4780d087a59224fc47b38047dec17a28fdbc848f19c3d09e9d68de8a0b45cc61e954391fb381f1e023226dec0fbd9781f2f8703f4c85042f26c4d80b5c5d3ef608a2f0e22a982e452f009686b595a358640c4a5b02cfc370dcb6021a0b40b013f5d0bc3f010e413012d0531796806842f14c5e06233d0f45a09809f83872448d8320cbd9e872132d0649d130125272b065860b48b225b1146c7efe00c7e073d0f52e228d91e5d3f67cd06c7edb2c878ad590923f22b8b383c3e5f8730e5f991fc6fc30b3b61e024200a1c5367022975c5643c5933ccc2801ac8780339bfa2cb802688c83cf44108332ce2e99cd39917405fcfd8c2f9487e023f9ac1fb5cf86bd16f1906401cb8067c2925c7ec6019eed87aa8530d8fd9c59018fc0419e887e00b3957346a1fce87ea107192b09)
(br 103
(br 158
(k 9 14 0xfc0c8044235849fbd88a2f87e561227531b41d1140445005fc24390e404b4fd74551142d29011554c2ac2846453d0f8e846032c829911f03e231d2e804b4210097e714c89922062444c29012d451baf074aa0aa3e3f091549b3907c7e523af6228741922825ad4c168f83e3a6d0ac02148e813bd1c514159c804a4b42d093f5d05619064247f608a6a1deb074da45910643f5d075b411b8a2968b912332280c1a8f914072200bf8da45025bc7a5a7605a4626488e4119c968b8460316958560905cb5c49c6e4c1d1b5546d114246f0ac240c1ca2ebe014504968da480910ba8420601a990a3984e067a751d175b41e908420a42c64563a165ec165d010bb2ebf80849fb187e1f968d23e1d47e5a1f05a7a05cf40c0b9e9185e969c91e7f16949f891171f191d0330047c19af8e4525a76008745f2d193f5d0ea7e0caf5043d0043a7eb20e95e01411f210fc36104d4508d87c741d9486b71592440c729f86d7cb45c35de8361f1907cec040d87c7405bf8090a28171496811b982e232d1d3d0465a451b004228b9685a1437e5a21291d1f272f)
(br 153
(k 8 13 0x1383b27a27f1b3a27f291bc67818e845712d2305a4e168e95801dc9140315918ea342322847365a1a49834550566e1a1ec7e528e48a062d3b29d7016a28094bf84803550fe8a020c95c46008751a0ece27f292d75131d41a8745c64168985a020b44e34018b44cd55c3b00d54264c02f7e5209e306e2e3504818233924ceb0e499d6945f9485c29013a4ae73725a1ada22884de11442fe2f88456962f01154031fbf8481202306a5899cb6826096262ebe8a1173c2b06dc97c04b524191381c8e8c84e6d229981d6d2283a270d43ada45c3114396d0e32211864e474b4a44c098d5b41f368cc65542b8345786191243a1d4fdb406684bd15fc55b691512244735a772d035a44c0401618138bcf4be1781e88cd017f192125)
(k 9 17 0x1145a411b9cc098ac461c8c92855850465a7a118f9b8062d491d03e4207c051412514041930c3202211f250b41a8b8a515ccbc451688a00968486a45738d0027e0d154032e87055030d08c56e60a4c7ae12098ac462a8da72324a6a008025a8d01f8b6b4045da404c38d4090d3b1bc6a8d18c27440906429095513212423d8fc8d2d09229091b4eda405fc25094040129a351439c6b689ab91a27235b47f211b4423689ab83b9b93804031f8c84cac0e9c97c8c2c368589436804120c9b4022e1f80c858c2143e7319108e8d412ab2e0aa059c8e8c85a7f1284a823f9a43404631c8feaa1231834508e464017f25217b04cc6168083d1d35c24036d39013891d03514da3d84536de8640c0c9b40c8a261c97c8d04010327a1f1d06968b892049b75c6d7f218701a42098b5141487ec6fe12a6066f600968680696808e6da004b5144c25cfdb40120ac8590973638d6b9b00ce62c91492732f012c65508a0916b59cd4e1404206aa6397042c712451ec04108248a2d6b39a988216b592402209089cbcf435a3c44b18bcf43fac809085e8a05e8f6b6f0a40400948bcb574155fca47f630b5ac25d8c02fe9231ae849f81a2b0fc2931ab8d424e71a318526b09974b40ba52fec655090a314cb974fc292e968081a05822d58ab0b9eae261fb18e60fd5d2c130fd42b9012d298d6da5)))
(br 98
(k 9 16 0xc7221d1436e89c872065a2240b38c7b0c5a722e85b0e8a52178399b2d81c229792c28720397974fc4b114945a36b2178e41d9e85e2535c30fe171e660d4456b9b01e3327228d852a2b588a93071ac2719842818b5ad166c2d294cdb61c01938da662483533290dc92389241c0c038196a28daf85a00c3c1b2d0a406323a0682da5870034396a48db683e3f3686a0f168d8960c96898363d2b4b4a49ce46b06b07031d0b4e616467420e4e378d4030fd7cb4360eabc8213948cc2bc6c4185032d07452f0bcb6208de667e198b5b459169143f368b44c4519948660ccfd14bc1c0b5642d45710b44c451eccca46d745c1f9c83f0dac85235335d01f97b99491e173306c7a1d873863a1d968761eb24e56598cc1f05f66b20fca45e66ba0c8b6250f5ccd45906c0e063a4e104e43b1edcc0c12b581a2535336d55)
(br 153
(br 78
(k 8 12 0x4a03c5ab6ba0740c648903d12b60c96938990c83c86064b6dc0c0e9ee240615e4c578d2d876d094251d2e85a449293ac8ae609247e2441c0c5c8701cc824db5122be445e0e2e065a1a8745a8d5917fc63f01cbd0e528a0b4946f1687e2d5b5d1225a0b4ac5e0e0b43432244b4ac949cb31257c498bd5c4ade129aa35143908fcf7512bd8030d1ec94d44c9483257392d0fc392d8d11eea12a347512968686a2d0b6355d7db4cc272288a921725a1a0967606469f893a15c96abb68b90d114b96d570764e564a1141c451f87606da15e4c3f754b23cae2b0af5a521901a6d22d5bb9684e2b8ac1a96392a928fec591d4b48a08a2e690d6d1d4b91392c344892cb4ac94747f1fc062d570071705938363c2709c0c2b6451252772d2b0f01)
(k 9 13 0x1090e3a3e13824b416c3b682d01bb8ee570ce891e495980c1c12d984e06420b4342557434511ada451fc343fe797c99455701276192b33002734840fac21ebc88942197c43ae218da451d0db4903217f7722406332b1141d93224663f07442064529064ea094903375272f07010b6229b8681783a2ab86601c243a8d2e88d8905a52ba66764486e1783938b9588730ecca4874903cbe272521cbc0f0dc932e37a28744909032104a560482b4b49114424bae2285a9204924ee06249781d0d0648495fc1702e21b339c7aff5e0c8841211424b5241d13978380ac9566d0944209598f8421d07c24138d63c7f096d0303a4e211dc767f0909c42091c43f295db312e0f8e92e921206b224dd4492b07c25164266c7e17a48257b01974376e84af609776dd7156b624894ba14896adb449178ee4ab2558920977037f26cb71cc98da0329025245e0e020083f295d01c6a4e17cfc061dc0e062f9fee819257b1a892298d6d032019deb8764907093355))
(br 158
(k 9 13 0x6645530275b0e969ec04008e8664e2ba29785e6306463074bcac9c6319ae8ba298758c03318a4665e8b0a00cbc392258c63030d206023a3a8be1d0795938416318d4d14f40b8094c169988a3fc48b405742e9980429a2802bafe29802ba82c6004743d99ae8020096a28dd750ccac9cbcfc49865ac0b05dac040b104d40c8582e196b7b6300233933182d3301efe2d01a55d6d0247e0980c523a09c121d930564e14849ca981f0ed784c2d490104c3e008a4fd744504eee3bb6c3c24010840245c311402530d44e011d033d03c3a05c42f65d013f6303919108575e1f83e8a019d43e92023a07514af168047c3a87404fd74190667a0f16959381910b583256825eb216c5eba0c6823a4e091d463398785e1d1382442067a14c53578e81924270e91e1935a0978f8f6090240c660f40c66023d87413263d87412c6104042103e02335d7b0fe421ca083e3914808e979f80b81808cc335d00119b5bd87b335d930ea06924283c921ec6a2e04878186a0933636d55)
(k 9 14 0x3704c398c0ba480819cc1255c216b6f1cc826a012f1142f2dae88a17ae8b803451be41d13f84b1c2842168954c398b54c82722d89c41212f04e2104818062f41448068ac6129fcb62d80d97492f013d00b2b9ae5c0f2703d158c41228f64e5e3583c820bcb4cd74130b88457d30bc0bc85fc2616ee12c4cac179c85e63335d013f0dce607ec742049c925042d049ce1c391fc8a2b834825e0bc1bae2fbf8ea0f2281e1a265a92031a006820b805b442d6018943a272b01231836355c210046631c6b6825ac019ec2903d8dcdb447878ec24d75c273681e12358844e3184d98c612ac813b1d683c4ae6821387b1ab5b68184e1aa35b4590d46424cf440323564631ac0c0cdadeca5b4b3234cc64290d71a4963090cc7a14894fc348724a0b7b6d12e7e928d017f0063d1f87f1a021044a735b2702c021d072067335034160e50402336b7b104ab010164339338d6d1318cb22c978da1c82635cc2f3182e9fbfad82e826165c7e8d59025cecc0fe527e120ad9324dcdadec12da061385e970196b6f3f5d0ba52248c8481656895ac12da6605e920196c4ba097999e814959dc7a0612adc7249591fc26048acba04b593fc92667e05e92b31a0ccfc09030663f896adadec249fc6956335d6d01a555))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch273 : ClosedState 0 238 (0x80040006010000000000000000000000000, 0x100820124bbb98402010000000000000000000000) :=
(br 70
(br 128
(br 154
(k 9 14 0x43b68391b01b369cc9c38482d04c3a2954393e872556d03d150c0e8f812451b2641d0d82c1272da5b8da660d8aa1b6d39082451d7d93010be870905abe8a5501e2d454300caa6b932396f5bd78082d870e424874502554454335c1b46b795f6e0ebe80ea8688d4521c5919c6848fa46b691a8a860751ada00e5c255448cb90eda22c68824b87d54c216c3c8b238e184aa8d7f3f07d971d155b47f3f0301490556d22a18451b00db4031f4365a16a85ee442ac3d0d543d9bd163a0fd0c5aa50d610018f8ebd85a2db68d97e03168680fbd86c74da3f86a19c8092811a66fa5a1d191542d4699b688d006fa5a2e37a34cd143f87e4ab2129fd1433228970c17308366d39030fa873d86e845900e945c0d0941b45a111636fac2164fc366d391143ea2b087233598d2d0113)
(br 144
(k 7 11 0x556d05e490f5ea2c041240c0401248bc7c846f1b52401378e826209783802009c84c0f108010783938b23a5f3a320fd3a5e072020646804f62600a3525b41b47e1b0103066f61f86c044c593d83c1f19809793801870d8022cc5a48e6038f964bc85d40fc0c3f49010046f492161)
(k 9 16 0x48a2749b4c2d2291ab21f9f08a3f9f0d0f46700964fc3e0e13e422705c645509071ba0d01138025519259d02cee90c044e4a108021e87c841f27750062e120e10824508088412de2283e420b8483b083f4090ea0b804648b09070010719049b81700a288412c201d171909c02120e049bc98186d005140b8cc98386f14a03168ac2260321d45139423745d14241c211d4de8a09612f0da0e4049c19aa83a6293808cce928028d0c2ea9b093783f0103e3300964c28ade8d9f16674393e8277d330b43e2530cd8b3018056401331f4123e8096dc85a03309646147809f8030f964662e0ea1803172c8cc4cbf1f8b5762f0145d50d1b004018bc04843686c452f01042a62f1d7505cde0dc58c8011b0d03622c381b332c978b85f1b17aa84500ce46c0d229780848550bc06746d10d143f4e845dd0cdbcbc05d41d03ab2020fc062c3494011bc9d171922c3a5f8b27f1a0fd169de52c808682a805bc6c0bc3ce8aa014ea2c3424dc1284a0fd0384ade0fdfc3404038345c07e9bc0e0d014503a8d07e83d0f8e8387f0146868024b9e87c5900c6b7908974683f4550085c1c1a0bb784b0a4812008841f0961092026d138b30097848382f1b81d5500928c85e133a0bc5a72169981e3f0f9827d9f09674042f2a87e04978197d2d3903ef61c969987e1f1f67c259d01d50d5b)))
(br 138
(k 9 15 0x11a8a092a8423e8b0344a16d32c616c345d14018f908b66b08ba3321f00322b1b58b25e2e133e248b23322812b70e8f9782e178fc885e5a0691233258b0bd2230c0494179ca59250bc8a26025aae06c19805d4011f1f4022d455b0d07cdf0f9085b16ac966010e8f848b20245c7c50ac80a29780bc05146c011d259f3b0021f210431a9706a282f0b5f5156c0f914345e0043d21030f514551f4907a551780928e88a00928012f128fae8365b03e25011d05e3e4231932132f06c94010982d5b3d0d459f17422b1b5c581f12ae82f36524742aa4868330d250104c17895fc0425099da2c0084ceda21a8a0043e922f07c027f032157430c6420574fb7ad869241f96c8a4f8e80929da59321f07c7e0f8fd24043f033013f635d02ee62c80c892c9f9cd8c8d07c7e03010020e6f1d49210b)
(br 103
(k 9 15 0x450480315c94648a26114ae1a358ac0e958d8373e264f55c652c0c8b82e595f012c70e0c824acdc1d048361a33cad2c9c1280825018b056922a8fe024a36a358c6442128158ca5b180c9280832012b93370aa011b1b8320095a581c9f340488445136b04c07c361a6b174505c8f1f210483817073588b172b0b2c6126e23c120683f1e09930727710bc09c31688a26178591706c5e028a10804012d0b51e5961978f83816805142d0d490328a26962580ca3c5e4c1c9c2b01f5d0d9688b0cee838683e0b8e4aa013f3983f2b0096a49b9d82f0f472da074342440c1e3c9c5c2f1b40327170ec4d55a42705caa1f6d0aada158c89c39b79081842732f26c0e819b9cc4cba80db4449648485a53f6307c01210fc390096b6875248901d03631911ab24218c2d493f017f1744e468b5b4478c804198c804b4fc6d1385e3206261643e5e1f8087eba0c6eaf64e1f90e130096b68da3684c5e27030bcfc2f1f1d070b)
(br 153
(k 9 15 0x138244b22cddb40393816376d0dc264c0ecdc968a2591616da09490244e5e07602da0ae749c942710819048b812211f3900300e96377d2d1703a1a5743450accc129382b2bc9a588a1152d245e253b09c6e860bcfc2c07540d138070d2ba284e45834dc275c514452d0bc45032707090dc164b2b1245e032106e3a8352d240705c9cbc391d5746e3a9392c372749c97624a074920e2501c9c06a48952c3c13838bc921602b20da179089c123e720247112aed983a07908d21206b21d91a255d139b4371a2564e139d807276909330dc1221bf81c03e333f3b0fc3d2c1f9d90cdc6d0b490dc6d1ecec3d8f8f66687ae12c3c86fe4a1089c2b049b84936a589c3c6d24858491f9b6947f39430304a7606a182c5b03939780aa8ba47a28763222a2c342f2e816c9d08bd143aae8860096a2adab8330cd1434199d9d41d3e8cce81e174046676435725114331902559449565a02008025a667602557dd0680879126d694b072ba448b40649924cc3f018ea570f016d0b01a754b056754b06b680087866741c2a8cc0f019d252713)
(br 158
(k 8 13 0xda1b58d14162710a0c8180f8500c1e7a8ac60640c079e87a2f03452d170d31e2d0b47635858c9983d451bc4e1e09c3c0e819e8ba630b4bcfc318785d3f0183e9472da16020ba035bcbd142700c41451397848b91207a28e20b9384b190e211c4e41384884bc0185808024503a12191090e27450081b19e81727009161a3883c011746442270b6313e72008e884010e93979f821048064e721385a27091097892030ec4e0e89c42165e023eb21bc1eba2709c7401978332f27091d41e0e80f2f090bc844305874492f01033d1ec031d05e2e690907a06072b220998597809f84200c74124e2580672020fa7602478c80643210ecd2120b024411d0747e419d272f1f0261f391058c138e824f60605824cc198960b3d81d283e0339016d55)
(k 9 13 0x4a860089ab80c89c99a40110a1b581a2e6347eba5b01a860fc0634129210c0474dc370356c9c6318c063a0837602921083c320cc724ba48180bf8da368e87f393f005244c2c2f2344c8d4b138560d034ecdc573589c6e4b9f18c17711d8452eab8bad6260643c12ab9da590e63174124b2b1ac56097104a0212959d9b8b65d2593c980917690740301428c601809e8633d168c62f013f104031a0658c2e9fa34042f11a3fbf630f40c85fc031ce147e8d130b0bc8536a347246acb98125b398de0f18c5e128d59b302f691b89c241d049edb40cfa0fd740b6d0bc8f3f6f0ba6e2734849989612aac2f3301c98b2368fcccecab2c8da061e1b6ac491ac4e5e3f929987f138dcf4da06861f95e579edfdb45e558da66591b40c2f1b40dfd244912e7b036d130b0155a5))))))
(br 52
(br 187
(br 128
(k 9 17 0x864537511442360089216ad83a7d108046c641f9682d1f94c119ebecfad83a090ccb20667d167201a3c72025a364e1a21c0267750cf7f12808028a005fc2e42090027e0bc6868123e94c012acb8e80922f19ce35bd2421048fa010d5b0242c80c5b723f128084212a2a2dbc6d840c8052405c0c8b8da2803990c90ec85b6306d0e2e12de0087f1a09c5c01ac808d802b60046e2c34dc024325a7a699d4fc22b083a18d1412a62f3d36a484e0243cf4da179fad83f6d05e32011f8685e8a1158412098044e3316360e4689c2cb190d14490de8a363f0fe3404210e8022a8047442060bc05163c2f1144e213f36a2c2f2c514da58908391ae9084109f80a356525d48733cfc3719c039e3a0e91a8ade4386d06c840c2145f109f662c3f2283c3a1f80859412f071900c7e01806923f011327f591fc2e13e0f63320642468a463468b80606c0c7efe028ac2164c9647d170fa06862344a263f8362513433907af601a65bc392d264392d8d1648700c4ce474640748b2d1b392a8414387b183f169c8ea6620b1c6b682901a1c3e818065a262e166fc1e04d8403536f166358c89018f4033187a1a291a1b40c0dd711ab3270e4baa899c53f859bf1b40e5c3f00db61d8c241b468457f2911a825b0b80b4ccb61a41391905b523d01cc8252d59826491ec364a0d4982dfc1d1f88a36062f917d81840cd3232e1bc745cb096c346c41228b636ac3f1f4923a0ea847e02f42bb931b45070157)
(br 138
(k 8 13 0x1488a228d96e7c00c84a4aa15d2457250108a732dd7834290345c1b012d004011b259f3b0faae1f625740940ca4842d124248d83818577f25010248d8380836572498e65150c09174122e14897030fa970357492643405a4990d68a2e0a4248a406256f59210ce338d9485d141ed42364a5b3381b4507013b4b00c25c040d24013f02931ac9fae80e3f0ea3f5903f3a80bf9bc0d2429318b31ae642124c63a0392404498d08d6359148060e86c1cd3039f80bf8a624c690e1b8b6f450b)
(br 153
(k 9 14 0xde6c88c1234869b86d21d1446b6914fe4c3f0fe131904c1319d9456f0b04cce1f9142c1b9484c4a04ccf263f88a2617e23209e4c8c0056c3c341f8595a581186a581a4e098d496da05a321a1366a8f0bc65142c45498321ade0e00514074d9b40c3385c641aa289c8e4cdc1d08c265a069a8dc2b12626085eca7e207868ac652c228988c230fa66321ade4b3e348469f85867f1118ad2db46701b2696338ce3219d17645616920451f8b40764121d95d88069d87e16022b7f0712d172337076462b0485609b1027179304f261f86a3eb7818fa5a1a2b3b19078b0344325045dd3ec995e520e2e80119abcfb268a2e85a8ab6198021e00467b33e229764c864a2601eba45133683b3f8080f9f0336f7d50c98992a583f330ab26061164c4c0f1f8099fe864cbb2f45070b57)
(k 9 17 0x495c97174fc0d10c4e35ac049ccda6a4e235641fae9982b012347f01214910c4ee60e91aaeda160671a08ae31a2e556b0fa19c69745cdc0d1a93918e648a485a453985a168e8bc4b05cba49e873229bc68160e8070e1c806aa826a159d52db493024098b350ba22c6c99a5ac18dccda6a4e1f51ad605a1b1a3f5d074238b353714c8d1b91ada3a1ce5d24175bf3c8d0051aff167e1736ce02c042d19938fa1397a286324a98bd9c139142cd20bcb605cbcb49c4535858bec08f6cde2b3b0064e1e4309da4158183c8a1762063450b5315e633716429a0818c68a163a1692d6c5f3e8b0b6fa049154c18c4101031d0a742318ea285ab9e81a370bc0f2121c02097425359630b21e5e8a104bc742c008b5762c0be851400e98eab9f8330f616168d412ce730e19852ceba1040f0eab858e21a85b3b185615bd80601879a83a1040cd42b7b0b0062e0187841358b27556d07))))
(br 128
(k 9 14 0x4b4e642886018d451d446090248a0133b0b78012d2296417850125a7a0e114425e0a68a3a8e9e8175305cbc240180b683852014c964dc2185c026744b78990bb79088d011087a0e228fe430105c85bc749912e062e12c29200824308091e4e3db68c62f09075b2344e6d10d148d3685e8d454909c6317a2829248081ec6da0e09c4252990da0e02108023a0e81db40c1300a2c7806018084ba481908976f004de3a298741c468ea4a2b08591a01cc8263ea1c0c5c3f90e268d394305b4250bd96c0796c684a0b6bd0e4480e5e441240c1cf4498d1d010c2c6870861e3d16a98fa011d0025913165122e098de1d17008181e0130a1cb82e0785d8c590f5123343004b44e35144b95abe2e1231801469058c41490b02d070103d0c63235cc062d17876d57)
(br 138
(k 7 11 0x1645b9f0b417428931bbe2440c5aae761f40c4a01c4a3a02019cc845b5d04d32175fc4a028a86164bc2c8b574122e0bc1b460e8180b48577f0424529248b61ade960b404420066c7324cb85a6b0f40197491d030ba530047f631d0704dac0eb192e029207404520e9cd8c92de3582d01498d450b)
(k 9 16 0x84126d043a22e8bb589c71348ecdc2b005ac4680a48920eb6ab858172a8873ea345d15ac6e272318c011389826e23b07802d204ce6ae0988413016b0b012060589cbc27228258e142f00c841381e120b8121e8a06c605da404f44b0ae8a1673048de34330cdcc179989c033483c261459b98122d8bc8602661382434a480819e87d0165e029204b9c681e02dfc4b1709c3c0c17331244b3f94857a08aefe1607a58180b6aa843acaf8334b6d23417b591a962e8a1d86a1e4e474a0468a091cc3b6d27350752634cc82b29009d9b846961b40c0147a281d20b69585821048046f06ae9b822e882623171bc99a5ac1d24892358e81801490922e4689b5a285cd8233708aded605dac4e14955326ee21392c1680856526e761b9ada43724802da1ac844e31955b40c0b84dad142e959c99168a413826242704969c98c66208b64e02ebcfa2f1d0104f0e7d1f56cc704816aea61397a29321705cec2722405a59c173380903178160f635903c1d270ec2e0f095508a2e14b384513818825e05d1412c6b3430a09c8a1635825a469114d6161a63c122316c5e5a4e2fb124210ac9c6335a28588a090aa26229493a982d275b14cfa371386300819142c740b1ac460b1d048731a4b4749cbec47d17812455314c248083c740098c75142d5cf41a8391714ae8032705b188a4c9fd1ed251914ec059c331187f1d3d818fe218ec0c043303a4e0b031718c02056162763030f556d07))))
(br 128
(k 9 13 0x1b4a610aa8043d2980145139f8337b6d6303e421f87c9c1f80a2978453d0f88a5e0f87263009385e631840514fc636d87064016114c0041c24bcf453178f88a2a8480d2f013f3685922a08cc1fa290404438b90c026e1647f014505c25863524094d8942104b784e0174a64393e96866011f1a6027e1a368bc8f049391e50c89fc1f2d01075b02422c9a2c2c10c2513d90c916c28a0098425bc228051e13866da17a28c858020049c6496741b89430c7ee808022dbe9686f1a049bc92219b85a378b40c193305a2e8afbc61a3e832da1542e078b4e4649c138bc0c840bc649c190d0107b42108fa26436f0069e8bbe9697624d08bc0514179087f490109071b0fa7a0f05c725a16c687a439ecfd1a06c7fba7b4687e8d670d0121c378b46c4c078d836fa8601e7e7ac61f87d6f05a2625a11b0117f0e010050c2b43d0d8c43004b44e35140f0e4b4430d8870f1ada02e9963c500c6d638707c873f07e06291b31c7e2d8d010957)
(br 138
(k 7 13 0xec0fd1a921b452ea18498d6916c1d96c1a004ec264a8a373e0350cba068dc58ba451088a06e64850c032e834019240486134510c024a76ae0d96c673f234362b9fb4876422987d0db7a348d22c6c04ed152c009f80107398028d492121cc66f0923622e1c367e0218cfc01498d450b)
(br 153
(k 9 16 0xc8421945071282d130843224ce8384227c4d1497645b026324a0c8197d8b070d08a264c88400948fe2d3eabc4d141c1690c025d0ec868a264aae2b82ee2038feae760b807df0b80efe02d2120085219cec0514012100f2624c4c9419c0e021345368da00a292f88c8266d08a023d9088a264aae2a89d49d73f82d5f070763201edf328a26038fc1303ad80e03879169d6949010d24c010f2b4b0841f169c856661581a0e022bd0e06bee881c420121a28120b91a093b2b108bf1fa487e4a038ac0cd202b20ec044510804349301cec6401090042e46824ecad9cdc0984a322b4b03867099680996ad9a824341ab681905676b3626e048fa0915c98341e2c17a4c1ca11ab68498ceb8322b13259d2709c5909c0c3c211f021008c8f9b91692139f90e1a8183e469f9991aceda1226a8d132451a0201e52260380c78ce179089207010f4da8d131908d93130022fa10757450b)
(k 9 14 0x10824ba10c841259ae8257b2e808f80f80ae9f841199f5ac6b1a6d08d49212e86ada162d8da6a4e11b260c87b58da2b1f574d46d1f574dc350931a8a5d0b16c8b3527230128273248bc411145a6e148d5ce341c9a8070e0d55525b4175a5ac019d9a55c009547c738d3500292234fd741b45dc4d25f9cc06766a6e1b4d49c01004fc636d18c45138d0b9b6705a33270bc5317c7816ae8a298bd9c73168c68a2f0fa8a3e8b49d6c7b3e84209138de091f4b5154c012585a4eb616c5a4e5fd2125f46309df56c330437d454931a984e5f427a244f6025d0d492aa2a89c49015b174233910c4eaaa6284d202005651409078b41db4ce93978f82d5d0960b870161ec62f45114ba0d0ec6b698b1ec1f2c979749917a28581a633701174078c63a978085ce93824fc290987b1ec670335049cc38260b4a59d74018cdec123d904d4459a82d255423c2cccaa67636d07))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch292 : ClosedState 0 238 (0x80040004810000000000000000000000000, 0x20124bbb9a400000000000000000000000000) :=
(br 129
(br 144
(br 101
(k 8 13 0x2f98a788c278ba46be8e1898211d7cc48d245e1887f490c292825d5943011d7c629afe0ec140518bfb08c122c0f95f47234919c464f2f011344901338190116402ce0a278cb4d5499d7c670c80a384f411db524cafa6bc96e3ca99242b45cf3461ff02e59a3369e6bc3ce2ae90a79175973229925641f64594a338dc9882508da9574174c90cb22ebcd7f688203ef8cce26423371b0dd3c1b2787fd1c4f5d5f13c7627d6adc474906c4d5289e363fcf0fdac6b4785013113)
(k 9 17 0x13cc4668e268629e104660ac2926507a4b331241ff0d68e0fb5989eba622607d244941046da4f24988be2109b38e81b06d2624338cd7c1b16692c20cd8c869f137a0cd7c1b8d9824919a7c4a3815d966466262644d3416505253c248d836492301e92c22f884c63fa1a7c48c249826ce236d19c471b17c26466e17c5c269e2b88c4137b08869e923a63c606c9241298f8c24d33af836498918c631344c89b3a98ce3a7a0ca9a67595f06f20a4b0826634f89bd00429a083e014961099533d2fb382818c15849e82f37e268c66610cc405188f8ca49318d6214c8b261433118c14f54c52808c4016706232b387fc927a188f8e8ce1940453671b1a68b4da48428f4cb2a68016513402334961132a9198986f8cc8c6c012b84c469a2b9653cc29206c4cc2ca62184cc04ccc6c4d99b0a48294a19acc7f1180a6850e58b90d3d1d7c248c4474a0466203c04219e9982a48d80798b180233028de244843cc52584b3008828e1248ebe210098c6143314f893f0cc4701002675b8c667aa470ce2663053d0667af204ccc433102e654c8cc622618a18c2c67aa608c434f470c3320138966335e97ac2308286601471713086a629a7b1c4b9912449041479230cc051f67176750fea88e791d4f2f))
(br 128
(k 9 14 0xd3a8b80624841880431330eaf82101bf09b09213f005121f17c3e665e9205a31171cc3a1faf8b4ab3997c5a2e02da00889013f21062921339998d802170045f4996e1a2e5a2f87f120f983125e420998c672f335d05b3a198b51c2d0d05c19013960517470b25a8b029b4053313014171dc0a02da0145c2666014622e871dc0484346c0085c340505c34b41344998c642ba004743e008cc33e35f802b68b242627ebe062c617086621721e30c45902909fc4a49b8413c99d4c0b28919c7e7dddd4776f10414842d06a68de050038b163307d770104d4c0145e1c02427199868d82f330482e0b83f4848934ddc53310d012a6049985918bf85c1d448bddc85bc02e1a5e662c8041e773887a19af8e3122e420a92c209832136331c5a31b98b82d832183f248b90c79104b27918a18b44c3f6353a907c311ccf43bc98f80a315f1731ce61d1257c0418af84cc6860b82e010d0f2be1c55a5f17310c4044cb5b4630987d43891ca2e135f05c0221898d53d0f4c58f1c63733357)
(br 160
(k 9 14 0x126a42f21086016d17c86661f9084921591cc311f9cccc1f9ccc41d0117ccc518ee5d5f312d6d131b05ed6730260341d13993d05a1a3e2e39874528684cb405b42f05ebe266635cfe1a0f9790b381b3721c31136b01f99672f19c62e625812ae3c8b49b16c58c67307d0e4da0978136f2b96a9b5d486e99062922f590d6371703493327a0748267bf1f8d65e3e420f81b5f2d0a504de57c2bd2d496c3899170347d9db40f4c6a606d3692135f3f02e9b6b7315226f0c7c5d19e5ca99b176b2f3383012048f8df32168bc5dac188c67a2ee615ea60b97b985e4301e6f45a182fb06cc8982f53630ee266321c825e2ed649a9044b5b18dd1d8262524fc170d6a6c6e62a5121f4902e761da082e1ad65e6605c20df87a893f636b03abe05c06fc188cd7c1e99c49fa480226c5f21d3bc487671549dc7c1f05cbe209d9dd645f676b2f2161)
(br 140
(k 8 13 0x194634d1959c638314c4609b3866171b49933131b0da33990eea6b22f8330977172640d0cc245f360e4c593182623918b89d170265ab306025341783a902ece0b8da0db5c42d298840ba5a02da460d54c011b4427a1f1d002da5a36886959c350331626062798b2322c35b40117c4ccc3d0e87f1206af908d89f0ba985f13330a63e249957c85341b438d6494384d4c2c87dc4263a23924170d05f342490dfaf95238c384c1f6d2d833b165061db5845908d8598b14e753433830943)
(k 9 15 0x4d09276034ec1f0be6cf82e16a48e5668ec5f2d176d930c4b21db685f313343570e21705ccc342b8f85a298b4ae76b22f81f16f4965c4bf2f9d8bc981d79124f2b231436b10c131181287160c46c131db3813398b43c869aa60e6360999534ec86660be9a4219d4c66249945e42760d9350c10c5a9b520d8869a66260ecb42d0b4430953a90ec3143331243e24af8bc860d5c2d14e243b33047261d9987642ce04cec13431363e5f2110ccc098843c86a60996a68531e4b4345e0a6b2e2188a6b214c5ef23e333b930320bf3c354c1f2b908791604a2caf521899a1c1b58224131604a9868a6c62997cf8311f4c90821298e8ee1dc74bdac3310a48654d1ddae2c6b134313c8423316bbb5868ee79035acbe7c152ee2ea60bd643e4204d4cb55cec6b264132d57089774cab90878d65715c66c61c677215f043c610bbc48a65a071975f4490aba485319885dc09792f43616f04661184040bb6c18686d1891b28a600b0a0d8c5714cf2460aefe23010cc4c6c5915c5c1998a644717cc45f360e4c23309122d490c46d1d1857d942688c4d548be66c21a13446615f448da5a922e05dac5305c62660d64d5f330d722a72e1a0cca6be0f964625a93065e9dcf20c43179a319423335fc3004312cbc96899d8c21257c5b061e4c6174d05caec21845caf06a600802363595e0c1f3c826be2d4d6d0f4b)))))
(br 101
(br 87
(br 137
(k 8 11 0x4f33859062ba7906674b7724483e1338762548e086741c894a38170b02c0b7f4d04e1e3b01c2c8c2589cec490b672943a9e6241877254f04b5f472309522ce094070613c94266202922ee09894c59fb42305d5e5183062169a57a8d22ce922451c6752828767f479894c380baba782e6e24a584f5b898960ba792846921d8574b7f4794988058c4a63c293b852310fb3a586277148521d4f01c8c4914c18ee3bccb38b828d80a2856e16621b17c6246068fc7721c1a635e1b0a226032f825a15b98d2a78ee251444c779108e05ad038304c057704b4262ce09efe06c2c9e27561199d062e1193c366731295d)
(k 9 14 0x310c47c672695e5d83470864f77134925d47134675d313f1828e77204c467184c4ec40b0a186177085611317604c53c6c20cce2f7a0bd9ddc620b906230b938fe0daf4eeb20b9184619836f0f17ab20ec260c6f6143019831b20cbc0f97b08292dae829a108c1261831b174c21d8f97b7982479181e3b8317050490cf7a5e2ebe2fbf8291b05c1b0cf76be0c88cce2f7a8e0f85c428b87cbc2f148d828521f08c26290a5bc2924b08d989d8428b87cbc7f182298f17064265e84e198f17051fc29171fc4cc46d3e8cbb258830659c47277a09bb826622ca04610c4260d0c189f8bb0205df58206bb80bc289988d8fa1f03209a105df5dcbd3f141c04d84ce1f204527e1199c2f8ec1c07131199c5c3e5e0e837398994846675f0f80e616091e19125448f291301e524672a3c2f149db38b8d829d61753e844f529487c4d33829675d3f1840523338e62ea7c0861a30bb9e050ec289813279fd5c0f568965d7f230ecaf03c3b42b97f612163ca46cc43aa68291b1ac3206e45442b5ac330a51c7948b90a05e8c19851b31130297f01b49910997251298f7500e76136b0fe5e2fa4956524084e14659c2158229170298fe14298f58e14b205757c148b978a205e0704428b9495639e0a143f8ed2c7317a3311b23470b))
(br 108
(br 137
(k 7 13 0x14aa904f0d053d065e4063b952514701de534513c89a4728826253d0f40ea526bca98326b09526ae11c648d2c388949346a52680c0d129e89e0182a88bc38678b2b806517702e061445c3e0695ca59c143d1169aee0182f0e0a0640c9af2be360f80289b39481b291dc8e0517035d)
(br 158
(k 9 16 0x7e1f549527a07865e451429e5045103c32f20628c340d6b04d0232389180f977a8edc792c8f504c431408fc3e0790d5231288323128c2832a9288fa384e4f8683302f29a06b22394f68c5c17014647d9c81125027a1f144671f28cf51c3713a4c19817909a1a00f851c17813f87314170fd784718414ee2e061d8159c671be46093104619311301f25b99c14df31065e40c279382e03190622e192305c251c5309aa64b2dd3d1c26a9adde41e876f36f161a1da4c8607dbc09939d08c12612d82a4af8d8ce00de40a7e02852af5bbc99c6c0f0b9321ac4d643f8b22ba0781e131bc37b5829d948051b3c8ae6b04c8ac806c14ed0a873394876775906c02b0836441b0e836470d1bc9e8709a30317005198f246a433829e4ec7c0b829e42148e0f9173cf186a611e48e0a3ccda94b28211c5d5227a880f5379870323e2783e37a3d18bb3af978184122e191b5f009278b8d9e82f1f926362e06e1dc993c6c5c0c2789a885eb21257c590ce29ede817af8b812a201964fc0ba8964609468c3abe362f8be3a24877260ba78db14f5dc06ca6261181804c98d8befc6b04c8ac89e5194606320f5f0f4b20cc083b592f1f797d)
(k 8 15 0x11e610947eba1fbe89e489a82304b890e040d40b08d826a5984fc471fc12061aa097d48af512ade4510fb383eba0871751850a47c0a41ee352f23c82e060b87d9e44bc3b99d64770da887c273d009518d6099159710fbcbe83e3d065e4061b93c4f1906e4f4723359323b82e8e6f6e620c43ea2184c4f4310f8068119798714447310326ef29a0d8eea201f2abd51248124d09aa36ee7a20465e5f4248d68e2af94f45c1da383228c3828fb38672049ef2322194664775910d32638a3c81e82312643e208dde534050f81e1f7987a95f53)))
(br 96
(k 8 15 0x98b21a0e549527a09bcc093ca913c612781c0b9b1379411e40c0f5641c272a4132c83ec36040d2ba7984c407ea47aee01f60f92643f528e1b48e0fb310f46109c1b3226f29a3089a810705cc2161842c741f188a9ef3d0c27a30a641626f2a627935b61c0fd781c16099e61c0be281816609e40c773051c07a6585e5342ba98b213170ee07c561315f1b02e061f2c8263880d65e4030f826f2298160a2980de566444111cda0627967844f00c4de4a50c20f91b098a638b146d64c57d744f1e5642cbc83e6127841103230ef2b352a603e17056110ebe260245d3c0fd78124f0249ef4a9053cac83829af85c4c35829e5642cbc12b08ee0d6e2b2f302184122e9e1125f1b1ede8892f8d89e3e3d770298de3a0fb715979077d)
(br 84
(br 135
(k 8 12 0x360d8be27e29e8ce3f0d8262713c36be27e29ede8a207d456438c0b14f491358dd9c6701a2687629ea7bba9833af8d98a912f89e4e2fad8932704c4e9e4981a9f8a367a2c99cb62f1f8ce0308ccebe361386c1b0743692be04e13278a7a0d81b5793024bd3ef43d037164e99ca3594940af9025e06c961a03412b25e04d6c5f033e074b67a1f0246c0d45a583303261e8747e2f4326284c98e33d0d1b1021a092f4f7707)
(br 141
(k 8 12 0x5981015840314918ba294f0e64f1f8a406a79ad1e44912f8329e3ece02684032c85f591db3bb846674701a0971034ce33afa38ceef0217ab217e4c76cfaa2f88c1dafb3a393830abc0c611f87d056403b0a1b04e535f4606461d89c8e388ee593b1f670500d7a048828733afa38c240868be3221e8c25dc5199c671d751743ac227074be320a9e0e075274f09d9c41289c2461d54a82874f13c0e53675f4700635a08384e35864a2822620806321394918235f03e5e8657c1c74232767050b)
(br 147
(k 7 10 0x14c2488d6e2b218862364614862e24f670c47718ac88c076719c6218812a7029f8a0a43a0199cfc119b8711b94b38d828232784c23813f0d988754f1ad9c09a786246278dd9d7d1c2c01828c43600c143106d4a0a269e0189e128d88f4a6246029421f014053b2991676d)
(k 9 15 0xda51c083eb20e20e8e6d232790a820148f0a6d0303e6d27bb8166d03c161bc29b48c9e8e9a40b1ce202df80e4f6d09e81370347107f9b41e8c4909f461d93db5dc35034464e38a8fbd1d34f40308e169aa25b93435ab44f19a313294810ec1c9e279c6de8c9a462781d6e4d3f0dc9a0de8c4c1b8e20f46470a07624def38df3467a5b9349e13c9a8e1c7941c8db4c43115c6181248fc4f03a3c882371628bfe53bd7ee3467a007e502c9e320f9470811901dc68c14c520522711c49e0f9a3771f670ce4993f141c09a9f470a2ca883f23c8840a468ddce23ece55893130c40b0202929243b0293ca2ef06446628f467aa633892133d0e8611d0506e0713027467a498e867118f5c5327e620c4a33d132780f8c9ad4d9c6728dc262389e91a38587a1241c269a1c4074626a88c4a1064aea62bdb9ea780e2951cdc23f79e86e079c4160e6246db0e09ebc99079e80e055908eb70a313138291ebd44bf01651a3af3d0304c02d240c1e7a368068e00c6ada0aa30e314daee23c760e0b4721c6a2707c7a1e84ca43515e8545b4159c368e94905846da0a05a3adc0c3691c368281a8c38490701c963727bb80b132788d1d3493092477102838a6490920e119b8285b386e0b4093c81015244f6de31b5dc51a9826268dc8c9e168e118b204a78160523710987a5189807db891a381e1b89dc49e1a1d84f3a2c8c3ca0a920e6289216ce4098a00c92774662a8d3c1c93408ea8b1ea484611d1a38583d496d87315f1b))))
(k 9 16 0x3c8da0b290797127839b438829e42d4402c9f56a2061e8056d290168e14252da0a5b5c415459c38ac836475118862f23ca78522c83633a3a88051f91e1c1f8291d9ca420645648103c3bcb88c42c06d44f2064880571672918b6ae84e4f1e47951122f2b22880581790ecb20e2891c7335828b21d13bc85c38a2590a491590b67712f0f5320e2a67a0d871074f77510532241d441ad47020de8d3d4c11b782f29b588e4c9e0de4faf1b205264f53a3075971797d1f430988053d18cc8ae7d4792c05997909f3724c9dc40a5b9f53d446c512f04f311e8c863321bb9425344dc0e0a129341f46c9a4a6e073b09a7dd14f1c40b32f21e5f44701c81269bbc965c41b8944f0e0aa2a61f9e4872f1347e11d34f40f1bd0e4d517953a90366229974cea91e85e67548f4140ec9f46a65d311909d520d80b0e7a139747a1b31990bc18a99e86b0f48d4cba8e043c8a483edd4460185e372f5259c14bd51988da8844d6a141f60dc0e3609e8e6e0753a321c4dad448a3bd035123cc28b1d49e65e42c18c384f470f41462a65d08b234b2dc4d4b1b2e8050583862364d00c9a9ea6f20c46c0d8f2a6169b3208e169a5d1e4794d14d1e5d311b24c932480e4d4714de42c474f03a364f0587516d5f)))))
(br 97
(br 99
(k 9 17 0xb01c170e4d089020243d840f4f1521e31831521e628f9e80f8502cf499a9264c5340f13f140f0828b434d0b595320c9e136dcfb5240a0c9e2783f064092c8b614da95303c21a6a0c9f8a32a642689a0c3ea41c810641e9e04c3d844ce581e99614d0b5f2c4fa408d103a99753c0b610f2045d4f30b78bb29a79842624a52c90605acc38a98303d64c48303d06b2222991e625f058610f12c4ea534a45300c2c5d1b882162e882160a579f4a60b02f147d29974030b130a6166a0075e5d8529812377d43590714c0e0694cdc134b09626590d62622169a04c1c1e04ea50c9610cba0e048127312c384a26166150c441409c5994114ca68be431044c1c2d84a928d4c0f826b2e23882804b882879860f315650c1c18f6946a6038dc37097d28d1e07d49488c18e96e413086e4b40a681283219061e29db8be534d09df41c1481f6e62e64188304c08dc4ee220506279109c27521e4081387c8c18286f04ac807a9acc19026126d4a188ad86f610d44109810244a59a6cb283064f03fe0290e140f07564a60614d741229c1c381eb32c809a0c9f4a3081878de831a81e12028eacc29120293e6c05b3014051d59534120c9e2981253c5597d0706f13174129e14c1cd86127df8fa060741c9e4093c2615644429614078641c15040d6018ca9a083ac83a86504221e9e165e0860f03eb03d2c3502c74c4270a6993f0b4d00e730f15ca69a9e35926ae1357c06324294c074d088f8074d29836d)
(br 108
(k 9 17 0x2bcd84a4ba56d0da7a030060f11838f4c4099e9988f258c4a46f92fbc4ba91985230b898868b7029a018323e31b33f01442b940786134309a03c3098c5c54449a054c61268c21209ae2a2a60d64bcf498c302a62054c96610724c76667e1acae5281826a22892a9847233591652c9ab8952db57e1c2aebd4c14838a2a662147b56e128dc59095301f1e03c1c6e7652220ec515b311486226662885209fca1a2509a8a68c32907b143703a8988ab128dd4c1913a056f290320d8f27d8429bfb72ecc30e0e28896531911fbe252594b681814e6988233b279863b2903186130504b862b89a7a899af8d90e11198b2331b368c53107cb22233598e3daa601844741454cc4660f82538a9a88cecd6c1c46c0c2c8e8370dcec0c6c188dc88881d818db68766652ba07ea40e330241f078320628a383809a7a8998d851ac827a35171122a23e09f46321b895457c0f97e4cfd4c11e0e615f1f0860eb20786e30e290d642781c657c0c15e5d07575913c0ebe2610c9e262a4ec7c13548456494740719813710f83ebe0996624c4e45641e388f838cd4429b8840b8ac8763f2222b6fa2c8594185148b2fa0c9647d066cc7c38b58240517c3c3e59410591d9303ab2824b52a60983c6f819480629082afb3530744e37a4c25f5640277c0c2623e14063223cc206521861c6104819f43d7c871ca7619b32a41bc30c98aa9597d1f0700351012fab20496ca5c4039d8593b61c88527da91f1117c260a7868f0fcb6366680c2609c1f7868f9b5f290bb22c31f332f)
(k 9 15 0x12c2cd8b7a2c3e8e9341b17b7ab9d83a2f14a7828852de2228d46cc6c512445914837128da9b7852251d11226cd740b09485144b2a6824cd984f5d13c3445bc0b294b28203852594f111d2f09e1e04aa23628a984883a890222b616d440f592f6f04ac20bd041c07371120fb2e912c222c0ec20f594f1d7d710de2d9a83719d096d440169b46a25bb31b122199fa9866b6350eae9890e0393df41945325c98393df4163612e1db44d4c8de18816969a14c30cc85a6c38c2fb5218935b4c34c93205c7b78169a667e1a80727be8e8531d0b36829839842d9435330660a10a0e326506ccc2e3c1e063e8949a21cfade3526838de35268589e0282c31128f53dbc0b029a934cc7d134fb52478f48905335b09aa61b9840e4f7d0c24f7da906f0e4d0b1d0c46a0c54c671e3d21ca69adaa24381a95adf36b353413e87501cd4762141c144f1bc3ad3070ec6b059b53410b09e052da88050b8f0ec1647829a9997af87a5100c3c0f104627b023782d02c21843d3c0f4c84d6631409453402586244d40a982753409346f05816813f615f870b2222bcc445835bc6a0911532d8126104586b7a0587142ba989ac21766489020bbb0c4514d531164f40e282d857c6c0dc480e4f30aad4c075b09e135f1d164d48916e44135f0f5d05b0971098e225628d8b70215c4a3a9e01d3c1d16c1c3886a044aa6dec2fa00c5f89134c80730b8ac830895bc1626129f5641f2ca78e80705af82c41cec7d64d44f0531861cfb5226be1e0c22b972af7d077101c9d640f4f092f43)))
(br 137
(br 85
(br 99
(k 7 10 0x3883c87199328e310b14aba5305097110f0261a4e23afc7f239f85a688b43936669e99ea86b0349c014bc70cc9a7e8e1b81a270f1114a66bf0ccfc43cd8882c18662b8aefe188441c05730f0c40a05c1d5c310b01c4408d0a9574040706814ba0cc0e1a225e9162205578310e3f0b0443417574d4f)
(k 9 16 0x510ab0587113d212c4335101457110f13a119c1d83c9c310b034ae310a20f57478b82899a8ce8f0ccceae2887628ab85ccc0b8697e3f28abb38280a278420aae45826b74f028688c1866310cca53106736a51723006310f0ea78a50307baa28a951ca50533830a28e9a14a160526d4a2e46294753c25ea91647189f811858429e8ea29a0f49baa019264f514700c9b52a882c1c384200782e86740b8b4b4d198988b3522c1c268c88d2c0ea5abc180b2783c8c0593e3c4cc40b91817230ccf6845f94532266a18811b88b8861c740d1455c2306c789b05e4e1c760c146d7c1100a223614a508d828b918ae0500aae2e214f08c17673501e0695d3c4413e5d9c0bc78d82808815c42e264d80aced6088364b94d9c155e460d740b278872ba7c880f230ed9c673719c0f23270d62e2587857a5818965d3f3b830a29a28b38872eaf9185a38ce2301a57c383033258de0c5cec134185c4e1e108aeba1fd220e4186922832eab80d5d25ab0ad41abc8869f2ce85de55725174f11057a11b30d9c0f830a2362ba7a0c2789f0e1bc367910f54a1b24af80e14451a1258946c4c43cda94072e8d91857910230e0e8d92a78322304c764fad6704f910ed2f943bdf83170502c2661a3cfe0d828738f0b1cc7e76ce23d2cdb0b89c3ca523c4a16ce79a2e360a529cc2c8c5188c5c1105e1c362baee1822218f4f3101))
(k 9 15 0x62a65b022059b19c62a6014cd6e840c41544314ca18a351173505c66198660a11518339407279344d3f0460e4d513109a8399188fc05118869a02c1a899802cc8248982a89991e172849a1d211244ad5c710c9a7e51311b0fc99248ee1a93421834704c6a09c182998211b02d340e90a798a8c3af8424b0ec9e0450e1b4b02c9e423a0846d6cc42104c110281894744f0a2260293d860610ade444b36059861313c0e1c0504c1103071b1da320c46b62e4193c36068ee4702a4816ca7e32832894846edc3149515f010352982f5803173103d2ca11983c4e0fd1c1d299885a680223c041e17044866c478fe4202335f08662398e662664d534f1ac29884155c32088055312c6e14c1c14740c5c069ad1c2590bb90c114f12c4217050183630620e8fc14220205894534b03a960b0102c4b0714ccd8d345d1081282cd84b114386c74059c07419c3a6a38157cc60458c1125014f0a6875f03d33536319c020970ebe7e13433875f51470b6ba06ccd0ebe1f8083abf0ccfd8c140d2e8490e96f0c4b129e809860ed485b973d6311831f))
(br 141
(br 89
(k 9 15 0x482c3b8084e1242003bf0a04885441700429093b064421e06952128622008779d0fb3a22124e008587635864d409d8ec432210f104771d887843be08e80828380b0880a11430b86fa93b9087986770ee0f0a020b8840b8394c42ee078884c08010e9d90c09318841e4308486013b9f03c02ae084040f09024460431884b23a164443b072a4ee421e137be413b0ec4459bb8eccc2cbb908082b080d070ed84610141c743b0ec2c070535112761040ed60a1d82c478ec1c4a1ddf80ebe0a3a423b89c3b050b189139d8144447849cd77052111f821d81422921602ce084140886864b208b08ee5943184b2309641c1b338cec312423a0882208b0c484e19072241117d22eec203ac908781e8f005c121014cddc05089de4444908cc94040221a2e218111c23cf9d4440fa8f222eee0e085dc63b793a750711590047537944840b81e779f751161094f0df174884f199d2083833ac96e049ea603e049e4240902d6078386b30c320f03ca199ac0d0713891c30ccfabf02b6069ac01090345d6b16666010907c81a07273b4719c41a918461184afca8f3b138b300ef95282320e2b45ca92451e52760ba3c022b94ce5174799d7f0ccca90ce32712b46771175f2a4e28f0f05266673b21050c2408490842028cc78322d868240a426451c0d0481a099151c301a09c70096fc723c8802ac83b380e2737805071bc26fc2d81c14092791293b1a607510cc6f09025448f2263a91183)
(br 85
(k 9 16 0x10a0cce0581c0427a0c5d5200859f89e05d3c843513c0e021636058cc0719848ba19d3a0e4f2208584ce271853c35b393c2e5c071840b8d83a783f590fd9c9e01a1c35670fece4f011b0bd5bd01ee233908216719c1866078253c1d99c186a83671720c162113c3a0389e43070e13e3c6a092049f06661986a1d0b1bc842786a1d070b02c9e66218f0846706cebe418462e3b204cc42338ce6f918b858081601602097f8104202338310609334f634701c0f438916f670b2441d8199c1e0c01c183a83672107f670b23cba0d84ace6a6608c47bfb3858fe2333010a68f30804ce0e528c23630a3d9c570d1399c189e0e83d64332945b1b4700c67370620cb20e4199b390af8010703c1b8700f2202161a804cc108cc335d6f0af610c838071b211d06c6621014f02c17bbe4e0e0785818070b011746a4787e738daf99a258501332310a4993c359877cec32061d8083807032103fa50dafa445f018ec04ba2792434ce0c73038e647c485806418380312421acbb1e489a8be8f8333671711e7f4282c8321010d43f84e14042f9f8d64f858333630509c08d75bc1a9e0589c250593c745d6f13c48b7b39086f035fc5706ad81c27409bc2644250493e05071b837120cce0144a4650824a3014f8501cc208584de0384a78490381ab6090f830949e33086259e44047763a0a112ce0a4a4e8340d6f03a330d7527c0a0e9e1bc079d33e053c246c5c2e89c2ea7848070f1024f0f0959856311)
(br 99
(k 7 11 0xd4020a160589c0a064144e20d4a38a9053f284050842c3a7eb20e39816a93f8780be10104c08337740866015082902548cc420a7ec230822051905e3c05308220b045850c3c1042c43c202067028e15336598511094f)
(k 9 16 0x6f0d84ec13381adf233202c22038363c02858782645443b4759c01c0ade4f8f13c254484512cd64132c8e811591384a18a206d441c3fa914448c39021d02a099d4c2c174145d4fbd0d80a6a66359844f2f4fab23a099667d5935152c21e2c89c03a3a784a186705016055127c783c81278490867772380d43811393c6108cc2de0d97a27184ee84378da4d1828ce4f118a2fe2799e4402a4c7858774f30998860d858ce4f7723828bfb08fe274f2c8517f1270d9c1484057c013220f420948cc267970120e4e038581618413420e9e008421e0919d0200564010e9f838a10e8d41c6c2c1b00803908d8481d0b0fc360f7a9faa0cc8cc23086607235f0466133cbb58195f08c33676b8f00d37c85853cc154898971fd491878a1138d847be0df7a0e608999c46162b59c841b13c278266023865c071b35164216101c3f214f0754f21182066080838d842108db38e828c1594098430d0982129e09c0a4fa16701c460e809a107ca786a010480e068253c7566146f09c0a4a3781a1d04baa784e1387414094e9d53c1c0e828751d25671b1103435de8642c4e5e89c320a0c833823600c087d01c4a06de029a876270284e171e02d7d663ed48781e270cc14048c0701c8cd6038fa336b8f07d075f1d1ac23cec2c0a0e6a609f4059c02918ea0d3ec782319e3d7c74270683eefd4918780d811c4b38f0c81b7de507094f4717))))
(br 89
(br 149
(k 9 15 0x86313e8cc271bcdc0ab121031008290ac827b32884b6210cccb10dc4e4bb3211b0086e273b827219e88b1a6842011c4ca51771451c0131138029600484144704f663603d9404470889c96c69a12404ee3100401188de3886a200886fa220d462a49dc2202763b8643d2c3e8893843108d9740208b182ac83866211dd8c28a38c54c510846cfa1341c420488b18fa3b908ee2202b2051b326a9af835a8a3845f41b09422fa861984404431347ea63309a2700b170c8622c606d7c020157cfaa243213d810027631a198e14c8621715131cf86343571742cc8a1843210131084c610808210131004452c091098c0213ede42862188602620f4044605844d3e8c409c3502627e269665f7d028c5446302fa5a49d808514d1346c59a6b198e3f010f47e09c2545f51c5d14d7cc62ed987e020a6283c275110d8aba10f1404c41c1b238c43ea391e0a0d989f886311741544cc63008c6008de38b37d0085db3198071c7e514712e270f1d9740262598ba62248085263409f8bea20a420168c47911d8f4470ecc47b2e61944274ae864a7afa0844f228f053238621a5c27293d631183)
(br 102
(k 9 15 0x339357cb3e30ec89b303d3226a1af8864f01c72cc021d148023309534cebe419341204c48be521de30ccce01f2c14d1999d7c278edbc254db30cc92038e279064f0d51470293333af892250e8086789012259ec4d98250e9e8a466675fe307a675f026046717ccca4fc3d264831720ccee2bea20a1e91c259ea9865011d06791890f4cebe1de302707408dec2e217d2c33af9b9d8614b13a043c24a058471409ea1806a4b0a7e38964f2246e4b49408beca7e03a04c237874144d1ea180522585c489914f517708f676f033678903c7627290914c3b29830764f4d284436f26a988627878cb10c14c2e2309db78813f0989b309e3093d02493f890947404c409e3b1229874f4944f10ece0a61c869ede298a60c5313ccf124b89ca4264432894743d890111)
(k 9 16 0x4fc55309f8a1d93e8c1c0393d5c8119308589e663387d19a799d7c1eaf86a09891371ecc3d0353d451c279992240b883e86b79343a094fc503c9a488493827a69f46167530f4ce51064128e3892c9e0fca2e3161a0793d241c513399afbb9660d6ce8c30d999c2c4f338d4cc14672044a13dc5020753c96fdf43381a9ede339a8294f0991111854230825c40682425614f0243ab2222392222589877c2c3509a164f751640e810b2de9e1a0e93481458a21d316f611849e138a1e87b12288c27abe6686184ec8143122ee314f11265a1097764327e289231076920a4fa30709633a0414627e160f4774fc70774b3d3f331029e0f5941753c26042799eac966c4f3384f090f43bb125a113c253d330f5f62403985946127928e88808be01f2515f470c2095f008288601311f45f17c028e00828c41e8c5f17d4c339f70c02038cea661a8afa3812071847e51530098e2802008a4be514708f291f8ce4914a8af8291e3b31330745210d863b257d16276314d986672884a373153012278f01c6e09199d94c889e12cd837251d011183)))
(k 8 15 0x418278321310a2261d9460ccc0fe0cc4418d99ae881418c46612d021ff4d3f0149aa203f0f3f989360c2c98e3f0f8311c623f28a6908833120c142482a8998d8622106ccd757c3f06ef4399446d1c621bdfc1b230363f31830f05c0f5111dcc7e5d0230487c1a8c7e73288d8288e171d83620c6c5c1417733300a7a08ec71b1b6627e1f06422044e1e55828760f20e451c7a308760f4d134dc3d07c0804d5c082cb888083d15e4dc74707184591eabc03064d211840920c4e1e20c3c040929db8382fac9887a02420ba0b4a660011387838cc8321314d3f067021fb08629a1039a05333d73185062065c6f1b8989dc4af2681c6126a584701134132f02068249c3c3d0f66c6b04c08092707051163)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch323 : ClosedState 0 238 (0x80040004010000000000000000000000000, 0x20124bbb9ac00000000000000000000000000) :=
(br 129
(br 103
(br 137
(br 85
(k 9 14 0x76110a8970987e3fd7959db5822045365d0e39808aecb9315c1a0088c57962a05404cf13358ad1b2b691cc751fc661bb61adcc662e2686c4d110cc267f311cc52c9968aab9a4ed2c2e8687696438cf459d869749d02e698bcb05a73535c87cecd6bc3f2e4463f4ba50340d930e42b3b0ecc43b158b1b3714c3aa9ab81198df8e8477523cfe34c6e63ca3a9d9fd28133f3a87c01231b004ab294a73269bf0477f012d0d37e3f9a44c027e9a160741d1f8085897110a8c4568645e1cad05cfe3ae188854055d3c1572e3f0e35986ae7e186672e221d96942b9004e6ea0052eae121d42c18dfe5d5cfe94932143f721d6e44493026e412efc662601757304cb975027275a1f2d0ea735cdf8b9850e5225a33132945a027e3629841e1cb8882da11fa5d742115cb475118705b0e3f012693fcb888fe851fc39ad2d5d014f05)
(k 9 15 0x1c932c613c343165318084702cc99413518a9060a899987203360a82b7e3f02a26319f82663733104c723f1361b137333530c73265012051db883226651500a26633100a4f7502d4a4f3f14a2a4fad1fc6e4648994c746023a258ee1c989f83b4b1ac9a6a8e27888661702c9b321a80d370fc2dac009f83580b1b982d1cd8460b98c2165a31ac17136648e1098e58231719994ef1c4cbb86627d198899198998c14fc4cc182371046e2d62e650d66e1d9a52c230b0cc144cc6e6a608c5c8518e8c04211c804ea2949e02393f991a476096d6239f388d6d26e1f88c2d9474f40a9d86b2b9dc187a028443b150453e44370153c84278e8082242844160c343700b281114c3a0b864da1402ee478a60e9f8283a227ac63e2146476113f8767f3705e0c17188053c0f8b8c472e2005fc1e8280a2a0282c66143703416b40b0d35a1a6b4cc163c4c7f569820cdf8f8c435099ca158c3a834d618abc9854d21a5acae8f3b04c3f470a8cc8f3a87e020d9a9c858121a92dac1504da434dd95540a9d82e55310562e722a84f913900a38ee2ac54ec7f09a9eee3b01014014f38988b91b15d3c4193c5dc4e43402d680b560dc0b4232c2c0aad5319988e26911c2c00d28ade91b0539132d))
(br 122
(k 9 13 0x710a8e2930344d29155703e988e5c47115948ab58661854c221487e0c308f90b880a47e0c44350a61a2f94c19983165195647307e625f332901b3e328a506ae1ddad847c84ec004447d361991c226a61696f1cc7e18dccd43f0a5cd061695b580eb987d8c35c187c7e15804c2e652220e97c3e1dc04b42f87435af96c1b88561f169321f004b4fc1d80b9948a85f9d9488263076de6b03661313f291f210fce62d09b6b7b07c44830ecacb4340acedac3f489746c2fc8906220447f2ed6c252660a2689a356324c0a4d831941905a7652562e80a3605a567653066601f0d3281f83295f194651f873b0a4664c8f82908ca0763e5dafb28a48465148525a022f872035657c3e2d7103e4d5f2983153703421198aa07e523e42149982ae8590fb1831210fe0c025207e4d3d1063a3e1a0f48506618094b08884c999541508808684b88c1873035344404a4310154c853e94c01291163574f)
(br 102
(k 8 16 0x332b81a0f97c522ad6688eec24d0316129730e683c30bc9ac20cce6521987c9a1a199643e5e0c60cc21cca6fc11c1bbf06615f8b2b8caaf07c345e1785e660bddc7d867dacedbc17318fe3f18c2e8220af97876c34c9481a309485f172f330cc3b175335e61291058c2e99904bc7c143197c5f2f53148cc298bd04770285e2b361d9dd847c298043e552fb28533d6323c660c65e64a534478eca5cc2c0170c2a5201f873b0587e0a521fc2d8c648727c16de058523f158b0f63f2907d8c15ac35c18527f0a60e1cb919817d1418f828524d0530e2999452be3e2a1a6e2087c2919932331f5d0a429330c47c440d0a466068fae9b84c9e97d643e14a68e20fbb9327a22c207c742ab1932522f110b4f)
(br 92
(k 8 14 0x5514c5711199d9a42984466ae19b0b980d534ec4d69110ec1369336b013330ab48666303661851d054a41563a52851519aab98110d118a6189987329334313355113b0138b154521a0a73d8445a41ac1a52023595c14cb804346aaa2a9a960f83487cb2338b3f02a3e3a04ddcd315579b0313f208526716c208cf45e290a50a066c39e7eaae63a88c3f80b58537f398d6d37e2a8fe335f34c78225f04c021aa14e4131c99aaa0a6858d63504ccc1303a459fcdb583101230b0d614918089a8b075160b190411d9b6b551537)
(k 9 14 0x1a4a5645a348f85f14ac8269b2d0f85829590f8827f2d150b452015bcbc6f05cd9985a1f118bf1f1ac465a2a0b4ac358acb44c2b05a563652666e04467169f0a82a33041152d04ccc5c14150cca6356f0660673e26a676154b4d02d17158284d2b0299817c7c1f2d9117153705a0f8ce6c8208854fc9aae9e5293c318582b0d18c2c2a6e4f590441615054dc08948bd3c7c23846a6113d2a8a5cc743312c198b828a85a31cd858b21f1b223132d00b2d13150b41f968985652666e22c2c0b45c54660a26c7d5d3d7464214745ae62ba789a178e65239a59d89a26b58520c346529a96d218614aa29184aa29730503e3f1d2a98c5e28d34e6529e222b44f3f398e8593f5f0dc2092e15544c5e0ecdc3f278dd347f1db99481ac146f0a26359780a45eb4149e098fc466eba1aeb45e09c28d6359b9483f377d0d2d1504c1f6303e825e1acbcb40c969cc1f93554b9055ac4db5ae96898309f8eb1c286b309684d551ac6b5d2d1309e2d412f39294a55d269cc232d290b01)))))
(br 99
(br 128
(k 9 15 0x13a321f849121a1d484756d0b05e6f0910b093a0c9087e121d5b42c3784b0a38093680ff23908161e024c28e7e1080f6d1085812c2e712109b410b084948448fc41732136df84d54c42a9cc0c869799831550c48914809f80d330b27a825e420a404660d6d05490170d490341210ba99812e61565db4211b417211905e42ea24904341bf652f1213a2155b4421b43c423205cd2920785e2e69410dd301307ba88232f21367417ce8c81eb10022f9d8f75210b002a2d651282f23654c1cd121f3e828b1041484891481e47ab33e825e27cbc0f0ba1a983a9043f64020a120f2212243d04925e698086b08888b3f07c7e0084e2c34332080f3ac4d2818c4ba864892a8b253167e16368cc3ca09b4441136884fc333685911009f948660784c44330268222da3684431608a484fd5441224841f03442ea665e0aba01462a62487c9a6641b144ba49049a1e7d11066110d0100587bd81e22822a94d643e058453402eb62dcde40c47d79c5192192ec521a989a53124434be8c480297219488832430a4391f99330908220eba2c44009f85219aa88828f220889164ba2c45244110444143441224522aa27a6f439a48a5d93f313c8587305536d1361d5042c750788c48223e0f9994a413a81475116d5d57)
(br 108
(k 8 13 0x2683bb6827367c0fe6c989a04b0c7d0d5c4d87dc40449a52da2c87c521231564530e8fbca1b580aaeeb21e4210a6842114c90c2424848570f21610f2164e64d19111ccb257210f01f8b790ccb2088f84a1b5b782a8a535b42b835b47936c98731e534442688b687cb8576d134b012124d6126635b6c980d6d710da330943370123e3c8736b07d0c254c7912424794c9045d091f00f557973111324309330dcd608a4822313f2b41e359fcb83d412f2645514cb83d6b2f3311e32209e847ccb58d6121e3e420f54c3a02e0487c2dfaa81cb9aa8881e94a18176b9b336d05)
(br 138
(k 8 13 0x12661dc7c7706879082e19a1c5b58bf008bc84d243492a44d2107e2f269cc3136de4ef8699210f21ab8e6653c8ca32888117909a226799b2b48987326888d26602961883a86a4916e62201a9222c75cc443f1acbc2f0bdac34cc04410456441458447c2cc5b9bc87e411fc751f8821eeeb21f0045e661546f1dd90fc22025b8753d412f49210fc3ab9802433f33041bf21a98b21f1fafc02423b8048666d61e9b243d1092411f8591d75d900bb8884828221fc587e0288a486607a487e00afe7e923a0244874774c83b1e021d46b3f0f4aa9b1626ca2243a3e03d64651f4115c229a2680f892aa0b9bc8897f1dcfe3f9defc899901210b)
(k 9 15 0x2983f2b85e920a42005121094a48584483dac84693301220b58bc8403c4dac73356d1b4420bc843d09b6b58d66a660a105b435829087e732e80ad6353337174426d1e45e3c9ad987177029e4793513e0a5e131e43d60bf8ae32b5898780a771f411745e35330b06e7e029a52444828dc840c9f8820fcc474b303a217f3189490b02c850e40f09c2e0a095a0f02616074fd268d1262db4aaa14c730f65045e425c843c14bca1ab804555a594117915c85ac0365c6aa6369e4a4790d5b554791cc32aaa0826010d111adb6358b85255576d0f0558b35852770d6d01a6b3d01a22aaca36954135379694b00d653c86a12a60043432218499884dc0d70a261adfc8f1e89d186a479ac8226aaca0cc3e0c8f4b20937efe62aa1894cb87a2901210264cabbd966591a5334603f2f325234aa8885223cd426aae6f21e809bb9e55e6c22dae14650f92e358f219ea98d218898f6239fbf9488513124824735556d0b4d))))
(br 101
(br 137
(br 128
(k 8 14 0x29034530e10e1a2e05c34f21913310791375330d2608b95677790d05d56520220a1c551d4ad0d0c81a191713310ea2609aa998ea099a487170d062360b9a694a405741321813010c8241400bc81f93050d0fc4605c642909051c40a1c805a42e1aba6e072aa620108d2675a503300bc8238b17e74ea62260f262264300948d858092a988aa720a85fb7551996e7910414e443adc820a021a1343672330ea4d410da1dc65d31104a60095a62360daebc8663c808666b82f5b423bab45d5fb72998f285286e1c18d6aec98ad930d051321c014e61c5c7915a63ca14a1b398715b0e623305130cc7f31432b45096e0b5a75ab03c028d80593a5ad5d012957)
(k 9 16 0x1545ba48ba4b05919c85705b88960b4912c3f3a858984b05898134b0d04843098596e0aae2a069743b078552c24af93a26164662098410d0a427262a11869131f88d74dc130ecd203d72ee1a2395a4807ae524344994ab8a826292491a58fe014e44749130930ff4d255c54472491858082482aa8f23c82c382624872260a099d2922a2b6ac398b705ab5715290a426f2020e52449152240539130725f137900b22ab0af5a2a52663f8340dc17161fddc17a5241904812e215c04a454491481a6e004a42c8c0d10f267557092cf0cd5cecad154b2ac7679125275a458fc4939918f24caac764cbce7ba83f57931fd858160507671a31f88f3cdc3301637a31902a96498580a0b33ad264e55699bcaf89988d83b31008660087872d21a5e4344c27516022a1c805a524331c804a4351c8720a886fe23310198b2b9d5fc2a23014910c7f0129154a93caf87723d480819ba9ad1c6919bc9c8ea0ecef6eae20a6439330fc8ef2fce8be6b8b7f31130b4d1ac529ac14053712caa2b92e95042912caf4a028dc38294b4d3904c5f171495439148d8be6b12426294b4d3383))
(br 122
(k 8 14 0x179a9520a3714c571b8294305276560a66362c8c4360a694040150c02366e2a1adfc661b8043101406941f9b86ccc3715492946a3b86a8e665eaa1493e6921b58d211ee50d240d02a02520043443296b03fede690c76690117686589dc045400dc8fc3b8ec0486ea66920ac20c46b24aca18f22921c797d59530345214a49cc410bc930eb20a55cd663521043717c38ae358dd25f56417cddc452622a4db5c14c59f85f1506276436f076560ad627c86de2482b08ba1b2483b1b2937338310c0253052022a0b88900e08c477790d004a4cc004542933055d07d5915055063e8c466be1f455070e1985404340a8cd0c150129574f)
(br 147
(k 8 12 0x4da62ea42a0d352262f3315c2c188623cbeac88231a98b21cfa57988a82185415138b9b3383136aa08c1afa3588cc43f11808a8a50d8087c0d988520246161f83b3f831e448a14a4fc6cccdc3104179130112742105e5f56401062013f0aa01219f9b8ea04c066d5e2ea40d03262178a42f1905e82b90d010503e2b44d04c4208144c5202ae2a04c320a570640545898681b1304c641b0db91542e5e837163485c344caeea660b2558b31008f21907975331e45203163607e233a8998839591480d292607a0819a4c4c5262066f693137975570b4f)
(br 97
(k 9 14 0xd7061520c8615a98e50e358adf56433188051c23056d606276669b0613d0623a6d48550c4f23c8c2a02521f46706004660ac2002590ee0ff00ff3b2b33a31b02c8cdc1cc38c2a528c6cc40b06ca40405b08a3771d51c6ccdcc2b47daf9329ab877591ccc4770117c1897e8ddccc6d3c2782c372a5cca4c4693900b47291c808770b1486e579ada54d643492c771bcf0e4be1bc38ea6b3547334d1303114cfab2d706188040b3919a38b7184e42c6e0560b060761e0ac2d60cc05ac8cdd415055f4a60bad054010b0f574f0043b8acc54ca90164f315f330cc059aa39ca6898233520c298cc1585acbd0407814de19b486602c200a82b20eeac82620a99c1804cc4ec5f1533026836b0b2d31604dac6aa641952312f898771369336f0d31603cd2262b530a8561dda44ccd2d3483099641a44d3507520d3464d13052761383330d22634808a9b86618afab226b14c4770c57ccc4c3b8a8cc0420a98cc24cc4937d26c586f4dd196e9a6626134cc4d8b01574f0d)
(k 9 14 0x2784f02ac84f1331530410518aa8269a1883c6b1b82c1883574fa90fb2217c5d062155a8226622a1b8d60a0a8146e360c4ec2a9a5c8a3135704d353ccc7f0a86a4b3493c4d1a80a8b8503c9e23b49cd484fab12edc4f3b89635a5853e8a8c24f269994a4f04fe1ab3b862386ac14751854a0aef0b5e308ea9a028d9056126b5a3858981f3715c1509b585816461dea40a6b9d5544601464ae23151d41511c8d7c54898785d2833050d61d764bdd30f050b61490c230998293c34c15ac460280a934a4f0b2f046378c44cecd21f46c7d574f01e6904c1524158ec02b5b48987f051bd2aa80f0d716d2fe0de2c1e25a2c564769134d13e23b4a584b69358289b16c22ba7d483b005a36b69130d20294898d852692a40dd1ea5a44d340deaa13773b0968ed235e6cea3adc82ed60ac23b829ab135dc6c13269dd5c1d5dc52360a9e66518bc3617f5d720fa517772c204c5cc2d63a436614912429d34d4b0ee1748af836fa6b3715677148d8be0f26c820a7d574f150d01)))))
(br 131
(k 9 14 0x2a02c3c43895539112550561ce5641b4193cc400998c24f1d0868331054e5c51c2adb8161159009da1b4164659553103cb22383c11591d022058550438f3805b43c0dc6a8216b2aa2580f6f03d5c9b0151c2d0427888a530a1a0b8c49c80593ea664b245d1a24cc4c349c8c5479c8ce240982230859b4c6dc110dc690aa58374147858994a36988449a6a72aaca2188436d29c81d7527836721d5840750dd53d64445554812729a6d9a4da3093c84cc1d0482d526d13c8413c44174633066362b46d3db44c115286c21088e8a52adec6c1b4f6d553104c3b02e3c132788c611d87ed8131193eb413309d98952309db4d189e4d28c6ccc4f0c21eaa1511d5809481aa0a1edc52590244f01e0a2a2787505a50b413900a2a2c8b34a4f0b148084f09332f)
(br 95
(k 8 14 0x5687c461a92d35465688c9aa31332835370dc6c3492dad840acec3b1f1ac54342609af8a60c068d89913574fe320c02b093c56358ae2b5307c6b155f830d0154b4d650144d0d859a46906126a5b4826d19d93cc54c1352e8c1b0527afe1952a30364d2798a98360681aae9e278ca169abf32263090603fd726e55816535f6d1b0dc990b0be2a30d9abe77061892c4d34a5ec65098c237c180b616b03441134f1da34a586b0b2a4729e622651b2a6a986f0a815ac55b68d8056b61004b3134f16676212ccd2311309623b4d4830b493f0eac0534a44407c160c69082d2208f82b08243aae8131e80ab26941114f2f)
(br 83
(k 8 14 0x264b1ec5e11050bc2fb10a882434c898598a0f1178a113b2582616461ed0e112922c96053e8de158288dc8aa0297a082f050161c931bc560a83370621c8b112905e0a010a60b0f3604415161dc142c050d0aa16ca0691f53052f416102a14a1b5886831ac8700cd8a655410d0c2d611290506b4a218d842c230dc42f0a45ee28706de12148aa1d02c8c3508c150d15a5dcd2852009f6e46c0f816468220c7c470e1c80cd9b82188948023e9b81a055d0042c5e17846752917e13290511b9011550d2a4a65d15c531d0b07703416e2aa7253111309f750641a613a828882c0b13eea0b110c2220aa65e829e04fb41b2590c4b2b01306351585618d189994454c39551544210c39520b13219660590954693509916094311294d)
(k 9 14 0x38d0e026dea55502c8c6502c222f0f02c8d8402c4eb54a2337022e20555c570b088982a9a44414110b2f4f410aa6561154869e62025849e0d8828708868a60c610a53c410e8222129833106f610e53cbc047c1559454150994cabce098be556514bd826185a5561f650822b65551a4125222025d1b49be01fea11b0618f0f61cba5d5948880842a302c0ba37b0378b1b04d2c086641ae21301626ca22a632884165588aa8264310d4c21a65bc6e4204e642c4b2193c3513c1e0243ab04e64122252629a1494a832783d550e2aaef0f13c0b2791c48980b2591b2a084d9b9186cab0fc1c3855e70ca294b7b4d00a349942696360a52d345515512260260a36529e22329342902d940243ca4cbaeaa1b994051b8eb323605a6898760f0e206e2cacecdc650dc4c2c8c0d14841148797d54861b838869b918ae4d99134f3113c1d0e5544c15118372b558d93cab2e534314f1129016d)))))))
(br 131
(br 101
(br 141
(k 8 13 0x13659339021605c0e0a2b50a2b0226d4a261511846ce168e0a94491590460e098d6b22c91859c84f0b697914c008783828405d41dba904ce239043b75016115079592a8788c7511b381e2301070505469611e40219074f1d0662e6908e2399859244cc02ee0086b135a2a2f0205c36ea3a8384ebb8ee2a0717814f0906c13c751b1702e551b2b3305409720f2740aea0f754390099d1c19ba88c145c1d23867479d026ea208788c14ac1c0ce01751b03a381b03ba91e4608c36ea3a88c1e0e560a01c9eea23790b27)
(br 93
(k 8 13 0x4a0a090256c05004cf26251d00a56988920526d48cc12a62689a24988a8e9e829988ce2a261dc564d310c4196719c045494158e2ce15998283a8adc400d1a4838a629a4858ccc49c270283305750046702123614c531b09c560f072798828cc5123a3d536700402cd243391b06e360b14d5d3c1fc641b29de81d7737a356c99883aa51d46cad1ba9b38589e8d872315486b7b3da533130961d55c2c1c5ed48043ac49567acf5e038410731199561d2acf59d4c670ea8be931294a6330a35a75673d1b496d)
(br 87
(k 9 13 0x28cc26a39e41c0713d022a1203e4c672500ece8e1a44c52f22386913094e4611194bc8261351ca41b8b92c05612515871d20cce3388c837719c542341c3a480b7712c54f2348cc279c989e5ec248650696248580b2b0e4c4f2f60580b0615c14174a2ba7c3de86a0161502a48393e8c0b278f60a466e26438171505c8ebc874f1ca3b0b0540b237b05457859193c870f4a0aa948ece52da1c8157702ce604520a21626626904361470722600ff0526d1948390a1b91c4c4b08c5cc2521d5846e02a7475574b25151d1e4ce1d52d1ca3118526209946522e078ec14abe8d060a560e0c99c3923132ce1589852460a0a4262e0a48ce4c423790b0560a7933271d433051d52433124621715810054fa313ccc690b8a9484816310a823499d7a414491259c69279246e62791319c0b230e51e9e559a42e50ae55c390ba788ca5670500533aba5813571d8b8a862ab79296d1b)
(k 9 15 0x142a0928815859382443048a9e41b5245226368ba8c3829a3e286a8304b12262a1325147c50142c9c120b849178904d442b8a80a2e2b296d671a45694829052711c152909170f45221c149c2c8a41424accc810cc47408393834bc8989ea50f2262907311d0146202ba80a1e03817053c8c44c52989491817710820a33138327b681314894f48e098c24d14d4bc875078586e02898a48c0f06ba505138304c052908e26290b4f6d870f50e3111d3441856311385016292b04f17191582e2b148948c140741d24330e89894c4f4832780e03d4875351c9c0ccf52452120168c050f0820a0260a0ba53123005133d00a7a8214443294144cf61c2b33831c4a9294c401c2cae624715c14f44c050874a62529edaa63144a6201c170e0ea691287064cc148f0c8164611d4c19071d31270141d310904c49098a4660a10c469204ab446521446629ad13c644cc5b41183c1c3a8988c3144dd4464e166d01c2c9a44e26169a0a41c130b36988691333791b39))))
(br 103
(br 93
(k 9 16 0x9e9b1120a22921dc0a0e098640527cb8c2138c20b2e4a2215a5c25808614b064c20b2e4a2b0a2980289513d146620a818f411106159a4049456142781584214b3d9481161493f04e014914c93121a84f891d0843500858540b054919c88667a0144f210910101948a8e9f9783257308293284b690641494442902601750c8acaf26004320a4a2f151d06e07128d4190d33a569a0c8ae0c443a9a8ca9a1652806314d41999382b0148f691d9899844a0c0c520a5c8fe2ba0eb4c6045424018eca413b8c481602026245e3ba240454810a8490b011398908d815853295618d194a7a920ec54221b8154a36520292c372e52c159b89c1c3a93a7a983aa59166e3882948694b1b826033a82e7875011583175271b9b27505931b1d0ae630502c2a3b0ec2b150305606750707e8170ad78760eebd4ca4311491e2e196300c3b2903a4d18a612625d43b0a818536b159b831752718c15c4d4571a85734948d8ae9e0286c3b349a938480b9ea4832c61acad2b1703836d)
(k 9 13 0x5305b180b49010476f63009082e630a6c207470c61705d1c7e0e1585c022a0a0320e08587045d3c74054081621198d80582a480824dd51c0a0e3a4e27814224322e9e05c04173b0c828389e0b808a801b0a3854614f2100e8e198846c0b0acccf4238634705071d0461647908093948b128a98ca3a2885c170a958051315a4c741312139122bd69a866350142a3a262105d1e225c4ecaca4494d8740b2b4561713328571702cac75118385608e946c9d2624528a91c349a82a691da5888893b0294a7e1b822154b0ae69910b87549aba582d682e31016248c6ca4041712544af4bcd8963a1ac32066511c13055153092054b01405491f8587401d24992880d4c2c53053506a4e4f098909b05350fc2c3f4b274ea470d446bc090240b35cb0741235055329636d))
(br 97
(k 9 16 0x21e6e0409268290120424554db10324e09e8d0e121e0e0c2131213cc33659269492e03e0d8419275511044020e4b3be9a164c30e11268068c3d3784e970f8926cb24d2912e2627550b16e395916624138049a9e5929012f03e61e620781df8ee0f27552100c2208c192e4b09c974b1102725c18790a6843995a52c8b048a1754dc3828de1dd2c3c85844189c0b762ec158441872b3d6029c4050f553509cbb051bbd838e8a362a44aaeb3d988049a01e6a0a07a7848ea190320a4f21839715d8784938960298424811352e5c830389605191760a124e222044ee23092c018113878628909ce53c856c4093c2401439384f02c286a81278b207aa829ca09024f006870f0093805351640f1ac0d541c5b8d46604074f410b04e8105ac8720781aa8070637a040e9e425e1ec14891485816960581e6a058411335030d4440b02c4c09271d40602dac3cd41d54053580f39351360603878e802b612c4e0880cd43d560c113d832570b4f6d)
(k 9 14 0x1840507177020880475064561e4d47146027b0e934fc1c3d332713c0f268fc1589d1c052789cfe8c1c53205844424012049c0393a79080a1d0149c02ba8f41d3f590fc4e09058cc3f21811dc1d47408238fc7a0e3a0ac211c843da38149c072384a780110b081f85a788700a38027e0e4e2781c00a79088e6612525e0ee31974d0388428c290a4bc49e88912090e8421108466632e3d5b0270bb31944e038cc261427199e9780cc1856408882c3c9c4d00b62138bc3c1c661228cc4612740e0527111d022524b92e1e4f138270f1d31213f55083361392d6c3a02d954c138790c0f2b8589b209a87af620a982c48660e9f8e20c5ec2c310082d183ca41a858523904dc43d89050743fb89e8180a09014d4cc13814d44403088166202c0af61d1301e963d859582b4f878e26e07a7c2c6b0c81e120a6a0e8326a1a849383aa829a883c1c0714e2dac436a9368b11350ac320f4b024d60b8e96c8719a9828031e8b864138d41404828181905110f55830443d95d0e1605e1c466c7b5b024ae17064cd4c5710e0b070102dec5303ce21896c222e0e0161d5c26248719887052b878261f8585769d0c3808a612522b8625b7b418b65709554f6d))))
(br 101
(k 8 12 0x251e87c138121893b4a48d8d24f0024a0d313f354491d1aa1d49270340d6b248480d3493824138ba7e2a984e178747b460e89c01188d9184f0bd546412124745e022a83a02623e068ba0906989f8387e0946f546224cd2313f094499a645dc25311b5d0f45e0b8e432129e8894912988d938363f06c313f4909330bc4f3f09502371b00e69e122d8e6e4f0590cafd1c88314912a046e3602278dd5a309281bc8af92312184945991013f00237251b0bc55251f1d074128e8f86e361b8010cc58684f30c5929fae89222d2436021f8763e0fd7c9d3749830915)
(k 9 14 0x35894070d84b36491f86846251f8e81506b5c086f3187e1f9bcf4843f010d015073f1d4f26c9208834941b2388c1c9c0ebb8c40e825dc638a378d412128e888be893306e3a2a1f87e1fe2838252c8e8ca7632895a4440431064125309474445d0dc24560c77094442a37a0c12275303b6f138384888cd9b89474310881d37824472cc230a040927710fc227615892101c078127822c623844042c9a447089d8380e9e3a01ddc6b0741cec0ab5c080e20432253d01e3c353c844dc0924278883494c510803360740322ee588b27b4f34888393978f8227382a21511a4451c010a8846c5689444039844aa2279846125114913c4a5e144dc12108de224a0aa48d8a3070023a2213cbc02420ec1293e2d8404122a7f12025dc621a88802418249c8409150f6ee211ec5435138ab2501111dc621393c842509f566222922f84f2108809f8e83227c48f447108440407278e84a06a481c9cbc7c65109744e224341a5263c9cd427830d4de371a49c241ea783b1a43f131ede272f3355))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x80040004010000000000000000000000000, 0x20124b3198400000000000000000000000000) :=
(br 119
(br 117
branch62
(br 109
branch78
(br 97
branch85
branch92)))
(br 117
(br 132
branch119
(br 148
branch130
(br 140
branch146
(br 144
branch154
branch170))))
(br 123
(br 109
branch192
branch198)
(br 109
(br 97
branch229
(br 88
branch240
(br 151
branch249
(br 160
branch258
branch273))))
(br 107
branch292
branch323)))))

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, true), (148, false), (139, false), (157, true), (129, false), (117, false), (109, false), (97, false)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false), (145, false), (121, false), (115, false), (139, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := OMA.Board238.result

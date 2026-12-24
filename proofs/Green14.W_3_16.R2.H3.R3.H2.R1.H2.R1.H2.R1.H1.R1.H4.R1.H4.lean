import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d2d1d0cfcecdcccbcac97f7e7d7a78706f6e2522211f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030201002024d32675272823c6c4c52cc2c7c8bf29c1bdc32dbe2f2a32bcbb2bc0b6b433302e3676b731b5387b37357934ad3dba46b83fb980693cb2af3eae7c6839a667733a746ab0aab14286ac6d3b727766ab9cb3655a4b82858444a86b439b884159a55762834d4a4c47a971895e8c548ea445815161a78b9f958a63a15b966c9799914087934864585fa29d4fa049a39a905356508f4e528d9e5d986094925c55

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
private theorem branch0 : ClosedState 0 238 (0x300060c000000000000000000000000000, 0xe1010000000000000000000000000000) :=
(br 144
(br 128
(k 9 14 0xcc2f43c740203d6c6c24470026b632f08e2223b582223b58783a0da3a8ade1243c045b22b5ef848611ad1544612b0443c0a5146fbd0fdf33af034538b9ad5c010d55c963615ebd2d80856d65e2361c0296c606cac2b15f6b7a1e2f43d840b9af240fb1ac4901af0aed5140c6de4bbd0f00214b591852928bbe66e637835c11715c5e95cb656de1d82ec6025e16c745e66af4455eba88a5b1d493045d2c4c4b02eae6096bba0adbc2eb25e763585c012d9782620ad85d2c0ead964ae4b3b1b12a0d09ab8c8359586b2be11ac74bc8d16d7a52134b630c76a0a47517de8691c027985e6b2b00b1d7802172d82f2c8bf4ac6ccc1b2f4048e0928aa257de8e83a0c8475e8a1b5541d6e86524d37a520a61c6b47006f415b58eb181e2f85d7ac60b8da5849683a8908a9207515442c98c631db52b6f02dacd7864cc1d0931968320e8b8251d2b1118c8e134b79)
(br 137
(k 8 12 0x3cb390616de85ace5210e2e5e37db449058642e5ace3619d6e5bc3a888621cb4ec2514a1dbd6f3647114457d05ace0ca285a86a2a61a05944514514536318bef451536f03c0f4509c8a2f5bc3f7c5323bcb68175114c3c23a9a2b5823b9acdb8452185c63bddb25463bdcd0fab2294a91c2916a2f3b57ac866f59c191151c675e94a9969985e3186861ca8a5b4630c88a525ace07914faa61789)
(br 143
(k 8 15 0x17a02ce2b84b1d09b7075e42496c0410226b602ce5b965e43243c04708e8056d2c248092cbc0c804961e04c44964080c68bd5c17b196409016b23004df076b25a119440f0e8980b382c9584cce5a2496c04016b2f16e6adb0b56e26c4fbe81db870022d27044194696b391ab8df5b8125a0fb04cc1b704e18092703d92e607898b6352c6c2d5b808adcac75e403ef424e48c92b1187888eb385924969acbc1b2ea6d2a0c86c6b353391ab9c8c679001491b31a58020e8e6962480ef896f20ca544125004c7e65acf120d8560f63008020083c014507d8636b00d7815e4878db98b263004ce320098c0119af0bc32010904482365a0d65ec6579762b6b59790041b008561585ace4802592db733)
(br 140
(k 7 10 0x2f2584b2b350565e35935b8730d17a18d80135978d606a5b986b4b9312c5ea243aaa3d0db76311c6a13ad42244a59ad6ec6f20e43c113585e29b5c9958c9af02c49c9730776b26861d48e5bb1a48de3792dccbef41796eb549156b5516b734533)
(br 152
(k 8 14 0x2890045e894301a9206c48c8c9b52f4461e7501e0207b3c4896012f331135e068bcdb72b38d817ac9d9120ed64bebc29ad90c3b671b3303a19835d4ec0108c746f0e8456d7529af19c865f078d848122999912ce44889012999d78c9683a672d4113599cdf6320691c243999d1cb519cb4d6b2089bcd63266f2034ac2a92436f42b0aa1b7b82008455e8682b5ee086b3b45231d0904755bd0ac3a86de9a8b4af39a299db8ae7900fd8dc4b38ae0e86d9c490d0e63b0d0b59e24640117a02296f182460a41b9a513943d3b23b52a8e81a5b750ecbc2f0e92c00ad99c9fe3a875b46c24192d859672f0dacf120d6d5ac336bc642f126259cb61fb0592f44b38321b5b2d3393)
(k 9 16 0x178b666048e8568e06cc2be308cd15441d138644b2b02733015b09c091d4523074290247514e409d2cac4b5b07441e8c48d59c350d9981596c6c02de37804234b1d0015b1b6b0918c3209448cc570e4246333110c239090ac3266d6075246706cce2435318c239090aca629da99b782a88c6636922359c676306cce24042258ccc118e4741d00c4b388800bc48c72121599b5efd786a0e524231cc19e6d141c48838935670021cb59797a96c60059c6b57190d189671ad6a32248bc6f6b2b0d6320092cd7beb545022b512ccfbe922fbd33730440dabd24323a37ab829308b646351d1d42906c045b351d494b0466101258230125b1978984b2f16dca361782b493944b381a35ab8891b671915e1a5e8725615f0874bc24b0a252c5b0c8e45f89676315c2b6b0ce29492f444cd1594dbcd6722d57c9b249585e49bd610918c3795af77466a299d6a158d8c97a8909256450bef4bfe5e914565eb0da837da28ad7a335e665a258671119c1d5b4b11dac8c47064c6cf1218c12be04ad4ac359194d6d84095bdb4df308536f190498cb4192243ace1244a3a562231b59c88e630d6a629ad75c6459399866b19451645e2398dacac116733790f))))))
(br 129
(k 9 14 0x1d00964010e964bc2f3c8cc128ac2118096b03a6bb112c322881d98338192c74d647068a073351b06a2749634b04b83130012593e69458cbc3579074d60bdbc0200b5d79e425843c792583a011983af20eb9a010f4b49011b980998870103ca23a12d64d9ac1e3585e9d97ade6bb59b2b0049b0eb5a897ea8791e413263a066b37a412f08c57018af0f20848bf3c012595c033897d9c185e198665eaa198031d67258711d1983acf264600cce4b490e2361c66c96665e829a00c3c099303c1b5c52e4dad4c2c1a8b48b6e5b9ac2d1b16616451681998711981adc05dd9c5ade44a99876360360ffc0918160f0dca81b3871793381338bc9021b67031d05bc09ac8d2ab2398811b592c4306042c4e461ece288a30e122282c234092ad6b266022883c3e81be93d5935c048c37808641689f74b20f1b8705fa11906341e6f950261b2d04c376e1a82d59330d81d3ab90e074028a0d85b98c2139a8c21243805246b8d874609aca8921d01230f0947a19b54271b95414b00b7100d9e542d35c3809011d02c010993d981259871412d0b0519b2d1df0f664e360b4ec2d218d626258058c9c0109610540b139069c0b1390654014b331367dc11825a4b450879bc1510761dac98c874a84f36265a4b41d52f17)
(br 139
(k 9 15 0xf2148ca2848785e8da581e4149848820616304be820d99c063319d8c6a01844d711c02239e784b5676d45190f00d812336823d7005922d00c0d239e4ce328ada1e03f3620cc04010d0a402cedb2606f356282171211c068a04a6a96308e68a350f27357ad51464cc3ca584878004248cc9330f056367906456672616d602c56198c2121e4099c3373b10611187848731ce7c3ccdac040f0d4836237a24941a826ac118cd8c361ed6962e3041e338668e0d19c87120c667473319c861a19c3624640d092d4116a0cc4806ce578765a12524da7cfa5105200c1f267c33302afb136a339662d331b4037d8900dc4f23209472d41dcd9683cc10643db4092381eb519512dc09c10cf364719c66d5f435140680c2e6707886068a59cb5042f40c49de8485d61c4b39481cfae273c06627275c33448a489e112a06ce8a8e5a84a2933e086b681200f359c148cfad1c293c83287812047333e6da902a7410d510b69)
(br 99
(k 9 16 0x264a826181a9866caca24a3d1d01130e6958292bcd83d149b1b5361f7a00b4711c1a09879b07936828a1381e1645bd7507a2b35514cee633878ea484651147544165036ce19b281ec2920688c2eb3af524f4bc41b692433b6b5400eaa4a282f6719cbe83230b1264991859e892418bc9209d3ec63a8692cd8b7491eafa0c482d9b3283c04c18cd17a48261b198243cad84418789a832f1364c2c098a73461054ccac04ea81706463983c5ea28a2490630af88ca25e1982e4cf5ac0cf1bd32a37de9826aa09782629e558c2b1843c74940ffc0f46eb8dab8870f2545e3098c271b872b1af0e388370e5e79807c20df484513f9b84be548dac632ec332b338d82b8d03657560998c35048d87c388a0b02c2cc4cd60c3dcc0986e5412c49ea08760b6a8565d4908c830108d74f40589c6dacbf24179e9ac3193a0c01078f25e12c2328f44e20858246c252482541179ec487317a285e83aabe43af42b9ac7fa46906e60232892377b561287441c69cc091d010044b7a1e248495d3d036715d6b2f5117)
(br 94
(k 9 15 0xc2d018240104c0c5e36c4c1a282305d6d49391d44888a208cd88d7a134ec1b03088f22d7d0443c232a9364c74332f4bee20d85e96ac999d90211b989a3633010b41d8da6819787a088bd541e9684504410af2f43011340d7c7d08e221e1481a01232ac9b6c48581b17a8949cd2d0cf3b01ac81bbd0372a0186ca62735b40364ccf2d8723a880ccaa9d7a00e7d1c9f2906819950a73625b42c998340d1491db42911ccc53cd8648e1a5a2393e472903514517a4fc496830e7ca625b41b198bc1a2906c5e0d034299f2d87513d06ca70d20e241b29c343b0c83e24b40d8cd643d2061c3429204365399ac881870d23968b24f9491c0d4505a41986c41710b0c83a120165e690cc958941a708c72330dac9d873179185f1208c9c2383131cc1e0d9785eb37a0202dcc574101904de8e8831389af40439570f1105e4639c48e77a20c8c362605906390d8981e1d2b872b2f2061f4413d1b0645709390f483125abe03c740c8d8cd64af1382cbc8101e460b4ce9d645d17b02b25e20436b23a0603d5c441b5e81d11c0be816830f09c16832f015117)
(k 8 12 0x2d03c0ccc137a6685ac2308f67dbd2407a4c2c2f5243d847a3a309267a308f40145336b19e164505a7a3881cf9268e1bc7a66a1c069f23a29683d9f9309690bd12492dc5e3c9176f12ca5b83a922c924bc2f04912021ec216e3a408e5aab2f22f4042420c0802b21583aba926b2f170745e3ea7c4e2de25059413bc8240913978b9e82f24c9b27066b2479f69410456e0797811bd496102f3c8e8f33ebd6521c329989333299f693d0d4872dcd5aaf2358816b5bd396f7a660c281870903ccc048101e5ab70916f0e25791d26cb25d2f45d3d1c46c0116eae0924236b2f175163))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch11 : ClosedState 0 238 (0x300028c000000000000000000000000000, 0xe1410000000000000000000000000000) :=
(br 137
(k 9 15 0x86761edb80e3b2f2dcd43d02c433d2d5b8d82a9e839492a1906d74522a87a1d8f42c6c190590d2a660a436330b06c668a55a7596d00c13a0c270b41d079a4181cbb12b7aa94848032488a0b6d66954a59c31ee8c626019a80e13d52f0865a02be8c33aa38a52437948de2f0161e52fa33806092949cd0de33d3be88302ac924bc5c03938143191d9a072501c5967432d19a676d20c1c3d54cc7c0711417e2228988a0f05803a4c56ac764992b78488a0f00f3e5a0781c9404a28a99a98350ddb86a1b20a060f514176e36ce1245c1f45c2c1f4e6608a2a3603848409e8cc1d9c41a28df0b19c0e830fbb1144c9b0cc0e19cd9d43d4fc0a49b241dd8582819486ad5054ccbf14b306c660a04b15aa6ab882a0dea9681b4d6a93a297611e9d6ac50dec8ce471c45236ba20c1f20d88f76e2ea1aa33cf14b197633389d51c942c5b99c0df49d51c661614982671b06bb667330511cce13588bb0aba8db5438ba99a2a4866198796e330521b2edd4cf6cce921d42d079985baada0e6a8a40399ca42933354670394a3f4813314cc0c336a9764e0747750330dbacd8063a8db79aa2384c3623ea82a66ea92da8a598cc521689d743337929ecf8b303cb4a42d3300652138121e66599bc6d14b30cc3c169485a660e01236deb3450a5763318c942db54c60858b460859823330754b41b06c26ba2527e30453b098f724331f49174b)
(br 143
(br 99
(k 7 13 0x213350054e1a156c61b8731466830f304bec460918a20da718dbc941e71a6f74c382a730987e402e4802a3bb560992a6f330c30ea21e3a654de0c8695607a348c047c016346c79c38682604c468ffc8c176404bd245f119245ba880d0b46c26a30e1469d06e75602d8c2623046511b5d18c2609f089251870d2f3d)
(br 95
(k 8 13 0xb083da72cb89823d1822d592b131829b0cd740f01b06c6040380c0382b217517827a186046a1d49510ec3d0b0224e13814ec8c0b234ec6c0520444d4017b3022266155630279a48613b10c041b1a81ac81b12584ec13028365a067abe076131993ac6043330a480e40819e87603184660e13902925ab2a2ce0180409e08050367014ba02aa0340a0231f9966a29241b7403158a202260d48d9c28a48ce060733591f1840e330a982020e8c202920181cf4131985d3504f540453829662bc2bb60a66066a81505330759c5)
(k 9 14 0x1663f6e131ee285ab7095448301c94408948c11956044a736e3e1e8942ad870c70be9e86a6125b7c5090920783e564939c30018c8982203230f1243040b3606b724918fc0831d3ba5f4f59c158742349408f883c514430838a36f8a12a9c381d176049246d51f0903e76399248c491d026230f0ba49231f8167010aca203aaa65b71f04ce300876362282766736f8a01d6f4e03adc05031f2dcb71b145b257b640f028ad386ade078a6600cccb7018d8372a078460a5880d6f3603805745b8da8c083d1db086c3d39198053b1e8cc1c2298a0bc60d8e4665a0601b14029a86c2b39309d8165f289edbd387a1c86d8c323089b39550d9d8766100b8a1f390703c2887b148c1d8f69ce43b288d8181cc59d8763d1193672aa018ec6c53a6ce4378b6e3aceb20a773305642c53ac924aedc25439026606cca3d22d26aca730be94e1d59b751056b70ac14130ac14b75c335b8740728c0ac9021d28a48263320c040112474a719acdbb980e039982d07d84a1581daf4e01e04b23aab6ec63e16ee62540d8a98815904cb2863318c3d1d0910c0f19c30e6599b0f4b2fa29f5caa3e764081e1f1903c3e3a2887d641c15847023e08c261f620797c231f03e26a29228ac8081d7d03a7640874f5cc1d1f07b02288774e3a0ac163da73559b7670d)))
(br 95
(k 9 14 0xa20e4db098a4b288a20faa4d896a2ca035540d750b00a4d85b3b144d8580bc50503c1300828760159c0e6c3b00ae8f88a6285d8918330703a0208cdb0b54ca03926498385d8a8c084d95b08e32a85a039b05046be9b0b671aa8a0b0ce660a0738cd519aa83305308c36b365622866830b02d360a478a1bc5a0141e660736058761981cd9580a00ea918d51981cad547c0731584011f07caf07d51c4667316a4d94498385a8ac8ce2c80714232a8f85f6701cc202b24cf141ba761aaa231ba73593183b5955331ff3003050470222ce16a66de19cccb467030461381111f04cce33186d4054cc14c3ea04e0447166c1f30844070d4130d204cc7c168443d862c750ce66b28ea21bd0e1990ece0a363184c31f9c3868136118cf3dd09868c2668f81c0a3081c0b9e66ea159446e9d46a30c6829180a5a48496700cbe0b59c7c0d4b0b09221858030b5f67014670b03e28163eaa304c2e60ccc2925aa27a378610f1f3551416308283b930edc48a330cc7c33050dd388eed5bc3b2d1d52d8524438de76331b0e9560146cc2d53b1aa052d0a99ae8ce6a984ecd530a9c4ce93a4b406028a99ac958610f03365450c31a3e9235492c21daac5933652bcd077263326a0cb319b547c248acd405b384c6c67124562a660a0cc144090dc400e04759c2cf5542cc042c73016665a00c9b285a7a2490643204ba3a490161515b)
(br 83
(br 94
(k 9 13 0xc5a3f36088c86d26d6c03491f30881491123011c56100702008456a034738668c096f0464066048c03390698ac2923e261b70c03590440e30c34723e2347d85251c5b204b27224e040cb6ac918b2930f81a2c9185a073919550c2560261e72da1684447020ec3bb7c508c0d643b0b5856e6c61164e40fc0964612d08c6123e198ab36e1c8263251726470223360d8b25511868139312626471f03e19c30d25432c559396d0020f81c0812c5c32905ac2b6920a16e1a4d028b181119b1340aaa0457c3e724d8a22ea044d599b135546c5119eb2c39b0c6b2aa1a2aa042b015556467cda49c9d81a5903692a22e8920dc306565542eac85292728e03ebada05a76168140d6e5d00652923f0233c2eb6aa9d8c65780a4d3bc5b70b7492a8f8da0a06b224c5a498114926014d5b2305272102b6b22cbe8032d1ae5ab7c11f553d0b)
(k 8 13 0x494714434470685849390bb00aa89b369470cea92e6249161d91d547a16c61a125142315828561ee081d8c0c7c5b16c143281b2b053b5904c02918e6dc0e831f08c0e14604b60114c184905045075e2be0c7c4c3f142066c930e1241cc21e20f0dcc4930892cb261cd856e26cb56e30b98c21e24c9a8b181a616a9b4b711c08de329d8cb26b7251aa0e149cc0b06058760b6e08e044a6d93552dcc6102ab26016aa36c6c98296e931cb29d82d0703d841d91d54ca0e4ee064ca5247c1284b761e1c82801496108c52409c9842eebc3cbb730b21c231f05831849b1261c3e0a1070f361cbe976391f0bb7c5073657107c730a4461e16058304b36029d80584550048cc20d98594250c256493b05935b09))
(br 161
(k 9 14 0xb631544b719ad819b2510cc035b91984131982adb395609a881e1f24c05ab1184805131260f1f23675b010ca3e0f9822607c501c2a0f40a2a36038540281d6714055b01c0503ec8f819987602d59bae60cd44b61e1ea0ab7261689319072ac930291808862703818f8481226ccc13b21981fb202a1e183e0f998380a026f8b4c5050143cc1098b40a3e06ce521e87a02cdb383d1cb19e609c3cd8f832130265ab704c05cc61038aa3e3d630cc0f8987b3a8868295b8f826d64143f6eb60981c1f0104c1b1cdbace283563056076d06c3503f3c500c3a4140c362a1f2933054861e9262a0fa1c0866cd1c80e61c527d6fa46a8f840948c2b70e0aa0ab7267602120cc0c9b13e0b56331b0cc3304ccd331f03c34b6f00384ca47c5b00a6a3f6e0b20a1f130381b59b7c50301cc6099cc1301948bb7331db8f8680e2cf58c207839488a610f3db36818281c028181ca7144500c156c3b6298c8e239e647551e7865ddbb983b03add558c34308680db63cc57b681e432dc30d01e695e0e523e660353e0a1d84c4f82d5c389b457304ccd330673e51071cc6609e6d8c39b189b23198d8028713c5610f17602ed81ccc009a8ccdb0386db8d5135baf9aa118340613bb026523316fe6098cf0c366c199684c673462898e6133300fb6301fa0f13d5611f4b75)
(k 8 12 0x87886011f00ab62ddb829835b84f15640382a560b590f4099280d647ccc3d2d83e3d7316e4c6d2db545b93010903c5bad8278ab214c943e98cec05035b00a0b03e283b01858156d64cc9306dab0e49a1c293541d8c9405a9ada59aa00c3f1403c1ccc03c1ccd8c10d64cd6c346ee0d6e33c50b01e59032d8282d8160c0bb70150c0c0301d1ccc19398a4510167603db0a7345aea839981b54e6ae6630bb70d1f5575))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch20 : ClosedState 0 238 (0x300020c400000000000000000000000000, 0xe1490000000000000000000000000000) :=
(br 137
(k 8 15 0x1e405d39980dacc5c0cbb03998f8609a982374e2880f4e678a21c4105d39a83da72061c6d9d64731042551c518a820fa881633a2902a233a0cdd383e8b94e82768336906450b8f88222be936938a05d8c45c509506cea30e0fa6d251eb1817631f8901c630b02cc6ce16966c1513e8b8408a9d4ec661345530d02c0e6f28aa23e01c7a418902c1f05be8449dda82c3e7a36ce0382c199681e7c3ec481636ce048da9f1b53fd65a03e475795105479757d45534702e9f452080d44a09e88a051e81ffa7d154c7526c340b1b096250431c4834410f82c7a362e5a0d81a471b736ea821eb390e3d17490341e51d15d43aa346c790d1fe88e0deb06c8e198b3711b5d2cc664a0d3d514b)
(br 143
(br 144
(k 9 13 0x5b004333381a6a36ae034f2399b1447446b21a8c5230108d65ac57068c504928e883bb2cc1cc5018e66716023580c648b69ccc1c834671607c55918a08f15ac040319c230dc52544666b215e9c59c51337f97e411209e42b3c81f8c630c6f2cb56093ae1a6d81c0c67162faac0e8a06cb4be16f1835b1bcd588206d8b364b238b050ab45232498a6b5136e2c28d38b2d6f23e9241ecc1f619c124a338464a5b0b335018248dac0402918897d08ce4204148c57ae4a1a0684666629e4230d19be81a0d8d64606332d0b456230cc46fa0a05816077d2898a438b633016b23b35927c8b3511243c8695eb9ac1bf704570052ccf16366b99402122fa2c5f450cf1603f1968952c936511d3bc1092b766061a8041d030741d0106b0e1d00a58d83a7235cac921b8b863180c05f24b4e89248685b031983382c09241a89715acb6464180e2404419580e5104617af023392924740396b242ddb01b82ca20c0e0612517b683039980ef3660be536182562f9a7395955)
(br 151
(k 8 13 0xd88c35795902407122c9247a1a3186aae204d43d630d0947a049131b06020763d810db18362a9f47a0da7355908c3e8f62c16360f69c344907d63a7250691a0d01895f6719c0f59e9c6c15d399846021e87b4e1b8a0085a7d3048d0d96c08680682c6cec2601a0ba72d33575300cfa6d812caedb38d8450322d9c67c52304cdb0531514cc5306c6623c540808053529ccc7d21c3da78b1b575b12ac6116b72a36128342d8dca81a7b4e04a65630dca8ce7a0387a490d01894b)
(k 9 14 0x1a5b0574f8a1e84c158f7158c951b4b1e58a2884b8ace3175c67810d076361aad86aceae0d88a2315caf5c0df4caa581a09024490d5115d6c512d986251d35c921b8a012c5633146c7fa0dca8838d4480a5d5c38120d01840c386875441d06c098d41c383601068c20d1d0947b12be0d8871b0d20c043aa2ce3583392d3a1c34119e88309251dc503467a34360413338c12b229daba988a08c240437a88760945575b7d18abe4b0341217c359c0969c3441e189477140cf6c12aea64186c1280e285bae0698466ca965616cae3ff15e04309a81a3580e2a0c30e2a0c618b359e85a01b8b4ec2cb5620ccc531261c340dc394d5c41928ebea898a628e916c60492d8b061078a3a61a04348753812391d047ae964a12c33531b579b1441b67034649e8ee2be8581a4b03496673b12c53330b0742412c12c2390d8e804118fe4259b1c86e2a2b98761d8586c01350574e3e8f474342b05bc8d61d0d5e4870e868d6409f47a40b5d399a8853859c9160694e721d8d85b18538682836155f69c2cd40d0d8012b3522936fa539eaf8023076d069b81228f44dd38aa22cec6c75f5459c2bf04ec021b29d367243a9c45008231d7d1e8d81d7d17cf58421e9d363a72ce2880246059440e2ba73321c1e8be4399ba73850e3a1b8a0b4142bb086165185f76c6dbc984d45720461a73333c58c38aa20cc36ae1181895118199f6c33c5455b59)))
(br 140
(k 8 13 0x224340e8da241b106251c491062434ec2086984418909024360d13eb20b15968360d19c9892c2a2199263a074ac0d1cccd1524491e80d2501a76095f41894b1146097d0624450ccadad4c5921c876f01ac61b4b4906c513302c12cda0aa819a2a5a4ba8252c958a29b451f41dac8966c2c451e84524741cd84723a031445601336bc505ac10b074499dc58126345926f21a18d167941895f12403164921a238b4e474536b2b156360b2f2e61b33034021c8e8483630f04ec074ef06ecaf7903451f06c4528ba80f9d654cc4a99808661b4b491844aa48aca24f85aa60266d600d240345895b)
(br 146
(k 9 14 0x1041eac912834e0d9ac491e896251c11a4816aa0f5062434118e83512209650e0681f3266af22361c8941090f49b2311a120966c36b18da130efa22c162482ced8d6407c8498b05b18c96312634264c74630d90e5f0041a256d7d00412036043da7632541b1e92afa081a17e2c6c132712ce125d423890921d1d4371247560d7251e8ea248e4c18ccf2a0118c750125248f625052c490ac13491d0d62b0ad261eac0d04b363684b370e3afa4d8e42301ce60c230ae9ccc4907446aa1a0369c9f52407e902679c83e66cec07cee8eb3ac80b4d925d507143c804ac09c38035600be8122c8d6026726920493301930ac41ca835959abcd986c2b0c60395493359551e43300833952540296ea9282b6175145d6708a92ea258097d9b2c8fa2fa0c8bc6da314cf020498a0fb25d7036c52b06d8ace62a2a48e89622a0c1b6706c95b44533a4c48830304856c60e86a030480e28f23cafa0c1b455d6b112da05be833c08c60925d70741d4541b5918363b6280dcd91a24470db14759d24e44b18a8a672d81a25a2836335b754920c6333928ce93128218c3a12930cf822d00456224cd6cdfa0fd20c0901ad80b1d326259c5b37edd8be8308266b6118463a2dc4b3c58560e8560ec9b192895350c72a66895b224631d6779551f)
(k 9 16 0x17cf40e046068a038f48a022284587091dc505d233d11c9b232b06c66470bac5011e8123a462c8ba091d39451f11400e5402463eb60663f2a087f19b18aba46be0db151406964ecb11cca8451f0c61a579b23670571f3161e6c0d8fa5b7a4866628063353010660210404952cc525496471348d7c1988c7d15244188f14472f8faaba80906b392c391560f1408c72920cfb13d5f5567124aa00c81674d2319ce71564068e436ce046ce9a04c1e29060260c724ae603606831cb3872e1134344d08ce59f15666c2a813063d01c596339670595583192aa7b8afa0947a960689a4639679319c1b0ac921a76251e8b36d24a898218c1ace3c9291f6d66aa0595515524ed9c6725092ce2523e08b22524958cd673d3918c12c508b3cb1c9af9162c9264cac6b93e4aa459e8361eaab5cb4550d8264d9c3a84b15148c7c7429d04f40bf4744d1b03d555f0466dcc2f9b4f5f4550d863251ed380306034f57d043d03a7adb26ce26dcc06eb8cc672f88cf64c3a929247a82960691c0681aea466d73034ce2f99db64c82a61e955660e9680d3593608532096a4d161a98d26f2be0086c0eb984836068a035cc365d8483a118ee540c55094f4255783a3692bccec1a5a1ee0b1b38fc48be11e4d4c20c75f40e4ec74832308ccd6714471c8c5010d98c3a460d5e493235f00c3679118f23cc9999580f446723a120b2f3b63c9998276061b451f6b0b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch27 : ClosedState 0 238 (0x300020c010000000000000000000000000, 0xe1490400000000000000000000000000) :=
(br 119
(br 79
(k 9 15 0x2cc1c8a314ac142d11c4ab5cf838072d0b0476b2b025020e03b38280e5784d142b3381c1745f4530380ace57807c513451b60c5700cde921a31b153e2bf14acc5450060dac33da83384a0c1c5fa01d9c17a405a0d8b5e1ad840e26038acce0ba21e27d12ca0701c0fd1af01e0624838980b0f03c4744a4839685606b381a020567c4a5703f2920e0a822984c0a418d65991a256e2c491189d0626d5c9229a6dacac3cb5418ac23b5aa88e894907112fa2503200c0aa8de011b4904602b60651c15805240a36d6863e14c57edcfa241c6b0b0ce166694c036741012ce065ac63ef578267c1cb40b2388341890cf12598d6da0f3e0120f3ea61e3e8ce1b04854070a8bfcb407358cfa35e4d8cf3e0389d4c4d144fed87d83102fb3e0e168817d076705690b462869accac21a4b5045a8ce5b4e6d0dafa3490c0115b3830b14e5a6b4185a12835b4026bcf06d6a0b004378a3296c247d34c18a96a6d24994d6868a15856a633d14a62a068090622424abc505a0d147524b0b68612b22857160099c67450b092563e034ac8a67092d26d06004ad06c262803068ad61ee635847162d434476b13f16cac2539163e2d4102aaa0a8d8b6d603404a71541094490d35854ac148b104920fd81a6335cf0941a328a8e1636b2b22446b61a4b402ce16318aaa73a44a32ce3e924a72a9acad1c0cb3c48921505ad24a0954ec62398c65ae7c1c73318d473091cc0d6c7de4b16319a8267c30a986c299b42c06da86ad6c2e6563081400b99a80e121375f02730b670f93)
(br 167
(k 9 15 0x930d7260e20d6d040996d04410d4d9679305166935b358b36b92692b7b23e462482c03a4813055b4106c2da0d5ed6063e0b66b0fc9b414671293ed60e1056dd44f99c143e37260f826820a90c2dce543347c67412d01454690ac7c130c8d22a0a09864da409f5a41e9c4103c820a0049401491f230d054cd20c096cd601eccf201ecda43c82add380205588ba81014052400828c6011f6b231244301c791167810143e4190c1da4058145406b60acb683f30078313e16b952f082220964c1c0a92b19261f2085467111b0541f7903082361c40fb2c6ea3383e41831cd02860f90494830ea7383c30a90c4b2a031203c144301c1f435d4901e0a0049c563e254ea1eda00c0443338cef23381ca85a1f2564c6433a4c143e36938602ce441011cdb449828054180800d993888feb928ce9319d265a1f1b43cb39682d249e76c0f5ac98a828323abe926219690766033a84a751910c4e190fbcca8f25e0ed20789c830b03c7d0b655a43cca9784a3ad78664c1c579cc3c5a0c9ba8603c1d982b95790e65619931f0541b3c9282b1f49892362f3cca9960b75056b47)
(br 178
(k 9 15 0xab60cab8ca1d5ac151c62ba8830319d8a6a0208c978a261bd2475238de02d6c620d8a75031d47903e4551c470ce2fd0acce0a96c7d21e12c348e23a25d40d44c08754bcd0348e40abbe88e4b08c062e2398a963289010234480c088101878038a923a8eac5015b0960d1900ab83ec033a8c6750034907954b2b895388ac05673ff9440283d5c920e8fd2823096a6b007151415b09ae6b2d0d632c545171040123896470d2b6505c01676f8c23388da8961182e96038a579142e67090961a358451c28986cc25891ac5c060c3c49118eac5329b5073607e5068233454c647338b1170a2db0611010f0b7300ec60e3d35e79031d44a07389d65d3aa540c31864959d2c2d144fb4e144824a961a071757d453ac67951c5f40f24829d6951d4f2fa0f3e339c4791d5c51544152ece2389d41fac073899e55051da40f03d940688207ed451c4aa592a8eced21c62c632b650b2d4ca19ce76a1ec2318640baf092321ad8cce16e211dc407c8ec540a9d9124707c8c83483f44b07c8cb3da8da0a98c3c1949090714e4b1d8a8af5382ba73b154701609151a812153b0105445bae48ecf23206b9602196708ccb9529c34349af2d1c410648c612b4b630593022262b8a88334a88f2834e0d20efa03803f39b4916ce16b124b66b17c95809b3c09c2d202ada0ca8821ae0d1462a283d841a8a902570d4ce920231805ac148c2b0ba2e80a299d240d690020a2b0920a82b63844cc6d6963384eba010068a7520b48ba15570ac1551709c202248e19b2b956b472f)
(br 57
(k 9 14 0x1f45511844d968f81b1f932b0a28a934113e8211e7c3ccd8f8959b254026b9f932ad3e9b412b050ac511581adb36014ac7c0f99cb6a20052c8e53329acae4c2d00506ae12ceb36b6821602836c591585cc1b4106c1a0dca819aba731b4301890048a00ad84ecd194b0072a1590c6c328e3e0680e020143e372a00c48560d9ac64ce8f2692088c9138258a0e0d91c02c213ec7957419f06120caa58340186e551c73058e6258924ce69202ce04b14132704cc5d139b680e03f19b5440393ec12274101d251457368a2226689f65741830a626129bc6c530d18a6bcd19ade951b4b0541387cce361299de6551c7327c1130a9d982c9f2392d2404ac3c3c8180a4fb35148236095a7256709807b316875bb20cd6268a061768a41951b4b04551115066c193aa5819450b5054c34a722a0c861b4a34e6b1902716a2cfeb83238baf58924124cdb2d02805169e5b42d534503c672d419f954769)
(br 189
(k 9 14 0x1a4d63adad7401d27de49b880749f582b1928826b12cd6ba144834e0283e056b23812f184160508217a735c2a462185d4e0429b781cdf0284c32964a02f348205c3e9c254b2044aa6d21a70825cfa0944fa0a8643403be84e2182b3e5a4f878bd07844187d4575a44fa88ac0705815f4499185e57c2d61c92a389302dcf840ac86a6e6de03c5dae03c5c0a0285ec48c1705c3c9302c2e8362a64181f5e1521c4c08830d8f9060b3281b57b0a0c3dcc07a0c9928820b9182e02a0a5ad80a1cc3c5c610d506160787c5c628fa4c5e0a46029440291f08951c1bcac7c0b9313f5e2527c5c3d4dac040241c1b00b0cf80e0d5cd84791f2b04c0e018300282009bcad940fc981e1ac7e4cac1180ad8598a8021ee7061627c1c81179f402825d82f8301230641b00ef98415792b0557)
(br 46
(br 200
(k 8 16 0x5c35ad80151831f20c6b8b0c6d6f216348ac6b174183811209384c730ad8c00c045cb60adac647c9539b3c585618c3ed632671a4d62e0e0681933a3ca8952f63790bc1a4aa382603f2ba957301432d07c4580ad8130d8fa199401176122c2d410acb63e3599cb616124d65627dac643885b383c9892218c51907ab0acf21583d983200b380ec61610c9f60f80a4c6d6708c2c49a5a08c667078b037b6158f832ce458d26b070cf2af2c65a0a0392a005ad4c00f18f8de4fcab68da57255ae9c37b59e794ac29f28960d630d6e60902808b80200b986a0b956700bcab583404b313830f)
(k 9 13 0x70897834b31941e2e21c4808051185cb42203d4c17234480eb8837d498797d498280106958160143715143a8183403061eda0282c130c968263645c6c32966c8164514c7c1ede060362e0f232ec1ea60b8652c055c179684195030142e962588c05bb0822e0b43015b1f4b31f08ae61f57009260f9691594064b47c2da0dc402632f49858077d24c8cb32b0509617ca92a8e3780958c59f02a28b31308c060c95056531b5714c4a94f5e7c045c3dac1b0187920ca9783385d8fa41728b5a58fa9b1b4fa4153258680a4519c8afa5110d040f254b40a0192c754ab5a286b193a8d60f95079f4769096ae1aecc7c2d411271627002865aca0d647be0087c5f663c802865a1acacb72616162825a599585a3a8bd2c4320a4c8b1f012cd261f6b230513e172bc268a4e0f85d26019ac964345510ce178b1041c2f790bc8e0d432d690009d5147583f36d0261a1194d12030225867957906b480637a585d37a58d856173280ab823ca8de02564d82d668a26c57b31300c18458dab93e022ed61e8f9))
(k 9 16 0xf0acbc2591c133986906021e068c20501936d03462a0a240f365045393b101810bc2b028461617015b03c2f079180720c560402820ca96536f05e2a7900217c6ba5613e238141046271b1f10226408d8043c5d5c1b2b91c2b8d92a8e2888c047c9f2d88e37a5404ae4c4a958ba465ed6178a21a2567ca28ed206c7c419247cca0b7307c8317130e216f20083e3612a0306e66fa0c2e26790f05c7939a4883010ac6cf21277c4c3d843485e22166101f20e1e473bb0b0f81312c250135b995b0ef8bb0b03b88c20440235976024e863e3638b7401f21e02e603c7c0e270766009cc2605b1801731e4e632038f23fb6312c076313ef184694116d160f218f8d8e62083f4670f0ebba7343092d093160f01e962d410ac359596d247c068a6020fa59acacb6670b06407cb883c98130fcaac618b0c29303d9927162ff0ac2b11127163387a5813319588b63936bdf24c2208cbc8ed7920acce36338c8792b05fadd0700fbacec63487c5e265a0a0181b6b0d219030986d74131261f6b1b33caa58a7358c856190461f063980a830f358b8993e5b176ba5636ae41821eeae8d84c2da486bcd2b20ca9780e0325896a70d20b8a3215a0c73348b8a868435d0974e6b190d7c24190d745401d9d24498140f3ed215a7c4d95f0b5caa3817e8140d8d7076605bb15c4c7c0b3298506057942e671b41a15830f7300a8683238d95b4b2f06b351879432566cb382e91b58556e4c04dfe5f9)))))))
(br 129
(br 143
(k 8 14 0x2a030b302d38d8db2554ee2c64a8d84695672d19ccac50fa3d1fca048c0fc081ff7d13e5a16be9e8db0516a0d38550b595c41b6795030b40a028187da74add93e3ed382dc5ad641b14ee2b219564362a4a92a3e8fa7ab34e06ae0a9ac319642bb6019ac4504cb505c69c3899cb42704e8a2d7133c412d33c159c0c716b95174056305ae22a1c6cc5a0503892f12482138418b6a968412d3988226052fc8e62f0bd073e54133199f2a209e92a586562d5846b22594c463e02a086559208415507c0ff1b2302c3e41538108c0ff29914231265564231f6b02682492f01)
(k 9 13 0x3230ce5a3880ace072a0182a03230ce9f2d1340a65039529086b267c983e4602114a2ca1c44d932305326a616050fa49882032a0b5263e01805348c2c019f52a0ac980b9501410555003291aa3e0246398ec0615455231f13e0a31a0c98826d0a90dcc0654668f819cd291aa231f2080a5a4ba8153ca88615120ea8f22b1e5041424ec8ba132d01454158282a160582f9655109315810155d069e6c492080aaa0aa41d91049286b25a015544982a08a8564902a161582aa80a82072a004ac2b490029282965e154f40a40df51445d502f672d07c5e255b64d24140a978e61697b88760307ca4032f6706c3694b3c98ce7d36cce3e12c52ce12d346e4c8c0f8291b9323530b892d401651645e4b11a4802d5254931391a48f82f14ca92c590f918564925944a6ca008bc965107c8f55144182b2f49a6ca9446288a06b22cd26aa2d64cd47c8c2325452630ac466d0193530b002179e64d241f3842f4ddf3c958db254042cc04532b269212d2bbe792b9f056b))
(br 139
(br 137
(k 8 14 0xbb7c7c9c2d4646db5cacf838a2170b02e4c2d41fa7941038060907561caa383f413cd88ecdb5153c9b66309c120ccab583cf80eed4643436858d69f0729d051d0c06a08b9683e089256d1fd70f212c48f944face748640c9e454af3c818332a8e748652cb50483cf8128372b3e960d170f0ba754b0689f95470271d52a1f76174de951b6b4b254ba38baa3881193a8683ec6f88e671ffb68121923cf84f9b51ebc4b13270cfe24da08956b2551e7cb4bb078cd190d23a8e180587c6c09070a819070a8bfcb40d0a9aebc048a8966b31413561ee64a8276b1b132945)
(k 9 14 0xf23e30c975d3e008da25294503e931909d142c81128520300a2b287d250f23e128059db4252ecf200b380defe1928feb8472930f5c75008ea0107d8ea150c9cc1f1cd9c4e3786024335e04b994b6a2800c08780f2504a5a868235e044b10cce750794929186701fb733389d143c0b5143c86791f35ccf26da160791482cb125d81b2d433c86d192cd6a572607d26a22285a3e05ade0b01932b650f293b50480d8f9877c22c30443cb688c7c675cc51e6d4133e128261b37ab82a7312a395e01f59483e14daa7cd74d88ca819378f8dec2025662836191f0de36190655c754a9cd1c196c8083ec03098de09e7e546c398d8e626ae0652d1f0c1916a320b0f8d832150da689a470dd798a19730e632c51329450f6b002e67d0fa410d02c231f0e73e1e329141641b1018112c4b9f03cf22d41251cc250373f2a1e0d8f8453085b3ea22b192a2399192a62b9cf8799228d98f80b582b194d6a2e6115924609f70201510f065517301df4015786c73090f9f09c8a1e67c3c1b01c260da72d415717))
(br 144
(br 107
(k 8 15 0x4ec65da4c6c0b07808f23cc981e4b1b4ba4bcd1ab6602459e64f5c64df3c8f25a459e64c2969003231cd7832f204a3601d780200a3b9ef8d25a23bceb8782d391b492463ca082b38016d01c0619c6d2c36926ec041f619d2483861f5a41b33a49aa1b492ce1e4624a09484614b49ea280a369ae11ce5b5542507325016d230f830072919076ea194704614a4f98056d08dd80ace3602d06e60d8da0c9cc3692aa2cdcc051b235d0140505b6a0ebc050c02b186c670319c6703b19784a96318d40143feaa235d1280fb0280a2efcd66075d55490117)
(br 99
(k 7 12 0x3346d45334024a15c5245024520786d5c6734cd1b22e8673402528aea9200aba01671e979066714895a41911507b6014d4ad262ed141b61516b004d26b02506125045623052fc8e1d72e9bcf33495c236b9516692020fb17)
(br 91
(k 7 11 0xb06433c82945174c32943490011b430040300aeb38ceaa11945363caa8aa92b22ca54e6ae21994f4bc1383c077600c3cdb139e4b59cb310cb46779072cc5abb0b59c037951690560a9312656e61580e32c62bc1c5621c9948d507b9926521661ee66324ca7844e462490c93158e68a49a183e40a50d25842b79516b)
(k 9 17 0x1a45e128bcae34948526ade08667dd09978dd07b999c3421a49d4d2525a124ae5e2215c6c7d24ce4a5ac159c8f422acd45a4d605bc6062ad662d51106060755810ac2d5539170947a5907aa2d215807811caa8b868288ac1f62eae0d8a2038ac5d641680c0eb269551e978b200bb693557500c4a20882813e8e40d6403571719c677d102fa1a296902b0ed9cb406b204dbc06ae5e2c843811c94b5cdd383186dbcea192199d241126c79572b19d24bc115f66cda2e97b48573aa48aed63e8ac67492f3912419c0e6c9b572497a08066b00e9c02005cd5c412cc03a4904b41f61583d6706338297e45c430d80a061c2d656176300a3c8380e5a2e028b5a59c24965bcea019cc496d0ac051717cb5808339680c0bb383ac801b3f997524cd338868307691e656936b2f5500e8a0380d9c861290667556920c052b498e5aca6545700cae10d540ff015d11403670aa2c8d80a19480229002933cb6aa8aa2188a436d01114865292ea40964ae1758a169b60aceb20dab81836220295c1b2ea481e49014338283fc3641fe4f95dd78101170ce060b82cba020180ff2e80aa84302d9c2e5a0ac5c05670302c05642e8081700c02cfe600aeaaa482203364b343015719cf4bc1785ebb5910ca76c2926c532a255640529352b02c0a1b10cbe4caf1668692078c805b3170321e5982843550b20cc50517e10b40da0c6577664e628a2c52b4181e41d9966c5051735016b23))))
(br 104
(k 9 13 0x67516935856511c8f45c039845c4128b4868070f0b2ce2c83a08550bac958173d348ce03f5aca89788a6b33869150d049f3152f3cc6b2b1a59c01ba9a45115b594882050b816051f515a4342b408761505641e103592fa79b0d26bcd0d75e17018382ece00cce0701dbd2449288a3d2d2248142c81a2807d7b183b59485117164511445c3dac045500e7ad201d8dac1f5acac0f026af6b03070148a7d1e85d9d669e7c9b054060113606ce5209a1626e041454222281706062a8329202ea15eb302f4818061a016c47302ac805413d01171140a058068b9a2b01614a2e6805032b591746a3088a8320ca21e2ee6308ba5117094156405ac5904c441301406b67866ca22887fd640c1703f602c0be69b5e2c8f60c548322934150501e2e0b8287b079251012f230940c879040407a285232009043081d9a5201457549124630092846413d1700a367304c0a3a9065206158c245cd1b0f6b01c6d81d15241e516905c09855146f2e8045d24d200817010d3d2f4b)
(br 99
(k 9 16 0xc917355c2b2294807b18839a4a2087147184e2cd294549750418592a0a4a4618c0f67254119c450a94a4c48630832b4e6f2507fe0780a5623d700e555c5c66a4c2c134e6539a6691a28c208f06e61106ce6c21e0b329581e2b022d7251ce548c5dac6733c528a1688a4e2e2ed26ea148947fa3a92623b3f48ca33d392caa0b483082b39142e0159c1509a2a4823451e6de0980f1163e12b02d9504f848c5dacbc01dacac070368a939a015ac8c190d8b8454902595e91708c1e497884a0f12820339a7549104410b1ec481e118ad147ad62b89483d715e540229d04f45dcc1582809890ac32d61f260b82e338e20117cf4920c41829148c048173c3638898bb58d64901a820682aba9223173d2fc908b9ad13980092918d139a2a4ba8e6004533e1119c192cdcc048c3c088787a17271239814e6a292a70894256fcd2b118780a0b936b0b42d9549814c98780e672d0504a3ff089bb5d11c4e3392e1eb86dea9864e360db88060e4189c4acf2a8a358de89252d49c5d493d696d0070f19a1e8a03c1c0a4e79a1e14b0d0515d5242b8947a0173078b816650b82e674905cf4bc09b088a17194f5cc0bdd81c9f02517343c158568ecb2602e27e61c45d74bdac1cd173c0486f6cb40f1e99e410b93017662d03d15db1bc4b768a2284a5ace0a44a823d9337c87a0b0bc1667854f425172d1d44a0d8bf543d15450b4b5329e82fcf0b93716951)
(k 9 15 0x431290623838f55401e8a195bd0f34b449b280f166f9f01c9303b0a3a490667a0c2c7d03734cd2d00e9d140316a4c0d97735145aa283609128368b152d1165b267b3e058b48a3e82de93d7105a7b268ed23494e8a0db090234e68040f4983926693d9f119d2591864c15a29840e03984cb27d619492c2fa7499461b8b494f267a8ed63582f6b171bc169eb4926499a4f5ac49349ac194f5a4d64a358bac82e03c5dac067c690b82e1a6a8d656172f194c2178bcd8d2126d27ad63485a0701dae04693d599fa71645604a5ae24fc9b482f0f4a7a407194f69c07328ca7a4ad68ec6068ba024a804a43500eb3060d72c92168440fd20ed6402867905164761106cb32a0087a0e8e165e0883283048383d088ab06e6538221e830941d0400c09240881dc4027a5e163e9042180c983b6300978632f4992a29410705891e6132f01e4602d38680ca0e9d6405b89040a832f070038286c27025e2220c1f022bc3c0f837308d2ab20990cbc045c290f41a1e94d38079f015554e299501b2d0789e54fa539ae95c301a296a0f0714ee27a4a8140690cf25a7aaa8e229f419004f64c01ca403260a3cc44668de18f2062e8951cc31294832731280878c345094128d80d141907cd01bc33d05fa1170c6f34a40500d14253d4769896d007593c892165e4087b4e078084616d3ac883a711978b8452924c0b6d018829f2da70bc7d174bc2c593e8bd145a80d141b24c718b6790cec79032d3d47695167)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch46 : ClosedState 0 238 (0x300020c002000000000000000000000000, 0xe1490410000000000000000000000000) :=
(br 119
(br 139
(k 8 14 0x2d09ce235935c86089984350cc9958f86bab0f827b57d4524c5c8982b26360a734fa1a8203826673cb08de79271847c610f8561f04c02c36a0ad85acd41f0a41c2f939823e260d4a59c0c130d9af13338083e077219e6cdeb9090f0fa614509ce20dc985ac2560a8afb90101a4d05942d2f99a1a33d88d61d8092672561adc4735c8021ece46160a87d0d0b634d632024b91f065c7040967308afb9018120787ecdac46c396938d81a84e36defa1cd726b87cf85a077d2c506044c273099c468d80e2d0923466ac1b30b64b96f01e1cec5d07d73b287231628240a34363e2083ee4608f8560fb96f130117)
(br 99
(k 8 13 0xc0309434543502b208297fc92178d0340c0f9a8a22de6b0b7898c105dc5ac1702accd41280b0f1a0b87dac8c8d144834e1a323641735ae8d60c8c227178d871fe8321f064ce0a029823e920287cac1cdc426ba6f2361c5f5c1f0ca1c452883e612b6fcd1b0b60ac18170583f0d9cd47300e612b2299d2406a08263e09975cc6187178d1861a21d0435068fc68c8ce7349acc09c7cc2561d84d140f20b3a480593438c9b21a8243c131f04cbae687171b01)
(br 91
(k 7 12 0x370e03465738203464051b09958163986c49394530935c41b24c4c13b90481a391915e0d1b099d9681ca2b880ca6a081219059311a468c8285e17062a026fa0a0698524152f0e41c85b8bc84129124342b39190700f3e8387ecc0fae8d85e098f9060759392ecbb269384c0f248389b0652060c88cc21b1490641a29060a2a096b)
(br 163
(k 8 14 0xf892c205a69d20b0c828266702e260282d9ee414b3848192c828598d10f1a362e765a388b202978985e0b09b8d0c8282f390bb583151cc320283e595c8b83e05b58d0cf7230b982e33dcc68782a0d2e9642e966342a522299cb62c87c5c5b0bdcec8d8338dc68d913352f0121b1f1242e3538b98498d19d066cb09a97829af1a9021a07a34124144cbc37b3721ff0121927235841983016468287f4175167870105c2d2683e364045f749c0c8f85c4c1dac85b412285f659c5f07ecc20af898ce9b062e42900878be0c0f364bd145c808b9062bc9cd983131f0ff8180317d78018642e0d141b098940987fd747301004271b871702b06689025e260a166793504938b319831f01e1ab99025e260561787351b616b)
(k 9 13 0x106158285e83412bc45209244c2b20828928104c52fa058529272de0bc4c15904164d062b6a0e59c2a1843f2649848c372361c867610fc98bc1fb913172931b192d03e3204add931f0ad846dac05158b31f039954401f06066a0c8cb72362e43c813e8286a080616706066a35c64261a0b457ae360d8d626418117a70b383f501c07671ac728a9202c3f661b00585444920c9265db0b45b418a806c504358c85a308e41d643505604c2022ac76020959cc25a07b58d8b81906456045aac8826701350190503be832567226b04050bb3820808b4d60fb931b17c8521b20d14c206cac141b6f0641dc68b24a365a38a4c5917c18a8320f856c2158b8db5cdc38710303cd62481c490506a1e2e72039728d2e6bcb94983cd5bd844c018d6cc10772271ac2020ee043b5d2e49430e88c2e6b949b78d8359c8281e0335b8cac1ae4c140e0d83d8524a4039486a290315f023e948d40f1581eb91761131bc5a031b0363294a08de070d45207d6038820700e8303e9297d59a79f)))))
(br 113
(k 8 14 0x1267b3e059181e0cc9815e97d3a4ca7d0664cf51c2340646020b86a270bb670646d5174e4645d174d4171d93892510d48d8428aec98d823473746c24a19764e070460b0606523e02e4a87236a8838d1cc242903c3e46d5194702ea25f02ebe0885c0e321e228f45f0d545841e9a906c22ee6089840b26261a83283290a47c0c0fa4cf41f08c7fa56099aac28a0787c0b931935cde0ec8dab2348c7fb0e559e8b8da58c1710f84a4793126a200ca43ca3b095b283640b7d3e228d8460d95c3d58c20260402a209b04b30980584adcc118084e363e2e07c176eb093f26360b8be0bb9b0898130705226931b15647dd4988a538a4e7027913b303f821ce54522646119c8c8170f9381c1913898182e07056171b61090f53)
(br 143
(br 99
(k 7 12 0x37906710308c830159cd407d5068c8c2d512baa820f92a3d736f1301267870f88d1f078c8615119d0e1ae602174138dd096a8ed86361c7fa4d8a7562987835c104c9cce3e139c4ce399d84f0c1304c9e375c0901f1b0e55b98bb2708d9c7c04c114ee756413d1b)
(k 9 15 0x190d9aa260dc38132f230d513a7013d5c1438de18360241cb40a138d064b91b01135356e7044c2b0081aa8d98e4460dccb30da6c1909c6e1d2a044d403088049c8d74390ec123608c9c4c0dc387619a70d0342f39072542ecaa9c41b9ae44c871b812548d1b2f1112be617ae80872610ec9f3d1b06c72611306846130680807c09b25d2f2304c79029a88d2f235f47a374e1194e2f350bce6540c06cbc7336078468dae979188af8022ea6c131380c031d968220281edd38d8813ed3868ba9b0bcba9b953901a2f2e8092a8d0d8360dc6978181b2f11231f0023601804812c9791841898643c1b1f06c0fa0c5f227727d0d4c2468d9782db93da70641e968d80920c7a1b020d50cbc061d459c150084e0603c0c8c438a8672f012ccce066a19d6402d90b42d4109bd91e96e0d38e257acc712d27076193896b3c38d816b8e085a16a2898230107636712d0bc4c9f54438d8716acf92a38d392a5e2608e35aa365a4a804d58f6367c4610c8d0487cfb78bc05856c415c8543381e056619c0c8c2c604fb4e1a32338c23086a616f5b1c4c2e7563999c096103eb98d19c3e048c091bf5c3506812c2ca21e041a39ae58634ec0413c084efa150e366558ce463b812ac76de020307d0f9b2820fd0783ec1955894609842ae6778633812c2278d2d1b0415cb393803c1208f9ae39ae43e541f183a20e06cce1e06a0ae4608dacc7c0e9c5f06b82138d8f80f357303e6483c9c6c2761b96f1353))
(k 9 13 0xab1ec3805192544c228d80f951300b9836134a82246ba4a9362301af82d01cd88d140080e34ca86523e0166c03d26365a0f8ee1c390183e0707c0ca657c40883fc6103ce6544c0040e1251873d00fca8180a23360f9720d8f819491b3861038f61c49b2cf85d1cca8931d8d8616a8e5744c16e685a72521dc38272b363e01c3c131f07a3613e50d5cd1f01c3547f344c3c652dbc03ac8393b030d561139da4c6c5f469828d051725645d5182450c26a57aae6264a804a74a8980a112540c026a0997c1e516108d3b1ec380b029d826050321c0583d0764466c6c114382081cdca9c8161666c14164ec14165a3c973b29501446aea4ae46c4409ec80aba07fd64098166c3f2a0617524166c966e40b5101236726c9b078f9368a07f8c6a8f826c336563d0f43d1b1958544031260a36d5415b2f))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch55 : ClosedState 0 238 (0x300020c000000000000000000000000000, 0xe1490412000000000000000000000000) :=
(br 94
(br 119
(br 148
(k 8 12 0xd24c1d2f39106820c8264e2404a0e243c55225f48941051047d1d008b80b0b8680a0b890ae4c0ba260c38ce42d8d8a1e4a224720a4182c611cbc8c6e3890f03a4b0d03ce51326da6282c0b62a09021d032027d470d05d840f11c2c950e91c11c64b49f66d5505bc67d17395904c4ae19651c930981e962c9e4fa0ca34051c344fdab14276287876c52f11a2613e4f1a8e2d634ee4d8414c085a05005040d2d41a025a98681551d933b01b267d24d0e028f12922394c24cf88d9547db204197d1b4faa64b154e1539e5f51c34068948ec62044a1a3ed38830d27c927d478d19025a7468cca8c60158c0616468ca0c830c847938d09298969)
(br 141
(k 8 14 0xb46cd724b0958d72b04c1b474905058c11682647612b0d512239c85b98254b30d020e40c81c513089369ce1a060c1b26d8405b19c928e80e92d0f622e41c480839449120609c31e4c64a8e1e0086c252384a1b4080d8801b189413c4053b4181da0e2407c1b08760c89a0ce70c4981056c20db061e2a858ace49474870e8952d0264e1e361280a271341b080b15414ec4103ebe0e2406e411c270e021242c0b04d2414b141812f)
(br 99
(k 8 12 0x2242dc983c3538979180f730bd360c44ca924a2d208c1eb6002464e92058460d4487c180f951792a3609656241ad2822241a9202c1eda06a481eb6462680d44c687c192a254824b120c86b4a281a2506d132a0344c8e9216e54022f24c023649869582500d8802363492449010d092699500c4a090e4935c94410964c045e460a0e90e07c48375c208283c1a49c4c6c24c38d20c92a0c4ca8098363413898da08733504809959a8244e838d0f01170bc5624cac14b513936898324c2327630579a4a8be6c1379350f04e1e2e3986a270f18c13012f4961)
(br 92
(k 8 11 0xb2696782cc19a8891cc1d783995790f066cac4b49680223a0ca512344a40159164bc8d3411a260c2c8d8260f04f2a5a524191c2d41cac4b48021b448b62f009648c448fec59225a49d1c892249c156c49c2c2d964a5121f069a82209123906ee41187ad8e8920d48d6c9508d129206e54d9235b41224951bb90106c1d8d96872539aa543d645c591c8b21db1469179649c6c7226008a4015b0bce11d2dac919864aa49641b44b4a38591c89a1329256243c89698345)
(br 85
(k 9 15 0x4a8325b232380db18900d272323a483d3409af8890d081b189274d2e458c6c487c188204c9ae41ec50e66a08d65264490c3282aa0f0d4bc58a08746d5301f9413643b590ecd77c8f1534c9078e664b16ecaf1546ae6861a87ef98a2f078aa2306b1505360c2c0b2243c059188e06b148d25346f9342e0d1415978dab59310ee49f2288a462550e56265c81b264547493148d8311a35628991d248331c48464704c4709b693809b6d7c1dc87b08160351cacc5126c22609caa24b91784c8d5c86a3a4809c988361b92b3146113499f2542f4981b723a16412857871b721a8e12a4749b9895516c1bf321f141306c272a47b1124342c4d487e60651d061b128218a55b124a08bcaf9301d0b24978b2817d164592ad89250407e86a8906e796b1b26760640d6304c49d935938b0bc3b93611af0264abc3fa32d135e59f30650626075541e079b5071a1b72460a2496c30c684a372a256c4931216c8c1dc0895063056c8e1cb9048ea880f812494c208464181b124c4824e1a06e474342560ee44320ee45fa43ae40530c1c686a2d0f01e0ce09862c872cae49c6c4c104b3b24612a9874611646c053587c517)
(k 9 14 0x2e4618ea48d206c1a89692fc981fdd888c89035241b0692b12d24e9a82469340d690b2360d0bccf5961494508b9e2241ad3262c5120d272241aaa0683b1292239649b498e8b25e469a163e9267d231f4308e8364c5b2f2b1022f352048c360c868810d4ac4a0828cd13654a426a39e59a1a3348395698914cd2cd4a847691b092b2418788ed21a20c8ed31224883c50f39450345235c351c25419728fb61a656244a98a3a0ca3a49c828d70511dae1e4a8e2b9628e81eb903d724e8e92c20b9279f23835241316534611c91c1a31584c539594908e1ad28a348d3261a835342c19039b934e19726925472e4b6125851224d24e70c39251d173ae34be926b9390d0c2924991a54fa06d8a9272b20a76da449a48a0504cc615dcb080983f43486172722e6104c158e2c06c1a31c4a0b48d20dac90d1a2cdc8b93886226542cf8834d2521a4a41a392e4d3124ac61637604c6017cc3902c08a689692900581231d090240d190343a069a50c69068410d255a62472324a09326390d0e6e46143034053919130d21a069a6246d24b08c3ae2e4323661952e493193947c30942563102c65e3489561448e70c0da258c721cca9a4951c179f5720a30a88735c8b814b961131d10c3a8700a3a464380a3a360b81584098285e1672b233494923184e0430a48819b3e9045c16e605c987d4710625a453a09841d0743f21cd38b8860b72408e4a7470141b171d590d3b2d))))))
(br 137
(br 107
(k 9 17 0x2520ca43b4185a27259541014609e89a4e820630b048645c09d8c2ccd4ae1a09291c63058521227d1c0929c33d0f43d1709c7a820bc5d9a052d44e83ba765a2089506d38f2ba321291d1a3d6303c7a048f67c630491d0682520e094f4d727c4a1e4651b0f2a2f1e8b84a8303253b89284f072a2f04a527a8297923ca4c790664e544712be8078fed072a23895f4142514986619740d1cd70786409cf296324a14c1caa282bc867971c347235865230ca4964a7a0d8cf3b064364a8395095065261807068a0a4291925418390e5a85b1a6ce19864a527b9ada045078db692a419481ef9e4369d85203f7d82da4a114a4f4b4c11384b250bd2a065a4930406077d171f0daba0c9284a02cec115b734457d251b1262d3b364964a321a0382c1e01df7c430db734fa4a526b904077d4753)
(k 9 15 0x8721c1c03d2d5143873b0190e234ee54bc1627a82589442e9c539db69027d1e8db418287e540c4a8197825630513d5d01607a0ca8322889c174e7a4b62966a0bf51a0f11c8d03c640526e2cf85aa60e4a83d514711d4c0c5104a4741a0caa580614c1c076202c0a060651d3e53077d104a21ab1401c18d58a2fb0cae67cf69c9b02d4d860f80a6282433933e678b426a60e0b38b3e02ca9762d2544d4c0e04a4104a27b4e2f04afa2f1743e513d470a77d27c3f92e4174e7a065141621edcaac87d1e9288a0b11416db9501f4955289ee1a3b68534a928f49517212199f02c32a7020cd38431d87a334e21c383203f50e5564952f1f4513d129745502cf41f4f904a72b868e5a02eb9811ed380fb09ca94e2340a131f9502c26a6524a9785529ca87b4e058ab2a05ae4f4512f5d0a6fa289e84d96a9caf4a38180b0ca9c523fd14fe21323ca94e47149e82e9511a2e5e02ca22e7aba1065429c7fb0e76106551fa52c6c04f37023d411f47aa226d0409a4e05461c514709ca27d5335d0e115451c23a2a9b3428d384d2728a39e87d1ea388a0b3e8f69cedb443618df40be9028276539b4132d4f54461928431f130fb4e2cc09dcdc38da3e8f94e6f9e5b4f4821ea8a3863250863e2606d0c1219c3204813ed39da996881410f45c017034e826298c262f0e6589a327920a388166a0832cd6d03c19b57d5307082511feb5c2d6092482513d4b0d))
(br 143
(br 99
(k 8 12 0x1865b1d04c43e18d85d498906eb91a20c8c3c1b4121cba0ff9a481f098d83f120d9851293860b141a73503d8423065046b9180fc63f124a234230f3503d841f21cdf139187c488d233c4278636b72a1a85b2341878920696c8c7c08c64121e2496c131b124347c74248780e12924350411a48fc4808014905a0c1b068c98d0dc4a09e8138b06c2c0291876235d1e71a029220826461847451248dae81b02a0e3404f43508705630e9d86113015b2f)
(br 85
(k 9 15 0xf58544b604a37e65b950bb8a5b21d467c952f87c7a2f87d24588f49f21a33ce62c82d88827b8a1ea883fb16ad9182308273c5b1251820f83c8f156d4c034367a1ea885ab62e837641247c4ca20b20f1f135b0ff87a5f05a050d1f03c3eba1ea881eb91b372432d5b07f919965f08c7cb9468fa04dc87c6c09e087a897211878c626b70e08c3c03be82682b9b1047720f89c1f1383f821e26b6a7022898a135b17c1f4917cf48d08b1fd9eaf8923e262c80abb8a608f5448cbcc50f5861a07ebc610701e0509c50ac4603c0b73623eae4f4349f25c81e0ddcaf806231f0381fbb3081e1f1bc55d15e26830c10f178af23b981b101c1b02f9810d3089a48c28120cba5e0d9845b727aa25c8175e0901e57c09186cc2262ed7412608d987156c748d0d506e64190cbc2541dc88222d88469220ae45e7abe0ba46923e208bc3e530701ee6410ec4a83b908d06491eaf82381248f8fa41530d89)
(br 141
(k 7 12 0x2091b72589257c2088e0423491f023951cae91215506164d87992438f95924e70c231ae1e1588cbf726b8f90e239b39250460e48d7ca21e2481e4651b906dae41aa9441c89a488c7e04744483913af87d8a46ba03fe46c38d8824dc3d880e0b2a924e41db1c481e4923812f)
(br 92
(k 8 13 0xbb021250405b9f3205e63e078ede20f8f21e2d235b06c72144b60db15f4c53cc6cf4723f9365c20161f1387ad87fe048c0f10dd23604978c0879184374f984c6d6e541063d05016c504d495014ec262f9e8d806f8c7c3fe734eb2098491f89056491f3938451b93d01bb91303c1bb9511442d029d872268304c92463f022888c0f01714e4c531414811e968dac80f814480f1a227024689e15b1d26c228be48b0582682b72a22c5f23a2ca540a6a1443e09cdc09640589fcc3e16ad84e5428c085a053b1e84c746c1eae982491e826491f8101ff1d59392545d49074f4028f94458cdca826511d81174c5799443fe953142d511d5923125023d0ec7a5a4a8285d491f00a71811e6053b5d5b892f)
(k 9 13 0xba87104ba4a1397c3e1db1f99860c9dad83b1288e047a3889c7619064777211982723e263a3188c13a18741d44b19e8c6262e87446c094eddf306d02a2c61ea044cecbc1310ea27610ce2b601ff512f3b230a27a2707aa24590cbced840b0f9f417a8938f40983f50c320bfcc811781db93d51099d8d8161f0161f630bcefcc1f1339592e453aca181d595c82c595c9384ab940855c1391f6303a7a121283e2347ee4860ea04644c44a08a3727b8610e31d38a7124a497d14e8925249c9721f10f367d146e45341b121d26044097df482b93d055391e83d8781a7154363ab2761a064f23e448253944c3b14a212a0c61510f1e425391f1d07c8187298a61f8907d1240a98c83e40c3902a6262061c1e1f1d0d0ecc2408f4e43b014f43f121c83f02261e8029dd887ca3023a5e1746321d39d82f943a890e0f9458a3a1a078bc02bee2b08830bc2c128ec7a16c60757425418ee9c6420c775e051dc5c9314f22d1f395907)))))
(br 107
(br 146
(k 8 14 0x321f0fa552d0bd04ec1d005060c3b0081c721d80418c74321e9646068fa52148380496824a032292517a084a2f2301c221291d06aa38caa4a005560d04b9179f44b9324c3d0647920051d060350c8887c991afd883b950091c15785e624cec0c87a592ca83e02d56e526024611895f41d0c86caa1283b060d8651c3ce5b4009f472362f0742f9003265fb5505e06010811d1100c99185239087619cb68681b43c743672ba21db4075d0147490b402071550408a4c98bc2d248362f39022362f2316afa00cf92504f30669c20ae40ca5557c231c8550b0344301499329c2d55b96d3d0f41e4905e1d4924c5e6d0bc0c2f2d3d555b)
(br 152
(k 9 14 0x38e49b0a65a0103e1e97c6461693671a98789b2d1b41004a64191c07fc74024711551f41f07ced06aa0bc0c0100c02ba3e465381072fa0b4023e0ca0c3e96462e40496a64bae4188c08a0d541d92c941e0781e554d8341c9106462a88af802408ec960106d04954ec41e6541d968091d545ac9a0c8c0d668498c9291f5c47064943e39dca4c054db4071c9264d0836a16a4c9a37865a8bf3c4d3685a0ec98faa9d81b17af80192f7f05263e46178e41a01d740401208ba73868e922a872557d154bc58a0d55040312646414b0bcaa411106c5e17b34e41b124bd04aa5abe1185b720d8924655936d37c4b7900d14128a443f306ed96886018442366a5ef81a39a196e08360106c646d09931f3d30414f8a6a0c018947403293d1c4268c9264d368b474ec3c8f93474ae44dd1e11d33c5a4d29031c64a24948368367836532a3d4b23006464b535b)
(k 9 15 0x1ea4c0725a364a00423264981b4e032d3d4111c460fa080d00f9836522d58414f9834b47c219488e30a4e7c723a318083a3905a3f0e1ada7a922fac40e6b96c46a9b69ae2fb696cb47c07089b4925b012194508832530707df8809064960dabc0c9d146d13825844a805b41764e0606a580346f9834077c4b30bca48f83e0a44e3e0604984630c874520a78dc32a3e96b646298c6308b6c63e0488233865a1b584184afb96d231f0c61fd06a980809611cc3213c68f88a1f0648d4c829607d8c3c8f2296d530f8c86d930907250ba0601d7404550190880a983a19396dc31ae3081c0472da186018d01d79e403072ba23a20e402da1a071f491b40e155b4a6024a8e0752c35010041b47e3474445b0da5b55047a31a3e0116c5b1f20948197206d2d918f8e818c21f2080820c680846554d8689ce1b68e88d7825918f85b4b453248a4b410718fe0904da7222e611a194b5b3089682114d830f)))
(br 95
(k 9 15 0x16acb080116ac8f90403009045a288e8ba611ca38a2467a0888223044e493513d004222d0b4f4a2c23cb046d968d8c12d390041311164b5847d240715f8a2610444d424888495c898f8d82200e6cba1aac813ae8892d247c8c20972c1418f818f20e08226232e60e0444e441ad8224b04f14bf206a278b9e26c08cd91906a3020964647098fa4906b71ac21e00c75e20b4554d1d3b174b6553d164222ca549a06010f52cd4168e2950e8185dc50100cc501b1810065780af982931f4924c9a2d1369a060103e62a681804d5644980c96be1cc5b82931f3d23001918443c11004f50c4373df08c8e02359af3983f4ecb124888f4b425b182d3b0092cf64c4907554824703b035f234d1b059797108c7ac6799e2b21d3b15e71c90fa551d3d0701db124c08aa473d1110c072d03390b07426059e82203009a88b6083d8ddb4908b26818e98286163662a6c3d0084d6c01804014bb13502d964ec8fd3360f76d243d4593486163682005241d3d0d4491b590059c23a065c80ebc09ae7a018b5649f20f2aad78102c559316962450300ac8058080c22be7a79b141eaf87c0c649e88a4ae83608a48168e9d92649112c492708e81c08430e81accd83b468d8024549124f52c8c1f2342676047551eb1858af1dc5070ba7a5391a1f950ba9b231d8117c3e9b01c75640c439191c318aa23248eae9e83a249d84c7a4d8f45d492381113905)
(br 83
(br 161
(k 9 14 0x9326aa858146c072e51a3e16802daaa1a49ae5840696887812e888b94382b69c8931f029866180868fa619871b72c20281a5a24c3ed16282b69c97ec06832c5510730d026289c6c1a391f15e0fd044363e1c807cd1caee2b08812921ec48b62b0982117261fc36d39050e40d304618cb69c82876c200c76271b004342d0a40ce46d0ec6c2d8d036118d0f611fb91307c0fda83e22ba4a80a720d254c506cc226ba02da1b43c95234047d2c1f0a4040997405291f0301287390aa0f62a1ce4140f0fae88c083e18a0a72da0db148a0e7141479028f81ac803258042cc23682745030a52c1b43c4d8a023eb6460a20e1a5c87c118f818b96d07c0ce574144ec341300c6cc2ba02145ae07d3eba51011b2e43e00a886801516103e5a110640682dc90e8d0d83caa1ff8fb69ce18fa0180a0f6d39594706c5ddb0da1a0fa4ca554931bf82931f23034608f81844e401ae876da14be822c91928b231c836619f6d9305174611867c2923b50265a291b00d6a08ed584612a99a725a3e034220187126360b444019f610073e72ba0685a520a5867c0feb8a416aaa38373e7386da00f6c0d0de085b266d87c2d1b6151b93d)
(br 146
(k 8 14 0x14ad958935c808132d07d72060f8ddaf6cdc80926008fae801b92e806536302088049500ae8a49500b68291f49a5928dab2460386d871104a591f03d721f149640c2212965b48ce438c5be91b3a584ac609680c12c3889c85a030ec225cb84c52903b10da764981e72224aa5928c53b3140d648e6c2d8181cc14188c12919c9626b9b48c110181c256d391900c0ef21e0f4b6161e8e5b40d2d06d47390708c3e8f42c6c473903590f25616eecf21603447ae059ce0872cb0e4660c7c1e808da0e1b07a6d01089186d0739930da4a591e80b3d018b602521647a20db43c0c6d1e88c44231e84cb4e40b1d87a3b2d0a4c36d010db955)
(k 9 14 0x8813c10f222c22d1f04cf24983452a27a41844462893e03a89490616f045a3e11231060e11391903e460947ce5e404c6ca20b7020604a81af1301231062311391fb908c16c8d2c231c8a4b6070604ca2361470c961a3902d592d8191a292556d2c8c7c0f8b76a2d48d8c158fdc824b4252da5b086d3920c47021b446724a23361284a722e4e5b411dc9e40080c22320040d8e70c0c4ee7043908c72320b646579c8182237ce40c4ee60c7c09c188e2d499822664c18c83e1c8cbc83aa8784d088d8252924c6d06a26080c0e2b09444e42e808020fae8be51b1810512d369d8da51628083e964a0b4da761b4a21e169346c39c50359304f20c9685a4b93418960a43c0d356c8c5912a0c26a0db4aca22d824169b4942d31535641b40ad9d9626289a36b207b156c0c9501ffae4aada5918461648c0ce41b1c88cd9b68320c6b8f47c0c1f11c103e08e0d6c0c470ace562221e2c8db72368380f0f6e4e4473c630e5c5720384739110f7908e6d111f41ce79e6e43e7a511b41f5c9e8681e0e5a67a0c26cda5b0323592bc4e047145b5881c187a68b6039e88b169e8d8015b0045a3e22c045a7a463993550b)))
(k 7 13 0x1f07d6c0c8c3fe1860ff8efc4265a1b63e39f103fe46130303ca85b1450cb40f0e1688c288b23b09cd9681e1c34039847a09adc38c559078bf266284c7c6285984f349b14263eb64602038161f0380e6d8e47c9a072a01e1c1c8fca8981f288391a6e9650c04f487798ba59c500b360391ee8e282af96c05ed89c26051f032329)))))))
(br 91
(br 119
(br 107
(k 8 13 0xa82a1a0a8081215750b327551af0e1d4243d72db8610c7c8a499c834150340e27ec69663183c381b6110ecc43075d0100a1f07c1c648a43a183fae228360f81d7807032e43e368624c348d071901071608db08332673869222876071fe8050542c0eaa725c85d31d983e9302c0b721a462c4350404940782c0a4e207068a27c54c306f583b69249f02b3fc20667f0c1a821680c451503803038c9264f838af0815e10d7d69)
(k 9 14 0x1f228b49a4e76129d5ba2c8145949349d8386c2b049bb1582b683ed134875c15900b822bb93b154327507186591840b731a0226036926b1f09a522cc7f749c13a28b21c86d24290d803664e3e261ac3593d98f90445691342caa9d4d77617063487c5907daca4720e0624ce4c20d8e293390c676c2ba3190c5d1b0100e015110d2423248b40e150ab060672b269036711c50d85acbc00a48bb830bb0b834509d063e1d43b060ad63a41c49c327c2281e7f84e97569292e48d0ec748d294910419005247d72158664f0c0abe9c2523ebab48680eb930526927212018440f124d2593e8436995550703e86196b0b206029263ed64609a4c02c98a843154645120d38ffc692cbe838688a190320b26078940b46555641ce493115c5721adcc1c70c436b49dbef13e92111b403cfa4e1886d64e2f925721642692863ec2f234816d6115a43e061a4a2ea249cdac64229741f0780a48ea0f9260bae012502c8307a4c14138c98c7dac8c5f093860fb59582671450143e411acd2ea61808c8d8249a44fac494189404e1538958c498923e41c30519320ba928453ca8905a46434eb20c0495008d9e42512656d6e209d248d2563614b))
(br 99
(k 8 15 0x9a410f98473079360f1844e3e460383ec20f80a8813039c47fa9500a0a2805ab6088a410f938a21f071903cb6ea8380db56549c0e2546ceb0647927d71744a3cbacaeab6a28522e8d9e80b038c8360d255d514078c92a521486d167d4c034f69c45254373ea620ceb2b368208a321a3cba85238ea832790deb29c52228646c1a7aa2d2228274503a4807249940a3ff107372a561486cf40f828630502c0a0f43b682b27f9247c7fe148158293ff87ac49828b307a4c9c7f5c0fa4fa41fb24d0641ba8fe42703f643a4c9fa5c3372a129e918616a8450cf4948070f8c80e7930a2ba8947fe1a494f5446102319930b00c1209a4c5203e4f36623190f12a06655167c455169536b)
(k 9 16 0xefa591ea49ac03a4d244a128f474450b5267ad2121e9a4d61a4d7aa35584d6565e38822c26b24c72610e40161590ba106e4174e7224e9ca75d1b3d03884cac4755acbc410079e7a20841a7172da4a013d7100449050b422013d61895f6330c24899d9a402b69641c9d80e52926905a59dd814a5ac0c06b6876012501c0749c68761a6e9852686921767302c1a4d5472abd852607491d10d060710d06a2d241b544d83c925173616b0900e934312a39434900e12031d355a493185adcde49b185441b1c91ac2ba0043c9220c0ce47909eaac80161126ba21808d8e4f4d20486c097331b59795e349697679070921e888256301236103c055f1b40a69090763a191a4a40e0c090ec0a320a424328727123e11407190f0585c858be4501c643db70c4100e2a36808788a0a8fab101416535c2a6b808028200b685928610908c7361796b0240335bc803a18f28ada3ca888a077d0d0eb710b3ad14169e47fe0e58a088a03e4e279077d896953)))
(br 85
(br 99
(br 119
(k 8 14 0x4982996191f0830f9f158b9261705c0bc69d5060ec402cac8a06173c5b31cc2d13061e184ac3326da04c7c610688c1681a23131f0b41c1785a3e262761e52b01a613b1c4c2460f9844d140d8f836c5410742d02c686c0d62b9d58e20d939848cc30c2e6ba262e438140e44b650e44e1a084e21c6c4c0d44838f8ca481f01c75830fc50266b816eb078a71230171302e27061e016c5045989827063e0f8147541933500b1a0d714e675b3658e60f176135c659cf14178d27e868930b028c63e07ac45c0758a0c49280f89a0f141f59924750b01fae4917231664e03c5c0a260f8ac0283c4d060c41933503e463b0988204626923e1247c822e4e20c98d81e2b0b8231b2ac0f0f9cc8f147306c7c3562a343cd92f1349615b)
(k 9 14 0x451ab0e322ed144119c3126320c81417763508ca241d525026820981514098798a0709a08461186daa263e32558c2131848c3c6a898c213231f20ada4893230263e9f28e199a5107d266a0443e320fa4c2c098f83b1904c98291928262304d443091ad8e21302615e2f2845235b61730ec7a6a899563d3544c6409a282632a2098ac4689a283d131931461b309ad918fa48e8366ea0c4fd8d06c320cb160cf48d62ad8b603836c3561856c8d061e145c45588d24b63d6118a5651061c5513d83730ed065b01d561391a48f84a5f184264904d8a46b630836e207c18364187a89061a6b9071a1b0b66a190f1301eab17f044c4916c8d8428dd8360f15cc2b08c943b01c1ff1311a48263044c9246b63e3a2e18c2a71098b8266108cac06984ec05131c426612345185ba3b3650e263146a0d04e37240fcaf81389c68f918ba48454908e0c71162be5107e82324e4947742328c18b9e82b49026368206daa3644ec5040998415245d6cbc93248f43b1e8b8944d498e28a4fac4711863524710d774f45c6c7987b0e2e3992b181e1ec98118fc18a6014948c7b2766138461720c18252303d064c343d03d26da208da1ea61f071989))
(br 96
(br 130
(k 7 11 0x611e9bc49750cb020ca48f4746f178930ec60ca3a561248d0c7c1285a981586d940f85828e8511d2f0de1bead867c1b4ec143e30cf944741f23495b0763a530167c206e4920a461d83a536f08c2c0e88c14a77211a49583a532048c64118f84920c38493b1d055ba3)
(k 9 15 0x10c2e6b2320c1a3a1bcec0585c7c1ed6a607c74614903cb96f170920b0b9be1c49299bc7dad6c248f8462e1ac3a166083c5e0c2485c3d87140f9142e5b0231fdd43c114c8a1707446b61186b1705a9a19381e1383c5c35ad8750e170746118f41197b88b65ca98b66a1eae4a4530d05e6b018b8173bb9232701e5262a8ca61ad50718aa38728cd40b290174605e291c18a65b518176141e285b628b8492d9194e8d0435a98c21702c2e6f6b5b02c6103a48920f05b58ab07b08be283b119381c62858d62f07470e0c276a65b51dcdde78c228c1c6b0bb08d6a30bc1c381eb90a4c28301cec7c2885d8506b603f827607c1d18e8d603d18e20703d72c22ea601f4916d462fbb820b90eb9a34685b2f0ba8c53c14308c3c9c230b8de1ac8c2d6c0585c741f2285c5b03dac2c8e8e0c1e88d2407c8d242eb60786b0f175361df1bcea185061eb91d0512f231d45e6b87630f45d358b8230b831ac490b878511d2f615b1025b170c21ed6a601a0fd61723a1a761ac5c8c179048c2f1d0a61e0e8f3ebc55248610f5c8e86b231242e249022ea30ec601cc2926b0b80e28b08e817dd30918f9622ae04822e1843c3ed6a60b80cda2982e462903e860b938d8a61bba0683d1968291ec382e5c8d656171f124d681a3230821787034bc3b06d1838179f11811f28da86922f1743d2f17c51560f175b610d6359745e1c5e17ad835858d6465e1f50407f58ad6470f4603c2e3a075b4c56b231f8305))
(br 95
(k 9 15 0x1ac7d8a358f5744905cf544430be40ac190e041b1582f9496ba31245106d04934610357ba61098b892cd2ccc213176b2ac4128c99b28d0a22e7ac21245d5e262f95b02f16110d62e4f91761c438ba88a2031ab7217248986a0690617351321b99ba0b9d90606ba2bc4d26249acac6b098b87b0ec63e1244c1a899845c862e9642e8b8150b0b829ec1e28930991ac206c190661435924c0a468af13498690c7c22ac8138d218fb0a480a498146c5d09b0b580f1f229720a0680bb210c160524610158c8314584d5ac3fe0560c050aa182a8d1850d2415318c643b309b5c3d19186ad7a895e06145247a2620cf4d6e61d9060720f740d7451185741302e0e0413229821a834615d05170a2235d833dc50d43b11ae80513228275e288098f8148f5e0e041b098ac034508c1b3b1844ebc408d48e0dae8c269da0c830ac4c7c099a86c140b3d24d0645126ca7a356bc6b249ab0a88a20d924409d87a3b1b62e0ee916e21eb15841aabc1fe813540ff62ec898bad8e8c22e8c64690cec1da1aea48e6633d1f89)
(k 9 14 0x2096502b6260b838b235947b2518b6296b59232ec5dd988c7c760cb920d6d8a5cd18271f07c5bb9750d75d8120f142d5b1716c02c1e284e02c18fb586b1f1046b170f938271f131043e0b82c3f730746460d706b61482637472a518a3359682e263e04e8ee54d0c2be0e8c0ba9976434184d2703a4d1a084353086110b938bb36859060e8ee421d78b4248b876860e014ec0ba4f662e0505cd755118bada1f77063f120c5435137a48190700a3e1eb9c182311545841907491d10273231cd4c3d145850e530ac07491e8ee28b88330ac861491f126e4730186c3fe028b2731dc1817591242e1e248fb0e280e0f9cd841f30dce0c7417038561f07b083e414353a3104b907b086d1b0b40a064986d0f837305d5e0708d858c7c0f02c0717b1025630f6d53106066320c4a1290703621349c630a8641d25040c83892c25781407063e18d8506e605cb40f09492176361104172081c1dc83baf12841251b01f498d12482051b1993a3890d))))
(k 8 14 0x3a9a425218d6be1f0140e1f1043ebe1ca1c6b9525a302b6b050bed6c21f5b0e6320287d6c07ad4d42d724be6a19050f8320f463a3480a028a8320f461af20448d611e86b354582af8563e06ad6c210454496b050b47c0d585acae8c0d4542b6b050f8490796856516b615b2f04ef263054b579350c90411b5c94415b1f3bc1296c5e2dd18b63cafb5b09a8111d01dac643c359583a4a0bcac3cd1a0ad86b1ed38d620d19286b2b20adb18231d0b68346320a1e8321e814d4521b9f694b))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x300020c000000000000000000000000000, 0xe1010000000000000000000000000000) :=
(br 118
branch0
(br 115
branch11
(br 106
branch20
(br 100
branch27
(br 97
branch46
branch55)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch87 : ClosedState 0 238 (0x210020c100000000000000000000000000, 0x10e1010000000000000000000000000000) :=
(br 115
(br 99
(k 7 11 0x1441c5b451b821c668ac201252c32fd20a316c2072287301098fbaa4845b11cc211b12efa1f6f4900efa1f2517004914a4ea922e8b8d8211fcd9162e756309413884de1c0b9283cbb48c2711d4cc0716d8434bac1cb9362287cb669751308c2e2287cb3376d26cfc3f5b012f)
(br 95
(k 8 13 0x308852e4ba18da8a1cefa427396cac329858d2e133f26c7e2288afa319fb08e72d95862133f1f0fcb26f6a4d9ba331884c7c212c954ddb5bc0fc8594711952e6246998715913451061310b7acc2cd9b69b8d2e7084e2599144266135917150246a6d18c4c09218e61f90b288a090850d8411b9812421a98c4c7e6c430fc2141b69b91a712298c834361062612310c8423131fb30dc3e1cac6092141e48c2453b07c8a610fe0c3e8fe6c355521436f03b21114a226b205412a3ce2e0259aacc6679ba4212076837119d788514b318c847c04d59865c1c6d138634b838263e00803ce2ea20769755e89ba13638b37d0651004dd0c8457b8815711345ad)
(k 9 14 0x421b3980ba4296903f65296f01dd4131cce56590e4b180e36e8807210987310bb8084213348be6503bb948aa28d11d084c6de318841c63011f06921228a86581ddcde2a620a862dec605d16420aa28ea6f04d143e6203b1ac998aa69086b43109a0c28fa9084210c184eb45c7510da4211a60c275a8a22cac458518b05cd242867613ad61054a2188723b1bcc60f24311de0d141c1a4dc5f21a2b68ee55b48a86937106868b5a0c49277db054a257997079218a0d178c1ca424b68511720d16b4512bcab83c922838e821b085ec4618b0c2cb3b10c4ccb098ba280e3739c0eaa03d840e92ea2890ec245038e82151228a24561114620eee032e01da419484540eee08642733f0ac03909fbb80e4bb086503dd9ba864292de18506de418a8c95105df4490f0847c1c741d025976101f760bcbc1832cd8e89b513ebb85c861c18c0e431bc2e77c9dd211f0109)))
(br 121
(k 9 13 0x970872f0e4bb78ad24a88313b25c120ead9f1bca10737751043e0381203cba2cf86209368120e6ed2114c6660b84cc4170a481876997590468a3087d0c0f9183e61875b0439743cd8866ede16d2449512b4aa06ab63e924621943066eea2890451871424e451091821550448c11513725c26c86a32f0e04544ddbc5c04042837329009b81f9b490fc293721d25d4a718c2a6637988a228c38a26e022e1461c18c38823090d3cd861510c4153999a2cf8e62106642da0b839bb48682e1296c5d2da48022e3e6329c8aaf4181f170560c04340100e275e116b40e11250dc221b845bd5a1f8dc610788cd85e0c56b085c17455b970fb5a2b58455070659b1503ab60ca44bb081f17212ec2a43cbc18083eb0dd80f5e731f44a42e2123a02e2a66599bc2e28d68980a89c092ede0ba0cb60218c1715330c61f6f5685422274f360f906c21c60c268ae3348c3364da088a00ab66c415b09bb17180a88bc381e2b04c662b1f2b514ad1596638d6a2c195a11114a2022e46078fce92b026da8a12f367e36a2c190615abc7c6d452315a3f0712e098311550ad452309be1112b171d2f)
(br 100
(k 9 13 0x5c1789878d24f8d6566e388b9086e650be0c01c2e1ab206e172717f97d783703ac837833100e1fb0dc370fd9397d98ca65c1b987739868bc4a068c45f06388b22f771721c932c260dc0e1b8be9622261e044bc8205d045e261b8443c0d73ee23b9acacdc01258b90817a705cdc2b770899a12b8a582e179cddc05862c15978deb3370b8af370f3281c2532c1c165dcacdc713b8b90e4b1877290a8ea2920c54c4310d6521aca4e29636188bc17010c4d386359a21fb0bfc0d6ef066396522a42068d636418a81bd1e502a1a01cb1640893ec23e1010961ddaa0c3435948de8b0b983af2a58a44fb58ea4fb5a5e78bc4b2c82b772932c5436bc5912c0e5e188278d2f15134515e363581d8c6f1bc216b2b03ac99a2c8dcac57898882609d783978648dcadbc0e1a0695e263a9bc5205292ea77cd1b1d59a070d6be52c69605645b51bc6c4cb305e6b3bb0b983e410b2c07db0b980fb1363011f)
(br 88
(k 9 15 0x1c4ca01e0ecce61960c71172101ee6038982e730740e9acdcac371721c9630bec23083859af96a5f3741b0b985f6141849610dd7cda308291b5f05706cad643a220c1ce6149947707ec1c84128a42f830713154516c16eacbec2e602e03560b83d981d5b05c4b66195bc456b21d11ca08b0b98de11130ac071721631f0741dc3aca022e3a802110ddac760c1d0b83a008bddd988377358450db5949d445088455d6b0928a511142e3e0e3a27420896c03986841135876ca8a0fb0070d009645c1387e421651dd96610983a290eb7de085ac7735b083a2217db4771787444f300b5a281d1106110a8bb874045c178022f0e03d848a3ab7be08984150847717874de5b6122b683a23a21848ada111840634213b8ee020e88b285f658de17ab05e872464f183c77b345078397)
(br 90
(k 8 12 0xcb0e359bd0c43ab194826aa110e861157cca3586f56867642104b396a1071dc8a145acee4a19474d6b61cc6a3a14524b225771705cd6861245c875092865a15b06ede171d6850eec559945d421dc9432bb8bc580e2cb2a288759378922e6b433b6110c5b0b8dec6072183ec03a280777171856fbc4c1b8a13755750511b9161e34ca39a855474095461c6e2882251251d1711430c6995f461730846e469940ea21181d156407a17783)
(k 9 16 0x32823490ba1b082e0ea0ff43a485d0c4c070eeb21f6108a439b125bc871b8b82a3a1458c8315228c61522ac82e451f772110c64b18496f0ba1908c639524ee3e469951584770b9148706e61a2841c072290407a18301e07ad86e2e4361304650f830b69202e238d3290d840f0e35a09066103d0e7dd9be491d42e1bb5a08657710d062181d954403c18ad36efb24d7ca1f5ad0cdc218aa2c382b0b90eec2b01c5cc943dd1f21090824a2843e4b5a228c27307c4d6d240870d14a183114120d44c7d424a285143eb60f83e7350a280922a8584d91f5b491d08ab62280e609826a263e1a8518373051abe50389d08e8b8c6418551422b082e422f8422e128422e6a63131f0268a39c1d0bba587128486764e7282f420e1d88a1705d0c8d8403915ba7109376860cb30b81f87c8f04110b9666e4e438dc1f9a87f5a1723614304350938b87c10d46ad856cb315a104223727b3154306e17c93041e61df0937456a18ad0c1dd8c62dd090ce22843e5611a285cb6c205e84ab0b28a17a143837301f353258cc9090a958c91bd5ae21509831645c090aa287e8726c8330d985c45ad231453638a0db4710548b075a6e864201f04172d82e5b1f3504eb646a28a8110a958b22e0b92d6d8c0f9856c15830b66bca0b95b060e4385c4b5b63a1132f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch95 : ClosedState 0 238 (0x600020c100000000000000000000000000, 0x11e1010000000000000000000000000000) :=
(br 121
(br 95
(k 8 13 0x670982b067e205c4553489a88e51d56c4c713287d420d16d062a021067ee22889d3cd809d0a2815013480337065b04c0be4056c210681d8be52405445e1c0fb381609e6cfe0c8a3380584c08449700424fe0c2bdc409830b02a020ab6aa0876c80ada48b8e809ebdc514133884528b8938263e2e0485402cba84511f235144c10848af0b10d0966af457183014458ecb91a7145364029a8081301d78e8355781ac8fb3918272ac010330c58280a38d098c2c7107009d088113158b49284c602be9542d6c1190936162220c05ba0d43a01ac91b384c7c7486d59697d248926d23002922e8a02a26638121caa04c7c9707497514eeb1ff81f222adac8061f0d684598d05c2107150151bd)
(k 9 14 0x9712f7a01c8a098700ef605241f20c0d5a376a37b42176a30e5d8a307432e11aa30e53097513e1f83021a1e90fde93ebd107a28a5e8fb397a00ef4140e336f4a68b2e1080f3e0580e8a21530969051690bc38ea288b9a6f44fb482869f8cb723eb1700ea2550840705d387da4116a1e3a75117bd0308a1fa707ef410be8063e22cf8019082e2c3e45bd69675914536090ce4601de8f81330adaf684458f97a59976f12536090df7a091f124aa12b898cbd03a175006b2118f8074204aa25eaccbb78b8096e6896eb3164188b23138164091a4de8465e8ba02922e3e6882eb208c275e028275f1a11a0f4460a0c1127af031f6716ccd29076529200c1421659b0777a45b099c0a5f5160f440281df41745870ca61210396c5b2ac8c5b174559970836509b8365210710a90c1858525b20d9514492a83be906670168a118bdb8f848e8652caa80f9161d25d41247c045524be8e90e59002b7ab45144018063a02463e2e083279f450a7d6090c76e3ff51029450842f7c0702c0f6e0f925c0e63617d690d))
(br 115
(br 95
(k 9 12 0x843ba6d14455b4909c1613ad9e8635090cf42bf258c21a10039e2143072bc672109a2a8842608f85b518307402130b67ae20562c0444ebc7c0c9c49070b67a37115e610c14131f5b490066319d0c9fa5583e262141808ab3d5b5181b30ce0a1c4f49c4d135c44d670b044fa4204d55273d19e4d7125c9ace160d21624b2ef822518121b107c558fa880a33a19088d318999c2d9eb893d99a88a0e29602923d0712e8080271756d09c131f490e2e12e8e9edd8020047d247119ce2ba7a10f0426010f46e4d710143e4d21b3ac9a801098f90600ae9b8710b044ee8b6200c869b4504c012c84d9c7d242187f04c1133944ddb711343e43673d8123084265d84dc40509d5994716e8018d13630a3065d99c634689c5cb816e5d44749763014ca630120cb63d22d0602e23e844a283234c61bb8c589d096650982c6263e16dc4b3108159c118859c83711441608e2c160a1477c0a426a0202c5fa21630518375974361)
(br 99
(k 7 10 0x2281df47109d096c1f03e525bcbf48118fdd80a1f35026034508c7ca41f5098d2ec2ea925087c46146ac277d0844f425b84c7cd41261d8c04e1e2e5c6300d0b08b80b02dd6c44188483df0304283df38ba9483e02dd40b25976169)
(k 9 14 0x278d0380e135bc5834d590f1676863e87a2103a0e84109d84c87b735144161461c46dbacc587a8320d44b60b9284e858474750e9dc085068776c20e9dcd410d25bd642ed0dd4351da10108443591848a9217671a1c1e881850c8426930e0980e4383a17500e923d0bb83d12ec0f424a3a3089c21a2c1841a8926841ddc0a9149d0607394458320c1fa431928160712bad8985a4a4130262a22d0b896e6a74a5c418895e463ea108a0ab8ac8225d918f95f43020862c3e459763f6e02c7b42e26a3a10e04b7098870616c135ba498cb3022aedcd48c7c1d0b7b2ea38c08bb02909ad08088603d082602d0a280e131f086b21f12fd2590544309aca2976431f496f0812110e0f44d15d90c923e5d883430840e61c1ddaa8420738a4d0ba81f4900738a0d447149a18110671a13d1d1420e05043420a90d651405098fbb92e058840f42039c59b161a9b80a131f20c4190d08e213154ba2b494818055795e05431f0928a7d12449811f77021e94bc58071093e7a4e0b4d01c5de53c427b2611f2051ae9456900eee2182303350b8ba119abb8f808d20fb08018dc84459167cf5a407772908c525b80c0e3e0a5a537649b22d44b6028f853c5b08b842059a80b10beb0b4851077743590070322f4564d12908b6114c39665c9a018070240881af491e9485baf15e271a05e882dc0d79640c8cd1611f1d67)))
(br 106
(k 9 15 0x4501c06ce01fe8bbb1d903c203fc8a4b2e205c5c23b86a619b250913420e05f4125870c4a20d84ca078151136a249459718422906c2a30208d446a3281d85f4261c4188883bb2321cc2125781c2048ebc0d9c7c4191474454196c8caf1c43e2e5b3530409cf83823450645183046518d451d8722d865c8700c747115e3a06460062e6b8b0f9a92e1f6167590d412a0eec773511a8a5b16c777d26ceea307032e18c2c18546360cca0844a469940f07023501d85f424673785c08e065dad64070743b8ce5b81d90d4748c0c6301984247c0403cb8b620e5eec25008b84a5598c7c748c17064b6388bbe86e1f61c022f56348581d0045c8c7cd41f45d8c46c187d438bc5cb8770021d8b177d348487d852c22f06ac3e92925d4235160431eb8b851810a24ac619d0702250177102038eb38c61d171d43a8a930e5799c8733a28ea1dabd06671d5501c034533a48519710e018d0040cc1038058c1d234653b61978b01d46d5cb80e068a2eb20060c5388c95d49200e0c7433a0e04c633a0c05dc59075245c7c8322828c184c391a04839284503cf88a51871446745375914c3e0763690d)
(br 94
(br 95
(k 8 13 0x4380b03cb8cd554d1d13426a4886a20eee20c26579749a063a2180883af0063a59098f93413971ba0287036603f5e9713384035d174f4af235a257818f8069a46cbc08e84d5d084bb37605750c040f9b29a063ba1ac918492a806463893a68138d38826918dd64051b8081c5802918091a263e014230b5902e372102837030b0143351c4418e964263e05b87831d22e340f2e0430641a1c8b0f91ae80a0b350103e4628bb9165137594361)
(br 81
(k 8 12 0x28914612108a4daf0b1347c598f8a2b326cee6b2306a2c1996350f8461d8761a3a02b58580d0b0f83591c0a2c187e4132284e0e86e23810b4d710840a09d075e294504e83231f08c29693b8e23a9a06358d6520d0520d5127cef609bc595e8345971acee694d2cc9a3e0e03fe3bc7ca48c4fa2d44b60288477370e10996a70d0430608df47b16c22e1461c21059a8fa3d21e043410a8810a0e1df66d3ec2d208c11c3e589f7da729016219b22c3e4645944dd8408b3f0efa5120cc26e2896c0ff9482102914a4b70e4702d61854403f6fa81234508c28d9c19847c0fa499e9751077743)
(k 9 15 0x2bc1201a195e092bdba03430ff8f9369713e0e8d25d0c261cf31064397810248a689022597234244ba28c2030543837d1d292749f8437d2508a5d4318507a2af04c08fbb84220f44868a0295e8a6881e5c30cda049fa73b9d241c0c3a1be821a8cd8c2513ebb8358d20f4405015755e86463ed60f9167e0f915441f4bbe816453a502a30e25c127e451e81204a287a9a4e0491a8b0626a5c120f3e08b060705c09824bc1f49b82725c120e8aa6d2026340e1a8350b9b430b61243170131a8303bb86a038491a810246afa86d606b1a6c818b3dd43230b81a91c681c30c6a1b580fd0032307eae8066a09771f01051870104a1f0117014e8c190df44d148098703808fbb8971b94c1c8d12f16450729690d2342d85a0f446105cc2a2359b848d13885a68e26b0692e0bf52e13028a038578bec0707a220f4441e887e40b30a1c1e5c21c9d06109c42c5f601794050b0fc821028592ec20e12fa20f4417f82ebc0509081af03083810311b304c9a3042f44272bc4e34af0f574526889b3f1e96ebe040c8c1a346cc0713611f1d)))
(br 95
(k 8 12 0x4d712844c0a824ec08c548411d0a6b89160502ae34227020140c121a0dc6111bbac8c9514588a0a7a375b23a0f88a7d77f30d4c20f91ae9660d30a880697ef64ba8707c8d2d245c070bb09b89180a1a23413712306a28a82a71018e2c3421c40f020fe04150d30908dd0d0509831343e0a8a30e0f47f6620e8412a23b022cc0b820742e0a38d99387a138287c4cd44912cfc4d829245c871c471a1048ea8b0ad9561db0812594ff74845b1fc1892248b80e1a82435ab1eb0a0c172151870fc7a1f01fee21a82c840b16567161f61164da59814f4090a9fc1918713d176e242833044240817e8da1fb15bb832309b81213760c3483108d70504845b43d51613743)
(k 9 16 0x42ca09b18c23a893026b2141a181310814d420dde043a2a0284d8c1735a1d58ca4505c4a3bc18a8dd0509b1830885bd242e6b437d0d48d151ba0a1363054c65b16d25d52c0b96c0b8516549bb1241c6f3a85d850fbc1d3b8256f0e8b8c2175b1bcbb7543c10c207e49e34c6071d42e37039568b0bb0a18288d32cd83716d466d0c512edf45b1491b03363a288b9021448b1a657d77839701422cb8149c4582d0c0ac2115946f3a9ad02614321094b66b00b9710a888a47020de04a443618301c8114c180721b08778114c1cb84e21b082e610701c6114a1c1828d6772289b0a8e9dc2330b5c19026118524616b43217d0910cde173b87729052d6251840a2c30e930210985ad0cec4196e044e5c0ee1d0c26d0e1d443703b9f43496f08c6f871700a0719049875117064068a14514519783770d59014b6430384c8d02aec234383106466101d063089803fd256cd474099a8b6462e04c0e83b330bba5823830910c4e073084351012060b061a3e22dc4712504ee2b64302635c1f290c0b87e48616c753426e21d40c5b074064e2dc590dc4388ea5c07077646218250616d244951870e29783018e82671b300343211160a2671394e24310c0e0c8e040189ae24e0f83a4e26599543a2ec0c711d3b8b90c84d43a9dcd6763a9024d1d7101c647535a1876715d8e2860ff0c1538c08e811eb9b2153f810fc75dcd7065235886118ddacef0235ba8653503fca0b838991609711d61a1))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch106 : ClosedState 0 238 (0x1200020c100000000000000000000000000, 0x51e1010000000000000000000000000000) :=
(br 121
(br 137
(k 7 12 0x2c3e01a880e039b5167c4525c120542109e9037dbd009756d0241c211387cbb4b81443424b884240cdc3687c3703fe7d6d43672046e0a81ef65c1b948372f46e2a5231a10850c3e8dca3d2431f03591f4a287144cb0ca2cf886198a852063e83852cb02a0a16028cb69b868a2055461c0b05c7c6d45bd2f)
(br 143
(k 8 11 0x1d629c0ef4a7438681a5ea5d42b25e09fb0e2182403a117de821c3cb812a12fe30104eaa6491804a5e1c9e6c43508192e0925c86624b8a286b2a1073729d422f5be5c00e6e5c123a0e90c12150d0b34250856230ee48a824bce4bd0ac215107166e3592bc2b11b8f44d708ce574123a06139361de3043df049be48c5993e5c6a2023e0c5426e28de88628cbb780980c65c90f9702cc90f0917a012e91872563e3a0a8979b1d07456094bf081509012f11)
(k 9 15 0xdd7a590070fbd310ca0237003d10082ab20b7b2e029c21bac8183fbd0046e3277d677a16621b86a1897150188a02228870111af42d444bcd94297bd1104421003367ebd650235e879665c19a1050235e9cc235e8deccc50c010dc51bd03a108c0137090b55750243e450888a659f08a1600b6816b6462281433a28ce031f01c8a1197064243c4504859c86f008441100b38675ed78b7a25d38c02220609813af6891a0f5d03051f006c91110e0207e5b4151f7440c140788b2cb802008bb29031f2f4722203c0c11731b4224209d9a7e37cf0b0fc0a43cfc0c0f1165099b072110441101b7b286d2ccde07a25905970433605422e61600423361937c2933d7884e6161e12aa3a0a80e518707c8a551c8e8b30122fb59818f82fb0662603b3112301c11970491423288f8752c84c022fba1bd0139704a8444012bc0c011893e40117b5e090302446347e6cbd02a5b1ccb8463e45b30ea468e8191ab2a11bc072e00633df40be8e41319804fc566c147d19f367e2f4019b3f10aa8232e0e80400802aa7f7a12088e515943a8054e879b1763b55388e8da11046bc33154509b3696c75c40bdc9d9710add82a11055448404240a80dc42f6edc4231501a10b2f)))
(br 100
(br 138
(k 8 13 0x1a0101878022c9baf42c0b29c0c370102a1a011bc0c0f8642a021385b410fd99bc0c14010356e03054048c31009baf42d55d4313983f9b12d7ade2a6102359af136465da58a818021507f76011375eb2369361381eceec540c140043462e61d40f440dc6d2da581ba822918dc0d66bc23044dc231bac87100918469b376d08c753649b8101553f12d6c542cbc6885a7c059bac8208a92ca44109b0f05a0d38166eb2064f80aac859b80b581a1f8848a15035840400d9ca473011f06f03150239b450645404b30d3109da20049c422a26c9d140380cd79a22809581f0a914040287c9c814503235900481004067e2a36845028a80c8c152b592f77)
(br 144
(k 8 12 0x258ce4b164bc0ba58dca31ac5c8c05745b87877312103d01a3b35104c230114617134b1100ab7191dc8d2f2c89a283bdbb988a323586b1701ff5da3232ccdcb722873b70d77011dc0087b9add641f25b92ccd2cc1f7606018d6ce5203c0c6b01b3ac8065dd98372b2106ebd59b731d10965d8ac443ba2a8c220e263a80f961a1aca4089789b385dc09781e2df984b5e87dd97a0eea3cc571a5983867230f5903af)
(k 9 14 0x5aa87a2e1bb58462da5d186e0c85df5dc371d66ed6149448d409acdc26eeb25186eee17058a7173bac8682e0e6ea6b010d617012307f82e80b58de17405ac5cdc750bde9882107f4b32f994650b9dc872c08cd85c4110544225bb31c8993ec10e58ee3782807591713058bf4131667b46084dddcca16d2c6d370dcf42c3f60bb0137770b80257aecdcaf00a58593600bb8b22e264e5e0ca0681e0b4ba33b80b9805b9808ee636e0156e5189616e61a358734683daca59cb700f6b34dbac807ed99c14a40c771dc856e63a22348d69335add429d7bd2d246bb80ed6b214406ee29c23030f05b58cb038a7130f6b2967006b26586416d201ca46919a30d2340b51ec83719a119ff99c52c71bd037519e11af4efc205b89b2ce06b212ddc6f0f1bc960e4ee1fd0303c68997d78d66904ddc03bb8237715b59486921098b614b580ba22eb4a58650ac1416d61d253360b6908ddd640c19058b3512cc85dc2132c4b0b733340ed3461a0260505918ddac233852e8ccb06b8d40cd86564cb31770101fd002ef965781442060283c053b9034766264fb2bc46b2c05cc73cf33c8477130fd87989816e35e8d272f1545)))
(br 115
(br 95
(k 7 11 0x25c774300a2a37f31c4f40050c2d6c006275e3e4d00d0c22a8814ee2b021dc047a03e0bd92e8080205059f8a2e12e9edd80580a6826011f006017701202167e04c440a0b3d8123135424bb78162225c4d2c3284d0b0bb8d0805b8996ec247102c2e0509430161)
(br 99
(k 5 6 0x4b87c252305125976125c7d370252e7e366849f1bcbba87d976169)
(br 96
(k 8 14 0x797616206ec0f44e625c1c05108fbb6061360b0502aaa420702d2015b4a1348380581037705161170a2c2119847c409198685dc0402d461c0181c237628db878220466d94ee03aece217421dcfc7a5b14202b7250140611144078c8fdbc09180b511281f19416a30261928da1b61f767103015a181013f9b094071e9026d0b51007a27300f02c3a13f014463eaa146044a019c402073f77290cb76054b9dc2e110a2e63b85e36dd8402c0294adf5c8c0394aac081e173d1b40b715b391d)
(k 9 15 0x2e770f934774301e0b4d1d00ff0945c07fbb8085d4d508e91976650f9341f87e9a168602d34861342ccb42ea26987423a69084865088407b31f0fd341f9d2a36a074577290544d5d09a0eb25b81cde2e4f801ec4b25b550b4d7503c171f05b550b4d0440f423a720019b0f1d014239b5900b23078e9c87726da4840a7486211acbb88174cdb48a948515d8e85c4096c0287a5b0fbbaf1d2c9182e0b7a2110f05c1c74e42102948f811058e80b9df64043d2d8b6013b81417023a4615e03828788462711d390dc1e0d3b6c1d10b08ad222bb83f0f3442eef3c288fd940fc8bb736d277069d1df0b21344dd150529a100a7f903859811bc5c04210280a31152c80b02e8ba87e4da28463f057729430304385ba85c237701c0602e224a463b765b84a16636dc741b9445cee02c21883155753cd0e64838b81d81ac84c0187dd83d0f0585e1c17071d3901c43026b22a0a1287f95da1886d1310b0622844d310bb102c6e6dc312aaba800f6c0505dd804fc28b68f4d13f55c33440e4a3a0b2fa0a086b2068a0700d82010ab420e7eee0a80ce307692997))))
(br 106
(br 93
(k 7 12 0x164e40a3983cb25125e9e7c4d02804dc059b895d44d025cc32cb93564091f1d08ab20dc872c51258da51370b690043a18812049447c042115cb25c2364884a28a0e8c47ecc21c02a302159449440805447d4b3f6f770059f0ea36ac4680af87d1cac8f4d20e2c97c6e0ad64d2a22c9c802c6d587abe3e8e41f265c87008743d34a884856144c494b2691f17)
(br 99
(k 6 9 0xf8172e0580bbb01fe024a0243e3a3d1700f8e9ee6a1c8d0b6121fabbba3230e68d0901e2e7301098021d2ed1a0043e8c7d69759761)
(k 9 15 0x4d1b869453447c9a3483ed626d197fe1ca31ac2e6e5180b32a282e3ed70e720b646d61f2680fd108e8c1701e8c7ca34d390300c23308e40e118af0f059c81b586117d80c0f4600c8c0781c599181b59c85169611f0030f391a2466100d4e8739a34d6701cce34a8e1c22b488d51269168d8413188c9a717334cea701f1a6587a33997194176ec8c2e839c9847cbb30816729a00e0faf3915f7601f5f76460222b0387d79c8f80787eec8c050ec62165d81fbbaf0f394d03007018782ebc0700b9c87d7818f80e07c68812315e1e72069ace1e8943f1e894058380eceec9b5180ebb33878ceb228d1422cd81605994548b46fa3b81cca5885a8c3c08be3785e3418aed4436e6df4568acac228cf4329891a0a9161c3f0ca32ecce1e51c3c0832a8e1c546d4d90f468ab2732e519c2250f28c6505a8c38e112e699cab03f560a03f9a4a6b07cf43eec0f6ecce1e0797667191f1f4a2116c41f22b5d1c3c09189b05165bb873b398be0f0bc6b08118282c9b0f0161f23085f40fdd99d0e1f470203e8cf41f07ce50199c3d740f9cc3f84650583e1dace424741f01d0b0701cb805a08486b51849472f0e4b82404a5e8c094ba8c38e83e032341d0397b38100cab2f99c063e0163aa3175dcc45d2c81a68547528cea4389476eccb03bca030b819737c8a16dac81a3410ead602dd8d6511f48b465b818732c55dd914ab05078c80c7c248c1aca2ee6217cc47c9a2f87d289891594458d9732c0bd597c170f8d096101)))
(br 94
(br 108
(k 8 14 0x1752e7100b9db998869960708a23770310efa1bd980a2d9f42c22d196e1c8dac02bb8052726c8416d21b82e461b914d20bcd08e0410cd82cdf1dd16cdf5ad8422b4996173b02e77cb058386ac8b31f175020174596b2061f41c05914392290937447d5903a3134b3051a28221df416621d1817d39072829b3657b448a1740ce48c2c39a28b2452b07c0a185647309966c3b28afaeed6520591a0b6b1668220934130505918819b22824730b87a31ac289e9ac8c1ba1c2c342f611701)
(br 96
(k 6 10 0x160e5232c1c9702c6808c39b0c98430e19f41e1600a17618d010be1e220648c0507c7a5f0f393081ec3be83c2dac0f0840a0f0b071d)
(k 9 15 0xe05034108bed845187e5b4223983f2398841f9290ee4214b98621f9596b1750235a05646b518840a5207a20e5ac3d0587811358583c7405b5949c41a4a45e271a046d651846d672b226cb61c33646db1ac5f60b390f1d0303cd203cc951b4948e44c2f075ad46033bd983d78438e8084451e581e5f6101a29a317842451d0b0163a23a2518bc611d07444a318474063406e481a296905e69c922bb808d98a42f0b9ce48ee6945130dc7d078e8583cb85d01185ac2f0e4c23a22348171d1108cb36110e1e0b82f0e46725989b0c879c846c23a07ec11879dcbe2ff042ef961197d84a5af44cb0e4384bc46bc4c01088bcd22e88ad6eec31a1c8d63bae91423663241d11b305ce44c1c810096468ae81e5108d78aa5102c08e85d012c86b1eae8b7023a4605c1715f66d646b2078111196c3ecc2e3a721b23a1e3b8e4846974828d76652063e0458407ecd751a174e5026c94e883d0887eec3d0f9cd7818af072299b59e8818286e2304406aa053a2061e344a430b69d986220134439591481cd8583a0115eb2046ec46579c8e818578e9640c1473388c22304407023f2d8e8c2019cac85978375d07c393082cbe03f677638744e40c3c74412e861056419b030f1042f4468878a740a085d7948aa059b866e885803419f290746ec2018c25f13652af030f0ba5b5517caa6e1672b2d61ac0e03210d63a161ac061e7a008036632cd10b6b019480e1a82308da160c20bb15f01074525903230c23a2346165ac2ff056d62c8bc3e0f962f8be02009645f2b6b610b2461886b9bd13446bcb592903774d)))
(br 88
(br 93
(k 7 9 0x3d0542cbc031709a2a2c818da26ac80d191836eb9e92e1ca187ca22e108512f97698709a5226ba8da5e1700f2e2169371cc07211a24211405cc7c2edbecc22b7b9a18a2328a9462c8fd448a02219668a0f2e00eaa42066d40ebea34d77)
(br 79
(k 9 14 0x864d0b10c394d3709401e4d973f0100c3f012307e9a6eaaea1bcbb031f0041f688182d3413003877601e8842ca1084a9a17421bf0c020730c71e1e89ca0212b8c1c2c3f65971d1940b391a216130461d0b2102c130f19484e6840ab44216587023b321c46421672863984c430b0399f2165452847dac153592f0e4bcf80e4be08077545376908d0e0382ce46f1645487010f4b2732e1ac593cdd22a6b0b870f45985885ace50c0e819ac6b431f1046d05494b2462cc8cf5368c26b68b30759358c217c1d3436e1964d26e1381ca23e3489c560304ce604c54adac3e34a8a2e68231f228e2a2349b4dc22da9b4d656134ac215107eb2852e026b286976f043a259031666e599084328daa28a886210f874a19945487590f88515adf426b68fca14b9341f26d19bd64a16b0177)
(k 9 16 0xd6519ac320ba1c386d753585cdc4d1747ddca30584e4d3710ddc373d2f1dc173be18f4a33bb583e0f618f5346f08802118d03cb8e8226b044bc2d8e8bc2696d552e1d178587a2e1352e7eee2182e45218aa85ac042e85b1eaea687a5ba1030f4444d96cea5d3b82e85ac77388ee7e2e9e978b65d00c2d858bd46775d4d1c4541e84d5b0b1d00c210b6b0f4d62e1ac85de847546cb8d6178585d6b174301bb23086ee10c9b462293486ee765192e4d114875115a1bbb782cc1621877d1ba1843211f08c6e4dbba2b5816771368c26a5dbc55a28589b4637bbb6812cb85897251ed1888ca08cbe1e771f2acee3eb28421742d63a1087c5f4d0ca173bb78450c0dceedade0e88cb978d67717c5fa3011c6d9d58a2beee3e28c2b1bbbafa68be8d32cb82edc4742c55cdbb85c1d65a1087219b21c46161b86f43aca88ba180b086b0ba0e2e6e00e3e9702a469b461143e321308aa165216b8728c11ae8ba15873d0160f03d361d6cbc4b89aba7a1778ce22289abaa30759285ac71038ac079666d466bcd1c4b21340d6c716b23e101eda13575460e0c21e3e04c3c210ba16b871d39)))
(br 93
(k 8 13 0x13486e628ac89a59029b89a186172e05a6b98123e3a268118dc2dcd0c0b1081424b31cc074d5d81d553b0b152f07a96370f5441d970146e1ea88490e370f5450c04eb8f8b80bb2b98a2b21f978e6398ec55141857ccae637945665c59054bd34251447e5e12228e6a2047760a123eee208a2457303f026d00b4d0f914df2029560564228123fae398bdb43fe46058e6de3987f0c2f0247e04741f2682573970bc552c4d195147d05544bc51014247c151f5141cc65143e97515977a3)
(br 142
(k 7 10 0xca0585dc68471430262fd19dc7c0f2f9c534711cd946505979dc0f475445e852c28c457c1bc3e8c45770bc69ca3b0e94376ca288768d1341740a88168b0f46872e0be346b1ae6d94711f5ac712f0b3b89609e6dac6e194947aa22e0eefa0bcfb282f6ecd82c2e864205d0c5ea11be43bb17c69760f0be34cbba0a00b1a2fbb8de1d17879709)
(br 79
(k 8 12 0x2c83e1ac15650c1bec8ba71058e83b65ac975ac4d08ad7366c84d456bcb77a100a65a10191da1774b0ca0f43a85d4a1775180732e583b65a3153840561c76730bc3284063b0ac08e80b0174376ea0170246139149b0f46872e0152eea4b80a07f760a320de1c71a10bc3064970ac39760c8fc147c0b0a866860474811bd1a191f2043a19a17725c21856061c0bf42a0acbc3a29863d1fa309)
(k 9 15 0x5b2f146963e01c540b4b0ba3e069a1ba1c0b0b62b0e372f43146820df46870f2e082aaa39710542129f14451090055b416b08a219b03cf482329ca430b510979b7d288640a85a184d1c392e0928c7a379ca16a23e8caa325c2d44261c9b0c92e033885d08e83a044747c594d1650c01a6822370dcf4714532c169a438756c548702cdd0cbc208870f7601a3486272f670210c14161f96c1f2d84aa80fada58be0a39a842c7428474947a2e7728412388a90c2f9c45417433d2f2ace2029b9564345087ba731f2db58712f0f80b17a8d2c069a0541e9ac5f96ac2f0e85ceee26c83eba0742439d40bc3c68508eba81cb83d0287101d08587a2e3a0280a3eee21df43e0fadd18053f02c0a7a5e0651b0e05814dc0b5b234063ed612359665e178589a048f8141746166a27a04b58ba1dd88d052cc0a3e4d02d0c210288a4d771ac3a17420fcb6aa77518ef967290c067290e87467280c742e5c770583e772842c8d0187dd8ee1103f36cb1f42dac84a33bb2ce52180c2e5c450f88b623f03f563243a842c142445024ba3e0f915dd4651e586e4517465a85c455342c048aa2a167e598142fe5d1812450b3d2f8123))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch129 : ClosedState 0 238 (0x200020c100000000000000000000000000, 0x151e1010000000000000000000000000000) :=
(br 138
(br 115
(k 9 15 0x2ccb8da0a81d94971b5742c020bfc084e72d9415e8821039ce585ac9884a2d8e221a1164290f331b01c0b07dbcb84e330cc42be6500eb297148598805908cc6cb797002b71f32879d89b4a42cc555d40442dc4008456f360aadd420a308bf6e1f2e2c87c0fc68d146cd8657cb72dc9b11e50fe822c21e078015b8787d54165b4ecc311077ca020bb03ca71b79b0b670f43e5087e4c35a93668b78d8de72be2d8440386d6ebaaa042736e119b6508c5b392dc4622b44fc23362d744392d839592d8bfceabaaa16623a1886a6119b396e360e26225c624e18859db692e3115064166598416ce71cb83948c20f4ea4e65016ea1b42d74cc6d2da4085b43f3483cb8216967084210421f93fb5085b421159d27e69073100eda3690842450a9186610b6862610c4cc1cad649716e3ece1f8b2360ff0ca4c47430ac81b5748c7cb2ce0ec4252108d8272fa28842c938f8be7e46620ec1c0db290d080bb8420701c7ae2088059c070c7ac7b660e9620202216763d71004b50ca0362764210d64221d884059cd40b1082a8085b8822010fddc166207445597717ce2160e8891a0d42d0c059c8c01339363f12c02461669004592b77610ee050586ade3482cee050708c561940b367671155902aba3781c22157531332f)
(br 106
(br 93
(k 7 11 0x338057c3717c17030e1f19c0a0185995645f082230b252bc4a1ed3b786f5f0ecceb21f1d551642cb3c38409666e1c96de1650222b6c390e96ea46a04ca1961c3c32c399d643e3a922f9946f0026f9b253108cce1fb457d163eee01d541e0b0548a674969)
(k 9 16 0xa70b0f494518d26e1cc38c833750830f46b6620b6470e08b0ebe651b094b628d7d158430c682c0e53a1d94e65c349accc7228c8c1142cccdebc235b0f5021b2047a66519cd38180769364209e8e69c3987a3068af8dc38830221d24e21081842031f0386e1672d6ce2f994050581b455f125961c610842ce55f176e51b1cb2878159d9c5643e0606c45615f1c42c7103836615f06c9b11c0876710553b039b390b5915e195f08406161e032bbca308381b5d031f671dc031f0947abe0c974b2970b114ce19515640332ae8d84beb8ba1db388b9725cd1eafb08ca15859b4710428a5d87491e8161c42d9d64e4c4740f918235b59234322503c03bcabe0323308fae8a30fc8d6be3591603a34104abf0e3b9ac7cd40300f0f460d8d5ad659c12af9942f9a81665870f0b6ea0db584687a34110e0346a2855665c0b02c741faf87ddc0ba304a160bfdca1185af85b751081edd8eae9bc0c0b1e885946c129254610895dd7d84c41916cd45b5906a0a9f24b78192d988be05a08b6255d8f9a855d4059a80b354106415864dca66a3e1bacb58190a98bb9980825350d47c51879041aa483e3a0644a5b35a32307abe71611045d9a8f9dccc0403c442c0887af8be2f8e80f5fa32303cd2c32e02b460f0d47a3ebe2087cd2662087cd287651b4b))
(br 100
(br 95
(k 8 13 0x37b28076f8155482b26f8146f39208a80b5b19c415b0119c440b08206b22d857e62b4f361640fe49b2f9b5d42c5438af8b23e1b6ec2b590db76ea710b03af0e102c921ff03590034905ae85d49059a80b3918356719d5e061e88801089a84e5f164acce338081829a43697ce25901c34071d40703cf15af1b5145900b3859b8d95d05f5d22b86bcaf0d75005994495ff3af5d16dd4af37868a88d0aa2882b602960d41a022c82a01d7c072b5903af26c01110384246884af0ae7cd81802968a00ff089a8080607596777)
(k 9 16 0xd22a095d41f7734b68729f07ddc0459bd10f5f058be2b1f536b14cee6f1a4ee0e153101c0642c8207b0cba92721a416834e01ebc3d3a504d67c3a4d43c410b530923eeed6ce1a5740ac536b211b06cd27717c3e0b6b67d11d20b6b1a417f82c53e96b67351ac6b3a4168269a715031dc69059dc5477124d27a396d09477296b0dc1581c65dcc43d3b8ee0e248dc07092528aee208718587fcde04a702cdce5ad9c6933472d62d807ff44a59cea462a867029941682d60ce83023d69a72bcea5780e214533b48167102d9cb301d9a17d6d66e0d652929b0ae9c1f2f856712707c1ebc23249b22ac0b5b3bb81ac8e90a525d41f77174de29209cc5d2bca47dac3d3a8a5a4490adace908ad65b754105daf752ec42363e2bc54e27514b481a58292dcf82d8f9a81ee6149eab6b2461767c1104464dc354fa4b78822d86c323e0928a5b07d846372981611a4ad8d9898625364e692960c84a05ada08028c96c1f63e02d6dccd4328b616622aea0ce5b35410826a24accf8339aef8b25d1b07c675919d042c590acce3e0a6e38cda3e0583d041f0782cd42aa6d6128549b0c8d6be65350d435671166a32731f0364a190a9881a8cc58322a1192423019ae6c672945597701193be4fb28b20a01cdc2c2f814cd0b6d29c52061b83ba814cf873294b6f00fff301ca496ea92248641604f3f4e052ce4e0b376d0dd4e062a8496d9f02cdc1c6d09c49079f4b6909cca0f86e620462b191fc9bde62959010ac02313487c0c37158be7e491247cd2962f8ac92310f832496907770d))
(br 94
(br 85
(k 9 14 0xd2183fc2ccd96c971650ca4411747cb207d752e59290ff8be4307f9192e5b0471a0842d0e6e1c018f821e5398524daea5cc43e160657c03e48c7a618d0bb043763662ba061e3a20405a180a81032302c92c2ba590d92303046873d8d049232706e421677c0ff2e9185a19a978426117c86167306b0e0506421290a65c03350b4104e07b3308f8be030f0d43bcd436294910d061c2137596b0c42f8d05d1a978424559230308ac2250b20a3f06a5e224523204d61a82245614937c2245cb215f0c2622f07046062f81c1fe17c618d042920646ba3eee0426a060c2924216c7359230b4323449298420587433640c4382892cb211eaf8219b10d043a2f8b20640a1d0c8c731884e82a6176220816b3309047b0e1d0428d5f05e6a5903238b08c523690c6c1e2f08d040597104e61a02d0c438708ddd6514410bddc971d11a3)
(k 9 16 0x7317c3c3d69a3024ae8fbb80b41a30f43d371748aeed20e0431f5d3bc2107fc6f448c9f0f4dda4408f84e2169770ee62208f4d26a0e487468c0ce12e83e6920b8401bbaef88840b0389b3ba494c83e22094c973403885dca657a5d060407058410fa483e45a085f880f97e6c3c45a08590e9f492139027699f3d6b0867a1ed18ee30d188630d19e8cb438114e7a30bb87a0297ce68db4eca33b82c69519dd841c3448646520a60441149eb49b22953d185208d0e05dc0c77308326102cd15f218dc389269439dca47701c873b00c164282109bc081e4902e9c38858420597e6d261c0b109b9cb5ac8a33110d6405d19dc642105a3427059d94e861a69ca629a9cee8db40fbb80592989668c016764be5c59156477291dc65a41c34249dd844de88d19b710b0be0db0878c210cd8be1f460a524aa4db5c426e28c97342c108be8b462fb09ae30e6859db689b0b30c4a3d310161f908cc2be1e22248610aa7217a2b21852419a393b49610e4857c10f29c437d1087d1389cac85cd8420842f44be1e0daccc2124f442723ed612584611f071755e1e8360d9490e88521c8a407c8ec4236ba62344a55e16d022da049c8c39212cc29493d5d1f0ec0ba179a3d3b1b15e3b0b038e24272b2063a016b302350ba3a2facb085d1d174723897c86c2b2da184740ee928ac2b20e174c423308c20b811d11010ec9ab88014f48d02709cae8e8211248d547a1754646433508c042aa16763d1d3959032f))
(br 88
(k 9 17 0x1a41e77002110f3bc68eee20641b6f6d5a836221bc23298a844fe8c00844fc0086c4515dd7c2d8a87a17a8d0404770947445945f06408805d4940092a196d542b870561288e68de1286cec021288aa8e4745f052be43a3530aa0c96e8c5e2a4b97c2f51875c438979be5da34301230b064860a85e2210ca62aad8b63a2f0b3b80801d180b011740c756c750bb460287764623432be15b280c5f32cb8250cba83d031d51d08547500ddc0102dbc074686522f9940fea186951b6804436fe517cca430b11486061a0a803420bfc0de5046ea1d0b5f13e1d3b808ee22ca159146f0ead818ee12b7844290303e3da301431b270065205347625d28c921b6a00947621b068e5b4010d8884939194061cb6844745e03595dcac0d3b822be65451a40d7706dc406b78a677cb5f06c1aca329c4115f0b250aade00d7cca14c72bedf46690030e439c8024692039491b08af802871194f7c1cb780ff0108b885a19082f4303a163a8163aaa4f87524668f67da40aaf90e8c491284934aea5c5d38ad6846415927345995f5a1bb9486f491793e37690bea746124a4458bfd46b5190049458917345e86ee1a0583d5fa3390702c8a2842d6c0f68c10965246e519eb7da866a48e8b65e4394c536fa30ba5225776d2d45e11a487a9f1740f91ada4d18924503eda4aee021244aee08c04a33d128e8bc457ca3248ee56125a5145f348be2b7725071bc232f166022e9bc0187270383d6d124040e115f14c23df08ca6e2174669022be0b22f6d6f089382bb31c57c2f4907774361)
(k 9 15 0xd4369a828dc0165c3f2161942c5328c8c0d043b868b64303590b60f40b0e02918dd0cd423068d43743032f006248650c144514d6c2e840b5180cb21180c25ad9a978ca178ec4a01fe4575178748c2e85c40303a6b9f1ac22eeca058a11b06b2928230fa483f43cda7d941106c07be16860588a06034d52e1b8d8771ae5c1bcae601ac8bd7c178e6361dcac161f92ced841e510496c5941a80c179a80d7e8c9701b2a19d808c2d0cbc22bb81d4965094861742e242208aa49a1178a107c641f5092806a143bbb30ea6b51a087c21ba87a3a4bb59de84a47709346821f1786838b608af8e21608c2cbcd60f97c8a5b218f53e2845ee20e87c5ebe4b9d45e8646920f8bc3885e7143230b06a047946d7c3c4b9ccb22f4511a97235b164599704e0b352f4349a30ac4e1f08b42e21583810b68ddccb21f0d421712f5f7761))))))
(br 140
(br 106
(br 150
(k 8 14 0x36349ceea05b7de9881b0ace4710579e0f03d799d386f0922bd13b1b16c2e7219e920f9126bccef40c0ed84251b0ace69c397386e1e5c094b89731610de2fce0b21517055dcc44392cb8d85d2c83e47315330105124ae8ab9b2acc2a2b20f92bc7101ebce40f9645d3107c8d8183b07d84d83f61ce27361124d672e70921c871539ebc5916584390d958493914493021b870c79cee5c741d0965c15330976f17ba2ea76870cc710ebca613bd1d90e869ab0ec66162a3696008430e43964ec1d884de75871d52c059d8ea48519f2594ce14398287259b69094408a83697259b0c2e61d490c421198975c973b0050e251b6f77085623e92f6229e7f5c943e8e69c3ab2e7076963949170d)
(k 9 16 0x1671438046d2ccb2c97bce2da1cabbd0f311dc6f145dc94ab05816ab0f170d03a720e80f9c1ca487e4d924875c188a8842c3427c81ba20741bba060b034f421d2c6c722a82c927586f9ab128f45c340b330f00c5bab0b756660a04a5746037ac4a2d894b2662e1cd2c1f612e8c71173d618b632ecd63e84487ab2b0229f07ec95568208858a20b22ea38218cc42d84bb35834e72bc2f763a03f736173a41b17e52c457b1ed858e5bb2ef4584943c288738792be8b3eb362c8fca305475f4ac009f585ac1d10e2eb27239c94448412c3964e1008950e3a0877c29908ee4b6205894543b9287725d112c54fc5f1dcad44346f16dd43f088ef387e4069d43a0aced669c29d643b1d871441e0047a6b51034b34ec2de2e0d80ff37863a7173b8681fcdba85c1fcd85c779c3100ff1d2c9d98c1751e8b092c5cb8de7502c952e2daf487612f4ea17e70103c51255e84a0b8945ea4a8c39cc730f6117b026b39039bd1c2722e420acbd3f610e64abd2117a2a5eb99e2ab12d787cdf38e8ee398e8a2348d2c67521c743ebc690019b3f28bb92812b7c394cee438e8b86849560b0192c631d062be2b0745c344105c4f90be7016031d136be2b3c45c342b12734e43c45fe0b31074242cde817f11d03e705d08f282d8c05b18b2075e661e0181aab2accd8c2522ccd56360a03ccc0baf5643a720bec170fe7211f))
(br 100
(k 9 13 0x5c345e7102c77592ac1fb37d9e4e5f5e208b61616496179e3984a175eac908d93e2f4bcd414410786b515905e2a2cb582e2f4f83d38d6110bc542f077719f620b894ddaf1504b622bcbc54fca21e88a5862178a81c9601f5e5e237ac62ef3c0961b4ebddf730b6bd031496424ad808281e7306f3c749645e762f4bcd417ad8d259093765f7a060a2a209645934b082ebd06c3c0137d2d85cc070d4c24a25ad82b1c583607808c41b0d22f0300dc4364205150cf15038680f0a8a40ab99cbd39e963601e077503c51075907d84b5eba8921dcd96d640aa5b8e781d7a2836352ec8a0a4c61b4b16436061f5e189141aa59ac01111bf9a0fd82c15ef9a8fec3dcc18ef86c840d855752c81d7916e555b182b5f138037614d7c561e5e849bd278b35051f)
(br 115
(k 9 16 0x43078010910d42620f2703e0602d0c29a1310542f1103e5207e38202425a101611644b6900200a1854bc378043a1e4d806015b2f09bbcf03e1e39c7cac178892c1e8e81a88124e182225e14a58221ca281b88508e8488a063888bce5e0f5e28404962585212a112c22e3820f801c143011c1e763037822a620081e07d08c60b9a46e2c1b454b61730ac1f08a48e78b08938720e2590cdd12c6e84258d8743f010961050870e684763a121fb9cbc772846ca1393100917cd9844307efd8814c3829a107c0d8985242198873985266ce7552f0bcee30a4d09f8923e0200f813b94a48b20d1bba12910c0606c42f0254202508df553480293625217f39f85973aa88115b9ca524e431508f8182f350620375164bc03248025f036224b086201b9d24d20a6843104b79dc04310d4c2e7012f3f024063e3aa05ce188ea8103490c564e7d437454fd62125d4d2521f9146c249a4fc51a122b0a583fb1738e434848543931450707701a10fc7a5e1880231a11b1d407fb01a1811d003025e17804362f62390099b1d07c12011718c2a010ac9b01172fe71121)
(br 121
(k 8 14 0x420e0ecb829b485c5425e7ca6d20e1a10c34a66e872f521151a4c63481e3a121d4d33e2a8e474695397070c6150487c86219d938c6094b90c1c970487c391fa7ca6864206520920b7d088e80c073081d0745022c6090451484bdc40b9d4252e0b82ab65e3a8bc108f96c5e1c21914b70e7516c5e7c08cb9140ab7616124a1f9556c1788444b6124847c5c742287c5d4c045b03a2e3e0050e536f3aa18025b3258c60808447c8a1d42f8286e62094c29b787404608e88853c1079731)
(br 88
(k 9 13 0x16c170e56c7c358e86101171ac3ab74221c297701a3e2985f8e0852288fc4e0b010a5ad850c0d889ac00868f807917bd821a1b2d8a81d390ef60b79286b188a1483d010dc14373094074301c2992b587856519acee86358d6be2b1dc3d6b4351c11d4ee60838a607344d12514cee87b62181d57de658ec533b928cb53285dd0f05ad144394d46770110c9f299dd141c178b9bca3095dc049f299dc1f043441038d61e14c53ab6b14c1d14e42b0ac94b6591de2c06a99dcb2863785c51a33b853171468cefea02218171250d445345c1070865222944129142543512953094b2289beef19687828a52ee6f84b166fa28a245c11d6b619705c251dcac0abeb58a6770d00e1135b89c83917c963184723082e72d6116483b95838a2d6038687e65c6b088d73e358033594bb80628b58446b1c87e474ac61074e45e842b0b8e47c533b834723b87472224bb449f29d8892723b94cab3ef7b0b5a285e288fc04016b0e44400872d7be4f9f4d645611ac1b822c8543eb0946b202370e0343f1294d19a40e03f203296b534321)
(k 9 13 0x208b650928f6ec094358c7286a1a85cc5087cac495b0501722d0b98150bc245b12d0dd8bb1e89685cf05c40b90c9fe284977443025424b8250878037d2096415218063f06d6c26ef3c430188677599716c2a01844b68b9700c245901a18221f1bc9404a86c436b7ba0a4e03a5397250d72e8a29a1843050ac3b4521cb9483dc108776121dfbc173be0cb8920a1a0e05d2c2514b1825150362ea211970445108f2896841b45144222887e225e1be7ca6298194806a11b431647e0f8ff5c4528d0e041fa184a2a3182bf503cb89b8124a1a880e8bb61a31a5d4225888960338a285325b190e0d0440e3a114a5ae5c1d359141b17a1e528c961ad04bb87090414528cd61f92c9d807fa0a1eee5c388581d1b17a1250170d735087e112f0d74645374b25193e9302a30e1f68cd6a68762424f874ee0b80ab65e398152c39a5b1976108783b096929f3d172ec764b172e2d8b69229b592e6b0d86a3a2e0845c9710842a24a2485cd6b70e0b83dbb5b2f0901d2f3b9acac75124743d2f25dad6cab025df0f04a3d718b7307a6a259727dbe422f4208544212f2867c17358947a211242f519acac7ab61382d2e26d24179f2151872854d0c7300e431cc37ca4a39964ee5c6b214561))))))
(br 144
(br 131
(k 8 13 0x2f0940444218986b9299c8623664e33908458240452672def484012583119d9885ac33b7457d26c6fcd898bd21ef844676bb3066ce0a406f4845908adc33ac8599b016b45232dc21671acce13433719c862f4045e80ac9a4304fa52ce0cd1405ae6c00ac84d6e00a6d6ed6be33af4860892fa4b700c0886da1988662228088633676bb3510cc01130c40f6e2dcc4261884c1318dbaf85950898380209c68a4cd141184d7c6c80998260e00802271a03842199ab594b386b5d948b229670de6759134304c5b8454474521781d648d08426ce0901bd49)
(br 137
(k 6 9 0xa60d35adc071cccc2131098261b21ca6636e8a1496e8d03c38d65b86a9b3842134300767b700b25634bbd)
(k 9 15 0x1bc220125adc09599cc4b138d1bc96bd5bb182301258446725898e6729adbaf8461897cc7660892c5b315e99c23558080933e898c95cc2b33af4841b398d43518af8250c79c1f6c76e162c804260cdcc5f5089867366ff2cc33730ce5b010898c25ded089c68ce5b046f4f4430c4ccbd338cc310c706cc427a165e3181c660c40212f7ccdcc632d4cc841d25898961db7e5066022902622012f0231a071d6716e0187258e437c131a02b7235b0021d73098220104d2e340044c7a5e0a51aea96c60718ccef4bd33aac01430e5013398262be5e8f58cbd3397a1e31332acc619d7a5267bee6338879b11a18024b088ce0fb5bd2101dbdc308abd338e9edb85a48560c6dd6ce916402118ed9b38ce0e63a136ebe070be2b33b98036e6600914860847a3ace10c5b21c39884202fb2190cd94b3887310859c74e410ca45d1d311a2722347aba3a0d4b210ae9c94b38be450ba66ce0cc131ab603fd1a4694236ba3384e671b87430123492ac3310c66ce3381b234331b30cc2b06d0cc4331be3686ce42338c4676e16d6289140ea488a43230744521919e9787a089442766959152423158bb09c5915256d2c6b008e5135f0030e53094d63a560ac9218dcc8c04236b5b04c6b306cc42161ac8c0d8080e013594c3a4a198814a48239b3616616cd5241fa1287809187e2b530fc026317c2296c05244c6b1b4b3304a0e9eaf8631d2b1256c079a94ccc094b66a0203abe6a262296cbe362f96c253d634bb7a3)))
(br 108
(br 85
(k 9 13 0x2880ab62d82e6cb222c23365b0219b8716c4246bd0ba10272e10988210ba17502151012b73f0e2d8243b59bd6f043361147e599b28892da461448c5921bd2343f089a8591f8466cb30d42c5d496d23116119b37052f284458705f13c3a291809599b8283643cd897752ed42591661c6c8c5122a985b585102cd9494518816452f232982b050152416029662c9b3782c0b0d6ac5d17ca6d254411836920dacb386f0592564db2e8b0f46146cc0a2107b660510c581c5b7396634508288c42374b30e7a364ba343629988314b9de558daca89161e8c108152f560d4162c014261e3400ff3101ff4246ba0de8764598148c42131ec38db59ce2ac1442122d8a237e797079dea1cec5e9d89cbac9660d756a639cee1e5c43ac924d64262de1a849512dee8eb51114a37ab2372f17)
(k 9 15 0xe026f5bc0ddbcc4a112edeb3249883bb81cb787e0e6346098920b3908c2f8e217a30e09744354b93bbbe804d14730e2e8ce7246923457766689084653970b0baa2099966f974577316b0173b96c2485cec1ef65c173b8d207a6905a8c3d1897599bcddddb417518dc0939ade2660cbbb83856c108417e898a42306e6c528a5b8726cdc0a3d67d6f0d89803e594851eb0a5f5be5dddacc40dc38fa3da73b88acd08b87693da30877d5e8b8a346288268aee22b483807138984e0b230b64604d15dc6f9a02c4677511bc0817373b8ee4a09ddca4130845fe10814be0846c0a17a210b3cd17794a2c3beb5b3ac81cc3b785cd25182505ced641d9c288ba8ca6770a746da3b8ef2e0e621a1240a272f8973b07590225db7d9822423b8de117597310e2dd632c8e205318eb2e0e11bd2f))
(br 150
(k 9 17 0x51cbad431b712f7a0436a1b6b670226b214b9881a0bac82e7731b7d106973368459c620ea581e8bb38c6dc123b85c4b00b9817012589d0b88d6b71b8d6d24b837014b11a02d612eb3a36e2f560d7b26d5196c6c068b2cf6a711c49635948db9835d98d8d36a4205cee620db733062e23485c24009c5244b358b899163112c016b17003be098d97270977a0d823596b6718852bd33b98ce31970de4b35e8825dee8b986d345acc65c090c65edeac0bc96b7a225942074bcce4bd11b4273c08b3a8413160e98b981d4b0f4c4136ee21883601188ce0d0d296671bd1730c6dccc2c008441b0e965ac2fd310977a1c634048d3301a02113598b98e633b89863d1b06602671dc36341d034870f475645c0d7706d1a728031a3a118dd65acc6dc67044d66217af41c62c6ccc0e88845948db5b3b9867710222fb0cccf16361b924da1135989083d17518ce4b1b06cee1a3b85b175931b7d10237a0bfa3ace2f42f16420e9c4718b02e77398ec6db8489b458b8b34605ef52c8b304c42c80d1b684d8e988c1312f111cdca8d0259c7372b04c5ac590b3a31626d170e005ce2ea3598d08b6f0e8b83aee23475acc6de5d7c128ed82716719c6366248a6a31728ecc4c28d6404ce33b88d2124043aee2f8b988d27109b7144188bd7c095b8522f2caf94525dc53690247db7299422c805ad44b75f179707)
(br 102
(k 8 13 0x38b81705d19ad6ca3358aca40b00b252b1101612c5958970b5b6b11656518b838e81d2f0131d0777358813a85816d64a0286b08c76ad241d0bc3a59b69cdc4c616b63e81b6b511b81b6b1786e09288eb898c230d61d5b7d1c4c6a2160d8bc350db586add1d084e62f095b2c31d35b8877ef16cbd8e2c04c4a3aa20e2e023a8015b2f00e4ad2144512f0117e70265e46828022d88d0f2f4b08a483f4b691443728a58b8691b234bc1d0a22ee205fb22ec60226cbc0a1447524811247402ee220981446828bd249b6925c3663008ba5c585e1b0ee5c0b8bceeacc60ea369611808b38b12f3dcdc42c0b82d44c61783a1376b303a120a4382e4a3b31982058b9707bd)
(br 96
(k 9 15 0x5f212acbe1ac5cdc0786d7c4f87d5ad8b65f2f03b468086d7ef4291ac7402ce0a06f170d63023378d078080dc1f31b0e0f1d05db85e690056e1e0b05c0a0d66a0bf2a34056e1f56288e46eab10fca5eadf45f45e0511bdbc38e82e022f8d39c07d8099d6e2f005acbd06d1a02b7170f5f97012be808781f2e1a6edc4c62ec376b028bb9c0dc1636f6ac2dc022e5b16e3a0171bb0723f28d5e7807d9cedc3c2f7c971ac2e423b9ac422ad24d63d1ac845c8d028c642972505c17055b870a23d171c40ab65e0742c5b49348ab011705c84250bcbf387d7702cd62892efaee4a1ac056c438691a31846258d87010a2921c40efa4a1cf38fa0f3d1d17b700746b5808e21baf868b5858d6074909487b7177d022710b0bb98344866c2ebe1e3ace3a5bc07693b8360ee6e5c970d8b836d2963791a236ac430e2e28bb8082238db9560a1f54438dbcd8b7ab0382a48de497701c28b984afb6e2e00844002875149145ce2f1b6e1e3a01c223a0ecb87628918760a21012fbd8b)
(br 90
(k 9 15 0x1bbb9a42e0f004220892c03761ddb496112b1c802d62fb004ce179644c156f1a0b60212636f414392ec016b511b8bd584b08de80d0f468081e770b8ee17010898add8c046f4ceb70f03a563e8b99c6b5b3102f6ebd16da263561284a020e85d7a0ad44224b6e1bd0e020e888251db731630b124d603c068c49006dddc0f1dcac871f76d7e9c039acc48710ede1a0a30e923d738e8a38753acdb81d3516462b78d12d36370ec26ab03cf5ce6b511fe808b83bb68441715b5ef83bb684744c60b83e08770b83a3408d1a058c0417e704ba33b8b22fa203e8c7d18bb8a351170c4b2031a03c1746770f4fa2ec76e4a608ec1194875ac59b70bc08828636e3a4380c681d11005ac6b0bc448d010516402468edbaf8920746eb2d6173483b381734a58ecce07966dc25804266a3b12c17b7d1ab001493ba88173b80f780200a58283a2485d64e71296406de34124ed64128b8bd2c3397888768d0110e3b1d688b22c85ffb6018db75f09601250449601131dc37809645ce11db763124438945df41d8bac90e5e6907bd8b)
(k 9 15 0x2e0fc43ba7169bd21da271b71b16d7a439ccb22e398840b87828ec1d1303edd7c7302e1e0a519dc0a03ec0a2f760b9dc172dd18980f37db6cbd01e2ff17abb78d3880843964e62e1282fd398145c17bb8d01124a712bb80f012c80f01005663477078dd4e53ace88bdb8684b1d23456172d8991a711ce3d1d84d7ce739eec9b2889c687ae22e0ec261d5f04dc4bb12c0a271ab6021d8e238888e89b2db7844694b131761371014512d89c680de9785239ac8b27639b5807b5a8cbd1759b70447302948132f018d0bc2f131aeddc45907ab20117002b346234040e69e6c4637596b044025ebece16ce66d379ad6eb238898b7cd0bce63bac958683988daca43985c5e761b8fa39a76b59670d62e7716cce2485e34670d731bc37378b8b6171bb584aeeb23396c2c8b96e343852c5c34bc04cc0b928dfba519dc2c9be1c59771705f740449095dc590f5cc021e9dc9429c94b20ef383ec730bfe361c5edc2110f1a264690e2cbb8dc5cd95b0100f8d010448d0137ee8e6e201f65b01088222d80c689de978d2a31b874ee0e87d6f23405dc940721c217701170056c1d04a3b46770ee870121cee1a1d17b7310e25195d382e6e388addcd9bd2f444158b8ee170db728c2e34cf8dc5917bb96f7a0e0b82e460b9b82eee0266046b63d173b90e73a3034491e8b9b2b65e158070d364045c133992873a3147b25eb6661247abe24958ee468f68c94248923d0fa35b16c0221d2407da3494b6fa079e8bdb816365d524491e8945c2569bd4b63)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x200020c100000000000000000000000000, 0x10e1010000000000000000000000000000) :=
(br 128
branch87
(br 134
branch95
(br 136
branch106
branch129)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x8200020c000000000000000000000000000, 0x10e1010100000000000000000000000000) :=
(br 107
(br 116
(k 9 15 0x498427e392524d6cc40a9284a5b0153b5f2da6988732501546325b09330424d0942b219b8cab612622686d5d1f134542d84a9a2a62028ba3e61a042b5b4d030c21083e4c0a0725064dc0adbc0e4a3e05a4c42055b09332b40ed120402c0896b4249702d0c03b488dad8109372d85d04838260508626215d031f672918c2a1092e01c0a0687630203f9636750928af330cc0792b383fc35d9c665604c0c3b1dc4c630fe50e4ace2f86aaf508799b6ae8f82b3305457ae00616461997caec5340f058ce43210ce1e0b10c08ac2f9590c269999e06c402a18612b02d0e84231744c3190c9fb0ece0ae840f0ce1f1a3e66da223789a632b50c44185cc229a0565f114d350e69a2a661290d62039955a2a3af5cea23420447c0fe4958d2ece7e02038140b02ab4dc2f83814e4013a813d75d1f17d5a25d7c05431c88d67218fb6e186dd70daba020762a5d014d1264981d9409012eada0a761940a76020383bcf14828a82a01d8426b5f4134ca560b3b0146795858a80900a762afa07c3db41ce49410d74124e1399c27433707c154303b431510c8784630486505151092beb4806ad2b4ca2a0334feb860555abeea084943e32a1825750912e4e2a0318227150424a135bae38821b898eb77c0710eb454150cba8d26503854a13184e2a09ad257d25c084ec958cad269ccad6315013f47)
(br 140
(br 153
(k 9 13 0x35cd701096121886697921e21862de4b094563189fedd43010c447cf0ae5cad15d08023490a1d88471a4624a5bc91a462860b793be7910d08a8d223d0856085bd0cb662124e0cc24f10162a45049988603422389b6699a290da4250099a8a0ec044b87e4065286284a56cc4b4024cd6e1e3a8a475149ea8fd6024a41b0282114f266318cc6379f75b8f852751ea0d2b0a4b77547eb3dc42379e6d429030ea8f6fae620861522cda0866f75b8f84500d0c852eb731015f25c3e0951d0c3329c2b2d98cb863420c45abe50ad86f06cd959eeb718e8b184a31238a4316e80a1ef84207ef6c431a4b6d41099bdcd4330e70fecda389bdfa104a8ed24e4b80f01f494988a86607ec0c5bbdc0ed40d99852063e041e9032931450cc312386845477516ac2109a82130eb876ad9b2725097d)
(k 9 15 0xc1003e7c1430a44a018279d7c58e090cbe721899a18d8e09cebe8a820c4042928462028a3935c024b1bc9609fe258cf5f7c8a023e238c5620696a667709ec404b42c45a76208aa39c92833295b2b16f2e18edc343b0f80a108150c066652114cc0d018cec404169883b0a9681d5a8e1d98c046300a580f82704ac39210125645b5043154704916b4f70ad420297ae00ac674a84a4cc468686f216300f42526218c1c21828860907024b4ec09148aa3819a19d8de872847f2c6020a5eec6014bb1250140f108038aa380b4549d1d8f3c94f70018a938286f968a9099eb50747430ef1538a387147a3258473307c0c1231294569072de00e84a4752845618c13020a5266085d6dd6c02b1a5c2ae14080ab606a970a90f4a050c5dc08944090c866c2403198084b9498d7c290aa182a1894a280e1a4b469073b10c2763148a8276304d6928c6870147e77d))
(br 144
(br 118
(k 8 15 0x4680b395e5be89a51c2fb68de01450d11c6a2288a1e690d3111c5f158142e9600b396e0a44a1e054b0250f02a5b3e8869b73c8050780b3ae8472b0059c2b39d9c14458c0b82c041b1b41100f3829a51c1f494da0a3eb486a185602b33ef8da58ea47b7d135dce0079c8c668e57cb71877f5db4009295ae96e310084b16948059d141751c46a043fa02ce23832af0133a283f012b113440d805b400919b79d745ab3a2873f1878b422ba8afb7016d110b0fa4a31872367506c4575115bc05b4471c622b6b780f3828e701170642d672285ab7476933)
(k 9 16 0x45158565b0fc4a8e0fcac4b5bb7047118d344075d29670c7be038eb6fa21599c44c46bbe8acaf3f16ebe12958254b67d135c12adf5c8c0125958ce1b03ffb50977f5db5744d96eafd76d15e02ce009588998ce5b8b42573beaf825d72b04a96b75b090f067015beb96c5f60ad4b6560cecc08a1e0896015b852ce467e1d424049899867310c4cecc33318c5e4090c4cc009599d8eddb42c04938c61299b3823ef93a180d949890c293345066ce4309cce430904c6201c2466528afa198243304b390c01ca4ccb731453f690041980eb866090cda209004968a4a0496e4b45697d011330636e12be11a25631980b380e86daee0050c4b00998e70104b25008295802b71d4961889404cc87be0ff0c4ce5f05666de070ce3303948181e3aafdbe88ce19c661fae0040c661999f379c67067c602018660212d9c330125d700b01d7e70360b1981ad9180238c0d6cad753431104cc5d096cfa20b76a6dd1310966d25094acd1670466d315b09012360042925230965257ae2e825b42d025b436989483696b66616204750daf8bec09f211d1b516dd5e45b090292b250adb42b5b3301267291bc22263680a182817c4a26960d2359c673119c24864e217793))
(br 148
(k 7 10 0x88be34b3968d2774316ad28ada18a840a73515a4fc33988243a8942414318c4945c18d098c864502e1e12d2fa1f8867702d087e16ebeea161fbb9885a05414d1348a11c430104b688a4f420249c6e609fb488a3389d6ac60288e67b5430a4e78d094670d1484a6947b507e254775097dad)
(br 108
(k 9 15 0x168cd3a3b481aee2d4149896bbaf85a6d33c1197d70cee62db50b02a8e0d0a40c0691c1f22e8558c6403069a8821c81afa76198341522a38caf882e3368cf6a0b59c6c2c14690b8120a11c1aa11304411a13e8d8022e1bcc5dc11c051b3bcd96b4938222704813560a425f4770b46cc57c049f8970da2b69420da280830f5db5c4368d808885b088e670527e6200c37ee7baf819a15a8ce364e0a7b8c42d0c40ca5dc03088b46f844075c03338e66731b50cc33e6968d128574a40c22438e73773188bb420236169a17c09b393d381f472da81130d0951c370ccce22036a16a768e0b51c84130fa6e1b96a393b485a1101252110577930010a969b8153708e2afa420d2b547714507301670d758be908dc673dccefa7e7616a423f673505214b9b384af81fb08ba128a1d76d1f85ad34ee28e2048cda008021ae669670440d73136ac2d69f70bad)
(k 9 15 0x32371c876190ed8c2a5a104e632310a432ce8a188225a452345b95e1f9373e8221b2d0a59c3c2d895cc75b73109610141b4443c2a5b261ae02220886d6e323103c142b0010cb984a63eab73f07e0222ee9a068da2d25b48110f34f383a88878fad28e0888a1f92842b6de1705a4aee16b49888a33b9df422a391aced20948a8f435a348acb615afa4a0cb4a3856869a6359e4c34a280f11630520d92b481b2131090ac2e6916c168420b9c04455788a36061281aefeb9fa5846e3111145659a08565ba1050fc01128a4c5dd34cc9c1c5d65cf20465dcc0d00b382237cfc079599c465c11a10456e06a8475976d45610b743260cf6a4e034548cb70f0b5233b33e88320d9596c5bb5ab02251dbba83947068dafa680c5d4deda4b1d6dd140c5d48eda220ea8e4b9e4c49c81673f07e4a389cc38b9a85d51c4518c8ae669b7052d238b9b3d6832673a83234a059cdc25391b452675b930900419d6e8ad2a1a708e01212bc3641675b81a1a8081099ed43cd11b29314d05241064ce629a0a4c43894e2a8e6b82b6a52d225d6e321e8bee061c862220e6b73f088796e621237cfc234257adce6791ccc5142d0566d471882d692bc3d9d17dc23368e46e06d6e845f2d9ee0f04b396c98a1030fd1c03102065207e46ee70880eb811d7738ce4b06a0223be39d1c3f739c622035e00db879ee39928e62a4982abe4547064b75f115cc525b317529c6e15c985a2ba10acc908a2813acc5b4293295b47d85f3f2d85f7511d11b4d330b))))))
(br 119
(br 97
(k 9 13 0x6e82c6bea8421008fc5a1fd6c9835d09381e06454b64ccc22998d603ad0e4332d9319c1e079040d342ca1188fb5a208ee068e57cc5341c3f17cac07b597c8a3f2d4accc19174622099af86b311ae059c8077ccc33058495c98379298802938ef6e46329a3e4981666312b437db9f8e65cad198c684151cd26a102c54cc1cb7a841c9285c54c4b45d06bbe003be56ba6606b35df2b0d41a3317311f0056e1c969ac005bc3637819d8728e078b4be008a47349b79599d785a0f8b46c0c404fade1a16998b848071f43fa760dda82c9711c1c1bb71f4821f21032ac559d91c1cb11c908736e122091a0f730aa841bebe34060fadf5e02378d8f81b1493ec47149be7c24cd159401328435a0190529ada10812048c8d330105234435a0a4cc1c241081909c093d685892d6d081b0cc65bc568cc0849f8c22106621308d86a5d136f0be1713070a4ba05c84240caf0cc333095ae8052703805d7879988424047c4f878420706c19813f5f084161481ab4b101234db9)
(br 91
(k 9 15 0x12a861888a6605a1b081206a1d68ea051c8869b7215a0f04f5b428b3e2e594654508836030c8671a5ca18f9580b4300a0b434d21d435a0140e7372db8611866b90f328164d03ee5b408eb50cca17d5a86225c9e4223fae21ae42e55ac31a1ba104db90ed5a86c2f2748ca1f229d88a2a113395041435cb3926111cd14e32cf5d723e660205b26435c85ab9650c572650783cf805059d816b9152301726168447c15b901a5a5c8ab29588609a62be0f0703c0a2843c1ee5b4e4940893f5ac23314834e92b4cb3f860481665b712612b9ad17387d6ea01984b95bc988611986e6b412666bf96b909cc35acbae194cc65568695a52118ca0490eb5d25232ab4378450826e41504b28135aeafa2195ab703cca67d206572367499ba8b756b0845753327e8da09d967c078433365e93acd8c2ad0cc614365d7c30c3721495ac21ba1086c2f22349fa07997a4cc9654fc93328ca6627d0d84038073330b2cf8666143eb104430660aca3083cfca82d3c93879276d016da860861adb5a0c36a1984cfb2a287cb12e4499970cccb756b082290d8784330cbaf5eb801ab49c5b365c81ccb3f2a7e0f8a495332e422d08321253c211412525c8d81f192299ba9c210d9443ada70d7d6900a8599c9815048accd9415998d23143611a46943046875a308d22b17c2a094133654506618a1b0888f171a095e6304918af33218668a4a8880599c98bec3a2563e06c0c68d587c0b41434d6b)
(br 93
(k 8 11 0xcae7620fa280b329b64c2404059be4c770d8da3f0587eee9a0a4b46f3f085a43b00872de4aca8662234320b1a4175a121298c69090704ed220816629a1b47ee669ad436702c720c4e50c6904f62c6432d0ac7c7305336d21f8fa282a0a914943e9ba5ae60acb4c6c41590c8ae61590c12627e0c61504829690c0267c54052945696506a0a1c8fd8c630a968123902abe672d0b0fc1f958493e3185412565aca578bfa2091f9333)
(k 9 15 0xcb62328cbd27ec30b48a4d6b04d070581535cfb280335b295807019ac7c647706c2d6b01b2a198d08653ce4cac6543090848dad09c6b61026b50c430875a03b500c3c932293472d6163190c314d228241c10d681cd2039cdcb38430b6849c2b17c561e2fa18f872038f80e0f2196b1803a2b4b38561686fb52846c7c9416b5a198807078ac861a41e7cb4e9129a42b6b050432d730b684de36086de6b2110cb44f8acb41f6b0f3102a8a5085421452d03650120e0501e0e61029c91a0f0480c7ee401426e4ca18a84123286a162a7e2f8d616720a8560f6517cce165a4686f2510456d6623f266602c62ca0c534ca1f043726d05a4d31136e6c41f6b4303134189ad340c61228384207188820a358584d229382c62c2409ceb50c2b40b630204d852e1b5850c46e59cb92287c042dfb6fa029143e4702105942b93084432f82846e443105940508dc816329720afb270362014237211ae41726da6b0902e43310b48622452c4058543c159880ec42182406620a8243dacb435a081e3e8850dcd1594070da0e22039020a028884dc8655c8a80a650918c2a2c4d656ca03d9c2cb64c46d786c116f00fe311b909c1e2bee4b9132b1f4092291972170f810845cf19391a4617c44ac0ac46e43c975c3cd66ba45049186f092b6b1f3301))))
(br 113
(br 140
(k 9 15 0x79f288229dcfd5845514109024934310409739701ab92e1f02b5b25d26a34250904055b0901040d5b8cb8c46f0102e2b311f57350428a108f80b2131016060787597c1168974502d6eac16a4c97c1cb25077c116dc43f2162a2b6ea2282c0c84c684630760b45030f74503474b28456d58865c270596815212380b211dcba184243168428a1f0357290090110c6f310c48e01092d26c31c1452b005dc6ae0443cd5725c860947284a10901094de0490d1c752915d42108b6378bd5848098a8b0821016849c012b0095f4108e01005bf7c00b784958f8120080c12820a402823e3c81fa5b819883104a08133e1e3b9e4de57adcf26fe3012033e568a136b50fe829312c48a090780b7958d2038033182b49382945379a4ef5b839888e0b9bc3c267cb46f1c4ea06408cd5d3798ab92602c3e5a2107c1727020ac8a5b1bce687d607e6988a10f82cb40ca41f04815ab71a290c0738cac309e5d4af294509452863ff470c54218b98092298a85261f20e58861142410efa19896a13ff8c7c38c850ce31f9303e6a094f9143dbc168850d260f01858e6b71cd92ee03c9f255d881edf3e2e02a2661828a019088a4341a101e6227c845a06661148652085cc21299705a4bd5b781c228e64a436f213117ce61368a430329415739)
(br 144
(k 9 14 0x16ae3c9a4168e16dbc452f8b5cb67772ec1e16020210b672906cd28e01432bdae579460472144b3778d02d0c149199cbe3795878d8e633d995ef2128daa2d2219e42d1c1457c56de07858092291966a2ee02660396a6639adcf2be1bccc33292b08c4a0114b3804809593679235b0445ff115802953a80fd0783ec33d9866432129230ccce2f8cedcf2da163c99c864528b48ce430124a67010872a28654a42533914048c5099ca467015177311dc0e23db8b32703b380a57238023b8721652ce86238ae23b394821e30392900b3addb5740c41158b33b82c411583fc6c0d85a3835b30adbc37158580ef80b208aca4158785215ca85a3e88be0797f8c03166ce5f1b064061683c163652016d5d334d1e4573cd58ba515f19c57d115c52be6203ec52c604a296723158daba2f8ce460d49b2a0d949bcaf7c790a40262a2662599cf2118de31bc9599823cb0a51c02149565f336343050ccae12cce4eda08702ce032635d6701230866610e059c128a59d2c0cc0ab8be0cb380a8bbc98c6234c602059a4be03e4be353108ca2011cb194b39e4950d8a52c338d8c28e18436be630b423058d0109042af0f0dab60a22926160c9cc3cc4058722d11879457c175b42d6c6c65865745103c164702396718c6f0a52a164a8b8da58ea288c92af20501eda51690a4d72512dd52a168e0d5bc351906a67090b11456511703736848585c2f915b4632b6f050133f7)
(br 148
(k 7 10 0x5715d0c66087624e718ce9721d88861166887625a168205814030100cce84690015129a1ad0d28a4d508079a5d51c1b9443d42021217cec122885a84d28619c863352a528ada3783c162c582ab0117513161)
(br 108
(k 8 13 0x145a423050dea15110201515717114093ca841450a88a2ae2e28b4938ce0905a45288dd5c0109ab076ae1b315f0de621c59d1ca12286f8d98a856c0467508e4674ba2825c3f262a1df51290b0ce332709cce1395656aeee06c1b0114b382b5719d58ae01a10668e010b4b12729410b4d06157770ae795f0449c164c11858630b39a4c0b1bc842542025580b262902416c28e1148c4980a888a37052e228b3b9a4d7c370dc8c61a10b57ad)
(k 9 15 0x2d02e82120c8c41223e18824ab4412631a2bc64d10a9894a28b506ce60dadf44c5140d8788e6f0b9884b086a108361945730041b5b8c87a680a108140fb0720a52c60a9849b112d047112b10a6c98508dab80f34bca382e0f50808011b3a802de7914455a8808b9880211a29a5435a05cd28a02e6f2131091a40a17a10565b0d59eccb3a104414818a82a339aef8f26f050be2b610a8c20fd508d87a6999389729067df5119c442b9e744ab2fcba28b61b3cd0b085a158643a9b4a56e864c072429731571c4ea8e5080fc90a5cc416cce970fc9883d44ab5096e9731450111c3701509a6b4ab078c4674703c8297ee1216639670f0856e239a252ce82a10d2122ddd4028103cd1672945052829bee0619c3c5b5b988628a03c8a37421a4b43482848520c8a45794b4b3a2fb82a2b3396c41390ac720c4a4513680add08f7318557c311421f9368098d6c47008a40f63672d930565214818568e053a28a2cdc600cd95ef9c6221e0c88a5b15b446c2103a10254a7446cae4c472bc6a02290a412a3936520a6bc06ccac58948d99b0d99bb3b1015b414d330b)))))
(br 131
(br 97
(k 9 17 0x33c685cdf0e468022e6f31568326f0447f02288feac4326088628a0cc9873498c4193ff524c62229a228961117cc5349ccc038c69d93cba841585cbede625a110627e2b07e08a298af8114c276de624e9a19dcd575a0282d271cc0d2d5f3f934300918a85167c50a181e120098a8ab4195084a211998a683806010077c01062022fdb8c90c06ba2cf6c671990f7cfc1886c264e2106766008457cfc3333833315f05302114351930944680b38be08adc033612044948a6608a186719d980927dafa8b08f8070d86203b741e12c21890c2a148486cf8091b0c44f8084b0862090d2b0f98202462de363301a03b51840e01968661e120b41f90340dbc1b5d0cc1ae6633e188635639aac61184b4c4ec61212dd6a66568a4b9d2258b8d86f56af8941f432dcc237ab4f3563345cd24c3e17d9275a0242d1f1b4b8bc08618b884130e02a20c4366f14eb806b100ca4379899ca8ab1453e668a01fedfae020264c2917d9275a25c0627d7114066e04fd940b18100918bd685606c66022eca21ab43387a840584008a425420645356204a4c226860e0080326024cd660e0c80ebe6750897c111a18320109ad3f03c864989c435a0ac05424361066120cd090c1c44668382eafad40f3e23212b4de0d821ab57ec4931119810e6632a013f044ad341382e423387f180604809664a87884448c0d8b311048cc08b5038980c23119519c04fc5d148de29cd0070f130ce365d90c4c3f617c6c4313618119c2e8d01511fb9)
(br 99
(k 8 12 0x64cf262281e095f4248ac21a864228c87a6807d84a511f94b1856194d9303c0922b489f3f4d273311436b18243c33a10248ad20e3380c66339f867115f5a400444cc12048cd9db5841a8cc0c94825f4a24a16613192719d45b43399956331909a66be7f263e1d4949301b27960264eb4fc34b1824361bcec36dc0ad8c94a24b81a00544d58cfc8bee159a437849284a695118c9312848012ba13f07ebe3e1583603af508d276508f8251425173365)
(br 93
(k 9 13 0xf10804c3af89c1e8a07c3c04af99c8403568ad65b7457d06643610cc45b756b281c675e8b361b71f512f42187df5bc230ca02561260a450fda845431bc24b55afa4fd250b445cd0270522998760281ab50cb7117dc6675657d0ca560c5940194a18ea29334510ea23107bd0433dc62ca4fd0cc3345757d021969d8555a8a134c41ef494ad2dc66ca19c93437d024865a0a012f7b719b285aad434502e19bd0781b12d56e4d1344db7930c55a3387d81015e83e4c9c5f0c6d47318a682973204fbef5a162148496938312c464b41933d6afc9a18bd3107002664316f02bdd10a2090117ede4c7c2f9996e3e5bc983bb719c0886019e55bee33db676048c485ef6e116345266fa3988a253106f251584c98086204c9902a71cc06533610c13362dd7c5a621f49e59e6f594fc2199414650709dee16b2a28431ee33b7456504f98110f347d4405a872619b2c09f86633c98c21382a1812432dd147c4308607ee21914cc078fe7c3b45b7657d69)
(br 85
(k 9 15 0x11a46323e06cc23f7221c640fdc9187db965b08363eb091a935699619468fae48c7f2126319f1f6e585bc244d2e47c224984b0c4504c69985ecf90865a1048cd145bb2966b94d24c4d13998c37222560324f1ab92f41f232e51ac2308c2bd08c98617d6508c7c7f210e319893ae585bc2421172429a108fb0c1f24c0a12458d33250fa1215ac21109930237208998c2123e12e1fb967126b94d0f998257d1f57a3e1242308ccca0e75e66091f4581d700b2616ab40792a4c62dec209d3407a682431276109c14cc330cd3433508a1288443c2586e429062b9675082212c250ae49a660e0c57b423797d7a120c803b0888257ccc23126466a09b08cc30c68cc198fe464330247f3724ace3eda0188d148647c18e0481230d8fdcb3819b30f8313a94831ab114846d941bb9a12b42756bdc9b2f47ccb26522e64c3e5588476ca3604a750a4c6321fd930750fe93ab6e43e4612032357317c4a0a8c98a8437cd8fa6829630d42a1588a68326719ecc31288457c7e4c2f8f857423243c37cfc984817d8ab37cade6c3f6189cd433e8aca07c8409930210fc82326be9a0110fcd997d343ee66ca54930967b9333f)
(k 8 13 0x1723281420466ad17dc2d115863f4d3101901839943f7a268063e22b0c7e10af5a421036501369194fd1486bd0731a110d8625115d430a298686256f1840f720692d2c5267f3702190313f00d16c41f939943f1f930933490cb67cfac2df7a00d17dc24318f81f69021b91f810304b2643026e6b404304d8a8dcc083eb9250125a455cb483b38ca1b1397212087ee8a378f99c613287d8c3287c0a0fc9985bc26d44d0ac274d28b084e7509cce9a0a2faf46f2510cbd3104e18fb68ca284620565450147c311387d729a060c534da10a8821653f0733)))))
(br 137
(br 99
(k 8 14 0xddec98797502f1ace078fb1a1bbd6109f2d04916d41e22af5d4362cd7a17a12855e8a098d330fc0d82e1e66a21d40eb4193382d190959c129fde84c98583ec697aea521bceac61a2c4fc5a1d684272d2299807deb780f2d5e9f63445750961070750706d1bb38d33033b35118d2ada5abeb38c631bede8f80ea4f627e7d034636104cfa384e078484e0703d84b4cc1e5f584270148efa318245a02415be7ccc941b18424e20d826dc04b782c024162aa212be8120b0f4711c345a968144206668a0d80e6661025141fc9bc36b51d252259f3fbd65)
(br 93
(k 9 14 0x1e42e6f07d75472359eb4378fa8f3e31b3c986f090f27637daa28c66726d142e5a66339262b49c1ece12066123267370243384c986709ad512b433b18096733932d16e123699ab439db8ea2933848ce660da76ea2903f7450b1145aa29998c0b03c8ade170916ac61f96afa135a0e017a7271300b1ac6058d80a211681d8cda93c98320db7819339685fb87da70140e3267084238c85fbd6a18fa318cd440b0907d9b058487db533451b44dbef3a18024b4cd9c66a88a2097d4316e623a87d36ba94848b5513e8ea5a9d82db4cc6d05a336a868bee3e2dcfc3cb1be8c9632de5c0a8381d8a84ec6660a5a1991c7540893336f25099f2dc75379ee4773310422396988753bb7091bc5bb981276ea14e773e2a3e91c0a52668a11dee3625ce6de621681382d8be8a74751634365)
(br 91
(k 9 17 0x8204e5d1d9d5941407c9e41e7c133af388603baf75330490e7d8413a18f8150ca2aba328baf2ea663289c756de70e6ca2708626048760b33756d61450671fb9045c31508645155d0f28aea66012175bce2e4862619ae5d585442ccf2c24e0cd843c3083d944e1d79c3c93b0b6a281e2729d74450fbab9cdc2287db21169f0cea0632db812218752709ad1d6dd84751d4030ad3e1999feb8ca1859573423298c072e49e84cc630ca1fe70301cca675e5b85a1f331918429030dac20e1f0b7613101b2819af1945415296194eba50855d4cd146d3c8c64982c322a5d330c22d9f28b0c6d28aef3a1f58ad0b0380a8641076030a8282705430c2139982b28790cdce2aca0f3e344bace431f184337507961313dccc7f219866eb361d4f276070ec0e274303c019896b2cf81e4c43d950514328a121b08fe67c01ab49c1b3296cd9fca942198a831b08393eca1faf01c791f1901c33018f80f3125452665b8cc5206ca8a5c8b9b1228380303dc866b9611f670cab90302b2a660ee6c0ead6104e1f1d9685402885940c6507e7432e467173434e52038cec6b91141381d731ace1203e31b2cd9681d5a86c3c2308f245651147cb93c838da0b597a4e719861430f8e709652d2d479051e79cb561070f2b9616d1fc8863310d43734e760140f720674e52ca2a0c2e709070250c10949420961b9ad252e4655c8d83e65096e4e11284948453104b43725696eca071735a4a1966cf28a12c20c8ca8a12915cca10ad395e092933757d)
(k 9 13 0x5b2ae52e2288a1f0841ccb7a064981c451f05b3e750b4428a16886f594c4ad038decab97b876b93deb40ffbb78160581eb5ef024a06c2d756b87fdc644b8ec42256f05a616f651955bce168032d0bf7450273f9b0c976257b8dc2c0d92a348d1d87e4a210fc6e17260dc3c36368ffb8c216a2962613f656fbd090ca2705d08056f0904e12a13f1bc2707b68f80b16c982df71f1928405090131a310a9680b7204ae41c0f128030387d0812318241453b18396b2cf85a090b413071bdb4c4079681e6202862152103650420f969881607ee8a1bd8c6f4684807928122a0798968420f02a31f1056d4b4fd94453282d310dade123fef7a66236b4660249ee40cfdcb401f6605d145031ee135a1619ae474b1845f7332d042a2063e1747c8a0145b1a0f090767))))
(br 143
(br 97
(k 9 17 0x8a0e0c5141b0581e84cc6f01c7d6f3103c3b03862671a022282c55c68968a2d271b09204de95098d76f3135c0bf4c5bc2ac24ee34050c8d01a0afaa1012fa0e28914617d0848a3046546ac0ca8544057d0743ad04cce231981b0902405855a0be8762308cc241c7d2bc42a11024e8d430125c0109b08cc1c01c428609810030e460428602c35aa2098cd6c0130202460981e06016341e0266608846088774c10f01018d8fdc8de066ba4b150307d6f40b884d8ad1680de69dc60430be9cdbc30b9d1654ec3573a9cde02d79a7710125ae70222ca9080e2d05ae4122892cd41a1f5bc2da71bc2584965c4a908398edf58237cfb08de66e72d0cc19985f460a2ca9d83988210f818e95d43871308cdf5bd2c00cec660b4500c7edc0d2846631048ff41d93ee6121f8107c0c4edbc25f4b46c10a3424155087621091b0621d8850c133fce13e8b2a5d3307d7210c8466e63e82143873b8103307d843098704286108b4252e622199ead1098426e4ec4bd892ea24505a622119a1b9831146e4ec09219083e2d335d6f0165)
(k 9 16 0x1855a0b32972de124a1990c0df5a4e0b32c380aadb909812b437848cd5a4e5bbdc2c37cf83084c0beb2a2836b3024090299866de4a2ccfa0591b38ba02a2998466f5e84c08f8315ca182d10b2d08a2055c9980eb9234ccb906d96845cc6972361aae51a169746d942494030659f611880f721208a2d6527d84c57266de02d0c66234ce86122182fdc049cd0eb403198213b318a37a10a190425940710c0961042135a108cd9546e606c421825855a018079f3300f3e12ca284864084b0ab5444304812079986287eead0079f33007c083cf84b2a2809e304ca21148ce3513314427dc7f9c7d0cc1407858127d1ff72844521a84cc13c69423612c20423742109f4a2122e544cd943107c654303021b91b234ab10b2842975b98b084b7866146341e120150c0f0b08c123e998ffb8ce086c424093319c66091fb900c03d85f412ec3562187086e54424b93365815b03e657d02afa6619de861336f0c4010b431015f43058620e144437a670338497f5f41eb4b75e8660c405bc9473176438709085577a318e60126d8c26dc5b825ccce0596c4ad3290419452b5443e18405bf9c341ee36563e0382c512ddee337d65b101ff719b18fa012c2fb7ade4a008cc07858663fee185f56e33655b4b))
(k 9 17 0x2e52e2dbdc51e70306ba68c9157a5897ada4ae713526f75b0b39c215b653108a1f016da9bb28d7b98cbd03064a1455e98826e8819eec70226c7205af1aa8435509887628b7b19286202cc70c4d7b98c07e4dabd0b313b09a16651f5721f508281ad998b956c096d1a1d92657dcb79289b50d6f38119b56c2c251bd6d941c9281cc985addc9880a1cebe5a16dbc147c8173894b617ee12318e763030068a1907c1900d157a16b96d18ccab92500616ade7a112702351265682928be6a4384ade36765cab456c381726b9b1633dc935c8c5eeda4981cb949c6bde04a422b28160a2e24e07a1ade7091bd2a0c9264d5f228580e03ed26b96f0513e8a2893fc4503650ca0b0f9289a288faf816654573194e707db18b97b83245d9812933010e60dc723e4d5d330ec6439175ee668a07c6c111951684310909c1e0dc248a1f5f3303eb91b024a4725c87c8a228163e1ca6ae57ccdb70c390e40b01d94c41d806ec363e948e6e684ad1f4a45c9d9c848128d1b70c8d73073874e3e8e4a4cc9405d08e605162115f045142ccc1f04573330485fb807a102ce61381e8426b41501c243304a2b2f3a383617c057a660a40f3345066162f8f9b8f733038323e0505b6e18149e51c0214b18f801932b40a6a56817ee521250af452ca09c3f6631b7864c3148581f05eb9f48d015e996be0a006840b47653325049af9996ef71f4cc7d291f0500c2694c981203f75e8597a33655b4b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch184 : ClosedState 0 238 (0x440904000000000000000000000000000, 0xa1018000000000000000000000000000) :=
(br 117
(br 138
(k 9 13 0x42916821e5dc79851eae8358b1e49616e208ddc5b11924f4740d615eda67953004015b0356d0073aa64a0d40c0246f602a8200908ba3f3d5b2f13a29a786c0c4f29bde99887e10405a44f2999e7ebe104620ff068ba27b8a582794d740c334ed3c8217ced4c5624949d0e31682015595529a781a8312322988918929653c4f690c4fded1c4706e3a3180e36af8d4162a7e1a08e7e2a1ad79ecbc6d07e85e1369283b1aa9afbcd48278f74f9441096b67b164587ade1e809a8372d93c2c2785b887f6f357909f5e1b0b62992ae9a8215b08e9ebe16062781ade2c834ba35030fc07954854c9ef62e8824f870f4756cc43700c259e96a78010692d062c772784f4b07c84b5527882eee73a2a82d248686d3f9d7727838169b40eee01a99f803259289603474f5f1957)
(br 148
(k 9 14 0x4ab8660d04d480da9033090d5719031579d15ccc2b8486958024048f3e4627cfa2b124584ccc1f8173e2a198662c05cf99256121a0a84fd48a8155f4f807f72c573d1cec4e02b521a0543fa20a272d1c0d57192a44727d93521fd0917cda05432bedb9f01a3392269e0a08e7e0ac5928a5cf024621fb116660d22e944c2b87ec2e7c4599a243ec5d28fa3f0fe2c34ac369481da5570cc1a090ccaf4a566e024ac8b1d854620fcae567b090d0f63d92aa87b8b710c55c22cac34ae470ac8e068955decfccddc1b5a652472bcf8473f08f0a5505cf89f572d25005336d0333fcd47063920d57026a5ec55029445a569eca1d81623c280a4611c069602a314755330c55cb40c407e8c454cd1cfc330189e85319d2511d524e93d5c9d11d3d2c028091c9612ab998c83f029180b3a1455d3c0091c54960911c11808628e2a004552cbfa458c49609213321c12d31162a3104a380203caa8e2a962386e093157a52b3d)
(br 98
(k 9 14 0x15c2b87958f58b6782c571886b9f3a5aa2c731f8e6fa630b0e6ae3f9d2b0c41d0103a6aae0080e9a87abce81d011641d35570b5b3d13c0111ec64e35004c674161f82dec310082d6da413ea4ae6a04715333b0cd525735004243f154d57c0084c78461ef24cc7a0951cc97b4f1bda879661ee148c23c2a793802030047b03ef00401632715c3695decccd4008ba3fb4cd40c940fdbc021e3789433cb1a81bd98cea985e0d2987e8e429b6a40d36902d35301026de015704c0236d383a010d4474e3e93ada1ea62c84c1fa38d454969ebe11c1a2a06f28045f054fe6637ab9a8a96318c3c9c160a81a63a90ecc60212561f93a463d298010fc35049d3d2749d53d7a701ada8500c687f850cc5496aa21504c94ea98782386a1a2a4bdb13a79282a4b0cc8e4680b4802214d72431938666b3aa6f6034ec3d1057cd4851e9062c0d5162a1a7f3d9991a2143424711c4bd1b164e83b090d0f0106ade01575b05)
(br 93
(k 9 14 0xf1f958a41587d489d138c85619095712c096d09e1442a7db4fc152142b1e272315c321f8199ad58a815a91984959b8350cc58331e13812191983227164585cf8130cc5833350982c541791c54271ebe2b4106d0f1062c542b20c28564110a4b418b33214130c824131a99a082a159050a121e021982432aeb60a5486e1319ab88f2ba784e2bcfa0928a5271cc25a557096831e560de6eaeb6138ae561393eae138ac030ab606c62350a962052bcf9284b574795a0c58290267c14158980614ee0b6121395e94acdc8f15e7c853695a087841129882a9f22e142d0ddb4ac9f15a09982a0a9882d2b3d84a383119b78621302462e65aae09e146f527eca18a2c0091d5362238481214b681258824ecb441010328e964605b3e5b418b270264fd484266da09666b682064350cbd91a12020cc652c0b2ac66db8b15230506b829181989410104f193d91a381601219010a918280673cb467968a91a7d4c785a03045ad9699a084119335ed1c32e788f1904ff231b83b1947272da93f69)
(k 9 14 0x1b95e631b96cf4178cc4147650cc2b47549eaa8474b11c263c2f258c65bdb0351325adc5882067ea1f9559596c241447698890091cec3e809ecd4cc34e7c3b31be8dcac254c014240501e9a98562f00a562d80848e1054b3d15c892b0ae2b92cad6d94a900c2b2d84ab9b9a60046d5c57010c0fa95808489fb5048ae6e06a60ec573504e78ae2ba5842118a51c2157092b204362f02a12961a8255d6cf43c741050a537f0ed0a030d39e419547054c28eedaca698b116ca05019abd9987b530f6ee536d0641b772d09d2f83cd54c0d5c3bab823b29380965036127aae5a14d1c9d274167a1fcd412a6ae063a14a7a5e374820148cac32128e0f4bc2b0c84d482d1b16dec2d9eaa4bc2f82994692ac14659d825973c828e662a7e0c89d0aa393ba62740d5c275751c0e80848aa3fd30121e3f572b0b2ae320e8cc850baaa1d0f00d0a7e5e02cfc668fdbc352e8187abad9e8c97b006857b9d04825375ecef3ba636a1457428d342bb9a6128cded3c0e74fc010062a8e5713a07a60a824570352101d31f457e509b50249cac11b6a564f42e490a7e2b8ce75ec3d4c00ad8aa2d9f8015b210045300cfdee74cda6d21a88e2a14c3c473f090d412ae0e9f53ba6298ba154714c04aed3250033a4eb489d530f0a6662b8cdbc63153f7b03a020a80412bd9f998078fcf4543d012f2743f3d274563d01575b6531)))))
(br 115
(br 129
(k 8 12 0x5a0b02de41e3f0c45d1f86806b50c67416f26e10b120be142c341d8bc753da58a801573101a317b2b81dd58ac4848780d850dc540b3d8483106b6ab9f81a370dc350ecdc161a26008c45d2782c94c902c6abe26f61a8355de41402a582404958e81b8a9785aae7e0086e2a1e23f11859a846f612158055cc41fbd87e161ec24ac1d854c4266e0a86a1dc689c48260125ab86b2800a080356c6178761af2155747e1d8047424ea318c4963a8f212a5a7aa80125f88f24b550da3179069f85bd8154f4281d8e8582a9e8509891561600862b20084908da189ec1a5a7e06832094b411ec069090404094b4f574d)
(br 109
(k 8 14 0x4d0149a1f5641c54e44d04d3537151342a5301c0b4d4f7b2f03a4d7b5701f9c9bbd86e39891640e3514c1c8283c482f3fad4dc0b1e2a046ac9fcfca66a6e3751a7e537b0b26e3fa9c484f730daba6848720b2b85e1abf895398d5fc240a97826357f63377905a7e02431bd859f95d341344828aeee0989e0501236a79681cfdec4f01c9e0b120643b096d8f39053920a816767e248638503854fc05297b1c6b27f2484e053b8901fe7b076cb96214fd74077567f0a0a26092462c4fe261e05995b4ec368fc1444da876121e2b1e0129a5a0cae612190757370d)
(br 97
(k 8 13 0x8b8626e05fa6b83e2418818046c5d64531bbd88f053b8dc00b16026a0922d1e084d4e613ae188799e362e1a1b8039b9886ef2f64b0e6ca03bb8ca098781cdc39848195d0131ee782003e241a70652c1925a3d88b869581a8db0cb418ce862ba7d6f0c4360e06c5c0c026f256da0c5346e5a0d83bd83126d982d018e8c46d2acb534d42105df403989b85a1083a68d84832092c83c1a89b2845934d46c35135cc241347445936adcc24208b9dc670cb41886412ee0e03c126d86abf1e2e061a7e008029a17404c400bc8090c8c4b4b1014d1de3f25077b0240b05c094d2d09a5a03372fd8ca048be08260cbd86a1304833865a19642414d3c4824917010d9251703b10d012038c8b819874d4b4f)
(k 9 16 0x58f20944ae81689950a61e0283853094d02de5ec174169af696054d4f62acdc3706e2a72264a8e40c1c89bdbc8538f0e12ed59a8c4dc5308f35e12e9bb185d3509acdf81a91c563cf611ce40c25fc370b9fc3fb28922e3a458dc8b2242423aed88be48b13b8dd949c25d88e40f371cc2a19238922358c0b078b4ec0415206c51c245e3c44838251e0ec124b42879b9128f112128f851f404d59b8a8b828ca274545d0653bab15bf3705c0a45a142c11b298620d88b9680a65058b45589cecc63282c4f6202eac4ebb0a0ca6382d59a8ca622a6e260793436839c8322710af2160a989bbd80ec545cf61202c6a61a34ec3b46b1876361a8ec545c0b2762663850a9bdfc78131d9b8e4151084ad7a70846cb10aa3c121e2e067e0b962161c968266e2c42c0567d0a9a170b4e62494038c8c40905f044709896144492812314709d8aee482d588dd949c19614ee397b0397b099681c39030b00c608589c4cdcfc24cf82b120a90a1e3f37054f0d))))
(br 114
(br 103
(k 7 9 0xae7e1e8c6336914e7ebcbe0ae7eca15f4d4c573d0464105868059063c552c0d169fb4928d2188dc1616a2c6d0b8f0fc0b8f690d02c0d25b482d078dc7e988b079685969f78388b169a8d80d07315717)
(br 93
(k 8 13 0xfcaccc5201ab9b8892b84a26821991c55cd84c6609573f0cc11bd84f121ec8e3c04449284ef68e198255d3c091df3c77208e83984a3876264e024ccfc412384e3c039284c6609572b0ed1a1d9486e3d8fcaccc85058acf602098cc12aeb6ca0061619250ec1689410fcc40fc0d046e0640313c9116923a3f2b3300656cb00c743b8f2902d1225c791209e48331e560c5ed1e7e8e01c2bc3c4c0c2c24884b40e01d1dcc2423b98e6de0331571704c620ca2c08cefc26605989584a31067c699c596a09f8760b02c562782c8c0c82c8c198b41018f00c73091cc0203315769)
(k 9 14 0x4b8f0a65e01a59e96c20b2843ad899e94f4c710acdc1a824acf6a6105940ac0c3d4f4c2315c46cab63a0183d1506a2a03250ea7ab65e4708b9d250f422cca3923257b5b075fccc05818068e3680d4c16d94b404a9818eab9f8049b8091d3f570162b13d30b592276987e9f574f11c7b1284a7f2bd33901f9687eaa060b34c96ae4a25807a625ab959e8383302e2496d2128a413cb494cd6c3b23c9e17a60986c9606e923d5d030033d44ac84c3505a7a1237c600e26162c86c253c0383c0c2244dc47b0999c5804e2c6cb4078ad7c0cd48916c9e1593c3c0c2c94018585a02cac0cd401aec666a730d848eab8b81e8dcd2b6fe1bc02b6f601fcea9b483f690badbd80c96d74f4d2fe6600637016035d551d66e7e7ab65e0f4a6059ec1cbc15838420f039d8a66a2545cb6261c494b6690b8167d4e96cf4159ec2b259d531503d30370373f0f0b5b3d1ecb6169fb481be33e8b8bb0b05e0f5b3d29808592e898181f88efa375d2b09e2b7b1ecb2a2538774c23ae965f42b3717075731)))
(br 105
(br 129
(k 9 13 0x3d0d45e0a018e84a1d173247610474350515018682e3d1bc8b2f8a8287a1d8bc74aa050b790ca5621cea3a270467a3926aa8582d5508c9da443b28f40b710169a11b294e873d551a469db051504641690422a859189e9506a74550b414d0945c87388230b5503d3a21cd42c74f40cc4068b87a0ec62069a1a8c43a2e5a09d9406bd43c14ac652681e290b934ca3a2702859e221104340b0629e0af21c5053424ca92c5c790b4c44e02c0c153ca5b891b480805b89e8cb399a86c3d0f0366a066232916d21a0583505a7474f40d43dbc3101057904b552102c01c490a889622494979a008070e8925f8a78211b06e2c1d0900cc4f43102c74094b414d002524f01b51017080d278189e21010b40f1081e680f0588435b67e9c1486c041a3a0f46d2c099692c0f024844f0b03891757)
(br 143
(k 9 15 0x150e8941d3b0e5124f0b1a48b2b00fef1ab680e3c3b0071e9e16f244802c4b69283f479d85a153523c2d041a8286a609dc78563a521a0d4140831276358f1b0ec8f0e9a8981d02c481d8906d0f3b8f1b4b016f62341416d201e520d8b1de7139a785c7bc91206d12a60acda1f1e7614c535f47879a84f07c7858180529b481b530305756649180741b56562d05ef9dc784808f20342c4c6d0fc00b68d43c6c01798f06c0123c6c2a1ad229c2e80879a94e1fa3c3c34069f94c0f8f0fca68f351b03bf11206148060153448981e94b8912261e84c4783f5c46e2c128346c0f09b780d0f4581a6d8789968e60e94cba731b011b61e211e45d1587af819a89e1d01e24290d4341e4fa7bc82589068f40d448789f2cd384a594b104b3129e06162ac6c44ac803bed58844b3d1b0423603b239956211b4486803009a94e65731ca03ddd5852421cdf456013d1b1d09570042a075f49558ae8343f02858230d2b13054710ac14a602f60463da70d8a8169191a43923248c420a53016913c0693e534f210a6364f3d01570364f2d0a69e1b210b43c0d8e95c27e4958381e4f0b0331)
(br 87
(k 8 12 0x3c8a91489c69c4038983f0389bc800868986f0389805e6342783b89385707018052a4fc3f53db0fc3f8bc71500a07132b80409828d29dc704c0a4ee393a7bcf781f8ab2952574d1c403958344c0fc3456a4e401869342379690b03c13056a4ae7e1c801054795d3c0123ea4aed21a09bc9a815829c487574f0ace4389294c1282868a8710295d3ca6268cb0d23690113c720420b4ee59c48da40f0967413c573bba3521530331)
(br 157
(k 9 13 0x1c6d5c5308d3a174c971c7390703250f43d550280609530e403710122271c0ce55409050718e067f3f1513a0e25824c7030fc3fb34eab9e81213802121eda878067ea60184494c3c4c960587607858381e39c8e82b84828012b84e7c3a3693e0f12ca004ae8911b282a0085424153c9f119c31223c8ca4a7014c98f2301624049b0147f3e3791e52475222c2406aed213c150b0fd121d07133247e8fa9390d04f1c858180ab4949fc8f1da914c04a9c78232938c469e0d69010740d0a5c40435035709c230770c4f0d0b0054f1ccf872230d251379087e314c36ae02278e41c7d4e87ed25301c1283e487f3a72060741d5701084390fcf42c1f90ce819a83ea9ba89e1f9c95c1c233a95c53350109094239d1482503a71540b0e3d4fa1e1fcea98a85d01feea0101fe4b3e1a4fc7505230d24e11829480a3907e052369a70d31)
(k 9 16 0x69fab8e45f83c0f3f5747a98520541b128f010031f521f81c0300bc8355d3c298043f573100a02570fea435a4ef1d83b018903552728d6fd122a48bdb35571b03d1d1a43404ef0f41a6aae1b73ac7690d47682071b6a27b7e06004058997826062a549129629818a6ae3a01669132900a9e7700a46d202015a6a4690d44c06ae1a052260a2b8db9d0353bf9faf0260d44e3c3e83858f29e0a05aa4030842d5c0349e1fdf9d81bba68031300ada06a79480fc54bc130d3c8584f798fa93907e1f87e377e798f04e35015707e4d3c8377e761f854f21f8eb0f1dd7df9a81a9af80e1541d241883ab9941dc96ae8f65224aa3c8363c17cf8582806574d11e0a4582d352504368281c5540d12da0e721881447df83c9a2a98a08ae2689a420692a608c2c0d3cc789a638265d8f530777523299c8183a168310d0726bb81257674c46aa6ae7e3b8317702e98ce9f8629aa6064b13e0e4b14c314d035532c350d0c40a98a68189aae5a1340cae4f88c82132b86c4866aba681a130541a57311ccf85806018680b2b81805e63d3c57968629a5f9b6633ac700c033106c312d2740c03c735573d25)))))
(br 109
(br 87
(k 8 12 0x66039ef14c6e6a5e0dd4ccc543c350d8a6ae1a62c63c29a9987439058a637350d2539d1b8bec71a46fc232662a7e1f8093f144ac14090e9b8130a978da36813c98def30c2a32660fcdc24e41c1a8dc165e571ba7e53052e6355707356070fd74a71a129a0395c11a14b4fc21424167e04aba68072b8c91a120a8f07e15c2534b402db413273f26c28e5098586454398486d1fa344c660965073711e4684828075d479580a36c7a785f1bc28850790a9e5b9e03e38261a9286fc2da7e72198ac1602432da0a328024e1981219010a8280096a782a16059c8de3c8c090255d34a70a85727f846668e51e9c57372d3f690d)
(k 9 16 0xd22b0c9c869129f8dc349fa3df81f9e94c5a8781d8e6eea6900e720c9b94e2429c49a404cc1c83f395f0b07e731e0fcd46d1f858db8e6e5e05205e3899b8394f1b8fe3c1f9c8721787ea66b1ebe18e26722985e7f398f0fda49414df4019d5d1fc0b473923cc71d3f9b95bc91e4787ed23689cdc4b7e0e87237290091e6904c6a7e3486b1e23ca42ce495e58c118a8640571c64e57e014aa3f3913e3c639c86d398f25790794f5f0fc9432aeb20294c6e4495c1c0053e3de4574d15c8e7e3a86e2d54c378f391540a0e0398cfe3aa39f8a8b3010e46e52f25634a3c391d4dc029cc495c1c6424028984e32c54120a81c64162402534b439864241d5c3f0a82a462245646cb1e0ac9eaeee056ba058acfc3f051307d0cf63f8929583ae80e6d2782c480788d139e0cafb69120f03b19cf2d25512da2ca541915a38da12e7c48aa7c79c80e050771e478aa79dc6d0cc53923f0144ebf890fc072c49ebc03ae8c8984d2d03abcf8ca1740b8e278903cda278f0741dc7331746d1fd387f31e04ec2a3a261681d5c1fe143c0e52566e3188c15052c51e154f0c6152d3f13c1604c63c4b2c548c147e1393c7e0985416be7c27c78142d3f13e242ba7bb80a8e48c1411c7ac4729e18c2a467f9e0598e7e008468b6d059f2509c238f084466e0039604e03971a4f230511e159d23c6f239395c4693c571cb4fc648b0cf09e0252471fea0581523059f0470b8f39015c72bb78096f1184e57472d3f2b690d))
(br 129
(br 97
(k 9 15 0x167af21549e7a9a0093c5c4f1e8a2364853c310c764f53425188a42d1b00c5a9e2f0e017e33d6f05c7a063a0b9c6108f40cc46f0f40de4dc0c8254f034d0b4279683c192105818bc482f2d0adbc79268318717017b13e896f016ab2101042fa2b0a46a1b3d01e6a0206c3c2e4d031d0213d1b0870e909a84266108d80988483d9a8d86a66016b9b2e2e7c0fe7484dcc4210903cca410b8426f620482e691b9882e3382de1f87e162ece86e3f210099f3f1139a9e0c6741609414d064250334e1b6f14d8889cd5d03c42122e063280a15b2b484d5d4f1a44d4102c9e04a2d045c3105c64311a42e3316085e29a058420b17c8b8ad745d099fa71948202fc4822e3a021a0d824271980c2788316d2321a05a37160b0410d0dc58c8245c8b02c0c155a4842ac5a08429e323740b73bb094d4b)
(k 9 14 0x2c54650b91aba1d1382a0a01672ba06a2ada0a27250d1c40a1d0e4823a9e9f80a36a2ca40b410d2f1042e3d0540f01e521a76158f40f290ad7cd4698b050a41e1b49405297b13cbc050fc0a4a4110a2f05290d0b7910a26030ba6f0d40c95ec69016373d750730e41074a4370fc0a1d0b3d351bdec24329ba14f6015d5041a82948680b3d868050b149042a8147e163c574eb3f373d1501cb690495343c43d74f40cbcc41d014ac4d0b89c204ec0f21351d028580d2685d740d0b82b48050b03b4d0d030ba2e057b13d3a0b13c15a5e485035040b6502cf4388740c169a5e036ca3d1d2682e388153dec191382ae23c80b6d208b82b4a580862031b82f121b9a4148bc48490a051943a46348dc27948ac020af21c86901918858b21415b4195b45406624a7e0148501ae94806225b446f1e12e93c942d2e9c4210501177b0f437650742781928056901174b018bd968b86eca324ad74170152329209b8e84d8ab2811bd968ac1680c8da494599165ad2827e0be2a7e10924564137014ceb68ac822a4b05c218b0169050d33))
(br 137
(br 143
(k 9 16 0x124101c91f95c4d01a271642096c79e06824010689c5831eac34d412258241a338b150515c158688ebf0dc8e1a2a2991c0415bd835b41ea88f646960a035b418bd83404964209824623f12c668957034c65f8a8263cb42680d335f91cfc0945ab84b44808960dbf2bc7969b615d34247b0492c090d8b2115c7b22c34cc9611c040d048a916094b812fc9619ab866090108e2a1a9986b7828bf75c510827e1eca46625c4812cf0e612521aae0245289012255c410d8f2d00c962b1ec9695010fc6d03ec52ae1a0de24ba0c8681a3d4b0f7eab10117d9081a5f8da290d150247b331ee2458908680801510248b191e908ad2c14478188e01095f88ebf31c04239c814f52c04804965f91c522a0a14c7868592916497120181f6019486ab858ae410249a368a2026226801310d8b210561a2b826091886b697e118ac345415034ec158b0cc1a620a848083906b18ab3b1062c5415094b052fe83111cfc1b948cc12a5c48126de783709290d5711202472bafc15d1cac09410d8f2d0dc19a240c96ba2b1ec8b048cd2c0413188a466fa8dc52ae22cb4fc34845704655958a846376d0d05212330ac34040d03445916326603967b0cd5d2c175e9c19bd818a24b51c7918dfac8b27b166fc0579095217b3314c0cdeeac145582c7848080121024b41062cb4fc04a0c7956190261f93108e1592ada03561208404010cc2682db160a1b1a104a2ae23afcab4584b013e8376d5c0945c7968310487e409ab04b3d578b211b)
(br 87
(k 8 13 0x9d0533056019d57001ba8054c1500828dccc8c2b89f570b04c424e884cc15b40b2b09c33029db63998a812c90c484c6020a0648d09018f230d08d1886a38310571c94239882325064628f8e5a678152dc70433a6206660dc347701219473b8dc34653b9896ab9f89614c4e350a606629e1895c0d494c40cfe7415b78560d15258a623010562a4b551bc2a048c4c6c7018d06a2a138c427230125a78281b94c7847033f0b7908c032509f4f5d38808420b062ba714f1fa386a1cc342427596621ade4b0ab9f0b278ee512101574d)
(br 157
(k 7 11 0x248b28bc809473c9c8a60625a128e573f13a8e4e9dc0b13a780a589e0078c13e5062c9c64802ba09e30e601310c8ce2d5c151560b013560b7d3d4312fece8a918283249fea02464b0293923478f06646252b816060c55cc7189180957770c4660a8e4571909472d3f0d)
(br 80
(k 8 13 0x31cb4128e57075c73f0298f3a008fd5cc4274855c011624e8e12ccd5c13c791a78894f9165a458ea58a2f2d1d2c9c06e7e2d5c11e748c63cf8f4111c6621054b14f8092c6399eb89f01001218b13ebc68474b750553c8c142d0d72d33410eacb334705aee3b9993a2103573f0d024278f574e267b749d41474b002035922d3a210d0844110c5807f7945a0f91dc9ee665894770d219d4b574d)
(k 9 17 0x243f57310968e13c8296022e8dc7e018252d5d343308b04b6829485a4b4701641270631d8a8248c14040b04c1333410c44f0590425347eae1a0e296574d08f230100d5c2b9f86a0a661a09d2c5708c5b1e270d0b4539d3d31c760d434cc138692d8c14054e834630ec6c665a01bb6c72d36e740cfefc31a595c02998a40762a460a020184c1f9062ccd5c367ebcbf0cc31032b88e23b18ee4759bf3f224e43f208cd26a7962831220803fc9efc2d413f7705a824f13c831e4589d1500d88e414311680cfc8c346d208279d232744127791548f23058ceba91828579d3d0c7de2741bf08202574d4b00105bf11e462486618e6a319d1506bb68b1889ec48c14776691e469e0a91c158905a4e05007131f62821a18c8c55004630d23050473a7a08e2a9d4d3c86606a380a8ff5234f00a2a31c789c158b414b11e2d4f06d799d066458c454348c14e40d456fcae3b85f9a8c4548c340d2383518bbab83b1b11d8c4711c350dc715bf2d0628e2fddc478e067f9e1f806f2892b84f47104164e82d3c0411a782c8b414d4b0230b12c5a824e066db161885f60092ec48b331160b4129f1c9d4582db4548c14033f0cc01fae662de4b016bac703570d9f25)))))
(br 97
(br 99
(k 7 11 0x9c126e275120c824cc741c8f0cddc1b01c64dc34891ec326606413120c8de12663a01d1e128e68e338b22c8436321a2e1981b00f8802820580e8f19251700c66038c8681208455251905c261d353c0c99a2c030cce81b8b058241c6ee333a1582415bb8c99838e8108d93c6534250ddf80b4f1c432158b428887643b5612360d8e20222c64947d1d33173d)
(br 93
(k 9 16 0x65351e3a06536242103bb84d038c86d4d04c6619cf83bd9b809010186a1e048d85a07818620907370061904eb8061e0ca2c731a848dc48b8070500ee6ca168040eee1bddc31650cd6a3d824b48f030f012660e6e00812018e629011feb0409331d182336f4722c353984c483a048b433074733e25f46f042336f056b841cb010c41222c6412312d4700c031a8640626c40f32a3c3201866de622ac84da031681c24dc5cac1080a566e1b8323104a38310cc8e121f9a2e19445898fade2f3e0c86c3309b280d9a89a13562119b79bb69e20c71cac78905dd3420866de3a188de1b1947170c40ff06574351346462f60ccd4e61909372d0655610cea3c2faaddd345d2ad92c7109b8123a2e06159560b062337b0f6e612ca6e062197b064245f60dc64123fd0126e66ee0e7e0493e8905c9a6e1cc240986c3c1904a6e19682e9f09a3312770106e2e826245c5f1283235214d2240b079bc78197ec35098e6120c83c108c8253437225f5b70c77448ee3bd394e12a6c4e68213744be8182d0b232be2e098211726e5cf826908c81e27120362328122d0639689010dd12062f820380e7a968b8f60081cca1b4825a2f4f3e473b85a0337334f)
(k 9 14 0xdc5fb68329a373f01405818d53403af1620201988c8668bc0d34030b5dcfc953c1e40c03471c73a4f7700c03470033500635ab16cef1bb9f928020e8eede033f1dc6e16a785a360e08f629e01aa8dd3464f41ec3874018045d009ec38dec43d06a7a0202d1df4a400801513d870fcfa3a719f4dc6c0d9681c190786c0c03121b82619189680b510706462510646279874480826211e87aa21e87aa30e75884dc3c858c51c6692c481a78b86e07175b29a0660e627e00e7a363301bb51686a061e073701c1b9e8041e8dccc1d74c4ac448ee666e1a86f07333f084371f8ea68c81b0dd65b4021582d1b3f1763689591d02d1b010fa9e33071bd64c47d14ea2020fc3c890d93c840c0f46f8c331ebe8ba9e5a05356fa370b3129e3e9e83ec8b848370b968ee4e82e666e0e1354c3343866b15317011b44d0b8dcb43b8d9e2189b99839f85a36a985c77070dc2e3285c199a8243dbc9d024cc1c74015982601350ee653f03ce8c91b8cb96de0133310019d530a4073317102336f039bbc9585e1dc6e26f2094250f17188121918a696818826f24e92cf9dfbc311291ca30e02862561896998393e5326833c94e8b1214d313bc39f78989d333179014f7b)))
(br 93
(br 149
(k 8 13 0x623327c2e429dc9663c49c9293e0584a67cfc4a680be6c493122e02062f7022547056371e5eccc3d838c8f6158085637033101909c4808097b44a3801deccce4312f81c5cad7724128ac237b65270f646118581384bd8ea18bd85a39f84702a6209337b0626626149b82fe59d84e8a838c84a090ca382a1d8d43c0e27120a208118aa157c4e1b856148b8940c2a16f2214fa4612cac2b3d91b28da3e918db2a3688c0782ec5052c129248c0f0557c6a0b0cb68495f4189170101d8a929184e6305424b10e4ac448a929d878fc058243c1046c2a76195f19e462b04a81b1412d17478f)
(k 9 14 0x13f8e4a723711285b11c8b815249ff840540f84cc04838551c248b808e81989a262c1918bd85d0f038643d82784cc620240eee526e0c9561231234628b211ec330826626898b048382633458c41a99848743c5f24224251658bb82609839bb29388e3191d2c72079b882e106eda49290f362230261470fa924745882cec41194b01009e1025075c091489683628e2f1e0251e1e225f4c944848386233148660275ca49614c2879b87b330021484d5d8833130048f12fa0d454625599809ab293721409026c51c09648dbea7d2148e4bb1018f170504e6e1704e6e2f85e3d047b0ac1901cacdd04c400c745c0777274ca073680e65310482a32bde39b80622c13d6560acc40719049ba099820c79a86d1707858da412f1ec16620822e5a1188b3d83bb95999281c84958725a158162e261885439070242c3109c62125af602b0a848b73c5c831e8e0c45c351881e2eb1c15639ad58b81826030c42a13650b194414a8c641470cadb0a2f1e0589cc7188ca3282c540b8f6d1737bf3f))
(k 9 13 0x2f85c2c790bc78172242fe20b95a8ae88f899502c798f00e4d00bf147a88ba3c4ac8e20a8c816269a818314d05a3cbc11c794c534d05c172d47c68c4242987992024ac141c8906462710ad7724895317330620909d8c143113824c618cea982c118289c163184c7bcbd80e4d064ba2704e4a560b7b00a2a00fd17268c89a051525890ecc631825e4250a82a67854657c23368c6121e1122a4a2083fb6d630b178f4b012372b1e412820632b253dbc8254c790e47519094704a0971d4deccc8f0e80f0aafa98dc2763d4c536325bf7f04c0605c12062b510070503b7d1545944123a569625835030035dbf631c84e998e40d2c940334b0483aa818090737191863731bc8477d11cfc3f0e94ce46e12095d433034b2b7f0160fcc7392f3858e96064a00d2c6407ecb7e4b0b0721d1f8484f474b0317593d))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch216 : ClosedState 0 238 (0x440304000000000000000000000000000, 0xa1818000000000000000000000000000) :=
(br 107
(br 133
(k 9 14 0x8822a60557d042da9453af15ea76a52839d80e0781d7c0446e3a1f4a320610ab60789e97ac7f0764f4a0e2d82802afbf84f4a821a2bdfc45c28dd6cbc149582a82528de5791e6a82a6528a4740c47892852083d2868157f2f0100cbe8a8287d150fa2ba60e85055044280d346e0d0af4c1a40a524a12423f843a6699581d81e988f269d83b7d271523c21028037f857d092500a417d17d340f139b84e1232a60a9921e850245642079040569f4c1d8182495550a0e13827197f37a5471166a2a8dd745d0284811190481283845546eba02316424a83b88092b0441ac5a0af82bf8855d1b80622e14bc156c1b84a37d72ad6a561e026acb60a048b5350a424acb6420790a9a1108e762380c64544d104ba29010221e08a6bf9aafa99986e5306411710428553357f07d7f348a80a0feaafa0e37194701c1d1b014058510ab66e03815bc543262e1403cee42ad93d29b814643429bf80a1a2981e52939b81455029cc619f5576c29428526673c907190a4a6055b0900e0d84c07e8d454457c45a14144ac28162715375b2fa9)
(k 9 16 0x9f158a5372db2852846964e021fcbaaa0ec24092f27a9110954b0bea4463ca903b014b0bcc31b84d48884e3317c320913a385f529e0521352b60a082c3474f006332388e33865a866bd4408ebd2c26a92045f6d331111cda25364befe0951c253f88ff547d90d412529e025944e0c82647275f057d1456c47408292b4cbf952b66ea612cdc01548880a049ec964ad32156d4c0ac66a4a96500c8e16d2ea4dc709fc9602a91106a3b08898b60c8edfe643b16ea4a91b044251ed6ea4652caf1fcd5a62d8ba322606018320cbf8a84e3bd3470524a1909530f1d06609cf2a4b41311d52169284e48a9093244c9c1336c2a9057c640c0fe80c240bea73c238caf94423813539e064cf27475f7d1505096092b29664dc090552d521092c190521257526eee0bcfe8215904cc04e5f4a4b1512c7404150da03f57cf62a5e0c8b2157b331ecc31b8a84d4888380ed956c15b2d29383b5b1d07b2b5b0514a4e2f82a094a1052c0ca080ce7a0c7d2b48088f4f09eca37a54703d878be1414048645e0a9e770d93d919387b4f8f00c8abd9182b483a0500af59599a2f5b0f03939bd4868208ca58761045441194b34c7b209281a98373487406421ec640b02c2f82cac14e5929d8a816129d8182a32aa9e0ab4c0185285155f3b1ec654d1c0acdcb63a2d804f6475300ee152d6c744b531ba91ec254f259fc2b0ac0cbda794ad82212a799a350c86b170a149b8034f05242ad929591d55745b004197b004f7b7ca12c069e524153334d))
(br 131
(br 87
(k 8 12 0x13a8b069e50418c0406424f09d23012750694fc3c80eaee607e23310104662127963004b6839286602198755d2c44027241c239fb1857854cc1cf2960743c20998128e1a82404fe95944587e57199a800ceab98c5262421988e7e0c4455d3c19f788e57194b4d0032100e74c44f3286a3491cebc86627d3c560492c66224a188313519bcb683579044755c271a8c74c3c0ccae6a090f0657c1995cd4120d8cd4a1eca13cc6f213c455c00b1849386a471892aae3311c623385062f2021986af2529881ce9f8662b8da5714999a89d332b8c81f907884330cc0421039d314d53)
(br 80
(k 8 12 0x3a850714a4e0a8e9b82753025275302d912711a50319693a780b4fc9cde9427534706f220894c3c3254a6f224e12829db0a7249c1b94ae83d48483b14848af8a8251d4c3f2983f0d9da50a61e0483d499809578de4404534c3077300e0681a694a786f18874fc11004224f220667e4f5f2c4255d9d4d53044330e8346f18637092925412660d9107a9570022a89ea44419b6855113e92a985737088e8822b9b8682936d481aae15d3c2aab99888385245a085269471c4034ea9998820b4dc822fb0446e45a08ff48b4e80e035f33574d4b)
(br 157
(k 8 13 0x9d0a98d4c32d282131b78a54c243b0653f4884b78a74a29330a6022984a010dcba520e12095bc19b78086a2301e7475e6a4592984e9e0ec62a6a52c99891c31f83a3fa70338553250947152de411628b072929416b281ea49c6f3f14a5214d48e868312444418a6ce8de1a03a7b981a07057898cd44120f224d290f24e3791cc4ab198a36a0786f4d5f11350111d0f08644254c32868def2168d5341b3c86a3a223c8255906898241ea55c08aa86e4e408fa4aa61295c740f09caeca1a1c51c022754c95e4033c95e37150e8341c0e8682215332780e8dacdc471338b4d4b)
(br 164
(k 7 13 0x76520a55c5e0d034cea4528042701c921ae98e8261b318d646a4bca94b0029603a46a4cc0980c1c0986ea6440da5837523aae2212cb53334cae3a1e054068e1d91ccc1d573f03b350106d1c1d8a4041547330364e2d4221e6aaf22a614c960601c42e2338b0911b470690a4f4b09ee23f0048ea66676178295314ea4cc531f93c4f1157354d)
(k 9 14 0x1a66408fc04a9a974c3325b483f536f0f2a61d024c67e9151024a4044b0e9540712d34d3791e6441ade0694d484a89805e4048a48496a9298e86e4f0d08437a909cb3215391571229d5304e652fa5054e20d9da5806ae0681a0e95cd41114c223a9113c349c6ea4019d84da9529a9994a1497813831939fb2d29780e960226874078881c714d2f00e3a270da90013b1512d529a29406441a6614e440d938d4744f0d579faf01d4a42a98c69625a9411a90844b04c2a98e8c6a529aa427a75344f074beb29d4a4f084273f4e9234ea61940e8e27d494d2f642b8498c3fa511cae9610810c5a6c280999836141ea49d12c009388426ec07da5092191021090254a4fea7e8ea6de0fb222aa69081c2ba6a794803571495e0900733036d0828e9e960fe4ba07a74f20fc9c209d878493a414b0113a0601ae92c09295712c1b2740f4c311e4ec54018ec3c251d4c027247904a9c2809c908838362b86a7d48194240401330030953473f001a3e992d4c239f9961aca8208ea61e9d13a7d2e781218e995c6300f4caf2a52aa4010487fa6a63a3493c4f534b34cae6995e5408a9aa4741127a5e681a606423aa61e476a44ea9a5aa8120d318699fb2812d311a52580d0701d7626c588d48125714a559f94b22124b2112e754dbc299081c574f299f25)))))
(br 139
(br 138
(k 8 13 0x6c6a2108e33191ced45b19a64337b319d0473d819880623c28034734d3262476a0d457031ed32636a426988e19bdc29a6960c8328e3308ebad30a442f662073a9e3c80c03056accc3d998f73a6a0cc3fa32198d42aa58c8117b1ec76194bd70963332258f219575bdb054020cc94f63dcc8882a7b2d8186f0080dec3d81e9ce9883d570629ef62e89632428229ef7ae15d3e7c0455c640a9498cc8154b4c95cf6b76a1e34c0d90ab91c0c2901801aac89fc9e8e1193de42108e149e9625896da3f90a8f222794999d80124452fe2d90bca1be75b452f66600406111d1bc01b790845fc3d88a7ab9a90a4714a6403258968eae4895c7be52143f60a9a84b150333195f)
(br 133
(k 8 13 0x23011fea41b0b70a690106881bc8640f355f7f3317c9f69d32cc5f3352803088781e2a44556cc5f022be1e66feae06a2625571a682024066e01a08783533698b6120afe69b49495e0c43c0a06548c43f2156da6460512a8887d49abc876114283f2dd2876a5149443c290501090840f03c840a02294a53706b4a421e04828180a549443ca95511571d0ccb5428e94a330cc0190e99d8028ae993d386f14be80a41e300c4202454060aaa20814018490b481204ad4b55f3385250be6652a3c0a27091947)
(br 98
(k 9 15 0x22788c7e76548117f278fd5cd57c098c403574f348c63b188ae6a1988208ab9aafbf92869012b8ae4e98bfad8ef1c234b4db44e9e7627320515b3d0f0061e653f15c4e0489c141aab8428442bca6b52129887d980a80a12760540a76079ad4e78993b310947ed327230ae06270df525496c06ae6a008b606154a2b69985319d1d0cc01e79d8021b9d938666f4280cc4689d8273b99950cccf33c829e333b0e23e8dced3c9c540748c7f4f2b0043b188764e460a80d3c94251c1d1053afe3fc293a4ea096da41c49dfc4113875231fd3c2495328e1bc3b138e9583a40b18c61e4a008756ea52c092149c62952d8064693806633a03f8508b19395c0184a38c53c0882a11632700c047789ab8110f2740cc6042500ada21674fcdb10b3abe1b6742285630f1316c0f9328de039d3135012e8ce81817e1441039d3f15c8500c6f859d5d0af3afe1e6a3288527ae8261e0474f3f5d039d31337b)
(br 153
(k 8 14 0x3f85f1be14d2027f3300c653100c030898a7ab866579909eae13cd285353311ede0300827855b0904e339915009114ca7a944f00da40f52a6616744f4e81e66ca62f64c8fe19b4808571909e1e12060489e14334c8647f278ccca12428198f4f13cd3a6278cb4a3dc2cc938a93a650cc3365992787b690307b9d331bcf7330a628e02a4e8e030440633cd46d5d322744c1547018c48f0fe1b52fa9391c621254a94097f06b4a7f01294091abf818a5e31157274472b84696643c470034a1211e966594270c6152747274c409d6e94274729436653109851d)
(k 9 15 0x4e42138f4275482532b70a0323193a582494990a4253a7a044964e008a4274c14690525b7b11c5b7b1ecd42403089a74d336a11cb642bd848154709e2a5242bdcc9387b6981a1674c41f51d3c4711df422fe1bc377f1d48c253f9487f8f4f47092141b7f07ade3e8f5d4371286e32fe8e294a5755516e148107a33b27b4fa94b0823225848821f76c12aaea089f6140d8320696473da799831a949dec6618c9c479382652763e8dc278f19479902935130551c6ea38040c0a56cec429d8d8a229190ec1e9a75e5b3b1b09d8c81528cd4a58a56308cd3a5148a83f94a94ec9d14a94644e64138d94a06159fc02110042236045bafe066a0476c2a47a220f9b31b6b63d9d19570646f14958a29b146156c139184b4a0fe0fb0329472943d0960f92919044030883ec5280846ecd43d057664247dd8dab848e87f1286a2146c056c748e0a54b92632dbd81915bf807c8549415190540d1c85044039d4f7b331747ba51ed3c1084e94740892864b6feae0a5fc111d0742923a79284fa57bd32ecd3066de2a8e02794631317412de1b84c54a419b785463117b99310f)))))
(br 99
(br 138
(k 7 12 0x20b480711429322969230ec321a3d9a5a6a94f03266064ccdd744f0acdc070449ebf0a1993c855f1905b69410ce162c41118823616e21e8b62f850f46e0ecf43b05adc2d48e9324c882fe01e9a79322101c03b50ca79e9163b214524119690fe2f8d84a06db3b0541096b8c588e151076401b68a49d45a0928c99aa86616c65fc16a74653c193757)
(k 9 14 0x887a6e0942fa9111bcea990dccc6f3a8bea4f5544290a2f2ad488938953189f52231e1e8a485178f48c209fda63d4f470a404979181fd47a7d4806660a036cb522895d52220c89da9853d09c1605818243d1915ca52b022ae3214add49b82f12b4c2500a2ba752220640b368506d16029d8b616408a466a4f48c740828e320908c0941030513caa00c29e89e0081e5f7f0af01bf99aa8aa0caba7a0888222a93b0a7a3a02c5a27470242fbea393e51a9050bcaa16a789e45d2c2856a207955f401af3d0015f4c9784628d28aa4fa90ec411933af15532154cd06544429214aa6615a6694dc541c0a44e7d1547a791e4c8bc148f4f3d01419332a48fb24c899028aa3d3c0547ba94b488ea90c752008632fa9055b0460208c9d1d52d20c85b6fa90cc5e0a23c79ec287a2f1948f630d865a40c928f42509e4e8f19694705f8b0c832060a662c51e32ae820c8661a43a522d97d48a8270d866a46657a5370d0f62f111e8ea5b02c63057b690c62211b4a88691e91a743d348bc361402d6dfc8f329fe142d8a8be05adb8978817b00aeab6d282275fc1c4834e51854c9e8827b016051391ccb483d4c9d80ae580a067609cf1339a12aa9ef8400c14948f0b23c25041fcd2762a1fe9c952571274f470dc222a8e25e7a0bc3a63115f00d3d850226f3d1d18c8e9e563183a63111546f8569250aa7a0dee11d3d3281a0b0a0e80b150d375ba979))
(br 95
(br 147
(k 8 11 0x521f88cda574f08e7e1f9e95e943c8755c0b3d04f0a070a84715093fa90a4ae07444368b58c56a4871987a5213d495e96bc09dcb6f316302a8e630052315294f0cc520f4551caf4b323286d2bbcd480e954f4c4410ba621d3d290de03313cab82785374522715a90f0663282ca521677acc4f4033c85a6f0198ab90a0589c56a4fc211521a4e428aede5a89c5457030f05415198489c141b0fc340846dbc2103571663f03e4296315a90b915b)
(br 151
(k 8 13 0xcdfcc6a52949c0382a9a0d4f0f43d4f04e0b1506d7b183f150680b1506d7d2cf82705004f2220d40b1a8cebdfc05c78458e457c0f088a7810113422621c46abe439983579577f0ccae8fa57b07e00aba153a459228b551e522ae167a0d44c01199f806758f442121fb186a260d62ccc3436a162c153f998356f5722c63090580bc88b22ccc5458a48173602058240c1084c67170b220a15cd42115674c4214cd5433004670ae2578b08421570b4d5b)
(k 9 13 0x14a0257054351da9110d4f4079103dc63f1180a0e3c87ec603d79e8afa5076a41f8084f5ec6233e01c145288c040aa2c8f35cf13d483579571118c291983c8af8ae01456a47f04602c60a86a3b5222f600b3f01548aea91d00cc274eda6aae36d4bc8286f00ce81ac5abbc80218abaa43c0be66c926d0c43aaea93f6501eca328621d0f571e418ab82a3a1e91550120f458b594fc0590eab9abced824010cc54ab160a7ab609c122309c63328e3d8120a17cfd36a405f57939fd2813afd2918089a1373c5f3c93a48f2fe17c8c09cf13c632f8da949cfea44405b187e0da502a090733c9d6d529f934050da916b52a5af18c13a5993d063271ad480fccdfc3fa94d1fccf09cfc357fa9115f9103413814921a1981ac637d29fb287e9a4e8cc270582a55c6848683379124026f0d6508435cf0fdb536a4318841ac589aa4340d6acab130e2b24316661084262016e237520d62ccd3644164862c8b048c4748b19899d90e98aa4548d8ce45540f01a4316068715933910511626331888b33674c41f20582462c6548120b010b53a0b31a53f3d5b85)))
(br 91
(k 9 14 0x18e648409068124581434ac37868cd481a318369c06cdccd283fa9094326603f153899d3d28fe0cd48282f99bf87f529a066a4478cd29ec887b08c2a98a6cc908090d0237249cfc34640c99e7e2369c9c35eea5a41f8146927191a4c6197b02a4a2ada86465bda941f8cbf989980e67b28aa8fb51ed5232a3e9cfe4e3d9fcc5e4028389c3493968a5070303c63278f091349579174c44d04c3b13cabc83247b18681eaa8fd74c7ac1e42aaa8fb50b51edd190762a190358c9c194fc543d0ff3574c7644d0143427189f87e23697b994f05f912105f0791a501252ea09d193da5850be4a2f8cbf848848c9ec311f93485a42f82a3c13b498869270281f1e570d11f0a11e2a09257f7902d328073a6216ed82d5403574d09c13c90cda669e482d05b99fd5d341904832097f05074f41046574f0540a9486d487a57a515c5527a14fc3f69084f4242a54a4e311d0c5fc9e1f8127a5709c070784bf952a58503c9a9f4e561980e1213a7809d3c540e120fc7b0a4f3486d487f03f3fc28493c8d28c866630a4c619ae9884d174c4b466ecc28fe09c8da40b0c79a4e7e2a9e0781c273f064160d3da59937)
(k 8 12 0x318253cab8852515de4cdfc248692a5700ccc7501790261a069fcce140b1550a6245a14ccae9ab600e0a8f1a89de407088f29a620b612bfa6aa82d8a8120e5203bf82998221889452f79fc4c7f529983aba780d188484f633f9160521406621f814056de40b4429aaa051e5fc091890a019fce829538a80da70104aab0b16b62a82d5b4e994fe94cda41a8644eb607ab615bf94cc852c8ad852046527ab732621580f2b0266484328ad2232a440914879eb78fe079481ad89915878092d024440eca0a4ac2d01adc8d2ab8124a4ac325b3b0193f24852b6774a0c8acb62d948a82b0c88ab8aa0d55c0d4e939587602855910b155b79a937)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch235 : ClosedState 0 238 (0x440184000000000000000000000000000, 0xa1a18000000000000000000000000000) :=
(br 108
(br 129
(k 9 13 0x1d008293b0886855cb13c22e21d864152c110299432bf9a8cb160c73a296509c440084f0a0a6684e52ca42889586898262744ce26a014e4530ec14ca6a122c4029c84bf84e7f754b0622a633f8e202988e2b2148c4e2fe6a55885d4bc04c62ca27a14964f62428ab05350909e26098288869b817954fd3c4f1fc3a1e7210bc456222487fb505e9255db35154262aa17d417a497e44a42a908dc560e86e2b7f390f0bc4128954852abe8adfc429a8ac06754c092fa74110ec240d31022765993c657c319d2b044120ec4cc4319d37007955fd0a0ff3b029793b0a84d58281822052c4214d0bc445f05329a83231154560f5322ca20a0045a6205d556f6d1689b2ce822104447434188240c094b0c4510125b28622080812969a1b84dcd03506c4417505a021b8b4c4bc453d5c0e53c6e053b088760ed943b058504f1a2226278dc2ae2e14142236fbc298e20a4a6a2a5e168ca0d44d4c13376f0216f288c85f2713e44c455c2d4842f9d87842ae22146d46e114e8291917c19e30a423226a42a60be0ff089d82b2aaf8c82818a611156149ba98b21d110f13c5715d642b1d1103a7f14818ab253fc282e9d8e8643d4c8411279925310c2a68138a8ec3fa1d87ec42c5b24766aca0aa4265559a84a21138c85137ac87403eacca0f9293b3ad56292ac94653b15050989)
(br 133
(k 8 12 0x164be3c5c00cbc2eb26e0b9344e051033f034ac442ebec600a028b868985e4285c34dc3f014a40c05d7434090057d095d29892101c9f8185faebe8aa73120e048847113a88a31e6e59856370263c34178684e6f120eb12550263d24e4b30681b12478ab1272be018126e0bc346f12420afe138be2e04c07473901c763905c2d5d0289c4c34ac0b6d45889938696a0a8b4264efe6e0e5fc144ecb40e7e1f8e456109b828185a82a09277f3711c0702bf9c8fe0485a27135d0d894f07209a79b83913048be3c3f9a8a4725597c14318d452021b8374f957f21030ee370902101112f2fc27e19b84905397f8953)
(br 141
(k 8 15 0x62092244e0b9f85624968e8691204c6e2d0d448b80d0ea26d4ea92ae17832312144c343109443de6c826216c8b89a0d7b09a625f62ae05c261a0be21171909abc483f09c7ef637448680c868a70d4117c422e084c427b20844e070d17c429af7621089cdc173d87bf10344f2c923d9dc824a5aaee69e3d8621f809783a3f1969e4e279b67e27130d01abe00834659ded9f8184e01018170e8fc3b8993af8695813dd4bc1a4e6ec605ebe0f8f00507986be76062e97c48ee5f1248409a7e21b15f350264e211ba78018c908be2fd749c4e255d4c8109d3c062b13c1785e05641a6e006beb21785c0411ac9b8321b1e408321a03c423200fb10d38c868b81210f78dc0d0b8f64a0186e0d1921b14f574b)
(k 9 14 0x11e21b3014433a0c3bf01afc785e4904d9401af994d6c4249b89285039d530be6d130aa0ef62f9b63c094d476be026acab550507612db0f033901e771723c038e85f418f397f012fe448123a04828b908198f1fce403478ba5845898b86d168b83206371dded8c17c289d052107b47af819cbf9f86815800d3d894e1a7f8644aa8b89d44b293a89490060749510da0305217f144b34ebf81947068ba586538c842e561ea7b2b2eb780c5d3d809f80080c8453899963cfc0029a7ebe650260101af90d89a80f3b8eeda7e1bcdc357b1dd74194b2b9d144033789535700c5689056f63d92c7e06095ee242501c1f8941d1c0c01a381e265603271074701c07052981c49c80fc99a4e0a2756a06a63894d347100c962f052d4961c81a9f186265139f9bbf8ba271f8b12e898267e2e0b8e404cb129031700ef673922702958171c9960905c4f25744e05892c4f60b594fc7b048285ab10485a857b27370d0dc3d85ddc510c4bc47172d0bc17d8843c22e02108628e0eba0845c7726bd8133db2996254d0323113172d174a22e9ed4c040d3d8841dcc3d9f85a03377f00c513d86e8190a9842206c51c5c640b5fdcc530b8b4641903094b574f))))
(br 99
(br 129
(k 7 11 0x5e092caa4370dc14ab548e43b549ba9ba8e20bf1c7f14b8f7865ec5580955255303014138a8781788938320aea0221e190582818194f570d22c5332814ec028a61e766e08d8c724582858ea298089e0b257b016e20943d4c151d816e24284f1ded82554164a0a06f222d54a618cfef2161e44f255504a16e21d5554dec0ca7436aa0c83612fe1fc640b094f574d)
(k 9 15 0x69b8a6170a61cba872206c4722f1e2a14c05a39cbabccc8fe14cc8feeb14c2899c90dc171e720280a0606c2abe318543d16318585f0101ebe7665a38cc7811e8f036232ae2e1a56133023aac8785e1a368c62f75790bd3206c1adb0a574d06ef215cdd354c118944779005071502d342a8591de78dd41b82de4c68f9939a90f24da905c4d0bb68683b048aa160f7916a09534d7f0fef227465340c832fe9a239fde45d0d390aa71790b08efe1c88c1e1a5a89c630b790a70205b680e4eed54dfd34ddd4038a69b523c82d059c92bfbd8a605f0538aa92838e201c6e7612848293aa6f2148640a1a060681b895fc6412bf84a681b0b034fa51036c4106c4941c64212382d19250917574f1350a205344d254f03425710316532068b9581a5489e170d03665b4d91ed3c5e0d5480d87998101eb32648c362abf2643564dc951b876c6850dcc65e548e6641298ce43b1b42df872bf04abe828518cbc25990d015638100664375fac8b1231c928993b2c4561697c1e4a321a2f1e042369a0846efc03ecbe321a019ec5a04865340310464353c078c82f8b494653c086044a086044a9e23c5a2fb01f62101f21683c1f65925b1a7190d17c1e211b175711))
(br 96
(br 107
(br 109
(k 8 14 0x518f3709d1e222156c591788828fea61c9caba1b8449c3ea540a724a1fcba720ec449c3e9c828a8381542829dc3b2e95c15051b42f158f3711e2a2b8c91a730cec842878dc65ec138151e2a5e2202e3c0b1ca2a0a9d87829c8685951045ec0b390ece6ddc909eee1a9cc0e6e289ea0d1b11571bb0a210dc3d56a69a1c8157f2d9b87d03676730d072541a2f11054323f9d82a8e6c854a4dc9c05a557d07089625b370f01c220bd6cde140dc9c37551b0b5d0c908879bc78361cbfa98957f0dcb616e1774a4850881d1e32064fe5b55124b67f0f0dd3c112d95627372f150591)
(k 9 14 0xdc990565a0757170d45a05cb4074957113ac475d022923b220b80a6bc284aaa77014932a13f026d05cbb0bb15d379129211341a390e40f0681e720a371742f0d1b90c8bf80bca48e6e395d02a255d991040765a2a4aba1a0141c1a128dc0b094e575342a8a4152f37094475d029cc8bf8320382e223602c5c114d0b4160ee67f574f2641ccc8447499170724a570dc7332114d21417429dca4fe175fc27054147f0f293703c0a724c88c8a983ff5828377f12a99caba2d5560c819570a650ec13aacee143b1501828ae221e3a0ee1415668bc14158e8bc44053910aca0193d0a0a4a08ab86822372784293a78fe2e949b8443c2ac061e524f0882f14819570a076ac25030f532100c7f04f76526e1615474320beac762a055ff74151782c7f1fc5415035525094da179ba352ac1676fe1d92c280c078beac54a41644ab2aed408554af6a9e2a872911d15c211d9ed55bc2c194ac3c9e221089412e4835b507f2c894ef7c2c85542cfa80b21251d03c352153854d5b))
(br 132
(k 7 11 0x2a929f9c852148687e0f391bc88ae05404440a83dfc0f111644700c08da010bd64008788c8f02522f22a208a148591057b1139fb29220882a251fcecdd633fb324425571b1fd32721ea6088b124978b34958cc9fcdc2397932a64c888fe99393f1ea0abf8925e6e0786a630a97888681e1d844dc6d0b132068e5fdb42f110591a9)
(br 97
(k 8 12 0x64e69a0eef6224a02dccc4032984411298e8a6620cb745b3bb9a6d98fe2eccab6531d044653f310c4a62e0e8a62e29aa5dc00ad995fd34d41702e772d110c5fc00cfc224a1f85c9a42a608811774da90429a188420b00a6bf8064d32844756c6c030367b064365a220e0d8ba0201844945c213281c1080858737b0d807641917417c30d9ec191ec6cb444953412a68fc0b1702517732d1fc3b9682dcc1c30d74944d0b9b83fc924c325732d11174fe3d85c8404c53c1687444092f65a22ee07e77c32d1241c351dcb4445c1a8d982320b8254d2d0d4033864a9a5a22094b4160ee69e1ec193d88a7822ef5208822034f5b0d)
(br 92
(k 8 12 0x153c03484742105910008353c2cfc28c8844758c390e5545e0d9e431ec8532b5602a606825289f80e038284a073f4f391e4094e43cfd4c2880a5337290aa144aa172a7e01416f26e9e1f8760a1a0a80ef22548e9e7e1d2ac1e4f050aa0aa67322fe074a722076223a0423b1d2b1b83a0de44565239ab530f13c25390e85801244a4edba0681487c8ee81d008345276f2148343a2b5607f553b790b055b)
(k 9 14 0x52631565d1509ebb22b609a9e6271bc8211b02852c3530aab607a99c85a2a8c64e169f22fe10849b35303c534d1fe441682db45d3e640be453c4f17ad82f02a5f229fd60b8bce505a782f1705e5a1785a7b692217a7bf8fe0a97adae89e1dbf91a149d82fab155b050d02a0a015fde4594c8b65e3fbc8565d028687839551936242924349c1c9929a68553918c5d1b01454bd3206c280d4c8bdb40b7f4f91a904213c8644a905e1a7f4f4d5d298179f81d86ad828a81a7f7926d583f5b07e4d4f7f05275988ed3c55828fd6c34790fd36a5945b548917f05c941748978911346f915b2f0b6f22da685b1ca68de45fd557430cc434020e5449e3693c6e395d7f0625e42bf8056c0d1ca44f213c397f3b4da93f2443f0628b21917f0557f17c88347f791545e10c598ad8284d910fa4d912103b596507776313c828de0121402245549455ab3b4d5b1d0b350053907e6e421a095e44d0c94d1f9bc28318bf5344e1b9f9681c343f2980a7809434b53c0625aee0c4b53c35cc0d1b90209c7e9e1a5ac6220fe4f633906f1a0e2143705a79f94d341b9f90e1f9cbf86a176346a6e5e1b522a5bc3296a9a9ea98521400a79fc348518c05e40893e04de6203436390f1942239311d2b03c221f88cc402974c5e4dc0d0e9e473311c8620a062255d551b40211c29f80d851d4d0b5b7b)))))
(br 93
(br 129
(k 8 13 0xa52148ab0530594d4658b132b0654e899a82ac3ca414ecdc3293474651c802037b3f10b4e75050b0440a6c9b811014a44c48949bc286508898ca028a90a2b117b1da90268507e6a314d0c413c293a7e26ca0c724429a8e89c44b40fc05943f4d06a263101828580793b180c3518f5231c8938a81501c89480a0b0858e63b1938980a270c7352761c2ec38df88c6c765898a813050331372f00c2220882223a1346c26a08080c26e6962822c505d4453d5c5707437335949cec1d0bc2fa9270d55c441b992ca0585234ec084764f1a22262689e0a09cdc4f42a6814ec572441f5209ec81e137b111909e372f13ce43d888e85a3719a76ca3d8bc449c5f6385f2162c8b9d133509464393b0515074ae278bc159104413190f050389)
(br 109
(k 9 13 0x2b83a4a14292b65085279f88505130b0563c8511a4e150b12749428c838761523c64140649ec4152f4f899123db20158f2901ded25fc3f759626d290a4357b7f850b43f84e7f0a15cd07f9127054320a52468d43226bfbda78479d8c8469dc88988f190af588f19d904d1a3523c65ee24350d8352d07e162785630151e2618d8e4e35152f3710a6e24c791e03cec9c492b8d86d0f4283a1d93a3d240f5719890dc24475263c1957cd0351357026574f3703a931e08421278d1240707fa8cc4ec86e428568f490d432ae3a09e346a1b92465e18084c6625ec8947a2c1b18e6e00c48bf1e2a468982a1321c266e124de3d8c9c13448dc3297cfe3cd4bc44133d814058f0b40a0fe32f60b054166e7e9e7705f11070da6e115d0de3c03cec54089b43c074f19058939)
(br 124
(k 8 11 0x9cae563d80ebf573f09c07571fc2d4f3f1e4625d3d87e13a78a8462b0c8c416060a6e1b53c07369588b2b1d006871566e2a560a1b80b0102d32da2603fd6215033f06a26399880fb11908b73312c4641c3f5580b31210d40f1913010262be9c646b6206ae2e01de25616a7822c4dfc2e072b1d02e6e130622a063f93ceef67e7204cfc771dd3c9c770b83875490fc0e9e18a2c5c8400cfddc310183a265e18cc8cd0e9d5247b4f032f618dfbbab9690e3b01477271310e2732248137b770628b2117572b05c4927938920bcc4844e0a2493c2117573711)
(br 149
(k 8 13 0x2e648fce4312e8262e989f8c61889939787217ccb073b0e6d7240a099ec9c2e9c8052c49c2a520c4b45c5d3913992b0e42f271b402368980cf67e1601423653b06a3bc9b50067e166c8753fc8948e68d31bd93847390eca4149d84e2a2eb2c0f4885cecc61c0b8e4fc3914e58521f9c862651b42c5d744e647f02c4ec62e8144e5213814fe0589d8c4c270282613889962ac60abf9860d437e22a215d312f371340e0886f224e04c2a3501e26320afe0bc9c6a1c9d835059289c6c2f8b922038b8e494640f24472fe0e6442e4a26bb1204c6e2204213b1110c407d888bbbd81b3500422071911c22622e03821010c4b40e2e0b47701038bae82d0625aee9af60f2266a26829c5c217b5f4d0841ec464271080e17c331117357)
(k 9 13 0xf68f0ee5a0fe442d34350fcb43f031343a01974fc2c078186c1b3f0321f322f8f171e30a4107606133f07f32350c8264e560d45c130549cbc2533c2a0f3b09c4e663c443da4904bf9902f85bf1946517c2899f8ab079f8058947924038ea3cac4782a077e20899faf9c816448391299478bf7344c29b8132b2ac4e6e4585826350182633120c8ee3c143f03312030723c260a9a8648f03055f917f0bf2d2b9f8b585059320c87e62fe0a6e2b807e5171a0f13176245d3d62d5cac45898310c62cb43baea2c055c188980d8cfc5c0cc480c0e85833129a22cd432059880c0b290522c2d130183a58aec48b87e1884f0a1702ef86d0b0bd887f851b45d74de44310c44c560b9b84e1d1dc643b93974b22712224922fa2c5c2d771905c2d7731570c44d15af87b850b2b1853727631121)))))
(br 87
(k 9 14 0x70a8e40726a7d4805670a984464756c3c7f070305403e398c09427de35157f4f09e620c41c0737c709a231b9882a6598a3c058c4431c9c6a2a1fa987e1ba78c6371b1de2b1223cfc3f4d3511a90a285650889e81388740294e74054f310f1fc1b5d13aca53010a63752168153cfc1541f2713504aa9351b0d416c6298aa0b354e825554f314d5b2f0724e93aa639130d45200e067201859286e3f134f7f0042337110ca050889801a7aa822058bef1d4fe13c2a03552514c8b31b28be0a266a4290a9a051c93c05290552b6f016144c329f814042c37ae806ea7582200b29182242ae899581149278110f5d08dd4dc1fb78e48537805340a1662b6f2298e4371cae8637506c1190b183f351ce3bb8a712237e3b856fe179fd6d523f924ee1f8f21098958323101530ee620c5dd4c1667e62ef8e23020f27e1ccfef256a96f09aee02248f25e0854c31c77711352fc774d0531d3f2a535bc0e0d4bc0ed4a486a1d31efddc446c168881c0704a226a194d004812d888379f3b8b40205f9362227e005cd3408f629aee08b2f1c26bbb9839880211005340b07002113f13013ef65e3813815d08e0ee66235794f57)
(br 84
(k 9 14 0x8f912685a08c78a83a17e3e451a2a59534d4110b69f22098fc8504e342a56e1c4f131591372a401548744442888de463c9c0b53c6e1687c8952014d2444d5b1d0b16c224881365085356c2c0f119c63f7f026de1682d4f271591174ea131f8290b27c8ad9b988088b89e4e02275945b531cbf8535b1c8511c8e88ba8a6111fc531c9ded84f7f1fc355b539d0303c4e13c893a07a74c56c6509e9d6535244ea351953a26624393a4f13277f1d40f65156ca6a368ff0a1127a9370fcc72787e72fe2e85f0a39a90ba6a170bc02154d5349ea23f8bc034f3f09efe27a16a4dc145fc0ce6447f5485d2f6d1347f0a0cb52aaea1493c1790afeaa3f651c8980d6c2de40d5763c0347826ba1b23cba6a6e0b416260782e3c0b0ec161e06721886a75030bcea6e3a8350114564be3c444d00d7c5f8f05eb228862426e0e85e7e289642d5d166bafeaa9a16174b2aa5300b47d8ae91eb22e3c8bc55750bd64dca4112c859377f1b11efe171b8a21673237e08822721c858762904448939d884a6626e5f85407e5a0f5d1505d370f793b14c2edf8a65d7913ca62a6e3c86e464f11272fc1f8b8dc72f21631c7d5d13cfc5ca605cc30aa7e58368ba7ae93aa66e298546587eba9e5a720848c723289e4e6e13f2c565a22622614cfc379103c5c2fc4a0109c4cfd4e743704c5ca40f1b85c220b398f99)
(br 81
(k 8 12 0x47a889a7619153b80672c541ce404419050f5b0306e423ae38260722aaeb6899b8130b214731e288361098d98e4de45fefc1c42ebf3711055478980d441a8a80c03213701537357f91224ca370880b0304d9413373f0153501836266f2244a6ad9783b1cc48897fa90398f44bf8c8bf112358e2e2f0e42763db4737e076be7322fe2604cdc088986f2937210e40b1c82e65028b4444f1cc6643700719890d8b889191117e7e5f9b8311defcd457bb8dc6c44188585f6202df431370c46b9e360082519071440e245f1c7706d3206c75dc1926c488d48ca01994223a0886f65553102b6f550441119894d5b57)
(k 9 15 0x523912c8922039229e721561e073b1380a8f1937a91521393e44dc91038dc554d0143a8f19397f31c29244a605255b0e4b60700ab61a864e645fc0c01e387501a9c889d03ccb871e0d4620604d063ce48f2e8caa6174d71cdc8f01c3b05892883530d4e3cfc8f0383ea4c48db3f8f05391444487a99bc8bfdf8358f1b8268fcddfd3c5d11ea67f3f00f5316a27f123a7ae8274f047314f1a88f12bafe6f2214e251e479f84d639a98e4e6f5204e6e2f84e1f1ea6c704ec737004051bc081e2dc3890147f1f52220d49e22650b4c71129835250d6ac140c271758e03099893a4f5584d527e13c9e44dca913ca69a0b44e9e139b84942c582c8c4ad9784707e8d45b1c9d93a279fd5213c72778f862f805291c87a749d1fd7cd41132c5ad899225b14ce2357f0302f4f29c896c09cec141c9dba8ea8e31c9c6a5f520e414ca49eb50f0a49e4e2676558ca55829d9c4d5fcdde401624198f390bf5d89244329ddfc79b81d87e17315d1307675312384e04e1eba76266e0951c489b80a72ff129e1f889278147e8e7f392251e221d89e1c93cfd1c07c7bf8bcdea4390447226075b50f139880f139d899b8619ddf803c4e777e6e06e1e7619397f8903bbf3f0887e112f00736a5d893b0f370777e393f7f8f5399))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch256 : ClosedState 0 238 (0x440106000000000000000000000000000, 0xa1a98000000000000000000000000000) :=
(br 129
(br 107
(k 9 13 0x320a4e8446ea6154442b1ba98e2197b4b09c161ba6ea66a5e09c4415888dd4c0dd66ac14240cc2994851119415215ec44cc13c28298dc290aaa22017ea531b654b3948d1310aa61119055190d694455c3b298aa222acec551106e11270dced4c5437158f6a63d954573d9554c44652c3c740770a0b1d4b1780b1d8853b534b01696ae363da741b1a908360ec5c2998150b144450a059455c2486c850aa6129a268dc42298dd5c53058858b088296a270538e166e5e214146e428446e13828c837270a627370f09c4d459a908271526858d84c88ae048ae169a06c264e1d11a4e6783ba5271b09c26159407b783217899088d270ac748c1319e916f3d8e8320ec3d9e48c6b791a0f7b04cbc9e14441c839e163878220b42c8ae9c2c7488e813d93d87582792218d110f21485cd17c893832d9573710a112f0580f393b02c0f3b13013cd1c878c8323781e722f1509050d)
(br 135
(k 8 13 0x550990a099150f26c2a991604a14fc15ec910f62f3f9d2453a2ae14fc140d3c86417a9da82a05f0e7bab852acf296121e6e02b225e25a645e1d4246f16a63639b8a97c885e25ba863d38dc550a26f2aa06e2a5e056643884e44bcb499378e10d7b304be14fc8512de47e3e8dd0b220a160284eb692c15e44b4d2641691a143463868c60d859533d8e9919fb6a5639998e0905664cf0d857b3f69)
(k 9 15 0x13a0b02f1c4ed27e09d4a333f99044e13f08d11271c22a13c29fb4868320f488cc2903dec34357903dd911a0f85290d035e4ec069389927651ec850330af64e794c8aa99570f1442313aac8888661a9224929215ec345aa74d463899226a290b79151d0f40ccfd35ec65029343ca4554455c65268583d152958e110354a7b16089381d06b284227068886a9af64882a63528c6a5133f1e40d529fb28796318c340d7b051ed342e14850145402c145434148741b0a1089c440b0493bba154f4a58e0130e131127150f01627851ba6d0b138a9f81a8483614b5048363184c349c440903a1f6a0b3858709b1b1c9c7104cfc2707c8550341fa09870a44d8c1b068a45535c70b1591372f00e85aa9e81d117b2744d2105b4819b2846223a0ea682927045e594b2bc8e29ad30a4c93a092f015d4f62a9ec573d878e85e692b8685214babc9ba584b270d49d150f007a7455a66af22aa590a268489a66f656055e418c1322ab3203e65eca5055226601f6a2af23a03ed4912709c2791112f26409139783b3d878e9e52cdc3f268240fa5264912f0141b1aa943c74441926a5ab8665704813cc82615ec9d328ca9d4b796953)))
(br 131
(br 157
(k 8 11 0x53330446e08a9848721c8446f12962b87a0446466ae963a2c8520eac99822198eab83915052663a09d644b12032663aae96138371512ba84ac909cde240d88ab848385315164cc1441c2266089aab87269448666944866af16961c91392532ac25d5b98b24aae129a4e84413949b88e7232885293513b180247174a424130455c392a8769c039c95c95649d2784a52129c88b9d26b4a5bc99e7290f8eba258e8589b878111344839380bf6c41c590e88866088ca5ab800889382227691167a408f44465084f43358838b2239aaede1b86eba0920e6e69270dc353d1d0d48b1af62330719053a6b9968e60e12ae524580e224480e69c95d390d)
(k 9 15 0x88f491069b404839e9b8124084f621b1225825220d691e5220452c74109e86a09290d5709c6614efc6c270d0cc26a582a5e0549c353e240d0d46d5c110383b0710a4e223d0d03a1edfa584d3501c6352df939787a0e9d8d45881e92264e1a6e268c6960dc9c35a41397e5e04c9c34de240dc881b07258e8521aaf3f5e03d22086443444069d83803f4660e2219a680e0e8881b070b53f4e444f1bc44355c0d4cd3422298a6574d48811272b86a78962b84c2a1a0b24b06d8a78570d11a707895f1a611271a8ba234449c34651641ad30729829178392c2f2696a7866b78bc1b0496826048daa8385e2d4f11570340d8253484912681786c88e4b53c090ba1227abac8272ba485e9e1a4b0249e720f120ba1a3c8bf270d638894e145f889089a2bceb1c2ba6888e44d4b09cae1a9ed24a138273729c481ea5866154cd2c455c74049b82c8aa392c252484aba2709890b433550cc334b1d57070cc071d49c211446e4ed21241c551101c4e6f121201e54073703c422a928883307254551d0b5bc45655e441ed2974111e8e8521d294295d0f4923a266e278dc11070dd74589241c1337889b26e4f121b8524210ae9621084fd93791888526e4ed20892c1ea587a124f4b491249b839480e0f011db0f34842c72d3d6f570d19))
(br 135
(br 132
(br 133
(k 8 14 0x2645e3f82367ac4aa6a5e221fccf991788813048e37f588acc9b878f2069d82388f6b3244869d85e0d350f589472243464540d0982406e6b3c54792243412da1e17822434ec576c0c33b99471784a5f0d15b508f3223877121a323191244cc9d92a890c913322a125a9e048f227833121a4aa243212da3f92b32119781a8b034642f4ca24243c44141f47a9447f62d4f155f1e4126301fdaf83c892396a788e633d03c9bc13715990b)
(k 9 15 0x1902c1de78ca7802cec33628e0c8521bb3e24edfe641bbd98d2c27844d4165e044994f3e8566e0f906e56993b318483494dbd2a1216812225e4a91c953d84f2d47024f60c85f3b2d47cf990245f0b33cb42fee88978a9f8f62901e233607b8e1d2a370dc223d01e5f113f2f0546d1103cde24064f46f3a3d858de36f3cb4227e0595b485f15054bc05b9e4a2caf8a8be1d968beda331219e9d25150ca58110132a0ca396e78be06674155f7b6d3f0be2a4b0ecc625844893b3f8893b15190ec273c290551c630ca59596a4a82a962f8ee24649543a2425b43d3c340d5fc5e7e1b8781de79f9327b9d692747f069da2c1417cf97c697b1fce11da38be642c3d82229045b57dfc110282a161aaf9788b02e95eda459348227e3df287a533226014160f7f07e0b250d416f6d22f07e0f3b0762a1732c77e11d3c1113a7a2a5e1c41fa0b0529e6a0bc0bd3130969e1bcabe0fe221e0b3480b048aa381a630251d2c690961e9e5256009179fd543c4416178dbc625844096d550513a0a0b6918c39674295f3505824545f1b43c440b18c252d3c94473bc2a26e5054c609cf054634b299979))
(br 137
(k 7 12 0x4f0dd757e4586a06c5e7833e9c643429c9e1a33b68bc73f174d30d45419066339ec72d1ec9933c3464ab67c5c29fce896475f93213dec7b4ce396831956377e0d18c378ef6055ee6614fc2c36ce93a0a859193a0b0223180b63754b23997908b7b511162a31a5ce896177e0999ef67e0a05616c95d0b5162585b88fe851b6f6cf2d3f4d)
(br 107
(k 9 14 0x1a320e0893446834641e149126826068c83a781b09867163b022088b5b434641c112681b06ceed40d192ac241e141f784150946f1d220e04956251b4d0b1341d898643c910788899130130f0961434641f257415888658cbd8b2120bc52e3a3e19560651f2d64fe2a02a367b3325836152f05ada7d4a84928392a25178194c8382d1cfe13c150747a513c1e3f8392b321f52a0e4a1322aa0dc9e0b911ec15296451c0b3d9792c1dc41791d0215928c31bcc8d432097f06b0a11bf044fa3711e943709910f2149606a9f6a2a4283c25354c192ac24191ec4c7d0907d5fe10faaaabcf0bc12da2a0e02cec2f9d898cf251b59e2a12078dc6434428446d071300d0f3b3be2ce303858adf88e0c93216fe17cec1617cec4c5f1b8c8693219099105)
(k 9 18 0xf488f40c854e3229e1a722aa0d0353276190705e6a01a760ebe0ab1d2332068c9f8a604a38a67a258528e3c878fe09258528eaa0e03de44b04a688e4b074f264e510a0eda2c854778ef210a1a0e5529374072947132b09b0a2f0ac273211de4964881cbdc40bc4c17e38712f13150704a98c54bd7c6309ccc8815a66d431cca584a0f077517c153b609742fc885f458a98f1dc44de5542a9d4bd0a058d39564454bc262d05e470a00d859111cb44c1d7c563188e0e24454238bd222a5a850389cc9f8464cc8823994b03eafc88a876120e38c7d915f08d2332128766399850940aedcc8fe0d1787f6be0e260a160490a4f0d08e0d4f1e412ea5884d8502b68f4be7c4b1920e7f8503c9a9e5612c1e8fc643f1d858aa385a4b630f44b05298fc2411c3c0e07df9e42987da9d8641fdf9e465aa982ab3f028a8589cc9b815024955409269b8120a864120e370503405c2a680346716068ce4c2932092bd3a2a1982495541cac5fc281445aa81a561e0c9921e051a65e991962faf4a8a83699979fc95541c440881ccc63090b4330483ba8a60a9c21a1681efe6c15557f037089a8241b534d57cb4110241d54070b2f02d9ec70888ec7079917e1e0ce75341b868c99e1992854cf2d8b1341a120377fba4cafc733197c345f2c70b853f14c15428441530614dc0a9999e679b6758e1a32ccc6332cdabec70d19049698e167e0a8cb15190480d1904958e21b4372c368684968aa3f4a8342c1c1f8bc2d0cf3f2d5f333514c243f0b4d4f7b))))
(br 139
(br 133
(k 6 9 0x1a64c9b91269028fdbcd313cd27e448281209e251c34a3afe7c0789efc5f326e2a2fcfcbf898503a9f05eaf326e1337efe2f97a941bec95c7f9909890fe2f5f13e99370f8f11)
(br 138
(k 7 10 0x4b09212f60893c153d8247bb50f371bb0a115f8e535332581e258457c259ed3f6c2392cec7b374bcd6d45413f74498d12bd89637ab09890963617c9e226a1086e1e158f47e4bab0957)
(k 9 15 0xf63b0c9a60042a11352f1ee64029d85589478ca5ee85625c485e4b8fcf03747889786e0a845ee644492a5b4c9c19888962786622f6563d8247b99013325e264f52cdc4b12df4a24c8bd02265f524097f1113292044191ddaee89dfcde242f3e9eaf6113ea7b1792a582f490ad32fe4b37112f64ca252c1b93978c6230bd3d1212231e4784b891b054cc25a64dc4b8f2654a4b893b037150091e225e3db94cc1588ab9a91e9f225f44c8a92cdc4c8bc4cf652c782b1b570f6159925c4889383dd28ba7b89991caf66608ab8118f0a2224e9f4962408c4aba58c8e8781bc25a5ec07ab8047419a65ec1e4c84e9e6e09d3c4ea943c2793a95ee663c9903332337b6915264ca02ade7b9927850f6be3d89e4e1d5705f4a4c9ec155297a78ae27cc86a5ebe04ef62f4f0be943e3c44fc5108b4c5137a58272b0244f326e4f8ca9d0489e648e025953a0de053a92a658c9d2da44b12c27af9cb3a2b6a03cbe0ff946e5e2a2f889a81531878480f27ad4543f11c5e9e02318dc009591d3d2c23278893c795de4150fda60231a5a2432cec78d2892584405157b036d20ac4a3ed407996649902b48110552c488e7f4487e1e132958e3cec47cf9ba1f83c699dcf25017889fc7af8654eb85a492449a4043719ed33a2a23c7f890f117b3504424bd8491508cc9b9a61ee746f6a3da589618dec6e15a46901599a5089f87e5a92da6763c1b044494281e8d11137b1ec29675ee14249a664dc1ba48053b7f11158927bf)))
(br 133
(k 9 15 0x190a5553f9909c13868c87f32d20521e850d2b82b81e278f4f348691e217749c0e128e068551157054d90d276521a13cd2750913cd21a328f3e198a457a5029856304e9e13d28954fd907f1ea54ec4ca4551e64dc2782d0893b1c7805a3c553cd30715d1e22be0cc1a220d4fc1a170a10226220ea3c2c44d8c9c07c8ea13630b1502ac6126e5e07ed37f04e7e1ad2038dc798f9f14b0a0701a264290a7e9a050b0aa231ebe0546634d29f8a58f11294a56985054c6014751d478a98ecc665a8266327a53799bf09c0e0cc8e0e057d0c342dfbf85542af97888550ed8fb28e3495469479f00b559d8323a2acec16278f7f99370362aa3a541c2fe15fc55571115c2723db2fe320a86664de944fca91e052abca2d070148f0284a2a8a524ae0f3f2a1552430d2bd68f557f1555c440764a94eb2c4d3b200a8fbbc3299f371915c0a2b8380a8f2b82be6ec85795297f37186aa0547a540f571b275caaabf88cc8480a06e693b27015bc1b938760b7f3e13c224e8f02cbf3b055f00e8f02b78bc940380a49111d80b7f3e058d4d901c0b7e76be26038dc5e1d13e0e4fa14446937271bc6eae360161402b789e6f1b9f0901b110443c13eca483814d94f0d98f4f044148cf501127f5eb27c0a1134b7c287609fd4699feb03c9e69d937190d89)
(br 137
(br 103
(k 9 13 0x853aa25fc271fcec34053f834cc4286811274b6309c8b2149c6a7e36036051101475634b23c539bec4147e0d4fc1d8a98c173c348c27004c6962a81a4e2231a54cf22c9c341b31e39fc292836459990a110a9a8c642a2c6c9c2718c66ca269086a0a939b98e630bcb08c9d058a8aa4d88f3c3505e38c61b8691a46b18d939698e67c591a1b27111978e6eb3c65c78b08ba5dd06f1c2c8d194478d632348dc705427ec6b18d93c29f81113c68168d2241194a271fbc540882a4b234448c9c16c62359f16660a4580a378d528ef1a83e4778d42e9454350dc4691844fc9c16c71ef60984732d2a024623a561423428460a221391efe1d82c4e8e6e2a04e1409c04260ff232169405528894a0b139bb1912a51968fef8b1971639996424f1a1cd4ad10b32d1fde2a05a11272309c1652a56304c3fef337b99)
(k 8 13 0x1b85270338e660958d112704f1a15050563c05e391a638a968318993c29f868573515c2c198da1aba398455c25340d0643f7b057097b4ca69687a19065ec3f99150f7323d8c7329a7904e2a14898243f190641266b259e7e19632469cc269c63469b93bd86c2a386c8c9b865b78a49c1bc5396c6190504ac6378a49e331e46598349e2cc9e39ce8098d4445e78045961d8f1c0518e3ca48c154158e7563076636f0d0cadf0a4a0a48c2546f96468e0520a14e591b1ccbc83728ae85242c5836d93d85b8836091baba6a584e4f02863ec8c9b81605194213293c2c58d902c22de0446e32f64e016f62a09334f64f19050f62a09cdc0a4f198f230377b0e6dd7bc95d096363f8512b1b09574d89))
(br 107
(k 9 15 0x217c0a32f63da58197f2348f197b990593faa958054783e46447b79b63b55990922c72a3d7c9c8f35049783da4964cc15a64762a8caca58320cac88b07c9ca6af62c87b1b84eaa32ff3219864a21d84edd19594b0cc4e154acd45114427554b19570f1d1641913bd83309bdcc8277b2f26432593d82d495d1384817c5b887b12d7f8417827640917fae780ff511b6aa8465101904ece792bb617afaa828f65505676123da94055f2f0ec023d89cc938a8f60c9ef3c33d44aab2960540aaa8ce782a4f320669656991447d4aaa8aa9632ae3a0e0481db52c4920fca05e1eba0484c15b4248382a1d8c91a261e4e0d44c3619570f642cf064424e1583209cf1bc7f7b179387c28560c8acf64e1395cca0c9ed241cdc132c46467c0965bc47a044693808a88d27132f21435468986a02adb4e3202f6461a035332149212f62f0cc1204e4a8ae896990d8763d9a998e84b12c741a362c86c255d342f0d8cc2f4585e4e138d8ce140d8056d248a978ba850281327490d9f0bc1a23c8d0a1745505271a979fc54070e89c6c028a99af80542ac8230512a4f0a2a10a373b157f9902666054141319c5f78be8d7786c5d398ca05ef086344c9c36b280dafe7c29921d21357bbf)
(k 9 14 0x4a80e3f150ebd827af2b84e090247e9a150d475ecb41f8a813a7a0427a515af06a3af71e4594a0d270748b3f069344d1bed9e45b3ccf4d3507e1a120693b1cb5ee145513c990bda6aa462792838740915a680c998eab8f2698f41e8eaa8bc0bc04c6f20d4f238f4b394556d2644cd2c2938fe9907f3f3958e3a6a18c6c9e140aa158e3a04f0afe4698cc7351d1b026357f3be64cd55ec027a6465e991fcf236d1611af9f9a8261784f32c74aab1f7e068f5066aeaa1e3a09aae9e00e270d491e89255571d5f84609869b47a571ba6d2bda80a4f5e5f3e0921e878690b9a511d2b164c6118cc7f2bd28e833138e9782365078463352da81318dfe949efe64248e87f35034364f7e19221b535049331d2ba3c647f2b8493217a653c63108d84224c6869387832092b9924e04b280d5713a483864b29a81a57094d7b37))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch274 : ClosedState 0 238 (0x640104000000000000000000000000000, 0xa1a9a000000000000000000000000000) :=
(br 97
(br 99
(k 9 14 0x2a88a98215309066741e8c824a42102c127a361544411049b80619094254e2411018d2111904416378c8321e6e458190f110653c1b19b4a08680185824ac19198253c2111116092100c121602c0c66128cb4c059284a781d2b1155032095527812094242d338b693c4420313c367b090b41008818c90889190487a9a6912304fe9e39886249c533493c10c4da81962110a54c078693afe176fe4a1d552741ad234b443db1094453d04690ac1426aaa78dc2510a986e531bdd6aa2312323483a03e5d4a4411040d3c0503cdc95154953c6e8caacdd032189094304f4313ca40c890b4cc0f1087a0e99968dc580fd1698420049e458e837d4f46c2c55163b61e1545a424491221430f1545a9ebe06d0489034941b069e87866349572c890686c2ae5999690c58c805410064a0127833121b0f0e619891986c0639d59081b1d0fb124f250b0917)
(br 107
(k 9 16 0xd835048d8643c718d8586e0c812422e86098350d6946c4582f8cfa4f592506a669a0b82e360bd2c88261a1b85c3285cd44d0c513286990d56453c6e0e24a211b04286322f865a159946e042fa12a6329a40c879b86835190991635651440c825f54c292b02135190645d175f5a76226da0a0e82b35133ac261a6d44e4232559baab1a90849ba1851158586a1594c64b5348a22b0b09214d17c09550f521090b15414055310c12084245a1e04859bc8b78351b09836108c81e210906f65344a8985527a50210f1903c6c24698d9162713d991084052ac88759a8480937211226a0acd6944c3c19a883c422e3a6c842de0842b0f03e47acdc3ac64261e0c908b869163fb4c5e4e0bcd44e42003e54a563bd645909a8171a908a64ee61205fc40f158f12b5f0beaa4fd62985d16b501f7b62d2119014560fe1e4f36d557d166a1082e55157ac0f2aa9af8c805294fe1e4ff5288be1583e95549c4d0c4415e9824211102411d35313cd211334de0f370d019a7e79680917d9084202974945dab07da525c719a1a326e80fb6ed58487855ab03f4710f0b1713c2b0517c19048bec841f7c45c6e16088dc5d088b8c713c2e4a5a909a82e17a61b3562118e2e4a6b4a05c6eddab14c2e4a12b4694196e908487c892a19558aa17d553c5f0243c162e4a330646a0977424853414b9a6e558b80cf8daa7968221705f343c0a3493c0b3a05c11052440a4a6a1440f278bf889e4a02851550793c5c4c657c2785c245a958145ddd352d435db0993a5fdd19214303)
(br 139
(k 8 15 0x14a6418aea64bc3115a641d2443d1d24494a4210849c6c10c89223a1e989a8481e3d5548562189b674350912f3504d58124a1a9085d191a8994a180f1d03c422e07c88268606d550f4e898f4172a9a435b52131a56f1bc0952a0922310d4746c9bcd45286fe0fe5d354303e94bc09990bede4117c840bd0cd45d874d426ac5c333c8422e4ea950da404ab02869db212c57cd101f66a17cd4bc5d48aa82a8caf82f2aed9083c5ca45d0e80a0f01318a8beaabf80118ae978a2d33a3481b310aa1e1701418aa90c89a8e8ea20c897e984d07948374845ca50c689566a1e1b1d0902e4248862ea1bdf5222e0026a86312f0c4121089107dd59a8e87d281843211583519c890c140917cd404c7aaa2fd3075ec6c09aa8c4312f08427131da50f11)
(br 143
(k 9 15 0x10cb4412c818061a698248204ac808060100c3ff02404846606962022ac3c0c4f0089e1a9917c9ec38de0581e6a0616922de1b0e2f203a62469c2e8c9226ade558d432020d69c9e06861a86a458cb7832020c8d40c34910d43405bea64350d6d06b56022ac3c1655934864206133e3e891069a864b43504808825d27e4409128784a9e247454a1284d381ca80f0d4881ada0650cb4219683cab0b01f220d0250c840cdc27834b41899832579cc8b19410d010265a0625a1a422206c4435528ccc4111a8cde40c8e6820255b78132d110d9b00fcd0d3699a5a0665a21cd1106662030e0880108d39bcc43519bc84101378312d110d9501ada06434625a09e6242226ef60234e261edbcc431030c41e8de4262014300422f7620e31600807226a8652488dc117b0172211d31b01e0627c225516af8c92d653505d031b87822031b908825ac71823d2d65311341e9074cc4022e87a41d3030b4f00c020b446546e1e46a31010312d951b88bd9986f03c0f35111303c2f888224a6a36078b403c9486be6a1749e1e16064a8166e41169bc1f8592a26060788444c694bc0d13252a506878823d027841a361487ad33ea446c489a8fa9131a50a43d70a446c1a1a891357118d2b79683569824a40b048d8cc2d0242c0485a082d8b049f868085e04c394e2f910d412520c4910bd3048d8cc1b0786866310dc912509878aa420bc3f9639085d2818660f0ccb42d07c880fc9b9082f2d41111d)
(k 9 13 0x6601018072ab221a444312206011d0f3d06235790d462034306206aa1894e95790b050e3d3313c8437510f8dbc2ca94fc8602ca0ce2c5590866be198fc7aca16a79a87a198f5949f4f312ac2a8d9085a687a189e2869e079e4861d36a444386a3ba60438798ed9aa1a94f554446f00802e9c053d340f2a89b0f26a78880db7868029a1f9e400d386cd8f2250674e4f0d956908b0b3113f4c00c585a9e863d9e48b13a1954160a0582d3134c2d3d342d0c46a022f8184f2d13c0f4e442710c31a50f10c459aa943c9e5a0e83631d317d0c1887d2aa8897a082d691bd320d242de7e62035bc22f20c5952252a18f618d28781a0684ef5f195b28569903c241903c2434f45104956289e8794a5b22de0b507dd2826ac0d08424f431078854a06a971c2c3105824140c211399438d28360d52f5827a513264847190994f43c447411018de111bcfc0887d2988de0788bc8289ab7844351742c0e4448b7844089abc80f029a818039d0853c4fa531432f37)))))
(br 107
(br 100
(k 8 15 0x18e38484448b12e747b4c8f6b30a0541252c73765164091d0743eb293f3c8510e387bc907b713c5749716423d824aa2e9782b69282662c13930a2a968f68d1330a4b8b210064a384d4122a0a10a14fa055553c1504876648c458241464c582634550d4120a2ada5202409c1150c9095d0266614288a82414090524a9642a62e3d8fe252b07b0491a782a259295948060540d3c2155459393df089d2f9c9ec942d0124b0a0a819495ae8123861494092912c2af088994ac74093d8857b993a8194b065ec13ca27614a54d3417a78dc0bc5d035f17d6a2fc74f0bcdd5429a2e1401aaa7a68326397c858b2f05085190d8428ec6d591a4d459a9088b350c81dab15050991)
(k 9 15 0x580b4b0188c1b83d2c06a63a0aa165315017c2960782c0b02a0f0b232529818b81686fd64589c164a2a5e014942107d28354f02e980a789c85a2f8b494542c0e440552d940ed2c5e2a051a696258d4554c3c14c54bc1b3ea652c150748c1507a9818b8fe06fd622fbc6a4a2a5e0781e2e5304a6a156ba71552ac142c540e44a40aa4ea6221494c540a454225609c454d0c18eaa0a4f1500af5b649d54464404e762aa60a429088c86e850893a9a1811d322c0893d7a18a61d8e8ac88321511a428c8785d4dee64293a422a61494c5c0fee21629814d57c02938aa05094fee2163894c370535c714c154f0b8aa23a7225e14c4a0e2be322a85c88d119058119105e98e8780f17446291700b56169be0abe0bdc43a17954171e442c54912990e5348aa8a605290e11d1104f295d17028917f174a54d3a3286061a50aca348e46517c2828ba054d4145c2144cf59db283beb11270e918c7088e91a112704e1e430504322f1c9da527650fee34301f9270f05cd0ca118b10a0a110f7b03cc94f059c95817430c80b3901f602242858b8d175d0440b3908d0a1aa2c84111d864158b0f2142c5c7432696144293fac266961734152f3714b0a2f11270762a0782f2745c2816558e1a75f639a8274f079d8a8320b0327c8060657c4e220fb31c16193342e393b9905910d13))
(br 99
(k 8 13 0x390b7b018a6058d83a9e859c8561106416061387a16ea463a045919290b487a018aa462a8f4e4942c5c32b480c415985575019182b251e9c85bc90a2f03c063a3a9a4061a00fbc033b023651eaa8142de437015a43b0c819320a8e87a0a162e521494c1d2780a4d0b411c40a5309ee2534d0c605a08294de4710520a162ef63889c79139b2753d8f252e2460432d8b05b883627e589e864e2182a082902c8c36e235db4290690916820a2e21412ca43046422ea6d202329ec3d29844be061b882d20447a3a05030d0241a0348406e590415a40bc95df16054046412f60c9c43a0c908422f8c82818b83b048e94c38c5824751583a5a32f614e149e1102abe32063f82d8b71694d33)
(br 105
(k 9 14 0x116079582c2d1fc3c1391a787f1318aa888162a8e2554f0e98a68310d255e41098a68f21386875010894a066246d21340aea4f062067a0c4540b0f4874f1542cc40c4f139113c9a4881862131100c0f13e444c4f9c4111d0f32ce29e625a2a81427aaa68c714874545a17c8bc71501e9e5a261883a050b5571c0e442d04bc048e835068786c0cd238815ec02854bc3a24554161292248814f42cbc0c4111b480213c2d041d250e32a1d210b41155388748decc4313495479068285a552305a553891bd899290f5222907f9780790c625a69c905e99290be4554369482ca8244c40d54154881e2f350f4a591312d30417a086a3b3d15004060508d56442c744c5c1d03a16f20bcf2079e41e97876440c2dc4179ec3d1d2d074d23a85a910f5d4742cec00a823d2f0b08da43682bd8a805c892205a0928910b10e16aa053d2f07a1e904b4564885928e81988493493c2f920a5a4140b028620be4462aa5a0307f892690bcf4914f02f910bcc5542c153680c161c1e9592231031241e3d2445cb4794c81e488ecc4b4dd0bfe6daacec2ffe387a945407c382f2ae38ee440c2c744ce43a863322a1101e0743cec4c493d80f35288e80f3517010f218e910f1d3b1305ca511638720a2114a2f0e898ea4a2690ce98aa818da790f2ea927f04a233100623313aa49fdec310f2262a08cf66213110ea8220a48082620808a51cad43c0a9d31031d2b002275ec0c8401804140101cebc80331144822301431ec026ac04a400cc412ab0121176953)
(k 9 16 0x8c3b0698c1215910743f6f00a3f2f153d310086209e4444ca014e3b19890d543a189f9e8315d0c65d0a98aa8fc31989781529198354a3a2e0b83a3f0c53e44551f874f4e402b4a7e7a0143644cb3785415790286215004fc15188cb1563052f0a43b0d528e8b81d0bac6790eb785e290ec7454f4313c8f2c6318a85e953f01fdaf8a8c70a0a1a2be169d8a8ec89c858983a2a9880ae5aa90a3a660aa1446014550a2e5213c7e05170104e064743c2e7913009854d33214859d13a2615291c8424293674ccc54dec5500822e1486346d550420b6d05290140b233902e02214c431009f8f2214fc46633a274569442804c460989f99bd8120050b3af602a75e4211729536903a7a2e8143a52073560a5283476440f08d4aca9d530521a7b1901a2321948a51100f632303e945486a6034740693d8cbe449c3c83a4652148bc3b0ec5474f40518c7e053902965b18a97876d1052393b151d910b033961d07e160361cbc6f4e816723a7a058fc0a024e47408721cb0d6f0261609938a97c880443ccb02f61b5ec2b3a2d43d3a72a61b44c7a1cc24ea2198f2c6582ebac626de32c631307f826328cada2eba05922ea1276118463d873d80b139d82ffe5b1898a9498819048c4740ed9474f40a8e85a55828da1d6517290523d98918f67ea60e8264205913337)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch284 : ClosedState 0 238 (0x440104000000000000000000000000000, 0x2a1a9a000000000000000000000000000) :=
(br 107
(br 133
(br 114
(br 148
(k 8 13 0x15c0c470d8154732d5c0ed4325b62e09454255d392648681371042d4f0b81b07c9c5574d1c098b933924c8e8684a2541a2605d744fd347f110c4a10c4c2571d355033b15c8e950868e720e28e0d84d5c5f4c1b161fc410eefc34cb16a38a801fb9e1bca2d1b17c5206cc8b457069c40d4c9d87899381d171d50c0d074e494265ff7455558b5ccab1081a4a0064aba29171b5709)
(k 9 17 0xd11ce4570c88a0836238040c01ab9a8030a8351c653c5fc29925711d322386c28b8570caf8ae250cc78355723864362a8771e2a2a847038f0d55d0f6c570934c724786c5a0847928182409a1ab81547018fe21ab9a91e5711d56d74c0768627925708c331e1a0981211feb6a2a8e729e0e28615d0cd4135608d192186a644d7e1fc54cb434710d5ed4dcb4d30437f2baa8d75f84c34130daba0932bf0057e925f80d992189bfc2888018f1fe142d7766826850063c0a8673c13432d4104c2080c78254c8a8619da387626083968ee2865ba69e06efc994717e1ada11c64139904ce286fe02a430d13264862182beafe8e574f0868e0c31943475f86bb9b9391e47ad5a6429ca99a609c4c340331e4e1ad34104c532d4331e8e729e23c3409868251b09ab85d39064343bd3472d11d320d85094a60974e3db61f55cd42ebe8e41a321d84818b97e4c8a641138ca397e470340ec4138982419024b51c14c644c1747038108e320c82665fc049682bb50481ab9b84789c3504eb0d40c1b09570761a7f0ec6efc2b9a9320d192bc561934cfe5729ccda8154835ee2ae17f94321a1d866649c4c443c0aa06ae012ae062e7d950764a8d4044c470d55c6c14d0cec0f219a81e98169395c27414f0241319170d00c5a8c93243270d086069909c1d138c86808860f299040917570864e1bbf11035560d55c560344c8e3204cc8ae876a034123204cc8321343273721))
(br 124
(k 9 15 0xef00aba32060172a92b88140c02998098524aaa0e3c42c5ca61542c140c2500e7601858ba3aebe8295f84cb50296a1e66062f0690b174711dd41db4465fcdc198da0ba4caafc2faa92818059565494bc058162eba1682c07278e21627aa94f0c951c3883eaf858651d5437537f390e4920b48e729e0c9b80782c4db40b09818194589838b83681c5c4f248b2e81bdf91c1fa2080b16838defcec540746837df27c6e2a5d3b130dc2a09ae882398551c1fa324e1245c150ca380e065fc166e0aa2c922e263a058d45785db41e074c9d8b1070170fe838988217011927c6aaf0ec6b7e05898185f058b88109db42b13b4d38ab270f0d406194f9f06a272b0d4162e0ca380f17bf37150502c013502c6a363341cde174045c641a84c2be9c5c66c41a8d86426ba06ae1a0edc43b2b0e2175e14894bc053b904342f9d81404f860d2d3b4f0faaa2a9c858a77109e390b07e82d4f29c2cec951c2f03a2a070d03aae208e41503f2869584f2987882020281e824f151049e050d01402af5e01d5c029a869281600d7a540713c3a761b32260553c0e050840f6a0a76a9e388747d17c3a250feaa839d838afa793e0a6a13d0455390aa05150e42d55075f15455392b0b03d3)
(br 139
(k 9 16 0x270523c0fb503c32b55f8505e995f0082f005133b1a8af3b8f7f5f01e8f3b3fccdf81e0ac045515aeaf998882fa64145f3311e820ffeb1e9e1947db13c854d0449a7d0fb5390764789dfd1c7f2b09cd205fe1da9d8797e4eff326e0a4948f171fcdc190149a4a721c83299371fc56991109915ab05032993708909980510818b5194c80cdc0643ccc4222ae120244e0a210425f030496a0947850847f2b938572381504dabf93b481204d589c14dc1089dfc030820511e764e2a1389bfdf90a2490841109740c3b0ccc8bd7cbf17828082bd7c9c4c490bc56be42ae2201ada8bc82ff7e055fc7a8a84a7f034f09415269824d197f85475f15601afbfafc0cafa3829ca181502755115f00f11af990824f0a8449d0dfc3b0304c9a0d886269e015f4037e9fd43fa76be9e9a2a0869e3e87884254d3b054240d1c3bae82622ae0fe991134814ac13479353c151a95d32520af21c7af9d8c93eaf9a81539a391e27a1bf8fe224e821629e21079d85203351701d3)
(br 89
(k 9 14 0x7035a60a218cc43bf110661e0c9c50a55070ccbf430539014322a8771f3223c0a27bf43370475faa838475faa8282aae838075505431f40a23d06fc340d454060a26838a1a3be8380601d545e8683a617afc0ec3baceb99d300719eb01efc2b1f41c4d0c2f034560690c9c4c6623cec270d05664554789d0efe148f068ae1dc78551319c583b130ee3c9ebc320b426e21d82b7f1e5743411105a15889a61907c90d32b198880aa651f4c1c4651d0c1d540550cd330c551d063c3b0c8221e058d4bcaf21816434ce987d154719aa829caf82b888dc642b9bcc835251046532bf0d6981217e0eaaba2084113bf0d0351305015074c0344d7f0a2215c4c2771088325709374321007052ee49320aa641538a1a3871324bb8f5f0123c0e2d0031e068683a6174ae049384f1e3223c56642b848af6a2384c47178a8249c278f433710c0e17c5486aa0d432be0a0de3c8f0b0151e320aa674c0317e3c71028bf1e328610d740a2ac784a380e0533394f)
(k 9 14 0x11351357035130410b8583f46a36ae0385c9a8fa61042e0fd1042e3a3485c272ebb8c81616874693be58ca3afc3b0c84353a34be77175d34c744c43086266a20802111705c1720c5845dc655c340e8684a175d698d20b0aa774d1745c4d219b9682e990ef560d9683616aa0e06c5cee22ae121b8062380df574853b955ca03a14ee26cf928648601c6e9290c0d5e54434c832ba00cc91deac1c5c32990150d5cdc2447178865d2b8bc4c7d268bcae3601d542e0b8582e5a01cac8627c1c5d5c274ca40b954cc25168483209570cc174715c8e126e4f8d26e124d33fd61a67c6fb20dc4c0d928be2606ae2f06d3b03e491e25470be320b48f631e020d8640227c641c3717e7c0d5c5c344f85c348f01809e20120e360104ad9550b81cf807024b45c5eeeae4f8b5920181c1daf8aa680185534948621bb979928f0482c5d1f4c9517da62f864164a1682d2434b50640c5e1686424cc0b8a8e2154303b4d15049288f08f253bb50342b4d0b1b0980ed7d5534574d1ce4038d3274310c0b8e4641d7434d3162d32717e3c5f478b86808121049c271697e3c342747b48026c834ec3b0589c542509d34701a13430618cd88243417c2c5a3613d3070821a3b88683a602aee6478cc05478182410818d4320840c255c0900c174717825753201821034357370120050d055c388542cc905437864d3b11a5a8f0947d3294f)))))
(br 137
(br 103
(k 8 12 0x15c170cdec04235ec864e21ab8ae1715e642702bd9490822371ed3243104a34e65053ac4a0dd94ec7b0ed0d4441095ec86061b8f0dc1a8988abbf87f027157f374304ec29abf86f3201544430ace82651271ccd405ed4c7b2995c264033a057b3302e0a29815ec0c1043494f627402f6a6144fa0da732828ae389d7b002997b0db65ef1abf816059d86c78a60b865354357130f60942c5e3c17571ba5)
(br 108
(k 9 13 0x1b93a9882274554c53997f0144ebf8c8181293a7841270e575fc3ba50d14413b8a083db9a7a94347f5287b0ae9a9cc8f628905fc8fa534cf60507f35d31ba32f73aa6067791e650289cec30c862c050e683ae0b51e829e4ee23d85c2541042a76a0840a4611a885c8f41a727441270824e5a1449e3d3c652c0406934a2393b021dd03091eccb51271040182ad441a732a887102a3d44053934d04190dc543b711293a7bf8190482803d33e8dc843d8cce8237b0f69e211bdaa149d4d1c23a882d090081a0b9047fa17d898e21327532de1105c069c510984e211100a7b98e36f0b80601821e30b80aea88066e05c074d4c2780409aea540d44365cc2495033702603ec85440141117f08b714102413b5371053d3a0980c124265a50144210404fe4e2c818112093dcc1759093c4373b907ac6f13d04942093e4039d21194b57)
(k 9 14 0x2b1062c45d2b1c8cba209744111a79165d7f04676152ee3938fe08c562b8e0a0151e4608e3e958e10b1f4a3be3b798e47a948dec8b2789d19a52752c190893d8e0a91611194b27028194b02c334b1e82021ed324e1c90427191964e8f234f02a03f42d15192702e3a386a1382d3a351b0178ea5030489ec71052c6409082963316ae2e804ae8f0831e3304125d70daba581281916261b57a52ec0de9c6401ab848bec098d15c0892d5fd45712c94098dc9032260cab86c5908260914c96c715084d353042021b51642ae960080c96150d421190dc70cc4b09002963ea98578e2a5fda705034015715c245703f40c0151eda96a5002964706e7d14d582e38a94a0475d1503c70052d1e0092cc7528a40d5f5c0ae392c02a078e4aba8f2b8d858b81a06a591c060e53c030944b17f1010569910a122e423d8162d39027253d1d741dc64114c8486f0184949fc8409034044111144fe049481a78210b1980c251084a7f7302e4236124e851b514456178b21194b574d)))
(br 131
(k 9 14 0x4b00ca592e494c5c4b12c7b0319e494d340725a944b0154717a51940e038b8491701c75d29413c711cdc9c192394a261c82e02094ec128eba2393a786812255f82e534305c01df80e2e818be38680c8ba5803a8ac82f83894642106494252d34070b826b2530244a0b894645917c640d2d0c4d0b8370845c652c0781cdc4b17c70d2b02d30c1d64038c80e2d094b1700325199a86412024cd2d340192c6482638be0717484643983848b8686e1482e13732d27ca204c8eb23986d8838eb1794413175d164a237290302e32208a4952d0d3d5c43178a52b0d14ccc09c3694a77e1744e1a0f62f5d1386a782f0d5fd280ba07c44e2a0d4b0f615a5a6afd4c0400cbd0c1a02f9210d01d0c5c432fc0c8245c3485cc09a1a98122897c4232019650c0c8b86a5ab8885e03094860385317a52f0834a5d0d130492780f3b2ebe8ba98072084f4d530b8aa58ba528449c34040550d8eca26803414353012a62e0031704d0f24ec122709c2e2fa6a9a7a3812268a64b170129a038125a2e9e4a05c44410e6122e9ec70d024071704dcca64b4357d3)
(br 135
(k 9 15 0x9e8202c0cac1f4c0d0374c70a18073850dfc058784a0e43d30302b4a31c75fe6403f08740b81c432d43c0f92ba9e0945407c905c0e3b8e1a56015fc0ed28bc1d0150dff4c02bf8938e1a823f81bdaf09ee643fa64ef4c578648220e9bf8ff3286a62670904096bbc24a4129a680eaca580f417f1b4fea6223fb1c128a8129aa732660741c194319e1e214322a86a6c708519430dc3b0702f1e162b4a01c2a85a6af807430a803f474aa10cef241c038e85e9d289a0ca1b4d4cac7b14a328623e94a647853c33b23c2ca519251523c15054124aba12e386832091063c4c9ba9899274ac99051507012ba00c254d3415054478a848070500d4c538f19e100a53478c825050dfc03c0c5433c5cb453478782d1501a698e04c07bac75d38839d80e12a68c70726aaa3c2c59034534d1509d34f4704a2a0dc0e079d82c0b2515a5638055294c55fc3da9b1d240517c1c10d7e3d0458a3c15b43fa088f218d5fc3c1d8d5fc154c7fa511bf)
(br 105
(k 8 13 0x4e9f4b50495802220092c5780818be1492a65f40d7d404965a819f4ac208195c35264ec4c442491d321382415f41ec4cd6744c9d8d4a51d89888a8782a24828213043c0f1d01d0f154b01e2b320200c5f8f4f00c822ac5594c10f7d473b07613c5652be92ab819a8960e8180f55be80d1c245c27f7827afa59d82b01fd5f4f3b470fe55a39d8d80084484254fb5030361101ab84a689e3ea940787ae5a793be9d81d8789d56fa122a374dd2b1d0a8188e048ac223a0d6940d5c4ef78ca0f2ad7cec6a23c3c7f3511fae49029568f0f1ec472bdfe3d3c9dc4ef6e8c105c835ebe7610a95ba2f9d9a81808f52794afa8e573f94a022b95efe2223806226c88e7fbc90ba06177042a8e7f7d00c650a43dfebcec29209b45514a743c1157351343)
(k 9 14 0x1daf818bd0c8f0b91e2f0646a06864d0359d25094660ca3fa85c0cc0cd4329b62f623c9a171511e3209e3c1720a3c670d0c7b17876478c8b94a0650ec44317c1e9d198f41254b12c2b3d9b8123700dec969a239ec148184e6c94a39b91e2f23d052d0dfc0300c5c035fd28bf032922e0204d3c136f084292509a491c0d0c0cade47064136d4840d25750d44bf268de158529e06866e0dc557d091041d091717c129a0780c5f1296a42320e864250c4106425094d00619410320642869e96ae07685134307627bf17e17149d97e4e8e2a05c945257092042744d0d7eda21afdfc4d135867f1530cfe869ef63d89a122b84c6f09431024e1487686fe149981e7f471fc2749bf153713a4d05df4434e9343fa682f1e9e7d19014b990f6920197f7b990927faf4c92c047b12c13ca41330132b4cd280495864cd2d5c1dcc8413b4c998327b19a644112decac4b4cc7808a8780cbfa58825f3303a321084aba688206e4ef7321ec3c420bbba323f9a8a2413b5f064de151cdee643b1380f4793b88578787ed1e3296084fea535042e24e5e02028323f86dd7af8c8794a2a8aafaba2794a1e17df557649c4ce30d57cfa048653427372157430c3478086a04c13a0c7d79dbfaf80a11f86764e11f86373b7f9906c1399a509a0fd70264f32028ef4689938334d350109c1743f5d0a6afef609c4c0f2f817c28dd03215fb136826085740d24041749c4d5c17cec426a1048f270288faf1b879d8a8421d878af3b27137f43bf11))))))
(br 131
(br 105
(br 137
(k 8 12 0x14ac70d012b93a4893aa72a62528ecc70d0a77e2992d5c6c488357f8e12efe740c912446f012b86cfd789a2fcae220fc3404c44d11a789d09d06fd2c2106904f2154c48c03504040d471e41131573f104069884400ce83454067f7f8e0c48c314100d1513a62027f7f4a05429674c40cfc03790027e12dd473046e662355280cedfa9bd813c8988f6ae0196a272d4709c3e93cba073aa61ec9d03571049d0549d3d1d2c032743f0dbf0f47e14c5453039d31a543)
(k 9 15 0x2384a22c34622e23a7b981cae8395d1daf09def188d4bc971c658741a31251940d8b188b87a1104f96650ec622e3d470c4171e9d83fbf0e8886a1d28039fe392c310daa64b14e96fdd45312d8f7e225f811bf350042e068898808c04fcc40a98a3a784e1b38a59924f00d273f651048ebf07e2a622f4a1c41c0d3f2781a8c434fd943f0080d31230c6fc471cb5ec17274f43dbf08e874ac70929106d4a7e3d0f01236a52100410d76fcd6754c111b621bf3507ddb0f134846c5d9d0071bbf4b0be223503d119284a8e310739c701d1287854862602e1e433b48a38911708b1c429d31a55505e3d0be44c41701025220bd0c2e628e0b8944f43054240d9ddfa58861284a1e079a8087a0f13d220f170f50d1c5a8fd3c278e49486223d0e22a2e634a12afc0693c1e8eafc2fd7929c8389e0fb53b0541e6a1e89e390aada1fa788852aae1834f4946588bd98e396818a21705d1c18b941c1a9289a9d31032f08722048c48e2e0d4064a01a1817c313bb62103312f2d09106c58b9340e01c5c24172693a0eaa0482225045ec2e625a02e8e7b070249a12849c3238b87e1711d35ecc4188980be198bda196a7b98bf0bae82e9e778246a0207f7eea01086449d4f0d431268d93c3f1545e4a00886637f3aba06115313c2fc867b3a0b50d3c0c1d0b6fcbf271b09e4a0b53c1d1b172cc2d4f43094b1220e01ce64bde0462c1e6a068420f350300c4ef782671272513dede49d2547f24af58237e2a806088f4914f2d2f2500d2d117b31c757))
(br 103
(k 9 17 0x91170883d08b187a2f894442e1a420c45c0d910621a5505c310ec621a867e7a3689c270d05c27433111a506a312104ecb4a055971c3f2c84e134041a6209c6242c60da58139fb181a638e5a22f60ec5f2212690417c70fc1a7a0382107e6a396d5f0ba1a960fcd4720c41ce32f9f86e3968882e3d00f8e174d58c53433f03f2a9aaf94c2dc7110858e0457c11c73f0d91030f609e950c4b04ef78eb2220857421271e8f60b426860c5ec16cda193d282e18bde39f868270d09e94a5108b83f0d04de5898693a1c89b82e05c526a310d0627e117b174622e818441f80845ed4c11128351b17044113507e37089a8182e621a0c41c020d88bde38b50306c452d5c004335903615a70d3fc708b412d14e74c714c6c9d2c330dd2813148698c1986c06473f06a7ec61fac8ae3f0dc70fe94cb1e4c64e574b31c154713afa96a61d89c298a80d2c4b08a741b0ca9d1397ec9d13a98a83b150763515a70d3fc7034661ba5cf251d4221b8c71b11270138bef18d4ac7350444b08baaa8634b0dc238e4f961388b4e809884688938cb0131630153175214621a05b3a62034a0622a1681ba8061a1b66a390691846ca210349c44138662131a73c4a54ee5cd80e39f80098b982111c725ab90a211d41a8da2331f5019d1d49d0c73a6a3049b239d310e73a634093809fa9bd8829d0fa593aceaa95c094358c9c2712caf3aa62a81a313f034099f94cc6743abd8263f0d65a54369)
(br 97
(k 9 14 0x6613c5f298887f45f10e58c832730362e192109021330b53c0309e5a66958cce9e89e334acc900d7d54cc441584464193621256524581203f432af8b2b0aa1e21204ac44cc588b46181fb620e32018ac39839684a78b84e916665610b4866223213cac4213c6642322ccac9ee6129a4a0b81c9a084640726b98484e13484246c091b873094db300c03916429a333a05c0e64884075f4d190c925070846c24cc8b0dc550b9580464007d4073721093d0aa2fb0ad34086ec64242714c246c09176cb07078cbc90bf029a56371933111d2c422330841eb7d78193a0f083620e2f916422fa2ccd34b10bec9b10702db15f10c58b8669e03c064f63ce80e03ce99716560781d8e213702e0745908070783e55f8e5a7a084f48b2920b4866108f44a336f0b419c0958b888c8683d29278d21111d829e4e03c3d2d4f0ba7b3a01cd228a7e497ed40c370bacc471040c0baf969489a370948e0f3a038dc072c57c5c343d81a833ad2056be1a22408e90bc0bd834b12514ee9d76682d5f09c0e0f9810df051d3c0d2ec0d348b72e740362c3d3a0f92745ae67a3200e2e320b8e66e117b06e223db303203e593ba01f65ae65652078e64e3743c0c732d4f0943)
(k 8 11 0xc90cf428a68a5551c9e8b352808534d128a2391d331103a660e464ba1b93a3869582e4d0541904a69682b29998254f13466560222f60e866aa0641c1e8e83ab20389a072b25331107429076192b1e8e99868188e8b2e80210596328e4e4588b29650a21478f940420808128e4a14bd93bc8257113c513dae916e2020a882324293c82f627867160927464ad1d344d32a744f269953b9e0667774392753cea0d4103240b1ce8e219428543a8af1a7882630d274369))))
(br 105
(br 135
(br 124
(k 8 13 0x52f2039323a620e81d2f2501d0d179aaf80f039d83d0f0ba8e9e63320791883aa81ea65201eff5e038a61e03c8cc84907869a932623a5626054d453158fc3c3f15411e7554e2620e9ef6012a3c88fd3cc42b0ad049e3d0f03f7f2bc563a760c4ac3c3f4f11c0fd0911d1c43a4a761fd18aa838183f0d0f67f7e208fd8611cfc34c4c92a862bf239fceb497e4b13cd28e1229e8e4b122065ee201cad224c8acf41eafc8e2a0bd7d3323e23a0bc8f223c8ac3789cc9e8be0f07f65a45803189e807225a1fd1c43a099e43a09e1fd2d0b57dc40fd41d54128184cf607f13993d1d006d37e074620d1300ebe067b473f0b)
(br 103
(k 7 12 0x3d17cfc0a0ba5892488786a9105530f6a53f294747f52a4808a44750400cec13357f3f5f244960bc63927ba5172d0060a04c07227e488051fafbfa892c1d1fd28582181a5820c881a94963a0883c11a52f03b0880cfc0880c762682be00cfdec050443c20af8821e0686fe0d85e058dd28bc787e045fc140186e3c150182a582e0ba569)
(k 9 14 0x1d4143a05e44bc4117891991a45a48aa8142f3cc7cf8af0d3dc394a7882430f3321057d0e445f076bf227b03c6a0781ced0e1c01caca40b0ac3d042081c07ab5f00e7733223afe01e7c461d1edb214a18088781d0e1c07a0882163afe4881c0b15219223a064582c05919f83d178f0e97d282447efe76860ac54073a050150ad1e22fe6a24486fe791045648818828648cc8e9d87a984375488aa5643875fc43818072221c0cf4fe12bd876073480f91284cb46d2449a0b3b134542e8983aa814a53c3d088b5032b02e9b05c823b86082171d13c92d03a267b03c4f0b9681d2543aa818381eaeaa8fc2b1d0ba5054220452243050f6436d27ce818115a8782a039d2b533102bc3172189a05b963f159921a79321721a582b27a585317c5a9f222962c2b0b171b04c78311d07462fe18a79920b45d07310342d3c0702c7631c3a51702a160e9742a0b81c5391c324434ec1681d74a6633201dfd4a2783c7f2783b4a0e761fc3a0e69314313294964e8154f4d0a24f4d710b0aa2e5352826b982d4dcb151cce20e9e62f60b90c15218129bba1c41fa017e2555f4d911c6910be185607c910d34251582a873a6215a44910fd74bc29d0c566217d347607986555f26d3c8a7a98154f13cab226e8122a29f7476625630c622615437f0562e4f0be1609150550d2c2447401c9644869e36c3c0e03a3e445cec0bf09042c039582c134f06c5ce201c160fd1531a50347)))
(br 133
(br 139
(k 8 13 0x76869efe0a836a51a8094a223a08dc39921a7899219d80876a515470fe2f0f04a1e423f8bc142127c3c5c20a78122e0b8e958208e8faff7e1785c6c1da50212fd3a388e9a9eaa064f8fc56412783610948b84f4d0d4211727cf8d9314713c171553d1d741a8293f1c0e85c3e940c1049426aa2f1157064a1bf9ea21e4a39d882293d4828e020b8222386b7efe99179f81a81eda087f10c368e762082f321d9481b3b0fe26868e021d8bccf0ed9e868e069ebe1491c7f04b68294f0245c0423a7ad413d1cec240c29504747fbf178887c797e29279320c4a726d4474c8623244d1d0c18948a22e188fe64235293c13475fa1808352396b2a8606423f91c4f23afc21290108c8e7d030569)
(k 9 15 0x5280e0347a7852528a4745700e3d3c9427d2852a504e260300c5b1e9efe86278260aa9f8e0601ca40711d3f1d5d7c3116403470e20e52ae8617c2d1e0869e0eae21bf80b01afe3a0978262a8121a1b570629506898096f0341d5d1c5700e620b018cb312540c514f8382d0b42c1dcd5c0f0e6125a1685c7a3a78c90be8eaa262ab480b0103c091d21969160991c2c4709075703a2f3108e0d0bcd62c2d31074620d0b130241a231551da4099a81b01168e61b070957210312d06abe188382f15189e42d544c0b13e1e432d08e2d0b0483ab81e0b02c47092d8f4f290c4458d4b4ef075711e1a0306cc409844066a0880c250731571d1542d0aa5a0e763241c1d2d3101e0700e7653b898aa8182d03b884a710181fd2044c712d018398ab8711d9680e3d1e945c348d805c703036ae0304400d571c14767c0bd5c1c2f0d9342c04e3dfc7f6397a08fe111e42652149fc6c5703d2aaaf8a557018bc0347bf88f7f050026228bf87e18a08ae3121a5694304c55690c55c133485a1e84c1d5c1332da4ae4252068ba1d313482d078dc78351b04495073157a517bf))
(br 103
(k 8 14 0xd3f896a5298d8054b3bc6a3b0d4154c3502e38198e2965496ea1112ca50108a888e4b67a082703403ff2c04c4524201a7e2a1880d294e7501434353a8340c029a94e1a238e0d9cc8f14ba8041b114b2308c8206bb6c752ce87f9d03e116b3a0325ba809ce8a7bc53ee8239d7314a94c421062e73a6a02a6f60140408bd834ae1f95c6cc30687e02118898831012921004148082a98a60765202f20311e163696088571322c6c57312d15c96174a2e07e02111a822262b8ecb4c44101545fc2700b025ace81a584e2d484d423be94e0246238627d7f0552a1abf8192c032586afe0d5954e1abd86a7ee6033aa6275ecfe069fcae262b8fc533f9d484008b4fc01539d31a543)
(k 9 14 0xc4f639688608988ae4711c024601f92d3105a6a781a11d3c5426d34469e21012910dfc004a5e41a045e4050d230c40198c08d447098c4061a7f8e4e8161a004af16862b9d606634af60585aaa00ab82b150ac7a23010515c0d034625a8e068098d02434c92a989686202836ae12025242208c4ae11a1a57189694d28b8ca210c48e8609886622944c62f604de42e522749d43b547151325229d4b3af64fa648e021a79d5298bd9f89e054952399293dbc839a9677d47f118f33aa55114aca4f4109c760947062357352bda1804d59480a634361356422e02189e42e0084c1331028260998cea18151f988422e278620a0fe2615319d43470d4210dd1a9091cfc811a91ceb1d4a62f606a60188b2115c2c6c0b02d1c5405b88467b4c8aa1b17471160b5102c5c0607a55908d8b84aba68520b252a24111873ef7b1ec2702948049491a9cc80505948b80bc8791e5cc71752310405511093aa7760548c2709e3d044e9f7d47b23534f1c6944f458aa4f27196762a164ec0c95439028fdd0a82a06128e27a9457b75d40c3d209ba734f0957434b))))
(br 133
(br 103
(br 108
(k 9 13 0x6e62135740c038f01c2f9a81ab8ae2b8686e00b48570d2d0ae1a2615ed4d4c41b8344c4d02819ba019aab949081a0f5740a029c87e050d0baa2044fc0abe6a06139b8168dd0a4e1ad2c60693121574788f511b94882851548e853f1550a222b87b1e2ba3cb2d2a24788f553ab484e210537b323c1f8b40cd217c4e3e1402888271e6e1a014dc0ec5426822f82c79cbf82600a21035d010312f031a51e02188de26ae03f7f0fe823f038f5f1a4952e8190ed9a82a90a88051081ab82e858f1b9486e054855a8987620899abfc79ca98858f23dfc27132753b8f4709c551f885a58c2bd541c0ba38850b969a51e1a7608285a78f0deaa05dbe9d5cd411044a692478feaa4c9fcde149c4c08c28ba2e3f85cdc530e65a2a8aa2da70717570fc2bc583753b5216931a5)
(br 101
(k 8 13 0xde6257372906ed28f0e44dfc39c7022378f0ece40283fc38f391302711cec727f1e07f3bb50f139ba98a8cb3109cb10513037cb317300fcec2cd30a371305f851b89c7bfb1c345894cdc0b3482732c2c84dc5f8f0d0dc028a82aeac70b01f0a3f0590aa71e72c603ed447270fda4ef0dc9c1b938374716a6e1a1e771e10a371f96b481b8443cec1103cdc9e3d8c530fc42d26605a0e0dc231e1e1081c0d37b53b11e1a01d5fbe2c0ff1f0a2223cfc22a63f876e50f372713a5)
(br 143
(k 8 14 0x1d0dcbd5413018bc031e03cbe8f5d530bc8e0782cdc199a80e0f312c47216063480e38790300c5f620be3c28aa818f2030dcbec4a40dbb61e2d031b8bf1e1e859c8062f1a4a4058c0dd74aa09ab8132f3cc7857512c4dc84a428bc9625e2e86e0a02de63ca4361b82c79178352f3ca8c79cb185e1880a0f0bc2cd4dc056906e36af8eb20180a160e6148503d0a72da0782ec63c3722da40b017626eba349626e1882d8c143518ab9080bc2cd4dc078bcdc0c1a9b8fad23482c0f37030500e113101621079a81abe3868aa22ca7408398ae8340685d13310737035a42043d161b1e12aaa0e07844d4089a8d89209b781e211101fe23d1089221034b27a5a2e855a79513073157a5)
(k 9 15 0x3f2b81452c78c66399819620458d4a7e3d752555d540da3f5dc70347c28088781e941dbf94d4a088158e3c23d44f42706a08a60a23ced4a0d0358c29938d80d02e3999fb48c611e6a1e05530cc220f0341c1105c7030630f00cae0aa618c020d032be380881c3c0709c37089a878dabd2cfd78060fc16063a6391ea65e178080b3923d4dd439178680757a506a8b11038a60d8e41a760fd4c0a13485113f2d18c319fba9fd54d40c028e71c5106a9a7e30c9a7e72fe0ba7f28aa85d353f4d0147f429f9cb18821c89c7f0a1a161f88e058d47626fe068209a8a9c87e1fa081d9fbf9cb18285e1fc2a941a9044f0afe2204566398533c8507276ff867e0e5fd0a1d4679dbf9c9fb1a9c780d44c46955e9c07472fe22070721f81434ec51089a8194a528980d5c0d3f8721a9044f0a0e80d27856304f0b4a221d8d415078d58c14215441b11186367e1fad4e4ec03c3fcf397f1a89d8d4e3c3f9f504290b4b2360d0706c5e1fc2955346307f0a1a31978150503fb1502a3fb138f7f390baf5f))))
(k 9 15 0x1a40b2a89ea58f04e9ed27e0f6940c89d0e2b4f8f03f2747a7b48684f05b1b1c4f8f2f0460d19869378681a1363470460d132f0d20518c74ae0ff688ae12524223d8c13c78a827850fc696323dfe55542710ad3960550a4f1e57290248f1523c8f13632f4f00f197f1995c8f0eed40fe163c64056d45a9e23dfc6f099fc293a3d29b85a19058520d8f034028688e059185e1a26c62b8632359014851b415a434311542c1d090640709573729211642f968680a98968c6238a859b804ca964a55c1681e0b034b58d1c0d0c83c369b858da5917c34b4a63d3c0295c5e1159074d21b8e2a86e8e098e80d1ba3c7812af4a2e0b93c10d285554025244e0ad208e76192d43d3e3c318551cde3480c8bd7cf5274f8f953f0d32a3494833956d23c86a508cae0283ccc25bcb5013560a0f0521793c52c6a5131669e34daa3938a9b866132955c15dbc5e1e6e52c788a9847a50623a07c701a55474f03a0498cc4454c0f1fa941694ed53cdc1f83f15474f01a6263c70b0fc0d528e82a088c58d4c471654aaa239f94a3a0e0e94c0a07370c40a8c53c31c9cb1fd4a45e393cfcc7528e9680a5501405156318c63150b40e7e9e16b7d16cb11d2a7e1dc70b1300d1d7f1e4c616b0a56522f4f10c320f53066940985d8c3b2150c3b186330ac619613630b0c8b52d059867530cfe56be762a9e0ac547f8518c2a7e2d4543d4c1d8a98c4f0270a1e2d19a5478f39))
(k 9 16 0x16c63509c780c537502642c78a629b181d88a6ea4a0db0f6303c2a6a0601ec61d58c41c3153b14c0e89a09ac7807dd01c5f2c70b5f0ba76350d47503989b8e10ec0a0f41151b45f41038f430d4070b1648501a4ae8209240d4dd5ec351ecb48505c5e2f918858dc099790a428ddb45e3c8f05809c7a0af8626d851bbf8f6753f80b0317c70d01616a94971e2e02a3c2e1a18c149225a94a64a148530f371b4a31e86fe7a1b482be1057dfc2c979fc634a0fc41755f05d2c01d7dd71c3f0747ebefe0605d2c1d3ae390a1d214fdfdec12d041e6d99e434b057517ca607d297a143686ab2be18c36b29617d28b818cef3d4cda1a875e33b4119e6d53208783b511e896da0a20c2bfc7888071e948c4e514d280c6171c44c7189fbd80502af62f3a9fb181ea3898740380fba267f4ac70b10cf60f43149b5152d408d247405f2ea2a6e899f85d29b83f0882d8c089f8221e5ac2a985f3f4283c3d0b05e7ee5148980f1f8f42d8e963e644ce385c82639b83b5aa2d2d343aa58de7408bf99e8b0eaf6990ba51d4757b4c803239281a757b0ea6333ae3d8f60b38d7b3199852148e1a8c73cf62b3a00c54c67b2c8061a1ee16641abd85fb1b932465aea018076636178e7e0440308bab18a228d3845a1b6babf8759d1d82b160b4b050163ac46f6eac622dec8622d0d45fc18ded04630186c5c5900c348b7510c227551050f4d7411d5ee7416963d8997b1306af6c60b8d8377b1ec4c1563046f6171b0ba58f69)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed3 : ClosedState 0 238 (0x440104000000000000000000000000000, 0xa1018000000000000000000000000000) :=
(br 119
branch184
(br 117
branch216
(br 115
branch235
(br 109
branch256
(br 129
branch274
branch284)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed4 : ClosedState 0 238 (0x100000250104000000000000000000000000000, 0x4a1018000000000000000000000000000) :=
(br 133
(k 9 15 0x1440d6f1680c5511085297915436a4011bc799722d640c511643606111d13e645ca1285e43a169d4c4bb1300c5513214a40f21ce2aa0b43d04774c0d1d5e53352723180ba1444d4c442846ec18cb8361c4c02b1809321a8886213006ab2a088e2063a58844fe550e297168a80d3e1d0429850c1159750816f885a973d710307a418705a7a64a0b8899ce9855354385a4b84cea2a5d92ee2388988a08f22ab7841972a8a9c8721c96622c904472aa6b0a3c8361561c3444c11540b0e8505aaa7a069382df1027e2aa722a6f520089c3525c6c4459164040d93d640c1b1117036de0306c44dd5cbc3883cbc09ae81807898f13902b881e98aa17378211b030ec6f1ba90b4871581898690a0dd0a36035d00c744396a144c2f0840dc6841315472e2154141f9beaa051c95898052522c4dc40c2b0b8567202a1c56aa04c6e05551cd4868e207237f154b89682737c5aaae2260dc9d0a0ba161c04c6da9372771052f1589)
(br 143
(k 8 15 0x311bc2f214744cf41d429481d65278313182978092e411f4395903d17c27a1790e7a413c4659738d548c794b81e553d39250aaf121074e2f20dc451bf100c94030d9725c810152e797881f08970281be835040ecc9c48b2a80a977d06819e948f2a70d80f014f25e82f60842979710f4423a06dc65e84052c031ec961082a0a061082a0a5ee20a474094840c214b71238901e2f990740d873d0634a6f0c46f188d8b2990ba62df4a5e2946c1b12da4b8349f558f5e41084c7179a12f06b5621035b5ec351148b4f9e868e808023c913863c94a885212c4ae914253ccb8525d1141d3d870086842118f76c27cbcf61e940c4380434310d86279a52f06c9e2f211107121030dbf508d14f442360a4f44a0d0946f3dbb974b57)
(br 153
(k 8 11 0x284c10d528236f7b1947a15429eea41d4c5bc233d8236f691a48514ad246def23d8236f7999a939072f60ebf51c958a8684604ce4ac0c1d9763b1b0980a6904b822b39150da9001b4d2919541f1d03e36030d578909437a5d543d01836f63a3157112f613d12f6ca3d1ece42d01a1401428b5947b1f1da115cfe8906dbb159d80d54f61685606721a06846de2b835546f01805ec2a86b28a1408e9fc1a7a3787f3d609687a2b033979bd)
(br 158
(k 9 15 0x15aa474ae026463a37c8c1525d48ad54af1201a42ae6e2a95c061b574ae26018890322958e857230ba1d293e95bcde8f2069c55c2722dc43a15454a557372f09c388eab8f22d01a0d854aea11dbbdf5501aaa21d56a4ae0a9e5c4dc272c4a13a952f3363a03a52ea0d54aaa0a580300636ae1695e07423a1484c063895c1687dbc063b4238a5bc827155743a0d8ad5cec574b04c5557030dbd3d294796d15cdca901a562a068130da56d16c4802004344c069e88cb400d09ec46508045a52154ec35e6f411968521d08d42e2f296ca03532b56f0823dd3151047a34d047ae22b03104b33c958f4a10f5d4565296096a979057420d00c1a2bd30ad2c750724c1306f47187471754b03bc675d317a3a1aa90b49732460aa841a14af552f203259590e6f9c4bd797f0bc870ee98a90e50836f40cdf1c4df64c874a106deed9680d15a647479714b3d5539)
(br 163
(k 8 15 0x1b0195ef422854f5570eae3437613956cc2ab896a5d2c44af6853206dbd5cbd0425712062ec852e0ac0d5cb30d8852f52963e0188703d31d4f12aacc552d714b4c9c8960a9693257a56504c891517a0fd27006960cb122a260263e077a1084c133d1134acb523a054e57a0372975bb00c552e5c1f609ec3b01de80fb78d8d207125786d2e96ae1a03a14ea57b159739d305a3a97990d2f625cf6f55cc4149ca64691c8a52c25bade838ba8ace532328f4651d40ca52d7a3a599663a6512cbd1d4c9c9527b1965296d3e204daf7a5ee0896019eef6cc4b304716096deb28a900ca52c755492c750e86de9e8032c582ea5201928c115ba9821d0dbd074eba612cdeeb5209996a71ee94a5533272aa1c465c11d166aa2ab29420d3dbd5779)
(k 9 13 0x552a5a4608f41e8da5a24317b570c165154f475127b0553d152fa93722462189e91217a25548725cbd49c95e050765c11398738763018232e0fd0da7a07aeb2e960ea5c972f11bb0f4060f4bc44c6f43d195ecc11ed488504cdea46093c31a537572f2a52c1d2582aa5d2dd44b2ba90dc5e698e8f1714b3d3913c258ed54340d11152ea7b2a5bc2a5d5c52c4b2b390ae1787684754bbb0be044bbf806751d259c826b12e84434f6f5e41685b0a214842d34c8504446990b4aaa7a5e0889e3d08abde85a60d287b320ac4c00d54f4b417ae876974ce434ab856aa2cc55112ccaa7a3a820985713030ad944b04cae067a0e95c46f43d1583d548a80d74131d390d0740a54a7b0a02aaa7a5488a097802150187a1e94855156ccf4d282e2960980c0d00d2f1d41158887129278359400dc684030d3dbd085291c44a96bd54959525e8bc742a4ea5fa617a5b8a084b7114e1d151312d7a71033d39798b))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed5 : ClosedState 0 238 (0x100002050104000000000000000000000000000, 0x6a1018000000000000000000000000000) :=
(br 101
(k 9 14 0x1f839ce58741ab252a5e17f6ac9963f1545e179a8e872ed0f4723a1e11c5e722513c8905ed12b12128bce4741f4c1c86d16f58743cec334563a7245839f33f8ef68883b1d077a7d6088b85a448b4fc3a72327bc553b0aa493b1ded070d13c1742df8755f9f8ea3a72072761ce1ba8729fda178c3133904c7302b0cd7b74c5f8e4222cc5a23da6a0b7b44c5f91ce4fc1709255110466a132ded050d310768e278089e39131da9e1d6fcbf5709e88390fe97eed1c804ed1cb783f4c564688e8392553c4fb74c0e5d51c1108e7e1d3902b3b1ded130d791137e01112bf3f76828bf238ed3b624fc05ccbf0507e8af750b42daf891123976959da02261e0697e7e0deaa3f133917ed21084c5c2d099ca88e6158990a5e1aa16fcbf0ad7e73351d110740d445541a9d6ccfdcc1fb24ac4c3f1b6b3351105ed3105f889c97e01ed750c92b390ac03da26f2c60387939659d976168781c039cbc80b4ec37b407892701dda0681a0f127e42844169c838bb17889a8e8998660b1873079daf382763984c138fdcc06f5898a7079cbc9d83a38f20bbb47485448228144879514fed2722444e689ea3da7e020444c13c1d442f111757a101a06a78b8166c6aa220f555bc9b11863111d753108b15734c92b1d110c5bc688e8c41c4c0be5145b05cdd4260e8e72072237607050a7b983a38350c60d355536472ea222a86a0d1cbab79882b1f8d2a2ea6c9453c07b43915d16bb3b47262de29eec5da8ab87352036eca921f24ed0d3358cd4c4442a4e5daea1307392a1d11d5961331072f97)
(br 143
(k 8 12 0x238063a01a12c82a828885d3715c440897acd89a8857d0b2f22151164dca41d2842151590442959571b06303790bc2f79593906e81508420620486c45890b6ae8fa039b8aa1b11570226253954352f1529c111baa9025e060a1a0944c2f052b8032395c4c0aa380c238a9782ae80e70818150510978e2bf0780607a10157e2a8e57370132f0191c94e40181c7d1bb68c6004846c0713c900e2603a3aaae807130360fb1011d01c07131e24213035705f7d1502b6217c55b4bc038980c6d1555050d89)
(br 157
(k 8 12 0x325cfe791313d0a520468403f5e462065a992aa0387898e876690140c690107c4908ae83e111d13041a70e898ea1d0194d081a11992730a0341c09839c8e8972cd3a799a29d6544de068c4f252d3a7da089450a0ea14e40d4280e111f965d4012c835a7b4551a7b4721443fed6921446cc29046ccc91f9cbc8b259f6849ed0d053b0b351428b53fed69035d306aa8fb0a64bd50bda0b5669811b351053a61185166620ded21bf142bf8501cfc0af7f13150301c4a0304dfe84e40fda4040e18ecc491298c4c0a07da03813157f05450d58e9da055bd5482099c9281e99da09dd8af160e77c4e3f2fc5513051502aaa391bd7e334729227db6a0145455ed6d0147d769084d87f516c95509e8249ed13070d89)
(br 164
(k 9 14 0x557906c11550d13c5502a4e9e6e570dc351c4587e2a9e4bbf8aa034ec5971131c4551501e5dd5e4e43509815f2544133902957e537070e41a459a95c35204afca6e232e073caea088e46e0d130345a1b8265aaa6a2a5e0d4111bab86a154b41105af030d15472138fcdc1f9cbc81a3903554b47d05e7f350443f08dd86aa8729d4feaa2f5d869b828adf83f9827e17939bef803179c8033905efe6eaa039f968063e86e0fc1df51c3f9b84a7f7d03550dcbc1445fa9b40e00858aa9d8389805b10dd74130704e2c0c098bb3f15376bf55f5df04cb40defdd4bb09aa87d1add84cbc14543624750180406ba83f754f4708e2a14cb84e03f41a0a088fa0d03f41e5c9411168843e8dce201128a829a81ca39681b949c4543e948341c140cbc1b01cf2068110d270e4fc0a2aea05434fe3f1565e0a6a0d834790a9f803d79ca2a1a0a077e07f12828a97824dfaec14361a0b4fc3f2a82a5e0a0713da768e4fe8501c73122090b7e0a87f0503ed0e32e3883a0e2629c747e06720b4420f13ae038062900c36fc35ed07403a265a060e7208e3e819fc5414050944c2104afa0a060f12aa64871033c84176a25f454140a9a97e130d0e2bff1391125d120a8852e4482818e2d10347d891cf2898397806168294729e5544bc0a771c31f9540d1ce411cfc0fb404f7c5a2a05a72e25708415038e4b554473f03894fd3)
(k 8 12 0x342208c2852950ab2a130d32426752a90a111c40e2675972f39142820349e4281ca5ea2acaa09789701b789e25d3e851c00e85c423d8cb94e47552f022e20780c55a1071d39d32845e5515c820397ca8de0181d54fc6f178c1f53681509968841d545893a08685e41154823e1783f2d10aa8260bca49e5a820fa60b5c416e09f82d71410aa2607e07860680c0338a3aa96839cc48aa01cb81683a098207291c40e728e068743985083021cd3a7e980103872ff421c55453b78e4fc0c5509e8213270d892843106a034203b30aa06310890755152d05402658741c3e8aa842a88cab88982a18ed8151fc10da22e200cda4fc1052faa109e483cb871150882a0d7525c118a5f4546a95044344c3514802070d03052fed)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed6 : ClosedState 0 238 (0x40184050000000000000000000000000, 0x4b1018000000000000000000000000000) :=
(br 129
(k 9 14 0xe4a35706c651eac83e065e1683f0a037b0211f0304e7a650fd685696877217bf315a653ba883ef656223284ae12ec2856530847c3d388ac140cfc743d0f69e4e1686a27136500987270abd67b2b051ec6e050ea77d900c125e7a17a8c5a336d4dc44843b83a278d110421a95da82619044d76c4f0893d68262d65324260883b7766044971a423e460053b8d59098641d5d0bc321d0921406f67e0652c062a8430e0a098270a4b651542fd0141395c0b5e32960d4840a063e0982613d98f8ae42a8c5e3a420642642052d214ee1949c3b465623161a1e82b8511006522a8a4345e9e3a8442f0e83a2f278553056750d0e8bc9e3e07c74098a53c272aba8aa1f088e8684216426713d0893976131f2fad00c0f8ab16063a1249e3a87557cc2c9d43aaa04949586916850752cf986a5257b8c581871270fd6844bc1644512a822ee02312b21214cb30a1104f5f3b0eaee22ae0c84f578b4b1b15a4b8d128ad051f90aad9115485642b8892c11091b2f07c41298a642321d54ce2048d928210910456218b10a423f1af61ecba3f0ac1634029790a115915c4f0a4ad7422ea6a108114f0eeaa43e61d8ae9656321a01f26a1904210c39c457162f8490e2b298fc282b770285aca10877513d95af8886d9095656084beecd42119ad1d4d)
(br 133
(k 9 14 0x134ec2507193a868aa0b76c9a075101c5d1c038d9782e0e9c4f4854d0930277578591724968aa774d0736c096de49c44e459c5343722c341440ae81b5e20574e25a38a681a0a0e9e278ec05031969e172a8746f8682414ac03134eefc069d81a322e80f07c8e814241c84a43a9640c750073f77594702e222c848681a4683405093b116420503074cb03c1f206bbaa9341ca44f021170d235768e2f6d224212f0288b21192421e2e222aad59245b245c9a0eba3e06e2407088e80e1b089782210838bc08878420e06ea052120e768184404c281c7e39890fc07ed089792a99da890073bbf750d564070a27a02958ba5102839382b5d288f83e06028fa4d072ec0a4ee28e074525916776057109938290e89a05598d098f842028ed290156536ac59dd8f9a9784d075a80e11046ec11b3108149c4d1f0ec0c0f8280a21154ac3e9a0e87eecd41f1382e5d149582b138fdf8989a0840a9bb604f1a260887c149a5633d920a4d07190dad)
(br 97
(k 8 13 0x3ea32594c13ad0f41902a98ba4b1102f4f110b40f46044bc07a3533f15afa3f2580da78857410acd692c445c9407d2dd40ad7c0e76e21d8246a1e844eeea5697ac82207178ba09531549e170449e178b4b1b14c0d8b80756ae979e8f61b4fd9056ae979e8ad2f112b47e4b088b8e27b0c80708ae8da792a68032352b17064f5642b1ea8832f60849aee235a568de1580eee53c33f01ca6f7463a1681c038ca68137b1101c220b83209771d444ec7c1713cea038b88a58ba105d43a22159744cdb36d342e8d4769a560280f94d0719ad04f1596899dc0141c641d0980507192bada30d)
(br 93
(k 9 15 0x74038e9e80182474f5dc750981c03c68d43b038ca682e0662c122703bd8ea5e223dbb48d0386a191da6ae89a3905294f00b0a09e175d049d89e3f0bc3a7b0a1f83a683a3f7705c327509c0e17a142e420b95ae888f8ba07c5c5e5208837110559134653d1c83e81117502fcedd414440ced02e2aa78f5742e9582a688112a79d45d0ac145c44652c8117492ea3d874e40160464328ed8826258cae8b80e21052323aee4086a1317502322e134644d351ded007b13d80e27edcb1ec2e0b954842f2709a320eba05232f60a9e03eee523bba8ea0cb2ec49c756f828191ad88a4745fba874290e9a81781131542e32ba7a02e560b90ae8321f0ad74743a9587c142f3d8eb7e2b0c84c9c46b435205861f1300a6e1743b622f5a32bb8f6093909c46171740b16073b80e04829ca783a6d89c3e2604842077b32bb8197b0320e12727e204746e2d0138b07afd742f3d9f8091add8e99e3bc4e2cb46e420646fe607c745d13bb0ba277e4e0af02a78c968387b0fd747b7586e0f5d81130092102c69dc64c9204da4e0382ba91a2346b8609c0fa8810730c067f961a809c38d491d2b11a3)
(k 8 12 0x812fcbc4205eaa179f875347c02ebb1a13b8a38e21387ce2355d2f05f6226a897476b427109160a251740a2e08b712f550bc15357e9603ff01db586955300ea6077e07c42f64d0a63d2f1d0270fa9c48befd7410b0cba0fd0f85d0149c3e3a0e0767a951b074b310a981dfd18f60185af64a3da68da38929ba57b8a48a6365781f490501d4c0efd2c0b8bf0e8781c138d7b2cc0f2345c84bd74270f85e650f8b9341387e34133897dfd68920de34bc71028b8e2054d0e2921bbf4b5911)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed7 : ClosedState 0 238 (0x40184810000000000000000000000000, 0x4b1018040000000000000000000000000) :=
(br 96
(k 9 16 0x1226e288e40e8643fa7e37530f0a6be8a1fb29aa0eb555c29ead48560e9462a7e5494f556c1d911f017ab0f0b62aca6e87e2a3e8ec1748e4d5b2c1c45072fea951838a9190cab63b9635bbcf01e2207b554c3e8456c1e14c54110aa2ab7767e053a9bb190a6b62baa3f6609ea317651aa07e760e3afe0fa9525076a80d9292a2a0e7f52725183f07a91100eba254322e8d83bf86e0a864952e8d83d4c8968b637a98cb1103352175f4954c1c85264b6a62483c575351856b6223a085195b085195bcb1f2a4b6148b6f7ba2a61454e5838ca9ea837074c8b25d51888b86f1f0643642bf9b85b1d110b46f1f0b8361d11db06eba14ad9585acb0fb2a549fcdd547d088e82f5d12a5519a90bdfcfc1c3fc285e7e0e888527f3703a298508ada9c890822298278fdfd520e725b25194323515cb608a8cb6cb963a0b7ba5204b57ba12aecd5fc491f9fcb60f1d16c5b2992a0e4a256a6ec1e03a78cc881586e9e535d9113c371f46e563e0ea9cc816af92a3e321cacd482f915b15051223e4ca987b53a914c2e8f94e443f2ac14a7521fa44a6174747a82ac95ad8a85d4c95d3c2b17e45fc0bf4d436028fc56a4b44f0ac0fbe8fd4e64211ed4ea41b8fd7e44a92c8bf222a814ac1f2fa983e8b0ba1d8b2f9a90adc280a8d5754c2f9081d513d95ad80a21158a629c6bd8653f0855ca63752226497c1b0fc54b4911f0111d5d06436ae0ecca9837912914c722b14c558ad7ce4fc3916a782a8bd75f455179f8dc4a86d7ce645fc252c83f598d00ab22a1743bcf08634fca6571ba9074d)
(br 87
(k 9 14 0xdc01958e2dd159741ce40e7a78cf15d15a981680ce52a0e0d54d353c4d01c4d531d0a7865681ea6db7e204da0f465797e4dad5911026ca158f8427101f2190f958885a8514c0c394280d3c65429657414d76142c95818e82ba3153f09e7e1d03a22ad10aad5dcd210455a1d07454ac1f428565f11534d1342b0ad3426aea9c289a1f094eaa62a0f8ea213702a8a3704c7caeb7556c4289c3eb6169c94c711c84a49531642b111c832098fa99f8a803c4c2a853f53124b20e2079581ea67fbc94a9f888ad0a8f9ba713a4ac44153f5b1d09c0a888e4b4110654c840c8a8283916158422b3f02a56111d10a27d6ce8addd5f53350fc01454ad6c37896146a2f8aa98fa68e20acfd343f1082aad2b1f1143f410e2152d07392b437e4865ba42130ab099f878263f5e0f8930ab603e155a56ee8b63f154d53d5a9)
(k 9 14 0x728e765694c94039284aa61f97871039c8942f1c9f87637ad06e4e139f8ac0e3e8ebb220f8729136d68724a0760e72269747cfe64111ca449a00e7203c893654fc13c0f232a1042f9683c58ec32724a2884a26ae94cfc569a87cdc16ae8378113112fa91945d129fa441d0fe441d8e9594d3401644a44a062fab454898fb54493b9343b8feaa99760deb4270571014491f53912f5b3542b01d36fc3b3e876ba01c9a76032b3901daa0380c5cee6a9dc38ea8745eb55c6ad6865ad173541ab2ab6fc3b076b40eee839cbfcc83a0e8181f85cfb765eba379442576c84562e15c84352b4d176feb4442ba683a6f0766f288eab88808945346fd5577702a7e134ca7e0e0ff55fce6a41f0b5942d0ad444405554152f1f02f5d549382a56ca329c9f87e568455c044d6b41f15476148485088fcad7f0541156a88e47456a8ab95a6871ad02f57ad3710a2d214d026ae2f1fd55b59)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed8 : ClosedState 0 238 (0x8000040184010000000000000000000000000, 0x4b1018840000000000000000000000000) :=
(br 87
(k 9 15 0x328baa6578d40f9594c4de4350fdf9aa24a99aa099386aa6f29e0a5d41a81ed5135d06a9a0afe2b5740fd682d18ed00b4646ca35724e46a885753410b05542b05ad4f039268c8d439137f1820739a33f0d12c1aa561b866ad692d3cde032cc78dbd4c794f5d2f0d453137f1955a0986a19ad0d00f2b6f79a357018abecbb4bc0d768842b878be9aed534f15c3114fb4534d5dad01c5704a6afd2c310841c2e9584e0e1b46222b4a62a1080a07ad31053ad3114d3d34af1abf8350f8a823038880f5a625684434155686a121f8f95a15314d2f03e2a01ce4a61101eb4c4272b704029481eba56154e4ca21070da3a913ca92f0ae8ca32b442ea278bd467e62016b40295d1a6a1928cc417e6889089e188a5d407eb7045657a32321406518a9f86814e74cb9260af9a811812e9d4c43ef20854c24a98847c750b5045621add55b)
(br 99
(k 8 13 0x2213cbd6c089781c14c6cbd36a453012a69e2d84e534fd5176fdfc5902e4fa70b49e058109c5b1f16f54bc54341109c0a408f54cec3e1083829bf8c85e29bf8fa685313888dd5309ccaad717fbf072a617e43c620b8c38842a7c77638dfbf9e82a909388ae2138e36c8d90a9adea9764d0282217a8d740b020295ad5cb043976220a8c44af01f2daaba321e8ad0f9e96d545f0f9385f270f828a86ba8592d8a8a6051c5fefc22855541f050d0306c05c446441144647c13c647c0fdaf848091bd94d08e7f7109e424d13d620853c26ec6413a98b4752785ce32a9e908424f4d1bd515eea208a75d088b85dada3190d57)
(br 96
(k 8 12 0x7185c557413d4f540d96d744d16a79889fdafe178420e06c2a5e7f4da902a076a8b22e0c8c41f154d5d13414f50c4ffc61bdffb54e642ecedfc0edffac0bfcec15645209a5f5202ad89a13828f8a868ca06a447c1f94c7ecc312d07e5d593f85d29948bab31a0452253b531210a30f9186a44468f9081a14886342d94cec42624c9325186af8ad5828a917c42fe7e035323e558adfc143fd5856ddc90ad7c07f8bc7c5f215d0bf3217db5fd4d34d40f81710afb68440e0deca68217f2c8422d3781c6407378dea84f0445d46321a4c86afe09cab0516b289e7f4d0436aa676109341c109353c2e0b353b33222354429a0889b32a6a36f3157)
(br 93
(br 97
(k 7 11 0x20d6813d920d489ad56c89509ecc0a789a110f892a72a81124955b54e835a6c93cad20aaadba8222e8f8ba0641f29e174ac13650424d1909a7c0d68b95a32ab44c1d81d940d6ec625607ad750751d48c1fe608ac2f4e07ad19a3)
(k 9 17 0x124071109e53da5a01cd507fbb4a5e4116a89ed55b210855a3c853da3e3298898927f354fe421ad48476d0bc53d6baac80ff7f911d4263a83fc390d6b5143a91a443a91e08aad8ad14c889ea901c43236256a4472476d15b82074905f52168625e75ad0a42a3e7a32914720b41fad23c128c46911d754856f2d5407a796c04c3f547ca37685c9a268b427ab5a4295a5a0f910cb7e5b0f8e32b38cb49914afc5f0b5a7a1341e32cc6b5aaea05fb1abb2b5da910b988adab4d351571a078c8221ad69887c1fd5132102796d5a6248b54872c1f79072a32b28c1ebdd455a683e17a6c89221707d3484d4113b411568b8221e5613c52390b9582f7f222792269aa4d4f54946d55b2a41c3fa69865b2fdfc4c10dd8425fbf1e41dd644995496cb503827aa421b4846a90c281c7c054bcfe35485d77c2fa9ad3d555d17eeb59194b65d29195525b3b55e792d8f8a8914f51922d55b1e45b27c8946239248accf2be48946224203966652456c547dd418b2844115f2444f54a8c44846503dda5b85122b62a3e264e0fe9a5a909d89a26884c5745b5183f822a4a82e395914642321503194d52115efea95183fc1f5483f462a324be212d1aabe1f1528d7f0aba267e324115f2ac9b5a562dab45d0a8457e44ad089082b019dab4ad9d2ed9a1a875278a8fecad7c1a88908c9226528c915bab12248c280c222792026566a0ba3fb2b9dad0030fcc885d9dad2a5465b11213116c17d496c13a31117cbf2117e4227224e0acb626030bd9635098270a48d6ae82d89af8462dc88fec752472c5b1327151f05))
(k 9 17 0x6f5301865270a54d3c108552790d69bd4c3ca981c8bf88e2e94c569bd4cd5fe645695b477e1785601d547c55ad076a60deba5531adbf1023dad2f75910fc4fd50be1f0513c8827d51f95a1f915d245d56c2903f5d356aa9902651f00a5d292f014cb0ad753c132689a0f909c0fb3029da98bf3d04cab4d5302d6988052e8fab51e642d8f819138edd46c0795b4e6594cc9224d0280a4d531340f5aea62138bead3501f20a7572207ad3112211a44143f48a9898f97d48a84da90445d8540b5b32620285b1dae89b3262719c6b699d57688519407ad555d01402b298ccdfbf9222f02a6f2aae82d395f816642eaa85d5591471357ed507c2dd5912fad174ad0a82abb22b62a8aa2a0a9660396934ab053b005e3392ad698d480c944df5a5681c726f5517c885a0ed5ae227bbd509aada9488053b569c9bcc42ecc574e26a8155a0297462ab237efeea134ab05ad204a799155d6a4651c8be2f908ab65314d00abe379080a63221e8ab23da0b5345542816441f07cf596fdfc3f9f8b6ad71244915f8f828428d07d5a21bb134421fbf17e2fd2b43e0f90ddb795a5687e445574bcd42d8bb5a3a839a714ccd49880538c88bbad0aad8bf05292f0844e1f07c3f2156ea977da0843eadbb07c3c7113eadf821c3379775a62fe260bc7c110be46b402c8ad87e9176bf8183517c0e324cd482ed91f4d0ec08eccc96c548422b511455292557529c03ddec976136f991bd322f5a6205c64262a8bd6c6f16c922daaba8e36f0bcc826712fadd55759)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed9 : ClosedState 0 238 (0x10000040184000010000000000000000000000, 0x4b1018010000000000000000000000000) :=
(br 97
(br 139
(k 8 12 0x36122682417aebd817aea7b565c990fa9f2a7b551f47d4c9aaba7f564a1f82e493653d0c176a93c244927bd826575f53d549d0ff54dc276549d7b492749d770eef624a64ee13aa7f56423a82e775d2786e15556fa375dd513cc326a749eba86379442e3eaa83e909346c3fd5ab06daa6e127a1b2ea190ef2b761eec53e5c7300a4a954f1746c2a84a95ab2115421ab73d509a9)
(k 9 15 0x247a490d170b41b1707a860d0d858892a7b0f4b545958a70bafcf6ac3f08845bf3d2d0d770aa51156c53458a38b81625c365e05e685c946da2c648bc38599a334345ec484440bcb92f3a4b868a29a2687a4f908695858868b807cb2d35ecb5dc510b4aa1a25544249048f621a2e27c342686d884d5d4a9ec7b0d2d771924d251084909c947f60b9085846588fec423dbb9688b9a78289e93d340dc6c9e9a12fe06c1186c241ae6793704651050fe9917f187f1df1b29b93d341b3d8bc048deb247324a873d90d0e812599917a48426c84a12365cc1352f4e824a1a7bb14f1109e224a8482d26b78de224e86d4564111965a731eaa827d3b98952a821aef52134f422cba7eef3a3b9346c4f06cdc597707e329e8d93d34244d135ddec2d02414371d805cc370e63fd3f27a68733f26bb86d189e4e8fa7a4f1dc7a23a7aea55442f2a84f5d1705d779d30562cb4f51971f48b052c53410a5caafbaa1f453ae95ce84297d51725ca94d2a411d3443d590a895cebbac81969a979d2b2c53dddec08a4decbafa8eb7e134cb0190baaa9e8e65d155145c5d3d8a3bb39c58923d2ed2e23b995a2845491cc214b9cd14f7d42cd4841bb0af2d3454e5cb89a22e5b9d8bb86855a286946f60e61a0bfa573ad5ab2ac7b06e5da908433d919461a9a3887bd5733553aba24955322fa99737ad))
(br 92
(k 7 11 0x122869e0349f22fe01a7e2187e1a4a3d11a307b2b72d547e1a48874913f1fc02a68642569ecad0d1ec768e5fc547f0520afb5d41f21e8ad686df87696886440d22d3c07c854e5fc7f55a9807c855fc7a06c88720d3b41b23563dbb41a575a860a79)
(k 9 17 0x2a5e1084322ad51ac85d591aa395d091aab24300b211b1c8a7aa1322fe488f40b8bd022abfc884484730f5552f5a1a1455a533b0a61239cb908274ba892e426ad692e09533d99122a21116352721c8ed1b1c8a89a26b5644397f59bf00b5aa914472154e6a5641cb9ab42787a59ad39a99799154397f156b4394f5187248844844927d22ed55ad0468efc48908729e5f97fda4b9cd6a8cdf20e53c1ce59cc4e2082d682347022e8bb5aa328c9d2eee1a0e546014e6656499192025c9993908935cd3de491025c97307ac3739939a99724411210e45a08908aa9a974f00a23461a09abb2251889464884486fc128b4c94d4f0e42346014ab2211210d430b02d1508852d5912f05439518849ab25188836396ac8df87a1ab22aa420ad3491554bd6823461a1341e9ccbd684d3d05d393d97539912224d6cb855c31e925e4531c9b239591b35a9d2b58656ac8f4e65e66a4ddd4a31dc5226d18485229d182d4d7379077648029a5e7909a5e169e1089709c7e5af29ee61e4941639a31107eee3b8882217f884110504b96128848eda9a028da9a526189416888e5b5cd3c156ba21b272d34e6052bad072116d044dc4f09445741ca784a0590888283909445b40567d34dcfe8c342d058e602c687eba0a8a4392503fe1537cba30b4161cb7859cb0720d3f73a30913c1a1b81622532113d3a0886828128893c2c0d374d0dd3a4f972fa97b)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed10 : ClosedState 0 238 (0x10000040184000000000000400000000000000, 0x4b1018010010000000010000000000000) :=
(br 102
(br 96
(k 8 12 0xd0742f2215c2a9e8687eddc1b15f054c5704e761b4606c77220d80491294f06c7a15c6d7c12ab804ed4c5703f39089d86d1e792217a640fc691aba270d291461a3a07cfca602f20027e574f01a7a0fcaf6a9e2787f22ee0fc34ee4f5f1f0473f550882ce59f8687a1d0f46d5e8c4c8057d4d349913c7a1ebb8683603e4ee53224c8770d3d1cd4622148165a82cb2aa7773911d147b63b974591dd228ee606d1da83ea317d9f9323d5193c5a93c36e6222e85f730d03f5f735195bbab84cc48e84a678aabeae361246c4f5f015321)
(k 9 15 0x221b4b8114b51a68114b134221ba321568394f51ab4472b87e57432111c51944f4224f574d732647a91122adcf268e61b215d042e6a33f10d5c211492c469dc3f64d10d6cb82bb98e84b571b4b84d5f135cccf13d36b5c41fb1603436017308e06bcb9ab63451b980fdad09e96a30047aa629c88ae115f164472cc58020fdadcf245e5c49c7148922520e3b65f114b0752e03e440fec457c4704405cdc5e423c8838979283f9147148ae38a3b9a78ae2bb8a584f57a34d1223a258a65c0d88ab84b39aba1908587726a38bd2e0e84b2e220e85e2eac51ca40fd751d3c5d1765e26442e844747514bc88e4144cb868f8112b8ee2f82d3d34042c4e4f4ae09c7e9ead9113c55245dc9fb62baf9224897d3c2d351c1f264440eeae9aa2138a61f0fd934532b9088933da0268bb4911f95c841296644593f13d5d351c4713851ac9f8b2ae2213f686b9811078f8ba272915c721383fcf07a78ee0f1f914703e511fc881703c2d3c0d078f8889ea602f200b888a23f915d4f0452c11a300fd2753cf0fcae5321043220353d467e2a9dd46b10f61d5c57534d1b3b))
(br 107
(br 152
(k 7 12 0x3faf8289ea90dc58a2d5434224213c7f911fcfd0d346ca303755911cd48220253faebe8527f375591210452227922beaa1b93c215488ab8474f11e8c5911c1fb730dd49fa683948bf8549c8397f91553b050907f64710922521c83f4f2fc892242fe2f82f5d11642099538889b626af9c852953885295388fba209db2c4123f2687e39055f22c95092191a997)
(br 62
(k 9 14 0x470ee394704426a885c7d52a3572194601fb4d1f54d883ea30840b52221a32148229154978a3252b41fd1e78aa3f4d09f5aa3053b0ef3b0ce7934488e5544f0caf82d4868270e5467e9e56c8891551fd48762a4ecfd3413cecbe7e0a4c8723f9115a1f3b51869295aa3032722abbd4aca38a8ae2cd69aa00a347c1f475d1485907fc021510f780d0fd81fbc1134420deb4952cbbe0c68f82a00a0fd155f0448411057047708908f8cd4cb812a38a96a48a683f1dd5d229a2c90ae8f8c32e8ea989111435dca63b87e5723a797c3f4887ed34552d5dc85cc01502af9c859554d3f0d1643aaf460ff3c9a051340a8e17d3426af994510511155dccf2692a194be779eaa053959304ee0a8565507e721fb5fcf039555f0503fe1be1908c8471506e42468fca8226cbb8155f395997a909)
(k 9 14 0x152991542ea951ab8fe574309f1622e8d3454a8e2c843413d5e2c26da8190d8b211b0a30e6a5562c1f146a90d28c662d34540e5576ca30fa2d342ac59ae07beed8a60fe446efe08d1da90848ae11c7c1f6a917de42ba7f0841fc15a8450d77ad024090f06e3f82115dc7317532e1464a47066a4252385315a909db28c1a4307e8e0d153b09ca75a179468e068c859244fd1cad549795a17d4823461a2a298af46088563352120a5190c08d186952a32f8d812d1868a31947178a8cf4f14d46a90514d46a95f094d08cad4715b820487d481fc8a3946a9568115f3b0d4b8530893839a951c580d911c8457c644f1c822a6068468c8b2fd4848281f5511952a302c58361224f7f0519154a3549f94c55278284afa68bfc3fa032861528c3fa9090488fced1c54574302346a909f515c3b099503b150c83b3f2b84d481346ad0dcf004afc8bf819c31ba98292bf583f91471f0ae6e0d11e46b42b62fbc22e44a6be32090b31a0894c640ce18232a56a44dc5fe3f532e1f94c53ef0fca60d3b0343f0e94c1a2a361fa447546d4cb85f7f0ad223e08d18be0daba5ea4241b0befe53518c8fe08d1aa4245fe9a1fb)))
(br 97
(br 152
(k 6 8 0x2792c069b9e5941f82fcbf1a8ea4dd341b0040d1b094432e9e0d82e05c853e5d2c0bd2a9f2e109342f971ba911)
(k 9 15 0xadf52a49e224ba995a1129822a9776f0a6772a6b65d04c112e2c5c5909a9ea94b06827c5a68d9e412cf442a95307d52ee0cd6cb80a12cfaa606bb9083fb54d095501a7d0f25c1f1907bea7d0693424847a83486d412d3d3406bb85c862cac1907c97ad0b119ad51813aa436a6e044a64f3f9d84f258353453036b40d4db10969a0689e3d4d02d6c590e1f11190440d25a68d825a8cf5523605014be9a1207cec5343790f45653088561203eadb512d46ad8b0440abe320157c2534437903cee064f552a63b9d552096c4b1c1028cd6cb8bfc3fa1461a36299522228d68c80d0346cec24688d8ee28cec6c2534f21c7546a8fab4640da5aa4265c258960d11568c8960d1b0480f61cfe76362f80d3dad1904a680eddc7c35e51fa034bead19064361279022965308e3a954f7547c3a9e87a335a08ab4ef0f825dea65c5fe1fb0ad3b4710de405d6a4d045cc7c29c5ec44d4ea8d68eed5a901f4d51a3591464f4d2b4a62c8bd88a327a6a88452c60d6a8c0faa43d20d6bb821ad17b11dc3e221a323b877753d1d52c75a90b20dad036a40d08847170440ff23d3a7882ea96332e0dc8c13bbaa5461a28ddc771f1dc9d140b95754cb82238327aa911c11a95f1461a779e5485d5304447174b54af89e22ea8fcb806e7b6cbe560a0653c4f3b152ee4fb514d4615aa5dc011cd464b194f5f4d0be22530b93c3d0b84b190ea99aa27cf42cd19f86bbaa827ddc35aa2fa6ed89ed5cf0440d77b52b05cb5d5372109cb))
(k 9 13 0xbafe991e434f42fbf8f27a069325902dfc2486440d00b0991213cd48f24e54a64432652c1cd4872d591097f530a4994b0ad22fe1f568b20d025fc0fe081999b5ad3d0fe99b50f4b396304bf22164209109292f4c819e324452b11c84bfd4cb81ca38a9532e1cb543e0e5fd0de4054b87aaa3fa08e49703ef3965256a8c51fa9143fa0f87ec4887ca472a3cb470d1027f4f076769453bb60a7a052414fed054fe0d4b9ed6946220d9e438cf5fdc40dcb07f195f0e27a1ed4d6cb9ca58ad06e444b53210a76a2a8a94b535f4d11c71eabf84e8617cec3e1af20224d4b19354849115493523e0f52c479907bc64907cbc1999a9ad97370229a089352c109352c6c4b0142213e44221a760f5fc220de442286e2f25487d088223fa7aa534bc7f1c8452dc4291e5fc96a9d104522045227d39050527f5497a687f54a686ed57915272114b715f12c110525f22be0a2372f91a921970b75))))

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, true), (132, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, true), (132, false), (104, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, true), (132, false), (104, false), (139, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, true)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, true), (152, true), (129, true)]) closed4 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, true), (152, true), (129, false), (133, true)]) closed5 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, true)]) closed6 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, true)]) closed7 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, true), (102, false), (107, false), (147, true)]) closed8 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true), (88, true)]) closed9 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, true), (88, false), (52, false), (58, true)]) closed10 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := OMA.Board238.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d0cfcecccb8e847f7e7d7c7a787674706f6e5e2622201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100cd24c9c8c62321d1c5272f25282bcac42cc72936c331bdc1bf2dc22abbbec02eba32b4bc30b8353833b78279b0463937b973b63c7b413d3f77b3af34b57572ad648aa9a63b71428040a83a3eaa8654ae6a83a14d4443b14760b28188686b9b895667acaba56d4b6ca04863854aa2a48794969f8f918c5c50519c8b6649559369594c9a906545984f978d99955b619d92a34e5358a79e5f625a57525d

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
private theorem branch0 : ClosedState 0 238 (0x851804000000000000000000000000000, 0xa0018000000000000000000000000000) :=
(br 137
(br 108
(k 7 13 0x21b2302c826a2784e463e1053e27af8284e430b01fae80a188956490489f1a35218fa283f053b817a10b0420a39318360cd1cc79bd9c175df14301030272ef8d080343011106a43cd09ddc37806058b43011f19)
(br 113
(k 8 11 0x175943d0109c7a1e8380a3e5087a0e1f09c291b014d0f40205c147c65fc2280d3c9f229f9221aa2922ee011f6313c5c8b89246249d9681a83a28921b776305c92118d8083894c5cc41b2fc02388de68f46476228f44563114ed3c147425d59c44f0508c6c00476c405672789216804145cc43d0888e5f86c145c38d58fc1eb882948031b0119044920cc684e85075c6c4270153cf4630087e4f051b4509)
(k 9 16 0x24c2c051c4b9050dc48b3263a0fc7c0710c365792c1cb421470c41b1a87d143122dc82e431646d3454748c13d1c1459129ac172d0647a0c8b90c142c018544d0724ac81b072301b5308564fc23492d046928e268b29f13c37121a1748410e682dc4311084232a62e935645c14741d13e620b8ca48211d2181a9e0e8e39613c74845c14e4443f8b8f4891d0721c8e8b8721d234304d0691846ce11d88e8622304d591da308446038462a3b622e4588c9c175348c22c2a162e22a2c2a46e2867e138852e91a180e0067246860193e03038e8b9880e4768c388ea18b8ca48420063a620e474645c18914391917430510c063f10c1762925fca4a50b54ac6253d0349a1907f4a463a3602118523d4f0741d233f07e3ae20678b3f42a780af49082a114f1d05046020027eb24f0548c746c1d0f85d853d02121858f684b1218e8c60e91c287a43713f10a861190c3aba92108ce071251a3a398a4f53c860a08c0467219e89e2c918e8da287a1e91c745311801c119c0e1463008747a43713f01a7a1d00c046c1cc68460b83ec011cae8e85d017681a4814a3d9c430da2e080167030367e1f052215d4f0d2cc8e008593c008e9c8b828c86312914a621918a611a3896022e108742e00a1b89f84bb113e3a4f8976286460e474064b17490749e430e23a67278684f4b22d1c213894c74430e9c8861d0117053109)))
(br 97
(br 157
(k 8 13 0x2b412770775a0a09e1226866b41439a29d4ae0a8777305ad3b2cc680149803122a15a76598d770153b318071459934b0b24f0509e0a0f4a4ec025915090d09a0e1505422f69341d64571081565230137210a49d846cb108ae0690934fd64b4b10a9d4230649b175e022874c5700633da05caf42035d0fc069b9a284ccf417068ed3c570344257ed035749ab20a2209a65232d0d4172cc48289e2915c0c244d114ec22ea2b90c034d0141)
(br 149
(k 7 10 0x16c0188824146721867310913e9411208aa1c6fec4c48c67589c4aa93044148fec5c424362c090883919457a105111420305090b0ae06018080a2215c142504090d5d0b19316222924608c710db1093b)
(k 9 14 0x11cd4d15c090d03c115d171902e32574304539570ae00b89f82b8087a49881a75024ae11c7b56ea8a2283564ec750082e7500c042d00c043cc4753b5593082b2034620ba6a744ce41cc5564ab24a391223ba9c81120ac8ba737f9610f6c310d93aa29dd9a382aba989cdc8623b082ba0fcea9ae60c524eefc4101e92553117115621c872924faa989040e75d727e3a85555cd0cb43116472221d51c821c9f82eac8e44526140a868ea8e10c9aea82b62388b1312dd48672ab22104622e4303943415b044668e5c44b09312e81508c481504eb8e2726243733f15c229750c446bf680e09b113f9a4f9ca18723b75c5c3cc5240b806e61cc5d751c1901866b10f00dccc554048c11a96721512c24340d04a0822168092d7331988178b11946352bdca38b947114462bac8ca72225fae43614fc114ecba8e0795c66452e888330f314907744868a817cb06a438b06862af7226164342d1e8af728a0ba2fb2ce5832432c968b889162b90c73a3450fc2e52590905031069dee48c028b91eb29c8e622dc9d8681e21b9918a83911b98460e6e45cc43544877261a26aa9e0469a318aa8d054f16c7701ae49eaa1e829db98122988c969a2a98c16bb824153c27a29dcec3403a483b492d124041e85c64b91e9d93c144409e1e552d2309e924993ddd8c28c5c171987a48772492c5d54043cc650486c58b93c147707ae24f453b31ad)))
(k 9 16 0x241436049d896048094569410339496442ba149d8482fd1a81c19898061269993fa08284104ced5c590908a82d2c61fc229d848288ec67a9e09e22820b6261134a08f82c1112d95d42b88c57591f1a5d4673a9da3812751d9e92834c5a184e5722c2755432305c860f9282829134b655271750c03862661e2aaeba91a5857431d486528290fa1c5ad84ec5a1b4918620d32606ae198d2463e34ba92a085929334cd2248dbdd4091fd7c2194afebe7a0c99a86220a0467e4e114b019298b11862925550d7c8b03212464e110308c4d4310c44591346f438b2948ca411a680e4a08dbd0dd5046c0419449ab909f8587b89c1316a4886d232421215c9c7a1bd8aaa169f8236b09a484207b584da50c040621101254327817192cc06c68b90869192b8570b214300d2109084453d7414b915516de1e844ab1357466eaca2a90c843f1e811237500c121388411235d43014b0022209ba897560080209a5baad84681a266a2344c453c2293c422e0882e5d030842212ae860a82723181263134378b8aa4e3257010d6039480802c63606148c63912a780200928f9660c95c5c1e9ca7ae82507a223212630f5fc6c142ac2e72090d0a4398d55128751eb28a402175947f29a14d00a120280a521f3a8798a58fe630128e01b19383fc6828550322b1a78e601515fcf403b28220745753bad)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch7 : ClosedState 0 238 (0x4051804000000000000000000000000000, 0x8a0018000000000000000000000000000) :=
(br 113
(k 9 15 0x44e4290109d8c23848e4c60108d293931a7814849c98c1adb49438d798c9c046c0c070d8726306cd202171918d3c36859d41f01c1b036d01252b0641691ac62e9e368025600444da364a0a174144607db4de07db48ca42aa05bc0d8886ada0a63171d0c64e09c64167a6d0363fb1b4071be71d074c64703ba8273d154b6da5991a3d7309ae65b1b1d65014065be345b2a871355982b68580f038640d8c0b08ba80ce04b41b0511058c60ac68b41688c4b782a898a8495b2a9686a05b282a35e7056d1d1702c0b111e805176d0da1e368ca45d40b00a36811101c225886c55b47514ec00c12b68382e0a692b0e42b4f929384e3d08a170540b69d87a35b68a6253f0f4451c5ce2eda0a014f44e1769190b0ac6f8d01c0a36039382d054f0de1b19030de2e1a81d147d8c408b8172d53124364624a048a760185692c60b86d171905d36f2836a62e9e1b45cec1474238ecf40c8287c05017340c42a04b41b051d1709c56458e41b712adbc64512486c8ca4051386c3906c14448d08ec47c053d0543b051d45090440cb2881670301639272908c742b22b6d1836a491892052b00e924f6238805b319288064e7a0189205064e4a4713d0641523334d64ada0546415231d1b0179)
(br 108
(k 8 12 0xeafa0d8ea762d85a8a86821f4419951078647d20a192209dd5f40da881114c5a1a091808470a4f4140566a0a2e59630143e329642f998aca4dd053c1f008a182808d83d0b3a96465012b086099e859d4ec2b0161f351be22352f8986e010f9199a0928021288a322200416ca562789e2517c2236860a0f4139e84a1be9c82b13c1415a79bb180baf9588a272185c642c1397d14229b82c023908616015f5d086170b0ca860232221593c18efd154415859a8fa0111e128a861949ea65d06e149f22a88c9e8219382e43235d06aa22e89c8c015444612868a049581721a2804350575e21efcd90a2b157d191f79)
(br 143
(k 8 12 0x7d10c753b2946c9a820c836c61b817a51ba6a0a78ea3a89a6e824a066ea3a88a4d4323411d5f40c83d6f43b322cb27e20918450f445a181adb7c784a6f4c88c22a0838675c173e8b6a5072948c379056d0d346c041ea986c10d067c3d23c4e1b0dc8f0143410702e230fc6c7a02a1eb87a1b1040b828074d0e3c251415036060205c140245478483e279e8361703631979)
(br 103
(k 8 12 0xe3e85d19aaa59048c4125896467208c158c80be84682da04e1d3e855274b208d8087d4109c114b3e9168202208e918cb13888223a09c22ba962146c5b48804ba1175c9a36468272860887dab410f4b945154738117082b6461344d151101c2282363a089021b070b6268d83a0855558abeb69d8351b41c2282045ac114329d3656058661f8393a582203b597c232192c8f073f410125)
(br 153
(k 9 13 0x4b3f790529603370fc59250b27ef210c442c8a426acb3278d6361662c4a867e6e3c894593701c6e260b316793f0b4d63622da8210c2b528d9f82d0d636067e12067432c969f8f882086de791f151661b0b50d04fcdc0d964fc1c5e4547db5f40fde52c0d9381b21bc9f8be2e96c9cf292062a8f28606c9c432946de4fc218a8871e2acd8fbe82d929390c4310c442d291b05cfa430362f4a0d836e21f16d0c94fd041b0acaf358d8183f0d92a08ca2b208362c9f81be9dab128d627e58a481738d28491fb5928dbcb68080320b68473c9487b09b2b68a83f270fd0d2c47a083f0b5242da18d9487efa06120fc6c17436fa7e4e3e9d28223d75250c01938031b00d0de41f9387eaf434129013490304c7e358da0b6808924b0867e8209cda01a1a4bc8522bc04af269f8f252e23c9244d3f6b244966fae8ca9120a29350c6c44e41550c040b90c854d165f46c1b0cd6cec54378b8561fa6ac851a4848922a768e1149a865d13c452ea182e59229da4922af0caba9a3622218d412278938b1ca19f87604872ca86b60b8112d3b1125a39431b410442e83d544c132912415550d8b83e9f836229ab220924134b46c4424878c95906df64454edb40917eb2056c5f4769f4bbae2e6ba19f82a3b02201af170e4395d22a1a4801391beba0af68b845151ca18a6090090a19157d1b791d)
(k 9 15 0x8e411542cec2d9dac80a02b18b94709a0a823a9e074352082a780a2aac45b03d564c9e3a06a2aaa1676da0cc391b2500a4086ce4a4b29e0760a0b790ec3b1c40cb89dbc828593f0ec6c1a9d91e03a6a782a0b68653794de406c14650c0294d34028dae9dadf0ca0aba329e174f2134d5b414451777c5d4d1b1620e33813b1d171107a1c41ec403ac8dbc87a198f92840836aa251223f7d39036707ada369c899166d06c22319f9b43e3d7912839388b3c8949c1d554303a360740e36f20ccac3d0799c4110406dad6338ce6d07711b25a5104fa590de41044823a36864080ee20d9588a853881171430143eb78a8d8cbc8b8086f7d001a1ad8208180b38d9283d21bc9261b06d6c7d1bc36b2ba3a760b41d21828867b392911c1b029b9be3ab22185a458287920c79c94b3a7867793e80b051bc163a1cbe8527d79c113cf23b0360a394307236520d836f2021bc6cf2fa063206cec588f8f43af20f4941f23d2c8219e2c431e9282672064e020ac86060ad3c4f0da19f89e15bc8fac84e1d1c83e1d0724e438f797db901b0106d649422d1c0a338143601c09c9487e158283a631b594fa50b48d1f0b2732d0510c040646c14196318c630587d4cb25a0fa0b8b2c9f9246b82cb4144f1dc0a39022b00a430d818c80bc80283c16f2322091c0b1516c73810596892218286fb18179007df6f089046ceca30932d8540c69023b2c8ce0a8632cb4cb051b4f1d1709))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch13 : ClosedState 0 238 (0x51804000000000000000000000000000, 0x48a0018000000000000000000000000000) :=
(br 135
(br 109
(k 9 13 0xfa00a760cc14acd42c1d8ac15fc334b8448b8286c97814f314050d9b836fa760ccc997050d958e80e3e8f8b607c425b3315a4876036440d897d1b1d1e47d2bc8e5312838fa6e821ae8e9a1defc06bbf381a2115166b121477d1d3f2301447028b30f118abe83b150acfc0a8787e5a1d8acd4142c231a87d231a8f801c281a666a0a08cdc0d8acd414fd043b905c4068d8ac5c4690be87d1b10a46761d8fa361a029f484127061424e08b742662846e0a3e87da2932e16c0b42373e81879a60d84252dfad998372e562a3aae1e4fd021f88a1a86bc828f207f522119b8d86a175ecd64626839f889508ae0d33351341c15043b14265a482ab8762491bc82a050555c76421120b46224150240e4998caba1a0d8760bd0a2415029a3a2202afa365886d141fdc45c230383a2303ef83a1a7f1b2b0fa360d8448e9f4fc7d1ba5234d01b7906806050ed2b880aa50548dac230fc923afa420d80a032b0ac8c947d0141b7d2d06c0f0da08062481b0ff9f968362b157d230fa6603089dc3e87c3c7d21491d5701)
(br 97
(k 9 15 0x278f2209e53d140dc08712e86ccc3894226660a03e34470189c0909429a0361f026988e71099f604844f0d958481f46de4ac79098f2817d2101a5004d8c09d81256158229a36049340286c04ade493102e61b1bc36f28a0d95a78b86f00b881cd4a2fb157d1b12e01710fc171bcb8da680579134fa11054246cec1328c6a910dc08f68bee14fc0be5828122145422055bc2634ab35813b42352c540a1204974446d3c813888233409744c710da064c1304f0cb1710d9582a09d5a9c8d16c2671b11c46cfc134f04b478d0986e04243b92c1213ab0046c4712ccc150552ec4011b3f0041302fa421a05de40d4ed3c34154d0157d0b9cd340d20d88398aa6a1ad87315a6802f22089a2b3513134d7b10acf26a3e0851cb30d08f7e5f8044362f2fa1cd350cfc5d3c8055f4851c0990889982a086c51cb1792b491e45d4d044f29606811068aa69d8112ea6a18f20cdbce7448689a0d79151127915017d1b2312456044827e9a086762a3b80c2a494720ad88208a48820a2b02fb055be14353c058a82a09ab024712b0b68efa7e17426054cdf51d244f1f81fe07afc0f15e1898ba86059041ae20a420fa662a1dc120a76934fa2a1a108ba1a4d1107e068d0246a1105411b57)
(k 9 14 0xd1441a5609908480d351141c0d1461a2226820a84dfc090073f82a0a880d3fa8958f80d1586b2e260acb42437a08fe56a2c607e4357410566916c1e2b57411f0563e430b13c571f09757014b612511f2b47250444f0ac7da40f8483e921962e220a4ec172b278842414209da9eb31f0411f1705cc6208fa7a283e3f8b8fe9e56a28e07cc69e0c636a231a79a88c3e8d8091705a123e634f05c1f01d8d3c02415f4c636a20f91a280e235880bbf1700e351f01a5a91634f0240e08d2c23097d0d2099903b18d9581f05888fa469a7ef21f6cc4b1a504510b44c06f58b5a5f44b22d04488a81a57697db31f12c823f04d15293b3e8d8fa411055c414d4308d66228ac69231f1325606a888c6de4026661a43d5d045704c1269c32b1f01e119f848d22688a08d836006b682ae864a1442b2895c0c0b2e3c86a1a25d1c4c0ccacd42883ccc992343cac0da58c230144c069f88836a203d5c0781958462f898681f230999b4a08413ca28360f8824a1eae04da40fb487958258f9683e465c898684a79b8792d118461708c821181c9af2367e08d346f0942c0dd6c95055d0c2d1182888de45c23038d9f893015748445268da18888628974692b0785c86460820e7e3705c8c23431b034511fdc4ac7f228157f2b118b9121ff2dac3fe5a245c2683856fee236f2520ac0c820197c1466c34be5a10ca2e62b157d00f5719a088e2b9bb6282564a2288c1fd44345f17fc42a57860e20e5623b1791f01)))
(br 137
(br 113
(br 105
(k 7 12 0x1220ca2a7869270b20409c569f0d6527c86ad2c191086b0118e346c058b8120b8d31938c69e06188644200812d607866346c813482c818d2711a0a9e22102060d828483119c844f0216579ac4e408145c01b648c3224bf8d8094855b2a5862191cd1419210ce198d29090644235832e23627013d)
(br 104
(k 8 12 0x174ab4b13c4e0b9d84ee20f805a7ac77008015f733292d440f9a542515f0a20e8ab987a01714923acb0a0a46c47829954232a89e8381f5f24aea2802051941c1b037625d2103ae205f1eb17407318046c1b05c50a54b5d2641094d883d0a68350516217490107a054b3c41f69495d124a21b05ce20a58a38361c4a415b47a2c6ac923e0e560a88b0a82839943f13f943fcd07b460e8047a2bbe56329dc0d009dfcc8a2b5119)
(br 97
(k 8 14 0x4f01fee22320411205dc5d49e714c0bb896293ce0e42b9cb1491622e4581153b0922288563022e249186d44a145d4c450b82e92025140917813b2d0440673a942a3606c8c0df3958a3170546cc52424854c4031c424860404159a8448de562e4535070040c4f8b1170d83989460d808368a162e20e2e56924486c18c4c08a33149776301b4f0454f6d13c6c431a065e70fe8d88406a78ac62da28e24045f9405cac8a9227bbb184f1b13db4850d8b85a278db187d4c019633e0da29721b009b45cacc330c047a50a25861f85b68e7319fb0c7a36323687a365c86c0feb68670c91734045cc46182cdf617d99a0242e209e172db913cf44f0d4ca2b0b2491449776d05c1771213b05)
(k 9 14 0x27364360600c64f426c064619c3064f47c01918641f067c53e2b0700ee2a508c322a579ac946c231621b2307c1cac07314903ccf020443d9b19056d010d31a04b1b9a2359c1d85d9c6484141b010fd1a4485a108cc680c8db8821192841c5a2e7e0a2205d44678102e9233c0849075283207151b011ca36c511c020c97e5a018b17334c3210080c81fac02d636e20a5206414470640cd9c582c68e244a98a405016b11c4e0ca283242767a3782702d8a347a8a358068e0947a0e0b9a02b2c55a3b79482a490f40c0a023e12008a43e3d0d66a0a8c88a2b076d05c3e166426ae202a07271b5adc54c33b680395b893929f80acd4532d11ce2422e7e0d5c4767a0b8c403908c4353b8ccf807311469f1719a105c760a80ca3070f47e6ae256da0a04e1719a100b3e1385c64ac4513e2e27191109c32468ec241528cd4acf4251f6917c21228420742034ce338b9880b91abe221e6717cd48425279f0d603004a43e1e348531e1d8840d9c26042c91156196f02b4b2d3f170dfce0501c96053f1b0967e1b00ecf224e0c8531b378b45c698ac1d153c2b1bc363233865dc02060c80d22a8864566a66966176feb00f9a779104907b1011f63))))
(br 108
(br 91
(k 8 15 0x3527024010300612774f671f4673f8f40418ddcdc471e84a786a7f5104719cb5f45d0480e18090127230d1725a176cc9e9f0be68060480cf404011e8030f66d9cc323df11a559ecd82a124f9a86be95843410546a1188683570a1dcf46b3e2184443495d0549203c2a5b1a339e8058f248fa2a86128a0258d1a8516323c14f6cc53288a27a9e19c150c2997457673e17cd0b522159a8a27a434519c0fb01bb8230cf86de8e0b90cb453238a60a7afa23fc42d8b03f8b02896cc4e7a23c379763c0fc43e9f88a5d491e2ba1bfd6098f67038b430119)
(k 9 16 0x9e0d27cacfc4f114564f3f5f05114ca8d0561afa32a780f194337034a1015051406cf9583648958cb18422b284ca12958c802959f8b81c95af822a3d1cf8429119271141cb2a846e32861600a841b0eec69e5a3509ec61089c860203fc427fb843a71e12ce084d405a7236fa6e3e836721237df58c168dc6c04ac7d10c1b168e45c427d090b436279231a1b7708d2d17138ee36fac628c9c3bbe8d849af1bcbb1e598b4af6cb34fe2cf53b9ba1808c8184f21a28dc235153c07a2a19c817ce49c342721a280a250fc5c91244e49c24c5ce4653743190b048cf938781b45231464e1b8d8c85d029051445029be06328602220d836a231a782884be98efc408ac2c0d2289fa30195b19a85f17cd437770b00c03159a9dd8c13842560602058841a01a6fc4058876c9e560ec43a60d8f09670420200da71e120a2be5d0123c4234e3e1469c7a884a2a18c6650d4ac22958a22b2280af81390c057d75fc390598cfa049f4219c98fac0a94c4b66270e50f240200a8ec8c62103412fa6d808128f3fb3d3815114144a318547f1a82895c4051f58c4aa7661f4144a0a8020a2571298d8e2630a94c9c04828e2e516814050cfc10848a219c370afac610e3d16020611442121ca8b1a10a19c8ee45634f193d))
(br 143
(k 9 15 0x29932365a06ca69608f3d7d3b81b19a91e1386c013b9eb18383d09318d36323cee826a31836829f06ac72e06e3c266434d8c050fa09a83f050fd8c023631abcee13f4e3cf41c0f8049c010dc02fa36460e2d62d1f08cde04505dcdc170f5c4143789f5f049ebe88b8f05c7e22458fa080a184f3cc17473f050827e3e1941cf4430f41c070a9940fa1a0c280bfa28de2507cc67e1158c357d3d08cc30d8f41c04039f817279f82816c5a78f897453d30c7a06fdd7cc30d87c7a0e02fe56063bf2d039e88a53118f831dfa2c08992d07cc601071700131e98388c637b807e50512cc8d83d398280599010018b994f91838b58b47c6e0f5c414074f82405150cc40a67b5e771510c1526c2b151f09c36851581d790a450f80ddc0421a28362e018f8061f0106c051706c2e0642a2c78482b4f2340c3e83602067e169bc023e13d4c270297f42b13b89eb183d630567e3e0ca2a2e53865930d9f9e8863e02fe320f8143f1b8de3e82258248f049e87df43d631ea960fa098c1ec7a6c0511099911c3d050b4471517e7e1e9e2f3bf85ab4b4b82785c367e0a0291c5a3e821b89e4c8d9f8567ac66a0d809258dc6df4359f49c36020070c01271f2303e026300279914f70424640c69e0bdf86cfc140e20b7e7e3e1dd8cf4359c49c36378b87c2cdc5acc61f3d017f0d)
(br 98
(br 136
(k 8 13 0xa4293e805459487aface762fcf4479ea7802c7e99cd0d1410cf8433e8d83a436200a1d0198808843110beb381c8d82a5c3e3e81c8f673d0440765ba642923a8b72008e41d6f2986f1d3b0de9e211db383b09e0a3900a1e9a280085a018f03671cc97622983c1608a84039fa590cf988b80b0031e0b0709652030f2703e5247a28de1b174f0360d94878fa359f4f447e981b391e4b0700ba3c68882aa105cfa07d22367d2c74869407c043c3598ce27a02af871139ed389e529081fd3318f670148e748a844ab0a4552c1f06c5d3c1553844154b311d0d)
(k 9 16 0x3e85c741d19c7c8c170eca53c279e974828a01a8f3dc1190a4431f07c523a12992720c639bf0d0877243b23ed387cf5c40cd993c4f0947a3ea60388c190d2708c23470678b310c96246021681c32c62e0b47cfa0e85a3e8a863188c5331847a08b8228f43234503e9ea98944301c105ce90b05ccf1e06330a084640101656318c8181e8c1b87d36ce09c04fa1f2304e02630587c1c230540476c4034620693b18044ace0583464630f839e8d64782d664b0143713f01c7a111f446173102e72320084331a79e81c404fa7f32b169988033900c04663c4500c11293914c29391d07406021e0e8437d1c45c3fa50103a56b9074522e72420fa7ad63e9186b065f4f41f69c54740ef28321d71119f8082d3d6307a29710b852729ebe98c109f4f6ace4346c168e83a1f0100cba3e8360611b4ec4c45d0b41f0705d0f4d163c7d1181db105e7cc41d2357446320b81c4606df42d008e48e2e231d2b2149074b93d0747a862c4863a2e0d8767a4300ea13d21c7a787d3f2781b3f27d290817670f41c3b09fd22ea48b8e83381c5cfc9b3d1c476171d0b2b0fc3b008cefa7a4f004fa071f1c43e3b1d2184781b38ac211d8aec5320782c47219f173104f1f8d83643450fd361dc7b3e080f03fcc6c0b3a66c2900c7b381821c783c1d0bbf0e46ca30dacc0428444924681ae876ce422e3205c765222ca62e7e25d8c769e05cc4294f1f07c9e0f8f704ed3c5e6ed07cae8c839170ed3c3f07ccd3fb1d10167e3b0ac5c2b03f628a21d11507fea3111d0d05))
(br 93
(br 136
(k 7 11 0x49042270f0e90c44e903bd2650d08bb835b68799c3d08a1d188f32b3867310ba1af867210933eb3d2938431b3388645b3a645cc40c1d1b5c4271f13e4231431129f3980c964e4f90d285201b184d1b02a6221431d1707)
(br 157
(k 9 14 0x1962241cfc86032e2118645f2c312695e0517433929c71219f886136241c5c2d52849a32f828562afe3888c233f90e9c4315e4643113fb982baf1739290e21a3190c430cbed380e15bf90dcc7f2194a329f4547f0571129f9e8710d118039586454190398846044ef3e5d0d1fed38496308a310cbb855f48602a1aa5cd713f02a056941cac6252891110a9c91b9849311589b0a9f04492ba1dd129a0e2484457a49dfa41ca48441a6222b7d0a0d1519171d03a2aa514a3a67f7046a5e91bcc8461bd28a51d1195886235d4d08c6e320e664710790fdc434c9be9919170941cefa64648cc40c44f289423c5094074fe97347f3d3351272528940e86e6b0c0339e730c053d394e6735ee224c7e820504e2fb728ce193fb88683fa509d12e7390622be51f9291b581d3f865c4460ac935e89391714a7167062ee188185631151d01ae232398713fa5237d6d)
(k 9 16 0x522f8882b0c818a429018e966069388a19ed6da300c1911846190adff2ca411b9d04237d1f1fc03958645c7f0c868be9f055f49f3e988fa031901cac8db4890e594770c41056463f81c1a23270b9480e154d8f853838a9f40394a0b6876c46d338ce4e01cae94194f8ac1d0cbe869e821228061c8e8c8b91615074e48d0c1345c8d3e05c8c23275d1fd7c7100a86b891b68e366068fa4627e941a3e91b893846038fbae3ee682dc47fed17a300f3e1382e471211875f4238508c2b7f07da3151d104173126946268a9583b8d882b3ed9812b3b68322b3ed9b881f449f5c49cf4458c92622d722d5d4d2300b3100c3a322e22a2c2a46e2867e1388c429748d0c0e9fc6d0f83d883683b89180701ec6bc072c48c84fe2e561186d23070399f23430733e5f019861592ec4860e2e621c7b46d0fa1ddf454723a265c48b8503a30de3a85045c50c5c65240c8847a1d0ac1a3f86188644a3f99c85b43f08456da2f8f8563a0bae2da3e8f8cd9831158f814786be5256fe2e80c38959120d0833e0d7131a31d1fc3e6d074448adc416da739f4fe8c645c1c4c48a42966dd7119174305)))
(br 88
(k 9 13 0xa16d00ee20b87cb4d6253f07610928a82153128ecb40d6b04a4e210b45c1e041b5c4849f0d0645d4f90819a10667db45c142e88a0e7e04d43233f371ac3611894d67eda01c844f4508f4f071433e1b63c1cc40ec43620e9a2e518da6a1a0a8203245074901e041345cd48941007173521b286682db5c4108d45c2143233f00c210845c760f03920b842922180e2f020b889176502fce42a6189743203c09d8d71a8b90c1721a493e192e9348636465a0d45c190422e4692038ee051c451c48489194433e1a0c83227ae8d81a0d834c5b44f859248e42228644d1b0655e4201cc432dae21883e5a0c8329a361341a9e3102c65b442a62491249b9108a10b24b69d8b828e8230c832422e11a1852066842db47a0c832ca3a14ae4290a5c42694a1918522e05c64450ccfd78d81d5d0433e2640c439f23310ba2e32920d9149f0d1141b17485349f218ca031d311259a126bc6c7121368da16322e0a194520e8682e1a9390e8e7c0524f321da5038139)
(k 8 14 0x3ede391d9264b9b8781fd5a58ab4b3905746160fc170e256da0a172e6a028e4163225d2607e3682cbb89585bf87e22594279085cac144085c49bb87c6d175322a78891ba79b4ee14711f704960ec1dc9bb9f52e16ac373eb041fc2b28c8563f0d8a64705ce60432989721b13db6243b0d88ac326b8958766e0b2e3a0ac32521b24a5c019ca58866d052727d1b370a4921684938e18b5b5f47c3912d2f624312e14452c4aced11df465244d218063bb6be84d1721806fa72363a2bc2e6b0711c276b0b44e4300d38d294dac6d2df420b886c4d0b4d682866e07dd72d17094fa12b893839f5df4b4d6863e0b90c372c487721620e2e432101db5c406a2ff850d83e7dd717214e73e87f5d0cb42c46b7e2117471d3f23)))))))
(br 139
(br 105
(k 9 14 0x4474fa08a0a28de0b03cfa088d818c8aa378e9045f134328111208d80b088e80b554b0450615d431278824204c745518a5ba88a378031d084142c644083a93266f0143236621201462817b08f09414504f5d0503c4f37ae8e8c8055d211140301424c42bcea3bda0e81574645d0a40b8a9a362200c628185aa80611190a406248ba3a7d196f00f494098c9852af2bcfb9600632622688e6a4c6c11209bc84045c108dd5413848dc6437878840f108082e210de118b37044046574cb278844a2d802450445c64194f10ae8251bc68aabe111b0503632c0dbd541a9be0f036f1907310af89c0c041ea28273d09c296f0319097d690c42712c9255317d21556091b844023898935042696c0412268889f3f07e069a0040d552c2a87e9a06fa044151f4fc0d343f931d73012b67d0e8015f13aa82f808192c82114d5d10400dcd540137c4575346c8c4f10818818092893171bd3c110592662063a2285c9e210de920b93c4474249a4095b6f04413996376f0f49010658a0055469196f171c52638b78693a5240446f684939081ae8be043267e108dc140c253d88b26128521d39cfdc48424050061412d780766228a5d4243c5b0b9140523d34b693011c45b930e20a5b09215d410be2a0d5bda424cc90f6f690317c6f1741e4e31030100c749308cba4e310f40e80fcb2d4932da40dbc240311e2103009f86a2105417d57)
(br 93
(k 9 15 0x82ae03cee9222c5e04c40e89a26989541d05cd1712662a23a8dc311d012513f1bb582231046cc3a7bca0c8c482188e8320ea68a89a190507432175d43a9aaae224474ea0b944a424c5ca26226a086e23b21345c01c79dc9aa39a2887f26a8938a2625784efaee7b160195403c9b96489369cddd41f6fc693e818c89aab0a0e806454ab123a9a2e06454278b0415b4d37516f1b0120624caa0905aae5545b481822088fc09030b055d0067a28938cd05111b154931eb781508aa3167a4efa1a4a205b34984551291746f1a40abaae06144a4fa6b0242cfd04712aa042e8b95c44018255d0474842e8e9f451189341106eb63eb4a0ae86cb4289890a428e90afa9a006229a362a0e9f4094f8ea5a8238945865b10575344d187329f51318b00c273a80d2c9f0d806ba311d0c45f75174be3e2f8c45b27037d552306e161f088aa9612dd40369118d92649926370f574125)
(k 9 14 0x1055c062819f4b6575012fa3b024222b858280da89a45d2288424153c11349d405b4926ea49bb884ec94f44b1a44551410125277228d2098b0502422a0b49d8093a8d812753b00e09314b1a40185ad23e0a9a45d1f756f1a45a910faf81b750547cc5f46b1d4d3160f84411135d594329f9a4a7027ae4d3f7504c4d5392cfcd23efa3480622ee5a824602c147608882d20c522362a8672db7c09d83682eaca102d276089a505dc94dc268da0400c3e1e2aae05c6c4b40c99264212538894d172064dd410463729e2106d0216a4888031508a6f8520a7ab80d885279c294106c81211bc8121c915102191b11449173e82e4c17212d090547d2285eac653e8168a02cb45e047d135cd021489a5a2e36ea7635c64cd4d064241ddc86219268881d8b9882232121daba78093b05c820b80609570b71210509a2a07d3b1f5cd34aa2ae88ab78ae4285a365d4d11076ee3882aaa1b4d310eeb60f9c62c269f86c7701dd403095b2d41231d)))
(br 141
(br 102
(k 8 13 0xb0692b26a79b8d238919447cda0fc14270b088159a85866221583ba875070c445b4024a2692b1f36e6cf8221f9b813370cc45b43f5134807b38a33e620fcd216070dc0e1f9a42e7cac5b07e690b2b01c11910fc2db3b48d256173e66eaca0d9444c91945340da6944089b83b8f04426370f04e4db6155ddc2b8ace4690acfc3f39270d613230e21305576d21037268ad2606e21a4ac2b0da88461b34944449c28d79ac51159382b26b89d22893445ac6cfc1c958440e2f844739f83b881b231685657879263f1b076b7504c07898d63608cc40f5701cadc6bc1386dac750af6c35b38fe5636e27e158ccae0ada13811879449cce6234a3ca2662d83d5c38838fca20397dfc03692b1f01)
(k 9 18 0x133db1462110ff5a18808f8020e46e02ae3293e4219e35dcfe2a83ece035ada102275a0240c049e206b47c154626e13956b6048101754b0dc51051d4ad03d5f81090ad810911368292e7c02bf8226900c960c88d69c8f63701caa4d188cd2dd594ee368da32138c5446dc5044ad6d3f95e3d08c0eaf754b02718e59b43c234d0446257b68c81b88ea01938a22b81e12061260e96ea6211806320cd2dd4447f07f2618a481b6b5808d8a27f2b42c09e340c0b3d092b4120181782289eb48f83683815fc138f5a42c07ab464661fccd2c0565d6c4bb3aa83203edee66d21606db4139f84eb41dd594348587e0d5a4127a6d050d23e2b47c17346d28816510d816db5a04f5a6d0703f84e4f907cd5a581d2e33ef0236d0c4db5a0f46ea0f42c518cc2dd5a5967c0b02426259c82fcfeb5c491690b2701c3381c14243fb88d226167a568e203dc6b42db484264a2623632c4c34ec8781c9c69064149602c0b193fb884f6c47073d00b150f5fc0ee26b1bc726b910cc15074b7501c072301eb42a8d7863a5ac6cae1e30c7ae2358d8381809b8ab8075a0ada17dfcb1493487a368a8c40c7f051f012b001b6d68584f3706eb400e146426513d0900acccf42da4270ce16db5a0c8429bc0aa8ac2b1fc0b195b330f55a1b5542fa3b4858856f1560eda693767756505bad032d27a0280c812bd6b685bb9023f97e16d21fccd44204408145f31aceb10b6d213b))
(br 136
(br 147
(k 8 13 0xbbf025a40903a8803690146e3d094f0c5724f10849886c41c21331102382ec45c3d453ec988a1b0162a0aaad424b47b116c2d1a64b17fa39bec45c842403d94089622ae63111c0a8481cb42c5c0b8780e168a23bec9ba8e86e328880f39d6d9449b2a283b6813842936d0b318258b916e41722c9ba89816c9812421632cde16632727842776d044ca12c12932d1702515d43c16814d43d0312642bb81b19d401484f4168b81b3d210309671bcda24ad8069a1b4b7560881b29725b00d3465931702a6602c542514058cada36d5c280ddc1ce2a66921540e4c06cdfb1311509211dad)
(k 9 15 0x1226070782600ddc021f5a00eb411259c8127100d9c7111e974a0e023600d9c0ca26ee02da0992c4984c0c043d23c1ace1272fa0145c036322c1afa00cc422771f4366465070f65a12c0ac612c06c732375aa2018a40102d680467dc4035ada36819cc6b42414034feb422258499ce4170c45211368781204b5b381c046c04a381a01fe1a12ad8d012d747008f404869c81aa62618802da1c806942ac2a13621ae21275a172d00b15ad05c17cd0cd3e16221882c24140b989b4716f010f004721e81a368373449888c4f4046d009afb911069cb880a068c4040d189c8b8d8e88e2d03d0d391304c5081b86278f39414a6ce0c44e2604f567a1881b39c84817471881e672701a311389847c5a388e1213126be3123e180d8b27673d04c13776d010ab0d3900317312347a0b9ca384866188185885cc524240475f48456b195a122b5dc09819c81a1256846bbd6b187a5819f4c1a120a56821034b0210367093907703690f424155dc0eb58c6c855682a1201a962a12c2a1a035beb6ac0e034525a096521ade2943c84263402697561a0344c2218dbeb43cd40d024970486c59e82e0344212ad2b714ad088245c14108521a1272631b1d4f))
(br 149
(k 8 13 0xb61c875c504b32795c55175d15a0a075c42e0236569d8051db68e44f0d8e85d1d231040c9754c15711d5703b4a0ae0616115dad072238eae8070508e3abb4a2585d171d23104110a8eab8fe0b1c40a3b5a5ffa100ada029c8ba0acb8e8551d230d4390973539050b054d32e818eab87f038d95c46130f47e038e9861b2b81b88575d038b808fe1d0040ba944c2c1c4142c740c25d280b03575d00a295b46f4c058350b1d71b107ad2b15c01ab8284696238e447062e22a8fd1c5c8c47571d041776d11cda415d047151d368c84e36918626d0bec1e2ec78b9360988e3c1eae0602fa1f4fe7a0f41eb42b05c358d9fa0823037d0151)
(k 9 15 0x52a08ea0fdc4b607aa81be8551548dac0f11865c41901b1846018cbe8d8fa20802fae2078068208c0df56c00c0496faaa3143222065c444aa8fdac0c81be808d9c8017d0341e11bead80301550d67d231c83911b5803197d011b6d0155b1f8384b39318c6023600532060083807011b2bad02a367531402c59b85cbf3985df4773e85d5c770b888157d7508e2a05cae2ae21cc2e2a0aab9d56c750de1185151b231d014161b95c5777074328e858b8575b231301a9942c5c7423014746c441b2a9f5d5b43d3682bb15998a363a04e327f3d09cfeda1b6347ab30dc6c7594016342cc6154191a8285b683626c2c96aaea00c0f5655017726d050070896dc86c076f8900c0e563a2f5a760b882fa007a68201b1838defe30d04ea1d8d82d1cdbc7c97750dbe8077500eea5603f178652baa08e675013c31f294b64e06fa1b012301c039d84632846520e96ea038ec328d82829008a9955601f24729074b7fad5108c0b83c8c748b0bae83285474961a7615c741d53039968b8e9182ec61ec460baea587614fc044745c17530742e864745c8c3fb68118b370e6970d1dc2e22ad1d3b08c37ad06e22520892c5ce4ad631b0a4353f9165325cec744122474449706da31d651b4a31d77130d0740f3b1c8531d0a62682eeae17472535a3190419390ec563a319328222444740ff8311d89ad2d0c43139458eee444888e41d0cd68d801832034b9a8e856822606b42891d00c0e82221d80e357fad6d170508e6e0512c29b983415fc1580a03ad173bb18b9378b62cc60181c17a505026118b3741514f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch39 : ClosedState 0 238 (0x53024000000000000000000000000000, 0xa0818000000000000000000000000000) :=
(br 103
(k 9 15 0x2b1c46c141c4ad221b04c0c81d9c2716716d059d012560496c6b1b4b022316b1d03c4e1d9d07497024601c56530b42b0db591a58a62f844565e01f4cca08a98d82a886f29958a21b61b53516b4b035a58440e62a63ac21ee0455154440544c65b46d270515e0a2d4e811058c878e827469acf6221ac324d111d14481065b41fe09cdb3ae20d73ada2e0a1f8dc1911138a26296363287c3a0282c671904e0a662a4886619059b027ab9f0c805a50a27b310fca2162715334b11c470587c54713d8e2518d9b092b2506d2d071ac8e3f8d63a314da37e707f71fc46598c8a8d8911f064441524c6e223aaa1182a0e0252c73072d02af7071b5105c730bd984eb39102e0eda2397c6e1bb680e091b8e8da65191b051541f1b81202968dd1c220cf4237056d1901c120ff42e37368d819111baa8b6065b45c15345b2a84e0cb682958661345d1c5711512507cde331fd540e8d86e054d6e6963f8fd583e112acdd5434552b1361e7f1566e1ad4c1d9431068cd2d458426945223e050664a268e9b87332c2873854d2f888158d2c45b85ab19a58ce0ea597c0a4709813b)
(br 95
(k 9 13 0xc2f1d1c4ce158b8283a2a862962a8bcac08aa8bc75ad842b9c4141d00d6c15359f83a6b0d43ae20a564a1e884670e928217107c2e4a06456da07d9c2e4ad67e0387c9b0fc3e0ed65e128bcb306b68e62283a560613f4fc3115b6b88190e83ae2420e97862428c928326b1fb68b82bc81b666064a560665b0ccfcac952c3f1785e4f909422b6d184da0397a9b580710b7a051c0da0f6215b39f9429f11c260495e5ec238aa033a274266bc0c95c4b6560b6029a15e060a8268e7e564a960951c1a9e9b4159a99c15039f92805c5e409806e25626cac11010af1709c5b68e53cce22eba2b219d0d753108041febb68b83f530d4f402210ac0acf6bcd40edae2f21093ada1a94a061a9c426da5605606299f9b5c5e494149c2cd42426290257211b92c68e217204331a22350014d070943d2c4b0488e0512c940c12818780629b58068e05037a5078183882cc99929a85333192b0441212cac0c00a287847029e86527c2e56a6c225350222f73073532f12bd8028a0e0685ea627006022517197951)
(k 9 16 0x3202b25dd6d130100ee23382e323983ce9b2110cfb27a22cf4031a170847a077179057326703928484a3491c0c2523825477f4b0bc14b7a385e0acbdad4c03849fc95e47c3281c039ea58da4a01cf585fc35854f442089267a0790c081ec9738c90d550ac30f6f047ac90d1500dd1045570dad840b88928e822bc89479190945a2c5341c0b928c8883233865e469813d0900c891104594113d28512090120773019b8d8843d0d822a4848c4091121813640704b980d022480c5a7a248240dd90181267810b8f4a12d21790129a05d344402606c456038242e816779251d05005791a58469028918123c0a1e985a5e4559c388a84d15812301403ecc1567697916c348ab3928c8497907af22f9282838487a6d1a3565547038964a038662b696108e29f59c6ac0d15a4845852e85632d2f2fe0f312d6055340ae4bcb780f6f0889a190259c56f24a0921e89c1649ac733154c379cda43cac3794f24d6f2c23a3e760640e23470085e0900c04ac468087b8b0ac8d1c19a380e9afe960f68e12169acbc02afe36d60fe36d7ca8b08a0d7f71017906423b0bf8732383276120622c4a320081c01128c84803b5a988b19012f056c21791c76018d7f792341947032f247aad1dfd2c7c0303cf25a328c81700cae4d12c0657433223d1a020ec0c842112d08223b02f163b1293c431a5a1e0760b8d8f5e5146988ab8761b4d07094008945c765fd190903207111582351684445f1f0f0a6d6711c44f8d0b45c444513d4cf44514c6445071f792f0551)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch42 : ClosedState 0 238 (0x53006000000000000000000000000000, 0xa0838000000000000000000000000000) :=
(br 103
(k 8 14 0x118f6139ee75027232ac8893a4dac82305e0d344a0d41719bf85acb2958262ca06440be9b0283130934d81911104a833289838f6329ec9aaa1fdec4b5632c09b9d84d3b2c93a05d42322ace82a560ac54e4944d17e9a0c8ac943cec4c8d0adc455158982bb0c943cec158ecd40eb26e1342207592f05064160641415aa91ce8231d87b2f418aa83029dae81de0c295c65366df40d4be110387e47377b2507c6e2447c0e039bbdac8199a8dc221283bdc080881dec7b37259d41)
(k 9 14 0x2742e9a81de44504af2bcce0b8cbc832d184bbab92b0344a01a5d34278e6e6743c4c040840d79114115c478af82b6054d1948d065732156d348c1dfc4cec2ad3a251303045e41e4bd0222820817911413b1f02e154049e742515c008b8722ac58944d345784e2c55259d02119115d27050264e014022f3a8307e598fc149702732064eae4a5606502a60ac2b97350c8280e358325e03c0a9902064fc5c94035c49c310c85d352741c324e2e0a220b9ac7f0fe569d3f711942a0b8c8280bc8580149c665616328f216fe0387c072f231ec0a9586a0b80e9a1e03419b88a9a958285856052f06e5603bd8050f08c6a1a8f83e0ef71e82ae04f3a4d051342e9a81c9de465034ae4d051940e228353de4bc8101d5cf21388c23459d044f38168cd4350444250aa342d0a8b811170f8284a054111a0a073f9b8418a95858711b08a2e0689456362349d171b0f2d0369a45070521a0aa292e5649294d636fef202b24b8641570ace761901c4ae5c326a0a16f206a040502ef7065e26013328653429298ca2702ee5e0bcb48e186560f55151f2300676084142c056f60f239b2f577d))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch44 : ClosedState 0 238 (0x53005000000000000000000000000000, 0xa083a000000000000000000000000000) :=
(br 135
(k 9 13 0xfe1f0447f37753b0bc58c08cc8904ab8f85712879fc30aba19ba0816b58080184ab8be114517c5e66198eae6111b0515c0f8a8151402ba8fe3e667614c1b8782a280480f4c3d32ae1a80605011fcdc1a86afee23e6682a203cfe6e010e617151d01e022f0e82800cb43f6019fdcd44993fa78fbc8ea3f9b8042f857330457cbc4f1445a3e121e0a0cdfc911f07c7f3702ba9d84f2f0b40404cc8a22893c243c7c398fbfbc85f37008021497973223e2ac7cd40114c7c8c011b853ab198fbfa080f906ac13026492f0bc3c7c24078a904cd5c350dc5413304e62b5609873650a9b99813172447c24ec74340686a6eea3b8520a5e278fc043a8f23a0a1fd941d493b80809ba828dc7f015ff70d46e1446e792d2648c8d13011bc374105de4740c034a4bc3c88cfc04029a8055f9b7507fd1771e483563e0b87ca3491d9f026a2288b4ea5e17d32ea41370d45e1840c6a823e209320f879688d03130101a736500f96575194d439b282565750102894e48d5047dfc0d0941a01a0f380a9bb0b9a4c74cc0509826370be0a412f290f3423dd329e1e130535e8d09808182d91098f21184f4454061184d247c3b2b85c031487dbc820f8680d17791d092b)
(br 139
(k 9 15 0x1272024b44a16896240f14a0c4a6e821b8168e40dcc2d11a081cc5515570a154ae5a390301e5a395d6f1f0826f2d0de067212fa0f626723b0063b01f21b81ae89c24143b0eca4290182a08068108a22aa81826055d11006521b82a08e8168e40c74452e992296f0e49c242d3b8767a37174371e9d82a0be908ae01a28be3989c2206aa09d5c2fc0a28481f01f8b030111e060a0b47c0a1497c0602128a014020600c140212ae821a2aa0609d142405a7aa6ae0f48f030500c7a128a82faa200843ee02a3a770a0547c3b10828482a4114c742d010b46e298ebe86f9ee154c0300425447c0dd1e0601c281e215d41084742eaf91e22ebd246e06020043c3b8f006ba42120a8af20f826093909c6e020e49e020093802220089c22ba0a3f84a131b8f9d84a5384206324dc7dbc17485121317014d15389818031b84c3c7c44740b4578eca40c7a123269c7a30cb472830e4649bad872afa2063a02bd60a8dc1f92760a4f6ba0f2d01e2a03249c8fb78724efa3f9f41ea9803c93b14dac4914c762e22842765303051d0f4676f192de3d3b0cede288127d6f2d2e4a2673d531f0de28c58f81b81a2812035d05017919)
(br 143
(k 9 16 0x19fca13fa08fe0d81847d2918b4a32f8e771337f410101e7f158017f3303c023591c081a0099c1a0978d1833f8bc290521e274681808067f3b130a12b04a57a20601a083cd78dc0c1a6821e8a0ba2c341779129684f0888a06f2321380f5fc11301007a2af8489f11a9f455f0f110221e821141a2219792f051fc8d02325af4711cec0c2f168d4320a0e2fe13ece73e14cb42434054b4243d4b6641e068a4c8d4fe56069325606914a69e1d8945c65e430949dc611295e02060f40c228a61e1145602539903f52d0e28fab08a2bd302b1992d7b8819a845068ce048c0d0ad573e448d43d1ab899bfa08f80699c18557f01047354d8733307834191cccdfd94dc452a8348319113b0233e5f83c534586c357c3533055198ad7cd433130c8aa111387928288e11f566a3e1a81a1a9021e4abe0a1107146a9c3d7cdd05d45f034dc5e3047a1a06bb83511a3818f8be0988d1c0f0983e17e2cf48c3424118d5ddee03048be0300c2514770d477235f07abe121a1183c1a668202402434f7ea3e228288a2f532d05f3d050410d15d585645031f3507a051d94c7c65e40be560d750180695856739b0aba82d034133371cc194705a560d2909837d)
(k 9 16 0x784c423387e0300d7465e403095fc3c81904141103c11212502419078224121250341e22837947a0b8ac1904b3928b3452e8340f172179051d3b0946112819a62995847024f90ab133c0856664a820ba5ea638992de1785a3f97b0a995804b3c092bc80f314170f19064fe1b91d05ec9414e28e60ccbb8a738d00d22821e4891c1ba44cdfc2ec88fe6e82f6c207ad6a6094d6a689028be40a8ce19006330a0d536f012ce1914dfcf42b0650ace4b922386719251702a120e824ba56c2f2763e20819c88f8aa4899c337f47373b04e1ba6c3e1eba0d504cc488f8651aa6caaba2f9941e2f8d7440f1533373b2b0ec372246e221e098dc91098de41370f87958de0ad94dc19110663e19cccdd05ec9408a7c744882a5f3717c44ec214664a6e82f702ea0f8ee5f0d0240a4eb165391413b0bc131b91c063a0299c051480d1c290e86c5fd30d090f4ee079b80d2d3a4d4150484050122f53671cae21ea98e83533828ce124e2280a1f0d0f42106848de3d1f670211529a281bc28e6122a1a3a763780a2e00c243e0f97a985e4d848db09179e9ba770a85dab9b1f6702ea30fd7c060a0ef2416e4a98142d1702df55d27c1b56ce3e6a389a2048a9d812248547c2d03531d2b03e1087c451d476f0bc144e1dc7a5e37c42063a19dbc5e051365e5a3ea6084f46f14c0a673d1f1be1b86884543d531d3b19797d))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch48 : ClosedState 0 238 (0x253004000000000000000000000000000, 0xa083b000000000000000000000000000) :=
(br 107
(k 9 14 0x7e164b12c64187ee6636538ccec67171d02c0f0ca582e2152ee642a5c5cec7534471889a211d178171884302964085ccb488c4ec74344c21a086201a380606999482d29130271213502f6531350ca4fd2c0d043b2624735814b78261cca40f4410e1a3a6842109489a2c4ec870cc454748c0b08539036f045028e40c039b0b190ec530988c0d291048a3dad818748604489d814119fcd90a0ec465a5288e443c0c1483f2d149c8185336de0a81d148aa58324b9d828681d0b42a06462105a520548c0c4b1d3b013e53f0645a060a9365a52f68e2187e0aa6c7322f6210b4d0903a2e208160de5c663a2a0745c1d1199a586825868d8c84b31810dc194b0b45f3611c2496460a8668687828970f37014719b09024329636068128e074541502e1e0a1a310751f2c810961a66a3df968370d2388c25868c8960a8251c746ced35d4209b82a4106b3f1322c2a6a1a9619852854acccd43f158c801aa8654d0c2c03c54141506434193581a0a0c8a98826050aa3a58260682826194709cb04c153302832159987e23c540cc52c5f0ac328e120d4ac079b814cd041d43c030a8c9983103154a67e860992b33350cc647b29a1f585dc81982a089309ae6f67e1881862209a966c347334b0468e192287514b9868483305cfc291f80d1d2c5f014261a1f9ea068e121b9dc12330a4ee051b86a0df9683f0507f3e034b0133f2b068481ad28ec461a1d37e0a3741294370f0b332104d364d84805414d9986e01bb21e068482cb80a0261abe122697c8f319b752f51)
(br 103
(k 9 15 0x3f82c2696410e8171d8118844a5c986b23804b98e8a82a1ec22633a4c17d86d6465208e6f71b23a2b8a1cc543d84dcec4b0240a8e8243c4c0d3f81a5dd706619825cc5fe1cc3483ae1e6e12c4c5e02d849c933b3101e260095f410f3702a669b0cc9c710987859280cd2d844c01026e633610b00961498986661373b592b00d933b0220985878ec94644b0263a2b2502296098e9181d14b26024081d1523c5893141d711955e058d371b00e111d23422961ad129726118944c088e814bc5c130e80b152f82eba0bc5c24ad64150466c0e2d04494070b52c06c5aca220706d2e264c25c980284b980a2e93cb103265a251324c050f1681a93034b6fc4a4280a1a931b373b4d016e67f0c801058a9984e578cd2f8d0bc4dcc011784ccc2344c11b912e58b4026ca348d132f17026be192bc1a0087998be1919cd80f16b989c12938982f4d8982a5f0f17092b0504e320b8694a52984024e00859989f1fc2756090d02b42234162a0e0a8999b980b11a1e0d3fd5cf80f271904a612709032d7af2343c170fcd439fa8986936359a86a13150b332b4b0640e069b82629374a6d6960624d17198380eca01dcc07098b8620d334b1cd661b22ff131701a2e3304dcc3c172c2b5380a06a599833188452c3107f2e6258dc3596fcb4551584708aa8b88e664a0881c0681e666e07650340d334b613b08c05b09a817399d968be3500b4655a58166b3e05bd20a03dccdc9612561192617073114d260dd8465010f01e0a07838b8960104b1a0e039bb880a0796c1c0f373b334151)
(br 95
(k 9 14 0x12a040e42606f69a3f856b212e030f050ba06328602086040990ded340300d7401a18e8c8b2030e83a09c94b2074a56121380f810cc6482f6268260127590d0fe41270af468e879744e4210d540799a052c10894cd0282f607714ce629283d01e2893133122c1e00fd0f03c5252719c1ef6264d4291f85206267f592b6108d150bc02ca35972fc06a34bdcc443312832ecd78ca198d1150caf4789808180e7b26834008fc8d15070f48e26660a826198a818251911064388a84ccf34290ce34043d2c290c80a44dcc54cc13064f427199a828271902a321e91c4c4691c0b4a1f9ea261a1483c54d4cd2c610951c0a3292c2112986bc250dd86348d010f2cc30cc9393238d2999a9322d9387b99b31914a2a65778ca1298499651a939728b388c2010f33af11a021a8aa589819582f9ebf81e6a2185e257b06988fe1397cd45f3f8b313d19acf86a0601849588b070bc021e1a9160e018a43dc4077b334151)
(k 9 15 0x204c0401250f03222090562e09132113c8d610a406120f4c2520947306b0c4e281a170f724b13082a1a52421089406e889584d918634543c741304c840e7a26e110844c743403c5c2642007a29a0e869b84829d84b09067421983a081b88c0ee28d410103400998f61a825e076ca3981a9e96fe0544d07af818733d01a5808665e260fd0413168260f2b06803134f0909cdd410de340d02b1987c69aed317412d0c84c04068d95f1746cb8452a8345c0986a78887a5613c671a17412f0551082a2104a4450509013e193d4414194b20808260c828051317309c8121d9541d898b88d34750c30bf806a890d85040781882b10dbd861033b2181411018983608c881a2b61290902e134f12d342d119fc26560692c033f958662b02a0a8808c29102e1e398ce447307b0898e6330d986055cf140ab987b09b80799868241cc661b2226399626e054dc398ac4819b98a8987b0958171d8170a8891c481a17073910d3b244020f23130363b0d374d1d035220249a228cc1aa32e09934a2220a00f3306a888ca5040481311234d1d2f59))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch52 : ClosedState 0 238 (0x53004000000000000000000000000000, 0x2a083b000000000000000000000000000) :=
(br 133
(br 103
(k 9 15 0x3f88d641b198c52c0e41788a9df8cd5c1125988e81a8f9c436ae3140a0823c58962b5602496488fd5878152ad59b9d84a204952c2506ee2038cc6d5c670246f6233814100e0d01ccc6c9137904055cd2c1516922a63e370dab0ff220e6bbe222196146f398341532bfd59baa822129941c114b3144b03825cc4c4b088be13220a8de2f8250a07732d066de4a5537813b7b0f61d5504e1e7b09c3696078e8f61b82c0481e05ed9c66824b3a0b71e0e16d5c1a1b81ccc3c077f01abe07834fe6e188625f3307651ac0b00e16b7020398826359a8b46b9f1ceac121a1882d721fc044a4e6696088a68b0e61a763293e0911992d17c521e15c16af868be663e23859a83629988360f03f0b1e2163c2d5c29358d41e0ef363c0f0b3307415100212b2bf8594709016d619ee9948d13d5a59261289ca65991164dc590de6e4af6360583e1285bd92eab3d9daa9360126d4cb25e07c04b9cd878665f1289933590b42cc6bf808017f08e017f5f01afe153304a272e16ca1b86e5a148785f1f354107fab9f0761e13092e42527334b512b)
(br 95
(k 9 16 0x84ae2ba187b432b84339213f1ec3d9c8986b1ace5ec4286aa04ca40112817b994acbf87abe5d051a30b2a21afe288a9986a1fbf8f45503c9472260043c565c12964027e29aa8a6592f9109d257b04d64238e6641e0944d956c04e75ed5468a3a6c0548f4ab22502b2e8d533522c4a011302ab2195379a372509426021ea206563f884019592872128e49d0c43188421ca1ae84a590983d8a99bf959f81f022341c3306a3866310101c1a0a91a0e7f335904ad60ccb34a25470cc540105564332513050c58951c02148a99bf9584e2b26c0e0a81f356409866b25203010f514b05621af0573a07c08a81c4a178561587f64c55178aa2f2b216b0ae060f83f720ac5c8555027204a6b00ce675550c1795ac8e8d6084e429674ac95ec3d9293a72862b834129a95ac84a24d4c04a9bdabc28310f4841d6b0ca8f2939532c9780f7b188a643021febc579f8560d35170f87e3d0fc072f8d07843039f80e0387f27e2f8d6b530fe07a50f4432910cfc1983852fe438d8b0117c2f8fbf8297f11e2c06806043ccc45a986a1eae27c9933350ca5f291abf95ac8ae27cce2c08f32666a1fbf958ae0f958792a8a080bce8ca9b2b0741f0b83989781f410d4fe563985c9f4331510cf3a9f0d40ea201fe4f8b87c1cc6041a9660e4fa18860d10c5f67ea20e8620e5e4e8a125838767c0467c1cc4069a84f8becfc5e0ea302d603e173f86a8a386b270fe1a2b510179)
(br 91
(k 9 16 0x37949b8910919312091b9c4b673a48e9043c629b8129b2d87958e74112ceb1ba09fc8f25848048a86b8d58090d15a480f082090f53b106e8207847d38f096781791541c59ca662f2860543c370121e5e82388920920879d88237835241ce443c6e135b01e53412f2b5911c0e6481dfc091cc5f0d238b60e03bf9dc888e0ac4ce40c46c091a560d0951cfe03d0ce52c530b4564911ecf0215bf9dbc8533b0ba86259d0dc911b9dab8f2390ec4a6ee203824562514c5d9d433c9f80394e1362333b14cb20f25810531cb38564607572f417b01a2b038788f077f01e5606038e6620045a127f0d024fe56f21645a1a472adfd2c0f01dec0888f439f533108610e163c990bc7e43857707a9ab8ee3bcc8069f351cd3e2f84878a59f7f2b0025929166b2be17fd4b4710ec3f530a7cee2be6a053c971ab1643b2c805c57dfc34531d83c8f070f4b2c947bf81dc783992010f06a3da57f71334151)
(k 9 14 0x2ac7b810900e2a99b292dfc3442b120a94e2849150f0475bc50543cac6b238e25b0ce07444903e0454290441b86aa423a3c807411921a0a99bf9d8827935978714116836468783896413288b41e70f634331cc732bc5f1653d299a09e5c5fc0402eaa25971dc139287818080f4cdfc052c2d8ac1a1208e2d8d3312c35fcec4d4410a09bc41251d84e55105446b288c5e4044b0232e89a5bd85d4b0a50484e4231741e72550a65229a4bc9262104222ab3a3a8606c7600d455c1a078a44b018995848490a9d88d23854ed44054cd2e761a02a5266972b7f0f60e1106603c090cd1577b1581e070cc1afea2528201e7f371244cac4b817c3e5c4c0cac2b1fc352c2b12a0a880804c3594ac0701ef62b03c3b80435fd44a504bc03d24cc2dc482b92cc57315ab055244c49373b00c473284eac3623625263711c1a26922f2b1d59))))
(br 134
(br 143
(br 107
(k 8 13 0x66960dc842cd42623c9a9604d03997b2284c32121a8651fdf8667a32168e08a121a85e59323602c3c86422f1342f05aa8cc20c78540f50d7c1ea1c791e06128a3a82432371604f721989c843c0b1e884d42f1089b88281203e5a1ee6086128a19790b41ab5a588d3d968f8212d08424f407884b46b1e9a90c15046b1086a433d0b530f412268543d09270b48e114b621093d012b65299a585a0f1f4123)
(k 9 14 0x4e021cc0c8d228f8a6451100c9c09938e629889684529888e24f724d84404551392ba84a37064017309455b31708a43022226c9c86132948145210441328ebd94278f010aa2e2725030b2bc03168781c322f0d603dcc5f2c398791e0fa6ea360a0883647064b64e02398f88e09c640ab9998087dfc298d8530f3f935cc191108c45e586c14055fccc0e19011293ba8150082a26a10332c020e3fa9401153316440a989c941293808785a580e0f878bc7b0b0141702e4c36022502f1ed985c2c0a8247c87e6a6322c80c90c0ca404408790c142d02f1e023e2c8043efe01dfcbc0501634d602a187105299e81911102220e5e1cc440b8c81d941147818085a2bc80943e154c03c246cf7a60d51a85533d81e46e203c2c84250d90c46118022301fa0eea095ec7e3c009487c0094802255f750f22c7a2f1285e257b0949c2d6c1fdc4048f0514a0e7f0b08c0b2963c1dd4058380e51b2bfb980165108d8161f0145aea00ca72363ca5c4ca021e6606a270050e3c0c3a82cd407cc889fc0b9cd1c8f75046043f60e0f84407c02871e1107e80200a186c1173a39f3cc079f3980f0dcfc7823c040b160087b888694cc0101e0a0103d32a65a0f9181c3d1687a210508baf8f0143094541))
(br 103
(k 8 11 0x1f42a958741d20425f51c0f05c810f1d25889040500a394b5b0fa7e3602414090280afae2234d1cc5d39808b91305122199cc5415f5549c03972e25b4b01ce203ada08b913051ec6c178389c235d1ec6c5f18a2eba4d8260a12569ab20731a270f3d88e27059583e13898dc2b0889c3c140d8c82e332709c5616960aa1e221022a1e163a204d41f0731a1f0f910561e6e0d4ac2c0481d6c6617cdc0b076714c1633a06445f2277b4125)
(br 153
(k 8 10 0x72060e4568e2e88a5840c88bd3c4a82088043a130447f48a083a4b0e4240fc8a0ad8111d555d4312c48a981e4a822e8b6561ae446c91410103c43089064c742b0e904bd6404e6c033881e2b551510d047c1551c547415224528e1346c1f9cad9388621414b07a03390525a3886c541f819cb787e810fc1b40818ba388e00d6c031b3927081031e8a4844096cb42d8185bab3d394341097d)
(k 9 17 0x8e59084b2250311cb2254b0bc4a1a80c84142c23a5be80b43003550b250bc4ab23a204840303801e0495e42dec1d1293d644f3d8218104d54192a8945d1290829647426ac9782941c65192f79042961d043714090bcb58793f17ac8551d205e4942717813aa879e494409549403d2bc83f3b46684be035d21050b17112bc078ace47a2615409c78285505111fc0e7e162e064aa3e1382826790648b1280d542c5d0c130fe563e2182836015043c26138ade4031e4867e050b1e482052f1700f334f1fc6619a581606574ab2020967d2d09879098f928fa244f25a0b03e5afaa620ac80b19c7d049408a5904290fd0206fa7286f60b54c4a07cb426b203e0102bc9059c1f008e412c3de415750d3c793d9f40e80c961e00d4c2d1cb7be8016712ccea6f286320fc1c8600806b2260640f8a71010804e43c0c4c1389ac8321e938674f1080cdc211d43050132b209285d14de464257b43114132b591f07c018fc9d1c018f49c1f8c84c841e93a1828190564e26098640c273d0e909cbedc881210a69e0784c0e4a08302421fa04942dec1d05826016043c1fc7a9d9c3a42fa0d894130e83a36560981f2d0995a7acd2879018bc2b098eac8260f232211d4303af22f590504707410871e0a08414441316c2112828c8455912832021082a1818742c218840c5a098b419030ea381979218324221886192103057d00b075e564ac790def28632002250f0b402f2869e104f2b201eb68279257b1f1709))))
(br 137
(br 143
(br 146
(k 8 12 0x11a430123c43cb034dc148f078347c03ca40445068ec5981cf54c4a1162c4a023efe2789b35d993c7c1b09f163e023153c53170f829783e2bee45c4310d962f17050064e07e4c81c5c981e8a862bd9419446bc0c433f17010147e0387e0a860f80a867a11ed63e088b97a984d854d7b63d1f07cac9912c7f3e2e4a1602c5c1f86845178b82e1b160a0681a150f8565eee1e85a981f173b7d)
(br 144
(k 7 9 0x1f40a1ed1c0a250b02e3e2f1f40a2500cc9681b010225e0a095eca64514cbc7c250941f845ccbd4c1726605142c1c016e20a0ba5c02b880e974fc58580a293e0b415479e8fbe93e26e7c9f053d0b5343)
(k 9 16 0x13e03c274c6c1283bd81225c280bf712e7dc54c050587c0fac8091f052f25c091f010760a217d47c0547eab25fa8f848058b0143ea60483d64bc025ccec050494e65f4b411c3f2d0a87a3f14e1405bfab4b7d1ac0a029e85816f8af82ca54c8052d1ef8bea09a87725cdc65294e6d617dcdc404a4291e8f34139af8e67685ee6cb2e160825ee2005cc00b8bcd057c7dfc344105c2c3b0ed04112c978b20b8283b7d05c7fd424b409014f4a3818586508a080c11df422490306849688227e8ccb1e8fc0c4702cb859acc859371045e3e2c858658185a5c1be58b424731645c0b888233e0f84c0978280f948491e1b8481805149385e5c1f2c96808781fd70142f208fc783e17828e6760fc0878a6050091ccb009382fd298b9962f0dc06042c1c0b13e3e3e82cf54c20824b47d03980ebe2d4c4080ebdc42cf41438d784ba7b89162e851067e3c05116524b86e120bb21e0792635e9b89020bff5e0184605c4140327e3c4bcca1417d36517c0e03118b0b01430152937104150345a398ab280e82520201e86d1b2906140111cfc1c0ab9932851cc35965c2c2f81c11e3c1e15047dfd1412c0c12160f80d3b7d178fa0f9f4761a123b83e9fbbcf87e7d030a6fa0d09992d07e823b89f3f4b01d96df8b8fbe8e21704e7f961c414a67a5282b664a166a1cc341cc3652020a85829010342c3ebfee1b81a06b88086a7ba641aca7b871010d150b977f2b)))
(br 98
(k 9 14 0x30f4df02763a0c914043d8d87e0203a5c4d112f0564d171d01c2d038089a2b069781b2b1d8e94ac80d670c85627036342d1780d2b1d172840e034ac9a3ae2b21589419c943c9a162422dbf0f42a11730d09a4a66908b8e9d8761935d023b4509d020dd74a63372108324f0117430500e5e37a387aa6b785ea65a0cf025a40839282f0f01d142d03a687e0b8e95ac80a3d204c1ab2d064ce4a175349233c0f58670cc783c9b9207454193acb4d11d8524855b99682868b329b7894150289a0f2299ce7025a2e763ac6f1ee49d9023f0fd02a6137ac67813b2d0ec7a91050648f450100a33721bcec0a1f9126f81029688a190117431f0e23d8aa3d9c320951c5f5088838450c80a18212c9420727710671953658320225094070c8754c845c00c66cd0c14208ce05c547414a1478390c8421238ce07257b810b00d3f2911432866483f122e02c64de2f07484069586417212d530a43acb4547c2082bd70a7a158641d0d490f604ec16bd89c0e958844d05884641f96bdb785a258e83a923385e04ed1c084ecb40b0ec84179b09c173b8f6702e7610a682e8a862581a174d196063d0b0fc1a172119057d)
(k 9 14 0x3e0de14920fafc423d050363885e5cac49029dac8e85fd59a8360b8a4533f851902bab350c455c29db383b0a6de970a323e05a96a614d2cec3b12dadc4449d82ea6921b1d7d1bc423d0de716724c6e4b95bf864fc17c1d972b1bb88422e064fc6a3d7d0514e042c01cfc0d0501e047c22604922e2481925108b8285a6b033722e9082a18170da6ac8e85a1681c0bb2868ca0f83a6ac978d60e8686a4304ad63a2e018322a1bc422e26ac8941c01dc4844ad67e18878b28b8c964bc1b908621420f3e42a61880ef64b02204844d2703ae21a0ca253e3896487962e819539f210429a3127c649427c1cc41d210c978b8285888d61701a523380d297faf0a67c290a5fcadc49712e56ce1905005673102c5d05190e20a4e4f93c49858920a8a02c0b0a322e8638a9438cb8a8140fa5cb4490fbfa781b24bf82e073fa7a281486dfc9d342786c340d8689245171d01a520347d7c2f5d0a41b15977f2b5901)))
(br 140
(br 107
(br 98
(k 8 14 0x430e607ae61ae21beb0748536ca237a4615cc563e03d12309607c0d3d230eb886fac031bd223fa276108063f0545aea0bcb42ade145cc9c8c488a25aea1eb787a1b273b9b0258f607325a1689a882d8c93b78de0f85a7ef64589cf6b62e8346c0a5ed2e041ecc81a56a246258461d55ad823030e8d8421311a8846098745a9702768e058261b2382c1523cb415130d510ae1686458213a8784dc49c1b1585c25cb74434192184c9c13473b051ec1e0282c196f571bc162e0183f031e8a5bc3d25868062900c5d1c8c018a446e60fc0c7a296f02e57030b430a73dab0a4141306c8c32433f2739)
(k 9 17 0x50ecb43abf01427390e908bc190652c0fbb83d16d58152c290786442d58647cb14b8970a0baa817191b1d153b0d07e1f8cbb93611c5f36260341bd2383a275d5b9c290a32344d147851bc8e315503151f06247772446206068070a00e140d191b03c078694aa8a8e872891ac5a47290b6324e0187a2107cb6ac47139f8ab47811300c321487e1f0d00712294785154b2302cee0552321b78465e0b5d04c652f3611c556f1f0e80a0e40a4e433f0b0301a6f08c640870aaade063e078060d551d03c32006de728600f059771210b155702b350b07eee16a6c8e3e2388e079d82a1a87cb48c352c050d42e8e144704cb47a08c348518cd978e602a6a0f3b0b41f15230d4bab11c0517e8e313b11968467a16831130ab593252a3c2a468e960d51c0b83c86420a16061884702ba52105350b975106a0a0f83b0505d1c28461b9540a763208c7c55028aa2f235d00a7633361d8053b5d0291b03414ec652c1d89c141d9b82c1a9d828a827059b9775))
(br 147
(k 9 15 0x39a88258b6ac4c2146c7a9773517f00c070a9484f250949756258b6a3022626e5c2da89a336060a1202e0dab2881c4c1348982474b07a263703b88321302691c1075b01c2e03cf6e647020684c233d0acb64aa212a44a20a123e44a4c12c7eac1b053724c6eae0a7341f9106d03124610312069b8f89311c0ac84a21051106c4758c08460d02381154b291026e3e1b844142405e8c06ca05c841725af15c1711b991c620f48f161ea145436ac732b81e930d55003732304c081e3155c2e4a2105131d04a96098382d0aa581c4b0941c188352c2322f60690a0d731947f0e8645714850a895ecdc6c194b4de258916273911ce25ec78aec984a9105ab3917b1f05489110545d11931d2cc3a39b281a110f022e60d01aba068cb2bd9baa81d1b89109b28880f8d4b850aa22be08847b1150901516b2c2832c2968956c7b0b42b2625b107810e6575f0889c2b0d05a2e2e8341e2f844b6fc27251306c1b7303ae61a1743207194746f145fb98bebf0d0f370501c0d4b02a0e03b2803b9834552c04d1ae61e098b82e582e5385c3f661eee61e12dce4cd953926e766428240e0881c854b931717d831130c422961b844564980ef61fcb983596fcb43dc1d6c2312dfc02c29afee0ee625814346c0dad91c5511255175)
(br 97
(k 8 12 0x40b9c9865112f3446503722133906454443c0a8dc1b8d954442b055542c3c9444aa8ba21091741c85972011355005110142574845c0043ce40a6f1541705110550339084711c818285ab825a064dcc1088ae91a182f1d46c1bc247ce64b8e212361a24c6c1305828125e2e561cd6c2581011818904a0181130f04c735b03c913a807110870a2b120189b9c0c981a093b81c651688979189112d581725050861f6f04c0b8a6e3783e1a04c14443c01e2e3725050b1dc0e112f5759)
(br 92
(k 8 12 0xab03a88a2146ac4c7c272c806e14e62a0ea2020a414861f8441b0359064264680a4e864481e520981ac82609a380e4300c4e35440423219645912c68a20a0945b86292c8262acac8d451c7c2412c485089849380a078420a2e23433900519038213903068981721018395d3f4081719051110c2d8193808f60a91e021e52854ac009382a01165edcc1d442c1b118711186a88a50aac94a016c4549c460040a17270f04a12a8c681573272c4c46c1c250280f231ec946c641c9382a4602a6c1392c68443c1288ca2016c6866c2a561488d259b0a91acb2d1c414910a9c8d8481701a5af623595d75)
(k 9 14 0x6b01024225e072224a1cc449362809383707fac8b2f6ea0482c0b05213092a8ae5c8dd542c041300826121545c551fab859ca1843090048c009bc6f5b1bc01b93f0b5759046021ac05646c0c098135f512f04c035fca57c7f590105c590d03c0d7f0a57d442c1cd45fc2c89c5e517f0b0aa510b0a2fe022f5f2eba8021f128120b0bc4aeaf60d93812025d46c0b06caebe092f59910b2390904c26c24a4273981ea5973289a88081259265447c131333612010995759139f954250d647a5351a34a17131324a3284c043d442c0cac098dc2a898887832054ea6a00d2e164bba83ad8a5e6c244cac448b8222604e443938dc8577121006ae2bc0c4c97048b928580acb8586497130104dd43c9c27004220b80ce21600332064eae12eae1605a246e02aa0644216010225f01084110d65c130081e285ab972488041bb884c9139c55702f8a110e2c55718a722e164212ba860891e04a5c5c2c1f0d01eb91324405a184c0714990786ae89c37178d8122d0ae16753500471090f02d620177e739715c0c3c09528021a4e058045e2e2656b2008b3030b004d32525c038a2e34e944b85ad90873973a8150548613031acb85aa80922c0f2c420252e2e335975e064a39895d4094b8e603430980938ea0107c458b44cbe225e0444c242a8b84c6b2e1a0b8d4d310964093a92878112f095d41c6c133b8d4f70d4357ca504c9910d7acc3c0c018780626990073336122a835360b8984a285474a0d0b35972b5105)))))
(br 135
(br 152
(k 9 14 0x1fee5047c2f9460fafbb8341477028461c57dfc7d04bc5300c0f0295cd6e45f99928587b1ba08bc23e888e2e806e2820b9c414d42c198663e822f00a47032597e01a5d5c4fa9494ccd42d440f97919f8517f0f8e21984a6a0a09757353fdc83fd29992a8858379703ccc46034dc16ae3a2a06697511447dfc02834058dcb488947412d78ca253f05c91273155e4a0a5c817d82e5806469eccc95442c7700a9255bb8685712434157c7725d9536165e264d80da8a788e4157030a42b828be4151030f0b40346928985f01e135f97052097811c519b57990300d3626160925f2f0d0be5e82738fcb428a387e82460682c24a5a3898f81a250d85c9106c0a6e3783448d3a0878825e0b571d090151a12815040b87c058d0f2881f5f2f2d05d2e290bdac91208f918510b1787c2bd2c2c0c15128058ab2a88bc0b06a6c165c4c06c54346ea5d28369f2f8f70d52854cd4414495047c5116894069cd44565dfc9306e4405131d0112c5a208af274b07e44d41382d2d222604e96f6196e596139289841199281d41573704a260cd95fc209a84cfc2dc412809945f32a08336b6e99413119fd4a5dab4b0ab4b41095b0052625bd8410eab9b8d83e04e4b722612833d73b370526cbc0cd049436008135f052581f3541d717c3599118684b332fcae26494ccd4970b85e664b130b015730565c39834ccdc5f4b85c01128bc1794af9985b280b334b7f5175)
(br 158
(k 8 13 0xbc3f469ac047f75065157f01f227f1f04491288f89132bf9bba9d86a272783985c4dd4ec2f4b8242f288dcc92e4b9982d091f1d81f1684d2e1207c24170f9684cbd3c090592e2d098092e1f1684cbd443c145104ca22e9d8361328cc8d61b40866a246ea1d413ba80775743a9d8024e6609dd6ac33517f02d1f0f13c76263a87c8c252c1c544bc022892217e2ca247a797848047c572887e510b02c4e3b288a332ea6a245d42f1f052110fc7cbd4c8c2f14405fd0406c540987a4904cc0086c261e0b1dc22492f1701391055bc49010f082125e3e04c3d262d116b7220cd27120f924ddbc931b3b1d)
(k 9 13 0x2c6e1286821048c106c4e756ea760de96251dba99812859d52c058dc2407ec424337525410261056d623e12168de6e3988e45d4ee0400c246f1f3a9d9122d9727f2248ba83619ad8445bd1370078f5b00e3704c59f858298b1dc0e1101c7d4cbd055c0b25dcc2640e0f05731b06c3e06ccafeea760a4bc1a9fc7c3f8d9b8bf44070f82c110397a9809508781e1b350382a08022f04c02971a85816002162ae6963286b013ab98d8168fbf812c1dcf5c5b8f01c6e4b7f753b02f050081e9f2d85d186a00818371d42d94fe0f0a1c4010185e751283b2adc7a0998128583e5e08824168a0599803c7ba8d828117504a1e7b004cc2d2c0fa288f0710b1e8a12d6ccdd4ec0365203090f004ea00b2918124b00252750a46f0aca0e06b32110701e1411094501e0b2dd1801031a85b650785334181013010a4bc0b978892e659a88d2cc5f2c62c69962e4a01030b0d8281f09315d4ec1b80425178047c11a10f0142f80ee44a3e2f88beb031990a33250b351d4165cc588f751b0083e112f06d320d81605baa9e98d38f5b2507415751)))
(br 139
(br 143
(k 8 14 0x9c040889d5c214514c11458109032572a818aa225c88a22ae45c0717962a8eeae812105d02970e2ae01faf38b452a818085816008c8a6050098a58a6230088b1fcf469a2c1ea65a3e0f54c2c370095f1a859e8377107908292607968be372782873d7c79fc7f2be3c7c11478dc145f328ca57c78185c580a287b46a2c1e458f42d4c3d0427e3d0b1b8288a770580a1e00c2729278780aee0b8b0157016c59184783e987b3ea63e27c7aa61607b3ea6458f514144788a3e0b8b1141404c5040b1ec57189cc1e1772408f4314b0be413d090f44139fa8f9686209054623e1087c7a0f8f5141f1e98a09182090a282e270c4018ff2c7a16aa10440a0849691e0915e1282056bc2cf5162c188f87e162f8c4825a0483e6204a088faf0b3d53057d)
(k 9 14 0x4672044e42c1f9c8481f058a60b39814b053eb44902222d9167eae03c91530a722465a5892848f8a6090b12c91013230222118deae3e2f80c1216728207d5c379047c209f858169115cb4254c409f83f314b0525a205cc832212378aa1be14545341db14e446f1887e81412d1f2302d379181fa0969bd5c7c3f0be3e3f151546f3f030b02c52428fc85490167e16a45255d02061272fa12808ae9f42c7d009668123a164a1e0139204828e9dc08b813148e8de052130282fa4602ce44b84e12e2024e42db8bcc2c941412858120a00c0b093907e164a0dc1c05c78482e9a080309c0a1272024e5bc46fa378161d7102c111d02d040184ad9c8374108f1fd0858dc0b6289c25c4113e8be8f2082f8a5993849c82aeab9080185ae8721f41476621c8050f250b00a31130ba061602258144b2cc962e4022107c80d74142c0f448161c89aa85d07d78ec1474445c25016b6022e8a60880d742c4e0a1f5240b5b084130ec035d2111003b30f26c221c81ae85828b8166080c53050452c3c03cb472de00c1403390b7d0941f3eb7844ee142427088224909c22127205c448b2998a4a39030b0167208422270904439030446883f4720612160aba07ce41f0507dbc0f042061f051101e5d14c4a3903050b1d0270905a98035b07407b789c2524e40fe2cb9530b057d5719))
(br 136
(br 143
(k 9 15 0x108abe0f868443981245cf88a28be660b987161aea13e348d0f87309455f07c170917ddc34098693e092641d1444bc3dd6c5b53025328a108ca130133030e221530682a8a22160781c468485a478841c44bc03c7834531287ba8d82817fa7c0500a7878461b47088250f23ad801028784c461a0d802250f024448f3102ae60094c47da1aea098a60e14c940384ccc043c2d2c238f83e8a08e121ccb43625075b009d342c7873070b4243d14a105f8f05508312fc78beb6ca0e4b33753b11c04839d8279ec44b4465e0d94b5e0cc46e21e118b43404039f82403889780d078bfa65a020a00c6732178443996848043c19d3bd4ee088043c1c16868649acbd4c4a42834b45f222ebca62be2c8b533d29404af0792b8918f83d9140cd4298052c1c1a8289403010f0b0121108a7699d700abe1a5a0dc94020157c11652d0f114ab0157c341f03c1a960b3335004110945a3e010f0b4021a461ec3608a28cf5c1b128b45f010f14c02250b07754106f7e3d04c8447834ee3acc968a5068671e966a658dc0d2fdecb44d1c1aa0816356b07c3a868c52c12084ab0d035d52c429fbb8063d00c3c2504b54c048cc215b470f442621a8370ddd4125a1e8276178840b8f01a4129093a8164102e66840c63ccc09450ea1e990d1d4ca215323c2d8b849d9688f10a3866161091466821d62c6e1a6a188dc049d62cb45e1b8c4844c145f3b9563318a580d2fbb86296d623c0c1ed565a1a03034cd2c128e007ea1eb88f956330b466ea9617803732d10ab60bd4c354a7eee0192c2d9e88b3d0da70941237d)
(k 8 14 0x1e2597c4b33298eeaafa4f011050e84807334242618b442a463a76258232f1ac8e391d11c621186a5898293b11c1a14cfc06160a23806161274c1d4b0d3901aa60f0f59c3d12ca48d0425f4841188e2996894246f01cb667252448cec89088465308ca65a489d80f2d039284a08f8821600f6f1892a580ccd47c354b024442d0710ace0f039b92a08134712c222384c88820b43c2d9683b785a12c1dbc824a128988220df992de20929b86e4b04844c941918504c8504c8919dba806a982967099c8485a4112c4709753b1040c40ce4823e4280d2c10a38294b4109237d7b))
(br 143
(k 9 14 0x4e2985c4e16022ea2cc5c2c0b3a93aa8973aaf8444e0446b7e064452e2e6ca3426798b8a6798045f1479cd85503f5c4275e4e0616ae0a04831170666296ea362b8cc03ab9fc7c051982e3fada38aa07ab88ba9d80182849fc4b878270f130111cae7f1f11c4b12c64c44b0295e19a59a84c1e02a6696fe4eea0565c960d65c140ce298b1a6b0306a19031f25c098283f47b529f81e0043d3732064e04864359704ceb990c94a194c8781ab9461504c3204d37b732064f8fe09a380694a5154b2942a0fd466b3262884a599130546414cc2cac1f06e0e7f0b2bc078f05ba86c761d91e1b1d8388c1d8fbfad8660912c04090e2fe663e0487f3f04938a53514a7efe661628c960f82cd67c5f0291c241ad786a1666ea5603e461ec8f338b079f1dc231101875af05998f6330d83cc9887e03c2e5a0202e7e5a199a8ee2996c671e0e3e47813322f8ccd41b1981f1fc28ce3c1c168387c022f828dc3dd42f802061e2f8388d07c28992b33350b5741)
(k 8 12 0x12078847400c880f24714e44c2b879084203c755c2b05c6424ec141302e1232258567211cac24110b42505ec7c3da085b09c2e0aae7b014643c3fb8806260192cff4a0f8673f7b00c9c1f1f8132703a50916c4b80c99337104828b671029f81fcccb8b66d83d3732064eae5616025814e44c9ee4336b95c488fdc8af299f938582b9bb789c910ec1453849ba08265fb89542c6f0581202afa08f87816171bcec1b2b90a5737154390982888aa161e3212e330b02c6227912b15422194ddbcec0d8c8660554a6616272b06f8c8b8d98a586e1f14e3f370f848c41f8f8dc1b0733417b75)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch81 : ClosedState 0 238 (0x51024000000000000000000000000000, 0xa2818000000000000000000000000000) :=
(br 131
(br 137
(br 140
(k 8 14 0x3180a3e029384e4f0f5fc27828fe7a5e118320353006a60a3aca074b45e04e1b057f08c7411bf97f58b10708c74528db1d09624f1383a19118d8484e0e8154a36529184e1b53ed0f786278b2901b294b036520a028f80a030880a3e7206c14055c86d4c1b2314c6b448d8320c8d82928e80a23814a49b0391a3294819650511f12f0e45e0c8280a3a0880c1d05a305e5a1f86c5e8e0d8be0c53419c414a4245cc30b82f190125e9e1a20c5e5246270a40e0266c643994bf8a50a824a40a0b93c1573891d1b01)
(br 144
(k 8 12 0x110320a3e14d8449028fb18720b93c1423298144f45009e8023e14c61713f12d247b0045c9e0a118962f0652120e43c5f048723203a7828199b3b8be191100a47a109308de9e522ac055f0c827b400839220509b10721e058d1f0e4b3051854cf4bc16a981a2303f661753491ac308c22ed6a60f4c2176b1dd8c49018903d53611858c0252e201dacbc4fb981e83cfd989fb327868ee03b2b38e6b30253d141785202e25c8bd4cf32517051d)
(k 9 15 0xd9a50604b3883391758cd40ebb9d85e1d174112ad2e145e00b4f88011d0ba3b1d850dc48ca4b429bc766f8c639ed5d4905a1d01094f09c09179e8151b179485a1e8e636026b2fce22f0d948e85e3989da47c8c291cc7c378045e522e054a46c07a0b663e0a6d20517c80a7a014f59d621a43c85532e47a0b663a763180a7f0fe0a727a02808099100c3e02d2318461208c24f43d0f40c060c23a0c67050900809039f80d8c6c9c1f0043d3f9c8061d63e503a7f01319486300b4938318187a630701cb30309990e23b852e8259ca3396342d149e81ff1b06c7a2d351d0eb24b2aae143d0721575fc153d1401038441c8045e22ba00811051d0ba225eca1389e1d65074a402a7808253f07c010539174b18c6301475dc5d00a527727f83bca138a47732829fbf81f8b0ef862902c6978c61485c741385c150609c0da4041102e22ba0153c1117652ff1eb09e173901c0b8280a52225e0b30d81a28962ed6299485329007661b27a28ba4f0bca6256717051d00e034509ca58e840f9c801270d53c29018db1876619288aa60280501714f1dc8a011b0b40225014021a2e3b121c8392706ca43ec63287a0e1ecd80a7691aba2e028d889783500a7eca0e32bb81b250b4d6a60fc2ee22986c2eca0a223b3e29cf4221ac0a3a089326703a3170143e3d5083e3d08ae83fd105c9e1b9905a7f0a068a06eac53378a6367e08a6cbc3d14c2a37061385c360bc36a6ce0d8bc7ae20a52258b40e0a8e8f43e72818063d9b010919)))
(br 147
(k 8 14 0xc6015fc910149d8c7c130f98c1f5300d72251cc92031b051d01b074fee60a2a418320a220c6ac1f194b0c20ee28b79c5733d083ba8d930c61d91306c275fe8dcc1b03051d0ce4a068c4741883d38963f8282611028eb9bab28428f83e32fe12c7c270984ece13ab84e3206c61e92626038f831b96319407122789473068d80d31b9051d770351e828f84f050320a06398e6428640e8cf43e122789e33938183b9a82a447d8c910286717c2afe0a20c8c44338284b988311038191b0d41911d70befe7a0a66028fba827828d82a3f829e80dc2bb836a3030c55502dc866362a06c14243d3b90a33150542635cc235c90a42bb82a12e6015a50a9e1a1ac6c034906c0fdb35b485a1b13c327a0a2203ccc2bdc8f4143d71311d45)
(br 97
(br 144
(k 8 15 0x3281cc60ce172d0091948521785e55cd2d01cb12ba4b1a985e6301c93652575146ca17d997e2fb10255c67251dc5549126ac26b28ae920e3c595420a845d46414d0848b829464b0eaaa2e54c1423ab04f0545331509aaa2e54c145514c167c0509e0a8a028099888179185ea6d60105c11530509732fce64f166170946966170353e8cae1854c464f85c944487c520e090104c011f004a62cc76214cb49f6b3182a4b0133490ee293a94cb4176b2fc9e3a8b928eec608924499f124966619015519a2a65284920927849b3532d0ca1a4f0115c3ab2b385a9e1725050050cb28896258d580a66920144402a4ab9d41c05115ac0529092f0f)
(k 9 15 0x9a360da78281b4d0e2369e020d812ae2bd24ee55a5aa802660146d34940d8a81b053181b710aa2a4b018d4f00b16530ea2a578192c6c6306c053c1b3a91a6b981b3bb18ee05d94965df1065771b8907a0a0ce1e1bc11525848c8e6008d90a462246c64328064d2c290084a6835af0361e290a4b48c1dd549312348aa925219828d24483d548d05e515432854a46c8c044b249dd8d3c3434956e42e610cbae1d46f349e05d54d2194bdd4b48c449129a36610362e452b80b8ff42a363205c6d354c2e8c8369a46d60b86c6695e2c0b45fdab98b2e8b8cd5308aa6ca1f80cd63d711b1919b16328d8aa19174d02f0db88b87a0dabdc5153c14245a4921e0baaa578da68363224abd3e244d0c91238996bc6c6516abd3c140402ab82ec30322e0a75550a6932145e6905c17155c27d180d4a57550f064a100998ae2ff15c0355003cd27829acca33da2c5946b028b8af89014d1b2511))
(br 92
(k 8 13 0x48173908c02130a1b0d415750051775ab05a520109510fe1b511445c49c68444a3f83c7f1b5101330a4008782e777f8d088221b250eaab004cdfc1f07f27296305c66ea1ea2aa4681739350eade3cc6c1d5bc7be2ba4e418141949c05175d3911a109c276304b1a11752144e110697e379f80267e6054a429630144aeab636a23a80a8301506715d0351a1120cde02a7f17968e365213936ba1b1e88e27030109192ac52948040c50cc8511d60ca48c240b82e8e028e44685263a8832d27864465201095d0640c81ca405177501402009381529477f07eea2382a8f508c81ca4294680848da68ea009985a2309064124793c054180b1ab109290247c5104b7e736509ce6332902672511560c250517750f31)
(br 87
(k 9 15 0x8720c8b4bf16832f31432979892835630e644024e04a126309c2d8d01030392f0bc945c2d01114f0040c824c4bcd9048049c0693e3304989789e0c18c88625e284fe5ee29e52449a27f770e4ff9a31c88290a4eea612734ef661c8b988ae6cb36cd444698ddc529e5e1c8be31772523d822fbf808f9722702e2227190440e03e28299b09c2e233e0a5ec2d1709310e61765052b30bfb2cd178b3360cbd441117e1f6704c5a155073e5165173125750b97517139667b034123faa82f0486ab8ba6846888656e88ba8b966179d4122e1a00c6a65391d41239910e4f41ec180938c85e0127a17c227a572f712900f0c8895cbc5c1782435142d099fc053d7411148320cb380408abe7e0e14cfc64440399c328a013d0d35726d0822068068ece3217c4da111072909055250cc6845a893e8404868ba6550888c9480e1903222a67a5e2780c471a9f9421a8693a3503832ce4e0199c03191aa394b184a12b3812389444a1e67a10be9a08929a834d5c8b16a2045c534328892838ce65136121a41814d0c587b067e4e0b895060bb885212ec84a2eca2232ea054271913b0a50a76953400b9a78191cd145f229b2a8948515f11c1c650a89ebe027a09c64389485d341cd162ccaa225757f1b)
(k 7 13 0x536b3d008025212358a4bc7709c0bba21b366a138394b1815328889411471546ac6ea249a4aa24af8d62d15d1c244f3094a61c309d5d8c2b88d340bb78c8d209088c346b4b98aa2d6f4f126aa9d1a5063927554649c041446634522382a52468a40424550559b0ab364ed119c328f421249c1ca4197709c320701631b03))))))
(br 143
(br 137
(br 99
(k 8 13 0x12b2344e1681d3c071b4509e270bc686c648d0bc0f061141a5a7f12c67b437a34b48d010b4777f0c97a7807cd01dec0b27809385612c3403992d0ac1c2b7f610060151c2664326089c960e06865fc6ca43d978960cbff68de1deac35bb8cbfc68f8068af343f6668b4ce22e12c342e69a2a780b02dbc0b292fcde7e2e1bc5c1737a2a7968a61eea54b0d228a633ea0181f4c6c033040b3ba58682e9f2b6135)
(k 9 16 0x5c651c0551cac8a0e2f81c65258e6655f0d0960e560686c9e389db162e32020645c187177ef617cb05cb41737b080e231b0078371469424b6b3d06c2e1585c360da5b5a34042423848621911024092b0ccd8ee3fa3806343591864159141bcefe22dfc5a021682d9fa32f88e3222ca5e06c0c198d1e8d12d06f340202ea6360c4322e4a22629eca608f062e5a0b43c3202521ac2b22d0cc85623c45141c6b1d9c464f4245f408450f0c8b81a0b8c87b17e8b51a8a9e06dac2e22813334213dec531877f062e5a278a6711719292041219039e97885651587174bb9946432c28360e05c5a1b072b0ee5eab2f86817a7b885a011794c2f00b88b8c948012b04f4932d197c342f8ca0ee6005c53d14f5fc140f40c8c0aece347a3200829cb0099601c3004f48cc3028384514e58942381734f4b314808c8481903bb804008cc685f0d228a61487b36e232229dc1c14bc2912ddc01015cd7c072b2ac0e5f15a28522b23c1c3495bb88b2904a0aee9632fe3e04e2f114f4144445091140c096345c0d61076f3b794c5ca48d1d9e9684a1293876c22281845a105cb4a43e1e0949c79e082e11fb58546ca4085ac23591c37f6968ba5868065fcf958652f80c5c8327453500aa59487c277b805a352cf9a6f74f8b9a958194b4d45c4e8a0e0f8e23f1dc7c34561e8049c2d3785202889791a3b62ca404992517190b))
(br 92
(k 9 14 0x1422344f1621009e819cd1f04e31010c88e0db59189a03e7d32624c958668411239680f90360f931037428e0e52068cc32039e8074706c15074d2901429471f7f0b4cb468081b06f34030cbbc683665e6a39a84d309a9fc7c61afc4f8d2396866fe09d34620e17f9601830f024351bc0e3527830d4fe07612b06619350668e4d7f09c620e3652c613456060b906523d3308b41948f67c41948f43d99332d0cc2d2867c611845b0666521f06742061e185063b0d042772b0302e210682e4190a7e9532561ad8441d29087999a8021982a9a0a95948292650657929388b1de9a7c078aa94cd84acd41c0f8ec5c0ee767b661bc023d2b2783190b20c1596a2c2d3b6f0fc6c6b0c4fc330c9d8320b1386b9f310f250d41a8fe0c542d0502b8d356300a7e3086dac635581cd67c2d18cd409215320e9a00e76d60283efc039fb7c18be685a7f20c9a6a20f2c233f83e67c3faa81dc1a04d4341e9180afe069acfd5862768b80a3f13e564f06320149c150b10616271905d344fd581573cb0fc1f2620eca0d824138c46c1c09198666a3788cb60401a330f716b1fca10763610cc091996862330718c1719aff2c0b2d0d666c21e01dcc9f330cc099f064666a07270d45a07172b832975)
(br 87
(k 9 17 0x842f8ce0cbc09154325e2ba042c9404a1609110185725172120c0303383031a859fc84018592c6938630081802229e18efc628c4a127813f9084e4f17d1a27093f8089e228d6660b4345e0cbca40a63cbe12193f85f8b279783745f155ca63893928f805c6306d663bf194199b22ebe22066231a4f88ae6336b0be7f8d17c1a8d01cc5ac5e0cbc138b92ba808b9811d310d28ca620e08695fc0123409312f066224fba826846b0203806651900fa6079fc86941f95e008bdaca4198de500c123a8382e11190cce6ff16019d407d363451fc0483af80e193a82e5e22a73a0241893f021e192f8d01c327f3f04ef60be5a62e1886232caea4a36195fc1a85818240d8f5946a17108381085802064e2b8777f271f09c279f75250b40b4bca51a351728c0731804a42100c681627c2c94426a4e1985f661a824fe4e7a5f812072f22ccc17cfd98af3d2701c5a3f81cbc5dd60cacb34191c420642c94362cc6419093f9e817251f0323640b288e1b01e19f7251711c7a1ec18fe191b45753b)
(k 9 15 0x23470d646190380899291a2ee6a09252658093838658c01f90af29ccaafe024f864025e05cb46a51cf8253509cf464a304a4e6109c2e16856ccfcd41c2c7f07fab9f20c64dc9f054642c253887e0ac19386b094ffbc73a30a9884a169065346128a8583ba83e05b368e238a4023e1209c1c8a11ad1a11697e5ba168651ca4692a8d432ee0163114010d6c21860ca6843c9b072cc8b27128c8a5210af8b4731b088bb3114424e10b0c18424a6a1606560c9ace7358be5a128c8886b031985a211287864d40d199940e15a04666a07757250f042660ce8cacae0e06c20ee0622998c9e80ccd8b91419771061e190d8eec206c602e4a0b9dd843c2519114eefe1186419914ae6a190aec20b9283858196377031f11c0b42e6c3e0b455250f0c888b8472d0225b26830da28320b204dc311ccac1c7f0fe7a0e81450250f0c8890625071765753b))))
(br 147
(br 149
(k 8 13 0x7a32b6bf8e7155b7922a6b03dc4358881570f24540b87866179d6b6d251d0f21b0305dfc3386424fe7a12b6835b6d88cf864e8b45c1761b881701c13625c9988962672743267177901509e48cf1a33f285f0c1324b6c9ad6da4a3a0a38a04714081e1911102d605032508179670c9e80bb88280a156902a130233a041506a2b1a66018962df28b772678605424552c606745c94741902fce0bb882a0401d9f0c5891ace0a33aa9621d0338d15678117c89d0524d6c69c9a75545c95b404968b11a8f59406623021f1a055542d04c0866d23bce19c0e0600d9d5404b5c086ad39619e047a0347610b)
(br 156
(k 8 12 0x18cf602db411064140c83b2ba81608825d44985bdc0c1818b3864f44f23db5fc2784f892db914c068159966b94f3d1466a150addc03f2a4b68e9623388c05b30654cf4b9488a6056d1d05385ab215243d69163223d23c490d01cee49856d057f1f00a9e27819223e206445a429a54c16dc828e8060703c4e53771248d00c566aee0adac61942a051d1a72c408e96966670061fb3193d032819d6d0b79)
(br 86
(k 8 12 0x4b7f032da088cadaaa448ad56c20ac08e80adb494159125b720ad9c944915b6bc8e8284b5584a32070f2da3c9b4941474693080524868d256f2fe3e0e84e57065a47c0b4755416c98c8b91a570ac15b41d065b42b0ac65a5e43292c560313194563a1ab4b08676d11b0a0361214da17933cc087a1a8f604610307a039ab28146724c672b198d0ac0db60c2c5500b0a36874ce6207624921a00e24645182834d256f2068ac7f038f922672441db453448ab9206bc8ac7442bc8aa692b0361064612b0ce55810c83495b3b08184e0cc6a4419030d40e19056d8363)
(br 163
(k 9 15 0x25368e8220d8324d2749a670cbc928e82851b3a2a269e438bc958273a6a3ada0a3f9b44e824944f6d050252c1e4943c0a89a984925051d1f05a3a0eb7840c68887c070b51a2a1995e0e348c9a8e9291a0382db1151a4d475845b054199b5502b1a158e33a6a26819359d25056d0b032224d936da1615502223a0c8242736ce8289a0882c652c095ad2c6d1282c1ba86d0b02d0b03c328375118d065b08b60649555b5ac61470b0cec219cade45507ce8658c0c059283c81b18253c251682cc6118d0b4088c827a19d257513a9e1582a87ce89a324aea388854d03e74324a160324aeafeda0a1e62479033a836e0abc0c691516c1c2c3692826b692b588961631327442b9ce2daf230d72324d0589d4d6d0ce32f24a0a3b462584a128a84ad63a2388efe030252c3a3e4680cc6848880384962fe4a3e0d9e44d19d62f24a3a0a09d2c8d029e47c491a8536f791d14c4edac607c2d1db907c2d1d6f275b4350189d02d7c68094ed794c7c891629a57090446b3a3a065545b2aceb6928ce1d0ad026a1ae341f1a81d2c071a45476c5842c4b12c0e561582535d7343081dfc44b08326d251d0566d7f2e4366d0b485739c5b5e419268cef20b73a9ada4a3a0a088d41692c680e031ab080a2d14c5ade01f9c2d89612742d93251d00ef212ce80657934cb9d075b0ad3a1476201c6c9a749554469687407350b73a4a0ada163c4469a4b1b4560a26838111b42d548503a680a37a699c0b5b19257565)
(k 8 13 0xa6691d0f23692839a416c1cd2c2a61551c912051c249c7c6587db41f5307c0d01de5b49d8c0dc681b19c9c24067270773797f3d0fe7a251f0e828d205168566941d9867250f414aa1ec1938b64daa9e44d3c82a3501958944f06da038569d550ce358d053e7151d6906a3389c0cae0d842c07066569605408960902c3b3a12e0cac0e4e8ad1d85d407a0edafe14f9c6cb6928e801dccf4dafe0ac9ada3a0a0741c1eb38c8852f9e9ce071d73014aa830e8f45541b08184a01c956c518071a4aaa158ce4a0a2f82b35030d41e0db42c5899c560e29d9c64371ec08ab41f888e3f93bdf14072b610ce1b9306785936d19d2702338c80a05906da0e192b257565)))))
(br 103
(k 9 14 0x2b06b2fb88aa26da0d6dae238ce81fcce84aadaf636026da0e1fdb4d4ac1411038e81931138137b15675b42695ea11911024c41c4667c19032e2d36b9d6d1b0aa62188c8192683293316b126627e369612cc4154b4550f150b014258db5832934e8a8880e0546405a111a31d1706e33cf98817311909317550c93eab814b016115518811af0c4220b2d1b8c817552042e62188163117190f1d0626d1701c819f7b10a2e9a0c5ec9f53044622e323602cda7b1b49c1c671904e3d89db41c2c44e7e961386e163107ef0da0a138c41615e0a4eda0f473e56ca1286404c9c2e7116854c4132989c0fc2ca36d9f7125070c66bbf0ac5c4f81c26564e078c44f020dbb4369580e7f1b174d00e352b09c2b0f650b928281b812983581270223227c9cac730273e070ac649cc49a558620d9f0273e4f02ca0d80f0d8c9380927812694807898e41b6b9304cab1942b960e561383642b2c9c08624a08c56ba0701c2923094d174b830ca4a14b193e04e7b9b632902c099283805946da4a0f3eca560e49c6209e0d3e5615809d5cf9062b07312ac088786b573f02ca20cac2abdc094a59026b017cf95b2928ae2500f268b154072f9f31531d61)
(br 99
(br 137
(br 151
(k 8 13 0x66b880ee983458ce077b26c1c82bf80a494183c880e8101e0c04073f9c502c220ca79a29eb8e2a57b024e46c91309dc9900eed99451d22b9911f333ace1a59c668c1a59d8407c09a40634028e664391ec7342072919c32ee46a94046c0c77048329617e88100c9b01a7b4808ee7f618d0612983eb8296171b11f03969d90d20527c070b536712c4b0b713f0fc521499a7b229fb882ff5294c45149dc159c29259c8d91241948d24083ed316832984fa30382b38812939910560e2059ce2239c8b82bab0e525025213ed256eec26a5081b199b19c0a158cbb819a319c3236063893a7315d8972a51b0703603c1959741b41818ba4d95a845d01c9f788368cac147703710640e0367356d)
(k 9 15 0xbc0d00d74019a81c011de58911467f712c4b01c0d2816c0819c948d21b17a942f5d0f035890d43ae2362d234049c8b4a4bc4d33914490d6d054f03449f707536772ad2c8f4db3cf8ceb10d8380a1c94e9bf319d1e841b4b03c0a4b1f09310746a00c1c356701c6101c04dbca3b12097627e25835245e1b0decf06520b6fd722f3683a365c86c5e6d2e47f0eaea0f15122f9072365193db4d41401b381c039f80d6d05349a85958da2f26809033f8baa101cd87e054bed03ae26f1a40b671c9680b3f028161743fa0ae2da6a42a6401fb8a44f05710d4054b0a40ce46c645999cc2451b4d22f1707566672e45e6d17a327c8a4f83e9f69670dbae71348b9a81df7228449f9a9b46701e24e23b3e36560f86ada12c69a1389a946509a9c4743f0280ae22f6d0da6a3f6600ee4da2f03b726f0067e0582b69a8b8ed4299c8a293f0190ada3b5c4722e36320e8b16f1f01f1d03a4b689b3b81db41403875847703b6b88326119c3258838f9367703b697817071b42e323389a0e19091b310240fc8892da2ff13084b0931065dc2f3681a671b45e33da379844903415b4d44d0c8d8b8921904835d318838de6d0d81a2a7a98c2188620eda3689a2b350da0a03a31701c492c41c7c065985cda1b4153cd51422a489f6d310d3320707c6b3e56ee248250240a2858ae8b8fe07a508f3f4612c8f42238bcb4e70f8384958ab51cf85a125183872071b3100609992c4360d8483896077f4d297b))
(k 8 13 0x1b06c3146819291b4b0529607018e85a14978fe191b01db4145c0d818063a270100d00e4c122e963d8d803010125e1d0252c13d29540c5c3e04f1468060206d025206db51a02018362f8d13806356eb6828029a85655496d1d179d014960652c099dc0f460292c24ac9c04d086409071b0564e0ac9c2f1580e36f60ada188061312c3662f63687b031b14a0d354b2781056da048646c0d94852963686c145d360c188e86217524741d27ce86205aba7cac4b00e031b9d0991a5740d5d3e564e1580c814b7b2903557030a527812a8c52c0d1d00d3e4fa980e4b019395bb8559d0d83546a79585604c6a7f0486807312b294b04b0a5dc3436a4ceaa86d9d092ba1a1570cad3c2b259dc2b07311d1761))
(br 95
(br 137
(k 9 15 0x1eb48de21148f60c0c889787a1e8bc4200ebc14c3251d20d360c9123a0a0660c1d05e76d710bc2f290fc1fb89087ec325178e8d20e97b09d2771a8945886acc9f10e182856598cc1807a32f6d6b0d45e032722d2f2902b0c9a8841419444bcb46718825cc9a8c929f81099444bc6117b582db9178e22f2105274620149732324a3a1684ad606511e72d28dacbc2d0c7cc2fb303a19a30d056d1719212839acfc770e9786a15691f1a4a601064036713e2b291e808ce0a95b68860c0862cf40200895a4109c8ce4b0222d9c9f0f128f4670c80832210ac32020ff838d021129a8672500c6842253f116253f6d0af356dd705142ba191428e390844a0a6ad20426a0d794a4e4993393e424b022e01c0400d7818423935006321aa0c9419218d08421050640f0633992053506a4e8aec6bc1c94fc0d4e484163975e0e02520195e19204066a0a0ae84e71fa04150335084660c19013d00767035af072b409283208ac41d02021a8641a95838328b4fd0c18220305406478fc0189111915e223f0701a3de7064ca5d0182a56519ed79a82b6b88251cb887302691f2700eda168d40e5200a9aba2c594620e2e228832936839742e9089a520636841b6a69489a8117f1a11a50633908da2fc84da4e8a06a0ada00a1e22352109c10939a87c33bbb692c086d111b439128bc698cf834d1bb8d4349aae829671328a6a060bf0c9fa307c714194d886d1fb88da0a1393edb066a0e5641814cb3f1146721031140e3e168722d8100e422d8329097b)
(k 9 14 0x11018068d13e5f110186a038d212702e1a8993881a10d51b3e469bbdb684e0c8fa586210d88053490ab8e8781d336182a1301c06ae34c0eaeda42194eedaf6057a583b89f9a4214f8cc0e0a014677101cce4201af031dc7c1f8381959c4201af712d818a32b81821710e2435e6a0ada4e561b406212587ab31095a68521343288978ee9f25051343bb38cc94adb5ec4b235620aa580e056d0337119099e95822033693e1099857a5814fc1c3546a6c0c27d940a6ada564a02a012913e01d2909b4143e049e0c172b906422984a53151a5473e34ae9060a85e83a36d20cd41c32ad9548d3b97e19e2cba09d29390c181958b60ac860c0187c4d5425155028e109c80e0e4d63400cacd42b77138327154408792885ed2c3102aaa6917908ca2102b69212a8b9682b179895c55348aa04b4df85b262f216b15c692b251d61))
(k 9 16 0x97102472712b40817174842436a35c4712b11a1ee538ae80ce8091101822039d01222034690813016d1fc019d27dec6c393f8af0980818130180b695928130c81cac110cc32967203c84108b8421b7b291e848550f14a427f019b4ac940d9c85213030607a07b361762445c5b464042ed08f415908ca468ffeacd45c8845c64190139094192104b1b9a010f67e8d04a7ee250864e4d90391a3242222059c0e1378ace198d003199b713d05cf606c713d991168e8167a103d4ba1084022e321e9c42e06f9d22f60e5212244429e0945cf67e13dc43638908f7220c833461c93d7c04a417c0fb203a7e287e175145d214f713d23cca5f1e8f63d82ea6711234716522bdc4f41db5fde4158282f36829480f0581092312589e56ee4a1dcac96c210204a69282839118786ab15324415bfac4bc070adfdb4151419c9449338288c05072f0adfddc08e040a2fd905692050709b8a4915bf80a309c9a94bc89a1c6743c010041574014d2033a563b82e019d1dd2c03848967f04cf8feee249bad257924d2063f8280959281c819587296c21280e0101dfc729219c240d0c8ac2f90d4bece3699a7aa6257f02e4a17dfc04e41429038251e838281ad98a43f2530c9eda229e82bf8fe4900d5f7f05011147f012987f0130949cb88008959c148a804013d230927c290339810395d0187a128a770240901806ce26ecc64ff1a0484619033d016979271f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch107 : ClosedState 0 238 (0x51006000000000000000000000000000, 0xa2838000000000000000000000000000) :=
(br 133
(br 147
(k 9 16 0x13c73b29b87c3738a05062b8ab37710d6047d04370e28141a084ed5a0725062a2627bc8e824a06c4077b79630060739c54740a8e8cef302284cc1d0d0d40e8a81ec4ae0c2c3fba83e1e20d043e630835318ca714ab4ba48e87f07c3d6caa3298c0f06562d82d070e87ce8989d0709d5cf389475941d00d2e560a98e755475b28749b03513b38a9991a35030cd3dc559cd41cae0c2c4f05a839a0b19c4ec6f31608e83c515506563a2b9727139e0c3456820f20e3a035c47981411f09c1d20906562629826aa837b0348547b3bcb18ca0e946032b3daa86e798119caa328680733c687406570616ee1383b86118929e128e857061e5cacc5c95a74742b550b07c1f9d13d3a63710d64f6349791703ab618f160c1d490ba0f3f98a3b06163f9042a0ad583a926e168dc07078dc0f3f8742d6c2d80f623f874b107c500ceb720a6fc3c2e0cac81418561b8788275233fe88c6206cc46839100df115c185968371f3f86eea40a0c2c55ed644108f22371d022b1810cdfc5b03524b1811d2914c6516c1dfc01ec4ce33814127440a0854a42ad022a479211b591c744c0e8dd942b0705637e7150292cd16577f9a3702a5664856c91535df8eaa92e4bb2846b3af966370e99a5c54670dd3b625b07810b21)
(br 137
(k 7 10 0x3ba985272174a477104a4d48c390720120d889f4ea09ab88413581272047213615839080ed65e27dac9f4b8659f07310076b9f2181530b19c1a0699cc42ea48bcac0ea48bc073bc08ce56019dc771d02f40cfc78398a982e174a692039795bd81a00b3924355d00c50d883841350d710774135812763)
(k 9 16 0x631ed54319a93ce814d5d6caa16420544a23494dc42023b9dea3072f1acf622c1d640941fbc1f83d186697155b0fc4212bdaa8d6252c9796200e6a4e4fbd928073559830b0bd360702c023da0c1ac4c3cf65e0e4a1b82c353f81e0c5eb2ea021551acbd4d061617ba80b139eca407299064eeec6318fe075b01c07634918c070caf663350b831dc5f9b3f96224ab8397acc88ae0f86e02b2265acf61acd5641c8991acab612842a6aa06a4e7b252cc1858ee5528c6a2dab938eef6026ab8604d3cd45c2493c0eae2480e7e837b00e7e830b5963032b08b153bab82217b2988ae5501cbd06560a81c5e2aa0481bf498bdac72422782b034566a9e261dc922b131de4d4d8c5d071496b07c9771150f1060547e06246e3297a78570b1f89789094dd25061ad9402c95ac3e0e5e561788f1a2e8ae810f7120458b297858e22b978e22f810fc922f2b0ae061b889245ebad642b23a4e813354ec08572906b0217abbbbd9021de0c9c17675069e27a0456a60a4818b354e906564e2615826294f0ad4cbc1709e831329204aeeef6c60a402314e9edc413831220534622264e9d3dc0ba906250ce04298383d5c044a5c46b2f06983874a5c41d3597ab80e370350f358899c0908fe0f878a6f6204748418d3caeee1115c7cbc084779cdc3448b18f7060aed66e4fbb85f571f15cfe65072f2b5941)))
(br 135
(br 103
(k 8 14 0x26b2888dc3da68c6269b8073fce86e9a5e1a9660e199343357a11024b3e1293674328389afe6ef6360a11847054d0fe0b3a015348101c357f05b9372047f26c1858224e8f87fb30505806c5856ac078101c477f05377b3b0666a230be0a0be0a6a2337058573308d7cbe6c2f0085e830b066ca6e13922f62f9786a1537057f20c231a87b250a9b837af09425a30a9f8153b13c18586e232697b291604b5e4d353f9b8a3652f05072b06a0a0f8b335050fc15dc76c143f2507081231f0d41645ec571347b11cec5f1f8b129193a2b0ad5c2b20535941cdd049b07c570681b17ab9588317bd575366cb42b26827ab408f87e15370af1e914e90651cc8695e91147321a564d05351342ea6e888e82158a82a0216c542f9b1f237d)
(br 93
(k 9 14 0x5a2509fee334b8a88f1f0440d170fa782f06418734b958353dfc14119289e0a82028838d772749a22028952441a7a744199a5cac54742505665248381803c3646d64a820aa6cdd49195fc14dc15c3cfe0a0396c5c839f8fe0a13c1958584a058a8a51c55c6b1b070300f232541092e25292e2a1255c95ac744f125366e468e85f4bd282b0b17e5c35fc14840a90892055715c57b30d8921521374181b4d04dbf1b35c0292574034db30f572d0a51b4d0543f77035255c14e374a573f0662a92423a0573e5f771072e13443d27e062b8ba41cb9dc069a5a3996c360dce8ac0ad1d6c84548df40f0e81c42329380e49095948c1fe94844e5291ae80a00c6e947f2703a2fa5dfc1471448da78d6172c5f4921385d6258bec181789295ac01d292e2afa36468a1382e52c19183a7f1b847122948df46d34318923e0e0287dfc788e91a157f170ee031d11a7e0e02a0c36ff4a58924b183294264fdac946c8cac4f0448b8114df8a347c14891b4f2d09c1b893587c272482b0a056c444969122b87065290a97151b7d230a3892265c540aa8e24449f224fb46ee2e87e3eb28ae8d2474209249c1b2b0ca2a49852e9060f8281f054186cac92be06ca41b418a9d62b0a83e2b5f05977f0d79)
(br 88
(k 9 14 0x5a350a157db41878280d0bacc15021ac19d8421c42e9a81c149c2e829d8b89d0745085170541a68f63b1a86bc8f613c365a4186524a79342bc5a0decb5421e20dec4d14372426d91dec6c1c140d508f62287b654d1705d0532a78696826af89a0da32bc1a52ca4622817050fa683bc9786e0fc594c8f050bd1237570ccaf424e9121a4d108f6213315e73c081b0652245ec0d7910a84168cd43705ef652178f9023da84bc48978fc58d620d02f7121f0f6521f2f531e4f66b0bc7c948c17ce9629a4884ad61f230140591178842f58a6ab83a08820fe492ba065a32f170285e3e9e1b8c5830b3b06c0b33278ee740dc49026e20c34ae164487cbd34489182e3b05cd61f23450ec170ddac3e469a44912ca414f8490fc81482655d0d7915c5e810e3421942c921a38ab828810b489026e22834ae5d496b211d)
(br 148
(k 9 13 0x630f6c60b0308b7b6300eb6167607891b32ccecd31b7b0b4b32ccec1c2c5d13c3c0e5e0a03c034d02d03057b1f0142c0f25cd4334b80547037b25c069ac6fa558fa5e449f48c3dd79a8fa215ec8cab351f2847d269723ed98fa8ef6238ba1e426a0a1620a42489aceb178f85e8e17367b650a382bd83a081600c21350b050bc2f01ded8c6c490bd3402b88073724b5908e85e2cd160ef60281e844d015ee2403d39ba0802a09a86f0da48e8630302cb4028582fc782a09a85e46f626d749b970f631b7cc88c1b08cd11b851d034d04e0a0b1dc5e462480c493b80d1c7485f4970bcc63b80a6a177e1a8f66dbeb18ee18c0a6a06163b97cc8772f230cc3724cb84223be818e86e18f5c1d02b8858d6632f2c4d3076c5c484993182c198d58e44354102bd83959f8b10f0ac8c2b01a2b0f11be8051bbd815a4829083cb842070dcd42d815ecec1a67ef6213506a0a1efa006e205350145882cb8cc3c1f8dc141cac2c1d9c4366e7d12f120b3ee08249b82cfb2fa619a5d220fb24dc38928585b0d998921b977d2b0371a16cac36d60574a075f828d79a0ac14d66e6485b88b60e26f2e033f11c4797497d211d15)
(k 9 14 0xf20dc3df41f15805419d90a4485e5de43313be84eb11c40b2e332b350b052ca1a8ca661a8ae5c14139ccca13958761995c689719959a8285bf862c1859921b371d60b3b828dc974902cee4ba4c1bc8778311c1bd89ac3fe36fa05c4ba48fc4876408f9b8921b0ec891705794f0388582a071405490e21ba51af4c5b653706ee25b0d99632a3a4be908834f20cfa36649f5076203f2921711f46c0b83331827d4907179c9050dcb958e82c436d6912b1621b07792f06b126b05e179e495ac1c0db59ba08f224892589241cbca506c94ddac748101af24d1b20803fec46b1b2f370060346ddd943ba6866815890a38ebe8f2358d879291e65c1c03525e41aa741a58bcc296df47c1f1ac3f220f8ec0f9d159b86e0ec566ed6423587c589cd141b0a0ac1ad636448ac1b06f216e745b418855b398d868561ce140d9bcb86bc88e5b217d1d1523)))))
(br 129
(br 103
(k 7 10 0x3e91214844ca267d4109313059d816558ce6df408c983b17133ea09881e133280b07998a80a8799cd8262f0583882070cc2f05cfb2816024a561145e0a0082c37c54df0dc1054ae6df4642086ca4052250404014bca54c7624cec1782c2805130560a5eba1625607a4cec4c2b2f07170765d050aa462a84deaba06c770a0d199b7d4d)
(k 9 15 0x7b0ce7f0179072264f112822789bd9e45c173d807d1808a3c515a0898a31304d06040c9fc2e02f21a0ee654915bc8a11a8b87444235345c770ac628ad3ddc3407a689e5603c98ba081a05fe6b1dc85354f0d1249a2b170f163b206a7dc8e899d826bd89de40202a3a1e0e856269a044c49af609938322b064fe35044974fb2b8939124488bdbc86a7706597b10accc3bc98ade45478b28eb0cc75962c8a77113b0d0b0aa13bb9d8ee0a0d5dc74a33b8938b26815c593a78ecd50401505ec031ee8ca34d9040f62560285d350e9043403093460a07974a33b819a95a787703106c420d587b15a0ae8567703354d17083260e826569e1044c3a9a0740e620395bc81319c0ef2824e02c64b8cc1dcbb38641db38d432f2195dc9230ddc16760654c761d8ac32eef23a134f22d134f2a6821e45ca603c641f98712297779151d231a2354d06a47020ecf6ab174062e9a0a09b46f62687b6511c0bb9789a26892151a869d962190682a1e811946b034d231d09a312a878b14d7b0d4aa3d829d8057b0d4209ad59363d9aae87b35034d1763131241543c64150cc324dcb87868c30d8c34596892aa328ac543c364c8900cd71af0c5461c4aa8791897208781e3611803554f87958b9884bcd90a19770d0aa19771dc074a361545a060cbb918ee030981e1d1b11e0f0330c5d4b879680f035523174d01a161d0343a62136490ae1868c98601d280ce1c48a918453112e62ce054c474c90b4971589231779017d))
(br 137
(br 93
(k 8 14 0x1dc064482cfc518ea481d891b04ad658946d60881a673f81d949d03af711c45f4b8f59c0f025893a2b25c071e7f3d2488203904f6047c15865c40302cfc931617037360ca49043441018818f07a5630ba9fa50d73e490d1752ece19c36e21706c6778b8868c80af989e15858f6bdc45fa528c5d4bd88b8d61f14638cbb28e2bfe228d2eca5f2b2486bf82938162ea5f640d310074a4b8a80625c3454c4b30db0c84740fc146c4d9270c0ae18146c3464c9294b10d8ac48ee4906455925292e191589c32305a92295c49392338923a055c4641f832362a47120fd9c3881a6c642c24a6c64145c810d80a1ec0c58159725f65c40d85c1b0d711907e22834f5c49781104061b40d288a0d0ceb19d0c92e0fd86b881a191b1523277d)
(k 9 13 0xee519dd2e92649b8e832772989276fa125145224bb84e293901e1d450143a532e1240ed8b89d86a19057d1f0fe567d1c86ad61a83a7f0ca99f9127d2fc3a0b86a4efe563ec28febe08474c1114acd45195bf84e8915b280ffcacd5f65c37305f464144b8854c9727810b08a29970dd22771d1ac5a3702d2929bb86b533d2f053036b1d07a8f0339ce6304e7b756e2163b72e9211614322c5c484325c4dc340c96bb8e8abe918a10840da335204af17074106a22a741d422e0a8d4518ba48e9d90205325ce01c8fe7451482a0504050d4a40c8826a0a4e7236c1c2988d04b42d0382978f80713e4f83c092807814d7b0519ec73433e39a841e049c4f8281905270621e28c14d431108e8654c053b0d13a0e191288b12f88333a7606ad6a6253f074322d0ca9a039886494bc3b17c0e9a3101c072ea686aa319a11147b4d189463312138c429d18ccf81cc1ec403b2974d49c713b9d05170b11))
(k 9 14 0x19265018b6557f1c466a4c8e0e375b40a0858b9724a72621104970caaa2b9213421c9356b0f1d0498b9dd347482ae02642820981e2b21010842aa78e43c5c0720256262cc721e03ac4ac855c278c3551d9d11c4e898e9083b8ea68dd5cec141dc02ae560ae022605039cd0089a087813056261eee173b05e2213105ddec7c0109713009c8b8ee010c9664b80ce46e42ae05e42ae3a0bcb30504c3f0145e27a6422d8ee019913366390527572b0ab3a1aac413614d44bb2d8aac980a995564c51b28aa6b3a3a0c84d4e8e8292600e15355444770060e24c5d5477054d573b0b0dc1799a7c2c224546e1e020f67e163d9b8f69f2f0707b370a39f712f07230550b01e0b85377b04d995564c2c5cec329c83901cac4c1304ce4a11b170fe1e15838e415a389b2bd81e7b17c04dc7b0787ba5039581e2e1891c6e4d06e0e7f2b652f050221e118e4ca0b62e650793131345f013702b359f0cc399f110fc8e1711c4c1c3304c1cab1981cbe4d37657b4175)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch120 : ClosedState 0 238 (0x251004080000000000000000000000000, 0xa283a000000000000000000000000000) :=
(br 107
(br 140
(k 8 12 0x14d4cb04c74430780802162a1b88e021cc34033601eab1a4d8542d0a9a86a58260500876550ba38502c1a5317e160d09aabd403d563416479946a1ccdd1bba1a9614a6a961b852134bf5415d004864691c6c0dc28329b8d86cd80dc1f21a2185df886428d9fa58c8470b1b8370d052840a2841d73d12851cdc430e8aa49834ecb42c1b087a6aa230115016b986854dc2d2188e4603372e0b51c238b4ec1b31053441647151044102c78552c18a18de034623632e21323889a71bc03e6fc73230d2381a63ea132d0622b2d06bd9d12981a7318969186444ec81a31a7132f9b09)
(br 143
(k 9 14 0x238572c069fa9cb40d0c8ac8e17ee61a399881a1703d7ee6565b3623832439501b360266a1a837e11c540ac5cc48f0d09cb0c42fdf86873451ccac1fafe2c34730b98848565f8691e3533412d050863f6f02a35bf0ee54b4196c832554317c12e60a46b7e67360c8d4731f819b90d4537e665a8e160281631433986232c4c345c291aae431cb330356b0d0586a1318e58629505dc8820642c540ca1cdb79f8097332d2a2e4a835d58d6cc2e1a1a859f86a1aca8354105dc86a1aa08f5350bbf332d4b154560b6fc345526c341e1175c1e376fc344c6f0fd4edd2d23ab1b22d538a9a46e9686af82a9b970163212f7edeaa25dbd150c028782d0f01573d747208c38b0280a15cb01e61edc588c765a1a1a865352d0bbf2955e189043c3f284d42ee4ccdc050ac1a0ac34cc0b8ccc45f1b2be5a190abd917130d059b29c2e1892a0986af81b1e0a05a13730d0bee6098695cd849780b1508d0d97234166736258a30b151b20b2c86cd856552280683e5cc2e1ebe1957c4b32859053212c545f1882e6d9602e6c2a05650f332d0340a86a8c655f0565dcc4702ae61a0a98904cc8c069882c2b9b03416961882d360682d2ccc649b0a8168a3982d542acd88a5515314301)
(k 9 15 0x6ea9cdc962f7319898238d9b8048c098dc54334b1d0172d09875946a06acbea04d4ce60f0d46ead2e0405c6e0bcdb382f17138b0bc15010dc179b2d0cc2e2d1789878deb30045f8661c0918011b8786e152a918961b92ccb050f2d0dc120cc552c746c1d3382fb03b87726602a963a65874f30fb9170963a367662198150d1b0361a46588997b868d855f74f8461b4f9bc25cc0d02ff378a8d9987809b1398cc07874cee4ec7886ae45e1992c15091d13e12462c41a1225a6cccaa17cf878b8135f02ec4bf33592b025d7c14024b0fc2d550c5396882962380d67065b9330cc36fcb42c470aa33b92fc34b41405a5802ee4cc540d09471d3b12c08cb9058e99a58c3334b97c16022a1182c12048ea38168bf645c450979a2e860a29c65172d0bc172d670bc024608cb4028736632a0043b6729c6c2b32998a8ca2b3381247034fc6c673602aab0d1b0341d86f7c54cd2c4712ccc25989728e03a2a6616df859d8048066c1a854752c340e8aa6c128e372a2586e959b054c132cd81b3f4b3102d693536401378a7727e2a17fd62eb49691265019b0b4319)))
(br 102
(br 143
(k 9 15 0xfd4a6b160f116263b5385a0ec2cd4277ec22fcf4260f27014266f1bc854b089688b2d0106a138b0265a760087f985a135b1708c3b0f42301196fe54b49f16825d5c59e8224b61137300b0727118290b84cc80e03b98021e0791cf85a45df82d8bb30ec1e2e1a620de2d014f54dcc01dcc8c042f8a60ee6b2068043b070ec1d83cb434245d341305cd40b0094669731385d7c0fc6a965786e1e0fdab29c6abe0784c0788e2616ca0282cd68e7c0988c1f3e0d027a2be3981a7b4e1f8a55696120fcd412d993e01270045fbc7309c6573992bc1657995ce7e8c590b43b612925848395826071c4ac57838ac043286829af05834c732308653b2d00878a50d0f4290b2b3519456350702d72611282dd183594f43f0561a7a6a271607a261a6907a130ba315e1484c2d1f4296118470b135f2941e5783c1a0b2b351946a4b04e71af059583f39d39946b0a8f079f0ac0d3b0fc0547b904d320f02207654a84efcb43f1d928ca328791e0e022e098fc8e028086a158386e4713615933)
(k 9 14 0x93059a81e24e2cf40f24e2d844c3505817dce05844d64c5048523d0b1b8461d24d72398cd844d64ec23efd72261b02c89110285f04c09329f333724c2e02ff812d1cb089878be09198090f1962d1393173b310693304c537e01f349c2c1b9ba97be04c5c343b0b2c4170b137a729091941a6604d867c3cc41304c6a070b03c76330dc131b87827133885cfb281e024a03807cb5c80d3361130e77258b09b81d23df81dbf23b08020384c024761270b592b08c4a530a6160d80e09734087949b28108d0c04010484a0e044241dc48941e4c1d97256ba168941c3f25846169d8884898b822070933bbf01402a39ddc899621b087725c8d9d88cdcb108f727616b29a0d804059a84c930496826091d04c1b1d593b046e63b00a079f25330122e0a4022e8b96802049745e948c11df86c8e1d3b4d002172722417930a4240f9f2327c1484d88121cb0d3e1684878b868079f333195))
(br 97
(k 9 15 0x6e362304c25dcd97154c5c8bc4c5c0cc4c1637652c447730583638b1584dd64ec0982c6e090cc12220493e66961e05c4433048992e0a848cc2c6e76622fc2c0662a09b9012330d37059d833151942a0e02c9f734504c5c4b059484879881e0c43c299c4760e330b6500928048551d846e3085ac95866318ccdc46066263705a29d80e04462338587b280494cb389720f31088256505d65b93f0b431906c1b19085371b118380e2d0981b0f370651cc54343fe431d858bca407194ba070488823c51cc77467aae86b112e44a291509130ba091103978b86504a5565a328c54440432c8d8a6e378ec2c7301cacbd653419835039422a094708aca2225896121a36321cc4b08aea5d5402434a40250815088085e25546c0d044d18a825cd1c17a3964022ab29122a22469a628249f04b9808b29785204973122b8608854e43c1122454150904c11150f23310545d0c802175505d1444450b00ece450f48c2e628601cc49f054221eaa3328512090241789111b253ac0696858bfeb12899e206849486a071cc5402ce62a674211d123675a85127b8a0576447089822ae6128a098055d19df80d091b593b95)
(br 92
(br 135
(k 7 10 0x39c98b60542c659684c45cd44cc9512a366a05bf855b9b0898230999a88ba099445c6111999d868e6034ec2405168131b8891aea6819869a91a2a468fecb3093898e6333700763730b8070bbfc683fb88b86a13330d511cc008fd740e4e17ea2523f1847e2d35330b2b)
(br 93
(k 7 12 0x5aa84ab9a88691e2b0fea21b3e1185c890aa229a86ba188621e12ca8dd08cc8525619444161ea218a54a24666218224e147ac951110c2c3341686ca2882dac432907cdf8864a9449cfc2895803e67cc43ccc642d235962d00f9312342c959444a546e3c288564e28a54938d31cb1507)
(k 9 16 0xec250f516b0444c930fe56a2953f1d6b9128989a2518ca9c80993c08c40b0662607312b17e1882cfd0c643b01cc4bf1f8cca8433181f37e0981dcc63034140e7e32cc2e2059d84c13050d41c069ab199a88c227027ab35810c8620b0d41f23f4304d420709c1a03859585fe5985ac61130ccd43d467c0d556041301e26560783b18c5a1e261b2662048c55d038244c0a8481e4d344d0661e632a0980919878ec068c4eefdac0d4687626c62180955e589828225a2691a5647854c41d445f3403c36ac39a68157331072e97e21ae843374a81a374a9f8d8c8931cd45541aa88688555159021fa044cfe1b565d132622b0702a0d2b0852d0981dcc732b2d83544cc0b10d2a1b83e43709a54443d0bbf10ca2953f16c62663316058c4810d1bc4e0b0661e62320c834623308c0b072ad54665586b995e7f0587fab0d2b519f2342232c071b6b0cc0f13262fcb93f1cf58b44a262ad54350766b561a0fe57573e234ac620e264c4cd442ac22aa2886c29740e3395176502a1306ac6070545a6113cd034058d10c66190645444dc3c4d0c8324e431d86b03b08194319a04b43c2c05aa85a350d0b41395d0cf8de054ac9c6415938c42212054c40ab9a6812560e098ac764f8760f17046ff2c06844034ee2c2efcb48f117ba1a142cb16167a04c0f16058173e1ec266a21a98c0e1b01c034649c6cfc06627a1050662e2a0a83e6e58de1985e34191982444511d85968323302832330b3d9529)))
(br 87
(k 9 16 0x56268ad4c4e3b2fc2e4301759473bb909c094d2180911bf081450ac5cec2b59b9cb10c7615ac9021e5a02e721e4a000966e5346d0c048ca1a620ca188131250f0c4252b0681a8a06d342e5cc66267f0d593b370322b0ac5d34550c8a6564a15ac9782e39831071701ccc9c05444622f7205434152705c076b3108df845732fcccdc330b82f962184cd77e5a0b9282204486bfa60866f3611cb0114be6ec81a277f650101ad627d546b0d027b2b90be5864b81c12d68ae61328a22130c48ad66634ccb1a06a3465311323734d90078f6534ccabf1b8617d1a8a5526cfe1a04e6c1207316b172f154b20696407ec1b7e0252f7e1e2fcb475b29ebfa2b980dbf1281e07b9a297eb2661fcd32a8cc620dbf4703107cd0c68e27960446669a28666234dac261b7e5a19954945cec06e6946092fc367c5f0c8085f9b0b417a287831a34d898485e0e5185428cb25e2f90988e2f655f28c1dfdccaf0c77e010f0e61fdf898687e329e82a5f017f271fc168045efebe0682f8d7f9f0d42d65bf8bc1c070981e18836fcb4132683cbc245c4cd987315d70022a1e098e6f79b0d332b5105f08a198a9a2e1e81c86df8c9649c5f114662212ec9ae020cc8a25314e704594c45f64bc0881d2e03e280f3e620093862bf0c6e407c81155188b80a18865f8049c45330620e038cc445d47340889e8412044175f43010c494e43c0f7145f9f55044cd0cb9a237233714121a3202f8aaa9a252c8d85106e6972758d9b25a06f14a39a08834a27a8a0cc1c1b7f1cc368e0d914660d2d593b95)
(k 9 16 0x1906434a8dcd7d45fc17968388c43ccc51191501f12154e6bea22f7f0109439864662a620ff3ee607834cd44730d8cd64dc2cb9b641441ccbd444a26ff4607aa209b0bfafcf9741a67d445f87b388b0aa8938c82527d447a9aacb4832188782503d479c6b1609ac8a998589a2502e7319a88a24b1a12938c41386616a23132c51189787e419531444e0782e34e24689c621785cf8713102c9c0497bc2f0585e1f90f45ea63782c44a8989684e310b42c968c310cd7d1a4682d471246962f50b35150701e6684a27262f8610f330ca888a5995110a216ca9483f96a885b2ab214454174a8d8a2c39a0e0a81c950cd028a49ac9685836291445a1b450fe1a0dc983886b0a8ac9b8be114349b125197c0d0cd1464850f57d344c06916244d130e6aa451cc357c3247834cd4408dcc51334517466b32a01711891507f4593115445f953d045512686645951114495451452b16625a0e03ae40761064072b1546267158561b7e1541aa22b730c256036fd444a665a3657cbf191465c2b2fc0d2d8ca8999e80e4a8237f722a87f55144322b728e4a83433032672a81b901c21446e473bf33512d2541a4b92efe5f864cd44f51408df81a2b610ffa2308aa381a5c9596622b98cd447319ca8e62c4ba9a2bbf40c996ac858310cc2c6433510f41919988680719a881eafccd442c737f06a286619959625d0da690a351844cab7f0d5937653b))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch131 : ClosedState 0 238 (0x251004000000000000000000000000000, 0xa283a080000000000000000000000000) :=
(br 107
(br 97
(br 108
(k 7 11 0x150b11c3419a440a998d868660b2ac121b0162a661a42b202c1203218121800c6f0d1c350a8584481b786a150b4319192108ec2c16859b9a83261e4a2416036ac1b218c9b8a82c8d908ec5d10c2514530b81236562546c8632920ec42ce2554cba29887cc14e57c59c64518d75c1b212b224950aa986a1b59450379)
(br 98
(k 8 13 0xa7b1d108486722242b59d1470645631058621915a38950ad64fc27a2218f2034e2a0426219c311c310a5e5ac6c7902c650c0db584d067a417316b17e897956599259472dd10862a10d37442b0a535e40646e64b30b81e3656634e06165021a06c650215aca382b0aac4841995224b20d85746021af20688c01f4e561a4a9fd8963020680c0d811b084065186ce507d8958b98862794349017310f0d6f2a600c2a9a1e41b0242190810f230e45cc7b43b04729154d00c64170198e189a0047292150d00712293107eb24a936242d297912b121685a2a5201aca38d84d0cbc8362331434b)
(k 9 16 0x21e48e29529298de3b8dd2a1a06bcac81a31036064b796b134421bc374a1496bca5406fad34bf05aca36f219ac485651c3282e969a58859731b1a9d892c10fd7e6703cb2363c8b958363282cee770b462346a960ed2e16ac79224ec3b10ac8e63b194a42c68a9f4ce66f2e2fc21c30b08e366184bf76f8d90ac8df6181eb9b13b12dbe36626628d1a92c128c33935e4370a2d99b28f2059e4367e1899a58c88615ac81b39a6866b21a06c9759219b886191550a9a0a535cc0f44c300c3c772696242e225d3433122c43e54c44b1cc730d1cd34ee0a5352e1432068e69b2e4a94a9a4a936143206f2193866b884a53426c284d8506c0d2e52f25c885126b9e442527606ca654036e69b0a1cc34a14d970183b2133594723152e45e17a680f312109a2a13442b28e1d94617b596233150f0845c8662463983fb10ecccc40f1094e043b1790233215905ea60d484335381bf0842f4d084c45c344c14e33c31b0d12e1e21811dc44e18a80ca5c3c5403c346c2eef1a00c2b868e9a43034864a8b8368b08486955502fb22bca064d944d1a49dc194b92a662a11934429503c3032358abb21cc4d1a4946ee196951711f7832171548e8c0c1b6b889230bb5912728d150f3105472248b80621bbe48624b02385c96cbb803310cb65270c0d85c869242915dc19096470a0ca5d145625e40d8ccac7903102422b770360696018a74d1512a5a135cd622af246205dc2d491342b42d1a5c1b33150d5901)))
(br 79
(k 9 16 0x6a2d033d6213acb42c334b11896379b8b49b2f0a86e0d52f2c0a9b90823c781ddf8851c552c470777e2a165a208928f054d9799a8815230c84219390c4a2a10c862230ccd978234d0c48a0d510790d3b0bf0d3b10a68c43123b1084239091c0968480b1908209104dc1643020b434179b8422d0b335169156692d05b1e7e23cb46a0a0845fa1986646199a8a86606a7c47330196855198a9aa899621234b44d2c09a8820898d546fc1aa8b7b18420f6623bcb378868420a682af21622af24d6f2841547212307242262484c7923cd84720a88462b7926c233f2117e83f8f0991e07465a122641e51c7828a32d770eea2d2208426203d1e634224968237908c5a9a319b09066820bfc8b7b0d0121a2e825053432869060477049889978b86a0ccd4388b4fc652c3714c47a114cb44d0474d5503198f26f988c8aa5919023731b48414d0722e62134621f423c8ec4ad283439108ba684d4101a4117310f0c664b43ca98793f150f225a68ec551c18934f3ea5a46137d61a3110a9a0d01a7f2af24d8540a8e321236105340c63cb46e2a8b479188aa59188a531ecc7960552cc60592cfc1537054c7960652c5563956f1dc77310a77e1cd4e542c554f86406965aa202a16014071ef28a04bcb7905b1216f69a0192c957900d3616322287b7912d05347b3786cc45c410fc544a9884b4d411351212d3655e4b48c4a9fb2c05a280345379896a88486f091ec09510b1041702318241454efc9b328eb17c946fc773f6f0b196943)
(br 139
(k 9 15 0x10479209182f85a28854b05b7e31994fc2d543ca586e2d194fc2c6544370f28a0dceef232c6214be8a1f8e45deb07eca5d2d190b6912cc620a686e0aa5918ce5503c5d33bc8ce3bc9858c8648b6c539afcaaa88a2a8aa39c90e416549a622e2a8820abcec9648c0441016f6748f71ef21711a292a7b0780a234a8c6051cbdcc8468a62196f7323dae8de1f815e416489e416770a0a65d9b345064402469a0792a0b5d2d8c63911444c9a6bc9360a9fa4445011c85c28c8483731bd83731b7a546300bca280f0101e6e1cb1b786e1b8e58c0e64c8b9202f232d200904856f1bc012329b9847ccbd988777903cc43280858620b7b1323f0b53190c43d9664b6f3f6306f3fbf172a66f950b016b6398c45c05540532cdec602a633f6f0b19a698670cc4458ba4de40f1de7e15930b014551030028540c2c2a81854dd44228c40198cdc88c616062065a911144931cb05091541728af845510b0a28af26082e2a60cd80a156512ace4503310197)
(k 9 16 0x981aa3a88422696145a58c5e6c84c10b3e183126c98632a1e254b426a21566c2a3c8aa068a98b385e0bcc43cb65c040b8cd2c410f2726ed22c92ace2689a820b988786232109340a9905617310f11cf21141e6279b91909041813c96484592b1e465a40c031492d050912a3ce181a4d1acc43cb25a032e1986419690ce19c30d2392d0c89a31d90f073a50f5901e592d97018d1b1e4f60c9a4472a590120b1908e125a1180a88624d07b4d188ac24b4ce0c49a122880918a216848a2c61bc02a21633463485a058ee0b0119518d0a216188b4189366c8c24590c544065c2b00b35935e4652c4b2308e4a8c85b48c61dcac055e5dd2a3215a68f11aeac32f2264ccac352c11cafac3bccd2ca31986594b42d44d4269e54c210507b472d09a88214d11d442310bc8425131ed0d923168089a1263a312cc66c9440634518483c8ad18313cb3c680cb80843544140d1081a9a4288de41bde434560ac34cd452c20a6996a2c66a2e1c85c6304bd8016700087fd34f22e95230e4f69519890849a794c812f6268120d199505014963c8469a19095309a239e4842421690d66406a682b06fa81501657923591b3f))))
(br 99
(br 108
(k 9 13 0xa23724c7f513d8b06b024aa78641dc0245274f0666a01e666a9eb25602c7a2549c16531677222180b959f87286de3b8b26e360fc9e440ca183f95866cc86a2248566a0acd4ba0945008326c95bb939ebc8861304956a37710c433fee9dcf427e68a22c9599851330a4513d1449e9f772ba304f408af9c4eacd5040f50de41387aa2f3163cd28f2722c81ea089a899876430ec3bcc93bcc080781e4f223706a821a8f49c4d3c171dc9de41e898ee6aa206e441b0f09848bd7dc674a2453c37610dcc9aac9589528938f23cc58f2728a2da8ca33511e3c14664af45dc4704c5d95289381b146347a4e35bac6e86f20232060dd3d2a790133945148c8293b0cc26b2560955d4f0d198333cac9584f0dca90c65244f244912087ac8652a11464592b79031d)
(br 133
(k 8 13 0xc482278e8821b8eac8962c8ba1e8b23d938b130ba6a16824e25dfc3a0b226371dd103a261dcf42e2c25bbaa9d85910c0c6c59278e42194aaa58e6330354b024f21a0877553b7b04c5e0bbd82e1a8f62cf64882ca3588f44cc49c00fc46700616ab460d77123167b293b0160e09dec4c0952802e94cd3346263de8c1c0c0589f97220f64f220b3f03301c593e449123922174a13c49c5b149e47444cd44f1bc366e3ab25610c04199542c1a520674a6a29564991de94d477058980b8b07032b02e5633068267f553b28c7a7f13c7e3b350063d130387a3b353302719834a40d3d8b3104c0e0300efe7a0ccf40b3f27c0d3313352b4151)
(br 98
(k 8 15 0x135640119144f213171027928a282b3c8c66433461584d64130c809381fa44ad6419014f0c42b5906e01d90f0737201191b0369a4c988e46f059d28f790b945144510aba3b4d590ba32189b2f3ce478e90b3f8b014304f104317917052f04e1b79010148e0591c0c960d8e451cb4880a5e1f423c80aba1fa599601510ba4b0d23a78050d1b1926c4903259044c18a88f24132d42971624828381c81859041ca05ec32018071e8af20367e3900bc8b88266a5897963c80a8a1948a2791883c9c814165206252792f00ec8782ea6914620606cc41405c76ba9a488a40662148018f03457943970160d7902716053b1343b130381a332a0142c820c8398f4579430ac0395828028cd980e192721bc80da741513d)
(br 93
(k 9 13 0x3c8e83aee0ea582e079e5440c219467c662881a080581a5874430349c271b7927c662881a0b883a0ea482e5103450649e5902e81bc8ca18f22e1e464662b511049613d2474340c8d8369e0c8c50c074646c248ea789e07c094e3f40bc938681d4f188078e98958fe2b19c863b80c74c5e45c2084e1393c4c86061e0649c86f2a3cfee0581e0c85a183a124753c1044d2a9e20c087af24e1a10427a690c0c491d131791a139f85652f22e0987e0649e3401939e849818c80b1e81a2a1bc84793e58fc272781e34194301c86529621886520181cee7a82a316099fcba33104159132a9e3aee4b1e49a279e4130eac9589e53a3c2902c5fa1e4e209ea881d281905c162713218182628a188f1302c1707a8a181a582604925c48798a180d1b2240d494f951d55)
(k 9 14 0x2c95a4c2c93905ec1aa0962637e0055d4d410e40c4f1dd3476e44d2f0144b165048191271125941172564b03c5683962084528c67164e592b914f136354f3d46a9613c95bfcb4891e15a797a094877270813527413d05c73198ef7e5c8b9d996912482b239072c2c95c89a8f53c74341e49c2cbc8b90cfc451585666138c81c262a9150ca443016352b28c6a434110c5602a2bc9fdc837430f31e21cb80e3441032355547a591ca40ba682c55234272c85cd4ad2c3da6834072b41041259a86916560385625869a8b88a86f27ede2343bd29aa8c76061d84c069a9f8761a95df84f4718dc8291a1da381e593b8183b8f10cfc265297963c9364113cf2320cc8f0d4f13292f02c1389bb80b28dfc9c14730340545c30cc0377b33b04c518ccb313959acf819899a94826ee823f89f3b958ee1b66739dc0645430ee7f2b104327f0d0fca5034527793d51)))))
(br 105
(br 131
(k 9 14 0x218842409a786427e489c1686020c432034aa5f174f111144f0c50e5c4d32c5e6245110909c7f4f00498cb8445d0c041390c468f53cbc4417138267f4f1550c04088f53c3243095d0509c8609c649eca0253c840d2e82198a344c0c0172c4a1e188cd035543111709c168d00f31174304e324311024214984574f4052c430353c063d02e62109e84826272790c27869e80827808790c27278666a0ba18284f2110c5d199a8bc5c4c4504062452f0f110b4fe0234832970906a1a068c888193fc6809388a00a62022e0882c190169430190d110648a2109064860693809ebc88a1241416ca6193cf242224c4190c45c424481e929e1a262789e33211da3279279144f210d124496b1244c2e8ce84332e80d24145c4403cc45c3ca1886449720a2e6202a7a28790d03f0d054f0c45c84244f228098861716ca04d4c165d079e5144232d22442523425c30bbc82e86d601a9209a7130f06433251e40f311705417311748d0f0d20a7c482a1105c1789492bcaf1714697170d6505011d)
(k 8 12 0x943c8112bd8132b12a04840900bc89e7b0947f017909f310f3c8ac845c04c043cf6294ac84093986e041100812016b3d822cb108045de4344d128f25206442f214885345290928e85614a566a2f21610d2ca451e4a400c6a2f4121617b0220180bc8049091a11065d9712901790d05d0c88bcb48354b06a4282328099f8a5133321350431a35032b61270b041297b00c037945003113cbda6805818781481888d8524b004532923c930b45037919000e2aa89808928280f25137b114148198822189140c268d8286281290901e06f355e0a248249faf29310179170260221e526e32058e8031914c2e8a114440216f2d26143))
(br 101
(br 131
(k 9 14 0x669ec4405f2e8c0d0345c5fa0362c02069545e340104cba7811114f612622ca88023645a1a120b435453ca4291e8125f83c322202e1e19118d1ea7ae8074d188a21e0cc12024368c4c518d4f05a6219a881184a693e4581424c4a11684d445c2309a8403d169a45b9868cd44313645a130d094f2908c424f05246221488424098273ee6a27a820c445125ec3c440d0c824210c808492d03ca123111342d2080a45a13111848b948322311442050644652127af20585c4f86a08820b93e1acaee05cc4651943cba1a924891c24a993c34491e3ca8e2e2c84f8d4128d944c067ad942c278b82e492d0335327f5855f11765051104c4f410344f1949114452353c6445a408c2ef20e3d0846b0f1054c4f5913043d20849eba920845c925a0bb5828f20ba3904314929091d)
(k 9 17 0x82810e8f2328e88812a0819c9793d094fe0c888eb484f8ccf4ac4100e564fc08e90b08d2617b017e35fc2c0699866c24f133d1542ff66866072fe18be7f00cb81a068b821130b8320d0362c33211545e34453c4c999ac550c8cc190d4f1ccf311374c41a2e520483c39bd8ef1a9e049e958288a0d0365c22bf819195fe342cf408c5a1b860688a0882436646186878b94bc8664f0349a33034a34699b086602434078d4d4f130660d279680f170660d0f4f130e62609958078589998994d0141e56056a503fee7160f130d4f00f3c869dc0a5a07898bd18663b81a0f4f2d05c2b06a789c680799d08661981e739ce64345c0286bd968f64786523f816e21940aff1a035942982b0d8b65330563286b980d6533610cc562accb161a9e267a82a20cc091bf320f39d186898a20b8b4a3130d050a20f39974121a2899b087f048681aa279970c2130d349624f910b428af826849445c094f0d0a22e7b110f050461a03c2d0d51158116523177902ea2068ad3c04544cc57421b8445088a9918094d01a1ea22c604173994666a26895b0804c5868689586d1a789a09489e185940a42049581189082420901642d252e209a2b094728cf24d11148249584828b842690172b0d08446158bbc84b580919866c242124220921b1104410f39806a499908469a01a6682770664f0d492c42e4f092ba3131d59))
(br 131
(br 98
(k 9 13 0x59004b2d639948162902c0a5894f9852b1a50293f8b3c94e149f8dac908d320df86c1504eac138b7330cb1f32106d64ec1682a36b20a80811411e898974928c441423906ac92398368e2a3b43c3646529e0b8521486a7815258681ab2763c84d1235a2404005e4ba2e0b81ad636b20040e068abc82a9652469a2cde4463c8d8a61b1e48c711f8ba0f4f0d29036f21f81e9e1a021da1aba1e652050d1b21192c4054043c010bc48a724d885a010f29230925227908022108e980f6b448a52c055391222821a620b3a28e0f41b2790f4829a439f487ea1d10321ea7868d1057903d733b0c90c2f04540e1e41aba920870ae65d1bf0b46239721705e247e0b4202a48880a6b014b479691ac443f0141b1ea3c48473c8d8f4425780b580253d205c86f21e4430f9931490345)
(br 108
(k 7 11 0x44884ab2e9d8521a899253c1b06d644280c562479212180ae2c29748924819d8c50684d64529e8a0544f490d13c0859c544a760078712291b4730d122281844a1a480c05e44f08a92d61311624441f9a843eb509e45fb39d8a84245110b19)
(br 93
(k 9 16 0x960353c9f1777248791e43525ac1500d771548a793e27a48982257a352c0c8cd2c7fe1886279230643525ac3c06908c50d4f05c494512c46248690935ac398a89ac813650c432965188cf2198320f90aacb461a92521e42afe20807d20c80d95dc4f006622e0d8cc2e32a786a4828325919c664a0aa62660a52a88d18552e9a31732944bb98abc9183217445540a84496e6168d62af24686064ab862a9347fa59044b9792c9f8f225aa8224b8aa6b98b2663608d3427c3e8cc42525c3303a5c3c0d79311550f0c11128e66239bc8222280e62f286d605535645c4b92c224686786431573066224112e2e620f165110c5068c629be4992cc8c6868780d652494e22ba2085c0ac68458a590d187be3b70c34152a81a0b8bd6069658a0f91022411feba41115b91b4f89)
(k 9 15 0xe1646d1c312381bd903565e4a4730346c42124965a0bac836a6f2d60a49eee4b084f23b0b04f97d302dcc6a3b8bf3b0b650652fc432bb92cd60ffdd60a1d876e6178a076e64f4513c5c0d9d81e528da7acc4912050cc322d8c65f04b11980f2782cbb29128d4b490c453790734d06bcac8165cd1c3d109880e3d0cbcd085973165e4efd65206c5c238d8c51fe9d83fd793443d147313cecf2034f30a36b312462a09ee68e410050ae589f55250f310b28e2585489148522a76359622a1e6206a9b4a26a9a09186a2c8b29e5f85c9e279af8f588b3b98cf841cb0a6ca413d8905c31164ecccab5181e669e921a260d8844f10aa9142103c42b2660d8ec9e24426893b0b3129e821045962b99d88965225053e144513c843b109129eb2ba37cec0d93e244b495933124ee10ae8ee961e4551b22d3fb47927f8b28c8695e2cc884259491941e21864ee215313c66b1591313d62079880619773145a0d87a289e078dacc49181a31014a11355085b2593582a35042ba8e0b8a1ac3c2e81e3764b20383666228189e215d054913c9a5910c0f3128c6a434fb901a9e328ba3ff4d2c8d8aa3325891711))))
(br 135
(k 9 16 0x44e209fa02611735922113482ac20cd2e2a91018d891165d11b56e6c200841e7610f130261e0222a1a899ad8714dc160b93c5a0ab0873619103d22588224b55855cc9e739cc3d844cc32786c08c48d4351c5ac1a8ac4e28e61ec26e3141e33610b3b02c121304d6246104160d336904c5c06d898a6e1b84c46b9c4878b603d8b5d8a01dcd7e0d5a405f312528d15330f0b61082122360262b0c6c481a1b469b8610f068610f8d0f7416283585226a269e560d8e61b0d01e262e0586c13171cc2e1b0d3b036d61da05861b044360117891acc30d8dec5438937054062fe141f46078d604bf008b90c4c8d340586a26660890216052d216e28d04433026fc2dac5d1581f020dc44cc474f13a51ac08904cc2b08906c44c8c8b024ac7613eab04c5899f8026c44e2e043b330dc711d99e187671029ac6c8d0cc4d3c341b867021b86b885609208352234834dcec2c7151c0d044970d71376b0ec9e27cba6a412797e47b12b03420d58821363020a84411410445f95a09a8768e662604b23b584c5d589ddf958b604d8c084716d2a2c1e8d03fc5fd881495df879d9985b0908361ac1fb5b88d90837730b9d86b1b1662a09068122e761d9be2e024eca44fd187762170db591a2835848d82e39b0c2e1a7637c5c04a3a2476521122a2fd2268c2e068db591a68069d946d6461ac0da40101a423b090ec8ec4690681500869480d03809a634011c57e121ee7ee21a2991b58d8d226848038a8521362de0a9a41236149ad1a01e3624490481ec4891b01172b79)
(br 139
(k 7 13 0x982cb91145216120444c5c9f85b48aa9109824b90d824021543120a24127618a7dc8044c5c149b82e5d298991a68318911276450d828225ac0a2e62190105c6212c0353291740464531481401f48585d1424194068a32d22c40105cb403914526b0e241726a980226849beb140896ee4d15292379)
(k 9 18 0x1c502429a25314e2448884c73088e2893f7912eaa211543c2179810d0b379129594629190f3024212114322179102424ad2007339f2b00662824148695df93e0981e7216105c4222884b9108945de42906c9eee5f89f721b4503635bf12909b85c895345c0c44b122ea48bbc8eb578f201988ba4908882e291b873588f514cb168945de45fa68c4bf790c406366c9b237020dcf37e1a619861483ec5e4310c46c311280e8f635e2e42121994635588f6fc04ac6e45c459de8cb90b99c8a6a3d4f1622e3649f8a8977082090f2961013623301e07d8dc8b89406bb81a6a629ea789e0bc494c5205dcd1a1622b7e620d79c4a821ec256198c8a6051484286a7bb82b04df8944283c1363722e9a0ba04b1090a40a6628c413529d708d1523b08a355a480d331508e65a3110c48e1363b20c43c078b81ec3460b9a862110440f3109b16b02a46588681120506c42971613d21131b37e3328c32ec8ca5ca31a66f2f62115e52ee633150cc440f5e4b1b91cc221a8a0a8d915bf06a048424198c8a4299722af28a198670242d212c2a37112e6125228e15dc0383ccc066093d7302a660903d887fc04d88d7a33486a2a665f81a690a99c587948338a838ce06ee5606a152b33163020aec42c454ac3ccf9c1580cc3cceb115e7a106e2be765290aa6e628acd4770661fce2b9203c53ced60ba6a6e1dc0f46198a8661a56092dbf16cb133e2833b9036fcacb1094721610b3b))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch153 : ClosedState 0 238 (0x51004800000000000000000000000000, 0x2a283a000000000000000000000000000) :=
(br 137
(br 108
(br 97
(k 8 13 0x324084e45c810b9d8594e813d1745d3b0165a29992ab3916ae8c8890d072df5e2c9685a16563e0343e2d230ec2c0d034ad64dc1681b127a1692a728e1210a108f424ec1694c6f0a0f8a6e612461a037592355c29d2218f70425141e8b424ac53e18a67a4a85a39891f0d6e2649d9b87a3794cb40f9d9b858c8a837211d81b9f10c5a395d0842d1cae84a280fd05d74210b82f3f460b8344212560b86c01388847200ece195e0d10c372b125319490533b10b3872892c886299e9d82a372e90a286a3d618455305c2b120daceb837c344836b26186c5f61e86d177caf0a8b26e42563cc6c351d85c3943c9087e215890dc371512a5a73860b5a249df108722d950f5be16caf88429515531903)
(br 91
(k 9 14 0x132121a0f6fd140480ecc7b07f20dc31edf958a655869141eae9d8722ad7445033d27039af04fe21a0b0e45beaba5784e9f0dab26c2d378f6bcee06566a23cf4cb1ea386a03390731a479e8086e0176cf4ec1504fa996d5cd82a127787b36064f87ad705ae80cd4ad9c2d1dc2a1766fc439164b45fbda238e49b2f14a8b1cd78091215974774d86fa936896700ce4b70c057b6471ce18724fd6177d4512cd580cb4d4530e2560d40a88e200e04e4579dcac370d67c322c723be287133c5856bca64e7a460487b2d55cd816f5479a90a09076233d23ce40206ce0d416816de72731555c282d1ece4d4ab495d0a2233d22c0a2d010b42e233903014233d0518b8f0109454305a3d0b4bd4c45030064914c0a6be2ba12537be770ec8e2d0b2b1bc1a828e5c40a8d4dcdb3d3b0165a390070a7a2f53670e46f17806342d1c8045f863c4565a6a2e02d1c952482ce439010490d0542cefb62982e74f49c1e8e54c8a4d9dc2a07db3839530e402ce1e8518b0105ce5140c55cd956f50de0f9393500f9df02e7201954912be25c8722fbe45035d4319)
(br 85
(k 9 14 0x2b2cc228181a123606914036305fb090598dbefd44358a25a08457465781842be0a822986c053b06c0381510ac2b20cf974771163c0c9d8cd90acfcd918c0a7e4e2fc0859a80b02f6c5e532b18c120298c0d09eb3b27c5f17c24348a106bc161057c121be2058848b18dc477b6560cb033e0098c121b1e4ece01a6ea227c1aa2048bd4c6c1dc43b24f825cc5d032b0726c979b9cc3421168d46fc2b38dd5f11f16121b03862958a021c94c01a071481538f0684939181653800efc281e1816008fc060a0581603053b0ad441f8ee06c62f53b3003ce150dce43f0198c140d5dd8c5ea60bddd446c1f858ee6308424650a85ed8173a4e322e4ec422310a760491b38630080301208282103395d00d1e210901409eb850e512049749c8c37af80263031bd3205b980c254514e50483949156920677631be2149195dc514280a514503010c63bd90546a773f0b1943)
(k 9 13 0xa02a185187b2c90af9f82a0839430ac32050151c721591aee6e361f85d450ca196b185d14c2d951901a19952c9088e053793e5a0acb464168291c845cfc0c9098c0c97c8414193940b1650a0481af2fe5a380a2139270652d2fa2845375d1660a371c8ca18587b0254cac630280a6395298c815865bd1c2d6315e77190101419108b424c60ca3404fc5c11b38ce02ae80999511648d142d3386e2d33fb8532fd64fc09456f863008bec8aef32561080a9509053953f631dcd902944dc04646c1a829360c828492a33866e4191b630ce230c849721b63470464a8851ece338846424e4390af6446658fd1a32024e0498c39029b827230123c390911e0a029cb180528b19be21393708ca228c58b424a3f659a0a139c80a2842090df2a289a2ee6e4a9cb183628b782fb3c5be0f95d0e439c91941499514501194303))))
(br 98
(br 97
(k 8 12 0x2052bd24610a5423a7393d0845a4a9c9122348567451c15aca542d53a6b042d3f0a43b10934634f02064282394b454f628d08c02867e148532c9f908f319950b27e03d113429c108cf4d92c80d38d8a87a134f4431e9d88e608a8cc280d18864422a2d02b6243293f07e8eab002392cec80d590c10d592d11ca4fc546b164b44729031b08447b11ac8f565281c0a58625994c525605f6b3010a4e4011c8de327880f914a5988b829b13b05a363b07c8d646b204e54c346b1c404a62903fb10d592106c7679908861648472ba034500117e508ca67e1ca18c8234301f64bb111c023917319549)
(br 139
(k 8 14 0x848c9b5992c160c915444a87ca48c53a3c4b151f532d02c2d4b0533398dc8a2de13445e9d13679c6c4d4a8a651e72d036309bd62d1089cd905cab2c8f1f02c339882e8b1f02139ec362d09c3626bde58852c144d2292a0b192cc14212689c0a362159c6205a2c0808e3e64c44cc7996168aa22884581115444511604163c3105c46514522592cb95491f09c455102845038197010108bc0828520a515240a08cc40b4a48d9c698ba2c0819c8051bc395395268c88123c17acec058420b3b25416a65a4a82d8c490da04040cc28631e10ce82dc82a24a049d14a3d2ace212d1243610c080852479346c922adcc6b884b6c604e48c148369f8f059882a0318d24008140c2c02cf80205998f45513d)
(br 146
(k 8 13 0x1c52a5100110c69f8b80a512700b7200ae30a9a0090ab93f951b0bc108e5c4a24e06821ed4b016a2054704292720366cbc5c2d1ac8e2a3192a212d5311ce5299c4fc1403391b2911c2a2ea4851474b0e27e16804145e9a178de7f2a0b1f029d3cac282fa70d054a600d3f53630162a02e21ad4cbc8506828562586a8d98056314896a22102b4e534d00a533f0e20a22a9dc81502b8868a6472a3606846249e69679d386b88532314a746c0d51273d)
(k 9 15 0x4b8f43591cfc1b1e828471b18cf5440c7b0b8c647828e46cc4054d25c9528842b2171442b26885646cfc08435ec15c59bc5c02d8e2c7a8db7a896276520ac8aa2590ac77623e03406914560b727602cac6f059031e8a20567166f1d86a89e85e07ec4fc59249660a2f2941a3656036541ec8b160a1b25cbc5cc42b0b88ecb0c63c6c228345ccb178068e365201a347c4526c16564792434f54664b417036270b9f8282e0b9082f2a0b2914a421684e3b228294b02150b0fc7627014c654f43900815a13f02d2a06f4d33420a0c42c0be990c08180a402430206008f80093ae4852a1c4c47631b6c524e0a5c45e561a7b4e0145e1b14e0694950d1bca62e0f9020d3d3b03f9f409e80a811f00c1f9f170f43e1e8fd03a60287d0434c41fb881a364e8821a0a1e87b82a1003ee07024f1e4b82701318421b05014a65a7e0bc5a1a0b4fc2b2f1729042479881657720c456e23b16869ecdb380acb80842530049c2951c5fa7391cf5592d298d9f85a042d64496c09c81b8f470bca6152c42fc30d96cd85a270d8a216c086d1d2ca475a392e81164fcb458c78b4bc2d011f05aa60e4153b4a948812951bf042e2188ad24109c94cbc0d510a4a62759e3c9a239ac722d0e54c348b338621ab12181c319c297109d0340b5a985201a054ce46cc5149561b2881b034a2680d51291501ae206c087e816b531b2524914c73291b114458f268ab530d8139273d23))))
(br 93
(k 9 17 0x1a5c5cc40365c6cac1b0f986018de1b661b3d5103e6ccb868972f1706c2e423887c95971c4815f0e2be3e970d13ebe029c5028f030b42a059717310c7161fb892e031b0a53d5f4b872a5038125c2e0d13e02cbdcb88e2031b1720703b24ece0565c2d108a581579382aa51442f593739cb25a367e05cb4458ee03a50a8e6bc154d96e1815af05f365b623e14a39894a8d8725285472364090e187116e186d448127502ce27e95c422b8872378a4e7a4605456a24298c5a0fdc44542a8c68b81733d1a344ecca8938a261814993ba8989863ba8c68afc3028464e42a88a8d82a59a48ee288a80a8bb89466e347c0a816cc029f8af1502818d8051b950343891ce938c63b8d82b0b215dc1f0db3513d19015020da049c1f24e1472818d8c8ce0a87a0a36620fc64360b4726302374ca8f0a8b72caf1fca8288a191f00b31810c48a0b2e2e02dc9449fc283d0ac48724e363b87abe19c5a0fa4ce72445338e49c0c458b40e5e048c4c85b3e461dc6c10aee0b990393190e69f5f194646f1f054cb2e197162e215331e773bd1e150b93215264290b1e478ae9b781a2a8a1912449f81b591c440a1e48a56b2946f0ebc0c8108792268ad64fc0ceb3710bd190c0d15ac9f8590a95a7c2d0a8c80c6d020a866169c2d0ab2bb819770893f19153241b59034b0322a0a8b806158721531a701a23932d0b41571d9c3057462542a0e4c42a2e364aa18cc48422359491d)
(br 143
(br 73
(k 9 14 0x962380a1ea38588e0b86cc58c0c8f014c65c5314d1a24c3ea67a1581d98038b29a3477a31727c77a308e9623b1818d8a3166de7a1b2b05fa318d8656f3d450f40a6328c7a2598c5e36de1b7e5a1e3661753014c64e318d88f412042c9702d1e06c607a160db1818c72f328a3788a3606caf3d6327c7f5c25906942aee5297c99974f8b3bf1711c0a63270b2b04beb1585a3d6bb312c7a4e378b81b05c365a960f4ee834631cbcc8170b0f86ed60582dab4b4706c71b31b82816a5fa9c58efc34d440834dc114590d17c968f42d811f12c579e8f9394a371dcbc158181b3e963646118141687d4c81050b13f1e1dc3ea63b9181615048f24842f4859320f606163c0d8c01a7d144fa58ee1611e5b3e3ea64f92c3e460f82899228172606c662860433703630f8366f0e27a14d0dbc7c1ea985c4e1b63af10c7a4fbcc1ea6be70a2a96328acbddc18cf53632bb9787a0bb78f817ed18837e6961a3585a6f17158563532bb805cb0148e7a31b78181f5302a5a63930de2a0172df5f1350d4b0b19)
(k 8 13 0x36fcde96521ec165a590b5bcc3231f1bc2970c8c9b46968f8f62318c4616b7a2a19b80145c346f11865dca42f924597684787361a11865dc7cbc350c40d354b18e344b1034a4e168966a2e2585ac63652096410d229a88c7c1b2988c55a5835051f12e94259a88e04341b1193e86621680a4e430f816df90c0d8d14f406a043e5a0f8f48cbe3c55868642fc2e1a32520651c0c1910cdc5a11456760ae5c066a22a1876d9018c9e85817edf0a9645159a8068af0dbc642d2308c323508d0cdc3b056066a598c8a6866d91cdb71233d1f15))
(k 9 14 0x6d35bc1f391d87604e56853fa307e1f2fc9c169dc2a5d5838959fcb9a8364f414970572e6a7e161c57c7197428fb386081785653f0b0de0282c927b823e2145db2290ed2689a2f0a6a052d6e26f1b3f09ae21bc8e299c8bc28fa58c8564b01f531da5c28a629acc42b20cc284d10ac84b216b713f1c50a12e14644717f627615885665d24470a5c47207e6f2e0de5c85646c745186ddc533d0845a530b4a4b92716401ac968b247a5052d6a63616a1838d78ca8635a9939ea58521e9385ab20bf24521e938de429a8bd643d0f4bd4c17bd8f65226834f5b1592d9b1f0dc52170850c292d2996212c1a5a531b5905a148d8192dac00e94a52a2c5bd7e03fcca362159471d0b44e1ac9ca629968d91e86298b4d4ab0bbea5296219b87113435b8d7d2938d6a67a1387aa617e491cb210dec7b2194810deca45f267532d1f411c43618757b2293d06d0c0d9481a06c286a270d8c84e428646c86067e96164dc59219f8527206fc3713706a43ab3910c8e593feb10c087ea9652216c564fcb4490ddc4711cc070aa6115240ced8e5c49cf47c295340cc921a584264b0cdc0b908f4a5c4a301a529529b38e225c28b2214acbd88850ca8ca4772591c845c16c2a19f815d8a541b2e19491ccb29d1cd341a059df4529536140c2c86cb8729511c522e53191b1d1523)))))
(br 131
(br 105
(k 9 14 0xf4011e87c9c8c2702752b38488cf40b1d2108c0048cfc5c14c8cfc0a0048d549c00c04032b85f4e178fe3c259c1f896aa4e467a0b4042f5707e923243cb11723c9d545e463e2580c0661f469207818081a0301a579303c8ccc540594cfc3f019122e92123a621bc7c3a0b89c0402938481209cfc0a06048aa3f0393570021aa59f83f03008e8169f9a85785151540c7c414480973530240304b9939e91a680b1734831b493818961082842160282d350b17006d24e7e348162e06806ae42231d12c4b2b88c54026082c6a4901b48f82aa580c9c09348331545cc48c7468a3454891a92406d23e1e0689c2724ab8274915c0c044b248923a029240c242ac7d240b84e0a16378b44716faaac923e6a2383ede0098c9c0da5746455498035521092086cc140c09206de330a1212448859f8183fbf1f09c47818166bd69105394a6270c4820a7a0ba4e01859f83d090e84e02932602827059041574855c1f07c041f104f41f808023f93ca154c482a6258127a1bc5d3d3f1f00c3e0187d54049c8c108587465d999622908284e0fc65bd8c3a1be3410e48157c8d2701030644e13918555d0c8735555816322a155745d19490558f2d036f1f6943)
(br 101
(k 8 13 0x2e1275310f461a347c9b752d5101de34b5a4023e289e83f23cdba8c81d570ea1e1d4d0c64dbac587a050251c18c362c9b04a38339b752d9907a886300b7875b31d4fc3a318040b161a148143d5111736ea8e323622c34820041709316708e1211c24f4641651c24748414f24d62db30b25a0208e365a06cb5dca42c84810aca3bb8e80d34cd8208498d880087989ca5941571f012520f852d635a0a98097314a8e36a27a0742447458599f84e884d6f134a21a312d0be5a0ceba5a3e3d559b7523)
(br 97
(k 9 12 0x9d5340d2388e16ae39816ae23924240b6905a7a055a51dd4ec0315401cbab8a87e2580d2424ea224091980c3d2425a270c1e7555013114c7715c2ea7150112c6300a18ea9a349d4edcc171f87e76aa808ee4b6318c651de9c053489149122909349d4ec259d95d6434693a8ae090070cea9a458c8d234948331504ba9d81275268060d5759471b00c0b00d651c0ca987e8e1251c16b22394c1b199d94e0d9f83666b21a2a1d81ab20d8967e068c525ac0b01a24ab9faca38481d8a8d42c0b1da3b484b0d032034931025d28d9251c4b8d8367e249986ac8090836432a80d9d9d4553416c6d943f550362a75349d8ea0487a7515730242a0f3a8da69220119442b669015734d1b590d0f46b01fd1b1e8a8364b0906c17216929019d087f47a2a066ac25d424c8804054cd2407f9f9081a39924eb3fb31b59470a4a62c454520cc2e021e05a3d33150422e120cc3c075d24750847a2a6b05405c448884a41ccb43c52588b96273431502e1e0224594154b75553123)
(k 9 15 0x8e119f9041911e057a46a7e0aae1690d442c069d83b05671ac31058281b53063360a7e02a38c84505430a4a621a891848061f9d4ae2343d3493469267a0a9363d937506f595f16664fd44b49b09ccd8d055d62c272882a553d3aa38513aa38b427633f19114de145bcfc459319a4e26864208bfcde8a97510fc4b07ea75f15cd758b431647e3d04e7e1391c273f1eceb38270da3816273f0ee162702a4e8e7a3200a160602d5e4c2709c45a282eaaa2de00fbc96167e86421696caa378151b2ae6938aaa22aa2455270c5465c10aa8b5122885ab236669acb24e1886f3151069556f27433f08217cb5cc3610843ce86a22895e2fa18a8e925b993a43670d62fd21b2aa939e83f28806d34a62833939ed78a8afe515c3ca2bf225922e3980dea44a3cbfa4e675502eb12bfa99cb472aaa242eaa938152ab9a8a18f8a50f4b504962387f16430dd695f1896864a751e7e2e2e864bed2ab36488379a2a988a7199ccf59a19d0cfd7c654715752301))))
(br 135
(br 97
(k 9 16 0x3bab869730353406cb8ba9705e01a70961a5a1362332b9308e75349d8032945e0f336f2b1d4034b92eea1691c2694035980601aeb7aba681fe82b2e2584a685ba70dd2ee60b51ccc12690b4124b0d42a6eea762cc92120a99ab868d803122078dc28aa69ea269d4d2ca34d283b9d0770a9a1261f374dd1156f16cdf1b15d8a560a923021fa06cc75026ac6f2153a367e811796a6a3824c296cd237ccc1b8ab98d9d87e5b214b62f730fc15731b25c13029a1a460a84b12ec48d7b80345d1258d9f897028e1dc968e3b80e040422818cc350b690b62a21c98bc0d4cc2284854b7627e5885b15334928c7e092f29409b18147230b664b8804d2de34859b603fcba8a01ad8035d1b25c09d0917460dac4b62b153349012925e8eae348260171178d217802091b2b2bd394a389595c692387725d2b8d98e215e2d4a8e23978d9f89628d1d2424a38498d05b88a9980907f92e69048dc082a13124041582427562348e2a0149348be9c17c5815370091c474b07f95c8b2ed982f8b11b262f2d0089749258bd1c6cfc690d52c30c5e8e266900a48920b03f951a4a38a99849013484749098117f962179985e475985e45813628e0ff81230d21)
(k 9 14 0xa8215c8a06d286208e70d208d824f44fcd282863782f92d1bc5714434b4d1413f0867e852d8beb92cdbd44542b295bc73158680682d215cb44143131f05d539a4565b363481b2886cd9569715d1015a886cd80d511f8a8362d0b43522d2be53837563786636a281470cb220d9ba65918b41752310465af828b4c9c680d2b26cb85fbf752d1350c0b25c821e1308a5b06e47ba6cc15755d2e864209c7481a39f91e3b80da47cea10c937516d02511f5f09793750a3662f8a33613c33aac47c34b44ba188e7e13a36514baf8a23f477501b0a5b01a13c33aa88f8a9180803424025a068040d37233f144177d66d5c815889b0d0dc34bba6cb45f213c30b4534157231f053869b91824c346c4d133eaaede5a069344c0d8ace61a571cc0d9694d740d14dce5d348e6c57006d3456573f6f9b0fd1cb42629c15869fcd82b3f472309752f))
(br 105
(k 9 16 0xb2fd96469041726208d892269fb781bd8de0b1bd2c1b0fc0f48a4b79d21606321080f8a8626f03551243105818c855032101082362104b1503d2464423a06f45bf49816228c414360a4167e496f49e5bd8de1b036621e18a682c640d81574840c245c0305f0b2d1f00616320a8008589d54273f1044e0a069a0fca46e2f8f8855b025247e0602c3e2a538fc2405c29542918c9cfc0d34058183f035b1745313c882916848043d2465bc0740c7a2700c2cfc090061d0f19499300c8249024060a058329201adb78196f09d6c4797e6a826e8fcb64e0aba42ae07d340e87d345403090743e10e183e52de0a4549d0100c29210f4073a122aa747d7c37148066f1f154129a62004523d9d268522c6048404a296c7a299d0f4370314a6df801299f8a67b26408fcab1fc791f3a2d80cba9a3e821e85b03156b67a1201808010ac78f81f274040c40b996c25349c8c126de27738184839df86c296f03370b44606e2a4985214ae648b5540c0324aeb78f81f2d0a4151f6f0b24c3627192061242a3f5e0a8ba2e8fa48a62903df00414a34dc02060a8d137030079201491f0f6f037f05bc7c5478aea4c171f83c1f5d6f350b190f416058e8aa1930556196f118f80b2909c5f23c9c8cf426741ce0602aa148f46e01c524dbc5d2b8ae2b81809381729064ba17350b2169)
(k 9 15 0x258a21628848ec1382c355ca0b48b35d09c16418b571168aa20a048522da8869931488b5b512d41233bc2a051d8822082ab83501828ec030285b2e9480ced05a41527c52033109a26155cc09b9b45353a2a37a75a4344be2a01b4b9a88f82a2aa6c2a656f2ad2e620a9b62d695f75214ae69052d2758b01f69c303fb5b3484569099e8d2131f511343fb1364c5f1f752d4123371d44e1889c378c43c0a270309c153175190a71f8826fcaea37904972a864c45d34274e8ee324d3348f3b9f8dc03cee06b63200d2fa64282485034bada6b781e7727d7c0bfc0c7a822709f0cbb9f8066ede8a24d3403d30c8328a668f4df3262a214586be029458682619387e2b85b49a2a8c5858a2271a4452ba8c98d28d1a4552b81e8b4551cb3706e77e72a8d24e229554422a89542cfdbc2704e0b66139f8164593dc88b5b01716d21044f160aae09f41bf13e8a4f160061634a0a2c9a89e81e829457c1ec5938194068aa3161602a2281e58f545be5c842d955bc8206cb65527189053400d5512755f0ea5a82018f49a69408549f2e80cd2aa4f3a2088316208831f3a1cdbc9f16c549c1d47a1f2d8b41450e64e414d27c04cca7cb44ba28a988626f1a43281bbb9aaa89180862135d4d2de055d4d276631bc26865bc63120aba8080585c2481753b02c7eae07eae7503da5bc0f1d46cc4169f9a42c664c0085624151f054c33ab78aa629a46054ae090083c0106f92d39603d5e4dbc3b0b211d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch173 : ClosedState 0 238 (0x51004000000000000000000000000000, 0x2a283a800000000000000000000000000) :=
(br 131
(br 105
(br 137
(k 9 14 0x184f410497127a020082e0bb08c286d62208403451d0f84b2338b08471d064431393d14427a13560252c654f388222789c030fa18087a2e8e8461d218184a28890f918450906a78120108f1a2200a34518480624743e2e0443a1f324045d0c640064c8a9e0d1123a1f14d0c8c6488804891d10c7c5c2303c7414c767e844fa9a183a1f9761314907c211d114279a86421278e868bf1d03f72324308b19af21e58311d2189e32421893e324a2e2218864420ca5c2103270228a214f0ce0ca7a2884f41ea5a18312e46419251703c1727dc8f514432789e2e423a122345c3d4f045af10a787dfc45069120ac6a79460ac682a497f578b8e80f87464c524825145d0c0414278288a0686446422788c04b390b09e85f24808f8453093c3e1e2305a922ea153e0b652287c30c24eef6ae8682e917263446ae914145d3c6444bc138589e221f08424825753c7433884741f1713e161111a12061f2705ec60f99f24013187c9c019a99cfe00cd474153c02414742f925744485125747c49028743e6303c8d5f0103434513c109390c2c2780a01430931819925d0bbe64e2288a0a9e05a18886a150040c318140d0c2e415153c212990c0501e08350505dc8b916884d40b02a1ae8b8e8059a91a2e80cd45c450ba1e684943011f1969)
(br 102
(k 8 14 0x7503375351d1306a3a0e8464302474572187b0b58420e929920f3a8d5844c4421a2866422769c66027a025144a05c341e84a2a781d21a2ab896069d41208d349e61128a6423a262288a6490ae9eb8d583d021d584b1246ca3a128f898c913a24f402d0e4c0c0792846863e0217d341189832ae9195cf50c0f25755b05c09508a1111d310d43aae0b95c57245d43d4884a2a18132b83a13720d43a911308825147f2180a7804ab862570f1705c66024a0987afe00c088071f8aba0884aba185735009561228dac19d09a888e908281e2748d09134f14619b293a0921136107f4f4509e2627b0b2811133f909e81109abb340508992055f011f2f)
(br 97
(br 162
(k 8 14 0x6434b2a78124219864210930c4943031115d3e2a85d8412cfd840357048b1218d4fc9d05111d27f35274610bd088b49086555044ca32048ca2243ee160064c0284908aa5710b0819693a9846902414851c750481f35690b1d4752582e0f85d849a50a5d7aa811808845710b0b58c2011f49154421a8c8aa2105c66841f036914265033426a420a238a0ea469a0455475234300369c304cc20104c4806090882a7b9809df85c16425985c6408ab846022b8ba68014904809452240aca08924061409845944901551569209694f0d)
(k 9 14 0x190446148e28121a9e0fd1c222789908c200c981a9e0a92424d38620626420353c06a7b0822610c4090d1321d9c318421012963209a6868130f9f8570307c5554630846561132e4c23e92620999a3e22a60b8624d2990fac5ff581ad78b9d61118a2836e465196e4053c4323831b127dc8674fa513c220498ab96632df8923484a786908288e1118825aa98c9832a38aa691119154c48c4b05a011711437501a573f348090533464574d17114110a80d5d0c01ab8c41f9d44d172d559315c0ae69942eaac20440d1327d2e0361551d6b91104962572189828266106a2661bf6905406355881b6604ab90ca14f8253ac27e421608822ca08cf87513a9f533a8a616c2aa860975b2aa98029704ba91a68259182ca6753f1d414170542201a5a982a78a7d4c974fba91aa98813a3468f40b835540d22b4e184b71114ca2580aac4811348251443170fe2a6501054f73075234d0ae4f1341202b48b9298413d345404611844b014f738d0463201594029e00454014b12c2534340040c12c4b1a2e00d2d1a022aaa0184a01150508c05173081725284864f9980c9f35854cb2ec2260145c8a120c89fa7358146b44e09968ca725848a7130f8140c0524c425008625719b08caa1259720ca6d7aa89e17308062182e4a19b08fedac0480c66c22600f340fc80c047d242b8d64ebaaad1843551255c0c251d6e465a4668b8868a4f00817552505110f))
(br 92
(k 8 12 0xa84c222a8c5d4ab19b29562684630a1aa818245c2799824219f93aaa06021182719750c5842786866c2112ac3233756505a6112c688d049d72cc24e0487313550f80aea620c24e130fa4832091282888b8249549c5fa2a89d0d1a18486920511062660a84465d4043c2189886222ab08aa138cba809a78681ac203465d46111034260c888a119758b650eade3a9afda139188d110d5d5bc643a8aa23428908c2534130480a229e21b08b8866149812934f06427437509d5b2a9382c0c4f134ea46118922e4f1909c461bc5c642487e406aa86220211985269d18ac29da513c49611e868061221926091854b3a7e3894c4e9205c6406a555274270353c2e32430511215d)
(k 9 14 0x1562ac2f1e115504c431130a483229d250da4c62b8ae111942e23cd48642c2aa088864e90b0842ae7e162b8de860c8466f434509c430b09d245721b490848134f184262484349111f09e49a1b4c6878466f62826420d29ee63484f698d6f2d1d69d551f8be1149042615f124448d6f6943c91ba3224d3aaa53a49a44c479ba92ae30aa849c6f58429313694327064551fa185808112f2449c089a7347c573485d2286048a165057372c45668315f6591750192f69013960beaa225e2e0892e267f2450c053cc905eae2e3350c040b9d5540baa8120157c55f154572a8b88833a1ab812030653e2217e88b98928469d42fc5068b8ea3ab2938c8691908ad24e13aba1811036cc352b82f1103411c5358d1705c1a248255c9c64270898a0b088b812044068d1e8087a110184e2892598493aba1908270d424827b4643514468f4459406444bc52938321a12422344c17025cc22867f014f5d05)))))
(br 101
(br 137
(k 9 18 0x2f46298d8f41d290a4b1591f01c074f00ef69a029968ca0a3b3e4f993620e620287b5d1941fc5340b04ff6967e2caa65a0a62d1c4fb287c164a26a7c2dd71141b46aea782c14645c0505d2405248ca219f2d0848e591d6ca0a3a1954c4f050520a92321a11ca358b29045c451b05907b11f2311005058cc680a360c8153c028d93e5c458145c460681911209245c190667c92364f2d05c9e06c8d3449197f2913c0f1253c3402a353c20839882502c68c8b859b1231f0113c5307c3d107643a533e1943a52924600ee20a66c0f16ce588f48c06af847cdb383e0f9e918767c65970cbe247817c9119f19223620ea662c20e88c01029641687575253c231641d054f451868d7703e5182a48e8a34686c7f60f93c2285d4e37241b5d1119690296f670142229965e6923a108492e9691ade520de525a02148b4291d594f0843d1d0045a08a9d043a5235804b23e460b27e3a1242e088d9485a47aaca47a3e460f41c16948159c7282964753d145282d3794804353c2922c2e592d03bd829170d91a68078d08e3a0a1e84117b1450a6299eb5823924745c1484479247c040513cb43a23ec50416828740522d1e8447d8a08b850b3c594d843d08f4208a3d06c48ca4c4278280545109e84a4701c92d66c93c12a39245c147430e3c92023e0680d05c105d7417a1291909)
(br 102
(k 9 13 0x421fc046c131fc05842114428b4828d98734024b45c36610c2420140236a2fe8e06257610dbb839bfd28731b2d01231640661ea3bac6099fc2b919ff147f2b934269691e261aa2ee5080f8f5128424a116b49fc149d1461a73091cf1e16b2898a53314a66a29d7f014f0044d25094029e16a442892a3838071b03c0e9e0a2384a649184625476111c2517e80a59210142b879288cb53c4c8b1741a6f4f03661cd0241a9e1e278982d310c4ae308d998e69f0e6c267466491ca12d092329110cac2091841211184a731a88d8384a53278981099b0bf8a20fec34e2851c44a44fb98d636a625233d0110496988c38b1decd443302607533114d5d84313d8cc0f0999a0eae4a002525913431b10255c3c9fe1662ca62c80497941982444094d28b991805772c8b20529002467f0ae015f07c500f0988d7c3411c5a28591333510cc115d9d04c16af80964232b94e8f2ad1f0a1a52129e3e6889e1992834135cc4a7a0cc968c8d94034a53c33310c4664a2793e6253abbb8d6650761274134f12b488e2988e4d1719928b23e5184b1a2c83325a3651311ca32d05110f48e042aed2261293c4f210500a8e13590594f1655da4a46b0700a8e02968a6599111091d)
(br 97
(k 9 14 0x13475050d20b1a3a80a256930858c212ba8eaab06c1675558360f91969470b28e2c8ba4202a780a558cb2e1e6250aac4f13c868c0690aea38984a0843462d604aca21d9476109e0a2501b196513d74342106cab5dd90cb460a8ed29215d1c68a9d1c2313d3e1aca26027b22905a3b0bb83105ab82124a38c416c21651c3165750707c7a148590d13690340f39988ba13d1050321498832374208cc49ee601484b2ba8e0424f0b9889e1a0a4703427829887813e5c14348e3604c052c90a38324f1da0f90574f0597210d5d4911c0f814450f493107090324a5909d550c67c0dcea7c64664a0664a4da30842ceab2ca124756525124167559072449205964a39124b48268ba984a160c48c1b0b8cc95d594b40b8d92161c3186329e05c37864a09442578853c069082e4b87b226034ba42b2064b23616942ca461185c364aea8e5184fa313e851ca12d2851a2d490643309f163119a115475a10944c5927a84b55f465886c5a26d784d1b7507650511)
(k 9 15 0xc6048080222234f422a65908c194448d64c611964089193cb404a41945a46251943db28ca386523591104a199f05d230c88ce80ba8625988809047345c31062eeaf663e08809175998ba8922ce485c33164578f0d51064575f690befe0215d7c6209fe9b8b2c868480d4916422d5c363d4477690647f5f01004b2123e0081b4617c924c848680262af2e0cc1a2fd167b417009c40d8b12c68660391613a619d0ab88a78b31914822093d1a4120c8880f0c88c68127a05212118d1eb9826292c823e20452e5a3288464269214852972d0648426121a9eba249364f23a881917288322f86547348e3f8647f0c8b9453da40c8b9448b2f85a1a9e2863d1c243fa7808922cc8e664f510e766470953c24f42fbf8172d0290d2d4f099709a518b2784a51034aa8503424669e1e114d35734d363c3d0a2671abe65114ae23714ce841c14c58a3b222998ca2ea840765cd1951c5c650b81aba0bb75c417254f19110255f0f5140216aced85f7f0381e07194e232239a0fee6a20b8c87f650b9280e7f5947751b05))))
(br 103
(br 133
(k 8 12 0x2580e151d0c4a2258223a41232d0ab3a41348c504674540e3a2aa84559d07c82a25a7600f4e0587da4ec1b03544d2828e0888f9a11c448631128e8470d08ea2620d88ea266238a2639a833e189444b044745531230663151471261b1d144aa62332511c5a510e8c45f2588e164b8eaa9db28112331866631546246960f4918b631a406c5a8a38e22b8d9a48d0415c6d8c0d154c4cd1e8b5048e463a154a26919c1a3b7e628b73a06a8824d22745496091d730a20e090264407470b73a070626707091da73b290b49d23044aa862a843555d0384666962944a4611e0e9357218d85f576903466932193e49ab8cc1d4504250455c3d3112c8d238a808e7dce8cba3311551d01)
(br 141
(k 8 15 0x113d1f8668e360a02cd40e2a97e3633111d0c41d1e99a083206c0b32234128434e1888050f2598889470446a2682064ae16aac5858e8b8624b0363255198882c1344482363b3d024444b464fe0a3b0c466828e146aa19198a832337f1129f19093854fd186554662219a086605ee45b9f0b64d54761603c4d120502e1eaa623aca0895c23066a21982a38663a8204694ae08918820b41c337f054709f6f99d0a4412488880a4748a08e8dac89612cc4223a0ea4411874443f6faf07e0a5385c6533110fdbcb46f431b0be4d1b07a8f2f83ab9ce93334101)
(k 9 14 0x16c1919a89ae1705c6466aa4e31032aa1cccd444469288d239a8d283d43348caa25a8202246aa0548d349b190440c9562ee4150557c2246862748d647f17cf4b202ebe03e4450c112d25c8d1510c9abeff9a3f8b27f0f50d7cfc14288c93a07086633f1927144337f1341c171f8cc684d4e9190c513310c2e3319114b1323d3787b9a66c5a4d44a50a2e65a461144c8e78b49e9d3ab8cd449a0e0a27b261691a1a08d8623f348622a8c67c8ac60c4fcd22586247150ccba691155012c896110a81c06b999d942381c733dab02ae6d28a2741b5608b4ac9d92257142091719044119d2b97e3f044aa2e320881a11190a42e9ae20a28c44174302a08d3aa81189714d13a2e06815cd1e88b88c8088e26a089a57070652d8c5081a12aeb27588f2202832222b83e694e732901508c288e113384b9832a7734152bd08299a2804a384674ae2594e121ab276360ec9a59150b22a2a8052c34070a8f415010661555a5aa9885a32808ca28512ca5a057352257c480aa8aa9f1957432d22214916263d04d22b222444ca020d41c691110c9a219346cd2ca5a820d40e15a10486559911422aaa0da242691194f4b3560b6e4890106fd2cd0a24d1091b3f015453b06a115d196947231d)))
(br 133
(k 9 17 0x7673d317911c333d41092aa30e4ca607311d0fc4f3b15c623b012368e2784e866289d5cdb0a2de273f238d8aa5711d9cee2c0c098249f221fc865d10c6d164e04989228b0b3f1fd1d2c3d0ec0d5106c5769918b144d29e1fc6c8f1a9fd44576947410761b2d124d401c7ae2ce53317915420ab8964912d54c54c0183482ae362e801a3b385d490d8b4f0b4eb34a981aaa126c4ae758decb5c75aa8b70c493d125d61300da62cec74a41a81cec5708bdb2791d54eb0591d9cec0c314b0b46a2498bc89e098d5442d1e8a26a1ed590a06478a26a0eae08f032d29cf544c5043d034c44103956490357215565c8f40d545514c0389b90923514b899cf68c2b8c6aca700c97561dc4aa898ebb84e0264eae13a180721938d8181221ae886360d84e312aa181a58932a93d1c4f2264cc474138d893576903d337315c130d8b0da8a0800dc59c4993317901)
(k 9 16 0xd0fc9c8e00e7e4e23dfd1d2c10d462db63f052918b2476c1921916a50719c8607913f2704e511947030a28610c0e7f513d1fc073f90e2c8f019a51ca5041d8c4aa00d140377571315c07a49884b315501124449d9640da459068ee0ca4806492ca38ae820211d244715d040da46c7441154591b028180a7e3f82d8b410ae450c818a44c818b2967e36a20292c0528a08988200a37321903068814fcd32d1b990fac852d08d8064b2d0b4360a5212012361a82574140d94464ee032371e479aa2818148d434ae0f80c5d019aa2cc85d457f416901251145dc24944128a0a8e22845511304a09e85259188ee352483d4931104ee4b0d4147725aa88a3d490d130345d4103524472081b48e8694e82492470646c0c431891c47294b03f03175251c01aa81a0687a4988e9125901fd89489485a1308f163e0ae1fd0f2246c2b9141b1f16520867f73450d9ea89ba7715c0da504053c4f0643a4324c4b03c4a789cfc0c97403454f1389e1a92032229c53c76244e5906427a48e85924a7968684e4fa51b03601515653c338d9489216828f92e1f1241f27828f607528346ca6441910c0cd1832364303450f69a3794c364b19136942786cb434a403a28369ab27e18864298c87e478298b380601c7886928a0ca942e8c8b434a4f41681d3c4e09d2d0c4f1150d243f1e94a52834b4a46c042404a78744f3500a3a174067e0d644023e4e1647c2d33818b23a2e83a2d030482a780a030e8050d149127c8b42218f88a00a48e802a786c1d434519227430103196979)))))
(br 105
(br 133
(k 9 15 0x814103e74c51496cac4c294e80d353fa4802d2068970d2311e06cf02f20bd040f13bc879204f26a5741297b104621a97e1f448eaa8458233e3aab3a194bc3514b48038d1aaa958d20881f148ec098bc855409a4a47e174d4351d6b00c7e814b8981944d04a4225e4216c8407ce90242964ea050421148064b0431a7eb6692b07c06a7cd49f0480d9e05e49c2b3c8811aa590481799f01e4a408ade45c0d5752c1aae81e5e8141205e485ec2c1027a4ef23d8ac22475240b2581a9e2b350d43606cc68c0de45c3d8ac4c2b0b14c743f89c3e1d4928d1e061ecb40d4782d9c25e4a58cab138c4227155455408581b310f1d06c0b290083662052264f02820081d0b55004824f3a035540faa9a42c0b27002199b8d9a43cac410aa3340a59067dedd402c0b9f4b5504c520b0d25b09270ba220b1d007e82629d35d714106ebe110742d5484149b81e0b00829090589c8574370782cca058080b13ae90a58460f858552e8882c84747b1086e0b08f03850486e1f9f7b10b3a0ce81f13885c49f0487d24091b27c1b290f9ec9f0786cd24e2fca4e21b3490ae81f2300652018f83e4ee21e80cc6025cc01478840ca46d9c5f0a67c1f0233e52460fa9847826656247cf9480697588c6290fcfa9a49be0b8798c08af899490303c034909291b317943)
(br 139
(k 9 14 0xdf9252018101ff4092240c7b38ba9a529e0083653290140296124ce268d9483602063229847a45240d8c55922921ff290282c914782c20948448f037b81450a4210b0a46c067247c529205842319f0166224c2d140e040b207ac8a1906219cd39c9f7165d78d93e193b4714d5d210503621408184d10c088806c60649b821891e8a92111924da120821672281c09481b26886041409b1e52228840c211891446042c240b0833e520e87c578c94a481e291b0c442019147c47849255e52228842e04018a43a3257f3809450de59e210cf83a924f8242dc43122849dd191f0501170044508a7a135605d3ea6271b07406018064e8a14e7c121d0198a48018512c2201030213d2140d9c3db13944e8a1302104241e8483d1109fcb4101af71122375789c048f489345d4fd78889dd74f934246c09025beba2140ca101888ba2643fe06128a0184403093149045031109237034b8089a007ae11734500d2203f4851ece1e922f650a748483621302522bd02522f8450308a07969223d1604442fa08451881a48490381011f2306e0505b285c05938082e3753c061705059086a6f8c6018f108188f108184b383e5f0141f318143f606028923a0f7de920531818483a11044066e0e80c043d6300c10a7d78af01dd0500f491f0282c5c270f91ae87b18f97241f5328c8f03048283e170a8a07fac0521044a13280cdc0dc6c0d8c0a8d407e60a04816ca248c71e070a8a248f4221f03c3e3703010042263022020a0a80c01491f02326090b171969)
(k 9 15 0xd00d04268bd081a812e97cd414ee4422e32220880d2e5f244a4034bb381711018a464492f82a0aec93cf5fc040357c452e0685ca45f054a52e05c840c0694c7b382ef3234f6174725922212b053329a81a13649e108b8f4060f402e2172919090434219088f46a01124befed21482d292305e5a3505c9e2f9a88d142d1a94889863502f4f8d00cd515a4290642f9a82e320a01c08881917dfc1401c7806470202174068a0180b4938f85e1f12f0209415022200c230212204546a110d42a3ed23a0e83a0a10c08bc3509464251d0841d250527e04192f1104a3a018a43b021210a19151a844743ed22e0492e09349022f97888a12f29172048117889a47dec3665c240205e845f350c8880100c5212ce19444d60465109467f2357c141acf942355d284650085fc464443ed24e161021b1798836322e0d9381b891780da3454f0062e2727cb80d4f20447b3a2939e80d4f0b5ec91033ca913d270492048f1e5e0a1683236062e520640d644f49e7c018c80a04893850c81a9a7872ae9a82407bce47a384cc9740c9d14192347c1f06c14d42996819a38903176963)))
(br 133
(br 103
(br 135
(k 8 13 0x2f93238dc941bb49d8055be44ec82ae0946c33411224629c551c539a6c4666e77020386c823b0260711c6efee623ad92c070266e24c2d1c5fe34afa09980fd9858365319a0aba88fe0da0419bf80a58499a84e05040f82c2682198eab826008366efe0588e2682a20e83a123d8630ee281da70f848994e1d0a9bd58f6371b0e2261bbfa89d86826375783a3305556961b92c3e07c9c4c26446525858be2fcf8154b32838cdfc31c9825af319b86ef63607e44cd4983b331d0b17c02cd42a3a7a854cafe666ed2058160f82d2f5c05b281a0b4b8b10404130b4521a8ec298b410b0290b657f4704c4199083ae0b0700e1cc6ccd948d4b7f375100e161babcf61b8944dfc9b04c8e09cd84c8812071d2f2b)
(br 93
(k 8 12 0x104111d0bc331b0be824b8ec0988fe4e1046c232aa1819aaa052c40c882d049e74179a57c3a410bcc4410be342f6b0f928731b1fda49cac8b128372d04a1e0b0706ede17c5bfc680ed60685506b28467c138f5fccc8102d261b3109c166632854ac1d2c0de34256b3187cb49f2ba195e0b0d80f05c5932366206c5f0fa717c8f1eae06bd707e68de9cca565388f1e2f8d71ee26533074151)
(k 9 14 0x712447c188e81c7114e05044c86408122b1f1042b1f53008a98fa0a88312aa8a19681d0906d04692b12c2213ae4270f130b6aa690b9d00f1307a13411f2d513b15441810d40e8d01a5a3e044b44d44810fe2d91b91a42c2cccc1a82a2768e04843cb110d425092b0c42b25218e8461580b69332518822198980d7317c0e0682cd4ccf4044c6261a11e2716168ea28205e46620ac06888e92d544b208acc54c35a59049c5512c3a46863581f133581f0cc5a27168e82a39b3e14cc45335895441d096264e1684c971d313142ae2898aa167625d54532f05e26272512c4baa898975511da42cecac0cc1a19929d9e855431044c05df894ecb4198882609a08972b068b66676168ea31625c744e0e8131b8e8bc55a5c087988961552e04408d90495ec03a99ac06cde04664a39926661bcb42d5309c664a6282a2178163d8168ede224b40b2f535100f9070fea2258626e5f1ec4e1ba8839bffbc0b19d197e3d99b49295cfb288212d5474162f0663a09702460d8bc4b12c260474c43c1044e049c0481dab2ae2898aa167637866a62302c5f1602d545e62098aa23b4859d9582f05aa8821198e449c910755446861384e2d84f021e2616d540e99b4859dce82f2b03cdc8e2446e86819f7b0fe8e1e80b65473b1965a1fcf76c03d16a63b2dcd1ba599a218ecc71636c363bd701ac7167a371bc764681a76638b47415129)))
(br 135
(k 9 15 0x3b91946262f8cc01c30da8dfc0e0681c23d185cb815c4c343f84ddc02be0b0f95c88335114d5c3b8269cd2652b0665715878665f0ba11dd163da99181a29ab99451c080bf7153ca2370d05f0da32b0cc6e288adba0d4f1fabe88980f0d9084fa30da8866117bf8a374f1cd443427d19473e04e2c1e1b332b7f08433513d8f6460cc86840489e0f39d186807e4d1998330f0a61abaae26220253c2bb114c29898681a22c1d4c069994c3d442e9184c0f072b571f4106ca63144c52148d129f6a2ce626ca0b853571f02209ed3995c4d053c7109f0d77410251c29238581a8104924812b83b584fa4c925d0d6519502332b8aeba8e19822ae8226421b91c1efa21b462628c2cd60f70dd112d189a088e3587c2682123444c3e29b580d3f8ba42268e921484c0b9484d1c13ab7703e820b072b1d)
(k 9 16 0x3b8775311bc82b9491857775312a0882791943b8fa082e0387c2e6209f07818d13f02f6171e90bc8427703862210b8ef1a188844cfe0420ea311af651d15d1a413c80e3ad60741f598fc071d9f2b25530b04f292b005c5949dcad4c159882b294f13c937f4e8ae56a615ddc571dd3ca5ed041fca53c6703988770705dfc04949dd9c0259cfe52774f0240e62a60a4baa527d4cadede58c12898022111dfc1a099ac4a012385cb82105d084c017f2918c1600835cfa9988d60f80868791e1dc3bc68f67d4cc4560e0e2521f010ab73776305f290f8080ec656fef2085ce8e0115c664a0ca7f53066fe7725130feeec67a358f2371e5ac048f058d61f4208b574f328088f8b631311ca32f808eec63197c6323cf9583d4711626c6278bf1627c686c04cdfca403e6862099fc345f2b7700e7f09998087f773d002262f94eee0107571f4151)))
(br 141
(k 8 14 0x225e0b0bc2f0b332b84d0256302f606e0e1729a8ab86e1b9985b332cd5c2d998b6ae6ea22450c2e7b16cce762d048110674414310c26b890cde4c0ea4444050447534bc135bc4f221fc14bc334287f4d6f377b0dc221ba382296008b657269ba0a88d8df269785f89dc82727ee1a64403875c4d26e0e97b782604c883f0700e7e126e821a6fc471b8f82a4b4fa5c12578b46e0e7e163d86952c69c46f7b3707ede472f06e8e2384632839ba0a88d812070e8121d0b1446e0b1a94e1282ae38841371b08e16010ca5e0f4600ede6e074fc2c54133f826350a8eb486f7b0febe5e0fd2c711d0ba500e822f2fc2d5c02eb9fc02bfa3837af411c4378b0b513307c4713004cceb93f1722f60091c533f0b272b)
(k 9 16 0x17206969bc3635c6c7301ae65ab93786d450219996bed276218f61f2b01a068adcc65a70fd59624d81126cb19afb49dc88a2810d8a2810a88a58349de59bcf50ec8796659110c6c1f0ec8693205ed73961d90c6c430f83fea6d91f2c3b21b2c8c5a08a2044b42b222da04a2964113a65233190c2714a0e7f4d218872326159c51a03b190cdc31df8d6462352c820e23a5c291b8552c37057f511b0108f226590c260aa47141379f2c039f81a6ac608d350c6cdc1601585690d8058aad86e911b34ce9d82e0bd59a4ac2301c2a911b0869125c0e6e137325c63b104ce22e035ef4a36567e0b90d22219b92e265880b2d0ac29dc0a6c98e8d608bd8130d0b40e930b11c46199bbf8068057dfc05d183a68be330da6c134d84c895812110121a47144466426888383723a8bf828111bc1a072b57026461108f4e65074d1d2f)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x51004000000000000000000000000000, 0xa0018000000000000000000000000000) :=
(br 119
(br 131
branch0
(br 134
branch7
branch13))
(br 121
(br 113
branch39
(br 109
branch42
(br 108
branch44
(br 129
branch48
branch52))))
(br 113
branch81
(br 109
branch107
(br 129
(br 103
branch120
branch131)
(br 107
branch153
branch173))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x43004400000000000000000000000000, 0xb0018000000000000000000000000000) :=
(br 107
(br 137
(k 8 12 0x1a959344d7b0dc0e1b8ea980e1d0aa6ace420e99cc40144a166a1ab383ff0be9c620eda0d434059a81d4c2280b1573073102c312282af50d4403b9815733705e56079b03a4e0280f362e4226d9c2486c5e2a3a135362e6703f60b1be5b829b06d35cc1cc447b3a6c8f0b26c0b0e26d9c362f0a4cac901773311505076db521c06b99141c2f268943b2d1451c671a81a0ea66e08e3623a485e2a3a03653ae0b1251439d3a6839881a95c38559a859284d2bc990d2b35054bc1589cd42c15b4249454c22a49d89a05a2862456d0543a90b43a0ac776b3605c14f31591664454db38532d1d210039b550b43d3b5e80b968f4ec15149b26d549b054d4309)
(br 140
(br 139
(k 6 9 0x189b4ec0a16c1d0e4183a0b55152305a0e870bb0eaa055710616a21448c43ad9d88a00d142d0e0181635451883c18166d1882d481300ca5bc3d0f4143d02de93906050b09)
(br 129
(k 8 13 0x2fce600a1a1e1d0921c7b0b0ec743b0e65a917b07a90aa4a0291c6276ea244533647438ea87034317315070346218819228e3a0a5bc7301c89b42c8c0708c2c0683e585383869286b072f5101c3a87539cc068788e3a1221deea42a9290a29c1c34edd6c40729c74731881529870e74e18818e9182a0c4d315230316e1c699bd6cd3731894e730d07a914e2a11cd814230ea3848239b047154d879b8470f05015a74714e8e063a4d9620da72c4a95b1881806969db983ba8d83f1d4b66c2da3cb5368e0424604879451e1c3a989520907689a775471d034da0125a8747069b43c6a0a238c4a70d11d445b398c41a398e61b4f520689536239261a312d750717)
(k 9 14 0xd9578f873a839da894b4243c2bc38ab53b98258d13e08489839bdc38066f138f6270b45cd113d3b98491982730ea13c18547ad4752344c038f57070754e14428a3ba8d83807b5025750f3744c0eaf3603d5c7601d5d461c0bc0a76ae2ac5e775216835470501a0a4aea05414763a854940942c5405753506c167314e4a1a0ea3666e5a95c362c4ae52de00c2e1b2a8796a1f80c24a40f1aa1c144d8481c6ea28e2880a09cd849360e1d271448e2895c8cb51447eae6e164202c8c39948dc358986c3b1197d38e8150548c09c7623d15b3456237523a061782a473606dcc17b12d451548a2168ddab98eb620d944461b4e03b2d73b59b0731076262300a6a160b68e9b8f0eed42381496a4292a9367e470e34c8c4a1e9d86b271b0ecbc168945c3b5726c2148c7607928badd58140b918d6c929cb40a765e2606c94c905918b62f0288f5b570145236761ac52360527b5076d)))
(br 139
(k 8 13 0x946dbd2f45f2d8721c16460586d491bcdb0e5a026da92139b61ef55c2d0b48d2fde898be5e93c89061612128ed7a1185d870584d5c330950eda0bb501e4a3b09c277a12b602c8cbd3782c25541284d5c16c1db4176a2295c3d270584829085d04aa8049e8281e8482de938c42332c7a2bcf54c14198c6e60c2d440b0383b12d780612128591e0e1484e1d6c570a42a3a0ae4b1a0e0463b5b33192296f139b55e1d240f42c8d44188ea1c228a5bc620e03a1cdc0cc8ada068706d35330660619b6a28a8329a998ca8a0e17062b8ae12488f44a4e2295cc4332bb683d097646abe372e4571a9e8035725af15c8312e48665722dae8345156d0b05a9)
(br 138
(k 9 14 0x1ced9403d380a156573330cc3312487675b3b371885e06dcc1d89ad84e3b0ec028992adb282de099c7838a730455cc3b11adc3b681b846160e846db822a3886c6d06ccc561dcc491b453078ecddba49875b06e05a1db4662a49570f70243d6c6d2f2d0cc626d1314c666d25024368289938da091791cd958462702c050743807439dada3ccc1b02a660390e493333ad9d9b82f1d04e3a9235c16e60e6208c2c2391c3b6d48b602c0e6201c6c0369c1d0eb68f33291cc11e9dcc1c1494e2a0e29e1c92b6666e1cd6c47139980e6336a201e941d048da0e0481e3fcc0d1880eda1883b2383b68bd05069b7b45c8d0e9ba8f15c38ca0e66b61588e1218978b60e1881c6c050570e2607270570e07339b0de1e18a981ebf02c27873f1bc162387999480a0b05a7ea611d240b150f371bc5e378264e12079b21c1b0362f8fd3076d5721)
(br 141
(k 9 18 0x188389816189bba8240c43b18ad9545c4c170282c241d0061ed35b046da69a989c139bd6c3d2467078a16d0701c4c2d09055721062ca36c781783195b42641ba9a867d320c136d016da133301c12130c4276d04a4cc8136d0fc1f305a3703969ec52583a65392427c102b2b68386f0e028dc65077519c050ec184ad8a6039880bc15f00fb698ec5b0fd9199b82a248922dc7e08389247124be3315876d570d0666a2314c0ea4814840f05b683a66ae084490299c38980b13ad95c0280d5c47239b090ae0a00c741662014d4dc3102d078dab9b85a1336ea561b9e2178320c6eb60dd6c5b02c5c841a8bc1aa8350d9b84f365602c1aa521c6e566a0d8ae6c059191e0b0683ad9982b870590e0b3301c0481c0c9e6c070ccd4648543c2495766fc661a6eae1b82c574d8398a8802cea51b32b14d9cd4b10680eceb602c1b7e059bc0d5c5f1b82c1d56c0c923a0731005c1f305d6c3a8d9886a2f828dc470d4b61a0e0b6783046b63516c491386cd4ac0d158490f471b86a0aae0559c463380aae2b350b6da9)
(k 8 12 0xb03a0b45211143454651941dd40982846118a978b6018560c2c3b08cc13b5b0b5d61dba8d88a02d9275d15b8320c0dc19a2133b6b09d1d2417918921b94e525e761be76e630ced160c547414a9d940bc0a763dc1eb90616e606706ca8a1981a92ae0f52124051b870d42c03c6dcc161788e0e0dc3847230b332904735af0141a9983859b8329e8581b731246e8a248dd5c160e620e61a0e5f8586a0784a1c398683e583106828620e5e17cbc1157c1a0a47090d4350d870e61a3107170542f7502a4dba8788e6a6e2851c5b0d39c3823451942a213523cb9109ad285936058478f24994356c3105a280a157307338351))))))
(br 103
(br 97
(k 8 12 0x331886a6e1d8a63b370c5131b9dbfb08fe0143c766e4a1780e0ef445405353704c6e1b17bfac8188397823e2b98c44a161280e688a85973353b37830666a066165eb212964dc450b6c206620a85e762d8166a4a17acbf958328cdfc2f1bc19d8776a3fa0c9416d06e64e0bc4ceca700d3b2f05b28382b2d86d064e3b0331a905e398296cec05590bc55179689407237274e4e1b86b1b1686e0b2603979d98847018e4b6363b00d0f3b0d435070c4546cdc150541cbc1706155068e2a876592f02e8e2f058363b3783157f4d)
(br 87
(k 8 14 0xd590021e13094d5444d0cd3c332693cb25e1cb342787978628d8045e1e0715e366a66a2521384cb204c9ed41389a68253517d1a09634cc4d466c056673b2d910ac15da99c0e765e26c9c54934b491044a926a796c984d9b2f3b1313626a2620a97cc52f85f252c868c55c1daf8c534510ecb40ed6d340d250fd10b44d1284aa2598d05a134d5f0567651319b0345615a689a9e658a63b1b512e4364c869340d9995ac82f8be66561a4a6a6e03d341a8251b27a68796493079525a268346ca909e1e1a4a766e1cc2ea94f1649e070c6a4ec1b824ec13cecb43c0e9a5e1a83717839d866578bae4228ce8404068b9283b332788d5f172f0f5183)
(k 9 15 0xf65a6222128257b330b4c46113ef64a1384af60a8fc9ee29afe021c53c0f250314d010cc4d0d1892bd9b837612c83705c19368301e8e6ec22bc1716390dcaf02e360c3c4602a208d6cbf13c3c05b591c1a68372cab86e5912998c42518d4846070f6b66e0dc1cc447168e46b930e237c68859baf0f37834d00e5203cd80e62008b24735062f68d0737511b0305a5784e47f5139b0c4b59b185122c9785512a3a6c89166bc8a2aa2fe0205e26625a833355106a66b252008a28e2505c662f0a62e3351597f0b16a3d9296a25539b0c43929095fc2c2fab84a2691989b215decb66c03d6d364a3d8a715714d7f011c4c200536e21aa6c62f64a6f22079442bcd8c64413522460956cb66c2435188ca52160085118a6d385528a39a84a2b9682a57359b37032b122245856a01a69699c26818bc2b9123184a7910b6344c910c230bdc88bcb54e6c0c28ea2070616a442bdaa6cbc24cb644a20b64491652f31134610f0c312a205b520d652f831118416bd8d8c20b5364e0c4d806625a0b4c6ac4c290a4fe3620e247f136104c949b189126112c1e58188d8fe2a254d41a3a896a0d00d89831137c1a7f3109a5a1345ad706114e6a26129c26154d7f8d2f071842ccd87f5d47510346f14d846f250f02b9b617fab04a26d4587647f59831786bbfa680abfa6bd85b7b0687f7b611fd355426e9c9b8d2d0ac8e6a1ed85feae442a8c534a216c629a0e056c21f5630aa4074d8303373b)))
(br 95
(br 137
(k 9 15 0xfe0200a887f3d179854c2f0fec2aa25028017f2714c621cd8473017f518d0c407edc8fe5e02afe073115b686e1aad552da0a15ac4ce4a014841295aa465508ac05fc9f1585615daaa4941a8886b6a1ad48283fd7b2a7d423f9580b6938621288a73017f517108e05210a27a03544943f28a382b189154405fc9f388fc2f03988ac18b89287f039f8089a19cacc91f83d0de704a7b5e4e6a23454223f07056d171fc613702e6721145fc67370343fa96d25084a9289884afe8e01a2b7302f168a0bd9bf952229f955b41703815177f339880bd8da05cdb528a31115440336aa8030b8551403f4111717d5e060185c5515446d1b68d54042105c049f0f40713520f40bb280a2a88455108b3203a908a7a01175f08a1201d4804dc311348a02188388085ebd16a5b4150c1eca3666e0393402094562a027891117050ca4e0e1a00a6a0727b56d1b45e148545e02128cb4717517f59)
(br 97
(k 7 11 0xae04959286f6a0a86ad60abfa0d8410a6ad425308a9250b6554761650134d55157f06573a92a49418d4885860c9c2f014dc6530855fc01c7f15c57308d360d64309c82601848dc14575a87212ba3f80c570b8a806129a04a26ca030128980ebd956c199a80c6e0a0628a06329140f353383a943)
(br 152
(k 8 13 0x34ae4a2d95c54a3814d54406b981a6a575900aae0d6a49957271c534536104c8a3591c57049c81812155090e261f933526a0aa24200c8c2a5cc8c00a4e62a8d4b989b298806871a8460088c011c8983933355109cb635b516a0d1a99acb29482c82af854144040aae06028542b82d0c381ed5ea28e061287eb20cc554414d4dc1388d94274d08c329f86a0a4f6a1c4fc43ab8d4145481857a10fcd4351305270b603a97b250d42300cd4fc5e0cc1701e662aaeb53505596d08c4e09a1abe151a928a343e08d58406944d42f0aa8b0151025a3131ead82551356104c022f0a6e6054048e531706a0d73335159657f)
(k 9 15 0x370aa72374190861335911c724795c23a93311e022129004dc22cc8666116c8a021e08402d64706a2418da0aea27242835f1456d34232c953061544c5b2ab08a2532aab857f59444628c1e894ea45f116b05b8f33134b68302299c787e5462caa0255812aa16d860c6101235ab97e457b35f2cca544e50c2bac8570985c940ba689a5725512109401590bf1a68818d544dc59034aa114044a4e3351830722e1300213272515c9ab2da054044d00c513957007524480d5fcc4d084022e5700546cd7c1a8a8d1030921c04dc552b866b9a911466a22295c032e4cea41701a680806572516a571300c66a25a95ca2098b9c8262d8b9290d782aa68b88b2ca6ab88a1940714459f22c338389a96d430da424d04c08878d4264201a846a6e00c661e109ac1a88011a9b8a3062b86a9adab22b8575f368888a17f155c240b855175f110215f170904f9358dac5175f574d09a03114628ba68495d7c0900c04dc11134af72089e8221c849086b030457c08a2b280d7a88328084551144f4031600d5c3533b904ca2018490d786a6e32aac06da0788410ec8aeda3399045ac57288841e45175fa9435d05))))
(br 135
(k 9 15 0x2a9b225b47b2246c155117bf80830826ac078355c1599da82b33614941836068665657615137034da05129114583034ccbcec2b8ac8321a688a11d455c0da8a6839b8570f218564181c869a6e02a526683510ac5f511301031365e0356a4d111323602da0550f5e1ccac8aa2089fcbc22ad6846a26838870a80bf9b822027717faf1f8080207b56d29790664a5cda80e7e3c8a80d2d1290c4c0f136063f2d0990c24034fc2a6e0882b1b9a81ed5e5b41bb371a6e04544f21b88a4d830ae9ada1f4217c4d1126c572688b68784d87c69b8228ac5db5e4b406af89836abaea18081a5701ebe792b1ba1e0d510aebe0be1eae1a661d81d879980e1aa2228ed360c328382486838a80eb515c76070d0ec2e074d116d2f0511a6e05c4c020bc4d85fc13178048297c1801891784e2505c66922f137f29c14c555c0d62ac30676e603bd115730acd4155733370d2ac0a1bc4c0a8605c8c2d09008126e0680a125f061b804151789bfa682684ad4dc017f791d)
(br 139
(br 87
(k 9 15 0x368981136aa81e4e368c4262e021d8aa228baf88a551d889725e81938484dae8080b80aeaf92662ae889260981938370f14209af80ae8edb55c6d0897a1c97c4e03b6898ba24de88ab839131e66657272f4bada11b515c17264baaebe2eaf444392e99aafbd2709210dc2f89c04da369b8af720ccdb222ba6c9872110a42708a28490ae8013902616c5ebc85221c93c057c210193c44096bd86024e13e4413016d0f042262f8c4dceea4388cd5f046bce48433114722ba7af8444ce18e49c0414888e9215f04caf84909b8650193952575f088575f30c724e0193c443c9b2f8453405744d02736134044d095f012be31372fc90e07934077400998844d117157c1e8485d4cc5ae4049c0b8098d7dea886d070ce559b15534279895e0f6bc45145c0403d2788d780a2a89361da285522d98ed342429988031d09f5e368e29e22028a0ed742ec297d1445314da979)
(k 9 14 0x1262a645ec4226a884e3a2b96a421ea44423a5a984830c423221da9373b0aa27011b80e3739ce70ac18da5c93aa80bd96a1d1b86e22421c8dc4d1fc5b2ea6f38ae2a51aa80a8de8a2371526e41bd82208847ce39c511e9b32d793a8808421099356492460ea4ec5115649a93b08a9e5511638d7a2a880bc837213c847aec38e415089b8457f16cba9a3f88a1e3f98a9abbba36409dc4ccf62cf23ca7d780a8de8090320c494187d496a168e4241da4d490849a9791d2905f16e09c8be4583db45b2689a1995d6e2c5b5e5509a1ce2af8390f29e3c9d440453b78b4070316a2d4956c2bada683b69d87626c48a40e484ab4e1c80f6f1bc044939a9338d2a4b62aa696a228764943add49986ba91495254ad8b6554da703270943d011c8b649269d988e8de6d314576f18857c580857c1076d5b05ada391b55c62922d9bc6200b6aa85222ad46d57711bc15d6a4a0edab616c5c46aa422b8ae09ab0626d231b55c53af84ad97e0336803123717c2212aa9a26802f6154380063c12b6aa1556cba9a14eba9a1ca2e2af8175708514552289eba9a221345b7f013151bd13))
(br 143
(k 9 16 0x635f42233f8080e04485ac7a0f422460ccf5fcbcec47192153b071c84187d08470f4781b314d230dc539ba683808183b5f86d1c3b2f00e620c40d71150342a5565478aa2b9b0ca4e15595cc714f457f0179004761ac048c211b8623309c670603420f35e39044de1cd43cd78bc268a9b8ba0d2281a2b22a78d6508ac6b2bdc5cc9c0d1c6bd3d3405fc7f0f24715371fc4d3fa384d7f09b4e6e1a020f7a0beaf4799808392f0be9b330a48a0d3122c2a311cd5433257f010dc33188081958076101c2587331844a21d844af68e1241c0c150427f034c584a71fcf4cd94bcec26c381a0e74e1ac26e0388f364388f0ae28f63daf015f21d365f14e357315abca71a87a38b6870d373304d2baf8a8245f23444bc088355cdc840e61a02214d0b652b98e6a52b2a8b6730d010e6662395834dd85fc199ccdc5e3f8c17f019947b9b8b0d64d5f01aa8fe4d150131bd130272f90806e691e0ef4248301092529b0ad1a0360c5c174684af97825711d85417c0f450e1dcd8486ecdc6809b86e73852376bd71061218a0c048737af0128a1bab908bd09178cc21009bab31d979482e17b99da734d2a42a67060a804d143849b87d08beaf1b9a952310e45e42134af1a2717c018d330445e42158424d2f319b26c5f8703cba8d23834846223a790e1897e6ca1353337130d77a092116bcd29134135ccc45401a281aae922347f430e35370705)
(br 147
(k 9 15 0x3f80f23d794e30bfd58332502b0f33b5087330f6149018aba483818ae0695d34ab24da81e5b2b87fc316c3cac07ad8cded86f4dc17a671a424d0524987469b85b0d5491c02b578a1aa90ba68f339868aa5621056a904b8a1aca875b617f08a5a95f52b6ca1516cae06885846b23d4a4988e845abad4332b92822d6f1462a4d6cb5349b15dc4575aad92d5813ad8695d241db40a81c22e63281d6c8a1953e8a66052ca8a9e06ab89e0dc52929b330dd262b0aca5b6d431023ce1e17ccc2b869883adb7f890dcaa06999ce068a98e4b08177f4d8842b0745cbd4f310b522da9a5e6484d910d5220bafbc8882698da822571e5276b2215cb61a16c86d49a260e1a8871a928981a09a6ab8ce2d039d235150b44a213689da8a10957c4c26f48d47912e484c1ea49b019ae2b12878be871e66d9c26126e1b5e4aea90dc334f15d9ed410a0c2431368881a5726c6731b511b6a665ab685a98bc9b53f249b51aa47309f061a19c85e424214185f24bc935b410a4a84ce62222e5a1360cda648dc656db51e4635241942da548570696aa906a7e4810e0a48b96892da62220e0dc330353cc40b958466c114db6da8626eb68626d114d132f32431a905c5e120124231790b533151e424bca40e62e9a1205c845f530626812a90d6d634251089b065b1a235b5330d2d5526884bc8ae24da857150362ba249a931371d05)
(k 7 10 0xa908b7a4201c3b526226cac830f26c01548adb44c57074ac1104de90928572100443362846a079117a0e421589b6da81d3100f7a1d210021e0709b6a69360389a9b090e909521935e91b50ba2bafa93509b4202076d79))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x10043004000000000000000000000000000, 0xb0018400000000000000000000000000) :=
(br 143
(br 139
(k 9 16 0x11a0b47d7c222783ebe11091269e6193d7c4511010cc8a005960611710454c2c0088822010b14c3d14c465a3e01d6a521194dac0a160282c088987cb4578265a227a721144652030888a2307e81177269680b9a588ab91e884a60f5160f530125a16d79dc8c7c1ea9887db230b01fb89bab8cc450fcdc37532d1a45f0b3d07e2d9bb88120f452105012523b8f85204812e6028a62ebc16e155ddcf45722909c8392300c2216f9c04844d28ae25234c721c5a4221fb45058b16c1157770e2ae07c52e2660be53166cb0c15143cc117cf4061c9470e5216028209f3d0b5302c0f82cf54c1ea080f2d1e8482fb89e858280fda145ce20b9c53f1e22ca43b424a7643c7103c1171050b01457902c399e47c17721f9a4079defc623bb5cf68279290cce6b51f104e6793d2d104160c47c17722110473533d1dc874d188450907da4ee2d90a0969184121198428a0c72c18904cc34e1a2968d222848f22598c7934f62c2f8f82c310be1e79cd2d0c48205b99e4f54c1414c7cb4599e8032d0b4f52cc414a286a29210b21c96258f86242abbb8667715c8a127a2d9148504e5f4169f88a2647bc87a031498839a9ab814a988634beb61e9ba295f338704c961996a7a033114c8a22723b844374fc228a6e011dc45113900f3335cd70887aba9801faea792113703c05143915cee8b109b95e02b6523b9ba29949b8ae311dc29215b0cc6e8a194f47739533f7d41bd)
(br 134
(br 107
(k 8 14 0x87258ea0b258191e4d0968b7a2580c7a4a3d44282a6259aea601a2934414392c8664b40597a2d41030b441bd2917c16084a406820a3a88abd1296a38781b095ec0185896f202e14b314a16ac0682a74a0191f3e8a2082c23af42c821e666a398c4318f09534188182514473311c6242260c46c66478132d1f0318f2d1b8180a3d9285e7a96a9ba83fc4d134d4a52d8ce3c1366084260dbad28b635036e69b462d91424a41c0b6156c5bb32140f928f6cc04adaf896521601cd4854b198660f2145216b60494a092945410528a5b3123)
(k 9 15 0x11811231f04d231f392649919fa831011284d1123d30444d23397514c2dc7998442384694b6629cc228a12114a77229968044aea23c9a3508908a64a163a86a22210d6b41104a2a1288ba8f75b2282d5373090f0ea1e213dc8a254d071b0514c7b4d11407530b14c02050f84672118230398c7812074d751b00e8e0f83e8e3287c0a22120044b1a0488ba9563302a8e01030548e01290b0f4b05a091110a2203d102c4205c28290b046170b56429840c0f1082c1cd41a9e8420e1181c252c044b40ee66202c1e03bd86fdc29878a60b071a65225230901ea65695603078591c2ad95a2d8d85b85096c34a1e66014d40e0900f2d1181c2704a50186aa506e8c1c0d83e94cc008b43c460709291a25a03c42520e0788c0e12228a8209602251b07c1b85c942c0b077b0824b85104250b02c1c250f71530973214c2c1cc4030a41c4fd69780d8b4025214cb47c3c2907090142f53052110f0a41c042d15e45b198a10fc1cdc0788ebc05048739046424d2f0d47e010521e078f088e4268889a0e5e0a118b6c11a92ccc4d044850e7210845114d2f1308c6e5f08a6b999843c21130c55b8523067468f5f1b81866119146e0ff00c4b230961e670a017a50f33613500382a2af8881844c3c1501c8415bf0543dc4cc1980c0f4a394513233a11c51a6a0883a994a16f143371eb0238a319904dc5a56b23290bbd))
(br 89
(br 90
(k 8 13 0x14204b28590084a09480f0682d95d40b03062e6412487e3e8ed7b0a1e816eb961896c05ad8341f252ca4c88266068a1d414fa872f4757da701fb2d99d08295b00f1083e4a525041d83ce631752097a7d0b035721cca0a6f4471d435f69c751942c0d34293a84133a116c3e8699b28010494859286f4a40a6b3f0fc520144a1acaea0f90eafa0696234333f7aa59f4793e83361bd0b01aca0311a7d0d4b00c0d4b337535)
(k 9 14 0x20ab9a414c8a177a22be29822376a1056a96665e9d40225b480a697d0321566dd083bad63b018a61b09f1a29bda0833d7269dba8330f47e0353851046903b300d12d054cff75f435882060a00d2c032fa0ba80601a582f8d928367953411f2d45e0f296413fdd0967e7514da40df664b47d1a52cbd56804a70917c66d2822082a96ea10ec27612be92c610ccec1b17cbcc2b2250951d047c07ec0b21a5084254c8d8419953570ae69994502cbd41568c2ea0104ad94a0aa28164157258824b6933030d2be2996ed4308d25ea653ad84896090824a05537515cbd4d34842530912ed44410d28128a1d403ee095b1f40a0134cc81816568042a5206c5e012900585d4ce8404819a269048284ce8ab882d2fa08201d7a9e285f04b093e34037d184225b05f0a61333b7500c2c9d9f4198aa59ba826892c616903f51f4976a3e5a1e17a0535a5801d994cb48ed2fa5a8fa0500b6aa6e62b414fb423d94c534c868ad0aa3834cc036b664f50699daa5c380d255684a0cac2d62553793e8528a8454c677a1600cca7606a58852d7d04b0a29050760606a584b1b2906c76c266ea6a094ea6a048180691ccc3d2c61128c44387ed3e5b1843ccc04a285e6642763d85e0a6e815c423998c44718909d8624283c3495f4dd0ce1c194cca5ba112fbd13))
(br 144
(k 9 14 0x2b4448217be806110b5f13e8a33044960e75d5a023652568042f8ceb414113b8827716a762fad45c4414bc208283b8f11304220d096b52dd43a8021f1d52ce46c01790143e2d8181a66821dc17112fbd0ea0a1f0e4822f772d406754b7d992d12612c225b7e6116a0b8a8463c5b49bb89f452d90979d82f5f07c5e01a59682f39297d08bba0303444297d008cb308180a2235d7e1a21290b0168b109485a0e45ed4228370c050b5f112fbd1305b8f1f3a80339888ee112f3b052112f00c73111cc035b290bbd0e43e47966290b0307c8fb32d40652eefa03f6b601844668a824784532330443e08ba83efb6a2641a6602d5aea7db5294b2301aae11ef22ba08f9783080e3cec82ea3aad401adc7853034941feb3577d14e497d0450407642225e06ba9ae2115cb61afb820c11705110346b018b6ca76ea4589f0364dd41feb37d8f11efa4f8fa1aea3e81a59687508828eafa4100d75e903524b782044bc30acc7c11050bc0a65753b07c1f0b791940fcd38b633c17d8f5f1420085844928219884790b3a5cc05cf8821a8a1f6d56f043b044928222ca74e497d571d4fa0b4b2907)
(br 149
(k 9 15 0x1d82213c7202f329f1a225f7a0886c25410448209179d8228d234bef414b30d40607e5acd2c450956c24070e43fa8df72fc870d4b5dd4b9930c8c344c9f8b6067b80c4b3499ee84a3b16c8ecd05f42288827c688de82bd0ee91a220443c242d066d25726434d5043b05422cf88a1e114ae3600ff4f452b936f6663444bc142b7040c1515c99458d110ae6a025ad30ab9a87a082668f2c0c17069140f4cab88de858358700c01adfb87a1a1208c0c02819a85802e08d4fc2d02cd47b662386a3f0666ad20a3ddd417d5f033c523858123349f1a5e0a00466636845a5e0a391b01e8a09af89f45113b0cc43da87605095b0243b4b03a38236b238e42c4b10e057129df90e0b1ba7e97325a81d86461afa08c0e1a468230d7d871c8135f04c461a2b9149f5a9684c44bc1123c22198a8780dc30e2a51533230351c4d696662a110710e660d10ee31a0974a43b8998a8985de8b6330ccc3323e8ec531d8787d39096fb7b325a55853570a605990d5f1f40aad34876c2666a295a48a07ec12335b2306a452d8a6ae068a12d5b097d074129)
(br 154
(k 9 13 0x2fdd07ecc1a58a1e5ad6834146c599840f051f2b43e5e0ae0ec2ea766eaccb50b60f1e69f703f661a0b7d0137d02c38130314607962641e06c2177a0166be6184d4b7461a87103f43d6d5cd22d8d2572dd985957610d4101f1e00b496c2d52c6c3bb301d6ca11a88f035b3482a509a5f52c3d1c2f1852c4b3285e4bb51c8d90e168610f0725ba8138f2f3b0721325c38bef7146104c04fa528260710e0215bf712988a5b2305496478540c6b8a987dc8f0e2b54b153344f143ef42c691a46c03ab9a40715cb70f8203b2be80757bd0010b0b426d3da058061c3af6a1c6c05238b41e1ac8c6df40700ee2138723df6f52c34039a80e9201cd6942307c021ed203c9961350e2762587c28077107ab9fe4230ed4a5715e9c3d6c57258024b690a61e25cc9687d0dcc805acb0879a932a53496c8c61000c587ec00af5c4b3ef4eb64c892e2ae4b070d4129)
(k 9 16 0x308177a1ccca0a413047773325047cbc16ad20b9a6102ef45a96ad20a0b2f05e0a178887d1b1eaf52c2f30af42e6684730882bb4496ef0a821cdf4345b2f4fa1aca258ecfb6a01a1c5e86d04f3ae12dccf2518720682ee5e83ef21f9ccbfbd7d0d99076cd75020c28256a9f1a088839a765e324a7094112ed47ccd4685ecd0977bae1a1df5c1f0492f3505f43cb4872f42c79228c21a961ccca5783c1a0b15c1aee830aa7016f23c82df47305de81a02d847705dec2a0ccd1857a08f82eac1cd32ae3086a0af80a1cc1aea0b4bb5352f48507edcc3c5cce50442ad412e63eaf42c090f4a30497af615056c3d0f4094583cbd04178f5042d4b1cc5296c1fe732f7b7d1049617a7de86918773d045045f3c861790906c5761411f0e641f5184412d0f0c29630a086ba85e879ddcc5295ca7092d1eaf504f2325cc413286a963292dccb425849eaf435f48d3e81e79610545f11bd0b07)))))))
(br 107
(br 108
(k 8 13 0x16a0243f222f7b04a1a660be1d1a8794c34853381a1e337b3245f20a9882664d3b3240a1a86a776706bf5069a8b955031d5379370b9413703ee61b83cee825a104b48c2587cb4e4370f86e824a4d024aa0743e051e8b5554c2a8be8a670b9e9dbca180950d04dc2397c0c242519a584b7512c74344b01e3b1d00d2c290e96206128e1d556961481e3a121a9b060397671414a460828ecf46faa81848051e80c1688c0ca52c114aabe06628465a5212148061e3a8e17cbc291b8e80a09948f43a121b8a65a3d14c2623290a4a63a961a003532d21a580a0310cf4241e8dd4c75e4470d457037714d2c8329886066e1e54cf4350f44a5a370a65a1ea187ae9355f050be0a4b0480fa50121aa65a350ed0c01bb8a1094b23294121)
(br 103
(k 9 13 0x72445ef63312c4b0a40c0ef66211ea6539adec4c968b6f69a0eda25816268e8178f094712d044b19e3c6d4d079d15c07082ae6ea601d1c25c295d04cc032585e2d07310dc53214ae49c79683b68ae071634e32adb6a69d82b8cf1e0e4b311043525838961e533703e6a6081b67650dd04a62b8d51e1a9942c3c1db4068854101c356ca5428961a666e2582d8f25839886e034c1655b04cc16b23c78666a0edaf616c461b1d8caf6da9a0583a6223848ab0198a580f3da382c0b704071e4b3106c1e1351f42c17b6d0700604d3ad8f6331e23e0b03b39a807199aa5a0ce92836172980e01c6d2cc40916c1c65209a90a358ea59283a0b0488f0712c0e4662038cc3636a94aa1e0d9545ca64b3a08c368d02e3b1d47058181601846169d8760d2565470901a3603d1cda465396c5b6d3b074d83)
(br 98
(k 9 16 0xeb0ea9dcc91178782b96a09d61055e445e46f6074ede479046079223c968e1d0f00c7a3c8ea98f21045c0c3b0b9e8288e0999c140b2980e22a3d9c14f41182cc945c3fdd6c234501e0aae06be2448e41196c90771050c1070d0ae0e82791223d070507ef2b52b87e790d2d5319c0d388980d8d0594c74e4763ac3a8e32a1c55438751c650e9c858d37b2292c34a706914079ef4d5c2d4b41232921053221055cb420c8891412d2310416168192221e45041652722d90a671f25094250fc573d055f0be4a390b0a4ae07852463b5b0523923454121046169a02e8a55051ae0f4068b1e22a4d34b45f0147c3a19c14f45cede50c210844c09e09180b7b430b68212c8d1c0b208410fcb210aa4647994b45b3285a68188205aa90c20c88bc8c410b68246420388c7b118842d3406c1dec0f551085a3dc88bc5330d66737beb1369c8c34a4149942c00d943c230b4d00f4e03d359447490d1d830167201706f69a018f68e0b0cae61c85a182181a28871ef2aa0b85a5890ab611e3d9c7dec7926aa9291e4b03a068a058742567135545c01c7806974a422d9142cc0c52f6599663e290e87a3817031c81d0e17c0c3054673222129650b0161e87c956c034541239d)
(k 9 14 0x67148822fbb978ee12286f69d411f0da9a338357c670e29a240620ee8870a08410e1869988e0652962bc0c9110af9b448c188732bbb6c290e1de0c359d36c28cd9c3311c0c871a20673226d00c0ff21290b0beee1997c4726818f8094840abe239481858d308c8746da06af87287b690c1190c1eda420d338700d1f3103e625a0f81b82be599661ef2cce84210ed163d93e56c1a034cc118eded6e1705b41c530bc4105b8806a73221c290b2110e777302c84033102c85876d7b230160a059c8530a48c2c0168e15b61c42918ee0b3908c85050cfd5c1ef1674bd2f63422956f50ebe86154473b4d096872517bdc181ac3af8339ac392c3a8e420947c2592ce83b2f258063a4262429344b43c189d1f19c530ebe419860f9d074851c4b0e4f63e03b38079d10948063a623b87ca710b1e19e3e749a3e0eda46178cc439ca185e6205a1e29076d00181ef5cd0c076d4d0c4be6d0e4a431368288e6d0f21570ce1d0bd7a52620f87b4d076d03a62079b80e0387b6928721c896478621c0ef6439c94986390512cbfa60e4a42e25e1de9080e10c3b241c90948258500b0ece1d171541d23128785e078381e17884a61c1094a5bdc18689845c3b992c459bf8696664796c966214c1c78948e6a70eda1b8b6da4a03c6e014ecf4bc291d06da36e97946161bacab6571d770a616d972c53c16d148ae3a0e2fa946601db40d8edb684148741f3a6b66282ccb14b6abc3982dd00a1886d4cb46e7e1d03c861996c8c23219f876bd13294b21b5))))
(br 135
(br 140
(k 8 12 0x571ed2c5c878d8570934ab4ec1df5877921dd68e83b074c8030110a060994e0252121e04ab4090d01c1203571d5b13205adab8e604a281646960b84484dce4c1646378dc16044b40137ad87ab8e82d488485737849a4dc16c4a4404adb78e9da181608848121cc04730b7b02cea058791a580e588342409e28178bc482c04978987918e80356c0e02f636349220ba444c6e3a39865b124c46e6225e0b40a222282326264986cdc7324c44bdd4ee0c870385b5703c37071b050917b1b8bd5c87ad17c2f07753b6d)
(k 9 15 0x1e4f07439904de3ab6766e178ae0e148576d198f8783e4615d265e1b8da5e0e3482f569481669149b80b710bc7db55c044be0c996285e3eda9e00416da4a1e0a08c3c6603dc50e0c21e364a07a79b827069601504b08798ae6ae0ae23132f5686c439245684f149382ae1e663492c6925b895a1b2506aab04e986aab0d54e0ee6ae6e831d264610f878c5005243c049785e074162ff1610f532907c3329c2474a7073715a6a1b83b6814839b8ea178301c0f56c6912371f6d4f2b4071d55a3a6e07c0403ab9b838829ad6b692a0868b601cb314c3b680ccc01b09b4664a06d6c0d309981605246160380c04036973434b0c20586aeb22214121e5e16c3ccca443e9a141a17cbc6f61532d8cc5b24839b8350d0775b232acd614660ccf1530d1256c1db40ea960e6e198027556adb69281122da7ac122b9b6de1996c962403888ae4b099111442dc90a336f572c45895ca466de25693700757116d16cae2d84858b66917c428256c661f0e348cc852143d6c94050d04691055d5a00f0eaec200c8757093aab43a838d7733787b0ad8ea00c82c23e208265e75291a55a629bc82ae16cae0e12e1c82690f6137331a42dc381e82c23984682588897c182f8cc330791872090e178224187291047c8c4391d68b14f97c443707756d3b7b))
(br 139
(br 137
(k 8 12 0xa104b57a3e16842d616828e8536b0c4420a161ce7c310be0ace9e0310ba30447dcc6f4d550ce9e17c2c62f6028be168a2e02278e6aa378f5141f85c8f1152c2ea63e5a12c3d45268e8149bfad925a1e91e0f2c534b45c7cec05935ec269482c0b17450038f1f3040665290e89a0bb9550119ca63b05a9d8f26aa80200948066e8a2a8168a3a10956e40443f642a6a281fb3b0761dc7b3867d3455f17050908a82085127600d554c7401aa808850497d9c1a9b802370309a02be1b97c25145f0066e3a1b97c25541407a770a278ec259c006640c011125a0a3da9c288f0a80cb425141aa8e1453f58182d150b401a70309551f69)
(br 134
(k 7 11 0x7b2f46f0f3317ae60ea6aa8411f154423a00aaa1e1605525050b17c237a02c9411bd1d1307b41890744c01878f68216022e1cd3cbe0b0944411002397b22b9a588a02e148a03dbd35547400922721f0942d6c0145410905b013a68af60256c8b222290809390b41112531f10ede26b680894c3877144c1d148111d1321bd23)
(k 9 15 0x13782c418486f2d41b486f69358096f2d1f02a11054a4d64648c185811132982ce40b1a4a47fb122525a02e6129b47244a3412c2bb82322022980f6f83348a6ae0450306206af222216c1143abc8849c8726f0e48c17fb9e2c37ab916891bb48788a259190e22d24e55e4404a448918e404ad8d2ce4a7a8dc29b78725323af0465385770a64722e60b70a892308cae2214cb44ad2244ef1202006bc00ab92e44262cc91a412a6349292212c480878f85b8516ca4be298e55c371492637030117c2901a1d6c242d0401ab82902ab8880ad20499157390e42c252282848088ae2655ed5bc741706e3b6a20ab8592804dc83a0bb50742241022be370b02db55dc4088e9b4b52b81104e5822091d2f8b859282878095b19830c156ed5b4208091113c91a56a522bc44d2b5051d3b0dc11390e8113903a396f0dd055c39b52902215e349f11873901e054736a52de1b888e898be4397c4443b6abad416f4840397d5c5f17c44132fb68082e0ddc55c2c229557c5f0b17c4424210251416dbdec390442a1646e696089bc6f2904414171260a1c85ab9729314822150e4242c8dcc058b884aa05804016f570f1d08a6e126da029babc382db7899a444d381c447402818d2572921c440a5be34a702888e8de2d052de6e489bc3c7c24ec6d03a26896f00c2fc39b56c3707885bd5c225bc42ade2898291d2123bd4d)))
(br 103
(br 147
(k 8 16 0x6f1d0371d1ac44973e0dc74976a621ac149f2f88b68ced1006ca4b15e9cb4412502d4b0beca4f824bece232216978693299c0e30a0e491a41088bc5b6f1bc9420c28455c12c281c570f612d3753082c223d84ae0e0d4965707290064b00d061441258bc4769611bc82ae6e6615a91151b95a22ce488dc0635a586b5f111317c2d48819182f25ef8065f16c7839881322d9eb522410be826e0c68c2d245ad7c443585a6b652f1b83b6bd8038501d5cc501e93055f0bd2617d940b8a08d0acab60eda17c445a089280a0181c0a220b446264c932c44f0f0464cb44a07a4c93076d130c5450464e14dc091ccda0e0b8122aaf8782d7393112f834d)
(k 9 14 0x1189e1b0d31044ce410446c1882c7482460745b41ad259d074134446c83262f83072c28324c833741041e29ba789e822a88d063ae60e4c46127a0802c54223a622164c5e9ee6118dc038459cbc6e754c16a98394f9d013047825a062262094b49d1282262ce148c26e094dd2c1c6c4e8ce0683988da33c88cf16a69e56866312d94cdc6a0dd949d3534b386e2d8d8392834b9c883e1103b68be2b8440c5f03869885b0252e44173a4682f6334164617a785a32644912d417b0a4030e9044bb5613312c2080882de1bd04b52d53571040a208f80fafd04b5ed3c17d5d0496378344b34a0bd84b0d1850a42b78961af6b64a6e17c440466434994d0346ead250501a8f86912377b4f2246e2dbd92a0b68090897c5c3a0744c94338be09111302d69374106a262908a5a7811891b8112faa80d371b132290886a78288508ad3325b030850d8d05838252c0bfcde04ad8dc6c13024bc2f0b231d4d830741b84c14059a8ec18aa00d546c4b04c0711058e91a682209018be33a38522fb390a1481e882e6ae64999caa076d0364d990b4022e220a2950b1a0488a582214844d4294b10a6ace829e57ac4aa0885f1b0d5542aa7888287497ee07cd496671ed6d041b2a8ce5b416d259d0f))
(br 147
(k 9 17 0x3a2f0443a626d04b618701161830921eb43980f123987c18ca15e1ccc6204411097318c194978aead14b6bd81dad03a030f5701db42f0936d03d26e65e4617b4832949791c0e994bc44260d341b805e7c443c975b0e12d84240388a8f15312f46f3d8786e09114d33e5a91e450731c91100e328a91ad5b4338d266092311b0e65610f36f33b5292f20c111b8240930ad41faadc92d41a4128fb3061e0cd6ade5a98948e9083a5f0756c092dab83ad2044bc110bc5c260c0981cbdb409af81204c1813f1acebe22092b612694108f070b67c44c4bc5c168b87411368d2be0e92cc67c03f14bc3a6d330bc1783b680709988eadda90823cb41c3a6209a3a6e21090328480c74dda5e4048222eb50f0256a3a2d4223a620225e6201206dd08878112f208259c857c4104b0e6a048624d1b128d62d5a908e9b8365de4cb6330f17c6647adb38be33214ae5a23cd742ce24f745f11132f24c5b1987822ce82db5a0a088912d413485eae1bc3c0e67611044157105842f00e5e416116d5d7ccc2f448c2a62b9a55a438b623d9b9b0878ad05b19a39cc3d861e44060ceb46109849a52c0bf255c67690aea6349999d8504dc11979895a9101e0883c88b6492303c6711c3e46b61c0391a0b68d2006aa1eaead2b56c0440e5eae43d6b6a680f6903d84670821d2fc91b85c030f4018ee4c2b483a1681c091db11e2e6416700343d88e8223534a1c82ce6ec2a633b695a13ea63a045cc078f676131791f)
(k 9 15 0x12862256713a4a1e0781831130c48c129b8110951c26743d2c148dc370f534e807310034b3a34869673243cbcdaa69e13a6a6967038d25b36896672dce87928124883d84092f22422da089895e04c883e748d040b424c2178de5a61024676925375310ea629894455a016d00e0253012010f55004553381c249674ad004450d0731790ae3718b0a0c03e3fb46b15263a258223a62c33a1b48d0625096742315d6a02a0c53ca231223ac38a1b89d2094809291d237113a2217dca0a1be4ab83b6a02a3b06c31a421e0a43e388be3e224607c8c0e054ca6e31454a47584078448c488dc7c1f49aa8461d31619d057232c4b1570f1506eae170a48c710f1121bd03736844d43a4899c3a121ba74ce1acdd3a3ac2aa0342fce8b8893a3727c6e3381fe179d6b6123c290399c3a8a12420e8739f00c744ea3c5c1c4439cf81101b58e81f8f23c96d60ec262f20396d3a02a06466208c848507ec098040d6c67060c223150882e33a52102a0103259d0f0c44a4e9a83501ce82dce92af8728729231846e31730a46e11a0c37ad049086e8302674943d040101a4aa612b693e092b5b40d309b81a6127eb48f22934257c840d094259fad06e1a0e6235807a52502e4a6703808ce1283848ce55619d797b0b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed3 : ClosedState 0 238 (0x10000043004000000000000000000000000000, 0x100b0018400000000000000000000000000) :=
(br 139
(br 117
(k 9 16 0x6e0a95404722252472378461c0337844244c0a846245f3686108b99bc380f13324da18a98113257ebe6d0f1349390be91b308ca655394a6b6c22a889bc241fc811891b82437853f1130ab333ada08f8264d80c91090621ff131f21c6e1b7047d54070e4626d1f07c2524c92154c412fa14ce1c907747c5f14cce1c034da3d22127efa1b83c3703c4c2449099c81c8547c135e2d87be81e7b136391e8fc0a12fa4e2d8de3787c299c13390144e7b0143c05b4048f804298f8091f0f910893f1f7b0d707add380f2949370d46e29c0c5381a484bea08c813828490e05448de122621c126d5b03b12296f03f1205b9370226e088b637aac482208849b8f8e2025bc095f36ad81204af844daaa2626424aa1111202396d024724e0a1e024871cb7802da260aa1f662a88812396f368fbd815018f8bb0e0f9920f02818483f2abdc689b1f04a1c09038e42e94c3ad8018a8f8250eaade1367a4d81849382a89c287f0edafa9a1b8e43a03a1f0e049c844da26175bc439fa0882209980c741343844e4a4371486e2936992294113a4812149b61d6df41d2482401a486681d7849b2397d2707d331f5761db414841b84f5d13029af1ecba9b1a1b8ba262209826520793444b5cc2e8287efa4f0e2bc9a7a16b2c0c4d819331b0a2e9ec1ec21e8069b132075e0a4e09aba1ff028884808909b8e4391c44f43878095e093aea68721c04221e38909b948522bc24f414819ae213f377d4151)
(br 107
(br 105
(k 8 13 0x29288291a6cdcefc052cdcc51313d128a6168d3ba850f1485224852d21e3200c3c529ade0184eaa018531a3100c9d247306419152485a29036f052064ed23a2482926b49469c2f94828538ac694e4e1144ea2029bc4e42be7a2f86442510424da70857da40528a143a2f9397e45f054a45f051a4a25b66061204252921494429911547f7ee62f83e0f8744c3c3f0fa9833491faa49a1f9094b7828d38985d2129278703e2a3b87d7c108a9481985032de3e26aa944252f829a8a2c9166420a29030b11e0b04948f41f1ed7816930521642bbbd86a32378eeb6427e0a40d0e29cf42d148184a48dd07d7ea41aaf8123f29210521cee458f88b59d79dcf4018cc3d1480c2664029ca521eb35d215141)
(br 87
(k 8 12 0x2d598a46e8a4cf52be1496659dca89889a00e16a4a9676d1756a02e4b52735f364525c884fc9c5d129342fd18d6a5b61c168183e031e884b314b9af8cd030a98bb92891e07c948073610af9e938481f8b07d4c1f36d48422884a420654b6952216e8da518b01f524a019deb87f434c58946edc8da3f8b1d896a4a3b21085a5f490a35e1290b49ea092265818fc478d544be04a3e6cf4448aa3c7e05419549a832ce2f5eda01a44b90d544be9b3d0850fa33cc65b54c1a91e07e60b8da1e322f9b467079a90a2703a9250b)
(k 9 15 0x1e8489a3e00c3e9a2114e0321490641f4d10b481f7b109f94852348be4579261cab922a806926914898787b1f1a43751411442c1d1cc3a62410d41d0300c3a1fd0bb907e161fa0c89267b0ee0b7b730161fcd052066e00da4743dbc21e140b0fb3d4b686d378dba6675b0d25b8b498b60fb4879b403dbc7ad28232049923e3247c03095524807b78fb488f3ba083ede6d3f7b07c1e07deddcd723ceef68218857e9eb8d2ee827aa25aa6379b47741058120b1761d3436906a4209490a152453058a60e29a08a70e02c83a25ca44daa637842821f859b61f2431209b436bda996ad936648b6cc6f29048e66d871462ac90b1bc4e0b0063e398292d03099b43a6aa83a1f1dc9a298a424211d0065221412d692307a82870f4876faf10a4e3103e1ebe2d89109324dc0c093d41490246d074382916c3dbc872736aa83e0913b4a69d816378781e0793a48271d6903782c0c266c82078a62d87b79b43d414903c078f81f01878eb783e4296cf505a46453139051e1390644d7106143c412f8c10b06e2d8541030270581cd82d031ea08483a03075ba925)))
(br 102
(br 143
(k 8 15 0x8408574df442e9bc38c21e9ddac3b9e87ac26b9ddac5d35cd73bd98443dbbb0e98be3d30844bf30fac59ae4f044dcc21e5a3e1e87a376111ac2d616a615e2e4f09f12a65a0d3d75338d79e8213f17cf42c3f3745a2e90924d2066e0a114b633710b50e13ca62c0aba22cb50e05770e35e374385b03198286e1f21caf8b21cdca7646e9ba78780a1f8665f29870b010223dd71083d98615cc1100d8575dc478882411771dcf42ec79dc090887b0866479dd74845d198ba11610b65d19b894e7307f813167a0cc3c06bca48b0bec773d1160f8f0ba22ee0207b77d311e77d38b17c3d4c6617c3ceebac23e16c665d0cc063f5f2106bae47acc043321af050be3e0a65f1f6135004c206078040f61290b39)
(k 9 17 0x44116b1640ce2c3ca421d6c92532216923171202024660314c888040c669229d32925b099129390fcb630a48c2d21a50e1e021cd4dac3f001d31994a4812015b061009481b4ac9b91e1d66ba63f916512370491e28c13e33233853f052120481e8b8f0261e146f335b0246f1bcb40200adc4853185640cdda47c1ba986104949c88b59024e4531ca241247948de14fc1f0030a091bccca41b827440d6c2c299647c1b5647c0236c9c485219cfc252cad8f8116d4982c883756ccfca4a010de7e5cb4812695b59124d20a6e24e14b6215325b03090b6071e350b0dd01adc8829d3ad8036977370dc035b0b5d0379644b123e0185803af0114e521644a01af03095b0040119201913929492bc0108b686a13e6446440481858926e0a0084a129bcb433018e8220312248444ca4966b6066ed21e321c85202428247c02bb88b1f00bd85b1f1b49e0a1f121247421c8ebc92da0254c12adc48f8da0a166127209402123e07f74220a1e448244611b687e49010a4e5ec01a48be6d05939107c3b291a2060a298a40a0765205030a4275ebca70891216a98f876012902c880e110a6520503773707ebe4281e3c09870babf821897c2eaf81ba989614915d5bd1030ba921c722708c66379ac0c6e00c3be4832221e925980fa71fd7849c94806019f88d0e1a8061e4a1f80c0929390b06e06058dc1c05ce6bc16121a4dc9e05c942c6484524af09390f0af6d0243f5f0b3750e69377124caf09395d0521))
(br 97
(k 9 14 0xf4b2164dc59136f04c1302819723e2224c0c9c01a241237050b0b20225132d201ad8693300226371f8d6f0396f03271a41c898140c25008e40a4280732d23e222e4031b928285878a70484e0e44f440d6c089a211030f695d002ba5b025a43e2c8b9724295454390b42a03050916c1e02c9c6b98130186e13006347c3c348986881b49bacb788713048a43b0781c8984b9d385b3783c4c68879481da2da6245b2a8761c87b489d381938932d154d34e29d540b69e2426d205030de2648ae4022ab7878dc7c445c82812720f8de0652029b85a6822291382c049c878ee18826afd1058af1301030391a27875b03b03270e46112866de379cc68443d249301e4a26018242c173a2066212859b82d482700dbc164a13806220dc942c14138181446b785b2c5c40c9c0311130cc06167208a1c09d38092905d79c8128702c27059c81ad852271ac4427089cb48132700c2c0311055d21)
(br 147
(k 6 8 0x1b86e1baa92637054d05a0998423221e148132d4887a680a0d31a52029a40c55114d3709)
(br 87
(k 9 15 0x32f8064e1662444590dcb3e66c93cb35eda04c046e004a4511f5f001512973139420f93d444408c88ddb61c030672d0089e4a3e004a40ce6270b446bc7317ca23e005459a399b8185a9111b3090920ca8922122213c44122100544a457a44b30309566221208813226e8980af9b4e448cd8dc1bdc8844b5e1b944a1288e45ce76609472be12cd84a01094e4095a8666ccb108041925af17112149b27002a244996010ca8cd8dfcc04944e4128c80209599b1644a0137b303259b909cee4204ea2198b13564046584b144e4b5e065184e0638964a1448de2ca90dc6496bc4d9371382064541cc9899a8a39317c33122265993123703f36d0b044032f845340300d7c03270bf5e22a224c26379b08b683689c9823c4d7c2787d7c440544e436a68846d931ccda6e0dcbe0273138015f11518726c9b7303e7307caf87a3f272cc2d4d26e34b314af8a20110938185a28884e416a447ecc44246d17c241911202a96d9b26c4d4986e392128af8be04e6c64421c8dd36a3e60cc7aa236898513d1b86edb72509446e3921af064a205d7e3eccd451084093d26c050b82689273657a6eac7396144515f05e6e3ccb090bf1e9b01b30843910af842da4e060334209170183210d091206da048d61707c9b4073600ecc4f90852651395f110b5d)
(k 7 12 0xd2144b47c1720f185447c511953c90b69ab203fc3f8d488b6460ca4c61515314555ac2c51144b41a4dca457ad8294d691317c4e26b489e3e17c4ed226a226d4417710b8b04c3e0fa8aa8085585a69566909a260b090f0d2271305c985b0a5a4248430898459869cc129da57c4c041dd857c0117d84447c629098a023bb0822011afcc01b3290b5139)))))))
(br 109
(br 135
(k 9 14 0x2b4ad7500e5e3883e1c1f4d0441f0701ca1248547e670e088ddd5ecad07934070555a66f60dc22f6ea078b64d2303979d83e4d9782f9b0b17435330bc6a23b5872b9108c321516932360d95e1e6e15e49292bad07c1681d42360095bdab44d1581c2b1937750c55b1903c1380866d67e0c819759b5b2b0b031248721cb43c373a8170f0b3502c058bd5a1f8a568bd246e0e1aab45e1b0eb5a03979d8170b05c445f0dc0c043d34b505eb49b0eb5a0b03990b6660cc572c01290f06627ad32c29da87ead99270b05fb5d4ed4075aea6a5604567429b568dc170f978b362c68b308e28b858a111017ad0ddd4d40b1b81fa82f961786e0b35113360582e5f42236aba248cc1d56f066c315d54c1e520b62e164e56320a21e8d4e2486651888790e0ffc270bc492416b4d401524448508978711f81423e22aca40b8a1fa4d68526e0e1dd0e030fcad05355d0d4ccac11d383e873510e6a1a0046f4e3524cc8598f9a818ee493442d80ddc22a6872311eab1fc807326b0a0790e6a665687c16eac7e49ad0f8371fd6bac585224c883e5e149ba983bd84912489249fc2bd8226e052f6028b87c44bc028b86ef75a044dc028bd681f0b8897ae8ee09e64b606029a958222b634997b290bc9fe008441105a10f1941)
(br 141
(k 9 13 0x326343f0647167326cc14ac06e3e1f5605bd01e41210982b8735d06b4a10b655170981833a64d6d4130781e0599032b0e2420b8796a577a164e0447c6e03a14191113d681659878710b272b0474fa106419350195832c4cd43cdc1b8781e270195d6828221f0221e6e0acd46e05c641c1911ad417509a2b0510405753700e6707828493515a08055f104dc9a04e060a56eb5a76158649a038b7460bb2426061e09a7606a999a09eb9bc3f061460838030f02a680e0f03cac322a0ad4c030fa9b317c0f028386087afd496a56078cb38199a842462a00c1d36b626c0f03a95505546478cb598be48188f0a8bb24d4142c0f1a99c19e08384e470585f199a82909345f1981c422b1502e274d26c16576a519466a028052b355fa9871dc3e1a828274714c4ed61a82838274701c1484490ce1abe1181d4a08b3031a80ad7d9819356700c2b0c8a85f09878269b37823e138aa2a0c86aab36162f8646b04c3c769a0d71e1a2d56d346c1c1586454850c9341c2709c3c649368f09968780e1327d709dac0c0c81cbe370f0be824d159921fae6b3505757d)
(k 9 15 0x3da6ef4937d330550b0a416fa46061c8ba0184473320a166111f09819180a1741444ad08918b8ba6f21ef45b0980eea4387c5e4885d980e8721c6caa43979480e1903d546b2f17237d00c0f304231201c06b6550bbd005818ea0eb626c5b4d8581aa8199b4391e75072f237d7b001004e46c16062a8035b2abdde9ea210d4e405deb588b0b224e4562e18a930b8b11206722b13051360fc0c142c3a8283a1df49c0181d6c071e8280e5513154fa17c4407ad058704c09cd887c9077d04426608441c14bc569f45a0e0881365bc1d37d2d071b07d2d9b03978379b00c455406e6abb361382622be1aab49b7d03d265b13030446a5f2d8382ba9da682b05d53192682ba97a098875d21268ea390173602e8445740bbd191dd0e2b5d66cad14d7a710b0275aea6a560a4e0cf0e52171dc166700eb68519530150e01c140771cb00a5e074394ca484268382a0701c142c0141c469a2b87277d06787050140eea0cf0eb60cf5aea56c382866874dab429772f2b01c7d0dd5a1acd96c161c168382216838d8c535089265b0705751d4263e9185b05072f4d3bb5)))
(br 144
(k 9 16 0xcc02f134f5a3707417502ece1d19849a70eb4f8229dd5041df40b01c3a2481429e9ad81be90816410b6330ce6504fa5a0f8030885de8980dcc807dc69c35660688e9a080d34ecc7c06968d38f06d3ba853d306e64665b037d07511057a01c74410d751383a538cc1d038f97807ad03a0e5eea7607ce40e07c1c1323c1a0e23c1c0dd4ec330ce647306c215682ce6a7a612cc8cc0b4523f46330d0741104130bbd516114edd133a8a20bbd013c44144cec4930428898885de8291f85846304944c7df40d14665057c051447c931b9eaa2ea02ea37a0947df44c598a5f444956f414ad93629557d0b23016257d1f5267624dd46b23be842524e3a061d9d4723e8fabd9b990bc49a8de85e7626231f4763a6615abe34d440dd40f814440d24cad06af828a2044c2a31e06ea76138ea08829d8e852478344cfa9a71ea20ea49661d2fa726d228f29d366996d362d8f51029240df41f0a27dd30323d2451398363b5b03f1dd6ba91efa498fa1f39a996d474c753e9162d92a8cc85e0946dd4257d0da734c1a1f288a2ea179445175a72b4215129114107a904e3a0280a3a03ba9d8161781c09ca61749a71d7d21b5)
(br 89
(br 135
(k 9 15 0x22559a5d4378983533498716c662da6819c38781c3461398e65b4d07c0e4399869d81e191d41bba439a417da5d50e666a57221d714010a84cea870d04cb319d68ba199593269268adcc34b9974561aea128fcb312d6859a8280a13144363095861d113166291a5871426d6ebc29696f088789a473784464245b06ca24d07052612b013292b6f16c6b8da89341326cd2c256e732629bc6f2b197509402cb14400a88780151004149b5b195d005992d9a2661e14584d45b344a464ac2c0c56af856a8ae89207d99ee84401002ba1243f25f3304d3809290cc12c2dd1f0c225510255ba2491cc2930a88c256d2062b402660488d087830a995a335b1a6a61854e64665b5108e3f750c2a6521b4e0e244fc3d9fd687e920ae6466578de258d0fad8660a43fa2b6d21a4023f2949031bc1f2b40269290f064879794a98d249b3264291af74066e8ffab2d6e9c030f81f2f5311194102a872e81c5d3508b9853e4d590e115d02fc96908848f803da45ee62a074390e074100a928720ee8d4cc730be9cb5048f8520f1a47c0c7743ad412345a45d41035b0bd0e4921c83ba2491a0b05034292343dcda4d405075d1736903332b18a131a419f2978fb798a378bc163ea60cf94338d0cc4c2f00c22821040611c9691f0f1915605730195601b48f90e0690e0773a701fd169035b4d1d)
(br 143
(k 9 15 0x263141a66920f8a4221201dec7a6b2f3740734b086947cd01c5e477b7504c150091c19184225a3e2fb442226121d94cd3239a607b880807b4b09de28531d9680447009485a131134c8e0126cb607b49db0b9ba88e198448d9b0111c9b0103cc24a561606439a29b75034f52f898e621056660d25ad0159da6b9835d42cc94562aad0b350cbd14d8485b4d002072973752ccaf006372c2c0c1400ebc07018ba1a8380a07669ae612842052381f5319929a858771aae8e23b1a83826330c81c153aa1c57ba159a9286be8b65d04804899088835af10e529a00c2585cc19b082683c39490fba110d0a633a93080ae8948f6c2062fa840622177a0123e2fbad980c018cd0b32035d43c1f078fa1aad19dd02432221082207c8d3590eeaf822133214cee21a707a90ec3b7517a522983e36bd2d990bd7117aa6333bd909402019691dd41d85aa625d91f05878a503cd63b5ea98be4775a7076141)
(k 9 14 0x3710fde8a105568443e030f033b9568fc140f8e8195928a9035e807d7cdad97aaac205a0603cd603da4b54d045f1985a130910aa6837a29904ab2ade85b0bd8055316c8e34808d21b2091c348190405ec34818d282388e83a5b2a86c03691a482f65aa6c202e3403208f8411f0d019a7411c4261f035b00a1a1b0441a0c8d834af8687a08de0e814345f01a095a992ba816179a47e036f07407b7eeda81a21019ba21b503a1a0e959981b0a325240a0e0594e058f8683e036906a1aea01e9c348cad47c29c3edf360775026756f035b07434b7819087841034d5d400a6975350e959983a34a08696f20bad39a65a8de4dba8d82ac9490cda4ac823e549a47554832d2216f0353257d0eeadc51d5bce501df40a75410de0607ceab6030904c56a08e999580a0eb48830a0fad90a208e998680a0e815d475198b30f338756c1d4921c2f05f36eb8a26c665e0f8cd6dbf740500f6933378e8c5050df6659af8e666d2ea6a576a2f43b4e030741d2f330d2349cdec3c1d02b8749179a43ccc0bc74342f15878875501e82d22f7b53012870f17a12ce04a1dba34818ead8f8f6006e66f20bd81aad078aaf6a60387b7337cdadd583a5e0181e4883d1deda5d58404412aa69178781e2f34be95a5680dcc141d00c3aaa3e874bc1d690565dbf01936e60aea3a8a5ba030383481ba8e81fb51a42f5e8744cb5048f8d2eb4e0480aea69030f5b4d3b)))
(br 149
(k 9 15 0x5f3929432364c9583a2666c26f441048e4992b026f45e84cd928121d1c7647e438257c0884cdda8169786a728217de8224c9a2ba4e044bef44c03c0d1385d4f1199bd8700611130110f25ad00e4e1309c0c1311bd090a41a0240e5d4f112f0d40e2917e0f4c9296a082a8803992e8ac27bd044508249c0c8200c26f4670e2993f07332064e564a02e221e1a9583505bdb50a656416111c1304cac0d7248fce130f390d42600c4c6a561c91c56e08724cbcc949c0c030b88878286135411043cc944d9927031522e0311bd510ac71bd3d97b6a1ece4a6c20391c13390e5040f007270319b8dea8948a2ad03209250b888995105d8a28ab49c940c28a980c88da8350187a882ae87a2b414d471308c956a649c9479a98940956d095a6aa206565a8064a00aba6a1a81c0d4412818cdecd8588207426de410f00d095b02832090eb4a98120d2953282a2038134902c38a2161444e8f0900dd320a88120a0e7a1a65b8f0b16c2307e984e1387cc8481af8052889c34817143d6f13818486a03c9c0c2e6c03ad2050f095451c3481b78538d2061e51471a4192f1f869091a4740dbc26415c4de29c061272bd2708c095b11ce27e1caf5442ca46f1780f288a51c1694b79422b0640c9c243516ca205030b9b4d03c0517d4c6c88c2f13391ac0ae203afd4ca7140ca98567a298e80e95a9869a721c471d330f296f07e52160481c193f14e3f990c97a39098794839a71d27b57d)
(br 84
(br 154
(k 8 12 0x12815640acf63e02d69d8ad3b00a1e2344c0b5a56b25695a15b99babe0abd5187052b23757c157a5e2f4b43e1787ed4131441904f5cac7c95f4050a2762b590b2576a04c3d5a91002a97103610ac3b01406a22b592b42b9100eb62b036173069130f569120fd6818298c92beb7ba8b256856327a01c957a3e0564afa28de81956a88cb2b59053507c16d46f4288c9592832009754475e58ea01292b591ecb255056b2ad03c7c1fa95161030b)
(br 159
(k 8 14 0x2e8a2beb5ad07a2c89c0c5111ad09051442fa882af47c2f80baeac832a2220a5e0781ea20b584b20b585cc59270bb6aa92a56a7623223080f3db0c48c27313832a911910762b2703ede7b359c5842b59ad184d32d56871617304a0e2d3888a8818a90b2566abe0acd49c1911032b25e2789c272504e56b35a35cb55a2f0b45ead730945aad164bc454415d41cc730bdbcecb42719b502b3d0901c7c0c832567a018af1bb6aee5a563ede159392be86a050daae8c888a20ae45642b253505051d30326a564afa0d5442b16d847c1a87cac66f41f14456e283e917d0f0443e19bd0514c8cd989cac9408daea45d01f325d512b0b63f7ac2128915cad8c2a2ba0ea4e6114cc8ea464c9744e6135052a25695e12755b192b59030b)
(k 9 16 0x7d02849397a16378512cd985df804be89c769a1db080abd1da895a1d9782d65cc049397a0c82a8856bd2885813a6944510b9284be9e97a2c81909270509a12fa7e17c1437978c2f60bbd08d13128389b6afa3e05a263e0984a0e9aad0b416270ed6a1695584b2e72211a9aa25901e9a0497d4428cc84d65cc128993828071bc4e08cb4e21bcb44dcc25341f13928e61d895bed5f5d45a95a1204cb44a0eea0045eb2164e62c8949c25d644511ec7ef40a61c2719053166096838de598a5cc4e129a1d41c511384eea124a458ce4a459ddabed385d0aed47c514395aea04d44b22edaaf85d012b426ea4e0a18a6f874d0957c3a928c83b5d07dae0f8783eee576afbba324d2239be3d34c537928ad59014bea2020655a020a4b402b2182be62c6a88324e0a0470fc53789c941bf0614731e8145147b305ade50a39484a11b893a6be8480e01168147111846073b4d145220481eb56416849420096aeb08461d8125f23c10ec4652008be29511ee455ab2112f6512d24404231d8481d85cc7d077121dd6fa9c5bc010284a05008781246028c84a0e4eea11e02bd5130894610567d99252e8292b1851e010c3a225028487acd09ce3e83f7ba25509cf6c21d45dd12b5900f277d252322c4a0e1391a3aa3c13162b413a2049d62caccb234041564853aaf4592b0047d6f0f25190b03)))
(br 154
(br 79
(k 9 15 0xe47d8700c17c682e28030d61c7535df41fd41accd78063a838af1db8c387b98027d1c4135791c3ef42c4884cbc23be8e8de0e83f4875b05e2a17c3b987da8562a4348182cc5012b0f750930e1047c875490e4934958e878261ccac158aa1c34823a5e761c4063e02672911f05958710de29241c8f82cad040ac930e030bc56823e76f605f23878f82609b98082b8b004721e160601ee60986c38af068785de8a6a507dc417c7c166a29af47257321c80416388683e3b1c958781ead1a9240b0a732be490d0741516105e760045e008bd243c14098ee240bc162a07c143e28015684d6271c1491d071ad073147662925c474011780fb71006241780f5ae2921e822b5041787c2f348041513c51d314011f410f19049870d0185e761a8920e1241d6c24878ca0bd8238042c0c0346dd45f468084c9a43c321a034761ebe5e0a184053747cbc870150878668f82d84d4730796c12585c4341c0f8043c650544018d55aea2497c6924a0978613480632349aa08f82f82a4922690312504041ac887b17c889922130340a412f244412fe704c132f0bd85cc3e1c0645415238b65fa88c84f440c51350b092691a40322249a44c3c4385434825e04c3c6b5300c82e35a0b1d2b59)
(k 8 12 0xf86b9ecd5f61c168040c3aa1f7417143a835038b47df6cdcc050726a077d06b477a161225e0f8795da8ea3b2fd32fa098fa0b1f41732a63e9d958025e8ac2c8202f7a1796388b60d13082565e86ccee8f3074cd9a892802208a2061600c050e0021f990043cad07744ca0802751d9325b417b0160607a64360a0796c074c86a0a8d9ac8bd5100602b25683c072f05e5722248c53987a8818079cbdde862ccbcdec0e43c6c5e5614c721e079580f03b98e239990d51411f03954a880f5b11c0239512b030b27b2f02b99350d41c158187c3c0f39514104c81d186a82a37a1605e5669910f6510134818560e47c0ea269417561))
(k 9 14 0x41391b1e8825e20de8822f0f45e13420250e1f0f03c8717bbb9806178285f7a39110b70a5d0245b852e878d1771dd74110999412d1d4732e97abf0e0b350ed0e34c6dd4161e86c16fa168f4920b43c45044105de8380a1d0364efa0eee6fa0b1d41a5cc75f4752f3b0360a0ebe82c9caed4026a6445ead0691261e44ec34c89b25e82f620834097b01b41ad072a55a0b4240ef606ea1585e82158e8563d8bd042b1d3901d0d158fde858a707178304d25a22077503ce416060887d5a03f570a5d351a6391b990bc2a4b7347c160585e35168f9c8799a750581e1bad0741034823901c2ef545841f87c1605c3958510481dd46b03858180d089d436a24882b9175ad04f0f878ba321a3741aaf0f87af844bc14308c322f60d8360f61512441a81c6c076151751bc751fc88a2c216459bc3882c88510705b0d6805e7145c4f61f022ba09a110a997b232bcd61f03d32f6325e8207d8434a0c889130d58580d05e2816d6059040f05958c93087868f978c25f80ee7ce1780b2b616bad1d59))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch265 : ClosedState 0 238 (0x10000040306000000000000000000000000000, 0x4b1098000000000000000000000000000) :=
(br 131
(br 150
(k 8 13 0x2183f69d2a4faba089523abe03c5cfa0e1982403d0ca7ae3f7d54ed8c60b04c741d2900e161d048b84913058264709a910a7a09b7ab007110b04c0f03a744474070c68c24077d2ac662384426dc05c2d860744c13110f25a96b0df33e08380e22248dfc10708a1a28521303c4e3a0883b1c0e95e47a1093100f85491245f87a72843a07119d0101d6e0380845b947092027d044ce8b26033b96b2f888136e6186b148bec9c49c7011d3b)
(br 80
(k 8 13 0x2842568d396c01007bd80d0d2ce8136304c74a10a80d5811b10011b2283f43b0131b2a5ed8c03324fbc10017b99052c66b8e8c7155280d8d0af81d96c8a0087e01db0058e657ccd108c6394518c3b1fc394cee08852168d6cbe0882242a30080263299da1070050ea92659c630e8069c1d29c04441d05406ac09b1a1c0f0980800aa5841fab11d5f5d08a21908260e72b70a5520a4d6c346449acfc1384b12d62255912d6263a0744c31f344c4e87e4749d07a50103)
(br 157
(k 8 12 0x548e19c2a7b6e1f94d12c705411071f03d8e039f8983e130d56e11d92dc23128e121f41209cfedcf4cd048987a290a76c3514e681e27149f83b1811891387e03a3948ce1309c520f1603807e9035b8a18911a5052261483801c2ceb38a8087a111494e54adc8f43320f8a44c9fa388e021e0a804995d04b383f630f88efa609483c390e0707c2611c076f12548fc2601add0e02522ff01c638081844088385206ce43956b58b5b98e029b9a026018b2de9401872916f4a1e00a1f1ca7ae01c2443c48884c8b438084709052898b0109d590e638a7d413a70128f12633fc31d)
(k 9 17 0x58400e3e6a2c1e8482f0e07b304c13094381ce4130c2520e448a58e063a0246ab704c0209084d401035bcc8433ace5b802134e5b85313126264a1352115460e0301d6fbe5b874120e80d38006653b820e008263d45095b816098eadc9d0103670241601a971ab1756a13152723e2e858ce130115216098316ba91d054040c010a99c1c00ae81c01038520103ea574561cdb1dad4a93909c3e136302667a70111ca91d0554e02061e8540103b70fac2010fa1e5293f7838a35bf296fb63b54847a10e80c3d78a91328ca9350b04ccea7010263a18a9c040c01338390ab503a62a903b7ab5b08a5d170a62c17871283ee483a52c71710f5e132df6401890071dec0919f041d05472ce065d2119c5d5b879283f43102e3a00c0e3a728b460c61e4a31c2552f65a16b6e286258e02f62d40e0fb31c0cba42078bd28a54588799b754915ec01e1e649952b0ae4871a912631d038030103a1e6411438b044a54db3270220e33ce86743838450c84012875da90f0cf86c721258516e8604b6e7a0708ec91600b0accb72510f46871201c3a42520f42611090e833d2d0874071dc45d5a8d1311a2d7523a010b5153d00802358e81db8358e45c4201ef07142ba29d7454015f28cc62907875b3f))))
(br 139
(k 9 15 0x4b389cf427070a69a0324d0ffa9dc898a60503ec61e19acec6028e8aaed18c3a9211055091d310f1307c3f318e44c0af607c3d19c222672121c44c0a3a1e812671f02874230f8e2e00d051d030721a220622606098883104d24745511a30f00c050983844496319c6211097b07222338c422138e8a138a73701844242504b5e06111860f25371d09c0569c2491304561d6c51c39920e90a2227a339491f12248d58ce873f0707c0e03b39164e1d496321c871d0542bdbc462a49871fc712407d9a863c79c8183e350ea1ebc1d088c71b9c8186829090e2a8fd8c08c38287e2a8227e120d74e5381d5814744c048f83075cfc158c558fc0c17382d6aa05111d18c1a844e414045553c7e44559ae9c2233b1809064d406ce0fb08aa0511391574e031a3aba70301444744c3c09848231f0983913115508c720af600c223a33a1d8c48c38547c488744411870521bb0f67a0889203211d3440f250cc088784aa9b87ac61ecc445190427f76118dc9c44dd8886e211d0501492190b49e370902a7a37270545a35a4814443f189242287028ee3db8c204d9c1c09cdc2723a710a47822a0c45554339182829c33b7462a1ec42460e921e8145f0ca48ce55029241d8c190549c6e0c96a4e0b6e06e0dfb7463e92c224851a9e148c7ca7371518db601f7de6e053f877d)
(br 133
(k 9 15 0x796c5b1dbb2ec9d0dc46b6495d87808378e97672910f124dc4f0080f5bbb3b21c3062456bc2729c54262f86625243921c11d784ad8be0349a90d74f011c8a91c9a8231cd4e0a1d6eedec7c3db38037ba91bd5655d487ca903b52d64e4382a03b70d42a2988c0ea5ec038e90e020adb9dad8583383819b34e8a8f813d38a80c043d91848dded88c54191522a061601911ed83fb0f89058a808130f06a44150b03c3b910542cac1c0701ca4488382707b78c8ac3803f5c270dc3dbc547c0306a6e1193846762a160781e27a729c0c04428540635670d40f3b139583d7ad806627040fa709c0c0409e9fbc272243ca73701873f01908cde2d8c76c77460c8ee9c547c448789c190643c074a2f81dad8c43c310da3033b34e2a023d89c5b4c8781c2dc281c2d878cd18ba19b787497d)
(br 141
(k 9 14 0x7407eb885c84338aa2376079be5587dd8e9d81fdb828721d0e49209a90ce721dbb130343a3b2981ebb03c76ce548e89c99320fc9c1c1cc78fc39ab09ed414858c130f46b5ad18cf6e2a2ce9421a901c12196735007322a4127a50b04ba2a5d809c1a91319c62a903ab04c21022076ea9992dd53560aa60281a9bb5ad8bb9908c6ed61e3882a549c42e06b60d4e43a0a424e19d0eb604556dc0a80d6cab767616088d68e871ca23710b19c891b803ab0b08c2a448b444ab3f05712cd262303d090183ecbb86085749c04892226e1e176cc3d0f4067e1e84b38ba4e00cfc45c5ac776f8e5d8ab461540aba190ddac766a1a82b3515071762a54ad9326b05032d4cd130287a134904c6a13b586a7613a4ed41d8c472481449a901d462bcde9c0bdb29cec561c16854f4aa50864ba034908f1e19c9a339348c3d478f9923c2ad6b505b77d)
(k 9 15 0x1e230064e3a0580a9243d558d3ca51ca1c870be3d9f40e94046c87550c65be38da78677b01d8c39c716e53c3be83a0325d03a501c73f023ca010034a4e1a8a58c471f805f414c385f01d280e38d8032eede949967265770e2df1cf67d09d8cfc338c73d9f697a427bb030107c077b11052110e02b700c0e877d002fa6f99c4eec8708adcfa6fa1eed54ed3406455c41754a52321d1da560e0cadc15e083be823c301d8c077d16f4a31088281115014226a16f652844a515b8829011c8322a132560ec603be8d84c95838566ab701c3a220a4e21404052d87da7851f21438a169c0416320c91c5b1f090043a07c8c3a0a238e4206e4c1b21022364486226c65585bdb1d3c158a96e15838291303966462ab6098269489c99ecfa36776a33452528e8d8111c95e02360640e72038461e0292088040739050023383814fc1f3963003a908a1dc43508c724d03050b7b0045a8d8f82c0a1486e47148d8141c1fd0885151fe0c3808e3cc414050b15e3f0f058ce2ed9fa414040df45a9a9772614908aa1e152bb39e55a82243d78870f49010023e0047c3c01890e35226c633aa50e0d406cf5616f60987c1d438be3a78634531d0e022ec04018aaef7c2900a484408838cd770ee21f40206331462b6a30460858198a1eed6c630744c0547c0366fa1344c1f03a1df4a487c71b03a01490fa0e018701e261141c73bb0b11553b9d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch273 : ClosedState 0 238 (0x10000040106000000000000000000000000000, 0x4b1298000000000000000000000000000) :=
(br 107
(br 119
(k 9 14 0x154ec74031a81391da839ad89c8d0c24a38dc52ad9deb5a71df46930a538db230ca4d9ac8f8492cae84a7b6e2a21964350319967032308c0635150479e92892b2ba2cc9486660a8c84608e3c7f32164fdacb309462ce76076e0a066bc9d2cd64fc2b3a6143217f7c56b2158c6d704189385f2e8790a461959064428cd7928b609c8cfed69c155645f253396a63822c85a118ada811dae092d3bb8320c9e86619a3214ba19a705ba10f2e8078ba434366be06eb6109f878caca485a3f0ece923051bc46311dce82a0a82a47a8416cc8c0510bd2a7151908cb564151885a365991c5923af0ac6235f48471e0a09c1e62924a06020d9469221a747288c76866614db828761196e920ca1419a74729cdc942154e8e370f1465d35c29190a6b19590463e539ba18a80a8eebe740f06524330ce08118a91ebe9c94850dc57a38bbb3661e2e9460dd3c29189224d18b74e32b20207c8c211d1dc1d11d382a0ebbe0ad8238f05b587)
(br 131
(k 9 17 0x438c20e6680c58c6870b22a6107b32a42561008e81283bcd1d64cb43a060214ccf0a21da8a8ee3324452153bdac38be508a8a6256700449e98eed4c43b05276c23ba84561c1c21f95640716794ec0aa1d66a4ea2c804ba4201cec8b0e80b0833d39dc1d11c3b4e0602075dc508769d1e1c518d735a5338c50e00ace9802060e4b5eb60f83a0e5a8949130ca4ec072442a3eb30e5b8cf0e070e96eeaaf470741d0714eb78724c8eee668f41e3c139eb346747156300c2a87038a9030a815c12d1641e1407270ee155d28415c1285757c3d070ec1e459382dcd23ba81b385f072251aee13818e808d88e8701897c770405dc35518373a00a1c33ede0af952ba2a188630e3514cb22504a17160b4c47727824e84e1d3117c5b670719312b59262a6382020eaa3b8ce1628dde1c33ad61cb5448a4751c0b0d61f0eb21e8c11a96a1618939e8a85947876319c3a2c8750fe9aca10dac8799c545d1690e7781fd87a71d7704e3a1afa4540c04fc870082a0168d396c008e82c96827db0c3121e451d01c118d0e6489cb22c8780d0af90e0764c1d436324cc2021b21c021d3b3316c0d2a988cc0a8b30ab66b82701553118c363b33a121c63310b676c22f8c61f311524ccd1f09c7407041c3b2398c0f139645a020610f0fc8940474778fd8cd574590e83a0387694c903874940f0779386592d010349)
(br 133
(br 101
(k 8 14 0xe953851a9f6c897b230648636d6a3ba32a476060b75e06bb77977b63ba72359094460c90d6410d676c6196574ecd74e164ec0cdc540a9d846d6076ec461ac3c976407c3d86461ac3c94a33bc936c3b07c59ac6e2f8562a3248db6923e1b91623913581ac8386634c32b65f1ac76674630c3f595d0c876a133b705d0cd3ec8745f35d8792339ed866c87b591835c6e490c6daf83a539af47b2d61e4a0a8a31d6b149d823155b82a5f1d846196ba75937094c93b01d87998777746d6590787)
(br 80
(k 9 14 0xa36f28f6c760669c21a86143346b2b72bd920b6de188aed9d846cd22f6d646b128e838863ba84466f0f1d992252c8a40aad8cc3c646b16b240f1d9986db883c77920f9ac54c41c6f03cde7bdb0de3a4a6682a6eb201a620e00db9db119bccc06839887b585b07035be5b333ba3142b603e574358781d3587d08760f5d330330fa12e8cdbc385bef1081fb19c99a9ef0f0b676169430e1e661380fb0f1901f6129657c661683e2a0792988381e2744811adc281c322a37fbc1907d929122700ef7a6284b70a2d8c8cc3e942dc28765087998661c0544b8210d08398d18be30cb20f03ca1592507d843622a43d7d74108340d518783ec669c276481f93a51e649ae84ffa35a3c1e9464e184fd35d27921e2856cd727e9534eb25a034ec6b0df243c4c8682327eadac80f6b27250301)
(br 73
(k 8 13 0xd6595d062476a0310f932843235276b0b47781f5e4ed64609dacb7b5590b15186431bc3cd65a9ac07a14669d64dc29058433d83c4fb6465b84746d60425b8523218d61eb2ef0e08c334e1bd4a310f064850c87c3859db428d65f21c5632bb0fc1064191ac3d669c540b76a334291874851987c3807af8cd77de03eecc4bb19946590f87c109cb22eaec3e9ddc9d1588f2da923e940f2749eec0b150301)
(k 9 15 0x548f82707b58e9dc538b26a6e188de760caa5645deb93ade463e2a0ed9c018848cc431294ce32211d0717c6718a9c42ee6d8a91f23518bb67118669c540643a0fba72759c2d03c6e46198ed489de9a51861fc90d61e21273a9881808ee0ecc5523e10cce766dac8d736c5b22de5a9bf0af62d77c56a959230256f358ec315491818de32162a0781e07d3aedacdf07659cd0d07f65f08c4c3cb4890272ced83e24d64abb7724c5d976ce068cc48bb6777db0b40f1344803855aef918a808463b0662c1905928850ec1f7df76078843b2cc88de011d858be19bb8b23b9127f82a3b82c97bcac6482c0c0d0956ba7464882cb4169188b6f3b1f310724452508a4c91641dc9a1910728448b788c6411c4a46d4508580fd3796543220e2a074230e80c4876599114852d6ef0e0f8d63a3abb8ba11da803cd0d6a903230b0195dedac8e56deb94615a9c0dbc1d96a561ff14f0adbe50eca9e50f59231f0ec3b076e52359033b611dabad38b26b0940c95acba8bb591f3537151acef5f04abf4e6d88c37339b26b2a5648c334e2a076592d27e8462a08c323115a703011a7820197c2ad10322a6a560765a252b05a06620ec0f443b07657926a4ff02a0c9281f765d9aca30f8a988013592854af046701632332b35ef07af5b))))
(br 135
(br 151
(k 8 14 0x14020600a48370033f1bb58587c54a5548d63b151f8bb6b1d85732ea0a028fd8cd4008183700d39174a2d958a89d429f86e16a0135d39b9f8ac38015d49190b5a73724aa4c62282a9222d48299a3701baee15be2cfe1d0c6b0150e01a4c78920fed82b3501e686a0337150074a609580dd301a4808380129914144d1b0db5b1f054069c7301c03014d1756e942e8a81b2eeb806ee0205402ba32921b8ec076b1f83982e8e14045d428c91e011fa6800add3adc699b9fcec39760dce89d028040d7621c1f2035d5ba923)
(br 169
(k 8 13 0x33a228c8a8153a8282a02061a80c020e17f040aa02bf82ee1fdb8531283e2a2f8555b1501c107df0dc6db7c1916c8ebc547c16818230cd78fc54069c230c9dcaf070babb0c8a81cd4070a9d403f4808160642bd2027e03203d20a0608d743f02818229d40c2a0a336f4a1dc0e11a38d814078b60e11d388f6f5e18cde3b1183e08a85b850c8ba2d918669c1505467040a0200f5da75ba3810a39188e32de29c640fbb6b29ca15f2e8d6a719013f8700c0e08c322d83d1a9c5d0cdb8a88e630325fef35c39f819cb17cba19a701ebe070ce080a0719762508fdecb40c05244928e1c238f807e843d24050ebe0f80492350dc936eba0f87f0f7608a2a471f08cd6160948c5d0788c15452d0103a9)
(k 9 16 0x2ec2b070250103438928707cd07c1f15318eadb0502a5649070876a07878b0ea0a3b80c2c03012ee1cfc3f1b8aa4fb10d62190d00424c6f2a38924c8280ebb550eb163f1d5b66e5ef60696d62029551cec8701c0f21e2cfc8703b951c0a8790cdd6c0714e2a6e5ede0dd6c013962cd747092026e1e4a0bc1c0a0a9240a8e032432f153706a195d18c0a8723879f908116b63382352b5485a864dd6c372fa70426ab51745776ee0046524bb00a942fd1030154e96f054bde000b78cf7ad958b6920e5a8df762d878b6bb4316d76c1078727ce581aeb5231fc15b8a80091ad56d76ee046b7820e038a66ab7a500abb030d6b5228320382065146e0b00818a815c10322a060e0081c07355b80a02dd86e0b008a821028bd762a0e074bd215ebb1f094040c472d58c250177046db5a8f8460f0108db6b51be881b6f11c6e1e0df6a6e862d4dc035dad47cef0123df15a707c2848c863e2a630b64602284540ad0808c802064c9820180ad83a486e052480a010148e010f2181d496a0392734912496a2a462742a77b51deecfc0d8a8de01491822a4708e012535a48ee03f94024a23d303e2a08c54ef82e6b65081eee8c15768a34928d422ab69db7032433f11cbc1f0476a010ff2d1e840a8f8012377c1a78785)))
(br 139
(k 9 17 0x11874bc0c3f064d4060c89edc60a98ec249d9b94e4900d76ce2d93918f8320c5524a339d81ad416919f9542c51ba492a733918ea29dd4dc94539b9d978a829c884c2b820de3382ce03b6b82620d59c11e09884626aa0743c461bc3cec0f25063821d34c761d81b3a99780197b254c6d8f8748c0f0e928463397874ed241c2dd24bc3e0a9dc2c7e6483c741d075bca92ac585ee6a62da140fb1247f3207c0ff2c4952a658a649f5cf60bdb16ed43bd1a9c5b2716d523f1d732311eee178a83a924a23e44074900eb55b2a8bc54ee1c5a8a90a331cc776aee0a99c130a9882b0e0e045271bc2c54f4fc1fb78de3b5dc5875541eb345393072f094be0e89445930706f873f0263f6f93094de3f04b12263a1e07fb64e428321a83b38264e098e87fc330ce14070cb389c13246a477be2c8b49874ed258c0c42a0e1abb3a88454834eba6a61d54c073a8792826752ec7a1f0622aebb7165d9d56a5d81c16753b9305433c78ce24c28a8f8216ed9c622aea4631862ea772ee1cfc075d9d44954cc8bb67548070d5db18195db3aa5d76c673b3516a4f6e0faecea3a59c921198cc91654976cf2613976ce468a0c64c4e118c90b93673b0305)
(br 151
(k 8 13 0x38040c670d0dc0f0e8090952338bb07e5153a8ce1d1acbe0e02565d81503cc4040c2f809662315070076b01d7ca7030129c6acd1becc3a9a80cdc5199f4cba462b5eb61b81d0e3343a26c608c3b121348cf42f83826c58779c0f3401cf57c3d1501c2a075e02360561c6983aecbab603a1d3415a95516e3728c761c0703c5d0d136317c1d06839741081e62d60602924397c87b504c7a0e124238f08c5576dca923c26150f4d6eaba5f039a800a6d98ce33a95329a46370305)
(br 147
(k 7 11 0x12456870ac0981f7c6f0f05adc584d05315260acffe370f11c6e0b3ab7ad801490be0bad87c3aae58752b1a7266f90eb6013a87aa85e051dc0e030105e06ea9b663b85ba3070ac07b1a489803c9154921e023a4c8ee2b5f0ac030153457325b07264994d5d0c1775f29c54753500680e0ad86c752f03bb67)
(br 159
(k 8 12 0xa87477632143b0e18a1cce0e118743c1d19c3a0e560e83a6b1ae4c871886838b787318743c549ad8d0e358eaea480b859a9326b031326b032cc99675db70db352640f5c0bf40dac2ed080654aec79eba829ae0ea3a81eb9bc3cbb0a0b5d4de01f4cba0b40dd536cc038acf40c87b762a23c3d38bb6e5d8eb326f05426756b036701c263a5e01c8eb64d0dc053a807128fae4381c3b9a5b8bc2ed9cbd1c47918281cf42dd1c03bb1303d2f470f415d487a9990633d09e68dc2b01a387417a3bab78770cc28ee131db51b)
(br 167
(k 9 19 0x2494380c0e4382cea01004ebb7164580147004debc2ea39263728d1e1c2e80d6c1901803375b6f1820e032eeb80a488e7501c6b0581a6813070040f5c141884c6098808396ebaab964986b93238df244624d8c379ac540e032f1311b82a701492060216c5406ea1ac1c8e3702cd64601cbcd9631329c8d0300c552d8aaa50f826ca48085b157537c8ea0a8082657aec04eb1616e1c87a71d4d4068e2e80cdc9f221c34b63ac5875a10bc0d1c2de9802066e16e8c9247ca1be4c070282d16930d70e8e5380cdf240529ddc43a4f054e2a0701d240524818085b0deec54bb53bb8d6168081ba8ff447004dc422add80b371775c3aa38ddbd6efc75318048e370dc8e991d40603ae019d46ede370a08e3705f29bc376b151bc471bb58980282c1f62a0dc55bc936b7522c070caec572606e1e9c3a8d814932bc07c93749030108e23828de6b2f150140484350182b019b80fb1d5bc0b018b190546a03bb5b04c06b4e4c54379ac168286c04340c3bd380cab7662ce3182c922f0d56e030500bae36c14c7b26d8585db382f6c6e1711b58a81752239ac064d76cdb6b057535c891b1126b7717c310715550d91b2a8a8baee1ac2c1c6b0581d78325f0b4d6060a518bb4e169ac0d2406ccd93781b2abb9b292c611d25ac4397cba921bd1cc90985e2ed60752039dc0603912ee3581e082d6f0622ed68900fd231d949011d)
(k 8 14 0x733724cd11c48aa0a0040c2b070b08c6eea0686442729ac025537c991623004aa6f93c1085276b0a0588526448140181f4cba162aa91251260815af030b028082300cb56c2d0d49865d41ac1c46190b548042f7502ceade576621401bb9301c31031820301bb0d1d40b0119014ea0386206bb0d0c80a00bac98d9740a818039907266ec028bcb57476858c95b385f24d484c6b248085e4380c2b07e5c90c6260189058e84d004179b162d80e4d0504c00c583aae58193a978030397a68466983aad980e4988f00828bc0c37978c8032fbb01415008583c5842bace16caa0e03978d7120b1d17))))))))))
(br 97
(br 119
(k 8 13 0x249553c5b27554ec55248b604aa9dca8ee14876eeb61da556a168d88c382bb505f119d1ded4ec22c988cb7498843c2dc4c221676860a098ab134f2d44f9503d0c5a8465487e231772d4054383d0c875a8b5b95d234e5130f012aa9f2a2e2f886b503d6a62ee0982746920341e86954e88a281b175a8e28695213900a1b1714a3617e1d549cb70196e05438d90eaa761dd0e1f88938875b029dda82f83155491f09878871f1b0441b0281803df1543d24ee741244d1271551c98639271d8a7ab0ed24553885a8712554eca64c42528bb0e550074a55b7388aa133b1b9501)
(br 131
(br 157
(k 8 15 0x88f81252761f9296a24a2494113b8707e522253b6a990a473ebc49f8b78913c30126c9fe196e4f03ceeb7c31313cb70be1c492852760881fd0526ab7ab090228a39db89a9a38478d03feaa98b1dc8e13252dc3e1293e343c45af80feabe2c8b49cd1254e264e5bb5c9e13a0d8bcd270ee3a5165a235e438685522a9c23d28d5b9cf162547c3890bf8255d38e9c10701fda71682da78b033a4d78b49124076e51924bf0e52020a61c1168c529221ca443ce8a62c1cfc09f3453160d44fa78b771304f4e2f9d2520e0a5a3a160f485212e18459d278b4901005560d987a1493304cee87b5b763)
(br 150
(k 9 13 0x35808e41ac3c0473120b0b70f6343124c3891244c4487b595209f60dcd8b630130931203de0d8b39270e48e5b914445ba384a981608a282209b704cd6027604c528e13b56261a8442ce4149f849ab13630a413034a49c0409aa58ca93906349311a6be33a4ce8083b8041c12621a29c3304dba1cc45b9f96e260998c520bb580cea387802ba13adc1623848b7d931898d61244c526b27013b930450b114381e1117c62122770c5bce878980f133b47063ca11ccc3ca7548c433b703c293b491363224160484514a7174be3311770121617c67ca1f52722f8246662a7466e65d04c5f24b183143d380e496329066e65d89c31ca3b470f8be49632dca74913062120724a1ca460a1e14126baf8bf3a3121c92115baa4ce243c053c3b0b693472a45b1980ae8ef0c1f8ec1c2c090189cc49f822631c89bb8136e448e4c62785c5fe5470123f17cba2e8e2f888125f136ba911ab76b05e24072ead8120731010f25)
(br 164
(k 8 13 0x17c87156ee87d385094521285833a99498216c214808383900bb8620e149829dc387b50fc344a4fd1c3f099c839f0c84a4040c43f28cc29070a4a123db872ee7e29ddc33b7318e44c8519d4862273084943c281c94043f2a47e8e2acd67e133904cc235928081878390081ad403a90cca75f0a447c3b587731dc0e87052313383807293b9261d84b7062eeb7631321c871390ec252027618c613903dda034e1c94e03520ee72c212d481de0fda9615f5380a48a91f805dc095dcfc44a38a4897701a7870e414d38c29202a9035d)
(br 80
(k 9 15 0x4a1633469d3a0984e891480d58011115332451158c9949932ce4501c104e290100362c742be298113909c047c608094852114ce31c10163070111f2ac4ce4228730a4e35c9c7c2d2901032c53219d0c334f71099a92a4e4990127d88a00cc862e20e15272013124ca900b093dc4cca303c2e0852808380254b1998010713ccdc4635b867521329d27610674a9e339280c2d094e9d093a75b80d58a90a40684549c807057c14e08629da30882218e0808383ec6b1488a1f87ddce406c9984af17ec624a0e44ad626528e47ca116948081878775b8043c2d4394833d9184019680a1ca5c4ecd704e89011fc8c6011846101870047352660727161015f04c185ad7ea41c8959c57b0d480fcd89841f6034e152c6be6a096a4ee152c230afb59c8c25f0ccb1a72f8f80f1281ec2bf1202221f8c153b58881a26142ab094734e261c8f8789c612901035d)
(k 8 13 0x2ee091a8ee355bf782900e0946148081801292384f481480848c6099c83912c480bb872130081d38014f30861113b87227b209e07b09cbb8444f05d1987a7bb80c48616b184074f4380948620c7054e26019dea713390d61894b0829c109071dc60a9c240601db9480d5b8852448a4048704f160ec672a24130bfb121e11317de22d19380e110440fde52976cc2ce414908d629108d614c5938088b4383b18c313b16172600c2cba42218780f69f7946a5b3114ba1a4e72058352661ae9321ca1c99010ef3352ba01d0eeeb708f86610121b38ee2a4e44cc654b5c98792c28108384202521c858439482e4dcc19ace4c0b2130c164aba00866620d24c9318b3928d639430f713f)))))
(br 139
(br 147
(k 7 10 0xbd0e2a80e5f761a8a70d1781899260f17914b5b704c139317226aa04806265f76d62d8ef262d9556e07a489b18ce31146aa223b80c5511bb0b16ebb17cbc44bb06b930331176be22491305)
(k 9 15 0x2d0ef82113f094d429e48b64a061610c3826039dc2d110fc4992d58185dd8062d9557c274909c5da99763b80e149e4c4c60839dca9351547e2255aec0c2ce413838a313a4d48139fc8c984889c1cfc84bb16ddc9224c989b18891b806175201adc4cd71c86a033704c22a90b0be03a90890d7854844e484b7088983f775b8c1749f818062217760a038143245cee263bb181175726726b13bba7122d60b9d235d1a28580b2d155aeec1309a9daf069477616720681a8a01db85f1305dd82888930448aded66315f929307e2216720cc6bd781aec8c9324c0cbb114505a90447e35a440b262ddac0a6e28c1c0a5f0ee60bcb453003c9210fddc942c311bd1442d610aa43789484a308db80cdbe8d242352d70e00d6e2602e2c2f8d607524b5e2acab03b702ea45393064aa4a1a0a01f94912449a377a907e28ccd26a64425229465fa9014338c7048917ec634f56ee24866dc4d8c089281402af8c2923e085522254b1c885525035143f016bddcc928c2277330e21f12d7af826a44c073b8cea9351dc0baad18880aab1dcfc450d030b391dc013b097ece69c4c0c24c2ce4c6013276b31b7826089166f030b25853f03f6391022d71209c9472359f80c5ac269c6a188734e0756263b8a9519f818d63f110b7106f12b588889113186b111f911dc22161acef4e339aadc22b58889aa80b030c5863badcc1117a40c2cfc6d9d2d712225d206162208898284a0c69d6e1f10f460e0bf67e688c231a71302d126891462de7481b824b5206d6052fbb0f))
(k 9 16 0x3916e11016b1dc9a0d004a95bb58e43c4cb73700f016b210bcdf29ddc5602868bb1b2aa693c06936dca75b80eecbc4f13c5f92531ac164cb72dc142b16e9d6e176dd2404a7008b65500cbdaeec3c4cec6b2ec4c092dc5e22ba5d8145e560186a0b9f8382e133906a223f2ac4c1401d484410aec1c10add77d22d98aa40c07018ab76221e0446a6e0380d6cadac9c770445c3badc4c220a0184eecec2c1df8a2c2693e698235538ad52ee268baee49b700a51a38b8b7052a56e927e03127c1770ba4e920228c045fa9304ef1daecd4a7550d6a5dc5d51aecee51a4db8987986530ec1a00aa43cc15380a6aee50974767717526dc4e4c176a4021e1f892024e0b6560f9a42c6338e40c42b6f338f83ad8d65e129ac07e0611216b0a4ee267208404011ad230e07bb44272358e40221bb006bd6c54b586de683cba42722243ccd2101491f27007807d381d5dd89b881e60dd8dc0921e4a02338c6ec4c3509ca435770b5b32416295b80601b5867071fbb2f3b61))))
(br 87
(br 135
(br 88
(k 9 17 0x2f8869d9102c5f120b90cea0397a1f042a178f9220b1785e1b9d0a9d843890334a2b6a065c43e058270b710f976f656264bcd67b0f80bbb430f00702ae2321656218043c945baec640583959085e0be65d4bb038f8d9421510c5a070a8583b2d1ec760e0c81c543b1d6065a0ffc1c7cbc07cb4325eeb16226e40fa25ec0fd090808767b750f61e3b0bb3db0f621b50431681c7a86dc2f878b37b190b5438e023d8061583868f60c81c5c1735aed98076bbb0b3f1125a0a8c8195d8f8edd407286d61cb511e0ea13b0b41b4783a28b51dd08a97a382f7b0f8f61fdb05e0617838150197adc65145f058076ed64481606578c80802059220b1787d48b7911ae038e2f1ac01175d858c96aa52d61d34013586aa11f215d176f60162f997b0fed816756b00cbe020b9cd3235fb4ba0fb43da9580f910ad3a1643816065d02c9d87b5c705c569905e744d15bad7c9d492f3b0760f87c896a0576c7c765e0087c9d3bc71b2300f1e16a0e3ebe0f8ac0386c355d8f0362b0700afd79081710817af21878c1995a9583c8b1c151fa3c8636e3c2a1f854ac1cb5350b39)
(k 9 15 0x10a2282c85013f0bca43c3a918271283f464ac430057c2909c8d742f559aeeea42308cbb43a9770540e45f6a2a3f2b070463e17404641500af80f3907cbc1d245dad40f0c80d988fb50f7120224a3c7c8c05864045990da9fc391e0a832bb1f124560fb654d585da502a0e576a2d6945a8a95aa42c495482bb515244b50b3f63153b65496a56f6548acddd4d41edd46c8a079740405ecd76162f05ed617a28a80b17508086e3f179d4a1011b0e411dd82a5e3915e46030a1f8bc0252178f6ea50808dd2f485db58582f6b04616762a0ecdc292f75064461184e33d202560861a119d8a4bc213d86411e3968dbb3118460d976cc84b332c8f1e8405242f02cd41f858bb152f0f1ae8b8517a18bb0b1391d481802030caec525dad499032d57603291ec9c6c1181863210cdaae96a658a417508086c0c5d9336a6a1a88c04fdab3f06c46030a290f03a5e909c42d09420d3b5324252adaed58ba320b49da1010349023bb3b092ba508c8089d8fb5870e61d68616ac29139563b4b75601851487818460788c5404b561fda5b2ae66141a909484223275da9b7))
(br 119
(k 8 13 0x531c84cbdc29186c032b05c011f004011143ade85741908ca10a8c8880f88918d4aed4870be2219c2246060201db82214c387b4924c0323110108c52b3089662333b79d1dc1488c382a2908c4406d4ec5587e13032e8ec2d0e15a1c8409e28ec313b9f81b15b89e8cb42acf1439189870a15d98ba0f158c59dc4760608c0b1e9acfc72e23b110114356508c90a11338224d33868d766064684c6c4cb38e21335888876bb35d0dd66776e4a1dc423b92858257704484e425094c4321f88db84399ddc2c11b73b43)
(k 9 15 0x11032686acc6708a4c7254844341719c6b870a846decd7415089dc03a92b08552b70d56e1b2dd76ac215bda82117ae916b31c8781f858e43ca907242cebb5610a1c376a2ec6073566b158c422b71ac1ce080eaea43c54804a93506aba0fb7713716a220d61e6703a905c4788ae80635d98d62a1f6e5eea5b81a725b9ae39032dc1a3a836a574566e43847520d0d406075aaa40256160990e7e75057326b3502616750304c6b0ba90d6d7153566b0b098dd7417358d616370981db80aae96f562be840c2c6e0e40c4c043c371c95287d71af0f320bb38ce3507e876b0fe64a5b5072b0026e2ccfc6e390b0f212700b6793126ea3a9b82601b3a1c2ddc9324c2c6e020451c679319cdc6713586225e5996726370bb73b0e445248c40e40c659c542f006171639a9157521c8f825a92a42c72060c40edc9f602e2c23c2a3f82113922c6e19c2242a93925af0dc6706406236e2deac66031fd48a9712dd52a600c45164c314383b4c59c0edc0b1aadd0a1782c0c8567a9250d08f67030bc444518bb8310cb39228b4988db811d700cbc3900cbc94098bdac8b2752ea04794e221e14755080d9c0b4388a992202a11db897b26427db0b8b0236e874884d866b1c40cc49324f16167e00193e4845273f0b8b2a43dcc91444e4841c82d9ca63119c2287298c5ac7481872228b2776173b61609edcdc4d231145b775d8b64e111dd6e229dc1c05819be1ab1bb67933b43)))
(br 82
(br 157
(k 9 15 0xa6ce110049c392ec7226157763900b88abbb131d9b86708db91c1304cf6ecbdd408db89408c9e940a9dce81ebab88ec24c2862ce739389928080200ce894e71c0487c54750f8b31484664251c9d2cc8f321511c3e15210a43e2503fb290f8ae3808221f15211757b0ec11750f9783f011ce3811750f9765e0484576049c805ec39c7990445e11e847ea9090297bc7012a45e3931c047c3cb42edd4dcb31d512721d8a848723e6a0dc112f7563815c100524488dc3d8f661b93800d2a7454c72d111f2319a223f08449370102a296bdec043d9422a225e3e0eb22c8444e88db952a7228ec24132b27e122dc1f84acd98a4090887899251db3baa381c8b08eea149d62d9c13845d42ced9489d67e7a50859da52759c545933b1c74c28444f1f91d9dd494a90b23e23d9b82ea0791ab23da9d1eeb52498509eaba75489e7b492931c4929335d41293c7fa7b0a878884ec794b1c11055179ad73153245cec7bab3968490b25a15111f09d151124948391e13b1e85263d854278b31c969c2531cce270b4a64d2425a9130195)
(br 147
(k 9 13 0x9ca82349e389e358cf8e2993952d24c934a9321e261ac266793c7250117431086233a16538c4242cd38c44a9885d593a04674544a0e2746e1b8786e757b612c8cd8b1ec22679319c2a0799cb53e541395a542b0b639be67ab24d2a49e3a49280826370370f3db08093a0aac8564a165b8ea61010ce86590babbb710dc121565b2a4ab1c5a1e24e544a3362c1ec2261ed84b2460202c755bb0ddb38c7013a84e1b8799c2c750a48b070b011898782f04058403c5aec374588e37610f02c911b82d848d64ac04adc0e865b98293019502a16059172a02b72deed84c44a98e0a64e54b40386e1e26c72501495b01d6e1bdd82b338441c2616046dc67bb7501c47290621115b704ca7358f81eed8467088228ab709ace0f82c448a0e07c0d0b099d59cc3768608d8416ba8882d05888380b08e9c612e88d6cac5d08bbf3a222a0a9d45261bb592f)
(k 9 14 0xfc8467084445b5d806a4359795356a619c22a90b153572600a94ce5d8897601a90f19c22b7548ce0799ea6ecbdd43902a1642b719c388261f574e1f88813b74901c72516ca92f0260208524e46b4282300d4ad859382216c2d260442c3c042d8099c236e2d8beec012bc5f7752eac203d6d76391c4ab5b0100cd59bba8320d7456c721206f560fb010240c8a8f97d38351f025a1210b70f2dc7014900b0473fc70107cbc3c54c717934248ff1c5e1e5a0a98e6b0a9f9243791454bc64440b0bcb4185c489186456c1aada3848045b0b11d760f96978780480416d609cc212011f5b0db1f35b09791d4ac81f86ab75216548b34e12094a908ac84a394e5386a093f67088c2134939294a70b27e222cd48a82d8ad78fc673b4b7535630a49288d0f9c8610f930758b294fc3c7593252ac929e5a4c80789c4f1398434e6ae9c25a924c0f4f00d0f61254913019501535978ed4caedc45d8382a390082ad61eb64e02c0f0e49c4d6c5e5d81602e2ea3882c0dd9dc4071c9400bd85780aa5ec071c9ac392a5ac390127005ec2c3902cf6021ec06bdd56c2a5ad4cf65ec209cd4ed04879da32bb2ec220e3b86e4e02024542501032072706e09058a81d84d45d8645d0cb78a9d46109d11ec11d48480e1841e2c03b0918582a059280b61230102d7619a3216ea7382b605807910043c5c5f0e40332f60045c0700823150b1a2c227097b5b03c0e01c84a4155d81c440a9a86445858393b89f8d10929444149ec611f0c23fb66b0f01fdb35b09185b6f358c8a81ecb14dd82a0fb09321f11072f592b)))
(br 77
(br 147
(k 9 15 0x13a4eb09644f13d844f590f0470f8e166cc6343a7ca8120b5b8ee1dd9e558c4e8c62c1c612cddd5833838ce2e77430a46343bbca80b070250e5243bb90f76c208623150541f7c232b19a0e34c1ecc1f6391c3ac8b22ed841843cad6424151b8baef6e63a54435998e46b30f5e1d5dc59075b8c6095b86eb34e5db38ee60838256e6356b61361cd92dc293ab18230f9a038c73ae2b3a7ca85b4ec382aea03b183775ab0450e16c230e0f2a08e1f1d646c43ce853b91b827cd027630f87b790e110b8b00e5c9ceec34df43976233a9e860482abb038277c5d2741c07e084c380d2ec0ee772276cc1f57a78788ac836470c6875f11c2447047341e2c6301e2c2fa741d142db3d5c98c6df01c530e1641d5e2201cb709c5674f955502ab233164660a654b20e19dbc39164f1389e1e09c1e4c071820e2ab21641c07159563491d4165db38ea0b112ec164601675bb2d11576c69e00e57160481c52b71aeed9c05838a447b75da7b084f0704f151f3249d4f1183e589e520462a3e058a61c0b0b6563e0ec20acb59d154382e994e8be9d1f0711592f)
(k 9 14 0x4ec390e4391674e4045b909b3a79d4a68e0fc1c1a9387e5a89948267775cd09c350384ca455db855d4f4290781e45adcb74567754f639510e151f1dc3f0a3a9498e5c8fa5444390852ac66a049d41f11022ea1fbb0dc22723b83f214a9ab1cc96e3714e31e08a8f91e152f87f770e3047c2415438e42e43ca82a3e221e2383cea43e384289e9cdf24aa704222a0886edeb5871f2303f08444e410a544424a460888b50927454508a88c3849c10be2a225e3e77ba45b4ea483e2f37c9272ad61c844f1fca91a0907c54873f0fc123c123f356307590e421b506f073a8070b2f530a6b64ec221c0f22c64462a3e5aaeddcb503fe1208c2cd6118fb0aec1c6305c4404b196b0e4cdd8f81e170247cbb1489d8c1c6c308783e63216387501d85bc478a170521113848b511873180de5638b8d8226693c1c07373a808878653e1c0701ca47563889cb8d7832058162272088661c0f0e50e420889c2c1c0c83e1c1beec2c1c5c3b4b6a31a9383b19f80337782a706446c23e2a8716d7607eb6bb27ce0836c3f047d841c1701e235d0cad45407865c419178705c5f1f07112f592b))
(k 9 14 0x952c8b23621c0494059296401951ecb20bdb21c952c82c1f362c0b02eec493bb180b09a5454049d09802be17959242f4a98838161b255545e4e8cd261d3c8710d2a24ac92ac7933144385c986e1e0583d2b864ab65b924c72c98e3743875508abb4f2fcb00e5e17ba85b5d8a85b158716c5e561602c1c8a43bbade540b23a1f1c770aa01058a815c10701204aa87d3ef9247b047095b0044709550f125764e96f041e1d66cc0f0041c2b01e1c2c039b86edf24a1ecdec0269c550f8e0482c0a8125a2789d38c404312483812772485b0a82593820f0f2a5221c0b070bc2463438620e0b50e152f2a84aed3d0c770082e7704c16020e07ae82eb7008030e121b85b5b8a8582a132fbb2521c554c808b6873349e020e13c05740c53c04b700a1c8a3629c056e455509956700d370269e439bbd90e2780cab881bac86376124a85d09878262e87bb8263709a70105631073046735150b0ef2a0a8592a5949875b01c15439486227d382612870623e1307bb2f61))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed4 : ClosedState 0 238 (0x10000040106000000000000000000000000000, 0x4b1098000000000000000000000000000) :=
(br 117
branch265
branch273)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed5 : ClosedState 0 238 (0x400000040106000000000000000000000000000, 0x100004b1098010010000000000000000000000) :=
(br 82
(br 128
(k 8 12 0x3d8032a0b610bcbd950f75287bd8bc1e8985895891d83310377a5e8130f1c4264e5ebdc1859d409808b907c480476553c08cf6841ad7a24419191674742481408cf4149c047c5d8b43a032a0b4148f9b03d9b19c148cbc271180875f401f539b6705295360213a29b96149c14d5d5e475058a62d0f21b533d2f06b711acbd063a05bd80b419acbcf6ec3cb0cd65e3c915066b1d05822c9e0c2c53757b0f31e0b1ba533748c6c673ac2f1ef25e11736457d22c1f5379753d05e06d94740bdb359181b3c9782ce92499474d175459d0543)
(br 103
(k 9 13 0x5dee99494329ca19b8469501184867902c9412825a5188dc799406bc4303d273a53632a101792ecbb15858ca2b0d832a17901253f1d30a8f068fb3a0baec338c66df5ec0be18e4d6068863577009b826073a226ee1b80bd88f2cd27e60681a938f673d26cca42a3e4c6b00ce88f6706d4aca1a0695eb9d223d9c47a5a17b7d2506a9b670643d9acfbd3425d9f4ce6a01fd342351ba5294990a66c1fd93a868a3d87c044508c4a1f9b28405f59c311b8f07d8f9b032a10f7766b4a148048a3d8fa4b36cfd26585790504c1dcd8363b051723c6e329267b8f050cf0a0d0c42d678f9b7d0ac65131f48c06cdb3dd8850963e6cdd478251ec78c90a1eeec29d1a50facf1f420af2459f41fbb6105c8a12be818ee99c5c3d451ec8f3d7d05194613110a0d9b67bb432f)
(br 133
(k 8 14 0x3895255884a6a431d0953a14c694a31b1010f6760b077463a4310d9c563e80435671588658808139ecd49476430b65af5b0f202588d474095951210aedac750c3d8cb3a02fa275ac4a2182bd132b79a20e86a42cad6723da744a02167e0e8448eca93a5d8c9a506bb71e42ba4484e4310e176c216b791f3901f2a7d0f6f23cca8ecfb4613a541def8f34af62569676c405240a5ec25274f61efa022183b9d05c864afa3a0c4ec7b2b0264e3b21c58253b29432d295bd8093a310ad4af64e9d90c2b1d8310743257d0b831765d8f8bb7b4e949d812a74ec1c2c9b03dadf47d02c1c89bb432f)
(br 93
(k 9 14 0xf4a57b0b02c1d898190d528f42c0f1ad1a1607b0c8f1b057d7b310f63641826925d994bb49a55d124830d3b2f4e25e94a7b06632a1db1c8f5287d6394b2a5a1d6531c760dcaa4ae8621f3e8319529092678547829060e0d63e7d254a40a9214814b40f4af60288f23c1fa117057d0a5678320f26541f1ae46fa0931e7dd70c90a8fa10508fa1058327014921b0145c49851d2653f23c149516a4d2e39ebc8e2831e44f710da0e94834ab1c0a1fa0c0ace0781506794a80d9f87a0af38f4bd21d8763d8fbc807a7d2ca88f791de3a48fac7098fac71d2558e5a390f23b4ab1f7e3c5ea54840ecaa7d2b2ce8270d0743633bc8f21ba50ce7642a0de7265438d792a92388d62f0603b475e66c1807a349e5065ed01cf6bc3d49277d06e21295ed74565299c461d791e41a7601a5a168dbd91e35d08627b2d3d7d0508d1eb8d78148d3dc18caba3d80e4e1060e4e1a562d834ec2c071f4371e03b28790701d94fc1e4fa7a1b8f04d94143db39da3d7d2545a07790b426071b4904ec35d19d86f2618d918650500b1e13b2c58ec3d2b0fc318f1bc077b651b0dc725)
(k 8 13 0x17791d05831833cbe84b8e0bc167a0daf49433909f4db3596d94a347a2cea181e85ef66306950162f850e81ee0c14bc3a922f4f4bb3ea4b397a394183b122f59cf4c50c0ec1c934182978924ea5594934a988e8655d264d77a3b0b2504932a4cf50c7d2d8ba19990c5ac940bc3a5e9be76174605c7b2ce918328eca8920c4bddf1d654317a7d430125f50c14bc1706f617a17063eaf50cf41a8e9f47d038d4ac050397a7d8f310bc3a17dd80efa921397a1b371064e3b306f42c219ec15ba5e3ea145e4f1d65250d13)))))
(br 76
(k 9 14 0x7d6384a9d431d0ba4a430b254863d0653b1582f7a163b82c1a9500aee7d4ac48e9298e059d0931f57af6ce3ea4928a1674312a4312b39240e916fa4a561ac6263197a00b63a556e741c75941c826c6ba09475941292b3a12af42d941e94070fb1c1f80e0a1dc52f707321604ca4bd2f5ec26ee0fc866405418423fbd1dc2e217907632f44a09b198e25084177963071d2bb513a0e2741d36b64912a0e056b77a3e72254e4955d92a72495d076260875e27077d14e549401dd1beb2ad84b060f3a3a0949d1d0709b73672f56a9b0afbd2504afabd1dce83b283b252b5b0863a44de87b7d2f4fb121d876437d259b0653b0ecfa564a1ecfa3b659d07830b6117a254f4995abdbc8790504605799b7d1f0fa6dcaae80a7d02af2a0d3ce6540543894e8e8891d10c1441a7837595ee0ed6f45e90c4a9eef4576b0736164da749e078741d026f77a9e24c9c52816f5eed60c730b6834ddedaca89b0d5d84e21508c9912844c3ce63a41a8536fa864ca0caa02977dba268aee84ef2aa0c02d0ddae88315e8883a58f2ec13c59745707deee02993063f9b7963a907625650bb522b2a555223c86d76ca721740b9eed4aca9557963152c607cca398adeea4bb2ed7452aeb38d7265eed4ac0fbdd4ed8ba2163d4ace68d49a256c6f2339946b06ad4ac94141298de44a9f43d5744afaf2ce0cea16379a9551e4fca90a16732aa5f4f4c6159946e338adf4945ab285d8567158338b9acfa1ff51dc3e338afd5ec36c7e85227a3b8ac1fa163a979059b75)
(br 70
(br 96
(k 9 14 0xf20b1be9d797d1e43bb9be8bb3ebcef82702bcaf4f4bd251f6750c32bc9be254f2c6e6fa32884ac3c9d8f32a3c8171c39bc8f2836395cc81b794180a4a014944ab19fccbe968c7791bef263ce80ff2d92be91863050149405c70145241bea54fcc71f58e1dce48e8395891dc373bbe9292a472bc95c10ae0ddd8e8c7402ce831f6869ec0dd94156c6c211896cec0fd1f168505179170622c8b0d9f8289d05655b7d04ab18ea3c3d3f7716c23df06c0a47bbb1beb9a1da8913b1e49d3b490fc5e8328c5e274a4ef06763bde8581d3b094f214de9f8f21496ced26540b4e9121f1d0bde57a860eca40ed1bb86b5ebd97b121bce9f8064f3b712463d9d83a4a9207821cdc4a748c293b1926e4a5e0781e43890e62b8905cd8438902c943d858fd94b52b7707ba33b1cc56325306fac22d53b061ee0c9d1d7907b4fbd0f60a1b791f02703dee0cac118c60ef42c234e9ec051ecb43a1060b3a46f2fa3eaf41ec1bc97a41bc96862125ec3683790f09f1a1b0f272bd2d4734f18c1c48eca81f231260c0a02bd80b3a20d3a3a1187a76b7e260de4837d0bb793d1bf06f65ace82e083a0f8531f1b178449eefc1bc892fa11ef27a1f4376b3a07ddf833f7b05a11f40a1ac0af27a00bbe5bc19d650dcee05014ee6bdf20cfa0fe65060af60f7320a1ee642383793d7343a9)
(k 9 14 0xa790146d8864ed0d4bc9c8f83b065251354985f6ec095f60c41a1d4829795213e56241dcab1e7404d9654fa4a12aa41412a744c434ab083e054ad49c8e8252181b1dca99a86238a60c34748f069061d915061e8f3bc76028960c350df58c31c1863830ea4a4305671d52a5e86d071210cf20abd7ba90a979029c84aa38162474c69205821d48587414308f752f218aa6f4432a6f42c248c5531233928e9c85f06a1843ef67005830d3120c833da54f2636ac78201f902c7b38433902843058fa97302616392a414313bc624a0947b8313b5630f2ea41b0805928991209928eda8ea0987624997ba9d12b0432f4958420dec953dbda917a4a5e9e89858429061b4f13251d2bc43129f813d4ad50c3ea184c9415d595dca92a4c29208c6d9ebcd4828a9432f51e2b099284a094ed7a1d8b43b2192beb0865435e8aed43d15d4c18587d37094fc54d0865549b81fa97d7b0dc3d84cee376519d6a56fa4a15814d9ea6843154a1bd91e0fb6aca07d4ea684f450b292bc82ba81b251f50cbd3e86846bb8fde47905750c4132bb5631d4128688625b53b2a4b5548f98c54d0823219eb2babc96a1584c09b2ba929521ef643232aa685d5e422899761eb2ba87b52860a07623750eaf62bb50cea752f20ea7776c20b40aea1edd4c20d73248053da932a18920344cb506bab28ceb52b257d2f9b))
(br 90
(k 9 16 0x275e416128431d9dc710c7d0bc18395e9f50cf43b06cc52a1881a570641beaf58c7d529242189c8d96740b0ca1a7666a0c532f7d0a5396515de9289876086947d1db1d96f49d2f58c3b5e8581e0b31a75f60c2a94a373a03cc5f455bd01d6555419248331869dca98e19434ec2490a5474a52bd0613b1d2684df248d62331c34c70412a0ff1de4f28aa4e0b3071d941b18e36830d2b7d250556b0f71c53826386c39b58a556943d1481b0960c5c47826204b8e3631c1958d62918627551ebe92a118d84a9d1eaae3b28fa3ebd894c79d0aa4518e0817276f8c4138e8a696858d25e4041d906f2358a6c7917ddf0ec837920c52fb0e1f5c4363c8c6fb06624e8f2095adf77cbd3c85fd34a3e8ed061b06d06f2620e85e35efbc9063b3c91df61e84c73c8fa6329677a4318e98e63790a5f61dcc0d90eb62f3b00485c77914b8e4185de98e95076164a086b62f4185a545bc79d1d06c5e37c360c2f3d075160eb1cb479a59d03a5e830bd7b4a60b2c3ab64afaca1d84e3e98c6c7d394a6c65ef221d66213d3d96f1c09de57ac617858b78e2d86c5efa195f4749412939ec0f2522f0ec605ca453253dbec195da83caf61e546b9ac3c8724a0ca5f410e0d7a3b5b2ec837d7307c017d5ed285e2dda95bd81d2b20c655b02cacec9505de8d624e485b6b249390616fa4a2d5cc92255945acade82ddab2bef697a2d6f65476ad8d6652f7da59d61)
(br 96
(k 9 15 0x2f43a8e5e9e886448e97a7d3f08c86094fc746c232187e549f4b554cac48ec1bb8f663185e479218f3663c90c9c1921886b3893cd4af6c2fa54879012558435a0d0c8395a900495a9b38901e62433c88644a7862f306c63a9218c32522a6f4f40fdf50c1e6d4c3123a21af444ca83cc1c4b18ed4bb818b088c118c66b4198a1d4bc879890c91241b1a1be895a90f29501087bec2358fa18cac1d4c489e03cc6544ab8913068603cc5e58c7527042558f7a4aad44afa2562495252d58c751cc15e9e8631d03d1f63808f6c20f8f63d9509c830f155063ac752f22a4db617b076c24a3c90686c6fa93420b479308c9497a7d4708cb5008d8bc43831e43243bd3d1844643254615499247b589318e88f42be1697a7d23152f2bd2d5f50c950032a00bc952861e5f58e95b58901b95b5631d777303b7b291e8fa953c865a38a5f45e98ca9e6a43b12654311dbeb087883bd1e71cfa4635a2461370836ba95e9ea18a9950dca95a98486797d2d71c2a56b068e54a4cac488924ca86e6104e9202fa4a3aca128f3523c84afac7b520d847d13ea441858b62f1de0df5843c325a829da906f241b0be96b8f122d51cee4a1e506ee3c8797783a9631d2b)
(k 9 14 0x31de4fa094473d7d2f08635d089d4350d49c8f814f04c1174312be9e4304c44d2a4306ba11f09d82299144e3e86f352c611a0c4a6104e540c54a1f7b4e862a563a10a19d12e391813b18d7a5c7a119790c7421eb2a54a5109be3d23791ec32d2aee258413b1e840bb1c4e46ca4afa02256a4a93293cc2c700fa94f9589254231de3ce8df0688594619514df494218f32ac222830a79e62656a44188e9f2a250861e959d133900cb08aaf2fa2a8e71c0793ca532b7de55656241844cec52bc8ef1c529546c772b3a00d658913bea5494042877c944487a192a4301f0662128c70434a504e0fa57929654794a897047d04f4af22501e2714d2cad08089e0a1e52860d3c3e548b20c8b20cc47342688e7043d0c07e0a84556b79a9631d03c80ad58c743f1d4c6010e8d954012f42cc7063e823017907989011e58c752694790e4744185de88613c3e0c0ec1ad6f441d2bcb1d4802ea6f4c72484a62a91d390747912be8257d224752479128fabd1309474c4040e9f50c25015a87912c4a481b41868891d012f4791d06d0ed4c45cc19064fbd112860c65444e88e50c3c95bd0730655791da963c11e46301663bd8fa97302c833097a4a26062c706610f11c25012d4015a929e4015aaa4a9d183631d2b77))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed6 : ClosedState 0 238 (0x10000000000000050004000000100000000000000000000, 0x101010300a1118140010000000000000000000000) :=
(br 107
(br 146
(br 130
(k 7 11 0xc21a1085c4198e02cf21937110c009e85403576790a28da28f0a0c12c345441a5849c2aecf21531b42104c12cfe1096a3060a30a0ce10da1b06a610a0d145428c1b18780905008e136828c202ae28b3c090518e4261013d1c26d41a981d36c18680495c6dcf214507d80d1d185076eca2a3081b06c61080d51e10058451308c2c30d834b8b)
(k 9 15 0x6aa1a08aae5591424e40ea980242e11267214c1473c225b0e0c3c030e52c1c8b96e01b3551b01417c9b1863370106c93c32a9c817b1818723a010741201c30a47e0300c75560d743404f08360206c2ac32a805745d5739274304e12d4d1227470473d3197a0d441aa3d532f096a6428e0689ce41d1c58db55cfc1b218ba3e2aa2c74211c8571c8fb547a464e6a8840f91939aa21170fc6d1c172246c4eda021c80da0c1f2ba04243419ce18181d83074e51a961a0d82e0fb034a6172146d2cb30d8722eba8e08c04724e106ba8e6304e0206dc58cfcc102ee22990aecdb68487a2f05c5d27210bc144fcf4046c0906c4e02636dcf9524c1d5d0522f2a9c8b87c232cd54ca1195604d8c720107caaa585fc1878430b94aa9ba318e4650107ce1ae868551507eecb708d2dac21ae8f40406a4d5406aaa588b0d4aaeb181a258786c4b0d60f90a9b9563d1a848040af2a6413011f5d392704eaa1ddc64c8b13919261ae6c0246830f046ae49b183ecbb1683ebb0be6cd64607c19ba49e58e2552705a15570f0105c8b4993b1aeb6802630bcc6013f24c010f6d0046d1506cf41ca6cbc49b680ab877930fc7236c60fb0f5941ca4c7ac61a9b47a12148fcda6e0fc9c9315c4e7edd6d015d1ac52148f764359c8a45c014d852e16b00537ba153f4bcf61))
(br 143
(br 148
(k 8 14 0x1858c027e01aaa45d3042de5501eb255378693ed7c005432c8687b9e5e169ac75a46f10c10f444c342dcf2f630861a219385a13cf01030852a1a90caf1d0bc2d61054743c00a190b784301708018b612710c0990c8404470090c21591d074860eac97b840fac896dec21a12164dc06ac8dec610a38e92a0d875659e5ee126c59075bdac370e8132704c34fd8d865c00b840c7a14f852a30b8436646f0b20a0fb49781f696103e0bc21e01ee3c238b0869adb894c844c4590821d37126434214a8064c6901a7e1f15084c20087f562dbc5f884fcc60856c1f0d151423e0369531de3)
(br 150
(k 8 11 0x11cfc74ab186ec7c2397c7cabb72348e5586851ed914857c74540041d0f8aafa1802c27a38883308689806b095e0ebbcfd18351fb0dd8432f0861b0607a6c60681a116c21acf85ab18c074860f90d67808199e8330a54610186dda5906611849d9e3090c3b5e075068e6f679084ecf950465e21909841091863611318c762c308986b31b082b063a3183a2f8343d30d97)
(k 9 15 0x1620757c0041d6f43d3095d83f4cf00c24090057c010293a19e837c2d090612bb255061d024d20ec2b4d0c4ecf03630841b054740a8ec18370e8aa1b79c24ecf970d469a2da47423809a665008e9f95609028042169384d2bbd31f03a4238f84023b8bf961f1dc10756eca1f8423e0fe082f886123adfa638c756ecb662a23814020fb48026f2133c0a9b07c070437af8051bc050c2434b78078f4c2f33c04013f0619937f1dbb299e21aac142fa1917c6cf01033d0fc17a0c3c1d1b0bc3645b0a0c614184b8c4f045337821a0cbca47a609f8485e0dc7e6ac3760bcde296107e3b07c7a6344594a8d8e81b8fdbd0c1b132f074430111a865f0606c608e3a4207c3a2a1796fc20a0bcc226c6418432133c4cbe6f040bd8d0c0d979a2631bc54756403f2d1990dc3adec6c20dc0a860fd1c47151d8311c0a10d1457874c6484c146119f365ee1b70fc59418a8eb280997b85060a17a0d8c0e5c04cdb3c0f90c8cdc3f38cf4219b884219091818087e2c849c60309b1812109bf8c545945812ab471bd17c6023a33c1d53e3e106a1d16b7b0803990bbcb49a1996471d6f184095da5c5c030ef1c581d01308071a7083a53075befcbb93e30f834b0d)))
(br 139
(br 158
(k 9 16 0x59372149872011365e1d1858c2c9080e087aca04aed2cfc05a3a2f891eb48232f050bd8c2151484de2f2acaba33d3252c2bb7b19c8273d38c0f955a5926c61c8d9ab71a598cdc040c7098554290284e2f59212640500da41f2476e1c86b819c9383970aba9872348e403860aacb783970ab81c9e8187a570903ab32e428a00815b32baf83d31b7a0c631c92c040c011ca0c01419bd86ec610dec2e1418acbaae984539093390e7854c4cb0ac9961f87c54e100cbd4c31819cb7ab878f34b4b87200ce4318180ac938969704c7265259f89737030d2155902db9180a832c802839f0b9bc690e87a592f3783a831c8bf282a4b0026e0617dbd9aa8d8db69008010c60f969396f1a4591d1a5567201808d81d01318e4b2c21a8fd2e0300d2e2e018ec19a2692280455007961f178126900e285ebf1a47c3ce5bc010e87e0081b4c99260098dbc07b79c87e1f59615713e1ff0391d07cac83713008186e9f37802ca1311402724bcc8022f0e4dda6fc9724454011c87e53222404723a0bf45a47c1d34db918d21bb2404348f9c82df6da48c349b8bc3e725216ed26e1badc1eaab4919560b956061fe52283e02720a65806b72f2dc37598f93e4119bc7c4539008eac9080a9a48cdc5531965843d01f27e16584463e1088c0c0461049a47a34824a4013f0053210b48f826093448aab69335960206724e06e0f8eac859370501415590121e35d)
(k 8 14 0xb26b875bc5d0ba2a0bc3aba12be460036f5d5f690c2724b82e0e87c8d8a2a0a85e012db1575a57c150081f151e975a5bd54229c8d34506e2f0501404b20f8bcd272babe3241e2a07809a201030a41e120487c070a0e8bc2f3903a1e59011262f5f691a2721787c04030fb4adaeb7805354045b390e5a5749d5c0748b1f5b610b2c20205fb60a1e80b480e8a8015b5d6945e302a0fb4282e691bc4e468a09c8c0a808d2de42aa7088c720ba4210809c9382c8f8a9a42101004120484e020672deaf8e348d501349081391a14043d31848270078d75126369450e42701002631cb78c60f9c8049d84010e45e1d17c05742763695501410ae808125f390c6c24588c04010480f010308a69015d39275795))
(br 135
(br 148
(k 9 14 0x378eb686c460318d81e79c83a74b2c041be84462a3eda1e0e81d030f9c80f0e9f916319b8260dcc7cf327218cdc048b1b8e818d80f01f36260498c966a1d3f1660f014d8fb086a1165c1f5d003de0482f2d979b0bc15d7450fd83e0b66c26443c0931804d332c3f82718cbef975d151d6d0d03f5d616a81ae31f0cf71ad94c1c81a5d174c4b84c67a5824d74ce367adaedf8c2719f836061b85e349bf18f89b09037a1151f05d153f016d0f07c0f6d185aa1f05e061f00d6db5748c0182315008fb784bae9bcfc971f4700c6f0091a15451f0d17e7e010fc3e03691740f16d74fc23974de45a11f15e3234e9468bba212013047183f2f0b42009174c2df188e6b6dcbae8ab68e908970ff543e5e06a4e7e118f9c8318d88435c60847c06909c84806d20d88404740851c74108e85ac60fcb66c241d016d95)
(k 9 16 0x468a19e37322ea6584096d0367216ec667cbccb08981b30a580491009847c9706f9ec36e07c02ba2eea8ba971740595b48c340983f91d075b40f0ead8a81e3089e788567846cf095d01fc60dab636d8918db9eba2a046ba5ce9848460917e7cba28e31f18436e34b136c32e006cc2ec999671994e35d473f0ca5d47b700446c8a3b685d8571ac47c54ab01f212031062a01e34b06c8a0f9b56e121f88f6e228f83eda2b2e3a0b71d36a39823e2a07c252c6d054749b619707e3a698b314b6d507ccfb736b0ae918690922348b31d0547c00854b33f04c2b6e3a1f47230756ec205d151d61074c2012e88bb307d74552e46da1b48c4b1b002ba1525a5d873c842708c3a0231b48379f2a0c64ec20c6975bc989d8483348d8981b138183627096d61765e6d86dc0093984d23e13a5cb30d8022f5d6b6d2308e4211c3eda3f084da462a01b483e6d0108c3700c9b082a2eacdac428bc4c2ab304fbb793e50fc066d010fc066d831b1d0d55))
(k 8 13 0x2631d0fc016d2d12cba72de264d4991304c0409ae9c93826990786a97bf1bc06ac7af324e0089b974b0f3f0bac6138cb5d0f016dcf33ccf36b186d1d0101f9e3622d8d9e2e9c938aa5d0e49c4bcf23950040f19e830f5b1503c0f1d6919e275d1186825dc6d601d3bf1b45be31d0050a139b4252e075af8c3c25c55b5c61b43c041d0686a4e7212ed6960780e7ae84d9ac15010f6d6791ab83d0aa5d7c0ab4b1d0141e18683a4b8548c15016d16e4b29cf5521)))))
(br 157
(br 134
(br 92
(k 7 13 0x4a051858cc73935410c4a03238e0492ac31ade288512bf0ac83a0489ca802b7d54716e2a098040aa076e038e5bea8b718e958b1281809858c4b9f8b22331d5c0ce7bc3928872c2012dc55949c70adf540199a593f9130b18250c9543f4aab818061208574212a818ba136e020640e043deaf2e7e2b8590c8b2abdf22210339cf)
(br 97
(k 8 14 0x144c2c639144c2ad34928b26313cad51d52bc0191004c75b8e13f558e51568a2c31ade32895595115a2a2b52acad24a1281a595465442b3624aab4d2aa084255a4ab4ae8958b15404432b71c5502ca9184327e39c82780eb7540134ca92e28b22b947545780e398ed5ad6f5f021e1512c8171a6dc940c8b9653c0ca79476ea3aa049a412a882663593f1440a591644baa2e03ecca551a412015d62a783227c23f707d80a3494755968c4509b7954700f13569286f572e82644816b4975439c70d646108485ec70558ebf056243c22ea90abac82aacab8215909096b42d459645956928522b42f178e595501956d)
(k 9 15 0x1c8392fcf10d9e1c9399f8ec628daad210cdb8e722dc9c5693e39658cdc6ce7819cf3f0b465273773ca41190f1c8e04974d551b293db808121c824a46335254632728f3cfc0aabab43511ce4592fcf2559e18c1e722290ac84b68aa5686f55cfa32546dcf5797070ad37391b463aad68cfad0539edaae2b5bcda2a95f3cbc09abab45511bdeaf9e720e254596d57055956d130aa514501ca6b401cfd5b462dc9451450cf792a518a495596d1cab55f3d8c511181c9516f1d0c6ab1fbcaebe1162c5d251c98eaa22954c76a8e4aa334615654c7395727046852504bdeba10a298e0e71cfc64950e5658eae09e54075912a3207c7556d04a13b1c48c9885650fbc0983c840f5128d0d14778981c2143551b4640387f4518b0fcde592af7826194557cf010b3450c97832da0a32a5e68d692a13cb565b4147bd14339ec60673c6d6a95f9e8a3597cc7289b4b42701e592103d449343450ce7f78088667a2886cf2c8d78fa2164139673d0d14c71173c67bce4240cc7178e409e15682f008b895230d56921432aa78ad1178424430100e43952fc55f144b22dcbd5b2ad5470035a5687200f089799004c60745ad572b42309872868a120606ed3aa04f0db938c62f25c01dd25d1c5c116b58c00f5aaa03abd997842430c817a1d9a284818092d095552f233849747130554fd1824046b824d2049a486ccbd0edf3c31edc8c15f849daa15e476f8e262cb1c4fe5384b2c75501094230980b5401c70958eb4232280232119155dca5bacc2f5ba3aa8214501d5411978b2d1075797cf6d05)))
(br 146
(k 9 15 0x61029b3c8655b4246794807caeb54840a897558f6e0214c532a4a83d652530e79798c13c343dcf433900209d50a2d5470c6e15b89857c7016d18c3bb697e7928a209138c613d775434630f4045f9e86354243d5b8087a5e2796e26c72a0a04aeea2418980a3901654241c92b08c204f8544099449754a1329123d05c6128b29298e8c1727ab80fb0fd7426551c6aa548c955505583434ab28d51ca0d0c4f026018307ccaae86813d5002079744c5c13d5251acc631898534735848ba4498c4a7e12975540655b4742f1c824010011d0f4e4136343830aa3a2f0f4044ca78baaac72a1a18c7235544d50d0104a186301952708b5b8995daa00e39282b8a56e26c6094baaa032ada18e7a721c87b1a5e098045e07927222f396303f571e978b94f22c7e368053c4d8e54029e71a5e3b8a202c64b9e06068010d95034005061d2dd1c345b80a0c9c4e558c30834612743391478431848c6278080546a7c18680641843150180db938488e8a8151d01056dd1f544489e7a03010290195006021fb089b182127027213f6139cf4b)
(br 148
(k 9 16 0x1aa038064b0fcf0044693214393186e020625cb87e387080b5b2e961beb5aa3a0049d8e31d684bcce9e781a886367a583a139458c0e4852f3cfd84318e4dc1b8197872d54b812974b0e4372f03130244bcc82839974b0e45e18c12731a3703354056d0ff878da27912726d708da1ff0f1b4d20b84c14bc74cf118121c8073c01808391d096d0fc700600c4c9ce58ed5004c0d2e073f4b3900c040281c0cbf3c048043cd5678144be78183b6838c682a716b05403aada3a426a9bc4f0bc0c074ba5e79c24ba582f00f081817e11329faa3a1aa2b201cbc02318052e1a8485230b19b41c5f233cbf2c011b41c84008bd5b7e01a52d5ad2b65c5c6a8487a5e098268e2ee7b1a78286d0901ad2118341446969a40a07cf2f19e6d071b5c4ad22d644e56e7852da26c6139b413cf0aac66d156c607cf0feba4cf5680e3689b1c58081801ad00a668a73eb65c3089826ad005849c8e2c95a610701ca40384c040f3d8d2c0500a34518b93d1c4cb18518b308091663015173201590d15a4a46ac81084aca395a1363007d28b016d1d95)
(br 150
(k 8 13 0xc303e7b1c94b2106c62f33c263716e035d4b979185d4b978c7263ab25c8f7896367803373918d2e4685d4b82dbe785d292cb097a186807611a4c20e869b4972592e4b1305e6d9707cf5904facd6434e401c702a0325808024b39164b31a4bb6e3d4b8297e7a1908da01014bc61008e83a309a46f0d430c20d558e9720626c63099f0a318063a1a96098db9e619700403630352c011dad0046d1d42803013198a3ad2008b22c8297806c600803063a1aba4b823cf076b41d0185075a461964764c1d00446ad67d18da239b4746197852dc011d699f2595)
(br 158
(k 9 15 0x33c1c819b43918da49333d74399799133543936e784bd5374a9192e4b1aa020fc06262eea92f2b063a42b20788902e282a4b3187ea812010e80acf0741d0102b3f7cf4d567a589913631bc0eb291d68122f0cf296a9688e260201b18022f31828c631816640214b0c0b063abb2a00802079c8e8060287206461ddf19e460503d1a13127cbaa3a2a1c80495cf16faa39178992a2f233540500ca92ad5890dc2104a1754547574051267235030121cb4818781cc9a54264ff44bc0c4c0f069912ac06267326951d630023a0e43a265b8086b9f566799e72168e413cf010333eec011c839356335475361296b29e18c74056799e960ed98052f971843a2580c4d8c1d0bc3a475b2a05ee1b7970036609b18132f970302901cf0dccf01d512e6e01e14b003d5b30240600857552c0304e558c04d8e5417e1971d5951254060540a2607c48465d954f2241e079383a6120c4e558c6318c3d4b98d45bc290f52e0a4631aed84bc0f24cba4e13b08108e92cfc13258d71397318182a4b24c72a640cbd8d3d64e4611847a2781810c9ac986dc0406bd1970904d8c0c590fc46898193a59c85105e5c23b7050b2462cdbd440cbf3c0498c14cf4b1a6c60498c14378a98c050048515595d1d2359e969e004145d1d25db99e33cbe3401004c6d26e04b3c630118c63ef69b703d543)
(k 7 10 0x996f8d22640f3d8c055d8139f5a126139ebb2a17409e7b1ca89c0e89cda1269003095d2dc543902cbe790ac82303a395b6f13e38de1705e1db300f7c6f5d239512e0bc053d4b81c287202979e601ea80ae90e7a180ac700f3c328e83a2f033544fcf3d1aa3a2bca08f9e9e5581c746f13b4c2795004774a97e781b18e117e7cb83a02aed9e9903ad51))))))
(br 162
(br 97
(br 131
(k 9 14 0x9f55046421216c1f2030422307cceb4846428082310ce97da439414b2420b8c84a385739184252a8b95c01abaf808af5a0d5052cce90802019c91d5c3905c530290a38c8480157e7484e5008c2175f01aa825172347c06aed38a184843f354840161570c386005855464931560c1fcf8d20155230d5010c8290802c2860051ce500a0c24ad0e4ade500aa95a6369178ab1301e860269224260c1f2569a4014718c02c20088e0a309c84c2843095695a136304ce44188f6d5a344a58da459194a40a2f87b54040d3c3419064e431a78693a0c912595525112634f0d010733a1916402449ca784829094aa029f5a06884011120258d5a5fc49d850043554109c9860232c214c8409590a4b2ad3088a2913630641330e698e4204ac9c81fd03e1e298b224c329073121ec2117042ae5f7aac0c055db431f5404d56904d5a2c808d56500b4928d50104c021a61095a48400cf802636113e46633c406b4ad11c6300b0c28bc34148044a0197d420b5a004358da53c2c807bc31b48da0298c029eab856a868426309842021658c31ac89ab421693bcd2024a148842501615b57e3)
(k 9 15 0xc95c53ad254195a035c75aa6c2021030d15ada368bcea78571915c23e3348d2011b5c6260a4210a7421e3ad25d50340d2117801b0c6f4f0f1a4bc360c07e0157216f719c61080453854f026dc210498cb710b480a02061baa860492248b6918d593178c23749813612f55122376d0546e3697b78dac2ae0a98c00b686d378a8075413235c66d8911c187843010de2a0a80eac9826d504c14bd3c342388de51fb6ce80ab68fb546d354da9d150db3a13626aa18d58503faa2bc646008d61f151263f369563e2baa02ad61f6d03e2a0f80ead98354189883428a807553c1f027e598b26de2a01adc07550c34030681a06c280216c547f8f541c8480465a5dace30de5c7c71e587f5455b55c2dc54af8a4b85417b587d5db4830d04c0ab582a3eda04c560f8d84856421118460531d68130a9186f3691848db5b3a36b8ce31c62a970fb6ab838c7c548ce3055b411f1adabc880aac47daa098042bc64611e3416c7dbcd525c7db4d5e3155721592dc9115c85649d718de0ff190918420a118deae2bdbc49b790849c93a910a5aa1f2101eae23054ae42be4882ad521e30143c7))
(br 92
(k 9 15 0x2441e4e04c9c0f4f0c90c3425418864f13ca40438c8e3f762a93c0c84c05224ee3296195034c607826192131b080790b0842de078026b0f909381e2109c2731c98026e1a80c4e0c350c13aba74571088c214307803550d487069e1ab23095c190907e461a8aadec2570326a128e064264601308321209802860075c655c9c3f0f823099566a8e9e04804bb5343006b600aa8860193c19069e32108aade01610d953913c255710c0d19010433a278dd0180a186db80a16484434aa749c0418c0c360c27544f048b20f89c944a93a1922008e49c8f3a1b8214301e3230975947042b2048427201436f0e40f0e484949dc6af8e0e654632910818d843654098681b2bc69e6389c0bb1b54211f09c0c279757066cdabca98f8c96b4230e4026110ac9ae10ea81301610354730c2caa78019b8e48c01007553c6b6a8e4372df5404850c63f8834230353c42b2254430a4a8840cad9725035ab0d254430a1ccbb098e2ac06729721435531c59308684f0f92986543098e86420847c0f9081ac80d4301a8607e6720424a611f086b4213092a215939975715c4a5681b2a9e2193d8e2380411d5c2834011521b7047211f0423f5b2fc621854d50611c8050f745407b084938122450ce48c0f8a8ef010307c06721eb54723345b6e7781808490ce86b23b08c24f13cf406023357615c0c0494914a83e35bb1232602c2c60482e0b89c846490994029f2a00523261e6ae090f16c024e42860f82b8f8789c84ca01613919cf)
(br 87
(k 9 15 0x9b4adc5e09b195b9e04d8c09d583037d54f418e407a7813d52301244014f13c0123376d0b7134f2f59003aa390e60c007553c0900c187809b1a7b3c0baa93c021a2069e13065e8601c9b56d5c8c9eb233cda011b43d5c942b929c64633c949e1e878e16e279e6ac180b91e79aa054d36e014be7f198ecf0039e6d0f05f9ed523572503436879aa26ae38cae1e6a89e7815cbf3c7c01d50e3451f5b897e32be79aa5895c9be3d9016d235904527572cc340917e270d7180ea9c78e18f6e7a3716e5bb4826cc3d129648c6e5e03e2a8a06db8b7b31b9780e7a19090617a243917cb9199e1791812cf972103e2e0bc8f8c6a87eb402318bcd501e30027a108d47f3d5c947181a23972f0aa42632cc422315c4611aab8c0cc65ed211b1c1e919792e3d394184803d507ce512042235f393d014309c63cf0694db7c699fad2f052d203ca6b58f8c1684c041e9c803aaad090475a5e34b3d5a13630d4f9518c0486ea9aa002b7156d233546380b6ab89e2b97836f9ab80e7928ae0c6010f004be0c342f0bc849f9e86068bd9e086724f0d67808632913ce5211f072460689d9e424f3d13c27e70e50641a7a18184ca8c82127d6800e391b682f21cf00218d3eb5b42310e7818391f18c230677405b4c73684321cfb71513ccf230724e084bf3d0c148f404432f5f6904e638bd0c8c431cab4add50324e728b8b2879e4231d1c1ccab5423ad274f099d)
(br 98
(k 8 13 0x1122f0d632b59e14b188a721168a658bc34b4046302e4f4504e034fd3f6c7a427207e4cfef0119950e52a4888f3c39026356d346b47209fbc073c84394f9d0e40d4eb54c60104236869a84226724e16b3d3a4e9121a721072a0b5b402830f0b4bc358d3c4f255b4021b654270d5b4849922842953513c4c34e55d64108364c9d23021d5639e99e5ed219f26164353cbc648599117e886c1b192a0b654bc318693a4e5fd51bc5721c70ef9d2127e780895234181bc871d2aae11ce84e325f925421cf04f2a6b667481f903f31ae9453484f133586797c699a216b9712a2f45107222f5963d10d3943)
(k 9 14 0x7209826732ad509410b48e50f3cbc2f04286c717b485e3d129a45706ac825ad34e380d4eac81e2b8c8473a210d22fdb1e86a1e79c9b8ad046ad212cf797aecab043210d5904a196d118daae6886ca85e210b21a2c908550d95350349e11434844f3c66aee56b4e495055bb9515dc6424a4a8351e90842bb953943691f0256d31ce30a5b6555c431642c97caa780f4312b16149b43d3c07a7acc1868984a128c84b3a1b49309a7ac8933924cbd0c340cb68b2725d9286a191b44d3e573c0e367abcaa741371869492b769e25ad0bc09d6f19320bc4ca40dbb952549439419065e0344fe32f1a376732a86d2c6084194dc4c373c03d8c360c38ca4349483fc42931c5968552bb6b3c34f88b59fc603faf107f83d161a272a679872a11e384295255a78c03c873ce3679b65403c9c136d37c757250439e1b5c64a4610956140f3545a552302f2d09a7b18684acf03db4133919e1e67908db8e11caed92ac6aeb21545cad6788c9c2313cc7236d0873e1674833be54254a9aa12e391b68274a897bf3c11639832a939aa09b18f53e543422c6e1ec7cf13c4e27e784adb2aae320b24f1b84c3c34e301e26830d950344f09ec6532a5e2f8ae4ab493810aced8f434e4e309c2310f1b4811c98879c5a2785e37ca91dd8f43717b186ea85b10b8d3a4613ab86292ca88b6f2117c6eaed38e15e4c5513a1674ef2441eae32278de932f0d16425c7178aa77cec29b61a7981e592f5721cf4301)))))
(br 167
(br 97
(br 158
(k 8 13 0x114de0d3c63e1c9a4021303e10723ec202664024505402de3587d85b564054a7ab0661224ae6338d2e54648302a63a300ea95a72808198534b186185349c8051cf2896ad012301423892598e0e540ab68bc309c98c3181b4cc837319a755bcd510a3e634ab680800d9c4889a304f8c548d71a586d00c4a558e0d653c453854c31896120103830e402f09645c6105e0a011cf08f89537a4ce5c206ae6a8e42f0e665642f53355bc99298c6896f17c1a7a18e15695a8a5a2cab42cf092b5a0a5e6102cc48dc54c7aa354b4d60fafd8eb5bc4492f8423ad0540facf0ab57c04050029e1784603671209a346b2184c0509b2f18a8e1e300a588b01631bc5e61978351)
(k 9 16 0x5f3681b88565b48c394ab1ca26d5b0b10578c8d6486109c258d6af897836f5145144108292a72126100523c708e0c13250a617099530b684a31a89841230a4c41a8a99aa5b23228af18c84261128c32cbcc945c2f10872c24b928f819094a70bca9e1174c39008d5213485e610918e95292bc7c043f20941c0a392b5ac8a2544a2e4f10c7c07041fa970d24505094e4218fba4040d7c21964212cea9f9aa992b5aa61854f06b421855aa20e30964245930cb8f95ac70302f10a1967546a8382463a98b2c30a9e02aada1073c2970a0718eb212309665c7e34354858e03430b42a399d5f6f0216fd5638324a6112e8a3541cc2090d61f6f1505406140125c854b8f8ae38721c84803e9011830a2b3ab20d6c2a6308d75a4a468944509590a48b01ac84a265581c4503ad6304a971700d1418c07667eb27228d8403ec1fa0cd187e41749917045b499140c0655b4288452159d50426f22ace38a25904d5a4a6a82b8e45ca919ca129b44733a263a540a90aca282803ee54941b66564512b657454c5945630510ff08a3aa01fab645950fc8594adf95a954f35499510a6547e8402a88a35a3195a638b950369e357))
(br 92
(k 9 14 0x1c8e1b701092712e3859e02124eb628824c23180091ca984e4d5418a9aae1184e400a89860c249c41ea98f8c1f8550c3e24c420f8aa1846c27209143309c9a8e12450ce4e10103043c23e139e320e56429f0ab472421cb08072b40ce52e4a5695ac621b1ce5bc2544a06721292a733231c966c630d5709f849c20602252540170ce864e7cc9c56cd84d82f086ecccdd6cb80a1251fcdef33453375ac7c607f34b2218fc041f87c96b4433082170a198464170708661e110cb210b0b841cfc213bd8461191f0020f9084e23e19d0fc3ee15924dc270c8804f30c90a1819c83e1363ee125ad042084ff8674b2084fc211f613997cf570376b4d805840a39e2a3e0516e0a146df3c0784cf33f841502a0c242ce780ea8954f0de611f0080b2ea35a0dfc651ad04301510a42181808c8de9100802269f06c6083194f950df2a0ce7b081746a7ac849818c32fe6298c8a66f1bd1b069e0060c9c033ce5c4e24403c26119cf43390d)
(k 9 16 0x568047dc22cb69186904cc8ca024e56b1dc2cf165b4048093ad897cf38d9eb20d2e33853a129721cf4320c172ec7eb4210bc02bfc22752fc200c24035a4e25c6904f0a1e7a8a282df3f840183430e41201048ea8bf94246d0189385aa2cb68a82f9504cd29b59006123689c1b185363002060a4bc65098091cad6a784f2f0630305c872e5f060f867db80843b32f89043b7011500b90e0f0c176784d64be5f844f7098c650187c044f05c9e032d34c297093d9764beb5443410cb213c2ad1c8452156a54bc0fc281c395681a5c94ad10ce44a0f80c26021655aa2952f5f0069e1c809024bd4c0e75c0d17850c008061784cca792e0bc0c240201a2f0ac86823396a89100ca92e4b5a0241fa008189401914241c8180cef09383703e4b5ac6218add921af8860e0344286065e07c865e0fd684a03564bf865f3c00cbc0297cf0071c9b2299e01210071d64070989ec64283f61684c0c04c708c439e22accbceb68596d5685a25d22b24525e6f84242513c1f25ad36b186dcf0356412d69569be1510463e08eb53e54bf8d5c4f38cdaa67192b36368091846054c77e0a98d3cda1b061082e4a17811abf084f19aa136465e10f08fe782e63918234f12ab8570b88c973db41f61c7c212898042b6eca1c85e4eb69185ea2368085f9e0be244189b1868709782706a19c898e13850cbf3c2710f3cda02ae41913c26793c5e319cb84638343090319)))
(br 158
(k 8 12 0xe3ad27a9b080a53d50c6394ca98840914d5c13630722630ce42429014b1900369050e4d50557004529630804d23909b1a7ca805008f801bf1bc023ec6234142f008ff080196b491cc656884bf0fd8a4c07547087d1c0271b1b08d501ab92d2e0b45e0a0181461b294803af1f01ad0b44f0109f320161639511a17050f45580a58992f2a04efd2ac706a20bd8497174992a2f0bab85e9e17a88c657279b45e3686a7243ca17a5425826c72a9e3092e5ea3321785e9e07e2baa4203ed21531eaa8b782f4a8b86e2f18e553c136a92d2e420a92d2e63518359)
(k 9 14 0x18e8651239b4950b7d56f510da466ab7ac9086d595b1a56218e553c056383900e3b78d24ab1c8f8d0ce15698c978300a43e14a82f5abe4aa38424eea8c70614b54c75adea28a0a92ad230ab42b5612c2a9d610712a1f6112a5105ad970c2c72118e050fa8d680cbee2f3b5a1ccbcaaf8a210ac8512105e771c6305e740103a5caa380ee4ac7060047c931287d8eb5447087d0ca38ede0c242b24ee380216d2653630c7273a3194e5d8425ad956d55185aa0da052521ea836b578d6c1feab7ac90802f0a1887aa0da2e6f2f10acce88e2d914ee470b60a00964a63fc7c22d91477471dc22a787c85bc12a4cfc10ad8ff1ea82e45005aa1f2ac1f0701b1b781f010ab030fad8281f5b63e3ad5114c5314d647c2e15a068a22ce8ad032b65d5714473183900826016318d1e4f0c174980193632905d64590bd1c1f07c272e720a5858d4db41082803264ca9856ede8bbc0876e8406d201809aa258f9b6156c6345e3955715c774aa892a12e54e4245161013e15113f1c1295d6c5753051612bad85e744529b18a6972a8e0144d0661638ae2ba28aea60bce88a09a9b1cab680ff0a0d44050092c009294c8ac72a2892a1523c7e319))))))

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, true), (106, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, true), (106, false), (136, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, true), (106, false), (136, false), (148, true)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, true), (148, true)]) closed4 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, true), (148, false), (154, true), (100, false), (88, false)]) closed5 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, false)]) closed6 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := OMA.Board238.result

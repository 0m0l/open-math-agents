import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
No extension of the listed partial boards avoids both progressions.

Use a search tree whose left edge assigns red and right edge assigns blue.
At a stored leaf the checker alternates forcing from red pairs and from
sixteen-term windows. It also looks ahead at three more binary choices.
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
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells below `e` and their mirrors. -/
def maskE (e : Nat) : Nat :=
  Nat.lor (Nat.land (low e) (low 238)) (Nat.land (Nat.shiftLeft (low e) (238 - e)) (low 238))
lemma maskE_lt : maskE e < 2 ^ 560 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
    (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x < e ∨ (238 - e ≤ x ∧ x < 238) := by
  rcases bit_or.mp h with h | h
  · exact Or.inl (bit_low.mp (bit_and.mp h).1)
  · obtain ⟨h1, h2⟩ := bit_and.mp h
    exact Or.inr ⟨(bit_up.mp h1).1, bit_low.mp h2⟩
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, he, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    rcases maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF) with h2 | ⟨h2, _⟩
    · rw [hs x h2]
      exact hc
    · have h3 := hs (237 - x) (by omega)
      rw [show 237 - (237 - x) = x by omega] at h3
      rw [← h3]
      exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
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
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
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
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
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
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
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
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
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
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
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
private theorem closed0 : ClosedState 0 238 (0x10000042006000010000000000000000000000, 0x104b1118410000000000000000000000000) :=
(br 122
(br 139
(k 9 16 0x52c51c8d8ad15e91828e25ce52bd4302b54b2c63acb74dc8f16613a46c4f48c8458a5a363f846c95166116275432324ba4e2862864b88c9432acaf3bc5045a85aa2a115494a910116a2a4728a18ef1fd330a78e629e55d4b22a2d40e51fcb72020e614ea7a4a54a361ca15a2dc4846b11e08f2748d8b724a548b51372b64fc8d9ca3982dc4553f2664e89f9ca4d92e2362862664792e24a394a9125454af0a50e62bc27446c3988a95e4a84b8569152752109511e728ea0e60e64e8a78ef46c23c4b9ca12a2864795eb38274a914f08d91e398af395252ecbf08aa7e49c404bf12713f24e5b8bf2a42dc5f96a17e50c4fc8f1151dc23d3d0ab05394753ca1a469395e6581e44589b84f501115485434fc9b127097a567596609953c4dc26ccb1669f826e5d8eb22c53c25c75a6e9f851c5da9e8d91e5b8236b992313d50c8f04f5434849b09b091a7e4cc8f32caf0998939663c89393316e2ec8b14f46c4aca0824244a7ab985088f25c23c8d92748caf3bccd)
(k 9 14 0x13715e6794e16126e5fa66157262296a79330a929e929de1c62dc27a4c85cc9195e08128c20ca91765ba9e2469984b89596e929de668ab875a8e0e32bc970b50b504c8b51fc71952a780fe54a9e7596e0a72a44b53d14f0a929d314bc16e16e29ca90772ed4f07d0bb1232a5312bcef2fd1b071a4e15e15e47851caf38c2bc5582249526671a4e12e29e5b8a7a4e8d9de0b515e939960969762a5330af04a92e0a512a4b8e638cb510116724a38c7b0e329ca94bc29e8d8bb0548e34cc4c51b2bcef2fc04b5711de53946a5829ca38ef52d2312f26e17e32c4ece32d425caf0a1a8e4dcbb0811c62ecef4cc28c1965ab0a25a1de5d8af25416a658e62463bc5349696a408a595325a2a67784a95e12e28c1f4a19162bc9696a71a4e67a320af4940af2a52546c12ea19310af50491a6608f50c9582bc504eb51c4b82549d4c42bc54850d5111b59cb54642bc2624cc9b15e54a4a5fa5e08c96e14750c9895e65a4e09717ea18a1a7e23226692851c5ba4a9fa4617e1662fd250bf1462bd1909750d2f0b31231668c85785aa326584586692e0a0902668af26c59852c9193a65a869399e0a1a8e25caf12546c04495e5589750c26250c8b50415e275434cd2702753326c28e8c89d13348c4951b2bcbf04fd2528c12e4da661469184593308b13a5d84cc9d4c48ca4e67851531041a7e52d1b256262a084d92715212750d214cc1329f89fa3625e4cc9f91b1232664d90228e2dca9494cd3bd15))
(br 117
(k 8 11 0x26c46527096a3214e26c4b48f4349396e04ba5e8c8a98e54348d88d825d1b1314548ca5e5797e29e12a3953704f8fa59859872a5627c9d88695e6089584cca509f2d50d12b454cd04c8b54ac434968a126c4345b94e699ee0a734c458166959ee6682ccb703f9a653834ca70d32dd370cd0a70b753c979a695825434ca518a3f8668c523d0d28424e2d4698478b32dd4f12f0f70d32dd4f4640b714ea79ca86834ca704d8a753c9f96e9ba5a11e11e8c834d4f43434d2b2bd17)
(br 102
(br 138
(k 8 13 0x4ccef0f71de45d2b0b325613677a1a08b9668784bd2508f27e4344351750c2cd2b3dc0b343c69936779260f750499867823d2f3dd25059a1e3dd0d01365a92527cf74ad3b08788791749428e4c56324243c8ba1a03e9565492107b99e86a864d87b8a2a2e26d2b1252622564c51b0998a94948f04492316113698a662668ba1a0aba6686a427795e08695e8b85484d82bd4727e3e8a38b709f16e9f8af2a52511712627c58c9b4350f12b051d0f2a52504989b43d0d3dccb)
(br 135
(k 8 13 0x4d8e30af1968b838c9927613665a6e29e4ec1f49e95e778578cb0f709955c69a76868548718578cb45d3d07b87b9574fc779262bc2ae49c7baba4cccb4c5450a11523bc1a64d8e328a988698f74343bc1de8d8d315e9e89b8b2ab20a1574b2a9e86a2e5289f933152534ae838d4f3bc4ec658304cb534a2a621de16e2621529b867a1a4d8e30b73bd570cf1de6993227a2cc6586596e0b753c939de8b98a09b15e658678af38c09f284e31969b83dc3dca113b29e579360792bc51cf732c33c7b84e5572bce3434b516309f0b33dd4f05ba7e11753cf732c1eea782cc71ac621a45c7ba9eb28478ef2843bc51c7b9c6578a389f08f2dc29e5ba7e2bc11228e7191e7b996c189b94f2c646c53cf704fac61de8d89b859a9e7b9421360fa264ef2bc22e578a7845c8f52c999ee658f61ee2844c45090d2bc13e50a6e21a26e4c4a11172bcef34d25)
(k 9 14 0x958939c62dc2825b8b30518929312024ba7610124a48c7d2bce333c14a808a0a4a28a40411e2854f494b312f15e9589289d8a12ec49c49480ae624e4b892a46579c67b85b8a315d4f49584f4958498af4c55d0af2624aca95142469e931266528678b731413b4fc970a09232bcb7494ef46c09b2cd0112f16e1667ba5614a314ef0b3143054966928a18b34acf70629a653c4d9de4985a9270b516540423c5986983f966a7a4a7b84d88d8d353c938c524a77942026ca7a6e45a7e24a1365b8a785cc504a2a96a7a4a479ee6580ee4f5255cc28e8da4627aa185a8a2a020ee4f4284d34949b0a11330a134ca69369589585492111626c1ee9291eb984948f2ac4fc93a4665891854a8a13d23ca50d3236929de57a2e27632c4052f0cb15e8b84f84f92f4ec1c6478b19365784d9967b89b869a761432469995e77833c77a460cb2dc4ec5799e14f276458509a62bcef09b9361961962bce326e459ee9980f2498af1960bb53ca15744dc34d4b5951729422451cab9c62dc32d17051848c97912579c66784ed2b0a115e4d82849f050889264af38c659ee5a8998b71411a61c65799e1392bd17045d4f276a58508af2624ed3304ba5e2762853722e699de1a645c9588b8a18b31963d8d3256a589789c96345d410a79422ba23d3b1961424ec65a629b9ee9284cc32d172dc26613669a766785182854f2769984cd570919169b91734cef3150d)))
(br 87
(br 147
(k 7 12 0x1332828c88793d2621568c84484b8ab45d4311921e719de12346428a3953143c46543098a1e12a12a5aa3271811748c8c90f1f54511912346c878879c64a8918449564642ad31454ef304254455430a1a325382953121e13b2544cc5394a2ba254b5464e333c15648ca122a14229e38c28a2dd5722a45a62878878e305592a51d4307191629d31464cb)
(br 152
(k 8 15 0x1ee998978f70f74cca50ef0a512a7ba8a19e3bc0a9176aba5e29e7797e1de9d8d30779760ef29cbf0e333ca50cf12b17e17e718a74bc2a45d85397e34cef12b1c67ba8a12e33c2ec5f9de19e7ba4a8d87b853ca08c14bd570ef27634d3315d0ef22c25ca705f8bb3bc7ba6652891891a669289192f060a827b9ca86813a5fa4a12e1ca17692a8e3dc4e8f60cb1c6678304e30a932c1526596e45838c2a44a97ea2932ab84c9a68784951b2662366784ac678bf264434a709b14e13a5fa821a627e5fa4a9785048ca662ae8d9de236196959ee18205450d4949d2fc16e276ae91628e2dd3313f10d1521524ea8e929961474ccef43d15)
(k 9 16 0xbb0a91472ecbf1a615d48c494658a74cccf05fa66778678bb2664acf704a9de2ec67816e3e9c63bd2305a87d55c2d54714e5f8778a134d1b0e30a734c33cf71390a52ec14a5da327785a8e54ac29c1cc999c61a677a4616a3944e4cf0e51ee38cbb11905a9ca9c8494772ecbf13934d2f4341ee65822c5083dd2523ccb5cc59c51c77a862021769291e5f85f8929de0ef2ed4314269848c5f8d31cc24a5f8d34e410d254529252fcbb1dc32c1434fc50996b989693f236918968a1aae4fc2ba24a5d91e8d97e0b514a5f8ef0bf176a18a134d3d09c92b2fc2ec698bf50c48c27e9297e478608282348a558c2ed572fc2fca092325a69a1a72a2e0a31f48b86596a02fcbb4945aa8e25a4e42fc284cb0ef2ed3d45c11e494cb3dc7b08b97e59c32ca121a22e3045d9deab88b8a388ca2e22e8697e1172ecef34d0f022e4a9de5d88799622e22e9e9012325f8978978f74ac4ad190991de46445469a4a8783bcbb11514e1a68b97e21e658b2b382327b895a2e32c5f8e624613a21e65a4a21e1de60a328a88c88c90138c46c8b85b8c143cef2ec3bc2fc46cef2568a85d85fa4a87851c2ecb73bc7ba32a988791922a5188a90f20221e29c71a32678fa12345c4950f0f721e7188d84551924a8788ca2e7788d82a44ea2a9781ec1f44ea2a92a1e21e464808ada4a8b97e1190275474552543c48c8c85fa0214f48d3d45ccb23c12e2ecf7029c54a4a978959ee26677a2a1a61761a64b8ef4f42fc25c5d9a672a2ea1a8a12e43c43c24a8aa867b8494f738c38c24a4ba3643cef12b11911b3dce31de10f26c16a394f738c43cef434c102d50d08ca1a8aa1e65855d0d1430891463950d29c878ef34c46445438d19071a36808fa1a60e351c7ba46a18a08d324a45412eab87ba8234ce5069a5e11551d2329c48c8799613328e9192f38d0d33d3b)))
(br 82
(k 9 16 0x9e92b20243c2023bcbb45c14f3bc7ba361661de2a46998a8786988b0ef43caba2e49829e6790f10f0bb1a63954f45d3d14f40417634c54a9e29e8d8f702ec6996e3dd4f26687834d4f45d194b42967b88b89ca4a8782fd1705f8cf51c5b91705b8bf45d1943ca932c3dc7782fcbb0e3394cf04cccf2743dc4e97617e0971769b85da46679ca8685d85d9168782ccf71de34c2a47798a23643c43487aae5f9260ef02cc71a5e7ba1a0fa1663bd2543cbb077a1a43cd328413333cf70b717121aa5a1e26613323c679ee0bf16e33c718f75740e327c678b71eeae87b8b753c8b08c84797e5b8f74cc2fc2fc67a8e27e9b8a78bf2dc2dc679ee92a1e5499698832cf719e13309695112d2a5335b45384d8a734ccf0d33bd1905b8f70d329c29e5b8a72cc28c4b9c66782a41dc9733c25cbb09712129cd33bd1b05da460d353c3945a8a317614e69a4612e28c2ccbb04b93626e539a69799e2660974ccbb05389733cd33bc38c6585b89f25e6984dccb0a31332745aada09b4dd5709288b26cd333cf74342cc7785985aa6e6782d4b70cf3dccb0679522ec19e15d33c9b4dc778cb22c4dc8696aab84dc679363bcd343d3b10f08b9ee5984b50f38c38c43c8da760e343c8d9427785498a15743c29d190e321e1c68ca5a6781166782da458a733cb54644644e899898aae5b81c6989192a4464b533d0f32d27)
(k 9 14 0x86a664585392510d4cc970a728c2324554308ca2a6289c92312329c5753704b8a71a52f434d333c25c434c1092a1a699de0cf1961a632d2b4544bc4f8cb12f34c2824b825c6934c34d2522a1414dce533d0d3dc43433ce506296a0679ee3955d4dc7783049518a3943146596a86aae12e2dc56c65a328a816a24d3719e6289b89b99e3bc7ba1a69a1e0d318a9d89b84a8a93dccb0c1097aae698658608d34ec30469aae7b830469a6e4ec17e60996998998f71a6928276679a662848c9d99e13b33cf73950d0f727626e3dccb0a114504e8f72a52532c7b0cf0678679ee5499612e2a4c104b8a93042a42a48b32d450bf19e304c50c519e72aae1ca13249473033c9955c33c314bf4dc7baba69a1e19e12b3dc7790f3040ef51d0f1ee4981a69799e3dc1825b8b343d3b13319e3dc28e999251570b189d17e33d2551c27e929ee54899982879968aa6222e13d2624a9151173950f09ba1e1de8ca7622e26e38d0f4b453c9b84b51929c25a8c8ab8aba6e8796e62887845a320950a9315194b4cf0678ab45425433cc50f72d460a3222a3146085a96e045a62464a933d0f32d27))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch11 : ClosedState 0 238 (0x10004042004000010000000000000000000000, 0x904b111a410000000000000000000000000) :=
(br 117
(br 123
(k 8 13 0x17e1a632d6d073a824cc8099a19a32c5f85fa661962fd1f5ac4b46584c85f94e8fab20bf1a6a786585999a9596e099a8e2dcbf05baba29c4dc8ca66658a387396e2762dcc109b0af266958bf32c7d069aba0af32c29cd34ac1a69d8e742c32c27c32cb734d334c49511f15e15265823e419a615e659161960b920cd329c07f13e4d85b89f29cd30af2fc2bc5f9969994a12b2dc27caf09f15e47c7397e25647c2fc570a52161262951f20c14a408b727e27c5fa666981065f8ae95e9584dd1947c2bc5fa6665826d370d34ac34d1f12b32ccd2d40b527c2dd4f34c2bccb05aa8e32c1322d5470a716a5b9ce5f8598d317e85a2a0579363482bd3314e988172a38a52565785385ba56738528a18af2d51f2fce5)
(k 9 15 0x2d47281ca25699a9e539a6069a564853332c2665284793b1965a99a09fa164584b50b2d429c4acb552c24c6589916a6698a057454a8e95816a72aba2a5232bc30c9182542d4a92dd3332c3144a8e505aab28584a8919472622dc2d45284e93f2dca94cccb4dcbf12312a2947286996a0a3848d47574c51964589912b14614a7296a12b51cc32bc08112e699120c51a6528628628d3394b9246958658950af29434cb50ae8a95645185bd512ba5c98a8c94e14a14a7285786194a0a734c5498a246294b50418af2945c9cabe82bd5909715e528ac8a50c227e48c8d5945a8618574a734c5a98a0d20a720c30caf294e51d4234528b518a05a8c32bca517272aa25fa3e13153c32c668548cd31472a8214e33461816a2a466a7e62996408538af19a05a98a9f99649853c20d3f15e6189f99616a52c5484e87d2628a97ea384fcc31373342424fcc325413e2544c97e13e6696a17e09d2fd470bf19aa7a2a27e16a5f9ca22a53c2cc9ca7e52c32c4d99a6296e13e25429ea3827c7d505150990b72a41a42dc7d254b509d15915e5a9ca26e2ec2dcb522a668458cd12a0bf51ca0a2a2d4cb0bf0b708f27e152a08b532c2d4bf0aca324aca75fc5c8958b509b26e4acb717e7298a9184645f8cd48c2ec658ac9864a89584acc31962fc518ae17e4c96a28e2465f9ca1471195655d2721867284c8a71ca54832c538bf1a430c658a717eac8e52d42566199a62a3e2b222a09b264b52dc66813129c5babaa793f23e4542cc5f8458a79ca5395216e66847ca713f11e5b8bf2d4c542ce7))
(br 102
(br 138
(k 8 13 0x53c47a8612e34c9b2562162cc0d30ee9885b8a8a465ca9e9d851c5b8a3a5e48c9b2bccf13b1862ec10e5b8d30af06090e5ba9e4d85b92518659827c51c9309f1262a427c7d494770a3a4a24a4f84947d16a5493665a1e09d8af33c6993619e23c56458cb2a824da8617626253d4124a5982dc0ee9d99e4d8172a792607d53ca12cc4fccb42c2ec2dc9b0b724a5984c49f82a56151d2532d0f14b10b26c53c928b534c1262854f24a59892996959ee15e19e7b857a462768784944fc57a829784fd2543c2bc33cf70a399e918b084c4995c44c55b43c11628c67a7e85a9e4d853d4b0b71869f8af09289b13142cb73dd2b10b16a30c4fc8788590f3dd2532ce709314217626caf09314228e2dcaf1a652d4f0a11412bd312420d324c30c5d8d328427e618bb39d2f09f96e34c5084cd5b0b926caf09b0a352c52c29e518cf26d3f39d231251860578579ce9c8b61ce43850966a785089995e39d3143cef)
(br 98
(k 9 15 0x19e15e7787796e2961964053301e477166498cb4fc38c69848c4989d94f4053f2dc13b4acb9871a46ae95e8f81a69f880a6e8586989fa164cd3b071a46578578b6a7e14a2a4246a795eab8a79a68f99e0af19ea38b726e16e4cc6984dcd32845783053f0f650469a769182cc678e34fc2769f8d31c6aea3e7788584fa560cf48caf1232c226c48c859c627621698a5616e13b48ccf53c2a5414fce722c1364ac45a7e08f9de519c609ca7e22c9327610b4fd1f12b1372169f9ce09355c4fa1e26628c30451a1e7796e26643c4cc5184da1e9d85190f47c2464584da1e7399e4c85786593943c32c8791f2dc4ac16e32c8b4fc32d0f0e32bce70e714f1128f88f8af0af39ce333c2bc32c1124ad3f47cb70e315e29e224224e347ccf12b19619633c8b0752bce75b42a42dc2dce714f1c66793216e13f32c4acaf39c678738cf2a47910f0cb39c38ccf20423e5790f095a3e5b84784f936738eaae96a28e29451c1dca547c2bd0f06994a2bc2169f90f1a68f99e14f1c687871a3e77847cef21e5b82045ba7e2bc879ce6189988f867a4657865a1e27e12347caf0cb23e5b8598579c632d0f14b1167785790f39d8305799e1374cc579de3d85193f1232bd4104ed3f39d2b10f1de10f2bc6784484490e77ace11f33c11253c8b3bd3734d25)
(br 146
(k 9 20 0x7b8d30e31de57857559262738988499ee262739961312b2738878989ee6590209b2bc8f8a09590794c4e726452c7390b26628e53d0f0f714726e52d0f5643bc7b93f5059506999e3bc1ed59069a3e27e2bc69a1e0d34dcef0a91321e4f7089132739260af1a61334dc8b224b7069a3e27e878a08d333c4fc4f9ce142264449de91aca1ce1ce9888fa9e1a64e42cd3f4ec2ec3bcd312b1314dcf70959ce16632c6992f2567b8ef52c9c833d6314f28e52cf71a687b160959ce4c45053b4fc4fd0f07792e2dcd310f093142a789fa7621643c42c8794120450a627b9061511a68f92b1ce25ea0877877a7e91869a1e5787786994221e5784c50f10f3dccb07b1a69da6613f1ee1de579ce0f712339d41256718cf2645d07b84d95e39d310aea3e0f7574959ce5c877852d3b3dc8787390f564a0b2a07b1a6b087b90f282565951741ee3bd3b23e25e2a28f90f1a6ac88f90f05d8d34dcef054966284f71ce498a887b9525b82bc5b8d347c878cf12b39c22c4cd5127e1364ecaf0a134cef48d651b439c564f713f13f2767b90f1dc594890cb5842bc39c2dcf722c1ce5785b9ee9d90b08f95e5da9e09195ea38879ce21e7b9c611f2dc2ecef0bb39c176a796343c47c8789190f39c43ca910f1ce4f8ef2bc47c719670e31724f8508cb23e599ee16e1362dc5d9ee246578618e347c47c878f732c2465790f1393dc9f9ce27b0613315e67828465ac62bd0f099916246a888795e778598cb0cf1969b8578cb25e879ee3d839d470cf1513bc7382bccf1ce0a352c9f9deb2a4642c51c4c92f15142cf75042765b89f9ce16e2bc7389ca767ba563e8b50186509dea587791f2ec58d0f0cb0b71c62cc65b0616632c7b2567b88f8cf13e142779a612b4fc33c47cef34c4fc69a1e23e2a28592b0cf34c4ac69a9643cf720c1861de3dcd328434d3b09f8d343c4fc879ee65a661831a68f92b0d30d333c4ecef48c34d0f2bca5)
(k 9 16 0x1167ba820ab39c53c1de97a827193221e12e7b89d8a195e77a6627e2ae34d0f11f1c62764d88f966136659ee27617630c71a3e77ad61de1322bc1a63b8891c677a3e13722c4c9ee1de3dc5789918687ab213b13213f4dce709919626c599ee958404a8a7e4dd1f09b0af1eea789b93230d0f0d31ee2762bcef0cb4dd332dc0d315e2dca347c4cd0f05791627c136a09467385b8d323e0b728caf05196e146579ce77a4623e23e6788f9de16619e9b91f3dc27e34cb709da16080a9e9f8a79a68f99e13f1c64ed1f3bc47c23e5b8cf53cf720c13b5cc7192b0cf0cf16e3dd7353d1f067a9e9195e0e32bc24671a7643c53c2bc90a76778a18cb0cb38cf707b8ef1e43bc38cf75845842a49b1c6b6a6209b53c9b82dd3f1a62bc1a690a767788784d9ee658678ef21e1962bca91ee71aba1524ec38caf0ab93b19642c8b2967b855d4f0af4ec4ed213bc3dd0f14f03f9eeb087ba964dc34c7ba1eaeb2a0cb2dc1a626c71aba25ccf0cf43c38cf709716e1361a6a7a6e77aca9983a86985b8752bd1f0859335b45789fa3e34ccf05ba6647cef0ef1668798652828444a3e32c33ce30e72562764ad1f19619e27e738f709f9ce909c62b89f8d30e343c27e43c69a3e67833d4f0cb16e33d3b3dc8310f19e19e34c718719967ba6608f4ec4cccb15314624234c1124ad3f08334c7f2dd1f05b8cb1e42bc4b08f23e15e71871996a99ee2560e32ec7ba3e19648c4fd2b0f747c571530e328c9912b2bce70af0e723c2ec9f9571a611e55c69a9e0af2948947c16d4fc25d5747c48c859ce7199e4587b8e726e0fa15e3dd530d333d1f02165b9068f8678bb23d4f09f89d9ee418121574b747c7b8a134c73a560f216ea993610f19eab88f8a125c294f71231322bce738c9f08f07ba569d89f8f747c43c7b9c61c647ccf0a793226c1f45184488f33c4c9c67384acb710f39c23c1f49b3dccb2a4b5))))
(br 97
(k 9 17 0x1de19687825d3f21e8f8718a727e2ec38d210a734c33c538e34b42d47289fada29c2544949d454e721617629c73825c954fc3bc558bb13f42cd347c25a47c9712f29c1963bd1539d0f56438c7782724547b2562ed2f0bb43caf071a5e29e87a5a0bf33c2b24c49543ccb13f159262a58519360da38c77976296958a7832c77a2a8c85a9c6879ce0e54e424a394af1ce5d93f1191c65ac658bb43d1f0ef02fc71a7217e22a98a7e2b290a5e2628795e0bb16a314564e54bc53d0f4b433c8799613f25c51822a5f8e32acaf1151c61ca779764ac38c53877a2a879ce0628e54e4af1251ca33c394e72ec3953f05da9e5650f47c4b51c1ca6984385a8bb51c38c9712d27647c6594e878a794704b8d32b29fa162622fa485594bc8789990f0e32d4628ac9ca9689990f32c16a3153f21e1ca3145c85a85398aac9a68f99e22a2ec14b51d3309d1a6304628e543d3b0bb47cef09f92e1de518968e31de5d83953f4ac0b524aac85aada5d82d462ada4ad3f47c53c8c85d9c60bb53c8c8e360c53828d4f09fab24c4ef4550f39c810bf0af196678579de0ef2ec38c9589793f2568f8bf11f33c779ca3b8658bf11f12d1969990f1766782745da7647cef02fd1f232ae82fc9fa3e43d390879de5d95ea382564b52f2fc4ec9f896a161a650c5fa5e6789f85f9a627e34c5d8699014ecaf47c1ca5f87293138d0f25c25643c7789593b12a43c4ec958ea7295e0af4bc87895a3e3bc256579ca6994e5286582764e8b30e34853f39c52c52cbb08b1765785794b4ecef0cb2762769587394f2ec16abe92d04b8e74ed2b4fc25612e4b50b4fc4fca789fa1648425c2569090b20c2ec775cc8ca7669a3e17e32c232739de47c39c6991512d1ce4d8779761cea5a9e28e2ec304a71a6166232aca2a9d834c5d8af0d34ec2ec729cea78cb13b1ce778bf0aca7632c4ece74553143cb7)
(br 92
(k 9 17 0x9d17608791f22c9d11f2eccf10f19e47c7785094e6981164e99e11f2dc16e8f99e0cf21e9d89da3e539a641827c5b89327424cbb017e4ba624e84e9760ef2743bcbb4eccf08794208b29d3b0a726228429c67a76779a699827c42d1f1ce4ac9d03da3e15113a23e42cf71b4e72ec10f5644ac4b8bb272a385da463695e10f27447caf11f1662fcbb043d1f2ec578f61234eca733c12f2464d8a733c12e33c9b14e2dcf70b728417e9f8aca5e43caf1510b714ea788597e8f85082fc7ba964e44dc8f93b25c42c8793b4c47905fa7e19e2fd370af43c12b4fc67a767b89da3e36847c53cf74ec2763ca6246847d5912623e33c5fa4627e4dcb72747709d8b713b4fcf713327e4dc26c9b9ee6790f1390894ec2725ba9e8f91669a4a1332745d83dc999252749309d05da1e1214bc2ed0f1314ad4710f48c6d05da1e176999de5781eea793327412353c9993a5d84cc7b94310f2cc9d09b1665da7627614716e48d4f26c4bc87822d3b48ca72bccf0959ee1ee518678f726c4bc7b8a7a1e5382dcf71de50848c5ba4a2465395e25e24677897aba4e433c7b95b5445453107b91619e3dd250f725e53a764687b90f1de4cc54433c978f759525274d345424c24cbb15e23e224368988578e75649593a92898843c9b2565794e23e43c4ec8791f3bc26e5b84dd312fc24c579310af4ecef4cc2fc5784bc8795e47c6d0a32752507792647c21e3bd3b23e4084b89d8af3bc890ef15e47c6d0999de43c4ed1f294a734ce5029d3947c47c4c84ed0f29cb702dc9b23e678879de05b9366782dc8b3bd33026c959ce36a4a1de12f26c4cd1921e136918e71de3c94e5788787793321e5b88f84ec8f94e23e4ec992dca30459de2723bc892bce504d8e521e47d2504593667824c4548790e33c8b3bc0919163694223e3948101dc45a761365799e276878a79de085a9e9589588b4651f1e4a734cc5)
(br 87
(br 152
(k 9 14 0xf71a60cf1a6538bf55c33c5fa7e1a695865833c6594e9d8d343c24c5b82a4cf1829d8d34cc2765485d8cf53c3dc6791619633c32c32ccf1e4a707b854a1e658538cb0a938ccf09717669a665288784b8ef1524d84e8a92ac5d87b82a54727e8799612323429ca50cb27421e658a52a4cf13f1de4bc879a692887887a6621e5385450f494494538ef0878e722c9293e20256497a760794941e4a734d5d0cf1de49433c48c879de24643ce722c25648d570ef4cc8794e0959ce458a7404a931448c38c43c919de1524ac4ccef0919528798a1431232a49b10f38ccf22c2ba25c54a1e538ae89997621ec082fc678bb1a69184ba1ea884cc8789990f174c513a234a9494e505056327e5f839d250aca76678bf1e40bb494bf07d12a29ccf2a42fcc1069a5e0a7314e70cb3dd2b09328e28e1965b99e1821765f8d33bd3314f14f54453c9f865a76ac834d4f17e3bc9314f26617e32ca883e9592a52551c0f726d4f1963bcb743d15)
(k 9 15 0x18a494a94bc51c294a390e8f82a52516a878cf0b534c778878ef25e23e38cac87b31447c55c538e34bccf0b514e3bcd356c2d47290f09190f3948a9de14a48c1caab84394738d1f11543cc50a70a738c8c8f724628e48caca3e6791611933c51cf70729192fcef07b8d356434c4692618a22a4b47399e1534e4549152665fa8e978738405571ce4cc3945491551ccf01c5334547287297e34cef48c1de8a8a39233142a48a88d2a614e454ef1ca5f85a8a734d0f26c48c16a419ee1ca718395230e516a48ce325e39cc50e70a513f48d8905a91929421c73a46ae839d5d152455472fc14a979a6958698cf0bf3bc16e4a8ab843c719525f94a17e3bc4fa2a3e87788aa1e23e6791603da3e3b8e51de5844bc8911f33c69a4a5d8998718930ef23e43cb71f43dc8f8e32d43dc3dcb7454246574a08b51a4e50b525643c256928b523e71829d5910f51c5b8b68ab8a70a7455591ca919ce2b21414cc87a721572823948b14e549de6287191924615915d29424a2d445a565b89293351c833dc2325a93343ccb0b512516a4d8468a30a5394a71632420ac8a51e472aba2b29ca4a1460a7294e52d51f0ac89f09b394b543c49424a29d39314ef34c4cc92899ada12526c718a712518a8f832c8f9151ca538b543c1151ca9092e53c928baac83dd4f19638c5cc718929764fc8ca3e1ca4547ba1ea384554f19612e1ca2d52138c8782d4d347cb713f1764549088a8a096e39d7304051f1dc1dcb093638c39c4547288098ab2ab24855d16d14e4543948aab20b55652151d23092a3e3dc32c71871a9e24615271a6619611947c7193e5aada10f16a2469999624612e2dd3316a71aae0b547cd306592a24247c1cd2321e4584686990f224e529ca533d3b))
(br 152
(k 9 16 0x45a1e27632cd30cb1ce1262dd3b3dc17630469a5e1262769792b3dc13a3047b95218234c3dd3b0cf1965491619e32c7b8c11a6538678c12650f55c2fc4e822d5727632cd318217e14139ccb2a433c16e9d893304994fc3bc24d3707b8ef34c1f45499e9d84f8878f734ccb4cc1ce6789f8999ee43c4fc878b095d3dca917665833d3b0f732cd349443c678a10bf21e6082fc32ca743c4eccf34c33c878879ce1ce8095262851c5b9820ef4cc8799e14743c1325f9ee1de2562fcf707b98287aae4983bc7b9a650834d0f0b7053982699ee1a62cc4cc548a317634c1dc859eea794333d3b13310b33c27e859ee13f57453854862a7e928a3a668799610f32c43ccf13f21e5187790b0b32768797610f2166785d9967b9ce8a891853ab21ee31413e9999e548778999ee43c930699de15d48c29c92ab26785b8ab94124a4cccf3dd3b09197609d94e87887a4667829d0f314e73942ec5389310f1571ee43d3b33c3dc778a70f71de49829cf721e3bca134c3dc17622d5d14e0ee26c71a4a879961261ca13a39429c974eccf08599e284394a713b494d313f1ee0a943c7b9160a91a6878f7494cb20c2dc3bc7b93f15124c13a2a4bb1267297e09f27426ca9176176728778e30e559c7ba766782a45d8d30d34fcbf09b95226e5d99e15d29a548bb1a64fd0f10f0bf52c8c89b90f12b17e4a87190f1168c95217e699ee21e3dc5f8bb09b90f1eeae95234d2532d3305f8cf0ef52c33c778f269899893196404a9314a5)
(k 9 15 0x7d0ee394ef07d05a9151caa788a8e54ac4550f2dc719ee02d52b2669f9ee08b2661825392a2b68a851ca716e39cb543ccb0b515929c56422c9986925429d150cb49424cb53dc2665d9de6982821de9992e4e84589992e43c25ca39ee54855c8b2821969997605d2b213325c811a4d30a706913956427e4ccef48cd349439c28ea79430a932c4107ba8611628c5d8439a63dd4f05d8f753ce710f1ee39ccb1c429e9990f13325e43cd3465151391ee1a6246a08a0a4214f26eab9413dc690aeaae34c9288794e0a322499564e533c123266458e514122a28229d2d28c4bc919a6678678b539c4bd0f31447c2664f822c5aaae5b8a743c2d44cc4949995210f2dcb51a422c998bb254f710b15723e32cbb065aae29d0f04587726c659ee08f8cb1c65a85aaae9f832cb514e8784592516a7b90619638c7789f8978a39eea784b9c614748ccb09717677ada0f753c2dc5a89738c2324b9de2322d491996ab8658e529d3333c14e27c679ee14e32d0f12547c33cef11f0b73dc25c5b8a79ee6788791f10f11947ccf29c33c22cf71de928394a713921e5b85385ba3e678a59ee5a9061ee21e3dc216a799e538cb0cf3bd3334c0cb032c438f2ab99e4595213933c0ef1e4cf29cd3314a5)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch23 : ClosedState 0 238 (0x10000042004000010000000000000000000000, 0x944b111a410000000000000000000000000) :=
(br 119
(br 135
(br 97
(k 8 12 0x18aa3a7a2944642624d84d93a182334b355c5396e0d329c28c5d96e14a31416ea7a2a988538b70d34c5252841162ed590e511627a11e8c8e32ec9da8e13b13b20c71a4e3345d94a08355c8a96e578a384c451d2746471ad62a615e938b72ec29c49c5394a2dd3b47c46498833a9e2ae29c2cd150bb11f232a28e522a2669284c4e522aa7902ac8a68e518a14e455250c124a4551911514ea789e91f0cd314928315254553951c55c9989b1252620b322d4f52c2745084e91622a4d97609b13a18259aae29d3b2dce7)
(k 9 17 0x538409ce16629ce30739661667198a09555c2ec5998234c2761762ccd9305271251334541ca9d8729b2608bf0a28e555c27472a761766c9a69893613122c9284c48b2369984997e1252665d9a611f38c38c5f95234cc52942545282dd4f14f4c5150950a11c65291522c45498a4a09911b29d67054a4a1362ed1505da2a4e85d9c63e85385d8950bb4544549d0bb38c2a45d899a2a8c88da4a3ea8a14a39446c970a70e51ec254928e526ca90e32ec8aa625f820c719162ec1522ed450a945428e48d4538c2a48aa323e825426c4a952a284d84d85dab6a784f8b74cd1505494e72a620e5264145394a913b49ca747cc104e49384fce323e09fad671a6254916ab8494989168a8a7854a6249c4f53b09e92629491848c8b12654a365398a17622a4c49913922a539a65785d85d95e13d23e9c8bb056aba27a47d3929cd30d30a7053aa214e69aba6c82dc46cbb08b34cd94cca50bb11914f2669895e08d262508988a72bcd30bb07d2bc698b3059aba49d19024c5ba9eaea626ca2a14e0b30a7aae5b91613d0e71c6989331e4a73641321b247ca75bc24c8f89994aae9a672829c71a9e2848f852cb711f28ce51151461465385b8a71732628a91657813d4e48a92645846d4f2622729d94e6998a5c8718719315141234c4e33142aea2828d1b3142042ec40ae215e2cc365312a51553c2dc15e2dc738a94547d0a10a536537073a8a3142bc6c8e7455314cc0f6578b70af23e698574608a32dc0f2ae89f087236519a66284d8b71721594cc4cc9b0d30a92dd4f4c51526446c0af1cea2a36c1810e59a3624611ea38a3932578f616e2ec9f851c7394526c5c4bb2bd1509b17646cd3494cd))
(br 138
(br 122
(k 9 14 0x15e2b428e4d94f14b12e458ab94712e5784ccaf49c0b752d4f24a4cd1b2ec25c152a58af48c26c26c9d17613126c51cbb2bd330918b713f262578bb0b72a54f0932469984e81f4b72a52546cbf14124a27e91848d4f08712e92a3628650411646c8108b23691a9e93828c7d03e952988a78a7a7e27e51a4609188b53c4fc9894549481092aca1252c29f93114f24aa291a54a365b8908a792546c99976236246a785084d86ca7e9189883e92353c92a36b8891848c7d11e2664c44954546c8d2a450499a425799a1254fc25c10292946a58495470539b22754f1460b708b146a5a9e9fa4612122c22d4104592a29c254a3881505310a591629ca0a321b2166668a31231463348b0a58e722cbb53d2706689193aa5851cd9097242668738a353c28c66a4e45812e48c8f46419aac8954c49b12713e25425c73916274bb0459b253a666789085794e1462ae53c47931564e70bb0bb5ec1ce5da9ea3866829c99902133204e728d2f1470e72dc16e15a409166685b94628e2dcaf4acc3)
(br 147
(k 8 14 0x5d9b20cd48caf1ce12333433c5d9b2b38668c328433446c678919360a91f4cd1726c861830d4b33c5d9ce598334a10b992322c5c91b2bc1862bc8b39cc504584848b2ec6199a09192130448cc511e2e48b050521224504c5186558224ab19a242619765785c8cd15e2962e42cccd33c15ea7823c4b95e999766ca861860bb13a55cc328453c2ac2ead628653cabab20ba53d472bc33453c152668bab5855853ac226c52d4f564152b089b29ea39b2133186b089b0bb13f52d4f39d310b39311865785781664c54f2824d99e0b3262ac94730ce711b07d2bc48c738599362bcc109189b46ccf0810af48cb936519)
(br 102
(k 8 14 0x13112617626caf04d99e2bcd90b0a62176a79ce0c309f26d310cf16e2bc608d30cf16ea585d8af098902609cea78b615a90828c52c7397614269a9e18617634d4f4c42842a4d90bb39d254bc15a439410d313f14710e699420874fc28c5996e2664fccf3642ce468b92bc09b33ca304d91a579cea785089f8b70999164fccf36426c4795e14b33c579ce92a46167142314af16614216633cd92042cc699260af0b319e6c90e9183654b2463140a31363e88b364b32dc27e999411410e74cd6113612628420c6995e1262dcd953d31081043a8249834c6790e918578599b25b873a62123152578d916739d454951b039d3118aa78d30b71ce5786c8e708b12611b2a4d913339d310e73142dc738b92bc284579a6c788d8d30d328428e9182dd4f46c5c95e1867390e0af4fc39d330739022dcc34852b)
(k 9 16 0x17626646ccf182ab89988d86790634d4f13e6c89591b39c167464bf0bb39c26c5d8d32741265f85f93a9586288d09b2569f84d83e9829989d48c2fc23248cc11232fc7d1423151b0e72860d92ec73a4a0d359c6c8e714723c4ea322861564fc9997e34c39c4948f1252acc548c26654424c91a4a5f807d24c918a71529297ea185f89295662a5617e11939c464c117e3e88f054a4a62a36a2839cc10bb2fc6986291e14734c9d09997e34d2b13314155c6c89f89316e738d30830932fc69a9e8da62578364578d348c15a6c8af4cc4cd19053a464cc2bc698d90d90a734d430d315e62a5624646c1a6578d94cd1951428c5442fd1b2665d86284389192b10e539426988d9430932463e813351c6d13a4c89591b29cd312b2360f214ea8a466295e2461a614234ca5a662664fc51822d3f07d1429995e34d236142669f91b1a64085d8919334fc142142468958fa9195e246284d3574d953c1a65088d89591b574af024c5ba5629646533574d94c4b90c10b713a16e2753128451c5b95e29e29e48453c81564232ac92129623253cbb51c31453d311192749096e738484bb13128e5084949893f26651892899a324c4bb39d2f051cd32842dcaf14716e0b71f4989822bce74acc3))))
(br 140
(br 122
(k 8 12 0x14e0a890271a6624e16e296a792546c46caf1310af14b38d4713724c2367194a999760a948c25c26ca9052aa214a12a4993a5d84b84a97626259c928e32a4af4cc25425caf1252665d85156714a13359d230a514b48ce314f2dc515252a51b2fc2dc9989793328c51c51ce705b95e8f976618a58a585292e99853c8b1324cd270a714a48c52c4e8e314b12e40a661c611638c8149ca30518538a348d4b0a749c14e518274a349c14a4793125d3336430c2952709528e295332eccf)
(k 9 17 0x2ba2ec9d95e12315d2bcc149c182ac8ae96e61853d1b0d323639c6ca6223623e39c0812ec719366c98223e1367384e91b1366c99e938a38931a62fc24e8f9311360d94c4bb12723e719825784ccc115e13b52cd311f05b89d93129e609ce9997617623e1767398228e57a4e6192a1b2246738738d913a1021b291a366786c8e70bb1a650433c69a669d82666c9822362366c8a09ce67a4e4d80ab99e2ec812ba6c88f9a645847cd329c1a69d85d9ce2a24c4d94ccb9051d2739c1827391f5742ec27460a4e4098623e364504e70e71b26781ceae8a79768d8364c10e733d270cf1a61a66ca664d829cc12bc23e39cbb09dace2468f93134c176409b25c8578e723e17649c47c73abaa388f84ea4e4cc8130c550d908d9b26780a953d1b24eab88d85998234d3b027527236679ce2660e72ec7d16617634d313649b14712634c1523e8a72fc4c48f89b07d2ec51c9191f38cc12bc49c6089d8e723e4ccbb11f34c4ac8f8bb0c149caf30c955142365d8cf0cf11b2ecd908d94f4ec8f82625c92647cd3091a3634c4c55d069a462968da9e6c9160bb1a69d91f30c127364cf04991f1b2539a630c830c315d4c42a5650bb0b92626992608d97624625c55c77274cf13134d3b09889892e698939452a246c699760d359c2e53133c0d353c8d99e4e898a6e6ca661a609894e8d87185d93a9997e23e4ac5d84e85d9c6939865794a17634c0d348c8d93336433c69a76528a2873a7646c1452a47d2fc2ecd32bc34ca584ec274e74ccbb30d25))
(br 122
(k 8 11 0x12315e5393314f24a29e4954b1252acbb05493217616e28a719523e82dca91765984394f1662bc53a7a27a1ca2a4a70e74cc2dc5785285996e548bb53c29a548af0a2952a7a469882dc9d14527e13129d4f2a453c53c831454cce5494bf0990975ac4949990212e498999ce2ae246a789187b494b309729e494999761324cc20c8f88f8b89452422eae6b587392629e4944948724e39d232bc2464aca30a32a423eab821c57a3e95852c9195224c5da9e4580faa793d262b884788d0a31f4989524c84fc7d13b27e738a7a46306408b287d11a5485147d4ad252dccd)
(br 102
(k 8 14 0x4585b93214f59c5991f1b414b53cb713d48d5d0bb19e5049989e89593124c48c2bc73848c9b1c66ca6215e958fab882623c8b90af1727392624e39d2357426c2bc67a9e4ac262b589324671952a289192b23e14b33c71a9e1c623e5b9060e325c47c25ce35cc9195e054a624b8b712148d332942bc2bce70579260b72465791f28c7d0cf0e714a578598cf16e33847ca31f41725b9231ce4985983b88f8e349c7395e23e67952458498519a614648ccf028c750a31f55d2dc993140935040cf1b29fa8234d2321c314598a58c54acb712314b2463d833c5b90e2cd41091ace69a762962a61b2b0a82020c69926438b75054f0438b753d234c427616e5049195e39d7105b9ce53c91aba09b1c65984b941246578cf12b2dca951525)
(k 9 16 0xa725427a5394a5f848cc105489350424a38ca748cbf1f4508538950e30b714a48d3d5741265057310648c20cbf06710e719526283653315d05baba14e9195e09329cd331431434c5986998a498538b3364e52e429e5f8c505d97e34c930698a93151f0cf1332ecd90e70b724647cc10a709314a5049192b0e74947d2fc4ac38c5face4f422c538e325647c21cb38a7494a93142ec8f85398a6995e18a47c36453d2b23e176579335c415e5392b0c50c5294314b747c2945ba9e27a91aba12636436434cbf18a53933394b9514176578598d30d32bc950cf0a734ca505c966728608539a624657820c918a71c6579526285d8c11a623c1824c8a50d92e4b306997212329caf3153d12114e1262dc0a734c9316e5c8628d32955d47c16e48c538e733c6983d8a71a652829cc51a657a4a9d85f8d30c52e42fc2fca90bf0a7314930bf2945b95e1ca1a649472a7619e7389d862a3e364a513314a31417e4b933394b90ab97e0bf1ce62952266494bb2bc5d0529a60bb2fc698548bb5142fce50499ca5c8a594aab82e54b0bb0bb24cd34ec3141c66290609518a494529522ecbf0bb34caf0a917619e2e54b052a962ecd33654f13b0ae95e739250d91ce72824a5495e05495e628cf04394e69a760d31451ca5ca962a4d953d234c41730a71c64187194a14e38d23314af1671420e52e4679666c85d8599820d92cccf0e70a72bcc54f42461562949198a578a0867a46738528539ca6ca620950af31472ad61ca29c8106791629ca547d27))))))
(br 114
(br 133
(k 9 15 0x21e3dcc110f10f39cc507ba6e4941eea18c520427aab89b90f10f39ca756443c9b9252dccf087ab225a5b818aac99e0e7314810d90d953c5a96e9b827a514cf20429cb747c21e9d8e725a12d05996e6c98227a2827b86c933564cf067a764b416e5a9ce62a6e4da4e00b52dd3b20d1f34c0538b54ed3d0d314e0b514e69a7616a29d2747c832666794a09ba4e1268791f2dc14e5b85ba3e51812653a1e02647313b25c9329c1265bd4f04ba8a9296e8f9a610f1eea78ac8b0a9a4ad3305653323e5b869a1e28a26643d5914513317643d5914f28a5bb064ace70a783c89d514b30b74acf7494d92e424e20452a3e25a2949284085394a8fa1e25a3648f86cab213b25a9e829d2f1b29289d94325a286a2a3e4084ec4b4834f425c4fc87896a4e34c8347ca533c4ec9690f0a7a8a4f45d88d8b9a4e41897020d3f53c4849ea7611615a9f92b0bb1dd4534c34c59869a7e8789384fd795152d47cb730c49c16e59853811e5aa9e5b98a73827e5b8f74b42cc23c598a794e1822d4b7314e74dc18a30c2045288929e4f4d329c24c24c28aa793d29cc539d1f3ac2ec24a5c96e0eb08d90625c4fd2d2dd1f30c30c4e8e30e728c47cbb0a711f1c65aa4e23e16e29c5192f52c30ca0a7e1c60a723c59a9e12d4f51f49c830a728214e2e82cc9d0a31b225c5d56426ea593f14527a9396e4c824e53a9e12a4945648f4dc1369b8e750d3333cf5)
(br 135
(br 143
(k 8 12 0x5b838c8b3142b47193d33c29c34c1b26786c9a65389396a4194a1a64940a751ccf13116a5f8f60a924e71828a15d1c5312a4e331425c54838ca94c438d2733c8b0ae9a69d95e24a1c6458a793d29c15a9889d15e15e5397e0a8a629287394e6c84c820c99056aba4596e13a5f89886c89322c51c534b746c9d94e699721470d32dd3d0e72b412e4b54738c49c45ad64ec29c5b820ca50a98b35bc9696e9e85b96f25a5686789738c16aa38a514529e1a69f8b32dcbf46cc3)
(k 9 19 0x8da8a539720e72cc4b422caf38d27024c5794e528628b34ec2cc7187199e93829cd9127314083364a7294b957411e15b1e4b329c1365998215e2d4bf057ace69825a39c9b49c51429c7324e57834c990e728e2dca72e4c553c22c1666c8e726c38c23d4f20439c1ce4d8a753c2bcbf0c515e364e351c4b42cc478538cf20cd915e52825a39d4514ab2839c4d94b2364787387393629cc512d0a739c1fc609b259a9e2365f96e61813e5393d33c33cb30d33145285b85b9361c614e26cb73144b42ce4d8b3364cf49c34c34d3b0d30d34cc22c718d3166539b25ca6e067aba6c8e704d96e34c3642ae4d99e34d370cf04d8b948cc50c10933154f2cc33c498548cf0a9304af1b271916046c5d1ee718c50a933c699361c62fca50d32e414a678d3069a9e9ea761522940d31e4c52e4930bf12a49c5484690657824c5498a33ce7038ca52e46785288d2dc2944682bccf1a64aa9a0ac8831e4a50738f21362bcc11a614a5ba9e9e9b25386c8e70528b73647396616629c57829d5928e14e52824e4d853966ac96e6c89d94716e73a9e15928e08f564a5364e317e61a621a60b713269838ca31a66297214e0a726cd304fd312fc970cf0a7314a92bc2bc09e8f2539a638c274b30b314e34d4f0a70978da274b30a734c29ce34c4b904782748f1665b8d314ea78e330cd904598626c09892e274d92e42dcc32cc2bc29653c989b25c8b38b330ca739d25))
(k 9 16 0x12d0c33641b25983152d0b792d23c304b33654f02cd4f364969c65b85c8969863acbf0c506ca9e25a71a4e2760d329cd929431423c4b4c551c529866787585c8c31d653828a5b98624611e314b73acbf39c2fc7b824cbf0b33dc4cc5f8c50c530ce751417e27e4bc2a4bf314e73ad2b0cf0514d93dc1765f93b39cb90d903153f4ac5f93b39cc34942dc246598e333c33cf705397230cbf13324a4bc3ac2dc14e2e4b71c6ab97e7b92605986994ea78549c6678f74ec1525b829451492952a793333c24a29e5b8979c65c8cf3dcd902e453a562fc93095a7e2fcb70495672fd2339d310cf14527a968e70a704eca734c8329418a294d31ee12736425c4e89909329cd32dc0d353d252fc2dc12e699321ee1a65ba4a16e2fc2dcd329d6905fa4a1b2539ce5c814ab79a616625c6999e28a276b489713b28a276b49a65b82d54704b90652825d450698e62624bad25b97e12b17e5b9ce13d5142fc9eaa64852d30c30c27a4852b34c7b8a389598a1474acc339c28e958b5147097294c32fceb47c0990a520d1f2dc16f25a25cb747c47ca3814e96a3e5b9ce6188f88f8e749453cb505aa8e12e5b98614747c54873825c398bb59d1f2d409759d1f0b739cc362c55c2d52f0a993f2d4618a709f96a29cb747c73906092a465492f13139d332fcf5)))
(br 144
(br 138
(k 7 10 0x1869f93339c0c32bc9f9ce0af32c4bc5c9a67ba760bf0a3986979ce28e29cf73ac13309992a5a94132d2701525a859986ac84f8b35052f2fc12e2bcb50a592e2bcc32461235842bd4109f91e32cb549c1964bca394b56451d414cccf052c9f8af266668142a8a8e0a14fcb730ce74acf5)
(br 128
(k 9 14 0xd319e04b8e72465399e14e6995e2b21f447c7388f95e0972465794e67a4e14e14eac87d0a72fc1ee9988f94e699d60cf49c25e578979ce28603b95e2fcab4e51f5641a66784e9ce40847cd315e09724e5785797e33c50c959cebd849caf0938579a63ad5947d3951c2bc1d6959ce1594e51f2dcc3049c6696e11f334cf20c23e668cb2bc3ac23e4ec8d8cb33caf29c0cf334759060cb49c4ad1f12723e4a95e6185b8c30f732c25a32ceb2fd332941a632cf71ce0659066794a1ee23e6788f9821a623e38ccf25433c9f2bc03e9167195e39c47c7388f94a28647c7195e6789e8a5039c9b1232bc7f0af3048b0a52a4cb49c2568f86599e2564cce70e70e333c8f9160af38c3e85f8e35649530c12632c34c224959068f96e08932c51c23c65a4671844a3e25647c7193e5788f8578ac96d47c8933ccd2d423e5b8af12708f99a2bd5733c2bc548cb0408b352c5799e5387388f97e24e2fc65840a3e08b49ce333c2dc24e739961230f25483988d92d2a4952fc28c3c8939164fc47d2d33c5708f96e32c47cbf025d434bc27aa18e349c4fc96a3e6790611f33c12750c9e91266847ccf2544f95e5a87380e73ac831432bd594bc286578738b4a763982dd3b11b19aa396a28e96a3e61866927071a5a4bc565372fc4dc564c315929627e9192d32ce74ccf5)
(k 8 13 0x9d8af29438cb533c1c6618eb0579c61c6618cd2d4e709787195e73830ce73ad2b0a707193d204c30bf14d30ceb0698c34ec1865f9d614e13d17eb492d30caf2942bc2bc9d98619e39c9e8448e32564f48b1526696a8f8598599864bc0af11e5f96a05796e719862660b551c5b986959ce13f27a28e5496a16a66815e5457d4fc9e92d1472a25b49e854d3d4b4b530d1f3d44ac1965b89b0a747d2709e99e06999e398cb47c49c32d1f2dcc30e70e71a630c564bf47ceb032d272560b70b734c49ccf22c1d66994e1a616e33c4ad6925a398cb30d1f20c9994a27a4ac30c1422a4e713e66a3e067a4e9e87ba561a619633d27049c9525a5b98613d1c66784489fa561269e96e66a3e419332d50b)))
(br 149
(br 133
(k 8 15 0x34d3b06596a49413e998a78cb4fcc53344fcf50cb2fc2d430d450cd1867a8718cb06192e5f8668668c52d42fcc30f505a94622ccd0cd4ec6185a8c325c5fad25ba7e0a716a418574a73145c85a8a78c51322d49f33429412e4a96e619a68f819aa08b5045906314810f511518a2d46599a49816a8a84998a6685042a499334f52dd3f010224c734fc658262314931529f845a9e5b99a1967aa6673865865839cbf196a2865a2a9883645093134c4945a93332ca50e71151154fcd31330d316e528a8814a40aa2a2a4a6c97227e27c2a451498898a764f86c89f26cb713f1310b524a454a127cd30b726665824c658d914aa29150cb1b219636545494b3334f7)
(br 138
(k 9 14 0xb924c30ccb1230c151430531048d45494a92bc13e3ac93131152a3824a54898892952a395e28a2e4236608d3069a9e57a624997e97821ca38b727e6581024392f13ea18a134c2dc5f89d9a632d3103e853a8a4c44c4a92fc0b757420c5fa9e4a85f93b2625499657814e2dd3b0a11314ed3f34cb904ca8e48c5484c53b09f284d314f14f0b51525f90605fa9e4a8a92bccb3ac0fa0af2a5312dc2dc21d3f09da4a4f9a61526582e54f065a9e92966669ee1ee0cb18a548d94c412a276548fa26629d3105baa626c5398a07d18aa28a38c14c45497e578598b50b3262608a786592aa382547d1420974fcb32dcc30af19629e2bc5b06592648c87099902196499230812dc9f0f709b2bc5a85b8af13132d332a4cd0b50af0a12d54705aa7e2bcb713f0b51524c53332c53c2042dcc31969f8af13327c1f42bc99a625499a7a8978af025cb34bc3d5470b32dcc30c33343dc4cc19a4598aa789f32c48c5b8c526216a4f8b30a298a4c42ccb72a4bf3ace7)
(br 140
(k 9 13 0x3149d8f505c98a32c7a9d62fc1ea4c462a3614d3155d0a527c1d6629521311d6ab8315570eb2a4af2fd2f0c30c33d413229d450a6a62167575451eaab95e0b520c29cc50a716a27caf14d16e5c85355d30cd306986995e1525fa5e172080a8eae95e101574c351430c25c34d5d29434c5745497e30d450578bf5745498a988619ea8d869861852a5e57830ca52465f8254d30658c35158309f1525f94e75a3e12f30c27c25545040498a9aae898952628f52bc5146285497e2e4618659ea99847cc304a8a91f46295e05497e47d450c115262a623d51b0cb0cb18a47c4bcaf09511f5144bca284c8979029898a60aba25c11f32c5f92a3d42fc9798a549d673832c574b5254494a90599b215d2cd252e42743648f9a632c0731c66092a57847cd304f91f204ae9b25ca8a19636457847cd30d332c34c5c9b25282554b04f98232c1963654f23e6985997eaea8a9885991f15e0b3514e70a90a194a48d1f0919822a4e72fc14d29c5aa3e6982bca504aa8a98839d4f14e2d51f0832cccb3acf7)
(k 9 15 0xcb18a2ba18a9c8538a386996e294b55a429a2a4aea7e91848d3f1ee3143dc9199612a69a7612a27e2a42dc91aba62a620c51ee5b94f14ea295e2ba2cca285798a29e12316e9daba29451c1ee658d353d450af0b99234fcb73148b0a909f34c2bc7b9965a99a053d3f22c2ca9f96a5b9ea246073996a38cd1ee458a3862a464c851caf0af2465f8578bf3dc3145f9cea78578cb18234c27c5497e29a304534d31967b94e0f750c4bd470cd4fc9c83dc930cd51c2bc9f86994691aba5a9d60b311616e1cc2dc2554d0cd3d48b2bd5714709513a5b9a615d39c15e39c5faba335470a7294eb30c30c2cc9307d2622ba628529472a4af0c509714a6185093118a698a90c314a16649859c629315744b84a8c514a5495e5fa5e0b9314758c308098618a759a612e18a7584b98608338ccd0a78eb31451c529860a530c5a9a64a8a28cd0e3314a92bc14a16ab4871a8a14e9895e28e294c308094a2ba405473ac3acb314518a29418a538b53aca92fc2bc7a81668092e34c5f98612e34c53c4c82bc4b8d3404c3514cd0698c54c45c8ae8b53341522d4cd3d42ba458b505499a7a95eb985c8578b951429ea28c54c412e34d010b32fcc304049730cf55a4b747c47c2bce30a5a9e296a29252cc2cc1c6a28a92bc47c47cb33acc1057a8a18229457a623ac4949888f9d65482a4a51d65997e0832822a4af04d8a92bc8f96e16e29429447cb951492966669ee1860ee534438668f51d65b87594709d1ea5b9869f8988c315d31428e3dc9b1c66695e0b73342dcc347c30c304628f74c414ea282d45baba5f8a38b730c30c23e2bc5f96aae98a758a388f96e7a92a09331451462a621362d426cb093115e6299a0b72fc29c51cbf314eb1333d4a939d1b))))
(br 159
(br 89
(k 9 19 0xeb0928f53346181d630c9d0b72a4f52fc334cf46c39c364b90cf1ee6688d9860f733461a4a19a2365f811691a9e14f0a34ed23494cf1867aa2a19a30c3642fceb024ea79391828f96e6192a17223e2fceb10f1010f753d1f3341020c112e4a96e8f986a28a0830d4b23687a4a0f73341b25b9861b20d92dcc3053cf72842dcd9335254546d033475a8a8581967b99a8a8939310d912719a51433c5fa2a98a167a88a9010a5073a161ce32d0f5142e42a4a299a8a810f1ee49923335450eb25433c2a4d92951f53c3acbf05f86c99e39d1509d1b2a09ea3e8364b90cf1ee668678e73d445480866a3e0cf39cf54ec18223e1527a99a5b8e707aa160cd3d51533d270e73ac8b02e466a9e8786c843cb71ee6685b8e73d51549442c87843ccf10f39c810bf0d919a49c8799e5284a82951f1ea668529151ea6c96e6190611b3ac2dcc307b8bf42c8786787b9822e4758ba0eb3045f92648d450758cf2a439c3649b186236759824a833d4121e92830c16e4e85b9525fa360971d65f86c8a333c28c33c3acbf2746c8a92dd0b3d443c43c2dc2a47733d3b0bf24c508619ce0ad1366785b9866c84bc9899e2e42dcc349415225cbf0d9146679ea8a93222a4b42e442c678b749d1f0e70bf0929014ec9699e21e7393617e21e0f24592533ca52a446c2fc49c549ce859d612339c24e5b8bf26c2fc08b126a7a16739d660892891891a9e23647c6591549461a1e12621e65814a458c355d1f2dc43c43d3b10b2361015148b47ccf334c5)
(br 84
(k 9 16 0x16d06594a3d4b70c51ea668658cf15e2540b753ccb0cb2bca5020c91a9e5b9ea0cd5741ce65848d5733d4f3148b033c5fa8a4a8c51ea4c8528eb0890cb20c6299a17e7a96a141131364cf0a7866a4a0408cd0cd48cc553d0133c9b0759ce0a6ae625c73829eab90639cf5334b707399a67a3e13123e25447c7392731423e49c83092a3e4b9230c51ea7399a578b70a50e73149282463e9312bd010970e73351f33ce312511f0a0a4a57a8a23e14149449425ce3294af1ce98816a438e747c5b9d60b726448d3314716e92852873a460eb274991012d56d053d2359c25c264af38c2d453c759325baae7a97e8d828a494629969886582e265a629986588b0cb49447c65a626294a19e236718738989254cc4dc4f8e7314cb3341963143142ba53d1b196a295e14546c6599a8f85f8cb05f8cb1c65794a1961964984594a6281362bc8b32c13e39c5b996a78ad91b13615e6584d9325f86785f8cb19e578678cb3342bc6798a08b32ca538d454c55743c0e339d3120219a3ad1f05f89899e4d8eb25419e2fc43c7b9969994a0bf1328f866a025a84dc679961c633c5fa3e05a9c6668eb39cc504cce732c0971314dcb3a66528b72fcf5065843cc533ca50739c6266528719012d439c29e4590f04d9c67399e6299a3ac10120d1f1967aaae06c8a78bf1c673a8a07590224ce73153105f8b75145a8678e7315015050b04ec53caf1ce4d99e2fc21e9988798a33449c16e45a1e579960ac94714f2549b33c334579966c87b8bf0cb0cb1b29899e0c526267848c5b8b892351413aa38a796e98a1e65851c46d235149897e57826ccf09324615ea38b71ee6599a9287385784c53339ccb10b28e29e9184c49b23658446d2349442c53d1b2dcbf3d515)
(k 9 15 0xaf32c53ca28c51ea66832ceb0b73342b43345ba9ea28658cf15e52866833caf0af49c246658d33354f31408333c5799a7a9160eb1ea918698f52dc990678d33343349d8eb53c5f82764b92733c33c5799a7a96a0af1b239c65a4e28626c658bf1ce9985f8e725e15e0d933c5f9721ce50c6599a91a4a19a1234ec24e106919162464da86678bf0af0bf1ce999967aa2a1364dc47ccf17e2967186c84ccd9294494cd32c1c632c8f95e1c632c9c9b228a13638c6598a66833c65a8a1962bca50e3272304c522c16e38ccd0cd246a28950cd3149904d8e3334b555c0b926cb717e1164cccb0bf0cd32d2545416e3dd3b1251331262fd3126e4d8528578cd494cb34d0f11f17e38c1ce7a8cb17e28c4547a99a22a47c718519ea6c83648f8e733433423e938f733c6994a1ce8a82dccd12711f39ccf3d48b13d12d40449c33c6993d1c6668eb47c14323e4b92733cf52d48304a8b5066aae7a91533c6987a8cd38c33c6087a99a4543347a92e1ea9888a8f5365590758cd2d439c5fa2a11f3346c9ea5b9320b53341b21966994a19a1ee6c85f9cea283646599e2fc2fcb71ce8aa620eb2fc73a020eb2fc2764b8cd0791ce8a895073a860cd26d3720425ca533cf54cc33c23e5c9c609b49cb51a60bf1964d9821372dc678e327632c4dc38d0f1a68f832c8112623e5b9ce0e347c4dc8f8499c673847cb726447c4d8e32d56911f1a623e738cb304cd3150b)))
(k 9 15 0x19a6784f8cb182738a29153dc33c738cb1153dc8b05d91b1450cd31442cf522a9399e075a161d68aa4e7388a9eea788787b10f1ce8aa4a176132938bf11f26e26e2323d5570a59ea8aa4e23e10151422c6698a1167a822cf545527204cf14122a2e4454cd12d11932ceb3dd6b0ad08b3347a8c30758cf1ee3d41eab6861aae73a5e18a186658659ee2861d64b49518a73a4e1723d449cc347d190494bb33c7b8618f50c3464929ce0eb39c6c84eca79ce8ca4e8a8518bb1ee24e18a738f722c19e938eb1153dc990cf23e17673a4a8586c8668f747c8c849c9522aa788a867a4e2e48b1271724c856c979b21b266a4a1194b48f84b91f24a6c88f860a3223247c9524a0c14651539cc343d5905d87a8d949ccf0cf12732c49cd93dc26e7ba1614224a6ca1e19e11653c21d251868784650f09d10f3643d48b0cd1b26199e93832c33cd953c32c668cf22cf720c3ac2fc46c49c8b24a6795211b11b47ccf21e6698a52818632c8f13e1360c31fc7b9961963d4314b78f739ceb53c314658d905693a364f533d270cf0d91cea7839d4f3d432c39d4f465150e72ae1594dc9d8cb49c7b82ae9391626449cc34051f13d0d93345f81b28c99e2323d54f49c25aa7841a322fc3d4b393d22c2e47a93212e2fcc30939162642fcc355d1f0d923240419a2fd4547cf746c47c4ec73a9609719a55d1f46c2946284f86c8e753c67a6210639c33c668d9152989ea13e1ea67a0214615a28a2b47aaae4587a9328fa4e0f549c11e304c539ceb0529b239cf742c53c4950b0c51321b239cc312d1b29b8528b90d930d1908da9e39d2513c1b24585c93223e61aae1ce4651543cb7))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x10000042004000010000000000000000000000, 0x904b111a410000000000000000000000000) :=
(br 134
branch11
branch23)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch49 : ClosedState 0 238 (0x10000044006000010000000000000000000000, 0x104b3198410000000000000000000000000) :=
(br 103
(br 131
(k 9 13 0x19a40a8608f07d24a1065a90266865a2a4f89184b5230814544b52150453866915494ad048d411cc4845399a80890840a8607d204254908a19025a848c8b16a668a092112a1162d4812749f050d215044c8a08a728c6695a93847841841a2aa38a092524e15620d1527c2641cc91915494ad14312524e4549f1252b48094616e22aa3828ea1a2a4f96a0b527c2ac22a2e91e2b57109f20253c5a855d234948109924a2b4a3a6a669ee04191607345c9503997e20c9d58c49ca30f72c611e4188a9469d8254478a34dc50451a4e8580f677a4e1568a84e8484ab9471de45906a7822c49c7b8c64a856ae208b1ee939de14a90a8208a9062fd852e208b4541ee9391514c4192a13a2fc44a425a822a4a88f13ab1a2ea18a192124a25a2751712724212a49c9096a16329e968a1a428bada11e173286479162e22864a8a1a425a823cb3a6a928a296308f15aa7a2eab8534968fa2d411e458b529a286938569014b49507d14a16a25a5292ab8815aab856a5aa784aac68b85689d08914f50ca54854148cbb)
(br 133
(k 9 15 0x45c09526a5fa62938494659367b829c790fa27450c810b70cb12f38d2708a9967ba625183e893a7a1463dd250f750c1154fcb709549c7ba625a84c4a193629c29c4c52738ccd0598cb0f723c71946137166398970659431eeb1a2a49c9d0b19ee4dc5389397e039a7e4b9c65a83dcb307b89b50c26d370f72cc8109b8a312e9f9c66693e22a4cc26d4309b13723c598505311669382663991e2fc286a093322e4a93525c22a4784d8b31431252cd5722a4085b93322e4a8b184d94b0e6aba6a7b93a0a091523c718b224e3dc29c7b9362825290214e9a9461325c43dc4f893946408448938f726535334ad1232ae1571469992e13a20c22c4ea465b841a2e26a2c641841a2e7b88b84d4a512a274f70b1a2e09558c929170254690fa418a353cf723d4305b8e64cc9189284a92522e4e8f713313a54428cf753c8f4dc23c45c45cf725445c53cf724e4e96611e27413aa193325c262a7a6e28653d1704592a2d64ea4e5f9760a74bc4dc1027194ea58458b705392e27ce34fc047a864b8b722c9b82fca1ac68b976117224b8838d4f09b9164fd41025d431664da2e4099a8089391709b4dc28ca702dc53a9651810159d4f52c29d3f25c29e4b8a093d2d52738c0972949982dcbb48c176918970bb0bb404b716329a2f2a29253dc0832ed6345d410a312e53a9e14b22c52c2c25693a7b8a312e24a45ca79769b851850453a0214b53d3f25ce323c29e4b91709709d2ecf711713722e7b852c8b1ee14b53c9714f2ed570ab92e4dc8b812a5dac624aa79eea091e0a594625d3704954b25d1716f29625cf726c25ce350c4cc938a79253dc29c7b946133254bb2cce5)
(br 139
(k 9 15 0x24e45a8614b22a9f8f749449c5f9432d40af48ca70a18a196a938af32c77814a9384954326c9d091a4e09091693a865a906a3826c77a8601cc8f52c52c52c9b50c1de4da664b848c5b96608325d4349c2ae5984da8612e04d96640a9611e16640a2a2969aa4a7b93a24e2864cc970919de0f226cb33dccd2b428255ca38a084b52155cad48c2b422c4e8f753c454a7a4e09d1eea791ea182744a96e4cc9189992323d370730919432548b09511696825d4314712e4783995a4e97e13a09752cf70f7055a824542fc55a8e458cd49c999de1631674b47b92a0952b47793a5997628607d26c6594302dc9b1cd232bc1165f93716611e11ea78af50c2869a8478ad52c90a465d803c9164da7e09f936a192e0b314d28a4da867b902484cd40403992e5f83dc2949753c0951ee2dc9292f53d411cc8f52c25e9b85385d97ebc9671670f717647a96b182ec8f4cc09d2dcbf02b4bb53c49c23c529765faae0b296e9b82ed571272dcbf09293a0ad53cbb23d4148c116938970ad0a792722ca52ec16329ea095708b3dd4b0f71412422948325c0ad20ca59230695054f2ec8f09f8909ee4b823d572821574d5210479164949705693a24a4b9eea5848d670aba462648b49c9b02544e890936a592722c282a58a513f12552c9b24e4b82748b0aba9e928a52ecbf50ce5)
(k 8 13 0x15e24e2bc66a32092a9648c9395a1235c4cd17609733414e4949995a5181369f856a66668a348c3343354712108b50422c4ea665da4e8a9de12322c1965a9250ad4cc49c9181de4b8cd2b5335b4202a98808bb50c3349685aa96978a38598ef2ed271474cc7b15112719a4f891877a4e5d897923405414640939de5d8254ad265371430ef14320d470ef1234dc10625c8112a4854327c24ea18ef04793a4844aa6e5da8213e48c51c484669769393714732cb51631462d2545430ad2042869f8a19de9789f8ab93f4dc15a4e84099a2ecb3026c81334ef48d25454f7))))
(br 102
(br 131
(br 144
(k 8 12 0x27e4dc8f101284a702253f5e45bca10bb13ea196a25e3bc28e2b450ab64ad3f023c8b14677a86618938eb07515a2242b445d010c34ac6b09f11b2b48091e9f8778a791723d3702d49f0a34048108b95a5585d85da2e2021165d98647a86b6830c8b9d62b64ad3f0b522e54c51a6e1de13e5a8518bb0bb25c28cef30c2b45da2ea1a2a1470eb27c8091e10123ca1902224508b509f0eb236bc87592323647848c8b09b45c12322c8f30d431d53d09f8918fea78a708daf223ca188908b1862368b9425689f8619433ac286afa36a382ad432465443bd1b2ed35)
(k 9 15 0x2dc48c858eb0f711eb193e12e28c50c449162648b84789930cad0b712e27c47848c8b16a30d670c33bc8b976050c891424b89f2d425d1705092e61a5608d88b2243ea9e30c8ba0213e0a71763e91e12e23c27c24647a9e4591708f08d91e4b9862363bc4788a85d8a8a7e9293e3e85a84f8971cc5445691e508b20b713e51c8f13f28c4ac859153ac2ac22c8f3dc2dca3877a568d827c56a7e0b72b4f7051c8315a5ba361ee0b74fc7787f08d98648d470b73dc8b23c59265710b7092ac216a12e6184bae60c325d5f246b8a8e27e3ac8a8a1a4e0eb49c28450c509161f50b53c4f4b088a94d1f427e3dc93a8629a49c49c7b3aca12d455c9f8859233dd2527c45c8a9270b71de8d830cef28c53c48d253dcad0519431424b83e8a127c19c46c514a89ee3ea4a1421463acb71de6188d84b9d68ba5613e0a18a13ac9fa1611e42c6581f4a32dd1b53c3ac29e57c28d2323d1b30c27a9f830c9746d174048115324627e3dc73091a4e2467b956246b889391b1de2363dc48c61aaeb3830d6f22e50823c3494208b46c995c4ad0418c34fc758f7061abe8da8e22e24a3dc23c77a36c1808f46cc357c1eea292753c49c8d9de3d8246458f753c13e91a4a45c15a15a5091e11e77986ab9760eb1253dc7f0eb1253dc9f0eb1ee1d68d9de95a6a0928a327a5391e50c48c46c2363dd2523ca1906a388588b1321614fc7b84ed3f4d52509191e5393e1435152b08f0aba8a4f48b22e8088a89f846ca71ee47a4a53450c91892891a363ac7b906a38a294d112958585150b49ee928859275343dc4953f24e9a93e0eb2362368b923535011f44fc9e94312314320d4704b8b211b534894ac4fc9394313629c4fc2ad271f49f2d4a9))
(br 119
(k 8 15 0xeb27d4f1862562562653f12f0eb1329fada12b4fd255c429c578b709293348c7b91e12729c579c608b15e28e7ba6649c9f0a68fa0af1ee3e9c6959520eb4bc3ad230a0a869397104d8c34fc4c4eb1330a91614953f1433ac4cc4795e91898a4e2e22a4f751c30c16e4cc9f92722c49ca31253dc81093a869095a12149cbb1251861332a49085445b946408fa28e25c494f750c4cd314ad151271d618650c9195e3dc2964cd351155c422c57a423a814e3c9d62ae4ccaf0a12867ba5609a8f24b830d4b08c9869992722c20450c95a6a7b95a1d630c45823c7d112284af047a867b9768b85184b94212e5984cc8b966a1828c8126a928b8a321c616e9285f0b70a716e51a9e16e0831f45093129ceb0a71ee2dc8b95f0e325caf4ac14625d4f22e11645c16e518fa0d250ae22662be3dcaba4a45d3514f16e45d212ed1b)
(br 123
(k 9 14 0xe31320ad1532ec5150125617649cb746c2650b53c4dc27d2b1962367196a1764ac50ca2a028b811b22c9753c538b291545c11723cbb10b1a4a105087515a95846d4f11b22ea191e2ac15e8d9c64cae208f16e9294708f16e56832d4f14529a99a024ac0a1aca515252b4808a7852ca096697a568b85b89289b09b4dc494b327c4cc4c545145494ad0b31370fe4d89716e0a129a5a8a8a4a4fa5685811e27cad4942b459892875aa649c9f50c2b42824949b27d3709f13f13e2e2a289f92f13ea8a4a286515174ad1520451c9590112b202988a78a793314eb0899ab28c84f92b42c4ac22d0122eb284cc8d90b584ac84ad1b5952514329a42c8c915097a764fd2511922e2c292898a2aa3849d4d21614e26e262a1a4a8a93e09f45415620515236b294d4ac11e8d89f9232361435a517535011f429c5b8658e3098a324548351c1324cce30a74548593e13e24638d6708c93ea18a6a629596a548998718a74c448c50c658e357c57a4a4ac28a2ed4b0cb0ad17647a8614b2d2568bb49448ca78af4ad1713115a2ec53d2b2361964dc2664949f4ac7342d35)
(k 9 13 0x12e80853d0129c11e809c61c6152484a74ac2024845494e14e2b4809661062cc152484a329d2b04850148c4c430cb3236979d6176404a785d93e15a40451880a469f830d2b16616626c4c91b5c4146958519361461864b966408538b32a52f42cb70eb0b71471314d4a746c2b42b4e305da6a2a426e2a49f15a4096e85a4e030c7746d2b04045da362362ec27a90a02a1986478484752560f256823cc3047986a593313d4fd0126c1e44bd1b1862ec15b4fc4f51b1cc4fc9b08f23661a0227e46c3c95a5987593f0918c34951b13513d484750971d629e4bd1b4ac11b27e3584592526e47a6a1129095a0a391b23ca909f91b4f521404a711b2562368087589b1272365388da5611e26c7358c116658a7065a7e4d846cad17611b4f50123d230a713608b09746d4f1964798604fc8da024092e5996e12630c4f493a8648c2864cc61a6a1434f5211d428a50d150c355c2364c8a126630c771572369ea5625624650c4853723cbb0a903aa869089984b9863b850c47a4224608f594a9075484894f5012bd17))))
(br 101
(k 9 15 0x1274641332a5190a94942dcad0529528082bc5496e13a2a4bf04553f51cb514e93a361012365f85a84e89896a5f85f8a32b42a44e93e93a160c32469f92713f11e8d81868a9160e6090a86459861868a9272b413522d4b404bf09196e09513a4597e4ac16e0d25f91629e27a5b8bf46d012a42dc2868d97e4acb513d1431332463ba2a1192b653d2309d50d27048c1cd33145454771f44f5434ac22448c8f13d11b30c998e60a513aa1844a7a54a0257a2e17e12522e30cbf4541865fa3604597e56848c8b27d2704f83ea02a792505fa8e13a4f90122c27d270bf04197ea392b0a70bf45d0146ca913f16e05fa2a4585491546d4711b4acb512320227e2948a81fd412169393e51a0e14611e0fa5b95217128d41041d4122a5184e8a52a52508da621563f83e9312dcb508b91e22ea592707f08da4a45c8f4544949982c292a361068b91e11720cb72a426c0fa4c4832dc41c8d93303e890a868d854a0e418fe5a88a95ea38598398b32dc29ca32b409b4fcb70fe0a75bc29e3f8e6454a313309d49452c929172dc38c4c47192a539521151bc4cc518fe136a182a54f29a46453ca6a1609316926ca9455312d42624cc928e6156549191332868b84c4a196a0fa50d2514345d152bd2b08b08f4cc2964593346c2dc52c8f45c5049994623645c2668d9171ccaf13514f16f20ea68a7a5a8d91713313346c2bc9aa2e4e829620d1b22c46c8ca6615e2dd17294a9404f7)
(br 97
(br 119
(k 7 12 0x2464ac75851cad12b4cc27a9192b2bc2bc959d68b851828d2b3ad071070b0a864c53309f9334952304948c91e27490a465788b85f85f93a839233ac50c41ca32b41369981fc8306712a5b9d620e5182dc4a93a48caf4ad1509516e0af25412a5b93a8a8106a193314316e10650c8f52c8b15f2bc10652d4315f2bc4ac23c4591552cb72751705b89d91ea8820d43276458484832762764ac23ceb2dc9d41cbb)
(br 131
(k 9 13 0x14716e15a5fa2a1432fc9583c8ada4222e85a020a14ad3f25c2dc12e48d47045a4656812ea193d4850123c25c8a935091a8e405212fd1b115050a7e0a14fd2b25c2fc25c12112aa192e454bf51c1424ba568d96a27e46ca087922a29c48c5081f56f22a5b8974ac29e91848d4f25e9089180f24092153c9746d0128c1212fc9d16a09d0b52fd4345414311724250a9e09694290a5e4b84549d12e12e454b52fd4705a8509465b84a8979424ba5611b04793a5b8bf1cc2ae9a92f0a125625e12d51d4f50d2105088f2044a8a79435c495828e9e8539474b54f4851b25d013ac07150c4a83ad5125a46c4e88d8f628ca153c46c4b88d92a12a13a3e8418972854f2dc46c274a390b12ea1846d4717128ea18a08a11dc5184a89d4f5230b2a8613a4553b0732ca8d84e92d14346d2357c28a51c80a6a48446c4d48baae5049514513b216a888b93b21648c8b14112a5149d04b95f246b884b95f2468b92146c59048d572424589a9451234849d13509aa468b891a429684049515f12e48d7115f25a48d1712d4851b1a54f23cbb)
(k 9 20 0x92a4612e454b514716e52c8a95a16a01fd4312138d571c4478485572dc973951b0b715a8584642541311bc9d2cd152dc14e4ac970b30e515e29c29c5194aa7820c598fe51c53a5616a7196e07196a29e2d495242a38ad0af17112a4849740414d52d31394bf46c2cc1d613627a5992e8084ba564e8959461154acb5028d2b5bca584048f0990ea5992e7285b8971d62d4bf42d2f11b12f14b236a7a022ec55c53c97a964fc132a7a3627e53c9aa4272820c20d6f176728808a39573944b44e8ab87b254929768d81d51b0a593a46d0104bc8352c8d822c92906ab845925504e542c12a4d44d49ea428084e9760bb5ec2ed6513f0b99412ae85a962968d8bb242a79caa191e16a12f50d0109fa867293613623626d4309d041a9e8d88da5e50a56081132978eb12f13d1cd012cc4ac29e479ca5388089b08da0259852cb32369581068da565a89f82968591e4b812e47a9e4ad1b39403f9664ea5604b8fe12e8591e29ce53ac46c91891ac62962ae48472a465682547f4acbb2dc45429642c8f132458a591546c52c4b892a2a14b22a4589714b12e4551b20d4705b88f12150c8b236116495152b446ca58a59330a2a9e4f51b25d0104588aa36a196a12a11e4e824c478b546c2dc55d6705693aa1850d3323c8b52c4fc4844e88f27ea182424ea862863d8b712528e47a9629e29e47855c9d0f623d4346c97394bf02ec9746ca18a790129c95846d012fc48c538bf05d91548c2365092e958ee0b525c48c4ba562ae1432564b84797e28691a36808a192b2ed3d05da4625c53850c972fc07317691a9e12ea18bf23ce52bd17)))
(br 95
(br 131
(k 8 12 0x28610b2864b84a92124a28e2b5174553f039a2e4d445d2146c0d62828593e132504ad49c1cc938a293d2868d812558c8346c29c58d170b190692a46a3825d3f0a749c9f02165ba2e9f84783993a2951b404a91270a946c22c9384ea36a181064da861069f841a36a389f842c9d49c9f2d42ae2428d96a14750c918a1a362f85cd1b0478ad27445d2d11746d231cc50c48c48d0b123485411710a52a5250a3a361252822369e9169182549093aa196a12a1164e89191e15246c4e8fa236274a514512324aa09371cd1758c1561ec4f84f9dea194114312359c9096a9397623624e2028d89f91b5cc8308b2022ec4fc9089ea3623c8358c27c22c54a02a988a88a93a2a45a8b184ea164f846c9928222a5aa8e0832d4bb50ceb)
(br 139
(k 9 18 0x12545450c50d4b22c938a192546c2dc50c9f91616e9385b8a714542c0fe42c8b50c514a1a4a8d95209d09d46d432d412a4851514349c24650d27093a468a95e08b14a9389b14323628612550d1b53c24a8d8a197f27a1562752722d232a409d49c49d1b50cb520d4704992e49c0b72cd3f2364cc1264dc5911e24a59a9624a8a9271ccad09ea3608b2369ea9629646c9988b13d26ca792e13a12646c9992e57816ea6ad211e48c59a7a27e5149e8458b70b72ae9ea6a4e823d67034a7e46cb7294a94045e42744aace2324944cc91a6e47823c5591615a4e84e96916a8da8613a236478fa13a52815756d6309b95a99847a464588c9374b41ac4789b95a4e91b1cc12323c15ab1856a463991616350c25c8f08f1231663995a4e858d4b15748d2d0929260fa23c8304a8a92e21f4529215a4a589296aa184e87d1570fe5296614328abf85a8ee11e50c398a54f52346d4f1470ad1569685993d2868d89705489550c12a548e62865591614358c8a8599432b49d49c12e23c750fa24646c3e94312316d46c8f2541f423c952a41aca18938fa26650c9191e4e95e5d82dc7315e1162b449ca591b0399169196ea785b91b09396e46d234f44f49284fd250971522ed0156c9b8d62960f68d85d9014cc24e458bb0f61168d88d89ea4e5ba46b381ccbb14f14a27a494a78e68d815e5da6e99857826c8b52c12555c9d14a54846d4f0e62bcbb48c8f12715e2544b85952711b24e2369a88d9274f49713726a5d8ea13625c4e93312715e2ed2359c2ac46c16a5dac60972ec55d1b53c505271a452c93849c6b2744cc8f26c24e3a8952bc8b0a09761575a4a0a9e12e2f84fca592e4d83a89d2bd2550ce5)
(k 9 16 0x5689f85da4e8c85d81562754351c16a4e9768a8539371370bb49d1905da6e8aa467582bd2315624e2bc4ccbb38c266758a081bc9d4cd271330af49523454ef1230a938c232548be26648c2a4e32bc758a7825c5ba9e494732b42663985ba9e13313d38c972bc7581325b93a294a940416e25d250418e32d411e25c5ba9e3aca955c1d69894e72829ca913d23216e9896a1524f42d454a32a389895a0a725c2dc99855c9d26453952808598a727a16a989ca9789a8a194f14e38ca98719314d4a91532d453c53c9f93538c1522bc9529e152a9a86a38a79352b412a1bd4f1230af92a7196a16a50c1ed4f54c9a9760e64c44fcaba9e09738ca713d071ac2a1848d4d4c4b53952712704cc25ce355caf04e87755c22c9292ea7838d4f49cbb3bd1b14122a1c62b446d0125c2b48091b0a938ca70a90eb27c5684b84c8a72a5012dc1528088a8b51012a51b0548a7404970b73ad2f13315a09995113a98a9e12e23ceb2ec2665489992e2665d8919d680a6e14f14a9882a5312d45682cc9716311646c952ec28298848d6716626a4f4a29411412668aa624f84b95a26e145455311311669e9764e8a789896a2b4e349d0b)))
(br 119
(k 9 14 0x13b1d6a889995e3e8a3a622662bc55822c57a6671a4e09315615e718a7a62958598ab1c6939ee0eb50450d2501f49d3ac1f4af0548548fa57a4a9581121f5850af254274a9242a181123dd4328a4a921504286458af1612624dc9d4cd2745424c718a18930971422757113d4845482dd710b72a4a68b8895152a28fa0f724c0de9389713b3dd4309738c8b53c0deab85784a92153c974cc2765b9670a1a76ab8ab89716e4c54f0a8a8629e514aba767b85b96714b3dc2869d85595eaba6a0ab13b15e4e8a555c5b8529ee54a4a8d849813a2ac9f49d4309d23612613e1422b44f92ea1916a783dd431431d68a893875aa224e4ac759ee90a821ee13b3dd2b13b1524d51b495070a0a860ab92ea195f26e166a593a00f6b4a962d22952125d433dc12e598af87f12ea1a3609ea365993308d92e5341bc558971154848b14223611b1ee4a92125d4b0559163dd4150d2712b2361264549089d1572369e855a4ea188a9274ccaf05092613727457a6613a3dcb33ad17)
(br 123
(k 9 16 0x4648589d8eb2d48ba561662ce485071c60a1a368384c44c4b712e8c9c65a8285071c623638cb713b25d25051a6e0e524a8d9c637abe23242c26241842c52d1b2849892626e51a562161068da0e13a5984c44648589092516a8d91750c8316708b0eb12628cb528428e45828c710f620cb550d0708da4a45cb302d57112a3944b52146ce325c21645c8094221698851846ca120d0704849590625d1b38cb753c2a68c825aa3a86838b88a92422e2484548f610650d570951532a4545211f42dc7288308354c20d430e5106242a89c645a3608308350c8b1452ae1455c4548e546c55d371bc20c20d1b2dd0b11909507d13a90a2a22a12a8ca4613a14214553c9d5c450c9b8a198f53c5b92a14f16e4a9ca8584a842c4592ab8853ca3a8690a0ea081528aa4628651d1b14316e85828655ca393b152b88e546c0a95c51b41c17126aab9411bc20cb742d4f4942468c943090941232a18a294142c21650c830b325c2cd2d46c504504e518309715a3db0aa5a9e8b91e21650c718838e310b20e4e8508a513ab888c90b22a48c41c719564a82753709d41d210478b342ce55042a41529b92b45448c2a255c8f4dc958b342c2a29a89d15283a4a21621695850c9189d1563e8919428384b49538cb527c4549185055324695850492a3245445492872a869183e89724a8d83954345c8f01f4256a892aa09254642425b45ba9e4951b38caf)
(k 9 14 0x484242a092b3ac54c918a09251ca1251cc504eb54c4552323d0b08d9c61152c6a992311b38cb749c21646c8f12609d0b546c7294a1ca47a860a112a8d89d2cc2cd2708f08f2cceb072a561060e623d3715f04e8e63b85090695ac625a394a3845a362b441858c7591523d37072a9e3ad2b48cb70b71671429983d8b748c112a1891a7a26e254e509d07d254508b38a14cc27455c3e92a285231dd2b123051ce54cc2ac5b93d1ca91a6e15712346d3d0918ea2544e9caa191e57a2e24a2365a87592d2363f88b8eb21646cb382749095a13a4985a94650817c4849391b20c8b0275212844a84f44aa3614a909065a85149d0b546d1750d4f121054a3692851d1b2d446c5688d88b1370a348c9d1f411b4848912e5084496707328428cb3875942a887584aa469683e8b546c5f53c49c45ceb12742c0fa4948b8b558c75a5625645c4948babe106a7a3611607d0b52854f4b445c45d5f07d142a7a36918fe5b89b92312d246a3848d672428d88582dc8592120d1b0908611215a49e906a185b9572369191612325429e8583e88b0b7ac64ed2d48d71044896a9e3ad4314f48d215040a94553b14548c5c455d3546c42c9183d9571528da9e92846caba4624614126e91ade26e50d5f58c20c4b90b0b1a8e0ee56a46106106b19430770398835bd3d48d1b53c09d53c9ba1675a2e478a18a1a4e28685885a6e11e24e9689d48c2861274b52325425a9188a9d6b884e8eb4ac50c96a42a084990b13b12150425d4f0ab49d43047aae49c2aeb88aba42a0a46458919632a212e2ae9a93a13a2aca949448c274a38b212722c969520b48a350d2d48424c4b52308aad24f493a864a84b52315112a48473284b527d07))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch68 : ClosedState 0 238 (0x10000040206000010000000000000000000000, 0x104b7198410000000000000000000000000) :=
(br 87
(k 8 14 0x8c9150bb1a686880872a1a34c5da460d346430d152369786991908d8b734c3e861830c9734ca14ac1865384dcd34e41862dcd303a9a650a5611e5da7a00e2a792e618618bb48c8f09992330469a6e0b734d2b02ba918d326c53a9e0ae936608d34dc1363485394a95a1a72a2e14346425ea98934dc91917091a3245c4cca1899a6e808e509a89540409896aaea1a72936609ee086a2e2464f88da566089c81f450a2e0b72462549d4552b30c0931f5371331868a84348aaa62a64552b3dc30c9ea2e5d9de119034cb54bc30cef07798625e5a93a8a8395331a686a5604351551cef0e51011768c814e958538954055d023c7512a13634c89574e51768683e88f0b68ea1f50d139176a082ed0d4cd154dd23025ca39a6958918539a64bd0146cbf)
(br 150
(k 9 16 0xe5028d4f4e4434e53143948590123223243413e39430ca716686a9e93825e34ce520285a6e5b86985d8e556c1a6314a702cc9534c254c54e42dc5997604846925c608bb23c2dc5398a72a9e1768c849c72ab60d329c2ed2708f0c317626cb70d329ce553d0d02dcd34e42dcbb09996e29c16e539a672a6e8b821a4648ba9e478a09172cc46486859a02699ee06189baa62c2a1a721821665b93728672a1a0a19ca86a460c340450c50ce549d1b09f1270b54dcbb09a8c514a435374050b2fc2545a850c9724e11e434939824f829c5ba9e0a5484bf10d11b21aa18504a79466285a90d0a110d0b514a50906a792f10d2fcc3049a9e4bc5f9a64ba8e28612e50cc514318a284c308f16a3142dcd345c13e2fcb518a17e17e618d32942da5643a8a5314a30c50bf30d274353905f8a089ba9e5198a13211b23c62a9e608d3025490ad24f55f12f2dc5f98609791b20c4dc8d9a65f8b489094662829d4f25e052a42a193b23625e8591e14a50885969146629864b939404484485410830bf50cb50b745c22e0b745d4f04a92e9791e6181464f8fa43428230d512764792613e2dc2954109090d53c9784a91e10d53c25d2f2dcc30b7145216478b184b98697a2e29e4bc09730d2f2dc4349f2d4a12ed07)
(br 80
(k 9 17 0x2169b92b09596e8b88b9de086aa2274b728208f16e4ea2e13e1465b96a83808f5145aa9e4dd0b09514a2d50d12b12b3bd1714112721a5aa0e7b85185992b24e5b8598b714e0a753d0d11b16629c2d4a792f2dd2b45c14a28d390a313a8084a851495274bb02d4a28beaf8435391764042948353c97822ca50aba16808bb23c970a52a220253d1b1465385a8970974e425e5a8a28b528c4ba5609d2364ba0210b5444e9765ba0e25612a2950d0a3127274274274b72ed073bcc303bc8393e08313e3bd0d29c1864b89f07b90727ca708b8a71868391b09093e2ed0d3bc7b061a0e20e9c88393e20e8091e5282ecf714d27a2562ec8121a8384ad0d02054327a8584c90b4350727c46c28d0d29cb533416a2cd2b014e5aa568690b4dc4dc46c55d2f4ac4344e5371572369594e1664344e53712f0970751fcb307f29d2b2dd17053cb70b74bd1721610153c4d85ba562545285b89f2d50d3dc09c90153c979864b8518a392b2725a8434a516a6694e27a24222e86a7207f2545a829c8b8fe5288ba8a958a2a025ba0e0a2a724dc95a2e43412b294cd41cef34c4349c84d90d26e1a695823d3914f24e86834d394f425c66866ac627a8d8d34aca745c1174353903ca1a16a8ba5623628d012dc28c34c8694e21a4b834ca716e16e3990d12121a3aa7222e30c30c30ca316a5b8618d3102434a74ac25c5149f94e0a525c29ccd50c29d2b0cd28219aa68668458a7a364bc975150b0a519a90a028388690708ba1a28a21a66a0e9c8668d3069a2e838484a746d2b3bcc5)
(k 9 16 0x18a9585d85d99a5984e422d0d2324ac22d3d0a921a4ace53144344e53725669827a9ba724accd29c27e3590d10d04a96a4f8a888aa8245c8f2ec28245cbb2021162d49f3041a68689c9011764788688a94621a6994e61824245c45d0d34c53847845ab633a7209922e698c309c8a94fca74ac13f2ae28ca929c22c2ac99186156236a794e4ba0262a0e21645c2828aa6e4ac42c23c7d22e59821a8aa8221a27cb541c1669588320216621a959ca11726e41cbb2023948f086a5641c9f30422a42d3121a6988090d11b14a4551911921a2ec80a9e1764053709f1154c414a8c91522e204b307f03d96a4fa1a9599a7b84e4262698545152752b30c41c0559a69ea2e10d156458c32a683a7218645c34c40a2a15129d1b4acc511721a22e4353907d26222e628814ac22a9788aa564f99a19a2322329582948aa8230d075444ac8690722e4e8868a0a2a232979071314ac335173dcbb3bc1272cc2cd2b02422429ea0247a460972cc53a569b96e13723ca18a1a3626e14e95a2a08f4dc9584786994ea7a1a7b834c304bb2568c83154724e12a26634d353dd0d3bc242434cd18a1014dc9588a829462a02668d324e5396e1372869a8e5053a0250d1b0112a09769b834d314ad1508f08f14f2565399a04f94f4aca734d0d3dc3345d8c30a799a2ec4e42328a976404c323c08327c26a2d48a9525399a2822d4bb09c901176478a730d4309b92727211e2324fa2a66858d3930d0d06698626e5b89593d29e23c6194e62a0e12b1768c8a18c509d30d070f718234c16e3dccd0c5305470d34e50d3bc6904045d9864782d49f04b8bb54423d3930c60a1a023d4129e86a7214e9584b8a7404c511b04c5412ec14e98a568a829d370a74ad0d0a7a1a21a60a0e7b84ac5da3246c14a6689c89c98a2ed07434ef24d3b))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch72 : ClosedState 0 238 (0x10000040006040010000000000000000000000, 0x104b7398410000000000000000000000000) :=
(br 101
(br 123
(k 9 15 0x43428a2951b21641d4f11550438caf82a54153c8590749426c3f8b72d441ca183f846d2522e4792611e718a188b9191354353308f15e718ea08b05b9525aa324340e32329291e8d81fc2945496e5a88da4a83906a3829ea1a2e09a8f211e2bca54942968ba2a868a785a53b495074e44342d50b0b54548385b82d5311668c91708326e85a9e1254548590710b20e5383e89b2dd3f1370ab26e4d95e95824c45abe2622cd4f14310738c4d88b29c2624d8989165b95a22e14e0faae88b902a2816ea78a591e2bd1b0e317146c4ad0d29c5c45490d11956424c23d4353c52d4545ca54040fa5b838caf2842cc2c638cb522e8682768696a418ad041a9e3f9262722dc4549d92b2164180fea39061194c4b758c46455c8a90b2563f9261371ec2c6534858fe2bc8b8b74ad3305aa8e52c998af38c9b1312024344ec5149a8faa789da6627e0f645438c5716ea593315746c26c55d1b26611b0c158d5738d4749424c464b32364cd1723d0f)
(k 9 18 0x27e958868af04595a2325b89e88b2bd1b03f90d27c2464f96e85a4e27e22c4f45692b0c528a116a78c34051b0809274fc49c9989c8ad2029f91608b2b49292b091a9e4f50146cb70c32460ee16a4d53d24e3a89e92710d4cc4f5234e450c999231232664da560ee4f486823c4d8faa2844899abe48ca5404af45c48c9993d1c61ec24692a2a13f26c7190d13f0e346d0103149a9821dd3114518a1bd0153c2962967192330424c71a369284ec919360ce71986ab88094f07b22a998988348833048d83c88c8e30fe19c691191c619c8358d2508a9821363f88a94661a8e16327e3054f0a3ab64649f8c149499a6e1194fc26c619822362369289ea022668ca8a24614b24d3f12330455c92861a028da9e8b8ab89a8c54dc0e34c428c71a564356304ad4538d3f13724e1fc51a9e3e84354726e49c4dd3f18299891899895a163b85c454a8aab8ab9150a31f54726e0e355c38c8aa8e2329ba7e10d1e415ab0931204454ab9371bcc14949f13722e18624a2d446cc338d5725628a22e4790d4540a5142ae845ca14d42569a9c64484cd1712305487d494e309290138cc355c4348ca2a478d20868f24d848d171864784d4b5225392bc4dc8c83e83f9192d4a913309291514a9f8928a546ca907712345c4f48c9865791e1862169184786290226618a4cc95a16398b558c51c4553306290285a7e2ba4d44cd0d2bc9b0b32460b31e45493f15e998478a90fe2bc7d27cb743c2a6938e308324e1c687827e43ce31f4a312328e09b98a9f9c645a9e11638c38c86871a7e518b189e8c148c1524356338d0f49438c48c71a4e21a24e0fa9f9c6518518808a7a4645a365384f8548b6ab645418a45d6d2048b09f15f26e48c8b49c2a428e4053f22d1b05a95227c1026290d26d0f2dd07))
(br 87
(br 119
(k 8 15 0x9589e8bb2568b84ace309b1a623c53c959c64c8c30d327a49d1743c26e5d834d3743d0d11713112b1f50f095a2e1c62568ba1e54a8a1164cc9589587724e24e4ac5da7a8b85d9390ea1769ba1a26e4c49591b21a2664784ac86aa67189e93124e2ae869322464ad1707191e61a1e9a84aca70bb57423ca90a708b2ed1b0f72461421162853327c0e322c892ed0d08908f1d4112a18a14ac284bb45c8794a1ee1c695825c699768d891891a720d35152b12b2365da2e26645c91a1a0e32d29b83d8d34cc91813e2b8e31f45089992343428486a6ea78ae8499230ab8fa719522954509196e98a1e92826d230c34ac14e8c93759c49c92854a322464dc48c87a8a958fa25615299a6211750c34d451334c425cbb46c24226c8ca462425844848924a4dd391172ec4c49ba1e47851d3313345c2728791756426687a6212351c224bb13343d2743515)
(br 123
(k 8 14 0x4048788790d22aa9886a6609ba2a4c809f22e9288ba2a39932b184f8b511521a4caa612e24a4c84050d27d334ac1254353904ba365d899a0226a2649291743c4649c8919762324348ba02a18809251332864c50d13343c21a92a2a9b91e20243c4048782d50f09893e86a6648d3711722a43424e19e9ba1a4f90150c4945a880a2e24625e559374541f44dca10a14e45ba1e09795643d6312f4dd0d4ac9b1231374544cc9d92522a8685a4a123612e4dd0d4ac434a284348f2950129c1354c49297612e958918a298280829ca50992d428aa08bb25692a3218224a4784c49916a0c11f446c9191e92aae24a2d46089289f2652b43c50c9d93312715f4cc53c99a1e9a84794a2664ac55c9992b43d25049d3b50cb5434e3)
(br 135
(k 9 14 0xfa45c6185149a85da4a3e89a9252644f48c9863d85b88da2e22e49923186ab8a292510d2d4514b1851498a4a4985a867a4a91aae28a13951c51c988ce4352513121a5a9a60a393f22eb1a4a464276b1a1a8a854cb50b758c2629a8b553427245c5bab622e4992355c51c8691734d4f26c2d424aad8cf2644d48ba2a28c2b64655d21a455330869460b756c9934c16e8b8176a9a4a45c9312528c294929154cc8f10d26a2ba43456d5326692828d5b2664d454c99a1a5a8ad8cf0c1153494434b524d5713f22e4349d892aa621a99a2a22a2329289288c96aae93503c8892d50d34c9b4dc2dc22e2dc4dd3b2d48909722e50828c28c9f1f428c4b828c50aba29a4dd3515d434892d44c422aa2a661a622a2d47356c2664f83ea76869323b828d0d0771154dd531152dc0d63c90d1632a62a69b89b90d2dc7d4941a63b93d45c48c4d4d3050a722665b8e627622e4dd3524a4550d26416e534285375745349ba6a2c64dd0d2d49b4ac4dc5083e92516a4486191e1365149a88694513d2624353526421a3c8548b18f247847849959136869320ada8e4dc8d8ee1326783055928aa98fa9284c8a113114514a8083ea4a4798607d26c4984949890d2724d8ce0732841ac5093121a4d9325aaae0aba8a4d44dd252645089a92512526455c9b94f2d4894ace3)
(k 8 14 0x264b51768684f90d20267825d010a79451212950129c2ec25c4c4d329d2b10109911ea28a50afa565a9c61190972ece349c40448c4b90138ccf46c24c9188d8498c312748d5b29c9b84848da7a1a667853a4ea189e84790d08f0a72d5195c434c23c93a7a908ea0cf4dc24e9e890892ab233d3748c14e23d3d0869369382248694e67a869c85b9331a613753c8c8449251351d53d23cbb09b2861dc29c4d89191e9e85381f55b2864da8a26628615243490a6e47847847ae206925c50a42434a7295010a113618612630d572c6538509a62360ab26426c57c9b8672647358c2644b8a294243458c868ea4045da6612e6181cc990971323588d9422ae2dd0d34c77029c89294224b39431425a8224a55153d4ad17))))
(br 157
(br 119
(k 8 14 0x29423c59a7a50c33c7b8a716e5146082dae212e2dcb349425c938929ee63c284b3135484bb04995218251c95a8a2b21a64fc8dae21824cc4ad3f23654a4a8c89986184fa46465271335442662ed2509393e6298218248c494bb2726985d8a38bb294272999374d427c2ed2f1474dd253dd0d09a90d2ec4ac53cab8a729446cc511b08dae648c5148d9c67ba4ac78938929ee9ba0e11b1ee998609861ee2dc3dcbb1864dc59b0629e14f3dc9314f2cc2cc60986ab826cb713518a4c8c34ac21a7b87ba6618a4c8c334d0f)
(br 123
(k 9 15 0x1431c641c868a18e320ea388690743c5145290d4041a6868928404a716a4950d53c25e3b8a721e21e2d413e9ca4a25e43d154352b05389596a4950d38c5148a82b49c91e08f5cc8308f38c29c4f8cf48d25095a4a20c2d55312538c770b50a716a8a833d394950d1252850763c404878529254340d34349f0bb23d4311521a25e14a86a02538a19311314bc0b720c34ca727c4e48aa5e8684349943d2b0a788085088f2ec404a74bd0d38c5b10d023ca719e8d90d50c2864c49f0ab1a61a64183b93614134ca717313e286504a74bd0d09793610d264434b527c5ba1e9584789794e0ab2564f8a085aada50d2f434e30a18528a1a2a8694e16e26c5d90d2d40a55c460ac208327c454cf246b38a115f4352541d6309291e2b44945053158c23d4707d25e958498d309313134c9b09323d0f1250b522a2569290211e29ca910f24a9aa0e25626c2245090124c26d43125136202539a60879365a93506793e11e5da4a9886989291e29c51c879364ad150928e650d0743537)
(k 9 16 0x6789e854a3213340427a46456890a029794e25e2b429d012ccb7028cc5404a1850cad03c8a1a425289f834aba484c5404a70b7176404b305a92e28c538989252865690138ccf46c2d42645aaae232435151a61a611b2943053509a98225c18a6096ec184d46292616e918c355c8f53c4048684b8528314c11a68696ea788a92711922a34cb74cc6196611e28c53cb308a93209355c8a85b9365aac60518b321a62898a6aa798213616e26a4349b2d4d34dc26406724d632d421a4c8b54dc2cc434619824b856d6327e18aa789a886a2a2ba434c526431428c69a6e5a8c32dd2b43c29c29cb508f14e628ab92b13f29d450b8a328a8418e309f14e1392a4974fc38c918ad46d2509291b17614a87880902434c305d8878bb30c8f2dc23ccf0c521a18a5a85da4a4f833d1b1251524348b29d6309593522a5d821aa192327d2721e9b82eca390f2024095314721e9a893a1a21e19e8d843ccf54c46c9591514e5188d9c62a23050d63c4941764f8cf1862561768aa4ab388d8718a728c2d50f314454539270832ec87a1ab189289298a16a1769290217649c87a6a0bb58c43d5315128d0d4dc770c524a20227c404a758c26a4f886a864053728507)))
(br 80
(br 119
(k 8 15 0x569162ec6982cd4b3dc48c2b4a19234844fc7b9c68383dc570f738d0f21a21e29a8388baaea2812b53c61aae87a6207191646d5749d350698569667b90f20e15a16c59a361ee0ee6983b9531ec21e6994686895849a1e41c43c5d8ad45c26c56966a283dd0d0f71a655d0f4c52507b94e2ec29c9710d1c64585d82ec538c350d0709f0c32ed0d0931868781fc4b8c343c5da2e3d84f90f23c43c50c928c341c30c4789745cad294069a8a49c908e341c24a20d4f24e86a7212722c6990727c14e8d88ba9e30d2b04c94634c23cc343cc5)
(br 123
(k 8 16 0x41d4f0a70ad42c87a6259421622e87a562168390d10f0a592b43d4f4c5574d44bc2cd0f08329c2568590727c21e26c5696621e45d2b20ec784ad0b5042ec4f83b8f623d0d095a2e43c4ac91a1641d45083aa22a2408a08568bb45c8782ec878811a6b4a1641d710ad2caae88390b21e9a84ac8590616687845c978ee5da1aa782ccbb03b8979364f8599762b50b13705d15a59a1e43446c53d0b07f43c46c87aae9aa629283f88f09f15a24c42c49d0d50c26e86a024584ac5684090d4049b0bb15a1fcb345c25e49c790a1a0e0ee49d0d4e409710686a9e95883893a1a4f838c79046ce31e5710774350129ca50a711625c46c43ce35c424e4b8958e321641c9f20421e41c8daca20e29e9293155c41c4c50f38d3512b20e0bb53c4da1621627c27d2b14f2ed0d13109b17625d4f43c1c65d895a2e23649d0713713753d0f59413e5d853869976a784f936ab8f604da1641c9f0a193e868e3264b5)
(k 9 17 0xaba3642c2cc34d2b06994524e9a8a50859a6515252b423c2cc95a361866997609b08f30ca512b13662a0224e11649d6312527a49d3f1a612e46c25c4c9a69580f2b892121a528236bfa9e186958699630d353c618ee62a0253a2e093494262435351634944c486ade17630c1e48da8e49851cc34054f10138c25e398bb1469b8246aba7e24a3147907330c5da2e26a3144c859a2e2566182d49b1661c6499170c54042b62cd2525622e80a8a126405314fc4ac38d31081256126404e3166a7a364b81f44ca6a4945289b93124e5a89e8e30e325e9b838d571251320fe5aa563b92758c4ac2169593716616a71aae9f86284bd2b26e5a9a64fa1e08b30c12130d013142ed2509096a4940e322c48c22ce31ecb52ec10d4947d43c9f08f0e322c8d83150d1c651890851a1a6994e0c54048784051b10143cc312518a518458b191b494bb09910b21e2722ec8794a314c311b2d41354853915a14a1a6294c311b2d4bb50c10b34cad1768b8908a1a2e242618b285a521534c5404970242459c6a1838c50c71a16aba7e15722c50c8094a49438c4f41163d9c6a196a5d838c7d2028793e2862ae49450ca511b1a65a90627c4fc4f51b24211b594a69213150129d4f07d0bb45c85829c61a8611b29c61a0245c2ec8793f0a734c38c1a48f58d7108593e4049284b98609730c6992345c8129428629cd30a74ac4f90f0c314e08f30d0f22e06d1171864092e85a026285283e95714aa6827d2b1c685a6aa28618a194e13e4d4b514331450c1fc5dac614e2a648ca193e458568bb46d5749d07)))
(br 73
(br 119
(k 7 11 0x46c8b90d1173144cc8ba2a1ee1a68b90f564314a38958879154948c9eea288d90f10f4dc43c8a90d3dc21e2b4d345d6505da2e1ee18a4089f8f738d0f0539a612129c5995a24a5d89884b96612e62a1e8d84f85297613722e6989a9333dd0f4354f13308b83391755c7908f0ce9fa1e26222e26e45d0f434d30ad07b1a68792b3dc9b10d2562560d34cd4743c2325d90f08ca664acd345cc3)
(br 123
(k 9 15 0x4ac80a6215d4c44c52b43c858878569015751912b0b340423d5d0b311e54845c6711e8694a0e350c42c38d0f4c4112958879c64c421e4d9328696a28625643c53d192cc988879022322367188b90b0e34654326212b14e294792cd7109b88d90f38c5391e1365841f443c958f28c9660a753c34d0b0991a687a6211e52aba11e2cc9888d90b20c25659a1e16323c8790b27ca90979c65044bc4bc9f4ac69843ce31a6ac8448bb53c34c2164190f26531435251311314ac13e26c8111ea184d82e2928f28c89588321e5496628245c26d0b08f1369b825e9290626e42c9b4ac45cb34351512512f4ac295010ad1762862cd2b0a54051709f1760bb4dc7191e14a2c653d252cd0f22a09589790f38d6310f176a7a4a14e1e4a522a86aca26243447886a5621a71815a47a86089435370b321a43c2d42d50d27d2b04952f43427c5aa1e7188790d11e2624352b07d21a718e6b188d90b117216568434a5404304958a915a598539a610d2244044491e5da9e26e26e2cd2b0ad256405171371392cc4bc4789293e079106988b352ce30b326295a1e10f13e9292b42c20c1fd2b13314e4dc9f15929e8784192b13143c610989014bc4dc4c52b10f38c6711e14f262929153047711210f49443d150878831dcb52650d26d57)
(k 8 16 0x1a615a18662a5615a204a78c32cc4fc4784f5434e49584c94311e5682b4d312121a5283c84b8a792b46d7f11b1a63b98a8094e08c9313054f09b0868ce619c627e29e494c109916327e305254f414b4d54f2ed37062a1a4949e915186152464b310127a2cc58d3711b53d6545c07915a8ba9e11b53cbb037a9e26e22a0f262a620988f262a1a4c83c851c978f23b851c97ab654d3f18214725ead858c978f2718ce2b52509290d202ada2e4d82028ba9e0e61324044d462a620f2928ce71986ab8718730c125638c2b46083ca3659a9e0c538c599864b82cc9890d4d4224c513703caae0ee54c51a6a14662a9e3e851d4f25622a9ba66098a8e55d4f1570fa9581f41f54758c4ac53d574fce30c11a61524bc609190e31bc28c7d14a4356307d0b318ab08c1232a7860a629ba4a09b4dc4642c6ab93743455d314ac1f416355c794342045494f3141e53138cb527d0f)))
(br 139
(k 7 13 0x2b487886a024d92b20e21e10d202879361ee9590758c1de8684d8ef4ad330878f72369290d20205692b24a8d8c153c30486a4e4b83dd2b0971ee5683047b86715a9292b07ba964ad0d43c12e43d5b12f14543d2b4049b2cc41c2cc9590758c22c3144acb726433c7792b0c54045d85995a4ba9e20233c7793307520243c77a564d9a612e14e2dc7f0a71012564ba5e0bb25c2ed2509e85da9e4ba0212e46d0723c08f2b48b08f2ec314d33bcc3)
(k 9 15 0x26213120213295a5e5b84cc8f176404404b3052a027199e26e43471834c9f1331a6a7886a4e24e13e5d91b4bcb7059827c71ae25752f4942ec97a1a0971a656859899a9e34cbb4dc21a38c38ca729425c8d8d33150133d0b0bb0b31c692897a560a72950108da4a163262a98b34dc4bc26a3e9311252cc9f4ad1508a95a13e5d834ca70d34dc26e26c9f2cd250979360fa4f826c9f2cd2b42c22aa984d96634c2a69b88a9252cc0bca9692a6271a5e2722620fab193e4053304da9e0b326d2f1151250fab193127d2b09b93e2ec53d2b42d0d3dc17629cd31c626634d4f24e12b1254c4831274cc49c9592130d1509c89893e99854c8326604c54b26cf738d2f02ecc14cc71a4e869de25653c4c85b96a19e2164f842d4f0cf4dc13227c7d2029596eb182dd2b46c2161324952b27c4549284bd2b58c9b3dc4c48690110b53c1154c42dcc50f74349916f2d480a5624a779060791ee4d8378971ee27c46c7ba16a784b8a79631820f22b49792b21658cf727c2b642c7907f2b633d6307f12f56cc113925642cf726d252cc0f22252516a0434ef1ee3ca4a2d49b12b0c526c4acb7264d30791ee08f1e47b9360aea62a29350cf13e24e4b98a4c84f8bb02cc9f3dc7305989b92f1cc7b93eb18a289789793e33d630971de608a3886a5e166a59ee4da4a13625c3dc3dd3109b12f1cc7bac64f96a71a1e02d49293e9591b09f42c4dc33d0f58c4ac7b91b1632363dd0f54c7310f24e46c27c27d272362a687ace24a2169a843d6351d0d20c18a4b88d91e3bcc309292e2162028d94e0a713667843c9593630cef1ac43c67ace0ef4dd0d0458971325384d99e14e30cef314d304f8ef2ec7b83dc9b092936b1a1e13621e4856318a9b8678ef21e8d92738d07)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch89 : ClosedState 0 238 (0x10000040006000010000000000000000000000, 0x104b7398450000000000000000000000000) :=
(br 97
(br 119
(k 9 14 0x5693324e41c41c959312428a822c60a2e41cbb1332563142ed0734c4ac8388a9174cc266a3895a2e41c20e4cd59133256a2a7228a4c51543c22a9589c96541c11e4ad0743ca31312561314ad0f12b08f26687a8e10f27422c9290f55d17050c8f55c87a0e5d841c9d0a713945c13a9ca0ea188b89ca0e43cc5087a0e868868998a1a568b86290d05697e4ea0eb2813d49539176a192b02fc9d4e45da0e24a1392fd0725687aae69926093a0e5689389891e0fa26c49495a8a4c4b743c24e9c82b52741c11e8388693128a5ba1e51851c5ba1e2425150709514724e87847a2e24e28647a0e45849d0f11e21e45c43c8394623cb7274bb05da2e176176a2a0e29cd328449c49d0712710d14b4f44f55720e47855c9593628a136aba964e4b743c41c938938ab90723c2544e8b32dd0f304106838aba1e10f41c90aa204f54723c5ba1e21e2dd0727421e4349508f16e41c8693a609760c543cd34ec4ac938bb0bb1271454948c8a1a7291851c5b9312752b4544542325da4e8684cc4f5235748a85f92349c1a69e85fa4e4cc4f42caa1a4e91a722ae4cc69a5624e4cc1dc9eabe34cbb45c25625671aae27a46486a8e27a8b84354d2dc2844a895a7624a4355905b92aa2a722561821ec4647191ea39170a112a23cb72ec46448d0d1195144ad3145417e8693d23238d2743caf)
(br 131
(br 95
(k 7 11 0x1152b44b84a94546c25eac94543c1328796a08321e528879013142945a8a190d20c23662a0243c7b04046b1064e93208a8a51ac7308a8d6116a193a569a612e28a8d85152343c2864353921e9388d90f10d10d4e487a4e5a8a385a8c521ab784a90d4e418ab493d5642368085689ea1e4046d514d34b40fa8a84a94546c5644ad4543c21e4185149aab64585bace27286a4e23628e4550f10b27243d272d4cb)
(br 91
(k 9 16 0x11b21e12a5d89c897a4e2ed6708796a62846c7515a27a09ca6a47ac24349591543c12a4d48f2ec28a4d495a1e8093a21e07343cb5139062ade9590f20210f2d4928fa5189192b1654fc4e4b2a5e2de4050f34c246478418419a697976090a465d8404a308ba4a5da362c646d0f08dade45c80841a1e698404a321e10b54421e4793a5d897901147202a990b34d7313f08b9764051b16f17687acaa788d90f09fa5643c43d0128c4ac9196514d12b42d5104a91e43c9d08ba9e43d1b2ec43c42c20d0f5cc42c20d0f5bc53c2956545c216a7895a1e809a6a289c8ad04ea722b45da9e43c5bc2ec7d595270b512f2ec1763e887a024ea765081d48ca8e1a65688693d0b518ab091943c3149aa0212e34c9c82d4529a64186995a23687821e4e8fa2b429e9a91e5d8698275271a69c8a788f2ec2750f58434c14a255632ed1910f14f34c2544bc4853d294bb4046908d982202518869a60ad23c20d2f2ec7709721e12e27649d0f2d418a46d0109b43ca309512f21e3e88594a05a9022556310f11e4e90b05aa9e908d25d84a8b50812942c6274908d217625ca553c2045285d92aa29a650a5a27e25626c4548b43c4542be48d3949c22d1b13f28e236a784ea7649d0f2d4cb)
(br 83
(k 6 9 0xb1823cad0ee272404c54b40812b53f23610d4ac8098a4985153909ca765152b11b404a109f92326c4999612628421aaf896a5e09350c508c52649714321a31443462a5a29e514a128cd3)
(br 75
(k 9 16 0x14f1a662846cbb23c2ec6290d0c1127236a1893a1a11b38c23c49d0d2ec771c421a4d88689fa7227a87887a022ec8f2753b11b09d34c2ec53d1b09d15327a529a6a1853cd34344e49590110f0af93f25e53d3925608153d0134c7131493069a5e43c0499a6a384853d4045da9e4fc2ed2f12a2724049b50c2761172ec87ab29a8908879391454053527421617643c8093a3492a1465291e29e4bc6984654f25e5d893a1e868a191b0935b449c9d8934e4878236a79a68098a9684a89d2160d34e487869a0210238c458932ec2549789a97647846c69b024b4a31542364d4b50d311b2d47110f10126c43c46cbb2024793a17634c2ec2ec7b2d52111b11b23c55c45c90a6a80a1634887896890a3621e4b48d8f65d8435390832ec2ec978f66994a25616a348a508789b1a450c9690123c9d4ec4eca195b25e2944fc969c625a5d89d8e343d270c50a52ec1b4d30a508f2554d09285d90f2029a89523c9d0479762362ec4c8a34050b514a1)
(k 8 13 0x2b41bc50a72454246a383988309aa5a2852322a56890a028d84d4868a28a148c8d89e25a4ec24696ade21a498e607321aac94514248c55d3b4e48aa1e08ca1e4043c9410ad2025042b480a363ba5a07927e9c84095a25e46d010528c55c49e91543c931391213144946294153c43ca0a7608150545284a309691512d126464ad20251845845483246a384992d2b42550146c11b5bd2d15327646c4949a90d28c9322a8798213513528a56a4609522a494a192f58c4544a9352742c6af8afa463ba7609557c254404ad48c25519056a8a15a9a8b190b1611354049d254694b428eb98568952362742544f49d1a445c8da32af8254610710fa4e90613a26a8da1e4981a49511725e92824c8ba4a27243c969574d425a4a848c9d2169a84591b13a928d2a784bd631351351a49d4ec1171a49288158c26aaba161171cc929352742024e845c80a9a27445d0b55c45d4125545284bb)))))
(br 135
(br 95
(k 9 15 0x2b453c8f11b4c45a8d30a2a724345a8989a62722d54f0b538d4709aa62071a364ad3139412b4c4e51ec45427a9896a4c92e2ae24a43412f42d2521aacae64ac15752c8f23621a5a84792b236728d353d17095095514528358c52d41ac629a614a2361c4693948c8528a7897514314d309739501091ab210153ca51471535642dd4f12349cb505ba9e7285b9a686a5a097932ae93904a8ae14f28a8089788d9231a5315744ad3912b455570ab9c62464048692528a11ea7a7226226286a2aa38ab8718ab87b236b388d9331c64790d53c23d450e32562564ea624b853ca2a5611e46c95a7a10d12323d5d12e72a2e13121a4e84c55738d272bc4ac09526a98a3648d5710d51c12a2ae9aa6207329421647a6a8090d2565b8a389892521a48cb709ea9e515170a29354044d53155c262ab8b714545d2b52c21a495591015153913121a93892848d594344ac859251474cd31454046d571a55d2724548f13925449c43495a2a4e95e09d2ce348a514f22e9589ea4a46422aa3891ab222a93a1a14b27446c4d89d12aab8434aba964554709b12a274a3a4e10d26c4d48693a13a22c952dd312d4cb)
(br 91
(k 8 14 0x2ec4049eb0655c2545e4e521a0bb1ca56a024652d098a6a43439897085851535274ad2eca103a8a51ec14a2747b4f449452a325787295711909a84b9ca4787298a8090d4b424aa289283ca8a4b8274868f625cb503c8f6519424d88694f25a2024949890d12721aa794225a728434a7a5a6096613a13a2ec25c5d82ed4d05a8a51cc5da166990616f266a582747b10d1f4b509d25c5344e933216519361361cc4c4972cca104e94209d1fc952bd2b0284694d449c950a528a0e615a4f54b24e9a84d8ad09b15a9aa2a9881fca290213d1fd3514f4e48aa4a1452944f53513514a399394041368aa1a0674cc5144346726c398988b321a3fa560fa0754f44551923c4e493895a2a4e84ad3924e2324ad15254af04e8a112a9e86292513512a98893a1a4d8398af09b314868a689a9152744fca7a1698a56136255192d4cb)
(k 9 15 0x176304304cb101091a6249480a6a11524a4044e996608e526c2ec4d47288b1352ec9d1665684c413519ccb52cc117671aae0bb4cc28a518569765086089a97621a4d4519391764ea761822ec7290d2321464e5014b44c48688093d4e45c4869314544644c486919454a309e91952c4348ca2a6099612d1964c40ceab90d196a59821425d9c6a388588691b594405570a2a4a434809424b446c4d54b0831fc46d2d30455c6086091b21a969ca21646c5089e91b4b4bb12d12d304b3085a7a5141cc4589c87349480a9e11952c8a89a8a5916a788ca8a609968b88d8c113a1012761ca8da7a21a8ca5a09d4f4a11571471574ec99a5a24a0f6a284d485aae1ecb503c8f6519424d84d89d8994f4216ab89915746c47a9e25a24cc1086a5a24ce52cc4340b529e4eaae9881ca9893a5988d83d8a326c5984e90b166a2825eab93a46c13ab790126c59a6250826c9d0932cd3b4ac0a539455cb54c48684c4a29ca628b310d12649c24d311012eca110b23243442c8d9195141823948f14746c0f6a98e54343950153c42d274b4e325c25c8b88d89c8bb51c46c9d92e15746d174f42a64b917464142255570aba8a8ba5612509d4049e84aa56ab853c9ea7221a4651551c14528447a7a8b8a790d27a4652732c12e4791b045a4e09723d530a28c123d1b09e9272d4728a28b1a6a34a620bb2a64e48f4942623952315d17625d1b40557049aae25d2b38caf)))
(br 139
(br 87
(k 8 14 0xbf1761432ed1909714532c5f865a860a715f32d4f14f2fd1b40425c58c1f51b2fc29c5f9a69584b85f8cb45432d3917612e2ed1912d12e1968a85fa722ed0d05d92e46c9184b94f29c25c3583a91e434bf09191e65a0220224616e6997623643428a2dd231a6398b385a9424353922a4c85090d25d2b1dc17e20265a460bf0a512a478918971962fc9d4e543032d2325a8d8a3a721432364b9232ec484ab84b8cb2844852315750c25452a3680a9e091a724ac5d895971404a51392022ec9509c8bb202478cb17e4ea8a9e88688697e286464869962864353917693829a69ace50c8694f28a2be0e622c5d92f25c22c398bb48c57c4f45da460bb4f49750c8f0d324e25c254069a86ac8ea4ca72538a792712b12b2952f04e8a553c93a8610d25c7b10115753c1a55915928a4a8564a2a724e8869012948f2fce5)
(k 9 16 0x72a9e2cc2ec72a5e0e517642d4f4940859ca2ec8f53c59a0229e958a786084e9329e91904fc9d23634c60a7a27a72a4a0d321a315254ac256928c12cc9312512629646d2f11e1364acb512f11e5d85d93d14326c46c978994acd314f27211e5d823d4f0a54f44da0225e95a8a49ca10a385149552c2551b2ec52c51452a36728a793913f0a591ea79ca4d8b30a59768c817614123ce552d4f4352d09287b13249849d0d4b4434af92f1011ca12b2023954f46c9915a6994e17634c2ed2f11b17634d2504c8fe4bd2b0c11a62ed010b32361014bc9712b2d40f64e892a3625e9597605390b53c29a42c8314e97a56699421ca29c5985d88da8e14a9c846c9091e314e553c34ca38ad1768c82722ed4f49c0a08a752c69af2a79ca86a5a24e46c4953f10123c24e46d4f1194fcb532cb7041a4a2369582b52509912e9584b84b98a809a612746c25d2b09749425d0139446c2d4e512f2366985684a8d340415a4e91b09d404869ca4588a8b512e46c1ec4c9a62b44fc699570a2aae3c9ca929260d3236419391271a65689389394552c49c69a4618a8d9ca1a68c80b752cd324e418698a5ab249c2465ba9e72a1a96845427aa59334e4568a2a024584590d49c202a292746c10d4e48b23649cb532cbf))
(k 8 15 0x2bc5d8e5435270529453945382652b15a13125ce555c28a4c52b2bc2565b8af16a6582025d92e29c25c25c6994e958e30d30ad20227a729660bb1ca9693104aa5a8c84b87297680a9e0538bb594a115e9585085a8e512a608af0a78b52544b4809425d9c65b8728a7095871a625a812ea8a5638c9355c0fa4c52b09892b25d012bc3948c838caf1ca80a5a5fa5e15e1ca5f85689d92d3942cc6589f92f38cb70e31765785a82d4e351c568969ca5fa7a0e52fc2dca115e0bf2b4cb4c405b8af254e34ec0b353ca182bcbb38c954b418aa38ad32d1949d1b04352d3942ec25c5d85152b34c4949585da02ab9421ca2ec868a2a029681c697a5a32c32d3121a9396e12f24e1a6569014b41354c4868ad49c262435272d4cb2fd0b)))))
(br 87
(br 119
(k 9 16 0x21a45426686a4e45c22a1d5174e446c719430539c646415750d254544cc6994345d45051d33455314ac4d445d670a91f42664b93943424638ca913345438c8b16704ea2a3ea4a2ae46c3da2ea288a8528494959c64b871952348549152753109889d21a9984347b48c71a4e8797e24a4544344351549c48c93a2e12745c1192ad27454751330ab48c0458ab2254349c98a2a24a24e8a8954349f07d11522ea188aa629581ec95a6625654ce309589524a9184a84aca98fa929c654853c8ba460f69984aa1a2ae71a4e23221a93899a628aa1e60893893a2a24e8687ba360bf46d430558bf46c8788a89d8a7aa687a8e22a14f54d0f4dc46c0f695a1e21a4642ad1b12b43d533dc9312721a46c3048d88f43ce311505f937254294894344c51b11b21e2628a8e3098a2a46c454498e343d5304a89b90f27d0d13a38d271f53307ba36014c909412245f9564352707ba828da862ae2dc1ec8aa1e22a0f68784b8bf23243c2864fa6e86a4e9988684dd5743c25c7b92746ce322c1f42751512b3dc0d312e9d854c9aabe53d3155c5b84ecab28638cf746c2fc4cc27ce31f434ca103d8d34cd0d047912266458998479c63e89d5141ee8da6287a4a12104a92e2ae46cbf4f54312b1431428d9a62564f42be9ea864cc21e8d92b286284d35141562fc6b242454a08869194cd2745cbb)
(br 123
(k 9 15 0x12f58c12a86898a2a1cd5324609508d8fa45c7358c1f55312522e1ed234ac21a43d3b12512e43d1b10d21e21a4553110d21e45492a7648d3711726e11922aa092522e4992350c8f05b9351ca448294b707116e4a88691910f53c232a2a82478fa14349c4652321e0a54044048ca8a4c493a3645843c8691223614748d0f23d2538c1192ec879011f4202558ab92f255310a988aa5e28d3b1011ca99a1a0808e62ac7d08a897a364aa620bb2544cc9715725e28d3b0b188c94154c9992a98a1a9584348d9172ec72899a021768784b91512324a45cbb09926645d0111739543092a2a21a4544ed252ec4cd0f12329e26499a023953723c45425c4c51543412a2d450d154c449c4aca1a628693e09524a54895a2a87850d1721e26224643c7d4d421aab8868b74ac954042868b854a1e0b51a4126224694ec50d270b512a98a1a729361ca24a0fa4c52b1252ec2542ba3e85b92aa2a028d8254929764051903e8928e54c4a9176878254bb21e12a8089d92726272a1a719820bb4648681f51508aa5e86a7613222a55c54d2f2553104cd0d39421e21a72a6622a39480a469b828e22a98a6e8689a89540445c25c98a1a72a864d99e11921a9384589b96a4948ba2a0cf45c26a29527435390a716a4648b82551b23237937117143455450b98ae95614655d371f4a185045a9152550d4ec2ac0fa398a92541524aa3226a2d50d05392a0a3274ae96a8aa629585b8929522768a829eaba6224a45d2b14f4ec7309ca5613121a9da2a518a78890cf1ec284a29314ad33054898a36ab8a28954ace343c21a9d84ec8b89da1eae8879172754510d22e0a3a9e9983e9174ad0f4d42722a48c90d4cc514b892108b2a51b14545c53c9991743ca5404cb)
(br 135
(br 105
(k 7 11 0x16a5088ba1a4ec8915708a96a5b92a2621320a121a9c886a762ae2dc8aa625a8929172ec774ac22e5089b91743426e86a760e51cc4dd154c426492898a6e6793628e1768b88ba1a13922a4c88091925625635a2ea288a899034aba454b54c4bf)
(br 101
(k 8 15 0x11b26648cb75740fa4e84f5232dca9133045a8ea2a7215249c45c16e33d314dc938e60ee0a94c4cf10d13121a4589890d2d5274cc16a28a8ba7a1174f4a90b50b54c486a4e918f60de2dc8b94509d19e2d65ba6228a13a2dc274cf4c51b12513124e5a85a93a03e8fea7854a4a1124d4b52dd6304d52753c1522d4a29351a42a4b757415d2d48ba4e8688ba0213119e54a4a918988529252a49384c4b50a79161161f5252a426a434b549c6912728a48c9289396a9c9c6ab88b85b95d1523e89b91716e508b388b942a2816eae8fa21a5aa762662ba5a856cb524638d570a92dd314ac57422c5a93349c4ed2b0b50a3a6647a320f22a41a45b8fa0fa4ea4a15d2d49984ed230aea7648cb522e4cd2743416eae84ea4a1522dcae84d84d56b274b5054a6e928e6276274a31270b3a8e4dc938d20f22a49d0a3a1a2324aca92dd334c515)
(k 9 16 0x45c51c46d1724c2a63da662ae51c22cb704596e45d5b48c54c9982a64596e45c29ea98a9a4a45c9308aa629991e9b88b83e96e4ec4cd3105b8a2a4aa982dd4526299816e3ea9e0b75152514545d231dd2b12709191e4dc4b92722c25d2508f13722c15247a4aab84b89992551498a5671854845c932ec2a4464988a68e54352708093110d49d2355c4649884cd3b1334c50d4549b13309326612a4795224a45ca99332ec2664da4e26a4344cc86a4e12554531455370495451ac4cd3109987d51453c5aa628d85d8a7a7626698a1a95822c9295209722c929761461465aa4e21a46ca984c53512a09522ce50989531f5252a409553c8b0a9494bb0951ca53c25c4d47290d26c4f49890d22cb549d5709709751498a567198224a3945149288692548d571151152c64cd3102553524aab88685848c90d54d271334c51526d371010890fa92812e45a6e08b2d50d49c24a4c89a8e524a4da627199e0868719234944e4b515d571570f609b54cae8a91763e8a993323c4e45da1a9b8ac8a99331c6b3899846d5738c8f1534349703e91e05d91e4352514a21a5a8f6a384791b08689d1ca398a958c2369e8e524c2ec9e8479ca91a2e2ae133455190e512a22a8c84aa02458808548974ac4049592a4549905da8e1ec48c2955d55c25eb3a56099a5eb3a2a12f2a648c71aae2a64cc7192e24638d472a425c274a93952515b25622ab188c92b4cc0e556d251574ad2345d451230991167193712d1c68c81ad3314748c0b554c91aae71a1a9389793723624c9981523949b132ab92748c0994bd5725671849448ce522c4949909724e5a822d2511b2d45145a9251ca12e8d92629e28e92a4611626a4c89388d92e5a8394a9176929c6ab84c84b96a0e326448c7196aaba56348236928b51260bb4952355c2a45d891aae95823d334549d4c4bf)))
(br 139
(k 9 15 0x65a369ea4613a69832c2fcd34f434c6599e9c8b1943143142698918ab91b16e16e5085ba1a698ee9589785096e48c4dc9185090d34d2b09296e24c4951b28611b4f52323c4649592512150c4aca19a60e648c698ee1212aea186994346d3d2fcbb16324611e6089199634c2fc6982565dac648c434d31dc23c608bb14334d3d08693629ccf2541372ed631a60c119634c5daba9184849fa469e85b99e9a8918b388f21a5f82a52332c32ccf295010a71012464acbf06994e1522425d89e9254e44e97ea18a1855c8b08b2dca1a462462c648d3709196e4a982126141404928a558c4fc92a8617655c9fa465f91e12323c48d5709504ba821235052d2ba3498215726c5399e11e2465f9761414ac918b734d0d39424633d5b092a46658698a1a464953914308d8be50c4cd672fc4cc2748a93d48ccb115132099284b734d2b09ea4609d1572553d50c0998d359c5b92a1f4508ee95834d670a54642746086d152928929432462ce494d34f4bf2ec2fc49865a860b74acd30bf0bf2565d82fc65ab61961968ca569982dc50a56698ee0bb196a189594334d3d065869a32a199e80853c5fa4614109d23cbf0bf48d250bf2668082fc5b9a626616e16ea09a6b3a5612e06b2a44b97e14e6782248f08b24a5f97611217e9c85f97669a8672a8a28209729c16a359212fc2accb4e412a459763940ea65850cbf14332d391432ec286678a197e72a46196196558969768c8998658c117619e29e50cbf3952343527)
(k 8 15 0x13329e3942a49b8a392b2769f829ccb2762825da4e8c81cd011ca276a3819e32d310cf196908c12d422c4a97617e0c11a4ac85a94a44830557254e549d0d054a4a46425c5387188a9a6a28658698e355d314ac2545288f09514aa2826634c9551429ca54c50111908c8aba625f84c4bf38cbb0bb14e1522ece30a50e35142ae4a8930a538d312fd010d307197e3e8a10558fa2026083e8930539527197e14269a8a1572a624cbf1a629e5281f4bb17e34d4522a0a992a25c498e32fc55c8a9a65aa6295a5e0495234eccb13b38c5d898852a861520a922ca532c1523e89d9452542dc4b8a9294e3404cf028a4b4a1a465f85752332c254459c69e850ccb0c128271a322a648ca182544b88b2baa794138cbb49d1b)))))
(br 82
(br 147
(k 9 16 0x43c3bc86a2e22e21a38d0f2365a843c8b93a38ce518a16621a2628d90f2fc838435333bc2365f8ef38cbb10710727c4ccef10f11b3bd5711909f0e33bd075045043bca931438c1de8689ba1e14e0ef2ec54a82161434b541c3bc71a363499e9d843d3716611929e21a979ee16a879c604091b1f54f0e31065a94105a94616a918879c63ba0e22e3942a47296a09b9192d50f0b32328b848cb541c730918b345c9b84d4b541c9d09196a16a83917216868504bb0a70aba1e42cb525ce32fc43c8688390f22e5498a0bf4344354f10f2164653708b12e7188582dd6718a9194326e46417e5a8e54340832d53d0a0ace5d89c8ad176a185a85a94159d230b54350708796a282434e538c6933d2d025a71a1e08350c71a0e12341c9f02469696a242a0a0e38cb704854141c41c4345b9c69788393e7b841c1ed0d50c43c86a6612e7183f89746c11645c973dcef2eca1045c83a725b845c832fc51c9c99e08b41c9f098a9e21a9991743c41c7b84593310728a4656d2826794611651c11683a7210748c988b343c38ca39390e326645d0f2fc4645193908b26645c22c8baae8799e048ccf22d070919164cd0f27ca90bf028ccf42c33d0756c23638cbf1ee8c88b88b8f743450c868a0a362367185b8cf3dd1951c0e313f21a4596e2a648cbf08312d0d64348b33d074e44c42750d12312d2849890d56c8c85b89b25a274bf08c9160e322d5733d0f2d4cb)
(br 157
(k 9 14 0xbb0a70d32cc71848c51a0250c3946994e2cc0b72a50105392e729c615a1412a50132ccf46c33c4cccb0a792f38c4c414b51c8f49428c1c647952809960a3404a1828d0132ccf46c27c1415cd3709726e16a41a5613e2dce34bc4ac4d85b94e6982748f32c4e48087293650c4bc478729369b89c8a316a6599e869ee1512ec1769889334c1211c659450d4f25c5b8418e314150c989253dcbb46c34c494998d3092a5e7b976869de07b9969584f8ef13733c3dc3dd312566595216e46c3bcf72ec4ac54827c5b8f72a45199616e5da9e09196e3dccb05b9de1de6289b89f1ee0832465496e65b060933bc26e4f8ef31448c9b99e29e10624c9195265aae0cf26c2ecef34c8b0cf0cf32c2cc16e5d9de32d830ef34d3304b84e96e3dd2b19e16e1351ca9890d26cd310d1632461314f48cb0610d48d5709b4acb70b70b755ccf32cb543c4aca089290d24c27c08b27e4fa4a4995215216a878868b51232a4f710f10f0f7434b51dccf10f1ee08796e33c7320453c1ee9ca4a9a90d04fd2527c21a46c7ba82679461ee33c0a121a3996e33d0f0a321e9c96a10624c51845a1e23643c20c879ee5b814122d0146c7b90f33ca932c27c20ccf11b3bcab89b8ab90f2747b828c9f10f2dc67a5a46c2dc8682751b5b44dc56aae45a9e19e13e8c877a360ef19eab8979ee86a8210f1f41c64f820d2333c19e9191b1dd6704199ea184dc9709aa6e4f89b96e50819c1c52d20c2dd231c6256504a309199e3dc8908924c25c7b8b72850d2d42dc4345093e07d152a090d33c27c778cf4dc2d433c83275252ed07)
(br 152
(k 9 16 0x12f19e7b82ec72838ce52d4bf1ee3bc17e3bcbb0b71c67299e8d8918cf17619e2ec8b09d09d2ed250cf05b93a20cb192309738cbf2d50f12f14e0979a69ba1614f1c60e51a6a797ea38274bf1a617e5da6e878418b30a734cf70699ee16a25c38d2f1ee1412ecef46c13ea78c504ea4a26a39426ca78f65a97e13e3bc2d4bf34d0f55c9308d8718498958e327c5baa216e8da1e0719168784bd5716e8d9de21612e8685b8fa10f4dc8591626e2cc46cef4941dc4349aa5621a43ce32d4f72ec26e8584bcbb2560a74bc5ba167b89581eea7976869de1ee0869365a93e2dd0f34ca104dca342c16e548b502dca9404cf46c11613e2fc204b75149aa9e29a2e2a290d4cc21aa5a4a15b2329b8a388ca6e4ac9f19e5184dc8b14713a46c9ba9e28e4dd33051d5726c71a4a1c649426c8c855ca6a8e2329b9c64593e11b55c58c71a6e2361c69ba9e28e4dd331232ae27e275471574dd252fc05753738c8b09f13622d2555ccf08f09d13329e9583c9632fc7d13d23210648c99a9e4596e5482747727a4ac4349b03b93d58c4eae20772744f42a54f22c4dab61368c84182dd5d21a4d44fca926c53c3b9471574dc932fc16e2c648c71916ab99e5aa1e19e42c40467a1a20223c5b9330a2a9692a1e11e33ca312b19e19e8690b052ce31a44ac4d96e33d0f14d10f43427e9585b8cf43d5d464b514720211608b52c8d90b28ea793310b13628e71a4a8784051b21610653c9585aa328796e09293326d0f33ca93dccb)
(k 9 15 0x48c9aa3624a8789290733c9d117117202679ca1c616692859a2e12e2563bc48d071c64a8c221645c8387790126a3d87796e4e88b9ca5d8878568a193e8382744f9660fa50d073dc41c8791b10f09714341d1b13aa79de1ee41c50cef34c43c43ce50878ef10f45c50d0746c4e8e52ec24a43d1707929cd32fc0fa718ef08090f1f41f5410794950708b07929cd30879de23622d0708791e8b952629261012162362365ba2e25638d0f12522e143216a790f1432160e353c9ea464f9161172dd1b41c45c29a45a1e1668d9de03e9174ac8392a29e45d3508592e1de4f8f624a45c53c972b43bc8396e7b9760f742c8789285b94e838a0829d2b1deb485384a85990b204b74f51734ca101ca5399e0e529d0b21e0bb0bb1a6879661ca43cbf1361a62ec46d0f1caa7a2e9e8a3853cbb3dc51c568bb45c38c2ec698a953c9991743d19015228672a9e678679ee8d85045399e858548bb062a9e4582a4c54cd0f4044045485498a10121e5499e28e0cf45cad21e698a1867a3614246446d0108795116440833c731c64a9350cf2a48b53c59d4106791614f19e918d32dc50a2e5da0e96822d1720e28e17e9585fa028d8a39392560b745d010cf41cf7099859a2e958a7a0e19e52c9ca4a07d53c9987b8b717e8ba028784654712b11924aa393e11b21ea399e1c643c504cf41c43c42c8791e20e504cf3dca304948c90146c4050b33c46c46cbf13920267a2e08338c5b89f8cf28c22c404cf17e8da0e11b24642c44a2e2ae157266b39172fc26645cb32dd2b0718b753d0716711e2cc628679911f49c841c9f12b20e5b8b218a44a4a08b2dc838628b345d190cf09f16e16e45a9e4cc42c5b89997e33d174050f2a4cb))))
(br 147
(k 9 15 0x10f20e38c90898a1ab188b88ba1e7284351708b96629e2dc86a4638d0f09f0e343d070879c677982050c86ac64fa0e20e28e13e72a1a7b826a86a8e7788682d50d55c26e86a2a87850446426e4596a12358cc127d0710d0b34dc8389ba2a8798a10f27441c8795221a7299e9d82465aa1a42c13e434b50951432465aa728389a89513a11921aa988390d48cb543c2468689193721a879ca12a2d445d4702c2aba1a9a8ab92a26a434b543c26e858718b31231c62cd3d43c869ca60845c8c90743c43c8390d4d415a4e88b9524a845c2653743c38c9ba160d225d0d394cf02d4204c141c9f091a2ea3813e5484a8a921a5aa0e9c82b248d0d45c1c69b90d42ce513d21a41c464838fa514aba1e62a5a21e11720e9084f898a1e8696a50808351cbf19e4cc16a2dc5f8cf22d2345c21a5f85199e1824f86086794656a1610218a3049f13714e5041165b96a9c8ad41c16e9f8435471fc21a455431462b4cf3dc45ca7841c98952274608262a7a46459174d411733ca918262842c9196e5a8998cf0952a46089989890d48c1cc86860a6621a9197e5a8f61162d418a4d54f16a41c2d50d48c71aae23216a838ae8b5266988ac8a309197e5a8c14351543ccb)
(br 152
(br 135
(k 9 16 0x20c2dd231c616a1c64b9ca125274404929ca6784c8b52b240453c4bca5a4a5985a84d4728a59165ba9e495230ef1ee16a4954b0b525ce33044ac3dc67a466984c8b509f304698bf0b509992516a4549f3045f85f9a69b85a9252564544bcd33dc494264b5019d5b264928e513e17e5a98a29e2b626a4354b49429e928b527c52c8a97e1520e32d49294f52c959ee608978ef04bcf72d52b34d5724c29e5a85a8126a7a1a7282cc2dd2353d3555c53c2d4e54ac16e4c89a96a2e299a2a0e54f42dd2b13716a4cc4dd5d454c50e513755c8a99e25651c26a5aa6e2ba51c4044ca6e6789a9de26a45428c4f96a7b9a69d816e8696a13521a5a8ef12510d0a34d4b53dcd32842a4494c116a18216a5fa5609d52c9593313342d150455252fc2469299e29e24609f19e9a8c538c8b0e324627c5f8cf494a90499231c61dd4f1231c69298212658c2962ba465aaae16a09d4945a9521c61821c62fca949448cb555c2d42c6274a90c105f8ea4ea1a9285189d2ce99a2aa38518c118a45442cad8c1494998998e31333049f09313522a27ca3ac64ccbf1252662c64cc494629c65486291528ccf4dc22c99925133454254868919472169a96a5b838c8a86792a5482a49306f28e1462dd0b51458c518a59c69aa9e2565153314b18213a548304e355c42d1549412aa7838d4b4d42769aa2a09314695895a662744cca58ab849a2aa3a1a3f8419332dcb53dccb)
(k 8 17 0xcf029c5ba7e06795a99a6e65a161474348a9de0b31c69792b1251ca9992322a12b5145a81c64192b13e5a92512b3950d12b4542664945a93e85895816a71a5e4dc958959ca86aae4982b53725616a28e27d251372568a8205413941dea389f256394395011dc20c9590112b0b54dc9f09f394934353b0b510126a13e9284dc9f09f09f4ec4ed2f4acb543414327c24d2f4ed1534c3948a88093524a39415a9ba2a9d99e28a0ab4acb501fc13b58d5d4fcb54ad1505aa5622a4048f19e8685053f0c12b420c5b8a785a9154fc6f4ad0b32cf7))
(k 9 16 0x19626e32c5b9820b7434434cb2d433ce514f19605b96aad82dc4b982a7a1a0b318a394cf1960c118a3952353d011530c50b527c930c12cd3755c3140e69b96a30416a6292e29e2d41f44c81cc51a6e5a98a10d2d4cb2dd2b1352ba2d425c2d4628cb2dd2b0cb1821824b85996e16e9585aa6e8689b8869324cc3148696a8ca2a10d28ea785aa5622a51c4c8454c521a5aa6e20243459828d0d0c52653733cd343c304314978494cb33ca304f95211e4b849a2a2c628c4b98a32d3f0aba9e115434658548970974ac8a98a5aa1e838434838970a7a568798209ba1e869a67783bd0720222a4ad0f0ad21e09f15a92a0e14f0a34dd354048f1071251268aa8621e4041dea389f2569284f8972d427c87a2a202574a09ca24a2644cc71872ade348878fa1ca808ee06927c20c4f90f2023b8e524d0d01124f92f126a1a2a43c4545184dc9f0694ac87aba1de24c4948a84f96a34982869a620e2ae34d3510d39443c15a43d374542b454a0e12e21e404d324a13a34d15157101504e54346908f083266868878839252b49d1ca077aae869a63b99e09fa568a89f85199e8385a88f19e8685a8a793755c5746788f21a8a85090d4ad0f32cf7))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch116 : ClosedState 0 238 (0x10000140006000000010000000000000000000, 0x104b3198410010000000000000000000000) :=
(br 98
(br 117
(k 9 13 0x4342824cc3055d4352309d1822b2728998aba462cc8f0608a30853949b4fc27ea98a30c127e2baaba462ba5353353d0b04a8b29ca84895a3612e1669ba169782165baa60c1086ab242a460435332dd4925a85a6e061aae848524971528d84dd4925a85a5e5f82fca914e2dc4dd0d09310d27e4bca14241eca085092d42450c5f8e54fc098982394214a755d0d4dd2312b12b2fc12b3955d1529f824d2b4bd1b0bf0bf4bc23c978a192327e4bc9b0d32fd3742cc70a497e51c59450a7e17e4c48ca5e1462dc51c3f8c714e4185092e0a90eea492d2fd4f086a6614b26c8f0bf9531ca16e3ba9224c304a153c284499430c12922924c50d4cc26c4cd4f17ea985b9ca9b8608a90a7a66a48e54bd0b35c0a32dd730c32a6af83f9451ae4b85185194e69825c54aa6a18b293f17e958a291b0a91824bc8d93f24c2828d8a0a8a9d84bca78ee28d2d4640d329c28cb704fcd329d5721454c5192614a0518d312e8d92f53ca1a8a5083b8a34b50b0bf27605098e1ae55aa628d3f1414bc34c58d7f16309724c29cd31dc14531ca51522dd5309d95251a9e14554c28496946a18504730398970b717e428b20855045f93f575650af9411642dc5faba2544eca94e52b42507)
(br 131
(k 8 15 0xa304f8cf2a50f12d13912a10b2724a8f263824d391024e867843c9310b33d2d2a443c6789c93a14621e46ccf2a53b29446c87843d3912a5188783b8a311e538bf34cc304b93916424c8113910f254a304992e4e446cab17e63851c9f93b5744a98221e27e31c5344ec97a8a8788794621e6792612633d2d2a4d713f0974ec18e34cab4e421c186539a60fe1cc2946b8594a51ae25a28a50b0ab9a7246c0932954f1ae4b98e14555c9d83b8a34b49d1641260a758ca131c1e4429a608d8a312ea984b93e9d982ae827cc1141272638919412726984289793b2e22e825e9c98e52a8a1a618e34c7708528d2d25443c22c27253d5d1575150f0979ae518878a0a366792610f14113e5188d90f33d5d08793e4bc4fc4fca3236a0a8a9d82466390f33d2d2a509)
(br 135
(k 9 15 0x1372a413e7296e29e152608e555c2dd2b04f9666985b4679521521526093e15215260a5e26e1494acc742d3113b12b4bc858272a7aa64bc85842c4bc85936958bf1e49898e14514921a9790b1e44353927431c6784b8c70c71a55325e25a25649a1610b24d3109719e9d95252824d2b13914b12ea484e5534b4bf1a628c1364acb71667298608354c7285b89f1bc12d31d531ca9f8aba1612d0e524c85952152678a39531394bc858d331c2a472845ca918e2dd650d328e2dc51c6998ea989f1170ab9ca5ba16a793616e12e33c4bc859ca4c42ae978a992f56d0d1dc2dc3046986999ead936598498549394b40c72957314f42c770d333cbf14521a394434c10b334c85842d5d0d3152a28698a90b739565214166618bf1390a5152b298e498ae8950a5aca8694205152f20c574b32ae4b84b83950d1acb74ed2b4242c64cca9054adaa98cf0b73942a472aae0c12dc33ca94ec18e12e4e49d2941cc9c8a310d3044bc5250b394b71dc4bc6182750d13325c435392941cc9c8978c328c608399ca5b85947d10b5148485b4b2aa60e6678e51a4a94b42326184e425c7931c4e49d2944c414a4249726e12f33d31194212398a98cf1caab9362ca28c1fcb29ca0a5212c4851a76a990b53c29e534a528a8c9524986184b8858f2638534a2aae254c1284d7)
(k 9 14 0x6785f93a14f25e3c84bd4f25c9898e18e13b53c464b317e679520972fcc30e5054a5e5f850c9584b8a953c9312b052a9e4b9426380a0a76548979ca538bf53ccf4240a718e54a9e1ca29e54a3218e30415353c832665497e1ca304464459529d83047296e18228c28c7292e9d85b8ae89751c2da55c791829786084e94a2dd4f5247714714513b4652f0771460e625d5312a14618247a922660349165faa628c6795216e1a4e553d2d01e453a9e63825e63a9229e4a982509ae29214250c4984999e638498cf2a424c2fcd309314f2dce530c10d26c31d2b28417e54826ca198e50afe17e28aab90d0973040c329c5fa56698ee16629e498c71a6678958b7046c6994e2565b89589b2ad6521433c18e959560c3136515432565392672a1219e3949985089309333c33c33ce552c30d3322c3042fca91428d850d7f0a79192a4931421567298e6ba2e050c95a5e45c7931c2925f93a0bf31c6795212616e608a302855d4dcc70a2a922a4a54c417e8d8971460bf34c24c5b9ca8b9860a125a6384ace50972fc28a29d2b17e1524d98e9781a65f86994ea7839469a9eab85f92f4b4cf08d8c75fc236a78d31dc34ccf0594851432564994e2565b9ca8ba121ca09b284c115d26219e968932a41dc2854f0bf0a51dc1ca978bf24c50a964b85484f8b730416e284c10a9a5a24ca90b73948b05faa614a3b92e99808b2a4bf0e51dd491424b51b072a5e25e3b89b89b93e12d182a58a94bc9b0932fcc735d0b))))
(br 96
(br 114
(k 8 12 0x29e43d6513e869ee0978aea76869ee0fa12323c868d24bc28647a8a8b853ce30951450fe28a718fa54a1e5787190b11b2166382864795e8b82bc8f25638c23c7191607d53c4ad3b4350f30c27a106a796e1661864bcb71dc0e624ca19332bd170af23625e4cc9da1a7b855c9b086ade0fa5496e16e2cc770b31524981f4a92bd0f07d25a09eaae8784f50f4b4b70b324d0b35c2562cc4bc86854c999364b50b4dcb714310b23c26e9190b434c70598ee12d1334dcb7126859ae1ae1aea79430b34ac27c9786b92b24c13eae8a92bd191492ba12b5944dd491f50d3dceb)
(br 74
(k 8 14 0x6189d89310b285310498879424b54d42446c4246ba1641c4f42bd4d3dc1ae3dd4d3ac730bf10931c2fc2dc5f8af4dceb05b8af31c2bcd746c1423d88493e7b85b8a113e28e4ecc341c262424a142d5d0eb0d710f4c44b44f50f4249315e548598d7024cc345c2cd0b5644fc9d93d0859172854d25a84b0a1d635c45c35d0f30c22e41c8798621e42c869ae3ac7d057a2e1868790b5642967b8618b743c43c18e43cd72850b4c53510f2123ac43cd70d74bc1d635ca142c43c25e5b8c75ec2ae4b4b711720e43ca153cc30638d728c3dc43c6b8f724cb3038cc730c3dceb06135ca152c3dc46cd716610b20e6b84ac612ba849422bc35c296849193dc285073ac73075843cd724d530758d724c38caf0af2fd2f0638d724d0b2a545)
(k 9 14 0x16e6185f9073ac20e1528790b4b4d713b054a1e41d2d42430c15e8d854a1e6b84dcbf10d2dc6b9073ac27e5f854a1e0af43cd720e848d61ae10d524eb0eb1ae12b2ac54a120a34250d4ec46c84884a1a579ee10f10941c6ba762862ba91884a7a28c8695e44843c21a7ba7657843caf30c0a921a7ba7621e3dcaf424e3041ceb2ac3ac6b96623626e8b95e13b46c878878b330c2bcd70d70b32367b855a0e75a92096a3647846c8f1c65093b021e639170d313d29e63a0e34942618578a104b51b2bc46c879370c742ca11a4d706b94211e35c3dc6b90b10b41ca11a4eb04786b9669e86b8ab12b1c635caf2246040d71eea1ada4f56f0c09aea584ed072560c71ae8b8f720e9eaba50a12368ea1091d6558758499ae598838c70639266b86b96625a5f9521091073acab0eb22e43c4b4499ae1267b96623645c3995e08795e3ac6b8f2548da20e4ac35c7b9660f71ae8d91721e578878c71ae38c43c838d754ca91f435c758838eb2ac1f4618eb0bf35cb30bf0c720e758d72a49d0b70548b71ee8781dcb730c2fc16e8d9ee286839d6a48878f70c307b9432ac13a4f95284a0e35d3b0549ae17e35d0b05b8a926c2a4bf06055325e42ca935d0f1712921ae54a0e9687b87b92f46c2a50f08b90f5645193d2243dc879c6578caa284f90710f21a7b831d0b1ee1662a50f4c443cc310b0bf0fa24ca9086a1e599ae21a26e31c2fcd704995283a1675843d5910f51445c878fa57845c8796e1ee43c41c4350f30c42c839d6a486b8f720e10730c2dc3b9ae87a7605f9d635d0b075a16838618d743d2d054a1e06ba7a8b90f2242662a50f38caf1944f44cc71a1e12b29e0af2cd5945c53c69885aae4b5071070af38c15e47916879863025644ccc3028d372664b82bc51a9e988a798616e2bc8b0b72fd0f0b712627a1f431c87a6250a166b826e5b8c709335c4b50742ceb1d535)))
(br 99
(br 114
(k 8 15 0x1090b708529ceb09335c35c7b85390a14e35c23c869ee9c95e10d3dc8b90f1174e409329c25ce346c29c4e4af45c4ac71a1e1c612638ca742d4504b54f047a9e4ac71a5e8d8538e342c29c26ca791e2bd1709b25608f21a498af38d0f30c30c8790b04bd0b30c7707f14e3dc8590f4b44344e430d4b45c45c97a1643c9309ca2e43caf35c48c286538a191e35cf70a194e23c25cd746c4dc6ba162864ac26c9ba4642d0d3ac38c1c647822d1721638d4311721e8692612b3ac878879c657a1252838c8790b524968a1848c8f45c23d0f2bc25a2bd4305793a29c8f30cad)
(br 82
(br 132
(k 8 15 0x2bc9691e14228648caf08791e41c5f9262720f71d69c95e1d630c9729c30c15e879074e441c9738c29c838579c6678a09452622624f49312f21612f41cc32846105f9262725789c8974b49d16433cb78970974b41cc53c6192e0a75347928481098a9a514498a28838e3534a1093107049a0e38cc328438caf1074b47302468392f0879c625e43cb3a0e61942a6857841d2f285454e49509c926186508b285f90f1ee978f22ae2bc9693a8688390f08590f23ce305fa161362fd0f09199e83a5a17e067a4643c8daca504e32bca9)
(k 9 19 0xe34bc95a1a7b850d3d19e8b84e50d24615a958b29c6878538bf12f38c2fc24c679c654a3615e0a750d070a717e23253c29e429ee8385494b0a94bc4bd49232718978a302154f15e2a56525e71ace25614f24d0714125e719420e353c7b8838678a953d6510754d4346c236504979421424981162846108b1429e8a585395667aca14297a868b87192b22e0af4ac524579c6b38838e30e34ac1ee24d2b1c69794287841c46d1760450c22c9688790746d8121421c9d028c7190a20e38d4959c56c838e323c38c56a8612e2b48d9423088389a8fa0cf29d430a710f38c29d072847904a9c626c5f88d91e54a16a287b82549314204ea5ea2a920a7a96978f217e17e50416ea78f74bce32a51b02569aa92a78498af2a497a1e05e52f21ea293521aa489f91b04dd79524792850b4c409753c24c296a794e13152c53a560a71e4e34bd1b09d09d2363084d8a71c63c84ea1a858508af06127aa1852c931424d846c972721422748d8c22862853d29d170499361420f249a560f22364984591b0f24aca115e71a1e1261264591b09314e96896a7209358c23c8791611e53c8788794f25d1b18429c24c5385f53c4e496a5e14238d0f1e429c24c8f2750730c2bc54854a5e25e86852c4bca115ea183093d06127aa092f24c4e424c50a9661a2e27e0a924d430a10ab27a30c9345d070579463dc52c54897a6249849849aa6a789789345c1165089c94b24cc343c0eea48a114314629e50cc352c1dc968a125c23c558af2a51b16311746c6185f8c31529684bcc31dc46c1843c9865088784bc8b90d30d4b0bf21e4b88795249a166b82fc8387d0b7152478be883916a189789f92d126839ae8c8578ab9394ac55c96853a6e91a1a14525454c61a9214e14e838bf2144bc970bf1ae54a362862fc2fd2f08f17e9b89b92f35c0bf214498a157c4fcb712d4bd0742ceb))
(k 9 15 0x3c88591721e16e42c3ea0e0879a646c610691e54f30c23636829c691841a47935c20e186a18d746c4dc4dca1a0e26e26e34d072dd0b21a75815e30c5b2c642c6d13d14d27e0da9e8e616e30c972042569c842d5f1ae1ae87a7aae84b5434350910f08b90b50c5644b50b23c0f2349426195a1671428d90d050aba12d29c5f8a146d6510d07d28621a50aca7590a0d724c0d729d0b21243d2d1392bc2164b4c31392bcad04da122166b86b9d638c262848d743c21e6ba0e17e41c8788590721e6ba5a0cf45c27d0f2bca9067a2e0f74ac284959c68783c838ca717e54a361072862851b12f07d06996e5094341d0b3ac8551421656841ca924c41c1528590f35c75a5a0919431ae9e8a299e8b81f4869314ad0f2bc2568790b0f70a1a7a8b89ca1e21e9895e14325614ea78a78ad27aaca2e24625a45d4f41c16e5090d1c621a28d4f1071c6ac8958e34c50f30c15e18650a2e43c2fd0b35c2568685fa16758ea9a81f42bc53935038d0f20e9a8faa798610f2169e90729e1f4d708590718442d492722ba3e9d614e38c46c83893117216538859c66186191721e42c28255a0e6b86186b853a0e859d6a284dcf712f29a8d8978c343c85a620958e348c5049fa0e18687887a162163aaba21643c4fc8590f38c35c48c9798683830c8594e20e69b0aa6842c6187312f4e57325a0c25355d5150910b0a293552429d2d30c10f1c6479311cc43d392bcad0930959268788d88da824bc21e1c68da5ea29312bc29c42c87926236579ae23642c5388513124c579d61ae23c878e308d8f728aa08a6a5e57825e6ba1641c35d0f4b5092a495)))
(br 97
(br 131
(k 8 14 0x11e29c4ac8b97e29212e4784b97e12d29247812ea28d7524bf2942dc538d711e045ace23c6b897524bf3d51b0bf0b717e9a89d89aa5a1ae4994a8789189c85096e35d2f042cb761c16e7aa4625d1b06b92612a50a1e5182162dc8f2943d42b62368591e2fc46c2364b54926a858ea13925a9792611e2fca72949705092e5185f8478e617e2dc9a85f94a14e23c5f9ea4b93a75829d430569ea5089e842c4a942135274f52dc28e28496a4646c26a91a160731414b5232364e4f52b48f08f0a12dd0f09727228a3ad3509a93948cf50a29391ac24c9691e2362de919393d4ad2fcd3)
(k 9 15 0xbf0bf2dd090b31461664ac970538b32564b95e1451eaa58af0a494f3d4274958ab92d1ea5254f294972fd1b09689e9ea3ac970a30a125a23617e758599ca7a92e5ba1607f07f3d43d4a153c3d429d4b4bc09717ea7a921492952d0bf14b4bc14b524a517ea79ea4e812ea794a0a392ea78ee29225ea5852c55c5392ea794a7a9ca05fa969a85f88692f2949313d08694a97a5a1661662952f05293527a4ba962ae42427c97a9213e9aa6612f4b51b3d452c29646c7aa5e4b84982dd4f25e7a93a72a166b839835d1b53c8682fca551413d52d4f21a9a89a86b83a97e4f4a524c1cc2fc53a9e0598c24ba960b317e4b8732469985f8730a514b2fd4f0bf5151b0a51494d429c5fa9629e29e91a369e9ea2562cc2364b895a725f848c9c8752cc4e4bf01fc7355c2fc2dd2358c4353323695853d2314f46c58c9991b4aca71dc2cc95923143256ab813a7aa468da7a5785b8a794e27a1dc4f4a72bc4f49a88d94b2725697e69823c970d32b41a65392624650c53ca29094ac53c86834d430d34ad3929caf0d709ea364e820c5388f12b14e28647a962865349ea365292e0e62ae424972bcf539517013ea58975249697e09712b1665b8d74ec21a5f8869ae96825cbf097272434d724ca510b25635c11e3094b12e5f859855c9ea2e5f845cb335c930b32561662dcd74ec2fc53cd74b53504989a895284d728c46c9993b1394f427a9ca5613912e9584ea7a5984f4970a79452669593d4e4bf07312b4e44b8568a113921236a7a7195e15e21c2844596e26c2165ba561352dc29e9aa7227a4e44a89ea8a14513a358a791e4c5352b4bf34c11e4ac718d72944ac598d74ec12e2b48f16635d2d0ad1c610d38c5992e10d294d724c4ac5983989738caf3950f))
(br 95
(br 84
(k 9 14 0x9992e8b84ba1643c20c99842cb738c83a3628a16e4d50b13343d3129426233c95041a3643ca535c2940b74bc83a8a13335c5b94a8d835c839162665ba167588b90b05587f13ab3833cb32dc33ce346c20c598e343c2ce918e31660858a520d6710b16743ce310f2cd3d0879c667a121071232dc6b1667590a09742c2c653d6716e33c83a360a79064cc59aa62669790b43c0b34f53f12f2468388592309514f2946112f2169e8cf43d090cf1410caa286792a08359c5b94a2368384dd3310746d0b10908daae2a64bc858caa2820d630a7906a99331a50f35d2d0eb2360e321c978d743c2ca4bd0f10f2cc45c14a84a1e3ad230a392f46c59497a1e7189609d2468d846c4e96614753c8ba4687814e97a3621208514aa789f92b23684aca4bd0f38d3d2bc14f48c598a793d38c21c53cb754c0b753c830b388f53d330af1d65985b8a713d2cab183fa9e14e579c697827a528b359429e4183589513a458eb54c23c2dc834bcd746c46c18446d3d1ec20c46cb309e95e13f2969ea3691aca1664cd2f45c3ac54d1b246838998849d629e48d1b13312e16648d1b59c21c4b899a6e08f53d1712341c3ac8d8a6a664b44a84cd35274d722c13e9692306ba9e2cc41d2346c2cc4dd233acb7053a3612e2465b8a74fce342cf5)
(k 9 14 0x1ae1c64b8598ab059a5e7190a8d824625e99a723b93d45c4344cc4cc849c64b8498e312a4d486a728782662cd2f46c5144b84cd454e51708f262046d4f38d3d25c25ea2a728795a22e43c2bc859073d4d308308f1ae43533059a3626e9195e75822e57a120d62cc869d625a25a4382662cc974bc27297a2e12e4e50f2bc216a488384fa1643d2d12611b4bcaf12d15e329ae20e059a5e4b8358b32151b0d720e13e96a1675a8a02dd5343c1174cc87a924b50b35c48c8389b883a5a859d69a81ae87926212918838ab92d0a29aea4a3608f53c9c81dca5a9213325c9ca5a12e499ae87aa621a23641c8ba8aa0875853c971392bd170af25a212b8a36057a12b8a1e1311ae29e7584b94b5151b0d743d490af10913335d0f4352f10f14b16e2da8789789aa6e26616ea7a1e98846c878ee24cd70998b32dceb52425c9790721e4246b8eb2464352d42ca500b78b7a9296a9e52cd754c4f452c4ba9e0af1d6bd89994b53d494bd1b0a5a8211b53d2f45c0d34e452ac61a646c8709f3ac3ac8d9ae8382dd6f2960d74f47511b1d6528758d706ba7a3a8da1d635c3ac6b846cd74f435c35d334b47508d8eb5ec4f54f295490839d608734c75ade26e35c8ba9616e41c974d50b3d49d))
(br 103
(k 9 15 0x7b90a1ee7a88490f1ee1ea504a3394262878f710f22e4c446c87a765281368788b8f710f1ee408ab4f412321621d5b43ce32141362ae9e8e343c8b89e9ee5281c642a3608538d0f3950909335ca90f534c10709742cd33d416625e42c851071073dc10a9fa167a94624624638d5711b1ee43d5306b90946c7ba820e31ae8d86ba1e1667ba5e0b34b46b81c642a7a848718a327e7aa167294a20e08546ce310f0e346c859664c421e3dd071c69d838ca716620e11e718b32942cc42ce33950908791b4b4d72a4b7042a9e1ca28252a124fc24628c7d0d34c42ca2954f0a9505431452824bcb305494a2462be48d3f594294514a950421451ca94bce3059a8a2824bc5992a152529ae8d8538b31ae1ae3482ac850d7395410b313f50c35d1b4bc26e48cf52861ea5995a12328653829d43166a2859a1213f24c598a3a861432ad1b35ca945c4c45482622dc51aba55c69a769b8728a2a720aba129794a11b1ec4248ba5e5496608d8329262cd65039aae21296a5e549ae12e46c4f92f13514a9882cc9191b5944fa1271a1e24615721a9b9232864d88684f87aa829185693146cb3043451a1e9d84a8a546cd73dcaf)
(k 9 14 0x4e442c9c9d625a14a3954125e1d646c7a87a9092850704349ca662852f43ca3029541039a6697ae62ac1cc8d829472a5e99a2e25e8795e21a41c8591b09a8e54350f085a6a0ee528e511b2167a8c215e21e1d643d0b4d442c1dd0f10f2bce50eb22e25e8d8968979373ad0b3d47307aa0e21a4d50f4e49d0478ab13a5289e9191410eb4dd0b21e728254528419ca8d83188326687a7621625e53ca289514a23253ce546c26a2545284f48c8d61fce51a50f4b412a9e872a2e2660d61ca99a5e8795e13f1d68383954f14f27eb28a791914f4b55325e8d81cd2f29e4b44dceb42cf52a450484884826ead9331ec4cc9f2bd0f087a122127584ad093d4f7009551472a8295a2e0774dc958e513e878398af08590f1ee9590710e2bc850af2550912d27e09f424919ee0ad59446c84aa60a6aceb793908512a84a8210e1fc4794f08512a274568534a111e9b8524870e696a7e85a0e7a81669f88f42c09f4ad093dc42c25442d4512b4242568490b3d4a141ceb2dcd3)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch133 : ClosedState 0 238 (0x10000140006000000400000000000000000000, 0x104b3198410010010000000000000000000) :=
(br 84
(br 132
(br 101
(k 9 15 0x9992e2dc25c46cb742c42c46cb738c27c1c6a78af46c25c48c5fac62464da166382a628c71a9e24638c338a98e325d570e307192355c23c98a82a796e8d825c25cb746c25c5ba7e8599e15e10629a9197e33c2fc578cf59433c514bf42c27c48c7195e1230af38c5713e5f8918e3059aca27c858ce67aae11b276679330e519e71842c832662ca27c6790b38cbf09314628a4ac9f13f09b29e4ad4542cc525c1ec23c59aca2664f84c54f12b5150b2dc38c8d92303589318a27271aca27c584a6871a8a85a7e0c54fc4c53d0c50c542d454acc743c2fc394af09e99a43cc712b0c750c224a58a7a7ead844887a7ea284f4a192b17c6695612e2464e4af12331c52c91a362720e52fc8312648d0f15c50c52c9cae619a43ca591b14f48c31c57a869f8d212e2464f448ce52bc4f4c714b0b34ac91a1e3daca2ae4cc53c5b8c715e2fc48ca589ea3667ae60bf266ad846d3d5844cd4d09c98e1432ad1b5944cd4522446c9194d14556c23c62a9e9fa820cf27e28a9992e16e33c5fa360cd50cc713f29a11e2cd3d12b0b35954543d0b45c0fa9f8cf09d9c6067a8a57c91aa65051b21e5b84ac91a1e46cbf09312d0e35147d0970e327d6731c504a989314621e4f89683ea8a6385151b33cc541c256b284ad653d42862cc50ca5a2e27687aca20e96ae227250450c878b39434ad650a18f5584b2a7a3488b89fa0e16e2bd2b2acf7)
(br 122
(k 7 11 0x2ccaf03e96e27d0714f14f2dc5789f3dc38c2dc71a3612346c5b85b9c6858988a6a7a23625c5ba1697856ca7afa27a59497899a16b388d96e8b82dceb23614d46d2341cbf090a3612146c85885a5aa18859361435949e898936958bf14327211b25eb38a992f2dd4d14f25a9ea0e13d27e8d858c8f0974b50b38cc7)
(k 9 16 0xe32dc166958879c67b88388389fa1613f5944fd0b46ce317616143c43c9b08ba8207343d574f4719666788d839a1e21e4384bceb12b43cb70a59762ce2dd1b08da462ce398b311e87a2e20e27a3951b16e0cf46ce308da7e534236b2a8a097ace23c8309d2cc71a7a2462cc7199e27e53438d3d3950f55cbf0f711b21e3dccf1760b329e4ad0f14541c29e8b90f10f41ccf3142428d94309b4ac55c9e88d92b5f507053d1b23c42c7b936668314a793615313662a5628a83a1e23642c29e8d8a789b50d0713143ce331c93020cb743c2824bcb714527d07021e5b906959071c67b83dc4f5072dccd14f1662ae25d2b14104fa5612b5c5415150731426c43cb305ba367184bca0976282514c541ccf4ec08f13627d3f31c16e9f84d83f91e6399e1c614310213e4b9c6638638970972dc25ce32fc2cc25cbf18e2dd2f42c1466284794f0cf0d253cc526c33cb313f13f4bc998a789f13f5952313d27e8597e12312359448c9f2165f81ec51ace14724c8f31ce343c1c65d843ce331cf708f1210a1ae2a2848c9796e4184ec9192f2dc952ec43c5044e4a6a1e9197e21e051a829f9c614f13e504e350c33d2331c27e43c9310f14728ccf315074b427aa1846d3d0f750ccd0f70f750c7282253d31c66a560793344f4cf2cc089166ab84496e67823c5ba7e059aca5053f33d1b06691e08daae6784798eb2833c8927d0f12d12331c669ee71855c4b933166978eb0b294148c2cd3d0aba4611e999ca8b845c978d64c49983d89caca9183d92f2cc59c98845d2f2cd3d09596627e919333950f072a7e1414fd1b04b84390a23d6543ce32fcaf)))
(br 139
(k 9 16 0x11b11b2c648c4797e0f719ea1846ccf48ccb0bf15e32c29e8d8638bf0b318a87a56b2818e4985fa1e95a5e0bf2bc658a58638814ac18e958bf1968d815e5599e0cb46cc750d6505faae24c2fcaf11b26665a821432663585fa3624c2fcaf4bc89063a86057a86659162dc2cc6291b43c56cab8af11b15b4cccb50441d2f4fc2866384b91b2fc6786798a17e2042cc838a497e8d90a18e4984cc9718e18e2dc678bf46c24c9989596612e31c6798a8799685a8a13318e478c505049790b50c9b14308951c53d1b23c31c26ccf3143dcb324c26e47812ab991b1e4b32bc3dc5787b91b09b4fc4e49f8f7236878448348894f4af08927ea28a188f18aa7aca0f727e46d6518a11e3154f099a7ea2a8228a2dc43cc742ccb33442c53c50c418cf58d6510b4d408b3353f0c543c43cbb04799a2968798e09f99e628bb14b0a5a7e6698ea085046698e0c518eb9a1e978628bb10f31d0b24c27e359430b346c2dca1872a66143112558bf46d4109311e46d2f2bc22c1669fa1e50c4fc72a9616619ea1a3608b4fca58a2a6627e51420d4f46d41041a3629e87a16659ae09095e658c70af14946c728b31232962e62cc91a36b397e15e2366b891872a964fc8d97e16311b1eea18be6385f84b95e0973947ba960f750c9188b4fc2fc3dcaf04495e558a19ae8d9961234fc4fc22c6ba7a8d89e91b1ecb759412e4cc4cd1b2fc35c5b98e978978b308d96e6581fcd72ec065a36a18be2dcc70c713f2664b85257d27a2dc998b346cbf42cf5)
(br 153
(k 7 11 0x48ceb0598e32dc5043ac524a79ea9797e0bf53c4b47a8cb4642bc51c5153f32d4107a9120f52251905f91e25d4f4bcd746c0eb1ea978758f54dcbf0e526a28a96822cc51764983f8a789f2fcf51966ba16057a326686b85b92d46c8c872919504cb3dc2fc668a793b0cb0cb3144b0e3196518e527c2da24cd70c514f1ee24cd74b42dc7b85b89335d3b54c3149d8cd12d276464a49ae9785b8cd062a9216e65a62093524968a294932cd742d0f)
(br 160
(k 8 14 0x15e17e729233ac32ca7865a7e7b8314bb09699e7b8a683ad3b06b86291665a7ea2a328387286b8cf4ec33c5f85b9ae9681ee5999e20e334514e331c930678f713b1ae3891e1ae334810cd28a0cf27e559ae449960cb1d6838659ee0bb4b4578a294f32cd70678c70cb41d450f74c44b4578cb35c5f05da0e0af32cf70af18a29e41c7b9966b85987b99628628c599ae28a8399e9d8678b30f718e958a2a0e19e41c7b99627620e968af08332cd72dc32c25e5b92d1962bccf38c7d143025c5ba9eab8a2a8e658e30e30af32cf70bb1963150712d13f31417629e6798a1065b8d216e578478a3a7e2dc578b9897296679966b9168d8758c51ca20e19eb282fcb73ac8504c4bb35c3347198e4985f82fc4ba7e8388d94535d2d0a293131c14638c9723627e9899e27e46d070a790746cd732d0b)
(k 9 15 0x23213f19e2bcd746c0d746c7f0658d70f554cb74fc54ccf07ba5a2a63153f0eb4849f41c1c65d8cb0cb20e6288388397616e65832c8393e1966798a9d8658e34c43dc1069d99609d8d63282dd3b19640857a36b2849aa66ba1e20e1263d4d70cf0cf35cc50d72dd0b0eb07a9068d8a9a1e42c1231ae25e71a362363dd0708542cb733c3dc2dc2dc678814b43d4f710b1ea8da0e16e3dc46d070af43ce30879062040832dcf546cd72ec33c35d0f10721e0d746d654ec35c838b495314687a5a6287b850cf541c1ee1466ba361ae25a7aa0eb38918968f541cb7042a920a335d2d15e8784bc968af097a9a4b4f546c46c968af43ce331c28e38c20cb794735c35cf70a311e25ccf46c2dc54d1b2468386b825c91a365ba161ae3149a86392d1ee2bc7b0890c71ae628f71c6b28628a324638c9f0971ae1ae5ba168799619e0cf46c11271a1e21e7b99613b41c42c3dd0733c11e918f7067a363dd0709d12323c2744fa62879960418fe33d6508354c3ac19ea9a368384ec8daca54d0f2166b96e057a1e7183d47b0cf0f52249f0f542d0708792608346c8790b2dcd72ec12e6590b06914709733ccb09342cd7042c6923c146499ae0a327c4b8b29ae65a1e19e3ac28cd712a2729d84f8cf4b41264f84f9ae33ccb41cc522d4f)))))
(br 80
(br 102
(br 132
(k 7 12 0x5d8af0979762bc8559441c7ba7a10f22e3dd3d018e718cb4f50f09798683a9a27a2ec42aca40883843ce30c341c8f04097630c47a7a4a829e12f18642d6950d1714341d4d031d0b45c83a7a9084bc196958c550458ca082bc63aaea194b5951704ad4b12b4ed6543c0af1ec65a562864ad2f169504176a78e3058cbb166428cb4ad653dd0d)
(k 9 15 0x11b1ae063976869ee06143c23c4bd0f12142cd70950b3434f74cc28e28e504cb14138d1b1211c64dd0b065a7e23c578484c542cd70af10e0bb4dd0d3dc0c74fc4faae24223642c2469ea425d89190b24262a9e83916086823d3748ceb14125e8d81262152f58c75a16638524909124f425431c8da42859ae12b4bc27a4ac2ec579c62cd2f5c44a84485d8c753c27c9787b16521465a5615e27c9982ed4f2764c52f38d0d3dc15638cbb1432466284bc25490a16b184852353c42ceb31d0729c11b2165698e0a29964f84a95e11e11b42ccb25c4ac2b4e331d0f0bb063a1e3c827aa78eb4848b1450a718ea783152123c31d0f46d0730c0b346c7ba1e0d21e4af2822561ae498a692150c9986b8f72cd2f08111b27e9090d42c43c4591b0972bcc3057a8627a87859857d2f50c9190b4fc20419635c59a7ea4a364e56504594e35c35c7706b8c71e49b063a1e46d2b31420e6388f15a11620e538598bb11621a53aca3d855d0d09c8d2b2a822ca25431d0d24210d22446c86a5641ca74bc29c4844bd0d10a2b4c742c23c0d62ecc72b4c358c0ee4f4af1071ae5d8c509313d48c48c8791b13d5b446cd71ec0931e54921a34aca10d50c9193f0612d2b28c550458c58c4851b0bb3dc93286978236538d72ec4848698a858538ad0af32c2ec8113661a9e15f21e3d8a18b34bc12f50cc7166858c310714125e30d2b10f1574bd6b136b881ae4593f1eeb486387b96630c790598c31e5570c332c8111b0b33dc4792a11646c5790f031c8b27e18e43c6b93f20e8d8c20638af32c568d21ec7959450c9986b966978308538af1962b47930d4951517))
(br 99
(br 132
(k 8 14 0x1dc3989c8bb5149e8a28aa20e5045152b2722565dad601a44fa1ea79961ee29e2369ea1e7184984989713d0704bd1b246a794e27e4e456c16e30aca9e8858b7087a1665a8a95b0a22e256758958cb1e420e38c9596e0ab10b256878552dd3d1cc0a730c26c838839c65b8cb0a710b30c554f438c658f24b871830d3d13d41c41ce32dcbb2043d43d5410a793d50c46c9193d0c33d48f29c1451eaa089e89ea8653a9a838a691b21614114313e61a9a8390f38c262b48f50b75152b2542169688394f11720e0c345c85ad2a1a9a23645c85883832d1742d4d4f5210959d612f143594a0a567b84bc9b12353c25c5d8b4a9aa1812e2ed435949c8b2a8295a2e13632c7192b43d0d)
(k 9 14 0x2162362368383ac6b93e85aae12d1071ae1c697a363dcbb0878e60e6a98b295313e9188d90d38cb704fa1e07b8cb0bb35d5346c1a448c9f43d6d07196546c8389f55c8b53c14335c3dc4b9d61ae41cc50cb1ae41c24d2b09538d4546c25675a1a1760bb22d6907a92a4346142d4108684f89594326e86a467589187593e4bc1c632d311d6869ee1d68386b8f51632423d41843c8f55946928214f24c52c5d8f538d2f46c25eb18718cb4c458c719ea0bb4bc478cb35c11eaf84792648ceb42ca7043ccb0ab296a1a8a29613f41d4335c24c35c83a867a841c4ac838e62364984d4610f2a1a8a13f50c50d1b35c14e9f8f72d21e4f51a409f996254935140cb52c9313950cd706117112ab49eaa0858c83849a562c64fc7b8af292a1a8a0bb24cd70850c21e4909ea9782c687a5614958d0709590758c4389b50c52c6284591b2ecd716311b24c4d45da867aa168b85d88784b8bb41d2d09790f29e4ba362bc27c43c4f93613e09f38c838d743c931071ae21e7192e3c89190f20e21e7188788590f24683a5a1d643c43c29d2f42c1ea538e346c9710b10721e3588d891a0e216879c645843c7514e38caf23c13e3c838c7922c1d442ce30c24795a11721e46c751360eb1e45791b4ac2ec53ca28f20eb09742c484bb4bc2ed234b42ed1b41c12e8d90b11b41ce32dcc3))
(br 93
(br 66
(k 8 12 0x1171174ac538879c62161667b827ca488142d07071a6687843c448f65041668d8f70b32bd2f10f42d1751414e8d90711b053a5e86853a427b84cc9f43d3b096a0e14e7b9d6057a7a7b84f8b8a8213e85a0e2168b8838f7484f50eb2160af4bd1712b25e7b82dc4f8e68381ed0711720e5387b90f1394bc43c97a7a0b34bc85a8a95b0a1ee43ce31171532162cc71a1e41c13e43c29d2f594f720412f45c83a9a4f5210256b2a5e8b852c52d654ad0f04ad2f594f743509)
(k 9 15 0x7b8d75bc3d5071ec30c43c8591b20e6b88d9073d4b70a790b35c11629cf53dc11b21645a9e23642ca70d725a46cc341c46c3f830cb72bd1712b14f186838d70b70af1ee9583dd4f186838e615e30ce343d810718a71865b8a68f535c3d4f704acc34bc22c9691b35d0b06b8e322c1026b98687829e50ca711b12f3dc5790b4ad450a72166183f8af3d42bc3d51b35d175a42369787aa2e13d3d429c619d683842c8391620e9689783d47d53d1b35c11645c538d753c2dc539174bcf748425625cf70f725e53887853a2e1c629e4bca741c29c25c57a5628a4f5071c67b8f613b2822a69e88591704ba5e7b89790b43d454ac718a08958c32caa288d8a7a464bd4d41cb742422e1ae618e210b29c8b8c32dc42c13e838f71ae2b48b06ba165386ba2e0af45c1ae2b45ba9e27d0704f8b741c718d743cc36043dc29c53c979ae3dd1b02dca71866ba16186878a28d712b14e35cc345d69061a1e25e30d1710f1ee1ee75a1a9c84b9171450c312d27c7141c4b45a54512f434389ee22e3dc5049e87b90f51485a5638c204256a294d255072dd0915441c7b82162dca745c1c6538398e32dd0712b14e2861ea4851b41c25ce33dc46cd753c2dc085a924854f14b45d1b35c5048588491b1c63d8918e32dd071fc30c848a710941c2369588d94e21230d071c65b825d1b35c42445d7111712b424950d72720d753c84a5a90898852d2b4242129592e0ee2247187b29d0d3dd2f0619c62562128396e29e45c25e86a121c64b8b73dc26630d2d2363dcd743c61))
(k 7 14 0x11645c4844847d22e29e54ca2a125b99622e05992b1cc9c84253948c11e5392e8b85984253912e71a1e61848c4fc8d859a8a35c61486a12b28b894921aa084ac9730d170458e353c9989186baca8b82dc8925638c38d0d4244e44b9868788488b91b25638d690a2a2e4253d3dccb2bc15e10b23c2129785b8a720456c3a84bd2d2368588491b29c8f25d0730c2728386b8478a7096a5e2424798625e23d0941c97314eb))))
(br 68
(br 93
(k 9 16 0x41c41d410bf20e33441cf545c38c1ea2bd2b45c7b87aa0e8487588ba6a12f3ac8b8f710943c3dce50849ee4ec45c9796e22e4ec84a1e3ba561ea25e45d3309aa6e9194e14546c40828d4552424c9194521e9a87aa4283843d1b13b20443d350f7394e31f422e568b70a722e418e308d9571648510b21e085a36a7a0e2c64cd175244dc858831c614e4288d88791711741d45524cd01cc9197e8d8e31173950911b1ee29e5045144aa1283a761172129588497e4cc3dc8791710f2363950948c46c46c849ee29e4cc84a1e7195e22e0a095e8b84f9ee9588b8919ee5382bcf738c0fe33c7310928c4f44a93548d073d5670334af45c45c15e4bd3d424919ee14f1ea8b8679ee41842c7598e19a25e428af93724657a2e090a5e9d8af3dca708d9093dce306699e14f29c29253a824bc22ccf1392124fa7613e33c28c31ccf5249090a18e22e4eccf24c4247b8a798e2124f831c8b1ee679ea83a8622e26648c5f8e343c7b84ad0f09f2820729c653a5e7ba7605398e33d0b21e25629d170950a74bcf733416e33c5f8930bf2bd170a5aca13e1ec4cd2f2fc71a1e071a5657897a767ba1217e2567b9d6868538a4a824cc2746393b0418bf2742fcc71dc5789089d18e7aa9e13a48429d3b1410a4956998ee2bd2f057a1a13b48450453a1a9784bd3b15e0af53cf546cf704bd211492423d51b53c29e58c7aa92a0a0e07b24c1dc33c3d926a98498a30838f62dc8b53c2749d8518a4a3621a57a5e99a1e09d20c4342dd4f4cc0f62dd6307b16e8d92108b14e4e85394131c504998eea48868a098e4982dc9d14b31c16e1fd4f46cf542c1331dc5584998e1635944cd210ee408b19330308cf58d650ee8da92093236a19332bc5944cd412161435941fd0b46cf545cd7)
(br 102
(k 8 14 0x12308da9e71845c24c71a36a492123c53c7588599613e4a851517041c8f58c75a3623667a920cb42d2150c46c29248517216498a191b216659ae08589b9ee4992310b38d572928685053b14332c4ec9e820e9dace276a1a8a4a86790721e14e33c63a2e19e29e29d0721e45d455249095a10f35c19638c678a4899a426ba36133434f722c50c4dd0d13335c48452486aca21aa09168b825e35c9513312619e71a924851b14921a4845055f090a8628299a6e1214f467a468b84aca19331c6869ee5389e88daca0a74f49512f22e908286b292345c4ac71a1e14e38cf7435092bc216a08919412168b8838cb42432c46c7b94e42420e4253b08390648ccb2044ec5792a11b2668ba92b388b90909199640857d1b22e22e87a92075a762bc65a469091e14922c2369988d91645c771172bc41c85841a3643ccb35c099a6e8591626642d170eb1ee53810e95a1e3dd09434b7)
(br 99
(k 9 16 0x8790b11b2167a8839d635c10d4ac979ee10a878a492146c38c91891ace434b70eb1ee2a628c919430af32c718d746c1c6b3871a1a35d0f1431ea1ea246b396e83916a788d84ac59d0742d450f720e42cd70b710210746d491232163dd0d3ac1372dd0b3d5410a19492428d8498e33dc41c15e29e2bd6738c5954346c58c296a193685a8a23642c23c9303e88f46c23d0b38cf514308ca864bc8d9ee26e126a5a166b88d886a8242c256868d724c0ee4f49090d2144f4af48ceb29c2464e5430bf19e3950d10f1390ab2162f85782149cabe52c55aca29685916a1a8a085ab29a84991e07510b22c85065956a5a867a87a87a94b0cb4e54308796927a21672a9621e9c9266ba2e14d21aa18478bf21e9e87a9530f721641d4303ace52bc50c7299691ade1ca16e32c42c25640a0e7a87b90f2bd670af8bf21e35891a4217e7291e0f722ea0a1a398a288b90f13d41d6513a1ee1968788792323d850af1ea107515432543ac0cb15eb2a868b9ca0e524c4bc4e8e52bd0d4e509)
(k 8 13 0x43c43c43d3b10b21e3ba6625e41c2a64ed4f12f4cd0f28c42c4e84cd731563b9d60a7a365184e88d946759ea2bc15e4cd0f22e9c841c718fa4248688390b1ee7a88b92312323653843c8ba726b843509072a129f84248546c21a84a1e7195e678878eb10d21423653885a2e35c14e5b9d6a484cd17059d1759497a360e638c1c6ab91e2ca5350d43c75835d1b1d643c9d39459448c71875a1a5384cd2f1d62662464cd3945c3942ca4bce52149ca1e13943ce3424af2fc35c41c9986ba3627e28aaf8ab3dc2120ee6ba168796e1171175251b10b43c2428d885a1e8497e13f2666b884a0e282424f715a518678848a18a4a82424cf13335d1b0e305b91e1f46ba9e4cc55c5ba128783d9413dc48c3d4a18429390f54d5235941eab79390f55254145caf1171ee0cf1eea195a023c71aae2ca8b89d43d092fc2664250f11921e7b89183d48493948d6545caf394cb))))
(br 122
(k 8 14 0x11b28c1ee20e20e7b85053f2128596e5188b8718a314114e4253f42c7b9ca678678418e32dc35c28242cb74fc4f93a20e11e33cf728c45c7b813153d1b22e7b95a22e13d2168ba3615346c8b9ee5b9ca6585184ba362562cceb0cb09729c5b85b8a187f10b23c1e49084792f4254b04848f53c23d4325629e23ccb46c9739517025e72a9612153c6584cc8c94b53d2f25d1b14b0cb25c52c4b9ca859ae13e1ae8d897847a365184e88d92112f13ea189091b2124792e75a0e618504f7038cb753c045ac625ea7a9625ce329c1aea78978958e320e2866ba9e4b9868d838ca707194e2964fc6150412d5bc4b49714952d2f097a5a46d0730d0b0a58a5956a18a188591e25650d1b14313d1ca6ba9661a2e25e45c618a791711705192e83986a1845c839866ba4210b20eb393109587592b41cb7095a1645c23d0730c2567b91720e55ade14345c4ac13e61a868386192d22e4fd0b13f46c97424c7)
(br 101
(k 9 15 0x22e0cf54d0904eca7212a0a6638c20ca98e32822425053322e25614527e83aa64cc4cce3424b70a716e31431507025cc346cd71ee10941c7b8998a790941c41cf754c1ae8b8f70c541d412169f825d0727c35c53c8489f0999175141a42cd454241494cd1735d0b2dc27c12e35d330d745d0b3140fa1094349b08b90626d4525c27c4d8610e628a26c972dc20c4d8b713b23657c20c4d87b45d4b12e6b9868793a27e41c7b8838cf1ee568878849ee598838a389f084a9a42c9714b35d0f30ca307b9532828d818a83a82858a7a1e13f59485a2e0f75048585a44fa9e87a6229e41c8590f22e6b82dd3f21e1ee41c8b883a461234c50f5bc22ea18a310b20e43ce325d0931c22e42d431c608499e13f504d746c5046b8a0a128b85053322e7b95618e21e21e7ba7621e9895a085a2e3dc1ae85a1e4e89888b90f424c709090d3dc87850485a2e43d0921422e4248308da127192e5b812e47a9e42c22c48450d4f10b14f52c8d88da124848f25d170a307189d52c9f05153121a4e96e16e28c4cc5189d52cd706129a09b5146b93a12b5146ba1629a42ce325d0f30ce506ba363dc1533154f41c4fc858308c52166b822d1b3dd4114121643c434f74cc3dc1668788b0638d71ac628628d29f84790f0874fc6b94f0b35151b0b33dd65062a7e46c3154f28aa0853d1b0c712e9f90f42d1703c91b24262899847a365b851825cc546d0710b2c60c525d1b43cc310b0c30c32165b8c745c186b3a0e09f0b321ab290b2dc27c4b89e96e61a1e17108f21a3496e08392b4f53f2acf7424cd)
(br 150
(k 8 15 0x97838d0943c4bc53d1b28609ea86538594a0a9e43c978c29d8a08a73ac13e43d3b09ea763ad2f053427d412556748c13eb096550d0941c20e50ca792f46c87841c71a9e1c641d4116528253c4f8a18e34bca74ec20ea08a73ac29c4bc8796638c28a9d89da4613e27697a8683a127b82dc4ba1e28a8389b90f12141cbb1073acc50a790746c5050b21e08d907504a307ba1a72841d4f0b3a0ea09769d8518bb424cf0a0a1629e8788789d116838859070a7a3642d4329c1072ecb711611648ca73ac43c838146a1a0e4b87b8879c625e28291871a86839768498e1c616638d0b0a78e346c38c50c71a169798e0c712e4d8b305d98e71a1e0b723643ca31d621e2129198e2861f46283e875a4212f3ad0b1a423642c908fa27627646c858ea38c8f18a3b92e09f4bc9184e853c9790f2dc612423e831d2f13ea183b921314bb41cc3)
(br 157
(k 8 13 0xa304352f4cc51a1e14604b9c68d884a1e3dce533c41c8784b9d662818a6ba363dc236a7a0e0f714f1ee6ba36a0853cd70b716625e6ba1e16e434f74cc1660b321a95a1e083136959ee27e8396e8499a1ee41c41c7b86ba5e33d1b13343c41c35c8388d9eea78504f720e1ee35d1b4bc29e6b8f714141ccf06ba9e4cd0f18419e12f53cd70389ae38c29c773dd1b21eb4812e979ae1ae75835c86a9e7ba421d633c25e5ba1e25e46c27d4541c25e53848c9f1211435152f051a9e5150f4ac27a4aca1a8a838a789f38cf7424bb0e312b3ac09092e518b711ea7853c97176979ae0bb1d6a28514bb09f11e75a1229e23d1b41c16e31507051a5e2dcd70b711e12e09b274b74ac2ed070970973942dcbb35c6943cc3)
(br 164
(k 8 13 0x254bb0638d719e8d99a11e35d3d05390731c66866acaa284bc2dc6ba1e20e759860fa186a2845c61a8a4a8a286191e14f30cd74f4c713d1632364a97615a254cd18414e618c50c30d72dceb038d0b29c35d17035d1721eb189d0ad42cc331c30c5685b98a668f222e41c10722e6198e09d2dcbb35c45ccd06b98e1ae434b73ad2110f1d60c328c2166198e21e0b34bc61a2e668f218620e42c8798e05b9ae8590722e5d887816687aca5042dcc345ccd58c43c45c5b827ca7a8a16e434d743cbb10f31c25e35d0b22e43cc527410f1ae6293a29e14b12e6b98651838cc30d70c353d4b31c16621e959075149888b9ae10751431ca2a6231443c5b9aea79760d74cc41c2ecd71668b8959170e331c8398666a363b841c5388b9665d8838a722e63850cc73ac41ca088d85994543d33033cac96697856886ac60ad33d430a099e59aca0a5a8621e59aca0cf2cd2f5151733485)
(k 9 14 0x3941c6728b342429c45cb30a73ac1c69e84bcf72cd092ec29c47853823c4d8a722d1750c2162869194e7598e0638f720e5691608f2460f71766385599ea195a095a362168796e23627e46d4133c564a28b73dcb345c10b33c26c9e8b745c4fc86a1e14b27e9590d3dcb3424cd08d90f5bca588785b8e621ea598a22e4cc7586289090b08f45ce530c97038d1b216a08a704787192e8d8958d742c23d0730c186107534b28759ca91ade08f30c97424c709f19e1ec5683146ba1645cb71c622e8784dd0b0cf48c7190f1840b735d1b0eb0a7a8230cd742c8b88ba1eb482dcd7484bb11b0d71ee9989985b8cf12b3dcb345c46c46c8598e11e2365ba2e13e23d0730c27a878f711708f41cc311b21e5ba1266872853843d172cc7597628614e5050b22e08594ea19d66385d8216638f720e4593312b20e107136638cf50c50c4852323d172b44cc3dc1ee878f628aa08678f74bc33d0b45c1ee0e35650f4f446c4fc86a1e0fe4bcf7595092cccd21557)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch157 : ClosedState 0 238 (0x10000140006000000000000000000000000000, 0x104b3198410010410000000000000000000) :=
(br 64
(br 98
(br 117
(k 8 11 0x21a4844ec55c99a1a4852304585d94eac8a4a623350b0c323246c2cc9ba1697853853a322329189589594f12b1ca2a53f29d1b09b14e4bc29c98a6e8598e14231c1429f899a5e558b70a914f284a7014953d2f274bb09d04e976a496e12f262334932a42dc16e9980ee4e976a78de22c176286b4a9e53942859ae1362c61424ed532dc13a5b854d452a5410b709d2ec54ca91f4334ae88ca822a64ec9696e15627e2845053b35ca922c5045044fd0b5a415642842d4f25c5b4a295249842c9711b28227e29e9ba16429a653829e4b8509765389684b8bb284b730d07)
(br 107
(k 9 15 0x4bc22ccf2a498853847952a791905d8b72747752433413a979760ab0a791e5d8971f423c679161162eca72a53b0a0a7e53c29c28e9f8a999e4581fca384b99e458a753c9986788ca8e53c63ca38cf4fd412a4cb053a7e4bc3b82826584c5692a65d916083286b494e090a5e5d986a79420cd029c29ccf22d3f16d28a334c7594a908cac622c7297619a13a5d853c4dada3345146692608b4fc8d99e54a920a794e63813f23663a9e348a0a8a5482365494953cbb14f13618e558bb334a10c719a14319e9f933173282514a7a361652829f91b31ca932d171330cb30c2a6a7897a6614232cc31cc0e64e9ca33429e262186a7a36508978ab93b30c4cc6196e4e976022d3f27665aba13b23c39458c7291665a9e1968b824ccf17632c4eca28cd5740cb3947d0bb13f28a4ec7299645a9e19629649a2eb28508932ba14224d4f13b4cd5305b4a29268ba5e54a1e0cb25c0c353c65a1e23607d196a78c3266878e60a2a1e659ca334b7021a266a78eeab816ea78eea493a2622623b8574490b2a8a4c466ad24854f284bb0cb0a72a629e728a10c723629e4cc8ba1e65a8a09f22c8b853c8b28458c8d9966689790f1412ba50843c9b14509991646c8f53d49099a1e65a6254a1618e33432c21e658e6334b7043c932764e8a1917069169514c3284bb13f21e21eab863a2e14151445ccd284067916a994146c54d0f4ec23613e54c8b57412e3e84f95322d4f13f0679168da8245ccb2a507)
(k 9 14 0x959ca5b86789b89b93e33c8b0cb25ca909706784593e54a1e8386785753731c1ca5b8a7933091a9e1ca9991e28e31ccb2a50f4c429e14295976050a565da1611b2dc2dce51a614232c698e525c0a14acb7046c6989d216a7921284a72ed170958cb25c25c2844ba562cc26c4ac7312e6581cc4b9967296e0b74acbb43c0e687828a8796e4b84b9a609f55c9d92d13b1694b49d0ab86953c5a53b06d13a10b5f4a692a12b43c85ad2a29425da0e61808f32ca9116638a78b333c32c26eae85b8a9504c719e8584d8b30b314f2a4cb0ab1663b85589589b14f32ca931c1dcb709b09b2465b831c9b2a434cb333d1712b09f34c26e13b574999171869592a5b816e9da6625e28a85a2e30cb308d99611e18e65a9e12e99824cc709718e6584d99e8b952878a18d3065a7ea98cf05b8bb10f0cf46ca94ec65826cb709d91e558a1033d1b4ec6595245aba1692425084588da7632cb708791b4ec31c4f99654a9e15655c176a78a18d3514a11968b85088791b2dcc341ccd)))
(br 102
(br 122
(k 9 14 0x8588d90941c236849560a6a1242cd7013f5852325ea6a127b83c9091ae2826784ad2f145212a09ee8b96613f1a618e34ca6a8230d0b053d2f20e61a360974fc638f70b31868da2e2b20919ee598d720ea6a125b88b87b907236848c308b9093dcb328408f1ae8da2e22e2a6849ee19621645cd704fcc596359497a2e117246478a9a7e27a97a127b96623641c8589f131075a0e3dc20c7b92346c8f10b0859168d9ae20e27e858a6a363dc7d53c0d714946c4fcf7184236918b34f5650d716697859a168b89896507baca9e81eeb0a7e23648d4d1f5092dc27e8387b87b8e31f51b046c9323c508b184fd6525e42c9335c0c2b28ad8f74bc85846c7ba9e35d3d50d1714701966baca9e84fd650508d75953d1b41ee9f8a793f25ea68fab9846d471654fca68a18e35fc594a6aa610b594a6a7aafa1263952014671a9e047a5e7198663810638cc713132d4f1454ccf746c071a5e28a9fa821c66198e14626e1c6638d3504cf42c2424f831c8d8d31ee478a10a319ea18b294522d4f04ad45143484c71a6286284524a291e8d98683845861865861a0e20e478b32dd1b0c314209b18429e4789b33d4331c0b34bd49059a920a596697a5618e07925e4d99ea1aca514f745cad)
(br 162
(k 8 13 0x35c8786ba2e49835d1731c29e6b90b20e43c35c216a198e8b99620e282678459ee20e8584793109f1ee9988d8d330d0f06191e26649846c6999e3dd490f732d172b445c20e9d88390f11b21e42cd732cb70cf08b186838459ee0f75243dccb45c30c1864face14953c30d0723c98a1e05ba1e65a16568ca12f45c3dc3dd172cc26687917031c69a168ba0e5d83dc83aba19e85827c7ba6687842d5910b574a487b9968b8638cf1ee1168382cccf03c91683a1643c23c2eca108f24c176678af94b156638f750c33cd304d96e136678f72cd17594ad21433c27a15a2cca6a62aeaa626697835d310f74ad410bb18e176839861ee1073dcbb16e0f72ec5ba9e11e2627b8bb16e2cd330598f225617683a3625641cd330d0f034cbb28453ca085b986aba1612b20e50c30c8f2b45b85693d2562567b96611b1ee9788d8d330d4945c95)
(k 9 13 0x2360d72ec598c343c19e5687b9668b843cd742430c1ee5da9e3ac2824fd5d16621e41d4d424a114122e30c9e88bab22860c71a64291ea787b8a1841cd31433dc8f2b422e698f7284bb0cf1ae26645cf710f22eac8eb11713f09f4f50f08f0fe27c4bc4f50f24c509ee849662361a68b869a1e08f48c69850497a2e27a849664296eab8a084ad0f30c4ac38ca78f71ae8d88d827cbb42461a0e0bb1663994f0b73dc2dc5d8b327c53c9598687aba16e1ae3dd411070d343cc310704bd412ecf70839862cd0f4253d0eb1091761a62568496e25661a1e10f4245b9ee86a7610946c8b8849ee21e0a335c23c6ba1e9d845d0f10f22e7b829e41a3643cd732cb70cf0cb1071ee33ce30d6b387b8e30c341c8783dc9345c8f061a0e0cb3dc67a2ea195a28620e45832d070b325e879860c714f3dccb45c75063a2e1ee8487189722e09f424f72cc3dc2d28391608f20ea7a2e12e45c1a6a6a0e2c625e599ee8497610750c43c8f043c8da0e31ce31ee50842cc71ee15b1e50722c176638cf0cf42d4110f1432928d8599070c732d3f0cf11e2842b64dccf1ee59842cc70bb18e34ccf1eea1ac6067a861ee599361262cca19231ee47ab209b50c25ea185d8cf48c8f0bb2854f45cad21565)))
(br 86
(k 9 14 0x32c13e4bc33c63a16a2851427d5d32ce54c410f565070aca0e6988785a55941cbb087a0e21e41cd30792b2638ea047847a9e83847a1e69823ca1a9e638a7823d0721e9d97618e2ec45c8390f27441c879a6ac863816e69a7687a624a84bcc70a192b31d0b05385b90b23cbb0b734c63a2e08f12a29e8d94625a09d5249692a6380f2b183ca16ae9a612d142a7885a5e27645c53d1b08d92d57d0b1a64797683820e4797634c638698959072ec650638d3176348932550f51426242cbb13121623642d2d31c32d170cb2ce23c4ec65a62879ca618023c61504274a75bd071073dcb705b88d88b3951708d94608f5bcd341cc3042c61a365b88d84f91b2a451a0e29e4cc292594a9143395173dccb0a08a728c6999e0a7464186a1a0e04b4f72a54f054aca08f26271a5e53811e71a5e61a3614b0989c65494e25a2965b4b284bc28d0759c98a8a30a822de14e38d4b0979435bd0730d0b08318616550452cc328409b33c564a084daca514e552c42c7b94f10e26ca950d1731cf5)
(br 84
(br 122
(k 8 13 0x84a7e8390b09d14d13a8489ba167584585194e0e520d17145153146a68a78a74647d0979664ea362ca54c998a793f4248584f51b0f60a58fa4b84f4a19ae14e2dc6b8fa8daca27e4cc14f20c5996e8da168b827c858a990b46cb704f885a365b9ae838a691714b2a684899895a1245cb30594a9a36a7895a1245cb73dccb04bc95a327b8508509d650c6ba0e0fe0a358cab9ee28e25a534f712d242718fa8d84ac4bc95a327b907057cf758c758d7071ace284988519aea781c61c6518faa78519ae97a361c62c626c758499aeb5a16538a288d90b23c1f4a105087d59453c23cf7136978a2a16a1817c50aca27e11e8d8a71423e89790b274d745c4f4a2838d43051a7a514a113f28a6baca09fada9e94513f1172169e835d175156557c1c64bd0b20e968a18b08b0abe9f8b2a8a20e42c9795f53442c83a5a3e89e9452be21641d2d147075a5e42d455f49d424c7)
(k 9 15 0x1635048c9371412c6b6822c518fa87822d1b11b1ee878932ec42c28245d1b21eb69966b85d9d61ae28646d171ee22e25a24cf710b22e43cd72ed090838f70a731ceb0a712f21e3dc10eb089b1c6236136878f74f5652cc4ec42c878f712f41d2d12b19e43c53c29d2b0b34f5170a18e323c21c7594e2ccf7594bb10b21e41c54cf710b22e0732dd0f0b305999e4aca1a2e43cf7594cb4248508798e08516e8b88b8b743c2820a758d2f4ec13ea185c5434bd2d41c13b41cbb10f22e10b21e9e90a5999e21641c87850d0721e9698e14f33c33d0b046d5f296b284d94f256a088d8c742d1716509fa5a85a1e15f54c2dc63a82839968484bcb70bb41c878232a092f12f29e8589790b41c4250f2ec4244bd0b22e2324250f31c9314221253c53c998a5a12a98a789fa32a086391b133236a0a2e2122cc32a1e0a7a3623684aa618e46d4141c23645c8798e21e32a16659ae0d709d212839761092166b850ca7214c73ad4502ca29d3b46ce30a79191f45384bc7d43cd70cf22e1ee75833c4ea3604f52f4250b22e499ae5d8098a7e2627ba828d8a0a2e21611e1564ea3627a59485a1e5b9ae098a8233cd714319e14346cd745c1c68d8b2853d1b266a0853d1b26685a2e2622623989894f2563ea1e05593a8d89990b43cd72dd0932ce5))
(br 80
(br 122
(k 8 13 0x8d8eb42473084a0e51842c8513d14153c504a2a5609f4acf7424d32dc13a8d84b89d3ac0b725d2f45c4bc53c52d2f2748b90b35c2425184e90934c246518e614e1e490823cd30b29454aceb4249741cc303ea9e0d74bca709730c4ac9e846d2f2ac4f46196e1863ca2e26e41c4b87d22e1d625ca594e1410f2978a2a0e45cc342c29e29c8b88b90713a6188bada9ea4225622e5582752b20e5b845c41c7ba5655827e5050b1d627a514515413dd2b1c62823ac27ea09454ad072dc730594978c346c4ad0b29c20e38d2b2dc97424c7)
(k 9 15 0x18e6b8eb07930c06ba1e6194611b4bc878b49ae3acc71f420e6186589790f30ca30858792dc11e8390f30cd30858b725c1ae538c31b425629d3f1435a47931d090638bb3ac13e7b87ba1e10f1ee958a0a0e1073aca72dc29a8390f1462ca7b99611721e38cb70a092f2dd07029695a5eb29ee1654ac4bcb2a0e0b3594f73acbb4248510721e1763487d11715725a8390f0b497634843c9d1074b47d53c256878518b497683a760c343c31c3dcb4976348186a7a1e18e2ed071f4d705d8d221a3e9d61ee0a693a34cc343d3108793b2ec868618c70c2a0e5da5a0c71763f93f0bb1868782ae4ed0f30c7557443c5b814e9790b09e94f1ed0f14141cd72ec1c65b8a70a72ecc710710b20e97820e5b8d71ec69a1e618878b70eb16e6384b986ab887861897861ace5da0e96a9a8492a19631c45c8584bd1b216638398a32dc21e45d2f13d42c43c85887a76b497608594e63885827427553216a7a1e21e8391704f52f46c8594e5d92a6b85b85b8a094e63835cb704e9ae14e8397617613f2868394e63a16758638a79ae29a8386b90742c32d1709e93a5350f04ea1e17631c53cd71411ae8585da2e0a313a4b846c69a16274bb41d7d0958d343c1e55710b21e12e2ed074b54d254c30eb2ba2164b8b3069ade57441c698859964b96e13a6187b895a0e43c43c7b829d2b41d2f09790f35d0b0959ee25e505074ec3dc83a5a25e43c54c16cb1a5e42c5d4f4bb10f10b1d65b8838b29ee6585b85952b3dc25697a0e12f41c41c27ab2a567b9d65d90a09797625e61a0e16e2ec61a1e16e31c43cbb3dc34c6382d8a9853a5eb186ba1606b941256978b622e3dc838958a74bd6310f25a85ad25d8ba0d71dc1ae5b86b9692ed4f05398e12e6186192f1431434bd2d2ed075349542545))
(k 9 15 0x8687b9661ee434156a690d2dc599968485d90d0849ee599d61d614e2363ac55d0f35cb70d70a73ac25a4ba126388d90b22e22e87829c9f3ac1ae8782d297a0e10d4bcf70b4a5687a760a79434bcf70c294d4bd0721e96a125d86b84bcd705b92e2ed070d706b8970d72ecb71a50f4ec31c8783e85b88797634a0e21e0d283a1296835cbb24cc3254084a1e216a493b35cb7046d071ee21e27e43cf72cc3dca0887a165ba1228227c27e8d91721610922e85a1e598b735ccb0968cb4246b88d90b3ac45c32d092ac25a32d091313acb731c21e21e5b845ca7a92858ee24c1494bcd720e7589790f10f075a567b829c95a5e83a7621e3dc27c878a1a5e83a5a8497614e0b345c6b9070b343c9302dc97176838598a49ae87a7618e42c8785b8a707d2ed074b453c46d0b22e13e83835cb30d72dd0f32c11720e43c612dc41c35d0f4ec31c8590f10921e2cea6a0e96893254c35141ae5d835c698852dc21a7588d90b35cbb55c0a321a879ae1d635c3acf72ec29e6b85b85ba5610d2dcd743cc34ec42442cd70a09ae45c35cf72ac45c7b90f11712313e42d0f42442c1cc55a36216879ae5b88591706b9092624f43e84b9365ba1e619967283dc50453a0e1461668d8eb09fa0e42c7591b1ccd72dc3dc4f842c8b9ae0d74249f9ee59813e8390b4fc45c53c9ea1254c45c84a168d88b89ea1212b42541083a12a989f9667b96e65846c4bd0b59c46c85a6222e46c46ca335c3dc29c97a362821ae97a2e0cb25d092ac21621283ace0cb425312dcc70b314609725659a3604ba56599d62360b726c53a1663829d4f25e25ea5832cb316e859ae1414bc6b8cb04ba5e5988d85992e5ba2e18e27c4bcd705852d1f4a7035c6f0eb4bd6f05852d1f4972dd0730cf5))))))
(br 58
(br 96
(br 114
(k 6 9 0x21e11e8b87b90f4ec07d43ca310f0399268b95e6b83dcab03dd5d464af3ac31c8b90f0b716645c2cd0f2166b87b859a36126859d621e4bc43cc32bc95)
(br 98
(k 6 12 0xb7027d075753b0838d728c599261d621e41d094b442c87809f1cc4ba9e85a6616e31d1705ba164cceb043d311dc18e5744a92123c658ae89515d484d753c45c8784fd5d31d2b069a5a5944fc4ad3b57507424a1)
(k 9 14 0x97859845caf2323e841c87a7621e57ab2618578598af1f4d70579191f4eb07b9d635c5782666b94285835cc30c325d0f4c445c839230839422bd3f1074ec284578b09661172163dd7321e6b87b90f38d4d07b96638c42c7b9ae12e87a7a0d742c8789ea0e96a1222e43c30d0716e1ae0eb212599ee4984f90f10f1ee4981868796eab87b9a69d8598f704f50922eaba5e0e343cc32bccd0d71d620e668518af0eb10721e6688590f0a346cd75254f0cd085a6e156839d614641c0cd22c9f42cd757413723c668d72bd170ab08b91b1cc6695e22e05591e9ea0e20e20e9e9aeaea1229e43c8b82247d1490891f51735c1492247d3ac21e45c23d0710f35c41c23cc71ae85852d0b1072968d90f5246930c1cc286b682d9631669eade22e3dc30cd752c53c9587b88d90b20e6b86b82cc859ae8b88b9ee06bad6b4a0e36a7aaea125084bc50cf746c8788791614211eaca2e2162b2057ab242c8f31d1713d27622e31d4b29287813e23c691b41a49daba1595754941cc314310f23c45827c4794943c0ee47a0e61841c7b91e15e0af4dd5d14b0f71a655a92ac8a186191ea7a2e6695ab284ecf713343c15d48c771232869ea2e0c715e15e2cc65ab253d17031ce32842b45092b16632d6f0cb1c62624f87198ea58658e309d0999c650a9e13a4ac598cb4ec4ac65895aae52d3125d0f12321e11715748cc709696e2b44843494269838d2343d4f04b8a7a5a87a768398629e29e4ccf7030cc7284196ae94326657a2e0c728445c9984e8a119661ade1860cb30d3b2664b81ed4f26630c45c6196626645c61942a5a1e10f2dc32cb311721e0974cc30c4ba1ea7830d0f4c4a142cd713714f3dc4b50712d10724d0b3ad35)))
(br 80
(br 122
(k 8 12 0x2360e67584251b28c4248b95e09f42441c85895907424b734c15e8d85189742c254a989794f5c490852d2f28c14f5c51b42cd709792e46c1cc4b95e8b84bc8d94614627a4e9d609d53c51c9e9430a3216a791e69a0e6186184bca73dc25a4f46996e29c4acc341c25e20e38c7d2dc4bca714f0d725ea589730d1b0499ae3ac2964b52f08da7a50d0730d0b13d13d484156368a5a6ab2890a5e13f2dd0b0790b693527aa793a29625d1b15e26cc345c1ee42c9d11b22e42c9c830d4327e4e56507b90728d3d1074b46d09fa0e4e423641c8b98642d3d08d90b29c11b30d0734d4d25422e4fd6d1074b446c8b84f88b90730d694f521424c7)
(br 98
(k 7 11 0x1310a794e11b2165398e6b812e12e98a9e6b84791b41c13632c95826d4f35d6d0958f246d3143c14728647828c8f53d0734cc310b26618e35c1a634a0e1ae2864dc63a0e8594e0d341cc33ac29e6b842d2b1ae1364acc343c2864e52d0c359454c3d887986aea0e10b35c18647855946839d614e43c156ae828d2d50c2553941cd310719623642cd710b3ac3ac8b8959432728395613610f53c8699641c0f22555d15d4843ad0d4acb731d09)
(k 9 15 0x21641c16e849a60a735c434859d605baba958839a610b5744b94e8498e0b734c43c858f227418e968af13a3e887a621c641c9e8518c71a61cc45c8692ea686b91720e12b5ad0f5750930c0a70538d28b87d31c2468b9960a790f21a7b9969d95e0fa43c57828646d172bccb0af11b2165398e6b86982dc7d10d2165398e75835d0f10f2bc2dc57895a1e69846c6116f1e49c98e11b41c43caf10b12b45c38d0f0b711e11e85a0e22e25a83896a1e16e8da9e35c216839d6638236a4943216a784d92b43c43c42d4f1d6839a63485785198e5242bd0d1f4c30f71961ee08f2bc698839466185585391e1865198e3685b86588b90730c43c9f98ead8638638d70d34ecb753c41c6587b9a615f2469f98e9582bcc30618b32bccb0b71866986583496e16e3086d31d3d57406189750cc714334d170af186276698c743c2dc1432bd2b32c639ee86a12b287b8d30f708796e63a6222e13343c4f51732c3dc1f50f034a7a8b93131caf107216262878a3099a2e57857887a1615e8b99621e42c2bd170a5a2e42ca731cd710b02b48f31c4acd315e0478b758c35c4793a63855d232e65785b9a6a7a2e09093a2469698e18e24642c8f2b612d2e69090b1a4d341c19638c6b8638d326d3d0b70b731d2b0e34342ba9e8ae8f22e2c08519ae27a16e4acc71a619638caf1a431c10e2dcd728c578faa782dc83a562924e825cae9394acaf0b70b74acd34ec2561e4c709b274574af4c50f30d35)))
(k 7 10 0xb293528610f22e9a91e1969d841c8b14e22e22ea188ba6a6583dc9a91b53c23ca704b94b50d1731cf508b14e1268b832c7952421a35c9313b2b41ae4353b2dc1ee4f82dd174bcaf2542bc22c5391713d42428cd72dc3dc8391710722eb294912a20e45c38d6d484ad3d4cd)))
(br 96
(br 114
(k 7 11 0xd705d93e1ee559d61233ac29257499a1a7b90f08f21a1266ba2e5787b808317ea79165b9ae13325e3ac1f462893196a79ae85862827d4f2669889989193312b38c7d2bc32c3141064596e24d4f2666ba1e1451f4314578cb35d172a4266879170f721e143515172bc23642cc722e08f5bc31c38c8f52d0f30cad)
(br 98
(k 8 15 0xd7087a5a32d0908d9ae14921a5b9d61ae0da83a123988488b956a582dd0f22e12b4ed071073ac4ec53c5f85fa1629e879175241532928da9e4252d35cbb06b86b9d68585d841c9f29266a1e1d686806f24d0b35d330859d610e13726c262524ae8aba664fa9e859ae43c19a1233355d55c69a0e4580cd53d4935d1709b11e21635c4ec9689d93f594a2a0e39827cd752c43c6b90733446c859171172166b85946d19a83aba14b19a87a1a8494208b43c26687a6209f43c2365589f41ccd08b0a9a9e1164cc9343c17e4594f14f24c334292a795d4c422d3318e4fa162920bb21e31d6524d1735c35c12f11e499ae85824d0b41ceb043c9335c5f9070ab0d71330c748d0f27c4b13b091a0e5584ccd720e4fafe13628e4ac9f14f25632c256509d642c26c95a1e63853d0b09343cd700d718e499969f93b57427d4541d53424a9)
(br 154
(k 9 14 0x1070a789f484869ee0918d323c5085ba1aa793343c18e8582844984e96e1a61f47b13e26e85a9e87a6210d3dc0e32a438cbb53c3dc4fa668785b82ed231dc2853d0772caa2a2e5789d84fa66434286a7a0e09d2ec4ec989520a913a1f4930a595724d3b04995225a5daa6a793343c14b2ae17e98a6e13152d0f22c50c14245a9613a2a4509760a121c284b712687a9e0a10a91424f8b753c87a6685832c50cc7284284878aeaca4989982850f2668596e15e274508f68b9ae26e28635cf71230a5a667ba1a25a83835c8393e12d2dc5d93a0d720ea4952859d604ba1e35c4ec96a0e47841c9718e29e48c86822d4f21a4ba1e4d8ab8a493b25a4ad0f04f5571a647a0e21611e8384ec9691e879ae5d835d1712b10b15e31ce31ae87817687863a16a2a0e22e18e8388395709718e95a1e3e8a7835c870c709b55c8f45c51490a0e28a8793a5082845144e91e11e57a2e18e11e18e958cb5bc38c4f84d92b1c663a9608722e38c8f2ed0f085853d5748c8f02ed4f48cd309d89ea4634c8f08f2ed0f0719452845148f31d072b4c3)
(k 8 14 0x2bd4f22e13e2ac57a1223642c9b857a2e10927c558cb41c2bcd757442c838578cd43c8ba920eb2dc5587590f22e57a1a2b42dc11e668eb3dc29e459ae1d635d0b0668459aea7a1e19a35d1711709e9967b88b8658e33dcab0bf09743c52c759ae3dc9f424a9065a123ac578212838d623c9d0c32b41074ec8f13322e42461942368618eb0176839865689991711720e6194236ae20f746c12b0ca5589f425070838d35951721622e3dc8394226620e668c3061a0e858508b290b33420e479868b95aae8978cd0ab13a284eb050a0e6181422b49693d41cc3069a0e75a16085a9e16e3dd334c426638cbb2bc668568a125a61a1e19a30d1752412f2fc63a3625e31d0b0e309892619a71a9e19a9984ac9b0c732c5f8a78cb38d0943c196668eb0a993e4bd0941c196848838cb3351705b88497e8d83acb742c25c4249993e2dd0f05b89f33442ceb09f425070af45c652a545))))
(br 84
(br 122
(br 99
(k 8 14 0xa385095a2564bd193dc1424e8f725a2864b8a195a838153176478a12625b9060873dd43107142196669261ae38ca282ec7b16e2d271a5a3ea362162364189f0a7a3627ce30f720e29e14211e669d68d865a164994e16e1ae1423354313d2ca28ebea567b85154f03e84399ab2a7e0b7126a78959d6978d746c50c4ac9e9434bc0fa19666aca4b53f42c4e45f54527a27a96a0e8484f5091ee2b61565f8a11aeb185f88f1092363dc8712b2ac20e8d92b2dc8317d11e35c2364794211e1966b99a49826c8f08f53c23ccd0a10a11f43dc1067b90e56824c8f19635ccd5940d625c9309b3dd2f09b1ae32d0b50d17)
(k 9 17 0x10954c54c8b41c1cc29c0fea791612f46453d2d1f44a9068d8236a790941c859d61d642c48c9b92b047ac6246a78871232dca745c2dc23c20ca996ea78b28a7a368b845ca7a3624c45c9b827a41a36a796e859ae084a8646c53d2323c55c29c8ba922462465388711b24c4248b91b2464d4b753c24c91a7ac48a1853a464249f08713e2e6a292d15a14328a4f54f2468da168382dca710723648c8b87191720e84abe14341c4248d9c61c6538539071c65b8d753c46483854c54d431bc6ba3620e38c9194e14348d0914f2868b91e20e12338ca70e3071a46a1a124f9ee5d823d1b11b41c14911923648d6d2ca4794e7b825629d0b13d41d3f12b10b41c29e4fc8b35c20e35c8324653a3610710b2366ba9e29ceb08ca3608346c9194e21229d2b09c93d425073dcb7334045906a789fa125b90b06b95610b4fc06b59453d0b20c53d2346cb745c084aa642cb74fc1ae55822c84aa622e29d0b2dd1b41c29c45c8495610941c2a638d4f46c46d172dcf732c4fc4dceb15310948c116a7856aca5b825d33097424538e31562125ba5e156116424b735d1b1230539160cb25ce327c48cb709992e2dc1c69894e978a78a72669b846d4f2124ccd742c42c8d8d70832465389789e9d627a8d923425070bb1160e626648c8f42452c998bb39425c45891ace23d1b11b08da964fd2321c4cc23c6ba365584bc85a7e0fe0cb20e3588f1ae4192346cb745cbf))
(br 117
(k 8 14 0x9992a4d44649d90b39451410723c6ba764a99a24642c2dd2f09a93a42424ce535c4ec13723c5390a25426eae9ca8c84789590a255093dc29c5149093a3dc254a2a128397615713a29c8391608b21229d652dc41c4a93511b39446c8592f0a741d4510b4c54909ba465797e19a2365782ba7b90b2365147d09f12653848c7d2dc850f72462321268da9e12653850a124a88390b4d4c704393722c46c85a9227e48c50453a1625633453a3625629e26c4fc4bc934aca1424c711917e084aca9f92f2ac4dc2aea785091e4bc9342cd709327214e8d89d89342442c22c53a3612613b2ac63aa684aba0848a724d412164bd4541cc5)
(br 132
(br 114
(k 8 12 0x5799e05b9965f8ab8bf0b732c1f45f9c66784f4ab16e6ba360e313f32ccf05d98a236659ae85817646c91aca5f835cc524c11e35cbb19e08f48cbf2bc14527a4e95e24c50c2bca18a5a7aa0857a56558458932466789193d2565b9968b835c7199e19e27c11e35c98a9e4ac9e96e6589e833c71a7e19e38d3d59427e38c872bc26633d1712314f38c9f13d29e5b9965f82fc46c9da9e4ad651650ab91e53c958d724c33d3b067aae45c6b996ae827d4f2564ec126ab91732d453150f)
(br 98
(k 8 13 0xd7053a2e43c2829f90b21e6bac2049a5e27e8798e95885855a2e43cbf087926126ab8478a74ec43ccb41c1ae858638508cb2ad1713314718e91a1e2589d87305954145d4305fa2e43c17643d3b41d230d720e4f8638d709594232d1712341cab5fc53c958cb21613328653d0b35c29e4d8a392b27c2849684984fc8f53c9b09c90e24d2b31c29e9681364792f56ca79266ba1e2ae32c27632c8b0cb46c24c4fa1e1421266598eae8af94125e46c87823ca119663a8a83aa60658a59ae49865a46458c7165091aca9f89fa5a31d0b20e14e2465f9070a7a0e9d86b99608b18e5388b99629e839268d84284b5232fc12f56c989266b84f86b92665848d392765150743ccf)
(k 9 16 0x1c628638d3d23c15e8b8718a711e7b87b917097a1645c4f50f24cd72ec42c878918e32bcbf04b8d743c126558558d74f5170ab3dccb06b97621e5f829d1b21643c24c22d2345c7b8d732ccf09ea0e27a5f85b85ba1e21e8399607194e8d89f8cb42c16e65a1e2368399e0b743c216478a745c29e478a192329c29d2b10f38cf70458b71c6858558b705bace918e346c9784fc8dae627eb189fa468b89f87f091a2e5d8439c68788591708f43c10e879c69e97e23613d2bc2dd1b45c55c8b8b743c45c879ee65842cbb13615e5388b85ba1e3dc2dc8b94f27a8d99615b21646c87ac60b74fc4fd0b22e43d232fc29e16eb3a7e42c4fd1b0bf43ce333d6521435c5f8c705f8d72161ae2fc95a2e17e83a820c71aea990b43c276838a08cd14131d2b3dc10f4ac8397631c2bcbf48d950859172822a642c55cd743c11e2bd4121e7bac206690f24cc710f1ee2fc8388f1ae5daba9e843c7b8b09411414f5072ec43c28291a0e42cbf0858a1a0ea095327a63a5a4a85b90b12b1c62565ba1e2ca4f495a2e16e2824bd3b04fa864ec50d2f4b50705ba3643c7189f90b16345c1fc5da1e21e71aca2da5953d1331c65784bc85a1e41d2d2fc093286b2899a8242d1709722e09f2fc5baca12e45c5ba1687857d530aea7e2568da828399620e43c26c479c621e578978e31431c68384fd7943d2d0a0a162868b8a994141c24c4f895a16879961c643c508af07b0e321e4bd0b20e9692a6385f82dd4f32c2fc49a2e039ac65f8499968785f92d19685854d0f2368389e9310c719613e5fa1e18e838968cb42ce333d45)))
(br 107
(k 9 15 0x4bc1967b84b88f33c1f420ca709e8cf53c9f9165ba3608b2ec6785748d8cf22cb743c27a5b94f42c16e5785786788f46ccb45c31c5f827a41d413dcab0ab09f95720e4597e2bccf10705f88b1764193353cb70a105ba9e57a2e10611e31c9319e2dc97a1e2ae27a5052d19a4c44c45f855d1b1764ccb753d0b2542ec638638559967b85f8a70639262dd4f45c2fc638838aea764c46588b98e4984585d9064cc0831769d9164cd532dd0f05ba1e0932ec4cc2750f2dd4f14b02dc8b53d0f4c50b4d431c6781ccbf22c23ca70b28cb1f42769f91655832d3f25a0cb2ad1b41c0fa22d5313b2a620e29e574b2996458a9a664980cb1949309354c8b33d0f10710f25e498cf0aea662ec24d0f236a7853ca1196236a484f9330cb58c8daba98a160c713641ca11651072846595621e4cc32d3f0b193931c32ca1a7e4cc42d0f5fc930cb13f21e4999e8b98a17632c29e5d8a097e12f3dc4bc8c98a2fc23ccb2ac53c53cab91612d196a7865a764c54133c4c49989782ec8f12aa78de12d53c8c8fa0652ae2ca4f496a82a79165ba3604cccb24cc503295722ccf0a991b0cb4ec8b08b13a0831f56512d54d4f2665ba1e1362ec5b84989b93323643cb714931443c43cb732d4f42c29e6285f8cf16e16ea795e19e2dccb45ce5)
(k 9 15 0x879ee13304390733c8b43cc513719633c4bc9f98e26a3941ca998cb2fc63848c7d12322c9998a87a6226a19e9d9310e314e25e5f85396513125429ca18931c6a298e13124c91827eb2a9e5054314512e214cb0950cb22c24ca738ccf46c0a70c74ac950cb3951908512a8d838c6786788532d1b4ec989ee2461c619e19e65a7628a4d42fc659ca989161c631c5f80e65bac61ca918e332d4f0e31960e332ce54cd0f0cb19e0bf0fa23c32d435a42fc2fc8f4f428653846d2332ccf214126638bf19e4a8242a189fa469ea6a08f2fc33ccb3944ac4ac394bf1cc31c679261ca9985389793d31c29ccf0558cf594cb50d4545caf048ca194e14e7199e15625632c5396e33c919ee42c14f19e5b8fa8782c65694f23c27a24c6795e5388d8f715e08f2bd3d29e65a2e0f733c23cc71422561ee538e32bc3dc638a10a71c657a9e21e14114e6795a0a746c4bd0f11b1ee8396e9d92a0af196638538a493f38ccf2160638af50c8f0c71432565794e15627e5048592665a2e0af09331d2b13338c2bc23c9313e65a1e18e09f9c64f9968380af50ca71c66790b14743c23c12633caf29c4fc859968b85388791b2765b842c9713f27ccb41c650a493b4bc33c9da7e2864ac5042bd2f29d1705ba5638d0f0638cf54c97a0e42c9551414e63822c8c8934fc22ccf08c92b58c53c515194fc6798e8b89d8cb18e838047a2e4998e33d6301968b9266389993e33d3f43c10b116a792b12341ca7095855a0e8b853c9329cc714f06392648c48d4329c29d0733d1b314cd)))))
(br 80
(br 122
(k 9 18 0xf72422363ac29c12b25507424d32dc3ac14e4b85399a8b853d1b35c1434849694527a3351b0970a753c46c9194314713a24c5390b53c8f34c23c2424e96e75a0e61853d1b13941c4e466890a9e35d2f09510b1b49c8cd23c42c6693e16512a4851b21661812125e959ee25612a9c8cd41d0907329624266a2e55846c7198622e9a89a88398626a8ba425684b81869589ca0e8493a27222e34c4ac8398638c9725418642d174d43dc4e43e8d341c29e8398625620e9ea1218646d17484b731c3ac4b463a162420c209693d2cab18da2556921225a4f5210952425b85a46d12a25a90986a785c41864792a29e9a8c212d4dc08b13aa589ea36a7ae211e53c955a484a166b82364984798625414b53c8b13a08b594858c35153518418e35c6d14525423c30d4f22c35c2dc538d753c30c30d0b2864793a14e4f453c61a561aea1a36b4830c8b0a714f23c624d70d730c9d13d46d2114512a1694f521425170b392b29c126b48498a28a2a624f5695c44aa9e25617128230850d7112ab4a9e8b8a2a1213e54c27d4311b22e4dc236478d724c274a996ea7a427b8505450a2aca0a7a165b85048f30c9514525a9a8c223613a618668a293a8b8b28a2a2e29e27a8b8b29868d8da29e46c14330d0b11b45c8f13e4aad214e2ca4d4c34e451430c9d1452550906189ba5aa193926a25a35c425694f52141cbb)
(br 98
(k 8 14 0x11e84a0e6984ad0729e27c6b98e23642c42cd70698c75749ca0e758858859d6075a9e859ae0ee0f211631c8dafe1a63ba9e23634d2b45c0c30d34256528a36823c6d57416923c9593757430c69a8a4aa0e6684ad090c719a6b84bcd73ac31c31d0906b8ee4accd45c09531c69a120d3286849d614e45c25509335072ac2928d90f133186424868e64e43ac13a958659070790832463fa56ae895087a4686a126396e0b745c45c5b92b43c29e2d2b189d2164785053915d25aa7823d6313a9d858c4e90b5f54525507095a2e1a68784f84e52323634ca722e16323cc341ccd05b897986a78186a58a5a364e54f45c1dc4e54f1172dc11ea79868784c477030c8b0c346c4eb021162748d8459262dc254c35a54f42c43c8b846c87a9e4e4c341cd7063813aa78de29cd720e859d610722c2dc550d716e4e841aba22e43c6b94f1170b743d2b0276b48ba2754541c95424bb)
(k 9 17 0x5788589f11b216758ad15e63841ceb2ec424ae8638af09790742ceb524b715d05252f46c31d0b057557292a78b715a32d170b70d31e5075f4c30b707b90f22e5b89f2bc42c878af08793a2bccb02ad172165398e08916309352d4f45c0c24e49316e87855c9312d13a5b822d4f4850b2ecd702425da9e8586985d850cad31c42d451ae47813d23c9d2ec11eb189d31c2b45b9a6a784849ea9e514af45c12155c23c9d10b2429697622e14e242aba4614325685a8a63823ca191709091e91855d2342d4f34d070d720e38c9586b9071c64b4bb12b20e69814531c574a29a6568f23029e8aa879869a820e4b9a610f21641cd709192b43429d0b3ac0e320e4ba5a4f4aea1263834c6396e1cc11e5389588589d41c41ce32dc9730c43c55c96811e2bd5753d170ae92d53c55d3b41c8798613d29e858a793d43c45c87a0e6b835c8389d25a859d627a849760879ee424bb117087a9e0bb53c9ba0eae82bd4f1c68687ba7a4799a1764ec21e958e30bb41c34c9e8a4afaa782365da0e25687a7661829d4f09e98e11b53cbb45c2ec61a1e18631c292a797685845c61976839ae18e35c1a69b8c70b71766ba1618e2ec61a0e7584fc9c98e1074ec9c9760c74fd5d0538c0a566385392b14f42cae9769ea12c284b88b90f07b96e1c65a425687897a0ec28ba848425073acbb028653c43ce35e40d341d2d6145d4240ab16e83a120a741d0b3acc70879172bc41c23d1721e21e2d283a165d99a10941c5051709d20e1cc34c4ea9e8784ac71a5e16e8585254f1571a62dd0b41c11e29c69a9e16e95842c8f16e83a2ebe986a286380fa958e343cbb0578a9a1e42c8397611e43c8590731cd710b0d30c717647814ea792e2565d895a7257a2e18e2162749697610b53cd341c38c274958d70d341cb70af1a61a61065b8c20d32baa79454e4bb43cc34d495)))
(k 9 15 0xe64e53510939443a2e26a394f702144b9ca8489f43c4247a90707d3dc45c7a88b9ca6b9560eb27c12a4d4424e548c43c8b8e534caf0af12126a7a86b9965598e19624635c7593e1965597e1ee14125ea2a2e26628a8ba1e20e1335144a8e52bd0908490b4bc424f720e20e9d9d627a22e2a64cd0f053c878f6a4a169a88d9172164f442d35394d706d1071ae2d29ea4208f45c13e958a70a1a4222e7291e7b890a0e10b22e485432666bafa2163dc53c53a0e2428ba6a7a9760d72543ac849490eb2554510b22e11b35c95a122162c68ba921a635c95048ccb26e1a68391e22e6ba427a88787b886a2e5788390f10f1494cd0b35c4345250b13b484eb026eaca42838a7a1645cf54d4b70a713322e35814e67a363dc8ba8617629c4d42869ca8a394394c717e8b91e14114e6984e84ccf70a192e8b9ca6581a653a0e11b23c23ca73dc23c11e67ace0d612148c8f2dd172ec4648391b10b50423ca7025472ad24854345cc73d4ad0f50a18d729cbb1172bc4ec578b3a8a0d359c6b9ea5b843c33d17034d0b29c3588f57423653a92428a194525445c2ed4914325411b45d7d484f52b4cd))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch192 : ClosedState 0 238 (0x10000040006001000010000000000000000000, 0x105b3198410010000000000000000000000) :=
(br 114
(k 9 15 0xa789f3dc152628869ee8787b8b303490b2dce306287b8718a498a5ba6e858628e3099a1631471a6e878ae83147196e43c7ba928682dc4fa1e38c7b8ee4da4e22e16687831c9b09b2565b8a18b321a968878c724d0b10f0a4859a768d90b2dce330c5e40fe3ea922927b8969490999275250b12d157256a4a1e2924f98a09f21e5249b1ee21e42c8688590f21a4d88d90f21623643d3b31c8910b12743c22c9f08793607542c9d9126398a5a825a3988324a4ad1b14b24e8783e8b50ea26646c52c9ba4e27a8798a2a64cc46c97855c8318687a7a4352d42cb708798e09d98e87946095a5e5184794f149232a088ca5e5b85ba2e0b7146b2851a5e8798a1462cc25c638a312525659a1e07d2cc5aa320fa869ee3b8504958fa43425d0f10f1250c55250b2325487b966499ae09592d45c49d0d03ea5e8c854c99a6e26e96a165b8a1937046485a6e4acc52dc4344ac8688cab26296a6381a4b510d0c714621a464b71dcc509b0629365a886899a6e5b84bcb721a96a161022cca290d22e42c9335c45c4cc59a1a1431ae4dd0b0b54341669585986bad62b297a3226649d0d1dd490448558b71f50d4ec1ae8592b0558b31f50d09796628a958548b335d1924cf73ac145505270a2a5675827c978a183596626e7589b92735c7b56425e4ac5053335c2664dc979415741fca93ac1c635d411231c6aea4e3e8918a0a5628293a8a7b82ca3ea4e1ae48ceb044a761266b92715d3ac4ac9789593313353cd71510955753b15d3ac1c6b294949c7d3dd0d12b0eb2568683ad3724a50c869362861371a52314351448ceb23c4dc959432666b8868a794323c1cc254a935c9304da8604da8a3ac7d21a959ee8b8256599ee2a625611e2cc3eaa6a283e9867180fa3484948ca8ea29c65484cc919362666b81ac59a7a1868c90d38d2743caf)
(br 107
(br 98
(k 9 18 0x4dd4b24e31c20c24e51ca193322c4197e11e1165f89e98e8b89288f1532665f8c743c4f42fd250a59375656542ca9020d272fc23649cbf18e8b849cbf18e87822c9f10f15d24a7588da4e5f8c742c42c8785fa4e8696a1d6256a992714b2829e849c832668b820d571334ad0f08d90f20c29645a6654c46c87a7a2625048793749d0b085a6643c758a784c5332fd27434b711b0cd152838548c716e87a7611b21e21a8390910d0bf46c87a625a886849c99a1a7589994125e8d897a1e5b897899a4e2a6868999273bc2829384e8c753c50495a5e2667785f89394f25e1064ccbf4c4b504ad4b232a9892a822569796e8d84ccbf083066a829996e8b849cbf18e4c44cc49c66aa64bcb70a28cd1335b5531334bc54c97a5651a1ea4843d4923221e9884bd0f10d20e52ceb2dc46c838266a9899a5eb692b43ca34ec770ef20e14b0ee49c692128688791b21622e9b85491721e77854a0e1271a50d5e41462dcef0b716a8b853c5aaa62662d52f43c2fc9ea1643549149152435194b4424868282af92b1734bc7310d25d0710d08692ea9866884a5697a1e12542412531d3d45c1364949e84da564656513d09b09b5252b232a982052b4bd0f087aa64bc43d79232838494669d625e43c4192e11e4944ad0f31d0b2a49310f0930ea22d0b08b0f22d413d31c690eb0eb42d310398a358c4f4498eb12e85a123aaba12f28c1cc518eb2dc0ea3f94731c18e9394519a8b825c51a5e8783989e8d212b1754504dafe0eb53d5307593693a6285a920f602568398e858e620e93a8a16e31c87863a1698827c858e614627a858ea848cd254a1)
(br 123
(k 9 15 0xa4a6a08399a2754949418e448638938eb4349b04cd0d25c418869369d96a28a4944cd0d12b41c1fc978929de8d831c4ba568789784f92f41c12e3e8928eb4c50d1312da2a64bd2b43d3b12510f20e13631c2253b2923ad0d1a41d68d84bc6712a3ad0d07b09714697a1e989092d44bc0eb4c52f42416a26292a5e8689892525629686a1e24e4bc16a97a3616a8685a9250b54350f524b31dc4648692b07f41c51492a5e12e878a2886a6a28212e43d2b4947d1352244348792a08c885a624d84248790b26ccd13a9288490b254a910923224a8789790b12543c9d12512a869664987590b21241c4248f11b21213e24d0b31c43c53c9892742d350c70fa0da4d4cd0931073ac4f48391e216638ea92841c8490b1cc47884841c9342cc725409526a85a6242420c42c849366396a50849541095ad25054d0988cd5145a85a94d1bd730494778d6535330a91cc504979664b849ca095207d574a48ea12b23649d5d51427c4ad2f282928a49312d519099a924d4494a908f3350f08912b4c43ac25c87a56c7826643c953bc5145aa62a681d49721e59a1227616628d2b13b2a62a64ed270cd4d44ac9da4a25e4a8fa19a4945041cd2f19a4a926095574eb434af)
(br 133
(k 8 12 0x274548b74d414f54c7f16e16e3a85b88f1332fc9d49426620cbf07f26c31c54c93ab20bf21e9aa7a4496a0cd21e4d8478669369286688798e4a83a886a4a13a13a4ba1e21a759664989e90709516a86849d3514512a2d53d1351352d50714b28286af228a21e43483a6a2d5494b44f49588d8eb14931d0712712b20e0c343c27cc74f46913d4246d056c9721ea784b50749c4dc4f52721e98a6a0da33423c95831d431d64f8638eb41c754941d626aa4a6209f49c4587f0848e627cc74f412663a5607324ea28cd41c9512b083a4e061a4ea788ba1e9e8d20e63ac638638fe989092d4a1)
(k 9 16 0x7513b4d4b705ba2e41c4d50d049d3545c8790d20e6388390f21a9d96a09503ea0e1d44a90221e6382568798e9d9460a32049a821e3bd5728241886a66204952dc43c2362564350f07f41cc71a443c3ad2b20e20e3ad0d424b51dc45ca48848da20e24e879174d411720e638d2424b52842d4848aea1a24e2664d44aa1a12a12e93a12778a18bf09a8f64bd692821469583f93312e778a28b54651b12b2124fc8d893ac650c09516a3b8e633425e868ef49d3345c22c10d1f4638ef28c21a4b8869353bd3349c4d44a99a8795e28a08153c97a4a10214263a1224a2550d09286192a638494eb09524a6395221a5987589f89289531d3d2bd170810a4a6e15e2852b31c46415263a56a285f8988a493117e9598e0971f4988cd4353505199a18e2044d53702fd4521263a562123350d54c256a28890cd4352f14f12b166869864a84acc70a919a1523343346b5644f5095942cc2044baca54c61a9e0b352c2bccd4352543c23c25c2124a92558cc704255f4ac49475a1a12a4341252123ad2b57c731fc24a12a4954121a12d1cc61a7e31c75abe9782f88914231c9712b1862564ba1e5184d93524a2924a9528392609997e9a84f48391e2665fa4a10f4cc43c22cbf18e2dc892d421e5b9430ef09746c87a6611e61a761274347786389a97e2960e69996e17e262759668d825e4197e2dc24e3d89290d54c4944c4b51314352f2cd0f10941c56441c7d10f20ea285f88b9070bf077ab24c52743c754d41664b853c86a1e27d4b49443c20e43d5310f21a998d206946c87a625aa921de0b54c4928ef46c28d0703296e51427a93898a1a9a89896a87a763b84dc9e9de41c3ac998b54342d44d4ef13d45c3bc2d53d43c2a446d3541c2d50d5e411721e2ae838ea9a8b55252d10d02cd252a5170b30772a630c49486a5e4b8a943c2a50724c9d))))
(br 135
(br 102
(k 8 12 0x3e83e9314541128aa1a1de6287790738c4c48684ac4cd15434c54ec4dc719261ee3141312324f98a9d83147b936499520c520c6984a8f712b08f21a8384790d2a627c77454236958ef03487d54c1464d9274bc4f8ee62a9212b0c341d15077840a0e3e88391e4c4869ee21a27c4cd2f3153b2dc1f413630c8f1b411e498f74d430c42c71a9a1ee38c9390d4d495025c9f5244a89784b93e8698a508434f71312b612a8692630c254434931ee0fa27652498a1a8a93626a4944cc4d53b09524aad89289792a8692610d24c495333dc24c99849933435154dc28a4d4929ee46c12a9a9251532768aa1a958a484cd2721a9a92509ba6626649d0d4544d49289193323c869ee7784494912b5142ae938a4a1a9a8a2886a6a21a978939864a83bc6907d21aa9898a5e30c2ca4d47d21a95a4a0aba6e49423d4921ab283e88f1334355309b8fa23c2a53121a9788692730d1538caf)
(br 132
(k 7 11 0x928c507d0f72563bcb318a4a8a281f4af4944ecc52a43dc7189514726652d2516525a62a1a0754f4a29250b52041ac6292a29a5950d22424e9e82dd4b49441c9e92a20e38c5a8b298a869421ee42c51c638f70c328412ab8aae15257a8a12a434b50a792609f2a4af10b27e52d69171515250a90bf14227a9d93e054936638a112714b24e2a49b55c4f53b4bc2850b31531)
(br 97
(k 7 12 0x8c93112b42c24a4c45791e0c728425c63a6295829e639428392604ad4b31c4b94222a579c61c626642c4d8ef0a138d4b1070b51427192e2763bc71a2a4582bcb309d41c454ef04d49718e5084a8a1166579c693818ea592a0d24c4b50ef20e2da24e3e8779075253b25a13b4c53524a2d49d09da5615129224d3b41c77a2a14207d49caf38d0d)
(k 9 16 0x18a0fa16a4550d18a5ba0e0b554c434858c54b4bf06398a71831c2d50d28c2dc5f898877907434a32742047785b8b3146a989f31418a519c63b842cb509521a6294222a4345a8a110d11e0b5434c724c23c5085a89b8ef52c2d515434f7157095a92464a90a989f5251531421a21a5b8a931424c718f716e8a822c5fa6a434b509b854a8e2fc2d4c724c2a48a9c60e31265a94909a96a509ee3d87b831c3ba924ec5098a4f827a1dcc72d47b85a92b31451421aab96b314434b50498b31c6aba4aa5820cc51c609598a638f724ca90c71ee16638c3dc9355c4dc5aa768aa5e0f720c3dd330b538c2fc0f25a98e16a7b926092a921169a96a2926294285a62123166628e310b11518a418a2885a6a4545a8c554c2fc26e8a96e3bd330ef18e3145a9c61de15b2dc9989896628cc510d1662d4e31dd4908693720e62a7626e2a648c8585490d194524b2ada20eab98a96831d0b1c64d4868638e31651475b498a1a62942939361260932662cd4926a27624a2d533434f713528a5945155338c262928951253dc2564941ac59a924654512313f53c9a83dd254bd3138ca91331232322669b85a9354349b1191354342ca4d50d48cbf04dd331944cd4921a14648c99a6a77852491a6a26a2928696a10d56c918919331ac48c999deb284dc86aae28e3bca354c4344a94516a21a99a5e71a4e0d611731c4cce31f45992504f92a1c654a320518fa2cd2b09792a2a5191334353b13313338c2a69a94918e13352428d5338d371531de1c654838d33525190bf1de26e2665f8ef224524e34352709310d1ee3d84ac77a661ee5993e1ee24c518498f72cd2f12b24e1524352f38d31454af))))
(br 149
(br 87
(k 8 12 0x4bc48ca288699a21a84a2e2122124f816e3a8fa16a5090d574eb07d22e1d68d83a89509f495093bc05996a4ba5e31c4f5171d64984c52f0cd28a8b827d313bd1504fd0922a30cc708a98e0cd51c638a78cd262af88a97e97a361862628d8998c32628a84a844a4a849de71848d312821c69786690922a4344246691521a3f9360eb1ac54c97941276a18669171d68691212338cb3092ad216a9889a99a147574eb1250eb19a4c52f46425c668508b33ad170b50aea5e92a121530e328c7d15322e66931454751451253342d5311431664c5151230971dea185a89528498a122623348489884ba1212a66a863ad0d27cf7)
(k 9 14 0x2b625e27cc5126638ef13f13e4bc494a092f1431424f8ef41c544ae897a2a869ee1de0508952d50d0931352850b0ab93b4bc85a2a7ba6207f38c2850b020ca109896a284e346c38d0b31c14213a598b70a131d4f0b318e2dd4545c14321a63a7652431c31ca2a1650a0e22a7798618a42c10d18a3b96e8b850d490a34ec42c27cc52850709a8a0a4a22a9f83f931098a2a86a5e21a4f95622a12f41c86a765b826a4f92a509ee2360b73141f4a189998a8a845cc553c98a920f741d3b08d8f749427cc5284ef3342cc8687ba8a21a92845d0d16625e5b98a22e2fc2fc6b14510716e928fa12a6290d22451446c5749e9de62a6210b31c314638bf45c1f4a189287531486a0e12a494f70f712f41c1d49288398a5585f83dd4b12ea18c521a5a91210b31c2d4f74c493022462a7e28643462862a7e518498c514315d3145750d224c741c4fc699de2a6286978b2a1a2821f4494a294150c869124c4f74ec0f752c6689e8ea92824d25031c838ef1cc753155d0628f74bc85820e3bc733149f0ea4a82d431cc545c141314c741c7ba1a50a120fa16e8683bc732742625f8b315d21a4bcb73144c48688490d2ccf70c516625e5f86298e1310a3314b73bc2ccf70ef0fa25e6284bcb33dd1914341c0ee5b84bcf72cc28226d3316631c7798a8ba9218a424868628988c54248698e06296e849de0892dca1844a1a0cd2dcc541c14650c98a121462dc4fa1a7ba760b54343144648488b9072324c48498a434b531c232425310a796a8682752f10e599ee49863866831d091d5250869092dc4348498e5a8424495070a590d4944a89796a4198e49863827d4525431c6687521a9288484fa1a0d24c48498e5a9ee10922e41c8696e0731465b9de2a650426d2f31cc5284eb))
(br 79
(k 9 15 0x4d94317e63851d0d49c4946685785793512a938eb19a26a4e85093b0a351c146999230a328e9399a62a1a14722428e6993331410d4cca19122544ec50850a8e62a4e84848cc319a13328ea4a4e04ba6648c4c448d0d51d272bd153bc2622621523342545aa4ea19360cd48c989de13149cb32bc25e49c14349d374ec9b1371de668246938cd28613698a6e12748cef09196349cb32bd150a18a19de5785789b8ef14328e4d8d2938a18ef3ac1334dc77850a864d846449c9b50caf1431de75a620a195e4d8285371de4a99a86809193657a6224a25486942a182bc5092a27626299a4a77a127b85b8c71373dc1313140c72fcc550445462a6e4da4e16e618a189397e75893893a1a4dd2d03a9664dc30c9b81ccc526cc70eb0b526c9b8848eb2ccf72850b01fd2349c7b8eb07710b26c274859861272868a8549433dccd15324e24e8588591e50c49c66a1a75a9221a24e6282a645a7e24621a24662ac6938eb1ac30c4b8868c528c19a869d6a38a992328249c49c44a862463347590923c3ac848cd434f74ec30c848eb09b21a12e49cc31d685826d2721262a5a1ee10d3152718616a75862a8a1d60c724e8698a2863acf74241ee4a843543314cd28507)
(br 163
(k 9 14 0x41c435351072121362fd0d2d43bc3ad073143dc7790745410d2fceb01129195e4da2e3dc2fc4b4a312522a579de3d84c50919a3ac3ac38cf720e4989388a99a0cd494eb52410d314eb4b4434848eb12522a778938454ef22449a2e57a8208ca9229222a668eb4dc3343350d38cf7086a924b4ef096a123ad074bc41c454ef07795e2d4e330c3bc4bcf70929272fc4bce346c16a4947b24e8b82627ba6e2fc24624655a4e77a2a0f720e3bd250e30b741c7798a1273bc28d072620e31de41d5d4947d0939c63bcaf4243bc2924ed071ee5589b8ef20e4bcb711925e09e91e3bd174d423c77a2a5799a15e2fc31426262925424ef0629a61462ac2acef16e2fd5312d4bd073ac45c125424af05098e8d9c611e11e38c4649da2a5ba0e0af38c2dc57a2a779863a88b909262212454ef0cd21214275a0e0b745445cc50f724e4247596a86846c8b8a79d6638719ee24638c42446ceb2d4bf09694645c919de3d83dc284969467787b8ef48c42466a3629228424c50a1283aa60bf1c63bc4549b49c28a4a89890d2d427a8d886a2e3bcc542416e4948a9ee3bccd01525fa3645c838cd49431c18ea19073dc41c8697e5a88b94311b2fc45cef314eb50421a454f724e14210d2d4509ee3bc3bd570ef4b5090a4a0e24a454f70a13bccd1073ad2f14f0a790d31d1708f41c12a8d9071de7188483ad431c66387589d90925d072d43bc25c46cc738cb730c83)
(k 8 12 0x15727671871a160c542c5046192f14b142859c69385991945c03150b26d4925a93845c9325a848eb2fc3ac16a718424bf0c514271a4e8d89690910d0c521aa79d60c34352745cc70e305196e2fc2d41fd1512d142858868a138c9b49c22a22a9d96e668a190d05aa864348907192a16a86942848548b5052543142434b55042849d92d4bc34c5189697e859d60d323c254c708f42c11e11e6392a7188484349312f38cc72d40d324e96a160a131ce32dcc341c2845b8b3071a1a25e8388390d1422052704952f43413b38d2f45416a50a169893613609890d4bd152ac12f4ed072dccd0cd09512f216928b524c21a4fc5052f41d3b12512a434a142410d45c8593625e5984ed4125e14685a861361522d4c70a128d073acf7)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch206 : ClosedState 0 238 (0x10000040006001000000010000000000000000, 0x105b3198410010010000000000000000000) :=
(br 101
(br 107
(br 123
(k 8 12 0x9289590742426e9988392b425530869194c484a8210f13342c84ac246453c8790923213153c839195044f4a484ea6285a4a0fa4c48c90f092ab22564947d42ce52a40e64d826d0f10f13685a6621e20e12628d0f09b3356510f42d252b40a0a324ba6612525d0b12515312b505094fc514464868af89742d3312b21a46c27453c9742d2515328249c25c9fa5613325d0b4247f09d0f609312e99895a1212e92a168796610f24e59849cb327446c57d0b14f09da0e9f885a1e418a988c90d13121a84a8242d3304653f0fea9846531212a08a7895a1e859664b83f90f28cb5)
(k 9 15 0x7d141212a192e2b427ea989f94512a2d54128c256669451ca548b7854973059a1224e5a859986a585a8c325c7f05189292b2cc618fe296146a08c321c495474fc9d13f12e08f29e459ca153131504972d4c504594507d394a90ad27e0e55042ccc34cc639260c72d4594619414fc9d022c638459cab28a2927119395412a4c545c45c728b50459262d4274b31ec4cc5682324188c92b4cc651ca5481f472a9e2d44ed332125182b44ac8c9663a8548b315a335250a93949307524a24e1664b96a4e8494831250c71168b9262e249d3313d232728b531565025d2b57c52cad10d12e28a8b9662764cc2b45aa9621a9384354b07f49c4ac4acb525d5f12b15928a2cc5aa9649d17274c343c2824244247528c4a80faa784aa8223643d0928c254ad51406720c9707f21e5196a13e12b30d0f061a1e56892952498b789389756c28c28cb51fc11724a568349092d56515f54c4945bc4b9272d5411869f830d2727c12728c5aaca24e25cc343c9d1630c712e43c9309f8e624d530972d4c541c23649c4ad3358442425ccd224256a493151427453d31087933195614944ac8393d09592e13e638ab92b43d4913311731c4948b93343d7131421e95849c9998a09b3147d5841f48939446c27cc721e56818649484a563f88492527c24a53c0e2a7abe3f89594f25d3304a86192e3f86186192e4fa4e09d1fc0a0a4a3fa9e4ba3626612a2747f11b12b4cc2669598613d28a95a1228a53c9e92b4949743cb30c71271fc87849c7f21e4e84489998a24e41c7f08918a31c9986393313d20e938feaf8598c328649c49d3304249896650c7f46d4f09593d24e46cb313127a4acc312b21249d3343c972d50b))
(k 9 15 0x314ab3346186682d55f0b353d094ac216619ca0ad0b53951b0c545c2b472a160e545c15a3952742c9b09f071a362ba25c548b542c8ba568498e08f0c73154f266085a8a31418a4f9caa793310b0c527d254c4266718a313327c45cc749c2cc54854aae45c1c65a838cb51ec166959250b343565059a5627a928929274c50b25c4944d93e21638c146858e34ac26d2509f1250972d50b4c4c74244dc38ca284dd654944948b98a5486296611e1f48683e892a62858448849c651426285a4a1c642cc52a421245ca788491749d0b2cc970c5086aca51462a6608693111493044ace2cc98a1615262a4a2564344a885a4a8493e6685982754b02cd5742ccd0b32624344c50b49c9f0479252564c50b0e30e31f427a4e90b11b109534859c698871a1a5a88689f1192568b84253d1174ac9d04253d1c493a165992e61a1e13f2b4334848c327c2d46184f861a1e84827cc319a858878b538c2d410f27d253348484f98635ace1272d41bca307199a30c3344fd094ac14638d0904ec9d2d4c343c9704fd2b21e8498e3e88484f94613e93830cb543d0d12709193e25627e4f9566698a83828cb50a3098a825aa8e2b42ace514710d10b4c52b1432625684cc8f21a26621692a6287846486a4e0955048689992543d313949b12b045d492a50f15a15a3a8878ad25445c83845d0f2cc45cad5144ac292b290b43c256a09562562168796609b5948595a9299a14121c4350708f42c2d454c2d46928242c7f0a2a8216a52ca0a864c425cb353c13b20e3889dac2b285994516aa085985a8b35a42d54142d3f4ac0972d47b09e90d1c409d494a916607d1664b96ab0aca16a2cc2d4518b34ac28a99a4a24a5153142d0f424f7))
(br 150
(k 9 17 0x15a718c541c12a4e8c543c1c65d8838ef51441cb51ca1561de4e821e5aa0e4f8e531441c7788b8b543c27cc51072ec718ee18a18aa3841cc527c568628718718a98de62a9e1233151743c53c8b88b90d26e858879c6729369388690710f28608c8fa5189f15a8384f9de5d84d8838ef2b4e313d1de03ea1eb0a0e0b391741c27c519de5d871a1e8c8ea0d346451c38c49a1e10f41c77851a325d8fa4a8478ef20e52441c8788b90f14f21e8384f90f3bcbb465450b30a491950c43d0d09f0b713e25d470ad1268793a13e49d0b41c14b24e4a98e25ce32d445c878a1a1643431c2b44da2e43d1911914314342c8c98e43ce3394c305aa0e18e41c45c868c53bd470ef20e4f84dc1174649b314b705a98a2169b845cc5464c739426e5b828cb714518aa091704a93e61a0e16e49c868a084a9868382dc9d45cef2eceb0ef1c61de41c9f07790721a4a8b521612a2cc5a9c68787794509e90d3bc28aa08d341c952ec21e3bc23c86a0e5d8778152478b34f48690743ce31070bb4f47509f12743c43cb304349f41c43c8b9070ee779764a8598e314721e38d072d471107086a2e2e22863aa0e20e1d4ef2ec21a3bc8397613b41c7543c3bc30d0725449c8b84fa0e0970e349d0743cb558509)
(br 73
(br 107
(br 135
(k 8 13 0x22e30c7110d4c4454628d228a0e2b2a12054c890f63ea9e19a2322be95aa623297a6608719a23c3ea922a64bd07494262a289590d12b49425c4acbb41d6542445452c5d91523c4349530ca30951ca12a3956f0a3092919256b294f30d4b08728a1123dc9524a5d88b89891930d1512b22a45c5248aa4a6695a14f1312127b81fc959364e8cd054d5953c6695a9284ac8c90b25e9982b4cd494525174544c428cad39441ca7933085a9e5952513d10b51466a2e394c52a41869e83e8cd4ac0c35852b42430c97a320c34c42ca8b8c34654507ba164bc45c8497622e424cd2545646684fd6125e8480ad2a4cd061895a1643a12b0861a62ab82a55707ba8a3352b5252510b25e159594978b28959ee85a4a0acaca42d4945c434c3454b3)
(k 9 14 0x334454a08fe22a27a6292531c4ccad0c32ca25619a8a84250d504454c34ccb306285495a478449194bc152478a59334bd492ec53c1462a4e55049989f92f4942cc4fa1a13d12a4c54504fa9692a120a092f494256b28bf93d11ea092f314314e52a41d49292b2820a2a56a4a5e59a2e7582ae7584d93a3352504d93a262224cd4547289284f4eb45c12e4f91624a7298a0729524f84f84f9169995a22a4943354f22e14b4f44cd2b25c4bc494a9131334eb2cc1663f862849449472ac2a795a47839462862a4a548959661ca4948b8c32b52f2ed0b04b9121092327589d4948a827d3f1d613e13e9da4a45cc515a10925454c4948aa8230c8f0770a922a47a5e1164246193e1414640971d56542451484a4a28249461a2a9f84b8af92f23c12a6193e6384594f282424929d65183f8255411862a445c6195a4785154122e30c84828d652762248cac614675a5e5da0e12f11e518b311916623d4f1451ca262334216989192cc4eca345425e8c88f16611e5d8faa082b459a8a13e594e51451ca85872a1a9989584fc4fa564bd4908ca5e0a327c97a568a81d65999a8684bd6311513e4bca0a7625e95a0e0aeaaeac8e526214122aaf856a960f2308a094b4f54913315f29ea48334b30ad23c4faaeb0a16928518b313e41c9e8518aba62a2841c7519a4a89993f28652c4fd6109b13a3349e89f90b13e4bcb355d25424f7))
(k 9 14 0x8c9ca4acb51452cc668598599450b32d52b42438c4fc97a562562d4c3095a128b861838d2b4250b0e511753c9b86288c90918a5aa567598e02b459a5e42c4dc9f18e92a621470d331c394699369890d08711545c29e9e88b88ba5e53d1925cb3020cb531c2ae4bc8d92e5988ba1a958455251151ca9883e8c72d425cb338cc3051d374cc2b44dcbb10d28c4dcb34942b4598599c66182b4314b3525170929171865992e22a28e4dc9890d09594f55c4c5372cc62a4a14712ea784ba566193e6682a5250950b55842c25145a92e9580669869eac2aba4a5984ad4507199a92831d2b1c65aa621c64941662967192e5aa1a84a1e21e12a49413e43c8f0fa14611e4f97609718e27d4310f434b558415a4794310f4354904549527c87843c9f2ec11b25d4716327c8796a09f50c57446d1514f2ec4391e56a326184b8bb04f90d2ec9508f21a9282ec8f12b176a185d92a11e4352501f49750c43d0d2d56109595627c43c5d8555144a82ec7d10f1764790d49421a21a9590f25cb52250903e8c521aa385a86298e9585488f0b54349f0928a913e2765591e43422e548479566297675a0e24a24a8390f12f43421ea291510d21e7282b50b09f0a59c69790b43d254c422e4349505992aa28a19371c62568ba2a0b343c8590d0ad5242b487a62156262598aa1314dc26cb30b2a922252b12b21e718ad455253341072ec950a32ba29e50c7189da0e16687ab22862cd3d49421e83821cb34ac19a598839764a84ac87aca27c53c4f52b42d250b312a25643c7d2d56104f88394f19a9790b49421e8696a448878418bb10b43d4f09b50c25e55d0f13d2d52b12538d314241764784f88b97659825442c86a4a5da6e21210e31c7d1190b542531084a7e0ea3f88c9172120ea3fa5e27cb304252516a4fa1a95851c958bb1f427642cbb23c49427cb5435073acf7))
(br 157
(br 59
(k 9 16 0xe324e0e538cc713111949c2248f11913124a4e8c50a3131232b7828d191f4bb53c5042d53108a83e97651a32979ae8d811e2cc868952ec1f4c5334166b2825c9d18a0fa25462976a99ae18a0b3434cd0454b346418aa992f22a869ae9981664e89992e1494648692b1272564e91528cd72d42cc98859a1a0c712e4e8514b72ed2b4250f09f1ae46c6390f01066ba5e51835d2f49c2b44bd2b18a16a22a519ae6386286b96a4250f56c21e4f88c986a3828c23c4f92f494cd00fa47a8221e979466b853c4952f21e3e8504a323c25458d254350904795a04ba1a24e6ba5e246479460e623c49d0d27cc32ec0a0a1230c8f25e5d9c68381a627471a125583149990943cb70ad13320e2664950d27c1064949993a6b824e8692127cc306188391e4c434d0d27c4ac9d424bb3bc3bc8390d097a4a1464cd0f14105691e9287d41c2ad0d26c26613e9295a071a4a868719310e349515071a4a8395666899825e4193325c4c48a90727cb50ad2ec21e9884bd0d14512f1f5075044bc8384bcb543d2b14113e4bc87a2a519ae2625046988793109524a86a5628e38c7784349f10d4bc4c4ef4acab0a313d1d428c3bc9f25407d2252b044a5683a8a20e27c3bd2f12f4ad252ec25c838e32d5093dc09f41c77a1a13e16a519ae13e31c13e86a0e0b325e8d90710749cd710913121a35cb73bc9d01251caa0a4686a6e14f24e869ae0b7424869de11e0cd2125189524a868d741cbb0ab10725e1767793a6286b8958ef42423c27c519ae8384ac24aa08d723ca30d712516a42507098a12494ef27d0d3dceb)
(br 52
(k 9 14 0x1ae1ae778a291543c9b08b28a1d692883a2a4f87295a06393628e4ad0941c13e4ad093bc14741c9f1ca75956020c99a1e286839ae4b96a1d626c27c4350f0c313656a0e3bc21e41d1508796e23641d4310f4cc16e838ad30cb535c9d023cad0a7a4a549ae3ac4ac4794522a15a2a430d1535d0f01164cca935d0f212212a286b909494ef09f1161864b8334759092241433348b186a4a8a13e25e3bc7d04f90948c6191e09d30cd749443c494cd08b282494d712730d1541cbb0559de0e531c778549ae8d86b8668bb0cd0c71766b952a782a44d9ae9986b96a8785d90f0458c727c879361561164949f3344ac5d9d62a650cd741cc502a51b31c0a946d470c72b429e4b86190923cbb41c2ec46c5da4a314ef38c19a5d8d706b92e8390f21a09f12e5d89e843cef256b09528489e9495140e325c41c9f42427ceb041c869124b83ad0727cd72d429e478e31de3ac2ecd71431ae0e32accd09f3ad0d07d09f2a44bc2464790d27ccd05d91e434eb02d49f20cd741c4ac2a44b89d2ec5a450d3d27c1de5d92b4bd094942564d8d709b0cd27c5d89892735d4104b89893e6b96a08926297838d4933414941c832866ba4a8a86b86ba1e0b726d0d394f7)
(k 9 15 0x38c0b525ce331d1b04e92e21a454b743c43c4fc87a3215a13ea390f27425c5b92f13e21a879760b51764b9c683841c9f1c60b71768785da0e4e9de07198e8d82ecb309d17695a1e11e43c4acab18e21e4f8a189590f1f443d0d2744bc23c9f05ba5eb190f2ec14123cbb38d070839560c327c8792b274718a389596e41cbb3bc27c9890d043ca79768385189f176a18a790721e8685a9254c4870779760e325cb705d9de1de9595617643ca088389f9c6959463e9ee8480b74344a976314315372560c5434b343c38c2244bce328c23d1b08f08f4bc30c2250927cbb0bb21a3148488698687a0e09291e56812f494ad1072ec8f2ac4dc9584950941c9f3dc12e2124f97638c2124f9ee10927c750e308493e7b88925443d4504f90920e5d85489738c2124f9ee928598a910713343c9f314ef3340fa18a66a9e4fc13a3154f0c524a18a8ca7ea0829625d4f274c3089262146455194bc18a18a5da9e11552486a6622a4352f0bb2320952ed4f11504a9465da1a61a1e14f282518b5051cc325c5493a0b516e4194310f232618186a3a7e43ca34540c727d43314434a792f05184aa9e434c343cbb41c12e5d8186a59332ed0d0b71668d827533186879de1334bc2b4c70ad2ec09741cb527c4bc27c50495a5e8684954113e4bd0721e27e27c4c52f21e8a9467b9ae25621a9b88d86284f89d4252b31c1521524ea366b86b8ab10d12b4249d18a1ae42495976778558398a92742acc506292f2a455850d091864f9768382dc3bcbb2743bcab0ef041a5617677a1216a49450d0941c9f3dceb)))
(br 164
(br 59
(br 117
(k 7 10 0x12f18e1464bcd70d71371ae5d9de1761466ba4e0ef27c12a9b9760fa25e59a560b527c4bca335cf7028cf74ac7782dc5993a16a24e4e8a09ee519ae8d8314ef0c535c13e668b507793e929ee8682acbb02752b2ccf705d93a2acef0598978ef2ec9d0b718a4d9ae8b89587797623c2ec5a88ba4a8685d84f96a16a494a335d07)
(k 9 14 0x7b87b8c51154cc22a4f838d4b4bd2543c13a0fa21ea294627d4f07b9071c63bd155043dc435072d48b88b89f0ef1ee568988c52662668ba1e4da4e22e11e838518ad3bc0d3051a9e8d91e435070a313e779760bb41c779c6618ac828cb549c99828c7d28a95849cb51334950d0b309f4ad1502667ba56a29250c543418695890a668a9de25645477821a5993a22a3149b49c0ef4cc5993a5da2e0972d42dc28d2522e1465a8fe1362dc2d4830bb4cc2563e85a8f65185a8b704193a5d84d92b0bb4944944396a0f71ec7d28d5353c25e4b9270973dc51428c4ea4a5d8518929171ed152cd0f0c324a2d4ab94111724e8a8a2828c7d2d449c2d44b92743c9d1eea988a90f10f58c43d454ad070c30c32621865a92a11518ab68618fa18a3dd3105d8f71f4b325c4cc6384541cc8a9de9996e1065d83e84847d28a8b9664e892915125186a285d83bd155bd310ef095a1e3bcf710f2ec12e43cbb0ef21e7ba321335148a9212247d28d1b35c1de8d828c7d26687861a0e0b325d171c612e41c8789994f24e868998d312b2cd173dc41c11299a1e12e8b8ea0d71de5d8f706ba9e30d070f70bb1f44ac77a668782b44b8952ec166979ee8ba8a0d71de8d83e858ca792727ca2a6687812e9595613625cb345cc50778f746c46c718f741c4347b86293e8783dd0f20e45c41c87ab2077a3643c25d1711b41cbb0ad3dd4f059a2e43cc559525127236086aa627c4dc58c93a1a35d6543c26c2ec56a4e24e6b9de998ac88395959525086a0e26241c939de6181763dcad0b325c3dc9b59517454cd))
(k 9 14 0x9f08593e2b44cc858e343c9b043cad38c27c569766187b8569de4348b85d849cbb2ac49c9f0bb2b50708f21a2b430c9f1528799a25621a42c9f10b20e5d9d62861ee9585d9de1434ac1865d92b3bd170559763ac6185da4e05699a3acbb45d0703dc9f15a4d83acbb41c30d2b42c3bc9984f99a15a6182169993630d3143d4507ba161ee38d0f09d0e32b445c8389f13a2b4bb30c1525d89d10b1ee14f1ee47976569ae25620e4f88397620e3e89d3ac1ee8d85489f43c57c8795341c1763e85d89f2b415a27d4f0f720eb184f9d632aca66a4a09f15a43d07085a5613a838e330c1ee4f9d611b08b42c879072243dc9f06192e26624e6196e26631c4ccb722427cad274d72d4282494f713324a87827423c8687d13ab296e1065a845c83aca569861ee22e838569de1563088388393e13e5486189f2b57f071a1e3dc49461a0e13e2a41864795a77aa66682d48310b4cc6183bd3323642c335630b515a988c21ee27c4e85b8b522443c858f716e4d8ac90b0a946d070f70b52b2335652b57f35c17643cef07b8669124f8a08c32ec87a0e38c21650487a0e6b835c8796e4d86385a93e30c334838ef14150c26c4f9aeb295a93a2a13e31c878778549c618e26e4f84ccb743c9b49c26649443424e99a1e7793e6684ac4ad17216638548ab3bceb0224732665b853c7d06f224bb09388b42c87849d0b3ac9b11513309d22c49c4196a8593e13e12f3ac31c53ceb42c2ae458c743c9b09ea2e0ef1f42ed2543c4ac4cc87a4a4f50b5c4a935cc5))
(k 9 16 0x16a236998b335c27c2cc8390d35ceb12b1ae1de16a6ba6624a59a121661de41cc304a89d12e8d90f20e6b87790d0c341ceb08b9a612b1de8b90751425c4fa4a1173bc8390d28a4a99a5d8494b30bb13e4a8998b335c494494b316a848668951ca4f4335250ab12b27d0d3acf70878e549c25426d253344ac87a127184f89b18621e22a7788d90f4943bc2ecf743430c4954141cd708688390d35cb50ab3141669290d3dc1868397675843459aca1c643459a4a1c61ee5987ba1a10f1d6869251ee6b96a848e21072744f88b89f15a43c729360c746c2ed1712b22e778718919768398620e0ad49430c21a484ef4cd1509d13e6284348393a5a8d21ee43c2d5071f4d704f96a1de928495072ec35c2ec6ba9e1764782ecab3bc7298a0b51a43e9ee7588d90f20e2667b8878ea20e4349509710f20e4f8ad10f38c23641cab10f20e4d88393e7ba4a0ef46c878a792541cc504dc869de9988795949441cc3454cd0668959562661ae9e8eab2843cd70d74348381d66ba5641d6514b3dc7196a2664f43bc879c615619a4f9ee92a12b082ed07024e869de43c8393e2b4cd1451071de1f52512512a5b825d2b20e16e8696a8488d85a90943c13e7b90f4ac868a090908aa56435333bc2b45aa0e6b810921a6b96e25e21a779764e89f04fa0e10d2ecef2aceb22454c35d2f25624e4947185da6630cef027c939ae758939de1ca24a6689593335c1ae39533256759ee868778e30959235143ac97a4a09f52cb53dd0903bc569766b87784a89d0b525cd75bc31c7b8ef0ef2ec38ce51f425616625e5b9ae3bc9d3ad1b0d309b48c09d2ccd72d435c4d86693e0d72cc71a5e9285a87b93e14524a3dcb34bd0943d31))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch220 : ClosedState 0 238 (0x10000040006001000000000000000000000000, 0x105b3198410010010010000000000000000) :=
(br 58
(br 132
(br 146
(k 7 11 0x14662a5627424c4f4eb284730f70a31567781ae49ac24f4a152c1cc5aae2041c77a765d8479d64f8638ef2762a64bd070d323c41c13e4ad074ec6598a5181f441c7798a3ad3b0f712f41c931071ee659562363dc7783e8eb4acaf0959ee1de10e7b8a20b72247d10b030d4725635c6d41c35c8392b2167b92611e1de41c8910713e1dea38b18b34ac52cd71b4eb2855d)
(k 9 16 0x778a312b2ac0cd3bd0f10f2363bcd70cd4acaf09594b09f0a341cd74f55d0598d72f20b34ac52c93a1e1264b4d70d70932cd715846d2741ae43cef06ba8695907093a1e9e895883a1e2364ac46d071de6bac20bb2562d66b83acd71ee1a68ba969eaba5083bc49c6195e1ee3bcbb38c51c3dc46cef2ec46c4bd0b35c45c27c859ee1261865088b9966b89d9dea581a65d85d8d749cef0bb1ae8b85d8979ae85a5a19613b32cc30859966b84b56d2bc1ae97865a1633a1e9e8878f704ccf721e6b8ef1dc42c32c4cc859ae7b8ef13f0ef5350f5841ae858f70ef11b2166ba9612f21633a1e9ea6213d4ec6585d93d4b430d570c334d072542564f85952b262a5845c7b8b30f738c45c7b823631ca1aae4b4a142cd74f43dc05092ea198e12e42cd705092e7bada21628442cd706b8af2764b9ee9ea5612e1612853f14304ba86abada1692846ba7a0a11ae3984f5471ae4ba5a83a425a89d86b90710727a9d94622e38c7790711720e3bd2b2ac13e6b8ef09f11709ea767795611b216638759ae3bca34ac06989754c9792632ca313b17625e3bd2b2ac4ec1ae334a332c4993e83aba0ab13e4993b4840c712f41c43c4bd0735ca31664983bd310838ef27d3d4ec42c4f8b332c0d742c35d0f22e9e8b696128621e9e9de16127d074b49510f25641c7789e9d613e2dcd707598e3bc838758ef20e6b8e621e22e4acd752c3bc9893d49c43c7192b13d2566ba1622e3ac718638ef11b21623642ceb35d310778eb4fc32c9dac21ae3bc3bc6b8c73ad314ac09354c4fac28384acc712b1a683841c9322e3acd708598e45c658e312b1d657d0710721645c1cc639d66bad69eaba0c717675893865aba4b45ad3d35c950638d74ac4fca19de25e1ae3bd2b20eae883a5a1ae18e45c83ad69ea425084f85b8d752c1ae9590706b9429e827d074b5212d4c5))
(br 117
(k 9 15 0x1667b83145a9252fd4706296e13a5f80b522462942ae98e15e2665b9de1332849a828565494142ae96a7ba5617e0bf2acc71430a34ac599ee7281de419461463dc5f95e16628c5f90e16a3bc2d52b0a31661cc9393a14228cc5039927274bf2dcd7095a6e49c27c2ecaf3bc28c256ae8bb2bcd705f9566285b82ecaf3bc524579ee9287b8ab13e06f12b1ae4947d3dcaf3941ee30c9f077a661de619763142764b4b70979765782ecaf3dce52541ee1ee6b95e13e16e13e7ba5618a3dc4f9aea4835caf18a24c13e578933dce52d5190499ae15e246478d74dc2852b06b93a142629de07291e9b92b05d9422bcd70a10a12bcef1ec0e51372ec8f2bc394598ef2ac23c5988d9ae0b32ec6b9de4e83e89b8ef049a7a6b89e9254ac4ac6b8699dea48d250aca12d1a69b8b30a118a2cc66a561331665b83d8a58cd4ac9335c2ccef4bc16618e50a5604793a284bb3bcc345c22c9286292b1a608f4dc6992651831547093aca4bc4bd2522e5d95612630c30c9f25406ba362ec93a92b288b88b8c30c32ed471174ac49ca791735d3506ba6a0c355c186525574d4bb4949d09f049aba5249a8fa24ea182dca331416ea48a30f727cd72d41491f449cc313f03492634c61a7a12b1f54945d65018e498d357424c69a5e08f24cbb45cc5024c4f98ea496a04f8c36045d8da13e30d5d061b02a4a4a50a0e1070d32fcb505d91e24e2ec6997e4e828c9b84e9667b8d705189d2ed0724c35c5f845c6193a292394b54f411735c25e619764e84f84f9ae5aa0e968838a18b30b50c70e649cc341c9f048c99a6e5b8929ee16e26e45c1a4c323d072ec0c516a9884fa4aa785b88f18e4480d2b28c545c27d250b713e5aa7a1255244f4a1b060b527d5741cd72850b)
(br 107
(br 133
(k 9 15 0x1f44482fc17e999271066296a4f82ec41d150974948f0bb16e25641cc31f49d02d4f727c17e27cb525c2b29a91514b495612b417e9290726221eb093d0c727c21e619312cc1164487b81b4bf2ec8f09a8e2584455311490c322e9a91514926a928d24e95a49821eb88951ca61917049c9f394a496a17e2b4395330ad45c4d425ce52d53712722e25e2dc4d4ad30c12e6384ba362929396a83a5a12b12d12f21e95986b289598a0ad52422434a7a2663dc8784f8c331c62a565a827cc712f21e61830c4fa7a17627cad49425e5d8f70c31764e84f8929261266198e9584948b8479865d85a8bb3dc2564984f98663a0eb189a92104acb54856d095ada3c84d4628de1768b85b96a4482ec4d4838c292887852492935184bb45c21e45cb72d441ca485d90f4d443c4b96a17643ca4887a6a9298634818643c9d4d44d5211123ea9e1864b42cc61a2e21e4cc59a6e0968bb20c4b49730d0749c43c9a8c50aea9e1261bcc54cc292a78499ee27d2509390f4d453c4fa4a618a489a8315491e56f13512b525432d53128457426630d6d09718e3e88b98a0f757c87a4aa4843c998c34c46292a24e29e4c46f04ba1e0c725c891f429e4b84ba1e61a6a26646c236a793311b24e618fe27c30d0f13512526a988495311e4a109289991b24e618fe27c4948b84ac9724e61a1e4e966093049a9e4b8de1274cc6393e1268795a0fe43c10e6183c96650830c6f0e50feaf84188d96626646cc353c27a4acc343c972d4cb)
(br 131
(k 8 14 0x8308309715a285430bb10657c2366592e15a29e8da1e51aca10f2d45f84945aa1e518a111b2be1468c996a988b8c522a09728c4948b9421164948b82fd2b27e43c8b8d256aca08b2b418e43ca115a92aa611724a958568a34552f24c16a50826a3494228d65043d4927450aa621e21e4941f4b528d2f2dc31c50d27024e9a9152746914315a669160974d45088a89d9ee56a4a26a484938ae9213140d2a493b454276285433dcb527c11e2ae24a4ed2b31ca115a2922d49a85a89526a30873095046c87a769a850a425a92e09509f21e9a9969393a03ea920da46412623c69524ad0275491a4a159423c23d4f0568a14ec4b54f43d350ad14211eab825d4f46c87a4a5d8a384f84793a21e23cad11b1dd4904a94621e464ad24c12757c87a9216a8ca7613e0a35cd3f23243ccb454c3)
(br 135
(k 9 17 0x16a509060a11152b51724c2845784d54f0ad1151764ea4a4989285249a9422bcb528c13a928b505d93a8b9661351ca448cb08b0a317e95a9e1664f47791b25645472a2e2920692369e851a564c5351ca5ab123d82752b24a1427784cd6d0af13a13a56ab213a12656892824d4f45ca11a42b4cd1b4236b193312b1de4484fca892b1510f725c544bb46d4f12b0a893f25d1b2d42dd335b4266b689394b1ec26677a2aac85188b95a66a9208b94258c49892a663484e846d251333bc31d2b28428c958519de448fa1de1de998a78b527a26677a76ac85188b95a66a6a2b21f4578b5395650930e5464256498a48498f71769a8e505192e46d2b23212a4d44d462a92778fa04995a9b872a3245a9e2ca3148c92b0e52324ac7796e99895849c99a9e46c6389d0a312e7b85198aa485185093a2927b8605494ac12eac8509592741a4ac9ee9ea6a394b50931490499494ccbb53c2b47784992e29226a524ad2ed5949553049852559594564989ee9288c824cad56493a2e0f716ea484b9ca5aa5e0ad524494a10e54b44941a53d2562564941a42cd5952427a495594d4ad12527a18e2752b28565014695942638b28276988c29a85c4a4aca49454498a6aa584a8b325c9393a04c5354ec9684a88b24c9d09aa764b44995a1354c44d469284bb53c4ac5681f498a6a509152d42844c445d2b12b24a24a4d53152c1c422d5f25c9393a1355844d4ad24a15a8c8598a34ad1532cc3)
(k 9 15 0x2b2126998aca4a1462661f4af39427c27caf0a332cb5025ea18b325c5189591904ed595753127cb504fa562ba97a4a8a84f8a315e2662ec7b95a1ee9282b4c312b4cc274988f713309f23261a4ea4850d271254ac13728c4dd2727d332bd153bc49c2852b2320a32244a8c553c2b44d48a95e458a484c5492b45783e9312852502cca153c2744b4a312e978bf0891422fc4b95e5a88c85191606d12b1de15a8ca92b28c50a33954f05f97605f8d24c5491434ec3dc9f9965689a9429282cc7f28e3dc25a12e658599423fa9e14214b232a99969f80d2a492d274bf2d4870a116a1de1464582bca32d47b04cc692741123e92d2856509689f8ef52ca30b50fa1de969420de52c5249697e4eaa6232176a788ca6613a5aa5e5b85a88f15a26216a34a764b42d49884389711e3494212a24e9a84b8d212a27e9aad24b44944ad5107f2d54b32c11e4e824aa78ee5689a925284bb1312561434c54b0ad4651530d1b0ad0c72842744dc958c512b2d4a12dc15aa5862a6e4542bc2bcc74ac930bf15e2422c65d85798e0b325a15a3bca12ed4b050a4a3145aa36a78284658af50d271490bf15e0eea4a564642ec4acc706297631d4b05098a8da9e1664642ccef49d891ec23650c9989e84acc7394932bc53c2ed5919a29e564669265683bd351330b717e8d8478932b4778d24e83bc7d0a197624c27a3d92b2dc53c93a9229e49d351a4a159446c6384795e15e4b4598568ef50cbb09d0494bb53c939425b8274334ad2924b4bb08c9ca26e22a5f92d23caf03d92b22a5798e49a5e1150bb24cad09598e1de5d94206d292b28498a112732d350cb1425a8a7a5623614232c4f54952d250ad14b266968a13bc9d30d17))))
(br 102
(k 9 13 0xbb22c0de9987782ed3b196839164f87783148a93543c838ef1f43bc8b28c3bc95895a2e09f5250f0ef095a6687821e9e91e8ba6a10f09f3bc9a827cef48533093a921de90a2e8a95e10730c5b8618a316ea4830cb70839864f841cc3061a0e5184f96e3ba7609f43c11e38cb33dc930c320e10b12730d0f10f3dcb332c4f477917099aa64bc718719de4f50f02cc71a5e27c61ada8c8778c312b45c4cc4cc9f09597638cc343d3503bc9f4cc8b832d0f25638c4ac43d313bc196878ef464c3454af2544dc779070c34ec2327b92627a3bc30d0f0c345c5b5192bc15e8b8858e343c8388b90b3dccb077a2e11e8383bcbb1ee21e41d3b0f724c3dc778998c343c8b95e36893824d333dc50cef20e07b1a64ac77a660ef21c8392730d0f04ccbb186478b30479762567b9568ba92b287790b1270478b33bd330658af4c438cef0e31de9398687834c8b071a9261a0e15e32c21e8589093753c2cd274f423c51c7b0838f72ad650bb30d4945d3504fa0e3bc04fa9213e13e57ada4a93543c49c22caf3bd33083a6a2ca56493a928b88b838c6592a2629aa1e14327c2be43d4923247a0e01a52123d4908cab249caf3bcc3454ad)
(br 97
(br 119
(k 7 16 0x9694f0ad49c14269850a4e8384ec508348a15256514f12d276918988c29a856823c5996e9d89d9312854b04394293a1e13a04d4928d2a48af1334b48f2b452d4f0a149c0ad2624793a28e49c5ba7608f2b44aa5a135254af0ad2850f08f09d91e5689514310f4ec27d2728507095464bb05da0e1232bc83857a1e4a85d84393124e879427185685b88790723c07723d1714341c9395aa4843d1924e21e98887847a2e49cad2bd15)
(br 131
(k 9 14 0x45423c3e9461351c64553b07d4b4b708f19610f23c12b21e9a89588aa1ea48fa10f4d443d4923d3b09aa8e08f1a65253543d2d2dc10f53c4d46127a4789789f07d43c26a478d29d853ca3848d5943d354b409ea8646d5f21e26a484d3106479265d93a21e1274fc2ec8aa1e358938a79764554304d4cb12d19685a4e21e49c49d434549f0858e359c49c8aa866381472ec51cd356c9304fd594d52d0698699763489d89690f56535046c6990f1a4bb4944fc22d5f21e8aa9215d4945d84a843c87525154648f2b438c32c9d09388aa1e2dc6393a27625a9389d91512d2ce9395a4f8d612727c49c8a89f18e56a8616e25643cc7093a1e9a92114613b2561264ec93a1e9a92125c7d2d409f863a1634a7a0faa4aca13e16e4e8e309331cb515d09791723cbb49431c5d8a4a1e4d42365d90b4941c663871a1e5a82d48b98e0d25d84e8e343d8311b0e331c12e71a1e21e0d245c8f0478d24f976ab89087908591e5245a85b9494942ec87a6a349a6a7843c9598e0e603ea6a8792e4e84d51b38c2924d424d251a4bb4ec2b427c56a160b531c569c613e5d8274bb09738d0f49ca1)
(k 9 16 0x15e31c2564b81764b9c6938254bb1ca2cc958509c60a138d272dc28e3949309e96a2b447a86020ca124d4f01dd2f24d314ac07d25cb508f2b44ac49d3509312e5a9427198e8d85092d0729c69389792b048c8a896a5e4795a7198e8582bd2b0c709195e4785696616a2bccb5642164642852b5949a8e50ad0c713a42c5d8d3285250c71430fa13a42ca14ac50c508af32c5996aa782bccb23293a2e1423945442bc285514d472a6212a395190930a8a6a50850850a164b8498ad1425da4a23215e98826a4bab210e12a14224c85a6a394974c492872a3238857a4e598578c70af2cc1ac2bc7d09d04192642cc728413a2d48aada1f4b3031d6f12e2ed350af45472a62b0a5616627a508a5851a2a10b4f4a7a4e4f828d4722e49caf08c895a621665aa2a26224e5989293d2565084c54f27a4acb542c26aa789894f49426a59828498a6a5aa7a27626a455314ac9d25ccb09712b2325781193947d0579ca20c10b4d5270388d272996988579664b96a25a0952ec49d152bc6395a24e13525cb509714f31d2b06592e31c25cb54c4a138d0f)))
(k 9 16 0x1352fc8b050cab3bd1708b90f2164b4bf05f95a17e0971ee359432b46293e1234d50f41cb50558ef28c2744d46292d28d4f056a1e0879072ec9d15a918a31c645877a2e13543c41843c989212744fa462cc43c7b90728cb51dc21e1f54f0ef45c1ee5985b89f41cb52840f74d4b513e11541c7184c4bf2160d62842fd0b41c5244c5353dcb522e5687b85aa362468ba8e08588c90b2cc972d4e532c12a395270bb2562b427c9513b494ef05aa564cc2cd2f02cc9f2d42ba5a9ca9884a83e9ca12e1664f84fa9213e7296a939ee0225371c65d8449314ac9283e8a4a8615a2928c8e349c1372cc658e31194ad5d12f495312d4f7028e9191608914315a4593e99a4e77a2a2323bc9783e8a107d1de3dcbb0970f72ec3dd6f2b5650bb14317e56877aa6928508978e625e16638cf725cb5071a5e12532c09724c5daca4bce33dc49424a5597677a7622a31c9585d9de16a16a3d8a793308a8974acb554cf71150932d52f4c42ec12a5d8fa22a32c718bb15a458658e31312b4b549d1b13b12624a1661668d96a262999ee27a394a993138c2e25244a8599231c654496a6aa789b91926213e4ed6505ba9e16e95a6a998478a111b266a989f2629297616a4ac16a4cd494644cc13e999252b4146328c71c65aa628a817ea9a6e3bc3bc26a3e94648c2cc9197609aaa69b9c6a78729191de1494dc7784f92a4d4bb1191494dc1664f9de8a8e34cc4cc26e5953345471828d371532628a8e34d47296a93a1e11e25648ca116a3944dc9e9250a11665a8f60479caac83b8499ca3e827a568e510f2469b91e176508d20bb23c4ac2ed23284b75943dc958e50a197e2ccbb4bc50c59859a320971565d90f3bd2745caf))))))
(br 86
(br 97
(k 8 15 0x4f4728d745c26a494728d315e4792b1962964947291535d0f0a111e11e4550f125163242509a68381064f8d341c6b82d4a111e63887869a0e24a43cd724d0b10f10f35c77842c879ae498142af92341c284ef0a11ae8d84d88b90b22a6b98e09a84d49b2d56f35c41c77a4e0d74d51543c8708393d514296878d310756d3508b90f52d2511b0ef20e4ec87a6a20e90a2a4793a0774d492824635a1e29e43cd727441c42c8384ea1e6b92622e26a4c42168b8d34950f072a9e52c14952d2545c1cc3954f42c4944954f43cd712522a12513a4989aa5abc86988727aa4853c4e9212169a88ba4a50a0e14545c8791510f09ea8a8b907274909de479760928e551c24c870a4a963348a8ce2ec24c19a4548723caf43c1352851b176142878968930cd22a8784d52d1425d91e8389390721e26a438838968a143c9b10721e0e652d0b10b21e41d3510b21e7291523cc704b53520e50821d0f10f41c8f3bce3)
(br 107
(k 8 14 0x7b81caa087ba4a47853c77a862865d8f725d1b05a9251caa9a1e0e550421e2ec4b93a28465a4a1ee31c274972d50b08f13a11e5da2e17617e21663892896a2e5d8e626a39446c8784b90f42c2fc859769288790b1ee5aaa610b22e638838c70c746c9d1ee11b216929172ed4321c4cc2d4f711524a2d47ba0e13a49c1cc9702864393a5a98e16a2969285a9427ba164f84cd0b13d2562169890726687843d4f10f42cac852cb290b4f4cd45c2965d8a58334958e6998a59332ae29e9a8cd2ec26e4784f94f4d41cccd3dd0b09d27e2ec42c959ee8384d46684dc85976a78859ee4785249a92e2a4292a79312ec9d43d2506689aa1e99866a4a26a33441d5945d1509295e24a5d87b92b14926a92a1612523d0f39493)
(k 9 17 0x18e2ec5143bd151caa086386592e21e41c890bf0bf42c2fd0f090a468393a20e32cf72d450c2fcef45c12f494f713303dc96a6a5096a8786385aa1e09f25e292478a149450c4d4a12d4f741c12f2d50b09a96a22a26a4945a94224a4d54913f26e65a167b83dc69a6a39442c8a8e54cc4bc858d30e325c24638c69aae32c9790b3dc15232c2a49aa6e394930e53dc9f4941ee27c858658e34f5351ca5aa1e98831ca109190e87843a0e3bc16a63a1616a41c21e5a98e21e779c61c614232d0b0918e32d50722e7ba4e4d82921c6939312d4f708f3bc2843bcbb12b1de7b85a8bb12516a48cf707ba4a7190e16a4bc4ac2d4e33dc9346c2843dc5d89a89ba2a3949309327d3305247b8e32a44dcbb23c5082a424c11e7190e5d91554c38d2f5141c697a62928498e324e1314d5152d50f1251ca2465d8f70e524c3dc21cbb126a285a8bb1ee50a2e5782164f95220e50443c77a6617624c32a2ea2823c50a1e41c3dc25c7ba1e09f43cef4cc41c7784990732c26ea79274f421c23c930a12ec7ba928ba6a095a1e0af23c4f9de9983bd431071355248f45d1509f0aca6a0e32bca909f41c24c4f84f9527b8d609f09f20c24ccb0af22a719ee13e77a860f7077aae524bb45c26e26a5d8d324c21c778e352421c1529b8e324caf43c27c4ecab41c8a91e12610727c27d0b4d4a1494cd)))
(br 84
(br 114
(k 7 11 0x629311c617e7581164b4bf3145b9ae023cbf2bc7584f52d1266b9761d67b811e499ae62a2e0c50e349c126a780fa71a4a3d84f49298a4fa624d823c9d892a627b8494958fa24ce32bc1267b85f89292b2624998a6ba1e18a1369b82563898a27a9684cc9393e6584d8958b71f42ec4984cc939164f98aa49ae0a99334dc26e4789b9367b83e8c535d493ad0b)
(br 98
(k 9 14 0x8393e0918e322c859172fc22d072ec20c918e343c09f49c63a1645c08589190b58c8b49c9f41c24638d2714f14942d310c70c74c49302169890748c8b2664949f43c9b04f471a4a65825692a1e0cb10b28448d2722d0727ccd042d3d2fc38c38d4713127c42c285174acc70282a991611e24cc7091ac69393e09393e9d893a5a5da0e2560e349cbf09d94749c9f023c9f4ec45c51d2720e969767786395309892b31c8312b12d17683a4613d4b4e30a9a4a1969e85d8cb41c20ea986590729e46d3d31c9313d13126c5f849c9ea6265863a560a2a8e4f49312748d070832667793e87a1222e2fc7781068b90931d2b0999093bc10922e4792683976758859071d610654d0f10b15308b4f51b21e23643d2d2fc4948b90f2160bf42c87aa64f441c87a7627a41d2d2ec2828588d90b21e8489ea2e638978a789b1474949585d850484942638ae9d69ea2e0cb4cc0e653d5d09788f53d312ec23c4f4929312eceb11712f1428498e8586589788494223cbb06f1092eceb09ea2e27a2850931d0709b27a4ac23c83a9e22e658638d624a424a7884863a1665a628792624e26649d0909324e1375742825094926e988ab93126e9992722c0a14f50931d0b05f91649c11e24d0931d0727cd7)
(br 138
(k 8 11 0x10f41c718fa20e43c13e928a0a927b813ea09253dc19638d2510b13e99a1e9888790749c9b0494f727c1ac98a1e0ef0f738cbb23c43c43cf71c66583dc8f0f73bc3bc459c621e2ed271f4af10710727c24a7190743c24a7b84795e0a392b494f721e65ac221e3bc49d0710f24c12b5952512b45cf712b21e71a926687b85dac650c43c838959073dd3b0cb13a3bc4c426e99996858275253dc9f08f10720c3bc4e8b091e9996e2624ac8389991726c66823ccb10722e3dc31c3fa1e4d93a49822d0704193b41cb749cd7)
(br 146
(k 9 16 0x9f3ac35ccb1091ae27c20e4eceb0ab2bc8f2ec4c445c8795e09f26c27c41cbb23ceb1ae08f2ac4fa127b820e3dcab424e30758d724c5f813e2ed073ac6b8af043c8390b55cd709f11720e5d88d9072166b9d60f62163dc43ce355d0958421e5d8859ee0d746c8586b8af43d4f17e10f424e34c48f04254750c1093dc9f0af43c8f0a392610951c779ee6b87b90b09f1573dc57a1e9893610943c42427ceb41c43cd710909f3ac2dc499ae85843c8590708391e5b9ae1ae3bc2dc6ba161061564988f41ceb2ec35c41ceb10f216989093dca11b44ac4250f0a590f1425b9ae21e3bc848194b735c22e2a68795e1de46d3b1352468391e0ef2aca12ec42442c8489992343c8f10b09b43c6b8eb2123584ac97a129d83ac9a90648d073dc15343caf087aa61de2567b90f5950938c7d10725625e42d0f05f9071de0ab5949e9ee9587b8bf1964f87b907047a767797620e26c5087b89313d27ccb43d0907790b20e20e5f93e17e1ee8491709341cbb3ac21e1d65f87354c1762fd1b216a183dc9e8bf1968590727c23643c85a665b87b90b20e43c3dc8b8afa0ea385092e21e42d3124cd72741ae8b832ca11ae15e35c6591e87835ca10d70999ae1428793e65a1626614927c35c9320c24ccb10f27a41c35c849070af19687ac21ae45c83897a1ea491e1ae1561d64249f10943c27c499aeb289594f27615e2ac7d4d4a13dc41c1967b9064ac1264784b89332d0f38ccd)
(k 9 16 0x19a3ad2b1272ec1163bc959763dcd713707b8e32bc668d753c3346b9270cd1ae95838caf19a35cef4cd0f09f21e3347589e8cb16e6ba1621e08f3acbb047976274d745c4ac4ac9ea1e1de2bc8b8f72ec0ef45c7b9761ee9595610f1ae858f70f71ae9587b87bac27793e8488d90b21e0e343cef065af224e3ad4941c42c21271a1e988878878e342442c87a4e21e3acb705d9d64250710b1171c65784f8e33344ac839790e34c5095c4655144ac3dcbb0f709e92b2ecb735c49c6b8498579c69886b84593612614271a6e15e3346ba560f720c918e31262dc246578f609d22c9f4c54f0cd1ae99a1e1532467b86b8508d755cae9161761231c69387199a87848487aa66b82ec8b27d4f41c0bb41c4c50f09393e2fc8795d35c8b10f1ee1ee27c5d898a1e9385099a13e16e5d9d615343c50820c8b13a4f85096e24cd753c2a6334d74cd0b0bb12349c3dccd0bb3ac1332ecb709b1424f4838839d62ba4f565256499ae0bb3ac58ca1895926292284b735d0b45d35)))))
(br 80
(br 98
(k 9 15 0x27d0b35c1ae7591619a2562eceb04189353c659ae8b8778bb1ae5f50911709f41c16e93a1e21e20e4f84f9de6689583bd1711741cbb3ac2dc22c9992516e8784582ec931d692a0e15724e5d90f15d0b749ceb2661763ad250879262ae2ae9989b94b31c9393e45a161432ec0f64acbb13d334931332dd1735c38c46c8b871a4e24ea398e3bc46c758c707596e77a5618e24e09358c9598e83893869a8e4acef27c31c4949892b20e3bc8593e13652c9396e87842ceb042c838e66392618e3bc4cc4c52714331d0b27c4cc2e652c41ade45d1b21e3ac41d272dcd74246d0ef06390e2dcd70ef1763344ac5d9d613f23612663a9e18e2dceb04e9262dcbb24e176669ae8b81364f8bb49c7588b8938bb1bc2ec63853c98a9631c9393e458ae898a9649cb535d0b0ef1c613152c54c998e349c9b14b18e24c45c928b52dcd71253350f52412745c7598e1d67783acb710931d2b12719a08b16a28684a4e83822ccd12728e849de4f831c45c5a93693822c2d5610ef5954b0659071de4f8b749d0909290927ccd43d0d)
(br 90
(k 9 17 0x15e15e3acb709730c0988eb31c7b92726c3ad0742c9f10b1ee38c2bc136958cb09d41c719861c693aca87846c9988d84da1e41cc32742742864389f10730d6511b13a92a1621e0c721c4fa1646c929ee6b845c8590749c38cc30af11720e619314ac30c9387b883a4e24e41cc342c9f107049a7aab8d309d1263dd2b0f713d12612634c919ee12671b1227c25c7b93d13d52c58d4942d310e32bc41c4ac8398e0a5a5641cc709ea6241c6592e4e8ab8a79314ac65a161072624b8a793131ce330c1866593720e08398e619c693a1e07b16e8b863a1e41c27e988658c716e27e61a2e16e30d0701ec9b10e25c21cc709b22cc343c9d095a2e2564f50f030c4ba7aa5892a661494ac9293d43d4f061a0e2c630d3d49c4ac30c9e93a98a162c654c8591b0a1a162628789709891b43c8598e4388393e7b9ae9a8638849ee38c38ca7927147425070af18608d90b31c7bada4f5094ac12726c4252b42c25c63863a1649c84a0e4f84e89e83992727517022cc32750713513318e95863861a4e83a160ae98e25c8710718e4f9ee6ba420619c66381849393631cf705b8c745c3ad071271071c63b89798e7ba8e0eb2dc2123ad1720e20e3ac7198e262424759ee4185788b90730c3dd314d52b031ceb41c12726cc7096a4e3ad0742c12726d370759094944c5354ac49c848939d6839ee4f855ca59c60e34c56d0838e330c1c6a9a121ee2745786590713a38cc30f714b38c4ea121e59558430d490a794b4c45784e8e330c24c4e8f712e28e1eeaba621c6578c324eb08698af18649c38d315253543d0d)
(br 146
(k 9 16 0x1262dd071de14b2ba51d090ab3ac669ee11720e5b8ef0848cd3dc834ac3bc4ac779ee0cd2123acf742c212334f7084aba334eb41c9f009d4ac7796e1de4fa1213e274c352c26e4acf715e1264f8c33350f1170eb41c8786193a1331d64f90742c21649898866a0e4249f3dcd7143256061a9e4e9ae3bc11e2bc514ef30c3dc7799a26e4ac779d62366b87787799a69a2e13e2563bcc313728a668a79ae87845c9596e3342dc7b9d635d0b023d1750424d3d09eaae43d4f09313a9d842c8f27aa2830d1733443c5b88d90f30cd704789f1deab8ad941514eb41cbb04ed4b35c1ae45c83ac642cbb0658c335c3ac6b9764e841c6bac617635c878fa66a921ee10b43d311170999312ed0f2bc41c25d0f10721e85834d4f21e12b43cef10b276839761071de5d84c4971312ed0f274c310f10f20e5d8f702ed8153c98a1610f42c53cbb0b2a1e41c859ee3e8a78cb1ee2364cc49843c83a9e32cc325c13143c83a9e3dcbb0f727a2a93a6b87b90b02bd2b35d170f70d746c30c8f43c3bc6b83e94907d5842ec7b96b5c50f08726e8387b90704ba1e6ba16a786b85d8f741d3b33535075a0e3bc25e848859073ac53c7790b20e669ee0c319a15e75a2e1d68381569799a7ba561de2127b83ad071431073acef13b1d61654ac83a127b99a4f812ea789d30c0fa7b827d4b18649a6204fa96b2a1208f24c32c4f9ee13e13e18634c8f24c7ba9e07ba964cd65424cd43d0d)
(k 9 14 0x43c4ac5d90f45c61a9207b92727c95a1643c43caf04f8bb42c839d60bb2bc2eceb45c4ac4f90f4242566390713a24e4ac879c610620e478879074f4bb30c6d13322e13322e7b8879c64d88b8ef11741c45d3d14f4c4d710b045a6249d0f11720e25641d0f10f1210a791e85a0e20e7797618e176838ef09598e879c66188390b090a0e27a85aae0c343c85a626b8da1ee38c5d841cc343c30c5d83dc4c4e326c1de71986878839aeab838c3bcbb30c52c4b8bb35d2b1f427c45877a6617642d171071ae4ac6989987798626e9eaae21e41c30d3d4ec6d05da0e3bc41c41d4955c43c30d494ac7d33441c3dc718919532dc3349313e87826d2709f33421c2ec2ecb71b44f9ae8584ad0f07b93e43d0d0cd1ae85a6617649c4dc8389b8cb43ccd093049a9649d3d20e4acd70cd09312b2dc24ccd35d0b45c41c4349590743c6b841c8591e1ae13e839265d89590f17671821d0f08f2ec18e49c4f50b21e41c90a9e10e659ae4e843c83a161de216839761de43ce3334c315535))))
(br 90
(br 78
(k 9 15 0x4bc9b31c434bf3ac25e4d8cb3dc10d25d091d683848486a1218a434eb08b90726c659860f74c445c8398621a8485f9d633a5610941c12741d0908b3acbf27c43427aa59150d324aa490d09184989d8f748d4b12e455712169aa621532fc839230b72a616e99886a464da4e1251354c44d49d92d12731c25c4b5272dd0d1670fa13d4d53121a959361354341f45250d26d0707d26224e869966188384ed6126252c4b9274350943c3dc878438b718417e858f70c716e87a9611643c4f8b749c21a7590707593614b46cbf05fa0e42c9f16ea484d88390d59c2fc42c9f22c434b74b4658e613632c31c6588384b93142c9b08b2fc870bf27d4305fa1610d45c8788b90d3ac4f88b88590f52c9388590f4548b2dd3309aa1a2162828d90f2769588788b13b21e22c9741c4cc6391524e27e4bd4b0a792f4352d0938fe12ea792f25a85822d2718e1164ba0e1355bc438a589722a2964cd271fc25c55d271274548b083aca4d47d10721a13521ab790e1314548b4ec41c54d0d0a99334349710749d2d43c9b12712741c85821d1720e9f87f1350f624e24e8a8fe09b1fc3e92e13349c8b43ccb30cd7)
(br 68
(k 8 13 0x21e5f8e33943941c6878498e322e43ce52bc071a8695a421ee41c3dc83a5643c1ee95a4286a122a618ea19ae4b831d0f10f39431ceb07b8eb21e86885885a1e639ae1ca43c848879ae6589588b9ca22e6b84cc91a1a24e8aa1e578728a9a1e10d18e879ae3ac21a1aea09ee18a2a66b8938e52a686a1e9d8728839ae6590e18e18e20d47057a1a31d2b020ea9a764250d43c45c43d3b0c73ace524c18e43471886906a3821a7ba7642475a5627649c6283ea6a26626aa98a493549d0d43c21643d3511721626a87a6e1d6959071270a9a1e9d8af434d72dc9b0c71ee24e42475a8e20e069a2e12e838f7435094ac3dc29286a4e22e434eb394ab)
(k 9 16 0x42c24d0730c75814949d0742c11541c833dcd7075a165f93e13e43c41d6718a35c35d211253940c71ee728929ae8589a8e50e54950f10b1c645425a4f90f49c75832d2135d0704b49f28e43c728578cb4852710b1ee21e629ae3ad0d5e422e41d5d26a22e1ae83a4210721e3dd3b09f28e43d270f73ac2667b8c535d0d58449c7581ca93a1645483ace31420e13e7ba76071afa72a4e1271ee729d686849c4cc638fe858419331d67b831d1721e29e49d0b314d710d08686398a6ba1603f93e9387b9ae8386b8628e349c38c86a2a87ada18a43c1d6728d742c0e53ac6ba1643d2510b11524e879c6aca9226a0e50d71caa78af11524e4f8a18934bcf743412f3150d1ca4d452438c6292543472871a6aa592707196d5249a81fd6f1264d50d4550f0c710d3dc18e3dd2b0c724e24e7b93e10d3dc49cc535c49c38cb69354550f52418e8787b90f35ccb42d3126c20e628e302fc7195e7292610f30c6b841c20e6190943463a1e4988489aa1e18672843cc335d0b0848ee7b83dd2b08398613126a61a1a87831c8582b29aa6287986729c64b85f90707f3dc1fc5f98e12f3dc41ce30f71160bf434c720d4710908498e838424c742c75842c4c5155249090d0eb0a4a1698a6a7ba5613131c7188392d24a26249c96898a2a2e83153b10749c42cc359549092871a0e6187190749c24c58c919ee1267187198616314f52c93a9232d0b4c53505f8af061a9e639261494ec849313dc24e42461ac212630d3138c49c24c58cf71c6988719869aa1a8782564350f30c4343ac2b249d3543c30cc752421a31cc31fd0b031d0b0b743d4931450c26a4352509d8834d486a1e439ee6b8504f707145c262638a49313144d4b29ee1354c431cc338d0f11712b43c48c7190d49c1863f87b8c316e32d4f12543cd714f0b74fceb42ce526c7d)))
(br 78
(k 9 15 0x28a4d4434c513308b4b425c9312741cd7026a8690749c8b14b494eb14509319692843c930ef21e9698a84841c659ee1ee41c41c9397e7587b8ef26221a5146284fc8da0e3bc25e869ee92a1295824e838629433bd0908697e7593e5584bc9b17e18677818e4d986424434629d626a1351f486a4a09b30d150eb314674ac3bc83892849d07095a667790d31509061a9649ceb27c2fc8384cd4908aa669d8a988ba461155253349c9b09a92513b455071de097434a293509e92e9284b89da2a838ef23c2625254514b045a9e4349724e9a84ba4a1de8a9366189289692731424649cc54350943c42c878939d60bf46c45c9291518aa488693508b21262a5a39886845c879de12d292a59274353507790f216a5a4a1de46c85842c87a9211686a9621a9398a077a964dc42d0f5249da2a99825e96a1a11e12722c879369a84ed4b49423c22c59486a1e4d88390f4ed1530cd72dc41c5149a8a498a5f84bc25c524b743d0708a96e77812ea781164ba9e9ea2e14b4d49884f5494950f04f54714927a5ba1e27a27aa2a2e7789d9491495149a88d90f2d226a9ea4a21e8aa0e4798621e21e45d2b12d3bc4b45853b41c90a120c326e478524c50c52dc23cc33bc45c126929ee10e5fa1622e4850913b2920da08f30d4951430d350778fa05b24c6191e9284948b8da62a0e758618838ef4b445d710988ca26630c8b90f216b8a6a18620e21643d7110f21641d3555c186a78ef20e9d84991b20e2668783b8932fc17e858a089717e8d8498c326687861a0e47841c87a9e3dc276a59335949a8faa4a4a18616e11e618935fc1ee43c932663b84ccb718693a2a1171de96823d0b22ea4842c2fd1b1cc870a48e614923c45a665b851d1709e91e2fd0b0bf41c13d23c83a9e4c50f24cc535cbb)
(k 9 17 0x11607d41c43cef11e21e86a766690914725609aa1a32886a2a11662a1e3ac1d622cc535c10d3dd2b1ae29e4cc21a62a1287a764d96e10f22a20e31486818a6389a84cd0f31472a1a32c8b2fd2726c11e13743d0d18a378838ef22c41c484ef09992543c8391e5d99a10721645814b4dc939169a84598a0c522d072fcd71250a293522c92a0e0cd22c22d3508599a928939ca869d61963bcae90d0ab8cb2fc5da8a20e1ee778cb021eab8d352c8f1b466824cbf19a86a4a19625687818e4985fa46aea0e0699769d9de1de8698a8493e072a1a7b87ba0e10722e4d89f1172ec45ce549c5743bd0d05da0e0fa50d2b51413b41c9e85d8faae83bc7b93e368838839de28e4ecf74352511728e24e24e7793e13e95883849c5b9de41d3b2ecc542441c8687798a20e26a1ee41d254349f10908f286315072ec2fc8b82925fa4e45c7ba1a729d65586b82dcd745c04fa4e45cef2ec3bc8ba5613e6ba1209f4cc7184dc77a6638d4943c26624e919de4ac2667791735c2dc7183bc9f12e938cd43d0d0958ef2ec1de23cbb45c0ca95a120368e32ec66a5612609f3bd331c6a4a1ea281164ccef2ec6b8938958778f735d3343424e35d3705d8cd24c918e353c24e3350d4cd0f05f8ef2ec48d0f0758cd2ec8791e21e868669431332dc499ae8ba6a0978ef1ee8487ba1a9587b8ef0668eb3dc334ef4349f0558b73bc8b846cef0ef2567ba125d823c4246b13e5d85950d26a21a4f99a87a4a08ba1e50cef09f4941f52b01c65da82494f721e9d80e32ecf713343d3709f0719565d84cd4943cef028e999de4f87184f9de45d0f4352705d11709f3bc87aca26611e8ba6a1332b213e939de908958928939de4f84992522e87a1a668878f724e4ac45d0d04fa8609ba4e4fa66779ae8a82424cc92a92574f709315d48c574f73ac1c613e99a4e87851475a5649424ca289b9d6478938ae9d68684ac9335d17394af)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch249 : ClosedState 0 238 (0x10001040006000000010000000000000000000, 0x105b3198411010000000000000000000000) :=
(br 152
(br 122
(k 8 11 0x7593f2fc0b519a5ba1667829a8593f2fc38ccf49c2d42cccf0e316e669ee19a49c75852cd31d60e327e5fa4e7783bccf07196a2dccd3dd4702fd2f0b533c17ea6a4e8582467199a7b8978274bf49cef27c2dc858eb12f0eb12f294b709ea965a89782d48150412ab4a7a669ee13d0f72dccd14b19a0cd5a53d30cef4ac152a992f17e17e4fc97986186538b89330b717e8d85351b4bc2cc2dc59854aa6a6a4e8585494512f46c52c97a162165f9d611b25e4e85999e30c669de0a593321649c812cc4cc166a5a1649cb51272564cc19e408ab2d4cd3dcd7)
(br 87
(k 8 12 0x19a49c7585f9de0b5334f70599ee19e19a7b9c63bc9f0a08c30a509314ea284996a97a3615225e31d4516a75830ca53bc514544a516a09521a5a99a7ba5624a2d4538549251531665a99e0bf5145a91b3ac7785145aa560b54cccf125334f735c21a5a8678d349431c4b838cbf0e333ca951435c638f70b31ae6789d1ec2cc958ef05a99e334e327c19a958499ae0972fc2d48d9ae0c71ae498f74ad7305499e598958bf19e69a5e0c74ac7784b92727418e3989719a15746d3d12349ce330d0f)
(k 9 16 0x1c65a88798a39843ccf18e528b18d30b538ccd05b85a966979ae1de61831ca50d704bcd733d0f0d73dcb505a9ae13e4bd0f0cd1a67798a09598e7ba8ab784e8cd091a566388d8669de43cc51f40b3186958928c51272d4d746c2d438c9f05a96697a1e3bcbf05fa4a2d4256978ef11b35cc53ac12b31d1b0c714509e952629ae8586b8958d319e5a853d4714535c9590b31cf710b0b317e314c309798a12e5f8c351c29e434a516a16a3d8868b52562fd2f0548bf16a95a161c66198e25e16a2cd0b3dc152a282964ad2f2165498a6ba1e10d2d46b838c63a568d86b857cc54acef01d6639ae97854c9798e959ee0679526285f86796a3d817ead92b26c152599ae978718ef0d725e598b530d0f55c930c727a1861de6987b90f31d2b077861a1e6987799a0f74ac8798e52877834d0f26c2dc63a9e9286b835ccd2667b8a394d43c3dc952d449c46c959de43c1ae7586b92b3bc8792a62834d0b071a8e1d60e62d50b4acc712f21619a25e63a8e0b54bc668a99411634bc4bd0b31d2b3dc12f254c50c509f98a8d9d618a23631d2f42c31c31cb53dcd710d0f618e3dc1ae4a90d3152f0c716612a5a8638d32dd0b0e30d32dc38cc70c535cc343d7307790f34c25635cf731c1de43cd318e5283dcd30eb1ee63843cd318e52a8a21e29c31cf749419a7b8e307ba7a1ee38ccd2043dc950e319a8696a0ea29435c2d50f1de1de16a6b9d64a87785aa1e8698aab94218621e29c0a0aba54a567b98e10f33c43c4acd32dc0a0a7e14e979ee95897a1e6388d8ef12b0b73bd0f30ca50f7095a1e2567ba5e0e331c879860cf1eea09524f419e5450f05295112f5f4cd3dd0d2d414e8d825e9598e758a389f82ac53aba6982a55d3ad2b3bc334698a912b43453c31c59856cc74ad2f186ae825697aba9ea1e6284bcf70c351c1d634cef0e33dc9f4953b)))
(br 80
(br 107
(k 8 14 0x15e30c4fca187121641c1ee46cab14e0f729d6329a12612e61a169e98e1071de29cc30a71ee42c29c146559ee42d2b07b9568398e14e2bccd25430c858f7046ca712f3dc8598e3aa4a23641c46c46d2b20e5b84f50731c16e7590719a0e61d53d20425c44850ccd18e3f86390f54c24e63a2e2863ac31c2a2a793d2047f4940fe25d330a8a664f50f14318663a5685840810e42d43334c73dcb507591b256578b50ef16a6188b8ef14e0da254f716a669ea0b73ac638cd07313e2dc518a994331c43c9288da560c31cc63a0eb181d6959071cc41cc71c41860e64b84f98e9e831d3d5050b2d418e3aaba19a2d48b90f2163bc0e62829e96a0e6638cd4ac25622c5198e07318e9e96a33507254c5)
(br 98
(k 8 13 0x1c614325a838ef27c9c8093594c341d0f09594359441d390838858c312b41c71a1e5aa7ac0816541c9594a638958778e64288b84ad3d41cb550418e538e30c709793b514c08be9235453941c31c1d69d94327a83863825ceb0d313f25e5a8e631d075452b61451c27d0b13945c334638d343c51c879513bc43c43cef4944944f8ab8d343d070c716e28c156698c70f23a8b188710f42c850838ef34c0d29e98e334a54ad5d031d4709f42c4e51721e9e82dd1721e10f1c639857471a1e3ad390a5334c74ac0e638d4f0538a334c66a567788787512b0c343ca50428ba12b21e638d3295450a54b431c6985299a2d25aa7a8392a12731c4aceb1472564e431c53ceb1434e42664b85a9d619a2d4c74ad4145c3ac18e3ad514e449c50cc727c28c4eca894131c544a08595512823f9d695a0e0eb51c10729ccd14118641ceb4e4ef0c30b731c294cd16a0b530d5143d0d)
(br 99
(k 9 16 0x30d6321636857c91a86b6a5641c10b4ac878da13e22e9589ca5a15e21638cc343d814f413e4ad432a28688688794310f434e309f21e8383993d21a27a544a096f06190d41c7b90f24c75aba1864bc4390b3352b03dc9f0f74e53d0d341c4bc29d071ee17315e4ed3d1752b61438c2dd0721e0f759c4389790f42d2b0730a71ee38d39174a6a8a4a843d2f14727c30c9310f42c4f4574a8a5e42cf71071d612b3ac256ae9ee43d2f0eb13d3dc9f0838eb29cc314342c1ee97853986868ea9288b8f70c349430d0d1431d624a434f712338c38c538538e330c254868ea83a7220e3dc334ae85792a434690b2a1aa087b87b9361ee838a74bc12e978a71c66187b85ba7e14e30d2f42d2b061a0e20e6983dd2f073136858858e330d2b43ca508b8f74f43ac7b861a161263dc834ac4bc4f5410a993d4e458d2b0c343c930cd3dd070ab94141c186b2a562ae21e959414f4e30930cd3dc43c858f7097a1643c930f725e7589e8cd12619a7b9069589590f10f10f30c930cd3dd0710714a30c4ac9e99a719020934ac3dd0712b07f1269e843d3d20ea69c64a88388b90719aa088b90f095a824bc61a0e49850c8392b334f70ab93b27c6184e507504e3434b5)
(k 9 14 0x87851843c972d5070a33bc4ac8389c92b3bc4347a8868ef4e42368b8ef4acaf12b20e12b2bcef3aca708ba5609e84b8b7544b54ad0f42c4e44acef21e09f41c20e4f8af43cb538c25e8b8ef10f42c25e1ea77a720eb14e4f84f8a74bd2b08713e879ee21e2167b85294e21e5987b9ea1ee3ad250a716329e858eb0a2a16878978a092f29c29e5052f13d28a87a168b82952f12f13e43d6f052ad24f5170b314e759ee9584f4a51392567a897a2e24a25e959d61d625e9594e21e48c958a392b3acf741cb708596e10b15e95a2e10b272102b29514ad0f022e9e9025ba0e10710f13e9585b94a409ee5a843c47a0e3bc4ac8b8286a393925697a0e13941c1027aa567794e08314e45c87a568598669843d0d29a1ee38c950ae8950a89ee86a5612b1de8ba1e52843c539de09f21aa19ee9289583bcf702ad2b3dce327cf510b04390b4ac928779074344ac9510d1074e49594a3d4a714308795e4a87790f2947a9c661809742d0f0af45c7ba5641c41c4f4f738c1c687838c9f3dc3dc71a0e4087b841ce35349510f20e20e7182bd2b21e20e38c9f3dd0d2d4cd))))
(br 160
(br 122
(k 8 13 0x20e21625675875a0e408e506b96e0a342c7b96614b35c35c35cb342c2cc6b9ee9e90733c12735d0b1d641c4e441c7593e3697e09596e9789e84f4974bc9589e9ca6b8eb1472562ca6b82dc57a7a72a2e06b92e9f8a312b3ad0730c30c3dc839a620e0d341c4aa5a4f5470f706997e30d074e43dc598b293d30d2b10b095a161654ac2bd3d45cc30b71662169e99e7294a22e22e9589c89f25683813e26cf74ac42cbf08597e7184ac9c8f734c67a0eb382bd1709d41c3dcd304e8e238cbf50c39413d27ccf204b309393d1023949d14b072a969e99e08127449ccf41c274eb0bf19e2861023954b25c4ad331433ac12ab68e50b30b345d3d49d0b1271272169e9073dcd72d420c3bc9f0998af45c29c38caf16e7782bc1cc4096eb39433dd2b12b16a12a5785aa1616e7785a9ee6b8254b50d727a0ef1ee408d74acb7224cd)
(br 134
(k 8 13 0x15e1d65f88b90730c2fc6189f0eb1869584acf71de6690a1de15e7b92a19a1ee48c838cd51c9c818e9da0e2762762bccd3dc3ac45c839861121c4c719ab2a5652835ceb0af1261ae67a2e1462ae2729d92d31c274499d683835ccf19a7b96a0bf1ae12d35c5a86b99a9983892e19e63a2e1ae10a5749c94625a2769c8a884f92f4ed2b12b35cc741c22e669de1ae3bc4b451c9c92b1ae3ba2e0aea764b53905a95124c9da5625a6ba0e7598a0579ae7585a8294c318e3156504d8eb31463aae18e33caf45ce5)
(br 158
(k 9 13 0x718a38a1a56638838ef2163dcd71271c64ac858478548af50cf71472567785b87b9261de3dcaf35ccd0d70d717e5488d8f72ba27c22e41cc31171de3dccd4ac855942fc33d0b0d317e12f34cc341c2ccf711b20e0ef20e448f7575471071de3dc20e3bc891eeae830c8110711720e3dd67166ae838952b2a5652831ca90599ee13b25ab3a0e40845c83ace22e25a41a86a38ab92d0b31c67b8a18b1a762aea9a0e4f846caf0a19ee9d8548838f7205654ac41c8595310b1ee9688d8f72bcd72d44bc33d0b127216276186b1a0e4f88b88d9072d2112aeaae4b5471071de25e334719260972ba638ef4ed2b0cd0cd2dc5a8bf09d10710722ca919a49854854aca969ae6281a62ca62a5e5b8a18c531c3142949381c4a54bcb30939662ba629c6678d70c30d30a730c186b298a4286b85f1164986b831d5724ea192b2bd17062a4e45c2cccf0c31ae38c30d171270c318a8b85999e42aae0c518e8b8628c735c9342ce5)
(k 9 17 0x1391ca9382d4cd3dc35c28c698eb15349c3ad1723638cc5013e7192a668a51391ae27235d650a30bf49d2d315433bc12e5b91b1d60b318a5b816630d3f1a65ba1609d166314b73ad2f06694e3148585f9128b85385498a778669ee1de2fc12a394d731c1d663828ceb35c395171de6285f13f0f751472aa228635c42c8b8ef314cd11b042c75a5e6298e18a29c638bf0be335170a88e319a629de05aa86639ee18631c6685495119a629ae1ae2a238c6b98e72aca49818a639d61d67782d4cd05bace50cc73dd3b0778f71ae668ad9510eb1de3dd5d294186334850a9295651671171ee5987b9ae1eeb283888b8e30cd3dc955b4b508d8979d645cbf0a92ce63838cbf1a65982a49d35d450638639ae759ca57a5609325635cc705f85f88130c8559418e9c88106792d2fc25ab38d70d7254c72a5450698a92fc6185f8c351c18e2fc31c89515390618c724c3ac63a769594a2724ac4ecb292d03dc67a4696adab389684992d5b543067a5a6b96a04e94e2dc5b496851a8a33ca913b0d31d61469f92f0679529dab650c670a90a30a933c2a52d5b4714e418e9d92d13b1434b47127c3ac58c618639d6594146b2aa24982a44f94631c1469f92f1de75a7695831c4e8a308b07f28c67952498548b8aca50c28ceb4b4d731507))))
(br 168
(br 87
(k 7 13 0x1231ee3bc254a283ac878599ee978599865284a85f8719662c96a0c338ce504bd1b1ee5a95d09f25e4a83acc7394894ac39435c878e508796642872a7233459063a564e42955d1ca44a4a21a0ea928e5071a560c71c695838d5d49486a1e0c34349d0639d621a879ca52812f35d1b1d63dc38c7bae22724a8878eb3952b04b87590f4e5711ca92824a9ca1e3dd0d2d471)
(k 9 17 0xc32940bf59c598759aeb696a0e212f3ac4e46692ab698a26610f1de5f8eb4e56501f4628d75bcc70c525d45031cd742c2dd0f063a5e759ca958618c516a83816418635c972722725f86b89798a758e2b88678b518e0eb31c970a516a669020d73ace549425c6687b895a0e43d390eb1de3dd3343412f41c5999e14a21e6997e21a04fd1b2fc2fd0f1de95877a1a2724ac86a0e4e9860ab4accd0a708799e34cb32043dc50cef0bf0bf0bf18a5a8858c534d0f0cd18a7782d4cd3dc72a5617e3140d350ca70b538c629868381657105a9863348110f395250ef20e0b5334f713943d0d55c8511b0bf16a8785a8c541c3bc8d831d2506b98a86a1e0878eb294c50731d65aa0ea981ae4e9de18a28e31d251474350f15f13f09d4acc512516a4354741cc30959ee8583bd430c5061a7218a6ba868390d07b9074bc41d390f721641cd707ba9620e9c89fa9e87a4a0d32fc1662fc9d30c2946b90d31c21a6399a0c349472841cc317e0bf1caa190d31ca50c712f0c7146ae90d1ca878ef04e9468398a3882ccc30ab3342cc4496a40a56b2825e629433bc29418e4096a18612ab698a0cd16a4081ee43c712946296d5c5650d71ee43d450eb0c31ae879ca958b28628a196aa985a98683806b93a5984b87b90721e30d39294715c42d46690221643ce54940cd3dd2b0c716a2a662a0e16a2fc9ca1e86aae4987b85989798a50cef0c309796e2d44bc4f98aa786384f98a0a74bc77986a1a0e1663342947283dd2f50cc7077a8621e599861ca0cd27c979121d612e31d0f0619d612e63a0e1a6778e262a5618a09598a8390f54c1d68390f2860f733462a564f82566384f9d683862a1e3bcc34353b))
(br 64
(k 9 15 0x16a3952b20e1862b299861a8e9284f8cf21e1172dc43c838e32d5670c710f3348f09d1a6039a1e6796a598928e519a2162168782dd0b224b535d3d08596e11720e43c778d613e3bd4330c4ac49434c16a34d5b33d3d43cb321443c3346796a11e11751c2caa7a563954310f35cc70cd16a6192610f1ca678c7063a561ca16687a7aa982d4cf12b20e638cd27c46c93838c9f41c8784aceb1a6334ef30d3b11703dcd32cd0f10f3bc31c6189f0c351c87a0e96827c6b93a34c3dc0cd27a959ee69851d071666787b88903da2e41c4f50b33cd72d439425641c8935c1ee6688392735c9f0e525611752cd742cb70a1a8e3949584ad0b22e6b84fa0e075a8e8392b3bcc33d43947a85999e31c166428e51ea618678c72a424c428a18d721a4a9251ea668184c70e330c14a3d43d4d72dc6382152b0779667a9864e841c86842a4a2163dcf52dccd09d8934ac8394321a1c641c8692a24a434d7067a4a5984a83dccf2cc42c7b8cf35cf52d4591251a610d27610b20e6b9ea6796a1ae2a438c4b49da0e50c6b96a6387a8a513b1074b435cf52d4c31c571)
(k 9 15 0x5f88d8c32d41c63dcb52cc1ee5a9ae21e18e7198a9580952d4c54e5070a7a6618aa382cc9f18620e48d590ef21e5f87b9d69ca4a1392d4638558b309f25e5a98a8689283dd252a44346b8878e3143294294a1843d2b35d252a4c71250838638d34ac9290f4bca52fc12b43d0d24a1667282cd2b09d49431c3bc9d43421e869ca529861073ac12f1868794a2cc791171d643c50c43d2b3bc1ae87853d0f3bc95a4a1173bc87a1a4e8e506b871a1e92838cc70928a343cd74ac24a9590f06ba5643ca312533cef0d721e10f1aea986ba5e5189799e8395262926077a4a20e5a99e07bace958718a941c3dc3dd2550c2d50d31c31c25e959d618e16612e31d2b4350f0d312b21a8784345492e3ac69a5e7780934acc72ac3ac25486a7221a4b96a25e57413eab92b494a941cc505a9c643c2944e44b8e32d5070d33bcc34ec18614331cf70698952ac528a31652d4294a9315070a516a10f0a53bc9d30c1ae8b8ad8d743c21e2949d3bc2d5073150d4b41ca6391b1ee17e17e30d433bc13a38cbf0ea04998e9792a17e1c6638c32942fc7b843cc338cb54ac1ae27287887a5e5f84f8758f74bcc707b9662a63dc879ae38ccf0598bf274719869284e835d2b3dc7188b90f1de1de43ce330c13943cb30999ee272879ae38ccf434af0f7042c839ae5a99e11b35c4e46b8f620e4f850c9293a1a667a5e13f27c11746d4335d0b2fc2bc2364788b24a5f84a8e313a394a505f88b90b1ca6b93a38cb530cf5))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch264 : ClosedState 0 238 (0x10001040006000001000000000000000000000, 0x105b3198411010010000000000000000000) :=
(br 82
(br 144
(k 7 11 0x3dc2fcf50bf41c17ea1849897a5a83850c4b4c5504314834f44bc639eaa38858f50c527a18aa19de14d27a5a8c50c5246968cb12d27a7aa0e4f85f8598bf3d415e3e87b966314a182829da4e2828ba7a1431669e9ea77848c22d4309327a62a5a25a50c9e9ea839762822cc17e2cc41c7798ab0aba1ee2fc3bc4ecf720e18e2fc6587b8ef4ec3bccd5854316612632cc54f52b)
(br 152
(k 9 13 0x12e33c42c2564d92f2168798e16633c43cc71767b8678494cd18e7b8ef013e4da7a33cc543d5704ad2f43c1de5b84f843c9f3bcc505d9333bc7199e1360919367ba5638cc71a412b4f418e95a5e8784ac8798a7786787797610f26c7198e7b9269d86382dc939de5d8334ef1667b84f9c633c3bc43c8f0cf2cc43c5d8e32fc51043d473bc3bc71a4e3dc1ee958e331c28e49cbb1c65f8878879c6678e2578535270a0a560a092738cbf0e30bf1c65b822d4f1c69399e72a3624e2dc2826392727c12e2fcc74ad0b05b8a090b4fc57a567b81ee9fa4a4f4205450c713d28a4947293a2567b8639c63d84f49d14f1364f49598a17e678a683892e256639c64f83155d27e2565753d093ab618e2dc955342dc4ac6298ea2a16879960ef13f3dc9f25e1ee17ea38bb0ef0ef3dc9f0bb42d610f723610b31c7785d9eeb0a4a0e32fc7b94713e05f95338c2ce5fa16938f71273bcbb05fa3672a9a29612713e2ecbf12731d0b0939767786589390b2ecf74f4f5)
(br 160
(k 9 15 0x15e5d8e549c2ecf709f14529a28a3e8b309325a6297619a1274b4c51171ee15e93857a9a28e3dc585274b4bb50cef0658bf18e1466287b8c5254710c70cb0a331d4513b1966283155d254314cd224196b385b9171ee59897865a2e7284988b8f732c18e8b8659ee3bc715940cb42c7598e1d697865865a168b8ef5159102bc659eeb387b96631445ce513b0b332c3dccd077a7622e6598a22e72aba1c62dc59c6298e16e19672a2e286314ef04d98e33425c409967bacab0a5602ec95956ae86598a0cb18aae92a44849c7597e24c31c5da76067ab6b3996067a9e4984f99662831c6292618e16359cbb18a9d8cb51427c56cbb18a5152d64455c9d89589f32c27632d6729a4b4b515712b13e9f86785da7632d391570779769d8cb5749698ab0a0e12720e5f8638bf0bf20d47049c9d94331c5fa0e1968593e0af334276a198e20e3dccb4ac4ec96857ace09517e388579125341ee41c77a76b0a861de15e939170af3dcb32ec2562ec2566590244831c67a76286968cb1c424c65a9a22e196b388383f9ee2562ecc709693b3dc31d0727c5fa861ee59ac25a842c9f0a19de1c65f84088b8ef1c4b32ec3ac2ce50c892168b8ef0b33dd2b5940cf20e2367792632c8904f996b0819e276838ef24c33ccb2255d095a7621645c4acef594713141d65f885a4e0cb23c24e389661968599e19e15e5f8cb0cb42d173953d)
(br 64
(k 7 12 0x958e331c4f4cf0c74b44acf507b92d21e9e99619613638c6599e72841c31cf505da763d525565710cf18e13e27a958ada1e394cb04f98e7a912059aae678638cf1760ef4ac4ad0f5942ec2cd0f54c3341f4bb12331c9f4ec38c8390f19e1071f45997696841c9f3d40c742c18e71a0e4f88591720e0c716e42d3f3dd2b05ba4a41c25663ace1c64948f1668799619e19e19e42d1712b43ccb39561)
(br 176
(k 9 16 0x1263d41967b9074e41c63dcc71260fa0fa2ccb709f8fa50cc707d2865f996958678c70858ef20e5fa5a24a41c33cb324c24a41c7b01f49d1669283e8b34ad65059a7e49423c59a7a859968781c63e877aca1ee43c77aa69d87185fa0e05baa64a9de968838b31de2fcf52ec19e49843d3d05ba1e959960b2a2e5f9ea7287187190b43c1c695871a1e578a383bce327cf501ee57ace50d2b0eb0e325649d0b1ee25a2867aa0e4f89289693b41c27e5793b4ad0f31c1ee3bc838718ef20eab93e15738c42cb324a41d0f33c3dc18e8590727c42c8b9071ee9588583e8b34ac83a1e658598a989f4ec22e9e90710712750c499de9685f8e306b12750c2fcb33bcaf08b97e38c27d0704aace0f720e96a86779ea0c713e9d83dd532bd2b2ec4ac878a197618e45c7b8629de1ee1ee77976048d574fd2514b0c529e9f93b4ad0f59418e95853c9d92d3150f095a1e3bc4acf72ed53063831d5733ce3063a867b8266b2867aae92a1e1d619631c4ec6598a878639ee18a77a5627632c494f525a8393eb882fc830f712d1ea8397618e32c41cbb43c2864ad1705985797e18e71a4a0af196b385f96627662a568784acc7055a7a4accb3dd65083038caf11e63892863a5629e4ed073150f071863a568787188785995e959ee5daa619e3ac38c11e314e34941ac4ec6598a95a1e12b12321e7198e7b85f89d92d19625a7a98e2764b46598a19e5aa0e4fa72057a2e15e23c5992b43ccb0cb0e314b23627c578cb0b538d0f4f422e13a38d0f5952b11b22e13f594e33d4bf0b308790b38c42cb355ccf39471)
(k 8 12 0x31c8d8658bb3dc1ee5d843c9331422e3dc96976a19de0728bb59c9d88d9c6b288d91708b9767785d9ee4b5433d427c18a878eb4bc27c17e598c54bd5d0ef22e3dc38c5797e2ce1ee38d4331c45c8782cd0f2747182cd0f3dccb024c65b0a878ef3140f726cc71171ee659eab2a56062a763d52f06793e4bd3907198a32d5d14313e09d976ad9434bd2d41c46c4ac5d9de25633c5d9ee2661c631c678c54fd0f08f13b3143147957450c43d5307ba4641c8793e1ea16a7b8498f53bc20ea3a1e97ab209198e758638cf3dc3d43155313b1ea4fa0e08392b314930bf2bd0f4e525))))))
(br 64
(br 114
(k 7 11 0x13a2c28584c4e31ae13b4949896e6785382568b892a166b92624e33d3b2ec49c27aa989293a24a679ae12623624e46cf5256504d719e8b849898a1e29c59c9289293d21e21e71a62678494cf08945c4f467a1e42cd72d41ae8584946b1ea1ea4947d09d0f51f4d75841c629e38ccf14b2826ba3643d312dccb)
(br 122
(k 9 13 0x1de419ee5ba8e1c60fa285070246b09ee838ef2dc9f0449211429e87b93d4c52b048d0727c25c838b293d3dd2b32c07ba863d95341c2caa1a2e1071eea1921053a0e484a10a69ee98a5e14e38c46c50d1704b5433dd2f20d470f7096a8612d50c57d3124e658e342c24e3ac9d94357c96a0e4f82762163dd3f08d90b1c6afa8638ae2484484a108599a4f45f5454c52b31c3dc518598a32d423641d5313e0a31f45a94227a908778eb16525e8d94e11228446c46c8392f3ad5315325e5993a0a7a624f51b12f22e7589293d262a5a165b8b28a78a98b74fd730a793f27453a9609e912236b884eac2b2a2e051abea989f41c14b4acb0aca2962aeb08ab54cf70a7a665145857309992725d5f42ccb085a6213e4bc4993a2c65a853c9fa36027453ac29faca8b85155341c4fc90853a362428389089e94d4c4508cd3dd2f08bac285ae6143256b2850a5e12625e27c9d41c2a68392b11e75850c97a0e7b8448a114524e9896142d5f31cd7)
(br 90
(k 9 15 0x3dc27ce302cd3d0f74953b07b9c60fa83a5a5d8cf07ba562ca42d0f10735ccb05d833cbb4b50712b13e10f17683a5a7187184999a1265d90622e3dc41c24e349ee9d883a5a1266384f99e5381264950f33cb31ae1071431667ba560f719eb38678fa2cd0f08b90f24a41ccf08792520e458598a719e4b9ee6b996b086790714324c4ac1f50f0a0a36127236a0a2e43c858b285199a4852b14141cd732c8907196e1c61c60e22dd6341c9f0e30e31ee41c9793e09f38c7107193e5ba560931eeb0824d4d41c1cc95827d4d0734f50738d0f0504b093d45c838f74ac1ec1eeb090724a0c738d3d1a40e69ea168799620e1967b863a5612b3dc71871a0e4f892865a7a24a0b35952b14d41d6143ccd07594e27a585250f70f721e9e9c61ee5b49287b90f58445cb0a8222e43c7b88791b17445c731d69e9214ac1ec4f84f84fa5a4bc27d61534a08a6a7a8397605b976a6828ca70a32ec5d07bac2928758f714b43c3ac87ada1469281750f4f490845c7594e1d643cbb09ea8632c519eeb087587b9655843ac7b88b8f75953d5052b04f5412ec5049e9ee839ae50843cc70cf29c5984ad2f2821ee38d25087ac29ea7614e25638cb712527a7b87b99a1c62dcc708594e3dc24a5354f1534f428c9ea565d9ae50819a2763353d3dd2b0c713d3dc6784f4f713d31c679c618e38c4f4f713d12738ccf1ec4f4a6a16878a08a095333c8784f55312713d4ad413dc27a534a142cd732d31)
(k 9 14 0x4b8f743c6b9261ae6789384ad613dc1171ee38c8f4f423c22e47ac277a5a0eb3dc43c43d2b1333bcd724cbb06ba7a21e1667b87b885887926599ae959960712c2598859071071431422ccf74ac0de59859a5641d0f32c3bc3bc7b9c62764bd0707193d1d6779075840a192b3dc77acab094e10e1ee759660b71ee9590712b20e7788b8f714f1334acef20e759425d90a08b90f32d2b0cb0cb215070cb0959962ec6ba0ea081265d84998e1ae65a562761ae65a0e4483bc45c778a0a0e75976508638a119698a8a0d71571ee35d0f24c988a11610f724c6b99e10b2626b88790a5b81de99ac20ef51c286478b31de7b875a0e256266b09ae4987b8ef20e2964cd652620959de41c584f73ac8528411b5845089193e4bd071330b746c46d073bc41c6788393e4bc2462847d08f14242aba25ea59ee9d97625621626c6684d8cd50c41c8590f35c46c8584d8cd43d3124c43c55c95aa642c98942638838859ee20e4f81f450a0e2962ca9f9ee9584fc538cf52c2c29fa0e0a5a56b29ee2be859ae1ae1ec25c7b84f56135d0b13110a35cb704acd74f4a293f31d0f32d25))))
(br 152
(k 9 18 0x32c5d8659ae3bc1414ac9198e2ec282959967b83bc5fa8e87885863a5e3bc504659ee216878504c716e28243cf708792b3dc859966b843c779231ee958bf2ed5d10b12b1ae8d8f70cb0ef2ed4b12b1ae42c778658d71767ba8225e42d0f4f414f43cc710f18e50838c638bb46c2eceb071a562ecef07198e2ec67a1e57863863a1633c17eab89718e2542dc63a1687996a28678758a793f3dc35d4128443c7b87198e33d3b0959ee2c287816e9590f4fd0b12b10b1ee6ba82658638cf03dd2b1c65d838cb731ca106ba3613f4acf721e65ada0cf4ec3dc6b885a1e65843c6b99610f32c710e319635ca11753d2d453c43c7b86b89d9deb0835ca287d13a2d4a10a71ae3bca995e1ee9da9e1ee719762361c68792f2fc13e1de5da7614e10f4ccd709fa1e7195e6787b8a78f72166b87b8e30fa2745a82fc71a8a1c69f99e8799692853829e9e8cf43cc70a7a1619e2164bd3d43cd7095a361ae504ef0718479369e84bcd733d0f55c42c2164798e18e2ae4ac16a9e9c64fa1e29e14e958939c677843c43cef5b492846c8790e9e87109b23cd72842567585da3633c2ae4d863a568789590f3bd3b042c9f256638cf08d92742cd70c709590b4f4d709333c24627a71aae31c9393e8799662855d2524e07197e1c6157282a796e49ccf0b714f27a679ae65a361ae75815e718bf33c0e327c67aae35c9d98a28a09716ea2895a7a3d83149b27a2fc28aab9c64f996879ca17e12327c2fd2f06ba964fd0b27431c27c5b9ae23627e8597e5a89385d90b2fc17e32c9f0bf1de5d8859ae4e88d8999273dcb55842fc859232360bb3dc42cd75852506ba3642c49c85abe0d746c85a9623642d614f42162169797e23625625697a16638ef514f5)
(br 144
(k 8 12 0x9597e24e41ccb04acef2dc939072ec3dc5d87ba5a0a99427b88d850c35c65a7eb69eeb0a5627e50ca082ec6bada33d2d41c17e33c7111b12d41c13f38c9f17685af207131c38cbf07ba5665a86176508509ae9e96a08b8919ee5d8d750c176a193f41c3bc5d8d70ef1ee1ee5d87b9aea182fc63a5e54d075643bc2666b9433dc31c5da0e9687785d8d745c2965d8d746c2dc66827c7797696a0e1de46c8b87b91717941d5f14322e96ada24e3dc8385a8f751c4f85a97635d614f4f5)
(br 80
(br 160
(k 7 12 0x1231ee6389f8af32d2b0839963dcd713d25641c4ac839de5d883a8a09f3dc18e8b8b184baca54cf70eb22e0cb334f71171eeb2ac2958658bb1ae27e9392d41c18e35c9f25e063a164f8174a71c65d87ba5610e32c5b9aeb2a7a5a82ec75824c418e31c445ccb31c42c7595335d2b14f1c61ae29d2b3bc1ae65927065891a4e9c8938bb1aeae92d5850710b06596a8b875895a2e13e8598e41c22c46c8711e32cd74f4c5)
(k 9 18 0x38c28a9ca7a0c7196a2a5641c27c8385d8d70cb1c6879390d70d71c687ada9e96a0ef38c57431c878ef51445c879969589c85d895a1ea2a0e10f46c2ec4f86591b35c1cc7188d926878ba9e98a09f1de13d20e4e91e5d89c94527a41cc712b27a5b9ea09d8ef41d5d27210f31c23c5790f2ed3d0cd0859ae41c4f4f732c3dc6b9070fa274bb49424a21e1ee4cd6d24a95aca10f4ac43ce320e9c82ec6ba9e27c3dc5d86392618e71a1e0d725c3dc8ba5a1c619638c6b0cb18e196196859c64ba1eb2a7a5a8638ab10727c49435c87a5609f156958e33bc4b02728798e21e5b4d74ac4acef20ea9838cef20e93846c9398e23629e27d0b35c31c24cb29ae8b907046cd725638cc70d720e18e8d89b06598e5a9261362d49f43d3d3158112b1ae43c12b31d0f0c71966b87793d0ef4b4bb1749c8538b293a1de41c1ec5391e20e35c7792616e46c558fa274bb19a10b2dc42c2751b35c8389e9ee65a4a0d746c7b85d8d745c32c6ba1e21e3dd2513f13f1766b82ecd73ac2ec2dcc745c196638bb43c21c27ca993d087594c73dd2b0cd19612327cbb0bb1cc43c658b713e63a0e1ee21e9e89184f9ee12e27c63a1e9585d863a1e2a64f49f41ce32d431c38cef10b057c96916ab8a718e2c693a0e20e7793e20e13e13e6598e3bd2b0c70c745c1ec4f49393e8388b9271c641c959de5d838c4f49da5663831d530b54f49305a9c6494778c195741c21c639071969593e8780eb41d4710f3bc1de558c746c8710f2363bc9584fa0e3889e90723c27c559966b843c838939de4f9530eb050cc71ae9ea2e24a4ad0f1251c64acef5953931454c1068d94e42c66841c7196e27c3dc4e84e91e6b98e0d718eb28950d713923c1ae23c933bc9d07b07b9c641cb72d4bb3d561))
(br 160
(k 9 14 0x25a5f8e316ab685f8c711732c32cc507798a2bc46c2cea28c545c7b996b6a561ee57432c32d5d1c6a289593912b1ae6598a18a27e3dcb18638bb19eada5a12b18e46d4516a314cb5b5070af19622e41c7ba5a2d462832cd70d71de32cc50cb3955d4f41ae2ed2d2560bf093a86214bb3bc17e42a56b284ec4996525a38c49c96a867786593b0ef38d2b3140bf15e5da4e16a7b8578cb07b90ab286596a0d745c7198a95831c5da5a32c49c33ccb2d44b44ac49c9f1272366b99662a0eb689588591720e3bc7b9760f72ec2565f83dd2b32c23c42c7788594349c8b97e5d90ab2838d6709d8cb3dc718bb50c3dc45c8397625665ada13e2ec0cb50cf74ad652d449c8b8959472368384f9de22e8596d09f10732d5d067a1645c77aca62823c594c5216678314930bf2bc65865aba23650cb990b595173953d1c415e32c48c7b8cb0cb35d5d4ac1761966baba8389d89588b90735ccb077a8619a32cd73dd3d08b8d706b9967ba5617e08f1ae389767783dc8b9760cb17e8b8f74ac33c11e389767790ab28938f705d8d745d3d07baca4ec35ccb4ac25ab385fa8635c1c64f496ace50c4b4d71c5072d40d746c49d0b0bb0cb35d174f4196638d70bf12632d174ac51c6b93913313d24ea1a2e46c24c9da567784ec65a5619e49d3915313949c1c63898e4f84e4aea764b4bb15725a15624ccb35d0731561)
(br 176
(k 9 16 0x418bb0cb25a6ba0e18e4ec35ccb4ac3dc778969ae276638b70d732d5313d0cb4ad0b0236838ef07d13a7b9769d89c92b042c8f2dd0f0f710b2dcd732d251390cd10b2fc45c8398e41824cc708d90754c8596e6b81ae8daca2540f62dc8f12a17e3e93a5d9ea0cb4ac32d0f08b88b9ee3bc839ea5d832c62a560f545c3d5072ec4945aa1e9e8cf0958958f535d1b1431760d731450c62a7a9585f8d73d517065a562566b823d431ae38c959767b85f86789332c314e30b51ae0d724cc54ac35c21cbf06b926628718d733d2543c11723cbb0e30e350cbf12712722e5d8499ae1268792b314ef59432c314c70c518e9584ac838b531c11b20e9592633cc543c41c5a8839ea0f53dccb10715620e6598a24a41ccf35c1ee47831d0f1ee9588785a8f53dce312b11b3d4d71270f53dc33c43c932566b9de5daa61ee17e77821e3dc7790723cbb17e32c850879c62ca20e9d97619e5fa4a20e20e67895848d3b25a838d73dc25a878f70c719e839c65a8778639ee24632c6389e9272ed073d41c649455c32cc74ad0f0679c62a631c8792612748c87a761262729186390f38ccb25a83883896a4e20e19454d571074ad0f3bcc527c2ca1761c632c67a1e62a7a17e31c35ccb032c9f0d724d0f3152b0d704f8cf43c6b98a2fd250d718e11e22e5f8d72ecf542c71)
(k 8 13 0x25aa391b2166385d9ee1762fc35c8b84fa1e6284b4bf18aa19de1ee3bc6585d8e31ca5f88d98e2ce216459ae22e17631cf70ef1ee42d2d0d71ee13e1ae858e32fc35c54d5f31c3dc7797617e72acaa19ea1961266b85f8879171ee6590a0879aeae92a27632c32d6d2d432c3bd3b08598e3bce3054cd71de498a993e8798a1de1ae3dccb09d0e32d49c98e7aa5617633c2fc3dc7198e12d4bcbb25438c67897a5a5a84f92f15d54c43ccf3143dc5d9ea838878ef08f3dc8387a9ae15710f21d651ca1de43c978e52bc55c8d93f2727a97e09f43c4acef20e10721ea98e524c1764f8959de9d98a1ee0e521e5f88798aab843cc524c20e5d88398a9d843cd710f38caf33d25))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch281 : ClosedState 0 238 (0x10001040006000000000000000000000000000, 0x105b3198411011010000000000000000000) :=
(br 80
(br 82
(br 134
(br 135
(k 8 15 0x3353b31438c8397629a5b84acbb05ba563bc839a6a985a841cd32dc38cb298e28e4ec958478c734c6698a3487b83bcb31072dcd307b9662d4cd0d30f72cc71812a1fd533bc5f0334ef1eea79265d8f620e0f655ce30cb09b3bc4ec91a0e133634e30e31de44ac20e31665d87198e2d254cd316533438c1665d8669c6c68638a6976334895843bc718b318e18e628b49a6a8a9e0c553c658ef05a8fa24ce34c431431ce32d21231c62ccbb0b3126668ee0931665d87b8b734c24ccd54d2b02ccbb1f43345a9269293e07ba4a5984ed5d29a34d070bb05baba9d89da729585992b4c52f063a562a6838778a394d41cbb0ef20e20e698cd3144b424c96ac21269892b38cc3)
(k 9 14 0xd345c30d070d309796a669ee15e3144bc38cc331c1de3dccd20d470579270c5504978538c530d17066a4e3ac25ea99a61864bc938978c31d4c741c1d4334833dd39069829c6299a939de04da863bc7199a7b8335271ee3ac1c69d9432462469398e8393e14113e30ceb033469a9618e2bd4359416a5796518aa08c302dcd352c9c8ae84b98a0c726d655052f45c0fe163242a0a5e27cc70a99392823f8595414bcd306998a31c4f9d68385b8af0934bc0e22dd2f1d44f84f84f90a07f25e5989f10a5a81d52f13e638978a78a793b4bc5a8839d6a996e698638a895e16a418578b312510a5a93e668a99967ba5624e256758a08a0a9e2bc56ca18b2a9e1415952b4bd170a71c645c1662545595e1a638c5986692a4fa562860b35945a4aea622ba90a9e09718e2dc57ad22822824853b57450c25d4b081505654ad2f3dc286b287585952b24625675adea08538938f62422a24b56518aa0a9e1432564ed4114f4b438c9712748c9f15d29a484256ae93b25a29a5a8ae98a0831a6b18b1a5ab2a8297a0e22e26216e90a5e0c345c14f5047117353453d214bc7707b16e0b2a8297a9a25e9091207b49ce30b71470619d69d92713b5445852d282388979431d649d4d0eb12f2824b543485073bcbb))
(br 144
(k 8 13 0xf71ea0d32d461a0e2363dc50461a2e2867785a85399a12329cc318a8383bc5398623645c7b98e7aa8e0f742c7a82247aa86778668a192331c31ceb41c9f12722e14329c559ee1411868b8a19ee7a8a692d18a3d44b52f096a5e2247aa8677857c91ac21de27c61a864f41129ea820eb5843ac61a9a186a194114d28697ae60b1a5e25ea79432c2a6941147141186a1a7a968a19512820f627c6192d2829e9ea839760cb4fc31c778f74ec3dc77883a5e20e3dd85544a0875866a7e1d61869fa0e09f51c9f9ee09f2ec29c5d98677ac21ee4fc1764f852cd34bc3ac838ef30d510c71763bc7b8618c717675a827a831c2dcef12f3dd3b0eb12341c31c27d3b3dc2ec27cc50758d327cc33bd615741968584ec7a93e1ea9f9d60638d358c658f55050710b06993e42c7aad20cb20eae8f5504f74f52b)
(br 74
(br 93
(k 9 15 0x2621ee25e87a5625e8387b9073bd7307b8ef25e9587794125683a7615e43c1694acf721e1414ed0727c0a72567bae62d29da5e9e8538879c63bc1de718d328283a5a11729c7189789f41c20eb992d3bd4d07b92d29c3dc87a5685842cc710b3dc83834cf720e4f84ac719ee578a089f25a779ea10f1ee718619de1c63bc27aae9171de8384f5071de628838ef3d5410c318a13931c31d0f1de282838a090b20e282979eeb987b8778f74bc585074ec13b4bcc722e0c331d0f0c30c55050709f21e504858aea5e7b8f54f52b0b30f53bc25d0734c7111707f12327d070a712b14141c9e93e7b871827cf74ac1c64f8c341d0f043d2720ea69de12f07f1431869794e83843d4f2560e20eea6a0e77ae61c614d53c719de286504a2858c979021c6b0a9a83a5a22e13e8384f9ee29e45c9390725a779ea1ea45c8787a9ee85827c53a7a20e1c69e8d20f750c8b902668f618622e6987ba6222e7a818e27697a1e12f20c918979a67b8978c73ac5b020c69a5e27cf758c3dc87a163d52b04f4f549c7b9c629a38c53d312563d4ef061853d2317c63869a5e2d83d8830a092f5cc7f0918d31fc8118e1275044f9c6b18978c31a653c48c968969865056127aa684b87f1de27ca084f8ef30cf541cb7)
(k 8 15 0x4ac8780c341c1ec979de4b98a75843ce30878a99414acf70959ee43ce332caf01fc9e8f51ecf7095a2e41c22e95895a1e858959070538b34f47a88b8eb4ac838fe25641c973dcb70838ef1072dca721661825d2b12b43c0e2959de15327a9c877a5618687a0e629a61a627a3d4a70f514e7183dc8ba7a3d429c6987aa8212d27a628699ea3aa0e9c819685a7a3d471862838cc318aa08a741c9f0e30ea1ee41c0e6918f738c9f1231ee42c7196e2822bc4f99612e2bc3dc628e32dc2bc41c9f32d4509d8eb25c3dc7195e0eb0b21a64f8e61864b8e21a638cb707b95e65a7a95832c4f9c612f186839a61c609f1263987192e628918e32bc42cb719695a1e63827c87a621ee30c6287b8718c543ccb4ac1c66188798a83877887a6241d4d07f18620e6288f12b13e43ccb4f4cd))
(br 64
(k 9 14 0xc30c334c30c3d48393e4ac38d0f31c20e3bd4d2161de41c98a5e145216958a68c725e8396e5d8758d308b90f12f07742cf74ac38c959de25e30c3889784f891a1e3bc97986a6a0e5d90a097a1e83841c7baa29584bd510e327cf50658e343d312d43ac25643cb532c3bc214f70a72d420e4aca730c1ee25e30c85a2e3ad2b20e5b9a60f74ac838e30e30f71c69587b8e343ccb31c790b710f38c7584ac38c42cb743cb532c4ac7590b08592f4ad170a70b5186a392b41c4ac20ea384c4a0a5e9596e0fe4bcb53dc1ee598c30859664ac3dd072dd0f34c2d41d685875a0e4f825cb5061a2e1a61a67b9d65b84f9969585a85a9ee1ee16a71a5a1a63dc85a2e8798e09f43c282a789293e8385052f3dc30c13e61a0e25a7198e21e41c7b883841d2d38cc72d414e8b82cc7193e8780fe53a8243c96a0e06928a4f90f12d4bcf7096a1e45c43c96a0e21629e3492f3dcb51ec1668591707193e878718a70c310f38c7593e4950710f02cd5d1d6a0a5e7b90a2363dc8b89794f42c43c7b91712f3ac45d0b4ac0eb5056311b34c46cc341c3dc8392d38cb72ed3d0bb12b1c632cb50bb3bc18e658a210f25685818e838cb2d4f70f709787b3dd2b12f27a838429de5dade1de3dc20e71838cb53dc9f0ef032d3d2d4f74ac49c9e8839de25e42c1ec9f3dc63976a183bcbb07ba1e2ed3d45ccd)
(br 174
(k 9 17 0xd33144ec4ed612a25d818e858ef0c73dc9f046c97a9e7787b92738cbb06195e1de38cbb09b196638d343d31043c7b9965783dc6190a2163ac87885a2e29e4bc879ee5b9a616e18634d0b1d614e2c642c9796e25e57a2e24638c5789722e25e42cb743c0e327d4722e7780d321e4fad6428b28f626297838d632165b9ee5d85d88712e0f721645c988ea16154c892dc224cb31d2b24a1d614e3dc61895854c8f43cc534c30a3ac9f0e308b0ea224c543cc713b2c2544a0848c9f0ee1844e4a0a4e38c7b04b9ee29c236a69de18648c7193e4289192b27625624e28aa7a461d69d8b62ca27c6192f282b18a7961534b72ed0707189599657825e959ee10b4ac7790730c62843c0e6b79ee9590722e5b9a60cb43c21e13f42c7bade45cb709f32d2b03dcb70cb3150f22e8398e3c838c3dc8799657829d1720e12e629d621616e75814e978af12f2dd2b45c4ac599ee12b31461a0e1122140ea62936879a61ee38c3ad3907116f0859a630d171d63aa560e33dc38c4bc34cf74ad0b1073ac9f04598a1c44ac6591225634c9b0c31a68ba1e6386390b12f3dc2de24d4141c2567b84ed4141ceb11725e4ac43d070a722427c5790f0a725641d2f21420eb1845d2b21e63b02c288b8f712f22e15e282978b33dd2b0f738c05b91262a8283ad65da7a13149c6384ac9f1767b85d92b3bc15e20e4f90f32c511070b33dc4acef0c506298641a1e2620c543c166429ee958959de4f84bc6907ba563bc29d072243dc13d4bcf74ac7789796541c852ed6f05d9ee4984f50f0ef08527a958978c341cbb45ccd)
(br 194
(k 9 15 0x859ee43c0c74aceb21e13b2ecf74bd250858f721e9286989f92727c16a31d3f43c5da0e20e29e52c52cd313f31c52cc361c43d5b14329e52c53c8592e0bb29c578b712e6984989731c29c45c7597627e8598697a56b284f88b9764ac216a7a1e22e43d5b0a793e1433dc8b97643c0c73ac7ba7695a5e025d074bc9f17620e3dc4fc4ed694bd2b1071c617617638c852cc62a1eb2a7a1ee05397642cf722e0bb1a6598e343d3d10b13913b2ecf721e9283ac5d8f603ca72638bb29c4bc8792d34d0705784bcb734c3dc2cd0f2ec2dcc75cc21e4bcbb0b731c61a760f72bc13e42c7931ccb4ad4507aa160bb2bce30f514f15e4f52b45c31c5d89c81ecbb1a6a19ea14327c13e859764e52502ec975952b0c709f09f42cbb4f4f712b029cbb49d4309f176a693d09193e53d3941c17634cb30c70f6719251250e3176a68d341c29e4e49d85da96b288585a8bb52c46d534f52b43d8113911b1d642d2b0638af0c73d52b063a5612b31cf542c0bb2dc25c498f531d2b3ad2f0cb0af12e0d342c62842d2f2ecb7049a5e2dc4bc858ee236718cb31d2b43c3d42ec878538cb2243b88592f3d52509c8f650c29c418e32dc13e2a68796e698c719618e12e6584f90b2ed4504baca4ec2ec5984b96e698c74bd2b3dc12e29c629d610f38c6596a0a99ee5b85398625643cc534c25c0cb1e4a712325e69a7230612669a1e07119649a56638b283da1e27c2464ac9f21e6189593b4bcbb41d51)
(k 9 14 0x2caa182ed2f54c4bc778a99ee12f2ed0751449c2dc638bb0c723c4fa0e3dc77b021d620e3bcd31070f51451ea83a7212e9598e25649c7b89792b41c24e838f53bcbb5041c62ed1b09798e8583487aa5e514f70f53bd3109793949433453c54c93a865d883a1eb2831d390af10a42cbb51450c87841c7a9255953908ba0e3bc2865d9eaa6b0228a08da9e5d85da567784acd318e13e4ac4bd171de31cbb41c30c41c9598e25622e4acef12741cbb3d54106695e1de4ac718f52ed3167c28692853c49d432ec27e83a1e1435a450d534ad652721254e418e20e3bcbb3d54d6044ac27c1c6a19764acef07198624e514bb12b17662a0e1071654acc70959ee256838ef2ecf550418e8588590f0f53bcbb05d9de43ce34c56b07ba4a4e421e9289f89f1432ec87a0e28612f50c9f8d62b629e31d2f14f42c9713f30d2b5944bc42c7b9175a42ec5cc4b88b90730d2b0a990b4b44ad1743d654f443ca181ea4956541d390969232a6838839eaa6842c57a2e15341c2dc5784998625d2b12d38d0f4f58108b8f70ee95845cbb2568387184f84bd654acd312b31c22e286b29ee2ca83822e95aca979769e87187b9a631c3dc8397610b27c41c8b9762d295a7a7aa82216216638658e343c4949e83d53d4bcf74c4b5)))))))
(br 64
(br 93
(br 90
(k 9 16 0x27a979ee1ee45c3ac27aa09ee9798e25e48453c4c52742c50c86a2e0b1a9e29ea1a7a10b25e9290d1f4f71173aca70868a745c49c3349743c27c878a78cd1d6979ee598b290b1412767582762dc9f3ac1314eceb4bcc70858c350c5049e96e2864f4b09415951708b92e25e5b89e830c9d216a898e878b293127a286928a194b14327627652c87a5ea88a894b58425ec2a1a2d25844bd514947d10f086a824c52f09da5e4b8c70b309525eb183ba764f99a0f62dca18928a0a765954f0932462cc9f1252824ed2f3acf74ac25e8588da1e23643d5311b05ba9e31d0b48431d17087a7a1d62163ad4d10b12f46d3d54d3107b90f5952512507b13d2dd17092a9e7584954f3dc1ec63a1e14142c758f7027459ade9ea1eb985050b0b196e759171ee2163dc2be52c593acb692507588b8f71d62dd6f4f5414bc5844bd5143d654acd703e89890d2dc46cc749c27aa192d04352b53c4f8fa0c753c4f99a7b8938c313e3dc4acc743ce313b09f1860ba9086bacaa1812b1ae97ad248d4314312f4ad3b54435c30c7584fac6246879214b44b4a886b896a8690a5ea689094104f9d69d849d435940a71ae3d89f186a194153458c87a5ab080d75347b53c618a18eb27c4ac8b9215048789590f2c20d71d6959175056512f2be50487a7630a22e758751432c221e51aca96a7a28e2d29d8a892628e4bc959d69281869092d50ca3850c9f10f30d612a225aa083ac3acb75cd4d43507)
(br 146
(k 8 15 0x1261661472864f52b3dc7790727c41cc312b09ea56878a793d2567ba161d61ae6184acf715d2566ba163a8a18839d642863859863a5687857429d314bc29c9587590a859ee2864bca2875ac22a630d513bc515075cc20eb186ba161de4e87b8ef2863ac85087a9609716e35d0f0931d677a66b08878ef0f750c09716e958d743c35cef4cc41c3d87b8ef20e538778f721e29675a5697aa2b284bceb09f25e21a4ac9309f25e75a0e12f50c13a27d4741c25eb194e13e4bd2b3dc46c7b88d94541c2dc5994e1453dd2b3bd3b)
(k 9 16 0x1de2869586184790f35d3d07d1d61c641cc343431c18649a1ab08878f709796e6b8ef20e1de41d0d5441ae2dd4f0ef10f1de4bd514acb08a79614f430c97a1a4e842c8b90f1c65b82ac4f4a8a5e959ee2561a697a0e21a41c95895a5e778878ef13b5f443c7790710f1de41d7325aa698612b45c12f5752b27a7b853d2f22e4acef09f25e27a534c341ceb08783ba2e38cb7028297ade45d2b1c67b821e969172dd071271ee45c7188ba5621e45c71a1a25a838a0a5e7788b90f048d4d23c4f90f41c4acad9de0ef4ac83842c8ba7a4ac7784b50d14683a82979861de1ee3bc83ade20e25e7ba8614b2868693d2828b99a2563dc45c959de25650c51a0e20e25677ac20c34ac4acef12b1de8b850c59a7a7b89594318628d07504eb5948500ee85a5e3dd4110f16313a7ba7614153c5049d89d4acef05a52f4ac9681855a52f18695aa2505070859ae43c7ba621d641c7b90f053a0e969314f422e27a45cf74ac4acef12f2828385350727a6189e92b12f1868383bc7ba5641d413ac8551421e9590708792328683887a62a687b90f12722e186879de21e958e314141d0d11710709f3dd410a99ae25661a1e9e848ceb04c45052b5752f3dc163186918618618d328297a1aa6a0e09ea564355310d12b1ae98a5e24612e2dd0d30d0f030d0f0c341d0d3bd7312b20e14119a7b895a1e9e8a08498eb5750d4ec22e43ca0a7a1ee3bc71a1a143434a094d41d2d13d2a225650c3bc585074b424e45c87a5a10721e4f9536053d17421e0d718687b029e8b085854f1c6a19de09f186a18538d34bc1f4758c310a274274758c329c69a5a83a9ac289d8a89410d71ee9885054f2562a28384f92f0d743d3d2622d86b8f727a13b4bd2b09f25e4f50758c1ee9892d42c5d0d721e29e7786192d41d4d51495)))
(br 107
(k 9 17 0x4f4b32741512c2959071171d69e93a5b84f48b96e21e3bc83946618a889fac241c29c9591721e20e43d614f4c703993a30c2ba2164b94e63843d2b087a568395126265a8a01ee42cb31fc8793a28ccb0cb0cb28cc3042c9724e5398e1ee6692a13d0eb52c9d0858f720e43c9d32c43c53841c7790f1cc4b93a6182567b9561ee46c8594e638cd49424c1f4f7025e4f5730b3125256a988ba7aa58e68d8eb08d90721639846c85a9e59a4e13f25ea592720e3bc0a74ad4b3aca32dc1175944b89f85ba5e39828c733bc9d30c11b49c5189313a066a5e959ee55846c8592e23628d2729cc73d41411414854d1415951b04bcb7196a685bade8785ba2e14607314675875a7a484b74ac48427a5ba2e13d2dceb3d41cc4b8cd050d535352105ba82484669ea1962dc2dc3d4555342dc754f5070c720e16e30c14665895986a5a1e20e45c55d0f07aae652c3d495a2e14f27e8da0e3ac26241d4d12b4cd0f2dc45c4fd070a316e30d0f32c7304bd4341c4bd0f0839866381fd3f20e43ccb25c4c431cf50cb1ea8b88b93143c242a68a1ac23d446ca1a7a83a4e4e832c970f549c31ca58a18b31ea93a2e3aca7087aa205b8e63344ba660cb50cc721eb6845cab8cb53427c49c75a9e12745d0f60432c27d6550446c196b191749c63a429e853493aa627a95a6215153c5953d14327a21ea8a569281cc4b92731c224cd0978e6262938eb2dcf542c4ac29c4ac87a9621e27a858998a316695895a0e4b85053d49ccb04f8b31ec43c2cc4f495a863f88932ccd3dcb5)
(br 135
(k 9 13 0x18e3bc9d0ef0731964350724c23621a4ad2f25c25c12e859ee65843828a95885a7a434853dcd30f71c645c1ee9e90d2549299a5984948684d8b310d45d2b0b2ade4b50710d3bc9d0b32162ca2564949e92742c26c4b9864e99624a4c42169892532c49425c9393a24a7ba0e24a274494a2a1608324628d5d1251ccf74acc707b966042aca51461a1607320c1ccb33dd2b05147310e4b4f741cd32dc25c42c2ca9e9ee668334f734c1255450b04f4a8a163985b92e6385b86384f50b2dc730f7214d31251654f498831c930b30b327cf7584cd4ac28c0e649cb712e4e87b87b8e227a1864e8f72dc5449ea566384bd4d0874f431c931ee6981a69e9ee66a0e12b21a4b49509893d55c58458d3d41c9f07d12621a4f45350727c2ccf73344b498824ea6a5a25a9ea0e13f5952b31ce31170fa3343f8498e313a3487b09d1c661895849d812629ea1613d33427aa793b2164b9ee1ee0fa1a5651270b18e69ea162166196e0b2a7a34849c9742cc732cb5)
(k 9 16 0x24e28c6996e14e2dc29cc341c2d42dc4bcb534c1965a99a7b84bcf709796a8391713114512a83830ca74955d045cb741c7181bc9796e7b8e619629c8b84e83d52f29d0710738d270718cb2d4cd31c3d43ac7aa0e22e3dc215072d46683dc75a5e1ea236a985a850d173d5410f51d63dd2f20cc70928f529c246639c611e2543ac69a5e8387587a9a67789284b9ea2dc41c7196a41986a38658718ef07196a7b99a1431c685838d3b0c33ad0731c0cb1c663a161d633432c3d465a4e1c65b8938cd2d4c741c16aa187a85990713121a41ce32d4cd0e303e8eb2dc5a8cd41cc73dd63028638cf741ccd02d50738cc30668e33dcc751c9f0a7085a9e0ea25c53a5e07514e2ae4bceb2149f3dc21410a4bca741c16929c51a9e14e978a584390a4f9ee5a8a785bc9e8e63d50b1d60f54bc1fc979d68385385a83f94ea092f14f0a2a8297a168b83d52f15313b4bc29c598f527d6f12f45c53c5943aa5e27ceb3dcb704a92509f10a7a9ee0a341c0fe20cb30a09ea2c2b28b4a4a4f48693e7b96a6688d852c9e94129e5a92e1462dc2828d8a0a7e5aa0e1463341fc5189f8a2a9e4b89299a598b787d22e092a163a93a5b820c6912a24a21c668fe5a9ee65853869a1616675834ca70a716e16e1a653a8297a2e25e09794632c972d41964b88d8eb2dc9d09f94625e6989f89f165276869d653a0e0a728c0e64e9d60a329cd33bcc305b8cb5142824f5170c341c1064386925e7b84c52f3acb50ab0a70f71c4b50eb18634cb73d416e32d450eb0fa0fa24c758ea9283f92aae81268389789f3dcab1171d61eea28858f71d692854c9794141c7589791742c7184fc97ae628a4f5413dcf52dc05b8ee97a163ac4f5170f50cb24d072d47307a87a9462166594e1c642c83885a2e3acb7042c75a5e1d64187aa0e4983ac9329c7186190b1c63887196e29e10e858a0a2e276839965a92e24a3d41ea25e929ee38c1fccb2d4cd31d2b))))
(br 58
(br 134
(k 9 17 0x28c43c9d07ba5643caf32c10f1ee958879c641c9393e0ae9ee43d2b20e9798e25638c5350704ad2f274af1073acbb0d318e22e3bc95863a0e5385381c4a68ee7788b90f4ac25a585432762e6a6a0e5d843c778612ec639c6065a1eb0887a56087a8e1dea1ac253507274c306998618663841c9398e4f818616e69a961a631d4345c30c25e63a768384f92f1171d65b83f8a195e658a198e7ba5611712b20e7b96e09d2dc4ecaf32c2765b98e083a5e518958691072969793a38cc343c2b69d87192b52c4ac49ce316325a3ad0750c21e3dc2b69391721e77a9e13b43c2acf74ac3bc49cf721e718a1a0ec08b584b50714b3dc5ad0f1f443c9395e0e2274a695b30d61031c7d1269581f449a667781d6538ab4acf70eb28683aa25daca14f45c8383dc83a8651d2d0598cb43c3aca197d41d5105da4e3ac8b8938979767b8a78698c32cc658638c338d0f5b413945c2ed0721eb995710f32d4d14328e1533dc24e2ece343d31041cbb0f70f74bd2b50c485475a40f630d1704fa868385786993e7b8a393b43d610eb12f45c2eca385da5e838659071c687a9aca96a0b31862ec32c274599763e85d8c318e49a1e0c70aea765d8fa12f30c5d89798e25e6982569c96a2ed0f24c51c9d9d683843c979862ba0fa24d0f20e5d9de15e27c87875a0e14b5944c55d4bc2564f8286b49765752f31c1669585d92625ea18839d6698958a5a1e659ee9282ec29cd31392ca12726d2f31d1709598e2ec2a64bc4ac7193eb696a0b74ac71986878ae8a3895851aba9c85d8c721e9d92628e4e5170bb50c50cb0850cbb21eb2a5a83841c9698624e9c90f11720e43cd3083a420e31c44bd2130cbb3bc29e2ca30d2b45c2ecef15302ed6550c7b15f11e1212ecef30d073acc5)
(br 144
(k 8 13 0x5d92731c2ae6b8f70c31760f630cd745c18e4f8398c32ec1ec5b9ae85a7a0c73dc46c7bac2063a169784bd0b35c286638979767bada10b35c28eb49ee9ea5609f58431c61a7e13e51c5d8176a18f66ba9a14f1ec4f8c3050c9f31c61aae9e863869a8e063a5e30cb0a8653428d3d2ec176a19ae96a0e1de075a5e6389f92f21625e759ae2a277a560eb4bc35c2ec698eb3bd2b0af92351d07574286585074b446c859270c31768b8a18619d655c1d6a386197696a0e10728c638bb0c726c45c8384fa165a9ae9e98a1764fc25e41c27c979ee1867784f863a5e30ceb5452b09798e18e6b8bb1330c70ef1d661a7e95824e5798e0ef4ac6b9860f754c3bc7b93e30cbb50d6d0b718e07b45cbb05d9eea1830d43061a86b0a0e968698939171ee13e8384acf709f41d6b2ec20ea987b8938971768393e63835d1b09b17635d170bb0bb57c29d3f41cc34f4f5)
(br 74
(k 9 15 0xc70f71de5d9c621e1de0bb24c759ae3b8574f709f0d7196858658ef0d709332c77aa261a1eb0a620979ae8586ba2e0979ae8b8658d73dc2ec25a979ae85ad69e8658d31570871ae6598e0f721e658e618e2ae6187b91721e6592e1475ccbb02169f98e07b9969f827cf74ed6f0d31761ee43cc724c51d1758417631d0f1de0af32c5d8c73dc31ceb4c55d10b1d610b574f729643d3d4ac10f2465d85189598e9f85da7608793a6186197618653843cc334d4d5849ea0e0d721643c75a6226253c719de18e1a631d390b710b1b4262858f24b861976958718759812a221635c17661a1e3bc31c5da2eb0a5621e1266b8bb10b31c3bc46c8592b35ceb4c42ec34c5d92645d0757416e29cc70eb1ae42cbb06b8eb28c4ac5b8a731c698da9e85ad3d0938e350cef04f8c3585074b4c50af0b32743dc42c838f72dcd308d88391725c45c8385b92b3bceb27435c29c95a0e256779461de578838ef34cc30b714e15e34d43061a860e228cd74ac10730c8594e20e69a9a0a330c3aca70e325620e69ad69e8938ab0859c65b84e50729c69a5a6383bc4ba9a0d720eb5a5a4f43dc778d30f712b1ae5ba1620e20e478839de618c20f629c5784992d3bc9d2ecf5)
(br 174
(k 8 13 0x22e49ca79764ac24c8b8eb35c1a62ecf70a31766ba9612618e34c4da2e87a7a54425e35cc315e1072dc619a609796e46c7d0d724c4bc23d073acbb0f70d330c6386185198e4982565b9a620e6185b98e758da9286389590b35c8789292b3bc41c778838619de698c70ef0c341cbb14442c35c2dc6ba56878ef20e25642c8398e21e2567790734d6f0ef20e21e41cd702366191e2ad070c33bcd30d7146638bb24c35c61829d2b1de13d2ad0734c46c8589c93d4ac4e49793d41cc745c18e959070c30d711b256778a8a0e42c6d49445c8392f11720e53d814f431c4acef0c715346c9790b35d313acc5)
(k 9 16 0x618bb21e35d3d1de1861344fca1ad695853cef0778c35ad2b2742867798a1d64fc3dd4307ba863ac30c4b8a79764eaca23642c7b90f4f443d39494153272b98cb0eb0eb46c43c35c8da9e998498eb4fc4bc6ba86b2a5627e1d69786b8930f750c4bc6b9d6b293949443c2a6b9ada23642c4952b0d745d690bb0af1d625e45cc34ac186958e343c6baca9e96a0bb38c27a95a2e1234acf70bb25677853cef2564e89c93d1170e32864acef214c51430f721e9c887a7a9287785b98e30c2864f51713927a7b83f88bab67797609ea165d86194327a4e9ae7a87b853ca19395952b14310f4e52510b12d45c18622e2dc7318e9588b9ae12671a1e9e96ac0821e4e92e10f53cbb0d710b21e1969598e16e31c256859ae39842c7598e3dc24d0f12b12b50c759ae4b83b843d4d53c46c87a7a07ba8651d6d0f721e9ea561ee719765a835c7797612b3dc4950b27a4e9ea988879070731668d8959de21e41c77a5a45c51845d2b1de5782752b3ac1de8782acf74ac43c83842c7315e45c544eb4acb734c22e1466b871a1e9e835c518b727416e698a342d2b0a31a60d24bc6b93a8398609f21e25a4fc8b9ae22e1a687b025853d1632161a65187b90b22e3acb74ac2ac6186996e8398e050c75a567b90f0a8a565b9a620e3bc28cd70ef50c28c6992620e759860eb1cc30c5b92e20e3dc48ceb4e4c749424e3ac731661d65188b8eb23649caf02ad2b3dc4acb734c3ac858a3857a568b853a0e27224a5952b3bc46c519ae61835c9f15e13924e4495611b216544a723c20e558c328c41c7187b9171d69596e639ea1361de41cd70d70d743c838ef30c2dc3bc83946758838d71d61465584d8e320e22e3ad2b2dcc708b8538ab41c30cef51c14e8b9071de9590f34c13e4ac31cd729c3ac4acc72dd0b3146d)))))
(br 144
(k 8 15 0x31c7b8bb16111b2160c742d2f0a0a166b86b8971767bada958b093f28228e35c51c09318e9789f18635d6950ca097696a0e14328e584a0a0e13e4acf743451c41c7ba562ec32c45cb735c10727c41c7ba5663841c930972dc4f9760b72ec31cf735c5d4f434c22e41d6f24e6386390733409396a638cd4f5470f71de12731c66a0e4f86687798620e2da7b98e0639eeb6a8207bad263a7a95853845c9312719a274ab07b93e5a98e30c1cc6188d96a5b9ae029e7ba56a0835d170973dc504ef1171de66a86b682c66ba2e28283a5a22e41c35c8391746c41d6b4f43e87b88385b9aea788b8f70a7a3645cd71432824f50723c5f44989590730cef27405ba9e6ba360b71866ba2e2862864f52b0e31ae22ea093d25aa79ee027c6bad2a19414b45a44485b8c335d3d41cb52ecf5)
(br 134
(k 8 14 0x51c32c6393e22e13b0a713aa098e8384f9ee9583dcb743c29e878839d60b4a867b99a10f3dccb09d30d25013e8390f38cc308793a38c45c83838c9f0974acf707b9071c6b0a1e668839a63d87182747ba56282838e331c41c87841c8b94e3dd2b34cb70f708b92741d390c715e18e8383f8af3dd2b09d94b5850f32cb5063863a4e8b831d2719aa381a63ac93a9e2dc50c9398e8b8758d33bc83a720cd12328663a0e20e34cef27c1d61d65b85055d272334c745c50c13eb1a8234c2d46387f3ad074ac32c594262958cb2c25a89592331cb743cc5)
(br 74
(k 9 15 0x107054c6196a87a7a20e3bc41c7b8ef4ac4fc578ef35c38c19a5aa561531865aa0e87ac20cb16e2bd2b0cb0af3dcd70af1de5d81cc578cb4ac7a8978af4f4b550431c5d8979ae0c74ac42cd73ac12e5a82d52b15e5d8d73dc2dcef0b70f735c778cb13d2d50f4c41ee29cd30af32c1de29cd33140f709724e8593e43c29c629ae22e43d394f450c29cd718a2725054509710f4e53d4ac514b084ac9c8d72ac5ba7a83849c9c9562dcf531c1ea989391430c528a3d5394f44bc878ef25a4f420e9688392f21e9eb0a3144c545077a8220e3dc77a8a7a843d3d09f53c3bc43d3d314a287b8ef0f71dea284acf71dea09ea9c8aa10b43c7784f43dd2b20e978a2883a5a779560d31c63b89d896a2e4189892b42c3bcf52dc612ec14e32c35c774c435c8b87b8e325c5d88ba72958f50b0a0e1074e4f54b438c29c7192e1c69388799635c16e9787193e43cbb07192e2c838cc710f2ec41c38c95a1e628f54e53d2d45d)
(k 9 16 0xee20eb4887a7a5d835cb70ef16e5d8779864e83dc77a86668638cd0c32744ac1fcd71de09d4ac1fd0731cb704949ea0e42c8b09590731c618718ef20e4f89592520e10738c38cc74f4b71541eccd0931072563bcb7274bb3143dc0c725c2bcc345c2164b8c343c45c0e29ca1e2867bada958a189ca5a07590f4ac2ec30cd750d650a1aca9cb0a838256858a5a1e3dc83aca21e41d394941ae38d0f0398e32ec6285b89331c5d1071431ae8b8838f74ac45d4b13911720e274bb1ae9683586392e30c30cd707318e8384f89318671a1eb2a7a5a825a2dcbb1171d641c9d3142ec256839172d20f720e45cbb1072162368b9ae2864bc8da56b296a9e84ac49c759ae4e835c45c8f18611e5b93a5d896845cbb12b09735c20ea1976b2a7a5a9eaa082ec2ec9d4941ae4e8eb0f70859ae16e7b8ef274bb3d432c3dc9f9ea0f73d5410bb1ae1ae3b89790b21e3dd2b5b435c7ba4a21643c1ee236878f52ec5d4f4b54c430c16e3989731c15312b4cc9d0959d66996e0d31d653986928618eb08393e6384f92b34c4ac6b91709f41c1ec479de25635d0b33434c6688d8d72561ae8398e23cab09986187346c75a5624e87846c878eb26639887a7226241d2735c43ca09311c61414e487a0e10b1cc9ca566396e6286988f1ae20e2164793e20e24c41ca712b3dcab0758d318e19a4f8d723cc3049c731866b87b84e54141c42ce313d28a4c44f445d6d0c3595414acc71070f720ea3842c75a5e41c7ba566996e7a8da0858f731c41c959a65b81a63aca730c1ae578d32dd250d70ab04f90f4c443d0707f10b1d639a565b98e156698cd0ef0c341c4ac2245048f41c3ad3127a5b97610731c69831d39334558988b190b4ac4ad072dc6d3155d)))))))
(br 82
(br 144
(k 8 13 0x25e858eb0bb2867b82f23e97625e62857a8617e50c24cc54acef14725618e5049797614d2d451cc555c65a0e25641c55cbf0e532c2bc6589f10754c85af222e41c4f8859ca47831c5d82ed171de669260c71767b8ef4ec24e638bb0a089f3bccd2bc27c9588b9ca65a8618e146116698a392b31c5d8859171de669261d628277a7613e4accb3153d09598e18e2d462aae24641ceb0cf0a08a095d4bd2b31c15e1414ad3b4bcbb3dc2bc2fc62a8e13e5042b25053b4bcbb3bd0d14125619615e6387797654c41c9f10711e17631c45c83916a1877817693a867b9175a5414f4f5)
(br 160
(k 8 13 0x20ea294d0bb19e1764acb518a5353d05b96a31c31c50cbb4ec33c4f92b32c27c95828683a56b29ea27613e4accb33481085a5e1a68b8ef087216a283bd3b196628358c53342ec21d2b05dab610e95a8a31507065a4e2568b84ecbb41c4ec578638bb1a63583bc8397622e1a683a56b2ace09da5e4f91e13b1c46698a9eaba0f715e32d6705d8d6535070af0f722e41cb089d8af0d31ad5d59d3d06385799a2762bcbb4f54312b15d41d450658a198e2ed3d3d41de9d8cb20e51458424c176838ef4ec65aba9e98a4a82a283a722ec33c5d8e22722ec9588b85da0e38afa176a689588b84987702fc614ad5d41c45c839de5daca1264ec4e55d31431c4ec5797618e07145c1d6a887141c1c4ef2ed6518a2e85f89589f31c16341c7b8ef4ec5797620e3bcc525425615e5da2e2567b8578c513e2ecef3350d)
(br 168
(k 9 15 0x21e9582bc2fc62a56878879de4389c82bc4fa568787a9766381c64f98e13b15e3d52b1c62564bcef2ecf705787b885a1e65a4a0bb42c34c979ee7a859c2bc658c52dc63a1e0fa2d4f74ac21e2ed251ea0cb2dc4bc498cb2fc50c9d87b90b32c3dc979ea63a56308b215e1f46285f8cb16731c1a65f8c71e466863831d0f1de9d8cb3152b0cb10f0874ad6518a83834cbf18e32c6284e48792f2bc658d31391c55919a92aba18e1767b80e2578d605b8c743d3b10f32cc516f13b15e5da8a9586285d821ca2a56629260cd27caf3bc18e9d8cb0b718aa992f41c0ef2ed433d4950cd1070a197631c95047a0e50ccd4ec42c7b90721e18e4a88399a658f520401a69795e7597e1433acc700e2b3aca4bcbf16731d0f4ac28663863a167a9ca0f721e498878f71de5782ec95a0e0af16e998838ef2569da1eb2816e958679c68786285b9767785d8958e32d4f7033d0f0cd494b518a83aa624a3941ee3bcbb18a3953b0e319e0fe254bb043d074e4c51c42ec8127d0d)
(k 9 15 0x13d2d42563bcb7334638779070bb4948685d92b1ca11e87a7a33431c434435652ec9f087a7a16e21e5d85d8b73350d54d3b12b20e19a9286790f0a323c3dd434f4cb0a38e556442c3954b4f4f503dd2b13b3bcbb05daa612543c95a16ae8878bb10f25632d0b2542ca5f817e8b852cbf43c49d0714b12722e4ed0f3bd650ef54cbb43421a32d1710d43c2ec45c8791b31c4ac75846c5d90a34d170998d34ac86a1e5faca09319663aa61a62ed0b3941769292b0959432ed1b0bb3bc17631d250c522e21e638f74ad3905793e42c2ec6392520e15e21642a7a3582fd3d23c1a631c793155d0bf06592b20e6384f827d2b2bcbb1ac272638bb50c31c779070cb4f4c525433c27cc710f15e13e9d97605789527cbb16a3a82ec6282ed0f33d530cf1763149f4e50d0c70cb11b069aca8b8659670af13e5946991e8797e9e86990f0878a1a2eb297e21e42c45c85a8663a5616545c31d0f434e51c40ef2dccd18e21e4347283344a9764f86389389598e12b1c6519ee5d821eb189d1a4b754d3b0cf13e4ac8789585a849d4331d3d394cb20561))))
(br 98
(k 8 15 0x954ec4e97625620e3bc4f8855744a83ac8398e34c4ea1a558868952d409d2dc8b82d4c71ae334719261d69d86b91732d2b0bb0bb0d71a6959567782dc9d0da0919764f835cc71a608b24c9d97655aba0b532cae94525507045c8398e1ae7595619a31c7596e2d40d720e558b5116334930aea0e3bd3b2ed3d041cc71a61ae7595618e156274eb2dc1ae4e5072d50d5041de27c3bc41c9f25445c838ef434ab06b9ca5a87790724a2ba4a843c77aa627c92a1a3942ec5a820e5d92632cd704e50725e558b53ac7154441c6b86396a1ae41c979561a6394214b7083a5635c42d3d2d5570c709f3bd3b48475)
(br 90
(k 9 15 0x12b10f17635c9515343425641c17e5d8d74f404ba5683a724f4f52544ac6b84ec831ae2724acd31070af35ccf1c50d50417e3dc1a62ec658e33dd430af19642c196b69ee6ba560958d755c2826b996b6a0e0d74ac18ea1845c7b90750cbb031c5d8cd41c2d2a08e33dd434ac0ab50d171332864acf704e8ab12ea0a0e6bada7a855863a8e1071eea1a560f74ec41cf52ec728394cb35d3d0e515741c4ac2bcd73dd0d48409b31c578869ae72843d53083aa6928638d70d742c31c6b92521a879caa8835caf027a579ae8d8a190d1ae7b8aba0ea982bcd70d70d75b4f720e0abada17635d4d3dd0d4bc3dc1ae9e86ba56aba16908ea1a633c25c34ca759c14e67a1a08693a5b85b95625e42c21a9790b20ca993325cd70f710733c29c12e5da0e1767b86688729e63a861ee34c6688399e869260f74ac8384acf71c612e28c4aa0eb3814125e5da7a838504979767b814e5d8cd4bc20e0f74ac83a7a348e263a8612b3dc83883a1e4bc33c838959eea0a1a9d87b90f1ca0f7494838838f712a2a2668668fa95820e4baca42d0f13d24a72ace1ee21618e8b89f9253dd2b11711724e639caa18a089094146c59449c8da828b813a28d615950f141066a9a90a1612154c484a0a9e2829f899a2e0af92e998c742c4f4f709d12e28d0f4ac1211eeb0aa624e4ac5349513f23649d215042a64855f16543c46c8b9275053d41cd732c19a49d4307d1c619a83831d4320d4704ba0e3dca18838f734c0cb25d4331c08b8f750ccb25c5199a95825c90a2e21624e54490a86638858e333ce5053aca22e758a99ee29a4f50709994313332c9714e8585349512b20e66aa21334ac758f70ab14625c50d2741c18e8391711712741d4d25412e858f733428c49d6d11753445d654f5410a0a5622e0a312e49d4141d6d0a30a35b53d484d73d481)
(k 8 14 0x10a1761b52512a0af33c5f8c74341ae658428958d74356505b95e32c4a87592b246255075140b731c6d12a7aa8204593b4f4e50c708b08b2769e97d2ec4ac9e96e7aa421ee4ac4f8e5072a563d4679171ee12a3d50735c1964a8e507d0a335cf509f14339432c49cf535cab31c4ec65865a4a1964a89589f0a894124241c46c75a562824853d1cc41c559466b9ea5b88392b2821ee3bc86a4a2543ace52ec8106b9962ec15e959070b7204751510838d72054d3d4cd)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch312 : ClosedState 0 238 (0x10000040006000001400000000000000000000, 0x115b3198411010000000000000000000000) :=
(br 144
(k 9 14 0x17e282658659eaa383dc9d9de1ee29e4cc5b8f73bcf52ec18e3bccd06385b9dea48af3ac1ee5a9ea958a785b8af196a9832d532d432c112578679964586598a25a08933ccb2d54103e95e32d2b041976133166a095e7780ef20cbb22c5a89e82ec8b4b4998658bb1ee4f453c7ba5a5aaa609d5252f3d4d7018a77a4e3ac668638bf3d5470cd26e9c87582bc8d97e13a224459de7a9760af196524d709194349c758938eb2ec0892bc65a362d44b46598a6ba7a18a0af49c7597615e314d73bd410eb17612d31c578eb35c35cef024cc716e6b9ea97a2e06696a4f8bb05d91645c5a92d08b22e4985a88da2e659ae18e13324c659ae95a160bb21622cb509f176a484f84586796a3153932c18e27c858c532ccd0c509598e2ed493ac53c5a845cc70ab89ea824598a498a091b21613d20c176a08b550c6908b24d2d0b50cf08b53c1467b96aa98518939164f833d1b0f719e5a82048b315410c71ee46d0b32cd70bb16e06ba9e3bc4f97613e35ccb22c2ec13e638cb176bc825e9589f31c5da861761467b9ae5a83bcbb0d74bd173d507)
(br 152
(br 133
(k 8 15 0xbf05a98e1362fc7199e4f84fcc74ac26e2369397e5d86788b13a14f2fd1b0b718eb186285b8cf24e5fa660b524a5f8c718a71a1e266266ae827d5d3142d53505d8c553c46c4cd0f2fd2535c12b4bc38c4dc959368798e095a1e6284597613e639ae1361ae5984d84c9ae6386b9767b808f21ea792b314d708793621e958e331d4924c16a938b71ee05f8fa9385f8e324a6393e0bf31c4fcf74ac46c9f87b0f74ac3142dcf753c56431549033cb74fc7b89392b3155d0b70b72554d0b724ea2a66123236a282753716e3dd4f49433c8d831c9b0f725c691631494fd5b2d50f13313710f26c236878f753d2510f19e5a9ae6580b71c64c8b549cbf0c727c95813a46cbf49c7b9760bb53c5a85d8cb0bb4dd3304196e14f2fc992662d465a4e1272fc658598cb07f2fc5da9e8d8638928b532cf735cf5)
(br 135
(k 9 13 0x5d8c50c717e314990cf06796e35d6113615e7199613f18a38ccb08324638d350bb18a18a6591617e1ee4acc70bf12b31c6b98a4ca9e0cf1ae9d89aa9209b31c678499ee17e136638cf38ccb2d433c3145f8cf1c6a485f8cf2bc16e2fc9d0d731446cf709324667833c57a6e3dce332d2511b1ca31c46cbb0bb07b936639261ca3bc478669662fcaf0c71330a394b246c4a4a3949d09298e22c2fce538c31c2b2a78b524aa585aa564ccf732c7b08325624e39467a6619e394e305d8cf133314694ec0e3494c50639365a9260c715733ce32bc33c2bc4dce509b9ca3154f38c1026283e83e881314e322c24e628cf0e526e71a660bf27426cc50bf33c2bcb193738d2532c9f04d92b4ec2cc7195e2761c65794504d8d731c2fc24c1ccaf2cccf0af38c1ae4fc8d9266284acc704d8e31ae639261ae38caf3dd5d26439433d3b1c603c98e4d8679664996a09b2fc7185989b8f718e1aea495726c4fc7b9c6498274bf0cf38caf4952f)
(k 9 16 0x1ea24e578939ca0e31272ecaf0bf0af2ecf53bc0d7264c71762d472845899038c7d2ec6793d394af0728116ae9ae16e35c459ca9989589e8b739422cd719e5aaa62561166b835c95ae24f4b517127a72a826589982ec6ba4ea69ea7b80e33d5272fc2d42dccb3dc38c63832cc750415e5f87198e9785f84998a778718cd0af32cf74ac1de9d82cc779ee49833c779271ee3e88b0f7494af0b505ba9e778458718ef4945a9ee7a97612553c22c5a8a78cb3147b90604197631431cf716a1ee67a76176166678f72bc4949989288b3142d4f71732961168c99e6589394f12532c4945a9762662d4f73d5530638c517624a678b50cf3dd3b0cf1ee578a292508b31427a4088b33c22c5a925081116679ee65a820cf0f53dc990f52d52f35c35c678a29352fc1766b8718d733d3b0598e333c9305a9ee0b52ecd70bb12f38cbf3d416e6793d16a1270d755ccf0b71ae23c679eea9825c9f99e1c627e67a4e08b33cd708f19e1c6a68478cf4f4f7504cb3951b)))
(br 160
(br 131
(k 9 16 0x11b12312327cc717609d2365f8c702d52359c779769384e8c71767584f5630bb27e1ae8d9d6a484fc8d89b13923cc706793217645833c8b1c62a633d2555cc512515728a09b1fd2531c45c45827254d3f49557314d704f8bb11e1ee6b827c8f1ae9298e1761166b98a759260236519ae5a99e0cf57427c6795d1de9381f4ae99e3bd1b09f0458f72364499e5a84589d236a2859c890ef14633c7d4943dca784e8929ee9784999e6b9760b091e9289f89d1ee9584787d1432d49f12516a1264a8518fa5d8518449266b98e11e1ae9f89f06388b27c6b99e13e1ae4786b9163489f91b08d8995141129f8cf0cf1c539494933153b0c70ef2ec19e4f93f0678c748c8583588158c50cef2ed2715704ba8624e85ace4fc24c858a7a368b9ae19e4f42da9ca4e24e33c9e9ae628a38779172ec20c5189335d454b42561065b8bf13e9f84fd2b13e638494a7a8e4ad1b12b11b1ee5b8c719e27e0fa6393e9d84f8a28c54e5270c724e3dc27445cc52163dd4f09390628e5189d1262a624c5198a0a32d42c628d3b494f74fc49449c629164f82ad1b1ee1ee18a2ad1b28ccf35ccb)
(br 133
(k 7 13 0x2ec628e512718a05dac6a5858d4f46d25023649c834f4b70832ece535c2ec4f46282fd1b494d71ca75831d2b0729660b32ec72a6e9384f8e50bf2eceb2141c625e46c939ae9ea5a0cd3dc4ac668eb31c3dc1123dd5d2ec25e5d8eb3145f43dccd24a639ae4987b89393e0f73352b09ea4e72893845c8f12e8d84f98e11e33cf735ccb)
(br 139
(k 8 13 0x23695851c8d9252fc1665f9de5d82ecbf0f732c48ccf3941969585d8931962bc26648ccb4fc72a320bb53c5f85f85f97633caf0932464e49599692a8a0cb48c32d430b32ec50ce504cc33c62a4665a8e17e5d8e546428617e428af2ecef49c1ee4d8579de28648ccb089145495390314c70b33dc7792632c112a18b32bd2b3344ac66831c7788324cc5062a562cc2cc7b9de5d9d617e1165d84599e0fe19e3e8c211e1065b90202fcbb59467ac69284fc4e99e3ac4f424a9f99e22c0ef2ad7f27a7598a24a22c72892a5e0fe678ef2ec0ce4387f0e20fe1c5251631194fccd31c9311b1333bd2d033cb317e3f87288c937156678fa1331ac8905f8fe0fe266a2912288638bf24e33c33c5f9ca17633d251c4af040a9e33c52d3f2662665784998e1434f429e9e93a11e628cf46c08b33d431334652732cd7)
(k 9 15 0x728cb06592b1ca9f9272bc31c4bc9f9ae2bc2fc6b9ca18e1763953748c2766b86b9ca939d624e176458958d74fc13e4accd04cc89334d7035d331c693976579de0eb2ec2cc9e8ef24a14b2ec3349298e6b86b86b98e334eb24c35c35ceb0cd1ae99822cbb1ca1326ba4e5784accd09ea8e3952705aa4e266b893d35ccb3dc38c1c69397e1967b82869397e23233424650d1949ccb0f704b4659c6938eb2fc8351c2fc25e5f8718718cb314c70c53bd45032cc531c7b8579de66851c5b97e16e778628bf31c7b9d69587794716e28638c494b33dc4ac2565b9dea283dce31de9d859852457a325f8e308515e77a4e5d8464478bf33c6287594f49431c4e89f98a24a2662cd1933c22c3dc830bb1ee28667a4a18a77850c9999e8c8d29d8978f72a6524314ef4b43dc67844831c67912558bf54c2747b84597615667a860cd2247b88c92b1eea984bc891ee67a6613a5995e0af22c5a82bd4724e28e4cc5a8aea8a9fa3227e9589e85793d4949d08b11e0409168c8a3a4a9f98a08b2324948f08b2bcf708905a8c52048b04b8fa22c2053d49423c28c890a690245a32679966b8718719963dc2dc49cbb0968cb49ce32fc1962cc93a7a24e0b716671a7627649ccb464cf09e99e27a5d85d8cf05999e8ca7619e96823d3d1ee08b464cf32cd73951b))))
(br 64
(br 114
(k 7 12 0x1ea1ae0d74644796e6783dce311b35cbb0f704ac8c9ae99a361ee24e35ccf45c3d433c7b8679ae8791713722e1173d46bac28588b88f1ae8c96e045c8591950cf510f38cf708c9ee38cb70aba4e67828d0f051a1e67887828d53464f709742cd72d4cb)
(br 184
(k 8 13 0x65832cf720c1c6638ef0cb3dd2b0599de1c63bd3b2ec27433c1de5d84799e3dc694ec2664953f1ee13d494cf32c24a658f73d4d70638ef4ac5d83143d4f74ac3acbb04e96e0c731424a8d99e658639ea6baca17609b274d710a4b435cf54bd17035ccf0d72365da9215f4949186baa60c51763dd2527c58c9f8f725697a7612345c9da5a18a33c3149f0f735ccb05a98e12535ccb3d50706299a0971366785b93a11e629ae0bb18a95862a0e19e2ec4785d8cf10727a7b9ae0d722cc51a53b0ef0b541d2d03dcbb2cc850839161ae928628cd08335d6109298a24a678e352438c7b8f60c553c35cb50d745c35c718598d73dc62a560b33dc524a79ae92aca07d1166293e65a1e12f41c2dc599de166132958cb13f25a8398a17627c32c59a1e6784b5071de46ce30c510f23620e6288390f12f46ccf4ec43c8b88791b33c22c53c22d532d4f732cd706b98a1ee5d9d60c711732cf73d519)
(k 9 15 0x5a92558c33c0cf41c778fa16e6b976458858c71768d88390f0cf46c0fa5b88791b52413e5d848c8b23667a3234a7621e07d43cc70465070b73bc7d2ed2d10f1364288b91b21610b27c46c7b8e34ac42c494f735cc73d413e8382dc6b91687823cd721e8d84b50f11b2250b09f21e7184f822c96a4e8782668790722c2ad1b35ccf14725611e20e4648599e6b8232b290b35d0f3dccb0c717607a9ee958bb0f535d6506b99e1c62ec38ccb1ae4583bc678e349d2d0cd0cb35cf743c1d64292d07b99a6588b8f718e7a85b8b504f8cf27427a928b53dccb0b718e22c13e6588b98e4e8659ee7a9ae85b1a2162766680e33d4f712542c4945aa0e4f84489b4ac38c47a1e0f74ec24a7b9ea6b98e09f21e3e85b887a766b9760c713e13e6ba0e23235d0f0c714b2322668789f88f54cd746c43c6b86b98e85863831c9f41c879c628e4ac4648390b35c0c7594859ae879ee6581d65d867827467a7e6585b8cb3d4d75944ac7789b8ef0cf19659a4e27632ccd0cf1760cf0b53dc694ec133274494cf1252567baca659ae87820c679ae1ae5d8c705d9d64292d10f19a09f19e1668793a24a7b9ae65863820c7588ba4e5b849d1731cd73d50b63561)))
(br 176
(br 56
(k 9 15 0x1ea4ac17e3bcf52ec05797e7a87a9de5d8a593313f2864ccf52564942ecef35d650c712b32c15338c7d0ef2ccbb0bb0f71769593316a9d87785a8678bb05daa6718fa19e3bcb34dd2713b0bb4cc9288b9253bc32c7784b8ef19432c9d18e9582ed3316a25a77857a5618e13353caf4955335d0f05d9ea21e0f51ee5a92535d530bf13b25a638cb1ea1ea1ea5f86b8f531d2506ba764b47a96a4fa0e2ae4b426e8799618e2eceb0c711720e968cb35c27c4948b9ae31c5d9ea858758236839172ecf508d97627e4cd0f077a362662d50f4ec2667b8a78929194ed1b0998b54ac53d1924a878a7a2e6b816a494d746c35d173d5650ef06b96a7b84183bd3b0ef3d4bb08ca664943d4b535d1b0929ae8384cc33cb54ec4b44649592524c256999252bcd743d530ef1ee25a13f1ee9d8f54941ee9d92d12d1ee7a96a83820e3e8b54ed0f27d710bb0d74ac0e34b56716635cb502bd5335d2509f8f73ac54d3b06b98e13e35cbb3d421e35d530cf1ae4f96a83827e494959aeb2a2e9c84cc35c32cf52d4f70cb1ae33c3d47197e1ae33c35cbf4cc19e19e6b9961ee1ee6b9ea5aa3614f2fc2749599609f32c49cbf4cc2fc678d72d50f0f51431ae49c2747b8bf0d72ecf55951706b9960f535cbb42ce5)
(k 9 15 0x12b17635c2fc6692b04ed231c63e9761ee24cd741c2463e86391e49c668499ae878968cb12b02d4929ee65a1e668499d617e11b2fcbb117394f51ec3942ec6b9de095a862563bd4b35c32c7a9ca7b87b8eb0f52ec4cc23223c694ec9684fc4793a3dc679961763dcf535c33c4989388c92b35ccb0f71ae7a9ca8d832ce51d617e17e7786585d97e729ea0c724c7a84588932c5bc57016e3e93a998931a4d745c2d44ac4dccb1f431c8f16619623c5999a1232fc778b309d19e65a4e05b8fa4e899a7613b29e99a5a19e2ec6392614616e998b332cd743d650ef1ee1de1ea7b97624e3bc4b47a8cb3dcd702ec659ea7b9ca0779ea5d811e4e8f719e6585d8659ee7a9ae07b9ae6587b87b9ae7a9ca8d8498a789e8f74fc679961ee7aa0e16a16e998cd0cf09d4ccd713308f0bb2666b8d29d838c5d8cf2323bd270bb0972323bd3335d2d0639ae49a1ea983ac2868385fa367a97608ba5a0fa2cccb49d0f04789d2364acbf095a665b893a5a10f11e45cc724c24c4b8890971f4cb1170cb1332fc6b0cb25c2dc658bf46cf535c24c2ecf50b31ae3d4cb3950b))
(k 8 15 0x18e6b9d619e1ae5d9de12535c658f506b98e4c8968cb0cb3d4b53dc1767785d83bcbb1ca9d8638ef0b53dcf509da9e132494998bb1ee24a678d26baca24a2ec0f73bcbb1ca9d8eb0ef1ee7a85d8cf25a2bc464cb05a9763dcf535d5309e9194ec758276678f7464d70c73d52f46c1ee2365d9ea062a4a9c883065a321ea929aea984b519062a7e1ea3ea4a0bb4ec3dcf52d49f12d09fa763d5254bd070e507f38c38cc71961531f4bb0629de15e3dc658c718a95863a3218e20e678779073155308c862a563e86796a4f83152b0c541d2f4ec0cb4cc5aa5613b196a5a3214f2bd2506792e4b44649584ac8398a31c9924a4989591924a57aa60c70933149916a0cf2643dd3316a8c89683149916a9da0e27e92a5e6ba1e1d60bb494f50cf14f0ef23223287857a4a349ae07b9962ed670c70a192346cbb494f55941765f843cc725a17633caf35c15e929d624a31cf54bd17))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch326 : ClosedState 0 238 (0x10000040006000001000000000000000000000, 0x115b3198411010400000000000000000000) :=
(br 76
(br 152
(br 122
(k 7 11 0x166a992f46c10613aa593749c22c4d49d3ac5cc20c59a964bc52d2746d0b0e309f09f3bd150b70e349c14e38d2f2b427a4949aaa64bcd746c2dc27e9e891a6a29ea6a4e27e49c538a29151274d49d1c64f8978a4a6e49cad045a4e16a8d8a78b51fc11b53d3d24a24e1d6a7a6a4e9ae8597e1de13327c97853d27534f70579de24e494f745415e7b8ef0958d73dd530f71c649d2f46c095534d70a293535c7b95a11b29c49c7591b35cb742ccd)
(k 9 15 0x26a5681ee6386398a959d60c73dc2fd350ad0cf2fd250b515d24aa78558a74ac16ab695d14b2829297e629ae1ee38c18e7b93612b31ceb45414524a5f8c70c73149b09f3ac31446c33d4b25e3dd2535c24e5f89b98e9aa160c538c1c6638bf9270e333cc526c3dc67885a6a19e2665fa4a24a31c5f9270bf33cc535d0f035cc53ac77813e4bca08eb31cf745425e5689a9250f726a6382b4cf2d42ac156679163ac1065398e629ae8d86786398a0c7314d70c519a4f85a8638639ae62866a2a97a1e9d828e9fa5e42c18a3dd0f33c2568a90b0b518a0c516a4ed630e32569f838c9b96a7ba5e1ee3150b43cc708d85389da324552b31ceb04f46798a09524a638ae92b13a2da55c95a7e62a5e8789290f1253dc22c4f495a1e2a6a498a859ae18e3bc7b8778958959062b4f74540e331cf70ef4ac1ee29c7199e56a3611b0cf3dcad11511531c06127a6393638cb50718d74fc8d98a97a1e10f31c31cf706398a6ba1666926033cad3dc950cf0538e32fc638598e333d450598bf54d350bf19e3dd2503345fa5ea29354ac25e116a99331666785585cc5592a67867a8219e97a8a0cf1eea9a6a2a615a2fd41494d746c3dc2cccf09183f9c65f8cf09d19e3d82ae679c64f86b8bf25619a33c639c697a8a12307f38cbf09d1ec48c7193e9a85f84e8f627c18e2fc9d15738d2f13716625e6b89b94713725eab9c667a4a878958ad05989393738d2f43c09f38d0f10f25615a4ac879c67b98e0979c68788791925621e719de13638c5690f2821362b471a4a7b99a0638ad50c599ee26625e5984dc9993e4bce343ccf454af))
(br 160
(br 102
(k 8 15 0xf70a18e3063a8638cf71de4192b050c929c63bccf2b51b0c52724ac50c4795a28a18e9289e8cf314d745c18ea18c50950974944943dc9531c58c4598a6ba16092a86568d7033ce3495154ec256514950778cf2b40fa679ae928a28958ad08d94333cd7495170bc9c62f29b856a4a8a95e1ae2b44ac6b98a4942b435cc508da562b43ac184594cf58cd74951707b8ef26c718779170778409c6b2a4e56a2aa487b87b90618a9588b8ef2b41d6629ae0d745c9f91b22aa4827e958d73ac77850c7795a24a314d746d3b12311b1de3dd2b0cf2b44ac56a8a4942b5152bd19)
(k 9 14 0x272639ee18e3bd1903e88f0b522aa18c531d07041d3913e428779074b42fc7198e0bf15a4a94511b16615a8396a1452b5150b3059a3642ce3394cf0e32321de2764b50727c29c5f85fa363bc71a8e033d6d4ec5b52d28a83a7227a464719ca6284b4a721610a2b47299e07189f1f53f0538cf41d2d31c0b1a328393e11945d471074e445ce53149b49c29c4ad450ad49c22a939de11b28a95829d452b51711508c92b51451456a4e8d9c622a3dc2324ad4524e8b895a36638514939ca24e8a8166939ca454f70e304b85152521ce32b51b092a7224e514ad15712750c50ca73951733caf08d9072169284e44fa4e428af0b514e2fc15e929151f428a9291523c23642c3ea4a11b49d1550cc70a2a2e22e8c8ef09b92545c5b4a2a0e9c89289d12541c31c9fa320c746431d4909329292a369588b9ca629d60b693d46cc507b83153d46d630b290711b42cbf18a75a4a06796e3151b0c542ce50c51de27a18a92862a328d867838919315074ec0e55246914b067a9e2cd1b45c4bc52459a4e85853cc522e778a283dc524cf1a4b514d2da514c541d2d045d1920e25413aa2a4a63872853c8c9d64f42964cc8b33c514e545c2729d89da8a45c5145153f4650708b18e53c41c929d624aa2a166292619e4943dce50bf19e19e4a9450c717e15667a4a8d81c4cf1195142fc9e88d99e9284cccf395172bcd7))
(k 9 15 0x678e308a91e7b98e03fa1e718ac87192f2548a98e12f2cc25e8d90f38ccf2bc33c43cc5062a0e96812f43d0724a63825e95a1e16d24a87895a5e838ac8c742cc524c494494c711721e0ac8ca928e5464cf2bcd7097a2a1ae494494af0839ae9d98e1173bc958638d741c41d3b314eb0494834bc25e08b53c54d2535d1b0d70d74bd1727441c4f8ad0a784ea868d9ae858858494a195a8d9c67a825a8390f1ee638c512d087936428b505990a2d4728428e526ccf14721621612d4650727c4b50f09f21e4d89e8e32327298a93827d430ef25609345ce5314eb043d2531c45c22c4ba1e54c7298a0e53150b35c3bc2d5071c621e62835d0b21e46c35c43c8595a928878ad2d41ae8588591b43cc524ccd09e94f26e1caa694942c27c1f46ba162d442c8d86b9ee5699a7a8454c7063a1e62841c28aafa1e22e12b31d0714543d2f09288b12525687a8a8598a6b850c6b98e0ef1069589790b35c7298a7585a84f98a29215a5a88b897a1e18e29e4f4959ae8598a4999a0b346c46ca709e845d655254b42c08335d0b1ee2d441c35d0b2362ca7b95a1ee2d4236454f72b549334f55c481)))
(br 64
(br 122
(br 101
(k 8 14 0x29e95927266b284b54f2662562627285188b35cb554cf70e516a1ca53854d3f12b15aa78a3a4a6389e8a392b1ca92853cad0a5a9e9584ec4794353c999cab285685b9ca4ac256a796a15a3953354cf714f24a2964cc22c9989fa4a4e89f8598a5a76a794e26649452c8c88cae25849da9e7baca2664844e85a9333dd5335d1b14911b1eeb0853cad0f74ac728f616e31c18e46c7ba9e9584e8b7093a665389e92b0b550c8c9ee7287286392611631ca7029d614fc9d35d6545c27c0a33dcad13eb384192b09d14e4f8fa2c252446cafaa624a4f9ae83849c6393e13f31c7b8638f750c29e7b9661333dd314ac2864c4c712718e4f95a048d4f49cb70a716e8b84b4b73dce50999ee46c525271ca24e24a45ce5117266af899a6e2187288b98e3dc1ca5cd4f46d7113323649c4945249294d4ccf74c414e45d2712522e8d827cad4cd6135d0b)
(br 102
(k 8 12 0x1ee5b850cf712725e7185a85a9253dd0731c2dc6392f0f71de1ee50c71a3612516a7ba0e41a8e1250e32d4f71de1c68584846390b53c9281f4509ee5aa0e4f87b80fe5189f41c2cc14220d0b20e4f9ee5a8216b2a4a1212245096a45cc704bd1b2248584f9ee5ba560c714f16a5baa64bc24297811e63aca4bc9345c22e6389796a83892890a2e2d51512511e24a2862ccb5454839ee09331c3dcb304f88b49c7591b2dd0b35c24e28c45c5a98e838778d715325e35cb71452ca63a3622e22e46cef24c13e8385996e13641cc7045a6649c27cc70b71668d9ae8589291b1330b34948d9de71897907099ac28591714f2661425a8a78958d74cc284b542c52449ca145d6511720e42c31c6b89f8a145c2844bcb31572566ba16b2a4a13e286778d704fac22c2b296a45c27e5240b348d3f58565495153dcad)
(k 9 15 0x4bc7292712745477820ca70890b327422c518b30d253aca29e2d452c5993aa985a820ca329d2f46c2364854f16a45415aa79252750714b2fa0a71ca9f93d11b58565053a363ad2f45c106a78418b314f25ea593749c11723ca792f20c0fea79668d8458e503e93a46c728e607f0de4e96675a1612b1ae7b828e7b8e31f438d2b0a188f3dcad12113a11e28cf735d1b04e87d27c3dcad05693a3dc3dc7d35d07038d2f14d4ac35c95a2a7b898849d2f38ca3838c51a9e3ad2b0988e34bcad051aca10627651a5e6ba360ad23c50a0e1c635c262568d75ad0b29c2561c626295a2a7b82b4a70b89424843dc3ad2f4c52b12f28e14f4bd2b15a71a3613e29c27ce342c14d2849f090a862852b0a1a9256a0e0a746c838b191b42c15627c7115a7b9ae5a84bc9f8959612628a9ee1431c6a383dd4314e38cad0296b2a9e7ba561ee54cd746c28414e4553b12f27e7593e1429584e8f711e284ad09593f1ee4f87ba5e6ba0e11528a9784d8e34dc1c6b19454ac52c8384da5e3dc8d95a13d58c3dd431572365157114226e3dd3114b236b09ae85a4a11e50c4bc5943dd2f50c53ca1a8e418a7945053d6525e41a860b70b74bc832852b07b9060832744acf70b542ca109b04d93a11e26cf75943dd2f216a195a2924f42c22d57d1434942748d8495154fc7114b27e46c29c7d23c29cad5942924e89fa4a12629ca111529290a5e2e228a4f4a111523649d6142cd745cc7)))
(br 117
(k 9 16 0x53a2e3bc2cc10a2465093a46c4194e41c20cef4ac2668c82165145051924ca745ce50f705a9ee8d862a2e24a2d50711722aa385384ed2f0f641a5624e13b4fd2b098a567b84acf74548582154522a49429c7b8498a71ee5096a8393e63850d1b1ee3bc2d5070ef0c720d2b1070c74541ee8396a4f99a0b74543dc2dca72d413329c8b10b2624d84cd172164798a18e16e4e841c8d8e5504c5046ca72dc2363dd1531c236b28b511b29c6398a34a7612545c25e3c84bd253dd151170f7066a824bd1709f1371ee4792f42c11ea2a0e92829c335253dd1531c4542fe27e9eaca12519a9fa828b90b1171174fd2f0465454948ba0e25e45c8588591713b495071c445c53849466a2e9f91e0a2a824bd172167298a4981cc9d14e107216a293131c5a83bc8b16a29c4949e84f48f5942564cc5311e14e3bd1b50411e256639264cd2f45c15616a638d22824bd450928b554c9799a838a28cd12f0e213122c8f5c50b314a135c35c8a90b0c70a792b284a70b735d1706ba8242c31c538d753c35d2f0a127d07125149142256638d731435d2f0a716e7783144f94e35d0b050a8a1de928c541c29c6b88513e25641d2f0850d724cef4549d0a711e24c42c2849b9070a18b35951929c4ac77a2e42811e2cd4b2141ae9792614b23c59897a563bd1713713e26245c5b8428a129c284d753c4c52f42c27ca78478d756423c4f84f9deaba0e92842893097a568b80fa5094e2cc6ba161421252847d41cb515926225641d3b0599075648511922e2cc4bc779ae4c493454f707b92616e35d3b09191e1ae49a2e1593dc538494d724d0b394bb)
(br 107
(br 101
(br 114
(k 8 13 0x4cc92826245aa6568116a9ab227a9896a05394b28aa78a7a5624e29e7ba32b28a792b16149453c5c46928a8c89285a88b31455ccf0518972d4f74c55316112b4f453cb0a4a19e3dc628478cf1ee34862a8a8c81c4b514f24e24a9f849c8b24a4eccf31456a62a0a3604fd3728a9992712b46d6513323649d4145c4941464cd61062a9e10624ca591b45d3d0931462dc1f49dac29585683494531425c225592d453c9d9454ad195950f09b16e29c26e388d21ee43c43c4cd274dc43ca7a4a3e857c87a6624e43d3d08912710f4cd614dd590b7087a56494c55150b)
(k 9 17 0x1123354f07b99aa092b09b91614e33c95a368b822c7b89f8f75853708b9263dd2b43c58c8d84b8ad3dd0b045a1e19e49c87a3609babaac9ee8c843c9e9190cf54c85a362161128d82ac9d23623631c8941c45d1950498833d1b11b1271174fca7851a368391950433c8790b4c4ad14f21e42c8b88790b4ac33c46d0b1412250708391b50519195450b0a6e256a089987f0a98b35053f14b12e12e9d85ba7e53851825ca58cd276b294153cf71532822a614958d4151c51498a7e08f1bc2cd4b12ea799e8d89f8c72368b85b8a593d0d207d2741a43e9eea78266b095aac89f8498c71667b99ab2a1e18e21e5689f90f10f2b49d11b33c58c27e9d91b504f741c09d2629ba6610758cc71311330934ad631612750f04ba9e12e678a7a1e8d8568650fa18e2b559059a9e26e4f50f33426ca78a790f19e56a627ba16928232a0a7e13f5850f12128227e484485411f44fccd41c54ca092110f242282838fa25629a29a9094b54ca099a8d899845a7e0508d21f56506913f29e4947d262a0a365384cc8b028c99916b2a1e11628d0711911928221e2324b8d2b687d15328214e4ba628d99e0fa13d54c4aca78cf24aa0a6233426e93897049c9b916a9ab212e22c25c45a8298a3203791625c830a6aa65047d1533350704cc8b0b325c51aca879ee14e2c62623351b03f94e7b94219a4c420c599ee4ba165a849c16d13729d6159433d414fc8b0a0a7e63863a1612718ea984b8c724d070930c712e19a1e49309e90624c99916b290b43c29c1335848baca12ea98a99275053f13d12e87843c8b13325ccf46c126678a59432829f9330a0a7e63816d3f12558c4e845c9293a0f216a9f88c9162564949d1a56543c2c66390f09310f58c116b185b4a291649a8227c27a90aa69fa0e26609f4ac8b98e12551453d312c61451f49d43d0b5c4c5))
(br 80
(k 8 14 0xe64e88591b29c20e458839ee10f53c959071f443c9782e90742d45085a9e989760731469590708d94e2ec43cf753c9d88b90f0bb13a8382ea16a288790b4c4c707d21621646ca70a70833dcc712f20e42c26285885a1e2168391624a24221e95ada053a9e9790f24a98a36116216146879071f44bc9290f216989ee5d8448569ee6696a11b43c41c09f42c8390f1748b13a0bb22c53a363485d825d2b1de8d90f5b427e22c8da4aa28458a0a2e23645c42c8391610b20e45aa692841c9f2d4cd0998bb3bc9589fa7a12629e4784fccd09292b14cab89291e34aca26619a9288b05d8d2334b554c4ac45c5aa7e2752f43c43c10f4f48b13a3489288f51426631c87a4a66823c8b09d2ec22d3325e14f4949ea1e98a1608ba7e27a4950f1a445c22d2514123d4514515349422c8f335075c4c5)
(br 73
(k 9 16 0x16522e49445c92a5e8788a843d31494f70ad07b95a85917056a1615a8ba8a27e09754c97897827a95ac6b2898a7e25e7b95a8789990f087ac24c4f713321e161594f72b50b4942568b89291743c256929ee21612b4fc999de27e878f72b515334116858568f743c22d1710f13126622d0b0ad1120ad505192928ba8a14908cac64ac2b54952d1714f2b215aa4827456a924ad5742c2b49d885aae8384ea1e25612f4ed07083ab24c50b098a16879ee92821e3bcad22c2628589da0e2564ccef1313dd250ad1454ac33d4945d151171171164ac92a167297613d2328b8ac8878478b189d26d070a729285a8a2169888799a9288784950712520e335174fc4e89d8539254c4f7454c7012e4593e27a97a1613e33c33c31c9fa7692a0e066a7e638999de27e2ec63a7a2ca504cf45c22cb6845a8a24a45ccd43c4ac2669286786722d0f13b04643893e9f8a9a1e45a0e0c714f43d250a19332ae41c9f21e4586394e8589789284bd0f4ac8caca27e43c25e9fa864cc85afe14b504978a2a1609d31c2750f14f28a9faca9e84cc87aca5049799e8bae226622c5d84592b24a8588c94512f4c50f394c5)
(k 9 15 0x33c1163e96e08d91e29e458a19ee3e84795a274bb08590f236b189887d13a13e56a6607b8fa27456afe10f1de3e89d49c23c5699e5d887890a2e46cac93114349cc70c715a66a2a16e22e12b4c51b2165384ac33d1959419e45841ccf50c33c3dccd4cc5d0538879762a64cccf22cb71f40c742c334f727cad2d421e1168d8ba26645c53899a4a19e42c8784648b46c7d095aca29c9d58422e46ccd5041434fc33d3345c26c4948f43c4ccb189d42d7131416a6389d18a07d19a92893a32678638454c7274394c51190e527e49ca316667a8205a9462cccf4bc27aae8728c553c99899a5e8788d816667a36a2833d1b49406792ea0a36629de18a18a6685a8cf4bc16a454c70a7a8662814697ac61154bc9d2ec49c8d99ea0a0e25649431c678cd5242ec63a623bc1191de459760cf2dc106a78a78f733c779769288c87ba628a85244bd3112f464a706688a941464539162864b99e5a80672accf1413bc8b314282928504cf464315313951b0459762324c5151ca29e1532ec8b31413d232a997625cb5046cbb09b22a62a3218a77a6687820cbb041a8243c50c4f99e083574a493d24a7b96a0f720c4654145410f33d530c724e46d43315071a53b))))
(br 102
(k 9 16 0x9e9ee1ee3bd2b0cf0cb3dcad0ad45c1667b849cb712b3dccb42c26e4787b93b1965b845c2dd0b1ee6596687831c7790b21e15a8b92622e43c41d0b32c43d4910f10f32d31043c8399e9d887856a2e4984ad1721e2168399632a8a1ee33c51c11e6795a15a83a7611e0419ee9581fc25d5b58498a1e5987785048728e3dccf09f42c8b85989f91b12f3dd3143cad24c42c8b90704fa6218e858e343c22e41d472562b4879ee65858cf70cf09f3dcad02dccf1ee569074ec3dc2628793e1ee1c68791733c42c8b90f2cc9311710b1c683842cb705ba1659a1e28245c83816e59aca8782b54f059a7a87a167b99632a4a1de4ac838c705951b33c45cf70f727cad015a27d2541ccf08d95a23663856a0e71833d252827ba760f74ac1ee0f758d612629291743c2864c52510f45cc7098a1e22e6784388f1667788b9ee569268a825641cf71f438c41c8a9ee5687b815a679c68d90f05699e0fa5246941d3b0ad10f056a62216a19ee4182b5430ad4c4e308da1e0718ce0f64bcad43ccf0b194f0834c50f15a7b96649825638c9f43c10f38c9f41c41c43c4f9c621638cad31c18e8784ad0b12741c9f07190b20e4f84f838d0f20e4198e569ee50895895a0e20e42cb710b0e31268d98e26253c2b46f0ad2568b84945090615a71a0e15a859ee01a49e9426392623631ce30a10a6a7a3d84b89e942b29ee1121ee508638a79ee98a16879965a83bc9310738c0cb1c6a3a363bc83107097a3625e8590722e638ef4ac3bc13638c2829f99663a16092ac66392727e12516a9f82169f92724a2e9165089f845a461254fce332d0727c2c29d829eb0a4a0b31de8da2e1665a92616128a928b528427c46c4f52b31ccb10b27624a45c24cb558c4cc53c2e8cb4943bc92a2e0cf24cb51e427c10e31d25085a7a8b833cb30cf38cb524c24a6389f11e50816a4998e27c2564c4c742ccb4fd7143cc5)
(k 9 13 0x2b42325390715a5a8838e345441c1c641d414543dc87887a0e5a8e54ec23241cb51ca9687189e88da3241c1ee378b550ca711b2162d47b9664285a9171c66388785388590f2cc8513b14e21e5985395a8a82ec87a0e5a8e533c12341c9f0a71c609f48c71a0e5d817691a0e3bc598e343c19e719ca628938a308b90a4c4f70938f74cc8b92543c21624e8393e12e29e4649b90722c1164f8cf12e9381c64f90b22c2164591e98a1e13742c33c96a2e2ae4ac4dc4b51949c1264fa62879ca6288a85692b3dc18a4945393e0a75148a850a4a56a0e43c21e968a18ad22e42820e42ca722e5688b93a8a827e4b50727c8798a93814287a4a21e62887827c933dd154c4c7022c4b8c73150f087a8a18e1425689f49431cc541c18e1ee928c542c31c3dc27c8598e9284f90b31433c7b8116ab93e629ca87a6215a43c0a731c4f8cf2b42850f2142164f88390b2b431d0f51418e8798a216062a3267a2e09993e26638ccf3150f3952732c9b)))))
(br 144
(br 122
(k 9 13 0x35c5b8c73ac2ecef0a494e05da866389b92b32c50cd72d4f705252f2fc27a28e96a9e29e38ca18719425a98e17e14e2dcbb3bc38c7789d85aa862e69e8779474b54f09e92d23c718a9850a5638cb50bb2564bca731c4ac4ac9e93554ccb3dc25a2d5530f72ac2a65d8b50a79064bca72dcd746c1ee65849c9f2fc13e5f8ef2ec3341f46b99609f15a35c9d1391ae2b4f731c2845b851d2d1ee9a8419370b195723d2322cbb53c2b420c918fa23c13a0fa274b72eca1091a6a2849f0c74bca70bf11633449c49d2f0c713f4547baa628e2b45da3613d2ed235e409b24c24c4f9ee6384f976335430968f727c6685b98e5085d8559ee6b96a8383dcad09193723c24647a0e11646cbf08d8f750c999de5d85f89183dcc719641a8e05b8cb2752718e3dcad0f713720e2fc5584b50713720e5096eb184dc8f08f41c3acef24c26a4f50713720e478a793720e50a465d829e8d89b94f292b184dcbb0b1a9e53a6a5b82b4bb18e32c9335d890668c71335249695a16e24cd74bd17)
(k 9 14 0x29c5b97625e9d95e1631c62be8594319683a4e0a731c2bcbb3ac1d614e6ba7a0ad334758759ae176334938eb075ae632cd74f5170758508cb35c2b449ca79ae66a7a85865821638d3f2366599a24e1964b54f22e6b8eb41d35032d2313f1eea18a48cb142858508638cb26d0749c32c0a14d53d42c13527a85853c9f38ca141c29c31ccb0cf38c29c33d4715a83897a568d99a19619e15633cf75b4668508974ac0bf22cbb19e2869ea2e16e14f4d4a119a1ee95a1623618e4f88d96e11b4b4509761967b832c8b33d0735cb50a481762b55d2829b92b0cf524af3dc0568e32ecf74dc09f50c719767782ed4919683a4e12727414e958ef2bc3bc959073dc48c4f8af1ee639d61c64dc4dc4dd3f41c0a73bcaf093a1611627d0732d6112b22e1272bc569de2da83a92668525631173ac282a18a4a767b8a48538a196a7b8999d69583dcbb09d1ee2dc66a9216e24e6695e77845cc70c716e49c678cd5244fc9590b32d0735d15))
(br 152
(br 133
(k 9 16 0x43cc705d9ee7587b93522a22a638998a791627a53d0f314d712516a0a7a4a2d4f712511b2dcd72ec1ae14e15a4d8d75749e84fc7b8ad26c6ba6a5a98e21e31c46c8789790f0479d643d4f24c28623c9b93324e4593e6b98a5084d4bf10f38c0538cf22c9f21e5f84ac8796a4d4c706792718e4f92b13718e49c67a1e629361ee0c724e5f93e09aa9e7b976758a591b1594cc2fc95aba07b97621e5ba9e2b44cc9790f2fd250928ba8a85b9370c73dc16eb1a1e14f2dd274d428433c50aba21e1421d64cc8d91e43d4f0cf2fd25314d752415a678c70ad13522a3149f49c19e4b899a6e17e33c4fa4e0932d4c743c4ac8785685aa1e4988a99e7b84dd3324e062a66a4a1e0b749c33c5ba1eb189992721e4e82d49390f2dd1b08f21e4d49291519e7b9ae6588a84dc2dc4e91b53ca749c16ea789e8a79374948f12329cf705ba4e16a16e958454929262dcad3dccb1271272dc0a71432664e91613722ce34fc7584ea4e4f84b85392f24e26629d4524a8d95a26613a16a48d1b49cbb2fc24c27ce311b14b3dc2b495a7e4f44ac8d852c9b1d67ba2a5a98e17e1262fc6589391b2dd4f14b29c46c4f88d96e5a93305ba969e87b8bf16e16e3dd1b09f4cd250b72865251535c2ec2ec49c9f2fc1231c65fa4e15a27d3f29c49c14e938d71ee5d829d271ee65827d3f0bb13a38d2705ba4e6b97ea782dc9b9ae13729e5d8cb3dd254d4f5)
(br 135
(k 8 14 0x38c5082666797e24a24a498bf19e0a122c4dcab9492762853f27c1231c6ab93e7298a10648c7189784998a12627e4f92f38c24c3d89f12b1c6979ee5a98e0c716a394e30b5266266719ee1ee26a639260f722a92825ce51333dc7b33c4d4929150cf1c672838c63a7e22c24aab9ca6293e659360678e548c718fa07299667867ac624c2ec67a4613e719160cf39433c32c32c7199e8a8718cb3949f4cc13e718bf0f70e345438c9f32c48c9b88a89f32c4dca389b92f55c8a9c667a4a5782ec8a8e518a39833cc532c08b32c9316e27a6282dd353954f04b99e17e284b72d416e11b5246599eb18a7865a7e196a5926928498b54bcd7)
(k 9 16 0x52c999370bb0f53952713b0e52bc2eca29ea7585785da8a17e2ecf53bc0cf2b449cbb2bc658256a08d732cb50bb06b99e5781565a9ae4f4cb3944ccf53dc16a6b835cf549c12b524c51491d60e349caf09d3d4bb3bc0929266b8b09192567587192b24e1ae23c54d6114346429ce315a9b95e09f2d4929ea5d851c9f0f52ec568a19ae13b1eaa183d53b35c5043d4b538d2f12f0d71d63d4b54acc70a18c715a4d8ef05aa866b99e0f52b449450d4135c1ea5054715a35d2705a4f52d52b32cf74542fc33c4d45a97e568568bf1c65d8a29351c6728a10928a71c65f8cb125196087494e333c1ee6387b99695814e4a871a2a9782dd253bc455271350778e35051514119e929ee5d95e0bf0979ee63a56394eb0928b714e38cad13d24a4d44bce339449c1ca5587285aaa65b9ee6587b84f52f29c5a838d2f2b43dc28aa78eb4bd2b31c38c53c4d5231c6538a29492a64d4bf0ab8b749429c5ba9e7781de29c9d12a2b49ea9e27a5a82e24795f276a78ab8a4a9677a4a7b9767a8256b493d2842d420c7a94b53c3d4f72ec27e5a98e0e516a5d8c50bb3d4bf0458458e51cc5a97624a0e64584799625e5a98a1151caa092516a31c659ee5584954f1252b42542d44598a3944fca1a4a5f85589285a8f7505432669d84592522a578b985a8ad5041165a9251caa782d4928e553cf71566599e08b24a2d4730a78b52ec2d4a720c4949984646f12729e458b52ec2d47299ea986585d832c8b08b254cf2d44fc54d4f4944fc77a2a24a4f4e55041bc538b54bcb735d1b)))
(br 80
(br 131
(k 8 14 0x1265a98e048c8b27c95a1e6284fc58c91a1629c5a93e43c31c5a85a89b92322c8798a4da4e19614122e4998e22e2ac5b9760f71763e9170c71764aa6a10b46c8785b8932ec2747b9969284b48d96e11b20cbb1ee5a810e5aa7e27415643d5713f24ea091618e24e4e92d049a1e45855a36c098a6b827c23c779252741262d5253dcbb1171562dc13a5da8a10b27c5b96a63814e4e97611724a498399392acd7314eb0c703dca7156638954d49287b87194e21c26a4949ea1610b2769a9c62763ac9384194e24e2b8c71c67b93e5a823622cab35c11e9f8939164f98a6684e8478ab0419234d4b702754f29c5b89189194e45c46d2523c778f60fa0e65a93e2c211723c4f91b25aa193d0ad51453d3542cbb027cf72b4cd0a70858f72dcb50ab10b2dd1731cf5)
(br 133
(k 8 13 0x6388798a4d8568bb21e9b871849cb53dc1ee4f92b18a538958958ad38cc70a71ee0c714f3dd0f24c3149f32ccd09504f91629cc507b93e5a84f87f17625e638f70629262dd0f4ac27c5b8a593d19aae91b15a9287b86692a0878f22748d96e92846cb72d42ba4f93317608b24d0f23662a9e16a3144f4b749cd706393e0a727426e53d253dcbb13d19a27a5a846d3d12662824cc509d2365ba4a6b9d61d616a29e41a360d72b4cd046ca749c46c5ba2e11708dac2a791e29e46c4f8b729cf70398b511b53cb735cbb05b8a1aca2c69e96a25635d1731cf5)
(k 9 15 0x23ce331c4945a9ee3bccd1d60a728629e7198e7a86582d4c73ac2dcf50ef1ee66a5619a3d4ad0ef12b1de2dc9514f16e24e638958e30a796e53809d92d2b46f5854f0b8a9e9291e7b8938a714f14e494f712b2dcef3d4bb09e88f3143dcc704a8578ef4943bcf52ec196335251ea7b84fc779166295626a2565a8538779769284945a97607d13d2d48329cf52dcd703bcbb494125274cb05b92a5da8a04396a315430bb196918629de938a793d0af14e15e778cb4ac46c1965a9ee5699a12f28a9583dd2b2d4668638ef048c9d29c2364998e9598a0af1ee12329d2553c2bd3712509353cef09d1de2bc494f71262dd2b2eceb05389788f24cc70ef1565d8b71960a731c5d8cd14f09314e9e92b2553504e91b05ba9e126958ad58cbb0499762dceb4941765b96a11b1d65389e98e0cb53c4d89f8bb1d69292b1de27e11e5d8478cb31c75a7a4981168d8ef0bb1d646c8f59424ea092f2ca11666a7232cab314d7020d1b1d6538cd0478479eea194709d1ee1ee5ba5614316e7b95a1266b98e08331c4acb704e96e53846c91a9e4dc8f0ab0a394f26a595632dcd709d0b72b43ac6b926779767aa2e18e18e62871871a6e3bd271451960f71765b92a5782d4f705a98e6284a925196117254c708b91e32c22e9f88b5747798a4984945a9765b9ae0959965a845cc716a9f84b82d52b31d1b12b09598e35ccb09b92b31c35c6389f32d3f0b546cc5133058c9f91b32cc713727cb538c4d492826e958e327c1c64f89331c24ccb2d4f73350f)))
(br 160
(br 117
(k 8 14 0x42c22a9993a10b3948a91e29c41c6b8538d70a71ae8591504fa4a455072743bc51492a2e1de465152bc42c8c8839431ae5a83bd1721627283a4a1275848c893a0e8a9ee25635c23c24cd742c057a6e8b8f723c23cd7464e52ec24a6b84f54939449420d2b29c26e35c578e52ed190bb1635250704bc83a4aa4a165f83dc8591b50c4654510b23241c13e7ba861194ecd72d41ae8c87ba0e8a98e22a4f49283bc6b8e5495572761de41c1ae2fd2555c17635d074ec710ef1ae08da7a394932928b85d8e509e9266ba1609d2ec6ba0e22e41c4586ba363951960422e959070bf1de41d250e5465453140c5464c71de4ac4f85384998a23c454b735ccd)
(br 107
(k 9 17 0x4997632c9282accb2d429649cbb093956659ca26e24a9d832d1949d150af1ee4948a9de1ee24a27a72a9e31c4942ece52fc6286399a1ee2fca78ef4b40a718a2ed4353c2869e94f3dc77a761252fc6584a8a38ef4948a84f49589397ea49193945a97609d916b28b508f32cc50b51ca49423c4948a95e32d1925612a779ee558628e514f16552432c9d94f54c27a9d865a8e3dca7a86928558cb0f71564b89d862996478a18a1a7643a3210e11e254bb18a7799e24e25aa7897ae62ac22c17e15333d4f4948a8a79ca478e60b529c494779192ec8312b07291e8ca665ba3618a2c60cd58d3f066ac68da4a24e8a822c4797609511e1ca999762664e96e13625412a5b9166795e2960cf53d1b0c53bd2d09398a133274b709391b50c1168ca666799603bd2d2ec53cc71964a91508c97632ce509e8e52ec27e2757d27a638a18cb22cc509f98a32c1152b5632ed250ad05795abc89291552432c92a32669268b82dc2dc6699e8d866a5e16a7b84986598e4cc524659ee95846c8b85d9eea48cb494196728a48e52ec7b8a4815ab1a9292a9624a8da9e0cf16eb1899a6e93a160cf53c24c6788d95631cf70f727e1ee6799627a32ca482fc558b7254bb020c9f31c659ee05fa362ac95046ccb54ca19166796a22e22c49c8da764b42ac4999662811b4f5635243dc8d88dac66583153f1761767b85d8f719e8da76928a489f91b32c5248ca7627632d2745507)
(k 9 15 0x2927b8638ef46418a9f8659ee0cf2ac286314b527cc741c21612a2d53d0f714346d1929c3dce314509695d48cb51494550702365a95a28648cbb41c778729c6678c708d85da2ea183951910b23638a4622e16a5150755c236a18b51caa4871871a8e3948b90b0b541d2d2fc2465f85fa3617e4dd0b0a2838a764b539096a465da0e2727784590b38cc508b84fa0e13e858e52fc15a8584b4ad13e8398e0b541c3e87b85f8cf45d4332c51c9c89f1ca629369389f9450b29ca93814348c7197619672a4e7b84cc13e998e349cbb3bc51493892838cbb49cf7099856a8638d273bd1511924e14e38c638cb08a92550c658439c66795a17e594928638cb232a2a5625638c678a28b73bc2144a9250e34ecf70e30ab3bd272ed1b0498cf11e568bb0ad0ef2ec2363bcbb215650538f732c50c778bf11e5d83e99e92850c96a7a19e9291939418e2fc658e54ac2fc499234942465d8cf0cf196494e5465450bb05f97691832d233942b45d85f87b99672a3217677a4e8b95e13704fa6e4ec939c67b8939de047a4a7b89283dd2538d4707bac216a3143dd255252b0638cf38c31c7784b88733d430ef0ef24a6791e56a360930b518a495494ac24c0c249af224a455492b5170f70c750c62816e9f8f74ac4f996858a484a95e11549c6288f32c16e18a51cc746c778a488d9967b9061963149f0a194e38c7b8b528a0af45c7791b1ee92846cc73152b1491962bc14524aa78a733d1b08f3bcad464cd)))
(br 176
(br 56
(k 9 16 0x8390f0f72d4c70959ee0929ee5da3619e8b82ec718fa1262ec8c92523d0f0ef06795a0e33dc779768d8778c719633d0f4ecaf0e310f23605f9763148b236838e355c21e13e8398a0c541cb54ec31c1164a93508d97e41cb52ec43cc54b42ae4b4bf1170e32d4c7117087a0e3e9964d87b91b0998d61c64647d43c4e487a2e0e331c4dc7199e23265a2a57a4e18a3dca18454f708b2664950f0c708b14f43c9292b1de62a2e4987b84953b24e8d8ac92745cab03dd1946c4950f0cb126455170c53bccf05a9ee1764b424a3bcbb12b24a628f72ac13b2d51924a67a361763142ec628b54b43bc4a93524a31c4ac928ef314930ab92a3145a85aa3209cab2aba4a67a1e05a98e19e31cc54ec3145a99683aa61153dc4549286392731433c7b92d2d50727c574568c708792555c8a92b31449c83a5a0f74dccb42cd702bc9d8fa45c5a98e1072166b98a0779264ec9d042c6ba4a4993b3dc2664951522e579767584949f0ad13e35d0b056a3642ce311b21635c2d46ba0e06b96a559ee15a35d1732c41c2b46ba361c620e46cf72d420c5688d90b35d1731c1ae7787792d2461ae3bd273dc3bc246929ee8a85a8c709291e10e719ee2ae49c7b9de15754c4643bd252acd746c286b4892a7a1162d43ac4e5234949f41c2365f8ef04589d2363dd435a42fc778eb4f435c4ccef0ef1ae8d8779eeb2a2e053d1b3dc8f1172fc23ca18a1a368385689335d0b2ecf5)
(k 9 17 0x10f32c43cc70718c720c38c638a98e31354b4bf43c54c85883a6a153254b52ec28e4e433d0f2fc43cc70cf0f72d48a9964da4e0cb1c68d865a0e18e22a29e24a47a3642cf70525152165ba0e0f745424a7ba3623613b2dc659ee83a8e4183bc9312a9585b88d91e1c623677858d1b21632c679ee4995a0f72165b8930494f72dc8f43ccd0bf08f31c31c66a5617e0b72549d0958ef45c1de92a0e42cf72eceb08da0e1968b824ea492d45c4dc95a1e1ee24d074d42965d8eb20e46c878cd0b70bb41d3b1969284b8950b717633c968cb45c87841a0e5a86385b8c726a3354910725612b43c4dc959ee41d6324e65a2a0cd43c43c1de9da360cb43c9311b21e99a4a067a364b87b9365a88789992b45c2dcef0b53dc758998cb49d1559408f0ef2ac3bcb72ec2d4559ee24a67a360832ec12d1ee478968f72b4bb18e498464b524a6782768d85aa5a5d89299e5ba1e13a33c7b87b96a16e32c66a4a1ee9aa0ea9831d570b732c66831c669262dd350bb11b12633c5f8b752465a4a12732c66a2a859ae0a3a3641c8b98e20e38cbf11b22e3bc31cf72b41ee1ee77a3611e2365f8ef45c18e5f848d2523d072ec17635cf70ef09195a35cf745427e658c70a19967b82b47793a286286779ee5d8a593313a16e9f9ae8b825c3348f2dc49829c5fa2e14f23c539ee08f27424c4795a7797608f50c17629c832dcd746d650ef0478d75b4969ee1ee8a8498f70c70b73dcad0479ee24e5f85b9de5d81de5d96e6ba361263dc2dcd741d530cb041d1b2dcbf08b98e2fc32c9308f2dcad08f2e60a717e8b853c8f14e7b84794341d1b07b91e5697617e22a4982b47303e8cb46c832dcd742cf5))
(k 8 13 0xb531c0bb19e4286792a19e92a3619617e3bcbb19e8b8718ef17e31c27ccb43c1c67b83dd1b21e77838c7d31c65846ce333d3b2bc09726649a1e19685849a2e09522a5d88b90f314ef0c50c51f44d48a88798a458968cb45c3146796d25a32cb541c3dc5d8cf0ab0cb3dc43c8d8459966796a13327e578cb1074ed15067a2e43c32c5a9ee72a3228e3bc5690710f25641cc50bf11923645c8799e57833d1b0bb41d3b494d711712b3dc464d711722a779070af2fc22e498af07d16a9d98e0bf49435c77845a0e4986b9074ecc53ac11b23c23647a1627d07071a8627c22c2144ea4a45c8f3dc1568d90714b2868b850d1b126859ae14f0f72ae92a3641c8b9de24a45c24a83812346d25595172ec1763da1623642ce32fc1eea787b96a12642c50c479ee8b9960930fa8d8858f711b13e71838d1b0e342d4310b04faca7b9ae5a853c4da8613a2acd710b17d1731cf5))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch356 : ClosedState 0 238 (0x10000040006000000000000000000000000000, 0x115b3198411011000000000000000000000) :=
(br 80
(br 82
(br 133
(k 8 14 0x34c1574ad2f31c8b825a9797616e6989f89f12d4bcc741c4348b829c569a60d21a69797683a9e0cb4ac1575b52b4bc8b84bcbb12f196618a693d2d46285689795f0a748cbb53d0733419a2ed4f09f15a6584f8bb43433418e5a8c327c568bb41d270538c321a1868393e1ee4344b44bcf741cbb3ac09f0fe6392d2c6a191b11b3dc46c75a2e0c322c7ba4e0eb0ad3341fcbb22c12e2dc8b87f2ec2dcb546c2d45d9eea784b812e97aa25d82d46193e157544b1a5e638638978c71965a9ee9586683f92f2ec2868b8930bb30cc70f708b12f3dc5051b2ed4f03dcbb0812d4830bb30d2707b976314eb41cd7)
(br 131
(k 9 14 0x9f11e09f214a731c4bc23cc718a29cd30c715f27c28696a5e5d815a479a613e6384f48527212e6994e12e4e4c511b29250446c6995748c0c22d4694b44bc34d4308b25a91ae65da9e18625e5d85384f84298e5d96a18662856c8b16a0c708530d4322e5384f98a12328645c8b0a734c30d1b2ed4f33418a6682d48b8f65046192f2ec4bc2ec931866382dc8d8f72d4668628f712630cc708b25a25a1ee4b53d50c4b4a08c346cbb53cd7029d3932c2dcd7065a7e14950c8b33458c14e4593f4e4568629ae63827d232ec1ae48cbb0b532cf749c22e29cd314125e14e958d70a727cc703d89f16328635d2f28229c35d174b44bc778968fa29cf72ec21a4b84f88f31c34c23c9709f31ca702dc4b8c753c50cef0c74bd2d2ecc306b8a722e3d9410bb4bc1764fc4785d9deb992d30cc53ac12b3ac5389c96a6987584b9a61a6539860d725650c69a824d45053d061a5613f2d49f0c335c9312b13e5385049ea562b44f8d73dcc70a78ef16e5384f4b72d445c246458d31ee4b42246ba7aa789a9de3d89689191629c22c7b92d2d49f08b1a616a4f8458f71a67786b9434b434c7b85a9ae9ea821ae14e2365b8c711b35d4f08b1432469693e116286968d33bcc32ecf5)
(k 9 17 0x30ca70a750c65a8e17614f2ec65a763acf714727e3dc14325a5d8c51ec4b462aa6a785994e08153d410cb0f61962ec7baa6504b504b976619ae0bb30c668eb0538bb30c7596e0c533429cc30a71867598e1d67b8a78a72660972ecc307b0b34bc2ecc361417625d2f0b71fc5796a14e30cc535d2b061a560bb29ca18978c34acc70af13d12b14e34a9e12f4acc73dc2a64bcc703d95353cbb096976619ae7a814e66a5614f14f29ccd1411494bd3b04b54f1ecf52ec3143145399a14f1eca0825d4f4bcbb35cef057a560c34ec9b84d8a726e9198e49c4ac4bcbb04ad2f13e638cb0ab04ac7d16a29d4f4bcbb4ec29e978cb49c2dc5044f98e1565d9d67b833449cc327c1335b4b48c353c698f70af1ee9397677a1a1763343dc57a4e3ac2bc628bb35c0ad3345d95e1766ba6e15e7a86282ccd72ecef0b51d62b424e5a97628619a2ecc514b0af50c8d96a6b84e4eb0bb1d64e431c5d8af50cd74dc2ec50cd70d7314ef024c24e458af50cd731c1deab9430a726e3bc8912d15e3bc2bd4335cbb3d54105d99a143126638bb35c35ceb0699271d65d8d73bc1ae639ea97834c5c51b0af49c2bceb51c18e538c54e42bcbb0bb35c29e5d8969ae778638d70d729c2bc6b8ef2ecf530d17)))
(br 122
(br 131
(k 9 14 0xc34ad3f26e22e0c727cb509d09d16a5d986a1845cbb0ef1ae4e827d472864fcb55842dc1ae4e98616f58c50d2731c27c778ad09f2d44dc9d2ed410cd09395622e5b89589f16e5a98e14e274c31171692246b848c8b061a9e48d1b0d73dc6d08f2741ec5b8891ae5a9769e85b8c309731c069ad2a7986069a8ea78b5053c5aad2a198650573051c3e89d53cc316a6b88b8ef29e2d451c2d54314753c16aa1a82b9850cb093d282a78b535c5d2ed2d0d319a13e22e568d731c1a612d27d4309f48d4f12329c13a46c891ae8b97609c95a35c9d13929c08f1de69a8613a4b523096a8646cd72ecc34d42748b8d309d1ee05f1de3d89f4b4246968eb13e5388d89d0891ae3da2e5d85d8968d32dc4bca713d25e8b98e08f28c6989598e0ef4ac6b8a19510d72a29689c8d74d4ad0eb27e1ae9a86ba5a13635d3d2dc9d0eb12d1d66981a6a3a5a3ac9d12b2726394e12311b4f45454323c4b49f11b1a613a34d3506387593eb588d9471aea8a5aa78698a1a5a77976618ea18e13e35cb50778d751c28d3f30c29c27c50d2f2d451c25c66a5650cc35442dc12f35d5b2862a29598e1432d45389f895a5e4e986a084bc4f8ad31c27e28ea88ea61a5a16e28227c1d6a0a5635cc70958d727410a25c7529cc34f481)
(k 9 14 0x5687797635c35c810d71743ac698bb15325e63813b5bc9d1766b9863a831d470c32b40d27b8ef2ec0ba2a65a9762dc61825ea896e1611475a4a893a2a25d9863a9ae96828d4f1691467b81ee35d4f2ecef12d16a05a92d53cbb3dc4b44b4b535d530bb0bb23c0eaa79c603aa5aa780ea96a9e5d9ae61a860a728614f30ce351c07b1690b54b46953cbb3dc1762dc40a9e05ba9e5d8f72d44fc2ec2ec7553cc335d3d0bb18e0bb18e3494e2d41d453c53c7535cc304bcb50c705193a6b986be8a79330c70a593a2ecd730c755441ee5a86b9869ea560558c350cc70418a785aa86a098e14e0ef2744b49e94e3a986a385054313716d25ea193a3dc6681d4598ef063a96a193a6195a14b23648c6186194ea7847a861232dc5385049d23d3709d14f1d630c930c32363dc9686192d2363dd352b4ef1370933bc2464dcaf1123d84f496a9e15e4b4ef30c752ec52c14b2365da5a16e9aa9e08f16ea591b4f446c3ac53d27274578cd02d29693553d6309d14f1de8da8626a4b49e9430ef15e9b8ea5d8f617f11e16a2ad4331c22c0ad50c99ada4f49d0b54b4bb0939d628649c9e98e12666902a0850cad824eb198e16a4fc5799ab692d5052f052d4f46c22c8d96a05696a4e8a731c52c2361d54f23c50cef2ecc335d17))
(br 98
(k 9 16 0x13e13e85842c8b9072d49b49c2dc518779a622e12d2be518bb1a61462ec8d88688f34d4f24e838699dec089391705d8d3434ef5b4c30a793f25e5a85d8b52566185da2e1762d42ec2d4c74ad0b05da2e3024b45d98627a4b4b541cd708b8a71ec25a8ba5e17620e6ba1622e3024b507093907434ef30ceb04f89b49c4ac24e8591b22e29e49d072d469816ea7a0e3bc216939171173bd6d2ecc30538c353c14e30d4f4f47789f830cbb53c282a793f0c34bd2b1deb689e94d08b2d44f49798e28630c77a4e13a524bb45c16a2ed4f11b22e2c630d275b416a4b84bcb531c29a4e97695a160b531c93846cbb13a29a31c286638a1a4e5a8aac0a0e6b89588389d1071de9697611b13a3d90b35c25635d4125e30c550c725624e3bc8589b8ef45cbb04bcc724e2ed1709717649c8ba166bada7590225641c4f88b9ae095a1663850c9f41c27c42c41d4d31c41c859966b96a1161de8b86b96a22e20e5aa9a27a368a887790722e458838ef46c852eccd)
(br 90
(br 102
(k 7 13 0x9598e1766ba3613d2562564352f24e63829e9aa7a6ba161760cb224d71352b415a9aa7a8b845c13eaba869c9490a19164fd2710d15a11646ccb57432d3d0bb18e4fc698638e319693a6a83853d2b1c61c64ad0b12b12f2ec4f50b35c11211646cbb35d170a318e2864f50b04f98e7182b4c71ae5d86b8a18ad054c8599611b1ec97946a69ae44846c69a9a29a9e9760fa27aa19c6a781f4a19164fd2741c81)
(k 9 13 0x3dc2567b838cad2568d89c832c692b5170f707195a8da76578057a86a0a2e42c4e44fa0e6382dd0b28e22e41d39083883a6a3495a65a4e24e05254f4ac4bce331d1b0a7a561c6938718434e30772ae95a5e49cc742c1d432c6913f15e93a2e1a631c46c5d84b49596e638fa12f2747185b89f0b731c27c979763e90227e1764f8698bb2dc27271885976106568a485da5a5b98e348639570c734c18e4f94708d96e16e6389f2ec7d05b89751c4f8a389f09f18e2dcbb1f4810cb15a27425c4e4c738c5cc2dd0b2ec42c9e8639470b718e27cbb4b47513f18e16e31cd30d32165da6a34a9e0b715a25e4fa1618e718348349c69c8bb49d0730c2761762dc61a9e15e53c9f8f75b430c568b71d49a8d214d53c53c7b861a7e0a79412ec6192e97ada95861841841a9629e8d852c5d927505430c727e2ecc31a427e4cc8b09989993a5b95e28632c9798e1431ec4ccb725e5da6e8b827cad16e16e32c8111719657c3dc22c7ba4e4f82aeb18659869391b0cb176a188da2ea78d20c750c9995f1332be3f858cc727c4cc1491f55114d274bb53c07d54412eb693a5d830d6d31d2f0b6a8627c25c504cb53c2da3e8c74bcf74ad0b0c318e14657445c7320414646c5d8c75342ed2d0519120e64e95d12f2ec811f446c16e8d8f732c4bcbb09f31c31c85897976618d218631c13a42d4d14918e9e9022365349a8618f71769686198e25e07312e4e8a49122c64bcbb534811f431c22cbb2361067b8af83dc63b2aa0a7a1863dc2864bcc32ed2d0ad18e9a8d2a78a990b286216186a190218654c54c58c7b90629e4f4a49868585053d50c6914109d1761d54d0c32a642d351f52741cd7))
(k 8 14 0x31c5da4e09d1ee5d9d613a0a318e20e75a56538e30b71d61173bd6d2ec14e38d2b154c30c313b1ee14e30cd74f41963bd270ef0bb4f4cd05b8cb286a592713f29608f31c5dac69b8ef35c2b45d8639ae49c2722b45d8d753cef30d17032c8b99a1969388b8a5a9e6ba7a85813a569a625a34c8597618e2b45d99a18e2dc3dcbb35c31c31c5d8c355c1869c8d732d2741c0c707b2ed172bc20e63a4e07b45c83883a1620e5188b95e13720e4b5171071f4bb0a591b26e8b90b20e639ae02ecd742c51c5d8639ae49d174f415e2ec69a9e77851835c9d0d74b4bb1230a32ec9c85d9ae63823d470c750c42d17097176969a60d71f52741cc31d535)))))
(br 152
(k 9 15 0xeb31d1b0ad16a04d98e5a8f61a631c0d32d4c726c0c25a9153346ba5e0b31c64b8958e331c314d730d0f12f14a3ac6786b850421a87a5e4d8eb2d4c71150d722a5589590f1ae528959152b443425486a5e21a8a96a669ee019e6395a35d1b0638d730c67a1e053986699de0c343d0d2944bc8d861a1e21e678e3067a1e9e818e618cf43d0d2d446c31ceb21e21e1ae7592e21e21e4a90d33414f34d0f4f4c50eb08696a1374bccd18687a2a9d8878679ee02564f9ee6692aa280f72b43dcd754c2e6878f74bc61aba1861cc2b487a4e25e30ccd25438c7b835cf712f43c7919a8694a27a29a0cd3dc718ea12f35c878639ee38c7157421e67849ccf19a7b92a0cf1c6878eb0cd0eb35c31c2cc6b99e335733dd0d2d41cc1d467a1e3dc46c51c9fa1e3dc1d55d0cf2541d50d2d450499838d0f1ee2364ac879deb8830c4fa1e3bc504f710f1de3dc752543dc87a1a66a2a5781e4ef0d319e7b834cf72b43dc30d1b0618b73bc504f7254cd0256698cd3dc3dd27066a568d92aa680ad256669ee4aa8a14b4bc938939d62562566188d96e7784ac9796a1371665a99e12727c56941334f7454f5)
(br 160
(br 122
(k 8 12 0x27e49cb505799e66849ccf39449c678308af17e35c27e2bcad14b2666b99e5a8929450af4ac1163095a12727e2bd4935ccd0539862462bc50c6b96a679ca8b8958d70d30b2a2e619ca1ae24cb501f52b2dc6b99a7586992b1ae12527e4cc8a9a65684fc6994e27e5b89f8d30d323c6b95a22a13e2b46ba6649caf334ef09589596e28e27c1dc4d9431669596a6986b8b29ca22a49c9b8b31331491433952735cb533c45ca185583689538c9f1ae1c65a8778255674acb7334f7)
(k 9 14 0x4f87b88b8ef30c1a6538c50c73dceb4ac063ac649cc345c758f708b9d6629ca0c741c7b831cb50a529e728638979a6838ef30c16a7b82d4f72364188b8434b53dc77a5622e3bcad3343dc1ee638cd2943348398a1ee729ae20e16a8b843445cc531c31cf71de9586682ba43517334c535c3dc29517394eb0ad2563943bc2b5070c712f1de69825c63a9e514e545cc30c70c73dc31c7b9ca6b834c63a2e41c1de618c50a8a1a314c74ac314d70d70b545c7b9ca75aca49834d1711541c34c9f8ef20e20e29c62a36a784f85a95a23662851cb515a8a8294e31ee72a4e11b31c18e52a4a3142943dc692d42d4628678ee3dce535c16e6b845d2b09335d2506394e728348a52d40d312545d814ac6b8e5314eb07ba561ae8b88b88b92b3ad3f16327a8d875927454cd52433c6687298e0b718e14a2866699e5682cccf1860c738d27394524538c50a499a2d42d4e533cd746c1ae6282b44f9862946b96a18627c2865388d99e568499ae63a0e12b2dc2d44f92b31c2dc434b535c35c9307298634c394c709598e49c6b99a53820eb191b35c1ae939ca0c74ac334d71caa898a75869823cad05692a434a506ba369299a77a761ae3943bc3dc5a87ba8a958d733424e2b45752b1ae1d638c35cf7394a509521a6689228a49c3bc515170929c68d99a1d63bc7b93e18e30ca48950a52d42864a95d1171eea288da4a66a5619e19e938498a73bcad0b535c3ac8b835d453dc38c7ba4e72b0219a1c650c31c33459a5e9586795a35d1b0868b54ac728868e516a6b9d60ad0c34ac6b94a24a454cd3bc1d6958759ca145394cf0cf16a6b89294307192a4f8d7334f7544af))
(br 168
(k 9 16 0x63a1e3bc31d071491ca086a1e63852486a1e394cf4eca509993b5b43dd2b0cf0b518e7b8a74b418e4ad0f20e0e531cf724cd70bf0d71ca638638d717e5a8728d720e629d60cd3bc8783bceb0678ef334758679ae8d8638928e535d0f5243dc43c2d51b35c3dceb4b44547285a84dceb3948a8e25787b90f1ca21e5784acf720e0c74ad0f0b525a2bd1b35c31c1eea18578f735cb50e51ae41cc53ad651ec41c7b84a8628c70b718e41cd35250f049a1e18e7b9ca1ee43caf052a1e10f295072669d82d52d15e4fc778294b515e18e498728528af2d4cf0518934acc543c18e49a0e1ca2d4639ee6b85f85f9de18e7b8578931ee1ee5a895907314d7035cc73dce53ac0d72b45a9ee22a4954911b1de41d3b07b8ef2b46b95e66aa61a631c57831c5a9ee6b8eb0e328a454628778256454e3254f72bccd27c31c31c31d1541c7787190705a99e31c4dcd343c7794a0cf2cc9d90f07299e7b95e16618a16a67a7614620e3dcc724c18a518c716a1ee72a5a09729425d0f0b699e7b95e6b8698bf0e50f735cc70d702bcf74ac7287b9ae5296a1154ec41c6b9261ca9698a7587186b9ee1d6a4846c7792a2d462883a2a9d99a9785f8c71d612e17ea389598e18e0c7294e535d0f066a8e35cef023cd351c23c86a1e09731cd70978e62fc7795a14a5aa0e18e0ad1ae6382b4d341c778729d652841d453340ef214a5204a70c710f2c6698868b32d43ac7789da0e66a2a1ae3ac35c7285f9a68783987b10f454668d341c3ac3950f0879a62d507204c510f1230af43cc701ec9598e879ca31423641c8794a5a815ea391b31c4ed070af3bccd38cc3)
(k 9 15 0x2bcbf12b21e35cc706986b98e2c8578c725643c95087a5a2bd0d1c66186189521a3c8598c70578c71a635d170d743c719867282fc638cf2bc618729ae1a61a62bccf1ee19e3dce52942bc3dcd30cf394f52b421e678e325a1ee38c3dc7187b8e359c3dd431aec0838c6ba3645c35cf75a4af043d5310f4bd3b0af3dc18e33d3b38ca50bf0bf38c678699ee35cf52d41ea394f715a14a3d4b50d71ca14a1ae39435cf73d4b533c49c4ac8785388f2867294a3ac6b98e1ae34c35ceb1ca2d4c501ae16635cf73d4cf2d41ee29c9394a16a758499ae638428e50e52d4c51ec2367a87b82567b9ea3acb707b9d63d4b534c14a35c15a3946b9ee7a96a678276528d719e3dcad0a528635cb531c35c8385b8a516a8782d4d73acc554c18e20e62a4e35c758143166678d73dcb53d49f0c7049a0e38c5996a25634c728b53140e331c236638e33945a8ee0ef4ac45ce51661ca7190a52839475a2e3bcf530c1ca6286294a11534c72886849a0e21a718879665a88388b90f3945a98a0c738c45c46d071de3b8538b3214a530c2d49d89335c0b3214c31ee1ee294b50639174ac6b8e5314eb091869867a467b9172d412b0a7966979ee69814a7ba5e6786b9170d33bcc3184f55c481)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x10000040006000000000000000000000000000, 0x104b3198410000000000000000000000000) :=
(br 88
(br 122
branch49
(br 117
branch68
(br 102
branch72
branch89)))
(br 128
(br 76
branch116
(br 82
branch133
branch157))
(br 96
(br 76
branch192
(br 64
branch206
branch220))
(br 132
(br 76
branch249
(br 84
branch264
branch281))
(br 84
(br 82
branch312
branch326)
branch356)))))

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, true), (109, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, true), (88, true), (109, false), (139, false)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true), (121, false), (115, false), (109, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := OMA.Board238.result

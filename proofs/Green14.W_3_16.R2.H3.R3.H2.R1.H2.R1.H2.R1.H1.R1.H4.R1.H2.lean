import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private theorem branch0 : ClosedState 0 238 (0x220060c000000000000000000000000000, 0x810e1010100000000000000000000000000) :=
(br 113
(k 9 15 0x5fa1a0a724423e4386397e56a4a15623e9a8538c72d492a3a25a4744b5150c71472ac162968c14751f0b917e23e4b85590555c4ec8298e92855c63a2a28a27460855a3a8f813b17a97aaaab85f92f31d25504c911d097a4a17e0bf31d2f454b910d05f94e23e63a4a0b52c429cc70992ac29d3f23e8e98220a11d22a5597e1dc47c97060a3aa382f42b45c8bf4552f04b97e8f98e64a6211220a3c8c50ab10d27c43c5589f21c2b44354712543ca70a717a17a8797e0bd51c8798a0bd2b44bc9f31ca9054956143262a393e0a951c1164f854a7a8794e23a043a3e4ba1e5f84b825d0f2fcc52c415a8f86a82254310a4d46351c10e5688e9565f82acad0868ab214156a18b4a629aa8e17a16226a5ea7a1432f52543ca7029cbd2b4c73041565f847c5497e3b892862a1e0ab494a5a3e4b88785e93e1355045e95612e2ac6089110515612d3144f9465ea6217a12d50cab47d4702f49f4bc2b51f31cc94844549689784552f55c485470912aa27a87896a8e2624c8969152e4a30969152e4ab05c93121e96844a425397a1724744b49ea1e5f8264bd0262a38af8a5a4a9793e969152e4c705ca5a0a743d210ab1628e90d12f4c46a853c9792247487a4a60a220aa888ace21d0f4bc4bc2950f4b44b49d89685396a9fa3a0a92c52112d0b110e8e82149aa8e9080b52c50f4b42c421c589564fd1d08514721e9aa425385588793b0ad1529790e1565397e608524a19320972c45fa5a09517e12a58a5a3051d04ec5597eb388792e13b28c2ce284988f655a8e9099223a48447490a8625a18213e264b547415a64a42a382fca915a4452f31d01)
(br 143
(k 9 14 0xa595a928494588ad0a94f45f95615a10e2ad3d17e63a3a02ad1d4948911d52c1567997e868a28c1058a8a3051d0b90c315631c8914518e5fa5a28a0c12ad1d0bf15617e5c8c74b54132432429c2b4c730426417e55831492a96639828e87986398218e28a31cbf32427aa385185ea7a17a494bf20c2fcc92e52d4c42f4648988c104b992519560b94d428460a9214f55c648f35041923cc974c4c30c12822aa2b42f4c94c4bf0bf0528b130c2c4a097ea28478448ad162648569820c1143234872fcab4742ac5f8489861820559828e97e18261a92869b228221e18a1e65f95217e30cd91430a7186a39161860bf43c7996214664a5aa28588418f32a42b451c529066c86c9861b23ccbf05391e6084b94714720c5f992558609470c317e304f34342a44d49699212d324ab12d18225a649866a856855853a8e1495b49895a6082245f9566498e90815a9f8b10a191e909560a95144fd0d0991e62964d50d29cc50514ad27451c28e799065599205aa624d49693a25a4846088f2ac1164b521047ac64b4b51491924ea8a26a869860648f3574264648c14c421d3525a4e825cc30a721c14e9693213214e54a9a13f59cf31412c64b425ab384caaa2949d4bd450504a68f31069f90e27e294a72ac0ab0eeb386084c96a2a42745a8a95048702a46090622c8709d1825594e9fa1a5f8648539820a916a4b8ab09915653ae616a55c16a96a96152978ee1214bc09959c3a96a13a3045395696912145296988a2a5e25e4d5212b42acbf31d01)
(br 95
(k 9 14 0x558558c716aafa3a23a43c2be21c43c43cf325c7391e1e6559621ce31c3cc2ce73a3a55982908798214799566082f50f16a304b9444064956a1a2a1e6888649152224b85c85c856982558f329c23c364ab0b90bd36430429cb547479a229f85545682e515324970c91e64440f33249d09d13217a1321325e9e64b9728aace31d2f0a31334548882acc10569566c8c947420c56828a5e946454c953c364475114fce74c417a6c8608d90bd2223655520c22a5c8c10ab364ad1113cc13a5584e8a31dc274454b925cc905582ad312b4c1044a3a1492ac5e95a6c84e84ec9d2b417aa18474811492745ca76519921b20ab3046c95a1362aa17aa18a8a6251992a79ce2aa0b93042e4d92b418e28d3b20a30cc905e97213a26c518a289d1152e497324f30831361e613a1e6519923b85545697228a2742f4b93249753c1b2438568c931d434bc454828518973cc2f4608a29929084b4b94442f4d943d25053853ca748cc1073a466c839d23073aa29282e45a8264e7365234455509fa222824cc13518a988ab29d3f3044cc2d454a7e13f4c4548b539cd947430490853d3327e889e686814556c0b113232a8a97a5a87830c58821c73a7e4c96a0c72d4c109d18e9781ce5889954c264ab0b39ce4cc9798e96a2218e14518e2ad674b428a4b5674ec3041063cc61ace4b84d8ab31d3302a4609564c4514638ab4b5670ab0548c1585674ec0a920c304ab59d3339c39c2d6a28548c12ac4c50d59d3f47451496823c62ab62c2b3a76063ace4490d4cc1564c42ad2d59c116192968c159d3b0ab4cce710d15616159c5848692e15673a661862ad3b53c2a60c93153553c23c29cc54ed0f0b3a8a31d2f48501)
(br 83
(k 9 13 0x2c5152e414f434791312c413e3cd0d2a52102aa3ca8e43cb915516a29e8aa6222a22a5ca4a43511020d2d2e421aa381e4e743c1cea391d21e58886952908a185854508516a9682652d50d1d13b0e728a4354704b4e750d0f016273a9a4347953d21404c511d09ea8680827c5e90d484262434ab44426447414a4aa5a484ab11d09f48447490956a1a02a398e05590a2d44d473a868e90d08e93d55c23a9e82ad1d13d55ce721c82a4a15954c638b90ab05593e5ca460892ac63a3a434276ab94f05ca7a87a4a88827c23c73956a78738c751c13e39d5343c2a609120a4784f9ce55a9e08f09339d5343d250a093e11d20aa0a8e86a4223a2b421a2ad1d04d96a888434558e74152108688696a88831c86a0a90ab612d4742ac6390d4854351c47413e2f4b54453f105086a9609f5a50549452c2d53d1628885cc5a50524612673aa6292558628b4a0a86a42a7a6227e0f25a8638a1a1e9682145a956434638558c721a162a984d4a8ab29ea868e8214ab0ab0ab50d4721e09f09343c73aa643439cab53d21404c1)
(k 9 15 0x92880a4255855892a1e6182ac87a4a48d570909aa3144944cc9109d95f4850105150148492a1e6192e1aa3142024453d03a8f2908444b52c44950506ca4a20290956609ce09d21a6084e88a9721212f420a9098286a8e0b93040d9435212f4e709d1723544c48e85ea4286824a1215850d364bd21c1b210d365212f44849299273946242121414c112120a6486090e0c10a33251d05c9b2146414c945421a548d9086a82152364bd304414414bd0ad4548099290a8e1b21b215214f28cd9484bd12527a1b2828a78890d92342a53d484c139cab02c482882a1a24a2029091d21cc12ac1568e901125125304d955c23a0d94152509892520a4054f21e909821aa5186a836505054a7a8e84f89ea3a40521304ab39c4748088e92105153d25a8e9214055f05689ea3a60809f30454a7a8ea02484e731c8f50c4b42026390f4841926c8c10c939c5150f4940c74052d0628c740486a421921923049f04854b27c7398e98a8e15522a88888a1a1e62ad2501ce928b522a5ca226a81aa3ca42628828ab12f45426231455a4280825e518ee099a0a5592e13112e518b939d253244944442a6202435332ad2151cc153c3646486a8908484ab21a4f9821210ad454ab0ab404c9047490961324ab090982868cea3823c49490a1a152364479566090e1aa31415a254548fe16224a5c93e649ce13e0449568e92511d25e9898212f494c90ad23a2442b44949f0892acc10ab325210ac8afa961512a53d474152528e71472ad21404c750c9b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch5 : ClosedState 0 238 (0x600060c000000000000000000000000000, 0x812e1010100000000000000000000000000) :=
(br 128
(k 9 17 0x892ac1325a88e8992825482d4548c121c51873a9e5398a15624ca198e0ee054a9a16a3051159c870a91822ac2a46090e5384e8b388b2a4e71470ab31c738558aa94714d59c870ab29c274534a939c8358c51c5385a8459527394608b21d130a90ea1062ac2a4770ab51c2945585aaaa5048759cf32fc3043054527e0bf156549ce1820c70a31e622cbf2a460a8a8fa6a0e727e5a8a584297e60873a260c11e43049905f96a3053f44438c2225a92a8da6204c97e5a82225a83cd572a4d70c12fd1d06ba224151b05a97e16e608305112642841514749920aab95289a6618631c2265b8bf11b31c50822639cb717e4c98aa2844c44d05264a48bb0a290a2648f8292a29327384c931052932a8a225f838ca123e12a5451130c4446b8c302fc995244c51138cc727444c5d84fd450e30ab132baa9213228c89a3e14526ab995308289953c8f9462d64d51339cbf0a50ab8e751451549264c50d714b17e4d412a52c5f932a49c66395228a1512653510a05f93a55438d4b26452c5647927e42a9218650814644c992fc2748d9868f8638264a309926a4c5132fce713f0a55a4ac89985297e31c9913f0bf0895a49faaa1ae155264bf5451d11f18e12a6b816eba9122a24c97ea4816e6b8bf1e44ca628896a1424448f8a298611b5149a9c629e29c2ac61a3e0c7156428a122271a960e35149885b85d4a29322ac855248f84287198e8897e04d957514a123e1324c51144c2a426454ad60b726c53a3655c988544a926250a0a60a4e182152998225431c620a608ac8a9314a109fa0a28412a2945450524e4fcbf053a7e6395213f29c5289f9422a4c516912751429c5b98a60a920a594e628c71131e65f8315590c351d2747c1469f853851c7b49ca918e29204154f29c5fa7e1762a650ca694e2dd311e414e2fd3f2a4c539d21)
(br 108
(br 107
(k 8 13 0x89a66222938a59134c424a4cc93aa22b224e4954b2269893a26203ca624da660938ee4ca265a849d1312724a9095223224a4cd6305592aa88088aa2a792a5596a5d89884cc89a625b85588c90213524a40aa2266909521365a8585452a215213620c9191320488a4e24628a48c8985aa3aa882d5514453308b16e13349c91893a2624e8896a989325f827d27049c41d2520c23235a464f8ab52c204888b708d15222cab2fc4d4888b744cb9089aa24842fc8892104caa24854549c29641422cbf20410553d2323620a44c264bf49d514d42fc1565f90204893e938950b744c2644b97ea884a8b50bf53492a22151236558524792a24fa429988d88a84f8bb2d44548d9111765592a14f48c92a9612a9082dd2744c4444b8222b395116e5a9322acbf4c4bd)
(br 93
(k 8 12 0x9aa32484485330c313e2ad2713324239c5b85448ca6a4c425490a663a823239d2127d4d26c2c2464871150bd48422a18290956b3a8e1460a917aa8a4205ea4690854a329f9ce04648759c4948caae5591e090a8e4f86089090527cb713109f17292854a4273936a18608a3087051d2354490a0a54826cb512324e484a939c11a2555124210222221c8d30427e3045491e0e720460911234b92acbf0a10a11d44389192726a8282d47501dca94fc8720a498888c11212620ea3b905284151285052a4b7131082922484a912729613549c8309f90e49d2328cbd44c2fc2545f90546451c2e4888bf09f0a1525054cd25082aa230408e91aa891128c20cc34fc0c1415510bf4453349d07)
(k 9 16 0x1252628a84189b20e9384589f2dc14311124a3c93624e4950727d4b0a191e24a44444454a9e26a8ca3e2dc2a22248ca8641c9f28c2a2444b744c242a3853c44a427384853f12151c49453d2139ca3091090a7e438aaa8e0a7946909ce55829a9fa2213f444909568f824e4455520c444989222dd1304cd2544449c20488a4a51a0e5e823c9fa862228f88f89b23a9084789b0a293690a0a04ca268e96e12151c20aa791e24a49c47421c5ba4a49d4b20a16e12520a99a8e13353c8ea4e90936052c834752705ea964152541c9f30420a1dd6710525c4142a282aaa938464918b09194fc87095242a38414ab10e47a8624204453f1825589a9271114fcb521c27e8892a0c117a55a424189f89fa4e27e8891924412e28cb54751f0a318213a28d110a34942f482a6627e14617a82aaa1468ea4e8398611f2d447cab11f060a3e9f90e26a4cc9892e1194cc4cd2541c1614fd230b91152f53139c13217292aa217a17a8f89384c9ce2f5234455506196e24630c4cc9b2d42620814cd11274254bd12328626cc12ac24617a92aa213549c2f52509909950c92a2a9884c4a34844c493847d2728c28c5585197a9182624e95699a223a83c888aaa04c96a998ce41c13a26255a662424554312147c838c605197a909ce2424d422a4a8a691124a5ea622420f22624949d44460a4ebd8485430929312aa55a661152229892521c0b94ccbd09d30c970bd24a8384c51524273ace24647c12e39cbd4840e72acbd1728a9162661824442f52148c1ce90ace41c4451f4fc8351c089a6a5187389393528c815442149aa622622ea3a885444102495510a4945215212a426415128cc309f887544992042664fc994c44cc98a225a85b845821c812d499125092a924c4852acc1474bf)))
(br 136
(k 9 16 0x2269f9250ac9ae18e7186188997618683a7e93831d0711925424a5ca26998ac91902ed49254a1052a962544c55909f92a8c89931c2661231c6a4a4ea38989e65f814aa3a4e4cc14a9185da4e494b91252322842fcb930c5644cd1909997e4c88385d97e5c98ea893a0a711d0bb2e4bf0871aa2fd130a720e17217241aaa0b930d470d509511921c2550730c4648398e488464c311931c524639328e8618474871725f9e68fa7e17e44c1426aac6274464354a1132ae8464a717e17e89a7e27e5751b4c41868f848c9535c54c638bd1725f883841d692842fc990752e4172619235240bd53c8394217e4c8a79070831765f972a888f8bf15529283a3a9f88985e94226435d5d4c52708ca0e063899465071311311314749935c9514914a4c414aa49312a26b8f311913f4c51d06186b8f3265512e4bf0a10bf1ae4c8a897289a665a83c8c30999ae638294c313327e5d9aa09f2549284ccd7294718892f414a494bd0bb09fa8e0774fcf347c7198650a420224ab47c505074fc1868ea4e05b9254c54f04c493ab64d94f29c27e618c747c4cc2925d91d49c10ea0933495071250d524a938524d54c4e352c156918e312516a4182e5252ec2ac2ad2516a8e85a9e608524a9389192724a8e9161c61232ac5aa3a6397e14d17a92893a6223e5048e931093a9e1e6474b717e5a8d54fc16e2d49293e0b72d4990a68bb49c5b97299a26044a3aa08a4848d494fc525335d424e998a4a8e9282ec38d1d524d5484c1)
(br 140
(k 7 12 0x99835d0531c35c7997e4e83ccbf4542d246c8aa6a4cc08755c4fd1f31c9106a8d717e2448ea66a89312d418a488a0a3a23a17ea0831c5f8a18bf2ed5d11d5453f48c2440e75853f11f1ae3cd1b5a53509b0bb41c1e44e95135c41c950a098e8283cd492fd33105082a7e0d51434153f39cbb0c52666b8f3484a90f32464cc1aa5a91515122a9182d48a97e99a9213f2d51f15139cb9)
(br 144
(k 9 17 0x48879534a50f3041a9e4c4998f292892a2a22a28a929121761e429c71a2aa497a176176112798870a51672ed470bb1e647a8613f51c1491dd3f3cd1f02dd3f51ce330c22c2f4790c31361868f846d4f29c2dce351c4cc2f53114302f54f39ca70b744d3f2ecc504cc79a926b850ca8853a7ea489f9ce2a26b9761ae49c4593f09f9e65b8414a0a7e5287194d1412ac6b89f9e68f891829482a7e5d84a8b094a1411434fcab2151d39cbf047ca735473829c5f85fa7ea4821cbf39d1d0e70438a552429c5f9ce9f9762922828f9ae62829c2ec6ba4e54429c5f8919c69fa9247c176a19ce638539131250a0a7e829c61c61ce14a8f8e32ac48c13f4146938ca71271c639c534928f2125295510e722c38d3f2fc47c20a558c738c9109194e24a4144fd4538c9f51c39c514a71510629029fa265d85253328a1455448d94a0f224e4591b3141331e48da9e2265fa4a6b817e9f8855140bf2dd3f2942662929f97e828538d70792fc17ea3a3e929e65e95216e31c13644c9f147176938898e32dca11250a7156085534504ab494628284559c628648c7194e6aa8e11e1524d855855942538bf2ec4fc938c5053a86156719aa8e89f9450a7354f35241525d8ab14727c48c48c8303c8a1152a78919452249f1763cca71271761763ccb744c24e51429c54a4aa39c65e82a45382d271a7e55a8e145504f347cc1)
(k 8 13 0xa69ce9a85ea4a1ce6a89d28a14d49c52c49ca32265085191317e7396a0a117a5185ea26028c79494bd2fd1512508f01064495679a7e8f8a6827d072f49191f10723e1e65494947404fa0e5da4a48c4fd1f21d4b12308393f475490ab23a0ab4fcf347cbf0871251251725daae24a1e68e96e8985b85e93346c13641c9f1762442451b495050bd11e29c49c9b11b24e718b3850893a924d849c3cd4f52424aa797a5381325ea8e0a75251d38d4b0f31562642d44747996e24a49c85524bf0508938a117a5382852726c7901424d8bf51d272650509384f96e5082dc992f5134c4c1))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch13 : ClosedState 0 238 (0x200060c000000000000000000000000000, 0x852e1010100000000000000000000000000) :=
(br 99
(br 128
(br 113
(k 7 12 0x13f12f4c51b0c12628e83253d11b4c52712f0b3a7a1529aa4eab897852c9f96a15f4fca59828e85f8294a9182438608a28a28a93248557c1828e9312652709f15a09f2a42b45498243854a9a04295a6484bc9f2a5054854913f0a916a9788385a8c14fd1d24213f4bd1b24c2dc10a3c94905f90a4494a1434749894913f46430c4a852a5e2fc892d430c5384bc9b2dcc10274752dcc94b41121e52d12705b8a52252d27413126cb730511)
(k 9 14 0x27a464484aa92d2329f8515210a2a3a4848508c96a96abe15a26a9e919242738558e705b8ab49c7304b52146c4852f24c1829084f51b2424283052112154c304214609929ea5a1354744c496947484e750c9b06b11d25aab88e835a322ad3f236242055a7a8e9212142644f86089524255a5aa194e16739c39d471490ab4b42ace74fc4b44b473a7e4bd1904ca5a13126c13218255a5aa3855a7e8e8af8528c94b4294304ab39d2114916b4b47391149d5304c8ab232484890992d424252842956968304ab14a14a5aa220bb1112ad2702648294a3d8bb0a509d14a3f956b39ce9997e1454748d92713302644296a99a3a2a64cd2755c12f4cd1905faa61322ad3349c2246285449f2a42ac27ca93252152415326a54a3a4841528c8a8a42998549214bc93090890916528254ab2d42ac4ccbf05faa650c465332d49904844a8bf2144e95664a5a05589954c9791b04a8bf54d270a485f9364c8ab4ccb5444d705a9264fc4d42a50505d8a9415571051522d54909e96a88a6646c2d419242982049abe9faae12635c9fa9213f30511054c9352c9fa6a8e8152998c34144f48502645597ea984c8ab4cc2acc35241494cc6193a153524b51330bf524c14452704996a16a2948e8f20a52246482ad33055a664985a8c930d670a523aa592a0ab2d42ac514b530464a7a052a229997e96a0e1274d490843855a964bc16a9f88392f514292b49454b4bf58c4bc4589f845a42528c910e0ad1ac479ce0c1224568d712d2542b48ca4255a862421522325aa5e26a28a90896aae04c96a988b3a5aa5ae612a2624b54b0b511e25a6b90e39c97ac649823ca6a4218241cab14518211611e2956d135245212b41d44789708f03ba965690e2acb530d1f))
(br 136
(k 9 17 0x9881125aa3608d95644851c892946aa4222a988908bd494d709294a2f4e30891c60f22b29e84a8bd08da7aae9125a85e8a54851f02ec35ca51e55113d24e27e8f96a2668aa0e0ab5742ec9524a26223a46c30c5591d4fd1f13f055a7e8f93341c6b96a8c80558b54cc91a5a4554723a5f825e3b84cc96abe2ac9b12d2fcb535c454e3046c4bc5fa666b96a8c85f88e87391e2fc6b96a8f85a85a92a2fd072644648385c49f17a9282fd2512517e8393a1ae1ae8c90706192235d1f0bf1ae1ae8c893a0ea896a1310bd494bf0a51364c4929c641c13630c99861a7e8384649890752c4652f0a3a6215f17a3ca7aa99c64f8bb12f2660af8f229427c1eca52f53d54cd74b413151c5d8d72fd152e44c47184482d46a89095653a7a38d1f11f24a83848c9282ad332469897e09b14e9293138c4f44fcbf18638d1f51c52c2669e8a5a4e29692a0e4f82ac2d5310ab494bf09293629ce314b053a7e9e8bf41c20e2fcab12329d1f474c1)
(br 140
(k 9 15 0x4142b45f86ba0a0e7415512741aa8e85f9ae9684f8a48a1a7639cad45423c4d49b1c613641c7193e14326c838bf23e5684d847a3e296838bf0a4a764d49882fc812629f9c68e84d825a4da8648c8714315126d2f17e6b96a11f4d44d48e90226613d38d3f0b8a7a8d92213b2ec5648ea6620e47c71a7e46d4109a9ae4744cc414931c62864fc2fd332ec26a499332366b83153527e4cd1d2042546284f96a26a408838e34145349a82d53d13f1ce82ae22866ba3648ad211f58c718568d70d72ec9d05da0e35c7385f8979ae292838e758c17e5d8156a097e6b93a998838a71c616a568504b52465d841d3324638c8f8e72453f07192647c254829ce2b447cd746d5d1231c64ec27c4144f91d29c27c5d91d41c27ce31331aa6b926056a3a414bf39d5111f1ce23e39d3f13b23e39d1b082a9239c9f0d527647cad09b14e48cbb0c51aa4bc8f9ae909520b547c7388a8838c31c64fc9a87184fce34bc8111527e98a5a1367393e05f9ce9286196a454ad0968e725ea184f8c341c5f9761352a48a82d4bf26426a4c52d27cd72e42545248f8999ce5f848a0a2664bc5f8978bf4d44a8408479228295212639c2fc918e30950b724a8292639c9d10524638c4fd3b04fa0e12a414e31ae4985f9ce54aa20992e44c4950ab35423a4081ec954c4850b91312545f93a9687184ecbb41c2645da5e1434b44cc71a7639cbf041d3352409141d354ed054542a446c4b54326c4cc9197e0852ac5489d95a6b84cc9197e15271a7e25a1c635d052769782dc9b17e73830cad1432ad1f484c9)
(br 100
(k 9 15 0x4744bd255144542a44ea4a23a4b48aa0e24a24a8284950527427482a2a30aa222a15224696a3e0d54740e327d351aa96850c9997e26682a2a83897828a548f64549d8429152ac5e97e15282a4a4088f8e311f5149a8559aa25a1c61aa83a9614521441cd54f4165246548919564297e8e89d8bd0bd1e42f52f13b07d28647cab2fd2530423e41d1d08397a39d250489523042365488397526a494c1474304304854b53d0d71c647c8a84545d97a92a5e11f2742465484ecad0a1a0e47cab3051d12325a28a4e847d452a423c739829285145ca4a13525aa193341d152fd410931ce20a20a7197a20aa2824c49d454149d071a964bc2acbf0bf47449c4ecbf414c10929c61c648d4b27a0d72f495055aa638c282558bd59417a55a465fa5a055a864d8569ae05697a71a5e12635c71a0a24a17a10a2f454d2d5954308525a9982f4ad38cbf45531055855a5aa989892f24c2765683055f15611d5052d0a892d2ece726d430e711e0fa23d250ab15a9885689b07388959d252629989d84597a39c24a55912a182ad4348cbf1490ab4ec9684289528a5e896846cab2f41565ea8611b2ad2351c2a29985ea46938254ab10516d4ec8a8829152f4ad4c42a42669d95a1562fc4c4ad2f52535c48c20a42a62494454929122464a898852cbd27c4149b2dc13e5e85ea7a17a27d252a449c4c5050974ec22c52c4c52327cbd2b4e3023c4b88b38c23cc32b40a491644a8630cab47d21)
(k 9 16 0x17a51427c9e83883154b53426c7189187193ea5a4a3c85a8d717a5fa5a1c615a12e264bd2fd1504293e0b710e56a7615a27cbd0718918e349ca893f52415a7183c91b35c4746b91b2253b09315a2ec5f84f9c60c51e4a891b35cbd04f936123474bf39d3d035cab0e3415490ad1ae9d8a4853a7609f38c6b97a3c8a484f97aa8838cbd46d250ab12638c50c71a7e12638d1b0890a09122f4e32b40a52251b1266ba3e90829d3d0ab47c41c9f08392630c718838c639c5349d8bd1ce9e92f09b0478e72b51f1c643847c558559ce5697e92826ce323e0e324d070558524c32b51f1c643857c55a0e1072a53b29239c1c693a3e9e873899896a862867391f2acbf4744944948da0e8285389b1c61322acbf13e04d93e2b47909f0429022f4ad52413ea391f1ce5ca4a1272465387397e828564a4a8615a8f84b55927a04c9365a8ad14ea59c60e309b2d4990992acbf4753111f0930ab1268f94e1c60e71868f8bf2ac5482ad4314348c22ce329d4704994326c4fc938932465393e28a4941565f84784798671a762860f2988458a738cbd0ab276156a184584490e2f4e3149055a8e449868f95a0559ce4c4bf13b25a0ab2fce750c4b4538ad38d1d484c1)))))
(br 94
(br 136
(k 9 14 0x8a9320911253cc5d8999ae89892a0e6c89092513d4c403ca4248d0f4f4d7090a7a4c44489886ba5a4c8989b28981e65fa2a0a11b26b8bf4943642646c8bf3cc0ee6c97635d130911ae83902a988a85a9152c44948f892a0e608908bf12d35c2fd250c10d713f3cd2147c454968438b13050722428e9884a8969622fc929ae0c149c2544c45188720c5fa7e27e2952147cd92ac484265311210d94c4d70990b530427650451ca7a7a44a421ae242619b28fa3622a14a41d2d098a2a4c860898a2a262968969122624caa624a28e24a87a7a156504899252252104c4a724a60a927182465184faaa898719134944f4899250bf050916718aa84b88b294d70754c41c64f82ae9e94a6ba2617e08b51ca70e327c2fc71a1e27a2fcd74947911320e17e4c428c4f49f44c838f29fa5a17e1c62fd2520e10f38c8388396213124a1e6538799463c97ea4a2a10f494494d71270a3495071310d74b513029e2fca347c12229e2fc7528d1355441c2dd132953f364b9)
(br 144
(br 113
(k 9 14 0x8a8828c515a3c88a90518a47c8991228e22a414ad08b25a1e50f5240988da5254727c5688f8a2a928785688f93d1455250f28c1124c50518a489620a4a7a49cad16e11f24a449561161311e4448ea262418112a2a864c4ad0a128628692a1e539820872fc5384fd4b092a0a5592216e4bc5149a9054fc28420a91a860538fa418ab4954727c246a191f11f4d428e2454323e929051130b750c2dc8294213f2fd1f514ad045a864945445244f91651824643862a4e4597e0a326a11682a8626a514a1a4a53a1e548a192f0a0a92a589ea1e25e43c770568a14c4116a18568834c48515212a4144c444a4a48a8e2264c44c52f23e43c4fc3d82b5311224fa8e098a5e23e2854120c4954b11f43d2728c1421f441a7e0a354c13150c8f8c64588fa7e1251254149106315b4fc8b19c1523e8929224fa8e23e26247d2549cab11f018c9fa8e0c64fd2722cab1272a41ec27e2ba8e18a47c98a4e5197e09528c52c9f04aa8628462a7a18a9286289f0ad14249a621423142fd3f0a349d132dcc9)
(br 141
(k 8 11 0x1821ce548569b208b51cc916910e10e608d930c10f1e6928f22c424a878f31126083150f0ad1e62860f6a2a1e92952538439470a91b273824a3ca1e24a798878f32c424a878f31126085150f12528a799525381e6928c528421e62925162304891b261a3e079494494c511218a224b114721e47c4cc79a4a54847c53c79a4a5487995a648534928f20f2588419231e65494e08324a14a8f95220a49456892a8e08b50c79a3e64853c56a4a14a8f9b25584cc79952087916a19331e66482b43cca5494d92dcd7)
(k 9 14 0xb14548285f8d73241e6a384c4c92fc324294d935d2509f8871ae5d82a4c91ae5f89a84b89a9ce648799b251a2611226221e928f20ad1273cd312c44c44c4ad1763ccc10989763cc44825c7394624e39c9f0970c113149ce72dcc91b289889887a4a0f24b4c520a14943c20a3ca6244cb111315a10529e49d2327c43cb732427c9a887a4a24e899b26b85d8f30829e6588c117e079414589ae10528c6b9920bb1e62947907d2a44c4c10519925f85483c94229c5d84597e6ba4a15a3cc2623b9920918ee93976022a494e74c4a33247997e0ad5042fcc524e6ba2640aa611222621e1767988929cc1060a2635c3145f850cbf4fca308988991f4fca32b4c90b10b711335c4b95a17615a25a929ae5283cc56a3e2a225a5d8c909891f2b4f344c2b46497e519b20a72ec29c8fa1e35c21e8f8d72c42ec799821ae2c46091214f0a313e938e70c127e49cb744c1425b89f35cc904f9ce1e62dc5da261e68f85689708524a4f9ae6c8e609fa3e44ca90bf32435c35ca936415235c22cbf49415217e648d935d1354c30c2265497e0a920c9189291f3cca749c0bb1e68989fa3e54849c47c509ce25d131430854c42145692547cbf3241e68991f08f9925f9b251902a282ec4f93f21c30454892848c8b13e9899214a15a989b2a3828cd939c3042c4609125387987995214351c28c4fc4d48a9ce4a8b109f91624e5195a989b214550c1163ea4a12727e45840946989925f8448b10429065489a84a92215a2a442a8a6482b48b082ac24882048b25a4282ec9508526a24e8a95a6ca6208b2a40a19164b54724e3199209f14aa784595a2fcd9494d70568a90a195a6c828d252866481b245a866b8c61121ae548928ad1e608b50c799ae6c94a28e11224e50c519b2568c912717e79a7e1521822a46c94351ce747cab)))
(br 108
(k 9 13 0x58972162305450b913f14aa2a820bf1aea98264d717e09935d355145c85d8d70bf112295450d72e54144c46c44d4517228a14a5ca928382b45faa61462b5451270d74d4b90b11462e48d825cb124e4b42c451972a4a0e8a82dc5d8d70c91ae5fa8a12754c2ec798939aea2a8224e46d074140ad32479a8a50c43c4b97e2264142ac4b97e6b8514ad0e70ad08b3ccb72e428d070b915a41c829ae1ae08b2b46b9725fa8210f2e40f328cb944c1562b4911726b820c5692224e46cb9505350c920e1164b4d70d717ea885f83cc7d0c91e6a28799725182fcd70bf5145c95623e1862ed0708720a2ac5d9ae5290208f9071ae9694a11613e35d2d2e5410ab305494941862ad1f11b0b952c589ae28a2e5130a38d72640c928c952ac25cb92fc24e89851835cb925cbf02e4a31568f85c82ac852b4d70b91565fa920b949c8da6a9282b4ab0254ad2ac5c88d84b97217246cad2c4979ae0e725a51851d4322c25cb92fc2e51345531)
(k 9 14 0xb528454c8d8e329c39c799130b124e83a8a0e34f438d2f071a9243854a269281e68d92529c49c29d1b41c89a0a0a135c514508c147c838408a10f2214609c61021722152d0ab1c60d72aa45a8a548838559c660a4a0d748c2ac494e32a505012328c792e4bf0b724a7184b4a141d150c5050a26a2823e5f95627c518a12e4226a290a15628a509821524b4544609222e42fc2a460a26a2a4a12538c2e496a0e4bc1724b87188392515a5c9465f8518a11270a339d2315105baae49c8b4942e492a5a1c612720e244a32e450c6b95a9aa268aa826480e3314790d717e38c1c6a4a9a17e4c96a9686b8bf05597e15656a922364ca2a11b2961e62d4b10794f4a711b1568f8a2a2614e14ea39c614b25eb4828a56a964bc71a929282a648c26453d533cd2729c26513414c10555250e327c16244c9f12e17e459ae0a317e92a9222613e51a7e29a09735c1629e8e327c3aaaa0d7534c505fa8e1ae938a58e317ea4a4a3ca5a14638c1165684b9e65f83cd2744c2b4718568d72c435c79825c792b44c97ea482dd2f0a70831322b4bf51c2fc899ae25e12f25cbf22679a6a8a9721131ae2ac71a0a02dd3f44d055144bc89889a0a6084f489a8a14228cc512710235c5f8518c50bf494b92360a3927494a338c7911f0ab35c24e2055344c1ae5597e11327c2fc49c2fcb7314a338c851133052d0828b951c4bc1e655a0a6b81731ce93aa63b8a98b92b5130a194528c28cab02dc93916518971325c97e0ee17e17e4d52f2dc1354bca30a32fd2738d1532531))))
(br 144
(br 84
(br 96
(k 8 13 0x43c8e84150f4948094e09b0d544c71a4e1c65b84f91b1aa1aa7194e508648ab10f1922ad4518a1360852ec8e94e6a85394d12721e3248f14f3540bf2ec64a4e51cab49414e49d4518a10a55a0210f202438354a716ea6849cc9202559c6a4821ea1887847a02498f329c1929290128615623d331e65f864852d350bf16e29d45404e34ec21c192718f349c10e49d450f32ac21c43d2738cbf0498f346c126878f3354a747c2ac2ac8f0a2a1e46c43c8e85150f23a429aa538648ab2fc50c538bf08291e2fcab40435428a809562865fa3e145112478b70c90c923cbf44ce7)
(k 9 16 0x12647446d0f22638c5042146c94a133226c18a73544cc79a366b84784ec73a8644c27aa493b35cd51430a2a4e898162479450932ad4f1491b2919ae0539cea189d9ae6aaa20871e623d1308c94e1cea19133553f2ec35c738738f60a31e69d8e729c39c4d4928fa13b282529aea98938d71ce23ea08a711f1ec36473aa228229d3f08924645a8a24e35c226809ce12343c938998f34ec3cd1f1b2113404e71ec3cc4b88709f976475270a535c48ce75048f07996e2027389d8d923e6b89d8d90f347c28c5453339c7b0a1a3e1ce8e89f97613f47cf308f94a6ba82558878a290514e808539014ec2ac494ad08b43d1f38cbf0d712322c2ec80a7e06ba7652873a2629217e9d8829ce80aa61274046b86b85fa4e4585da7ea284148f8999ce8089d9ae2a63c86b84051f1ce5891610514e2fd011769f91e21e71829c910a493623247ca735c43c4648997613d24aa792335c7910f14e13629cd72464588e84891d29c44cbb4fcd50b128620c40441480a9e4992313b23e6ba366284141ecbf1f46284983cd491b24d91335c26c1f4bf13b1b26b86ba3255818a73a266a82865585152f4154927671824e35d3b1ce4789293509d8d24753d13b524d509ea3e14f2fc50cb74ec5250538c79049d4528420a3e83cc7d142a291d52435c5da761051e63e9190f344cd9050a8a26a2548f1aa73aa20d91ce47ca31e624e898559c60738d723d530878e71ae47a8a23e2326b9561252863ccd72266a847cab38c5d06b8e723c8286b95628e7193e24e39d2322c2445d8bf0bf11e1132ecd509f38d6711f51c17e80879a3e1e689847cab38d270a493b38cb70bf11f354e74fc23e4b8509050974ecb713b11f3cc4d8b714f1423643cd1f2acd746cc9))
(br 79
(k 9 15 0x28a28649c16e39c9309390223d330879ce07339c810b123d4326cbb0a11b221e1dc4b42ac878872846ca861b29391e0439472ac524b7284e330c2846c9471010891b2559ce0ab10512d5150f50c24aa48a2a5a36487055a9244420a929b2938928ab20a2c441444882962112364438912ad4339c8f09390624c7985b855893a8a29a2ad2552415692a22a7851492a9223a292a2a5aa1854c2ac79a4e4293508792723c51c51d272ad253649b1111ce222222284ab49c4fcaf8ab131082a62a78415314fce750c28a8092525a29e738a384152751423c73956b984154512d14227a73956a190608f1d429e73a0a498524ab26225a39ca4a8691820a98ab62924b54321e156939e6538a291112d222438b711149c23ce744cc11131ae28644c6ba8a106286879270b135c182589ce4784b94704ba5a589c611e0d71ce4792a1ce226a9a2a0e723c50ca39270d91627393624e18273a261626ba8aaf827a6186ca4e478365330c10c14b44948a942365470a1060a4a6ca4e4d85092d12e0a490a968a151ce308b14209ea8e42a5a09524aa9927364d72ac2dc6b83049b1ae182928478ab13f21460a0213f4c4809c65089f84fc5590f23d430ab176156a38b726c25eb38284b115aa389796e718429151622dc116429566ba9212723c2ec608ab26c6b8478ab464d9414c9)
(br 74
(k 9 17 0x35513027a878f32951f30c35c11e498b713d25a5597626210e2dd430f315614a8d8a49aa8f8e330c1226a8e30d50ea414790878d723c35cd51c6a498a50846c8a92e25a5d838cc32440e72fcab0c51132ecd511345418a73889a2248ab21863541c66187387395638cbf22c25a7191d21e3cc314d712d1ce9884b4879c63cd1f25c25a1ae2fcab20a4546aa625da9221e1867988d91f2266b861a3a4541c6619224486186195a18a1c65f85f88fa3612e71986878618bf3cc2266a89690e2dcbb10f05597e5d9ce8c9620f346c13d2aca11625d84487907194e568719625f82b4588a123c11e509562864b453496a3e8d8488b1091284e330c1ae5086b9622320a553429a3c92d5255320429e2fc790b14648f14d0b14651b31501055a8615a2c4559ae11e2ac73a321271aea984790e08f4fc939e689850c519192622628a9561761ae2ec8f12315a0874c4bb2acb12fc23c5f85fa3221e1192ac5351b3cd1f30cd9030ca323c35c5ba360bf0c325cb11462dc8e9c60a123c28d3f08f17e5d95616e126558898e311335cb13541ce0bf39d531c65185d4e32dc2ec35c719132dcd50f320a1ae38d3b13547cad1e41e426c5f91354c464ab13b38d15071ab21aa455310bf17630c73abe1ce11513623cbf11f30c30cd528c4548f95a3181c65f8478d530ca30931865684fce32dd3b0a108f23638d3b0719160b738d3f5250502625197e2dc44cbb54c2dd1b1aa79838d4724e23e2869d9ae18635c8f11f11e2fc23a938b738d3f08f17e5d95642846ca1823cab35c11e4fcab38d3b0d50c32c423c9f93511b354ab47c06a936a19767392217e1e68986b82ec568ea3cd1354c44c1154c4c328c4ec7995a1862ecb123c8d851c479ae23e25ca311f49cab364c9)
(br 69
(br 100
(k 8 11 0x7188a879936276204478e32fc23c5f83cd452368f8939c66195a0ad26a3151f12726a31425d0538c1ceaf84ba764142b48f11f20a7197e588898e321e1c68f86c91f06c97e408d510538d470e308f18a9d83cd131c65091f49c13123e4088f2fce728c286878f32260ad43cd70f31ce146414bf1ae44d4508e9b239c23a3ccd935d1b0d7354b70d71c62142151f11f0ad35cd90d72dc14351c9397e28e50d1f0b39434b4938a1a3e7183655323e10a1128f8224ad3654335c6314323e25c6b84291f0e32852723c28e1e693a3e28628648c224918fa30c8514716e6c97e25a47c2848fa8e49ce34fcab)
(k 9 15 0x11303ccab2143cc8982ad430ab3cc8795a6c9ae2924642dc890b70a091551c5b89190e075112a19ae559b210115aa48d910123a9a88c9134544050506c95a4788e901286222365232ac0ad0ad43d1f4d4829c65897e2362ac236354a151c2b44646c95643c8f05688f12d22223a6c9565897e12e15a29287901162365451490589e614a809124643ccd92ac1125289e9192c42248c95a8da3e06aa8e20a808a495a5083691d29223e9a9052c4e330c11b091354a751c23e38cc3052a9253a1e08f08946c1e4d5294d7053a7647c7388d8d509138d471431260d54c489a5a8e8968538bf14938d3d11b14938d1f0538914ed1943cb10514a1162a481aeb9849d4925a39c9b0739625faa611f5351b1e4162b082c53b46d19404c50b70e713627e39cb729c23e568bf11f38c2c43547194e34ab208f95a718bf06a91126cb7039cc52c45b89a93d0ad2023cd31087ae626c4b4474e74f56946c7194e3c85585596e48c2868e87192343c29c5b8e724e8088f9e6a2839cab0ab2b438ca6a1e92821e404931452c4a716e62848ca70a70a12ace30a70ab38d1d0a194e799aaa483148296213d24e568b130c2444fd1f17e11118c9f9c611f38d2714323e1fc4788fa7e5385f91f39cab044cf326c1ce8d94e1ce2fcab2dc890bf08f1472625f8a389f9e639d1f2ac44cb7364c1))
(k 9 16 0x24e10e8c88c93625a899620b1050901294414b154c292589aa3c84053b113444405490499628caa26b8558e71ae24a455130a793614f544d708712735c49cf344ca50d709f90e24e79a26589b229a25a27e27ea7a924286b8f21352924653b1451568f84648529cad052a5a47c888e70d712d4049988fa262024648f9133cc4449b12d23e414e325c294888e713b22239d4f1111ce919760d7464899b25897e08f03b8893cd1f3644b428c8f13b08f4b4bf14d47d0103c94a244ad10f26240410e47a860f2292428494f33651f1c65084049724e1b221d43093a9236411ea7a6a2951f0a51b214a454972fc7196261821e35c8d8f2538125295531e4bb11d21e11354cd713108fa9a8c9225885884b44b54d5a55304b4a55351b1530f210525eba92d25c0f252976a482448d94e12258a328098a24e12d222365131862265f96204c47191e5fa761868f823e93a8a495492b410e8f8e71450bb495490939761e68f9b25581e698a6a49439d0512508727625a79a626a84b4498e74c41ce8f8798e74c51b1c63c839d252240bb23a3ccd54c41e66aa3e1452625685597643d25524a73041e6b391324e2861aa4b4c539c4fca183b879a4e899421e6214182a091530c23e2141c6939824797e56829e739361e68984b92713518a8f89d89d98a7198606ca4e39c9b09da6a3148294122a4b97e2922846c8bf0c5113202a992e6b96210f23c50861a3e1e62ec5f85f986b382c49b23e38c4b438d1f1b25fa8e1c61b24d84b51f30c5f92e2be3cc11e808e34ec5083cd133641aa9fa3e9384ec4891e1150633555f26c07f50c9b2ec2be2024948f8b6a869d91a5f9ce5181b2186b4a9e4791f0c32fc23e478488c14fce304b46caa64d91f153146718608a32fc2846751c1b24d91f092a7625aa391f38c970d90d926c364bf12538c4951f49c15a318488851b2ba95109110a2846c91f46cd72acc9)))))
(br 84
(br 154
(k 9 16 0x5591b24c8f841c9308391323ca18c539c2ad1f4740bb41d1311b22673a0a10213a1e63eaa20fa2b42fc9d30411e2ac6a9821ae41d5128a8e89182a63eaa292a0a1275248f8ab1272a27988f8ab4754132421e514bf15313f23ea2a260c92fd051490bf22615a6b89d23617e87ac21722fc244ad0bf1922e49d5442ac4e85586b9e65c85ca4e46d41494d913b1562e447c1469d90211f474b13547186ba3627e18a8d89d03cc6b9aa5c816a5ca8635cbb13321e23e39d3f13a4145a97e0fa2e45a98a4082e443c798979ae8d98a4888e90f11b23a43cc508f93a46cd710f10f1aeac84fcb5474d52c5690c51ae19271853c8f13f2368384c9c608f156274bb1926b84fc8f23638cc524c43c18a2fd0f38c3cc6b8c946d1f0568c918a9990f0c946ce757443c9f89985fa7e5589d14322628644cc91412fc50c16ea199215a2ec6497e05893eb189d35d3309d43d6114309d35c2ec798e709f35c2fc89ac60d71e6a093a99827c771ce2dd3f0f343cb90979ae8d9b28c88c844c8e992a883146ba4e05f9aea8a3aa982fd1f1132329988fa1e23a4656105f90f05fa0a73a4e4755323c49c8788c9132ec2329d91f1ce5f824c73a3247c49c89aa2648498e723e6093a0e7464544498e74742fd1f2ac35c29a414e744c3cc2fca590f52420a83a7617e20a8985f98a73a4e17e44c2fcab083aaea086494952c20e5f883a2673a3a05894e28cc5056946648738a31413cc28e59cada4e534839164ec8797e8fa8a23225e9393b05154949cc10a2a1e41428c28a4c8ab5249da4e464c938d01)
(br 159
(k 9 14 0x525070a297e28a55a3e0bf16217e60a3e1563550714517e2ac898aa8c541d41324123504bf0bb17e17e47a2613e11e5d8a28b514510a2d48f2fd0736444c38cc91510bf5041769391b41cd941420a7385048f13a2e4ad10727639cbb1411568e839d2302dcad11d5249d88d9cea892a29212338c2b493276a8a0a648648b90c938c17246c9123a538478e32fc20e3248f1725d98a1512b45d88d8a895a9e8408b1107286a8a3a6a88391308ea825f8c912a15646c20e4f9725a82acbb02ac4e85ba36baaa264a0a6ca3214549c4f51d02aca09c6938a28f3475491451c646423c559074753b12723a7388e879a8214a558459071131e6a0a8a8f88e883849a265d8505452fc20c4748c94e2ec49c4753b1192825151f2fc8f09346cc511b0bf2269385152f0ab0ab38d270ab46d3d08d879a2647d4550412f276a8a0a8c8478ab2362261ce5acbf5151d32411328473a4e16e29d1b1272361131c69391b51446d054f42369e844c27d0717e10e44c5f95aaf8ab13d46d450bf3151d30501)
(k 9 15 0x13e2b421c5f9072ec38d271412763cc17623c2fc9d4ec558fa16e2768385b8aba0e9985f93b15638d2713b0ab1f569304156102284f31f55105f93a04b8d72fd712041464589d2844bc2fc35d2323c2fcbb54408f23e5fa4e2dcc1514c90871561ae50420ea2883946b181ae438ab1e640aa25d85b8a889d09b0d727cf34bc58c20eb0a8a49c3cd5128cb9079a5e151514a33242e449c23cbb0a28b9204a09ae5585148113a1071ae409414ec274ab324bf36431449d2506aac643c2c52704f48b58458a8a24a2aa4946aa0ea888792705fa3ea2883849c8f4ec55a4a354c132443c2c5450b121e4586b84097e24e49507544d947414538d230204508faa8a4a0bf151325253650511d05d9ae928c5082a4a0d749561274282928494d7584ab0ab18a0810d7504d9494b9092972474474b10d7544d509f1232a2649c618a13e39c8f0e750c13a6489716e172978558c520a20a314b0a9e7397e17e1b2354bb12520a53c4f9928389e8558b72fc3146a9621aa9785a8d513b49507097ace24a4faae10758c4ea826ba660d923a9d84e8629c69783cd5112f3652543d1905f9c60c9133304304ab052ace10e478a29920c9214c138d3d49c8f88787994127a0bf27455a0a99a32151182558798b3a8641c20e9da7aa2879907151182a28a88c12ad2747501)))
(br 154
(k 9 15 0xb513b29239d150718c52d410f46c43ce32d443c2d51d4b439c41c8d9868a9628c84c40ad47c739468c93a0e348c2c44ea329682b55104e95a588e30911628c8a192f1ce1e6292828e754c39d1b4c51532411f24e5891913b1ce4648f99211312639cc95449d0e704c8ee24c73aa61867196a13a4745182d549089873274c954c1626182ad65324e34b50102c4a897e2c24548297689849c8f02fd4750c7995646d310519561624c4bb04b8e72c44fc8aa625f82c473a8644c6181e687a9e1cea19133242da4cc8a95a2ce1432ace72ec6490f2625fac2043c7996a8f9868da326c88a871871a2a08138d2d46411924c9693a20e0ee7196a8088084e96222a2924cc525150b14b5192e4d711d1e61134149312717211324ea28b941d2d083a3a414e705b8a724c23a5391339d310a594549c49d0f11324c2a624ea293209b54c2c461a8aa4a5a11e23a53855a0e1055651339d0130430441c2b51512712541cc15242ec504b910710f12e51c839c6588c14b4182478a1856a264e89297273810f2dd012748a85b8b94b4990719462c4ab06b8e340443c4650710155c9313112524ca2854c7189893a56a2aa4a0a6483cc5190549421eab8e74641e65c82b4c117292897a3225e1311e65c92f20a9282c4b94654f26c15a609470464a32e4e70ad087ac215643d574642b42e51939c8f0b1105156648c107996e162739724da8605895a4e8414b716220a5599204ea4a2668c92312509d464f34bc464b12e4d73649f)
(k 8 11 0x968719072d51905a95612d2e42845c95683a22071a328284c50505685ba0a89a02a284c50508093112aae848ca4893545054649d05d8b916e8985c8214ab172b38a141c2e451c83abe08092a28c852ace34b4c9027a55a3a73841527080a3aa191e2a64740ea2d4b948c4744f5114c42a69384f5434750129c262828aba0217228a4489ea621691924c5454052d0a785ba7a5c88508f1725aa228988085ca2214227a80889a229380b52e51350480844cb94452d050c89a02a2850c6190e2c4ab47507304023a55aae47a32a18589051450c34445050549c44428428cc3182a28588a32e52d41cd9))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch37 : ClosedState 0 238 (0x200030c000400000000000000000000000, 0x810e1410100000000000000000000000000) :=
(br 108
(br 119
(k 9 15 0x1721725f8559062a230441d4527c0eeab8b70a3081295072ec53c27cbb131153246a796e12e5fa1e22626a5151f04094a27c770a50a520c25cb958410252825c4fa8a3e84b972a79ae11b52443d2914515646c94aa21565442ac6ba0617e5542a6448c517ea38a79aea285f8d746d4112923628a46c9484f9ae14662a9e21e1565197e988c14940bb29441c5b9469482fc5490e17e5195626217e94a6625287829428d3f0a310a315712042b45f96205ba2615a8f9255d444c83ac623e1765288f90728d3f505450929122b42a4d709a92321c8397e8da3a1460bf51cab1291472ac830aa93520e5c93e24a4a42dcab2ec2ec4a45c94616a20c21c5b94655a7e2621254c52943c2ac35d2305f95626a5ca6221e35c55a4a8184744d4b535c5fa3688846c8ea6a4a44d4515250a2a4623a46d3511d49549051a7e9490223628e35d230bb1ae9488d8a38d748c94902b08225451720fa26aa28b91c5510ab02dc894942dc6b90328a9193e60816a5582e55523e4a48e9469f846d6d0d713e5c85191b475354450d)
(br 107
(k 9 15 0xa285b96a22641c2ec459025288d85c84c97e98855d4524e8984b84b97e83aa60995142622c4992d4077116ae945204a552423e0b5265311dc5c85592723e5fa6a1822522ec559061562824b9721760919025d94a2622049712f0b949c9f1dc0812eca50a525c4f8549511823e8878a91560f622c5590325c48c50498a064f972a788f898a1e0949024d51b2ac2e44a4b525cbf49417e20e5688b18246d4107717e12e2fd074a49882528791615a60848cbf46d490ab0c15148da6a8e85588993313143d290b522641c2e449c878ee24e43d4f17e92aa605caa29388f8bf46d3512540d1112726a0bb0972c48154c47416e89840a929185b90749d450771160972fcb10878b71764094a0ee1621dd4f20e4fa5246c1065d854d2351452445a3655a0a1112041dc88a52282204a91452b414a3c850c819132948b2e426a5c824a4d48122c10e45a365497e28a24c54824a3c9022a29494a5d8a284984950f22ca90898892ec2a62e4b9a860b950d0f22ca52dc24e91860a8a079294295074a424a3c8568a190353c839165c93e14a2a412e3091119c2e4224bb152a88204224a513516e2945c8554b70b9294ad53d4302e4a550d1f22c222aa856911172528a90a522213550d1f22d1b2ad210c11024742a45d81cc992dc24a9084448324651551044a8a6093e938b195118249c90a5228a2d42ac810a9093a8a40ac212a23644c9908d2e55104a93e6088191b445350265512a42a4bb0b525c1231cc990a89524996e088a4217e8e91b59c2dc4989754cab4cd0d)
(br 131
(k 8 13 0xbf14105d8bf1469d89f8c149c8151414a61a3604fcbb515270bf08917e49d4547423a61a368285294d23a14a5ca22060a825d84fcbb0a528d1d0c528a0a3514bb030ca514928d454748109f0c313f27ca518a0a32b5452e42a4474c346d2105aa2217611d50c20c889864f847547155444a34841525f9214cc28cb08c10a293e9085553f44527434111294c308b05291121d3f28c20c2222948330c5faaa1412425284b97e28a28a8289309fa822aa20521294a34744442c4888a2a42af89702952150c4fd0d20c514529724f849c90888a7e5189f8a4841a7e409110a2a7e9094a11157c9f2ed29)
(br 137
(k 7 11 0x5ca9e0ee4fc0b949d1110d0a52e56155483094a8a2229fa3a1230a9514504a284ba6a5ca425688685197228a04b9234d48b2e4ad10d14521a9fa3a5b89a90513548424e1234fc811dd530a09311052056309193541490aa224e2dc15a51a3a07729448ca34153f182a282422047729454c20c7728d2909aa222a2484a914b13f11d1dd2315724e11121d3f20ca3434bb)
(k 9 16 0x46ca530c474474ad2ac4948eaae176242086a4212a2951b19d672ac15633819cab59cc30ab40c484484b91214349f51c15a9f890a0611b14a908548569469f8182a3a4281956051a42b38948909235844489095a9f97613227e559861055444348915a4f90e0ad4844c44342b4b94849f09f24a474909864b848c948b9111434770b908343547091a7e27e94888a1a8e88e8504a51414d4b92b42e44491d135123474ad1471232228e84388891d295731471212064fc8722417252848d3f474ad20cab0a510d1322ac870b921a4b88684c8a524e25c24a44ace1129f906a384fca314a27e948449564351d30c15227e528a34842941dc9f8ad28d1d05690612a338448ad059d474842b53f20c872ac20c27e4392729e51a5228a2d45482554f1111dca3434bb47c2528693f1351354c421c4ba5226a26aa8a1a8f8222868444852e4a309191121c28cb72ac48c21a88a7e11b2a45ca4e41aaa20a43430c9712110a558618ab0558b944416e558b94844442e521434a31d4146909251252a28f91b0ce0b947c970868ab1524385c88fa1a4baf615615243840844525242868b925d670a311f4448289196711147d0d4fc8351c25c25cb114324a1412424489088f9432052351422491a3612520aa482155513f24ea2a428695224a242a181234fd4920545093902082a869f96e9489f9271551435152113f13f47d11434a313510d4444d49189fa22438548a351c2a451850c8b1469f96e55a3a1252e454d2911b1234a49912523a24a5c84c51d12323a4952146ca943c5342dc48d1b03cae20a19165b893a46a0972aa828d2316ea2822c5195611a8d81e49711f234b94d44841469a8a3a462dcab147123484a493146d1d2b4bf)))))
(br 144
(br 96
(k 8 15 0x27a204a704c51d0bb4f4a714727a8f9072ac12310253aa628e47c27a5d94e0c94f48ea0e5590d2141ae41c44c6ba9a475532360d729c4f91d43495053a9e41c23ea093b224091a1a4493e07353cbb091a865683245d96e89844cb708915a2265b9262624a4a70ad07329cbb35c27c53a0ea984745ac5d90a5384f8a71766b89490f23a15a4750708535d490949ae9d8a38c947d3d0a38449921131fc4348948cd70899ae5b8c304f8c944c44c9491d41c2a4509ae5d82524290612935d2329d275140d720e4a93e27a47c4a44a45d906839561074744c55113123a9e95a29e47c4a5070ad4f41d48d85d956a389e82b4952ec949ae056a369ea3a53a6a13e2ac1425d85d9568f8284bb086a4e4fa2627a6b89388d85048943455a8e27a6b851d1b43c51447ca3956434bb29d25)
(br 84
(k 9 15 0x11d1ae11f15a2ec44c989ae43d8911f226a0aa2027d4324e83a3a23e2fd0f13135ca091611320e2fd1d0832ed3f0a50a51234753505fa3a27e5d98a0bb29422648d1d08e9166ba6a49412523a5fa1e2265d98aa988e8d718a0a192741d1d0a717e878d722c2b422691a3a2be226919769fa8a40814a4490e28a27e5da3e28e1128e97e11d22c27c8e8438832ed3f41c1760a9a8252912a885b8a511f24c8b35cab04b92316e0b748cbf2b424e8993e08b27cd7043c2dcd753c4f82fd2716e919163f8234ad1ae11aa8827ab8aaa28e2dc40a4a15a27d351e427c518834fc16e4d42dd0f1aea788193e08d13e568a2a1e9191653829d0f314b9083a820439568f8a720e1251e451452aa24fcbf51c51c28e9294e44c2950727c127514514a5544514514a394a9f9760a6a46515272661455454135c5141ae939331e448c21c91a4e458539130a29125f8a294714a83a7e8ea1a08f90e41c8314521a48c4cc91a8e27a2622e555098ae220ea0a8a11f4c5352b421a48d4309a89322d0747420c116a1a462a618a409268794e21a48c4cc91a8e28a4d4ad14320e14a86822ca748d1d0a190614529d2343cbf08690610f22c9188329c22420c9190e294bf145087294ab35d1b)
(br 66
(br 141
(k 8 14 0xea28e4748f8419470894750730c1ae9188687b20c106a391d30cbf08398610e14a6197e5681234745690e27e0ea224a551cbf044a86093474648a61331fc8304494a5fa0e12e1062b4a506491112e3184f54523aaa84f48b17e529126b95628e474878d706292920435c8794a23a43c6ba224585682954f35cab04348114a4582948b11d4fcab50c23a3d8ab4cc4448e85295a35c21d430d75cc13d2825691d2948895604a488a9ea98ae10243a1e39813d22d5b11d4fc23ab3a66b5899a8e27a2245c84fc999122b87b04a48e9472253d1725594a1474f49f8b3a668890611d22ca385c4ad0a9a7a8ea7e27e51cbf07b15651c2825595aa783d8a9a8e6b86b85f8f608b50c8743d230878e610f54c8914515a474252a78ad43c8124ca7)
(br 159
(k 8 14 0x123192444ab0ad192192889721562e46485ca221869494a0ab4f494829c5f89ea0e55aea8e84742acbb2950d0bb1112465382b4a712328e4446488914e5f82b461912325072ac30c41d4123a0619125291d4450d1130a507528c5597e13d5c42b5410868ea8894e5caaa0811925185f830d0727c5591223e14149d1309f1462ad072ec14a5696723e29e41d5308b11f4f42b4b950c12957c5f902518504ad17125227a8ea869194ea285c85f91348c4a45c99211d20451cb929cc5)
(k 9 15 0x31429c224225270a74f4a551451435c5fa4a1074442fc838d73255505685f8e23253d294ab088aaa1411d429c5f8c3224a54342fc558a710727d2910f0539028e8324ab1412225c855a3a172868ea11d51415313b474ad29417e528e255840caa90f51c91853d470a748c2b4a550412351c830bf0a7aaa294a743c6ba225ca7a19221e5046497210f2e4a73144746283b8448c549c14a324918e69ea8a0a715a3a808359c319032b4a50930a52fc7103495a64a7a5581764088929c55a1a33aea18a12322223a9389ea1e5389184f4a743cd7053aea31492902a988e8538838a7474c509994e1868e84b8c3295554a41112525f946222538314970c908897e3a8948c9314a3018a81a8e0d740d235c494841840c7b43c54c819ae8894e9e818a6491128c51c51d0f1ae27a3157113d444a7494b90bf22247447492a8611d14924a8894e99820e4baaa94a1a3c82fc61a8a10f192a28b921a5186b9562aa53829d2319224a98835c8997210754d1d0ab1729285c925435411d40474a535cab4ec12355435ca52ac44c91925435410610ee1ae41d5312349d4522421e5386b90f2e214a48d1d02249f14a6b992a28838649ae246aa814e6b91208935cc9294ab0444d70839462acbf1d4282528a088315a43d23040d4f2468788f881a9e6ba22539729e814e9ea1e14e44c83a3a22653c8782e45397e44d271430892948ea0eaa89388988f85391f50c8323ac382249f1272868ea0ea2a521922463252917210211d2052910f2e4a73148b)))
(br 60
(br 134
(k 7 13 0x889722a2a6835d2726614e24e4fc9f07d2ec4ccd71472865351d5d49511d1ae0889124f8a314210729c508aa17e13e29c8947414ea78458a39465f9723a84cc88ada14e44c4ccd720e8e92aaa88e82fd2317628d2704f91d29c5184a9769f88e854425c931766ba229988e8a99232666b84baaa9494a1462a2a1835d114cd25)
(k 9 18 0x29408992a5d94a12350d1d4d414a9a85f8a720e8e98a12e4c44f848cb72b45d828656a469f8568bb23a93853c56a8612e1552dc5295a9ea1e0951923153524e0ad48d3f44c4cc4b92324e0ad2aa4953d43cd707514a20e1761d4a547441c648a19130bf14e83a3a9a852a4a0bb29423a4950f05292a5d94e62902a98a790705f90750c888ea10750ca4a3a0839865d84089735c2ec6484b9ae9e8a4841d4927aafa3a20e444266839490a144497186aa94a17610727c5199212e30c5d8c9295350a314e23e41c28644c83a3a3244f50f61c43d5b25e5298a94822248c8b29c4f84091128c049cd7153246879165b94e16e4f8918b728c648206a7840c918f62dd0f22c41c9f091a1e51ca34453d07505b88112e6ba520d722c32494883840d0f2466ba223f825c6908b0a107b16eba8d2a6929016e458975d50f08b35d1129d3d2940c92225f8d725c2e23248897e44ca3040d3d5c49484f50f040d4f2469e9ae8894e14213116e246889165389e8ad25227a8893e11129c8982dc8b2fca31d41ae4184bc35d3d4442a24b8c34a47f0970974a44a451c4ba7a8894e52aaa0a398624e51ca712728e5190613d14a5391320e4f89e85b9071d40eab8aaa0ea5449e84b8daa395a0972dc4f82229e97e44c8f90728cc94d432429ca78bf1d414ea78bf19214e22635c53a9e24e53cbf445510d70a390f5c443c8f8d74446d05190614e4f8889ae1ae64828d4715328e88a1ebaa7a9284b89488305291627a102a69292dd0f29c2e24a48305bae24a50f05b91626a4b9925198a5c88892515a10614720c7f29428e528ad0ad47c2b44749741cc3171091a7a8e83247555430c4ba6a2460572249190611d25cc3294bf0878d70a550c2a6878e627e26a2954320c8b12313359c1cd5307311d21e919163d821e6b9162461234f50f1cc4190e10f22c9329d1b))
(br 54
(k 9 15 0x29c4fa5213d51423e498c32869492e0c50a354c8107119214e21e519022b49e892912315450a29350ad4f46292e0ad25ca32e575056927050a7a879131270444a716e9ea1e6b814e83a6a49443c5398a40aa609f22421e1ae8ea7a56829c891420879ae6495a39829c44c839468e843ca3184448878a731481514524a1893a3a19214e2fc8106b93e29c890c914f23e878d72842aa44c9393e2868e8509ae83a8a2aa3246ba6a14629cc54a41412229e850a5214e19224ea095a3aaaa11320ea08568c94f41aea19074a5451072aa146648d70c91ae554ad4d444d2508794e6297245812316e5ca261354a45ca0e4f810227cad2e416e5faa614526a5685caaa2528ea860ad53c1454748125209eae24d4ad2e54348ca7044d2309f0ad22cb955423a409290649230ad1925f91614e27c832e5350648b722c4088e8ad29d450c9314a310708128c5089494e5da7e28a49425cc30c913d4d46184197e568398a390f48c1425c9060b94f4141252919112e5550a7a4614f21e918fe0499429e891a522aa8a2aa35c41d1d4d443d2510f3148b0878ad2fc22d432662222b46b91f21e398af845a864cc4cc7b20c28443c8124c9729d1b)
(k 9 16 0xbb15647449c99a1a0ad23429e948538d72524451b08343429c325071ae558b9284045a825c95a2224a446c5585391320e868aa1465c9423a88886ba6208b27e27e88a1a46d1d2555504ba5254412720c839ae15341d1d22c474518518952ed3f0a711d0ad9ae8f90722c29c5692e8d82e5510a746c12354c8da3a10735c1534fd07474ab15a45841c8f91654423e538ad46c9714715a32444c83a3a518aa9a88685caa20a135c879160d72ac43ca746d25021e458bb54c20e8ea3612e5c94e1725198a156554285290509262cea18c325c1ae475432462868391f12323ebd8648d740c23a35ca70d71925085095a938538d723e48c648988c55348e8a78d723e9486b8bf12924653a4e8784a50f081126156649ae11f29c318ab08f95a6190615a11f2acd741c15621e53a8610f50cd722613550c93a0e8e829d1d04094e878c93158722c0ab224568ca1ae2ec5692a08f97644ca15349a812ea38ad1ae2ec890928d75545d85d8d744ca150447c30c47d0f09735d4f10f1ae5fa521560bf1ae559120d75545d91325250992a88254aa95a10729d1d19215a4746494614348c628a314210657c41cab2464a9769f8558a18a387748ca705f88ea0e35cab0559422b4246a19074746b84a91d15324694a1e5391615a2ac21e398a38a3a4a10f204c520c4949329c9746d45))))))
(br 96
(br 134
(k 8 13 0x4490e08f8ef2d4870a141cc313f1de1232525a9252244a50729c2dc41cab09313f1de9190329c28a4948920e23e48c92829d2323e9f9561422acc320d4705ba2629c778538428b520a30d074fc51c224a714544c16ea29de92820aa794e16e89853853a0628e14ea9a8a77a4605396a4152928e9393e08927c55855a3e11213f28a4496e89894851541141252a18a2a3e4494e1352524f89a95610624c4594e83a3a142099a3a4944944151d50c89125246a794e15228a49ca109191253a3e10522424a27e9996e5089f44c14e8f83e9330b75152504494e949de2ca1430ab30d3f47c1868e85389f23a9aa4e20a94a0e5d8224106a28449265d95224e4a449449c7f1948385452725449c949124f84cd1d2464a44cc4990309f099a0649a46a780834152751428a91a824a48929cd7)
(br 130
(k 8 14 0x9aa5214710e4495610e55cc30a12ec47416e8e95621e13f48c87a9e948504a895a47448c49a1e8d893843d4f0b12b48115629e94a62087a523484a54f4c48ea4a0bb2ac2042ec9f956918a28bb4a428a5690f46c8ea8653843864a4e13f21c52c41a4e5d849d4505d9429496e89844c9892a0875144995a1534a4a116e02c53548c54c22426a9196293a26a28649250b744c24644aa64d52927c48c54d270a78a295a9892520414222458aa69489483990f10648d3d13d4951b29cd7013e6ba8a9389f8bb1568e89a88e90e15a6185691d29d1b0a70a74fc2ec32410664a4e4f8a70c92ad5d0ab08927c2ec50d1d29c35c5d8ab285454a50701cca7176a982dc4bc989768984c5471510e66b8c316e10253a46a284f8c90892ec8182a28193f21c5b84f8ad29d232ac048c64a7aa29124f816e3255d153514890bb156839422461124f44cd072ec27aa29ae43ca74a4ef)
(k 9 14 0xab040976538838ab0224835ac4994e9e8778d720e20e21e7791223e3bc325072ac3bca109f8ef0bb5748529d650a7113098a7a5390727c27a53a1e15329c4f9ae5a89894b1610d753c98aa29a843cef05d89f44c21e53844c8927cef07793e112508a794e6b90754c44c6b907016eae9126b86ba0e4f8878d729d270324892ac20e35c214ef2249f020c4992327c0e6b59232ec24c918ef43c8529c47c27c878d72d4a14f5451292360898d71dea297654844c6b8192a091277a8a0b744c55c2264496e7789e8a135d2927c4bca38a38819924a4514bb47c32420c27d4551c48ca388193e4a4870bb2dcef2ac51c5d88da1e1ae204a284f84f97655824d0f1ae8d8ae8919de54d2953c46c5c54517154405b9de5da8aa0843cef4a48911b25214146c3bc8d90f4a46914908509190a5dae210a94a8a9e94e9286189493e0c94fc9a95626a0b1514ad05895a9892514509326a2dcab09321e8da7a10f54c4fcab13f4a448d1b058448cad59458a924a54550ca71230ad30c2b45484094e5d92906184490624653a7e55a3e25210e5d8b744c24c5b89493e2362369e88da62494a70569024a451c91a362c210a9e8254b10918c92153d2b54552426649d530498952c5452369a9ae0b15142b4c314529c49ca2a5211624c418c346c27ea3822453aa6498c90a0a7e14e8d9454d4ab41d1d)))
(br 90
(br 134
(k 9 15 0x4949489392528a50829503052a7e8f84fd471ae0a717ea38d72951b02a52324ab193f23612514f17e91ac64fc2851b18414749414e5092548d6311f2469f847ca724a20e47d471ae8d912a2a820a52461768984985d94a8f89a8990bb504ef20c2462948335c0509865da3e0529065da2624613e2ed250bb47cef09f16e2ecd71dc05290661850414a41a6a3b9768f848c9393e23e0774d5272ed130a113324c126929767784f8ab04ca4e5b84a9766bae61561de6185391355429414aa194e14514aa0a3e24a77a8e10e2865384a49307748c5049494a8f9131253bcbb0236a38a2a3e91a824a4d72241266184f84989f1752665b9768984a8a91471764489185da921764a533284a7024d4126a928a389f48cef1352c626a4a5330bb16e29c7789f48cd753c29447c494919de26a48c52aaa4184c8548fa09191f20c9951452a8e14a14a4c88f9252524cc9735cbf5440954cd490794d4544a08a8a4a49c25d336042f2a483ca6a1275249283ca6ab489a85f8ef51c53c898ef27c1731863b8a747c255131de5d827d272666baa23e81031ae5f8f2284750a0a4a4488f89a9de2be1de2fc835542fc7785f8778ab224a751c29c9f0418ab47c2dd1313524a7797613211b4cc8935d5129511)
(k 9 13 0x98887aa22822625242249e9de338508284ef53411277a82a8a8a10e083206438b73bc6b86b8a719c51c8f8a71ae11277aa25582fc559de09888349ca70a52fc29c20cbf3bd550c30a09868f848d5128253848d510a5504bf51c54498848d312fd0f0bf14126214a5092e020ca12953d29cd746c4d45b85b844c4fd072eca550425c27c710bf265310c304ba6643d6327e1ae8d9421ae10f29c930bf4d4b1052a3e44c6b89282847d14a8f9131dc23e4947d11f22635c50c8f9131ae5094a44889843c9313327e4494e12e27cd753c35c5548784c9ae988554878d7224a52fd5109310730c35d3505ba922a6a084496216212e2dc6ba623285389e9ae55ac61ae2fc35c5f85f96204b94e35d4f285490a7a469aaa210727c14ea1891a3e2822c450a0e5da7e23e41caa85fa1e0ee156a99ae8da8a9484f89f97624e4950f0bb44c2ec879de2661f4989ae10720c3bc839760d71dea885d95505d94a9ea7e4483a89f20e10e25c4f8bb3bc25cd72c4ab0c311f2660b714e6ba1eb1847c285072ed3f09991f29223ea68a4a6a29643d251f444c6b8aa92522426a8985094e26a6ba9e1ae5f94aa8a5214a1629889197e26214aa89de09329c30cbf51c1868f84f4aa94a49c9897e156262aa9de4183bd31129262ae82b6a994a4c4294989de9e84f4989065fa1e0fa2949881cd5307324620cef29c27a4483e9312c42c4ef2ac25c20ca52fcd746d11))
(br 84
(br 134
(k 8 13 0x26a26a6b8a0a3e29a4d52708191b50525049c8da6ab0899882a7e46d4147423649446d494746b8a111b08997635c2ec6ba9a17635d3548c1ae9aa4e2464d44591b127133246b18939162ca8d9028eac21ae029c5f9de99a3a17e28e44a4a05d89f55d131473bc51ca79ae91ac605d8b744c77a461232ed1f0a720e2fc47c894753f15512551c41d1d1ae8da82a2855848cef13547cbf1350b9494a70ab0b929c49429d230b949cbf55408747c494919de558a714508d2e4224a52fd47082a2610529c41493a2628e77a460a129c26a93a2628a77a4a4f89189292329c10e9a8a38a09734d45592351448c21c832951f010691a82043a3e49c834d45509aa4e82a2623e14151d253bcbb04ca8a106264a50a5147226a683bd135053324e29a505251130bb12744d45029d41234b90389261451c4bb2953535d51)
(k 9 14 0x43c4c4d7014a7793e1513bd4717635d4106297635c29c17e62a1e35c8b2054505da3e2fc2dc0a521d4716ea89de1512ecd70d722cab025c53a06b2840ca727c87817e81aca4f4d70d713d10f3148b5142465f89f10335c2849a814a5f9ae818fe08d5545c47929d512e41de4384d51f0a0a7aa38ef29c2629a9270a524677891a8e5f89889892651c51477a4611614a51c830a748cbf43c282a38418fe2ac4cc918458fe5f82e53d29cd746c24e838494ef20e1166baa62660b73bc83a7e558294ef0408933bca709a8814c420c892fc156a993335d1b0899234d47783bd612c41234fd1f20e27e89a8228248c224628838919deb08b1107505631072262ca48d4916511f48d3522c47c28691a9212347d414fc8102254147c26a458a1a7e83848c4b8b758c22441a7e778459ae13f1de448b12fcab02948941c294919de0932244fc8789290f3bd2329c50458843d2329c2c4ab35c1064483bca714949c6ba465fa36a2a3a0bf1de41d1d21e13124a7797610f2fc7785da261de41c5f96204f8b72b449cbb23a89a8210f2fc43cef0bb1652a256a2698848c8e898a26b185690f1494748b09395a2928e877913127162839769f902a28a388717e3bc2fc77a4613f2fc4fd0713b2461122fc48c834fcef474ab020d1d41c12648d4512351c2a250420487514ad091a7a0fa92a1e20e20ea2a3a5384094912550426ab392714351d5102655128210243a8a5683148b10629291a1e1122822c545474bf46d05))
(k 9 12 0x9f91b5251d11d31414e9f85f9074742fcc90bf024ca746cef43d2910521a23a23682a7a314172518779072ad2908290d5a42d28e98a05d877a1ea994e17e518778c92e52920571083ac614e35c8392746c1232ad1b16323631499923204ef09983088949d1d43449c3bc86a3a1460c922cab21a9181ae6495612648ca746c47444d2f13f48c17635c8ea1a9390282ac21130a740c58c8d9de448236539de62841d3f0a73bc4fc29cef48c22647d3f11f11b494ef2241929f84fd1f20e5398a8e81128e8a993f46d0705da4e89a0a17212328c5588f92511f1de9194e308a388da660ef294a391b4949191286827c5da262c646d070b1a2623a83aa60a32466488e8bb41d3f0a78ee23e41d3f107156125474a746cef4a5410bf10f1765385f83251f2262fc7792e10f53c48c8797e2d648c5ca7a5385f89f13f28c53a4e9481ae568a72045585f8538ef16321e6ba4627e89aca0518a715677a469e8a4853a7e3bd2941531))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch59 : ClosedState 0 238 (0x200030c000000000000000000000000000, 0x810e1410100400000000000000000000000) :=
(br 119
(br 100
(br 102
(k 7 13 0x2769ea8a9088c894942608a293508b484b9027649a7aa291b0a291b5044ed2147413ea2a321191424f98225209d5149093e5c9ae0a509ea3a1268c95aa282849095720e52a52618948484ad4ec4948ca065f88c85c89f1322662968993a9483a89910f09721eaba52498618ad1431862249f1252324e85688e92943c934ecb7)
(br 96
(k 8 12 0x47c1422ad072155d59447d3509e91f2ac284b705b89b284d75142249489505590a9e84486ba5209f28e35c854f5450bb23e40d354844cc838d70a2a52ab82dc839862153b135176156618d747c35d0346440c2765da8a13e13e1292154520655aae03a93b2ec9d05da8a484ab51c6b85584e8ab4ec5096e9284cd1912551c6b9071250ab4a557030c9f1564cd2506b93e94841cc310a8ca7625e2269192504cc892dc26cd713341d292840d748d310d74942745582749f35d1940d05)
(br 144
(k 8 13 0x2924ed1d04890730c4ec83883986049abe9993b35cad09dace2664fd072ec8f02dc8b2242855118a15a2ecb893b1dc16e4482768e8da0935f45249da3a4295a2be4eca54f54509aa060bb29511088a7a315710839763155f05fa0612227e89a224f444426d034d4750c328e13e5b8d74ecb909b17212e41cbf46c176508618bb13f13f2ec22c9f9864294a0a52225f92e0a552488a0e13e6b89d82e5354445096e9488391b0ad09346c970ad0ad2dc24ca19ae4585c8a127e5d88888f814a44a866b916061a2283a7e23e1124989e91d41c29e9e851448ca54f48e9126ba364284d51114324640c40c888aea893f088852a06a88a189346c97088a7e061aa24fd114d507111089126a88a19162460a54f48946cd7244ab)
(k 9 14 0x54c8d846d4904ba069a9562ba4944aa320ab1d492832925055a3e4bc35d1b2955d1551230559ae8d94a495490236aa9569792a11f2ac5c82acd746d354440ab8ee41cbb23c40c6b812e9aa0692881a3255a0a1424c418a9d8ab50431429255881584a0a3a161282568ab4640529862ad3f55c15645824cab46c974a4252b88a4881584176949424c505514214aa8c5142093294b101dd3b2ec5585d8ab2842dc55a629282ec4ccb70932c52903b97621e40d4914292a0a1072ec4f48f9034c4414b14642624955312917e2ac830295292ec5596313154d3f1311534a50f13d0954c425cbf46c262494ab1252fd034442942dc5c9310b71764c4589260ea2e4a15542549ea3212f2544bc25c83a525282fd23081a9e2065fa5e22646d2955455448c8d94a9ea22149262284525114a40a1222a98ea10f55c5ba525d84a5112fc4448d9032ad250a49762925b93104955720e5d92212909496e91a1e498978a496e1564585da4a5082fd250989562fc58a3281a0aa882853b0a126255855487a92062acaa99020918932dc6ba9247d310b708f1366b89ea3e58809355c772ec2acd7040a4a5b9429489d85ba522629ea3204b8a12dc9793144c8c8226ab9762dc4284f4bb13d2dc2dc27cd72c4930bb0999131dcb72852904f4ab17ea38588498a12acd71311021491dc9e926284b748d055149d))))
(br 97
(br 131
(k 7 9 0x2764453f082a8a13286a66052a7e5d827cbb30466a522822b46282b452a7610a4ed3f3351d021a4985ca22a3a6a086942aa91d4a4284478588a124d334544349982954102953f2ed2928417652830452976948a285d94a8ea921721722953f44521)
(k 9 15 0x143475210c10ad14a9091e0cd294295210ad464294295210a53351d5144cc8e84148914b1354cca513e928508888bb111474a54850d10d19a4542852104bc8f99a5284d49fa1a5a90604153f48c8f091aaa33422a9194b2d426a444b54fd0d0454994d428c4547f444b92444d48c897a2a22a8295a25e4fc484514295294bc830444b549494844452aa24fd2152cbb1dc26a444ab1252324f819a528b94a5551192b426a8c852cc114a18255a4a09f305292ec2948a85699a8e84a425252a0aa28a29190b9444b504fd1d514474474a54a4cd1630b184caa24f89490697a2a3baae242206434a1850ca1206afa4623a2425084891d44415a91a069f89491922a27e889034bc21a4884d4ab0b1464ad23a8f88a8558a14842225a90616213548c9d88c8828588b5445234fc8f08a96222a305052ac16a9fa1a4889a8484819565151912325e8a820660a468295abb85890505699a8e804195a55a3e8c91d05590d2d5114fc20a25e889222b503056a8223e9a91113f0ad4ed1d4856721c26a15a29462a3a9081268eabe262438994544542c51d0ad1155a451902a288e84942aa43a5e889222225a823a25e88922528a8843a7e56a4205090322243ac62064455145451450440d35484c12ac2341824f8ab5041763049f0ad47c06b3049f40d3508fa6a1765a84f82955526a4f4bb485110559622069a82c45d95688a2a5c8668b509094a2d46709291f2225a89291d23e40ccd1354556310323e2464c847cb519a529115442944448f96a28c17e488b52ac23e5a90e9f824a4f8a15049a98286a8e13513b4752105690e11d48c994544844553514a182454b111509327666a3a16228460a0aa282fccd04499a1426093e22a304bb09d89d98a2fccd475290569164542424f9825c826628e9199a4988a8b504493e2ecc12842d511434b7))
(br 91
(br 108
(k 9 15 0x9a9214a44d4949214344a4c504a48893a3b8889150a514f2ad2122c45453d211334349b2e4156a184a49b4cc1164e8ab48c2e4628869325197e2421328a94513a0bf4cc91a1a09b2e427e98a2209b1465ca2a156928909114347551c48c2329489290d2244d99a2221465152914314607729ea6850d4f4a5234844d491845a528a9724f855807522d4129422d352e48c84848ca6a8a95a12921a2aca32662468a89095a13325cb108116221a99886a4221a162a2a7e5488a85049094aa285189717e9498a1314542b4548a50a693b282929132054513f18a2fd2921a66a3a051a9e24a226948ee5083a84fa7643407b0e628d252942951109294a2a51d2ac891450928ea1252954d2042d460a1a12f27e378528b1182a5a524d888823a86a66a68998908a2850a1a99ae6102434978948ad16a2c53326c5b11d16a284569564997609b494a188c8948f62ad232260c149427460a5213a09b50450a4a528a48bb1822468c9620812a4504a51628ea8a10d2642469493a11d5cc4a44c92f48c7317611d232b988692910d51c97a464984648ea1a232b984351915113a3052952c9b4cc5142b5350a109f2e52905595a8e91105c85c9564584da6648c8994a908868868ea21a43850a520a14a4668b548c1292e48b2ad1535c1165c91d11d454928294b92224753b111091a225ca620a50e655c494529aea489d9262964c5234a50f)
(k 9 16 0x10f16a17643d1507308a89d43416a8cae61292754b4cc52d1335c1cc474a582649fa3a35c7308c95a2524351d10d2961d44e9ae4da6613e474879460d74a4b989292952d1333421ea28b52422522d425287a2a6289084a50f454d70b114b246099a964d97635c13a91a1e94982091a7e8e8518538514205154a48293a91a1e23a2a628c45490a468798a1522ec0a54cc22a87a469485148aa468293a6b8eea48274bb1ae43c13a5d8d74948e83052112523aa98e60c520a60894a4a47417235c5da821722ed351451568e92909498234a4214a1614841cccd4750f50c474a58bf07b1452521ecbb0e65382ae4fd1d334274bb04e9766b8ee99a7628a4a42ec29294a1e8a88a96a17614522a9493143c9d1471212b42768e89da4221a4bd1510d10d47456a662d89491513509f4a54f09f15a9788e8ad4cc9711d26628a4352111d0ad4cc4d48e9294556548c2644c44c5231454ed1d1230f213b2049d4a50f3341762c515082882a2a55841545082a928aa4625215128a94a7628a4552343c9d121163116a288d1322c451490a3a5488c91d242252242b98a8a662d84353324223a1522753322ab2a462522524f498a4623a4a53b43ccd35c93087a4a1252ec4950f4a44a49289285da5289887a4609b2ed334145146084a49d0a507718294a9e2664da4a25225248d451251134a4c14144a52112306f15643c292a7a462864cc879769489788994317694a0a8a9ae5085a845490a8e4744c42a24549d4a50f28c4fc8694721e051a7e8690f2d42952105c8ab4f497a2a9182ed2105892648d1535d11))
(br 88
(k 9 15 0x13544424440c9d14e1114a49712311125cab4542748790709735c23e529550a312e35d35444146244ab12e41c25c25cab35d1536413325e8a840a3aa2888833a2aa3827eafa52838474a916a11e2ac88a2a13321e8e899a2a6c84a4999b211e51494a2a33824c2acd9464888204479262ad1558c414888a916a12626c515192226c8559291222844bd11455511450934644a50509994229e49a2a4e9ae5d821e82a8a2d42d441d5312923aa19334ec1554a49d16a135262a391b4545542aaa393a2d429d1548d11088855a2aa381224753154c1568e91550c43cb514748c8715309490f4748aa860f69992e23a04ba3a2ed434a42ec8c88d9592528aa66839b226a4441568ca0a4540a72ad1912326a8a95a11544491a1e8197e11b05392613d29d1f514829522d422c11e539261631164888292343d03454c510f26a3142ec878d718a1ae9aa761ae8f826cd70d74d4d90d70d747c246a68568bb09b35d450bf1562ec26cd74d4d906ba6a1ae4785f8d727426a5395681a3210f1ae9491901aea8a7a0ab29c6ba629184f8ad053a7648cd746503414c1)
(k 9 16 0x1514949d0910bb2a42449d09984e94e5da760544a943421aa893a92821a48aa291a065f82b217ea4a4a4884894112640ca9314434444b514126a11f22d43048a2291a4213d24688a2a25246c24226a8a916a189091f1352228d8e62362424549116a9194e22a4a45142954d26a43458d1508d1361034d48a92227d1151c15a4592e1294348889a84d453ca522d43246908459292228a886845486a6a2624d5115d42954946cd73642329a9252a22869f88a841ac614a24288aa22a69fa8e08ca6a294d90529523654522a0d920c2a423cd914a415451052228aac616a364948245250a9484a509514a0b54bd15444455055442a29284988a902948a29154149d35cbb0850818889b2418889032449d09d1b22442242b29f91b2466ca3a5489d88c89aa2a27a90a06119234d92b45148a852828cbb2444ea922869d891a2223a12228cb913a6c88e8a8a421529288a91d09d495530d92a24554304549d1214fc8509d24213a8aa222a221a9f88893a6ca462b8364ad0d92a4414455112748751c23a15a91a8a26225291a2a123274908a185290623a23a9091548c855249d84e84e90613a12227e46c4894a908a3a2a91a221152e4418454b91152749111922a484ad40ca708aa5224225211d435212154911d2869d84e9150a393f28c5ca4288a0e5f88c9210819062064fa4a23211f5150d08d90311e438a749451c83883a3210a27d0d0a390627d25235410176a1a424653b08c8a74fc5da3e24211e4fca740c46411b20647820d194fd6321c49490a8e6ca6a2ae14320c53d2329c242a1a0e04787354c1cc41a86538102a293550d072ed2912512329c83891a7e246a282ed2924aab88c9074ec20e5d92514325249429d0d48ca113f13151c51ca5886a7e53821c5392214f29c9f4940ad4fc870ad29d1940d05304ab)))))
(br 129
(br 100
(k 9 15 0x24225c6088a9721212b4484b928c2744955713508915a8aa8e558415312420c509aa4a5ca9643c7708789550c408454908c65c92e045505204454b951c9f12124a232262415252229984bd112542662d22e488a624bd151334854711909d4942224953345422521092a2a27481058a2a1314449d25497098a324949089504faaa4d41fc4e8988ce8aa8e24a1474c49aa2a0a9a9e3a8894841728a89d2041122c44c5534549525d432ac9b13f10124a4e89a8a594f494b912119a125484b930c25ca38aba3212e51d0104492e9288091924a55c4d4a28a2a02a390655a3e28a11f22c4d93a1322742624949d26c22a4c89d2044949d93f23e459560669025689f88fa8a5188288a9192025689291f28c9d11110f45423e5188893a9297214524a8f85c89d4bc13a5c91613a518a289097261ace3b83c8515152c44649290510524aa889290551421e988a194f1369992f4549d09d22214557d2115f04ea624ca2a5c92e5f89088a882a624e88a8a38751269093609893a33519091931515151454849f048d052741054c49d454b108289092554c20a8c9252749f3040a55452115f4540528fea8a420a7a629da2a29e9293e5c8528458609624088291922a4949d11124208b2b42c49d454b92fcd7)
(br 97
(k 8 12 0x2b51924a14a445212ac3b82ad190ab49427d2355c10d4d4988555514cc911214049709a941242868464ab1252e408712eb19474d50d24421ca3855a325685586682645a826477295353644d5215141822d5354350147c2ac5c88a94124286827e459561152e4434a50c52aa47c4353f28c770b10cd2ac870409622e42a28f9334349724414a90890915081514478b91dc4fc97923055a328f90e5685a92f08694a09753d3548426212e9a92f51455825d354351f404bf)
(k 9 14 0x13aa8835d5148c12221aa893a21e54a4a05255d1b248a4a6282c64f89726c22aa384b936a18a78ad47c4848c88c90d47c47d2510d053ca727d2509093624a24a4da8615a8f91aa0851c9b125232484464909025389090113f3643649b13f29d4315710d4fd1f4d455c4649b12f15746427c8c936a184cd3121a14f27d251230989024d4ad464a7414c108114a2a230415a9aa2aa385691921c11145454c99a42a383048aa8e12157c3648321d4326c51c8084054126a568a0890a7a46410e5293523214a8095a41a3e222304294ad0485352b49513527e0c1485470608b911a9a89909f97288a9e4f94e6688284549920aac84149108aa0a5686692140481101081494505212943644948a93a2424bd550cd25e80a2209d050d2f415632444549095a066a7e8fa021434fc50c9fa3e4584149d1b21164882951f404a921c18247c9f9220fe0c14653f23e5688f921404494909230ad202ba94914126a8f88c843480a6a8f841a469f9165397e55835cd904b93614e26a27a9193e6ba2a15626a26a5594e16a09da9e47a6a6b90101569894e10f4c4d748c13e4d82acad29c4c448c8f13a6ba328298212e2020812442628c898a0a8790124ca73143645a8c5027455a7e8ca0a45411e1234149d1568c847a2ab182aca70608d923c4f4a2891a0a4e8828870c129cab46448c25e989234149aa2a56823c2d49d4c413a2e5430a74ec50d2f2468a86c84e96a053a7698a2a88814a4da5e48d0543c09d2d5111450a6a8a9893547d01119047a7a91891a1e47c26a4cd150c113323d1926cd72fcb1)))
(br 134
(br 97
(k 9 13 0x1221425da4614227c13522299ae6558a58eeb38508d90b9a6648890a024b827e304d927c444bb099949284414d90d9222a5a02938a3827d470a558549014aa3976b084589f27e13ea3912508465290ab05dac2464874fc176b389f51cd950c077294cd03b922242454489722025aa920488892952109104ca4e8096a28e12214a4d499474295013351112324e28e5588e828d27404b704595611147428e4195628e474b7264cd09491128c55972222404b5364bf080a9e17e0a1364830832465da7e23a242a093508891d17641a7eb3880860a3a20250d210444b54d44890146c3042328896a26a444910609568e8444b52ed3f21c11b2d53525226a4891d1352528092e03197e518ab14a1062fc8d92e28226a24a4490624a4d44d51b2fd6711110615616a12a5590e448518ab10e5fa7ea384193f1290b54442d49f94a5d852a3a2224749a9294052747c4648a8176559824552912123616a9992616a14a2525a9261222d4294b90ab304bb524182a0860a0a45414aa0a4228a16aa68a2a0a9389f8455431054fc9f13f29e50cbb0cd1334556504993e13e5da929494215549c13e2ed291194cc27c294bb49cb502d5194fccd09110a2545c8cd09317652a428883053f08ca7e4d491024d1b4d414a2d4830a32fc46cad9569fa8e05f8a51564453f33460a3a1220a51569fa4214a27e8896a156609768f88e91114d0a316a8891d47c41533105105222aa8285052ec8ea4e022c2e45093eb1a2aa1850a661322842841824293eb285d83056b27c8896a0bb285054fd2936507)
(br 91
(k 9 15 0x13a17625224e8293e508242a393e4042964f8a69292ec80a9e4982424954714713e4054f24c51c8084cd471294054f444cd13f28e14b24c9f1274044cc484cd153266a3852c9327c52c444b5129304bb082a4e80a9e12151c5d860a3a23a27e2a652cc12ec8090222a4848e890a024582346712128e4fc5b2e627e1ad4b0e64fa866c88e852c9193e4048e92612524649d052844041824054f0c1202ab92609526c2964992327c2651d12726680a226694e0252829764754b246ab89489f92713612949cbb2028294225227c80894a3a12927c8088e92955c9313f23a11d28299929405113345444cd292222526689490504da225a899899925252829420a1414a92ec3044153f47413544482a6626a2b24d50549d01365130c12421523051d0a312124e99a0213f48c908b50cd51c26a294cd47449c2d4252528b533533405111111211430ab4cc918a320454a8e2421354cc66a222662acc147413620a51a4e09d204474475052a533404d92fc24a1829492628a4a51311322a1821b2b985a81cc9920a4e8bb0772a6498d944d4548c1326c89193a2224742264988c91d26d4b05a89d26cab59c2a2274ab246a9a6614122a484a98888d903ba924444d4d91cc274534949053049327d2306ca6a2328886c84090127417e88ace3b81b28889d0933052354d3353c4949084553524a498152a986093ea0a4613613a24c4daa699a8e2c21324149a9335444149a894a668084e8a8899a024c89984e85294f27d234a54913325213e5c85344caea1322544faa25a82a289a6a1369999a888296898ee0a8a463b8e629a4a448c2463ba268293a20a1829a84a46f17e52d530b984ea963ba664d84c8bb2a45149a8534949055444149d1053052327cd949cd7)
(k 9 16 0x9393a13aa28808911450ee4e8809525f84591114123e16a4851112123627c4594ea789493526683825c8f23e27e27c4b9361111114d422d2953cd736421c415470874fc47843a3e047a9e41cb911f2741b2445332542743653523a15113a4991f294a935cbb11f1293644cc29c6b86b9b29a84a491a7e4fa2208889f29c29c4a44cd11364d753c4444b8a726c4d494890929445072e4cd08f9334942ec9091f05c90ab282ed0724248c8fa8a2920b92ed1f49424a4189f2354104d84794e2368392627e28a5da3e1361728f9b220e47c28e4189113e404d92353506ca862328f853892a3e2428397640455c20453d2329c8393e9484cc8504d9024982049b14714726c48c26c8c9025390a1354642049b3654305488b51451492912066a46a29354651f12928a026c3ea8a4084991ab2a6a83a3a2ae28e50827d5728e6c88091e09aa7e4388e92551c9b08e90251c49523133246ab851c8e902498a129c46c8e899a5283a0a6085d8d711d246a291504cd1b26ccd05c976474c109d14723a608252474c15f41828e882a66b3829cbb1ae24230547494855242e425246d251255149d0519729089a829c8314548d25304106b48b914666a3e14a49446c4fc8d97290847480a7e46c4949d3351102ed3f20c23a60a6627e1014fc9d0418bb23a9f9824389f85d8999234fc67048d3f3048751c22246cb919a2524e9ae6c84fd292461ae202474c11292464ea9213546c11d48ca720e9fa2212526a27e8ea8608ea869f90e35cd90b191d50c26a488c10c10873651d0874053f47c8b08713335c1252948e9052ed4904e91b2949f84fd432464384d45297627e8ea0e14720c5152335d1f1052a64fc4744fd0521c4cc11aa89014d4d7364a92fcab)))
(br 144
(br 100
(k 9 15 0xb70c12b42a66b9072ac1134a480a8a4948a9421072ec568a308d90151462887a2aaf8514928c210a809152ac16e2848d8c1514629154a5490618a359c23c5583c93f28cbf048848a36559ae9d8628176508ab14328d3f18246d4508095a1ae202839569a851851c4b8d746c51cc12ad2547c1865f84791f0889865f95615a2e40b9a9e5ca3e618479290752e45697e3b80ea4a4a547c5f85251f2ac9704d91323e5688889b22625243d1f2e4142af894a4613b2e42952947cc30315291672b69d91f22251817261a765697e9382e4525294441469d8558929492e5112fc1724a51144cb704d95a2e42865697e2dc05f912a18379269d82be3a889125142444a4a36a982fc5ba76a189353c24c13d294a2912a1a3e559ae458af8989351d44543a9422a648c41d1d0a118a4048a8629014755f52414614683a6a13530d1b09a946a2a3e0bb23c8da2218a30c28cbb0c5060a8a5d88d9868f8d74ec1266b90710710747ca309aa3e2a24545449a9154cc4d48ea7e83a225592a13154c3344f4c151420447abe08f4f411e9e8c1514202a291506ba7a478b957c51c6b84a91541cab06694a0d722c9fa8a28a8aa5250849cd720e24e1454048a90224e35c54d0723c284b957c26c83821460a0e5d9560c12dc136a7a4e22a294609ae0c1285074a549060ae6048956a181166696e3049335d3b05da4e1292dc176a9a9e4d855848c7f2e4d70b92528985d85d972186948a893f2ad074449f)
(br 97
(k 9 15 0x94a460a2a822949a9112ac09f4454b1dd671550a11b28092e2824d488880a52938214a515a14a28ea08a4a525081568e91246421d3f0ab12a1724fa8e6ca8615a4043151d08f08f2b4244ab1469d8474a505ca8e92a220ab474808c51726c811e628b928c22221ccd2ac23a4d45ba76569165f82ad350b94444ec5584188d97eb393f0ab255470a394a28a19a52a8214753d352b42e4948439274fc2acc10a28ab4d48892a5d84bca51451569a85291b0a522d294051f09a9152b412945453d351e429462828452a52a29354fc2acc12ec4fc5154111544429e8f9114d547135404182a49110948a6929514a53651d1110245112844f44a4498d9284a555414aa09352b436414a6ca7e49d1d08fa6a0a55242951f4a50122c3641764051f0bb2026c94a0559761561568da8e15680a3e9a849d494744745d85291e2ad112542229a8668c12ac364b90bb05d90129294942081155083474a54a4d950c2949488e8bb5242ed1111111d514182295454a4514b93653f05291e0a52842948e9b2a28b905da22176474d94a52727d07)
(br 91
(k 9 16 0x204559822844742948e929315490b924a8882942949a91d252628b91e4404296a79769f84a421ea9a865d98215a0c54d5010a30ad202475434fc4a4a1a1e4582ec60a4e43c30411aa5a520f221e4597221e39a861024a49327cd912905c91621e3ba7624c28e4053523a28418a94862a3aa48126a39014d421ea1a3a29643d294ecc109f85594a20243d294ec294928b9444cd29c4d4535451421352e48ea2209a90123a40aa609f8c1204bb0549764053523aa28a091115a5c893a526ca2614a2468e852a521520c54044a50f286458a34ec3340a349429e5192322d0f2e5110ab10110153c43d431014cc9b14615a4044041568e89a855a3a56a8623a15656a4623a404a34fc23aa192343c8b08d23a549b25f844d4526a4744cca10a50ab474454204a54a54910f08912910f2948b53c2e49488ea1e2522a4ab176a185d8ab4cc4d443d1d25249a7628a226928608ad1529a83b8a1045a864cc9b08b2ac21e21ea19165c8548a1916a084d850c8b2e53529413e5c8a109193e28643c8b295290a9182202938a192943d1d3641765086c8ab10f26648c89a5252849c1d494a4644c9f043ca71b2a991322cb9444d7)
(k 9 15 0x11114a5448d88892227c4d4af9070832868f8a791f20e4551122c4444889711124a4d51b13e2524d452854d4f23e889165384d91f12e23627c46c46ca52a450c24a4d45291154c4d452a86a78a7856a868f9166b9b205490e9f94711e0a1a7e438a894351d1f0d911111f089364a9544d72ec35c8092912544448d1d05da7e46c3a89aa024882ec80851a7647d3f09111d2151b2b4122364d70a70bb41d3f06b90a2451b2e410a8e88f8469b29a86ca4622248c838af91f222143252408a191f4d4889b26b97245814a6ba760b935c9a88091a0852245d901044a866b94a8f8234870a994322c4d48ea366b9b25497e06c916574a094a0d74ec8f88f8d714a6ca6a0d74ec35cd94740a39b24d8a3a3e29c24a6c892a366ba820d747c26c8f8459ae6ca6a08b35d290d70538d935c8b12520e4fa225c8444808d94fc4046ca362be26a29d1d09aa0e8f847487040841a6a5c9ae6c89f883a3a35d1122c47c4746b9b25497e6684f8a3a4a14720e4f8a3a4a29a1072e5451470b92ed25205410bb05d97e10253a7620210150d3f0b91525da3e17223451c813653508b13e23e4044f94e28a47d074a45241352344d9b2a189d821c8b364bf04f54552507474c1))))
(br 84
(k 9 13 0x35d1b0939ae5b82ecd70bb0bb2fc244a894135cab2942ca5f84598a17e8d835cb711f17e1233148b23658a8a15643c2c5450b10b743c8b05897e8d9b220e0bf204b712312a12648c5f98a589828e829460a361452365f8429828e89391d2dc1ae8d86b91b0d74749314d28a28a8ea3e58a0213641c43c8d84052f10143c10f48d452dc7709d11b40451c8395642811d5551b51c4749196221e5b9b25f848d3310143c25e3ba363645898a8282348713b23e8386c96e0c51768f812316e41d4d514bb364b108385d8a19232fd4547c21c83821d232fcd911309d8a19b25f913514b70bf051a7683848c48cc119a438668c141d1f05da3e14510a48c8716e5f9b255a3a08397ea0829466a828f8a39074742fc50441c5585fa8a8ea3e5881b25fa3a44cb74041454748da9211d54c46d33083a3a51a760bf1dc5898a0ab4cc41c851071132dca130426c12321cb116e89858a0e314246438939072c423a8096e5f9b282a7e1190c1474bb11914a474668839824982445d8d746417e305454745150147c11914a474d72ec0d7504a52e44744744048d21c4648091d35cbf36435c31411e6b907304930ab0c51822fd4547c35c4d86b893a465f9b211d30423c609ae0bb41c4cc499ae9d85586ba8a1ae8da3e27e11e6b89189711b35cbf3651912711324c5151f404b108097e1162ecd7049ca1a3a4045197e2864ccd74ec1162c48091d0a9a66202a29022acd724c09f9568e88ea025f822c99093119202b18bf20422cab1726b9b25b8628808c50ab23614346d4715a1622acbb2021dcbf4ec20e478b7156314930405451622dd1318a2362ec5b846c9190e2dcab2fcd941535)
(br 154
(br 79
(k 8 14 0x94a2a648c353c15149cc341c19a2d55135c20a648544d72d420293849c29c4da9e41d29202a298220e1620b548cb735c4c4588988f2244c945549041cc123c9484a4cd10111929e41d2911312955d05305450c3089902246948c333419aa284c4ad1621e448a0a4a4c9454931152ae1562962526692653860860a0219a17640464905305290b494530466a3a0c34fc23a60a8a8c8244c30bb16219aa89928aa0e045a2aa184885b99a252609266ba7609b1ae44c8399212741c6b96a0b941c2e4d7097927173156a79361226b8948b941cc945422a35c898c320412744c6b96e30d2909386baa289889841d151fcc92e422a838839ae1065395666a220ee186ab8202a59869385c8cd11d22a5682525a9868ca8611924e608cd1270a596e49a9e0949822e4b105a982558a99291152e43996ea193629e2b4544b108b3342e48a87f049d231fc5aaa20b94548b2dc464948948b92dcc135cd9)
(k 9 14 0x16e30d4f2020ad1766488e8a2a32454c341c19230c55893a46098992a9a0a8a835c176839862e2264829928a8eea484542accd11b16e6094e2364ccd701768a992232454cd2ac176a291b11b22a55986838464cd08d9ae15611e2ecb141d151a435c1766482ec80a8a16a2b51b30d071dd3b1010648c323c1ae59d6111d54d330588c946435c899074741628c913415450414c341d1b3041568c99a14e1763242dc5593629d4f0c90c919a989ae0d73242049796e898628589862a22c4c941d1524c0c909195a2768396260a8a06485a8b130cc15142ac16ab18ad30c64a368c8305454051f0b108396261841cbb13b2c447c839566485b847c8395646cc32d41765882ac2ec4ed1d2c50730c0ab23d4f0ab35c2c45d848956839928a82dc8123611b24c5388a9ae47c4fd1913f14e8395666a22226099a8a89a0220262811550c9b1452228f882a2624e444829ae5d96223223c10e8088888c9069fa3e22a4044454f15a6b827e8c9362228f8d7334ab0588ab2442acbb20222a02d53f21cab465430ab14746c5148da3205454f295454051f30cd9))
(k 9 17 0x24e2ac20a4452748c2525aa8611d176a28176b58a52229496a83826c8391344424e4648f156828808c3156080a0a89976a28415232862022ae8291144c4441112955d20a94a0e4e992041c9d5145aa524740286aca7a4194e0a1aae82a0e94829d4314341d1d08294329d2309192723c11e94a0e618558899072744a44d91312941cbb3248501cd291530e68e82e4ac8c94a44a51d30d074ec24630d4f0a7186a186482e4b528a324c341c80823d271131434f52304d89194ea7943020d5932411e1bd5919261a0e94a0a509820a74f40a148ca753c29c29ca150c304a28b50811821125098610a294c941c50c8990714322618283aae4ed1d1290c1186324852768c829ca1864a0e9482ad0747423a64a26808a9841855a465384c49394b2465ba260c91869491d41d1133424e2acc313620a4a4252464c321c19a55c52cb74a49b50c30c41444482986938514829430a29725196206090ab2820c508bb594a50a52225a83048516a102284a55140a1305590a12950530d2941cd9)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch83 : ClosedState 0 238 (0x230020c000000000000000000000000000, 0x810e1510100000000000000000000000000) :=
(br 121
(k 9 14 0x738868e719a0e74d421c4d4e7474474cd0a3a426488f2ad431211ce0e74b53f0c11ce4654f0ab99a27e51c64819290a8e66956a19361ce0e74449d05891953c474445311194cca388ca9e7395623a14b53d114341624b413239d4f4d5190c10a28c159ce7474c529c23c55896830d5b4ec9992e14e0588c90ab445670ab29d334654f096a2205695910210e52a8a26286ace8ea7e28a2ad2f04c567474908485671469d8588b514513a5385285d1124184748890655826a444ab4654f4cc0ab2b696a2221a8ea7e7397e0c151c43454c869474b5110c129e4b43243046296216a3245897e99a3214d09b2c4bf18213326c5f84da8e64a420d927c588c510d30420c23d3b026cb114a4485896a1512950d4ccbf06c93e2c429cc5027d33434c155d1d35c2fc0ad325311191b20bf2b4c94d418616a5f90e35d6f27420c20ccd09790625cc90b129c6b837843ae60979b2528b116a4b98606499a9f896a5e0991623253127e14a97ace29c53cd72fd4514710629c1215cd4711e6184b82b4d92425154709794351c83324192a384383253153c3244395a4199a27e13a97855452a5e438a72fcab0ab0669566084d49694662851d351474b4c30d705184194a3b84b4a50832ac874fcbf4351f)
(br 115
(k 9 14 0x5889aa324842642545a9624744640ea4ed1953c4848ca1e9aa864789a89aa3a4842225889aa86479561624442c48e935121222a991e2744748884fd1d13f4448705aa62464b1042a3a4d5212aca714304c9352544b4a29628c89684aa8a4344b4a290d50d1d0b101e54d29412d52454a9a5881e454a9e9aaa61164b54521a9098a24228c2425481624ea5a1114c54f0a950ca326cc90908b08ad27a8e856a3212d0a89529ea3a15214a55a424da866384c8868ab3646088683244ca22b3a5a25a18e152304ab10d08122255a6228a2ac63a5ab3a3a10d4b4192988528c94b56713553d210ab0a5192b389a83149a9622948f156a7832496ace53d190ab08f28a14a55ace8ea7611d20c558888649110ba22483052a3a11d2056104b48311e44a2255ace14a2a2304ab0ac8c926ab0a320d913a304ab4454f4cc1322954126a0609b25585aa1a0c927414ab39312ac4c4448994352d4443144d545032488a5ab38c527426aa784cd1159cab4642044443645291159cab05a84c8ab365314351d4fcbf)
(br 100
(k 9 13 0xa389084e95a4b82a49928c484485472ac28e31d2d2420a395615698a224642664d55312f514262a395690a9e09d156a38878951022da504ab25c4b49094703f9523049f03352d484a3852a5e5598ea19361320772b49d05154712e4e9860aaa5e4b85694551c53c5685152f51c832ac132a585692e0cd50cab31d1f0ad08b51430c4188b2742824c89d13f23e4589891f25e2664bc98a224195613b132b383f8cd15219a28a6194640862897a3e23247c28244a5a09920d2f59c9d1dc50457c9d88891f5049d25c4b44748c8894cc97855a3e6397e1820cd4749089093e0628f28e85151d33490902274a9121102274334878950cd20425a66a8a2749b08112d5144e93e5888f847d1d11f5042a4b120414f4cd1923e4e97e0cd4748f857c9f48427cc117e639ae232484242a388e92125cad09a95f276a3851c8794f18c4b53b25cb111924213b25cad04ec87a5a4b962518274609624849789082b44aa3a9f92f3344c45b498a5a0854b46c8c10a1a5a4c4cd4741824d8cd0a7aaa3da42a383651d0b1143222a3a5a07b51d2125cab11d21e1115552f04595a09d12a6695621e4bc7759c4b4a789693143c972fc222af82b51d242a188e92151c4452f31ce3)
(br 97
(k 8 15 0xab21e25c2ae9aa3214d2942ac8796226a244974844c415a87a6a0b14c41628c8519b29a85182b45aa6a43ade4e828c8e8b15c40d92d51d14711e5890e0b11464e82b52d21e5a850535364990b11b221e53c5a8d92655708c93a232668529b2a68a582d4528991dc974bd4506c8364a6ae6a2a8e12e4795605a8d925451a6a26a96a1a15a25a5a85a8a49192b5350ad1561dc4793212d0ab334ad131056849a32a5a5a5aa3a11e5298e8f8295451192224e90d13b22c4642952114b43c4b49d93357c8f090a9e4bcab08f04bc96a3e5184c86695a2d452acea288fa1a3b8878b3a7609d43c27455a22978a289a93a0ab13a2d53125aa582245a93a13a55a5e8f90e0c5242588588d92c24e82d48114a2c44bc4d49794d47c8e8ca16a2954151453c2d53314d47d0d25cbf)
(br 88
(k 9 14 0x8f0e30e313aa29161225584e91f1c612a13aa2ace052a3a5491227e47c979111365a90e25a10f26c810458b518c8f11114516a8c8888ca26a25a888ae94547d412744b4a784854f43ce325c38c244ab29c4b49d823cb54cc12e23d3b43c8f82424453d2329994f08743c9b35c11123cd714e13a5f851c8b0a3a5a4c51108714e5f9c617e10e718a3838d4727e8894e5584748894e35c126444a708893e2fcd723c4642fd1127421c1229e92d23a539c64a826511088a668c84c5112329e8a98e31534452d0d70a713327a4b4989ae4784d8a491913e5395614729ce3474b50d70a791f21e53853d0f35c8f0bf11935c9d0bf08ca9e47ca72ac0a926d4717e087a42a993d1190a5a8e43d31444a738d3530428a47c2a48f25c23c1364083191e4b97e09992d5851d23215328a90a9e25a8f84848eac228a8c8a289da42a788ca3e4994e1191521e52104b49710290860a3aa9896858c812a44b4b55141e4304a905f9828e81d5330a94ed190a693548496a1e479ae62813e2ad4708ca5a4844748784093e2ad4321c9b05145a9560a1a1e97888a5a48450c98a3a4fa8e1561024449f04848ea8e4fa8a2948738c4848e90f054a9a21e39a8a0b55644fd192ac21e969211310da4849fa3a7194e10224246496a8a274204a289d27c514a735ccd)
(k 9 15 0x242428a50a0a324e82624351127499052aa248491047c995644088684fd3125e4ea226c84b49d88e82329693a365114fc1b288a5eb389692f38c4b45a413a488a91b2a6a7e1555049a8448a92952f47c8711908694a9084884b5112324ea7e04294a2644fc915351f29c4848c89909347412d4bce317e88827e8fa6a2860d926aa1a7e26a8fa3a13b25a4bce344487090a3a25e4842428ea864d91f04389ea5a4bd1104293521d1d018c8690a8e935484e351c2322653513128628638c8724247c38c50c871352fd3f4744c44b5471314fc21a9f8e321c5fa22539820609068f852897a220a524460ab22228c847d4113f4744bd11364bf04c4869268e897a227185691913615a23a8ca3e27623a23a4c48c8d94453f06ca229782953f0a54bd1f2fc2329692f38c8706ca3a1b24d853c569068f84b498a220ac90a608569b28e9c6a3827e47cbf56450842843471a8e21a4b498a7e889821828c94e668908ac8a547427a0fe66a3a23a90a8e4bc33412a335114b48e84cc9694a9083351d03352d2952150ca704d57351c4d543066921294a747c4b42aa4483048ea2286a6615125a88a5e13504b47f2b4a54bd1f2fcc7))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch89 : ClosedState 0 238 (0x610020c000000000000000000000000000, 0x812e1510100000000000000000000000000) :=
(br 115
(k 9 14 0x1212a420aa19361064d40ab28ca947488a3e0a4a6a09d504994b44fd2110509faa690a9e1294844a8a912153c25a9084a4754fc9b50c05490624c874fc4a496a9648425453494a42a7a3e25a49c49c4a4508d94854f10513f48425a7992aa189492d0851429094e09b4b4908a7a4e8996e0a5584a784a521090aa616e9fa864d821c829063cc4854f081152242a789f936a194e15210e242948f3204564948d92343cca547cbb31412925a23a27e52a424da8605a8a921d6308e8991562948950c4442248f094a962b69f8ee49a3e1312525484b4992525a84da861522524b4b547c0a8ab24c84c8a9415450a94d44a44d45a8a526d4b49d1331c1b29f82ad3f4a451d2d1350a95351f0415213145a89092236413f41494a42105245272a41365d88892924e36448422d272a4ab18d5302951125225ab1a7e11120a9f945088a8e1dc2ac8b5cd27022c40952294365114fc0ab51d275cc08b2a42acd925a9fac68f9062424b44b42dd2905ba0a0ee52a429f8a38948528b741455a7e9382952d12125aa58106528994b44c51d2429face13f4a4102828a548426a4a88892928ac183b88f0a922c22ca39362ed5349d4f054a9a4444d4a69112ac4fc9909a8908991529fa9a13f545112951f28c13147490ace252a789692151c21c1aca31560b51524c51d08311d20a54a42b382a45aa52a7a7e15225aa385d84e82645284c90eb39512a4830a528c21c419569fa3e7989092d0a515226d4b29e12d12928d4b47c14a8882655909903f89d5aca904c961274d9415451290a9952829114c456482929129151414a9105364365114d52744cbf)
(br 121
(k 9 15 0x4ca5a4cc20a8da9e25a485470a523a09b2152912d2528889691125225a4489694f12d23a9fa26094a66888949331294b4891526b96e6689988f88fa269a85384f9ae48435ccd13544d29135027c9b5ac26cb72141764fd1313335c9313f47d1d13f11b0d74cc35d2d254262a7a961ae4a4cd05ba7e2ae4fd2d44d1102dd3f4a416e94aae0b74fc13e5ba9e12953ca70bb16e898949ae49890816e2caa19369f8538b753d292850530435c29e2969fa2647cbb10515920a4186b83054f4a496a965384b489896a3e5189491b09488da62474a9304a288fa5a5393225209947c2ec6b952a28cd09926a13a335294b4a50668ee04c9463353f4b48d88e84a4cd4b543050a0a46d4f096a365389989892d46cd713f12909b4fd2d44cb73141424b54311b24228651d2d47cc302dd1d4fc8d82dd3f4a416e9f82dd3f4744741471562945b95282a668d88e9051820448bb59d3f2952152426a0a4932a08a4a6aa9a8e28216e948528a98a32dd134fd2d13313a33423652a7e26a27e44d2d13125a2949a93a09f9474b49494a6684753325a4a4b520418227e46ccd4c423a5a8988b730466a6604ca62a382dd134fd2d2551104d52d51c2824382364184aa224396a28c1dca38a3888a36438a30872eca50830812c646c8703390658d472ad3f47cbf)
(br 97
(k 9 15 0x90ace25220a8d8528a11b29092e0ee252242305052842ac16a55946888888a2935414d949c2424b4b0ace0a08a559c66a5a23a245212c2a3890890a8e2524b8829213654f0a11b25844844b8909b2a791ea1826a9393a4842d49089084c96a938ee2924a4294949121674cc2ce9a85a8a5505470545674d494a4e4ca5a1294cc8d82d53104a93a3341064c96a9982d48913296a8e0951164e812d16e4392a4492907712a4c96a252244cd49d11047488a8e46d310438ab155265114b4474265111472ac5ba662c24744cc9aa0a16a0a316a2dd675442049a90527496882a364c8518ab0992d51149cd92fc0bf2642864c96a3042ac5d9b29a86686098e18290a520b5089334224a514b1462fc9950412a28c5f9321462fcd94d42fc334c74a52d0ac94a08b18ea3a3a11631d1112d15624460814a4a8a34b44b4bf26428c5f8518bf444d94d40c131d4b4a52747c05298e66a5a25225296a9606394a96a3625246c28494a42a78608d91114c49089a8a50609121566ca2296a8e18211b264b514a25250894a5a04a9569a82fcb51568e9b206393a5b8608cd0c14d42746c8cd254ab0cd2951149ce3)
(br 91
(br 147
(k 8 14 0x1b29aa2611131ce30d71c60b51b24c5592221b2182444314d921d3544c991330d935c2145085649d1824d4d944d0515312119a20a6ca9e19a4cca7094a666b8444949422a4e316c20a054a0aa293327e6389486ca0a668515730d926cc544c1b282894aa6129335330ac91126a4c92920a899ae14727e639c63785383355313511154d3335c719562524b46c8608d9444132474829b20ee0ab5a5534453304a4855249684c85a8cd53d11029e9fa0a549b251898882a8a2529682653529e4cc25a4ca7e88827e829466ca261523041525284e8a918255825454aaa4c9295244a52d1350409328e9b20a31564e84c9b23051138cbf)
(k 9 15 0xc14a4cd26c31ce304c84492933462a8212e5043144ba52a1a269685382d460a3a23a4a4cd35c1820731264c9aeb389f04d932504828a094d444c709f11131c9744d33030426cb52fc364cd0bf4a41b29a91112e2225fa26998529051494a5210a08364cd1c688a620d71b2908bf20a0d933412ab894d13612a5597e88a668da9e242126132334a34b448446c8895311127d3353c4b4524968d948543095242414266a7943314414cd15653896822ca9a5a5189682aca9364255110828f615255ace0ea15255888936a9a665f896921025466a5a485730909165592604d956a984846693619a4993e999ae12d2549089085288892a9697e1114b49098e71a8e12118a3355309693220a6c8948d9334a30a30a11b2a9882a662ad4f105142252968a693523a242828a69351214148e91627cd9048466a52968de18e55a8612153ca184449524228682982146668828cd2aca705098e3346c826cc521c4c50509693614226a9682652d444c711d222414cd11118a18a4389920a6c8de8985488e89913e0991dc9b05093e3798e718888d90949215244a44ca5a25a53d1112125a6c9462ce25a444a70d91294449b0c112d0954446c8de1b24449b2ad3312d2221052a44c9b2133444414459b24d826511105364a344c252a48304ab252968558a3364e32fd3f))
(k 9 17 0x14549c1472a51b09fa9a13346c85484bf12111d24e5146685449392944c71952ab85f91d25204297e99a42a484fce3284c714d24e4a42c25354914d2852112912924c4a4a1334c513f14f23c0894fc8724e8f84446c92120a938b1a3e6b854826c4b49884a89b4ccd7444d93344d422449ce34742248f84d52738d1109aa5228647c364e347426c1b24a48526a7189f4454b129052451cd938c854752104a48547414f1c642a528899a12751c29c9312124e29e49d2928451c53c9391e12151c939366ca0a60825aa393f24c5642428d94a14a9f94750c20a4c8999212244b425a284a548466a865382b251c8950c224a747c58c4b448496a8e25a51ca585489519ab1a3e498a492d22212d2952119a999ae6388d833471a7e94822ca918223a4a4cd0cd18271a4e13a23648413a46ca51329389092738ca91451274d4c1127082a4223a93ace12151c8b09fa5225247452a4e7190aa485283347194a9482744294a448638948295671ae9a93a4c894982968a688e93511d49c4a410e29d634fd4d13f29a5051b20c51a3e25a048932989551272624a84489a86394a4caa21122652d2744b42a293ab212d2952904fd275649133421417354d2725a9a82142653549ce316726a639828882229f90626a12a88a6638c088a3e9f90638c8712d11d1022a53313105b498aa688a5a4cc8f8445311114b4e318c2229688291d4cd5511d048a9a8f953088ace99830466a3a71a7ea388f88e9114c49689a8668a9474335114ccd70998c10d72653513f15346d1d1331355844fc51d4546d050968cd5949a81d49a93a25a4fccd2551149cd92fcab)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch95 : ClosedState 0 238 (0x210020c008000000000000000000000000, 0x852e1510100000000000000000000000000) :=
(br 115
(k 9 14 0x508b74fd2924c2d41824b4a493509a9824f8609928e95a18227a5a8e609aa964f54525a25a8c84a54b25a4d42dd3f054a7e9ea3a0a94744b4a5096976648558548c919448a8e0a509515264aa2292314a1064a924746296e9fa424da86167474a385595919223ab3a7e0c92ce96862826cc52b69fa5215217652860956908294c50c55843045aa220c926c55ab693aa60ab4841ec414bb0c11311fcab49c23c132414a51ec13a294c92ec112548c1222232474225610c14447f2ad674ccbf02b4444b521c4749a94d2fd630b51210a51425d89f83152952c909520294872a575094a964c89fa225a8ee25a25a1522525a8ee2254b23c9313508ca7eac84b49491225a56a961124652150d1f09919253418a9aa420b514a4482d4770b515a4793203b9325b8ad3252d09092d5845689085ba5a8ca860ad27c2b4c90264b54c42d52d24d4b03189687525cad06495a4449f1111412862a2888ea414b7023c992d41d41dc9920a5b8e62c24142825b8b54442d6828274990a9414b70a091d2224c96a3b83b860912444b091923c934cc1362d46081429eaa6a2a5228657411123cb516e15a3148b04f4b523c9305a91e16a2dd4318a4daa69684a48296e11d0c116a8890559c9f0c115d2d45b8e607520ab38304892324142d55d23c934cd5714d04a4932d4324ad4b4a18568c905aa624b494926a5a3e0d251499852c99a824c85b8994442c2136ab9112742d52d0b722260a5215225260a0a1114c41324a55d04d93a2a5050c526296a82132324828504990c115282ad611618a4daaea2aa60c13245645490e2229482dcc115282a6a26a052a6a3a9924a52149d13)
(br 100
(br 144
(k 8 15 0x1aea382ac82a6683871854c4983349f50c9b042956304d757c2b4414c14cc11b27e42aaa15a9e899a0a839421ae0a2a96569c610a295070498852942fc8395a15a21460942050a864d89393f41c6b93eaf8a98930428c1225431332fc0a52853d06091b2151d41c12722c4751b214d72ac2a4608a294b2aa20e38d1d2142364294a9484cd070a938c2b438d3f0d71c6978e6050a66838568a938c9f4154905b92a23a584a511d26a5682acd720e44c718508b70a515f474ad1563988392f09b17e0bf2acd70d71c62fc2fc1ecd72ad4708e95a9faa61071ae558af8ab252a28559292953d2242864d91308eace285071ae16e7193e428254ab16e28620e508d70ab4742152929444c5284f5455c48e95a6681f4988568ab4748511b1422b454c9e88da52474855145143a91d2542da56a6a60a5a107304214a515228a44c23cc32b421460a5211920e10a3048950c41cc32ad1f)
(br 102
(k 8 14 0x13e2664b8bf04f8e320e2dc5fa5ab888892d12a2361411135c44a92e9695a2dc75025cc34b46b8284a911b14214225c50c9f4b4ad38c44449c2b52d2227197eaf84b4c3088a7a28696a0e2665f85084ea5a2668888891924cd72ac1135152f11320e99889a628282552d1430bf1ae41d3346420e99a5217e38c0ad38c4f4894b54702ad2d4f50746c4442acc30bf38d270969431865692916924e12a889568faba0a293122d270bf13d41c6ba3610549c94aae23644c7188e92935c93055a4e0d720e8d8854a4a109391b35c5b835ca52fd1111305091626c18c9f38c0971d49492744cb712707f13e51d430a3926274d72ac5546b8ad1652acbf4b5530930509c626222610a71a5a4d84b50722612d474e327cad08c837a5a0de3a90544cb70930a125aa191f05092d23e27d431114cd072ac25a47c26288aa64ccab2fd3f)
(br 96
(k 8 14 0x4f511055a229684f52723e44417e5589695a27a508eab2849c8897e11b05f91e35d271a44440a938d27236b2a629e827c4d84daae56847cbf2ac1c6979131f444c2fd112ca98a5a15a15a2fc71abe13644c5f93217e5584f45fa7e25aa4a528e90a0b74b48e824e4c4a12229e92d1d44c417e98a5a1522dd1d264951290156a193635c18c2a450a527190a9e838d3f11f1ae14271a529788f8e32a649c38ca99272649502dc56a5ab88989324a51304c4a954c2a4e311b23a2a64cc7190aa48214ab4b48f97ea282ad2710723a25e2551922649844cb715609f44c2ad1d2b42fc2b51354c2fc56a4e96855a3e17e17e4e895445350a997e27a838d7099a0e35c2dd1355c4c427c5ba2609b27c55a0e35c93046c93a7a6b89389ea528382b53113f4f424eab92f5151328505)
(br 150
(k 9 14 0x1072264a4a12ec12a8385549535c2644a97e558a08b693159444c44d3d1135042fc898b89c6b2838cbf2268ea8a0ab1c6b29310619322ad1d2542fc898939c69a95a04f92a5d823a4aa860ea0ea4a89944c1d44a9c65b81a498aca075262b291d254286898b2a3e1328ea6a568718569111d42c22b49506b8e324d1d0998e32fd1157c1dc4993211138d292947908f13638c9793d16523a3c89509708909f38d711710975047544c27aa184b84749b24ea982646f4fd130898ea4a4e32dc27c4d91f13d11d2550709b10728449d2944cbb12f12a50c1761f48e92a8382948925e254d72ac51c59c83a7e47c2ac51c9f8a3855a4eb3826cab0ab49cd718d530a5075225330bb44c18c24e51c51c93aa64fc1128ea9231929294e32fc850c3061a0e16e294e34f438d2f14112754c504e32fc09b4fcb717e89844c4a42b5412fd450b70f216e898a9933282116898e32fc8511107b2ac9504c9111c65f94a4481564aa0e35c7189a8bb0e32dd1327c9d)
(k 9 14 0x14920a23247c8e85ba521132ec38cb74156314725e47c670aba8651c9892923e0bf44c71a4e4580ab4f49b50c8f84a44a48ea0a5b9c613212f5944bd574151313322638cbf4fc2dc558948a18939ae55a7a1c69786b84bcb738d051331c65fa3623e1c65b89391108f95a3a8889071ae47cab25438c8f84a493aaa4c44d444a6638d112fc4d42851b083a668c855c50a0e35d2941420a8c89e88ca0a8994911313e498828ad28420e9aa3e12a25e49d550bf4d444c4f49a97e52a22a888d913082a4e4a427a82882a4e4a51355c1564a8a98e31331c64497e1c627d055242ac44c71a0a0e32268295a5082954913228630c8995a8fa8a4e826c5f9564a424e1568d8d20e34fd31035d1b2ac9494a9e8a491f0d717eaf835c8f92a23e5f95610a94a3a13327a8e849a6227e94841d3f236a4a0a24e46c7184a42fd1f4fc2545f90546d65129093a0e38d0527d5d0719321c62324751329282826271a360a526282a2647493098a0a50824c990bf2ad1f54424c5688f86baa624c12e8288297620a49a262521ec4a493842a36a48a112924ce35ec12f2328292944c27e949c6093aa64ccbf1ae11b4a4e352450c6b82ed0544c2dce328450c89a3e2e8a391325e47c20a9792709947d5114317e47c2644bd0544c4a4af8bf38d3f06baa650c47c930479262844f4828bf214e346d6504bd4326c4bcd70829262851312938c9f514a9)))))
(br 97
(k 9 16 0x18248452c102568b514aafa5a2524f456942014a265274b54b23c22226495142b984d490866a5e5289a91d14a1351e5111114a41c4992d47714506691d5152704c8a55048ea5a0264b521c66a822963352914125288aba1822d44b82648896a5c4294444b54a54b156a48295294848908f0c12ac26a4a48122211225c4988f264b54641124648b09088c99a4588e89921c5b0408a51324584c8b28b54d4875cc1320ee49d1d21c4742624b47724e4391ea584c91d26a5595a8f82852112119a5a49ea5a19a20a9489a92906696a88849a0a8c815652905524182948a4a0a5089a9294b5214cc33447466a5a2524d44a44a4a550d2147c23a96852a7a2526685093341420a558ad12911252a428d857c82899294142af95a1052945a85292d1411214a4182ae921414a157c8f09d18227a23a4a4cd4b4504334305214a427a60921414a12224f84b450abe4cc19a9484a53d4149aab655a4e83893844a5a22227496a924d425a12a8893a119264c12dc25c264b708e92952c25ea4a364988c92912923a294891829696a24226a474448528a5a3aa4a5a56841d2d0968c10c155d4b25e948669050a5222a383352941c24ca4a5e8d8295412222221823352957426452860a221821825aa52a4a4e12f41521284e3)
(br 91
(k 9 16 0x9f927094905156938e628e2529f92f04a4874fc9795649860852a4213d1cc8509f93d25e9485254d252909420c14842524099a23a23a18a9fa420c54a4cd54c9ea5aa1894823aa18ea2a694a5a22211625a31455c96a3a4d8ea14282a7e13a2843989b4bc25a2328285aaba9989a8a522231418a4d93210a2ba50a0a93ae60458508892525daa69682ec9d25a9984e8a91420889124e88e9524388890523a4f8508e61323148b0888a515243850a0a5da7e0bb1dc445354bc4d41124e8a144494850a0a1423982647722c29494850a0a5da4e378948ae86688b1261124742869498a4daa69688e89920a10512626c9d11125296aba998415674bc9744c2745084e93e082aea9f844d5725a4852f12d4749b12112d46c4842952d2229782a4871329389489692151c28a8d9214bc2644984157512f2648e9369fb0e2d89684152151c26a0a1524a50c144487046cb51824d93293ae608893a294890c114d20a3d92a20a127444949055244c94237896827a88a5a13d4b51b1054854725ce3)
(br 85
(br 107
(k 8 13 0x2224145aa4e2362229791f58c4b48384c896a3a25a90a8e0a112152488a7a14123a4448913296829252a7a14294a0e8d89084e91b21441ca10cd4b43351149d5311b052a4224242a9228a46c4a52128413d24241d1b2944bc9906694a50a5a26a26a9084b54924244890935464334152335294850747d430a510a13a4845051b252508528978294892fc99142968224a525a25e254b50a112266a229989084ea522a69685452125a8384a896a422226684b52141d33066a5a19a2a51d0cd1052845488e91290a8e105484969114bc3344d52112151ca58a589525e3356347c93)
(k 9 14 0x12713112714946ca121c4bc20a6092d49c7308719a13f25e94a620ea2944bd052849307519a12a152484a512112151c9790aa4890820442a8a242334a54a4a10b52a21324a4484a52842848c99a96a8612d18212d2549090512d4457349c4b45091109383349f445731cd330a09114cc25a0a111252a42b9a8e1114cd3f24c25466810a52a42a4894894a42508908669212942429aa7e27a33447452a42a3a5aa194e2c623a4a49a89a92a11d4fccd242a182b48ca8624c24c295434842b48c8a1334a747c27ea492d0a50a93351f09391b4c42968e92123610a93a9228e49c2655511d13298a5a12d24eb382652d5543342149a98298a22a9814a429122622646088e9552252d06084e8c1225670954c5114ccbf09a89aa421412850549c4a43049084a48ea422fd2713d052a424152924e8da921414142366688da0a948a692902a5554fd05484a109a85249a9825f8cd49d1154c4fc142a9a3613616a5392a12a284474890c11424d84a4a10a9a526094e90890890a7e04da52a993f46d0524c2849688e89aa3e27a26a53a5a4a82a460a5225a8e88f8a108921447c9115252a4224223e4b51d0a90a5285293354303052129c2364a8bf24223246c2a5214144a4484a51212368290a14e26c93524252908cd0c10a92928d85654948452529414a114126a0a1335294b412a2fd670cd285114cd07))
(k 7 11 0x48444c4989393a12725244c81129275450629026681268e899a4e8384bc4cd5119a49a2613f4a4e32a5570938990e310294a8a13f4a4cd0d713f2664a507484a109fa0e38c4e87195228a8e8a884c8a113a20e25271952a2a3612924c9984cd071cc29c6b82853341c9f48549))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch106 : ClosedState 0 238 (0x210020c000000000000000000000000000, 0x852e1510108000000000000000000000000) :=
(br 144
(br 84
(br 79
(k 8 14 0x932264093b1e6116948838828739361ce83a7e5d81945384ec6ca3aa886ca7ea28a513b1b28299a1ae1420e34fcd941c41ce713506ba76a29291074144ec739621071ce4d9761ae20e1ae39d3b12713f41d0523c35cab36443c43c9716e1423650738d83049c83abe10a559290b71291c683a0aa4824cd74ec1135155f2764a4e71942dc25e829c61c645889855a0e28e41ce35447b32427a648738ab2528e828635d3b11328641ce74a4252a48479ce8e8475490d74ec7396211349c5b82c48f39c4ec949ae64a8a0a701b4c923cd74ec44c8389311e252539ce9a829d3b08f14e252296478a741ce7414c1)
(br 167
(k 9 14 0x4f462a7611b554a2a3e0c518247860956738a389d8d92dc16e5f8c139c13b2fce70aa97e1166b96e52838ca709308d9ae528538d7315490b714a14e35cc54ec41ca28ab2368f8478ab39cb153414d182a2a3e14e35c71a761b209335c71a765b84fcbb11f1b25f89d893a3e6095617e30423d4d1610c123d3b08f96129a5f85d8b1304ab39d35046cd72fc60824c71a1e4ec21e334a314b50c89a3e5884d53b2925b85b85898a14e2dc43d35304e74a424c558b708f16e1265149494e73894811b5346094e499621264a4e73144c45085b8e34ec6c99a16227e46c4294a2dc2ac528a99460ab46d330b738d3b01ece32dcd90ab14627e22c2acc154c2aca6a667397e82825446cc54ec3048781ae458c154cab06692a71835d3b46d3d12f0839c61c68da7a1ae39d4508f1c618255b0623618c1c69ea7608546c609563dae216118273843d611c69d8609569a84593f23618a5549aac20e7514c14a41562dca106289313138d750930b720e7190a262514ad52418a5f85b9c69d8a28e31530b7514558e34fc17ea99451c645838cb746cd9414c9)
(k 9 15 0x588c90b99623253b0c93647397e156838d7064a3e0b131411e52992335070a520a1ce6486c8e75442ac20e6c99239d532fca30e706c99239cbf04d4bf39d4d11f0bf39d2944c19a0ab1ce479928f8648365272ec5ba261922acd70a299227e46d0505dae69d851529060a8a648608a34d51f09a92947c899ce5f9e60a497e588214414d92fcb70828a4a7627612e829b25f8608a11b2558428a1105364b7324e30365352524748b1331e68d844c83841d054fcd92ec26c365070a70a724c107232a292928d1f2c423aa2929094a7e5d9ce6284a54504ec6c96e13b23e8d962a28a518aa6835d3b0c53651d0b7414cd09497609338ca70a71627988791312935c4a4e32dc47c4150712926a71956226156838a739cc10f31072ac8d8e308b2369486b8a3286276116304ab38c2322b51f11f1b26b9e627647c1dc718ad3657109f8ee1ce4d8a49c694a8a1564a457c236838e31ae55929524236304d71c69d8949ce9e81569d8d935c2ac948a49b239d074741e650c9b1551295246ca0e0f620e5586c8a12dce3414c917419a498a2a3e39c19aaa85f93f0cd0e31e65fa360aea9258982a2a521ae0f32fc252798ab16260a921e650c28c59cf32fc24e5b88d8c12c42fc5d94a6ba7617e3cc24e6b96e6c814a4797e304e74742dc73873a0e0a521438c46cf30e31e647a760e32dcd909991e7397e0e34ec6c99a0a194e2fd3b11d39cc141489)))
(br 79
(br 96
(k 8 13 0x3650704a9352c482858850d07414e729c06c936939071bcd70e71621ce828739920568b14754909da0a8c841d1d20a6c849c9b12d44c44cd73241068990710529ce71cd4505392709335d3b08e92a232a29354b452c8786c90e49c4150730c226a28898c352c186a1a1e276365271051626b89e91d25a3644cd0541cc90a299209353c83a0a14320e8e89a8999268294e04a93520a99a9e0c94f48c8a793d23239a8613550c9990541c1194d5330a994f4d50744cb139c8f14713520a7383653519249c4d4e723c36436450882a86a38142829b29393611d0e74155926a08508539d1d20a41820a4d56739cf329c0a390a8e8c95244d464a5a1474749a8ac94726a829ce839561ce1e6508508a19130e741c6b0839ceae883986a2820e968839ce58a6a14e12650c799ae1610a753d430448b10ea2854341ce741529)
(k 9 16 0x1530b114a9485290a0f3294d9010a738b72949b0a29ce8397614a284294d90d949c15a9684b9423644b4508529b247a860ab2b44a4a10a294a6ca0e20a20a26a142828f2569c66188c8589c608941441c71986129514529052c4a105296224c6b8544c310527e589c69d82251d0c34a42248c83a94514a949629688e86b96e14541c719866c99a20e11e41c20a459ae10712a8293b25a284e32ac25a39c50a0e129156969ae14251c4b90738cb114312d24e8989f92d41cbb0a185092d44c4ecb891d38d4504791320e2e2718ab4b49da6a28641c284e3414ad0e70bb16216282aa60b1414e310714a22635c20a4a9c65b89387393644c39d072ec2764b473a6a2941aea493b414b158412a8e9050e34ec2a69a8e34b4ad1e413641c50c28ea991d4b4d722412d26d4713f25a839c608f29423c4d91320e28e41ce347423c4d90713b23a51c4b90738d052b420a6b827e8ea7623a9490538cb714324e24e10f23aa19ce4d85085ba5a4a51315923a414558414a14a5072ec8515f20a16213635c838e32ac29438c55a8a20e1074fce3414ad28428a4148e95111d4fce34ec22635d531131ae22635d1d51426c838d72ac35c83a5210712a558b111d2b4e34b4cd0e716e41c6b849c9b1aea285b883976408a192720e24e41cc312713f41cbb23c24e4d8414428a112d2555324e6b9560668508f6a395620e12e41d6d2b426a9d84fc5d10a285052dce3364c9))
(br 74
(br 100
(k 9 16 0x5591d1490e34b45244752d1ceb08f2105156529b23342dc2ac2dc6c91b415450b71566682dd05474850a29421c647c739626085d8508e728c1c65b8f20d725ab099a0a330c38cbf1071ce5d85193f1ae559b220a1e646c7196e0e316e9f8364d746cab2141ce588b73041051ce5d8a35142ad1d0f22c266820e5198620a5f8799760bf1c6519272acd9038d0511b3ccb706ba3a2aa4fc8e99a5590a14520a5088f8e72c4c16644f1071132ec6b84d9131aea2828cb70839b25d9021462ec25c47d270c11b28398647858823c4ba0e6186b96e8d841c568b130c25c4d84b9465b9c61761c635d3b25a47c5084d88d95535c5d83e89b38c8513f15a38ccd02945daa24fd27364ab60c3043489d99a1829888c85188f99a364ad0e7305450af84295608f2fcf352423623c9897e38c19a559ae9d84c55328a73a7a13b0f339d6113b23e56873982073a763ccbb1560a324e5595a15a609b29a8558af84fc8d90a55a920b11765f88d94338c10a559ae9d85d8b739d1d0b08ad1452ba42a9208f2625f8519c635d3b0839760d749cab1826ca0a3285d88d87197e2ecb113116238c5d95625a39c2ec9d92d12618a23ce75847912d052a7623a96ac2668414408e32fc3cc518a294a5d8718398f335c38ca30bb49cab3644145d87186b8e34ec46c46ce3414b706c9ae23a25a718d95545d9564282c4bb03a93b38cb73047b)
(k 9 18 0x334142668c15643051908d99a1c641cc30c33cc304e736423c5585686189f8c5186b08ad3654506192206ba7647c96956668314810c51868d8f20618c54ec8f8e72444ec8f99aac8618c5142062aa64085f8c51868d8f20b38771ae798e729e5f8ba83fa366187398a48a9211f1ce1ae559763141dc4b48da0e619b2a694a04598a30c30c5d956ac829ea697e1c620e45883a366181c66187194f2665f8c55353b0ab061a36a6a3e11e2acaa94d14d314e72445342ed3d08951446ca2a3e4b441c6b8a713d20e4648f04394e71926159126538a4919514479ce609620f32942fc568e330c4b47398a3041c66089394b0d729e1aea1a1e9d8a2a3e1e611e2ac9108f1565883c98a08f2c4c139d5912d23e30c39c898e318658861829c8139c5898a1862dc1c69d91f25a588e73051908f23e35c5f8609e60a5314609ce28a2ac10f53c8f0ab28a8f94a619b29a82ac71a8e41c334162719825383ccb717e1266185898a1862dc41c718892c4c15240b71e66094329c0a53cc618f252415646d3d145524892fc14a24cb70c12c42dc609e66b8668609622dc619c69d8588314b7186304790b1182a48aa8c308d96e668589820b746c559ae44a5a08f15648825ab0945204c518273a3a1ae304304a70a28ab1c6ac9421760852045b8a511b2c4bf0568a15441c697a366189f85346b8f230c5b8b146cc55242ec2445b8448478d7244a50bb1330bb3cc719225897e29e1225f8489c6618b085346b8f22c5530588a694a2dd492328d98a11b2dc2fc6b9192c4c14ec0895449f9221164cc7996207929c2321e5612044798a17e2dc08f24c58aa6539827388384fce713628a838204a6aa26b94a2fc2a6a684785d902b091b0bb39cc50e730449c838ab1071c650847907294c336505))
(br 69
(br 100
(k 8 14 0x10f15646c43ce330c38c23e478e330c38cab49c0d910521489085284ab35c7381b262a7e49c739130ab35cb70b112723e38cc30a388fa4e39ca32fc284142718bf51c2944285099a938428a1083294799ae55839c948ab28c8983cc851b26b87989f9474b43ccd926cb70d909b2c450838d3f28e2dc47c50a4e559822784ec8295a11f1053654708527647d271ce518798799b239c36473873a2618a5f94617e44cad2dc28647d470e323e938b70851b2294d72ac650879c62fc3644791f17e27e7195611f1c6618bf1dc4b82ac8f18a1565f8559c611e3153b0c313644c7194228a0bf21460a528fa4e14321e9688793f36449c2144fcd928c4a4c32fc365132dc29449cb70829b2214508428cd11f364a52acd704a4c514f09b49d132dc54c2c51308928cbf39d6d03ccab47c2dd130509272ace30b7023a4490a12d224d9142a98f32acd7049ce32ac49c23e73a2638ca32fc7b)
(k 9 16 0x1e64ec50c2acf31431e69d88ea5a1564291221e1021368d88e95623687a8644c524f3364232408d91132dc1354153b0894b42ac53ca712273873a260894b4e32c4bf0b70e71b255829ce323e39cb1024cab16e94829cb708f0e71b2ba9568e90a0b71ce8c84fc47ce72acd90e7083a36558739492dd29025239c8529cb70e320e50c2fc71907286429568e88c92912d0bf39d5f0938e74a5490bf14e83962a285b8364ad11f1b20f347ce7234ab0e31564744b42fc55a3e15673a0e58a6a0f30bf2ac14e8e96e9d8559b208923253ca70a71565f90739d053044646c8608569b28e841cc14a44a422460844cbf15a6ca3a5b85588e96e79838c8908e9074b529047d074a441d19514b10d90a10a747447d072c44b435cd90d71290f315a44a5a1ae6ca3a5b94a14212625246d4f0ad252a18bf0b735d3b0b73650533446c1ae8d8f24a426a6b9b20a141c41c8f11f0a6a9e2528394202623ca0a4a54f12941c8c9024994e25a44cbf2c41aea184d88794e44c8508794e49843c89926252464cd2c429c589821ae0bf10f35c4b49b205530438932344ec35d4d295450a546cd92dc1263c89da320b14654505893509a90f1e460a0aa790754c126a991f15341d2915309109a90553ca711e4a4899625f83655302c46092954d4f29c0812c4a72fc29a365532528996e7398a15f15643c9391e0ab25293a3e38c30423c838478a3a3e41cd9294334b109ea8647c414e31491b246c414e3060abe94a0e5089e05897e9d829414a94a3683a5a24c49c14a20a47acea184a54520a7194214a24e41cb1058a329a83cd270a51432c460a0e94a3e0c12ac5089a94309747c8394a6cada15a2946289388fa0e47841ca5107414ab0a523a17e82a36143414e3244c3))
(br 98
(k 8 13 0x3650710525a5099212d12917e41ca1a7e284bb0b08f228a8c8a2a3a0f25850503c97625a42a52539ce23629a39c9119a20a39c2763b89da0a13b4d44ed1d053176829ceb088d89d8a14154d1e453466a521052ec23cc3364a50bf22617509794a968f25d89d87390f1454b5290949366482fc7394e8e90a2526685086b94a2e212e2ec43c73087aa646c9fa9ea6814aa78cd46d0526cd92dc2523255308d0a71424b425a414a739d531e42fc14d1e41e4d754c29c8e8a49194151b24c2328da3e26a414e72441074b529334b1)
(k 9 17 0x129414588508a79131e64283f84d90a6c94a0828f212220a3caa25283c9620e71ae41d05041d05044a0a6bac21071ae8290a13647c838d7534a5364bb051a764b441449d3b25a47814e82a929891f0a72dc20aa491302668d90a82a9e13f5348e82b53312f11279a0a11b4cc518f34ec4d48ea5a1e673ace13f266828f30ab0ab4cc518f34ec41c79a5a25a7391e133236a687990a2361569988d9e69d9ae1ce2525349a9e68f94a14a15a4fc3cc71a368284145da7e08c92282a369d844a5a0a528a79a3e22625a414f317626a2662764fcf34149139cb12fc2c420e58a8a23211f1e48c9222760f28f851a5a58a6a12d28c25a9497e12d14d47cbf1422b47911d27647c9111d047a6ab08478146a291b1dd1f12d41d4d364a530c4744ec27e94a3e1ae30cd905f94d4a52d1072261361b283a8635d1d2942a24fd5903ccbf27e21e8da3e0bf214a6a5a9485b85ba3a1ae30ca53654504fc949562362dcd70a30a893f38cab079ace35ca52fd3b05f83ccd7294b7365053344b446c38c668ad4b42dc5d4ad474850558f35442dc55a360b13cd590ab4741ae9d92d1ce1568fa520a336575046ab224e8eac20ca28c23e47465334ad0ad1460e74fc8d91a56411b2fc8d4a42fc56a3a42a8a09b2dc17e73946047ac23c9620ab47c47496861a3e5195a9a85685d94209b20e5d8b706d2ac236429422c441c5b8428a3194ad524146b0838c8528446cb10a30a316e7185197e56a761762dc23c6b95609f96e2ec85284d9414c9))))))
(br 84
(br 154
(br 108
(k 8 14 0x49d1310505ba2626cf30d720452c9391e11e1ce8f8a89ae559760e321c4cc8f91d35c35c38d2f49c16a998939461324151311909949ce32dc49c8f88c91323e46823c8fa8a2ad1d04cc8f46493a0a7397e04c88f28c1025297679850c8fa7e16a5f9ce6284144b8e74643cc9785582b4f325ea294625e5fa3e27e2fc4c849c97a8a828478bb16e79a2612a4bc3cd131530ab20c8997e6b820a3b88792e8c92738c25ea288e89888135c7184c8f344d510bf13b4648990f22c38c8e89382fd2716e4c8f344d3f5941e638c3cd3f0bf20a4ea4e05295651839ca33cd1f09d0b71ae558518519e64154546409724e5f8b741449c738b73cd1353c4bc23c7194624e4650527cc9)
(br 96
(k 8 14 0x53d4b23a1072ac948e314b26638c9d0999735842acb994b54c3245b84795671aea9390f10f0b10c92fc558588558bb2fd730ab1e6a5871a1e93a8a21e41438c6b9071b441d5d1055144a44fce30bf1922c48288d515190ab4742fc1e64e9ae13a156a9a0e38c20e998f35742fc71855a0ea2838d2729643c828a7907574415454a432455945474694ec35c6286b8838de1074ed4b21e20e35cc923c2dc1ae948a2a32ab93a2ac2ac27e8c8a72dce324c44c25244cbf32424e46545252798464870bf41c939568f82c45fa760bf324f305fa264650511320a2c42c48294e0832345882c53b32444c93a0a5f91e0bf49c2fc2fd4547c325192744648f91d08c91e5888ca0a2624648e91f2fcab10723e4c444c83a0a11f17e44d2757416e2fd13143415454a4e7)
(k 9 14 0x8faa227423c47d6308792647ca293a58859d1d23244c44c5d844d7324c55a660bb156999131e69384bc9343cb7043c938e32dc79aa22664bc475530a793a938978359311ae5b8f31dd450b127e41c3cc83a5216e0bb2ad070f320e8eaa22325347981ecab1332c5075153b11310710749c5195609f91a28c13f504995449da8a79a3e13120a232588232a7a6649d6114f5344c44695aae8a993b1532ac54d05082a4e89855a3a47d510f307141c4a48ca9a2264ec4cc89a0e478939134c424e438ab0a753428c235512767990747d4539cbf04a458427ea7a529d849c9fa528faba1270a717e44d2911f23c8b11f2329fa8a58820a94847c8f0bf27420a2fd3b4a49957428c4fc4585f93a4c85f89d0bb0d72fc8128e52a8a79816a44c5f90225282824e4597e58aba13b20e438b113f13a254bb0838a72044ec7994a1165897ea29ce628a593d20a27a4149892617e35c4fce313f41d3b1ce20a1c613a83a7629e2fce749c41c6b89f9c60a33154f14f13f41c6b8e324c3cce74644a43cc94a4e0b117e4e85fa5287a3e0f31534152723a23a1ae26479a4ea4827d071c60a341d1d4ec2a638d130ab4749313b1e67381323ccbf27455a3ea8862879a9e12f3ccd7119252414e3093ac220a5683cd610f32b413aa591921e4c88ca0a3ba920f32fc17e3b9ae09d27e8c9c69d88c89b082a520ab4fd1938c25c25cb744c254274b12266b92625e24e79897a9e15621e464a30f32fc990f30979e65f95a8f850cb08ad44c47c5fa764a423e5188f97e24e17e2dd4f0bf5bd133cce7514c9)))
(br 159
(br 100
(k 8 15 0x94a0a47882a260834a4e311311947c38c6c894a3e419462265d82fd1f1c6a3855d130949067184a4a79360f351494a3e041a8a4c8989e641513105232296949c65189491f1451313cd132ec4a44a54f22647c4a4e30a2a3a47c97ace5f8ee082a8a4a54f17e47ca98414831561b253c9b03ba924ec2ac5d9b25f91f28c1761365591e2522ec55a3e7986c836545264514f30a29423650544c252a586c8ae9311b2479562763640d22948f18c4ec4c4d92acbf38d270f30a1119365050214a31e6a4879a76105156519b25f8464949260771b25197e2ace32dc3145048fa324a446c47c6c94aaa894a7a09da668c80ab38c9f57466a528284d8bb1532525189d91f2ac54c3352917610623e51956bd85592927d1d41c4c48c91d0f304ca825f91909b17e8e91f5140f32fd1f1414649d09e90a11d2fcc505893d50d454a4e7)
(k 9 17 0x14247c47c8991aa08a511f073a3e41ca32268e88c873a0e16e89a0a0bb1c6558b39e60e349c9491d2625b88d9511c62521c652871a8e5587196208728e8d9293cc4a42ac9490a4cc46c949e6099252262828ee7196ea48949050e351c28a4150728e38cb11e628a4748288d91d55428c7191e5284a44c882a3a5188d88d905474519e620a264e32dd3b163052a0e518515072265885288728e79a3e08fa8241447d1d51c02ad3323446c89932a2856a62a085191347438c8c87191351415699913475052dcd90364ab4749485055323aaa88e9294c414a23a4a56320c14a5592928c29aa29293cd1f39cbf11b23228a4c84654d11f29aa29621e639c5b8498bf0b75342dd3d21438c2d62dd5d0e323e8d97e1ce1c65ba7a1c697a8a9488d8ab0798e716e5fa5228e20e8d879abe39c2c51951416e8d92a8e847841c539269d84985f90751cab09393644c5f9e617e5b8515190bf4742fc2849316e949ce8298229217e9d8d9094a3e094a9e14b4ed0723e4994e1334ec8f97e5882948f11f4a444c52976043a3647d670a54ecbf3cc47c8e8414934a44a48e8a5094a0e8297623a08fa82a290523a4088f9192749497e7398a17e0e30a78e324ca74ec29d1f2c438c1423649b23e2fc870bf0bf47c71a4e1421454a48ea3e839560498529b28991f51494849c9b12744c9f09b2ac2522ad1f2fcf306ca2609496728c79a3a28214644d1d0ab14644d05364bf2dccd))
(br 100
(k 9 15 0x1ae41c8f88393106ba0e8e841d1d49c5152954c14520a878478c549cbf11d28a8f84151d12949d0728c25e4644bd29514829e612f24e25e94a8a25246d0538c1e65d8aa91d12f514a308d8a594549d5312f2364188f845a4e51825e8fa8a16e8d9e65f81829da3a2524ec4a4bf46c4752741c17e3188312612f5149384f5531068d9562aa514f335c46c304a2a5208f0771ecbf0bf2dc27460956939c6bd89491f1294742768e92925e0a317e7992f47d450a28e34bc94a1e25e13123a5faa611d14a2a6988c52fc8f9460ab35cf314514a25e989c693847c9724e0e31e64b871a4e5f81ec4bc9312e2fce32dc4a49e92f14a27a8e82fd2725ec185fa826ba36b2821e45838d273042fd1b4c42142fcc54a43cc8f8b38b117e8d849cf34bc8c8a588d8c14bd295142fc46ce30718ab49c8d88d8c14a48f1452842945148d90a304d74f4464099275454a425c4cd070509c65ba3682a9e08293a13aa2839c6ba8a60a5204e8c14a54504794320e99a0a8c841d5118213d35d4547428c106a79361295550709492f20c252418ab4ccd749c9f)
(k 9 16 0x9d2364a424e8d9e611b50c254f322c49897a1e0a14f49788e92a5589495113a14a24e8e9292dc26c4787911f58c4e96212705a8a55454b14b107544a34740b71ce40a3223a83a0a6c97625210610e25ce346c47459c83a36478428a09321322041ae8da8a94821447c6ba8a408a891b51d1d08da8e2662668da0e8286b95111f27435c4186ba668d94a558999290f254459c26cd728e8d8a88a38d746cab08923a4a4a53cc2663cc71a360e31e6a2820a8daa625246c939c623679af624e1c649c8f14520a988d753c691312520a094d5a51b3cd1f2c423623694844956998949463cc25225e82a36252939c62524cc7984bd1b12949ce31ac11b504991272365892923a21e82a620ab4cc799ae5b894813b41ca31673cd4b47416223a408a894a47894a62938294a31e68f9ce5f847447494a8a093aa65f91f08c91f29c6b926bd84a55d024d1b29d051295154f1451454749489491d46cb52c44cc9389391e0a724e8ea8a08b5152912f10510520ca708714e35ca3847ca71ae588a52fd1b3cc4742c482a5223a29482976252252a288ca662669397e7398a21e46416e428c50738b72fc3cc5ba5e1429ea8a17e0bf5748518a17e16e97a8a4ca5228a17e3cc5ba3618a515290a5a521e649c39c55a9616e5f85f9074f5450e731469049a961e6594bf2651d11d11f05f8954f51b14f23254c9394b1274bc23c6ba7a94849d1b12a8ea8a11d0930933cd7b0931e6a794e23a23e39c79af611623d4f2fcc52c4c1))))
(br 154
(br 79
(k 9 15 0x2264a48c89908ca5a58844c772221294b4b11325a8829b21365d88c95704ea223652712d1193640ad232aba5a2326c91ea1846493826494a4e8893a0995149496a28a2869485193296a0e15a2321328893a097a5a3b8992d425e8c82952d444879b2719860bb25441c898898a338cad094a0e35c2b44a9c6588475430bb1622b48f11354c50c2c5072269485b8529112c4569c63c89485ba0a24c41c0bb4150749d3b14312941ce7099962176838e34440bb41c6b8e749c39d131131131f452a22a8871844cd71132ec44cad1dc22656926286252899cea284648f056a8a4fc97856a4e8983b91935c24e4eca3088a76589131134a5070839622dc558ad083a762ad1138d2d2740ab20a93882a3215a46473a8647855898a9e50c9b10512a2dcd704a95623a568b738cd93242b415a4654525296821d193640c94649d11d2ace715704ccb14446ca4e21e2521628ca667389d843cad1454652d14b23a4642b48ca5aab856846957464d9082a9e0d92b51d1334644650f39d4323c23c49d310888d949c2225b879879a221e66ca4e98a9e21e14716e11e8796296816e8c91d234d950c9b05d9112ac4744cd1939c2b48884153339c8308288c9ce4792614915344527055a3a464e73cc4644448cace08ca667391e12754c444939e698a9e27616e2c479a5a08e95a4188e9e673a865382dc32494a4e9684a52716e888ac8569921054cd1902c4569054cc8f53c15a47a4e73a2614547423c9489d058956ba858a8a938648a2a324a414b23d27145474694ec232a2889a5225293a5a28a4a44e8378832964792623232455852c8f54c44d294442b23251308991e2ad1d08293a1054ccab09511320a46a8a8c841444c82a664b48f4a4e741c4ec5248c9294b4226465672764984648f252888444953241b244d4513a4a4b706ca8a1b24e8a593d20a53c445274a4f335cc1)
(br 108
(k 8 13 0x11318a1272864784392747c222a79ae03088d20c51a3e12227e98a222aa23c6b871a5e048aba4ea229397e55814a5198a14b44c47c8994a12747cab2ecf304151914326c29455a3e5d85a823cad2345597e73823c13a38c7527622647cf32b4a3093ab24c444c9d905132a28e308991f1c6318e72b4bf0739e60f31dc41479a4e1e673946161514a52ec12e51851a3227e4b44b4a52628885f8e327e17e38d2d16115a2628893a17e5da4e559921052aa9382ac244a291e8ca8624e2225a82224ea4e5597e13a2ac2ac528b3877232398544a5176a7811e969325aa8a8f893896927294264b538cc3)
(k 9 14 0x558e72fc11d1dc8f95a6188f87396223e22647c629ce4883149323e12247c629ce12288a3220a3cc9d8799ce46421e49cad47c10624e83a3e1f498a2264839cbf048a22618204bb1132dc2dcad11323e498ac9ce24e47c2dc5d8fa88992a8830c73a920c32b41e639cc51dc51a3224e24ea49192c424c7385184ec799051dc73a4eb089d91f11f1ce3288c91f55cad325452741868888885b8f318617e73ab215a44439c2ac71986a88618e715aa2a920ad1c661a32408738a2a92464b114516238c2baa985ba8a628d7111077514719864c96a127474314a508e9867184e8a28e32d5490b71ce14527413b1dc5195a38cb530c514c54640bb2ac4e8b549c8c9620bf20e24e28d4530c62816e628d703b91e61a8a5a9321530bf1562ed270931ce51a8a27623c1469d9c61622ec719568e88e88f0ad14326c2ed1317ea98568b738c7916128a20e584569111cc9d3252d0a7083a3229246464a5a0bb30d1f51421c28644c872ec35cbf0bb3248f061a321862c464a5a7188992d192232234618f30d73254510f1763246191e23e46420e35c5baae6493a0994744fd191190a3a5ab996e23a12f2dd1930ce324c2c42645b8f3192a988c85f91f0b71f4575313249d0538b71f44b51d38d11088a9213d50c79a3223e4644448291e498a4888a3258846441cb114ea28828b10b146441cc9274bb05a8b123c4646493a5f81e68c8bf03a8f332513274b739cc1)))
(k 9 15 0xf31361ce8382ae949e6252738828939432c48f0930988a116e949e616e1e693a9e2ae0de3ccb750c9b08e9275141ce2ad1d22299849c94aa611120a8ca66a78474e702ace747439d2956439cb750ca711111121c474948ac9292849da0a12926696899a2224cb10889054642ad1d0a2ab22229e8a1824d59285054a4e741c14224cf316e0f3296a9a228998215724e47816e39d432ec9b059c508b7414bb44c41451cab06f2dce3143082a4e0bb4152941c7184ec498e72224a8a5097a3282aa228638c89a8a4e8156a295716e16e73a860a55042b42ec775141162ed5f55c2c45da4e1325ba260afa264ecbb04a8a3214ab25283883827aafa0e898a384ea0e5885189d9291bcb708528e0a3215072ace34b439c55c9391e12624ea784a48296ea193610a2541568e89d8ac94294a0a8388e92d088a3a23a9692a11955c2dc8ea5aa28aba0a8998224e29e4d84149b14520a8ca8617654d0708296e20e2ac414b7474e3364c9060a524b46c8949530304834a4f30a98888559b279a4ea782952d1b21293cd5712d1b25ba864d820c2224195699894888aa608ca2255a66a784f4a125aa194e29616a3b95705884e9929691149c4b48896e89814520a9494214d23a465450a54a52d129444b108eaa64a4c911d2524ec508205291929684a55326688956838364ab11d28e09e8a32152d41c2be83855898a8e25a83a3a56992051482a0e9494220e4642b4a69074753b14b15651c0e652c9329c14a3482d529285074b4b138ccd))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch128 : ClosedState 0 238 (0x12000a0c000000000000000000000000000, 0x811e1510100000000000000000000000000) :=
(br 108
(br 100
(k 8 13 0x9aa764e825c83a7671883a525884bd29096898a8e1dc83a961474952f38cbd04f97a236589ae071a8e13a26a7192e41cb12fc44c41c8f0979132944bc5891355c83a525d824a818e34bc4bc555210bf24292840c9692a1231c69697e9889182552138d1f51c14a9084d9352c420697881a6224226281a6a1c64c52d254970988b125e8d853ca390624c91a426b95609d2fc236908e623625c558b12424989484bc7d0ab2fd5513f23a8c8978b109913a5fa6225e2fd2548c13a8c93109b1e426c464928fa13646d314bc26cb104daaa495210971565f9c61251254b49a93a26248496a5213626a9084b89d4b4e344cb7)
(br 94
(k 9 15 0x58a1e2624ed0305a8b925e89a5a12f4a41ae9190326241cb910724640c4b48395312d12d14f4c56320c4c4a3a4640d4b43452c4c52f10f10f10625a8690eb3849496a9614b4952f55c1729884c54b43408352d3125e4284bd0321e48a8e13b07f52d2d41ce327c4bc13e488b511f12a2e42442e44a93e71a5e0a78e3244b92c547027c954b49710310d4fc8f8e30c11c6a584b460ace24a4751f12d4348909111b1c68f89693f4349521c254589231634bc16a4a92f4b453c9788f90e8d9ae558448e3055a4613e71a9612613e29e6ba460ab51c2463c93e71a5e13f47448c529ae8996e08112d43425a6b95623e28e55851c83a5a4c50d52c9504b4d72ad2f05592a58826a4b48125252a265d89689689f0b720e5da5223a27e3b898a9e13f28e96a0e8689684bc9f57c2444a49892d0a3aea41d2527d4b38c4b4295251134a44fc4fca3ac2206a7852d2d41d0d14f09889f9474356121cab092840d674c459d0d13147c8708193e13147c818a5a5a43a8e14b4b50738c830ab21a102434718ee0ab4bc98886a5a4b851d0d1c68392a1232dc8383b89721a0ee25d351314549108aa9e25e4c4e320e4f972518868868558e345531131226435350b912a21a4b84b82e5752dc4a50728c12d434b5156418718b11722ac9155425a55855aa6099434244ab48c41ca304895628c969c6a389291304fc914c4ab23622a46c919252267184d51b0ab14720e2dca34fd0d47448c418e343cbf)
(k 9 15 0x12523e2d54712135c1c622a2ec4f8e328c1c64d52f22a47c86a42a382d49f25c246909ae5c840c2e44d9c6a385d9250e347c86a420b523c9191f13123e26a8ca7e11f21a4948911e4889289b0834649f090a3e43447c8692538c38c38d1f21a44886936a390e6082455518218245455460a4a27e13a2552d22a9882e4a311d122918609c62a613f535231c62b848d4d18243a1aa397e0aa9354c4e311529a51824271aaa09128c818e34d455498a2a5588a85190313538c9f21e4b89091541c22a3c89188aa064f84b9566b846cb520609d4648392311940c9f1566082e54715308f1564991335c27e9092941cbb022c454ab10f4c5231312422ace351c4749190315526a71887a3213a38c8ea26438898e30e347426271a1e4b88e88ea268397e5889089792112915651a4a44c28c898ab09b08ea7e51913434b504da525884e89092d0ab4942ec2ed2d4348912113e2522268697643c9b3044d48683cada236274719622d421a51886a2638c9905a8869325184e8a308b13a304ab48c182558a338d470e32261234fd0d11b1c65888d828d3f434b547408b2752343cbf08b08b2944344594621a4e844c6d12d4349b071a4213a28c4da6224624651a1aa381294352122a9189a8a59231d44b48ca9a4a4a3025d354848a88aa6212d4d51938c9f12909da4239898a46879721622364bc7310f087a525892629e1722c490a8e121236a7a5e9189792314a4851335cb7)))
(br 96
(br 106
(k 9 16 0x869122753f09f92f224bd0a10508ab13aa593f21c839860892322f455a7a0e311e26286a960b54645e88ca1a9f90e5384f446c9f90322423ce321c485070a12ae0ab4f44948912f262484e321c8398613f1cc21c484ab20c4844f51b38ca70558a74f44850709ea3e4bc929126384fc4e90608f4950310338c0e32845590e41cc304fc8720c4948d9c648c21a438418e31624791b08323e48d3f2aca706194214e26c23cc352c9184492f0894f4ab31d6324414f48427e4b48690eb190627e48420c4844352d1ed5f17a91892843a5a10e4ed2138c12129c5ea46050a423d8a704354b21c9b38cb701ec5e94e9184da0663858c8313d48c21ce30e312f1631c643906969210b3a7a4350309117a27a5395313d48c4f5034fcab09d1070339072f48309292d2f4838e321ca112f0bd21c90841d3f244ab30d470969c62428384d86191341cc712f09fa5e48458a8e050a9e90a0e23e4bc4d890942639561131122549d1132842264e81c6a4a969493613622438d212acb7324147296438a7a422421ec438bd4f48313d48c17a4a53505c91959c478b893517a98a7a7182629ea465b821c5b93a089494a130d0f113039913224a118e0834b44b50325e1068d93621e26c39846d3d14f28e909062422ba48412a3dabe4a4224bd4f52329cd7)
(br 100
(k 8 13 0x55a629789897e24241c4bd1905b9c64fc2ad034c41191c698a5e13a2acbf594750c716e16e2625585b8d69785091f20e11214294a929084e87196e2ce2423e9312acbf21447c9d88f9194bc23e9da4211b35c274c74c495022471922274ab04c4bf2742ce47c8911e2625f9563a88f831cab46c27c55a4212111e1c68f956488ae84fcc70ab21e71aea9890a21e4842744f84e91b1c65892211b575312553d05f93a20e5084652f242131274bf2ac27c5589d1291c644c575191f438cb2a624284648998e1427182265b9c63e88d826cb717a63a624aa5a08f93120e44c5f93a5d82545f93a2521c64c9365b88385d88397e3a93b2520c359c4ed311311369484d9c6a796212226c908839620831c6b38838fa2069897e5582c48f09511e4e8ab1134a49f4d410f4a4b7096a262ec9d13b17a4a49f09b20e4bc31d21063a4228283a2650831c91071a8e53c9da421034c4bf2ad25)
(br 97
(k 8 15 0x1c6a592f04c89f942868ab13a38c8720e09d2e4494a106391238c9a881a4a5582f48904490e08921c5598e4e96a0b793a11e5584491943447c929c64385a8a10b523c5598e13d2324390708c93a52c918ab31d3f02849d15608952d0d21c246478ab31d0358c910e308927449420e439214347194216212a284870428b524a448a11212e4ab24410e1129095612d25425a4948952c2ad2143412a5084392d125484ab38c8351c06b2dc9d0872ac262a38b72e455c1acb74a413159c8716e51d0d12325e4a412aa3844947232a5a1a9682248716e41c435474844bcab84d4b91214354740c9f09f1561252ac2ac4f9720ab4850d51c2844a96e13d4b42ac2ad3f485072ec2624ec8713123224ab793a13547c26a4589f51c13a4f96e5c89d95708b0b91424f96e9484c49694208f4d4b138d0f)
(br 94
(k 7 13 0x4a87194225221a5097613211238ca12dc35c48c4c496a2694881821c8390648c81a9625a89a1a4f82ec7189f20c50842847d3d21a5a81f44890e929124a4ab11f07952425a4956712511b2529e9aec0852c24646d491124a53d21423e46d3d13d0f22ed2d254236a48418b11c64c9294d56d086841d0d252a590625291835d0d40c0794b54712543ce31f425440cb11294f420624a96a8e1471329a92543ce34c4a7)
(k 9 16 0x4e84792f0b54fd6711f08f24647c4d44f49891f2325a8449194353f21ca71311252fc4344d90718c10640c7190e47814e41c6396a9e881a6a9f88f82064da5e638448a709d10d23616a9f94e41829d3d12324a4484793f46503092a067190eb192212d54c4bc0814b5312fc90a4640c11217e5ca5a2628192138c24a9084b52f12d13123e9f90eb18979211312fc21c5fade91890a0629247c989232062fc90a1a25e21c4349897e10d2252d043a624bd0314f2b2909c6418a988308348c434929c624624a71a420e34bc4bcb526a8189793d2a60bf4349ea4640d3f24547096a62096a4640d474bc21a818a720e9084844a54b25e4189485a94e106a3a462be4bc4c486a8e8190e4f848454cbf51c23e20d2104354b27e4197e53814f2149a92520d2110d2fd072ec47c38d310e323e44835d3126440c71a3226238c4c4790d723e4c49906ba061ae918e34654d0539c62240bf43ce34653d11b22647c23e71a4246498838c99081a628ca9a1121c68ca7a4a82aca70ab51c4c44c50327c46cd7055a461190a740c9f11b35c48c26d0343d315341492444f95621e1366ba369e96a15622614e8193e2ec54c818484bf38d4715313140c53c53d3108714f14722ca72fce343c09b43d5322640cd74d4b112509515629c4349b2ec1363ea1e35c4bc908bb0a9a366b8e614b13f2fc90a1a0c71729e854d2d4c41535652d494750869291ac2e497a5a21a9093e24a0a72e53d02e54729e5fa628784bc7313d28e10d25290a9e3d9ae91855c274868b92523d855d2926d4b24609893a43494a965d8919ae89829a9293614e26d2d09d8f29080b92753124a968284794847538cb7)))))
(br 138
(br 141
(k 7 10 0x1722c4638538989422c4284b92f55504192329c5889798e0b925c20c918e32fc48c9798e5e82c497a622629e9aa4889e8bf1aa2f44f42f45fa62589234741562dc94a9e04b8b93545e8b70b92ad634bc17a2ac5ba7a16e2ad2f48cd7)
(br 145
(k 7 12 0x15617205194e5c9625e80bd51c5b972aa97e0912e4909aea08554c30d50ab14627cb951c2aa3a84c8bd27cb70b70b71565c9ae9782846b85faaaa384f8d705454f2dc6ba1e94a9206a96a2f52f0bd0b718e28e61ab20c70ab30d594bca149416a6a8718559121aea497a02f4a7354d72c427c17a53a1e21e47861853cab48421e58c818ab2344f8639225eaaa0d508191a5e94e0912f49f1512acd72e53d)
(k 9 14 0x9098638c17290a7a0912f414614e5f97a5c816e58a5216248438cbf2e435438c9907197e5caf23e814e718719725eace1726ba6a0b935416e5e8d558c17e9498617e30c5ea0609a94e5e9c6988484c308e95f4c4b11250994c4bd05f97aa98878b113114213d21e2fd3121c10f2fd31264c3274037926589760a34c44b4989322625897e07d1224944f51d262a497a0995542744c84a8bf2c53112d24241ca130cab0988a12ac5e85085596e12a4f4bd24c5545093117a8184a8909426198e1862b24f4b517a05a936a495912520e969421ae4d42d45ea62589aa054d4f43cbf2ce2066b86b9530b70afa1e6a858cab13d43c5f97a51815645a8207f2f50f30c27a5e8ab09e97a87a0698830c5e97e15635428c28c9f2f53d05e94630d074b427a6a823450a826181ae9e9aa2ad03484b951c2dc588558555514a42dce303a8b128c51d030b738cb92f4172ab8508ab172a385d8bf2dcc30c30b926ab19473543545e8224ab0b526a6a855972b19ae18618e38cbd0b517a35cd506b956354b10bd0bd27c5d813e4b8ab2f4a3ace0c718613e71b0a40c28c40c910c320638ca793e5eaaa13e2acd72e53d031cb530c2d25a9aa0e31e4bd06a8d72dc2acc317a2ec489290c70d72dc2d45b9aa0a38c7224ab30d59285250a398618e818509c628e4a42f4e31e42f42ac6a96226438c2c46186b97a3c972ba840c6193d5542e4b4a8e4e8618a78992f44e851cc31ae558264bd38c564d50d50ab35c35c2c41e4a3186a782ac9f12e15648a7a38cbd2e5634c52f)))
(br 144
(br 100
(k 9 15 0x14b17608931c618bb29441c6b96209fa0e1426397620e26a4f97212a284b75c41366385884d9725f844cb90931552968998e5d82846d1131c626c58aea5b8ea0d535c0a527cd7023ca548c8198e5c86384b8819365c97e089972838c72ed5f0b717605098e5d8b724c28e2dcb91aa23e284c730c16230cd512531d03027d4712e5882e53d0971e4b738d3b0b714225a5c82eca10a4ada1f4b10a112e0639c64d87193e3c84d8a494242972aa85b827c6d20e5c8839629a835cb107196e30cb935411e22c3c88530c5449f92d2ec4b889889a3e639070971132e4d72952907d2a24b418e3a8d508b25a929420ea4d41f4509aa588458bb12e41c6b88f8d723a4944d8a117e6394a09494214209738cb92c55526a1626a823a9e9ae1c64b8839764a8da0fe1425b89691b31c28e4bc8314f48cd713f0e329e9787192e25a1869fa0e052912418a7a466b847c6b912107294a131c5d12d23a27628e46c246af9554fd1d4f4950818e359c20e31ca5172aa97e428aa8a39071f424c919ae11e47c254589ae0b135c18e41ca11724d42fc7186ba9e97aaa14247c838d708931c2fd5d2945554438c40c71a9215c47cc709335c8b08e93d48c47cc706398683a7e1262466384192335d1b244ab)
(k 9 15 0x8924c4bc14648d4720ea490d2fc23e24c4f523206538aa90d2065f847c868869ae498868a39ae91903224c710d18e08f23e63a761121125f8a8a5e13f5250700fe8f90d51c4351d224c72acc31231231232064a9560ab126529866a848c899ae25225a5597608f90d2942ed2522440c9b20e1765b84348192351c20e5592235cd531c3543b825e4fd551dc3554f06394a3552924c23c86852a5251c4a4b702aca5524c72ec25a28e8694a14151c505511414b5252241224384f96e718354718ab2829682455528e1565da7e83986508276a389493d43c6b89da3a6a8559132ec2aa4588d8292aaa8e559220bb4a5130ab40c23a4b84a8524ab5549138cbf05094a4749a88391e23a2922444aa8e26a0914744aa7e8395620e43d2902ad4147451d0f0871562549138cc32c41169194717615548c554e30e329c839221761c68787182aca72260a72ace35549a92258821aa791b136428918e351c14691a1e5b826d5531c47c1d48d92d07521a2a246d552452314715f0ab5549122614a29e9aa065888d8538ab48c8996e6b8156468fe13e7185b96225229a4a4a31072ac850a38b720e518ab0bb1c628e9e90727d3505ba1e28e31c8385590a5d94a61827e26c852dc0e346c8529c29c8189e92d38c29ca351c24653825cb118612e38cab4bc29e41d511472c53510713f20e4785390759c8f82ac9714eaa881a8e9e853a1a4881c694a6a47c2523b8971862aa5b84592d2362369489d92253a7a87847cab09692929c4f4489569191313b40cd7354b9))
(br 150
(br 100
(k 9 13 0x17a30c2dc9718e4f41728ca5e28e35c41c4489d9c64b84498e0e325c4c4c72dc2acbb2544a46381c69a93e31cb905c9291c64b84c8a131cb7176898948e309508f2524f97624a3544ec9504948925cbd0c72624c96e1aa26c11341d3527cb9044a7618e41d291291f42e45f8b20d51c6838b382ed13276aaa7a4a831d3f2a24a40e35555125283a6a1c612e20c7197e1074a4bb12509359c2a22469e92aaa98e5e81266397a6b94a3c82f5751aa4644fd6510722418e5c826ce32dc5c429438c9f2f4791651124aa9616e2ac0e327cbd4c41ae5e835cbd1e4a50839360e331c5d8bd294559729e859c2f5550bd35ca505e94a5c85e8c704f97a0c72f4a538d2509718e35c5b8bb0e32e5194bc0c311940c918bd2e4990b926c1c6b395524a41c236418e32f4a5092a4638c38d2f0e32dc4fca58c341c4c455498a462628198e5597e08f54c264c717206b94a6397a02944d972aa8d74bc1aeafaa69e82ec5bae217e2ed5f15f4a42944f97a04d96e5c8c72654b10708f1725d829648c5f9325c8d52dc41c508a50b71724c8bd31d3f44c850e313546438cb709a93e262918f20852e42aa4c4bb08514a5c8f29e8b893513d5b426a8c97224a3ca5e1674641c6a393f276838639470f69888c88787b4c4b709ea0e46451c9e94b4c4bb2542949a84589b26a11626d5731c60c4bc7b14b55c27e4d4731351192624aaca48c750429352e4992525b8224c72be16e2e4594c71d44d5292ed130a992f1134fc41d3b60c4bc9d871a8eb682e492907232b383e8a5172aa9315941f4891250c716e5b5551474c5232fc9d)
(k 9 18 0x20e21a14720ca7052d0d28e41a0e4e898840cbf4348e8d731c4342a686a8e474878a3822c558a351d0d48c4348ea26136123435471312268e98e22624621a8996a6b96e1474344642fd3105fa8e8690a0bf41c4fca3a1a9a88e827483434a50167464839554fc2fd4720c2749f434b530c4741ae89aa61232fd1b0225134746b98e0bf14abc84a9350d72955105baaa28e988528c22248516a86810f2fc838faaa93510f1ae52a525e846c92894a265b8a88bb1ae13638c4344d8869c6a384a92f06d44cbb2dcc70a390f22441ca709b35c21a448e32dc10326d4711335cc735449454422652a522964bc5e44bd5144c948ee18e2d24a50d1aa04998e52a4a44851ca5a1a09f52d1338c38c44ca541c79089aa22644348991213f296868d541cb52f42546a824c5d8ee13b55ca08bd225250438bb4fc5045ea8e86851d0d38c354718ab0ab56420c5da7e13e2ed3b41cc32844344d413a26c518ab13229d3f434b712309b38c21aaba266384fd0d3540f65f85f95616e5197a25e4341029885184ca468696e24638cc70ab08529c214a32f424638ca70b728cd551c5549a827aa38a5a0e3f89493514a4b8f227623238c9daae09d38c868718f2a38a38890b74652f13b41cc327c11955ca38508a531c27e51a0e61976071a8e518618bd2fc8c891851c5ba7661829d713542240e640c8d8f24b8554a5054d231eca71464297a9ea1e09191b2145a84296e05a94eb89aa0792240a546c7925c25c14a918a3a065390a5ea7a12e2ac8c9234bc14a264850b7044a5e4b97a3551335cb9))
(br 90
(br 168
(k 8 14 0x6a85c98e9ea3e29e0c723caa91f4f52304386393a558448ab2f450a4a17229e464d50c331d2f02eca313d2326186386397689a5e27a1865d82f4bb44d1f027a489862fc538b70b912263aaa0869128fa8e918638bf18620e4f4d50c3246a48294c310d3543545f97a449190bd08c90717e86986061a324389517e44cc72641865582ad3d20e2468c9aa58a3a9f84c8b91061aa2fc4bc9d84997a27a27a979aa6392217e0994d45fa1a17a35458a7a8e825458a6a1492f422448d4935454c919622e53d0d504c92e2ac35455906b1855a46979ae8d85e835d5d17a6a8464d50bd1ae8d9622e428e618a98d54742fc6ba369d86a88e9621862c54911b26430cb94d50f)
(br 174
(k 8 13 0x2ec9531c4341562fc9d1c427463a626182752527a13a21aaca626a85e86a91b4bc30c2369e83b8c7274d517a4385e97ea485f91f2464bc23e46d4921aa0847cc712323e6a82466b9aa8da7a1861634ecd517a43c2926a8618639aa4ea069291209531c31c869868c86b86390d30c6a86390d1aa21a2464bcc70a73553f12f46c30c18e489aa4ea9223e48c46d2f0a4a4647c35d1b5044bd25224a109893a46c2ac6aab20bf27435cab0d735414f48cd746d4904f4d548c27e558d547c3544f50f14127a48cd746c8908793a2ac8da325884c50d09197e13111f24649889434c309b0ea244c74fc262878ab21a31c43420c48a7e40c8797e4e825448d2f1626b8bf46c99)
(k 9 14 0x27ca4827e17e87a924e89f98e618618c735414947c6b90d31c4948688e90d4fc878a530c236a490d35449430c46c6b23e2366ba7a0d746c9290d524bd22427e46cc709f98e434c34641864791b13d26a6a898ab221e47c8d86a91b4bc8188d9aea485585e9aa1ae8d88f93d474890ab0d746c4d46b84d53f474d5464b104c49d30c30cc70c30750c32753143408e96e8697e1562624745ba1a6182ac750bf24423249889474c74fc30c5886193a1869fa060c3274a9a1e12f48c5f85598e1122c4bd46c99055851c9d2064f83b8c72761564ed3f2ec2622624fa8e8798621a15614e9f91b24446cd70294a74d50f354b90d513143443417a5da4a12228e58a6a1863544c889162ba8f22a61220c3284bb31c14e2c53508320e929aa06aa329a85ea6286ac6048986928186a4a4a9786a86aa4a43531021cbf232618a493135421a6193209130c6a89897658a6a4e84c4c308f8ab13111947d0d30c21a618d5284830254c31aa1625ea6209b17e989194d41862f46a89d4c423261a3e869221862f49d86186390d2f4a114d26a58976119107232bc88959c2fd3b08697a1562ce2dc44a1a6184d913089a3e4498e4c820e6195613526c838a4935464d52c51d4fc23235cb109298e262868244c730c4bcd513513b474b11e4354186989221862fc21a61932262464b14753f40c1353542329798e1065f9220894ec588bf21a16298a3a1324c49d89892a4bc26a26a26a475312ad532c4d746d69)))
(br 78
(k 9 15 0xa38a396243c246a387189509790620e518a3a469f91b20648827e91a8e1468796e12213f48d4717613140c718438b748d0f2c4bf0b705d96e28e6a94221a40c5089190325428e918aaa065f8254ab3549131c1464f85d9422c455c4954708f0832ac494509c64385598e4882fd2304597e284830951625d827a2fc8718e98815663a7a8f923135464914fc1255644c831d23063a7692a9224a8c9228185189485ba625f8448e32842324a82dd29294232a7a6a588ab838d1f24aa38478b11232fc872450f30c129464c313138c4c53d16d26297838c971364fc1ec988c746c4c5031192625b88f9311192629f898a1e5d92a1c630c48c8fa8e09b2ac9708d9c62629d89a8919aa9496e58841ca489aa32122928fa2362069792559c20653c918fa20e31ca5123206b68255611235249155448c48d0f2060e3206639229897e64883829d2351c13f48d471252465390724444c48c9a90d2e4a384a4a32468796e1554bc44d2914f4d443ca3a465882844a8918aaa065f9222ec24aa38bb2dcc704f8bb9671424890e05c8d64f96e0439c68fa8e0ab2445d98e13251c10e31d2f23e4889a88c92a294bb05fa8e0bf51c464c7245234fc05c8bf5552f14718e91831d2f4949114727d0312308747c9d88fa6a2ae2765ba5287986119129284750a143c43c28428c7911f14949489244c3075047c892ac9131cd514923247c9d8294bf4a4284a48b3a3247d2f02dc638559225fa462369d8a59134a42ba2554f14f26c30c236a4a460ab53c63a0644cbf0b718e18e8d90338d2f5540a5172aaa5e05c98eaaa461565251f4f417e17e52a7a25240d2f49417e41907071a9e41c7d0c32262c453cbf2945542fc17eaa9564882fd5511e52ac20979762947909f2c453cbf52411b5c49d8588bf4a54911317e4c9072e53532551)
(k 9 15 0x6386a8618e331d3d47c2ee29c23c8f98e9ea4618e30c30cd50ab3244d41c643541224a48719925ea4a0b111f30c5e9c60d528c970c918625c2f44b8c33542fc6188738d770e351c47c17e528448bf23255a462c2464c30871367198e9780b9354a311930c2e463a2697821c6398644d1f0649762fc2f4a308f54c2ac8c820ca5162232524639568388697e6186485f97a89a3a0b91aa24cbd17e1322f4c30ab17e30c8705fa1a47d470bf29c1862fca509529c17e4f51d23e51cab0950529265ea2663a469f88e815538cbd21c2fca71ae9185e85c8c317a6a8e347c2e46a8618bf1aa8ea7617a3240c91aa9ea768e83553d47d3543c0e32945e5350264e32f451c4b8559aa12a2fc2fcbd38cc904b97a17a71972aa838d550c70c938ca526a172156618c7355490a526a354b385e85e972aaa7a9781aa9ea7e1570a52ae63a7a9da3a19225e4f495097a9218e35d3d21a528979471ae27a63aaa25e4f4d548c08917e528d531c156529860ab4bc5f99226a4bc4f4106b1a5e44838c63a5e6497a92a060ab16253814a3548920c4b97a25e64838cb112f1c6b397e1352c42acd504d96208925452491962559920b14f49784a84aa7a4bc589565e9ae04d95697953047cab4f42ad2f24c0ab4f45fa7e1261ae55a5e9181262fca52f4e331d1b))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch148 : ClosedState 0 238 (0x1220020c000000000000000000000000000, 0x811e1d10100000000000000000000000000) :=
(br 113
(k 9 15 0x4d46a85c97a9082f464a6a92817e6492e1353342c426a5ca2a5e94e988668c10b90c105584a97e6492e31d1921a9683252555c2aa17a4fa7a0b9182558bd192928504ab0d925c182334ab13d2f4a74c54f0668c147459d2115706c97a928324d919a305194d42fc4b8a70a74d46484c8d92f53143d4b0bd05299a588355593042ac6a8214a718e0a52aa3c93e5e9721623051d08e97a182a48304ab1352aa3542854f2f4b94843042f52105a4792f40831f4a71aa2acc14b50d052d351654b4cd0428d914925a3656526a438214991725949a99a608204cd0ab05594b14f43ca730427c5584c94e66a6a5880c74d4cd2e46085889a99a559921922e427a5caaa0b110a264a70a589929d353042e426a3c9062c45585549a8f2519b25ea62a3818e4f85e8b11822e5474b42922e5474842c4a4a3a13e17aaa845497324182a582f5674b5474c42444f8aa99213e0d92f45faaa0bf25cc953d250c90c7474325574653b08a97a12d22a5e94219a5885598205ea1e2ac4546693eab94708a93e6397204f8bf364bd0bd0c92fc17a6495505e9928a8aa90e55ace0b1156668c151c2e45f82fd152f4c74c42fc1820bf554879b25e90e11519227cb9087a2a36445452c879b24f97a182324365552ad57052cb927c4ec27cbd324c74952f)
(br 107
(k 9 21 0x48c6684a94f21e13626a2d49f12a6091e24213357c9da2a276538bf1330a51332468aabe12e9d93e5c8908890a10a114e6084cc5cd232ae51d79224c704b8554528f24f85281623f95514a3c93e2b6116a994e0a525cc751c87a5a09f48c9d85f84589127c4cc9753c2942aa106528f24f8554918f20791ec4f9162769694e27663a8e0f2224588bf07b29d0f48414711a28e3d9624b8a390f09092351c7b29c4ecab8919211414d54703ca42a793e8a9725e82c48f03ca6613e25c99853a8e909727989684b48e9125e89980f25897a9680f25e9629097226625a12a999824d85a848c9316a6098e6a833448c5f982a987991e0bd4cc324798588bf2f5152e41825885a9152f422a5881e68a96227a14f1e458a2a5e94e09d8bd454b119a1152f53d27cb9027c8a9729e8c931d4708f17a3244542fcc90a717e5e97287a620bd21c6693d13d19a999230bf1b222a4846c9721726489e8cd17e7989e9213554f0538bf2e42e4c91aa48d0f49426a2d427c13e475332d44ec87a6a6091e25a1b29a97204f99a5c99205897e9989285a8d909e93e60a665c9e609689b2d457cc12c4d54644b42a24d49898208951d2d09893e6c92a12d51c294608538a522414aa797215124aa79b299a4225a15129e41a665f85c9aa066982969210c10539822e5210b933416a5e8242a8abe4b4a52fd333cd0d)
(br 95
(k 9 15 0x27452413f4756721c4fca72ac2aa4bcab31c59c4d4908b3a2a5585249d43c25c4e8ab12d242739e65884e8e7022567474799566085e857c9797a25a484e755430c4bc5397a8789985e8999ce43d213ccb90bd18622a364618454b92f55506caaa1568a8973241dc17a2ad150ab304a73cc1923cc8e82ad1d1e643ace15523a5594e9f8274c31152f44546c8c305c9b25eaaa15d22ab38c73252f0b102d4872c48f04386c91525cb108712e618c927425a4b88a84ed153cca72e50f0c911d3643252d182122474b511d1923cd330b522a26a454ab2aa324334609e6a788e8f30cd11d1e66088e9b2558aa84d4cd324334f32e53f39d3109894e13a618bd0a71862f55502f4ab09d1dd670909152e49732414a3b8454b929cf311d1313cc3242ad1d0a715679a6615655419a484b93244ccf353ce70bd0c30b92f5550b90ab2f42acc73252f04e8d91726183ccb93242a24b4448d914e5c97a87a4a14e31c1724b85aa7e6182ad2526a73859c8f18626631c2c457cd910e29d3f2ac0c12ad330429353046ca7e73a3a27e2c425a4d53f39c1362744aa662be9f9561354b424a4d4e7334b909b0952acc73242664b85449d0a7156609ce09d1dc13a304ab29c0832746095673a9e7982745c88f4d425c53a6205891e2745ca62a584784793127429cb94ed0f46453c39d350a718e2f461a660bd364968ae8c30e72e53f12d057499172364e74fd2355416a18e55a6605aa626c92339c1ce5a87388c931264cd18217a2ac739b29fa3a12509d14e98a9e2622644c4b939c2ac4b82746087759c26c2746095653a9e99843821d3159c1729892d39d3f3cd0d)
(br 83
(k 9 17 0x890b514255859d4721e0529424f8b3955142a38294a143d2104b56751c48d0f0a3a462aa28e87a422462c827ca3a46484a153d152e44b48a85a9152c44c85883c8852aa9e80f258a9e0851551e427d2d51c51d0f4f5152e5310811560a7a1e9085544849f1e6a790f454b94941129f844ace043a5a4496a11214153cb94850d0e701cc4393e478bd1e621e29a484ad93e3cce71351352f427ce71e69888784f90f39d2554c1ce90851c8910a17a5a85a9ce8e8a389b27a98873a4a11d4ec2c5334644c423c7384f8e74952113505a91e4642d44641ecb526ab1a624f9471313ccb153cab09893e484020d4b4c54f098a9e878909569e9e61212ac46412d2629f8f34f48301255c44c53520c751312ac4c4f34f44952153c9f39cb909128e47453d211251471414748904f92a4854f2f42b6a38998a5a62a79e68698210d11d21a8c9821222420b54f48aa62435472e423224a48947092942232265310992328693e608182459221154c486a8e2324944949a9154c42848c84c9368693e5ca9e1422ac1152ad4721e1564f97222a47426a454992ac21e8a9352e53109a93e4745ca32588868869421192acb109f1192744944cc9aa325598213124a4349113121aa381d53d1622650f07513226a26692898848483434751322624d49289fa1a55a9e4f9727399a23a26243449a8e24a4741129091d26201d52d3349b435472acc7)
(k 8 14 0xab073a1e12e39cab0ab1251211d42c4f31462ace7364b90ab092a9604c4831d4b94f417292a422324c4950a5a6258cb101d4b94f42e53143c05aa624f962559ce6082c4ab06c9567990f11924a123156928918ab4649f12543d5706aaa2554b182ba1e4b9861e6324354b50989250c94b4e72e44942e486a8e0991b25a8c901e458a62494d912d0f321e98925334b939c9f09115528e2427382c4971ce558558f31250f31462c53139cd92e40989332e5472ac08a9352ac87a62a396209910d3649f13113127cb10409b21dc2624850d162135262869b24f9727399a232142464455312e419a9889892a12a33454d1551c4844c49525cab32424a4bd631923cc48426655a620d54850d51cc153c9b)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch153 : ClosedState 0 238 (0x1600020c000000000000000000000000000, 0x813e1d10100000000000000000000000000) :=
(br 108
(br 115
(k 7 13 0x11d094851a5a8393e13e4748996e028e4099a4d84184d49133451a3e558a39132dc0b52963c921041a9e669360418b533456c9f89288351ca34b50727cb90b905196a8f84949f0519254b4b541cbb13512720e23e54c4848f88328c918919229f841893a269aaaa24e25a26455aa624e24425ab689154ca30b70a32652351c2469f89fa6213f2624c99a1465aa3a08f946558b52ecbf)
(br 97
(k 8 13 0x1564845184d42acbd49c2d45585597a9f82ad3327e27e9392209913a558254b513f2ac8312512a488518468831225597aa38458518ab2f428c21cab49c2ce5a8a30cd17a55a7e8e97e17a14623a668a391d2fc4649394746d3505d88e9325a8a328e08c93a558aa8448bf51cb508c8bf2ac910bf18211216a8c9462322fcab4742325597643852c910bf51c5d82fca31568ea4e9fa3e09692151c9f08e9312424b54714723a939562422fc24e4ca3a27cb738c12a2d42ec38c4193e4385a93217614648438c9527cbd4b427c23a518518cd2d46f09f05e91f24e4a8cd2d48314705e9468e97e9f817ea38bb2d409524a5ea423349f4cd07)
(br 94
(k 9 15 0x4d427e9189a93f13f09fa9e9a92a484832ac2a29a88e85d8554832468e8ee0775554f4fca309689aa7e043a4e9a93f55483131043a4e9a92247421c55c26a3b84a54b246b0a4e5197614627e5d89fa3a5ba2625a041a8e9692a24a2aa254928b54b54b15303e92a495334844b44cc9f2ec1762968f8aaa3a04faa64755548494a7e09f57c27c94a7e09516a4956351d2d28d0709a84381e48351d311351071fd2d52c4b521093a3a27cb705b84392509f20d474c4908474a3aa293820c2549f52c2aa4947d08393e4aa8e969461822a227c9692728c9089691226a12728d2d254ab38c41c8d85d89889a93349c26a51c4c53359d2d27c4cc46c93a6a2ce9689992728e53d312ac9505552327c13e3e8b94b412e4944a95610a14f1e4a892a4949f4cd2104389692e5a84d5272465ba266b84cc8988e8d7264b702047d26241825a3e93120cd70d709892727e4389393335d1d2641ae99898a5a4b96a26a24e10752d2d0a9a0e2dd3f55453c8f90712220c4b454d2738d47089a624844d52711f0838a6aa9312469fa3a51838c4fc8716e08328c4fc9149d550aaada12a988518832e4494aa891a7e48a8e09f94627e4291a29a49428d35204448438aa93f51c4fd272451d11b12313546c9992222cd72acbf)
(k 8 14 0x2551f1ae24e29e4651f09393628e8f84953335d212e427e4189f09a93f20d1f04d89123a1224748152ce311f1c60e351d25484c11470a39272649b08c93e23625a4f93626a4a9ae0ea28e4089f1472328f81064fa9e2a28c9ae5c99a23a11d4fc8709d23a27e48823a9fa6648c718ce24638c8751c18ca993f0929825d8244cd1253051d49c2369a866951236999ae10e14648c71a8e28e54cd722c55443828c991769384289688527e5549d071a5a21490847d234fccd51c22c669ae4a97e1460eaa383349327c266a389084cd473349f0a3121304bb53c27e5189fa4612322d4708b0ab1461dd27055a4628d3f474bf13f04594613f1b49b2e41dc4d84cca59026097606090e08b2fc994fd1d44c4743b89d09a89aa4e8e98271854c9996a1332fcc10b90a3a464cc60a422521231d448d292e4cd27c2e42e4cd2ac48c51d2d11b24643810255a6648ccd17e09a9231cd2744c9935cb7))))
(br 96
(br 121
(k 8 14 0x4c4a58cd17e12150496890889a5a4489fa5224214e16e29c4e97e232224d74cc2fc27ca70a71ae2fd3305ba262fd3f13a9888c88997a96aea29625227c16e9892953c8f84d8b935ccd17eb290a24214e2fc2422fd4935d330539320a75d4bd05f91914f46c9f932b289d4c429c16ea39ae44c2dcbf0bf4652d25414e8d84cd7525a4a894812a5ba9e8ca9613f2ac6b84a4ab094926274b71ae4d99a1ae2dd130a708728e29e47ca72ac4a427e9893a5b8952fd350ab26a26a4cc9692a29e2ce09d4d49493e8ca961721128e89516e5f813e2dd570b74fd2d44cb5)
(br 106
(k 7 12 0x618559c626a8d92716323a1566188392623a53a7e0449ae112465072ec41c719421231222928e91223a8c94e4a817a5590e41c59c41d3f29c26a4c56324413f18e96912262b48b951c26a838989c61355454909889f90e538ab4651d05b93629c8f849c8714e2ac9fa0e5da960d71729685e85c9562ec6b91d5242841074fd1d5242acb954447c838d74a52104a4bb26d13)
(br 97
(k 7 13 0xbb25422c2522ec8e91204a96a8e8bb4653f092a424d40950832d4872253f51c20c5d855a3a93821d3f11e474c747c1569f88ea4e0912328f8232265512d51d2661762928ea4e1324652d2541765582f4892545445d84f8ab51d254844a451cab3350710712214212548466956a38938a392114749cab474e3)
(k 9 16 0x4d89fa0e13f26c49d0752423a5a92522404ea6a09d4d49358c24d1d4fd191c608c90611920c4fab65388c84fd1920463a3e0bb0a8a924651d2044fa0e11d23c9489288f252409c6a5828e172a08ba474892520839765c82e91d2257508393e24e5245ca8e2ed2548413324e494910c61314cc91a7ea384cc9194e14e41cb90a890628e49c51d074cd350b9494bb11926a4951d0a992314938c9fa8e1c64d4225254748b09924612527ea39232442648c923474c72fc4a425222ca702fc83a5a2ca989322e5471470538b94c5652442528384a48308c894a9e41c834cc9194e4f838c8ca628e90a13353c83820d1f1c625253ac60718c620e9f93214e5ca8e4753509f23a14e5c814ea790727d29494cd0c726626648ca709fa465f8136a592131ce3052d4d25249852c931211293352329c2964da264f8998951294842549094e14b26c44892a52899762660991564644aa6624e4fd232fc1124c53f44c46c9082549931c54c638a8a6a939c68e80919324a4cd2264fa662362a6242252668908cd48c9f4cd4f09092609b1264fa662a62424fa46a38918bf05f8f217e899322462fd2949cd72dc13f2a22648329c35c929121122ad0705588e94e9a9c61312d42d53513554438c41cd74b447c71829c48c999aea78539c6a88918e327e11d35d33035d2349d4906ba8e96912ba92a09f176a78498bb1560bb53ca747c2d2928538994d41f52d09293e24a5d89aa3aa4a0e16e16720c21c292a98c724d1d29c4a4ab38d4b05b52d22409194ea78e354435c539124a85d8d70bb13e14951cab2452548426229e4a93e0b54cc9685aa8244863848cd72dc9904493127d2944cbd))))
(br 92
(br 102
(k 8 13 0x8ca3e28e5f82a24b53327ca3a0e0418c626a949162424644cd0727cd712711947c51cbf09f28e838fe09b2328d841a7e0b1a7e4a483122252464d722c1424189b1332462669a8b54648393e5385f89989194e1731412ae1ec51a963b89b44c9f048c898ea2469493e22625a44c851134d49935cb70a70a72ac236988850bf2d44fc29d1b2ac91027e989211d49b20e13641c544bf16e2ac810bf31d471272521fc58d4f04d53f20c9194e29649c4d44d49d53c24e9a83aa5a4da26051a8e9685a9354fd0727ce709b1ae2365f84949fa2635c9f13f23628255c9fa2635c5f96e0a58ee2524c4e728c46cbf0d717e0e71dc5f9462665cc4fce712115b46d4126cb711b08d96e16e7390247c236a79ae2365f95616e2b67393304da7e4a490a2635c9f1d42623b8bf0bf1165b89f274f3)
(br 144
(k 9 15 0x246a688faa20915343cc738bd0bd1ce3cc915453f09105397a1ae3cc5e922a8a6628e96847cc30ab1ce3cc6382ad1f17e6191a09fa9e14e5faa229e94817ea08fe4897a1ae3cc2fc27cd72dc13627cc739c0d748d7905197e9f828cbf4b494822c8da8217e9f9225e8eaaa85b8e71861865d8559ae2664fcf314912317615679a7e156525331474b57503a8459ae55848cbf1e614e6b96e29661828ea78969472fc949460948ea5f95628e46c2fca30a391b2fd23091a9e2fc831ae3cca72f5552142aa5e82a251c29d1b554bd4fc13e5e8f30bb35d330d715513335cbd1e6948948a89ce0bf1aea882a26b97eaa97a96831c75083a5a5d89994125a6b8999293cc1ae29231d1b50428218ebc8ea3cc2fd470a08ea3cd1b0bb30d3f05ea8e4fd2d252aa90a52835ca49560baaa2aa97a20e22435c798e71862f463aa2a082f42f49116752d514cc1ae14a2ac29c5297a5fa8e0c317aa3a0e96a4a13335c1565d8558bd4cc2ec6ba5abc813641d474b49f808b26d474b41368da7eaa8ea0a31d441cbb1ae0d722c5e883a7e17a99922a885d8d74a4d5)
(k 9 15 0x2ad3f48c17e5585f97a93817e738bd1e69f82fcf31131565ea6608b2fc7989185fa4e73aca2461134fd275547509394623617622c28c5597a156738c349cbf14f17e3cc73a269a88382f479a9e0ab3cce720e9a81165f95617e5e81165f9562f53549c17a5f9134cd2514b09b23e27e28e93a9e519aa093a3e232839460f209b39d1331c1062445d9ce13227e28cb713314e529e6186458c72fc9d0f307997e738518488f32fcc30a70f22620ea9f92728c28d133541766182eca326a146176a5a526a851851c47cbb28cd51ae0d714e528488f330c7397e408838d727c2267398ea896a091a8e6b8e70d735426656ca70d509f2f50752c1361ce8c9aa1193542dc51ce70e720c9b56c52ca392909d17661a0e51849d4b0a32469f8a585e8c34fc830b70a324631ce70a309194e2945190a5e84e828c48ca72f47920d4705290739cbb022499085294bd046c892f4ab35cbf0b70a33545f8ab8e717a6386a8938e72fc83049c9b39c4a4294892f49f15724e5d85e85a82d5414cd5713549cd744d2d)))
(br 80
(k 9 15 0x999211310839069682625190694821ca710708929d47204b50e30e35244a452ca526217628d1f12525224507089095146a78a509394f52d1f09925289aa25a84a54b08959c2950714b38c0bb2aa528d54a5131290a5224252aaa260bb22494a0e5aa5a0a7a3e41d3f0a520e998719074b42946a88f8e35454903cc3c91320e9694a2924b5252244b412d25d55176528d54a5212f425c938a3094aaa24e5da42159224a489393f12512aa893a23649c176938448911e643a7e5a83cc225475041763cc771552253f0f34a52147c0ab525271270a312a9f8928955449d1271465a85654704f9324a8a34b428249c2253f5542822f48951c10614a55a7e5da428382549d1474b451c4a8a092d12d4a5551293552138cc30448e321c41c7192a0949765ba260939aa4955909392a1074cd4b524254245550739229293aa88448498d50489262ece714917661a3e13352d070738bd2664889f1271314fc948bd2ed132d40931869f93315952d0704a54b27c0da5b8bd51ce304d8e317a4f89f89f9294cc2d4bd2ed134b41e420e9fab224a23e41ca51aaa483549113f2664b479107564750a525a2be41d590951072aa52925091355495442ac28223e44c83a7e4b559292aa85591f13344c5550729451c99a4a44841c9f1072ed29484c70839561222a222641d2927c12927c9b3ccb51471e628e4fc4ea0e129294e330ccd)
(br 76
(br 102
(k 8 16 0x41c24ca392720e4d84d9ae025452a4638c6714e1334b50751c2944d48c8ea12a2955147422cd72fc12a41ca700b63aa8e4749320e24e0e6999ae4d84891d1ae1ae9197e63841c31c48844c7527c8e9365a828c25a4a84598e2a22755948d4713124e14648d3f474bf39c35c51c438969ce35c9b03f8d72942ac2ac8526a15635ca50832d4810558a31d4952fcf3049d4720c7985a8ee26a27e8ea320529064ea0e12a49c474a538c14120c48a8e1271fc294e347425a3f85293a7997e6180e715b4fc6392628c7526c22c6185185cca7916918ea5f89989194e051a9639c771368993e15646426a9388c9314fc2467393f5045397e27e89a3a27e13f4c496a3611b2ac7384fcab1ce49a9e03b89b4c53f14b09b4fd2d44c53c9f84cc8da9e1ce505470ab4fc81075254bf3cc17ea3854c2fc7712327d5107713e17ea3a5a99899853a621e648d4746c17e26c55aa228e2ad2308b44d2735cb7)
(k 9 13 0x35c2ac6b90207f2fcc30ab1ae63838c35cbf294bd08710728c21c8998e12955411f4fd230c74cc47c29e918e35252751c4a446c9fa624ccf309a8a555439c9a814ea4956528ac87392245848cab31d470b28a54cc44d353cd512fc9d085083a8e35c554f314714727e798d721439c4582ad4113129c45a8e28e2269f9e64e97e2261232acbf0bf2261232fd471ae5298e09d51c79828e5f93a8398607d0bf4c41f5512541e635d510d74a4a505baaa28e98829ca51842262fc7d0bf294892524297a96827c5ba261468382b24389507709fa324392224e11210e8ca7e8e821d3f3cd1f12712a28d0730c1ce4790708f0939ce4da2663848c8d90e16e25a4492a099aa24b4bd12d12313e1cd272dd1335c1ae9188993623a51849c51d2316712e2dd3335c46c5555125a127266b48b88951aea8a3a4497a17a25c1512f54720c2749104cc9faa244a3a618a388992213f13f54523474e712d1222944fd1d12d254133474892f4f32fcb5))
(br 102
(k 7 11 0x1131ae2fc0a723a41d352d45f9ce17e04fcf3294bf39c49c9f90710731c31c4589993a1e69f97e5585a8ab20e38c13a4fcf32fcc30bf026c83a6a4c4b50f32fce71e56907195624a24a90a821862fc5a92524e98848c8e97e0a52fc26c5f96a738838bf30c47c14a2ad1f2fcf34fd5913512a09891d29d3f12a27e9a98e11b11b4fca70a71d4b513327e2664fc9526a2d4c30bf39d19)
(br 90
(k 8 13 0x18e4e86b90721c20e6192a1aa898738c32fc1aa39c30c9d4c42fc6389d03aaea1864ea629383b8c71aa1865fa7eac83cc17e9f9cea69310f31aa1aa73a6a1ce1ae0d72ed4f17e5e8d554417e3553f262ac817a8fa7e0899aea89254cc2f46a87997e9a86a8bd1c439d315a4790a897a31c0c717aa8a4a46d4106a8bd18e2269186a8ab0c32265e8f347d5108fab25a40bd254bf20ea8a3a9f85f9410950bd2fc35d135440bd2fc89aa25042fc89a4ab4a6644810731cd51072f43545e8f2a584482f41566192331c8947c6b81869fa3e17a92861a4e8390e0691ce63826aa7a3e09d2a293a0e6186b90717624e4484cc9a9aea897a4a80bb4fc52a4612a799ce09d2044a98608dad21aea89125e97ea487989f90717e17e26a8f85593341c8130d19)
(k 9 14 0xa55248c89393f22c2ec950ab2b2464f30518f32469f8a4a4e7384a88c88fa465f85f91339cc70a313f14949d1f0ab26649d070a538c2944a8559165f9862922248c83ccbb1192343ccab39c23248cbf0bb17e7398e24a22425428c5fa4a2049aa9212a8c98614913f2664484fc9a8f210e127254ab524e71350d74cc4d4813ccbf0bf0bf2242265f9ce638a68ab11f0ab41ca30718892ac524f32fcc32940a314a3c92a1561c612a5594a618538739561ae41ca531cd50928951dc6b8e305fa7e22623a5fa6a518a584aa2635c7183a8e32fca50951c613524e5f8e328c38c5f94ab486b844d270d74cc951411c69284cc9f92a24a5f95626617e8e94a44828d4f093933254d71c61c6063a4eaa93f2ac26a3c88e91238ca52fd492f5510494224955242469f9ce02ad670ab35c92ad2525333ccbf1071492465f85f899a0e2824ccd722444ce731c3cc5049f951564534558f352441c49c838c72ac79912618a99331474fc29c4ccab14a638558a530cd50bf1c607512a354a314a9f83b8929ae41c52a6617e38c28c52a7e12535c52a66b489993f099941495071ae38c22c30d3f2ac214a50d71c62aa2364289524a5584fc8d90a52ad24484fd79071aaa35492aa2095146295790a314aa88f21c624a558a5225492f521))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch170 : ClosedState 0 238 (0x1200020c000000000000000000000000000, 0x853e1d10100000000000000000000000000) :=
(br 99
(br 100
(br 131
(k 9 16 0x7902ad4b232a485c8ab4d53d06197611f1ae448bb1425592a26a14b4d4bb44c14a2ad332265f823e5592a1562ce9997e0bb1723c91302ed6d0c3244ab25414a2e42ac894cc8997ea893a2260bf13aa88898bf5053306b8ab2f4186aa92a2fc2944a9c69d82f49305eaee17a24c9f4cc2f51304f97a71a9609daaa2ec5e8a5254274bf57429613b29652aaa3c89982ad671275556511327c9d4d417a4985582755d2fd330bb17e13e5ea260ab4f4c34fd2d04a97a25a49449c9692a1252453d12d24a8994218624e2ce9997e5598226a12723a558bb4ec0d72ac4ea929982ec5598638c4b5334f40ab2752715309d525332fd1504b49a9c61ae1427193e26a2849b2e426c26cb92fc17e2846baa61362fc1fca11ae998c32accd0bb08a97212d0af9229e9aa075245253045e94217614b44c14235d514cca98ea27e27e93abe1425548f8d74a424cbd29427e27e668429262ec950d70954ccbf061a7e2829983f93f1829394226617e45447c939332455125a4fc494c1224ab03045e92644c2f4e352c1222f5131869f826c2ac4d912a98c32269382846ba522f4224508d72ad3327d21)
(br 113
(k 8 14 0x13b5244e892a5a24a2ba4d51f33447c9e89890a23e44c9530447c23d2719a11e51c929134b433433492a5a3d97e0bf47c49489a5a24244c304122aaa422628a9265084891312325412f4c5152849f2f44748c82f490a82898aa91909344c950494898ea4a46b09525eaa86089d4c49b04552f4c448513284b7125092a9222647d3527427426c5090a0852f4a507917e2f5312322968985f85fa4a14a55c2f5474f449d1354c44d354b446c13d57ca990a96898a4a113232b393123e9a99a19a2aa4d52f24a24655c26c4f9354bd3d45427c50849d554948991f484b9)
(k 9 18 0x23c9d91b09091d5554711d4fc25c7389092d136a3ace28e49d250cd22a1361fcab17617610a22c49c7f1365593a9882948f27e4bc26c5c8ab0318b926c55912b382e24d8ab59d2513f04ea5a33446cab59d190c119a0ab275150669492e42542443f819c850fe4e93655aca98a6607b29455890a8e49427451c9395698a4627a2746684782ec9d19a3056507392f156608558a54848924c2ac8c84c97e5242fc4f5511823353f48c4bc2ad3d0950795449d08f156608cd01dc44a52528ab484c347c16d0c119aa085297a9685752d4542845c8ab15d09b1264b94a90a6612612652824cbd27c4544b4b9a4212a669569182e425a4b97a0cd4b4ab4cd5712d02fcbd1569682fcbd08d91255a42a9830466a5a0ab2241425e93e909260cd27c1425e92625a46cab48d47058c930bf0a52ad3359d2f0bd0bd4f4594999232fc284c109a93624c4ccbf1352e4cd051c9797a4985c84a9564b48da668aa6209197245547055a6648d2f04d92754c25c14a4d95699a4209692327cb933426c938244ab4cc9197e9284b46695625a334b946419a8d85285591290a3e6b85d8b90bb2542ec4cc4c9729a8494a109312e528978d727cbd092ae20ea4a8488478992665ca6a4e8a58284890a5a664d8ea23a2829893209b52ca09720751263b8a59125e84c8b90a10bd50409f35cbd4f55713149d530a89554bc26c5d89d49d350930a12ec294508ea17e5e83a89a9722f46b05f97a98a7e9682a252c9508935cbd025249a5a6a85ea4a5084f8950929265084a54b26cb730427e4589304e89a8ea2656704ca6a9893627e09b4fc99a6a4a41314d49b1d44b44a52506b1364c48fa6a4e9721365f99a26a52c182a5860aa29991f02a25ea829284cc9b1769aa4e27a4742dc6b09f2f53f48513)))
(br 96
(k 9 15 0x9084c53f2fc2249fa3e13f4845fa0e090a0e55844d25284bd08914b2469e89992141c254929c661824c55a7a0a724c27aa59868f84f4a144c2968f92513d485073542662e51313324644cbf39c35429c2324f53f48c23cc347c05ea3ea592335473a2624a2666184f48994b494d541c0a147c8d98671ac60a5a4a6a8908bd0af92d2969e9aa4984949a8204a4aca999234c42d44c4ab39cbf09b14248c9282844da5a9882849293129cbd0a130ce30509aa1427389f9210ab2f46a94e13f4f439cbf48c0a121d4b30c2e45e9c68fa8e1252625e824d4b049a964d8948892f4112b39271674cc4cc1729693355c9391e73a262662a6125285334842924a4550a58932269289513d24a509225e84b495094a7e4cd3d24261a0e4f8839131510a596e25a16e999ce4480d68c96e4d830c9504993e26cb50c324226cab41c11352c9b38c2925e8a48893544cd25057c55a666aa32538465331ce5face024d0729cd51ce4788c87397e09b17e9fa2638d3107391e11913f24c4798617e7392a2462466a94e20e2464fca717e55a3e8e826690a0e2468982e6499332469e90712344c9509f2d441c5a92528447c9089088e912246246b691d52494a7a5383788711626c4f4899230489234f5211132ae2f52d24c1124d96a23e15348c48d1b2669e89291f484a7354d7)
(br 92
(k 9 16 0x1e53f55d2d24226a27e4d52d2422664fc9399a26c9f09b26a51c46d1524214b1191e48989293d51c2269aa5e9689d92f4848a93e71827e89aaa06b93e89a6a12f1ae38c9f4940b738c5f94a0a14f448c24e4294738cbf29c13525e3ca2641c22407f1d55511320e5282469e8fea99351e4e327c14a5f827d3308509712327c22c48c7b29c790852fd534f422c4bc971351531e49f44cd74b417e51ca512523e38ca394e24424e89889a0e24a4bc839c64f825c51c929072264594a246246a391320e226928aa93524a4893e08514a9983da46246a392523e539ae908909071211211314bc9f38c48c719471225f84bc908bf4cc919ae8a97a09d23c23cb52422ec25a11e11e4ea7a4849f1768388a92109793a2aa2949aa5a45441d2127ce330c29498852a4a136488494a52ec1cc4fd2347c2d455d2d2421324880fe2a2a09369689892d13106528296936a585446b4cc2329984cc6b13646426d534b55712149c9f44ce7)
(br 80
(k 9 15 0x244ab0bd0ab4f49f07313d2ad3306695619a2f46aa621569292605a97a1aa112908cd29c2d466a4630d470224bd09092f2f47712119a354a724c2ac19a9ea7e91890821c979263b85e95d11b544495212244fc8d95119a4853d30c910e713f292275510e72d424c4fcc3484bb47c16a0da1364ca5a484b717a1ce242224bd24426c4845a8a58909ce4d96e2525e93e13112556494aba12f24e4a55d13329a9f96a0da4cd2d2420b513f4842952d224485292f4bb44c4ec9491f13112d24289896921262a38989132421314bd1527cb705548713e4a88989793d524a50a52524c425e4fa26968aaa4213d25e98a2a5e9c624214e6a8bd12d2425284f49092609d926a496a08916a4997a09393f485552ac2544553d19a484c3244136998244294a724c4b490a2625a484e32f44f49089309499a1225e8d638cc327c22a4b4498455494cc9502952d4cd2112d27a12d52c9fa422429984fd2144cbd0969152549e89fa42619768382365291f24a5252f12a12a20e14a9e90a968928ac88da929e84aa0e8a854496a464cca392523e15349c29496a6683a4223e2644552912523e14a4a53d29ccd11324a24e2ecb5041c9892644c4f44a51354c791311765aa5a046d3d524912628a892899a7a41c4948a84f4a524a3ca9215d15d4f49694a20e8a91210713344ca54a5212f413d24d2108711625a12324494a421124a51524cbd0a525a2924a51515514a4a5212ac21c29c8117a26cb5354d7)
(k 9 18 0x13f25453a3e41c22a98898a660a8a7e8fa465f84853d13d0934851f13314724a1495451f48cbf149112246123276a89472242fd2523e909ae0a99332544ccbf54414ea48a093f1764744ccd72252141ca508c89547c23e4aa0e25e254224a8a4e2a28a88f93d2328d9ae5a85f88fa0e17e2664c4929ae0a74f44fcbf47c54c99a0eac848cbf13341c2465391d47c46cd7464cd0ab04a92123ca502463b90e2ac9508114a21c8f2d429a2a23353b2944ec9e8cd2d44844a956838276a4aa2334e330c4942ad3324617e2ac23c5f94a24623c49c9f9122fcb547c29a49c9996a899ce12325412a292a8830c9541c8993a5d84cc988d712147c11f225510bb48507254ab1130929ae08712a246a49128f84482ec951ae3ca0ea88838a4a7a9094a2264f41ae44c9b4c426c4084da6a3c847d5908fa5e11b4f4d7574890ab0a592f2242ac24c61a9648d3d47c4bc45448d1b4f4d709d92523e4993314b4f507524b535435c718898e31ae1c65f94a1c635c2fc8f80f62ec954f4d7295210d717e5a848ca5091a7a23e26648d3d35c4550709193e7192a0b54cc918e32fd490898928d645507125242454e31131072269091535c44c25e929c627a44c236ae9c62fd1f02fd5d47c899ae0c341c20ea58bf47c44c44d5507917e9e9ae9094a12317e4851f11f27e8389091b23e41cd72ac1861ad0713f2ba23aa88aa89fa3a49569055a7e1868da928f8aa91502ad4946d3d35cb5224bd08e97e38c16aaa817e96a3a5e85b82548f2d4e744c4b44b466a3a19a8a85f84a52d22a5e8c355447a0e13f11907326c933345e8999230a391d4cc9199a16a5e84753316a7397e1272d412739c9b2dc5ea260cd454e34c417e5285593a0c3474474474e723c5f96a28e1562fc53a3a66a3e09b12a5a816a2552d2364d8999232fc8f85a9354644cd0733429414a89a5a2d4bd35c99)))))
(br 94
(br 131
(br 144
(k 8 13 0x2c56111d162455490b11824488e88a9621ae529b21621422aa58a7e30447c47d3d24e27a1868ea7e4b41f48f9253048906ba2a1261ae998ce23a51d3f13313327eb0a5a0fa47c509826495624e4f49684fd2d13d25aaa94a1ae1ae6083e83c92d294c94d48aa5204992261824cbb2c42c46082ac58a9e488608b14754909a9820a135cb14a4d509488f94732451cd920c4d436464a5aa58a38939222c4c30c112728e5094e28e0f21622246488e9b296a964f8554a10d530430423aa3a5a4488fa520a0947244671474b4284c1324ab38c4f49a85f8ab0e328c2fc22cab0a14cc618e320c4d4af88fa8218628c790ab17e4585fa7e48a8e0a51b25186c9860754d5130a3a6a454e30949474d430c71a4a4544fca3a5a3e8929152849f0e307f12e5f89f92d2ac2848f9466489991313309713549c99a264f825a3f83c92e5297e0972c417ea99164b4ab35cb9)
(k 9 13 0x8e8d70892ac1422c54912727a4944f4938538ab4fd1d224d51270b117e4f53f4a42525a844d292640892fc85052a7a94814a4f946719920519925584f4a516a94829ca5147192429721726aa7e1132e455489a522522e4b1044d554a46a82524f9927182c5471925c8f20b14a4b54d52d089a521261426189691d0bb23aa492929cd514723a162619c623e27a11d49c27d2d17625a1aa8ea7e4492921c4a44745a89691d3548911d29cb12acc112d0c317635ca50bf2269480a552d2d27c49c1f45285293e96946718aa85c93b1829285fa661722fc518c149d5311f29a4b48e88f8b117e9484f88f94614a969729f9b21aa0ab172a0a4a0558d51922e57559c3245c88b35d3525a23a0a48c9475532ac4b49a9721561729e89a9626a8524b10c91ae5fa5212d57c5588e92a1229e896896956519c69d82846b9720bb1ae5886495635413e5886497e1566b972ba84186a8589724bac61292fc9aa5a998558324ab0649567192a0ab11d38c106719922825caea26a969462521ae5c8d50bb23a29c6b9565886b8648d74a435c2a648992558518d72e4bf49d15))
(br 137
(k 9 16 0x1e613e6ba4e26a264810a307512312f49c9f17eaa92507512e29625c3cd2727c25c9397e13e6ba6a5c8e30b11422fc6b81769191d4fc890d7264224d511f26626aa8a525a86a8939c60bb1ae2041ae5a962a98d51c64484d4f311d1e61626baa64c89e8d510a1551f45296a17e49c296938e327c5d8528b50a14f4d754c5546ba6a9484f82855724e5d84496e1232dcd713d26a9484f8939462dc14693a6a7199203c94a5b8a313f17e41871828d2712e5f84b8719465b99212f4d438c0eaaa8a54fc49d351e49f0949160794f493a462465b849ca52fc4b93535cb94b413535d290891921126a850a525d84489919212349cd7050a9648d2909e9426a8649c65b98227e17e4889297624a4d4f313535c1352465b9ae26a4c42465b9ae9688e8f313f1e65b84b47d2ec474bf05fa6a6b902a984c4bf10613125a51820477294bb1ae54c0ee325270a52ec1466497e35d354a44b435cbf0458f31ae5296e14b12e49c9292227e122b082dd3f53c49c4b5350a58ea49c5ba7e5faaa24e4c49289f9274d4f328cb9043a624d4296ab92f4b454496820d353252704b4a31929397e09397e5191d1925b9c66c89a88e8508d74f43cc8ea6aa982445d89ea3a518b73544f42c53538c1763cc6b89286ba7a4fd7954c13ea09c64489385096e0fa284970b735c13528d2713524e5b9c66484fcf31ae11d1e63e89397613f1f4b717e26a6baa609390624e47cc923a519c66c824e2dcbb13327a6b8554973246c94a0544973246caaa0d95546ba4e0c928c52a3e9a8509aa9489a8488419b2aa8c911f3cc1223b8e309f8e320cd913532479a4e11f162488c91e64b89a93f0aa8c953c9703f848a7eaa9250791923cd3549c9f03cca7a3e5183254f0c91e68f92e14a28c6c8519929397e0938d638c9f0a31426489a94b17e296939e65b829533099a5a122246aa8a54f49f04b94a5f91f092a664d45b8bf49cd72e521)
(br 143
(br 144
(k 9 16 0x6185f9e617635c24a544911824184592608717e488bb30c24aa39e64485cd271ae28e35c9308327a2fca3044a4e7999214f25428cbf0bf12f55435cbb5b435ca53644bcb686c8c11621823ea6a1860bf28cc90a318615528c43cc353cd92952909e93b2244d4d909e94e2ac3646486b8c94f49aae64181124a50f29c93052a762ac5244494e156156224b11925f9e61e60891b252906112364528b12fcc346c35c5549a8fa25e2a2929350a14f4910a129e14b2453d5244d52935443c29cab0a71552acd7043c6ba9e4f4a701b245a9e6b95617e10a1eca70a708b35c504a52ad7320c2aa97812e948d95541069a9253242764d47715b22d0f53c29651c7f1472ad3d04b99243c3248790a15529e3a92210651cd92fca30a50a149c4b83f8529123654709701122c52f46c9724eaa84b8bf51c910970a520c28cbf43cc30ab14e14629c771270ab494890a314e2ac6ba7a1494ec5189d93f15527a8d90a0ab4d4929225f9e65c851c9382554921c9108712a09121cd515512710e87962618878d91470c9094a9687a4ea882445c8d9554172a899224e878ee0bf21ea38418bf21e939165184bcc91b221c116318bdaaaa383643653553ca585246caba1b25255551c494142a093515d51d55325272ace3)
(k 9 15 0x25e418d70d74f448c7997e0bf4fc8914b25e4f44fcbf3241231869faaa494162a793d0a314f30c7997e9a97225e3cc4bc5553d0a51e66b95615553c294a48b94f4c305889514a6189a9e65fa3624610f28d350c31562ec9f91223649424ea5892a46a78ab8d729648d3d52430c519726a85f8ab1320939564a9250bf294c90939560b11564a9251aa0ee5298624e48c5549524a15546ca52fd4938c14e588244a4aa24fc890bf26a2aa448588c30c31e65f93213d162b18f30b129c1ae5895609e8a52248330c49c6189a93b27e7997ea4a3626a12223a9f9120538d7236a894214e35cb1524d514b25e1495442255d2c45244c94a099575314a4b50d513f06a86a9c64394209a90e719626184954b27a13d20c4f49aa1e8d827e91a9227e949aa5382c5490d524e5d85d8c94a40d5474890224949066a9234f4224474a72c53f2acc10a88c149c52c9783e9312fd290b108b2fc5442fca5a4e5182455118217e54460a4e559c61922aa5c8bb0bb0a546c28cb930c1224c49513114f554a68a308e9124390655821cab2461560872ac9123a618554b928cbf4fc24e518a792725424e51a5212a35c0952d47730d1b049c6b96255820d4f28cb9041858a1e618ab38c13f244ab04ca365a8a385c8ab49ca310f12721ea788d96a6188791b38cbf4d4d9))
(br 146
(k 9 14 0x4b453d29131354b51314541564487914a9088e8448bb0bb484ab11d17612759c8935453c9ea526082853d0a9a9e59c2ce284790795253d4541e65545291610a43d2d1471061272664193e12e146a3a1e2b6798f2909720f211255812d2948514724e489566484749996e23a4a4a309123a08b24555045922989566c851c4c49399243d2d04b94a1e6538a794627a0c921e9e9161129690a245210a315621e3cca705589122c3ca9210f2aa45853ca310f1e6538f290a2a0912ac106a7841a8e519b25c97e06a88a9423054925215664813e29c4b8f296891a2a5ca7a16a3042acc90a510f4a4559b221e48c284b50d5305490b5182365354bc54c16e509aa15615521ea886a8f2508c152414a08b284912acc909f14a14a559b226a49c9784f8a712e12d29c6c95627a87aa64cc2c2939e65ca421b219210a10a96972528244c9091933116489b25597e6b8a3897a1e14f28c55a4e28e27c28d0f05f94a2aa4c5533252d0ab0a48f25185188797e24e17e28d0f524b905f9561274c410a245492e4a33251512f15327a5398208727c2dc558554911550851f4a52624fa5e0ab92f28e4fa9628e4194614724e489310c928cbf09f11d2ac52c28e5594b2e4a30c923a2acbf54c14627cb90554a352c5c94a9a9b205ca8e4f817e518939564884592d0d9127245512e555052c879122e421e4895132456c979b2a382a2a397215525aa39b251849c910bf16e49cb90c117e2dc22d27324ab10f12709f51c25a5454743cb929c7d484e3)
(br 152
(k 9 14 0x1622a61628d93203c8ea2153d1aa27a9f9721621628d858a525a83548da924a4236b393214f5244c89aa52588b0843d3553c2924d54f2c453c4f8f30a38f321e3ca6a9e9728a843c79ace1aaa588d8d52c42543cc2d54d10f4d4b153c0a5a9e43d351aa94a7a6088d8b90c913d27e5c90a0589328d9292d42d4588a993221e3252904899255847429c4b9e65884891d1e64c8244ab3251b0f31334f414e1923cc879463c81e54724e53c8d922a48488790913248788d9e69a9728a851843c43cb525421c9388796a2dc9946c49c4b84fd5513522aa39465c88d91508a8ea5889f9460a349ca38a39273249504bca3a2a49c8daaa0c355430d3523a9f922559b25f829d1b13d13d17e58a522521232dc4a45897e8d93212a11b1aa5396212a14e5894d26aa788da7a60827a8d99217e4f45a8d554d2d0a792a2665f929046c952c45f84a8b117e5aaa612f46c87a6a6c82545f9290244bf2ad1b3240388bb2554f17e559b20a7a364a8284244b953cb10f32fd490c90bf3642c4b923608d99236495087a9e5885ca7a1723652f58c3246c93d17e79a6a8a9ae08b03a8f24f8d52e415328c8532429c2dc5582654723649c1262656714729e4a48b43ca74d44a4d53043049682149f43c24e5189104897e5889390a0bf09f2e52d54d5504190f27c58849c8791b2fc994d4d90d91422fc474a70a70c92dd4f05397e8d82e42d658cb94d4a743c2ac878a092d0b925a6490f28c524a990f0969466497e93853c4f9320bf2142fc3b88da4e4899213e4ec5f9b213e19243ca34d52f454e3)
(br 107
(k 9 14 0x21e908285213540304d55b452aa696821e96aa68d85584a87994a8da4221e4848e854cb508b454968488a39164b5212ac25a6088a922474d55e48909190f484089295210b0922475152ac2ac538c116e1e616e54d2351c2ac9985b8ab48d2f05896a12a295210a894e60a1e8d88a8b1029d1b5b4c112122a3051d0b116a2be48cab04a9625d9226aa920b10a5162a9a5a14a2c5210b50a114e6a98294848c9f16e0a54852909094a1212ce4197e2dd1b0a52364b44cc2452304a926a7824d1d25a2928da8e90848c97aa222c2251b23a8a95664825e8da6a1566a858848c9f12e14e08794e3aaaa21e528d522c790a505f9125583992329c854b416e2ac538a793e9191b045818c999624b91a2663cc5588d96248a6a8a85d4295513cc27d330bf0a51224fa4617525c5cc4b9162ce27c5455f4cc14e2ac5baa60a51e48a89127d230ab0bb92e2fc55aa64cc2fd2315326648cb746d4f056ca791625c5f8a4956a982ad5307922a0ea4549127d230910f216e2765391646cf351c29c5b91b0a712e46c830a712e14e14a5b91616e236538e6a985f8b748d0f484b9)
(k 9 14 0x1215b40f2112558a4a3629e94a422522b68d96a5282d48906aa42455491214a448445549474b10242558a390f35443c79a36b38a111b1aa8e91215635428e798a8a1e8d85591b1aa8ea9213e285293042b651d5512327c0f2ada1e15656d3f0f308794621ea98a391b48d4f10f11b20c51823641ab62acf359c51c4189193e10a28e46d5b3cc6b09f1e60f23a84f8f32946a9429089a8a390f4848d89a88d8a9a42aa8a48a8a4250a9e15b1564184193327c13e9a92143c4848d8ab3cd67454b90890c3055ace79843d675251b08a88924412279843d675251b25258852825c4194a8d8484a505551551c912acc904ba6a0755544fca514707f112554c90a514e24651a1e28e14664a7e42a5a14621e618559e621e3cc246648f3214146a39220a728c46ca3a4630d4f55424442846d470a71469faaa147245351ad2102acf321ebc84b4a30a332487846cab3cd670a38fe2ac8d92d022d4151c21e538ab48d21555152e4bf1151154749a8518c111d0a72fcb1060a8e43cb684f8c3244a148455c4756708eace528d524212327c55a2a11b21c6a9212c412343c8e94e60848c8d94a35446c6a9821aa90848c8d9228a942a4843ca516248460a521aa08b51c12322ca7146878878509164fa5a05fa46aa853d2325e4f84bca30a9a4653a1e8a82dd5508313e2dca112d0d608b29c5189f122aa8538b71aa50a8e0aa93ea38b391b08b13e59d4729c22a4f851c9f1aa454a72850f484b904894221e3b89691555c2145c92151c4549684b52f12f43c7704fa42a394625e55c4b42852151cab05c92d51c51cab0a3a5a5297e23a11a12d28c852e4b7324e3)))))))
(br 144
(br 79
(k 9 16 0x2e42ac948b9304e70cd0b728e6485c843cb70cd39d53266a79360e723c9a8918739e62cea49564a423c5b89994f39c43cf313328e43c1d4f34d4b909196230459c8a9726694e1260a522a5c9e608f1822acc91729982da589723044a4558b91821568e9929182762ac2ac41abe5ca6618219255857d3305b8ea2ad732a65c92948d4f029a3245b8f24b460a465ca8e6b851c5ba9e1474d48a97233412a2e45092e0f25b85b8b92762ad4721e649c61920a091255a4e1920832e4a9933304e70a996e2ac79849c2ec6c9ce20cb915615621e2acc154c32451c32460a4e55a66a793604b4ab39cb90b9051c8314f4ccb939c49c49c830a119a999566094e0ab54c1725b85c8ab3253301b2418ab59cb93ccd705394709d96e6c82446ca8e6197213b2e41f4244aaa8e558b7324e349448c14a9682953d3cc4d5272e41ce27e798a89ae24e25a738939e6929726685d87397211e2ec35c52972af853d3d0d74b41ae93a6a949921ce0449ce478919aea981ae93a6a948948d713d06ba4e9a9e62824b49e879a6a1711d44f44cc755352539cb93051313325a1334b4a51334542945352539c224156999132c4d70b92520a524a5c9ce5d86b92522a2521fc539470a71b2929ce25223a2522e4d74d451c99a2a5899a13d4749a92908313524aa98448b911e19a429350a119a92a665584955309285d8ea5c84797305cace419564a533092972899ce6084f44b5252e411e305531152e55f06c94a0fa335350cd2668a8899760d74d4545152e460a520aa8fe4184948913522a58aa624a254224b91061724794613f59c4782ed2522a5084d48a9626ba6625a0a123aa4a8e719566484386491e0929b2a69720914948a8b918224a454c903054f27e479765589f9334a42ace330d07)
(br 74
(k 9 16 0x2945d9aa17630ca10b72da244c108d97e0438a72448d97e0bf46cd72c41ce2dc58a36609120af92351c48cd711b3ccbf1861866a85d8c328411d08f43ce330c2445d8e710f46c7182ec87071a1e3cc971ce4797e21e0ab2fc5daa21231e65fa366b9620a739c6187196e08f1ae4888e8f31ae43d1b0a6a1e7196214e2ec2ecd723a6a982a48126558c359c2ac971ce1560ab1aa46d5553c9b0aaa8e2aa5b84b54711d2dc3cce70559224755546c0fe2c5670b125c7391e5f8558588479564b8b7167142555470b143ce303cd1b2fc09b3544ec79a36488c12c448c798d52dc4cc474a9a460cd5444591b53c48caa88d8cd295472acd732410f30c79a760c329458a6a1511463ccd904fcb13ccbf0a38bb13d27e79962364c30d93344ec979551474f436535324ab0c909f9ce1ce7998226a14913d324a513b2c4559e65f8364a38c921e1b27994a192364ab02fc9125cb130d1b0739461265881dca785d9494f49130c29cc113b12f24eaa935051855986488a54f4c935427651848848a8e324292a688743c10ea382364ba766486493524e879865885549102c445aaa4898633424e4789789728e1224d527554c92ace347c2fc2846b9760d71923ccbb0364f34d48154c12732435cb12ec2940e7305591921922ec6b9b25897e4788e8c90c113524e6496e71835cb713527a4fc4fcb11825d81ae474b74f4304b1324d544c0d713f23c739b227e1e425aac855a92589aa5d82254919a1123346c9ce0d72ec478999561767382ec6b91e6c9625f86c8e7039d4723a538538a49625d9aa6085581c62ad6951c2ac718d5554910ab0d51569f927474284478d50588914fcab2ecc3054430c5d922474a314a12d3646096247825cb11862aa09123e9e94a2c4bb35430ce313313519a0914d4b113345428e71a7a33823e35c89153524224718bb16c509223355109aa6651d2d09119a51c244c34fcab32507)
(br 69
(br 131
(k 7 10 0x1c647428e558d9071a8e6a8559ae5c839ca713f0e70d524ca985046338d4708526a14e6aa3a5598208aa8e1126b97211d54cc11470894743649491d44cb10d90ab30444cb139cbf02aca108a95635424e589c648aaa122454454ab06ca9a2acb91aa1352c4244ab38d470c11152ac2ac6aa7e13f2ad27474c3)
(k 9 17 0x15516732425d0f30c7385c85554f2dc9b00a353c9190aa384ec9490a8783a8a78b12ac912e428e5c99a1721ce2ce5b90a2522e53509123a2e4d5304a705b85254723a5598223a30c23c4a55522a919622360b159c7391e23aaa99208315548ca714721e15529d232c42aa5250f2dc16287986051875112429350a34556709111a21555324b92fc0d52e5551921aa30c355490ab1861566a9722aa28455992a385f829cb935426a589860b159c50992879c60a713523651c75053a925297214e14e2acb935410f156295532e4b711b11b20c2ac9305ba9e17e2ac5ba3611d2ad470b714a87aa664814e3245585596e5ca8e799ae0b399239c8f1420b9192a99ae14a27a3647199229a5ca6a0f32dc1565c8cd0ab1aa39cc129c1925585b8554ab3242acc32e4bf055aa63ccd70c907d0d5192aa95671a8e1aa29211e5f9922a66b85f8d751d3b06495630c2dc9b0b919a21e6094e0ab3040ea51cab1865c80faaa88f2acc92fc16e2ad530b93ccd715519a304618d50478245471aaaa956649c693a4a06b9e60f33644f49a8a797320c799ae559721e628e38c28e4fc8526a7995660838c38c9e92728e5c94624e29e6b8a392713535d7312624e518a39e626a2824b8a093549c2f649d5551ce32acc9035cc92ac0ee49c73992518a392712728e558b138cbf05297251c2c42c4b90b94d428e49cab49452922052a7694828e4194a8d84ed4713b252939728785042e52522451d3d3cc14a948529720ab59c970418bf46d470bf0b12e44d52949cc902854f49c2ad4738cc347c3cc4d4739921aa1e6648324f349cb91ae09aa4e518649ce1ce4a449cb923a5897e05c8d51354a4c953c19235c7997204d8e754cf34d5270b90d532454c1bcb93cc4f45f8d54753f2dd13))
(k 9 17 0x3c88f1ae5f835cbb1866c86b8878ab2ec61942142364cd0e3073a8e43c4ecf32fc3ccd906c9566b85b8e71aa18635479a2a0d72dc529b23c873873839d3335475071986a687383645f9cea38bb0d92a66b9560bf1aea390f24e79aa217e2a6718bb14743d2d2e435c6a8878bb1ae2e4718a48b93543542ed5339ca70e70a707d2fc7185f9cea3823cbf2ecab30436438cc1029c5f9566090a18617e33430cd92ac545290879868d94a0a7304d505c9e6172588ba9490b9252364c31e6428a48b11e621e0ee2fcf330ca55342fc668c105d853d7943c792c419a60a520f33042fcb10bb186529b20ab3cc2446c8cd1dc05d8d939c6b956418a30bb21e61a9e14628e43cc3055922304669e65f8e32e53507997e1b2284c30d91c66686b8c30a51566c86a8d91e414630c7195624e17ea39e6a89721aa0e323c17224d4739c5d95660a4a8f81ce5f89f96e8e84d52709f90e26a939aa04d9823e8a12dcbb0d50d526a589ae172172ba84b48ea7e52812739cb9505250d919a3041465b85d4d9294b94d4f344c1566089283aa6a5c8454ab08a95636425a3a9aa5c87389f9aa0e34b49a866a4a5598213f25a454b9182266588af8b387d23e559ce5f816248a9a22a55986a3822489962055a7e58986162364cd06a96226a559828e811e47c8526a494c105ca3e17e5285fa6a454b10b90969b224a608fa2844d492a3e7382c452ae622a2948313311551c2953f2acc304fca730429cb914b12d57c26ce72c4d52ec0cd544b905d94a24e8e8305291512e5350b3a668a9621332ecd535d07))))
(br 154
(br 79
(br 107
(k 7 11 0x1292c4b51b21623cc898978a79133ccb51072269682ad2f09eac620e999628a84cd2f364b90b90ab2c444d2d0979721722ac949628a8464b1364c905890216e26644c839629484c8c904da2a4948c9b213341c24ea984b5074cc9b14e5895611958c2dd510f32262446c83cd1320ea8a4e2c64cc79820d631273cd3120e8a89791920e96972668589531192269487997220e968588cd2262e444d2949cc1)
(k 9 15 0xc91861863b894851a4a05598659cd94655702aca33246182e4d93cc1b251a4a93828d252323241065c8989261266c8950c921e589827384948c893a62608172b1a320e74fc938608ab172a3a626684c893a522acc906082e46c96e39ccd4c4f30558588954c5150b111e28e1762c4b70f349d313044bc3cc2c48f4644bc4a887953126588f34c4d906c873a3255841972156998f3039cab4647d1470f32dc0ab58c79a7e43c8a9ce9899aa793625216e08ea669e9ce9288e8879724a51909f92727a39c8312924d310b3a320419724a54f09b094a96a7a4e13d2e44f52943d313cc22a5c8608558e72e525129039c830ab1ce58d332e56746417221e7390624d31334a711d24e054d672625ca4e798252a59365b87991909485ca6647a9e49ce705c84e92913f25e5cac6474b70c12320b8936a58b8a665c82c65ca66a792739c2525b8c10e727e182939727999a0b727412f2752d13f1192624e99a5c85c825c939722dc9d26419a305274a4c944c28e1568e9621132e4948bb0b951c8e9ce27e4a42324a43f8a72e4e70b11152ac4b4b3972a3855a3a6682ac9d19a264608b930c2a6176969151824785248c8478bb08f30d610c154d3b2740f29682c53b4542645884e8b159ccd2e420c5d84e94623a274968c108f454b108a84193a13658ace6695612744c1fc5899a9499283825e9690f4642748a84ba1e9884bc969152e42e425e5ca4a12f2e519364c310708aa0eb388aa621192626c98625e06c95698a8e14e8e89791d2260a7475074b44bc988ab8a725e8ca1e5899a2324c4a8883841d1959c51ca0a626684e92509d464d905c99a3650f1131470b10b11e40f6b3957274162b399a9da0e9688785b89d10f2e5310b941d15324e3))
(br 108
(k 8 12 0x25c2ac61a4e39c32460827e64956a793611b24e5582ad47176325531271ce15654cc928c2d42c49109d2362acc911b11b2d50f30cbf029e8791e46cb10a3a2a25e8d9566b827e559922ec6182ad670e74c49b0739562ec2ce39d3f09d156a799243cbf04bd4b32452d0f38d190bf04c4b530d0f05a9864e839d4f0872ae17673a3214630cbf0f317e9395606690619a799920ee2d45351930c2aa39c9f95630cbf46c1562fc2ad4f32430d1b021c5296261a1e71a3e0bf35c12e35ca989d09397e718ea264c90274c92fce70bb3cd13)
(k 9 15 0xb5047c2750752551354bb06684e91552423a66a325588f9310f220e2d48aa9219a8c9ce5f845531232034a624649d2fc2d42fd690d504ea1e46cb55243348da328f8455492321566aa0e61823a22a9891b30cb508d97e22a44c3cc8ca365b88d8e330c46c26c5fa2a14e9f871a3e1ae839192accd2641ae5a91d05f96a8f85aa2623a25a6ba0e0ab35c5f8c30bf1862ec9d08d90f176618a98ab2366b96a20e2369d8474bf0839766b9568aa920bf4542365f85f9ae5a9320bf43c46cb511d4b5192c42625b8798898e32dc93047d1b29ce7052cd527443cb10f216e20e38cc30bf20e738d50498879ce43883a7658ad20fa2442dc588b54742442d51d39d515242c420e4c4d716e22679aa61361e65f85fa3e8d82928e9622dce326413a0fa4c4d52ec39c4f427e52c871074ecb135471a3a0b718639c9d23623e6a8474b138d0f09311f39c29c87853a3e8d9e68c98220e2945f84784f51f20e6a976089a6641c7511f20e9d96211e2fc46cd723e24e2c447cbb41cab11b05f9228c85d8aa956465070bb17e38c1ce48a321762ac8320e8f843d1f0ab24e48a6211b1c68f8899071f410f47d49245512742fc274e305d8b13547185d8b71e64ea261561564ec9d0bb1562c42ec5593a6a8618ab38d074b420e47c49d3127411b1c65f8ea08f1c65f8839769d96217e2324c44c4f344c35d1b1aa2267196e6088f87f09723e71821e8f9c6618988878f347c44cb391f38c619460bf46489889a6217e35d1b2dc46c35c8f90718c2324c4bf0bf47c47d074fc1ae8391f2942368f8d724c4644fd070bf4c410641d3f47c9d10723e719566685d8489560b7156b393611b59c2448f2fc2dc879c61223348d9ae24e43c73873855a9e4d8558a98c31e61dc9d0a9a4e39d1b2fc0912c4498f3236559ae98851c319560d224438c93a3a478334ab35d07454c9)))
(k 9 12 0x1921866c8c14c40919865aa32ab879a4e0cd0b9365310e727a25296a3211e1ce949260b712698aa60cd4a427a2e45b9820d92dc2e4e7335313cc0b119a4f5334642ac998f324e2965b86c8559292a627a7999a73a62a793617254c53d2923a4cc23c50a461622ac2ac4ccb90932a6ada7a05c95616a94a7aa7a6213126648cab1332462d4b90479312d52946413a24655ab22465c82d4a14a42e45a85c9ce24c16a558e712924d530419560832ac73a9e99a621822522e4e71261ce26220cab0419564a49ea9e99923464cd29c12723cb509d17248cb709397279818216a5ca4e798a988c93a1e625a46426d4b2463a9725b99a1822e42e4b705caae25a93abe26449c5ba6264a2625214a14a968162998a34b4e72e44cc474b112912d0b92329ea667398209d4cc23a4084a4a12940fa5589693d4a4b52c417217251a5a4a41724f4b3a5a4653339ccd13d0aaaa644d270a99568e85293b176266558b94b4335293244a45c82325853b27425a5193d2e42942853d0a1335291bc2e42942853d06c96a66a5241828c28cbb23cab30d07)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch196 : ClosedState 0 238 (0x102000a0c000000000000000000000000000, 0x911e1510100000000000000000000000000) :=
(br 100
(br 107
(k 9 16 0x25249424cd5094a8a1234a5251294f44a52f09da8a90851494926898818d92764a41b294a4a6693e2522264789492119a25e8988f2464998e06c93e19a49abe26424a6c8930cd4cd2926c364608928d528a9084589344c51440cc112313b40d214144144f849482aa213e6093a1368d8c7334ad06ca6644c8186a92620623c24d3d0498d959c948cd0c14ec9ea6a12124c275034149f04d46aa664984a54509f4d4d914b14513a3553340c9b2c41034ec94a8a1134b49084e8b133535040c994b4909aa09d1213354512d0b14844ec96858a0666a6a4f88984e91e129514484274cd4d49731cb905c86ca364b494a5e12d23e364831261b291a4212923e4849311f1b29196228a2924ed21414ab11b09496213a668408d51561023550f2529d92f24c1363a93b04da5e37827ccd0b119a4989088d99a4dae61292744f83052926d4b4cc13aa48668828cd2749309499a6c82ac82a921566ca5e918ab92f44cb7)
(br 99
(k 9 15 0xd52152d04aaa248ca90b715a6684a84a9aa414c112d042a5a4d88289d0a591d4a4829365b84f50510316524c9b1651c640cbf2a46b04a8bf09a99a5c93a186568619032ac1325b897892a425582ad3f0b744c484bb25413b30c8991613b30c81956568998e32065f8b21362fc2140855242152d206319365c88984b93f4ec30c4da0a5b8d6b384985f892a0a4e889903094a8a7184ec81aa2305652465484fc4844850517e9dafe1232065f84e9454144d482a423095619a15213a969021aa2548289195224a2768299aa88494892a29084ec44d2921426455a5a6096e2522644e9723e82aeb28de26c3d923129037aae8289b44c1ece30949055144152324c18c414c32b42a42a4950a9414bb090a5a1132424a4855144b490a6a5c91e2be0c15142a2274a924d3313d09795249a3612124c1823548dace4742a5054cc274559861212dc11e4fc97a0a549c69d8214b90c32ac4cc9d96e1862ec2ca42972af86093d13a9fa5a1562e417299882a76b3a06988548ad15627a1564a8cd55c1212ac9309717271a361561aa948bb4bd1f)
(br 131
(k 7 11 0xc141430ccd0d92fc414588c31331625f8d604193a5d88d8c31c65589993e05fa7e558619aa13f2ace313b17e8d8b21523044e8e31862fc6b59c1054a53f1492a29d89484a4bb4942a2948d5415330cd182485350bb08d8c32fc909562a2484b94b47d0e30e34ec5845c8548b1172aba6625a0b146c9312d12d4ec20a41a7e71956156274608568b10c12ad3f0828b127460a666182a44e89e9564a860921414364b12ec8f)
(br 91
(k 9 15 0x23a42a5a2ae4eca904a9454ec969820ab2fcd911b33425a9786c85fa924bc4141624e92eaba662464a48e84a48512a969450668ee13aa4a0a9f8828474854b413b514e317e5489d84a9454b4c10752766c85045889698294899a3666af2358618968d944c2ac25cbf0972e4e306690522624c7192e12638cab133054926ab8718bb4ec1c69ea5a4a89985884fd21414931051aa619132b412e7197e2c84c9050a58ea26482b2e0e32364cc9704f89b38d4b11b1860974ece32fd810718b652c5fa7e13325c25a71a96898d6b38668d90a913513a9689694524a6c902172184226414931251254147720441440871a76548254932764b4cd1450408a94a525365510d5152334514d92c4276a889d8d953c4154914925a2360e32ad3f0ab2ed3b0a29c66cace908618e3094a4a156a290a13346c2ace308526a94a5a276226948a49366c9823e8252415452a24e8415451265489e98213f2a44d4c1094a0a66838d350ab1aa27e71a0a90a7614b17e9993b13b4fc87a5a2ca152a284e8b126c1c6588a9077274bf36531)
(k 8 13 0x3641824e89d9b24a8cd0499331c6a4860a7615f4cc719b2588608908c14141824e99a27620a499032c4c311b0719b213a38d032c4bf05889f23c24c304276469b25884cd5f0b092a2c53b13d4149f51412d56498ac217e2c4105214c124a9ea8a4e97608fa42334ad09d15a1134a42443d9c65497e3b84f46b19a11a3e88f15a09d4b46697220a18223c304b98931c68fa7a2e4ab04a860a0a47866a3e11f4f4ab08fa7a5c98612a092a52899051f44f42551309d1828291e5d84a53d1291c697913094a4a6684cd291c62750515a19a5c8c30a913b2544a51309495211e4ea0a5d8eeab89289484193b38d0515a13d38cb113b09d19a9489692119a9a97212d3648286c96212d2369089a9452c4485051844948d87308d91f2b49312d27647ce34f44b438d212e4ab12912a4941c69d9034145689d84e8e340c5144e8e3364b112d13b11b4a5450998e359c40d314d4b92fc97)))))
(br 106
(k 9 15 0x8f90225a988ab08715612623e46c8729ca904084352d25ea884b48f90e9896a6184390713a2065584f443a5a27a21d1f29cc10909522c42d4484a90909265889d851a5a40cb959c31c5a8a9162040a5a4547922625a40ca310722a14653a4214e454b12e48f0a918615263825cab0b52426185194e5ca3e568204ad14e1466184cc30c51a7e09331c23c8f9869690225a9884fc8701dd1f4fca3544b501c6a4a7e4cc9301f44093f24ca70932dd3b0a30e354428c4fca75151f09740cb1043a7e2ac2c4998518870932c53f29c48c1268293b4cc2765893121a9f96e09f91e47c8113f4c429c56aa2639528e89a93113d2625488191f2c440cab84b49aaae8f896896a524b97227a4ec5448da6208708f4ec932c423e908a31c65c89e92125a47c4b4e3304a709889491b0b50f24a53b2c4930aba965196e12d2b427696843a624d4b504b4a32dcb9021c9d2d4274b7304c343c2629788713126c5584d8ab08729ca9099a2a4ec8f84da0658822d1312113d25e44d5714e4989d887923152499625b82b52d12f226274b5043a0626c5584855113d25e44d5714e499526388a87308d2521cd3313312d26448458a76818908af8734cc47d2329c1165385388b2a4b7058ac623e919565c89682d458a668184d840c8f1365498e10a116548999365b84c49d85ba6648c850830b74cd2d04f494a964192347ca7304d7)
(br 97
(k 9 15 0x12216e4f826a454454bf4a4b743c12a4156109d25a11e8a98e5682b425448c93474c70a489fa5a47c8713341c21c5f92225a4f840d3f4750d12f0ee41c52c978bf2442dc8a93e11f2545fa3a43ce32d44d498821c8394620a4d4b74a42dc4ec8191f2b4c704d51f07718e4989f2d4e305ba6626a27d2d08e96a8f85aa068699a08f0e321e49a920e324d3b06689d51503056891926a485689aa1e28a485674ec26413a484ab28a5683345aa7e8e90f47c22a58d6112323e56866a3a27687a064384e85a88b4ec21e5a8cd11516a4092910f2744fce324cb70a2a761c613f4746f24d072c443416290a6a0ab2d426483a2ab1809a8ea38cb51dd5702652d274b712113508f4f53b41c9f0a29214ec9690307910748448c839462c48f04d4a31dc63a3e56823c27c518eeab89a89a95a6382c47d09dabe2ac8f21a8397611e26a4f84b44a53b1f49896e879721294cc568bb04f96e87848c8f21a21e4c84f8ad132a082dd0f4a427c5685b9768290a0b72b24f90f10f4d42ec87a529684d50f0235452b42529da1e438234ad31d1f05598e27c11a4f48718e5685884393a2e50f40cc1)
(br 91
(k 9 15 0x4ec519c643c56809b24c254e32265aa3a6384c424c898ea2149a889a0a4e81cc4da6648c8996a6b835d3312f26a31c1ae82a5227e13535c5051d4cd0d55c46c9984b84c53543c934ec43435c86ac216a4555110d29a475314b4cd09f9332768e894a1e12907722624c86a0a5d825c91a66276226aba7e8e98e11d44c13f4750d24c25231d1d13124d3b3342649d894a962ec2ad230a292955d131131212142349491d5142342ad1d1334a52524cd72a42d438d3b043d2955c2b49d08e90f13a49a766688a93b11519a2a49488a8a920426a9990f14948c9d24cd72c414526a99a762624852d15a0a33350f11b04e89f14ea584c9291cd3304291525ea4a4612f266ab89489a93296a266b9720b90952ec6ba6638c35c5f8b910f2643345d83353324644cd75042ec87a5209b4cc9191305150d262999132ec44cd7414851332261c69a8878d74a52d3044844853b06b90a978454b917616a3042a44f9726b8454b915a2ec4bc4bd230c14ccd723541071871ac622a98899a1a5c8668668b911ab395a15a5d898a1e0cd2b45c85a8c11724083054b0c11729791308d936274cd234d74d41464bcb914121a4c4cd0899825d90f09d13e26c91899a5e09b4cc9199a0a5a4a54a266ba521c624638d4d0e30e3534b5091a9a2b44a4bb08d29a4a4d75141722b45dace21e9884a53309d2b45c9ae9a8408a097246c2625d90f0792366ba528a96208793327e42899a4a5f8ad0a32261c65f96a14d276409291c65889d929151434cd474d9)
(k 9 15 0x908a327c5692e25e23e9088d86ca42919ae24241435cd92ec2448e84891d15a6c82b471856a065c94e25a4fc13296896a7e51a0e5f88291d10324647cad1ae13f47420a4a97635c4148e8499ae91847c91a3a8195263881820446a6a6c89a89929c2146c90314e11f48c4150331c911211232064389d9034149f11f12324210e2fc8150417e818d94d448c9d848a068295a10529c415072ecc1056a6648c242b39c609714e41d3311d38d3b0e309892327415a9f95638c870879722767192e1c613f244ab29d030a71c61c68f87182acad13d26a8790e09f23c27c4d48295a558e329d033040e329d57083a6624c7183d89892609fa62499c653a7613a38c4a45c8879c64b89491b17253a3e0ad274718ab93e27e13127cb913b27e7194e8199a0ad45415a9997602d4a29353346093e2ed334ec25e8a84eca920a2524bd152244848a87f53c48cab93b2520ad27c9d334930ab17609d3349314b15691a3e21e1224c50508289aade4f8999364789e87b1364e8a884d93a6689a91514e28a2423353522a4f972819ae26633408f205452ec38cbf038ca333413a8988791d13a2ad0310f38c43cb52465f90e09f21e9a91502629a91527cb933443c8e89d10f2e423a9d9c65f92e2424a42b44a4bb5140bb50494a668a87193f4750709b0a79364084cc9b4a4558998b523c1354cc4d50323c2d443d3526c4d4bb30427c4a44e899a364d99a097176a2824640c9d27c48cab09992223cbb4d42464f8479762ad152e4d7364b1)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch205 : ClosedState 0 238 (0x10220020c000000000000000000000000000, 0x911e1d10100000000000000000000000000) :=
(br 115
(br 95
(k 9 14 0x82882a1a4b40c14153124a4882acb10559828292d24a5682c4a9182494182828b1484f30c10ab21a18e20a86aa298860a4a4b51d09d1252e426cc73242b47991d0ad14120a7983654325a5151d204484274608a33cd5914512d2740a4ade515151454b49d12d2e4a33253b0810929052048309d2ac28214527460a0a4095a0a290231c99159092905304812ad1d04e96229c26483151159102419567984e89909d09d2e4833253302c4f31929088e8c94b43041467982acd9474810519e6ac8a289d09d12d2e4a33253b064906106558588c90b923c264649061593cc5651d2ad434cd5f0334ab4d4265230b913311548c9909191e20a4d49b2c422a4149290213a9a9560ab4149a82648348d632441b2478b91312464c89196220a24a2c4305052044546c866ac69a9565682a4b10a9182558608609569a8a2a4a4ec4d4414990b1060ab282860a6a55a667982c48b1361b251858a8a12322c4d84954328c9d09d09d1024d850c9d28cb93254f09a9052a44e8504a94345c82e46c90527a14ea1a6a558434c51634d44d44e8988a1a6a55898a1a829220c14142c5450829322c49d1352e4282414810b1a6208358d434d4ab2b42a46c810253982262204d9060912ac9352ac1594c4cd09890529c62952082922549b286a3a18a2769a8588a90d928d451450894b450d352741622754509d4d4b93253f)
(k 9 15 0x90890946087a429a821e4fa6a589b22422548289a9052c45c85884a9211629aa1e2acc118a13a19a19a5699213a6089e81e69a9b2325210b8a6a13a6499a5c812e27c6695a6480ea484d921e9a8991aa09d27cc92e4a31211aa03a8b19b25ca6a668414d90929611aa8289d5642b24c48ea0a4088284e99a4744f48294f3cd35304ab043d214d40752764f90f2429a96221e15a3ccab3545fc2746c90558c55d1d15926a17241a1e11d2422c41412c5310d9475052042c48291d4d4ab30462826a4f9722b4c723d43098898a6a668c50a28b94c4c909f0b109a93e5c99a3144b45145ca621724f9920a2962414cd18a324334314c92c69aa9e9f821e589214d42b4799aa0ac84f8ad2c69a956588495590b893e13e58cab4d4b93346285884d4cd2e42c42a47f092887a42a892d25ca332415a27a8e95213527cb90af892935334b9324c750c9b09d88e8f34cc15a3cd0553c4745884d4f34144744d4829e6408908b120a1629e93ea195613b2868e8474952645349a96215a4744c4a19e682ac213d21e14327cf34d4b9011e589055845c90d24428a968a295220a60a3a0b14c4928a2a760f220a4e85c9829989d84e8b928699aae26a21a828609332c54f3cc14d4c4b10b14d42644d4b150c4d53b43cc50829820c52a443cb151408b2864f89a95a5888e88293553c26a4fa86609561620b153c6284f81064f956b1a8609d93ea1a1e9a97209fa3a4c848c992e50d334a7))
(br 121
(k 9 15 0x2ac26c48430464a665597e04d9aa3254312d028cc356d3b26609b2c42c44e8b9325432fc9712125a05f8c12c46a8c94843252d50c27c2c44b97e13ea1a761620aca2a588588792a26a9720b94845142e51512d143454d52c4c905898a1aa6081aa319626493614522a5884189b15923aa19824f8ac84789b2c41364e8b9324bf4ccd701729a91d30432421c47505304ab1330ab4d49b50c052c9e9724f882956a1a6a10552c414ab0589052ad434cc4ec4eca1a6a09352ca1a666294e0d54ec0a713eb993a3049d83048720aa1a6a09d09309d8d64f982a584d4b91aa9e8454b90b929c4f962999aeab85f826cc109b3243046497e558146648519865f8ee0c127c4daae2624d44d89a9462c426a4cd1513a5588284553526417e8a8498bf4ccb131426431455962414156435054cc4f45ca6a6094e0305352e46aa7a14e1724f83246a93652d332c431452c4e90d26a60a0a2624d42a4c9064a664d97e6ba9e08ea624d4c513d0619623253126a5f8146ad97e9d85f8988b11353041329a98a53a9e1571366084e89a9721626294e23a4d425c53887136588c92fd4343c25a6a8c50d51720d54b4973240d54b49a90e25cc30a093a14123d4514126a5c97e135314434c129c3545c86a9820c928a4e8a90a31ae2a428cb92d4186324a33645649e9829aaae1623541563146094e1622fcd74c430c5185149917e304a71ae9aa9e1211625c85894e0b935455c53982324ab0588c925c2c4a71350b91ae649062acbf50d1f)
(br 100
(br 107
(k 8 12 0x274a28d513b31c364a886ca6a28a35487a4a9086c82ae4fa6a4949d0931366399a1aa13a1526a9260c155c9f1451aa13627cc748424c4f81cc988c127c9d18e6684e8d513631c45431cc113a18e6693e8295a12d2644552118e02b515112a7a421214542244d49d55c2241069a93aa799a4f972105102a289d096a2a3142668a8969152423695a6a89d8908a7a2a1433548a91f4b4632e435443ca28305333546326c5142b49d0cd0cd4d45446693b454b927cb108296228254826c48d5f27646a8a10626c26445ad64e88f89d91f25c4d98e0c627643c8f92e20c19a28647cad18c8b2e4bf)
(k 9 15 0x13f22c22c4d9624e8e32fc27453c9f9b226249490866905242a189526c4fd1f0c3091182588488953644b41b28e8bba0a9fafe13a1b24d84190227e458c25f89691f38cab02e4c513ea786a84e8d52b44b4b906a9462e4c347c26a4153f21e27c23e51972718548a307d0a33148f93a0fa26a8f9721354fc8f9c615228c24aa0898841902568a32744b48a88a92d2624e84188b2b4518568a292125a519865c88a89893a2a4519c6b397e3b84fc8e882a4a5181d44d49f93251827e5189a99a419568f84d49920a23e5589293e7189993f0b928a4d43545ca7e0d528cc347c2649d90513e11f28cb938c7755c13a568455212e44144155125a51822aa1a4226221e415435449681f498a662e4105185672ae2e5432ac9b12d0a9146a790f09d9622a24b4a35144cc1163b88d53c4550f274514242a1a2a28a24a9089884c93b50d1553c4549da1e5c97e0bf1462e49d88aa869686284fa8615128c82a4aab83153526215125a518bf50d0f38c4c4354719434b43545884b4992e4c30b91c61351325c84d57113271a865f8242a19c655a3e4b89889893e19a09099aaf93e19a55a860a915a9985048aa864ec8292e28611519aa1a664d84d88aa865597e1430bf4eca904fa8612119a4fa765c9c615212e5685f93219a2fcab47cc7))
(br 106
(k 8 12 0x47c873041352acb91860ab2e46393608f1352acb918ea1825c559721726185498e8f95a1620ab1365896a2ae60821ca90c126cc702b4c34b418e25a619025a8518c518e5482acb52c42c427a4395230c48c5a8ab31cc147c12d23e5896a16221cc138d1d11f1c62a410e478e32c411e15271962628478e323e23e38c7702868fa5a4c92e5c84b85c8c147cc343c06d4b44b4408a923cb10812420da28a90857d3314543c2053b454549626282643da964f490847c878da13328631853c7b4ed21040abe1029da2a5897213326a588a592112122a2a4b131421c4cc9a9252d429e2d48f12d266a89626093616a1366084f4908ca1268f84ec8f90e26c13b23e438d626c9355ca931cd7)
(br 97
(k 8 11 0x2acb182c4ab2b42c50f09f13543c2b448c9f1dd571512c61722c50f25c1b29a89f96a31421a4c85a8c52c412e5c90d18e9aac6090a6a5c8558668b151487060a824d448c9a9326395a1352c42ae9a82ae4391e58a8a26a5ca1e15a2825a855ca336423c3655712e5886c84b85a8d9182ab91e5586c84b9560874fcb54342d411e5a8ab304c74751f02e4a31dc48c9f91f21c4345c92e047c87274b10872ac4544b972b18828a29052c42e47708f9624395a13b266b3836440843956435674fc102b38ab0b51b286a3e8e8162988bba6a4b8a28b952c53d3b43cbf)
(br 88
(k 9 15 0x4540872aea19566088e8968a943cc5135047aae2a25598221e6284753f0ab21ccd26c2ad1f087a6a087474c1096a1e6288e855c9f0a31368e84b44fa868791f21ccd38c14522c21e8a8d910f23a608c647829e4595a43c9d09f91f22ce31050d91025686c8829028e95611e274558e309f93a23c2748b1c61c655ac613a2acad08f15638d1d11528a2864788a8b527471a1e4381b231829e8fa6a4e847d352e4ad0a191e47c13d50d1f38d1d021d4323e7189113513550c9da2a8792e5f87182b48b13f244ab02a5454745150f3142b42a51d21e135474878e604748b4d54304595a2d24f49f53c8f84584f93616323a9aa869f9560ad22c13553c26aa7a1e98827e5584ca1e9aa864f97214b08b2ad3f13126a09b27d4343ce33344d46285691d41443c4748792621e4388293e47820a4f54f27c262335052b44fc8fa3a55816aa585a9568e8a1a1e719825382664da2a4144ec4ed0f13b1220da9891d414c10b393b21e908565332624d482a2a17e6098a26648c878a790f26c2d44545a9022d2276909526289a89aa1e13526cbf09d96a2769a89da0a4f89d90f0a691d59c9d88ea1e62818a9891d2045449d93e82ac26091e0b515243c53c879364784ed1525a08791eb184ca5a5a823d632a4c509693e25a3999aa284782d49a90527a4793e048c731265693e6683c89191e21e4d97e4e84555926a2662424b5431211354554f0a8a868f8c626a0baa9e9da2a4084094e26a454478972fc4b44ec66a8a12357c9d8a7943505150cd08f2741b23a83d99a50d4f4d49f2e4d7)
(k 8 14 0x1350810813642448e826a469222b412254a3a6c90e12227422a4888f88fa6a569725397e11d2fc498499b209193f2fc7188ea3e6c90e1b226c2b415a6ca3a8f8e355c23a4d49197e13e50453c8f89ea7e9a9725399a19a41450450c9f91f4d48290e05f9029a89929c11e21a4d8bf41423e2fd3f11e4384d4b929c9104789b50c4d48293f04d49933411e50c4853120423c98a4624686a0aa794e4f843853a8208129d3505f90224c43827c4c4815fc9e94e8295a1c609b38ccd0d92fc2fd050448d909150d3f08f1354fd1f21c2b223d0509a91e26a6c90e19a27e2464d48f21d1f55c4ec99866840a0a26a9ea8609eace4c4bf10519a4d54309a99a2fc544499234150d0bf19a71a7e2464d51f29d1d3041252249f15a0812251d0cd13a11d414c129c0c124644a3a5f89a85f8c12b410248c890c129c52c21d432fd1d47cc7)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch214 : ClosedState 0 238 (0x10200020c000000000000000000000000000, 0x913e1d10100000000000000000000000000) :=
(br 134
(br 108
(k 9 14 0x1825f8cd4d426a60a0a08f97e102102829829f90e09f93311f21cbf4d42fd0524412e5c84d92108f136829824f882847c874d428a82810e3053550c8f13547d572ec051a6a47aae0a921d1f17e09a9225f99a135246a5891a3e38c4d44fc872fc204918bf414c14742a45c853c8f90626a9988fa465f8a792923a414cd35c414668e3090931314414c12ec30431460a7e24628c988c12fc314609c68e896866a6610527d230918cd4d42fc66a5209f48d0553cd72dc2c623e41cbb4fc13e9991523e13e2ce9f82545f9023041824391b2451f58c47cbb4d421c2044e8ab2fc668102839463349f0a32ed290910e320e4f8839768285f8a592338c21c5b85b8ab2fc2dce34fc0874fca313512e55a3e0a34fd07474c3022a409314d44fc8aa52414bf02ac2c6a1a364553520a5f922066a6a5c93e1232429f8156b385c56726d430a347c2044545853f234bf4d41525fa52050d4529a9092909093662a7e82976054a3e918519051052fc2621564897e6684c4a93153f474e7)
(br 96
(k 9 13 0x79a0a48c0b753d2952c17e98a3617e29c474c71ae14e35c27cb753c30c6aa0e99827c41cbb19a475051431c614e79a9620a10529ccd1c61ae5b89f9aa9183343cc5ba0aa0866879866a8613e83a0a94a66ab84c85fa522468e8999292420c5484b9355490a71c633418e4da0a09fa0a839762662464fce310541d1d12923a20a474a71c613e4cc919ae5b82dce30b541cc309f89fa965385b8999352528397626638c83a3a1310a731d4b05398e4853335cd505ba0a1052dd1b09f23608e8aba0a4fa66b38a589491b09f4cd0553ca70a70b727c3544f9214ccd73cc930ab05f9565d8f30d71e64c82ec6b8f31f413e2ed431ae5c87997e18a66a5216a2ac52ca702dd3f50c2ac5ca0e5d859c5b8c752cd70d72ae799aa9683353525204ea7e9a92215226a48448cbf204bb13529626a18e9197e1235149a99a8e8204b520e2442ac4a455a0e5d841c6393219a55a3a6182a49318609f9264394e08729c4d4909565d84a85453f0c74a54b47425a484a714b31cd735446c4b4951431352acbf0a2a82355213cd1f)
(br 92
(k 8 13 0x25a9890a24410a4097608f92d204bb41c2442649f33446c4cca492d12347cbf14126a4a4cd35c25a66813525266aae99855c9f48cd72dc22a2d4292a791f25c16a4c89d41cbf02fc995242d490a3e4884a52d12141c9f0204ab41c28283a425d986252132988454b71292666baae26616a132629154d417e8aa52a48504bf2364851f3cc09d5142652d2fc2824a4993341326689a8cd46c9092212926a6693e0811510815149091a5f97611f24246cbf3cce709b15205d8d747d510d70f25a8538bb1310ee6ba5aa588f89715f29c23e4fd2d39c286ab8a892d47c22a4fc8f92d204a702054323e969ce5d89891f3cca311f11f25a5388f92d41c25aa193f39c266969ae2a24ccf3484d5)
(k 9 15 0x48c1dc4f9e62ac1ac9352c26246cf309f48d0504f8d7414c705ba0a20e5198608a9052045152339c47c48ce724448c5b9ae23e39cf32fc30cd50f311513110e2fc48c8a922474e71571264b48f8969ce25a4549514b29e25a8f88f9ce3b9e65384b45049893a6b89682554f14e2fc73a2a28a5042fd31274f32dcc50d711d1ae8f88289f053a3e8e84754511f4d4829ae63841d2d0911411568ea3e6185392d23a28207713e9992355cd72dc5045044fd310de48cbf08aa8241491048ca72dc9f04155111f5043145f8a8a8698a7e8e9ce6681264d8d711f38ccd0e30bf1c68e819aaba6609f55d2335cb71490bf4b48f90707188717ea489f88da6a8f9221c626a41d2d27c27ea48a886686390754421c838c75053f47d1d30c2664c424c1869fa3ea8a3a25a25aa893135cd50931574a417ea4a661aa1aeaba5a25a8f9e65a88f92119a1ae20e35d4904fd1d41c58c919ae8f97e13527c8e8a497e23a8389f93512320e2fd1d1768f826c9312347cd731c1232fd1d13504d4cd55d3309089f53d2335cb71512623144fc8389f9312d420e498948204a34fd1f16e31d514744d49493308120a9f93109490724c14e31d291590814753f47d5108291f4fd212ec0c74cc98898aa2a592135cd50a0929266252a796e14f29cbb0d70515572748d94e13610546ca594e2666b92611b4c4d53145044cc8da621332362ac5ba9ea497e23617e90a3e7989891f2461024c482a7e26a48d1b04c43553559c8719a20a2524c451466a464c97e6286385f8a6932414c508f98e13550c9197e8d9220a19366393e23e14347d23082840931143414a72fc17e50d313153f4744d44749490a08e90a438438bf4a4c505744a4814fcbf23448450c085205432fc12662a0e9fa0a2622b24c450c8f90720a8eaa203155941498a7e909aa5d84c48f88fa366288f91b2fcf339ca9))))
(br 99
(br 100
(br 115
(k 7 12 0xcd16e04f9352e46b2422544b44e8a912a0d55c428a5c8bb57d210ad12527e2be909352e44a4b73349b50c24c8d825cad176a1a3e04b49aace4c49b4fc8f8568bb05c95a47825ab2818d25224b912914118cbb26d4304795a1523d825a2e48f2b543176999232fc24a08913a5ca5ab889911d0a293e4754304b46684f9722dc6b50d7109326533047a660934cc9955d13)
(br 143
(k 7 11 0xbf08514512d0e333535264b909717e11e0d518c97176a188e93511b51423c4aaca4984789a89525c4bc08f4ec7b46cbf38c17623d4325e9195217e25c23c4ba8617e112a18a2a464583193f246246479865689085699a254121224c341c4844d4cd35c0890fe45a861164bd232fcab)
(br 131
(k 8 13 0xe324a46c2fc5585faba999822828a83345c84b89b2a45da664fc0cd2ba4e8ae98299855860a3a4a53f215570c109e9364f83e89b1ae5589a92127e2962ad332ec9310528224427ca9099a4a2744a48e952a884a8bf0ab12923c6ba7a24cc10a089110524a4ea6617e4151b4543548a86a91557c4f4ab20a90a9223a414474718ad12614b2b49f1566089e90504ea6646d350ab4fccd11b12906b9568da921ae46c408914d5154ec4d46a89e9291721566a90a26625238d3b45426c558b93342ac5cac212a176898a19332265f84291511544cb920444c102b28d5274454cd5443542255904949f2e4568ab3352104d51d2b42fcab3052d)
(k 9 15 0xa492d12927618296a7a22a28a4553b25a9084f83f89d1766192a25a1568d82ba5153d12a5248509f22a22c2e45599a96a864d84c494a8605d93a305674cc91822a94a8617291a9203348a93a305674cc0bb2e51550d3b03345c9122628aa861764845fca1a7a131102429150f6484b94cd2d2fc48448c998a19235248502ad2150c2ad334ec22aa181825f8cd242428d522a99a5a266276a592119a19a559266b82769e90512351417ea290546ca908aa7610a4552d12d22aa49727188288f25226a2542549f0568d61764a9861250c14cc9490a23a2e466a5a4da8612927460860a661155044882b53b25260a7a15a26a5c84e9564a4cd09d15a829ae10523c3052909d04a88f24cc152c4143049e9054a4b7094a7a26a669727184542a25b8b9182969321514cd0544d5705592614523aa4830cad0909164fa5a0c14f466890a9227a2744f4c113d1129089099a96936a184a82253324642899923414304829672669d8988c108b19aa184ec6691299a5a5f84151d09323a415231590d526ab883048913a4ca5a8982fc24682882a763181ad3b11e4f88289f26c4d48289f246499522924b44c89693604ea6a9693e5c89e92122624244c91a8a24244d350609322969d92a1312464e849952485052dce34fc2624fc4c52924c172a485ca5aa185d89b13d2ac07b1369e9562924b5434cc2ed232fc15649855a5a4a4d709920a09f4b44f49526a131152484b74153f0b71151724f8928669314145f952949c615b2865451511504993d4153f55c2dc5c85c9324a52d44d2f))))
(br 96
(k 9 16 0x12629c4cc9f97e26a8f85a8ab30c17e559ce08950c838a7024d4b44cb718622673829d3b044c9b2dc931ce8285a9290c3214498899ceb193e26a10a10a4d51f20e6188993539c47c1354ed0712315d242a093520e8f9862464d4e72344fc9085f9074ec4ecc313322673a0a5682dd4b0828ab55d3314127a4c4999261c62962ac5fa6620a2fc838e305a9aa47a8a9d8276838e330c29cd51132dd2d0930a693b24cd50871262b4559868f84091f1430286408fe55a665f896813e568c54153344ce714312648c5b88f8e330c41c12694a3e6a88f89509492350c719070d547d4b17e1aa9ea8a20e38c2045ba861ce1566aa3e96a922862964b5070c525a8f84ccbf22647ce74d429c83853a3e21c48c48ca72fc2fc83a0a25a25a8984b49b38cb70ad25a10e15a24c48c8f2d455a3e12620a568ab41c1265a9c661889855a0e1568f889844cb541c930b73142ac24c9509320e8294e6a810e568ab2fce74fd1d08510524249824d3d20aab824d3d2428f88989b0a6899252a489488f4d4539265484d8a72d4d7)
(k 9 15 0x47ccd0cd26c334a70e72465f95614e1c629ccd16a4f847830c8f08aa6a48c5ba86a485f89aa0e15653a7616a16e4d4cd13f4c52d0cd14e0cd48cbf1aa13a26a6682d4871dc48c8f30d1f11f14550c9991304da864cc899022dc44d2339cad0315610b7505450d504a8a71e4224539aa16e629020a72546a8c50c54fd314b42266a8c316e11e18652d07226498c513b1867196a0e74cc29c930e70999ce8996e0c32548285a90518a4888fa8218639c5ba629f88f8c54d4cd4741332464e97e414136514829262b248c49aba25a14e8f8934d4cd05249aa5a5688295613a5a9aa6b84f88e8bb47c24c4f825466a868e8829768382251d0409055249d85452347cbb2fc47c469291514742822fc8126a4cc47d232742464397623a26c9335c08d20a5691d55c27e8e92625e23a4a41f50555cbb1c65b853840a0e25e8991f14926c26a388315592044fd311351022664fd312d441c8faa21361268f84e85b95a4c49520a2ae89a8a484bb09f926276a189fa2614527e408a1aa2838a282ec932860bb4fd235451f4744ec998438439768989d93113b51459444a6649824aa592f2054909293a1269989793146c2ae439135153515f18a1e48d923484d735411d0872424084f8d523a9aa864d89992315a2464cc9fa3a27e11a2054326648cbb2fc504a68908b1a369a8ad1430919269fa3a1260bf21d432465da3e08293e11e55d1d4cc4849b44ce72a408950d2d09b44c4848a8455294b4e304ca8626a2ae4b54d1328995a13222a26a9689089d41c4841024d4b52424553b1294b4e327c2049193524211e8f9072b44a49091f12141cbb30c48412126cc54d44c84d53d24213d242112264cd50c9b0991351329995744c9f03354313544c9b2b42049091f09b2fcbb39cb9)))
(br 144
(br 84
(k 9 15 0x4d4c915638c8d82dc6ba9e18231464a0ea0838ccd10f1ae6088d8a291b43cb708d98279835cc50d71e6609aa538628a286b98a5884f492a0e27a5155f12516e27a495071ae558a28a8a4a7999219235c79838d3f25ebd823c629763244f497892a666ba9e16e35d2335418a354bb1511071aa5887189791b25cc532417e979e682a9228615a2ec8784f90f2c428c5b860976062916a1a1e6a8305050609aa879e65383245ba9e1925183254f4cc224f32fc27c17e9f89713f2dcc938c2dc79843d352c45145591b08b18229e8d91e6482c462824d0f29c5d08b26624d4f354d74ec20e5d8d714511a4d4f30e318a20e5d83054523638d0f0bf3cc1e68d9ae58862862a7a06ba7612e35d413cd4526a648648e31e61922763cd59064a769e862a6a2e83253d0bb1ae43d4d0bb1922766b90f4d54f3551f0b71e61761252e4d70ad1761726b96e14524a5c9e6a085d822c8d9726b8568bb21e35cb706b8b713e5c9e69a84fc6b8f35142ec878d74d4b102dc83a7e5d8f34142763cd3504d4d722c4153f23c11f1ae3cd4120aa886b94f0f347c8b0b74fd450a888b35cab17112f4144b8b720e718719070a0a4a6ba36649b2046c559629a85591b414bf13504591e589053143341432ad053049f0b908398a47cd510512326229e8f9aaa88315350b14c45349a9b20bf2ad0504d53153c919aa9f86293511a14541c2acbf2c42ad05053a9e48cd5304bb0a1a76514314b1060a9e182a1a6a23e50c5149e8458c14d54f3550f0b120a3545f86a8bf4cc4d45d8bf1aa0a727cc150c0d55149aa768f9e60d918a4ec79a6a13d26a4585f982478a1843d4357c9d8a191f3cd4509197e8d8899830f62464ecafa7a07b53c9d8f34d4d5324e7)
(br 79
(k 9 17 0xd72ac7199a19a39c1e6a29b222a1c63343ccd74ec738a29150b720e35c35d450d71e68a8738bb1ae3cd25204d950435c968e70879ce1331e65b8e726c2dc53426d4f39c29a73a1e1ce79a8613f2dc879c61026b9b29a97227610e2dcd906c97223c899ce156156929450a2925364739720c34ec2ac5c879907514d9235410f30a71ae9d83aa5a029c8350d0f053a8644cf339c0a19ce5ca1e136798799ae6ca6a20e0931453cca71ae9d8478479560f32354536408f14e55a8628641cbb0a2933145156a194e799ce8298213622a41428d4541c28a4d5431331e639c9b0b738c4b4a291541cb90244998f34ec96848c7925a5149a915364b935c1ae1ce4889d8e74c5050e713d25435c1cea1a1e9a89886ba7636473a0a4787387309523c9ea8a1361e65390710739cab30414e8789691335c39c4b47394e13539d0712d35cab12d0d736429a43d3539cb90d914e20a9790f1351b2839c6669622be4ec41c2c4d71071ae6ca0a1b220a5d8414c11b25884ec829763b8589ae25a4d49289fa0a8384546c84a982589ce478968d91ae162738214878d950c1b2a193625a89897066858a1ea1858a26738589aeaf82c4e71ae9d84d491a9e1b2a18d7415450d720e22aaf89a89299a968588cd26a0cd50d2539c2666ba765c84d85d8b12a2494254929354b50713b25a1514ec3352d2c46c9ae5586c94b12d1b2878ab0ee25c3649d9050851053653f2dc156969430b117225a559054fd0738cc9)
(br 74
(k 9 15 0x15a5f8799860bf16e41d3f2ec17e4793f1760971c661822c4d51b27e4897e2ec694ec31430c628b753420e5d90f4d422641cbb3543553d4b41c611e2acf32fc12e3144d50724411b2449743c799861e6186839768f81c662871986878f308716e0ab29e6aa0e5d92608991e46c5597e0a73150f0bf3cc2445588f8a286d41cd52ece70a712620e618838b708f90e11e498b720e588838498b720e588a7354bb0b70e305391e14e71926588539aa8782349ea8a26a4151b0b114e6a9e60f33542fc5146aa0e11f24d0f1130989aa538bf3ccb139cc10e71e617630c2ece70c13cd35091871a1e5f84b825d1f3ccc30bf11324c9a84690e05f88f4fd4d41c514559ce5d96216217e73858a0e18279a0a6c8a28d50d91aa8385146aa8606ca8a355434fce711513d19a454839865686c8c10c13544cc798e32fc44c718f309130c234d925c4f42ec93105365070609aa23623c23cc12fce72c42142c49127e0bf57cbb0588e323c9712d23e839561051e63054925a39c4ec968e72fc4b451453cd539d13060a7e7196e13f18a828f30e320e4984582ad3d20a9f90a06290a5f89f9c69d86a8e31260ab0ab38c8918a262314d521438ccd4b438c6a89692e41d1f07520a3cc4b90736444c1aa969761b21b2a288f2fce728cc9)
(br 69
(k 9 14 0xad41c6688f829e3aa3e9a9ae24644c6682ad4335c7981432fc6ba769aa1e5b820e568f350420e5690f11f3cd3530c3cc0b7146878879e6538d74ec41c6b829d430d74ed0f4b4d502869693b1ce6a94e04b543276539aa6b855843d4323e539e62ce29c415071e611e47c4150730cad3043cc16e6b823ea29821ae47cb93cd410798ab3042865b8d711f3ccb90bf1ae17217243c8d2dc3045b9e656a6a1e6829b218a17e18a53a761c630c30d350b91c662a3e226334584c539c2dc6184fc989aa44c931451aa13528a354a74fd2d14526a1728a9b217e30c5c9450bf1869aa3e0d54b44d51f1b28395a1b21c61b2a7a361350a735429d314b46ca8617e30ca2829d434d429ea68a7a6a62a3e11b1aa538b74ec0a731412628ca73554f08d98a8f9ce87830c968d90d91aa87a860c31cea2a3e7996211f2b40e34fcc50f347ca305f9861c618623e7197e5888f8ad0418c353c8f91e28627a71a7e55838c3a93b1e6518eeb38478e3030d3b25a47c38cd9115226569625f88f8e32ac970f30968d950d3f062a7620a2acd90a343c10a364a305c946618828d948d3f2fc3643653f1e68996e1051e609717ea189d91f3cc6305fa863cc8f0d944cad06c96e08da9e4b48f89d92d23e44847cad3654318c29e4b4448d950c8f2acd711301d4d9122478d514511e5f94617e44cb739cc9)
(br 100
(k 8 15 0x1c60c52143ccc114f0f320a5b857c82ac2355071ce5d841d5f11b3cc3149a8854b444c9f8a0892922a18f339cb926c4ec2449304d9222ece71b205c92ea291517431412e2dc738d70d743d3b4d412324d490bb12e2dc6ba763650558425c5d9aa1ce24c0b71ae9d8d94157f0e713b4d48d304b105248fa8aa891b25a1b4525150c30d72264148a96e08a9864797e42846d0709b35cc12b420e9286ca0a0b123c1c62fd0522a4889716e29247c4d52d41c0d94151b35c6111f1c627e5b89691f41c4eca889aa366b972558a193b1b20bf4c417eb3a8673841d052761aa8f8505451aa2869291539c0f350482a8a6caa214339c8383551f1dc494495712b21626a8838d94d5674b42dc2e45055109b2c42fcd939c2142dc739595146aa5a0e741c2c4d94d42fc5b8ac8d941d054fca3)
(k 9 15 0x1ae0ad4144cc798e312e9d92d0f347c11a9a91520a105244f339cbf08f9074d48a841d3522a568a284ec8f9229a91543c2764b4bf09728a8f9e661838d3b0e347c1332465fac27384541ceb091b4d44ec38d1f5349143c1224991f35cc511f0ab41c41c2ac4d9ce5f899882a9228624d3b23e6b8518438d720e478a492d05ba9e739366a9761e617e6b826c8a9055b42c2828fa11e26c2dc7389fa0e46a8a5d821e35c9b2dcc536430c628a28c547c3ccd90a720e1124546c95114514f4951b35c35cb70ad09fa0e5d88f9e66183cd2539d4108fa0e35c6c835cd92dc22a5f8e325a18a8f83cc97364c305597643c2866c9e673a6a0f316e29c25c5d9331e66ba760c318a87a5a1224b443c798d751443c539071ae9a8878d73151f04d9763cc629ce08a92e878a29153cc6b9b258853827e9694e5185189f92d29c26d0703143c8b150c9b14f0a750c8f9467397628609714ea6a3e0518eaa19ce0971ce8f85194e9da1e0b125cd706ba5e14e35d3b09d92f28c53823653a76a293547c4949a9ce799aa5c847c4994e20a20e468b92ac61824cb111f11e2fcab1051563542ad6921c47c5c89691f354a714d20a136898a72dc4d4828c313520a588539aa8385f84d51f20e08d4ccbf2ac4146a94e739760e74d40e33154d0e714f23e4988f98638c38cc54d4b1039c831c610e4ec9329cd543c364538478514c520a4991f09b364b107b13612647ca7354d712d0d54c4a18d70a739c97850ca717e8785588d8b91aa53a3e29220a2ed3b0ab14e8f85585b9366c82fcab03aa6a2620d64c53b11b1aa99a0a2e4a739d673ccc1))))))
(br 154
(br 84
(br 108
(k 9 18 0x21c234d72ac35c7997238c1563ccb91254a438d2f58c324988648469ae669290c938c5c93a0bb1ce35cb10918e355ca791f50435c64a62050cbb28c5f879a26408a79920b71ce5d8ab94d35c1ce5d8c91aeb09620b1192a791f4c41e6a7a82b182c5430e348c7385b8e71053246b8899e6a782fce71922c51f22c2b4234c90a088d2dc588469926b85c8c51927993aa28a187707986693ea19ce1e60c911a2e5672ac3246693e6b87989716e10511ea18a797e44ce7066a9e17217655a5e6bac615a0629023b85891a648a79e60ee25e2c46693e6b93a998738d717e0a18e3324bf22c2e4668669624c49d43c47c11e47cbb1232fc870bf09b17e23cbb0b5474b10474a320aa1866a3e38c5c418a518bf19a9483154f0715c5051dcc90e3045923324bf2dc27c18aa784fa864d82e53118a05597248a865f82e4cd1562ce5d8519430cd48cbf47ce74fc39c2c46488f891963244568c939cbf0c921e38cb70bf05ba8687848c79a9a5252f35d1b)
(br 115
(k 9 15 0x33447cbf0d531411a414bf30423c53913053962414cd27c2dc5f8cd18256853c27d430a6a628fac617e4e8918538bf16747d63304bb11f25264848c9dac2504594629828e831460ace2fc1945395750c4141aa4e8c544d4f0c5182254324a3053ab61829d97e8f9e623a06693e4189e97e0b0a62314a71612fd5b0830832ea4147d0d51564a482a6212a1291aa4994e2fcc553c4ec20c5d8bf2acb594d47d6315d19a19aa782c4cd27c0cd26c2fc66906a785393eb184fa3aa185f85f98a19a4754306094e29a50cbb17e25266a3e91a7e13e1052ec3349f06095647a8620a083304f310519a2ed4304889f15a668c10952ec304f353ca70c90c13cc3248e8f30f3305650bb1564fd4305597623c6285d8c911e315610558c920d4314518279a9e5f817266a9e4a419a4fa0a8989f8ad13e29e27cbb0bf0cd27cc941d330538b297e8f82c4b197e1626692218233422cbf2b41611829497e64820a6088284a9aa6294e09b29c4ec6498a5f81aa628c129c4ecbf47cf346c29a24c5349e8cd58c19ab1946145254519e6a78798630479621365d85194e17679ace1824fa8619a0b11aa628cd0831261aa799825384e8a18f3304bb47d0f)
(br 143
(k 8 12 0x60a3a20e5d8669ae0629163051d05f8cd182469ae5882b45d8d74c4588c13541165186ba8664818a518bf50459c5fa622522ec4ecbf304f305d90e23a83841cab1451072ad1d05fa0e5d96214e2b415660a3a18210e41c53a8a5d9aa2522ac2522ed571dc29eae8cd41cc94fc16a6a85f8ab2445682fd07324060a8a3253b2fcf30535634bc2fc55a8625e799ae8d86b83346094e35c9308f19a518e30ab8ee25c6b9920c116228d4535423660843976192354a3145236324bf3cd0f)
(k 9 13 0x53c9b13341c20ab394519a719921e638c38c8f3541c62ecc90a29026a98a0bb2749189784e99a6489792335427c4bcc914b2dc629e66b89e8b90d54cc8d85c8589aa13e7182ec798f217635c9d4cc1c6588f343c8dad20c92fc2e48110f10f314648d52c545035c629e62366aad216e17e648b188293a46c815147752435c2c4d51c646c3cc1ae998e31e63689f85390709f35d335d4c105f8d72dc46c35c8393a38cc906b9562e419283a3616212e41cc938d753341e635d3308e97e38d3f0588d52ec8e835446cab4ccd741c06a94e2fc354d722c29c9f50d0f5a450c5f8879ae41c3cc28c718f35ec43d6513eb0843d431c617e41c324e31a4b10bb23a19a2fc478bb43c998e31e660a8a9d887864a0e1c618283a7610f38c325071ac41c558e308da0e18227ce332414e588539826a84e8e319a20e13e719920b73245a83cc46d0f29cc13546b59c47443cb105aa0e5d8718878e312913aa28ee236839921c621c23a6a94e29e27c6491d41cc123c3cc28d4525e1c69f81aa538b71e6a78979c687a621130b541d1d21e1c620e5d99210f4c4588878bb146a2887883976609aa14b14b53c236b3a1e539e6628628cd09f3042ae4fa520f3274609aa2461233354f11341d450c919a0669923cc7714f59c3249f58c2ac48c48c898cd324798ee19a4f93a053a7635479ace14e4a47993e60a661aa16229eab93a3041165b8588cd324304d558d0f35c93))))
(br 79
(br 108
(k 8 14 0x5144684a9051dc4143baae10f266588c9082a6643cc139c1824c449a7e4bc7989985c9e60c14147391e1922ac5c8b70cd39c4bcf34c54f26c19251887a964141e660846986438648c30f32e49708298219a5c9ce0b10b1122515052ac8788701928e95651887a9641443aae039a1e58828cb132423a43d6720a609ce478a28588c919a5583346091a43823a6090219a414a58f34a4116588468b1334b190f1e65c96e08797258843cb959c2ac08359d630b143cb9334829ce4da860792ae5884b8879625c8102505572d40f2ab90f25e5c9860972c4c901d57513a4b427451a7e14b4fc97ac65c96e7183245c879982a58a19691232e4b10c141413a2acb91221725899a1820e65c82c4c9182828418589361563245895a0b12b44197266a9e0b715a4e86695624625a5889695609d182999153ccb94bcd7)
(k 9 15 0x12d12d23d4312923a83827e3b96a7184555712d11ea188a92d12d4fc97896a1e7185da0e5c84bc899052745a85a824d6915a4e96212f13b3ccb512f22627658a2a162969726b8718d706b8e34c53b25a25a2625b8488b190f50c252a18a1a1e989ce5c84e8539c61262524750709493a6b8838b914e71a760d74a441c6b93a13335c5195610e55c8790713627e41c8794e718718b1871a1ea18d72e52d14f0b921ea189994f44c14343c9197253828c4d8a715a5584b5432e50739cb13341c616e6b89292625273808996e6b9024c4771291132b4931cea293a0ad12ab08e305cac2b2843c839729488385c9ae38cb111312a1c650ca30b92c49d4b42545c8b10b92b44a42dce30ad1724084ca8227639d310948b941c2b4d72c46d1431ae146a089da621ce12639cad2c49d0588bb27420e35d3b2ac2649d97248a2a1ce1152e49110527615a2525c9ce9884d8b91071ae274ad2c4cd32429c1868ea0e2663ccd70b916221e5944fc87962a286b93f20e43d294b428252c8791e55c1024a49b2dc4a44748796227a7994e11e20a4a4c9030c8f4ed1d41c2044e86692920a6489e92f226414f309d27620e949052c4d724c2ac282669721fc4146693a4742744f48295613d4ccb93cc2e50f05890519299858a1e17212a4149d1560ea8e85bd3b10687a864784f41414f450c9899a41972b189ea3a25a0b959ca7a66798498a6a8627a2e4f343ca7082a6610519299a9e898648515434750739cc1))
(k 9 16 0xcd2ac3351b046cc32d4669c635430c1468e98a0f331515096a8621e8a8c5335610c318a2768a89d88d8ab47ccd4c40ab88391f5a4bb09dad287a8a18620e354bb24c9d10f041d4513f38d1d176b489d8b1a3e43c4fc879c69e96a21e41c62830c8f15a1862fd0f1072ed3b0c524d1506a97628a8786aa3a10f2745aad29688784550f31411e2744ccab2b4bf12d04d93a2acbf2ece72c42621462c49895a13128d45051ac22c52d2744f44089e96227627646ce74c515073a3638cb0846c55a3e39d3133447c73847cab3340bb1dc9d083a7655813a5f94673883a368a922648478d51c61071c68e90f1e6b484793f0a717e41cbb51446c6a8648f32fc1626a97613f21c4750730d1f0b10b15146a8c914320e10730c648c51692c545044d692c4d510738d1d03246185d96ea28d5053a8a8da8638d0f08796e79a5a0d5236474878e321c1574ed1d41c10e8f896a261623548ea0e5d8276478e347410e478e343c4ec4f50f35428a46c6aa1e7994e18a2746a88791b10f354a7226246474e32dc9313d11a3242748b0c92c45142fc839620439068f84148341c5f93a5d83cd132dc1629d85d90e0932046a8bf3cc3cd050bb21e28a3551d1e6968354bb13b47487899862a3655c50d0f040a368f9e6b488d88781ec43a1e799aa9e94e7398215a2622444c4ad33455cbb02ad630ab2b438d0f2fc4bc23c5f9130b1a8a8f90e5d96216227e55858a360e31825a8588ab23648ac608f50c0b121d4547cbb0b091b1c658a1e61844cbb1560b550c16a8da3e619e614511f17e38d3b2ac23e558558e32c4970ee15a2c48d0cd0558e24889d88112f4b41dd3f58425d3128cc90c911f2ac1564145149b50c2c455a3e5d84cc519561332acb10ab04d9621162ce4153f14655922b184c4ab0c123444c4ccab2c4ad0b10b12acbb14311513a46c7508d09d28d3b324bf39cd9)))
(br 159
(br 84
(br 115
(k 8 13 0x146252324bf0b11924a80cd264bf4a446c9105fa525d821448c992fcc931413e1aa5da521222b43541aa49a9e5da3e18a17629e53a8612a1222ecc52fc4a45c8569aa8fa46a68315291620bf46c9499215a23e24647cad2625d8c93553d05fa824a435494a9e0c52fc8fa4604194e608608b11b24c4cd27c12354460a9a08f99a4ca8216e6a95a1235446088fa8214620e5fa5220e2825f96212953c47d23354bb0bb1460a350413ea1a524d91f13b2b223694847c949064cc918a3504bf3254508f99250428c48cbf20420e6086c97e5586c84f91f20ea289893d19a1b25f98a9489884d8918c516e304a750c143246a897617629cc147c31409321cbb14e60a0e6aa3a23a1aa46c5f81aa5d92683a6619a11d4a42448e8bb4ccbf1f416266853d3329c5fa6223a2522448e97e06a926839766284f84097e2ac2244f9761762ac2ecd54c42fc29c6693e09f304bb4a40d5544890c127d1d50d05)
(k 9 14 0x252a284a4719322ecc5145051a0e948919c68299222638c38d233542ec838e312322638cb71050810a19828297610212927a829828e9aa1c61c691905161282a28a19131c62dc4a48ea0e60992428718719921620a720e829826a88e8b70e333428a4151309f41c414e33246b11d11d0bb23a8295623a23a6084151313341cbb35444c71877094a7a13d56494a0a475073248f11d11d1766a844c839766498a4985f88e88e982838304474c529c47460a0e5888e8e309914541415691a3a5f96e0b916e568a28514812b450c83a0a5d8a18a1a0e8e9aa26648c4154309f15648ce30a793618a59cbf05fa5217e919c63b84a44e90a2548285f9c65b846c6a9294f48e89489491d5450541cc952441427c8e8b71051761268e9aa5380b520a949671925b94616e9997e17e23a498588829925182fc55a0a99a0e20a28a4149f05f8b720e8299271a7609123a2ec87040a3a8385a8e319a11b1c6a698a0c12ac48cbf0438a692691862a52538558bf41d1d0498bf41cbb2c44a471894a4614655862847491a522ed451dc3150732408729cbb0a89465c8568c90a1923544bb4f40519725395a32455c4390714e5da8a0498ee1064396a2ac0de519230a1aae438a1a0e5d821cbb020ca321c4ec932d420c9198253a3a6aa3e1722ec23e5d89197e4384148e97e1362fc2d48f2ec27c5f8a28a6a0a24cbb41cb111f0a338c23e38c66a52a288f91347444c71a0a18a5145151d0c50bf19aa2a5209b17e38d4915751428a38d75545051dc4a418a94a3a2a211b4cd491492a294a0a839920ab133246a0a3a28a1468299223a415130a2905324e32dcd9))
(k 9 15 0x9691ea184149d1452525aa0e094a924ecb538c07738c8396a5c818671a764b42521291cca72dce70a296e131514e72e42465384a49313341c4748289338d3b0e328a25238cb54b45144a50510529c4150739cb133429c838979051433348324614e44cb708288723c23d0730c4f423c4750730c5ba9220e5342d52910708113ab388391e8289491d048c8f252539072c54924c1265388e830c8f415074ec30c44d4d053907226a2889a9a588618668b750c30c58a0e94816a58a8a19a19a83a528ea5a2522624a5050449568e813d5151d0a2a0a28a8ea66b38474a290623a414a7a669882c6a2a521594c494a0a27a2ac415294754329c12611d59c8358c50494856567415330a29054a44f4564ab1054a51d50d0739cc115709313353c9b082aae10e6184a48e905304e708e90555c8f0e70b92dc9b50c11d23c23c93304668968458bb146a29722522528e894a0a6185d89498228a5c9ce83841ca296204da0e5899a24625e3345aa8219a94866a3a16e82986719b21821c69791313111d1131c698a5a23a6c94613644c305071c66684788393d25a4e83649b08f55c16296a0e5581b2ab9072ac5884ed2d2dce32544ec25a3649b226af86c89b13d38cab0d91324ec7706c89491e1828ea860c147491a261727189d871a523baae1434a48982146c8de48ce32dc1824e8d90d90931b22c4cd26ce751417624c911071c612224d511430a348d452742445899a13a4a49e85b894a0e49982071aae41c910e320e4ea920608cd4a5070cd38d3b09b15716ea185584bcab2c4274b738c08f2c52941cd9414c9))
(br 141
(k 8 12 0x488739e613612a3551f08fa7a25282a0e648252879ce3cc43c252879ce10520c8784cd6713b47ce73ccc50ad11f11f39cf3354a705390f2c412f1568284bd4d20a58ace79820c718f359cc90b112513341447d3d325070919324a44cd0509198a4149115a16723ea2894899314c913327647cf339cbf10f10509ea6648cc921e3ccbf1c65b83644c892a525f82fc993cc4bc4c9292dc1e648c4d8b72d46296210216e6089e88fa8a588a73540d9514b1087a8a13b1563cc8f2529297e28a2453d324d7)
(k 9 16 0x1ae558f349416e3cc8e9050c111d364c94956f04ec35d2f3252509d9828eac220a23a9288e96220a2e41928391f4755103249349448c47c6b9074ec3253d474c13541624889f13d20a25e41d25324e311f1ae0c523e648d72743246a86a897a4a6baa21ae20a2e49d03252535d513644944747989f21c3547994e2865b83249f35cc14a41928e848d1d0bf4a482882aea1aa4149d0c912535448c4ec919168eac24082ec6b88f9e65f828cbb11f1b223e798b711f2467397e8e83cc50ce72fd050918952ec35cb709191f28c2465da0a409aa1ce4ec55c738d748c28c9ea3e64aa211d47c1768382651d0538971ce519aa8fa761464f523064aa21ae4c8798d70d71e64b905355292c40b71ce24a6ba7a6489285d8c913d35d233540e714ea18a59e641d3b24a12a08535cc915620e4ec8f9233553d47410e14f3cca716e23e27cd752c2fcb91072ba9ea5260a8a1aa1323cc20c5d8f33143ccd539c29c25c5d81e6b39aa538ab8a727c15a27cc11927391e14e62a9e2b22529290525e162176829cea18628a71562c4274494973243247996e1921924b8b74bc264588b299215a2ec79a0a0c9314b08f353ce72fc18a588648d54f413e94a4a1aa4f41562dd290c50f31362ac5ba4a6497e0b527cb153c274559290c91aa9e813a559293246aa4a979ae0d72fc82835d4520a5884a54504497e829ce0479265d89e9ae6a82fc6ba4a1512ac3652941459c6ba9e24a13a4a50527cc941d3302e42d52928cbf09335c2768e8978c517e0bf3148f982949e62527387183051d0bf0f3305295141c65f8d72d4252b18949160a7474c1314b11250b14a44a41ce408b15144a4d922c2c4a28d927413a38c9513d51417e38c6ba5292aa21ae39cc13250f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch242 : ClosedState 0 238 (0x240020c000000000000000000000000000, 0x1911e1510100000000000000000000000000) :=
(br 108
(br 134
(br 115
(k 7 9 0x2648989091d314242494a312525228e9095616e89851d2108ea5213e4752128d072f40a15852913f4840a14fd2924a0b74fd2126c17a518ac9550a49528ea8649417a2a450a7e94a0e5d8418a3a862369284fc910474a79469faa29382ad611762a28e89fa4e9485b8474bd2ac102474bd28c2f4a389f97627e27e2f543474a9484bf)
(k 9 17 0xa38a913f23c6b859ca3a424a421c9a893a9e4789291d24e13e47529049c8307b27d471474752126cc11252420e34853f09093550c8192321c48cd70a8a6647429238d3f048a9299a4615146d2508719a09f9062ec8d3052151c09d4d448d3f2444d44d5330bb1254746baa62469faa227e9486685d91d3052149cbf1470609264f84cd47060a664fa9e11b08b485470a118218a28a609025d8628469828e84a42352108d474c127d43028c9190230430454a42a38999230a1a7e518204a94844a44d89f95660a3a5f854462893925252508c12ec4a44cd511824fd1d44c24a4854723a24a4844851d314e304e8c109d1829aa4e25249854460860a6a0ee4d49d49d13127039a4e14951446d4f1132a24d5272747709aa9e51c2c24e8c149c9f48cd72dc44c50c44c6b8e31c4b084f8d726435cc148c28e5f84f8bb09f304d749c13e264d7048a9e24e13ea79ae38d230548912fc6ba361222ec6ba269a84cd130ab13e6b8ba849c919521465b9325f8a19c68e84cc7d05fa6617e35c71a8e1ae2aa44cbf4d49102a4bf4cd1d4940559225fa6647410e2ac4fd4711d2dcbf04893e28e558b738c6ba4626a46c2441225f95699a4aa485585588385453f38c9f23a35c710839462ac44c8397613f2fc4fce320e8e8559ae4086b849a0e2acc14a459c1f48ea8e12748c12a5582149295610a494a920d470a30b710a54a3a5f88e8bb09f97612651d1d28c12520d4708b24a4993e8385585f855906a382dd3f042a7e55a3a11d51c92883a5220e2dc1a5470b748d3f27ce3048ca2a4e4a49f1272acd7484bd055ace25c27d2709092526ab385589f90e25c8f50c13aa892112524609d2a29aa4e48824e559224851d2fc12125c1424f96ea783b82844e93e5ba7e7188d83049f0c14745d82ec2f51d28c3045e93e90a7e13e2ec8e856c9f23a2ed3f49c0831265d9422420c124d2927d3341cc3))
(br 131
(k 9 17 0x514c350408114a7193614538ca101f4669c628d613240429c65094a618648b114909b11ea194239cbb0618b123c324324c30c923ca1305290c128a19a30ce30529861762c460a8694a3a15151492827d430e74cd2904751b39cbf05452546cc91410e71928d8a0a4e2aa52493a3a18a2fc39c27d432ec1bc5f838c7d11e2849f09f53c19a5f8a895727d4308515126549325294fca911d11b49449c14ab3a3a1454742ed2724a408e309f94a11d1065497e8da8206ba8a1ae9d90213ea08c10c519227c2046497e12e2fcd754c132588286409462c5152660a92fd1b52417613eb884fac213e588fa1611824182c51d1925fa8617662a7e9497a27e1434fd45050827d1d50d3f4a42528e89497612e24ca19ae6285849488f024d3f584a292a4f86b8142a69022c29481471f4409362853f38c9f33424e50d5f29613349c9f8c125454893893a8a4a49f2ec4746b9432665f96212927c628948a291e2c4c113f15228e5897e1434fc10227d3f5142a44f9331490a913ea1a7e9497673828c50976051a7e14666ac2304b10479761c651860a661464cd2725424aa882eca791e149215291c69f91b2a42865d8c111e11e1022661469f91e5884a84794260aa60854fc5d89f9621622b250982948948554a495952d3f06f29627e949627193e6482869f8c12ec6b82a4bf09f94a5d84747d11d50ca32042868e89f9921460a550c8b27c30450c62a7e5d86497e09f50cd74a48d810a9f99215523a9f906064a3a9fa9619252c4fc8328ce32f44fc8d82953f47414a4184cc9f91e5d828d3f23638cc92542940832868e94a8d8e32f415f50d3f057d434fc30447a4ea28508564a13045e8b0885294214214a118264a5238c9f30d21)
(br 137
(k 7 11 0x2fc192489763040e72c4bf064a4e4bcbb54424649cc90939e625e49caa992a8897879a4ea0855545474244798a78938b748c49c25c9397e2dd5109716e49d293242ce50d452525da6a54835d351250d74d5531270b09760bb48cb70a32fd3f1272ce0bb49cd74d54512517e2dce30494939ae1ae5faa624e2dc224bb17e25e49cd751410e628bf16e71a820919525f8a88c12ec48c588a535c3245d8529aea982dcc90d749d354a4bd)
(k 9 15 0x9196e0c948c16e09f2dd3f325292a42c2648b112321e548618b08919292c4c927d3505ba3647447410e254ab1862fc5ba9291855c9f05196e9f85b98a13f474bf4a4bd02f52f4545451d40c17a17a8793e23a27e649560bd27c2ce2fcbd09f30d0f21c27c454c90b143c97027ccd2c4648548ab14610f2463e93e1162ac51a3a5ea8e28e0a917a64ace0bd47426cc94fc52423a518892f41cc6189b1466493e5ba420c30f324e5b93a0811c64d8c31765284d9822825443ccc504789b50c71851c47a8626c244e3544c908796e2360fa21e8e8978e312e51c91544c92fc21e7184d855447992718478b70cd324bf544236a4a829a95226626a9481ce8e9352ad1b0a31512521510b7505552528d95224e064935245550504a8a8e39c9150d1b2acbf04190f16e16148cbb0a792315d5450f4a48d94a24e29e1229aa361022364897e559ae28e1e44bc5554754416e54a361512a414926aab9475449f43ce32f41ce4f8c510f30c4ec2a452a6a6483045ea8e39c53c61a3621e39c8f50c1e65b89f29e18a30443c73976a9827c549920a38c949c9f304ab0a796e8d93608128c22cab1763142dc11e40956608324ab2f42f4047916a7aa664823cc92ac3251b2a4bf05b89f3042365b8648bb19a5594214211b1567996e2ec09b176a990246cc529428e10aa78bf2ac2ec5591b294bd35c28e55851c9793e5b8c50a389716e649520b73242ac518554648fa4fa8e23628e4fa1e5e9c6908628ab88792e61818218264aae182739561571ce558c523d430ab18a04748750cab3049b04e9920c94bc439561352ac8e9ce5f82754f1363045f8bd35c31417e9789d94321e4b8544a90972ad573240c92ac4d49794127d572f4e340d25))))
(br 100
(br 144
(br 119
(k 9 14 0x9f29ea39234d431c494d54cc4c44585b871a620911c6b0862aaa83a7e06ba46a1860a66b994204bcb738c8916231414a978d54a4262a39230e34bc2a438c2dcd524cc55d42c4628919434a48b12f1231c6a384996e1aa38c55a0e18624650c0fa51485284b70999231c65098e0e32ad074a416ead85d8b74bcc54fc4fc38d2f13f0529229798e266838d70a91225841c697a4a28a2a4ad0a90ab162489aa4982ac6394a5140c74bd251aa488928ad091354a9285515242ac35c6294a0a28e3224850a50a39c6354b12446706286a8e31f55b0d518e38d2f0589266b8f20b718e494c3023a449566ba860ad14a2ac890a392230c354932c45842dcd53157522c0ab28a4bd492842dca3a861769882dd6115a3542ad4335d5106392f4cc1aa5b8c730c2fc559c69f8a28d528e0892144a4a12dc638d73053b02b4d530c1c65f8ee28a07b122589c628613b53c26c71a623d86a8b08d522c6092255a8e16921e718bf0b4a9e2a2979564b85683049f136589450b1354d702a4568a54bd510ab4c44ec5249d94b4bd2531d03)
(br 131
(k 8 13 0x5893e13ea391b0c315627c1cc4f98e9988d8948c5091584122558b118aaaa7e0639aa46c49cc14cd7328423a1c618638c9314258a7e2a635415a354a9aa2454c72361152b46a92a09f09f1ec236928d52448aa8e2a204d9aa58a36a995699831c5d9421c646ca913f236b082b2ad838ca32ad3f0a79528d90a13f11d46ca93552952415aaa82453f58418e3c8418c70ab38d3f0ab17e8d8c20a18a1304ab09993f2ad1b13f156719120ab18e9985d4ad4d51511b1c662858479050d4921450c294a30a315671ac29f8638bf07d28635c509568d8c14a4bd)
(br 146
(k 8 13 0x14f1c61312664d94328422c22c63a360a19362fc1365095635d470ab0a93547185f8d71c663a5ea88ad8d70e34bcc55242ce18a46c9753c0a32242a4c508b1829391e18e528bb2fc50c53c930bf3cc294c535c0f223d750a93142a51b38d3b0a8a8e46c46c24452aa20912ac890548a546cc52fc0a117e489310932944bd4954417e8d98a6b827c5584f96e44854831d2f24431c14648a8e98aa209128cc538cbd0ab1aa1dc17ea98ab1aa1521ec489c64b825c5faa6354d70d50d550c28c558c72fc28c639c6978a98a997e12e7182fc9aaa6354d743d03)
(k 9 14 0x2b46189f95625e4ec5088793f2f49f10313b08e96228c5846a9568192204495522cab1511232249f0ab15127d1d2f54708a84fa8e9d84891540c9713b09f27e5089f85193e5e96e15630c4b85451549c2ac3549705e915176558d551c30c5589f12e47a8614716ea787988b1531e653d3f08b09f29e18e66aa22a260ae6508a28ad091354a386a9620a9354c510f0d551d1552428ea98548b151459c3048a8a9a9ea395631d0326c0f32c46284baa618230c7991e1472c45d95626663a761521462ac204ad4546297a1022764bcab0a31624b8c740cbf13b0ab2f46390315318e3c83a85e8ad4546289d89f20658aea15a2060fea186a9e68a8c522c28481858aea27640c244bd5842f4454cd2b4162489aaa883a831cbd15318e8185091ea8823c4fa7623a54d032c4c135c1154ecab13b27c27640c91143454970a90a12f42a45ead213e5196e2924ec2ad031751aa2762a281a8648809f2456115aa885198a5ea8e0c52f418a28d4718e8182a4c52760ad4546297a28e15263a06ba86393b09f16e13e2845698e16e5197a0a7946a385f8ad31d035452f05885697a4f8770a8a920a350ca7a064b85e824c47503244b117e09f2f423a488bd40ca351d0f0b118a0d524451c5b9623154905893e51c28c5496e091544c74ec28c63850aa21462dcc52f53f38d31))))
(br 148
(br 119
(k 8 15 0x4c4bd055942458524a12629f83e9610b7354266aca4a1aa5884d53113117e16e499322661762665b8a5262a48999261332dc459072852501dd492dc589aaa881562dd49284525310a103b9425b8b1355452742624e84c49d4cc24c71a1e14f286408b11331c631d314fc2f414f1c641c7d214214d524a5086a962ae855c9716e2624e8ab8918a117e38cb713d26263a7e16e13a639aaa2841d550bf1c641d3b09f2f41c4475492624c84cc71a921574cc9314f0c726c83942262474bd4941dc23c9892610724c718838e31744e9426aaa25482864084ea6213f264929265b8a90494932a430c0d72754b44c2048510f24cb7162ab820e63a4a2c438cae8b130ca10d70c72a42c49a98614b21ea796e16e5fa766689885b99a28a335570638d720e4784c97e2ba2a4854ec133224b709b31c16ea78891366b85d8a99432ac23c31cab30c2b2335254cd0728414341c4485148935c9f0a291241ca12f4c1)
(k 9 14 0x6085ba62a785ba861312dc669c60588ab284cd0932763021262eca895d2aeac84499a509828388383050724c41ca29155241266b8e311518283a769a829e2fc71aa29282a292a9e50c13e3b9c6ab8ab85189b53ca18545252fc53c4950f14555ce325c4c4978918f343c2146a8bf38cb70a10ab0a5236928d5545070509aa0b7284c10998a30a33ccb74c455c17e9896e7185589f09f156a7824cc14f41567184f8ab53c285430c14f5570628de2fc5585093e0a111e55a9e9d8a8a9283a7e1c62a283841d2552429e5f8e30c141c41c774ec24aa791315716e718a78928c127d0724d352a454c28460897a6225e9292613f54c182429254ccad97e12522a334a117e12503aaba9e942609ae12f4c48a89299a12f494a938c09f15260a7a2629393544c35c5546baa20bf4eccd09d4542765248109d949555512a435cc10498c3266558928d554427c4cc6aaa25488d93b2660c356c24d3d4fcc1055d254cc30c55855ac29f99a15b4ec2ed49454a141cc70811490639c69fa6212e15149414631d3f08b1255447f18a9897e28a8985449f0a590f28c4fcbf1dc236a792f03ea629f96e1422fcc738c4742855d41ca902653544c2848ea0e29e2fc31ce34c51509f0b718e89824a4193e28507020e4998e50841ca991220e54ca127cd7304bd))
(br 152
(br 138
(k 7 10 0x35c2a656a921e69d810f2b54352435c71a764f8938bf0d70d707f2fc8151451c244bf1ae558878771561565f89796e7197a26605ea665f8d751c28435c5d97a9388985b85697a2fce30e34d52f31c28c15aa395614712e588978970a9a86a395631c9b0b114512f1dc9d12f2ac2c450c8792f2749718e5f8978568979565f827c9aa8643c970bd17e639c615a28ea28c735d03)
(br 102
(k 7 10 0x9385b8a144c24c5095222643c9da6a26613a9382fd134fc44c718d724c35c2a513054a26719421ae38d3b31c13a0b69024c9265b8a90c107198e549421c64cc8e90f4ecef1250ab1c68e87708e93609b2c4ef0a323a71a8e11d38c0bf494919527798e11d24643cad0a9936588bf35d03)
(k 9 16 0x938719229f831d1326643cef133063a269f90f24c3144e877a6647409716e9293a38d0f5243bc3bd3313f1de8e90f4ec24a7189298e8182ac638c52fc31cef1c65e89d8c713b3bc48c8e89924a8183bd1d1420ef1ae9182c4bf475032540bf25cef071855a4a354ef206a386a9ae0bb17e9298ea48638879255249d892a069a8408778bf2ac1426b8ef17e63843c9f15623a43c92a8e142639c65e856925038cb71ae9a8ef18e4986ba0617624c38cc70524b71c6879de162818f60934d42ec5f98e092a924d49314277835d2324a819224e86a85f8ef31c9d8718970e31de5b84d98e498938b70ef1c6639420ef31d0313508797e38d490719424eca49de1de38d031ec38ca3838d4710f4d4778558e340c9724e1aa4ec498a12066392217e0bf3bcab07f0bb44c0fe5f9de638a389a8ef27e5b88992531ce32f4a9544524778b497a24681849c8998e2468181c650a46176899de0e31169189fa261de8797ab28638ef1531de58c9f97a9e848d03063a46a4818e91a9240d3507198e0b748c2dd133bc48d031ec9d08996e25e639270c710f3bc1de9184fc7796e31d1324c18e91a92246818ca0a497e12f31ce314920677a4649c2ca77a263d87183bcb702655138c7798e9184c88b49c2dc6385b8c724c5d85b84998e71a265e952a28939130b70f31429395221e4ed3512712711d24a99923092a669d97e28a142939ae13f2851331c1525f85b85ba669182dd2343c5142dd4f13650892a767782dc24cc744c5145b81135149328427cad31cd70b70c72ac5d9de5e84e88e956136246778ab51c3bcc70b111d54c4e88e8ef31cd740cc1)))
(k 9 15 0x6386a9ae9e82acd73bd230c717a8d814340cef0ab41d3b0d54f51d035c9314263835ca50bb24c2ba5294277826c778e30ef1c6aa9560c72acbf0c71c652a061022ac638e305554714a5f8c71ae8d97a928818a10919c635c46c9198e0e312f46cc72853d06b88113f2852309d887a46b0a3a77a8a1c640c2fc6b82dc9f18e7186b82b4d70d74f5510508408a11dc9e96e0e34fc9798e15625e5b8b135d453bd230488489422764d50731d1b0a109314220e99883a36063a5e9990f3bc2fc2fc77146819221331071ae49848942638978d706aa5e1ae8792611e2eca13bc2464d4ef0914bc2fc2fcc71ae52a06a8a4a4e814a2754538c10a2b4bf05b8c74f4e302844fc978ee4f4b712f31d453bd2306393610a2b4bf0b708515a639c60ab4ec1325453b4d50746c5445884ed5141c2c440c40c9915a355513bd1d09d18a21e18e41d1b24446c9e88d98a13a50aba2061764e8a110317a2064e85d902176508fa2861f431c718d55544783b87798e41cbb24423631c931c62741544bc4985fa064e8c211e4894a23650c5590347551494a91232362140ab2366b97a1426395a1ae6a8919351232369e9c615612630c7198e11b055a3663a768e8558244ab46c13e2ac910568d52849d1671424ed1b31d330c71621225e8a893213a46ca88b12b53541d15))))
(br 96
(br 148
(br 115
(k 7 11 0x2664849f12127e27e5d89e9352424f88f50c3cc28492931049aa6878f353c176548a993f23a5e8a793d13f11d4cc831e64fa865389f8bb23a0bb1e69fa624846397e1e627c26a4f97a27a24e4791d31d1305482ad434851d0225432a429c5097a5d850c998bb4d44cc47458c2251d20c53a8614e1431cc5590624ca14fc29e509331532b22049a8bb0aca7e57d1d50d2127d07)
(k 9 16 0xa184d85b94e98819a55a86838a18538b74c4a910731c53c16ea7829e4f99a83a6617e31c4746a94e1e629c5f96e176475074fc14e6693f176475274342665b84fc99a0e2665b9760b74f498a1e778a18a19521aa13350c9f41c63828aa1976186879de125246334266778a72dc9f1130b73bc8397613344c83a3a13326c14e5ba9e79a1aab814e54a6241c41cc713f07996ea78d70bb23a17699a0e8688393509fa0e548899071ae6383cd4f1ae44c3cc3cd4f20e9f82dc9f22641d334355724c29c0b724c9b1812ae53a9e50c2dc2dca74c42e21bc8315712608d5944f557564c341c27c5d85d8f34c48395248414e14e918c309389b2468996e0de12661a0e4f8ab91309f41cbb02dd3f26c266a794e44cf343426c48d1313309330d0710713d20eae92135cc715714e1574cd07061912136398a5891a668696e0aca86838839861432264489b2dcbb091a62878898918b713631cd535cef28412643c798878f353ca194e21e484638549e65f8908c735c2ec1865093e4d409330ca123a35cc741c2dc8384cd2526241ca19760b730d0f0bb2866b9de9d84d44750d55c13d089434a1099a1a49c8327c2242dca12ed1309310d2ec24286a3a09a93ea182868e95613522c9293e869061aa28a22431c9327c27c868ab2eca141c1129195714526a838b70869120892dc839425d82dca143cef041cc71074349316e262434a18ef48c24c9f89ea8628628a98844a1aa78a1820d4f4cc919de26a24d075c42629f8a98a2a864ccef13314550d072ec1124089f96e12150c50d0d41d1d1311de8794e1de2c4098ac29193228a21a49844d4b2dc515232249f09f24a11218e27d3d44c24d07022663a9643c930899262ec2244993e91aa64842dc224bb3bca108904992354ca112712721e9aa6229e43d250ab891a9ea592743427a53ca190629e27a53d3148c28450c8951424a53c8308348d0f3bca735cbd))
(br 144
(br 84
(k 7 11 0x1762ad070c708f3549286aa0e5386a8f30d51e43548f08395620e869765083cc638a79aa538bf08918a9285690f0b72ec355333bd3b0558bb21c29e102a88b14c42250d29c2ec2ec28286a3a448539628397a1de0bd50c778bf21c2c4799250f3434a710d31d0306289f29c23c14343cd529d4f17e17613323c9f0a293ea781625593e47411a558d52ed4341ce7)
(k 9 15 0x1ce5588691d2625384f827c8f2ac8d07387397624cab0e729c9110319a14e5e82ecab0f313b3545e853c5fa622f4e729c8509f0f31765591abc831cd509318e0bf4c5032ac41c9f1d41ae29c5fa7617e7384885f8ea818bd1332067783345e9ce8396213b0b140cef21a25e50c3bd3b1072c4690819de5b5510819de5b5350a994e18e5085386b91e1aea98c74ec29e1e61e648cad54c43c7994f15a9394e24e0b129c56aa631c869ae5e861827cd715329cbd0629ae29e53843ca70c535c8f04cd4726c538d754cb140c23c2043cc4f94f54ca739d310b720613b1ce5d8bd27c46c9d89d90321a7988e831c28e81a1a21a53c815e412a49481545312f4102b084c50f49427c8d93341ce729c1e65e851c8e8f3205530bd18a6b86b835cc540c9b0538d74ec7387390f40c8f0478d540cef0bd0a739d072c5691e415318e3caa231426c51c8794e9286a8ab13e83815a4fa4a11a7786aa0e0839564f88398e20e778ea09f1864787797611e20e63831d253547954428e35cd5314a10c704cd472ac54cf314f354a70d535c29e5597e06aa8e538bf1ae1aa62a4a2862dc2dc558a73542dc6398677a7608f2ac29c6b90f49418e2acd53bd030628818b095654c6a94ea78bf1430354c553ca717e92829e498999aa538a882a650a8e459560ab284538a99450f2a893e839ceac851cae8a3a8234829ce733439c5d90f0e717a488cd5a415627ca10a717e9d90304793e09313e2055329c23c13ea794729c2ecbf2ace756430c2ecab0559471ae28a87a8614318655a4a9d8478c30244aca8ea18204a7494ab40cef05588b13ea093308f1760ab27c504ef30ca10d710246c28e475431425597a0a3aa623a8d94e13323a4793e08127c4cca197613359c5084fa86a38a1a3a559ce83841cab05da8249ca10ab079a8a2868e94e08550411a49cbb23aa2a0e28a504d72f428e28e3cc51d6929d3311d28e35c51cf35050343489))
(br 152
(k 9 16 0x49cc71de06aa8e35d2743431c13653a1a498779354ec31ce70474e729c29c7385fa3a558b140c2ac2663cc9291d27a4294e5e89d844c8792727ce700ad3cd2729c49cd754cbd02f4a70bd28e6ba460f31ce5388f43d030bd12317a30d033bc35c77877a4644c2a66ba4e63849cb7095077899a9e9189194f49ca72f50d0868868c724cb70ef031c869264d96e2f49f10d1e624e4744948eaa623a6389394f434bd087a06474e729c3bc10f35d1d40c474bd2c5691e41ce8e91313b09f39d3509993f24c5093b1ce6389d9de14e3bc6184f90f39c29c5f8ef1869185381a4a70e72fcab4750356443c2f4819ae17a0a98b729cbd35d270b71ce898a38e70798d518e4a879923103474bd29c2dc63a2614240c40d350d50a731cbd21a6b851d0322643cef03ccbd020c7994e5e9ae9383bc27c5b85b94e6b97a0a3aa243cef40d230b11ce898cab0828e43ca7027cbd4d42f4ef21a17a54c86a066ba461ce21a28e43c7997a53810648c7994e5e9ae93a9e18e3bc1ae93a1a21a49849d0d2840f343415653a8635d1d40c9b0ef12323a1ae5b8f34349d8e7055a460ab21a9f90f475032fc9905f98e27e24a4753305f97693a1a13348c879de03cc4da1ab294e44c930bb1e62263bcb70f3354a1077877a669281561e6b3a7e5fa3a9d83cc544ad1331e626a91a8a1764fcd50ad31c27c79a1a5385d89e94218e56a2608329c29d3d3bcbd026cef1412fc8708e8f354c8694e0ef2f4c740c1765f8818a71032fd1d093a6a31d1339ca9)
(k 8 15 0x3bd0721a21a1de9d9031622f441ce720429c40cb15ac31c15692a0608395692a1a49840c8390d47493a8e22614e5e90311b24a13e899ce9a82ae7398e0a141c9a86b8618d741c8998e9382267398e40d1d0c71de1de474618e740d255644748988e91b24a1ae4942ad1d13f46d072265e85595104755718647850d1d39d2540c17a8385fa3a13f2dd1305e91b11d40d694950d02ae4f96e8692f10d10230c5e88696e2b281a4a77912061a7e31c6b863a3611b2f463a3a83841cbd1074cc20650c9b17e8ea1a0c72f427d3305e9ae17a79a4e21a8ea264c8ab8c710709f39c6381425d96e86a6604d5332ed0709f17605b97a39d453cd1349c41c5e84d50739c0bf41ce72b479a361de40c3bc839272064f8779761765b8558a71765ea4a24e50c8982f47398e15631d034f431c81a4a17e44ca185b844c8920e5e9034950d474a9))))
(br 144
(br 88
(k 9 17 0x14748c6185691d14914ea3a7608b30c51c8798a15a4a4cd2842ac4f8a791d14611d22cab07d1492445251d27d4708e8bf48c4ec8e93e1352464fa5e146246618bf43c870ad14543c52494a3a28c43ca929cbd043c8ea8e4f88e90f15a53843d4f2fc62828e4f8a72245499a81822aaf91d5842f4d50bf17a35491153028cb4a3a3cc810458a31e64095a21e54cc529c0bb2b41762f462ac2b49026b822c35c39d0f40cc523c14240cc50a115a30c29613e2b50f51ca305195a5397a718f213638c5f8819ae0c538d75035cc517ea98ab0c538d4d13f0f20a314e3c9c60b738cc30bd20615322d4f10348cbf048aa20bd54c7935cad0bd0a71c6458538e34fc1cca7a2a18a2f491355490a7027ce73349b0f317a40c4ec5e8559ce40c87a9e17a40d232fc14ea792313e0c524c3150317a879c61c61ce2f4116538e343d4f0a71c6919aa54a620892fc61822cc30a9186629260cd15a4486ba52186a494217612e618e3028d492b45d84a49faf6149152a18e32251d0ab2866b90208915238d751492b42ac152559c69f8355550ad1aaa4a66a38568d704895a4487193e4988a88d8e31e427ca90a717635d294d4bd0a69611aa0d52a555244122558b091b3142a4cd17e35547055a6a11215654850d6126a9499a4f8a193304fa8628d3f1332fc2544d9aa5d9ce838718d520e02b52308b38d3f2fc6184bcbb0e330c23c94843cc311d2dce331453c9189f92f1c653c35d23314d524d490bb11d21e458a38d75443553318615629c524ad0a19128e9c61860a738d3f1a430c7188913e4c44a42dcd514738d4f24d3b08f1c616e6a838d3b0cd2b4890bb0bb21e618478e3314314d55242466b8c512310f30ca50c318a388628d710721e35ccd5846aa52508a482050f5145584b8a49222a4e318608b2fc6b8538d723c6a85f9c6628a2851c9f089152474a738ccd40cef)
(br 84
(br 98
(k 7 12 0x3bc9d88690708698e7792618e8181764750d0c721a46d2529c43408351c87a369297e18e21a8e84353f2ed07045a1e1470a3a364392209290e8da1e5f88698e7197a29e50c0ee5084ba067784fc9121e718126488779074744c50f22c10d24c910bd4753f04992243c41d1d46ca7077907474c7083a7e5d9aa0d529c12243cd553c143354a717e14329c5fa3a05fa869f976868204499aa2fc8e81aa435434fcbb41ce7)
(k 9 14 0x10d4742a298a1e27621a48ca713b142878ad3bc14e499c610d2760a7136869cea1827e94894a1aa48554a1a7e08ea869fa1a73a0e5d84ec434e713b3bcb73345442ed3f08921a41d1b13f2ce10a10a43a8e0a522486a0e5588e90f1e62361464488da524296e17623a2ecab0f31c65ba760ef125435510ef2ad0302445d8a1a3a44a0e29a2345289f92214314320c51922a384688b23608d94a4291228653a3a26250c9f89fa3679849ca515315150c50cf34fcbb434e72fc29c7184cc818e354494852481aa2929de1761765584fc930a14ccd541c29c719071494a49f05691d26277a4606aa0639d1d11b1842442eca107196e2949285d91d355490ef0e351d031cea884fd491ce94a1a6384f8a7a1a1122b4870ad1464b853d0d39c292544ad08508b2b5450ad31c4fc2ea51481544d50a8a6231c6a91b4943ccad8799451434748912312626648c81a8e1262ea9190327d4f434a7079a8a2ac15aa28ab53c0e210256aa29182ac8b08946d2508524a10a0a55452551c4941fc4292551c910a4a8611b2249490a8e84cca39255442253f092aa224a44a3679a1a5f85f88712510d4fca7043a1a24a21cab092a1a21cbf0428989aa868a888b2369294ea3808720d475444fc4395627e21c4fc4351b08b23643a8e5f88698e48851d030a395648c98891947434262a3a4aa885b90d4a49f05389f96ea28a1a4a27e11620c146a3902a8a6256828e53a622864948b08714e1462fc2b46a94e98898a4aa885fa36879c621a4745d85d8568bb17446c0fa284ab24429cad53c1aaa38911761aa8ea1a3085044754324e4584091d4fc13f474ab0832fd1b2240e322c9f93e2925d8295434752941cbd))
(k 9 15 0xc51472762e2aa84bc83266a8a4a0b735418a71a862a2929de1514cd0705d8c739c18a6396e18e38cc306b925204638569c65ea6205b95a5e8c521e0c338c30c5d90f05d9566ba86778a2828a9f9c65e8e741c27e5d8f34342ba9d833551505250c309f21e2b4bd18a18a30c51c8785d8b735c30c8515aa19de19a31415aa09861452b4bd1ce8383e86294a23666a4abc9121de35c544bb0ef20e35c7987195666829c6b8e327c9183bd3349412648c819de38d0d12727e13e99854d3f2665589f856a66434d541cc710d09d91ea182ec31d4149c545330754fd0708f21a3543b86690e2dc2ec5698e0754fd073bc50c31d3f10641ce330c434448434c70c721a38cb7186077a8e35cb735418ea384354320e5d9ce3c841c9894355435473a8e18e354d722c0e330c6aa0e4349d82ed0739d3f3155908f1c631c6a8810d50792b43bc838e330c51cc722c31d1b0869070a2a0e569252f421aa188d92f21e718879de13f236aaa0e6191224a1452f4ad1891023c8434718439de14ab390730c39c15a779072946a98e11235c2ac21cc32ce51c639c65e922a882b53126610f38c8388398e1de41cc322c2d639c3c9aaa8a2a1034cc1de43c7713638d310d545418e2f4738ac9aaa3840a1e17a354d722c1862dce31aa1c6a38bb4fc14721ead8574a535d250bd14a86a3662a9205b97a4f89393f1e61ce1864fa9e0a72f41e69f9cea182f49f0c74fce34342365e8558c309314a5e93e18a236156a197a6b89982f4c3145524a1a7e5da0e21e35c869070c50d731c14341cbb21e6186b9aaa4850cbb21e35d3b3bd29)))
(br 148
(br 88
(k 8 11 0x264e714e38c1c650828c8139d07083a7639d3533425c838839323146a841ccd10f0b73ccbf1aa9d8878f319a20e20ea49aa498628899073342ec5b9aa739520bf20e17e8789f1c41c69191d0e343c990a71c614e4992335421ea789a9ae2fc2ec6b85daa64d513050c811268e84089352435d3541d152f451435d3b0d71aa4988384d8bb35c6a9421331c69d88798a13b16e879aa0bf12e29d5127e5e9521860d744c8384c8d55249309b17617629e879861ae6286b9aa5084b8bb1611021ae6a8f211d5844c835d23355512f51509915714538c878898931366b94210f58426a838e32653b334ef)
(k 9 16 0x18e18e354e709f21e1de8e97a21a1e62f462a9e50c4ec3ccc50bb23a6388791d2f52520421a5e86393e2ec7983bc718c727c494bb2948ea820b72fc4fcc70628c74fc879260ef1e66287989f96e5f87198e9d8b193324e0e33bd0f0bb0ef4753f1271274347785d91d4fc852f449c9f89985da7ea185f85f98a799ce9886288389f21e5e82ed0721a1072ec7985251b43d251130a7a6692ae2408928e71070e34fc41cbb31c2dc27c878e220e22c43d1b494bd077a1e3ccd52842f413d44c7190731c9f0b711320e429763cc0e331c9f08690a5d94aa0aba1760f34c47788383ccb74c5491414ec4741434fd072ec799ce5f84d4e717e2ae25e4d4b71ce898438b738c504354a141c20e39d6313e20e8e85f8e343c8b0ab0e32fc4f850d072ec4f4a1a3a9f88391d21e8d97a22638c2844fce341c4bc7784ec9326644d072ec41d1d31d45048d0f1e65b838c9915521a9294a0999433bd1d21e3cd3b18910d13f13f28686a3a3cc9939c41c1c4928a138c1ce5f8aa94941d1d1131133bc83883a4a5d98e2260b753cef11d21e5f850c9893e43ce307794a09a90d44c2dcef27c87a9e0a19de4c486a3a43cbf0434988e229e18e498b72849f13143ce36240fa4f85385393e1de87a9e1311de435551310408fe86a3a1de8797e17e1de5389893e0a74c50f38c991571de1de22629c1f4988a53bd4f1c64f8bb07d14a4c50f23a09f25e3bc878fa2955d494bd10f0ef0a738c26277a1e474bd18e10d41cbb3555113b1ce1ce988a111314f3bc38c8398e2860bf21a73a628e90f10d3cc5d0b71130f34343cd3124c1e63bcbf1c641d3b05fa6231c2fc4e8a78bf50427e8e8f34c50d39c9913b15614f29c7791d21e5b8f3494cd))
(k 8 13 0x39c818bd1030c34d438cbd26417a2a66ba461aa8ea920619269a817e91a92778918c340c9d06a8791ae2fcbd0d53bc35c538c304592262829cbd08111e628f28189d8bd0c517a2fd030628bf40cef26450c4f85145595a3542b453c569aa6b8bf2f431439c9a97e81853c991aa77a928a87389d8e74d426447471a767786b8474a9a8e39c7782a68e9366b902274474e30539561de29c43cd74d4474e32650333421e9d843cbf2f48183cce721ea78558539c60a740c7399a4f8a48778e30539c64c8d52f429d0348ca9))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch270 : ClosedState 0 238 (0x600020c000000000000000000000000000, 0x1915e1510100000000000000000000000000) :=
(br 108
(br 94
(br 144
(k 9 15 0x23a8984b5710bf1729484fc96a0e1251f45c8b8a621724c5432fc2fce351c0b939d2308b24640c1e4438bf38d4720c47c24e91a2612d2044b54b12928e73a0e5d850d4724608529a6296e20424ca3a0e14720c5f8a893f52ce3474a30838439c6a38918928a288518a23692a9aa397e0b744c8385354515528a428a294d314bf47410a31448d454fcbb092aa20bf2269892922c2fd1b35ca911d10e2aa2ed47081a8e73828a4097629e2245c82ec73ae653c8351d1f12716e11a10a4a8429251d42a44084fd4d48c50ce720d470918b72151d2fc246418458262a49165f8988ea13f1a4a2854a6241a8e28e24e44848c852fd1d38c28e458aa8a892d2ec9514f2e45144748da664b4890459525f9ae5580f25542ea49531172a6a9ea3851c5452353c2e48939c49c9484ccb7094ac2918ee24651c24c91947182998a88c149c891232060c15445ba66133206a38b707516e91a9a1615448aa52a79ae17224aa489984b9860ea05d50c8b20d6b14308d2862545c94630c5148e9062666ba8e116494474d70ae49a0e1231125b8a691d049a465ba7e11d48c48d4f0852aa146a292520c5142151d22428a428a32554708312d52d0738c9f)
(br 152
(k 9 13 0x59d471ce1ce51d6104f92e11528d4709196728ce753c13eb990318a46c2c2a385d84fa46a784549393e1272ecab59c9508e96151c48d271231254a44aa9ea59ae1292461ae5b93f52c2462a240d4728c27c558a305d9466285592ab3851d2509f28e2dc2acd748c94a96b084949190327c22a4f84b8d72ac95059d1551c52c9709f1765b946a79de16e12d51c9f15611d2dc2a4ab08528a28e928b508728e4193ea5851c93abe08714716e7793e28e2dd1d52c59c9f92714f13e20643a8e4184884888351c28e2dd4b474c528ce305c5612448e8b71611de24e5b9ae11d26a4a4a905bac25197610e2449391d16e71a261de08b50c50cef12953c9709fa6ab385196b0a94d4919ce1462ac48c8a91b39c27e9a85590e22a44c970b91352ace758c9104b96a2ac2ac22ab89463a8254ab15217249d6b0a31e49f855891952246519ce418928a993f49c39d152454705a8c524a4cc1c64ca7ea384c85aa4a9a873a46077a664b89f94610a548992dd1d0b713524628e4b89a92316e4c96a0911512364c90623645952116244ab35cbf)
(br 148
(k 7 12 0x29eab8e723e10e15613e9196e7784fc5d91d2050708313f27c49d1d38c58425d4f0a31760a353cb923a8f83049f0a32ecef04fac612516a3bc81544968c135c20c2145a93e24e2dd1d38d4b054a6a1ce918d70a791f25c22aa193f41c1469691539c49c9985aa7e0ea49428c4c9252d55147445425d3335c812fc28c2a4bb1ae0a92dc4549a82ed614b4a31c458c9393314326a8a85da5a4085b8a185ca6a5188e81de419465d89a9ae40aa230513)
(br 164
(k 9 12 0x5585b835cb726420e5d8d72a438c4545a8474ef494892ac8108aa6a49c9104493e11f1de38c892acc1049cd712741cc106b8838d72ec8104f9866096a0bb1ceb08a7a3e0bb53c2448935c19c2d481127244e32ac9500e34752527c4749954430c2ac38d5127e8e841ca912a5d84d52324a26ab1892892a6aa89ae408998baa6a0e324a4f8f223a9f9220d72dc224ab0449de12a25a449ae24a25449c8e92520c49a0e4f982a58968a38e748c1350e748d5153d1f09692524612262ac2246a79de17604948720c7397624a8e90224e48a0e1154d49292d12d27e9384d51f25a49c95093922629c65189182a455906a38214ab35c23a5488e9460d751448c9a8b5474995442a42a48712e0b94d56712d24a83891851a6a738558558b520c3e8b951c2364fd2304caa29393511b0a296aa8a4a8e846d270254b511b2a48309948d3505a8a920c4b8ab4ccd720413545448d3f24e5189a83da8e26a4951d0fe11b4d4999ae5484a89193545426649d1b27e4283d88e9ce15546c85494ab244bf)
(k 9 14 0x51d250c30892ad1f135096912a99de24a4b42ad1b35c4d4e30c124e1de38d2312d2460832ed1f12311f2ecef09193e2ecd71c65a88f9271c64b438c9a835c778b52ec8151411b3bd35244ab25408720c8e85a9860832ac2a51d2ed1f12311d4cc12a9394f4d4304b68b94b4d706b8ab16e918b68b94b41f448a4a778122439562dc4944951d27ce352c49413e73a4602ec73a8a409060830ba873a4a419729aa9e8f89192d0a38bb205250a3a4a14551d235840914d52553cef13511f28e0e24fa5a2ae2dca3a4a08751d2712514549c49451d2714724e9a9068e9c6518126b38ef4cc47d350969350408e321cef12d39c1729a8938e748d5520c03b9cea7a6a4891d28c4d44b454d27043ace49d35020c8eaae4392748ca3091a4a12648d1d08723a35d352a4bb0a30919465d83bd3313327e448e347426a93893a9648c4cc9a9526b96e89824a4491612547435c8e91a54849c2e4e720c24aa3892a6a1ce91a3a5181524185a9aea28a28d7073a46518b5474990b50ee15243847d2d24a4b89a9ce25a25a4947d13f1cea283a9252e54704cc819321d5650995142ac51859cbc8ca4ca6a13325c27e49d4d28c50c1948706527e61945264b508996a2ac22c8984b91b2d4a91450e750ca34951d023a5490625c514929569982a448c8e932b59134d4d72042ac4a8558a68aa9232ac754740e747c8991d204534b917509f8e747d4d03d8aa28e35c8158423ea6972548aa8a391d4fc47428d1f39cab0d71464ca6a29a2461551ce55a8e8e8408899522aa39cab4d525244bf)))))
(br 115
(k 9 15 0x3142eca12a2151054a7e4897e918a791f0c52a25fa4e13f28e13641c9f2e46285153f2ed2109f09f2dc62891848c9392d20412d24e4a8c522aa3a624188a9225f812291812291a8e938a38428c5245312fd4d26433427cb9019a4d93e5c83345fa8e2ecb54c408f976172a88e219a315615c42ec47c4d99a09158c122a8a8e0912e4bb1511769297e5590212231427e47c9391518a4897e2ce2dcbb08305192212323e5d846cab244a92fc44c122ba94d2fcb95448d4d411350c20426a55a629f891a2a5f81d4b91212fd55047a9e14352c909361464850702e54f0b750c9b13f1728399a4f8a994b14648448413ea584f93f21c5192126d4309094228d1f0b914218a438a185c8a116a9f9460c550d2141c1024d85c94627e234a92fcbb4a41468f894a0e1252528396a20e2624d855d132dccd09492141c4c49095208b44cb7314045a4aa8850d3f4c4495032ac628252409465a8488818668ea19aa28514812ac514b70812d5510772362869f85653f40d312642924a53f23624424e4a45249912724620448c995146526a1325aaa20f62442149a9562dc40c46c8516a27e46c8198a4ca6214d5146284593f12346c85484a92fd1d)
(br 97
(k 9 15 0x18a4883b8e320e5095147c38c5b8a392291820e38ca11229f85d94754527027eac90a1422fcb95542fc838609c6a38a191f15127e83976908a794715147c0a39c6a2a7e4c43149108b4552305853f55427e5f8e351d2702d483224454a38a3a625f827ca341d2d13105089156438d4747c17e27e71a8e9388f8a397e17e48a46a69320bb49c49ca314f09519aa388f50c2ec408a789fa0649c91099524264254669062ec156a7922a8a3e04c96a2ac810b3932989550b88b9204a885c8994c5470628ea26428c2754d2e410eb194709955449cb92ac912fc11b59cb52aa0b52542d4cd1512625fa8e28e28e5a8b727ce34d41c64382d4e333416a438204b525cbf05a97e0a12d4cd41c2e4508991072a228429a5ca423aaaa28616a2dce300fa5a8929724095928c90824a264a12d4cd41c9f1431211468f811520ca1485072ed2913f0439562256728e040912b391e0a88c121c6693208f204608cd2ac09196aa891251a3e1512624c82063287554440d31151262244cd040c994c49098a51827ea893151c54527092aa24c44c99a558544810495511514fc8128c13f26a5c4a2902a8881a624c96a5f82a24c54724e08152c49d2130424a488938992fccd2ac12721c4fc9897e4c96e16e27c05b897205512624c97e13e2a24c499334b538c24e17e66894921314a30c10a324a0a313e9fa4ea883053f4a4b541d1d)
(br 91
(k 9 15 0x508718d75452304098a0d75155149c28e779271754fc50c5f82e4850b9554ef4cc2ecc5484096931334751231311d4bf12738c0bf28d2d0509510bf1c6988ea455233bd4704b4ef3349f0274a8a26a2852ca38e29689689183b8bf44d274c448c52c5fa4ea69ae4c8a882a24c4993342aa3c84099a14f48caa9de5c93e1460994c4cd1c619a314454b93bc26638d511331c6608454b91329897ea389884698208d3bc2049b314bb1332460ef1269294723615227462a4643848c99123204266388b517223648c9290224e24e4d932a888d8994c4cd12709b4cc49d232fc03b8e64ca4e899ae9a822c898bf54444ca12420cd1322e5511332842665ca4277850c49a96484264cd12313624228d4f18229e2e44d99a778e327c15118299a9613f13ea5a8615224a4544694226c2a23054b246a7853ca10aba964da4e89828c909130a3226a58ab28460853ca1314ef2ec5844b460a960a89029999a26689813ea58bf4cc19a4fa46a78908cd17e09b52c5fa661320bf54c9d09a915584a793e9181dc399321311dc9d44d2709d09d1824d84e89f14f26d3305c99a4852313344cef35d290a5a6a266948998264cd3bc09f1de99889a6a4c9ae09f1de5a87789393335c9926c71aa21255149393f05fa36a482d462a7e9485183aada133252b285f91351444d3535c12944cd70d72fca90ab2520bf1d41363aaae4c99a0494cd224ef0991126b8e30a68992525197e5aaa240826cd71c61ae2fd3304da2616a252548559325f8629c69f8548990cd09b1325fa6619a0e32464c97e8d9de9886b8a684090a5f8cd05348126c27e7188b1de5198a9082354b242027c9309f4cd4b2424d9ae12927e4da2612126c1354fc93936409c627e22c27ea18948814cc8993615349c38d3f2acbf3051d)
(k 9 13 0x23c8f84b9de4a426c35d2948413521d5713523aa382a4874fc55c9384749a89493521d5750c8f0518954d4948518494872a51d47c1125489a92a484d709a91d51c6b9de5d823c4d8e34d426a4d8939c68e83bc71a6a13e23e5da5213647c23c949c68ea9617213f51c5da8a4a4514514e3475213045cc27d4f04caa28f84d49535c1324953504caa24c51d2520a89329a92a71849c54446d3135c9926c47c4d8262ba92553cd711f040a4a6b89b4a4b933411f564990c113f26640a3a23a26447d6909918246a6a24248c3042ec60a7e24a3051f4d420c5da5224624a4884fc913344fc8f9828e90e0a89c68f84fc912a291860a4226212a3bd4d12d24609548d4d19c990c1091264334234b908123647c91544455314d41163bd5126213f4c490849498922439521024c45485542653f544989226689a92529213298854c85484c14754704a52326a468990918e304c9c69fa9a27e9aa8e10611a4fc5c84888d305350c114d2e5292ec5442a24899a23626a5344c84888149551242548a485254526a494813051d49c4b48f80cd46c4e90212223ca949c4b4938c6a9893929045a9e9a82a29a92d51c938a3916b98176a38a8a3e9a92958c830a919a24a51c2a246ca94756708f08e9292042a54726a4daa699894847d355ec19aaf94718c51c4b48da4e21c3347b54d2335cbf)))))
(br 96
(br 144
(k 8 14 0x5147995224a47cb918a12d041cab47cb951413e2a62e5470b92ecab4941725398a0ab1e64485d8f32a41724955118a5080e34fd4714713f41cbb2ac514f347c8191aa0814e79a3e315290b715628a314a9093a8a04090aa6929315490799521563cc8912a3150347425a4748909894e0e329d512920a492729d1d2249500a735c35c539e6a985591aa08a4a3a448b08e3083af21ae53c71aa22f244a8222635c5390710a8e952a2847c6b9071c6a39410a0952a8841c71899927524b8a8e08f9072ed4550489494bd0b911d0f3081a668e952b08558508a92f45d8549ae13629c549e61e65c841c71a7e8ea920b952431c5e86ba060692a45ca929992d079a924b41ae29e38ca72a4bd4c5790a103ca3aa48538a10539763cc176409ae5e91d2a447c81972a8850829c9126214d2dc53a3aa482ec524d74c4136a4903474a91710a123ea69726285e8b90a7123172549ae3cc41ca5838ca72f51d4a4d5)
(br 148
(k 9 17 0xbd50c26648c6196e7793e17a2dc8f826c9396e71a3a12312649c9f1233bc29c2249f2f40929524998e246779aa6b827ca709f35cf309314e3bc5d849ce3474136a984993e18a779ae03493129c494ef27c09329ce347409f53ca723e24a7797613e49427cb535cbd038cb74745d85484998e6b85b9de6a81260d22e49f53ca70b713e6b9e63c82f46193e3cc1352463cc8eaae4f8c706193127c214262548a72f4bb1e606a8b726d4917a8ea7ea1831cbd09b09a9e64f8c755cd702ec8ea7e1ae639128f8618bd2622a648cd73bc24e47d1d38c870a492d12547ca70a1aca27e102939c64951d16524a4b48f9762921234b4d72dc2dc16ea5a921490a19029696e9f89fa3e7997e08b29c26c4d453d2329c4949aa0e4f898840a4a8e824c126a7a46538969de47453c4f94b0c524e3bd2d35cb707790727c8e98613e17e5b85f85c8bf2dc8509fa5a47d3504fc4fd2d26cb7314f33342d45d82ec13e0cd5849b4951d1aea586ba46ab849cd74b40c74951d0ef2ec6b8a10ef12516a6b93e18e18e35c9f4cc16a6ba4e1ae11d2a41dea592327d250d713e5aaa20ef27c9a86b96a9697a14b16e8e821c5b9272a4bb08f9526b9aa04996e27d570c51aa47d2d3cd13)
(br 152
(k 9 14 0x24a24aa585c896a8a494bf19a1721ae4385d9565b82d4928b952c669860a90b92dcc53cc49c3cd4b06b8f32dcbf0719862ac7992640d350a712212721496a8e09f29ca2881a6a6685f92324e1de44c9f12305fa6648d491264b4d72dc51c478a590325a778669c66184b4bf19a22622696a8a17e17e969133149a9e64c82dcbf0ab46c9f83ccd70558b7264e324c1e616e3cd1b2964d8e309f89f96e6297ea482a49b19a2fc51ce318617e79a068e809920c8194e35c28425a4c94e77ac228e474e311d29214e13e7788eaa24c89182652335d270a794e0a7584a79ae3bc1e635d4f52429c49c1fc8335c77932b392a08759c1e4548a292519427d4f29c27c4a81e45d8ca13ea794e6b826454a4615292835d2353cef0c314e2441e45489951c29d1d38d4b06b93e0a29355855126449c1aebc89aaa2b095238d132f40a726454ac2152132a88214a714226446c939526293623649ce305ea4e08e8d71e65393224e2367984993254ace4a8a48bd0bd48c2645ca5a0bd2a45c89a8718bd4749954410e264799420a706b88126c719524388e8d726479a924b4c552c4b44b4c544cd5)
(k 9 16 0x9f89f93528e112618b707784189f41cc3264264264a7099142838e3041d4751435cb5224bd4b440c4b54749420644849a0e38c4fc4b4549765e827e2448e96a4948905da5a4fd071c66182ac893cd1f09f12335c2651d04c89f3bc2dce330c1426186b96e1ae11277824d2541c9f06382a5253bd0729c13e8392310747c41d1d4fcbd0a71ae474f30990c515720e9aa9211e2ec2ecb71861862dc8d027cef20e35d810a71ae13e839765ea4a1ae0a28b52f481912778e348c20e5d8a38bb30c20e9f85148920e5d97a8f82dcc51252244d4224b518a4c89a824d0716e2f52518a54847c838bd4944948918aa4a3a43a96092a064389682e52540c4c94e17214948c2ce83a5a1c68fa7ea388f863a464d4929220b94b42e51f0a192347c8d2ec2369284495147c4950347448c2464ca5a4746b96e13552426a81a3a28e2dc51c9f932968818152439069f8a39352ad1f3ccbf14d077a464c8549760b92464cc264c555cd702648918aaba3a054d2d246a292527c35c224c711d1ae5b93224a18e1128e85b976176246449aea29525e82fd1f09f062a7e5b8bd0d714527e5b932969e689825a7996e2ac1e65b91211f3cca907996e5c84b49f1ae1727988f92d0ef0f347c918b48b94b56509f1ae0bf4b48f9e6a290a1c626c2dc40cf32fc206799729a824c458ef35c25a5b8bf3ccc52643142dc890ab91f5149a855cb731499055a4a314a9474cd))))
(br 144
(br 92
(br 106
(k 8 12 0xe711e44c25a1562ed3151c939ae1ae7780d752d1f4b43cc898ef24e98847c899761462265d9e69f8ee1ce4cc39d3104a4a30b72ac7511b29d550e720624e8f88f8518832f47394e20677a8e14e2ac0feaa94b1568f84fca739cbb14d0851765592923e15629cbd2066ba9e1ce5cc2665ba3616e77829d2d08139c81a8e12e39c5383f8c514ea39060ab51c2aca12062625542ac1d4810c52a54739c9114d2524b453c27e488a750ce72ec042a8e53a9240c1762a253a8644ce73cc9b13305ea662a650c9995618a61a8e1561435449fa3e27e7384d8a54b4bb12d2663145d8ab35d07)
(k 9 16 0xc331418a61a3e09128a28a92aa209b31cc539c1867985da5a176236799ce1072ac30c8185f9ce7994d51440c42a2a1ae1426198a0bb30c7384f8244669cea38bb1ae55846ce70c347cf349451430d1518a28628e79841cab30d1f0929863cd03235410ab1e60ea17e2ec6b9563cc850750a4a5a2a4ab08528a79a4a0ea1ae5582aa638ea20e2fc5d85251b35cab21425a2147504197e2ec25aa99ae55a4aa0846cf304951f1ce428ea07997e41d1f14539d511453154d2941074b429462a3e39c710e707794a96873861a5a5d89f9e6428798628798c54fd490a78bf1766185f9e68f8629cea6a520a344c29a5051b29c2dc5385b8c328c2524294a5f85184584584594140c11640d231ce51a9e538214ab045a864cc2be45a465384c440941214a32fc12521462a9a24aa0a0ea3814a8f98618629c8908d94e30c1122a5410971869494a11b29d2353c2525349294a11b29c53494a4e13f214e748cbf0c3081a3e30c5391214140c14a3f95608b2ac5289730c59c47c8b14d4cc918a0a0653a9e08b266538c341c2924c448d71282428a8a9a1461e42365290a2a254a4a5fa8e4182fd310814942465198a0a317eb582acbf48d55061a9e0c5206518c309295644a3e12518aa6892a828384292508a90224e41c738ea51846c850e7494ab2fd4724422422429a2aa948f224a54a9e538938738770771fd4f1252251316b14a11550c518c313328a418a751d0727c2ac2dc55a8e12329a4a49f23e3b88a89690321454c919332e2ba89988fa828d9122a20a73153124a26614a2dc48ca73154d1250b714918aa992346d411511165352953c116558428a8a4a548a6925294bf05589f14ab985f89f08b23655aa60a694a5f88a8a524a4f8ab4cd0735c13151cd70a5a264fc4fd1f1dc053a8e92ae228a45422c8da4aa091222a27e5c4a090a0a31223a8a2aa2a688d91f15529a4c450473aa246d47494bf3ccbd))
(br 84
(br 94
(k 9 15 0x6a851d31093955262a3853a8a8eaf214e2fc7185f8c71aa48844c918914c4246989aa6b98a17e35c7184752950c14d474c54c405f927262a3a3abc88e9122622ec28e48d3135cc55d47908ea8a2946a8a29410538d7355315e449ca086b8f31234754514a147505250798d706ba8e8ea626a8c228612349d1d1450a1495412242fc5045047397e48850c8394e24e24e409472465fa3a14714e988a3a826b98a13e35c50d1d4a48b13324e504948b0a3a1c639c5d8d71e613e2eca682fd4714747cf350451c51d2307397e35d274754513311d4a423a4a56155450545294244a2847c20d475154149438c51c39c5d8739e6538e30bb35d311290e72865389992712328e49d6135d1d3555114d1aa50441c29c73a460d52ac28a8f97e2aa5144c4d529ce351c0ab41c2826297e1062ac314bf18e71a8e48889841898926538498a528e83855923123514534a0aaa7193e13112353ce714529c50d1f0a09024c513055945204a3a0e5d844943050d452251314514a1124a4850a290a534c52fc55414e4a4a35242954341d1d05ba2616e5f9e69f84754514a2626a82448524a12217e798d72941e6929455042fc6b84cca0aaa10754d4521420e35d452951d22428629c48cbf1c6a3838cc71252fc910a28d529c5145297e8e87391f14514a494bf3cc266a391f35d510529452fc2825f92210729c266b0842a9a514bf47450412ea3a6648cd73151b)
(k 9 14 0x14a8f84a48e88d94a4284954114628e28e2ed0750c282a39c68f9032fc4a43bc5f83bd3f2ec47c8d9ae5282fc83a7e28648d1b0a19de81a3a6386b8a108e9de0ab294bf05d94a12648d1d0999232952935d492dc334252474b705da7e528a38d71292951f2065f9e60f344c2a24685d8f34a408d545450a8889234950438f329c5d88913f4a48547446c2ad4714d24446c206438ab2251d1e61e65341e6a3a7e5d94a5f89488d88993e17e4fcbb29414a4d8919032fc50d13474c705f827e4197ea694a0a54fcbb12311b24c1275148720453425449d4521ca5474c539c1ce53854494a926b85244a51f08ea524c4e7544246a784a8ab41c1e63b94f20e8f850c9b14e47c50d0739d3f2ec39c09b51c934fc544a3a362461333bd031ce8e839c8faa220e47c73a7e5d83c88f9035448d9ae6385649894e10e1ce22c38d3f0e746d4d24427e50c77a9228631ce72068e84a88f8b39ce9f9761494c43c88191646cd7314d5))
(k 9 15 0xe30e330c7390a62851423e798bb4943bc838e3454c30b71ce25a5d98a05dab2838b708910724a8a9861866291aa08494838911d42ecab08f23e79843861abe107244ab31c20e2ac79986668af8bb31454457c999072a2638245490f227e5d98aa6820e22426c77a8e5598e11252447c24a449de15683a8e618c514d07790731cab2ed41294294928a394114110739c8b45412d4c4c5115584314aa8f320e9285391f24a17662a9a3c8528c514514a3148a8ba5842ec7987910705da0ea0ad29291212a24e41cb094a49445492a8214a244718bb535492f422a98898ab203a98e30d59292aa8538c318e0e32f49108b1ce8a83bc6296e1c65e8f2077a2a618538ef1432064d98e13f1ce4289f9220c71c63bcb71e4c556431c5e85eaa21070ab3bcc318e2f51509685392a40d5f085122a68bd3154951c29c4554911f30cf33541ce6385351f050c99a0e52a5a6181e43a8a5534bd0458429de618c717a6a850c898e314341cc71152aa618a681dca72aa41c4b94a143266b0a2a5e93e0b71ce23e4b4c32148a82f441cc308139d3f25a62889861a3e41c3f84295652976021d3f30d1f3cd29)))
(br 92
(br 148
(k 9 14 0x29c6ba9e18a7391f05091a2949d11313a9984ea4e0bd1aa518bf13e13126a3146a9ce284bb039cb72fcf34fc28c89830c6a94644ca102ed3f30c79a3e24e0bf3cd3f39cb50d71e61865085f8f347c2262fcc739c17a9a87991f09f1ae5e94a1e62848f829e8993e35cbd4940bd35c79a9614a2ec799466a9520a306ba96a49aa10730c3ccd52840d528c89a9e41c5fa3e0f3354e72d5510d50830ef27c2dc6a9ae10a17626cd51e54b0bd1aa0a13549b05d936a1844a3e14e2dc4f8bb3bc2862f49f17683946171099544a091213e39c6a93689825c538e70e741caa90608139cbb1ae5fa5a0d72dc6a89187796e49c8383bc839863555928c1763cd410f34c41e64ca921552824ca5a20e5546b97a5f84f84e9ae16e282ab9e635416eaa83c93e35cbd44d1505390720c14e4d8264811428393e0bf20e8f9ae1130811329693e2664b4d72dc09aa7e559062a2504989072aa20e9a85b82dc91a9e41caaaa22d49924a4f9ce1420b721416e4d9130c535c9955c2ad1f09f16e2fc0c52dc85098ad2544994fce73cccd)
(k 9 15 0x14b19a6b913073ace17a49c1e6a592739d130bd35c27c5b93f3bc3545e816e79a961ae1ae5ea4e89ae63b82a4bd0bd1ce1150b539cd523c2462a451d151e65e8738a68bd1e65487396a17a2be2f4799168a9aa538a282ad47454ef28c2ac5b8e70ab0a739d350a120639c993354f04954716e28a314929ce11b39cf333418a0752ac24a409e6669ce9a83ccc50a7051a5a27cb709691b504e70e73cccd2641ce2442841d52d12d39d470969ce5d8f328c2445d8f344cd526c0bb4b42151529c6b87996e0854b45a91530c51446d2539c40c0bb2a41e68d925334ab39d3504b98619a7388a94913f01164b906618b75052d12305a8ea969cea388188198616a7392235c39c39d1b1492068a9e64c8558a38f30e72ac4ca6a156928a38a3a4635c29cf351428e35c44cf34d4428a38910971226b8a39e69295213f29c28ce701d4a349459439d2504192329c39ca31d48551c264d74b429c9a8518990a70a314e928f2a38d70a70a753c1e5473cd152f4bf))
(k 9 15 0x538d753c4743cd4f39c8fac60932dc35cc70f331447c3cce72fc9d13113127423a35cbd2fc274474988ef355134cc1ce9888b09897635c9d49c1aa50873a6226211f3ccc510713e2ec8e97a51814238ca72f41c66393e24e3546297647479a9608113129c8397a18a18a989ce2ec1ce98a3a13139c39cb73ccbf4fc20e1e68f9314fc24649cd71aa1ae7988f85b86b98e3149d05da3e3bd3f21d4b0bb0bb0a52b252cf3314a306393a49c1ae4ea6689849c5d8d75242ec6b89fa828f8b705ba7e47cf30428c54fc27e4097627e799ce5faba0b71312ecd50bb23a49cc70b70a19ce47cbb0e70bb23a538ef1c65e94629247c8e8f31ae09335cb711f0d712614f29ce7073a9e8f9aa5d85d91d08f9aa6b8e331c13e50c1f42ec4fa62a794e14a2ec8ea3e13e2ecef11f11f4941aa938ef58412648c7709327c27c5d9dea79ae14f1de4c49f38cbd52c1ce6380fe3e8a50e34c49f05b9352463e8a526216e779764741f447ca50afa6626a93ac26b97a8987986b93524a1ae528439e68f898853a9e47c2955512514a125204b54744d447d2514a26211d264832d4d72f44c42651d0f34d41328e96a7397ea886b8a111d1ae8f8498778bf4741514cc9335cb70d71424fc26c2dd1306293a4ccd755c2ac5fa3e7986289a8b527c2fcaa8b512727e62a3a0992fc47c314bf4fcf339ccd)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch291 : ClosedState 0 238 (0x4200020c000000000000000000000000000, 0x1955e1510100000000000000000000000000) :=
(br 108
(br 119
(br 94
(k 8 16 0xe315a4942052d1252461029694615a14651c87896a3a4082e5352364897e11b4cc48c8d85597e09f35cb94d4b114505ba5e718246558e324415a5f86b8919225589f02dd4f4bc9194612328d132e424671a3a19d750b110717e518448518b11454bcad08716e5f95615612216e978214b748ca32e42fc2dd1311349428c5f8ab0a32dd2f38d630b923a2ec47428ce317289a5a0b720e5fa36a08978518b715646c2ac4f84b89f35cb95840d7254ab143206156588a38b728cb9236a78a38b708ea6a2dd1b0972e4bf04f85190eb388e89f2dce34c42c42644c49f13128c2e45f9623c8a188e97e2c2978474a344d2d0ab46d29)
(k 9 15 0x40c40d2151c09aa8645a426b8a312d0b908e946b188ea5aa3858c96a5e6b976135234121132a0935048d41242a1a3a568a1890923234176a19314d4b951cbf0ad123262518568569462442b48b2ac21e948ab25c116569332528389489f11b12e559ae28a2622045c8ab51c4d44785a44cc8d58d4507f11e5c89789aa865583ca526b899850d5f4a5072ec1761232e48b0bb12a244286919165586751c54c81894a8625e8988d96a22650ca3a464384088e90f4a45c92e09512e16a4da662662868e8bb4a5072fc41c26c4cd074a425c83972081172b18838b922ca31291722522e49f1452364a44a48da624d9ae669622624b44b48115638c1423a82e4cd27c2ac62976089a8a2e48d9422acd70e307515638d230e34842b438c87156a1891871a4217238d2f44c8d13118a0ad46ccd265410d718a2621ae314812d42624f8a30a31ae5597208b2422354308d8b95049088d35cad11b0ad21e5f8c526535035c8720426a9093109f13628c45a825c822cad09b35d1b2c448c4845049914124255a8612d17ea09451c689826c5fa3618a71a628e88990f0bb4bc2144c81026b94292844c71a5e18a9a84b87193ea1b0e3c83152309f23a35d4322c43c584b906ba2650a5a17e3342fd1d0cd35d1b4a4b7))
(br 129
(k 7 14 0x4849a91d12f087484bd05f9414d49784ba4264830c971ce05e9724f83242f45bcc953c504ad51cab0c523d43039cab33409f51cb12e412e25e12aa1a8e559924d86485e8c925c2e4324439569785ca1e1622ac998478ab53ce72fc51413e5885885692127c5f97a5c9ae25e15625e4397a15612f2acbf0ab17e43c97324e34c42fc618d70b93cc0812ad411232fc2fcd715738cbd0bf1635142fcab0a0aae0bf156a790f25ce332525)
(br 94
(k 9 17 0x52451d3505d8a353c2e421cab2b56709a856a8e558b948426451824e39d351924a85b9328d838850d4716e39cad11d073a6a5696211624e2dc738c3214a30a19551cea3873a6a32495049cc955451c28cb0a6a26a8d9ce489560b1156488a094625c0792454721e21e56a6a15a21e4b8a32dcb92fc4a42dc649272ac15646c950b90b92365696215611b2ac850b92365697ea482ac8d92a0972e424e558b9236569620b9156a197e1562e48da5e9a845850c8b24e5584f9352e52135c131282569461721412e5474844a44ccb7091a822462dcb92b45249885b9720a093151c739161271cea4a364895616e1724a4790568c951c2e46496e1924a4559ce4585ca5a5197e0bf2ac9481724b81068d9225597ea48a28b905c91655a426ba4a10f27c5582aca355c28c5545691d2ac50426a26a8ea1e9093e4385585f946097a429193e5b82fd5309397ea48878a2992505214944bc48457c87a5e2ac21ca304ca6a1566497eb38264bf15625a51a4e17e1469385184c95a1326489f4bcb74c4e304485b95a23a5faa60bf28c53c9292322d450bf0ad2dc2dc798d74d4b905696e17e519c60bb16ea9849d352e42fc49cb738d3108b25a23a3247188e8c92dc5d85b91d1925faa624e9aa5216e29e2a6739462664c449ca194f4d47904b97e35c48ce707397e15a5ba9e45a428984b4a31c60b928c46cbf54c4b428cbf2260e717e89aa69487184089125449c96929172126324e328c23a5a84ed1d28c12528cb90ad46d470a3324bf14124e4b48e85fa521472fd1b09f1ae4a4b92c5491411492c41165186b93e9485680ad50c62916a0a8e13e6b97213e28ce348507)
(k 9 16 0x38c738f30d72c51305585f9ce5685f8a390f30c799320d72ac61849c8791e1ce8d8488a19765597e588519530990ad3cd451471ae49cab12746cc94c42824b8a0956474878938e70c316a2e42e4ad11ea181e655a5e49c2ac5c9632a612f2e4264cd3cd4f0c91e621c19a55a8e2523cc8796ea19361720b12e56305699a459ae19a21e61825cad3245b9c69893e038cc5284b70bf0bf41cb11561621566492a19a41c1426185b907324e327c1561624f972156156719921724742dc2b45b9c62acc92141e65c88e85ba8664838cc925450c838e327ca30839622ac09d93e568b7156649c633aea1920b1192a18588799729aa262664a50724a0a315a6492a0c923c12716e3cc9b2c4b924a04d8ad25e5b9927184a4b905ca52618719928393e3c86184b9920973250f02b50f2e404fa8e2dc799724d8568c328628630d4f2fcb10668b72b458a3a2761aea18478bf54ca282dca32ac43ce33253102fc6b8f351cb918a0bf0bf2dc51cab2244eca0855a8e1c64c50f2b423c7394264a4a17e3cc35cc905696e17e26a504a29292dcc953c1625f87984a4c953cb739d130cd1432fc058a3a94a8661851cbf39d0722d21))))
(br 100
(br 144
(br 168
(k 8 14 0x27a4c412a2c53140c4c40afa4e989628990739c254bd06393138c29e38cbd0b139d130488cd2844a4e741c4ec818839ce1132864c4e32f5891742f418e4aa621ce8382e4bd1ce89839cb111320ea98819722762f4e31e45244c47185f9769d86b91304c52728c559c65e85f8c722641ce72457513b20623a5e8558b918e25450a6241c18e5085c8a12f51311d13b0718bf49cc70b92f53d20e11d1725ea263089d849c5b9c65e9031e444c38c899072849d898a066695a14927639c63a7a0b92045aca11ce1e64ec1ae4791631c739229881429398e839aa156147079a82939062828394228ea48509412264c45548997217e35c5051312738c912f40e30c7505554bd030a9a4e17e41d4739d25)
(br 69
(k 9 15 0x8782c4bf1ae2f473835d3b0559ae24e7197a39c5d0478d72ac5c8e308f17e2e4718f22a631c2f4e3245750b70d72ac50c35cf35140ab2246297e1432acd71c68e811e9d88d18aa09724284d8bf1352e435cb88a1a3aa282fd232760bd2fc6ba8e1ae9398e0bd43c142474bd49ce32b418a50835c71a4e1c691a920f335d3b1ce6aa7a2a6354136a38c750c1ce588c52fc17a3ccab126314d70c724e7182e4bd1862ac39c9b09320617a40c3f86a98aa186a9e66b8e315320617a40c2b54f50cbf61c39c23c2f4499ae2fcab09d9035649a97224e2762f54331c0ad35d3b1ce6a84b94324e71aea9885e84b8d740c1e46286a9ae18a47a761311725e89b13b0ab1412aa5c97a5f85682e4bd50c2f49d9e66ba8e2b20f35654302e4bd2fd4743c0a79c6558f352428c6b8e32f43146ba769382a611e9d9465f9ce9286b8b10938d757c948f328413e6b85f8971432aa314b753c22428cc50a338d272f41125e8c50bf57c9182f46293d26aa994525235418aa28629455052553c12554cbf16e16e628988d52c52739d13)
(k 9 15 0x6b8bf2f473a621ce928508e744c058a86819362065f84a8bd35c2f42f52741cab02f54341d290628979072ac569422864a53b05096e091284ab12f21e4745b90727cbd055a86819c61132dc819aa0818d70ab2fd4357c40ca185597ea385f8a19c69785585597a8398e20643c1725e96e31c29218e818e726c49c5245e9032e42b4c72fc1332065698e354d70819564ec15a4f85b92728cbd38d3109384f8c72ac79a924ec1412e4504e325c6b85c8e318e9783cd4325e87a0617e73a4a1560d71c6a0824e63a8255a921431ae5585698e24e7181c6a4a824d4b92f43146a9ce8384cc12e28cb950417256a6a4c4bd06396e73a261252445242ed3b13e17e41c244d72f53d13b0d72f5270b715612a2064695a0a4a66838899071a44ec7391320e8e83989f4c48505f9564898e15a16e2ac5698e40cd50839120974ec5e96e20611e9d88790707f2fc2464296e25e27cc72f4ad09105e92241d3d09112a2f5272ace319d7502f53d54c7184f5531074a417aa49c62065c90a0b915538cbd206568a4903354292348a48e7206ac86b8f30f340c5e97292844c5fa6216e7184c4b71724282f4819c656839cb704f97a40cb9062a7617e818bd38d251033558713b10727aa98ac9352e408197e51a760a34c49a97a718819aa0d723c4ecb905ca767185c8519c65e826c5f8d71c698a06ca85689d93e2922764f9030c52f55310304fa760f325c6ba06ac9721310b727d3b09740c27c24e5f90f28cbd38d255d479)))
(br 129
(k 8 14 0x31c87a5a0b397e4b82e4cd17e63a8209b10f38ca30d70ad39c1022e4f343cbf0aaa862aa718cd0aaaae0bd5546b97e0b935ccd53c38c2fc718c70e32f5554bc14653cbf39d414942f415a5e94609aa9e2b5472ac1d44c8f312f12e1e62b45c82e4cd25e55a8e16273a9e12e09516226a66956a38c750c9b09d16925e558878274519e6978ee0a190f25e4c8b12744ec264bd0f326a4ed0f0589e62f52f2e49718e26653ca28c739cbf0bf28a09d2fcb90ad28a31c13e588cd2e5470b117e2e45e82fcbd50c2fd3b43cd714317e43c2fc3ba5e1462865f8518bf05f932a1a1e4b85e8669722fcc738d31)
(br 99
(k 9 18 0x11d5442f4911428380ab46d071c615646cd72442b42f52513b1566a9429e85c84754312d4cd071c615625440850c50c55a4638cad18439c9d54450c2ac4e91b4cc918e3244bf0a993533497817e35cab184388cd0ab0ab22c1ae55a364889d92d1ce4e86689d9490554bf2acbd245750a19361224744d8a117a2e4d709d1565f90a1360d66b823d3b25a2845e89693b2364bc6b38c35c71873a6a6684b4468bd2e44b47399a5f95a9e8a18919ae38c97850cd71c666839d53127524bf4944cc2b4e32a6236a489693323613e9d84b49f2f46b096a8609d49c8d9430911729990a15a2acbd2fd071270a1a5a83826cb913324e4bcad12f04da5e4b96e15a7382b5250b715a2e49192555c838508569ce93aa608395a968e74d47509794219a968e712f09d4b4b90e31ce5b8a182b45caae9692754c9a9321262dc2b44b5071c64f84b53308915a9792e39c1422b5251250a12869192d55c8382848b13e93aa60992e44bca184b88b35cad4d4bd44d410cd25e25e9282f4a493550c2e53313b1424d4cd41c50c505270a117a1722f54141c17a83a6a89a5206195a4a81ce66aa61672542ca4b56733412a334ab1ce5b9260ab2542a69699aa193612d4cc27c266aa9560914f4bd25450d2f09b12e2764f8b90932ac9a99a6b89d85c82dd672529d815159d5f27cbd4bc28454c9a972669c615a24c4b5330ad1c64d4544bd4bc284132a9a5a2f42b49a9ce93a2628e4941ce93a3608b1565e8968cd0d71762ac2042055309d236a49724285597ab2a8617a39c09b2149d1472a696873a36b2a6644c46c4e8428bd2b4e32fd31)
(br 94
(k 9 15 0x5b85f85fa36127244e34f425a5184891b2fd070489c62c612741c2b449cb92ace328c08d9564884b4a30b72ac16e3895a5ca7a2aa31473a4a1722ac8da0e5f82dcc514212e27c5b95a17e24649ca291d2dc8109f0972465b8839272fcb909f0bf22c519c689aa60e31721ae4885f8d70bf1467195a9e84b4a3097146236488e72fd070ad18a10226456a8a16e28c6b8518b7314b909390717e519c689a6a12e10a2b446d3d04a95646d2f35c1462442dc938fe5581323f84c92e22cad0912ac73a365f843c3ba5e2ac5185697e14124a4bca30ab12525e5197e9382152f1461465f96e7189e850c56cb928c22cab07394646c12d50ca32e4244ab1fc628e32fc39c2b45f8e349d1354c17e558a311b2542262fcb9236488898d717238c2545f9562260912e4bf0b724e719463882e4bf12716e7193222622639d510e72260ab17238c8d97e44d811b421e5c85fa3638c792b5354c424a71896a0e05ba6271a5e09890726a5c9322ac17250c97a621729283c92d41ca32fc284a8855c83a3a16e27c2fca312e5ca820a1146408448a10bf31497514988518994d5134a40b715a8d9ae38c1c646c9141c27c39c4b4ab252125284b941c53cad96710757c2dc8384948b49cab12743ce328c2e48d8514ab0a095a5c8558b746cd710715f21e518428911425589196e71a7a13128c3cc92a8a13228d2904b8830e722cad46c1e692841d4107f4c42152528c06b8c630a824c4204a32b45142447f11b41c992e4102518419221ae1ae5c835d1b244892ac59c28cb70c524a2be2dd3149ce32fd49)
(k 7 10 0x162568e30b10912ac4c8a884992d1ce5895a83843d4f2261e62acd705695626446cf314543d490a991b10f1dcbf08f35d3b11b0bf4ec2dc5685f91351415a314bf46cf339d31023c6b962568409c6056aa215a58aa610271a0e2261c683889883a5a4c81c62c5074b4ab50444c0a32263352d265074a42b49484c855858a8243cad52412650cd71c69d8e74c49f)))))
(br 144
(br 92
(br 69
(k 9 16 0xab1e64a45882c4ab15a2526b828e53a8635cf335411a558f30ab1e6588a086b8f350c21e58885525290ab25209b4c49e8831431aea49e66a9420ad4d443c798d71626a835c30ca1a1e3cd35028d470c514650d0f1433cca71ae6aa6216e35c2fc6ba4e1ae6aa4a9d8668f30ef30c1de618f34d417e3bc97056a762ac7994e5884b82acef51c6b9aa81848c85071a7aba925107040d3d29c83a8e13129d0f081a8e6b8d220e49451c878558a71ae43cbf1c6989021614f40c34c5471432628797e24e898a3a0e5880d22c4a70a71566b90751c1ae8796e14e43d23020d3d0a18b14f50f09ea867994e44c27aa39ae14e719075f4d50ad0f30bf1c6ba8a38539e635c850a79275542dc9197e0bf54c9d8a990353d431c616e6b95a9e83ccaa96e29e1432fc6b8c617e5455551d250d704489f50c6b8c528a156146b7a9ea3a0e0f32042b49396e013eb98ad53d5549d2344d410354504ad09f15a8194e29e5fa863142ac4f8ad04fac23545694e08315a408b12fd311670a093e282a7a8631507103147056a8e81a6217ea18a1a0e44cd70c51ae28e28e4ed4f0e35ad3114f0ad0d73553d16738d4343c15a98853a860538ad51d312866b9133cd3504b85b92727c6ba2611335d074a4bd)
(k 9 18 0x1aa0a335435c718c61e64d4588d523d3b05f8ef30c30c79a6a14e21e3cc9708f13525cd72c412e51c6ba7a21e35cef35503113099a26aa93112327628e81a7a1474c4839131235242062c54716e1ae91a7a6a82dcad0a38f35ac53c53c35d2748c81aaa9e82b4a4a8e83849d23056a9e5ba26a0850c878f309135d3d0819ae3cc1035ad4f43d3116728635d0709f1e689a6a5e85693b0f328417e798878d73bd0309f0f314343cad0c31e681a6a27694853828c4f9031ae29c718538d22c53d5d427c51cd71472042fc4f85f9133cc51cd72c56106904f8d721e3496e2052514318a14e2c25fa6218a8390f028cbf14e989133cc3cc50c98a1e56a6a2c29497a15f564798af8f35249d838ca30e309741cc30d72dcbd035c838eaac9290d7524ef02f49743c799471860b151c409ae819aa3c81072ac79a4a22641c41c9f1de589290f30919ae779aa50835c5b8f3162388a0843d311e69a95a0d711e2ed313553b07798624a79861835d313cd350879473bc4d4988479de6b96210f494718a390f3bc2c4d73550310f06ba4649c87a7a17e21e7184f8911c531027d3149d130970b129c28e4b9ae38cd50d70f321e9884f8f344d3515502fd551e638835d4f1551e635d272b53d24a09709f2dd4f0b707f1224f89194693a26a0814627d2744d292f551))
(k 9 16 0x18a30c39cc70e718a18a28e779071c6619165442b4cd041cc716e1433bc2aa38cad41c3bc51d07494c35640e322641d5131c19a40d51494892341272dc73a260cd31c618e741c29e50ca496e16e41ca1887a92619de94838c9108320e458408e31e4494890494811c63c844c83a4a44ae224a1c6a4856862848aa292912a084f827c5da9e38c35c99ac28980aa4f8d718a4585546ba864cd6141d292f421e3cd430bd54412648c5b97a9e85e8a398e1860e741cbd22c2dc2762dc9e9ae38c30d072f4795a45443485b83c97a6b85e9e6a4850c838879c60ad21e5184992238cef30c0a722c77a8e35cc5089a4663ab205ea0e16e779ae3cd2935419a9e8a2a761232829ea0622641ce70ab22641cbd0a722641c22626c5fa6217e41c262818e71072f5350bd2068eac240840c7397e126284819860f26291e045a0e5e84582f48b22491073a0e669561072f441c5b9161033bc17a5da0e13628440c5e9222062f51d4f479355690a709f35c898ef135266838779070cd0f318a3c87790719a3148b58420e11e2acef30c3bccd2b422c779aa508a78bf15a3553b0cd17e18a35c558d505597ea18478ab4c4ef40c08b3554f17e18a355131350bf17635455a66839ceac82fc56aa62ac2fc49cc341c1863148f156778a985e8618bd2b4ab0ef0799ce41d5322d410559de41c1030c53bc6ba469e848cbd20e93ac22062061de41cc317a458939232c2a895a8e835d030d72f43cc4586b97a98853cbd41c1ae629de1de919aaa484f88b05f9ae49cbd09f1e67384982c26693e354a11431611aa3c84f81aa4b88150d1d22cbd053ccd27c999ce838b08d5083a864cc35d23524ef4a4b1))
(br 92
(k 9 18 0x38c50c799ae9d89a88993230cc70a395615630cf30c309b12f2fcf30c31473cd4126413629d471861ae19aa38a1a5e0cd17e4c8c343cf34d410f1e65f92e053cf33148110f4d4a71350970ad29e4fa7609751cf335cb140c4b412d51c5d97e55821e9696e17e6182fd4709f4b42dd1b50499055a069a826ca10970ab29c6ba065884b8a70a125a245470a3a5a878af8ab35cd53bc1de29ca304595a3bc40c4b9ae589130bf0bf35c1412fc2fd132b429e5f9133cd530a78878d52b4a70ad21e718354d72c435c2b4798d7504bf5240a317e504f329c2fcd713b43c31d2f40c286878588a70b12acd73bc8104f4569468183cca982050f40d4f043c8b2048195a03cd6140c22d411aaa78458d52b4b1096aa610f1e6428ad40d3d29c1aaa48428ad09f03cac22b4972c50335c0a713e58853946a784f8914f4ef13309914e2ac5a4a092d28c18c4c93309928c25cf359c50496a7aa98458928ad1e408b204632aaa0a9213214e519de5fa8e2261c614f28c568f32fc89aa61552825fa921ae43cef2dc2fc7184f94e2dc25c4f9de05697e13e7791325c27cb74bc4bc25ca303c95a09f0ab2b5032c425ca329c27a4f8ab3bc22c4885189915a318388ad1e4bf51c17e568458b127c236588bf15a4b89788d9622fc282978504a893e93a26489ae0ad14f28ca702b4974bcd70978a0a9e518b38a71512069792e5f84b84b9ae13e28d2744cf307195a1c69784b8a18b5a9e538a19de14329c939c651856840c9735c779620f30da245810ad1e4bf43d352f420e5188391335c2864c4993340b72464fa2620e0d741cb112321e12e6b97ea488985f91335c87a6a5e85e84d438c9a97a898cd27c5d89a9ae638989571424b45e84b4a325e1624bc8997a16e6693e0a31624bcc32ec186a4830cb117e5e82dd4948d0f0b10bd44c226334b70a12c42664b92f09744cbd58412e58913354d73bd29)
(k 9 16 0x43c5589f0ab1325244f92606b8d2a191b0d727d3b0bf13e738314e716a16120447479a363c88d97e23616a6a86a91b4d4d7096aa644c3cc5fa3614e6a93228e11b5d446c990f33554f08128a0d255824d5f1ce8d8d52b4236a78a79aa1452ac2ad1b091354ad35c2b4244ab0f315a4d51b2fd492f405593209f53ce73349b0408f226409939c9123a28e39cf30a29e639d0f31439ca28ab334a70ad1e615a10e13a4b9e697812e21c7993a4749aa864ec97a1e1e61e6998568f353ce72fc5045855929219a2f4a289d51c50c9da1e6ba062c235446ca08d526416e618c51aa26611b2d4d526c5fa921221e41e54f17e17ea489984994e1331ecbf46c23a8d88d8bf524ab0ab292264d52f417e4e88f1560474bf21c2443c94f17e5e90223c2fcab5a430c66850d1d2fc6ba8226a27c2fc5ea8628a1864ea8e87a06778334d70d505089f53cd71352fc0e748c9f17613e6b85d8bf54c9aa2609f44c24c25d6b5242ec25c4f9ae9aa0e5e8628c328248c8784745d8d744c236628c31aa13a2646aab2a492618a334314669122663349b20e13143c2dc8397614326644cbb18a2e2669aeb086288799a4c8d528448ca189717623a2c2408d51e429c25c43ca712335d4f1122fd510538bf47425cd746cbd3bd29)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch308 : ClosedState 0 238 (0x200020c000000000000000000000000000, 0x1d55e1510100000000000000000000000000) :=
(br 108
(br 119
(br 100
(k 8 14 0xb7265531c616e948a4907055a92488a289a9322b42dcaa94550c838948ab0972f5255444b48191b14708d9162acb750c46d2511b41d4104c96e2365485b9569897e1522b425c8397e0bd25252828a3b97a4a4839525d80ad505451c65e9292dd1304d9ae1ae11b35d412b441c9892515a5f812d4d47335c35d1b1314ec2625fa525b99a2362367182fd231434a4baa8a12e35c2fd3b0d72ad3506b91e26ca502dd4946c12e9a84ba76718458971ae5595a58844c8394a23611238d432260d72865594a1762dcc517405d8a944d4557c2245f8e32629d8ab5d42762ad4911320e0ab1ae4593f236a493157c236af899a522ad552141c641d4314335c5148dabe20635c46c71a869d85b8d72360a2abe5546150cab2b521)
(k 9 17 0x8915a143294568d74842364889091a1234c4a909f8872a424aa0850543484ad51cbf09b15a4a42ad470931130ca478ad0b526cd7090a8a4a5071292261c62d53104f9c65699a0a195609919c559c6a3822cab0e324444ca194748c26cb521c51494821d4338c9709da8a46c5152941cbf2c435c718a30c5282ac81522d4a30c538c812fc4a412e7197e2366b9620934ec91828cc538d2112105d962485731210cd242b998a2b228c246409512826688d8529569091212151422d1b00752948b35d212acad0a307925a28d2138c25238c9709fa5246c8b0569165582053f25a1523152128cbf50c4a48d86688d96a2c49b14321e4cc2a4ab12346cbf0b1132132629c69885588da9223643d290949521ae3342fca90ab2d48154417e5585fa7628e91835ccd46d4108d96a17e54a629284b8a0aae4fc4fd4505f8994fce30aa93694a265b8a984b44c50f38c9f0448ad5144c51b1c65b814aa191f103236929122a2122a095a5589489f92d12d3154101c551091a3ea0a8a047c871c448aa207512243897504ab2b4282a289fa528388192d0ad2be13514a43956a1810320c5590ea3a3e20e2dd3f38ca306520e16a10e41ca338c14691848cab1c68f82468f95646c71a821c651448d35524ad2c4167594a284b96a40871a8e1465b8a3a461c646d410810ab13f28cb74a450c25c5ba6648c28d4708796e948a3903236a0a4a28a1028d850c814a5071470972dc2364088d922b28408b722412e10251a8a1328d8519c65a8718558e321c2ac71a8e2dd2352426628cb71560b72651b05b93216e519c69897e04c8ad50498a5a0d754c16e929122fc1c44495a1672464fc851550b71766b91f2b42ae47d514954151447c9f8bf02fca34fcb738c17e99850ca314a14a2dc994b52944cbd))
(br 129
(k 8 13 0x8730cbf1ae0992fce723c0bd19a325471ce23cad09a99a3249b09f93539cbf2ac19a558a28669567390f064a8a0c1204ab21e5f86490f35d2504389aaae6182f458889048d412f46495a5187989714a052d5748c8928c23cb130c2d4648a097a0b521c4b8d72c4bf5142824c4cd11e1412f42d423d2530428e25cc928c890c9064923106518b12f44d4a08a3a626695a0a6a7e26a48c8d21cbf2ad1f1471474d42f4324608554ad2f4ab21e9085585f83244d45a9625fa8687864826a5696215a9097a1922f4a30b529a08516a608cd26c28ca6890a8656956a3a62494296106262a590e5e8438a093151c23c589821626485a8a09312b4cd2ac21c21c4b96213521cbd097324bf47ce3)
(br 144
(k 9 14 0x2a64d4a095606695a26a48c555412fcab22c15aa093e08b2fc26a5548b2ac2fca30569564f97a09f2ac26c5185197a2464f96e9f8588554448919352b4bd27d0f08f0ab11e11e9a95a13527c9b0324ad1622a41922dd530c928cbd2ac16e568bd1528d815522d472ad232fc324314a3aa60a909a95a5ea8e5582f54346cd706495a28e12351d5510f0ab51d352c42c49f09f04f9265b848c9313e17e59ca1946a3851c9f43cbd38d3106085d8bf2f4870bd0c92fc970c90c92f414a5e9761922c4bf35c09b17ea1a8a17e949ce17e17e50cb70c91e647850c50c79976b38a18bd1433ccb75140a32f4b738d3f44c15227d4525228a6085699a2fc31451425238c8daaa282a291658850d2914929a4a54514522ca50334a6929514a51824f98604793ea991b09f38c155292a0aa646d5f0a194921460a52648628c10c91525f89f84fa860a913ea1a525d9ce14a31415a528930d72964b49fa2614aa1856a920892a430ca514329251902a289393f0a50a51924fa8694854824c4594a61a360c914720c4fc96a965182aa9f90625a5154b27ce32f507)
(br 94
(k 9 16 0x50d470b3887a86a8846d5524ea093149416a588bf05690e12e5fa4a6b8282a3a5a17e8785185197e9282fc92a8e28e96a62718528d71621c6314a311b2fc24e46cbf4a5070504989294b4d712525a18a2865689692518a22448c9295a6ba824a55705fa8a2864946b84597e94a0e89852d290c31462fc19216210e51a4656851d232fcab0ab14524e1dca30b52fce30c309195a5189197e1062465689197e5581dca312728e5f9c6a08518e305a902324bf4a51f051c61ace47d4523616215a3145a85693e519c617e05a90639ca317e8fa528382fd451c60ad16715a5d8b717e41d450b738d4144c23e46cad04c8a32dc2dd1b050c8b2dc649565f86485885597e1565185185197eb5a8e0a326416aa58ad2d646c932dce34c53f05591b59c2fcd71c60b395a2fd450b118628c2d4bf38d1f08fa8a17e2dce344c2362962b4d717e38d250e7062ace2fc55c3cd672b545051c8b2c46185594624e5f9c68f84fc8fa8a38d1350412327e5f95613f14343cbf46c13e9f84fa1e0992fc28c1465693e17e5aa961862fd0f51c24c24d3f2dce34c5350618528ad2ad1f11b0ad494d7060a8a46d070c30ad2dc2244b49395a559c628a4a44a44a4c30a524655a3e129544968c135c182a2a0e10e41c2242446095a55843892a4e618b738d4b0244ab2b42b51f04194b51494a0e28e24a9389f9270c952d0714724e41cad131122629c65182d50706b95646c09121cab38ca286b84f9c69a95a58820e15228d252042464c962a285688523e11f51493a4a5582c640a4a5941468f8d71625aa520ab21448cad07f1ae4c851c39c912ac2245a9232a52505a9322a50746c28e10a494912ac2dc5a93216e26218a48aca132204b528ce32fd49)
(k 9 16 0x5b8ad09196e16216a618c916e989c61920c123c304e702d48f28c66986a282be479620c928c324b10b513666a869482c4c90cd30ce341c19a5587391e2624d82d4334ad494d7081162524a084d8ad14716e9f858a1e98887a4a71a6a11f2ac19283aa64a441c58a8a43c2465f8b1047d292fd0f22c24a14a20e2b4b524aa582b51f12941ca31625d81294950728c5899228a1621327396a1292dc2ca48cab25264a4a5faa210f1ce16e2ca48cc949439d072fd1b0ad0c5073a86b2846c5196e39cb52fc4a4628a299219a5582460b523ca3106558f321c2245683b946739760872d491848c8724e55862943246648a89410b54a4224ab39cbf47c544989530544a0aae648f305f9323ccb751513052c8f2ec2d4bf08f0c54a4162949761465f89493e6488d88f9494a4e741d3f10f05fa7e5586b848d0f2fd1b10f23624e1565b898923324bf0a8aa619a2fcab04d99a16e324bf46cd749443c18a2b4a30739462c4bb12328632450ce72fd450c919a28648cbf2ad1f079a7e54c0bb3cd1f515134d4a9)))))
(br 100
(br 144
(br 131
(k 8 14 0x1531de558a19270d511b1c6354950950bb1626a9829f89f9550c150c6b85893d0d7294aa89e8b1355670d527ea8abe0932542b4a513f13f38c4485288d91e35d3d21449c12a4287791e35d3d354ab042aaa08d9564294a11b554d54a54904f9c611227c51a861aa16271a7e28646c50cc70a515a2c4d557c59c63828ce327c1aea0a8e0c759c6a8890d52c42c4e34fc08527ca350cab0ef06694a4f93f4a52d06a9760c509f50c8f2361526aabe0a913ea1a52738a59431550ad1ce9e8aaa5217628cc51244a46384a9352ac5f0c50611431ae9e8968c1224ab0ab0449065fa3609f50c27c9309f44cc759c29620c6294628627e4189aa964f827a56946254ab38cbd)
(br 137
(k 7 11 0x13335c13f2b4c71450d52ec514970ad0a095a2fc8f1aa6babe1ae94a5a0894b44f8bf0a995a18a5f84f5452524f9ae1c617e2cea28519c65b82fc918b72b44f98e9f97a1450999126397a2623141124fa860c127d3357ce7)
(br 119
(k 8 12 0x5146a8d706ba8e5582824f4a8956a386a83149491612922491a3642a862520c757c57d295141c65b8a198e55a7ea481c655a8e4fc3153104494a18e568314a515aaf84f8a54a4246282448c255a8696818e2fc4fa86af891838d4112e31d432ad0302acd524c818e306baa2b08498638b738d1b038c558afa8aba8a4a36b38c50ab21e5cc57d3335d3d0d728e2be51d3d0c32065f8354b138d3102dd1b52428e20658aea1672251b21e4b5610c70c535c22481aea18e8d8a0a5aaf8a28d525a40d5150d3b)
(k 9 17 0x25c5b84f8891766394721e11b51cbd09f92927c31c8f04f859cbb31d5f2524d9ce08f18e13f18246c8511e559292242ad2309190a628b38568c7176a1823c9491646cc50a31860ab2154318a15646c951330a550cc72253b0a31552863f88d8a18fe918244ab0a5063a865590a0852ac2464298e569121524a412e52a366297a0c714aa193314525251828c8518244863a467397e11e354558428638ab2b46086085590a6a8a88c112351422cc50c11231e43048535561091a8e8da9217343c51ca99672e6498558d50568d6638a8a4e99831cad16e31455a869d8a28ab1235244a4116449560ab50cc74ec58454ca18932ac1163055328648cc7044a8648d1b51c20c9192908b2ac63a4e28a4a42dd1b43cbd35c2ac2ac8d97a12e31c7391e0d5152314e713d162559360bd4d42f47f0e72ec31c5d83f97a23631ce74f44ec819622c223c8d98a06297aa390f48cbf0bd0bd04f9269da7a12a354b10a93142c4558628ab0ad31cbd51c35440d3b17a879ae9882c491282122504ab0bf0bf28c2fc5195615548c9f2f42dc6385589496e25263a5a0a592327cc70a32dcbd4fc11628c2a2a393e5ea1e12728e0d52ad6718aa484894318a0c723c62a4e9d851ca315610a2445597e2aa50c9505053559c26aa390f50c49d552b428ab0885314bd4f417e3149111b4fc2dc3042146a922a39561475549a82dc85314bd4c4e3))))
(br 148
(k 8 12 0x5153d19a2624944b5432fc4b424a669266b8e3060a9617696a260bf19a8da0e24a38c9e8a30989525f827aaba8a16155d2d44cbd0a58bf4b44f4c1038d4b17e968a593d17e6098e09914a0d743d252fc2c54506a9ae41c594bf304a952418a98830c6a98217a0cd26c5f9ce98a860c12f433426cc131ce313d1312865f8518bf2f42945598e8f83142fd411629685299a17e3346a98283a7e09da1e2629f84ec5e97e4f51b0528d52c48989d8bd2fd5109297e4f489a8a5485289f8558a550c50d072fc282a993305e94a27d4344d2d0514929025b8b101aeaba4a4985fa7647ca9334ef)
(br 152
(k 9 15 0x2063bc928d5038c992fcaa85fa4a1de6aa9218e3bc1de40cb14ec40cab2541de9d88191f0bf3bcab4d42fc28ce31131de2fd350b093d2ec950ef22638c5fa4a5e8b18a984f53b17a77a662762f4558778bf31d0308f1aa8789e84ca260c726c9e9de18a18ab297e9f86b8588bf27a77a3616e31c6b85f9ce0559de5b84990323e6389a89d91f3bc819ae176738ca0bb39c89855a3e27646c87863a06778f611f1de2fd4705592a3549713d12a44c1322ad032fcc711317e739222262fc5688d8ad55435c8f9134d41debaa4a5eaa2548718568a483c85f91354c9faca132a892a6386385f8e34ec55a0606297e4c84ecb715616e2acbf254ef02055323615a6392a0a317e18e38d135948515323638c38ca3314bd4b40ab4946a873a7e5488f8ab11f0e72fc24c589ae38d3b4d4524968e709e95a1525fa7627a35c8f84c8ab2fc7f11324c276569c66382fc71a7616255a0628e39c8f813e5698e6b835d5309331d130b71567197a6081ce5698e3bc2dc46c17ea898e2063bc7b2541ae31c71a069a93223613d2a45f8ad31c18e6b85b9de498b11c69d87188fa6a23e1ae4998e23e38c38d4711f31d032accd)
(br 160
(k 9 15 0x3bc81817e8f9569a89e852877a4a718494e30e326a494ab0711120e27194a5f97a1de1462063bd2547c31c7786b8ad11227e28cc52f5135140ef4f48991f2941de9ea4a11b3bcc5089a7e1de8daf609aa7e838819de35c9f0ef23631c44c3bd3d0518bf2ac1ae77a3631d5529447c89873a0e9a847c2fd032ac44c5f97a92aa21de14614655848ca32f492a3e13f11f1cea88c52645446297a89a8a548518bf16218e3bc224bd44c264568559629a8638a19de18e3bd070315532f463856856abe26454ca28c72f4ef44c854b420e5f91311b17a1674cc8d82a53b0bf39c5e9535d4c74f409931c22431cad2f51351447c1c65ea2615615a5ea7a04f95a559629a831c81a761ce1c646d3d2f418e23ea297a8982b45598e40cbf494c10e315247c26447cab4d44b435c9d8e74f44ed2506b9328982fca908b12e568ab47cc705f98e0bf39d25031ce32644947186395a18e5f9568fa0622640c31d1f09e92640c96abe1354b48186ba2615a38d1f26428647cad17e35c494810d72a53b3bccd)
(k 9 15 0x28c26a354ef2c424a5e85e9de5f820e4f4bb17e638ef052a4a5e8fe0e320e47d3b1ce1c65e8d525413e838ef0ef24c17e638ef47c38c779252f4ab071871946558718718ef354b10e32ce156638e72fd03043c77ac646d615144d46a8c5047c779072ac81a7e46c9106ba7a1de6289f58420e9d961107354b107788b236b0848d6106ba466a962a2841ca305ea3e13527647c73af626a4949f41d4b12513b47c4944947f1252ed650ef48cbf1250d50d535c7916115a2466a92a24a29461091ac217a23e55a4a354914f441c48d6106ba466a962a895217e5149a8d518a18e43c8385f9deb08718bd0c71c65687195525415a7188d8569c6aa94a12741c3bc990ef2f535038d032b45d8919026aaa210727c25c558558569c63551f40cb14b440c1865698e2f41ae38d4b13b1565fa4a05598e5685597e15671a3e25a1251aa548bd09f09f26c5583592638cc752c224296498e7544950a90a91362865598e5f812627d3b1569a8d52c5070478d727c35c2555f1071ae9d91b0852ac35c919aa548354a90852b42a456abe17e47c6b8e34ec2fc2fd1f2acc70e30ab47c46c2b4c735cbd4f4c1)))))
(br 96
(br 144
(k 9 19 0x818bd2b212a162628d5524156a59230b5a924a52d0c715611248ca72f53f0c312d206354524bd29d0f11b1aa2f424c5848da663cd3b062a363544f8bd12a73831d4740c23c5e93b024c852ac8d9ce28e39d0322408f24d3b0d539c8195217a2365887985bac221e3cd1b51439c5898a0bd20c498f335549055a06156206254a739c28e2dca72f440c23c354a739c14e4f97a54873a52a1858844a7640c16e8d8a90b72ace72fc18a9d8a3a0605e90aa285b8bd09191e5892a24e29611e55ace6a85898aa489d8bd4a4e308f0a935416e8d8d52f41e62c446cbd2543cc5889197aa284a8b13141e62f49194e2c429c5892a15f48ca93554906295246c9489496e23628e4d4c72f4798254a91290498d25494e6aa7612312343c8f054a8e638549aa819ae9e851c4cc79a7612a739034f416e35455a5a40c9b07991b2dc558b12fc3544d42f4d52c417a4a8c51e4d712d17a43c14e9693b2061351aa5397aa39c60b11e6354d71c627e31438cd54b443d030bf39d5905f91b2c438c26c29ce32c4d50811ce35435c2066b9362fc2dce32c4c5524073a7a498f33544f49a93e0739aa5384f53527c39c5ea46a187397e04791b2c47982ecb093d4ec919aa53848cd52f4d72a5310d70871ae3cc6a85881aaa59362fc7196e9fa5a09f2466b831ca94fcbd08906391217eaf95273a2623630c559131534d44f4948c30b1254126588a184996253a8a1620c7244ab08f12950ca73554909fad2252254629620e32929f894a86618564949492c450ca73552d04a8568b113ea48a908512a5148959c1492c494af62247d07188128e4489a93ea18548c70c727cd72f4286314bb08f15127aa28a1a524f815f46c1ccd517a9f89489a89ea8a4a48327d4329c0811aa9f90624c4a42a53d50cab39d07)
(br 148
(k 8 12 0x5b95715914e73a7a061a7a478a492d0449594f4669cea1a0e24e2dc7985ba4a11f3cc2fce731452cd50a59aaa884f4d713d17e1ce3cd0f47c4f5075144c46284f48513d13d29c314bf39d430354831269e87397e0e72fcf347c0e750c2c473a7aa2827a5d9ce6289e9aa83a7e5485393f1ae1261269fa3e16e16e5589894e71838c30c55a0e5a8499aa58820c718b129c26271852d3f47c54cd724c1ce9f8e31ae5ba7a16e11241cd744cbd14312527a27a6a9ae0a72f4e309e89b52d1311b41c20e93824c6a9ae12630d1f0b738d4b06b91f52c41c6b91f5153d0e72fd490618e747c71907061a3e0a72f45b9c6a585b95717a39c29d1f0d517a838e34f4102538890ab39cbf4fcc7)
(br 152
(k 9 14 0x15a15a998a492d1cea19130a70f32fc6b86aa3e1aa3cc898879ae1aa8f9260a723c2fd1b13d354e713f21e28644ce727d3507398a354878738ad0a70f3246878e72fd1b13b0d539c8d835c29ce723c29c48cd716e3cc73a360e75849e9aa87a6a22629c2ac8f88d8d539d3d15a1e647c739652fd3f2a41aaa58538d72c4898b3852ca735c899355843548f8d711b123354a94f45442369a96213d46ca92b45245242c49930c264b709327a2462a64b547059d474d50f21c4d45a8d51351aaa48992c4a738cbd0bf0e330c2764b543024c9529cd73544cca189e89195a6b8539c65e86b8e30e32f415a6b89b17e54d3309b17e38ca98a88c55252d51c2b48982d4991565f9ce22638c38d4907397e38d2d47c2924b54322617a39c44d1f4f41352f473a8647c8995a13529c2ace72fc26c6185397a71a7e6385385f8538628bd35d470798e729c6b8bf43c17a4fca71ae2fd5320429c6b8c30a717e7391e16510626c5aa8e27a7385649a94e136292264a751c27a539cea185884093529c27e539ce5f89f8ad0b114e5fa3e55852c919ae17e7385f8c30a715a5ea3e638334a708747c21c264cd51c2649a8b517e1322764fc87a6a09d926a390f2d4a72c413551c5884d45aa8e3c89929cbd38d03)
(k 9 14 0x11341c127524739431ae9e91308718615324e4b5491265889e9ce83a6a24e11f2ad3d08f8bf2ad2518a2260f3514514ab47d3f06b91309f41c930f30bf2ad1f15111b4f4334c539d352a416e7186b8e34f40932ad1f15a0892ad0713538c35c8f9070a1a0e47cab11f38d4b0a49c61ae8da7a4385591b1ae14e50ce305395638d1f04b4ad4d429cb541cb109915238d132f415a29cbd18639c39c4d8549ae16e718548ab0e705e9126195a38d1f21c276a18a1a0e47c5b847c8930c0d71c64395a29cbd11f39d3d13313b25aa191f12315226450cab39cbf0a59360c526d2d0a29252a42a4ad2f408518a2d5330968b52245495ab391f39d1331c2d49a839c890ab1ce4285245e95631c7396a0559ceb397e18e16a4d5590e726a54a860b523c2245498e6b85a85a94351ce34f42f42ad431ae2861565f9ce92861823d2516209355d3d05a92d524ad04793f21c5397e558538bf17a15a6198e10e31c11e438448ad27e50d472ace347d03))))
(br 88
(br 144
(k 9 16 0x2a4cd062a1e71829ca913e6b835471a8e236355333bc3342545489f35c2ac879c698819aa89ae0d54ccef44c3142ad3541c14548cbf1291766a85d8254e30a53bcc313d1ae38c48cef31438c778730e31de919aa49a9211b5241520ad252a199a09322cc529c147252a18559863cc892fc2ec4f8a88791aa46ca935c23c4f9c69e89a8c50cd1aa2fc6b86a89f38d690719aaa48354a70a735c5f952988a889f2521c635446c890ab23638c6aad226611e2ac8d8d524ca92529e84cc618e35a43146a9529882fd1b0d72945146b98a16e38cd5524ef4ec18a3554906694e2dd3f08914d1863154943c46c30ce30bf0c319a7186b8e327d550d717e4a8878a4a9a628719aa9882fc870a997e4b84f9ae0bf1aa438a28e31aa5ba7e89819a4494951c26c448948cd28d430bb19a9f89511b0c538c9f8449490614a4334a350c8b038ca716122438cad3349f41d2d051d6115aa28ab0f346c6a86a854a7a1351e4ad4c4514558d51524a42b43554915298a861472242865585854746d230c31e62ac22c5490f0ab51d234c4bf050d1b51c2a53506aa92236354a948c1aa4b8bb15518a3c8628d52a53135c29c43c9f0bf13e29d230a392244853891a1e12a3146aa8ea49290b08bf15526a568d518a3c862a9212694a7a1220c55844d4ad1e53138c1529193f12e0a948cd744c1c6354968f24a430c8989493f20430c718a4a7aa3838c355691e41ae629529aaf617638c548568ea25412225cc3061ac25f98a448a48a925226a558a58ab38c9f41cbd0cd0544bd29296a1e1360a52249197e0d52942fd2335c0cd2aca705e9aa6b8668c538d470d706694e2fc6ba8a18a2fc8f1aa28619a3154738d0f4f42462ac668c529c314d713519a314e306ba6a1526285f8c523c2f451d3518a71a1e9885453b0295671ae9d93306a98aa3a7a24628e618cd0e3315310ab1c6112628a28e3335433bd03)
(k 9 14 0x719de6187783bd3540cbf1491325e86a86a98a0f33546297a11f20615646c952fc46cc514913d1ae3bd3b3545d13e17623e40c9197e26a5e83bc6b96e0991ae9197a6aaa25489d91f23627c14e35c46cbf4ec2366a91324c2fc5589f9aa8f9520e346c1aa719261aa2365f81265ba3671a760a935471a3e7788982a4d529c1aa539ae2363553d07787b1868d97e17e126539c65e82fcd70bf54c5585f8c538d032d406ba4651c990e34fc16a5f8e31322b46aa925e82f4e312a2a638cc50ab0bd38cb540d2d071a5a4d44ec8f9520a738c8f9de0ef0629366b90213529cab1351352b46285a84c93f14743d3529ce340ccd1070528b52fc6a84c8839aaa28a1850d491268386285399a10750c7997e8fa7e5484fd1f0d527e8391311f17e35c8995213d35c5f861a0e38cb505498a0bf534b520441c35d130d720e44ca90a722641c3542ad0738cb524cbd0a510f0a720e9f85ea366289d8bd3543555114913b23e20e5e8e253420e224c517a6aa8a1450931c65382a51b3153b0a32862649e8e347ccd3bd29))
(k 9 17 0x1ae44c17e8d8d541c2fc4949e8988ab2fcd720e0972ae08122d07515132f452c0f347d6510729441c2f45ba1e928928929ae5a97e23e41c23e41cbf22c8d95151549039cb514e0f339cc54c439c66816a7397e3353150c081262628c756439c9895152c6682f466a629e815119a73a8610e286739e6409312fd1f06387398aac8448bd11f18a46ce72fc47ccd0e717a9ea0e9f88990f09ea629f84ccbf46c5648989d8928a52f4bf54418a4fca8ab220e2dc50c9f8a1a365e97e17a9e91351449443c930bf4eccd3bc40c35446c6a97a9883cd3135c40cef06b97a0c52f4a341c4fc73a261ce1ac989432261434ecef11b25229214e24d3b4f4d71310a4a7e478d72ec1314ec7396e6681aa6ba7a52435477a062267398e10e236a48a1846d3d35c46cef4ec35c77a06206136a191320e7398a2e81465f88d9aea485f8639ae9d9030bf05590a24c1564294a6b96e0c750c2360c71ec50c63903236a09565297e738514a705b8a550c51c5298a5f8126294c71e410a5592922c8d9ae5e814a6b863a7e5e8a185f8c74cce744c2065f88198e0a521435c932dcef0bf11b31c1264289f86ba36a28408933144fc4585f82fc439566ba365297a0438ab294bf0a52f4629ce839120f222ca894909326212677a7640c1de9d8539ce1e65699a1ae2dc27a4d91339cc71290c710350c9894e0ab07931d4713349c31d3135c4fc948c744c1e415631d674fc2ac2952922d072f49f08794e17623c4fca739c11e5590314311b314bd14518e46ce72fc52409f49c87aa221e8d97a1aa819ae03554721e524a72f4236879ce11b0c71fc18ea390f29c6297a39cbf0a897a14e18e354bd51c3550f35d3105146a9ae18e9f97a39d130cd18a14d1565b84fcc718a6aa9214731c31cd540cef48d21)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x200020c000000000000000000000000000, 0x810e1010100000000000000000000000000) :=
(br 118
(br 129
branch0
(br 134
branch5
branch13))
(br 116
(br 94
branch37
branch59)
(br 128
(br 129
branch83
(br 134
branch89
(br 99
branch95
branch106)))
(br 136
(br 119
branch128
(br 129
branch148
(br 134
branch153
branch170)))
(br 140
(br 119
branch196
(br 129
branch205
branch214))
(br 130
branch242
(br 134
branch270
(br 138
branch291
branch308))))))))

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, true), (132, false), (104, false), (139, false)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := OMA.Board238.result

import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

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
def choices : Nat := 0xede9e5dcb5a6978c8a84807f7e7d7c7b7a7872706f6e6c695f524537270d0c0500ecebe309eae6130b07060302010fe7e0d10804e111e2dfdb0ee4e8151210dd23d2d70ade1ad91e251cdad520171b16cac619261f14c51dd0cbd32dd8cfd62128ce18c832302f752924c7cdccd460352b222cc9aec2b13ebb2ebcc3a2be343b36c131ad4a2a39bdbfb942334146a7b33ac4b6b43d4b625ab7c0a838b244a0864c5385793ca3719eb8496543aa68406ba5b0ac48baa9a13fab9289479996635e814d5966af956d558f585da493769f9d67569b874f82506a91544e947798649c839051738d8e5b619a745c578b88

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000010000040020005200000000000000000000000001, 0x40000111dd148000000000000000000000000000) :=
(br 86
(k 7 14 0x8d0234e682fd713c8175d10fd6541bb3884ec60becbaec4b7190d2a9701562767a05fa1ff1b8ecce0301c2f2f2269806bd5da5c642e5fca8af9039ea3e24208df3c691303aed243b084ce17e90d7abb414b9eb2a8f0b)
(k 9 24 0x149bc1932b481fe82238cc3207f9fc0c3d864ffc201466175d12ea58207f88fc6821f92d7662070d0c4ced32c85c170c30bf5a4136f5d40c2a1c0ff411522e7b0199c36440d81fe060b9946913ee450e07fa082e05d7c060ff5781c36219886bb81a1d3f8ee06815740e6c098187e0381904343191890cc3a4103483c60681483de34805030d209bddc130bf46241bf7115c0cc0b428f5d12b48d21d9b0fa822e873d1367d13175223c84d045d0e16194145207f83f05faaec0e291c4f4c414a6c1b5e870141c0ff2ebd8bacd7980ce21d26cbad2038290303bf887a7ea3107e4b053d770364b2917f67d5faa55e07259dc8c33258f7cc790b170fe230771b4c5d28437c6252903437ba1a482866337ac83606ac8f5c46654174a46cae5f439041969a1457ca97d0e52fa06d6312172f95c0ff073392a2442ff1b170391c7a1a05c456533ae81c4a0699e6da65c03f42627edda3a1934f185f6959ac59c34e49e4cc314a86c471fdb41c661f97cba671994ac8411357036795fc9a4950d9481c141e9484a67051a55e6cec6fd4876488ed3f222b3d7e870ec295c4c892cac416c102d622f90622e59608e9a4fe0e01b5cae7f771039e24515060d9fddc34813d00c662fd25512b10703fdc49b039ba487659029042948834349dacb38b1e904c6e07ed03fc1303ff052403a4b1cceee6181fe33248f213639f5832a97170e70d1da540ff44898ba034381fe3b4ab7882953dd321))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000000040020005200000000000000000000000001, 0x144400111dd148000000000000000000000000000) :=
(br 152
(k 9 20 0x34d2a6f81ae8640a654764ad34960803758dd754617ea5dc47d256fc067a25ac4954385e0aed4085fa03fd75823b27426198bf5624a84cd20a92061bd0e13934a9299c5f9e4f6fa67970353207fab45f0bf40ffc1073a6b10e5a524129c9bd9c0d03fd82952f3245f1d4abd9e81a3d24a5c5d04691da1c511fca8250383fc3ad32484a5d951bc2fd870300ff43818947612ca9e83d24b484beb7280e543a118464507f9a5bdc4494a904410d19b065ddc1ec6370dfca835f46a3b4c84c3e9740ef34a841bf1fb7f6941fda3c0e491901fe8777017e81524ef4ae30ce981839098188dc4378e50e06254a8ecf5ce2fdf46ac500d0e3579978916492ed0bf4e3128dcbe1a672946e7a00fdeee7343819c665038175d719244bdf2a2c81c69248ce4a791dda6676fef1b9d8f6779791)
(br 172
(br 156
(k 7 14 0x149947a2c85fa3207f86225c5932030d8155a6912c5c653a0da75a65e1a69a748217869820e22e6d3a19670cf36193d0a4c4ec698cd5a0ff22cd319052c879290704b36072f950529d119642fd33834945707489043d0bf4360d178ec19250367495077149)
(br 161
(k 8 17 0x47038820aef03032252f98cd20e414d99cec03fc0321f79297c9b64895a40d818c432a24100c62018d9f8683f0d01a5103690db89360383fd0e6a018c4a91d882d23185094820190ecc2181905e61bdf222f80ff5d0a205034894c6a1a3881c4a920c9d9e8fecf289a40e2e828e97f4d8a482a30fed50d24a8c52eff03fc1f8cc52bf21bc87e0ff01fe47c269250647e621241da6692e9641a5191052332534945c471298ed22bf2e944f6544aa18365f5f94c464a4a8d4d2e254c8817d83fcf471218f522414983)
(k 9 21 0xfd7c4718a1a4434315d118251f944332631030c4b60e144b207e3389143f3297c94630a2bf24d8de494ec030c6f24a07fae88603fe310d2ea5d466c1288a0ff030340f2e921441a8a6a094c6f2b903fc9217e876510d4bc88d82349188bc3207f8678681c1fe8b01fe25dc9eb878c8b1786419b9650f61971a88967a63710a494250fca686711c44ac93d01c0aa2d55ffa8460d92e8a198ec0a2911929f92e3d8385d07055101aeb01b5494d47b288ba5107710524b7e5da8c3649a14fe1b9b18944ba6c944bb7e8608c524a412e8c5c72208c76a307218fe7b9b209758de654671946419a3814ae292f0672203254a4019447b2a1eb287ac632ba23ed46714e85f2b88eec365e27d928e20333fc412bf52aba17c1a7682ab4af957a29789f7360ccb63392a6c343d24c0d741fe2b83bfea644f61feba47a4a2541c4ae29d496901f944340a966301fe4a1281d0c71128c5e4432588c312ebc8cca81a91132510d02ca8d8332283fd3a29064af91290655a43f34864be1b970940e12b480e713d4b9053a93066492a1b715f996f6018ba031b0460e03953f12e310703fc82670bf58c2586c921a17e92e9528925a4690da5493072201fe06534b807225f92e54f5cc95458d21b512592a0d3685fa318824a862325a280d9292e552f7e4a81a6d1b1992a3106cc92c415f25c6fb0bf496d32212d042595189e8b8be03fda4199941655126715d3a414987)))
(br 73
(k 9 20 0x744a8870681b78cc642e314b928820d104cd2e18c8a880c85d56de976a9ec94385bcf665438357a4a7e91eb0ba629708232312ea5c5d7b254883f3d8c495462906c72760724a511b4aae8381f8c8940c69975026236410de300c1a1d438bf419a5ce42fd03fc0c9ec624a3f07e35250464ade0e17eae89718be85c4603a88d65406d0a06950b929441b3880cc4141b1c80c9746c947e9528829ddf8ba393788a9d5f9bc649502b15220659fa7ea2208e50e060c8e41a760ebcd0e39353d2bcf64123a4432cba45741ec96541c20be86cba71050bf40cca9e80a710bf4c46a03a45c63d3b6312a4110b7e3105030624a36149eda6e33b104344c018c4362fd05fa3d1a8686214b4d0231bf1e82cd8331c88c5245254e8f50d9bd224a9deb0ba972508a6f250c82895a50c9141c48928fe0efc251a8bf411a042fd0692a740e3a11a440281b741d02c2df898821f88d7efa914bb180e0ba1c62254a81c74a5274fa32256f3d49)
(br 163
(k 8 17 0x68bf52813c83ded038ec7903b9d1885792492a271640a7f20bf58c7e3d03f2f24b3111cfa6f07ed2812b66d0ec14126c632a37a54f47d10a317d1150d04cc070301fe71aea540ef63e9640e368d46c6d13348314541b7a48be351992af6670d2fd5a37d9246924bcc26ce8b0685167dab466c907fdec953d3b250f28141039020dd3105520bf496bf131281d24234a8b8124cc7e23d71276566fa07fa047b7a2fc1a4aa32081a7a762140e460d6706c29339d936e320ad87e3b03311d)
(k 9 25 0x38cf2c740abc18b281fe34b7806691b98cdef231f8cf2bb5492ae81498998cfe35d95174522f3b01fedfc1007e85c622f057199c2fd40928366c1b094253f2e866552e9201fe516a83145f55a9283f258f472516a8c9c2f7c6118a2239901b88ce2e54c0d711bec643d4bae427f8347a195ca5d4c07f85e07f8cb8a28e3254da5ce36a3e90d243d1f994bf46d27590c9d1ba2839788a5825d7d1d85fa6705d366903fc03814513f6814aaa6d4d55a94c6e1a4a018ecc5e601944767187f4920d2d86abe7a06b8cb25f0e4dc2fd710370331c39a40ffa36f25421c657a851799be99c2fd19c34f6072de0bede87337d0bf40ff348c8c117975f42fd85030fcc47d33cb8a29503fcc669a31a4f617eb8bc8063ec2b04e20d1302ea9053db8c7d950141cb1eb50e438bf41b8c82998327d7185fa07fe0818fa6217e265f9b9ae953ea754c0d2419189d8621a04cf217e97c60bef181d181ce0a0414fa0d03fc7d4ca49e83b0ca56fc59818bf4491d95f201c59e80623e3711d1e4bd33867c6df255e4940d0bf5c52e45924d207f843494581fe4fd339ec1a08030d2c81c417b338b24131019030d01dc4413d6f1940617e81c62590bdc2bf3b0b22f250d01fe4b834764a83491b007f87fc0c3d924ce760d2541898ed5d2083306f192cd86d973780ff06a5ccc7a13170ad2649434fa49b4c62665d190f486071e5c603388f46433038a21a4af612cf45c2504c4a1a548641d24218d403248d8c7990ba6c7f64a12925c43b5087f6bf3d850f232124cc493f2892862417159957f)))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000040020005200000000000000000000000001, 0x111dd148000000000000000000000000000) :=
(br 158
(k 8 16 0x28342fd1089842ba0645a44e315fee391298e988510d18b32ad1882fd06ae8ed1e050301fe3f94434623fb3c42ba059524bb8779540864620750aee191c2ba0192ca269779518868a2351c8bf47745a447770a452485c41aa2c728718818e32a4ab986237492547285339d9e8e195018e431911fd24951889505258c4341324654d231d1a900aba0d44a448491419a42e82a14072a0bfb2a030d254de6910a4bb8e1211880b7e7f1e99cee7c7d0ec722113438431f92c76266f3104c4271950872a87770b)
(br 160
closed0_0
(br 154
(k 9 19 0xbe0544b9cae0fa66852b97a255a4987066f20340a06351e884961e88c97aa59b888637d99c41c64135cbd80681c526a03562977f0c819cb3205e295799bf81c625d0ca1885e5dc0d0bf95d0644289291dcbd320e137395086e303129047644a646f221288667028f5052f0e04a134fd97810cccba997723f43462ff2b360140c071c44baa71bd4e62521094bc3f38bcca99c034a806892113375247d0288c8e11266b31e8c8448c8840c21711e8285fa82670f4f238b2d722fb38cb9c3337179d83d1969b8c357995204ba330bf525bce42890b220d6f0ce1c7a3784c1a4b310a40d0397864072104a7747eb440e5d7f954b8b8a31e83919c10538a44fa3e9e47a718934c7fd718e30bf4e4bf779ddc617ea99c464cc2bd5a4a130505e520e9b950145b7b006f29d12b05dcce310cda632488b868bd9b1481c34d3f6e39b0999cbc3201c645ed3393b01309482ada94fd915033609a061c4dd49881c31170fa820739491d)
(br 150
(k 8 15 0xbebf1f9ec0c4a10afc2fd32b883a37129e86e4592a42075d255244a03cb88b09a08df6954bc2916451da2117075ed041725248d436442f868f2030d8ca0ff5d1742e4a6722d2e0cc94bc4fb8501fe9d03894078501c4a36920843b22129c65565dc2f1080c7a2152e25126665436ee0dc26252f8681e447276254765d034b86c95098e45f899dce283a63b5a207ca945fd034a92a0d254ba492e2e0bd4ad341094ee8b5d0074a1714a4883030b1222fb56e070261a3b106f2ba6f2092825248dbb8991d974ca330d0940ff05c356655fc0bf45f77248cc3b905e4927e060180192ccb9eee1a488bf5c4248bd16ee373d0651f8699ce2ef2e254261ffa43fb798503fc01fe865f0e86ddc5c5f671783a2f49250740db7819b)
closed0_1))))

private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000000000040020004300000010000000000000000001, 0x111dd149000000000000000000000000000) :=
(br 78
(k 6 13 0x1fe4581fe1328c07eddb0c673e061950441493d30c6a9f1c8965f028d84ca7870b017434f0186c268701a07f86d129e4147e9e410c6d3cf2130701f8c94279b46c1635199250e4197)
(br 148
(k 7 14 0x279197c7241224036d328785d028385fa36888c46c339781d128721c7f6e913d64ba0ff09e1b0503fcae1881e828e81fe1b4f13e246d5897c63222780fd055f946da1e0f8e24836030c5262463829943c1a2624904be851cba417eb88cc4f0bf4ce8fd03c7241112914c5d0fc3466593100f311b20a1e140371e14723a218d59c18d08ccda894fe3)
(k 9 22 0x610f1181c89309767c4f2e954828a10d6246030476c5201833bd43328223d309b4177e0193cdc3c6d088cc1fe0c47a17e8a3c6863f10ca26a1e9b88220f383f6c34e11a2b784b6982fd08a4c0ff034127817e86b8cbe3308cf89e418909e0f2270a445741279e80add4285ba093e4c526e074901a6d479540e0667279044107f68f2a81cc6292f88829debf20e380a019040a9663890525f1163b0892028a492553388a9d8e7a1e1ab8d1e47814aa1e072f858e81111422df4e0b0185d9551222650d638e8ab2e5e1743c465f228ba62070fec4f2090c5082c8c1d1e350a691415f1b54e6ede0f422be24954dd1e3a2e27c0c410b01f3e45310370508a099474175154e824f9554e1e2ea48c431656f13ebecf329565e1c9f2ec34a31ee7caa0d189140c310a2962f0f2ea993ebd18975c48f00c62a70f0c436240fdc69fb14b1a80e376d32c89b66d074454e310c73c07678c4533e92258a262654f014050f0bac49e248dd1e5d33d3e4c5208cf8584f6536954232e36115c6ba1d00fb052fa082e0727e465a520b9c410bb74da07c8c4a7489043b4a93120c4141655038174480631bf3390c14ca4b9f0060a6525954ce3a1e1b4be430506fd052f81ff3ccf819ce9f31014050d889ce628a028031d930b0d13)))

private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000000000040020004300000000000000000000000001, 0x111dd149000000010000000000000000000) :=
(br 158
(k 7 12 0x4c621a191e4268b092a76f0998da8156d43e7cba02dbd3cb531a1062492e49216de27bc9482255438ba18844140ff91a44be268a03ed9e8724c39698789e522f214be0f03d125f7601e6e1a290be4464f67a4888e90e5d97)
(br 156
(k 9 18 0x698a4260793d1203e4cce8f16b91da1abe5cc788b0f6482f84d1e1e871fc8630f930513c26b21c93c47c8340e1f121c86e9e8711f2d17687998e10d2fbb2240f1c54617eb3c27a6389c828213909ac80a4f0c81a33594485c1c9b91d0a23c142e47bb64d721e15f21e855fd304c2e891993ca4440d4483c0785f4c520b9947e73167a14af4ed03fc52f60bf45c9e034666eef5942c8a086503fd3c1e834e40ff225641917ea0ab45e0660a87bb01ee97bdd978064f03fc27d688c0ffbb17c48881a5f4283cca0e1ef192807f954332fdd88872e303fc85718787e2344b8a447a820880ff20aef4c0cd124fb7b88b1dc6725daa81c346d1a622e31ea0a7cf82f149a62f03dd8946d1a8e42fc0c6b16b90512a0878360f044a411174f0be2541278724f05c9f1627d8899ca1148bf4ccb303c4a5e1c5c613d3128225e3339022be1b27a744a2e070d01a67718449fa607104a67c2c018793c0f3913c4685172c90e3919841bf2a8347e4f22c587b105168daabf1103c6619c285c412c83ec0f2234c3d6e5b0da0c0a450ba9a7cdc0d44a1c2ea506ead0300c6e224b33884ae1e23130420a07d81c5e3d01c0f0d278d806231303c9e33679cb881e22c3c0d2f148cc8259031f82641439b97e360793c833f3a19912bb1ea78345ea12549)
(br 161
(k 9 18 0x519142e11c730e07f8188e07fc89c40e51d0a8703890130542818f417eb8806250380ee2019ef084402818443909b88067a0d80c261ac3a2858063321e142503f7c8ae82f9282212a2eca18be7e11495466e711a8be513d083723f90822034e90407f8c42e6511e48f49784b31fcbe0c8c5aa4a7265bac3637170b0822e551cc5d88aaa284637250959e44341cd880d9c868f594b25883614662c494420381fa06370509421c88c6165e92918f43637174f174322ebcdc61ec49da0d9308822520190e1c014a40e06019a86a7a414890dc8b1328399c42e3112295883835c74603b0a1c83088ca3343488c57e7a1e85f6d520a1c876d21d96149444838850b8bdb4c233257f0f365765d0369e0f07f46b7201fe8e48c7e8637410d81b41ecaf4a23f1ba783c94029050ec9432240a3662094ca129b878826abf3d0fc82371a8f462e2039b50d4108a14675e9a86c27f7878f4429186cc6469c43104dc5fbf03d4c0cc3d0d7e7a2097c1b0f7111246388cc3cbf222a5466e078150c253bc6e2289910446c340708c3455911880e07f8e5a61e0b032840e5ebac6e4601684c2274301472061b4f0443287a189e365f324b646078cc0ca4531ba1c5d9108cda3302a782e4f209750e168b3e2440c0527b0c6a27d28d88ac3428d45c029748c11351899822311ab4ab9179296a25094bc0e892110c6f3e173d20cd2828445f5218904431adc894f441610f17e432a81844523100c9411128c4f61c4f03d04621988c2616226c446a727838da0786b3c6659250464f259f3949)
(br 74
(k 7 15 0x69251c6a16112ddc6552141a9317814528924888962eb98581a11314502c453f925426211a71148511508144738c0b42390886cf81e5cda87141210181e1188b8caa21292ec924153d08110299434625f4513)
(br 162
(k 7 12 0x450d4229e066c624312ec8855032f898164f329b4be138c6140d2e994030591c2231858904eb12aa789e1b223620844ba0caba25b1178390706a1624523608e973e03d39544a263d0f0aa1e0bf4ab1220844363185114ba663d87)
(k 9 19 0x2f4498eba6125498a4aa449841c211fcbabb448bc9489291100c032f9f80f7e91310b6610d0780c5d2d80cdcbb088c4ba034316c82473e129744631045069c0304afe86bf0cd62225d2aa280f1a9565c2517514862103154224514cf8c4112e90c0617e8c40f852ac8a261cb9419243f03d0cc6124e47e471aadefc2fd2c5b24f110444f248685fb224a189240bac4bb0a654f0940e08869249f1212d749e0d1128756b1c8e376d2e8fc1b0a069559645143701814623f01d2e4f13c2efe86068bf4708292d1229112252e174883217089aa290501fe11430fbf0637e17e89e86111c8a5267c07837ef4f250b14f29a5c928a22128fdc42c41c444b221f90cc461188942fd1c4467e9c6c49ae8250ff90524aa3100c527b011218199c42b37b319286207088317b0305c2225014a54c418192c42411b90d24ce559f0c5daa12a81e9c3c491ec62551748203118917e55108192c3dc44b208aa07018444a1e07b2822255f910c455338c54f42488c64c5d250d092060d8c4310893f2ba4b11926241118c8a28984a0797e5c069f0232e8a07974061118956445205e5dd20b80c222f0c487621e1781c4e288d45c343681f2e22088bf463120c926a10b944144a3f1aae84b1713a243fb14f2e49207128634e15fa06915393ec53e723618a7c7e41298e4f20440e1b1bd380c1103cf8781e891b4969f91b89e440885fa82252a8c5c40517a244e679c8fc0f44b68969f229ec6e91170d130b))))))

private theorem closed1 : ClosedState 0 238 (0x200000000000000000000000040020004300000000000000000000000001, 0x111dd149000000000000000000000000000) :=
(br 76
closed1_0
closed1_1)

private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000004000040020204100000000000000000000000001, 0x11dd049201000000000000000000000000) :=
(br 84
(k 7 12 0x2247d665997d0a2f828882d08865ccde7a224750a0a954228b221183e19a5219581181444565c87e444c2e9a138b42d8b5c83e79450c8583e1687e240ff4a684d37a1c7c144e559f0d61d089ccaa8a2149)
(k 9 21 0x6b258085486008586815b16388c23275691cb409a2c2c5b6a2990cb2192e95c13b1c5e65b725844275fb68de130e4cac7d31699c846f195f042026a01a156d2dc6a5f590893404266f051f1e4bb42238cfd8b1aae40d0aa2c1508cb46a0442d76e6841300a228b299c4562a6f1a8fad44b2c4cad605379ed3810939d4cabea70e2032c89804a66f0507c1857cb43e8e225d43e0f8985534ba00c46b963899e4de63ae82d0cf9d21f03e9a0d49822ad05013d450a695c3e931308cd5269d54216910f855acb407c053e2d8b1ab28023709896535f9945fb358a82a0f80828d45c05cba5a160b5d47c05099c42aa20b59a1abf0f82da10f8057e44aae6056a223c887cb41f13005771c488ad0c6b0991c2a5d0f8446bbf1a858061c133f856172382cb4ba2e85d028691c8d6235930be5e51432acc0d120147caa2d4485c543084d7c05422893fd8f828be93851aac9bc151ad388c168e44522a700171489c8022e462f8d4d6de1a55854ad1d4348c235316456230502a4b158887e9d34742287c422a2314465119384428dd91caa47d8464c138a81601a6828f80800a446a8b621f3287145698dc9ab5056b011d1569686684108a80c110697eaf6228829944cb56f1ac96350531511ab4043e060a984272200d94ac9101a14262214e2a23130882a09819c4569a018acdc1475240e23a27015d869756a0082b5480aca1c861302a261d1ed39bc7c13359bc17dd47c595da19f0aa266f009b20314c84aa3a114983))

private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000000000040020204100000001000000000000000001, 0x40000011dd049201000000000000000000000000) :=
(br 74
(k 6 12 0x284530aa504e2c029ac27260b936845200d422947e95f372820575ca713a397c9a291f07c36150981f134dbb07d26599c806111b5d0361323f4a4caf97f)
(br 67
(k 9 19 0x449350448d38c5cb1e9ad14b419a3e9c0aad2e91e3d0291405711f1b0d1e92087cc36eaf968294d1bb30724d1b7bbf8727fc70166d118a45a3a1b9b0a54e368b47291145aa16478b48f29411d0a46dec114da44748ffa3e365d29c2a86291121a464483e5d44a69fc6e1a9851c06969053613f65a8a39270b054ac5c0685a445f02e1b0df9399b0d115d8eaa816571975c576d119425d0ba2e9a8f2f95c73a20745696152b82a0ff7ccd6161bb69e6860691d38033dcd85c161b8888c11058dc6c14168588c1bfcf22e5f14e43bd472ed083605450b66d844111c4d43368e4b49c27eaacf8bee126d3e5b36a9c7c537b23c5cfe0f4d5360507a61bd288e80a531bcfa088e06bd85a2e165e95955bc1d0769486a70d94a0a1143ba2a52f9984e5fd710d94de034e4ae056d872c446410754e6b298a90e150e8524337af998be1f1488c4b0288c753461044163a16975bdc453074de66232b67)
(k 9 17 0x297c5282105d23a4311822de1a7f0151239069fc119b0b06d0eba2e8a40e8f0157c7c132c426222b5089a87069b45211059fc55541e8346c3d6506c611a90c97222933028ae3926974b2099ad0c522a02834ba11854531211855fc91d71a8460558a3ecc232187c529a047baed2e96846430da68151e29331111c1a8d84c47622b8a8ba611a90c961a92d62432d0e6961b1113454cc2ba087cba0fd288c410abbec142c21d2c144625854cc8e0aa1c3a35a5ec954ac5c152e88c1a2d2c8820d2e88decaa0ccba27412286e22119683a0d4355a5af65504cf2421615f22702cad4548bd96954059995cab760d5d3ae0d51fabb02bd95f282038848a5706d0e45d295ded76e405088748a5721cae2e86858ba0d10441050b158ba2a57172acd83304c6e270d478b9542a577f06c37138280a33168a8665ddd328650882834175701575ec7e4c16dd974fe1041496276b90c5202b6cd82b829b454971220815a70e858c53584ca62a0517c0ab317dbfadab111cf805358a88dc41688d4e17a1014a46d169066c3e229a0a4a643153c816c5aedcc0a5d299c42c5e8ba2a4109a5a1743b7f5cc268ed3c88bede308a66f2e8ba1c2d5f3885a5d0f904c336226617c2a91168e88c1d2e905e4de2590c7115332b67)))

private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000000000040020204100000004000000000000000001, 0x40000011dd049201000001000000000000000000) :=
(br 84
(k 5 8 0x4111c3e874521c8f261ca6c32150503e05451304e351f21)
(k 9 22 0x1bc7c46029be6d447a1bcb2b7b522492239b612dd761af382a4b088d41245fbd1270e2111b0a97dcc1249cbf6ef6660e5524e132f91db47d361616a0a2352fd8be493a2a50bb7f303d110bfcca331b0987b460b9c42f814dfe1ab881ac50beb80a1c6e2589a6c2cb11e85fab47802e2661e8ad940ade5bad4a6351b84c6515b7d480600a9a2c4902a6c2cf3018020b5345e88166fa902e470d24f690e370f97c1b47116d0470ba898c2a020f934ba26b28a0143e470319a443281a446e1a344148e008e3123dc88ac348c71118e2d90d8680a7a2f88c02139115b7815a240c143e249983e9a23590343e11899c4dd0282e821fca697d5a163a069362b45e30e4ca6d03a9b368586ade1aa1994bb230d55054569240d24dc9cc5f28a1245684419b1c46a8f13636911ba08e83d410e8461c355d1443aa911e71474d8e4d6870a88b8c7c2087c742a56016bb4d8ab6afc158a9c4141c87ca2169665118980a0d5c4861a814f4ba2311158113536a1c462b916fa71545f1d2180a6d7197c3b0e07cbe930100c723559074beda23b30047a5d43e38471ec8c047aa74390d940340a021dab07534010ec98dc5c0114c82430d02caa5f029e83ebade08c0306b99554c1739dccaa22088e5261f7108d9c4b0288c2c4c842f8847c1f1d24893421540464905c23dafc6a0dafc6a026f0b3871eddc6211f5093836174382e1621d4a496d90e3f911a1050a222124ba222b6fa705c720b0f8471c82e16111f00c223d01335983e410a816241f32aceec170285401b15d9319))

private theorem closed2_3 : ClosedState 0 238 (0x200000000000000004000000040020204100000000000000000000000001, 0x40000011dd049201000005000000000000000000) :=
(br 152
(k 6 12 0x2588c13531e859010881a1d2ea98f5cc1289ca46a04c546a03535380d0123122020300c747a117349004e21d1ebd8148aa442292aa19)
(br 160
(k 7 14 0xf2290daa6430f8d8b2020cb78222953622720454c86ae2908ce28f5d03b98038e8f54c462e85c82de0a11a3c4c2f5b436a66f0029b05099180e8626cbfbc32380ca4118980107d8288a482615919ce1d03b98221d0f9cc821b0aa4856430886ef45d0a9cc669c5f11a9c6d2c922861c9b4220da71555)
(k 9 22 0x1c1400c2a0aaf94588ccc01a4564de3e0a4360b125d004866cb78685d031e8030e57088861b2614d44561f258547a05f23d9ba3c4402149e82687219bcad141b1e8d45213118b26f7b251b24a3d08cac745c6f3098c7a37b7f5161e9bc7fa7b04f93987d7225b754952de6b039221f08cac4d14272991c1a3d8340e4a611623ff8694d222b6f1ea1c041285d521fe80d03652a6744d8a4376e01918f4de4fd050046f3d0020aa6e606e1f05e9130ccb2c23a1b80a332500b3c89208059f62220cd64528735ac4861357490444a0822b050a9244b6ee31d09435b72985f531a8cdc63ab21c42a3a04496021b532cb6882254300bbda44725d248743404225f231da3a110746ab2436b0961c25479cc350ac8c8637493db7c282b49045462a1d550d46f7b17b22119edbc0438a8d0474aaf2001918692a4c1d3903808251d31915c62905c72b24311e663721b78f822809bc7287274980680a1c366f250054c1459289bc3639714910c06153c82a27c96c1526560730d6f3c8e4028f050051b1f00b9c53262200456de431bc957464134780a2304c549402b8cb24319afc540e869192cac25159642b6fa30ca35410f9741b430d40a3315b79e8461b0a825b911718367aa65697496198f90c6a1b90db4350d868d91b359551c461a9ccb6876f91a7)))

private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000000000040020204100000010000000000000000001, 0x40040000011dd049201000005000000000000000000) :=
(br 150
(k 7 16 0xa2a5d1681a06a840e2e465f0b40a0708287332dd0a6a2d004bf4a050b186351c8699c26464e13fc8fb0895c209996a2d20976942c0d239302c1a23550ba872fb5cf446910ccca2a918692256de06a4a209341b4e0b3c88c5a4e1245b0a4d159042a208824e4d33170cc222ad288e7d0c20af82a07e9246a931c828b4ba04454ae2eb2128b51259c7)
(k 9 21 0xa8a11f0382ac4050a898830e491686a2495c5427c969389a175507b1b6297cce17331250add5895cd4672698a1b03f4cc2edd2fd281a4d5297d5433050b0674d038340d2f8593815493385a1b4e39834912a834734e5f8702b4e5309653151aac4345c250185407e83404428f92512ed3b504ed01054374fb68705094ce07e89a018286cca0f805d533b8c54974fb65f136d21c0a2b9540a1fa707c2d0d02e1db40599ac424bb50eda0a05ab954490d37e80d448f28a0a8f900b0086b68160543e7a2b05a52b8bc9815bf09236c50b854a7933307d948f0e5e4d45f0b9544a2c42ace551ffd28150189cf25f1296867152f8982e36da860279f0e84dd255395f249ca28887270b0e808b4930fd3904d4350f8ac0d1b86db415bc0061152ac50a02920a5f33808805138a1a4909892562e06849158697c04198e524ce9a4e198016c8cc562e23f42ded7b0d9324cdeaa460989207768be491181fa22511a8e41426b3c4d5457931682a8f2b8b87d640684c14be6705b808b40ef61a461b2022b0d0f905bc05456930d172fa18bfc65700eed05168be3519abace3892ed3b4aae611209da936d8443e670ac823d08bb4558e0a76a140607e924aa1ffd12497682cf90ae303f4497683eaf260f85435198da1c148f172aa28899f249e457d87d14060fe38459f08aa9044c33247b46a110550e277b71826052087c2bf51ab385c94a4356b811038ac148c76828d50ab2118554a11d8912a54e82b8e4c02b1495c62281c4ae3b9c75d))

private theorem closed2_5 : ClosedState 0 238 (0x200000000000000001000000040020204100000000000000000000000001, 0x40040000011dd049201000015000000000000000000) :=
(br 160
(k 8 18 0x389af553a19c44923a3692416193d9bd7a365e874f616864548a816222e03a66168ea61cdaa6b0b0cf58f456964583fa198572c3d25854741b47bf0a6bf0b3784c22379281bbd38efde29d15054bd1596d3faf319217e297221287dc61b370f411155e83d1b339bccd0c1f2e8361349138e40ce847c7202b4239175888bb40e02517328f97685da3903ed89e944b6d02e3ab12389c4139372c8285d2d17492390d0221a0ab1238072d13f219428dc3562050751f6c8c04526856a0755)
(br 162
(k 4 8 0xc8d81a2b0fa1dbc265503e16432d)
(k 9 17 0x16867b558863511b7816a36b0d421998b4464bd6014d622128e83a1b330b43a250720a330687fd44541b168472d3f934444a0d4b57437150544a672a89b882d03915446a1050a050ad4afc7435854b426fe3d9c486511081a3c96b9c42fe2edc8861b13110d4111b02854261b85474954c268a86ad61a954f62d14a0a11169352428815e61616d2dc8d8220a8448b730e0886a51088352494b9129045a85358834a3a0826a1a8702b79e839172e9ac059842225491b2f4ce5b4b0111735894b48c08a9222252d20c29541693a14234919a1623368829d430a9d2390e88d2764730946e3af612c4554342d8b8c20bbd338e419a08de0b49144162d944b6f4aa3616a58ba468e0b4dea10ea74cc356d04d3a21087647b7279b355a02ada6685493d99c961e44333283410c5c26272d05c4e1916869191c0f44a3a2a8705046050a8f54a3a96560b8445911815bd4882b9a165a0545c5e1a49a081115118b405413915611155510e11152e97a5a244562ab22eef4aacd0b17a5a46d6388ac4916a379105845b402c16f54caa65150552c4c2a82d20b6c4e4c0f5255474544611738b04d0545c5e2509a2e22b71b853444e09c73a2a50b50c6c0d42a5ba243a25d21523d2964741743b7998ae058b42a27218d9ac06d08bc2f471ddd14c4a0bc0f22711b14d2c07684344ebb150540a8d4324b6e258d4368f2684399b6e851c4615b435109bc077b0c84a1903884f4192b650cd423792c363289c55b41c4a2262ab21344a220892fa5762dc224b27caed24ba390384b1d3784c72072ba5051f)))

private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000000000040020204100000000000000000000000001, 0x50540000011dd049201000015000000000000000000) :=
(br 94
(k 8 16 0xe24c3e131707c0e0aad58858441a99ec42a1f2fc4903809bc1401438b4cc4887c9602110a8b5ec85421ecde490384584ce1302c1fb1ec6f0990daa8c1494910159c237b00cce23070f6020083c986742f20a86b0a429982e490e66635cdb10e6e51b184d427ae39a457a1e46d0e0b92998d50c13056130b82835242516c2b1c8e4611d8e1b07ee4c264290a460aa6168462e00c28d564890086c230d8142c4312c3bd8461242e8e428699ac48f7b439862350ac4b20ade8a0d8735284415e6794391c73b10b2c80a05e3d9e258500e9301b16f19)
(br 164
(br 154
(k 8 16 0x221491dbcd61846e3613d880ead768a44e9a19ab88d242d0d8523e00c363709c4c155a290149b622d491b422231aaad986ff1be285a42b581511b59bd52bfb3746625082152599aff35844d1194cda26199244e230fab4208342a1f6b1240e1fb577d8281992c921b22209240ea21688c2a3a168fb98261f291705a1d03764a66ff388dc1703929bdec1e7c49d26054be5a131b8f52ca108874da29051e46e6a2b40117253c954be37bf87)
(br 102
(k 6 13 0x29acd0e890aa4834040da24021a157f0021a153d0b202a31e84534758a836230a8043644232b)
(br 165
(k 7 14 0x8940f9061c360111818d68708f642a1a2e48606230680d232537f5806cd0848c5f11834b4031b710063505c92156d11808b4108d6adb21ff00a3a0310ea90c3506b786d4c23ed05468b088c71fb9298e686013d)
(k 9 24 0x92190da2e03c710c525a0342fb3285436922c88c5c04208c8b5e4e50baf5ac168ad1c1b0c8697dbc0b524a4026f870f223458b8d603574780247d8f4531e8adbcf2089c474640cc0636234700666ae150f4de378e86ec83e2d219be1e4c2b118a22898ca6b2230d425233687a1558853158940cc63d2588f6595240aac88c5c04521e43a1ff63883723613c381a11958f5bc142b3786c4a378b50c029354c6e4308caef7141b6e92c0a2309a3715119bc864895847137a0f844010a80d0e0ab11222a1f0216d12a98a4292b3788c14430d168df0fb29226128ac7a0ede82b53004f4062d268024a21aba486410ee452821501c1f947cbcc6fa300cb7b4bd1e8941bfc7a0701128c924268fb0823d0733e6a413028bc53378f6f4820eac59a6f0d90d240519111fe8465f0d92cc6190e2211b90ca2920613fd724337804f4b1118ccd61b1124e131bc38340992c421f00a6a2c7a371791731ac3fa3c44022b03f2b5549387ec5f4395c3d0f794020fd8463a5a1bcf43a370bf6863e15bd0a43fe96c6e2926802bb0fa3a1c9c64146dc7aed012186ed623b7a1c1e94436e23714c3fd04764764d24479e8a2371ec587a01a30646ee20f82e030d1be1cbf22e6126920225074a20a8bb686c1f0894a1c16142321a1c3603444110ad22bd7f4305564410a8b4945c350ac222543490ac0d209c764489e4922bd9256f61))))
(br 148
(k 8 18 0x90c46f6651bafcde1b10e76968654a920cc0e1f4935464191ed2292bf1691863289fc0e9207eb6851490c98d6404f224446431e99815012188c530aafedb43d65171243d489ef547b791b8363d219229a471743c2882ce0560d51014888e6d32978f50ede4e1182c0b11bd96eb332a497e5f9454c4663590191f3cdb9042de95242c6c314daa53c93ab452170e670ae2a2300a1cbf1b170342e124f41a851b2087a6ede0a3380c426319c3f7e08f64cede510e2510d80db4bebf9113164460a88e4411868b5bc37218cc46356708cf2590890c436f7b00e0a3f80e4ead33219bc35594961)
(br 176
(k 7 12 0x325691c6ab782c2d00c3fb6a1a208d42d06985ecaa190701144037b1d602870354229851045aa6de2f4b4221490c8dc86f41168521391244567129858e811c98a482498225e410d1d00c58aa06c85b501038ac0630ae56a5b26a17f)
(br 174
(k 6 14 0xc6731f08c6a299c4de3e420d486290a939ea441339d76a9010c82e0a8be15bb1a93924667f1f0824e52162b0f63d2480b08821ba1)
(br 144
(k 7 12 0x60a39c2a037e115315882e1089e805290063739597102a2d47c3baa671bbd91e370a63ae6e7bf0d46e410ab8858117b5f80ce2425b8561b0dc341453731e8840d07d6a07037a23a022b2091e2e870b6f)
(br 154
(k 8 18 0x5f925ae35b75499326072145706c997c0eda230da028393ab42323ab64cab1210a724702f38d1498e5249a5507b117cae4d10f265f0390aae0d7b11cc20ff08051b37b8a480f5a6623c2a130dc9896911a83ac424935df6150501c9a462e03e4aa475685a462090e922d0fab64c530e586ed568aafc6a3464ddaad07c820d1a92c2aefb050ac8c5c24a14ce1f0502680f0a4985861f1c8b85ff2386a4b01c79c476a4cec997c2d05416b4cc740183414462d002134916d882a230544e0a2e0281caa9a003bf1eb99ec04266b8917c2a0087d26e62fb7999095a1f039540a815240e244b456461f171262e474e8060d070f99d08224112c4c6a5f0e457248aa1c14b71f1acde2d2129)
(k 9 17 0x1042a118141fd2a86c2b6a03f68fb07e5460e39b849d0ddb80a6ff3884c3984c1b239fec6b6f22708472a8186cbe0291bf0565a47e90415ed15c440e0f84482e6359727abf3880e72870501191672a8afb490f89948d6851685c8e245cc0a6b00a06f61a06814cc00b98063715a4524058533a6918f62d6101349185ec616b032fc46288099dc43888cdc441b8a80c034638a14aa6b3d8a27b1a9ace2e731808454c2f8dc060a02b884cac55118a43fdaf85c8e4e998d64564231c4be00a1e44cc16af958be1ac28ac478d97cccf46cb894c9d91158be7a1ade3a2a97c6e6717ccf220140c6a5f2adf8be008b4546af6006022d0d0045b1200c045a6602ead2d068e80d348c5f944ae37490ff67b1b954cee23d80c6e2a154c63739afd24ce170022a357b5319caa470ff69a350bc8ac826862c444020d44402662f9eb7826711e822c70980c7c230196a441f272921))))))))

private theorem closed2_7 : ClosedState 0 238 (0x200000000000000002800000040020204000000000000000000000000001, 0x11dd049301000000000000000000000000) :=
(br 141
(k 7 12 0x2bcba0617a17fc888cac2306202da1f4d5f06c2e8097c5625230065f5337b68784628de80ccf6203c928d6d5eaad6eb10045a5f0943c7246ae6534d1a5f2bd6e5f0f80f8ec4894422b530fffaa06632dc2fb1b05)
(br 150
(k 7 13 0x3d7447039549c5f571b88d04808745f2d67c8553519cba5f2a838352397cce370f09cd08cba03c1c025a2b208542c17d8032d0f05a090f0b02a484903969742b5e007d4be02abc479613e49aca11c6a126779b705d350f128f4561184a5d6c91d1e02415f6f)
(k 9 20 0x17d3e268c81e4a064aa1e92198661958839955a0657a53108f97a5a8d0f03e36f507a691a0d734cac7058f8b51c0cb9c8b9a531142c0be5550138436a3234a2f300d224202005461ead24846a13306c66234d2514c46560c851299186ccf92473404578f8320231cbe509006018ac4a5a124133954268e57c3662f2489222106c94355947878a625471581e47236f0da0617d837356505f62332d8922236f32c3a2a3b88d3a138588b09e346801ad018a474535091c521d0f402476f1f11c237906b668f6f0d40b0106442f2008b456de1fb5d17432470482c561f1e856bc2905a744603550f9300212190d91fe3a87ccb119bc1e095f01812192f6c4da0246ebe231ffc362fb27feb89f01c04de095f83012beca2f83c32ce5094362750e8a85f47f8075f8332c781d0aa683e1e008762cf20588c073e26a4aa83d010aa3c1ea9b34de327a89aeb5f28a2864a447c2fb0170c6891118540401190b06c6ecd169bc560b9f270055e6f0e82a013caa8558950a8ca10b5784c9b9858c98a88cda3504e026d0c6021d019982d331c918aa930e9a8ce552ebc84e0188c4a51318082c333d090f0b4ff60a8d47a318244a351ea066372a9b3764cecaae01a7c4a491881e255f17c2c460387ebc0f018e4428d1887a6318c5ff531182d7c216e95ccf90d4066c98ecd4c16ba0200c3c1f0082c4a00ecd1263ea23b286f96120e81203288793466675791c310caebc818daa347c77831a8af0a8d47444ecaf4723e1600c7a4d5b0bec635e80d7c648c44a3e35afb71b17a36232381d010f88e6a513388c3c7a2b6f05)))

private theorem closed2_8 : ClosedState 0 238 (0x200000000000000002000000040020204000000000000000000000000001, 0x8a00002211dd049301000000000000000000000000) :=
(br 173
(k 9 19 0x34ba5f07ef28177a41a4d8c759298d946cda72b34ca0f15221e393399849faf033727aa731e58c65f90d2250a55eb72288b261fb2dd061122b980fd368b7940cc6a7ab06c5a4d208f462a706c54dc830a8832546802090db28a951c4878198c6e0360f8d71818366e6306d961d159303d193720c0d1a0b319522a0180b983a1b074dc234ea61a58ca70795fe1d29f2ceb65b1aac6c2dc248f822934856dc94c343c195b8d819ea035184a0320b491aa7578e8191286974160ea0bc9ea25208546cdc14235141153805469cc44625b45bc9b807844b6258c2418444dc741987b2c8a2501230ca4a0c9245a610f31200d595ca61f1ae30753a0306ccf90669c5d0181fa8ff066c4a723fd86240f3941e121d5705b17d8f95e1101a64cb1257053d02d20bc86c3c7a1d3735)
(br 145
(k 8 15 0x2ff8992fa24c77a37f8ba0d2697fc8ccd394cc9909c045e5f2e98c8c0e9985fe2a1e0753e02c917d84d0789474126e0f846d2118ffe8505f2301128e43f67ea1508dab0107c9a5f0bf72238d4f818a31d3700c3237250043a0e9b8a87828c9ab1b9763308cc64707814dcbf2028dd1f0a428bf22aca1b80100ada5e8dc8d3f218ef4be6767ea0e8dfec91b8be5f911e1594511441412824de8cba010f53074ab07c5594070dcc4012fc2b4c1f49056b)
(br 115
(k 8 16 0x1546b2b8a47506753c422b5af4321d264bf25f512da38d61bd909cd6736327c6eab29851058d2bb250f2706c0ca39b8369d1b8b43a5b5355d38b606e2fbcb470fe1f149283a290b0f004364db4af0f8be021e8dd5e1f0f0d21b1fc709c85448f8dce45386c1e630109cbe3f361a464021f0a20200474d232be0086f4cae4cc2978360f44abc8e139c9482851309ecb63d1096974d20f8d88e23a9956530da64f43c21419a436ab633303e33129a49c6d06c99840e8f83414068e8cc7246894423e55169a704250c83a250d8654c73358d7b2690d8f9e8ea393701b1f418cf04009ac3b1a83536365)
(br 171
(k 9 16 0x5ff1e85808259a0301c111882c241a87fc040d3723016e301f71a1e851e86d4c118e4d24235016693502c4247289180a7c010480c511a9a445010b46a163723235323d0042c031e90a9f293828858d80c113b82c51011ba7c8dcc0787c3d572e8bb0abd0136451770b235a42203d161d0103cb46e46132461b511b846372da3a9d38b2095793a691ba343c010441381a6c040e370d1320f932f81d7409698dd34094998cb48d8441249340c43728d4af868771101a241e9a13fc2c0d1891fe92121184603a906d7c04ba0be5d0108a886083ea5261a5d0301b326e421b94402038dc9a620381a386a01ec97d56a702c0900a7c421d031ad48212cacc1e4c4d4703fec62dd8d0a3d2b834626e3e0a1147084969040c21348759aab298618d22874d40e91dba39264b40c8c36630111a1d1c8140c07adc0d84c61b1ba48008743cabcd1248c055303319046f3e1e86c11809040cc4729cc0c0f029098c6ea71f65)
(br 175
(k 8 18 0xc8f4288c8d5b24a20c647b3e2dc95c6210d1892d819062125e5090455fda7c0c7a64928f6162362592420d83d44047b1ec076af20851a06511442c8cc6062121fb370dd4229018523c87fd3a5aaf0657423404f22111f2875540cc9cba1e0f86e032d6557019996caac6c066d118123a048846e190e87fc34e505a063707fd942fb001351b87edca179740c3d1e4c1d0482c190f4740673f98371b9f27f8362880c040109003551d0cc9d493e371e87412288747a5d0183074032d9b9ec7a6365004bac92d8dc8dcc455e9ea1cb24223a3283e353e024728d0d2bb24840c990e97c0188e245181806ace5470f51318f43128a34993901e8e9901849b82996058744a079dfacb0eaacf4d442bd2357a559561a360043c8d442e8f43c622337a7)
(br 85
(k 6 14 0x5588c120cc6c1e23d71ea0f1291c3e1b033193a9c5d2d9b8d2190dd574e63651cab31b97cb64617e594c6c26ca3c3a2ac6662b1631948e0f031741a460898cca0243d1c0f233705)
(br 87
(k 8 15 0x4d809053b4e37094468cc9c4a024609c8c1eda1384e319b194bda6190bc27044d8d83c12190b2dc46374280d56db818068ddb9980231208823a16be02434ea2903d7837234e992091186d3a271968e1b37d30d41e1114d7a4806b924a7407692080b5388c8e4933568086e2924908061b1440369008382269019482fb0da752495741d1a84435224ba065ecf8067a1097ca6e418904223603b7024578d80edc940300ca40d33ed462131dbb28dc0f00e6636372b9969ceb2f81c390398db21ff2241e00938441b0cb64948e6a370b1f)
(br 150
(k 7 12 0x1146e63110dc2c031bcd81a032507be5238180899e52f839b2dd4c8066c9e82c6e024046e1d8d08d01092482d54776383879a846b31a94a248251c4e1e07add7ccc06964352acd8bc2a878b40f990905a6a0e5f0301f261066606350917c04941a8086a8d2d06a4806374165)
(k 9 18 0x1321b0ad3d468091a037184884169e80cf64a12cd878f607834df34035a8cb517b71812498d1b918cf91183e0f0908e4a1287fcee454e96d787a0c9a9b40c9a95a1e07ab8091c01239e4b4231b848585d00ec55a1e12824113482416321f0943e1d248d20e00c5e0ef2ffd0fc80901a381b62232bd5a1fab07d8d2078e8410f87e72c690e82c8cdc34906bd5150a3c351b975e43c0f1b98d57ea3346eb735118cf2cca0e8c556451b98cca361ff192292d8dc7c02cd406c95108e031a5a08c0cc6119bae8025d148dd287ec25064228f8940d129f1b07c925a6680851b3c040ffd9e02690fd803ca0663ab00d07c68080200dbabcf46795d5a47010b0d2025a24864020903d5c94d40f668eb5665adcdcbb249d4aa36034cd168c4139606631b8f9820f405545a34c0c7a291f07c94d5940c9ea7dc6210392416c495c25361ae6893030329f5f1b0496e4910969486abd17c5a990681a0f191b01e323104884c6cb8200a7c4a490c81e79350b33034920f0588a22c682c10bda348a5a5f01232704f528303c9f03cd0a2362d31db8a9066dc0cc7560640eded587add9a18ca2be0d668162734962a232d06be93630ff8d9985100ddc1e0b1b84a7c0741ffab510882d7a5b012319a3d031b81f3700a36dc5f630048d95cc0583322809e9a9ec3d23432af0f83f51ed90343a453da3c453dcb1149ff81219357aa8a3cca1ff08fb516cd58d83e1e9ccca1941058c42d23370d245b9478dc8e7908c6e698b07a37239a8cc479611eb0a26a1bbda7)))))))))

private theorem closed2_9 : ClosedState 0 238 (0x200000000000000020800000040020204000000000000000000000000001, 0x20200000011dd049301000000000000000000000000) :=
(br 143
(k 6 12 0x47332f90c0d8f836092b998ee47ca2e249a610315c060900dd7565f3d00b8b010d83d0b71aacbe3a72a3e45415008022d588dfe0a8d8ce5ff01a681571ecc384c135f91)
(br 163
(k 7 14 0x2cc23133036fb123d2f87a5f151cc25791cc7a3a612fb94794300d0e432f848369f21b95b42d8e80cf26bb2438f436353346a431e8b86a030aade49122ea397c9a0f231923a3c875925d0a9290d3e1367)
(k 9 21 0x22d5e37c8dcbe8f118d461d903d5a03c5a66353ff954be0c85f478368e66b10b036665f58994a56c0b0da34f205a373552e3004f23c8c81f912cf82478878f267cc9924121fb2703c6bcb0ee128f9611f4458b024921f214686422e5b0b98ba01f9730b331183c17643e93892c233234c2e61dc844a27290823e7d01e57048f9548eda61028588f1f1890426e338c94c36e0783e0f09b6a7c0b5e3b82c00ae954fbb213238918439239ba666b0288cfa7ff4d0cb35ab9f4ffe7b669c22507fe1c6d336251e028ccffe9a22446f66b21ec96f240cce2d80c320b948fa4d438dcaf4e2d95c7d30819a97c5700d354e89050643a313651e05319be41a83fe1b65478169c2e1e3e8943a4922526371f0b0625d0fbe88f1b0b62efa23c7c5a3a8b1f5ae03870b02c5d1b0282efa3abccb6033e8fe09ca2fcaf83a1b3ac378203350741fe9ca63870b8594816013746ac506cfbb22e8f2b80cc61e667a02c6d23e7d49a060640f0105934ccbec6448050587b185cb64632857cb030b86c2604c0cc69a5fc96c85ace2b80d9e171ea4a0b01a69b8d9251c2427b71a340c235e20210d1ec99c3cd4d9134c30305a286603a302c061e86058195b64be95c6e0f3197cf54c312d894108197c1e775386c4a1d1f29cc33e010848f918c18d1f15ca3e47c8d81e0b238164532b8d565f1f14984740f85a1c1f0f02c0c04cc1b0ca371f108e80c5b010515)))

private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000880000040020204000000000000000000000000001, 0x220200000011dd869301000000000000000000000000) :=
(br 135
(k 5 11 0x17fc0b17fc3a253245ccc06008c9010b5c63a670e13a03308ee685c3c25670046ff79)
(br 143
(k 6 14 0x3f6674e1e8db8c2103307338555e1fb139b22b37fa6b981bd93397fc2ff8024557a7c095b61b999d7c03edaad608a48e5a661056d86be37f82bc63a13)
(k 9 20 0x1555e131b0a87c536e82e2b9d02656634ee9b3416290f01e525b871344a14c6ca28715158a22b4e8a43d1c631589b8229238250483fac6160f21612070ad79662c8784c075d93586472cb196d4c2f51a55270e91a1d73b7078060f0b0168d2d20a7c2ac20543c3acb2da9ecb357ce55387fc9544eaf098da6a1c211298c822b04c872d20b4c04148941603a8c480c7c030043e872b1bfc1fd09d9be8135595816d9018af4c5231c3a743c1584dae1e592381229098943e0050e290f2b2dd983fe4ac3cc5b309a6afb680e8946d8c56170622b03edba9fd5102a188021d128c42d8c6c56034d00b8f8d8611b6304ec944568e04a521e4ae9c630185ec83fb0e2898ce50ebe9b206145b29d2ba717406155318c2c250e9e46c3c011598db20096c6c3a00c1c2a0394a92a15d138c51b018fa68020936474361e2282e1cf4613983b86369856239a9c5c6c16c38c236510841b1d7d71ade680fe9459a2b299643995b943c04f21d00bb326964da4701d321ce32b0901e122503b0b0d7ccc4fa9d263e1580c24228498ca2f209412da26860bec27d0b538c62a66add5e05a7406276d27ca46c00b7d33074381fb55ae808c62101c9a1b45037c21605a1866063e20c2a5d0143af90e4393512170d9984b98bd333e85c330c726ab7d00c1ff87730bd330a85aac7b4e611857c746d06c03250a90c03ab8723820dcccd8c2abf97920e8d90b2e87af4b602cc4262b0d90f05c3b243e5d250a9b213128e83a439f5f67)))

private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000800000040020204000000000000000000000000001, 0x220a00000011dd869301000000000000000000000000) :=
(br 135
(k 8 16 0x5a0fd93984873e882cab65710402790028e093693847cd28b0998d9013c824872d95cfa412719584a31237ec865703f61d16be96c03f712aedb921945901358f8870f91d6cae890b21ebcba0a7385a5130ac4044a41018b14481c392c53b96255c2dd98af124b050f5010e96cb40a0b74e02ba4495c7cccf401018f45f904a0fb469c2062fce684a03af05f93d66ab8258902104b583ed560b4df2667a432b8b81d3c859843d019e4cc03ec2d62c520866c16281e687a2e1e4d64eab0cf932c49eb355f64ce1e2395c793e9385b7a8095cf20a15cce790b288ae23b2acc0c86335920fb094022d3cd38864e36660025ab61b3d00cba05288657ac485ca2024fe8a3463d0f53)
(br 141
(k 7 18 0x27cb78928d5e434fe48df20b934c65d4e89f5b98d5e2d6d32af95e434fa9c3ca71b8295807caa651d65c48df22b056be37c93fa6e1bf533807c762436065f15e498c6715a1a993e5f31a74a24e97d97ac9f4b)
(br 149
(k 7 17 0xa8ac66a9c5aab1eb1624c65594cac3c43170c52f808acd62a434708e5f631e80ec431ac43a1e5697c8f8a31556290781ebfea0631a18b20121be87a2fcac4564317330fa5f03004ac0083fea3891594cc61eda002f50f2bcd6010f8ac482533f7d46ec32f95c2a7a4481807c4aac8e610a80958285f628a9ad6234c04b61e95fd4cc57170063e5d054b)
(br 143
(k 8 20 0xb40a1e6026b27498741d051f0745f2280ba8beb1090147a2b16ac41c1f0e8278c490e97d3609718560e719ac3a15828fd2821492395c730c8249c4104a1cba2b05291bf601dcc3e93588bfc010c91212628f998018ac3f7266b064be2d0382dcc4909b7194fe071691ca4008aac4014fb2801193385ccc0b210493801ab1566f903268ac3d158582e08654d2395c008f91c14012b6d054ba2b03a2a6b158f81535e4b347a2b9faf0322a55fa99c565b07a02050aaed390c0ce16c12e99abc2b8a03994ceda4301744e498cce66652d80c568e7185299f14065ae33321ab88e1b1682459b18adca049ec7acd738b0042b061d5f15e3a73066b32ff9957c608f804566ff0553)
(br 87
(k 8 20 0x32064558c06024f431c136964030023a7a00c690e0387c52beee32610f41d0325b7012625d10e0615318fa7c030495c96bc37ec5d2483ef64c36d239341f2b8f75e47890312dbeabc82034906d743e37ec2500b243afa034d449e813fd26250f93764f41b4cdbafac65ebd45cbe1e03c665d0ba48251b358e4a45f1f150b02a169d12aacaf4e13ac61e4764b0cb6078b8665b0e41e06151f054075e054e41ebe3844a0fea0f649b0e83fa128f9a60b468665f91c885f58ce12d97cf4041947e24ae0f095308d37edf42a0bf2c6b2064b67912bed38c64501a98093e0b22a1dad921ea938d012367ce4ac2f8e4623ace0786c6b0dbc8062b9282c245b4f80c74671586db4674737)
(br 63
(k 8 16 0xb59ec300455391480fb5f5935ccaae2089d2762248b42d6281f689cd4709f01a9dccb4f501dcdca0b67d1b4e0226ecc0114a1c5aca475f2b051e38bf65925731a196c0201f2360109c1c275f2b85a8e0667047cb9968045f090f25a4f808b9599962af1997c3fc91fe3e07d7cc931b646d6217271ae2523848e7d26700c56670b99997154e9a3e86c0b0dd18042a91cfa333b808aa73519f5ec735703024faa706e13461dc0d4e254f80958f201870f)
(br 79
(k 8 19 0xb6c506c3a7283c05f4ae14ab47d0d939925bb1031859221c12b124ec8367d890b17d0e57589370401189744945974870bbe858bb821f7640237c97cae1e7a0fb0fa2add3c8622c8a54c011d4527722934322a3abe85b980e2482bae3e0d864f2520a934fb824e0d93a0be96e878165961631f4ae074f2329d632f80c3d0022ac60a49c942703ed7edc210cb241087ec9f3432464043a15a7ab27d4e319f42e59439854e2280d4c042d0b8ee3103790033d3194c04013197de43c872683d56125602d3e5f1c8c4759c228064213885e4b407d848c62a1b430ac0558c56ee1704e2ac4010856f3417c0452073c8c85cb1490493b94630da1a9c0b0e803e6093f89fcd216498d84796747)
(k 9 18 0x6298c2f5682d5e49148a8be0ae28781e2f8ddcd4c151bd382695c1f56be1701f687248596fdaac676e86e243c19448b82b07d88ff0b87a69386b6c90c01190fa700fb0f93057147c57148c60a4543e63575f0b81f5f6280c3601a743712630f415ec80a990c3c2183ecd5f0353d5c18ae1f149249a09cb43640cc6b2269070404520700cd14d178a4aec51f5f750c2014d0162562b180256431518c37128642a012b0549a0b44a987a382f85abdcd4e0a9241f065790d1ec49d104f45629018924353a74520e8a4ae0e5a0043a922483b4e614d2b8255463218a41d0e6ac1501f144ec7824fc982271281c1336be018530a90ce4fac6008742a2d024621500c04e55c2f9c8b4fa561e14c57da27349a062b0d65617d98c3c2b5f471d45f19e069f158c45f0155248c35fd30b938be07da242f8a4481f663079120f579303cc6571597d1c7c1f07f692470244acd2383fd8aac462cd93290acbe4708e47f81e687856476185caed7431169e1c30a9c623a6b17cacb6536765))))))))

private theorem closed2_12 : ClosedState 0 238 (0x200000000000000000000000040020204010000000400000000000000001, 0x38500100011dd049305400000000000000000000000) :=
(br 88
(k 6 10 0xdad33a84239149fc0f261fc522f9048049c0f0d83a0304b682c510da5898ae271123993138a40da6ca03a217b3b9bc53b66505)
(br 144
(k 7 16 0x6f0bfd1e33004366f5f01e1712c028f1f260f4ee6932d663d531a4dc064b0f5bc36be0a7f00452032380300ea9dcde8700482776320cde560aca3798d1a27ec0f43b1f7d5207a1c126e0641004f3152b02402690caa90f004142b1a7a5c9ee026f508586e3d29904de0b212716e8353068f61d085dc020b0043c0c772b0020b10938660a7a0e16cbe020934885062b55)
(k 9 22 0x23b75217c955a2d32f24c39af96e5f399ba3f4aa136f90400377db14af8dc15a2551684cdb0150ada472d9226b2981d48df603b445a13512f1d00f9208186d873a98d2a874ee1eb723cb2770eb58aa6bc98af52a606208745a13518b0f4468b49ce9052e4a626065200c4c6e5b1103c2e29012065b6d1a8cc3965d321012b70a904221ce286b0313012064e42fe0197c5219d7c0e0a5c9bca2262f81d06b66e85f616b6e2c132904c44841217c6a270a5f46642feea12c5fe47029f4091e31a8b0eb58d2f67d652340d0189decde0e43c39c323c8b681d352f84e83299bdb43d8f544226334885aa6f055b1162b651a81d03472d8e413a141a65b7050ca0a47f7dd01d07c8854c3d1c91c2fae850b603a3d460c3b361e90a3a6910819980f032d8540a135711c239ce0c6aa38f12c5f6d1303aaa216291d974c040383c473a91ae78a0681c1e5f01c12753499938080928a9a8c0a8b824f41984819a24714e9908570113f31f45f35a588e0a91f3d4cc5004be4b270986e288bfdcc84535086c2417c05c28b730982696351d0b489238081aea0380fce4e7f2e4ee096e8e4843d258d406213bc799812672b849bd808383a2603939466b4384c848737050b)))

private theorem closed2_13 : ClosedState 0 238 (0x200000000000000000000000040020204010000000000000000000000001, 0x38500100011dd049305400000400000000000000000) :=
(br 72
(k 9 16 0x2f84d5f2ba245f626835bad32b855b4660d20906af8d50eae329b48602d7d2d341b479982e699940e1717d5d4c1b4799b9e28d14337805ae0848616963e80cd44300b281683348848666038cc5e4d6d00e6d5f3e8d4dd6559270ff6571a412dd2b9ba2b056371ffa9a2ac8ccc710a1ca5b6528aca2336f14c342681c66023701c9a27198ba1c1fc84858284e6d2ca3da6570124206dba66370a858144b218546a6900b680b336f0d930d94d14af95c2a04542a681c1abea6ab0a8be872b8c7a53f9fe43f9296d21cda5936c2a0e80412166f5f08492670a9482816d08590c5e070a85f0b36e982a41292ba58de070928a5218ad5fc4201052434504884025fd30340aaeca2645aec4d2b80ba42fb28cc334d0b81dcc33825647fe9651416db148280a6516c9817f9941c0713ec164d49824feda43270b28b0a80e05012581a15655f0355ce929139b)
(br 74
(k 9 19 0x418c914420117833a144924aa9a03422156d249b803008f60daf1e1d66e4b0312c2a73188581653548acaa2f18b78dfc72aa28372181833452b090328da91ab44aa049d17bdb83d5266738371e6a2a8bf296162a43c390797caa16da36922366519a91b7356f3359e2b36832853531ac808650f1a81e7312cbe5f917d6c5f59012448631008d5bc3121c0c9a120c4da727304b74066e424e084b252b6854cabe873963c211d0ad1e370e10b0121824425f2c9949d1c1a808126e8f0c602670e8dc2a1999c857c10998446a061e00412be331958e33735702100e8b5c2c860f32a6e28de0901e2ee70101e660d25908322100cfa6a4b370062b2581bba671e20c423209019145207c78325b2292dba15370dc1221a56d0de424504832454d824dc0f8f7f00f310a81e412b5d8c8330f23a3c520651acc2ada04d281e192b80b2c988a2f9241e15a905f6422485404299bc16022f229240b048748a572f8a4922222a34de431bc2c85b4010045fe0085c3a216d4b08abe571b45206316513)
(br 76
(k 7 15 0x5281231159a4046f0dfe028a114040722e3a2dcd7c0d76c746e03512060099fe15510f17c02de054bcdec74505803dd83e44526e3ac8a4145b93f6551d15c0a022d93114d20c6a66f6d05aec05163292d54168454d5c522601c3cc6691e84534999946a22aa5b41ede2f81707331a82726164e1de2d522f8558a3513a2c1713b68cab2930b44e1329457f)
(br 154
(k 8 15 0x2a7d1f75c277f04cde04f222b17069356db40c9384c19154b02d0d47ad9f4063f879a82a4757064026684b2167d8ac4ba1228b54d7c07e49ce66f0274a3a15cfa92354504c03189382a2e3697dcc84a4378e4872f8092467da1c06424e084212fe4561539272901f6073393427158e7745cae0a1383257c89c128ff045db1d4111c522708e021d149fc1f2411522ff4509ce6425a1886441390250aa20dbf86f190e825b742be1864e02090e8a4273fa8b745093a3ff843d9bc170481c9b22190fd88451618678403b875497420d9bdfc340ff8032580885146a770d5ec356f8f33)
(br 164
(k 8 16 0x1ec6e51028923a0679c88acc70d81cfe6619875226a36644579a0d97c04af8385cab33096be7d018d21b3332a695c7335a1cae1b0ca49462b1089a199204804be2d511422f5f8d0d42d32c9b54b23a4883a7f2bc68849151658062fa88843a1ac0ca201908741f63559219bfc8d48884a217d5fab20486d0c0557ab024b21b5ea3d1b2715c120a6b169b89a1788402068283a212a90d357cae26a606d1c2d570b61cc723f45ae60fd8490bedcb43255064362d696386b032105a9219188861c9c8710836e943dc94c1416818ac863103a060e988ad4c534398c572226520cc345b559546e130565117077d1567a91350346a87ed4c6a2b47036660a04c048214db24e8e198347a0abe09c0a7a911094c0531296f)
(br 149
(k 8 17 0x2fa0c2a572480261908a49c2903d64af2601d96b6570657c08b7d7c2e572481cbc591b8a51e15930640632c061b0aafb7404079f64406424eda2c83f60086c327d20939a85217052be15274b0b253013b824531702e021b34844ef22009dc320b44e57d9046cbe3553122022f0d15b78830110c64218cbb9e821b7938861a90c824e2e4236d8e158b8a42d0bb9c997c74cc6f48922152440257536d258982e2741a345d9b44e1a634485c3c3595ac83a1b0a89ca40f1e834621115b7809c357c3cb229370a512571305)
(br 89
(k 6 14 0xbc1eda1d1e85466165caa64b2385f1411c0ddc220e8851aab1ba9835a3d946e6903188b4b65230d94e5191996cf64c0245234bd8198c96351d17e347a1e9b8281d0313)
(k 9 19 0xe62e0d2689db54c3d6f0dc1d01e0dcc3d6f10ed832004411593465641496218541a0525e1807eaec3d865d8e40fb59138de1a154bc4ed723a6b6802958c84d078c9c8b600f592c9ecc14e35060204f06772b6787465b70a0e81fc96c068b1ddb7b8de2f1e8da0af1d64142b379049c9632a5a10346d82ae44e2d0f0850c359590c42373dac82a0115803060490857de38f61ff14207aa1ec961a63378adb42b599bd641465957c0dc3c14860090c5913bdb54ee324b09d12351fec46885946a8609d946a4702ac8196f74411046fe5c50848601c1f3268e0e8f44223fc6593191700c623d002c67499c747a6f5f2682804c8908047a015bc4b21bd8867a325b0d092038303dba8f3796c84195ea1939981a4565e4d1ebbaf8b6420d503158cc680609189f41e350e58666079690938422d824367703882d232468841239484321e10825640e4c8d5e89bf86b0323c640c4826e1b08854640dd1e8ff43a3f40dcc490fd8b415158570613466169c83c0cde424e3b806d23b8adbc6f41904df0cb281b3fda689a923a09c0c5b690e4449a420a06e6b2990a440c4ca4371886925af96c04419a40c1a6e46e3d03189bc822b1901e7a41aac66298f40c2a564b318c66f69012705f8d199596cd245806126adc8ccde1e9bf4465cc5db4b15dc2096cf4327300f8d0c824f4860646905dc19073cd8d03530020373148a9088d0110842010313f3))))))))

private theorem closed2_14 : ClosedState 0 238 (0x200000000000000000000000040020204000000020000000000000000001, 0x28000000011dd049311000000000000000000000000) :=
(br 71
(k 8 16 0x128051e19118bec715246c70c988be82012ba98554900241ad0391cb4ab0f478185b2ba48aa5f190b6576b3e84c04543395d4c01150dc6a17dafb2ae0f03478068f0a07861550d8b5ecc60789c482ad75988f7b19d0d7c5b3790df5120054cc2c6660dcc619b096813030c82a015318aaa687d0b57c863e8fa47cbbf45e89032a8be8e2740c32232f8780f8d228cd44be919acc66f015317c9207050010f02854e49d75ab08e5a5f2198cde15332b)
(br 135
(k 6 13 0x4106402ba104f628ab9ac86f553224a20667378797a1086dec866f33002ba4101846030f91)
(br 79
(k 8 17 0x1857c46153d803474ca2446052fa8922d7144d7449472c0cce2b11c57140ac0c2a9a10846d2015d061b729adb3c56bf6609d2fcaae44418ea9959ec150cb395c3c6d012195f4ca44a2b63d5444a48aec48d8676917c240915878120f570da18022d29d1c6db44bd8e010f01e372601322990daf92396c2056f07fe03cf64a6f26829b41ff97c3205449b4bc37ae89492932914a1282a497d8449757d1ee3c12968fa0045abe23148bfae7220505a73911b1cd0c7d1748c86560be2fcb3e64456236163)
(br 89
(k 6 12 0x19038aa922723a245f3db69563aa68d9448dc87761e4718a1e8523a24c64631535b54c834491d5e7511f145430404d2ba00b04ba891505)
(k 9 21 0xf07fb0f2b59a657c2a4c81e192aa24922d070aa1e41169266c0543d7cbc4daf96d3207ad0bdd82d3b9481f0c44969042a292d84a022fb4dae2f80c4d4e291d4d0c103168557c9217054ce412481d35d40702abe494482a8929104923215ad9382aa54cc99a65b056bc5b4e8e0eb66be07018993f9ac22a12d2a8022bf58eb12d2a838a9311aea2023e8037630d0959780903969540c3c17c89950ac4721e030714ae81e032a85d0096d7caa4716839d42d0bb0bc8b8c72561eb33e97e09761880c0fd2ea643e6c0085fd59be9780c0b9543cba17f95a48295f05a15809f6440fd0f2a9747d2aa481f330a0092409689249c0ec72a974291c805f4008780fb0347890be5d07c684c2d2f8e9ac1d69c0634cad8694d3338390784969f4924e15a121f0b2212a18192b374d231f40115038151198a34120602e133ff8a96c4601805a623b34917c2a7d01807662f85c2a67126cc064c95a988e14094029920c2aa623135f0b954925983cd8022d0fa0391318fe93698a54c468e0747c4867e86c521357c88be862f9b8c62b19024155503abd4c132480c8c5fc54d6d0dd3a00975ba37118c944a300802d69d28a986e690d84cd60114c1e6b0980544542305ebe5d4789c51070108c2301378c80f318dd4d56410a9bc94ac4e8bff122300e492ed997feb6c92884c563e974a2410a9ecb6a62acac366e1380223c30023a9f2b6b2bc8e7d2251a774f9acac3c0c1d4699c034786cfa2b6b06d8c9b0d84c1e07374d05)))))

private theorem closed2_15 : ClosedState 0 238 (0x200000000000000000000000040020204000000010000000000000000001, 0x28000000011dd049311000020000000000000000000) :=
(br 160
(k 7 14 0x67062464b0d97dd40a03c6246370d8153a2e18aa85a184b46205099180513988ac0fd3da280c94233ca3c3617ccca657118782e0f2a94d3401b683c540188ce4273322b2811868b9dc63061144631835d010cc1e5518814ab0988a1b0586bc4ba550108cba3300666572706cba33b10cd8487050462207198b684952467189da4e0a974145ae329)
(br 84
(k 6 9 0x1dc92229a48b52f19dc36a2ba968ea6207ec3a16bca1c9208d9c62261e59c8b16a48cfc631270038733288d4baf70525)
(br 148
(k 9 21 0x1780532127709dec138085a2f139341e510974a15b41d650349a3d824040e15053384e43215262703036031a824042c059151e0207050369c00eee1b18a6404345a50848be052f51331be5382ed9188ac9c047b8bc4814459ff2a2a12f0d00e3c8086abc3c8b08a444e9a466b9b42e499189ca90089d5a075f31c0e15af7f005b208d4c02351eabd142a0cc868a830e8021d07f20e3fb478180231338242c168342c5f02e08be1e1557a8ab82d1a8cc4fd03f4cf4e316397c26538296223098c40a02b5c345f02d98478200e3c0e6dab40e2307ea64cc057409058ccba2855e12be008249c233d86a12072e828326446abb0d2683ccf11230b50e00ae9995c5ccec233814351b90c0fd33d386e740d4de1a0de1d00828691eda1d5e04c0217f43f949ab4234ac1055d36c0d93098460b6205c36ba9903fba536a2dbe2f8707998070fecafbdb1680f188d8261c9c1709ee42319a1c2e53010981e151d5749)
(br 134
(k 3 4 0x19054e2f)
(br 88
(k 7 14 0x651955da65d0b4ba6b88c665d7508d5401ad004123108ab8ffc0108d6217570074cba2609934015dab46ba6332e81c140f418b608d447a570586954049c87328462655930cbae0503d5ba61b6ad2284969990e0d02dd55cbaaf61)
(br 70
(k 7 13 0x1884c0aa7208625a1e54eea1fc833508c423b6d32f29c16f717968ee0b0bd4e62089dc16061e01bae271699e4472114d090345e1703463065503e4c554181c059542e1bae2a84938b6a70e9bc46636503c1b28978c64e2a15474d26a9a447ae6553862230b4d01d85048c4bb1fc81fdc6536a4f4c47b5c341e16720780cd70b1a8be0fca3c0e33995d01)
(br 72
(k 8 16 0x7409510126fd80e35890d6a2171893aec340d0b802629a55185748c4d06a64a50170d5693aef5c04a502e66b103f75c12550733859221aa02bb1b82434ba4623c343a9129aac0a3608ca25d20954045a09356f0b43ff5ee0b3f926854b0d2f849742b5e068310da7430aaaf13fb8770702a282ce51941602fe0e53212872d00504138b57c0483a4dba050d0345b0e662fa1c1a2a16ce5da8f155942a674d6d)
(k 9 22 0x2c05af984ae2f792b51456a94bddc0b118ae9c834980f12a10dd9402c8c963f9af22dee0bd700b17f9540aa71fca2db43418b6de516a500ead2f2abb867790b538a630978112f775382e66561e01f21fcb1d7c4caf88bb40e172bcb1936b8cc392ab6994346d02c6326058aa06c2270f7f08cce0dc0c561a0f188aa2a92dfc119782c1eaf2abca2c44ad3312237589183c5513b69c866ca9a0161a2b0b86c0b0f6d2980c48c9d1e1b510881727368582ec2629a4c2855f331b4628203c0b6d2709c38a20b0b9547a6110e092a9387904d4ad045d391546ac9c01f6661b7958a3f5c264882cdeda14ef21330c88f4de872a82c3c832607add4e45150f24e45878134e1ac1e46535f14e531a879e8be1322dec7ac21448ad50d2096d0edf0614a2e453bb1c1c45378c44d1e12c1ec7018d63c379192c4c7745930ae468f1aebae8199e84c561e6d319144607b7b280816576d9045a1042e9402988665f2b07b6cbc41a704d0e2f2681c2f2282c0e1c90614c2be3d81cbf5a2684c66871717d4eaa023a264bc937184cd70b3bbf94a2f718c45f719fddd4e0c69cac3c651795ec73107a688a0453fe47e9855b0641a963dae05c3dae2f835b446262d80c1e0691b280f552fa68063511496267f6bab4a55f5d01d3))))))))

private theorem closed2_16 : ClosedState 0 238 (0x200000000000000000000000040020204000000004000000000000000001, 0x28000000011dd049351000030000000000000000000) :=
(br 84
(k 6 11 0x19313e8222a21c3c6232814fac3275781226920a9f4199321c12278203cfa210e8284d340791c14de1741)
(br 72
(k 7 15 0x21b45ae230d13ab445538d70b56994340b04a955a6623b5c62030a80d932f8249db439c9eacbe461ee4e390b14e1a7d234d0115c01049f49c6512d0a270d4d29d1f93f8c4df04909b9ae6d35c426d04c389a85248f08fe63fca7fc8204e941623930e52542ba16dc2272fb78ca27199348cda264d1df0d092f1febc519d)
(br 68
(k 6 10 0x1d1ba1c224d528281e26828cc73a23f924e313988490cef844ee060fe1a722724ab4ac1acdc8c3618828cc96674d09)
(k 9 20 0xde0d184828f10e1e3d1ddbed48bbe23a3c5f6b99403130f268e81d4686ca21e472fbe8be6f068820ab2bb847be17f04463a17f04469bee43994032588c227d131be3e4c230cc26239322ae81a3b81fb936f9887a4789c7aa2630f4c61d4b0754f1a4501034bedf4391e232f8086e564385c02bade0ea7415368cc3a222f89c00c9efa99be77031b1901407e4429fd2fcbc446944bf2f1e1044426f3708c063c49c7262ca4d02c530aac4220321130bfa0fc8a261211949a5e2ec3da2a5df004211be8a38464d328a20121ad578e8029e8c80a42419f55e1156aa442589755ead10ef876cc14c65b486216500c1a5d2884442af13451be870dce802af4d7749044724700492ad57efb5c74b5c02625e1251d8a2fa97a4721943403ae05c360a39328d4f4490fecca5f00b8c9f61e14472df09b8cbe61978685e36814c5231a8dc72de672b87c295a2f0d45f390f2b50e2749b33146af717ce7040d5782c220689c485e5f02ab411179943c92661c97c512be2436390685f3d0eb2878e62749036dd0d2bb1424869c9b8daaf186b33286a1c729226060d88d22047221a020bc34622f828cc44af2bc025f60d4932cad703062dfaf1c87a698a1111c96c319ee92406a497c3222808447f60b8be470f248924737511832649392b091bd8223228c26284c4fbe455f11cbefa118d48aba0345cba2dc2326272f80801270c55f265d1b1909c1384c843213a29df7d24230584ed13b878061346e4617f8ccca49610e44c3408934c456190341e0649af097f))))

private theorem closed2_17 : ClosedState 0 238 (0x200000000000000000000000040020204000000000800000000000000001, 0x28000000011dd049351000034000000000000000000) :=
(br 141
(k 6 12 0x4485e25568ae0e414e8682e09118a5340199c1c3c031527487292b88d240d438466f5f31846ae5301)
(br 85
(k 7 16 0xa8046600baac42b1e904022948caeeab10707846008965ead248f44b2d06492fb162586c0085d4c1e6b3691c8cae33ce89201ad1da70621707075d45e10d4c021a7dc50118082474ea5e4903201e95681c2e497d0501681b58ac6e464315c1a920f61)
(br 91
(k 8 19 0x3103aec024e0072d8421049488731208042a32be5d8fa05291681d26499d0640e0e57c6ac22949bf819274f4c6360a8070493a9ccfae43868be9d0a834ad0c0900b08326735330621590cbc12329ddd00383f41200b6afb74e407ea64cc8e008dfe6a491b61b2f8f06cdb3691cfb9b12064921a0153012490d0513f23328cd60146a998446a982958185f04206664eb106412250e6c5243a291256229939853a19069a81d5c4c81baca69f1884a534f9b827031bb5802316f0dc6ab11497d5d12189ed9c23989f58c3e8ccbc3ea997c1a02612b23)
(k 9 21 0x8c2a171e8095a1c848a52607b3082275f0b774ae1dcc4468e40c621d006f6d9b36b808033e179291801809046e0e096217b011b825d5b41908c0462de1a0f66f0d235285a391384854031ba250d23209785a530a002465f02e465f1d01a465a0e850a90e5f0a834153e91c640e5e2904612d091c396d0d092b001638b8640358c9868ac6b804461a7d0a97c725da3978070b91c6d0d0a80ba8a41caf91c018ac044a1a12fe2090e2d4991c945f06a2513868622a322d0721a87011044a01472f0f4068b64c6c2d529fc8207ed0862670c9c8380e1fc735f029c8722fc30d09c10340d07a2efed74c814ae0e29004522520d685409c8c9f90d3e84b1586a3978062f14c3c48933f9693e7f20884325216ab4521e8946245018a43326188045c1d1e038240920808190083824ac0701ca4c4e4528a453c981fa308b45c9427191057c1c139684d080621264822be6b40e024314e232d3f8480e1b2197cc452ea208b42d076289344969cd4e12036de7a410b54c063991f04042520804dec20354cfa41319bc04a3e50cac0c97d1c72294388f93e83989790e571533056036d02e87d113e09bc3790c6e1ab1230348e230821a6a8b11c2aad0946a6f0d868b64c1bc34d42a99617f24c62052382a21ad2900144818c42d0a9ec68023a8493a3a1a43a381d5c250085a2909119f400e942b0e212384613920f61c2a16a39d4122394d0837a9be80c2a36393349))))

private theorem closed2_18 : ClosedState 0 238 (0x200000000000000000000000040020204000002000000000000000000001, 0x28000000011dd049351000034800000000000000000) :=
(br 87
(k 8 16 0x7807540085444fa00c940e0937407544c010688a066b2b215862fc854b635b641f64e8ba2ec9018342baa276a6251e3481cd64901e06023b9ac1e13562f9dc8a4a533d034a7039584cce208ac02670044d4c0323844120133ea81aaf074ffa7a9605c565b338f464578748e1a5b338481a192da3c8431068242e8f33928171486c823a0949371f42289402366b00524540704878ac5d57a582a13358254c0d8c8940e093763)
(br 79
(k 8 15 0x3a8d8ffe1746c8613fd2cbb7d1716cbace0e2ea497c432f08e9224ba836ad2388c241a4e05c561b05c363a966708cab3e8b9925b368d99c126699267b172a5c881a088dea8921b34a185a5d1742ba227244221a1684e2e1b4b219ed394e8512cba312b80cce0e072da47c7091383fb0399c12eb8a122234fc8382375853382d0102c8601251be0239486364a1ff2582d2fc8ea4922539e8461a5f0961)
(k 9 21 0xf4d62d0085cbe24948065f02b3196d7cb4245f01908be7d039242e03221242e262d95e9c12c283ca4748d0b824ceea0124ebe428242eb60c824a51cad1385c5f470d004fa730989424898e821008989c2489d48df25b33b581d37cb5c16848459c5d030066b189241e12079488a3c9282c42024f22139167d078040110a2a7c2288928c91be4b4744c6700c9dbb23aa084b42239348650c6b0ad9b5613c88ba6bd5129b813138011289acf240cfb6200a382112a98ac860adf48e6e0fb565b53358e885173583c220191a700c5615978d6b3123aa6e5b098eea72b091ac86094c8341ccec24604924ba11d241362670461b3391d321191158f45e2b48e46b10ddd0465b23ee8a4ce68b04461b0a578220b6b59966561b09d8a1b2f0d646c10d09af8542f038540956974e6071770714450bed6c10906938ba5711898b1230a8b8232b8697524b100ea93fe91e643615a70100c0380904e43a32960bac499588e44c08a1b531184a14ce15208c44c2f4e4245366be0464a091892c5f151313d78be25b4532495357036255f2bcce9631132410aba436a6310103e28ae1caecaebeaf05700afabc240e29530f2396225a3b741e57124570713d7d388a156a80e490a85d4c492709c530257d3a2609a144e7504cbe136605dba461509d3c88be07c50d6d)))

private theorem closed2_19 : ClosedState 0 238 (0x200000000000000010000000040020204000000000000000000000000001, 0x28000000011dd069351002034800000000000000000) :=
(br 170
(k 7 13 0x1e6d0aafa749d054199d0525209d4598340c2b128b80e98894640511cf8a269210f1223d0854c19ae82a887b4c90574326f1abc808380122b99e401ad02abc2100878480f092e8026921824822e8783a75840e8041403cbf20bf2a2a1930d048bb5e0e0c81d273a219755e4b6149)
(br 144
(k 8 17 0xa245378457c2e1d1740115a88741c349e4221b5d2babc41732bc0d804450f6235c3482155783d3a13f64a5d4e8545c3f6732f034ba030a4ac356905c3a020e3c9a53a4e8e8825d34f181e29808d456de0583a3c983617d743c038702a63804de1e6903c6d0ebe412f0c4060a474355d28abc3c1c1410a74349daf0940ede498150e5d011bc3a0501b9403238cc1e0e9d1b490565b9bc9442e33497803f04965d0d0107a7)
(br 88
(k 8 18 0x546762a13a8ea2f0bc745185d0d390e0f118964511abc99ae5d52856410242cba0699c3347588f4bbb74e0043c0f589141f2a557974420d17f64c1a9e80c2e4757004571717f5662d75002ba0a0e0b50406050b415018b72486744b1a8b6025d06a1e432297484573a91c1c10818ac2b3a002ba0e0ac22b4461b3c5aaa3a91d08d0e57569fcba02210bcb7ad8b08e03ca1440411a899c15d51d219bc531a9fc66374e274340200998029d5d21ca41467228360d91fe8b1756998ba0a016125)
(br 150
(k 8 14 0x8c232b8bb1c3611af91c0a17c0646ea2182d5e198d43563bcc8a5eaf259684833d928846419117c0a7a2f904162d0f02e09512b1749304d2818063d0bec3d0b905455c0b4bfaa50183c2e841c351182d6fc6baa7c359ec343f97abc161e1201974022b002ba0b0e918ba1d57828d41de53a10c36a71fc361e5eaf017331b118741c0200623337b1a98de49d075ec56630525)
(k 9 20 0x2c48e66032e8785d168db7b3c79238954a4618a940d34974b10f18d5c043517f4ae0f2e91c841d4207e48e2f9b48e12a34426237895e6352387ec5f203db25ead08e86ae2b91d5a15cbc3412844bc2fad0f00d48487aa912818a1868ac960320a38213112aa431099117c8ece350705e21090082107009771ed4ad3f95a5d0a808352fea941c1983904be15574eba82d472b8661e2100c7a4b0d8442d1bfdac3db52b6ac470f666ad2386996ba0e06d621a154c95d0eea0327ca17cc4910da940592c35d4675f1d11246870781e990689fe1568af836310c5266b2b878bef179aa54c533c8753e464507037c8445722694f9148c2154a9ae8082327e4ae0e15c960eaf2d2bc3c078388b00bccb5825fa212e604656a8c0f9188e97884351762c42d21141e5a1d348d82f1e905a4fe6f03c16031b10f29294862ad0bc526f0f0c3154c834bc12a92097404ce05133010dae91d5e118d4061e2f99c8e4b2b0706c2e2b9d00e5f0f208be0b4e8d95e1581af6d50f208182f0f20d68541b06ca22b018d405746943904a494141194b126d20c9bcc175b6a326069742a6d0bec37a24a0be4dd4118cd0e572f5682c0b544bd5a4a12210a21b4c9ec865a3d9bc466b0d7ac9620a983609510d0cc011284a465d0d9116c410b12c2eae053d1220511a8a840b168d878ba069183c86560e1449436348753e21411599e745781c24fe9fe3a7)))))

private theorem closed2_20 : ClosedState 0 238 (0x200000000000000020000000040020204000000000000000000000000001, 0x128000000011dd069351002034800000000000000000) :=
(br 163
(k 9 20 0x9625c58034bfc96690702d2733258dc240472c963d09349af25ba8d2100c2a9d108068b1099928431881a74b62d80c2d1386c0667250b65a11018499bc8313305f68d0d9e4241485f796428a358de790717d9a0306c06cd33259f03436151281a08c28552c69259847a0b4f894259683c361245948932d128373a92663a6e8f22506c064b00c342c1e66cb01a5b1b65b788e333783d74045d128248a1296cba090099803120300c8a1d0b6032d0136402092587067259d01879a8248b57b268e37cc93a030f2f88a892d854342106c9c019090d3e37928381d37908de1d2521a489347248341e122df29981b0d0257c2a960196c038964df44b5d00cb64e020e914410f019aa980d189cd162106e5b0d79018488d0d6f0253e6f6b02c060225e1af272084c4226142834611a928e8dd67018346e03f28d0d1ab0974316f09c07214f875ac3c5b3ea24961c83c1ac9138380f17b240c6af20791c6a6f250123)
(br 137
(k 5 9 0x16251bc43091740a35025067d0ffa8c861e1553)
(br 135
(k 7 14 0xc543a240200a2482d60b6b70114c48de411901a34120bb4eaf1755f0a037d006ba410535d128757490021b5d0445a574c80c8692667a46972dd3d1ecba35819ba02230143683b26c8045d4e81ff413d171e41bfc9cc316112bc22dd045c68939024031a7aae0c9053ade1e238deba03264866bbe8660a7a0cc168749674462e0cc653ade030f55e5d570f53)
(br 143
(k 7 13 0x5882210482c0c190482c13fc2c323a833d093549c8bc348e220246e06106a436833d490a941088e84de24f9250a05a9cb4ba411b106a70487edc601d584f254c131506c7507a1dc90d9684c342d52a1eb48e1184d74631e88b061111426231d4907a1a5d0701)
(k 9 19 0x57d95e86c5780486260f0315e061ff01686062de6e6b02c021bd61b4ffe238fffb208eb8ad0900b2c04817eb32dd6b0d214cb1d5bad61a7dc9030ba00b59f40cb6638901a1e6d0340c030698e240321a2615248c0325f17f75c2e1e7deb2d80ca32082c09659040c04546de1705f581b25088647903cb0f430a81100eba248717fc5446c62f4543fe6606f17d7068790d121489c01393aac4fa44834f792060dc4292452f80d7f078051206da1159206129150cdea733ab13a15218641557f8780409436bd43448a49d5eb7f080309108945ff8c878072c2716a86036e87a240206423c34f5627fc3a1512a2c2c5ed897ccb097287fcf4139748a9d558682abd11899ecb60ab18194103454dc2703ec2a6d2bec1e232d91a2e444462500848647b09b68850fed5e6d090f09402472ea486805affc46f6130030e69098262502cdc255c112f86f0d5fe2bc466e8cc3c34835606013c29d0301c040362cfa07560361a1222150ba01490497c942d5bc642a25022491286849b9e8020903c2e490042e195d23abc1c23250f41b030ace8490dae8541a5e9055c4e2414110243257008794239718842a27c0c141c87918220318bc87303c917c6c4c00874721e0d15f635d8a0123e507ca1d398161922b944a1a27331b6f1c6a711128922a050c9e837976a40a1e24804be5b156303fe168c406390f2e832b60684a2a0a894b60183c268c1507fc9d0c80c3cbdb4170a8458884906928d0d050064357e142ede153d3700c16210c8248a2281636064167a4509334353)))))

private theorem closed2_21 : ClosedState 0 238 (0x200000000000000000020000040020204000000000000000000000000001, 0x328400000011dd069351002034800000000000000000) :=
(br 145
(k 8 16 0xa2250e9e23928bcc8a255f4e89209648320907d08e50c244862e0e292f80061424e7221a03abc1a923e84b22ba0ba017979af6443c5f048cc254880434b306a48cd5ec887802bb32466b0248beec0552390f0a29125189ca025d9917ca321a1c34a34e944021eda68812312ea19ca5d2310d221a6756046291d128641d5e5d004525d4281266be0e4245e331dfa3955fa5eab2e9186832e5198751c1d07432da1287644ba0685de65d2309c2e7d03ed3279c880878bed6a617ecc0d1981cea290953a13038a4669212ae9184a5d368ba0d5f3705)
(br 175
(k 8 15 0x23a64ba23166472d2e8957c0df681db20b46c721700815f475028642e354c84a8eba29482fa1b1a8012d2762816b41b029f432be66169741b333140419b0d6abd05b5d1a4e5d5f1f43542ae8cc145f413d064020949c1627e9b53a5a088b402ba0c86623028090452548042fb04efaa20b4e969745c149186c1fa3586a7b5e1986c6e04c3602da05118520d83d9af85a5f639741380a8cbc0a6b470f31cba370c846088c71c0a05914326e120c9cd3a1290644625e0bf2111b8d48cfe9d490d)
(k 9 19 0x128028d88c946546f3124033e1050c028a05d19f283ecd43a161a8b674260453e866b11af8be51248295f4c918026a1d42e62bb138ce512500b7d1aa4c39ae8e19c8e5b5a5a88431010b4a40eba09424525d20af998be51144622880e58ba209453ef304a197c0b4e8d998094dccf665a31025ac3156b34048c1d049a878e62886c241e4d7ca49110091811230097db44ea49a80924919763436445f0fa621444afa02090d812be660910b21a74fbae1733024a207ece6615e9ae448c470466685d735c5d7fe489ad0623cb0042209a703307019f0f04a0a232184a12a2a3e45111a760c37cb32cbe128048e4434014bf2232a4dde54e028dc470665a1802414f82c34642e84c02469d28846009060c6ea3027073e1a4c90c436c9cc51093391abeb0038ca745aa21a8715eb60df05567d5f0c4a41b4e8020eba0a0253084af90e4436350042d00bf82c110b80644349918a8432ba10c7217ab028d4cb024866a9902c3a499801208254422289f57a350507286513b46c6a2197d3a0b0c8d5221a24886cb7d17330f3d)))

private theorem closed2_22 : ClosedState 0 238 (0x200000000000000000000000040020204000000000400000000000000001, 0x328740000011dd069355002034800000000000000000) :=
(br 168
(k 7 12 0x4a0dc947a211909fb108e93aa15b2c48eae0021a4afe92074045eea2d864330084c34242521db60f0584a74b405158b40d16ad9260933998091bd7004250d16bf80232208b55c1c00924fab12503cfa2d07005d4259ec920e75055d)
(k 9 20 0xb70b8b41680de4a21709908c4078d9a4871d075041282225c70f1a5760c648b0324380938f2530525132be3a7317c26428c4261d10e4e1d098092c8979ac138d22fd8ffc044a290e82ba886c4e3902808ba27788a5e64c0105adc420ebc83a5d6b0d11383c04251b3315a8c471d910741ea889427911087404010ebc94a5d138331175260d074d306324e8cc9d0ec880b792b0cb3838ed5f4ca240e01fadd5f4982f900b6a240dccac41c0148a24bc342903b14721cac452be1e06b8a1e4e638721714a1e4c0d4482932168a54a1e07273309041188b7942615c8f2613010700e293104d9c209480e27010fedec9409d7c1e5a3686813a3fdda5a0d09e44cc2427197f09cd25987f69320d2613489285e3110f262f193ff694aa42f99c3c49814e4341c8a57c894397c3c0fc8bd621b22088945306121c8a45e2d0eb58273fbc836691907a1064e65b128249d2ec375cfe572e83a5d1f4ba42190494832a10940d0107c986e2609b128d7a2119a3a918372a389d1316c2409250041c1ff94836133588574145c928640743808249d24313480c2601fa82050a5060d31338e86620ccc560fc9880e0d2b815390382906263a099ecfe059ec1c07272ec9846572d91cba2e022f9e61e9c9fc0e6f87a3917f284c0b127a9a472da1a2709024ba1c88313138480882418980e0a291d4975))

private theorem closed2_23 : ClosedState 0 238 (0x200000000000000000000000040020204000000000000000000000000001, 0x328740000011dd069355002035c00000000000000000) :=
(br 84
(k 8 19 0x112358887a035700efe8e125a16bb5bf0e4e9e420a2b9ae9ca9d490c42a110483a374921114371b348b7418e9a4421fb252441e07ac74496a1c84c4320b6f8421b0ca48ac2a072088fb2b81d0e21005b25e644b59c321b0a94a9214d156a833125270743d8dcd6624119c563a1e189f4829d4906c540b5d062030f0a92484044ce1e3a09cbe79831b2e8ced24a0a019045f00f22da231e45e3a0525166be074384808a2a44940f213257a531d4913)
(br 88
(br 156
(k 8 14 0x3580e1a9692e9c22a38bd12a6168bc0d41b4e438d41b26da2fae44a14911ba385348928e4345a070bc14caccefb1231a3eb918c2671421b31209447a2e39142933080f07689841f21ff4284b288ac2b4e61472d02b923da886d06612533185262d9b8fa2625ad003510c89420f6a1e9624e95d8a91192c495b33422f10e152451c21ad8908c2d6d2fd702115208b8c68e21c3c820a22e9d7ac2673a30cdb0e144cc468e0d57)
(k 9 18 0x7b1ea44051fc90e4e8301c5b31a729c860b51c66167f08e5aa63d2c40a228a2d88c1a23a6514ac01d4c260a94dee9c2de9426a7930065a1b2591cfe123984cd929d3858c9a9c0aa2f627070b12202a88249616c62892c0925d3844f4331a8769991c5d05138384d45840f46ff14f223d0fca8984120eb509c18122d2384c23c894db404a88b42d6b817d9bfd1c1cb70389c6c2cc63d450104e7f451b8460d02a8823ed449cc26743834ff72034fa1ef51ec1a5d028b98c7a0a3234e0b518a253c898db4758f44e0eb753450f45d7a8ae1ea3060207a868a3f96ec91456b226637a70450353bf8a228ad486fa665d5300651332ec18d829859fd068a9153a746e0348c36031ba0cfe13425388d2214d14465d7f1455c4c9433068f406272c44717139685a0d0cd3a2d070f115227b1689c1a4a318991263618261a122985a0d3d0a91d5c00826d4264b7980e9d09b58730a9684cd74e539cc7313808240313531665a1301a1c1a8792588aeda038b113dab58ae126a008253266724203d443fb0a74e2308c2a031ea29290e4e6329ce4511cc182ca72289d3a253188a6e31b853a5d831b19))
(br 115
(k 6 14 0x855f0212b8b41aa21b7b0b87816bda8d3914275263a690db944e28f987adc6900d38a68a4319)
(br 68
(k 7 13 0x29c9f62e672d10cce1701d7b2e96d3928228d819a464670b875047b33865fc230e864c41aea40ba7087569282e2e94b40f1c98864790589462fe078343233238c51607bf888487a11128d28a34d38114ea4c3c8a3a04eef9030c8442f8cc948b2be47fe5a034445bd2128ccc41e74584d219034948e317f092f)
(br 64
(k 9 17 0x11c48462b20be8b97c13118160116b5c47276218886232501a01988ad1211644f62e98ee8a272460206c968634918c9782baf9381c3903ecae479944823175885fe1ae5e2d451c873228e2381d6239890d0900c018397c5e00d389cb44480613b1070d6d01c178486c340917af80681f61201c5598864736ab4f6362384106809a412018d3eebb598fec068590cf6360e2f406b43f7260348e02094bd06894045cce1907a700657071788c170d1057d842087fe033262e1a0e2f2f8bea5613911c9ccc6c98a17da4dec94d6b500b01099ac4a0bec6ac22e1b64ec41c2310c0666019a844230580c01978680692844c2332f03afc8869271798422019ab5846212382c335f390914576073e8122ba89a8560131834214e86d6a257b333d04ab50fa231a8b838c404434e138023da7190f)
(br 80
(k 9 19 0x910f4f22d5ec7ad22888878baad1384c1ebd83d38a613e4c48e8a11831270f21ecc2f96a1c1aeea1e66140692c04624508c488e5f5283c471ec499848534510f6a1e0f4015a8780c26a20e4208eb111e4c234e9384e44426110d8c232b81cba6e17dbc87b04a1409370d0b57426098f212b50cd3a57119740d057b0f510090343f246570885f6f229884127d51845447b028467d51334ed393ab50b53b4e43228d9288544d6aecbe45862111c8954c56049ec06374e81c4b221a01df42303c495cbe56804265f854e8793b4a3a208024a1106c211e84474c4ba0142e465d20a283d22808025622988469c6405baf8e1699d3b22030f01ef62f91c1e679118a055f23a99980f7d0bec7207c3d983d81a4466be878521e24039685f0700a74a2a70f2b6d)
(k 9 18 0x12802661690d338e1183c2502c1e1fc96a1e253326244566b2d0bd282342af95c8e2fb1dba1b43a25674a11ca243a5429b44726145466b2f8f4ae992d438643ca9644a257448187938661e9840b3687fc3f913ecb42d00614078348e212d892271c01a14b43231b11b44e67be720046d310b8da570b8351cccd991938b35db6b0cb401348240d1050f0c4604e62be172382e5a6285c91010d02e020ada660b40c824b188f4012063d2d330366635138c4342c4762126ed5699b5cb4010d0856257245321a4609d8a470346a4716aee4c0a663eeb95db62413349127b589a25ec98e42c04b1448734988e4425450b21bcae80102cc42e3085c62f21b0d3e836bb29526211c89df45a3d86233158099c03119081b11c98bae82099c98b44fae578909d7d172e97cdb2f89c171c350d97c3d86938f603050b71c931395e25b4370be43331aa764420c881446350b15c0c01028b482350b9e926a30fe56a2898c7b061ac892d8878576b88c341b4b6441a2daef6461a94425a41029d602a6589e82d3e80904c36102929986616eb8667a2552824ae2b814367d7b8909115a88822b0b3307d068bc4ac48cae1e0d49602250d24a0b028a2232580bdae9223315b3d387b2f80c6e46430742c36069f40106c18780582bd9157414574560d01a71907)))))))

private theorem closed2_24 : ClosedState 0 238 (0x200000000000000000000000040020204000000000000000000000000001, 0x328740000011dd069351002034800000000000000000) :=
(br 98
(k 9 17 0x621903c240e3d14432048d9ccd204432250914bcbd80f058ade5ac1a4245d79250a8263113b7c7f3220c8545a8a34914f60f444068b006475f2bbc84bb10d04a4e5f588782627290903c2a451e9a465fc15c7a3159d284b425aad039fe9c16bd9fc0fd1899c793384c13172443662523d8f48a69192f0ce16310d69c7f4529d44110680c0f066d9fc910a2a68a48c189851a71b251cd0632922397d6629132472d0f45aaddf2b8681303988b5240d822ae1a497f7502652751322975038524a5a0465aea071280731190d01a0e74a0c643c671582c2683006670b070bc2e01ccea95b82919282e0f5704c114892948074e8295d6a73418ca48e87f07bb64c4e015e5d4a71281a1112c89fea412939d40a04d9e7f16ba86ef83f93f9d45b8e062a904bc89c947b188c9d42d1d0b4334e0e0c494110469c645a5e1500e571d3a84aa70949c1)
(br 70
closed2_22
(br 72
(k 9 18 0x486b51308740d01a5d6b5ef58185a335301004440906a1a89239747d4cc28270d3e8b8085f5e8088c88be008c2121a5d2b1325a392e8010fc84326005f5cc0a5e0693988990d0b44fb3302fb0dbb05c2603189082609c99ed761192c0a933c92226722e80a937bad39c2a16a285a310aa964c2319814ae47f72708e5a1a92c342d3c9f4cc1c044894d1c2e994380ed77088c34242c0d41af62ea7fc8e238f61a5d15bc8f63dab02c46272624cb47423310cc0b0d0ad223735c4be71b8596802415d02c068f4d496910d80bd99c1c2b1784c0e05847129902c622b1ba3a1c6a5a134e3480c851980c4637c8c662b0e5fc34250c33848844e0100e42ba1a9742ff7f01c12ae4c998fa74acd0ead335882d0135d702fe809ac1c851381434260bfa37072d0160eba048b4848c16f28c5be0190462150cf247242869211d125b4c9681aa70281a26022643405b30121afe1680d4ab30d8120d0133115ca131b899198684814ce560e104a62d034c43d8697ca30a026704938f653538be4e2a168239f72d0e1ba75b21dd2b323998128757009be838095c120486bfa488717d0ef622874c404125eda0482d091097451151329)
closed2_23)))

private theorem closed2 : ClosedState 0 238 (0x200000000000000000000000040020204000000000000000000000000001, 0x11dd049201000000000000000000000000) :=
(br 104
(br 158
closed2_0
(br 72
closed2_1
(br 74
closed2_2
(br 170
closed2_3
(br 76
closed2_4
(br 168
closed2_5
(br 162
(k 7 13 0xff421c2a2884e75c8848a9372b5820944864e8e7b0c8d82505938ac22064cd1c138c86c35bc850c87cae0d1d1142b998e41a1f16938f667064ba3d57ca2c6f1f930653e251587c166f858709a2a715f88ca657130ca390d55)
(br 160
(k 9 21 0x5f328c2661717c1527532848e0a8969a07478dc3903b08b88e1f07ed4323952836631580c010388b522133c89998a6b2f8b5739145a983e07339ec3219a283e937e4e16034be47138d85fb08d89d95bc01fa3786d04ccae85271040e491cac8363d91c339647cb282a17f8f27306c4a6f413305436ca2e7482a2e49114d6089e43f60fdac296aca6e844068f744c6665f1b4d4309207e804bfa20376d848c071cbb4168cc7c0e01002360b67fb490fc88722a8f2b8721a2fa2198e43ebf0023ebfb19c922f8d8618fa681cae02a6134cebeb207d22792d0da1836de4e476d0e43842c860d2fc8a2c7211d100fda10382d472b82a92074324564256f1c93d88150b2c8dc462c82c46720ac0692390688bb619fa3226a24ae274b2d84259631ea98f649588642e270b010356217142472485f4552a5271b438020d0346c3d3717c3e1b1eed89dbc146bb54461f902c47c211855cd1e12c557e052988c1529b8b38872685cb22a1b87c2a8913a1c2e0a13b2801028881c7362922644aacc201baefc6603a131f052b8541a4701c420387eecfe1339006020f8e84d647aa60cc1a07912445a0d1b6f0021316ae8e48c228b99c0e392e87c41bd1da47271cc2827ec9d1c118b8695c213903da8de2b208ca1e38038da0884062d0cc7c294f4440e3910a1c140aa6a2457118b8051f4884562928f13290a60b1d5081c1543a840e39149bc9c218a9bd840ea84522a1c9bc3422262355)
closed2_6))))))))
(br 169
(br 167
closed2_7
(br 161
(k 9 20 0x443b1e0fd4280a510224a0fa6da60a07464a2110110402ba2f9753b461f560c86c14614363d6cf281b560d8157404b1658ba7a0511066770cc642d03ae8081930bf8b4443c052080d86ec91d3202450b0168e0511cd24cb0aede9a82887466b31a91c0427ea64b44a1e00fb4c809a894621a4604874a23284da65d2f8a91ef2824cc350a20825e53d0f68cba69974be33010f0243203c44021fb0045a09270021ebd4c84414d42d069320f42a899c01169444cb646a61a81f352f9940024f32a2466090442ba1a008ffe133299c00803a61a67350f6b0c4bacf0680e27e93f207da14126d2fb3ef4012f8be052e9c68a0199532b104da0bdb43c0596c7a321d049a82d20b557c044bcba3d3597e5ea5f0f1ad268ea611cd61e560c974490d338ba992c91c128f11082725d0686cb6472c8f8c4592b2f492090d8c457660a025e423868b43c56466e0d85d009ac8c3766591043e5d3526409009e59266230d4460128878ad1c10918d53a11a74517710a471a5ff0230d80a74d427b21b86c9407d8943605a6a1b01851bae8681207cac4680a7cd20b1097fdb225209380f42834240e00212cd2dc2894ba07238573246c2135f91)
(br 137
(k 7 16 0x149a552e8028fb24f24a1109474d49134aad7c024d43cae06b7a1207612f80e82c248c3ee6244c24a0b4f8849cb4bd3647899c8a343c54bd488999205309ec82b15597c2aca02d3fe2c9016262a354680910af4b426f2a60a8242f2e97c356530854b4dc03c8c24ba1f028214691989046c8faad222a2b0221e35376b)
(br 163
(k 9 20 0x20c4a216682daa630f1445ff24c5a89068d87fc3716f94c62e84e691088e8d5101094ac009398cbabe1e464f846af49c1ff012e97a213c636e59a1e668d2294d4c8dd5801005ccc60fddbb343617e4891b9ec379a630f0924a274f9cc292d8fd7864a88a25f90fd96c0d8544e0213928244203b720c365f2de6998c603230bee61288a5bbcc3f66301398249c01939ccc6151f145323756719cc3cbcc04e3c9548e68a3ddc80923af512d8df972c17884ad238bc040e0495878ee2523a64f7961284a5a65accb602075f10a5acd32d722b2883fe630f1456616168890f512d8ac8ccd8411c0584b66339809249095a5b012708ea2312696c3fed600b01b11b04a364ee53095eb11481b255d1e42c254684416373cf28eb05a34049c3711fe4e0040e490306aab087802290044e3e09470ef1a790586c1207c131a614500475acd4728da1a091ba8a65665b03311a881c6a02371547c37158e8511b91c8c6a1221046377b0cc24aaf21e0d42a16515584b3a4d1b0b40124824d456156ba703c1a9904b5eb7034054e1bcb13)
(br 141
(k 9 18 0x2510a886c9931af842790f06c12cca8874bf0a18d32be0d2b8a29f71878f20f218309c9a31af89a5f8517d5dd41d2f8bba62e95e3413801d7ad57a68225f076655d2612250395457946c452751381e57852aa4918be298341e210305f6595ef41e0ffc2aac2f9142a061b10e9a347c4f949341a5725118b74f818a41c8d0d8540f2c95c7c1f3aac45f5e144728d030d496d06352b706854a95be98ba2209d5a2a23750354e232f2bc708940c021a2309148292e8a88cdb23fc362e92a0c5e86d755f62911166ba1bbb004362ec289c2aea92158515d49049341e0e0d80c17d85489268550b1ab35d3ac4252428683a85571f0500c46550d8530daf802aa235d8e846048188d118086e148911ab9c8030daf8fe4a2b25fe42eb718421d57318365900c36524691436fe4686f4cab6aabdca9c7c008a86cbe014ae2b31a9a9c7c1a237565)
closed2_8)))))
(br 167
(br 161
(k 9 19 0x315e82c6bacccccafa230b482312f4be652f4a231053adb20c80525e93ab699be8ab09fa2e510f0fa023b97a49195801870a261074385ab6fa20af93a870fb5a390391ccc12bea4904ac758081d0580dd9e241168a53a0b30928be419b06c16553117c0131a30be022d188961c3c2b4d8943cc0764a24112af82c2d3ec38625f5b1f910bc1b4917c62462087c920a11c3c4783a6c254182cc20791d9fa5f911f4beab23a3cac3e660f8ac920a3501294175a9dc045b1f9f17c5fd0f80e290f82c3c845982ac4be23e4fa0575958d465746502c5627208e15b178f84f5a0118d74cc910948c3505d18a56988c5c2d5e944464e16bac36bde509808070fe298c4fd09ae878d97d0d4a21e1f464ac14394023551eb8d814059775c3c565b11a39469f1686c460f0ac02004a21e2b0946856ab22bea614556168c41f64fc974cc6a3eb643eab198281b331a80707d85a6612a746c77d8d40ac57d13f45c3c05864197d33871743e2d142775d99c8807dd98daf84a0b8f3d)
(br 173
closed2_9
(br 113
(k 8 16 0x366992c3204d64731386cafb6d258f9742716a249a13b10e6c70b407342643308a20b49b9a472880a8d12da1e3519a4307ec84d940c0180894ba0087814512d0c9580647c2c4a612dc07f49c8e8b28858ee250c9853e3ba887808b40c012b3248e2d3507cc22d1d330364bb104d0112e0b281ffa70a43a5f06e9c5397ce63e8b0a55a5f1d0b3317c14af53a741f07c5a012b8c2166665030f064190fe9ec1b05373d)
(br 119
(k 9 17 0x199b55c3ec4e683307fc92629af36245a57f50995e2baccb4aa34c05743596974fab34dc904cee671889a8b22d06f213090c87922cfa4cc201c7da79f049860c758b22c94a2025604a6c0b4580c2b05a2c06025a00e457d010ca484f9580ddd6a5100c2c8aba115b2c9158082b289697406770cbc84c942683cefb55814ad9e63d61880c660c66498d24c414c9a72d8e8ae673193fa6c99cc65a5b7914e5a9a1680c3256117527d0f1982b2d84a7c425a0e8b40c3e96e4b984a03b9ae8560281899ea2b16c8d2b1f4264dc901e2b0983ec05fa96ca22ba977ec489a5b15ec856d95f02fb892b85d925b28a380a980e268dc0f3101954253e319346a372bcfa0f2f9880c741d19cc2030f238c2bf965d0c4be0f3b9595e0716c252d944c65f452d00ff8dcb4243c255d790562ead2e8175689cfa569a185caf3b35f658063326a3839975178a5f09eac5146f291a927d2b0f0191)
(br 163
closed2_10
closed2_11)))))
(br 100
(br 162
(k 8 16 0x1394516673ac21e1abcf47741a2caf3d93193ccee5c9d6bd578527b263257b362d142548908078cabf556a6710ef4aa5b9f096be0b1a96a372184a19218792c6a4e06a4b8b21bf8563326228941642120482a0f470fe46a14c6a427725c99162b1886afe0b0f6672aa59967c651b9f522149052c6a25859093b58320d1983f643e467ca2f8cc1b9bed522be5ab00fd939ba988a093514c4a42de306dc572c8c8a43f9638e85e20a584a83534f85964a990c968a0943482030e908de22a992d94ba4f82c3a0d438bd33894da415f469497454037d19d7a1e26068622b0489464bd04a891416368cc969a1af645634c88d6a63495d94356f47064b60c83da65304b6994965755a7)
(br 148
(k 9 21 0x59ac8f4020f4420d429384c3c428549d1c194d152a30f0a84cb22cd645e06a6c3c1b3b865342aa60bc3c2a4d3dd591db409d0936a2010419b8c80e840e6701aa2a61e2998c0c8c58cce6eb20bcc959194299f040f1e8b245376f26d82160a08a0305138da3d42470329f070a9dd641b029780a0347908426713651bd3e0501ade1d318c80c229040f229bf6c14863786c1203932a53e048cbcf041bdb54a0a93c70653609039a49e84030d4152601914324903833820f94dac8071e15856de9f1ed38530c9be9c03a264d8e2e0180fc107068281a0d91ff42be2082f867d066849c0041c9c2ec71781a2b2c82cda885a3d864045ac8b7986a10900e775b98693b63a028051e1ec049e6c07a945c1900a38a247d864ce6f051bd1e438216660d83d5f09032a527cd383301c497c5e4e5389e6c37af85e094f884664f8e2f89ca2a76909c320301c4f8f2600e31533283cce155f2485c4dfc054f8ced201c560aa701438d229c5c07d828080b372672a9cfa1b8aca60ade0189ae8c6431b88615172f84c054060d098e8cc2ea20a02a3753a70334fcbd94414336c83ca726430998d655c6924849655795f940a8d80ca20a01884ce2652924421919c4cba146953eaf055910e2d2484cce429b2729)
(br 94
(k 8 17 0x830519854a103815a44101ca63d1582b7a1c5f31c52694d91fe660394c262a5369fb3a807de9cdacf64f90b17c062240c7a530ad08ae343d50b488333af96c66de0b3e098260b01828e6663594466436f21047e507c80fb9b17c16961301f64d20c564d89238280823cea47014b0a999f45b0c8545b28864de6e0b4e0a4de660d92cd201804d2291787ec8fd27cea0125cdaf8171505c57d0818ac144c15cf0cc0553b4866050100cfa4b134d11cc64b439b89b0b8295e3fea58a910804171c6382a9c64052bb1cfa75930704dfd1448884072605538175d80904ce0e8f35)
(br 168
(k 9 21 0x37150ee1a8f3e9a82b3703935ba0a428371b65a381c9a0ddb46a597d0dd063e9340a02090dc368a3e9aeda985a8f02a5815708dc17512d8bd54ee750260f5323d6c0f2385b68028f089a826558dc546a9665d30568b1bc3f65ae125a3c00a982e2b2989c862990d3fe5ae111444038b523c27a8f511147b011581127d8a6d545a389c45a389cea9ff2d0b4ce7393f083d708d99c0496a58ac869a25af41e358f0b01117531cc227a2bab3308f851b3e92c288c46cca7d05e99a43513616510fdaaccdfc153592c6a1e83ad35351054662d09859084b2196b851e2b33848888ad2c258dc6d920d92fc506a60380e1b378043739db0df749a0ab68d9f12cbd6a81e9993e4241f910c973e8d0b0ea35038166f46d48a67d5592c6a8d3d246dc05442085908424b0f4564111c554517cc15188ac0e108240fc225a6a3c079391e2493db9dc8e18a3c8421188286a2225a6836d7268ac1ccc35288c43d188ac1ede697f042770d8d5bc120fa7a1517248ac8e02110ac963747995540125a6e98c8b20b8966e65008a84565054cc0e19baa3d127a4d194a21304868021b9e8543caa054dd12871a81c66130557)
(br 160
(k 9 21 0xe134eb0a26c699d7c0aed8b8be0ba9ab8bec75b0e5124d2485cb60d8ac7a430a872852681c0fd5f05dd4cc371e9ac02c9378cc0c9dc36be2fbac18b683e717c854c0102c8adaaa0152dc897d1fe666b67d104ff0a8d804208557d0c1529217040f3986c193f86cc603a900c8448a0d7c06860082a0137b99540a8c925ff2c962f8596c8523ec0fd24954422d296d0675f913e81b193545669668840d361e05b22158526a6c7b030e404631099c561ff0b06c320ca140f04910cb5442674b08492526e8de2b61c28161b172f59c9286661250a06151b8f454a7ec75e722a34922f90968be1b35864061e13fa3d10a0b79e65b018642a4516c963347468b70602a60fe472078082a016b8ccdd199c8b28e2907e806410702a5fcb49bc4501550aa06453d909d4ce17053be7560aed25949c1b3e83cc903d951a6736af844b282a92219b6350e062999e87031584514a4491c86c2e670b1540e4d3394d2c00a340c12594da060b0f25ab898060ac0c36321ec3a6503339565601a0c8a5b0d97c227a3386c4e9a1599c4ca4a33983267ec19ac26098182e7b0c8c6b20200c6a9936010d82e493389817099ff413674d056031d0d8041c6b39af4dc0d2843a2aa93199f8433ea8be6e21054031a33854a43c0dd283d0e37470b00d1e8d81e87f886cdcce088ae157c375b0bfd666de0a064e66d03f42c860d89c0b298994807056690c1eae34a6c5aa93a91a26577faf)
(br 98
(k 8 15 0x2b814b62180c960577054ae1b6e92da678b7426570140e13756991c0c772991e2d8b24c264bd315ce67aa20982692520d92c4b75238ae130539ca42c74370d8f407b6c989a072b8292c05150def341825cd8e6903938c805038b47a3af30742cd41d3684c4294be89a13074266f370a828732d10e0a731d3782a0b028ac4c1292022057d168e80a263d05dbd362b84a9807053545)
(br 70
closed2_12
closed2_13)))))))
(br 77
closed2_14
(br 76
closed2_15
(br 102
(k 9 23 0x4c4e2f328654205e376109848d465568161a97c96036d7517808650111865391784723579e4160132b084c24573084cb1328dea723b680ab5d5fd7613804da6236cf868a41500646350576993994651b56ef808a1390bac4521a85fe4efe121e04cca11b0c02ae1709c3c242a23c0462210c91c4e17c0454525e2f95c4e09848a5d7041904603328486854238aa64fa350424e610ca6ae12881878085615078a40d078a4320782054067c0e40454eaa11183c52631204c3a063d15c5f1d00caeca020190c6e3d0047aa6232b0fe029f0b8ad841c271aa1407650bc725b079184c018f4173a370c81c03b6078e401ab068dd3a0c4654a0106c1e0f4e3b45e8a4e4e8546e4b610fa0623137f03c2213038c43525809c2321840c96131e8446e06804d4755c448542ea28d0c9483a730a77d7083aac040153c6801652588c4c132b8e51a422d95c96c33e9211432572d86c040107824368d03054340a8341247ca382a13309254e3a0081c92292dc8802492b4b054322b184b6a70c91404074e914b61914cfb280215538888a192d9880229c0432271b04802a70a8bc52068254ecc010a8793a3913a3a5ba7656d4d)
(br 74
closed2_16
(br 71
closed2_17
(br 85
closed2_18
(br 113
(k 8 17 0x6a32991886e312581819030f0281ab786944064b3301be5059840c3361829ac6e430a7017b1686d2cf46bd881fa191882d334cf58be050cc36054b3590cf41b0081862ace4c358eaf02ab624cb0f40cd6430f7715e2d1b90cf45cb14c8020600864825d42a5841c1052743c0101cb482da044c21d1ab79441d03318be5b5381c0f033d14e7a034b332f2644e5f0985a7a12878720d83a827a0a0186cf26f074b46a2703c960a66524989c326d1b81496258628537864cc4a052f1446e053592ca48656188b42e13ec5a1880ccd763a1bfac6f538a2452fa59acf456030175)
(br 172
closed2_19
(br 173
closed2_20
(br 162
(k 9 17 0x244a792311ed29ec6f0d9a4ce3786c9c450194446265e18909921b0188e7c7f1750e1e298a9a4829d0964541438c4361557938d28b3c94c4a0943c56410fd887311bc942a69272f190c40da89a4ce5e348940f489880c5a420bcb41e411d0893fd1b25b4464b10898f22103f43fe4bcfe2131451a453649acba4b1189cf8829fbd1a431158943a690f43e4c641cb30b619c525b5f1ac5a664614bd17a1c56357906d325711c4822299294a1613a4c46566609ca225330990891358dc8c362157c865711a9842ad5895c324482c5aad5887ee4c1792d7c4c34f3094c4bd298644419558d61c315e844a23505d18625308c9c6ad61985f335105864f44317c8c32561e120da2c8a25348afd2962c2282ccc940b1cab81e2f1c98848451c84af4320e9fa7)
(br 161
closed2_21
(br 160
(k 9 16 0x132f4822d1d02d82a7272e8489eccc5c7b6784cc4453db18a6a7418c4f44b119588628e447a2fa980c7f651b3c672383f67f798fec06f20080fd0b8586605032d9c9080a02cc6a4ce0297c661e04d2237170ae232d8b9bfd4c1b2580c627a3a48974312d5b46603273d8cec2169a4374e1180c1494cb33a0cd21d1c80d80879f49c5300974d21b050ae9c641c2281c6233270284506a707dd70701de2962988c0a13450647a1b8321e340457184020d098fec09b68cc332d839ca348542418328e39984193708e0f5c1f48e0fa275330640e1c9983d5c742d1186c266114a2d1b270f4ce451b82884952443abc541e4303da40e249a41524c392862423ca35ee392d12467006369231252589892690a864824386c94140aafa741933838232987a1c364a17f64a9219c620307131d29)
(br 158
(k 9 22 0x1e8ae1a74b5c2ea64aead93176ac2647230b5b5146fcca84ea470c3b35f2385c46572715c7aa5266cc575a2b6145615bd47b66722f95cea39c108e246084c5b260f6241191a92380b3716ab8117558962aefe0280213288ae9c2d60b5c867a721197d620102d6868485384e090d5e049a8ba0c85fe350d53188beaf6d02978725723ab40be4456be1195e64241594ca73956848a619579785e01910d1d0745f5684c245e459323500d124e23296b424b4ba422f80203244ac9c068c402be2d39067d9a9387422449b4e55c44f28f4c20136bf81613a4d4a035a0348e02818d4243202202be191d0d4da2f8eab8022d212e97878ba04d4e112d814323a4501150ae870a9b48e5a0542d22263f84c1e054386a0511a38233da1cd635031e84ea647570909c023209cc25a130d6272621c8e992d098342484230788eae21099ae06abc8cae6e191d49074370886ea71e9cab40d4af0eaf2709ce542ad0f090a974068dd5e5d2304e13090c8755d260c2491fa0992444ea5a0f00c2a24938c81924939742a01899081e87348242624908289302848646b0f1d29)
closed2_24)))))))))))))))))

private theorem closed3_0 : ClosedState 0 238 (0x200000000000000000880000040020004008000000000000000000000001, 0x11dd249a01000000000000000000000000) :=
(br 161
(k 9 18 0x2ccb2122cc699c671e80422cd2d8568e81108f957d64f82c862f0127882c1ea4864a548957a0fda7c04058096d5401824a271a36c82d1a5b212d4ab25109e938b6032a99d9a834690ca92a44ef2121c8b42e0b0f4b61207210b51f1690c083bd759af4a6089eaa5923ae604e0fdabc1caab50136484075a9067c1ed48845a5e878e85a410f6d49411398cd079f00eafd0f4241d73b74e8e6428d07554ec014085ff6690e7cd921215b23a2192a3883250953b7a2139a3575845d28c02e514c4a9f3c9d888063b1845e0f024ed3e9fd070009e4243eff92d9daa8da86218744a67651302e092190402552bc4e411d94ab427e98461059d85c1e14610ec1728808bc1caa670f1e6b546b09cd74172e81f66d47230b6030784e141384c82068605a06ea0f211e99cba20404e6135587)
(br 157
(k 7 13 0x55038bacc420bd169a21e5438a6af058df6c654d58480b210783755ad43c9a3b550dd561956d56777317fc1c042985fe122fc80116ad99f940103c4a12c608a217354b1c38e69d01946af2c0387d8c5f95598659aa516215b43b2794ab154bfa558b85ab6c9611d)
(br 137
(k 7 15 0x6485407934b456151566325218628321bc938112d18abd520881eda3ad7e289dcc094b4965b519c6dc86111309422a30a8ac3a17fc1e634d0951c62a6859d8480b090b24a9f3a8d47443131f07ca32d85d3e622b017524a5d07045ee131a87cc90a9281d5b9f81)
(br 141
(k 7 12 0x1598c12252d81f021583c7c1f408c72f70848b671732d634ec0fc86f9179d81da7f564c42e57aed742b39b0cc6171f0c5864b38878c12b0c43c3e428c4b6da4bbd070048a07f422711d14ca203388481d53228faa83e8143)
(br 156
(k 6 13 0x7702c660882d2d6c6e00b0c2e60ac902011b98c3e2218d6d926185c1e960ee616e2e716991604ee0902441172102b9a61b8b2554b54fa049443f42e0b330dcec0ff89635d90f0761)
(k 9 21 0x5a4e1231595182c5ab08881e1281ec631896ac9cb34d825410882c253eb761079a082d5f529f61bd072dcc2aa2ad84632996a637572908513898c635679a8c8eb70bfab7ab6128f941cab00ba90f615aaa97fcb50b8e207eceaa263104637741da87c2dc3f227fbccbac228c18c41bacaacee27f92ca20b450700fae15329dcc237d83d6aaa02229848208d5eb761137e21641a8cef5602234ee02455516d481882ea4aa0eb5168460427da0556838b0560e1116c079aab0440a888f9dc8a012d9f1341e408bbb51a01ec65bd13ba342e5d0a6c6ea02019b46687e4ec24ab0ec241c1f1385c66a048a53632d82c0554709885453058082e092dc9217302d2e808a5cc4a145dce5f3013918baf4ee57560ddcd8c45388d42e11d58798093b1966e3199c46e0b5b09072182701551c45b079c4240058cb64e2e04aa9097a315a8844a1560e2173729540605e47290cb6557930aa45b16c1645750e661094d89f65bd5ad4eaaa0200514ab219e4b73f02250027955054820175218701e2a58cb6ab070108ec6711b8a60f2121848c931904425b0a848b8632d80b0c2eaa0848a2e11564ea3e189550a1b87d5655429dc1c3a9884586850bf285c55d0100eb61082c8a836300c17921b9441611710973024091093854b6c9e50b6770112a041288ea3a9094085c1c8600cf8ee1d80cb612430b9084204854429f5a9dc0555842aad9b26e43016110f6387cb))))))

private theorem closed3_1 : ClosedState 0 238 (0x200000000000000000820000040020004008000000000000000000000001, 0x800000011dd249a01000000000000000000000000) :=
(br 157
(k 7 14 0x140fb7a93fa3983e3c8f02ad80e5520c0fb4784466771289fd03edac2fb2360b794d1048944416e4bd4d65b1d34596b50491ec9618e96a42b2412671d08929c89d798ea25717583a37d8881e7767e5384e99d6b1f154325b12a89d9e66105d0e121d03c22032eec9a8ba0f174820e671553f209ff0519395e3964e9c4323a611c5924e1a3860a5eba99c7c41513bab)
(br 101
(k 5 9 0x883c0611c0d566307f580329009d403655d0224fd23957640f35)
(br 145
(k 8 17 0x558fc04520307ec0fe4a0e7ed314ce241190b9ccaaa219c1c862f0b87e411900a38234d85caac28301c64522200c1169aa66d040533844ec5b02184e6220fe8948e1da0dae7c01b5bcc860bb98767e2d77076c116845d49f956b141e1d83ccc83208448672218020f2188d9837d8c2225102622cf3f8b5acec2d430ec3d1c55918cc8e2e12002bff058c85cd94317fe129076fd20a553a84ace1128c02008c866720f5985c131f90d1c241ac0a17d1191f8d637d84bb9b2775ea8c730c90cee063b9f1f)
(br 175
(k 8 18 0x20313e72358508ec651090b86a512108e76aa16db48e00844a2253b130b2133b0184e9db184c63170fe8108089439090e592b61304c4a9d0c82c7cec07660a2f4167b3b1980130e04ec111705d909fa038f6b555798080f80e891ea4038d5661f17e404128d48211632880ce4630094406a3210845c14555e85c4c06505a617055d0f0444e089544c0104884aa324aa5b3b134701765c409caa130110894135d04414ec6a0d8024fe96c135d3b11c9fd1a87eb86a2a8d4040bb20db646a13088048ee3ca0f6262761954a30a17a7c5a03814043c8c6c8f83cbd38b64c60583a08b41d04157fbc8c83a55179dc323e71110856a9fa373)
(k 9 19 0x391cd8c42670cc5a11648eb2c2c2d33bb805af58c3e770110d19a60fe99d973e3c874421be5667b25168d62208422b3092ad181fd599ad962d405467b2d93cf8aff7704a434f8ca3442d309424abb21dd6c720f00b3be49483d5fe1ddad53b2a301b07ec7f6566bae610f64190790ecc1d9ec336d42ec84f0cb607ff0cb596cf6779e13f4df20a062aa3f201865ca3182c03190504d5413019f8f8260842c01408e44a0a1304c1621a33b06c261e1dcd60a337ab35573e1ce721312884ed840fd9e41210a8cd6ee13e41e6b048cb98238656ced56d9231107313aa464c2cd1b0e6322523c8eba02a08fc0e0c17fa14d6133291db207ed6a770fc5b5a9ace464788653e1f85808ee7fd88aa80cac9ffc66d92384a14eca35a87e58030fe87754a044a3f1085fe133b1be565562feb3d1e1751eb16a4a0b165ff2c91dc321d4fb3d6c1f84c94090ca0806b62ce48294405408e7862209884161104d6ca346088843a09a7cb67f851394584b327cec4fb954661649d8fc3b07a8c02611fe1acc96acbd01d5b03ab76659393b019113900c047c36139840a510f014963c092a99c42250050a1dad898061980abcfc033b84a13288872d7b4604a26779200867e97fcdf665d1a35851c512a4eef20106c1e3b0091c642523ad67c42129dce61937d95221a319c22e33b886340c878ed3e2104636ad74428240955013384b46c91080cd58ec6672c91a99c060a2ac3236cd01b98190133a8d928e23c8e6a2561d971)))))

private theorem closed3_2 : ClosedState 0 238 (0x200000000000000000802000040020004008000000000000000000000001, 0xa00000011dd249a21000000000000000000000000) :=
(br 175
(k 8 16 0x456a210843fd41f0916115ab88dc2428a0cae652ff8cae2139042d07d9a8dc26e880535088efd4271de286a37168b8589f418ac814188884ee0a13f42e27070142e27550f01e2d351da2c2283af0100402c146462770e2c613522d01276377304ac76a1d8b40b109cd8dec07f45a5b389df286309d5cb17a0b110383b18adf289d636a8ece25e8d7240b195867163324ec6a7215ce52c15af15ec6620a3a3984fd258ec1c11551b)
(br 98
(k 7 17 0x5515b335934a2190cd1657028440c8c5660eba08a6d3404e70482205038bd365d01144326b770f0070f16d7404017717002a9092d2a411419dc6a0236468441900a0eded49b008b42a808a40b0903988e81dabec567f2685c32120116eee7e2d450741fc1844321d01148b67cb31985c62198d41e830bc4e0918828080a0a4038a6217078e89a830895212171b25)
(k 9 20 0x3227cb358c441138087607f4dfb1f3a58e75459c8e802360483f1d0489c7d9c41008025e0c8047c447f0089a36708eaa8ea5993f27f1c84874360faa8c41c1fe9dd1616a28651e0b9281508894dfac51fa2c129da3c7c850541fd3b0fe45b923a521cc1f69844aa2f81168946c42458441b4d01476ae15c67964212190631b894ef445ff1683e620c6623f1f28de84b1697477662aa6e480f82e5c58bd5d0fc783b07f3011ca61038ff9de6090241fca14f661148299c94427301c0509193928431a3c7c22360bfcb496350cc968f12de6ba07c22c69a2d0120402c22e11e3e090100a3b09148b4842884865ddac0519b4c325533a3c61028b8c22d0fcecff2038828f4d8829a1f050551e66d531029410185414118f0778a612d0fdc43096e5259b882928ce115da851e070ec0ec26635391d0b09fa6104a7710e182b4c070c87c449a258cc35419457a0a2e0843e1443e2e6e0a27ec8f05089d80265776b285ae2b209ba07428cc5cae4d15cec24852d012197335b38ab5999454214d8442457138acc602044052c03e8802ee673b550b422311cb94311c844ae0730a0805039870c4fd26d082a4b8f1ff67b478258f2b954ce72763a1da3c32ed0659c4e008948d4ff80f809af0c127231050ec6a2f51673c30518bb474090e81f04e8ab4520aee11ed609052135c11188623a4fd10584126710582b35889d5c211700c97aa0e04804c6c31ac07d13b258d4360cbb80a3b1d550b0f)))

private theorem closed3_3 : ClosedState 0 238 (0x200000000000000000800000040020004008000000000000000000000001, 0xa20280291dda49a21000000000000000000000000) :=
(br 102
(k 9 20 0x45115d502394d9960e024d91c3c0e6ac331647090853ef70b3660f3291a4504fb590580c3facbeb36bdc04059b4066c3183ca7d6f7368486fd03c0c03094d8a7047c2b06cc5369f3cc189b0ab250221bb6185ec127fc810d988ee0b0790888855da6c2c0bfe0231632587802210485c0b37150541e062b3913e7101878ae0c084c6a62b5ba34059631863015314adcdc3623fc02161ee024ebb36a6d343701adc164d054220105e08e8f8284209013ef47c406020c403558fe56a028a8d0067c012ac526e03211f16a098b024dac11f7527c2b093c86e0cd323fc3f906c5e096d0252d02004527701a982abd318586c1444188a802314d0162a22189c4dc014b1ece2063ae608aaf2d80884015b8e802217f3b1e24fb0187617fe08c6521580406ca4b1f1ac0a632581d010752c56a667c80601a99087898121d0243a4fb41a6c9b1640e4d85808f70135d921677750af01229df2dfcaf0581e7c7f213b005021d01a74eb71518069d00f367c2380a7cee1d0b0f004063b05e213b5785e9b0280a04442cabc5e020f14a04753584099d8190b6599405865acca02138b0634d2c92c4d159d99404261b474180b030a9dc02d34040e623a018ac5997d95c0fe8ad2fb01056cd0ec05659401388d8a460e6adc2a3a131f3f)
(br 152
(k 8 19 0x6b15ce29fb00cb564163989c0e0b0298c3c0116895e4314e2b20fcd1d00637c8f879aa4c6ab38e68f81416019c4398f859ddeeea020e2776c83d64539a3a13d300c01ac80f0318b881e23c1f583b590791ddc592500c47342b8441c2d8bfdc2ea47135da7b1f828584876318286c96ce20611394c47580ce2f5013596c2567342d0285c68f2e379a2c31bac4496030dc06161e320c677649c62d06027918c74061648a0b75134521d91cee030aac8f8036784c7c521d81d306241633d8c81e150c80b08949dc5a0281ab83b0512c4d920366b95c4254c0b328a4b26105fe2eca66e4b058c64bb3050f02a1d8f1382ac20492c16b3053314c4c08a98a41e0596c960a0154cc23a134d17)
(br 162
(k 7 12 0x1e4ad1e1b1285b22a9abc122b03e1587d5fa0f4fa9abcec4c12a7cd5031309c3c13bd076261384d14259f3c8263a62159c4e11589616760f095c2a31f0902464094828e12395e865060646d74131f3f07)
(br 72
(k 9 20 0x2e711d4118914374688a8d258cd4d5e3b96c0ea09dd1aa6af030906645eb1ed1ed32c85c122ccafbecb41974c4275e399ecc6a61d0742a2b319151a2362c8aa61bd797704045d8e84ff1f89a3b2b904c5a22b8bce441170915ed11cb2c24391d228085859830ea143f1b92c3a814f804cc2b198022b198480a9b158ce153f821799e125b428120118c7e37311c44c741582c24268e10536011d47984bd47cf9c9d8f6453b87e591b94e0d741c8569a0c8e4534c3ab20b4152b9fc665d178b7de143b5e1b6166c0a874270b8202984e68d4d8580a2bf4ccc5c0e9e4577ae1008534535af44cbd38f28724b3f8cc26c23186d6ee0a6d5c63592685c143b238ccda70e09784866049df04852ca3c62475881231133b2e8393e9b03874452c4273e314d9490a1b09b4c62da098b46217598111057d6290e8eb3680a7c3aa6187a25736808243a164f8744ccf0a613450e8242e9f59074316885c0412160e115ce770b39cee9ff01502627f0753e262202e8a095900fef3808584fcc090d813a2619642e260983a0b090709ff01098df67f11c11f)
(br 141
(k 8 19 0x40af418cf98c56bd0b838144a004226fd60c20323f58acec9a6885c44709fcec820171204da1d1285cb42b418749a08b022f129d85c9a2207204da252d29b70a3092eb883e0105b40807d41fd6a889c414bd0b8c41c75e61b81b711d83027fa05aab6170788bd8620892874568a41a8cf64087c0e019bb9cfa983a2f0c4021227d04560f0083a7e7b2502f0084af54c7c631c25e7f0914c6fb1f008888f795e8832522874c407c3fb5709d654c241f04309151a1be67c8e220947e713b0780e299f004b474030060e1e0983af)
(br 87
(k 9 20 0x1ec0e1b00e021b830df010da048a5e25113a50a008545c7c7107f42a3885c442427304191288979060e004362e30406147d3fe0ba6e0f1f8c67b1f83c6c1b14c1a2c4b093303bdb97abc24636b1588838b18247f96160ecda25158762b6305f6536e1784fba163e0ec2a37c80c6f5e5e8ec1e150dfe6b3c81858030b3f1d3108218818061fd00cc62a2ac0c7600c7f6e7f9054c4953e01b88e8e61b46a2c04c580fe86cff217251d02e094d0b1f18f2c0240c621b38db8ae0f2405a7c7c1f46a0edc2277039ca7b1d97e437090c67b1585d1666094bd3627038f811388558c068d1b848012bc5e2a370b82eaf336310fd5b03388e9899625817155e86266c62fc8e8af254c5481d8c960300fa2174ddb80b92b1a7d063dc6a982e07cdad43e222dc94c2110f81ef52de6e34bc6d1ee7f9689041c3dc19281f37821ea570b9bc18bc0780b08fc0658cb671018d14c0a6c61f6617372d80c7ef21215f60f85c1901e080dbb5801b718813fdcc62a90097fd920b8a9e4114b0663b07b19ba98760c9ecdc7e4a1edb3163da983c0cd50dd4e7cb301b25c474064950276031b06cf28b0620e0208804f20a805ae7c311f18cf6611f80c364a19936c3479d9c43b3f0a8f6c9032dc3f9568c50a4a3a648c62fb6e96c2460acca4194fa0504021f570121f6aa3c54962b170b39)
(k 9 15 0xacb67b1ac571a250e86b2b3703a9637d50363b80a04bc1b808b47731805647c031bbb4b217c68486d2e8567c623b059391880cbc2427c92c591d768c6044ff9640715ccaf0240233850025e9ff0255e2905612010b95b0266fe0962b0f059d8162b0099881d12e8a4bb330bac9cb08372b01d08b1a7ceceb15804126ee601392668f91ceca1209c4766e008dc1eaf05958021f50c19381f010366fd5d938760f0044ee5371fd8e3e3144e0306620661e5d37328b87f3688a0bc11f0ec1e723596e0c27441f419cc2b7986087f47c9ce6163d86c32310ac36e73e1d83c752c326ac04b6049c8026b832399a188d9ac123e0c86219079ac7c8e160601806eb07f46216af1582b0c8f831e583fa768e57093246c2df259a02f275c0c743b0e81212db86594c31b713f06e4b2c8ac527610a38998e72d5e110e9d8485c25c18ec031100412721d0f07633578cb8e17015d6107)))))))

private theorem closed3_4 : ClosedState 0 238 (0x2000000000000000000a0000040020004008000000000000000000000001, 0x8000000011dd249201000000000000000000000000) :=
(br 135
(k 7 17 0x2f47ab507b6aaa8d004f2009e504b5338f43cb75a99c7a793b0900437d8b72a88835b2b5468f4040ec23a0041222b5798f5dc549e402225d068127a433ba28ee27308aa5d3b8399c138196c8a124207ec0e017b72a888f482c23a433384e7f0798546b5058b452422aa2c083a59804244b9084552ee671a40946916d44eaac847a5be52183f667271f)
(br 101
(k 6 11 0xf23390d0a2109084fa02392f4cf0200994529f026844200884e4011e9572467759947a33a1956072c208f44a1265154052e3383c024181ab)
(br 157
(k 8 14 0x1528301b8641c689fbca1693d6c50849dc093b8fe07a12893c069844e127727e597f4178047cba4f1087d2117804e56ccc1f1287f62116e34017980c4a72398431a5581652044a86114055221017274530a7604214e8b56151874e77a169cd928a1cd157a017d7280281f3331cc5f9234123339a7f54eac39ad49eab5e97e40fd2fec5e9ca040fa05d4aa2884a723987a049fb869fd08402b62cd02525a8744b5e009ff61ec20d3b)
(k 9 22 0x9b03a34474501057e80ad49c7c1f2d40435024f07602732787c746b2f5cab20f279aa13f7abb850796c2cb1825b396c2662ffd965e93d84099aedc17e4048b46813343a4540deabf41f1bcf9d80cc9eb2c29f370f9b6ac54804d63b4f89857f8ec4c66b2a60090bb55079ae5852af59183a6b2293ccd5588d84263b0ecba2f09c68daaa1a02cbd0605cbc1f0bac80fd49798434742d83c665d1f30cf99a5b05d641a1d87e7e05cc444f01f129b47feb2120493fac0f6c80e7514a79b23b0d09fe015d611a7941d86964a25b0055a4e618d03696cec1e0d0105d1a749e1d93d8554030b409d13483cba115937c5a5d2a88c331188f58a63b279ac299ac7c0e4eab0d30b990882088c28212024bcc24a228845e066e642ab15807c79f12938f8aa08905cd1b02089041225134305e1201005a40306a35c270b5bcc5d27b49585eb63496c841135974023b1e41a4fc88cac3c229a67c089a4bcf2cd0905a9d1f039081e6913a3e63cf974ac0487cba56510d10879e11743c4715cddc30a78440605e7c33211144356549a4539f14d46412155938f88c2f13c5ec24a1d00ed342999551a023c6f41d12805944df4772998c4e05fe0d3e89e7c5e01728f9967d22a7446eb1dd1bca421448ae60848ae6bd1f008022155ab18ee65508636065c211582411529033eab28c8415b598c17b2e6076143e9b25c56d65b32f284c5e8b4563a210857a9f5b045562ba33b0f2e20b250ec428d3c99426235d67))))

private theorem closed3_5 : ClosedState 0 238 (0x200000000000000000020000040020004008080000000000000000000001, 0x8800000011dd249221000000000000000000000000) :=
(br 119
(k 7 15 0x1716b0814ba6b418d43ff99d0ab12ece65d07e8cfae0ac6a55ab1025527eb34d67663c31025d1758803a62e94d996255473058e012044a0900cd80530bc9ccbc3444612e89412052040e598340a22bb1ff81b5a9d14c748462f2814ba02834ca4733a5dac0752814a202ee0221227099ac0e5e5de3)
(br 135
(k 7 18 0x17193d2bc040d07a0e162901a7a3e2d21338064104341d9658343e592fe9ec5297f4f602598445c7b3b017532c9c5b23b07e8173db672c77660fb064227b2d4867b03d50eea69d28b1828222cc681a42964bfacd773385105bb884ce0699c2e2080ed4f4140171802972ca8c0127f9099c9f14053545d1a553380480aadc4452e433cd3a112161)
(k 9 19 0xf466b3088347708c29640169964ba4f25dea7a33b69acdc128868c19108186c33884d62d59429b4bc510132d56659d9e93811368ccaa0da91e89c3d1d9b5020885e3be75a89c64121d02d3eeb1e9a26d1d8887484dc1ae7cf21de28886b1dd48f4a3358f4778aee550760959369541a4206e62c8cc03999e9960082ce500b8bac4401179ea04d91d074844088444591d239567a766ec2089ac0e94564dabff4299c4cbb1d8a341902019fab09b880227e9ed46bd2ffce2ee3b805067a3caacc2a32049e719f16566765d418bff558c2e24f253649e631d9c42ece16b0a4fd1cf3ea35aa3d06d6f51033f563b3d0ba253ad7feab4f88909b8107b352efcaf5099b2421065fdd93d0e786773696442d63d49fd6b3d8846f95ff87b0dd503094610e8e24a12c19d66b38cf8881127cf804b5e52ceacf44092824029f0d032d6eb3890e58281968a852e4e253082567718f4cc8e4f894023d1f0731fe4e466cd27238187a0c8042703cb55c18363a1303a4227834f4360305650940c8186c271284c34bcba03e193b590083423de83a54ea8850985ece7c14bd1782c260b965acbaa32a475cc130d389b813f7d42647e507413466b031101a27efa952d6012386cc6ee0441bcacb098268e1ca048e018e9e40b51804d6714f889b909a6088b8ac9e0d5584e367aa60f86cf2211784a4108884a203052ac01e5996830182cf83fea0d960a22d61087c0a5e56a6b3b90406321290615b58c80e7c420aba1421a07330488f2fea0c664e4193c4a32b544b560a7a5a8f2cb409280a2527cf88584251343)))

private theorem closed3_6 : ClosedState 0 238 (0x200000000000000000022000040020004008000000000000000000000001, 0x8800000011dd249221080000000000000000000000) :=
(br 150
(k 7 17 0x104162f20d7aab358ede647a0c6e1ddb9c41c551a8bc16905d4d72f5284da88302956d57aab739accb3602088663509148b47101004122b2f1d0d93e8097483e69d6a9c4841d3eaae7c414302ce2832508336bd558ecd6198b43b9b0110a7c675586c94862b81)
(br 107
(k 7 13 0x83ed2e360ca0cca976b25c5ae125c0fb2705c5b3580c0343994bb281fdcca5c5fe08ae687939625c5a4e1d009a86e4b8949e6990ca21933270114b8f864cca673b5b9d58179903ec0651a6500cc8f819e95db30184386330323e0ba781f63301f63301ab05)
(k 9 19 0x4e2da5c325993cc8e76258c0807ea5c478fa5f2c778a0c82406e5fa8bfa4e13864e6b6660324e10a0432e796ca0f874fe013a81a2ec301f990d13b4c9e7ab3d2ea6288456ccc110243a25008039d49f8bca2728a9cc8730ef289c34ecca3672834018648a4f07ea052f0aeb0e3d51138ad5e627002124f8301c0fd278346f94b8bdcf8f5ae58834f2e80442675b33194660d032212db2a0c220919b9a987fd1790209cf2d79427e9d4660d273b3708a662bdc666190cdcdcb9756198ec8510e1842ee0d0025ff718a3571a670b4091f15404c3338190d1fe4ce5fd2d9089d51a2a0daa0fec6eab05afec5c9cd40346c746e1101fda560e796c1100f3ca2d612a04d6010969403888044b8206c12816b3b9864fa51050a4f11fe9d389de086bc14193fb32061ce0c07f506e6b5e503fa836b372fc8a52783f5828f0e43e813b04245731ac776eb5e513c3eb67a8df3d796064df2d5021413fe99506d681530848a19e5a96ac37c04436a453b80fe9dd067101a5044024113255b30b8347704d41f20af41f1983f42ff1281941650ec4a214dcc932211ae18822fe8ae3c0488a0c069e3a8842510b486d74a45b6587401c347b3cce0d929421b149d576bc1401c64ea8133048560d47c1aab198ac64cbb532d573e0c9d53c27f4cc1fd41ad4949c834fad41f6510604f52508aa327af444a356350543)))

private theorem closed3_7 : ClosedState 0 238 (0x200000000000000000020000040020004008008000000000000000000001, 0x8820080011dd249221080000000000000000000000) :=
(br 107
(k 7 12 0x29badac26251f2e8a3bb03e01595d0b98a6dc159803d1a7c5cb62e94cc65936c5767d66e0ad64fd3c3d9945b1a84c1f6b21327b4f2083d9b3d860631cd2d327acb0c2b0100ecc2e1b33)
(br 152
(k 7 14 0x765d016765d6a9a86e350d06f9631ba785da8834044a1282ce69f06a8d021d93c44dfac20a29aa4119008a68f658e42c3b069aec9d6460688d09408e4440ca08343b0cbb87c0f848e402666ca1fa5b4f1d288188201648f26b7a812390355888412cc1f6a5032789ebb06808e944512371)
(k 9 20 0x27a6c1a0913c1a650106cca3f1f2cca3651f81a0c4d85c0812867aecc097448bca1370b88321f9f18229b3478121d22985c4090091432b26a36b3c0e9b388e9d10981fa810beeccb26e02d3685b300fb79519a303b22083bb31f114c61737531021a8ca086a3738412bdb3618fb8999a6531d885b31d8f90a2e560c9184147c2aec76228ec4a698641204865030a3347d0b683720a980437852303a1923350d81f178c8094dea4648a0bd54f807043416de56e32a31b936990670c2ce21d83db98e89604ea1941025822e577421d608bd36161a4cb54d6450990d1c9d53f828531c726786293647ff114bc6a55591f03106023fe8522b19114010fc1cf895741f2f424760c9c85d129ccf8b2b306a145c35a8cf7c239034f110ec1d959c4342e035c4d4463f094131f8d5642e0d5d03bbd2a9c8bf20d02cfd3d9c1107f4a90ef0c0cd615f2061f00d053e0650a765d0110a9b049d93e3e01ae888014d9daad981219066a4074f86504ba2092876550880806b3318d42e3fb20480c0488d4894090ca095255088321664929ab3e3e0c9cc766b0d80222bae2598ccba832b324f2593160ca2ed14554229e0f8323b082e69f6a8d8d51f820107c02993589f0c8fa98edb434394040ec068c74c68f4f1649e0147b88c74f38b04ba32018049e1f13c65543605944e760808640dd48f869f81904869048c1f958129e256777)))

private theorem closed3_8 : ClosedState 0 238 (0x200000000000000000020000040020004008000000000000000000000001, 0x8820080011dd249221088000000000000000000000) :=
(br 107
(k 9 18 0xba3f1a8345d068bce42e162e9a42e821109e729917a340b93c1a5507610ac062618d3d0a472a84f92398caa8a7e025aae42996f1c5e0b2702d05d4938323755b98d4c90db2a29320200bac4c3491436321c91a3932cc809f8f816690bb389e27cb801971693c22a612eca9e353385e13d35d01a4f391764e5a0109ec80211658167e66066a6d514e347c8a13ce4262d699481c4f4b8bd540c8427149042220c2ff3299c5f94b844daab73098f870b9bcb24aa35844263e42010ba0e3322a8452c33e0042b1f2d8564f2db9856213f531041a01004260fb0a3213f114b6e619990321a2d470300e01533293d562b08aab1f730344f647465004ba9e670985a0705cce0f9a45b0a5e4e298041b06d748a039140464b74f3d9f8372786c7e01bd0560e012f6125)
(br 137
(k 8 17 0x2b3b8190b3547c2d4bbb9f8d4034d52e1fc5098897a1316928222b23847253b0452e0b129687cdc351b93d6c0b09b3b0b0707e160fc2c112aaf5c46af2b5094b884852382f5603fa166e4a6c82c7e9e9f6117a357127873d9388d4443f0898417e5723c9c9f8e959026108cb89e1f0996e7c6d42a6c5e5d8bd84968c03bca7d06130fcd217148c8d41f88c1cee251a90821349f9dc26251a8fae82ff8688e832ea5cfc97376b)
(br 172
(k 9 25 0x1a43acb031a83a360eb2c3e350b1143a252d9745d2f01b992c976a47c440bfc7612818ac461209fe6b60bdc09608588d3a5e3a1a29844563d81c561146885071d0d595a6afd16e3a83a50d5a4047b1acb61200e9a5c84a52a415c2a280851014131c2a49532a27514ca30663010a6b2369e008240ec068d3c823a12f8e65066c1a50e9953c041632215652e470ca3cbc9b429c61d73a0f1c2084a28647c0920c6a0236937beb71960123928ffe8c1600b4c163a0243fb0941c362d32d07ea350117817d4848516d4c8d4066c010040187fc28e812160fb4e82f2546875069d1f1cada651782c3e32428d44ba88d5e4361f738653a8f450f22f2b4b80d1e190742c014d81d014b8bd1ea20b075ce451f0c83edac2f22a0f54340e3528f87fa79092b0c9793d2e04ffa504a6d33be37d461d5132a653cad688680aa8a28f1c21228a786a8d04897516dad1b74c5e37fd540401698521255a33585a3a42278ace2e514432360b04a19010d1688574fc319447c120bca2178a2e66d2e0b20974fc461f9446580cbc241f97a7c740be88c9743401a565e7e9f550bc329f1442f4f9740c478a22088345e5d288fc970891811031d2173)
(br 152
(k 9 19 0x16a096cb8cd74607c66066b5300cf66b66cf8064f250139e4f334b61912946eb3f1a5c653035902e4f0704ba8d21a41dd41204e686816530b80c325e0a603467585a7d54e47107e1313acbd4720fa783ee6668e55404998e4640f24d56986425172ac088c07d64aa02009545b2e0ca5c0139024023e2d0d3ac12318096317fa652ea60b4523904ac928353c008e45a092a86a5c0d4f03012170d2325c8d1549c6606e2a21ba5c7203035d67b3188c4c4f0c8331f07ec5a062304b989e090089e45330048246c222155722d010b2cf010ab728a3e5c8b457f83ef843f5d07c0693d98970d390045c5a162fec0f8065eaa7f4611309a83da2a041fb11a34a21f998080100245648247c5baeb30225e450d535181855468180fa9a8c8279033f30b8801535182c8b20d711f518445a41031330ec80f6a6b20d013f089843f714f1d)
(k 9 22 0x2d93cc10e98536450d40a5c511a81bd7329ca646f93964090cad4bd1c28b0a653c1723b457209099443a1a020df6b55c8c856a305a284505abf4040b2280c747c2b074364dd296d3a1605874b625410371a84d492e2537d8720912914647c790d874325180fb384647d3b8e5b4f2a43d97929e40b0d9a4657429894244e8103b553a0250416270f8b53ad5df0b4450c8ac510d849282b1a9f89cf613a2aa42cbc1f178b50220a6d022d0fc7c1f615b2f548f708eb58288b7cd253882c25027e1da300da61f894450bff2f5192d4882f2120fc6a044c2f0c84d74344f1f824091f84c031d4b8faaf180d4696c9f325d56a5c8e0342807cbd641a3b278db2d5666069a8121b00b6809030d8bc06a5cba5e81009980d534b9a8530d429d802ab1df5abf40346d14ba5b1adb4e135d501a3b0946b4c4686a5f548c4786f62472d9d81f030acea791b87502013b5917a3e3fecec3b2e8048c4a0387c0e1412979ac8a5d1b8050a07c0c02da1a261acbb0a1720834f64f0bde7371a999073611cb276388ac7266389a8754d8a4ec6aaa11cb27635198acbc24359c41c0d27802e2ea059c4bc712b1d0d4462296c2e1d388013bd315de81fb3c875ecab023f836a94f2525c450e9c46e160e95eab0876630e85cf634cec0d5988e0de74291b0cf8c205af4066f91860c6107eea45b16e04660dced02ea1d806370d0ec4cc22b2f1d07d0261018dc0da6ccd767c0fd8a4169f16c5b531d230855b1f0483e5e5d197311)))))

private theorem closed3_9 : ClosedState 0 238 (0x200000000000000000080000040020004008000000000000000000000001, 0x8220080011dd249a21000000000000000000000000) :=
(br 133
(k 8 17 0xd146ba175cc4e3ed2185068d1a65e2d4685c8430b5b2c2e0f5526cf73cb7f6de61a66ce7161aee174f22f59186146985dd484615508536770db51dd5b7213956f1552ac9a9b0d0e62255751f8f85177108425ff1554cba02cbb727711070101ad2210085d69468441f68906ee270119cc642e606623215e9542202c201cee55213f9f0b7010b8698cd2610d2c6170683f239a89084514790841a2acd8220e02469846110ad4067c63168bd9c114581)
(br 135
(k 8 16 0x3180e112da14ce3d81ac91a990fcaff2996dec01d90959c345b34b0c34c135a9d212a9381d5680824c6690c6b242c205fd1d109a4c6c22a884b64116938711d349ec34bff6603884550f8841b8203592091f2eac84b319a4ba450745a05041f1dcf24106a29743f1d251dcba4104e1a4610956940414a030a4f0714802424093d55859419808169d33929041d01d0d199749e257716e498cd2216ab08b8ce03e070d319099c4a4e5d18daa374044a04c698daa2f77034c6d521610f)
(br 137
(k 9 17 0x2d86fb73098627e1bed1645f1a0c221331bc8621104c223a4b1e55e6f6a08b447e27210a416c5d2a142245a15e2f368b9846af0bfe6b0dfecfd2b3f771e469109ccb42611b922c368b467461993d6de4311b82a26731e6e4676a6a8ff237d8b6137922c5e33b57507e66ad210b0fce611098842a30474125913877519ac7409313f0ac227773b704c663b05674424f824424f88dc8791650a344c2d27108f11d4e88412753b04c429cb7474fc1716b44509d474427e270799858f883319a422eeb5044565e8ade29d730344c11abcacfc741338a747c2587f14ba0b988124b4f83cba9e163447e16420e3ccee120ac9c66130e81a3f169f0762652210175206e48723b3242b6eca0ac761205a1e6f91cb24427914abda407849a5949c152dc2a69799d9944cbc3cab4ed42ba4a0352d3a3f1d844b603c161f731cc2ac72ddc82e130794968231792c45963d8787c110582e07268ecff63d8dfddcc1d8a8442d2c85cff6f7130ff67e3a0887e31044521f732d0b89c844b119a227210e8fdac1488cfc2e272b09c13152581)
(br 152
(k 9 19 0x1370d6192c7085fe7b0d259440325adb24d2164343c24590780593a614c34b633e544971a049886b156ac04122d155a400824d2aa03c5fe0d07062072907c7ee8c01229a50203869985a0fc91412049a794008699ba8120f608044a3d834aa4f690cfdc90bf24f69a3590aad33a0b29aed1983c240e8d16496b49c1c8163b97b5554091c9df4c16824027fde6b26349e1a618dfe65128e109b7174a5c43bab40ee20b41223b732c2cf61a0becd6a32fca5825118b4121aa20499a026b14cc4ad4e9bfd8cfc0e2cfd7913fb9616825961e6916d462e5185a0907999ac460796eb53aa23c8529fd63270462d04b0434c6693feb1dc3e5d022010d75848b4cb32bad8c631afac9e31ae92c3c0d31b48a23183fac07cba073103e7c0412ed5914d820305bb53e0f0d03c0e0f9685e04c93d85c9ed266132030a8a4b4aa0f1f03ce81454c053a4f630056c013483c1c1f0d16c445b2bfc9612c342f922dea8090351fe6f916ea502a26327004a6eb61834368bfab3960b358a7aa7f46046b2156325846021101866235b0b63e01408da99370d051807340c2a1a7e3ae66980fcefac9a4aa02e9a46b71a4a422118a554242a8ed6e235914866293bf5741c512cb4caa164040655072f059011d168a604018a4aa111653414e59d84853026f93502292f0df2019ca04835183544aa170cc762363070f61)
(br 102
(k 8 19 0x8d68847c51637d8b9a93989d176a03444b6f2039844b1398424ab05986e428b0da8790b30ae41bb0da9b49622185163f5146bb88b26b0b480861178c151938e6ee3e2a584448b0b09132ca0cab30b9593aadd56a214fddc2202077e2ab519dc04521127bc811795480437d82202131f278385e1f00b4a29167902c4c4fc60aaf44b133b844e61c9a4fedf271844b68985dc067c071b8040d17fca6260082b2580824fcc6ee3281a263c93c1c52091c247a91fb70120d2f4f92c090a89f24b75e31d01113b903ad40208c44e30892c4c7e3a00875d6114581)
(br 172
(k 9 18 0x6588b080716b083108d78e66923750ecda5e3a8bc3581f6473995904e20e7e15a0e94611f81c3ff521fa341a1f862114680cbc510196dd614c60ffbc85fd07fc822d8b17226e14eaa2c20bd36755141b99e61df585a3a90a565e1d45f0a0ffd69188d2fb705e129b0f0d03c760d0b94ac6318ae7c1725882a91d82e1e1d86a88a2c78a11edc1e194c6b23b578ada430dd552b95d30c9ff06c2e50ba8a83239824291869c496633f3cc2b72a982f3a8691abeb41c043ca34b25e42964c2025b8e6078a585a47e209e47faa01ef12bdb6090564039d070c18575061699f00ea4f20e0fcbd5a4b010d1e40366a741d17c63a78a35ca0f3981e531d14c5ae539a283a3f01e563f2586b8c233e46992d2a9075ccdf6115ccfe25914d62d3f8b1f03a560e804fcc25480592d26c874c6223c99a021d348c2010f03fa97907ecc21d0f9a4ac343cb2d6e1a635125)
(k 9 17 0x4cad3f83f2d2f0565e1ef212810f2812b0586e17b051a3e794fa044c740f27938ab1f408a90a84979749451208bd11a082c5ec779009099793ea4950214c693593ded7a3e098c4967c7954806cd4eec8c5022853ad55e8ed6ca95bb2c760ba31a41296263a0e0683f2136146e5e02ea47c090f8e41c658548a7b27869284a25a3476048d15a2b6b3d8a63aa35a9780936071c8044b7619fa46688cfd42a348c9e330d0f03eb285318f6b70d216bc228a2b29f05ad97a452b114dc81078698d4cb532de40487434566e012b24d2d834bd140165e129f00bc81b6aeb8d00f1fd68976ec2b0f3b131ba512cdabc41ea3128c628c28dcb90e878261daf08c76b3520afa98508dfcaf75214b25e1242824f641ad48c77360b8e80847092921475830e838251d00cf8b71d418953e1bfb7a6b09a29524521476751dd3816103ee10dde28d01b82592988c17525e071d0676a075194653118cd36070b07c37c964740e090cd461db508c5cdc8506a58565b548541ad109c68331f03c18086e0b02cd68d54848098d0100e0306f202ed3370141a34010e84c6f904e342919c18263700838fcf8b21845f0a509645e6cd5b910b731a1f03fb6d1034c61e1705c1c043716c9f26b3ca0c83b902e6e5b1f04e367c9f07ed7213eb817311)))))))

private theorem closed3_10 : ClosedState 0 238 (0x200000000000000000000000040020004008400000000000000000000001, 0x8a00000011dd249201000000000000000000000000) :=
(br 136
(k 9 18 0x14de61b01ff9c86267963d9a908c1a9165d42f90ea7299c70f6313ea147aea17c99dc8fa12c6e3fbd64c18f6710b0fc8e217c9cc2f0fc906d7c7314c533750c8891af3319ad3e19a5cea7d19ea6b94b8cf04f4198167c377292c0b06223db4c62198ec0319e8b998233052119ed67b198111080cccfae623fc142c2615f6a6b92e4f52e16572e26321032d36d87f2721b0b3f1f047d886d7443f90ec227f02ba805098888405751f0f50a11c4c445f205e2fb792886c050c84c440d3e86c82753d18a05c622fb3e99ba9083a282e3120c833d06352172122838a93d2c9522fd93cb55485c635603211f2500a220d08c85111e8376433088b6654ca78c45b528b2b14c8c71c997f33c670aafb0446bb23f99e28a7c6a115307e38c8d9852c89f0ffd6c59118bee95d4a542a0838df903f442e9428443f8be76d5a578621b3283ba88d8506884b207d92f022ea23b5032e530868af0de38bca941f29041c95dc411da94a93a82c152e068760e75209f92e0f6107eafd2da7c4b5e4c96c824c9a932661db5c82c14ce3ab55e578351e412cbabb81ac7c2a642e69a3c14260cc475ec2d7119b)
(br 76
(k 7 15 0x43690d85c1408bd90da617130a4868f19c4c3614a59f95205218fc508ee7dc62f6904416268a0a4f4ee0d03f963838a4b20d850b99c290ee793f21a785c6d0e1e6953e5a1f9944621de8bce3069442262158345cce262784c111e6bc8299296125)
(br 164
(k 8 15 0x195c61dd3e0a97195a85c8d2785c6382a5c64754b93f6172790843053e8fe7c7c29165944fd07f142e4f87c86190523cb21f4b86484218a55e0b6a0e234fc2e192f05c9ec21a47c2f2e4173e430cb98fa47a641c534be286a474187ceaca034f4c6e327c9f8c906a193e1654ba828433e9dca45ec23610c230a13e03650292d0d16a90882c7c0b9ec7c16422613df4421304a2f68be84464eb0e108fa112f2d)
(k 9 18 0xf42266653e81d998de88234570ad30bb2a18ecce113e8985321e19c467130f43fda78faf6071b0861b2919d352cfc073b8443e1f41c5e36870d6063d027cdc87c0193ee7b4a45e0183b285ea9039c8540583ff2e311fc164bb24e2523edcf181fc71482ddc6c4fae40b673b94a161cfc640387c590fe2b9817974f8ecfa4f0380dca03852c10a9b6596521a7852f6673f690a48d03006ca4b1dba9f4221d8673b1101838984f4b9dcfe1c5a421ecf20e7d1085e791b044425a64839073e8e23d1cb1dc652af4f034faf610e5c1a0f9983eca289f43e651aa78d8862118969c67b873f0560b230b476620bed1ec306bd80e43670ac5e2e10f8c1a7d034f24341885ec43068b8f6ceca26324d538f187cee36324a5c9f4a606ca6b934879e8035c878d26353771d444bd208fc26370d8450c1311fe1507e93c2e3f338586e0447c548d68b293e2b0ac460cee5d90c56af670f49f0713c7c070f406831a944c652ee1569044fa7100c9f1131bb83b2bed1fe0d548fc2c6d5a3201c52cfb3c8c13299c620307a34eab4330fac11aa78398e411f3a99c3d7b8b84fc8ed64722ad23da34ce29088760e036989908ce7731cce17609087c468b22c4f2108d9ca43c82a0ff87c85ec671080dc443109f8986c1b9ea0cfa671da7d21bd8c4ce263881e9d171b9f02c860d3e8453e324a0a3e81e22079e952ed3a81806359701b07f6b7d1e2d06cbcfef20ec0f952bd98c4c791e8445b3e0d45c5e2186ccebd19dc506260e4a8d61))))

private theorem closed3_11 : ClosedState 0 238 (0x200000000000000000040000040020004008000000000000000000000001, 0x8a00000011dd249201400000000000000000000000) :=
(br 134
(k 7 13 0x4f82228f43393c8433820e2f1b62969879149e4f83c6529877640ea9bdaf4ce26007821e33b293caa4e229dc327e3e05e558b0541513078343b3e04d5514134fba8f9e66c3a81c1fa338bc4e3e158766c1d5581)
(br 141
(k 9 18 0x78a176878359da655104c4fe16a281a1d82ace4311d54b10ab4c7255117d2a10ff5cbc342c168e42c90cc45a5e1a552b02a160fe42b2f0d2a855b121a319caa2105b882a5090a57753c8354c5791c522a6b3c9195469abdd472293b37c2d0fe58e2923368da8b8521542fe1b869788848762d159f402484ceb28519e7c470e944bc6709f2da3b1105e21093389c3454671da2ca2210ce162b09a31aa517f208ad5f5222d52210940a290a3f3ec3928a1438590e1e2b15469868a4ea553fdbdc823a1882c4e57451051608954860b45106564179090a6033390c7e2a452161c94c7698c4aa45058225121a2c24be6c0337cad85096cc56094630a3a07ede67f1ce0816411106cd6238752d8e2b9f3b1e43a40e38513c884ea162b1c882b21213e96820b7b3386804a64ffea6953114fcce059d81fb40825049604434be6ca317a7b2f3388c96812a8ea0c2511358ce55210f0716c7b153883a06bd214e24281d859f150aa0d714d4b22c2a4ff593e6718d193e03468c44a09713f1153e561f90cc915258e41d0fcafd6a8dc96c9453122ef42704acc72aa27da41528c2adbae2125af5ed4c1086b5c10a8c62a65e2983410eba1a292c671bf4aa03024aa4339158ab28390855462a6018dd923f4500c6e4b64ba5ec2b14f98532b08a7c42d6338248a2103821c91be54c1fd2a4437346761d896c712dec4b6d9f12c2a298a4bc063a0ecbfe5501874840314c96d2a1650f1f)
(br 160
(k 8 14 0x8721ce5861c89f25fdb486cfa2783cc7c107067472d2085a5207810d20e4232c9fb2d2aa0c373601d0e191b0aa0494670c8cb4181a7f42fedcedff10968074fd88b1c81aac52320c8b7aef66690d2e3b6728452e70384b670fbd0560f955691f082c101e389e2b2083a6c1ea1964a63e2794c95ba0c8a82feb742a3e2e4ce3d4f5e9dd02d63119c62f25a0969e41070c43302362aa6c2a210ac061581873f)
(br 98
(k 6 12 0x8b0b3c828a2cb5dccb0d9e42c5115f09f8567927154761b07b050e3216542fe1f8c8b403f62cd4bf848a45ed2178d92835b39e4244452849e426dd53c1e25071d)
(br 158
(k 7 16 0xa93e9440ac7aa6294bc5b1da5023e1b023773f2a89c7a0c514ef1611cb4aa4313856532198bc848d635b880d2e4210a04063591496211f0ac547409024d34221958e438b49f874647f1e40fb75178a91d048f936872587c8b021b11)
(br 142
(k 7 14 0x350a5fda617f429439361415cf14564330d0ac298b5488cdcbc11856a629d5750910a3112bd8ac854d8ec4aced3811e46e179d5aa6b0df67a0bc3d36ce471d1dc6fb25408381614bc4a9148c66cbd0f1c8e8b20f091f)
(br 159
(k 9 21 0xd60a8ec52a39a534190c231490d04279068c6b01c53eabd450b3528b770565321bb9783bfd16532f2295884144ac42b34643793114daa29909966b770c5e406bade596150c97815cb035e4cc2c05fee121310c87a9552c5f96770b710cf1619358163120949140cb2a19e80e21690b207da79dc512b1e4459792c344216659450c991a8cf1606a2aa4f4b42b0594d72430a61297012b2c13480d2e348f55fa0fcc5a283550ca6064f65358d63d3882c24642f1e82cb969189c8ce4f384860b0913da4847c708acf26267810543b91a895219d51c48451a8b546a191e886ad4d81d16e438944340e3d14d3c520f716f5a4941049e451e8698ce21238a5c12038f53c9407178a503c200b4f0740824342986a69963512b88c8e70d3883894c26a4524a8f1c49a385ceafb059543465dc6c2b109161984316163390cf420baa68480c329705483822587)
(k 9 19 0x726919f543621015118acbcd31cbf81d23a58dc2c1c858c4762b0ed34feea79670d52b230d836a205a8c364f209147a17879b8681551259a46a370cc3c8424a31d83c4a26424693b23c3cbc13e651e3669048a4693b079e90441159822f1d4b1044a5c8f4ee415184a161212825a514e11a874d2188243c06672107056371e83c347f5292c3b23c761e5e60a0c3bc7750714839418546a120bc623a2507679b10e2d45128070b01c95ec53bd0f616211ec959c21d38101ab90b2c8378b03b4816593e9a4c76d8091ced858a5aa5e3a18f4ad51d0d46e12ea096060b1d0a6062b25a28edac1cb1da63a318102c4a970740da6420940cce3725cce423b1a878f87a16b4c2c563c90c4145846672a93c762d21bc9586241229d4f4240707fa33079fc5e36870473e948bc6d0e16411f5a43d09408c80743915ad0269168e212421a4128a1c87263d087d47d934976703854cda42199cdfa710396424650210c241e0793caa03d3f22d54b58185a1697211f0bc07978f42a4f4fd87fa0f4d2ce0f8550c0e04643594533908070f0fa14471a87da4bc240782c1a7d2f408d819d0e84243681872527))))))))

private theorem closed3_12 : ClosedState 0 238 (0x200000000000000000000000040020004028000000000000000000000001, 0x8e00000011dd249201400000000000000000000000) :=
(br 148
(k 7 15 0x6d619958bbe9e97179043d019f43ca1804fa9e0eb55343d0ac7bdaa90f0503d050903d157b3caac6a83ed548736ece67854219880c820105771e412810984f07938063129051e5f433bd8f262268b9783387828fc9e724210412af0b31ee58d58c06c30f0500c4cda22004fa3db0998437b279a4020905098121501887027d653540ad1c2502867d3f0fd02019b85)
(br 152
(k 7 17 0x583105ee84804134a5ac26bb20805ee00f4c523a33810c408b749b829f1694a9502010245211ad790aa52727d05f64116606f21ca5c090b01408037905f602d34099ba84501408053e8e53445bb0b02a970114864cc190e50252770e8797802875dc040894a04642700b7d5a0229e010596ba854aa120248663050f8d)
(k 9 21 0x14da02eaa0c4b014963a25bcdab1a003791118874160c4f18904961d3d0932cb6cd258f5e6020060a1e2936815751782d75b307841c10bc3c744136bc84807fdd4c5368abac442ab989caf0583c14f405ec1d23811028f52c0610685ba3fd26ea486ea044ea05a11978a056d239784f18934820af22584b117b014f405dc05789e4da15178ac03430dcf4aa318220b4b1e81404184da05110b4b856034302c27e9ba5cf605143dc2d756761954861222840828e8e55506021e9b5f6ac08ba9f4ce5d89d36af09c02af0066c253ced2a8f60495536c657014087b3d2b844c6671d0f350f6057518c3dc5a6c9aea0200c08062b0dc250c05078ea0bb0c5f421203c1404f40ff8f62bc1e2f05d09e84b3906fa66104240200302090f03d32754f554b803228ac8212861e8ad9cfaca1ec6e6b15014ac4b80f2c561880e0d0c20b090c0a6d4b80ad53d8f64302ba998881518aa9d4c626c3c52015d4cc47ac610c482018442e360a17e472b91d3d0f6052583c44f140a0de6b94b9e8c64b0b3e80cf8af112090c7987854821d3d058088e59382654f13c9a62278c42c31579996e970a8363d3127290650f598a4620a2707614271e99cce044d1026505338786d1387c28032e0621e0a665e3209acf3e4104b778b0e85a472b20d0c77552084815bac5b2c6a4d0e95c04fa10cce5215268672aa7cf902820119075921685482430bfee10b751786b1c8253c2a41190161b04a79052e02148561d9f0c8568a01813d3f)))

private theorem closed3_13 : ClosedState 0 238 (0x200000000000000000010000040020004008000000000000000000000001, 0x8e00000011dd249221400000000000000000000000) :=
(br 148
(k 8 18 0x6d560180687c0e8a3d431b16e388e7d0c8a77c671501a36970d23d1ce587a211fc707d4d839e8677c2a15e0e5253068e9f8862114c5cd207cfaf62b18a287b433ed199c4c1b1696a721d0f4c63f0ec4c3d338e8382b338e93c1ea78ec6c111e84c861b0f13c1e3b2d2909d4a6389c1c3d218455e5336c207d37aa831b81d7203006f6d2131067d070e84c8311530722a2b20884c107189a48c3d088aebc4f2087c62151b8bfb34b384c27b19ec531570984063d19c4c44fa0c43c9e42523d8c4ce863d9c4676af881fc283191043d5c84c3cfa1145c321b86a1822e1af1b05)
(br 152
(k 9 20 0x20f7caa04c0cee098fc37d80613d333acab8dd01098970109a2c13115933e353400859a4860a3e66bcc06312a9a40313154626b09c1a7413002050b03f69d09a98061343cb05f60109c1e4a3c134788838670182c223e11f82c7098fb49483e0fb9b1c829d062d323e5a0d1a550880c08028a934223e070f4fa3292c2615028fb4982750123d2e0580998b87d08a0c372acc4f61733519a4260e09a04a41985d060b0883bbbc80e0100615734e8069d13008d300e2954ef46290a53a408a51a26010500da47c8d3ba04528e08904076b3c9a40600c96d79a1fe9dc1f1c45281cd0ff47fe0f84e8e0c4087cdc7a1501984073c99cb2d2661e07f2d063a9543d3d9547cfc01858298403218aa0e3389f66101d18cfb1fe82a0329184a6298113059c52a8cfb031f148a3338f828411b84d9f6010712d021f330f1fc4ff0f906c13e87ca4293fc5b49c81e369ec7e4f16472012722e34019eb1c02bb36b98447c620fbb827278f83d1781452d)
(br 156
(k 9 20 0x7a9ae6cfc7302c147c3b291ed7a370dd7a291f0c846d62a1584c160f14815755d8f9681e0b6a91c1a3b070966b0707ca53c118dc15466b311ce9b2a8284c533c8e44b750044c9b1185c375308c721729c3ec4282b9f36478baa85dabe53616428348dd414c1f426e57590581102a6790044cd605f6f655077b65581338c49e0a0e0d8dc260986c1e0a6b09f215099ac3ffb84aaa10d83c1604a46727a04299bb542a52323544c1b018dc37530513cf65340a58f8887e2584b0da099c622b23d3c832a53c0c144b01496319b3f00c730b668367f460e12fc546736480f258641e0c041d93c1c020095c52193f551a45ce0906a6292ed3a160a0a4acb9f126b553a418d8b4fc7ddc2b02c1e5a107544dbb6843c0ac9baa468f75137d2aa590e21bbd2a90a1e5217f7165911b9c20aac467fb0f6b110450aa933823170d104066706c44cc0b1d80d5f36550ec3655018443cd90899c069b57a7838058435ec8bfe1f168643314c666d098f9aa671b9acc25206bc88be9822d0c63c4b1ecd78e7661025bda14d267bd45a7406836a854140dde80d840caf43fd4e82b587b358541fc95453421481e3c14c23b0ddc879161900e824f690d86f90a9ccc64b832f5063f55d1a980fd168547e0c81cec051f988968353af3d)
(br 150
(k 7 12 0x4365aa40b1588a1585476d62243bd1e8411d888b443670ce8e117f26c5a72264d86b3c8e79c0e4b90536131694888cc11149551c3c1e8b8a93988a6f4c0894a6c0e1e360ee37be3b9f4360e8106e6c7b1101)
(br 141
(k 8 18 0xc42b2692c1e672da38371ace25375e70ac16a95ccd87b8b738ad528a2d8382b1d90564f7ed0781cd330c3c147b45291100a3b2346259e71e4dc0e5b11eb0ca8b08868229a26e840e290f5503caa74cd81c112b26c0f6a720ac5436530340645372b8620187a1c1855033d8dd1a4b0548275158f655259f9484681e38545332a8c566f9f9492d1437258288fb0183fa8d2d02e0d149646e2a431f8ed9c058a9ed1a5b1d8ac7b7a9c40bd081fa292c853021e02e8554147ada94d14447c11834e7455a87fa43fd0100c058fcac14111fa296c1f017d)
(br 106
(k 7 11 0x9cca3f1f238a427508a4560ac3c523f1d42c7d9c152530d1f0f14abcf41b11f6228583c83962587e692283f7967d054a6b52584e1547dba8fa18431cc3621e59f8fbb97226ae744375581f623454b6da3e0111)
(br 131
(k 8 17 0xfa0783a1aa40dfb562943018b6433e81cf447039f5d47c039e80e0402218cd566d1d843457706f91b98c163e290c83e879610d523d3336be80f1acdc7c198fe292c447b650111eafec6663139483d5e0cc7a651f398303231077683fa6268e5d4334503eb119868e60c20bb5064d43009d49d8b02e600c7c07818dce2220c30bbdb54df21e7a19d787afa1057a7a0d430ee190f219f59443018641f0880c3c02af8305034620592c190651c25a78f8390ddc299c9025225c353443051ec9e017d3d3f)
(br 176
(k 5 10 0x1bfeb51056a0a2093c3983ba8754d8291444239a41caa6308bb86f022701)
(br 86
(k 8 15 0xc7c1f1498c0e4bc52041bb3fdc40e2c93d8c192b052043e00c7c9c1481d7a0b63068550208a0c06560a860f89c0d18964294f056701f18a6d949d8a142326e3b0180d3701a350c141b828ed4cf4810dfa379b26dd40e559ae0c0f4180cf42b278f5f4831e92cfccb41a5c9c04039b8271f00cb802530552e536b3d878fc5200619072a9fc523e86038192a8f9fc9ceafa0d62a4b028fc86291f6769)
(k 9 18 0x5d8fda3b3b98e473f9f41cc72c9945b3e8391c591bf59c4daa9d534652919c670c9ed7a8612dd4a42cb3b59baa67e1385b3d3e8395c754d148863a94b3b988653388a46fb771957a831f99c7d07e7a77bd5319c6e0d43051f07f2e051029a8d03e6e171192c0f8a03a042305cd828881a478f847a5a5c0a3d077726817039b8541f03a041444cc65aca3902d12acd60a03a04f417fc327e2320b251e4b770fc7a110ad7c19928d137141f2c91cfcbb20abc15f440934cc564e021480c154e9cddcc546876290191a864e6aaf4760a9be441533190c14f43190c145d90c14e656976712c3392d73038a50942c13040f96d90f84163f9153a2554dc083e525083902190542c86560a2226c292a87a069fd1f39c0e291b4aab917e41ff55995ce3e138cb981f6775843318f9e83d5da6c62c60f86434ce2590cac44160c0cb39554a8e608556a46a0cf44b771e60b07214f4830d46937038a089361f331ba342b0adae0c143335a140add46a0c9c0429a7f40773154ca076e82a346b01af4e6ee00ad64b151da5d9c3d89f27fa151b357a862ac196b668f87a0306038546a8b9ecf41502b390ccc4347690f))))))))))

private theorem closed3_14 : ClosedState 0 238 (0x20000000000000000000000004002000400c000000000000000000000001, 0x8f00000011dd249221400000000000000000000000) :=
(br 148
(k 8 17 0x3fa6708854120a03804671d8319c77338c85402e20321269148284c02f60390c2a7e0e80432110fc320e29478c1073e8d9e8070bbc805844293f6172d06c26223e8083c0f0d99c1c0e8071c648f0b83c4e620080207079899c322cc2b1db4139da5c621e9f40467a94144e3211c12f144d2010fc1c5215f141e2733c6c078f3d0fa07010a8eed25e2a42a5e090089811048d89c5e8509804ce048a4260159617f1f4d21a89e2d4304c45e43b3e85a86131f41413115901c220898a7a122d0b84c2d278642e52a26384c2a178f450b4057a5dc9a5e1901c7f917b6f04308549a4708848bc52137fa1000a79f84cc21ddc2c13c8bcfc2661c713839062f43024443496426fe2f679b)
(br 156
(k 8 17 0x2d005309d4548e02aa015ac8ff2daa48a214b336d3010164fdf45814229d8545ac10103a6dd407e84c8504e341655151ad1ce22302cd64707548a4bc2f148df601038c8882a6116b94aaa50c49b7526c1e472f071e2e5089841caa1445406231881c157525a0c14040a9c404523893c1c5a7e268541e08e3ab4c73f19771ec223b0ea2b090b9888d278885462e20245456071d92c428a934760717e2984313f7713c56119b0a4b59c19e2c3271091785c070c8783f710b87e764d05e0e1e020fcc2009c41fd17e4838566c02a299c96d5004d5152020905df027041fa22648fcce5a038520a0c9f871078b48a0229039783fc102acc662d09313d)
(k 9 19 0x1e98af304634d20f74586a416fe08a3433e289c0a7b1607a0c565491c6105815c405d53d8260583112abc8127513a34c29b2d4e203bd826ea1b8ecf635c5b08cff3a91cf20b389ee3446a2dad6a539b113e8093fe837c9bbd9c43587fa7b45b9c2d6ec269468967e9b3d026613c849b24fb500a0f093a93e3402c5ad50a8d3081dec11fe3521fe83ad435845cf521fcad536ad428ac3cf47383bec1808aa3b0d89c1e1e9640e2f011fc52621e82c0b0496e027f6383813438203c478227d8c41b291119045063a8abbe7f8b046a430d4817165498544d1308160cf42a8440a8ba98d018c1fac592cc254a2dac631b0b25738baaa72cfc1126c063b611896caa0505a110788c76c25b2abfbc822610220fd9d414c64730c68d61b06d840ecb3f0a27f0628a2c1b7288815110382a0c7ef630896a28b01f522f03934620a3f0a20e1b1fc18d283b53d01304c7608ecfce601c1e1518a882c8e05889787e7f239480e7f691977096631e8391d161fc566b6102888053089fe47753c858643d2a9c42a111f5d211c72f562044ef1e1411418f4fb661d6640915c11f47a1101c2276153322c11473fa687e472f010123b4b9eb48223b8aa11309a44eff521f90de455458aa7a0c44e0f061520c44066c332649cc234825369a2e1e5522208a188e0ac5444fa02260be47a430ac2cde889a47aea09f27e2d83fd159d44c44ee3d012d45)))

private theorem closed3_15 : ClosedState 0 238 (0x200000000000000000000000040020004008080000000000000000000001, 0x8f00002011dd249225400000000000000000000000) :=
(br 150
(k 9 20 0x2670ed2a9489dfc06f2e2830724113808a54a677b46848568f6522302011d03a3b338a5dc4e412142e673d954161d809fc17bb1488cd83c8598c06e2339ce3b777b144775a8880a0416a6c4419cb2853b508b4442411011d024cf1a5e0880a3308ae41602834aa2b9b40808a40ba14aa2a8d42c1b02b9048e822671680905198d4ee165e06955032e7a0bb03f77f1c2e05939040481008521985c04f4746389c0401408ce0d0b93d77b6c71d9b1a4ee03f576662ca6f1da2172a816c50914bf811db13805762ed3617db148e8020fe802162b4b9e97838560b0ac22472f139050c1d8528e3f91ce41c8cdfc0541168a49c240b954048229810068337118d4811d3b43a814100c1255408a42e3b111c4d6a33bb5482033d070460ec6ad49ad301338a5022d0752e9d172f21086523ccf233675c9dc1608866112f7b41848040b5c804867a6c86a198b93c227a36005bebb638380e3906802bfd5db1d5b36090ce07812901fa231c81d5a9b1100c14b541222a93708c1c36355c4d4563d2f1d25)
(br 137
(k 8 15 0x3885ff089c4160849cb4d2977b468f67105c4e6a7a668d4a37989cf2712bbda0c1f0e212294693969b8151b91c151b82ce2f67741849a4a1269ec66630252c09373dbd02d3d02d1a42814b1ecd49746a0cdf143da588c319ecf46377418a9c46e355067b4b728ac46151be28e8278bfe6315119c496229715821189dc468c886e4152e7a13462d93853abb3d389ea564f051d6b)
(br 157
(br 51
(k 7 14 0x728950a6b2cc4b630042a6b8f00fd2f5681125854bc7c52414783e03860d3168d1f1568fbd289aa1696284661201109b8021d3517050048042ca26e1acbcc3ab6a8183b3a0a009a802531aba412661a4d85c832719806511c8cc84031d8d4128514bf80614f942e25512f07)
(br 103
(k 6 13 0x7048124f0ad549c469c482012074c3525c31864d0b47b186bc327958282b0940bd44a049a877b4318856607fa12014087f446fd1582888d6a3158018f38a58e26a5785)
(k 9 23 0x12cca4787fe0207fb16df4087c036a00864ab1f7705fe4206bb542663b82c23d2038ca093480685348ae34163205a3441959549faad01284a21b0d7940134869ca3521c28024333251a4022d0b84a511a9781a574791e5173070d2092fe8046aaa424e05f4213f7a437bb07ebb4a109d1a1b356847d036607d8bfa2840c07e8711a83f4961f9a912c2f0f89c1fa1fd15fbda6580f542f0ea04f669138053f30a2844e0fd330360137ecca0fd17f46912874030b1e1a44a330d804ca00a040f1e292083f50a550ffa12095ecdfba12840dc0e9994508c8452c1d8f03e3a092f23cd21b25e91a43a0481fad6650df206008168f2f1b2980237c94d2c479ace4a677418450c9fb8622c863203ae3861a23f8607ed58a829608bf0c4406502a68f152186c9477358d40428c3b86a68f0df29635211882a0080232d3c3330cd3d8c511564bb91b808944b1afd4167aa98e9596a411fe4d22147a04365a80873e9108e81fd76917d2213c49fa438326c3203908048b2a8eb5812064546a0147c590536077701b69559284a691905e0b090d865dc69049084235359e3560a97253ab0db9a3c77541f12f0c9f985170501255408024e96e50098301148ffa04908bc090e9dc640e8a41da11ce9c083a291083a57aa0a188ee128105484139c87c043aca05c049e00a5c5a4e6bba09d54860a502320c904243625009528112acdba12804631fb30c847c1b0c442c6dd354420fe395431eab98b8e817f5512cc6b00e19582829c34d81bbd2588474a22ff01b8b8ac9fadd03f4e20a4b854d)))
(br 51
(k 9 19 0xc61d075ca4611824a21988c12e642350840ac74bc6b6a9c91842da408958e2f008a66b3d82dde6c4f350bc024b884dc6a660243a7710918779b6d004a33733730d03a5e4084f07e4563a6e30d2c6e8f13c5c1af61b90209268e8f64baa009dcc625831113db29d289b20d1a8a21f4eb1bd80c114e9d6f60337016f61d01ea81f14b1834f65101c188f2f698b908020247f20ec0896eb018ac2a159b81ae715d097ab4521dd2c16031f1102429c10f91e2e431a0a074845214403288eb3e42f3709074595284b98211d0c311630685c24812505ed0bc350132dac2b0de3c6aa0d2d461df29adcc6188cad1e0a7b118502ca74a2065e353c57a023a144bc6a1607416a2a14b04a010c4743e8305630145225106370bed8082905638fe4fe008963a370049fe1b92978886a0d6cbac036ba0452314e8e86a1d29bac066e1acdc2e335198c6a4b0280e0c841c4f0c4160081dae4ff12a5dec148240a59569bc1896ad8d27)
(br 152
(k 8 18 0xe4a29707408766d03804663e3da7416ed2f4685a03188f341aac0602c718838a43cc1c04524a1c5a66e351ec2e070c8cd0d31e9e380235dd1541a032190462963e0020e068fb58b42c168ffd3a12b48055a5e8d270d4768f2192c2912e3c2abfd074163506a4b87ca3c440d4792f68228d2082cd23d83a09ed14a3cdc068e94c0dc435988d6eb8b08103824c49f61823a2209ed1a4a4ee009aa9838dd888d48c1f0250fddb408a494869d630f6f24d4689c7588b58e2d2235021a0614cdc96351dd50cc4e07e8669dd11bf447c58947611b889ea6ee559d64338b1a680c8104868eb2f0381a4e8f175105)
(k 9 21 0x4462d669370eee21622c3216697981105bb865c40a88904e3061de2cf2f612059ed0681096c68377012d41597954025c8ad0c25031a03f200cdc97daf606e510b3b5592dc425bd8b81d25945ee3c288161d796b2b074320088c3a032a64f159bbcb5816f6c628403820dfa3b020c9649a810b8f81d5dc08266c69a6c340c81290d64b00a9952810085854be34350f837a9092580c3602c74f2197b0560ff8e865d6036b03e370d8aeac1f0c9490271038dd50d528868a223173da3cdc195aa2d020147c68ab012b062bb3c88c6502c70635855da019aa516c9c42a5ea5188971e2892c5cb92983e6b172b1ca35f104fd07833d808e81931088321888c1cbc02189445134b54f2a6237b38b184b190ffa1ff4a55a5ed50975209710244ff0fa2c32f618ce21219150b01aad091583aad034bc12020ac06238b3c82e9635dc0222a658d3b8eb11478a65603836b3480b19189dd4a2f0eedf018882a0b1f4dd0904250c17ab47456978598ea318d1e037b105c41d0b0703a8f7b7a83a23710f61b479bea8f6d50645e7709631106d0c9414790d6070b1580c643da8c2a6e0b2527))))))

private theorem closed3_16 : ClosedState 0 238 (0x200000000000000000002000040020004008000000000000000000000001, 0x8f00000011dd249225480000000000000000000000) :=
(br 147
(k 7 15 0x4e730a282ee450448b56e101532bcc9c63ace8472dd1b828ca7e8d1f08a8d09fe20b28d467aa0a0e40e3e4e251f848c8f3188fc941f8cc344e3b8941735c7c4a33421202415138c8fc7da4bc1dce62e2b1dc7e57138948a5e125a0b9941a8cd062e1482c051b9ed04222516955146c326b81)
(br 175
(k 9 22 0x208ade6121b0c4822d2a93aa53a86ce61be542511c828f8e91a02b5634824228a32c68f8c4820fb458ea1179c828c85e551d552a11580a3a451f00a3e32ee0545a169ca345482a88f8bb3b845323e3116979093a2b02ff32978d435511b812193905251cc0fe28cc72fa09fa74874424f9925a147c664d2081f60a19904442a4cadd051f4d95c9aaa0204b2c048dfa3e31192745e421b024364a54a0c6e350d8082b0104ab9382bc5359f4b61d8d6821d15d660d3feb5c7f6a11cc0a250c874e427f9944a188e8d838398647c140e810320a333d4ec8202d69961d72a59426e120343e3773409688125829cc12379b0745a6af2809109540a5ff3881d0525151b9ca6a721448a0a2d1a2e2454b1b808810503bea71318a87302d4beb59aa02434770499ad8025a9dc3a9dc540b98d88a731ad024512969521458a393356828eaa90716954040f93ecaa0719270b3541ec2242764104442574b733e8f64f2cc76967d284543b4ccd86a7727a6c6226a0848285a4e208ef362d690517309228d217ab3709c3251083631da1425cc0b9090611e737084320542935f5ac1d978b64e361d904561516ce948c61d1a9441516ab856634d068995084804a10720c0269391cc458eeaa742c1381c7f6a10844a693929f5056411693e840d3eb458e72dd0e40eae128643fb50825169ca070cc9048d43b4c8e8b55ca59471708ae0d5107f415c1a6f92ffb84e23a1c484a2109455ca4160cce8ae63708a53b06d60b49ea90fa04340b711b3f0637d6b1acb46b3e808852a939a9ea13b88948a3620c0436513f97)
(br 133
(k 8 15 0xaa723e9b3584a5a01d5ad6b522808516b3bbcc8a251b102853fd84d25588d864d63b86cd6832141a83145ad8a21085555cbd228853404fc459dc84ab1ecdc4a61690d9ac0d88a1b3f1d6b434770c85c360e02114196b01dec361afaca0bd362d851c883663de287eca558b9063d98eb4e217273501c7e0d00e7eb53189c94850c99cc2d20b5cb558d5ecee190d86836c67135c1a9a0234d1600d59b8c26a151733)
(br 84
(k 8 19 0x9422073a884e66a882672b97fd1e8b20c9463a647c628f12dc881129d45406352599cf6160a1287d2aa140a3e25b92146267258591e667e03a05840fc19711b9d8ab424590ac1396481ca282164c8844e620ec62165e0fcec622720bf8359bf4ec0b410dd721da1041c142ab9c4c6671911091ba0ddcc24673f024829927b0ba8a10912a04095862c46144e30e6482257d2d1051e6dba4828f75168eea5059fc7e1c9fe644e123392835b4c145a673b13c0cd8ce651081c3e33358b92d3fa649e07ea3c82c22e0c4245a5983e6111198410f845dfadb16a282e4b02408c43e5e363380a7d5e80a7d3a818ac7c2d9b22c5a4a1b69)
(br 154
(k 9 20 0x311d0aad3228e9fc4a3f5207c66a7c937443aa512c081d128fba5025e01fe894221a3f844ecbc3e360d8b6db2ab441bd725ccee94412c7e649aad1820a4b1fed5a4d2f0dd0849aec932decc200e36f77a0eacfd1608747c1a615284a12e23f314363a999ba810dd69f4a3e6022b9c2ea128483a182ea3a3f5262af4c2373248a7b251c4fc043f308241f07f2138a548d873c5309c47e025e1a8aa2712d2c0cd81f5ac782400daa8ce66e5a9cd6e6317fd9c421f9ed46730e80200d98fd85c46286ca261091840e068eeb4713d824326603e60e22501e583222c4ba20a3f26d0817ff14fcd105991986c24310a94a61068285e190da04cc963baa723a8bf2d13552cb50eaf42fc8dd467d1a83e36f60d8967d0ab1ea86a090daf42aee0a024cc6ac20c44a8a4f2709cbfb399848f1b8c77a8a4b01170049be73dd22b4eb15cc4e610bca51ff4288ffb823a121b87464750485432ee1453a3a1b1f054a2421081c0403808761f0ad2c08280f97824bd54e0a2c740e9cb8464020ff41a8f213f6b03fe849ca05621756a6cb3258fcd6ad0d4962e05d355a5e0492cea734203f93a97839cb0bd361a118b10849d812a50106cc13307fa01391d4764b11197ae3360909420bfc6782d74f0bcc84f0d45c34351f895f4ce4e5a0ec9b6b799c40405464158a7717f62b3b0c67b3593c766f96bcc848e2089cd36453b1a86a3b212d8d)
(k 8 17 0x11a0293c421047456ea9b0eac53f7f391fc05213a8cc3a97fc0d2b10a8c673210895041ac2e09214689664b402933922662fc43239dd0346b0b82a88e8f86c0902a945a5293271528286dcc82a3da633730154a7319ba95c7cfe3a54a750512899e55db4c7e6c0439c8a094d80a3c147e029d46c528f8242b8f9f8e8c55421048948346bcc66350ff404369d2708a13b3e359612251940625814ac9a331d4052b19dd9e64e0212c784a128b4ed1e720a9acca168ece401629ac8aa23a5e12cca199f5aeea020900a021b12864e41b1c809c50d1bfe752d9d8726b32802369e411d07))))))

private theorem closed3_17 : ClosedState 0 238 (0x200000000000000000000000040020004008000000800000000000000001, 0x8f20000011dd249225480000000000000000000000) :=
(br 79
(k 8 16 0xd10bc3ff0cb454cad591a4572e0a7522907cac96008c9f8960139802d55b92c52713f1d0e5250747e022b20acb08453f0186e5c350ca0c3ac60e0741262073089c4a3082e07fc257b0d3aa3cc6032e038a5da1fde083b5685472021d8e82ecfcc2020e2912a78721d0e45a47c501f44c469688c88e12b2421385c3f0fed421bc10fd644506c9e5c0d8dd3cf6c2fa1286e633103e5e41258964e12019dda41792c2e63cb1a96806209281a419b158062b2d614305213f2473f591d21864431593cfe34939284713848943a629767)
(br 137
(k 7 12 0x860e81c1d258fa341f3771042e207424ed0a14a790ddc6d1b90c4e2a0d663061f1b86216baa2c3ac58f83e11cd80e625e3a5616cb92e3210d2e6e04c5ff4bbf87dec1d6190ddc6a0d54a151d1b9fc4e6913c6e0a137125)
(br 147
(k 7 13 0x1582406018d44382348ac21098421353158cd21178481810a7fc152e2b771f04e3e350fce542b90c21a3f208d83e6a884bc568103e2a2b172089836f24a4183683099e494424b8c9883e81115e66c1a8ad84e67d0620321409430a3e128f6770d3f2d)
(br 107
(k 7 13 0x5a61df02928532520852eb06a78367b2a89704012993c36c131004453db0cb838420348cb2970114ba81d3105c0231250560d4b8096978361c8173cf60113d8c3759909862b12948a14500e2910a28140c4cb984c04e925c1375434a0b5b256008140c010eb5c82c62502e0fd1298c57d6128c406130958c8564450345631ddb05664e01971f)
(br 81
(k 6 12 0x18462151844a6e1301d593b88c560e0298c263bcb8fdd8c312bb88426312087dfc2084f767f212d0bce6048123a254e908a40a8340462aa97c107dda2906984353051e15057785)
(br 172
(k 8 18 0x527362b055a0ea0c419f83fe730bc740473190d002189d93cfd542640cf6570d1480d14d54242f0a52c7445885544b0d4b98dac971b25c64fc7c07c76a5da024fd2cd20b55ac52bb44044b318b22d4c90452973f1f210963e2103404014f55750d425c060c3a0e918d5e407f91fc73a8bc6a398978331a78ec041d808bc74fd3a6907f061d0da069e410f8d4eb63c55906406819cc6238b54967e551d0fcd46c1d0c896841c410b49e1ecbd5a1a4daa8089706aaff2da78ec3ab29909e06234ba083a09119072f360e0087f22a75652e1b071492b08629b1a95418c746a9e0e19064424a0a8342b1f905cd4a32c751b520d7053f260a6d8c040192edc0190496dd508e8d6718d0a4d29f94ff813520554d8c7c0d1b05)
(k 9 20 0x8b0bd360a731d0727e273846ce15c92c8b5c829cc740c07cd6ab8d31ac8031bf46e3e35c106fdab018a6263a0e9ad8404009d48e1fa0c4d141945bc9880909f6ab07fdc404063d954122718904260382446313f01dcd3ab23da34123188d4c8b67875642d98c8c1d76ac9883a73688fd9a0676290bc12178a80383f272122741005fc5382138e4274c8747206350bd027f312d00c2f1381ceadddf5db4c0d553facc2a9a59e0503290b41d1483aef92de3c29394e81e08e609799543f1a856ac5a2989c0a398a63b92148981a17b5d4c2973cd4e8185a0d33ec6e7b0a58cc5647c636781d3207cfe2d312902472290243e0a07c10b61c808c49c0ea2c045a2961192531c808a43580b09f8c6352dd92031f082c7828f05590fc1f0ea8c245a2ac1532164dc960e01eed8405c53c0a8ec1a610146864822c8611a80838d25207fe0229754f19e0d1f22e983e632e0bd143b0681c04f2152b44c2c83404c439118c6a51aacb0424c130462231a8680c142c8e53202290a814d8d649c7229054f2521)))))))

private theorem closed3_18 : ClosedState 0 238 (0x200000000000000000000000040020004008000000400000000000000001, 0x8f20000051dd249225480001800000000000000000) :=
(br 74
(k 8 17 0x1cc5e050b20d390145e29e9508cc2445008bc01051d0e4521d0245239009fcd81dc16562f95087f2121786400cd8efa2aa00c7c9a2f149081a727d07d2e31673f3a49b5291e7fb8526eed867d37d36a152884e415aca111ec32f1c828a45ca1b301451014043e5e7f07202297d014b2ed07c5205392103e2f0967c50d40a832383a7e1c8da3e3b1985c9a29024148e32628321f3f034760a02a1978d94a41cd904fe0bcaa3b113390c25420ecaa7f113390c7c092903e291d2113)
(br 76
(k 8 17 0x22a7ed42392d9420b2b8e46faec2c063120838aa134a1dcce030882c74363901478915e47f21581f08bb9143f0318d586c67b65488a224fde384952154fd8a0d33844623a3ba5da43f1b07044c71e7a54212088399c4cbc2842436310b978112f2295243088f8fe40cf8a1b07014441f158997e38f24e0294928531f209dc17aa83e2253118e45416145ae63070a906153dc3ff4582dcc0fb11c502a038141a6fd2a85c444c208385f24a298c40d2a87586da26ac6ec310511904fc152701)
(br 106
(k 7 15 0x12806a400cc8cc5e850b89c4b6e3e0e9644e399f4175909f74728d1f0b20d311397908620902ec7109fc7c35dc2142894a451198d44210a147c09964451b2f254308421391989c6a0e88456bb1f4b81671638ac7b772567)
(br 86
(k 8 17 0x1904bd6e888676b0b978c88424360e9f4d20092c2a4337f98c031490a3127beb596e3635a5c16ce7e4185effd128122903ea80e8587cbdcc015284aeb3f01dcdf44f1881c038a53da41f1d0023b1a1703f2352c84908520703e5e213f849a44acf8a00ca263358c80e049ec0e630ff80802360081352151d004bc190f9281ffb8081c4a297d04a09b711b38321d0fe45e0f8bc1f0393c3f904b1a981f11128c4a48479109a50c1fc8d6b319167a24a0f87f63e94aa40e1ff8e884990a834b30693c3fb1fca940412e88b8fa431b0b0501a20bd404243a3b03a01092f0f83e4a05f6eda2326be852410387d0c090f89a43256728c52009c516291d2113)
(br 133
(k 6 12 0xfa3e2f03e4e0e178b8a63f138ccab2b85c4e3e42a940d039543e7e1713978082ce383f508a5dd1422320103227c70085c940fea934da271344f4a3b0b978298f808947e27c51b)
(br 89
(k 8 15 0x151f8ced200cd5ee1f0fd4424010a87fe05a5104561d8443b4280cc32a858ffa417e390651339f9589c240d1087caa270422a058687f0a0a020ee11031182c7701e3a9424070f808425b8ac161269339f8eb582900e021fc71107d0cce05e7fc7e9008ac94420796d6ee388a94716700484744c0f9961fd894d27967a94144e12208564e02038a41fcac8e85214e1aec3e4313b3001050990c7c4e311664147828244e291517)
(br 135
(k 7 13 0x71c12068284a43028ec4f028584a1a111b01c520b139861fd9a43676990010db3c1c529e3441d322f59331dc0a2d876421109478823b2789c538e061f80cf61b8a4c8630114a84250d9a4ec2d8495441010306828191b048049ecc690d8045e25048cc4e2917)
(br 100
(k 8 20 0x3b88456088fc162a90c1611451320767932b2d633138c81590e64fc66277f10848cf058cc11c7191b0422b05a2c82134a1fe644e070d884d3660289c45a2b48840933170844c1b0b8ac1b3f3e81b2f52904160480c321b06c567eaa06cbb2b059786bb88a0b1becb919110982e090882d9c4518e122903211d0dfa0305c7405cc8cc17f8cc0a39c180a516bb77d1658ecd01a9402ac8bf3c5511d649e990b8e82e66422585c0a6bcc8c502a99988808690b9f54410c24654a691b06477510a8e8fa1b01036090af280426270c6120105d4d4a0a02be8fa86b24a03f9089786474d21b63a690525139b6170e954fea533864028c888e63f139550c241d044244e133444e1609c14966943b32ec4a031ba1)
(k 9 23 0x1180c2359138b22c87f68f259b7144e9e0269070fe40110476b2b10038a6662a2c32c70653421208670ca467270904308838271c0ffc1d299671412ee110289c043f91b04d0fe58bda13d23b8041a27004223b14f4aa8217d08827318095b3c19099e44f211d10c460d088195b208e8ed640390954108ac24321511104424fc329b3104322e02c2719b1c6242138acfa19814fa9e0201564760b588cc641e946d2181a7b2280a2bc30161a310edba4d4695cc8afb61b6888da0d96714cc33c56d61711044512380c22ee3669190db14848642eee7d264e61d9320d77050df6df130341c2e3bb1c3632220627e030d2640bba5107e061901a122236170b1d1451acd118ee0e91c5d54fa090478e090712c0a234742f923c5c122a220b28fc70486854cc040394a529895451171d31ccc043269212f1322719834243b1989c32211dc0ff86964121103f6fa33012f0222f68e28a4068ec4ecc0109824523bc70c83bf81a119fc266267025a2b31671ea4035dc047400e38c8122c8fa038a048ec0e260090d52bba8812b23a038042a65934267d5969134262e0fca219298699a227d218d9781204d98122e3e8d80e1ff964049c61a644707c700e3b7947d98542e524a2a86c82690332b074a28b37e5a22a5e0aaa8b3058285e7f4d02645e28ccbc349e2210c65044e120c84c1c1752834d2070d82e144220eea86e28cc24670ce13a2692725a1)))))))))

private theorem closed3_19 : ClosedState 0 238 (0x200000000000000000000000040020004008000004000000000000000001, 0x8f20000011dd249225480000c00000000000000000) :=
(br 141
(k 8 20 0x7645048024514858ea811d8094094c8a761750ac8d68d0aa0d42b5230510d85849143a5e418760581290a47c014c95c568a5d45f0abb205fc454c8bc16291f6d1107e050b118a5f420868c45363c0a18161d6700aa2d341bbe750ad754d0689a17c9ca08442576166bb3fd8ec08591d84eaa110ecda7212817f034bc521f82cb64b02c862962d180d25a98ea74598bfc1a1520844766d1d58a673e8340617522cb18f9081a0085cfea12043a3b429187c0517fc1a7f178b302da2c948883ace0fa1cd8011fa6881ed00868110900b883f40869340c1042c2233f484a0429453bb1)
(br 131
(k 8 15 0x1f0090b468083b37468c88883453d98ddc2f05a6c020a48a069707d2e1977553f076292f046a41d92ea575555682e095297a6c041353629450e88c0b091e3525c3e292de79b40123fc8e3559c508a031f408a4124e0663f1892c7c1211190aa11190497904068886463024f43076414d19954a14086902d908a18283a45134018c93b1439219f8f83e520063f088cb147dfc2386a5c521d2f7d)
(br 76
(k 7 14 0x258557709056390f81f3b2911638230b2caa846291ca0c087f205472115906e22460b0462255154460d1dc5f2b5975282d841cedb1c2b08cdcc61d87d82f14234bb7c9755189f8081caab1ea42fe85d8e2b554fd8a02fe0c212010ab1c8c16430fd8a15972f)
(br 156
(k 7 15 0x150240d2acc1f408211f56815034ab3205856457c966118123058da4d02e94bc629cc3222211be31dd289786d21ad2a835593382c064078e452aac82cfc7c241f07cea037d0a4c5470f802054686a03059bf6044427c28561159118e23f278c43e4b0b67073630be564521ad8a2f9318f909c84f29aeecc0d27a68c43e3317)
(k 9 19 0x750867711ef87b271bd9872219672ccc8439149be62294f6ee06954847c2c6b03e16632aba984ac07c9a333f1b944848b10aa87e7b430302cc2059487cee5509ba27500c0b708ff2e64b1f118a46a552111072150e25303efd42ad642063e5ac87f64121909f8dc0c56111ec672a83e427e162190416c2fe01f3f31208555a35212a844212905101fa9095422da1081beabd2a91c2c059087d0d140290d96730b00d84059ecdf2731b48e0551112f053219f89d423e02914441f9cc7c11452b06b05113f8d60bb98f81fdd2f0b192ecad2a9348422084326101bd84f7f631c59e53199f90a0d2300693cfd8afe42116d2f4423f9b461a5550b2cc660289f655a5ad090166d27264a3368cc1b9168c6756032731c4f8a4220c2e1562b988813fb9e06d6ab15f14fc7c2b308c3df2b93404ac9b4479e068deb44f1d9341f8f8273d5ac62ac25a3621f8dc3d8c47d5ac6b13321005bd1a96424108558ae63e452aab444451988d2feeea3692e1fa50b812195abf9765d8347dbe422300a121f19a5c389b9180ada225e20c8bbe0b89a391ae2839213f1f0df23f5297be8aaad08e6d2981413ec848aaa12b20482e092f08a348cbb5985c5508916b41faa8441a1db14c3be452f977701)))))

private theorem closed3_20 : ClosedState 0 238 (0x200000000000000000001000040020004008000000000000000000000001, 0x8f20000011dd249225480004c00000000000000000) :=
(br 172
(k 9 20 0x440100554ce7e0ec12a5751540ff49fe8d08b08080635210cc0e108ac1a5723442c2025fb635807ec687fa790ab2cd67e6915536c3160830104884fc2a03db730ea0e219d005ca3f3c8018085d443611005545aad0b484250081c425fb6128b55a212a8030a8b47fe251f0bc0455618b144c2219d00c36ad1f8cdb821111588b03f444aa21b70ad7541074d822731fadc03b91f0fc648b33884a345854fc10b596c2aa3b9311ecc23f394c23fb7252912c6a2b6a9ec110ac7c110103822214b7301c08de806f6512d823ea12459e4522502ab25f36095ec979618c2219156b095065489506b20217050342a2a434429d5920c469580b542bea2907fc5115b599a367ea610a4d7511188e9290c76cbc615520ab40d0ac62419b0b8380e18aec9a0b9497928640b904f175db007cc2a966ceb5a2d0b4eadb4d85c325e024606636d5a670abb6ad2fc9fec47363107792945d9b5aef23f25cd8622141a330fed041d5adf2a8489b5ba776d763eea188aa310f83942df10a1a07310c494f11f568489b3b1547c1a365e1f8c81213c1de40252c46350ab087c07057512c0a612f0c8b82223068823e15a2947f81a66121f2f2d0b)
(br 107
(k 7 14 0x268340c9ae4d291f56ac8a6350f8250c94ac99e1429072c71f3393db40bec36da993f309984a0f8a43632148b59e844102d9952907a58ee11082cce3e1ae2c6b41db80ba9ae9926413d70d035321f508440a9a0fa84320726c29960d01985321b332f)
(br 152
(k 8 14 0x17817516b1d5a3aa2c0c323101cea6920412b27201d55be8d18a948b08ab3590d2b5345aea03a04cc2306803169d5644662552f01ab207198b80932550042639169783963828fccc2a992690ba98280353518c45301b89f802338c43217c71c954bc2d018247226b23e0b42a7e0514c4c31b31a426550ba683f0299ce4d217332918c6e56b6b0c1c4070cfc1f52934053345301388c4fcc29d5907ca5d4151a8a45c1c8243eb236b0ca41a8dc22b29975334f)
(k 9 20 0x2e5020ae045e291dcd8540a5720b2b018aa0c54a2c2c567e3e144774a4b30c7b6109ac82ada021fa2c8b3c93c2c6b22b94c20212ca60209148986109808fc0e8c4b3586c0ccea3e9b0082896152389aae2b8501fb9e6fd01b1abd8ad15aa0d80cd64b04c367317af66b318282a1bd52cd379e6fd6d0b009990981407e80a149aea23614c303aa8c66c8b55af4a64dc0826e23912cc6d65e46278b403d6b0e15be2abb42d814d0fa643ca045aea66214ab021f9b10266320ac4a350dfadac385239ba191287c0509c6a04051b4d0bfe311c999794826cd2f46acd7b04c6aa66335ac80ff4bd2ac5ba894e4050d80b3633810824f6d119541c2a859b7023e469345a85198348ead0393c02ba8f825640c223812d1c826148104a681216c08e4cca4330983e40a6c3616da1ac1a129b232045ab22912978460b0d89e4d0d854a41b5919a112c6e8d0588c0d0daac6e1bbd8d44f11b5b088a6b3182856350e4155311829cd649b11482460d0d898b8881f156a82d07e46d02aaedc1f4d94b5a0cac2e5ac0a236a95854c44a0b04cc23592cbfef6308140687fc4d8a760587c2a371360d198542cff60542c3e0ff6050b3f130c5acb930814adc475389ac25b70445a254d823423b2919e6a3f0b4f67))))

private theorem closed3_21 : ClosedState 0 238 (0x200000000000000000000000040020004008000001000000000000000001, 0x8f30000011dd249225480004c00000000000000000) :=
(br 76
(k 8 16 0x5a28f9e42b0a9840462118a462071305aa94fd81caa1443e9a570281c2308c2c5332768fe0b070ac16aada54a08486ae50282b06904967ed731838b2975522d8405dc33076f2c239d64160284db4ffe1d92cdaaa118ecd41ffc6a4d1d848546d08f14c20b850b9542313010ff24fd9b60b011f11014136d3089d0c1ee2c2c2a2b034761527826feda276702d431542e2226154c222431b81)
(br 134
(k 5 9 0x362690c2e5a130b49e410184c15018451799c7cb4f2160f63f2d1f7721)
(br 172
(k 9 20 0xe501908f8452ab1de6db1f18ce27b0aa0d15484e3b63e1670acc0e285ae143ffaf4cc3d82cffee6e502c8ac20f91b0a33356f885014c3ceede936c8bbe5e2696452aa221145ec27331a3455038f958432c81c7c4fb1677c2c8f81cffe2181c458f81c660ae53cde83e74a68154adf294ccbce9038be14c49903ec0c5d2b2431f3f2a984c5308ffe110387caa16fe1231516222130d32162cc1a4d7a85d68c41d97fa163115ba4bc38b3834d12f0a4448231850f66b398590c473592c6a25dd8ce172f21144961f92c84861145348f968534b9cc175207fa03088d505be7f1680e622598d1a3e0f8f64328985d2220f9880e11219981f0b46984a2065e12360bc63be092b81c2b2898cae73112a8a263034f607388cc16f9a2edd8421039b607a50d55c2bbcdb67f22efa99f82ae91774aa60ab20d4625103614fc42a88fc6af602c6918557b46ab5be2ec1c2aef81e94fde64513c1a1720e88994f42968614ca7a171477cb6c4d4290a67ee072f9701)
(br 136
(k 8 16 0x138c2630ec1c3eb297259b41c82447163893fc391abac571f591cc4e2d451345a1618954720911872070b14bb61fdaec724fd02c2ec71c83e5e529cc1f148b61cf08fb4d5982d13ec2577e655164133da995514237f1165c2d134e1d758849540e1605a0de63502c3fb28acc1a352d8dad0cd2980f14c71683e122fb1fcc5640763cb81f5698566cc2f026642c0b1733210fc0854cfc3f15b586f2e3eb500e6e1194caa210d9f8428e158281a2113450460e0c4b60a174c8f9331b06fa13dc5067b0d4f51a87fc24591a9b52eaa4b8530a964afbee6114e2462b1336deee73db097ab47b1ec2ce208c166d73c50ec4c1c2b01ffe89542d06e6132c8f87b092287cc62287d7f6ad01c9e5634412b20b330511)
(k 9 16 0x565a7f43458062b05e4f16bc9885616858fc4e3102c622b797f2088b388583096c26e2430b41bcb388a791faa8482709ce10a95cffe6212070fe2c81cffedb314ba050419834e21f90ca26b208dc0c6a129e144168bfdc205ad1c954245e374b6150722a5b3ff954240a812901c66cf170dd4a571cb877c2c84358ad14fe73097162f3c8843703917c59b95c21df73c507fa3f935e48a291be167f551c4d45ec21c8ac6b152f24b73c50768a711c48a526b0ecbd8614570686e9a179bf70a4283fb29068bc27948345ef342339041a173305092e405a6948ec42413f89a790eca48a211b476429fc9a527ff0df0af49daa8563b7a62c456def9782f3cc5b7e842410a04ec1c4c1c43fde754876aa389a8bc246c446713954861cd8e9700df417522c82c24d2434087e0b14a5c37da2edc4685e050c2f158dc44b51405199cc4309ab23302819c71caa019380d14aca953263b7c17b692c7fe35cd08a152ecbcfc6b9e6d89cccb4668199caad2420bc16ba54c815482c1476228b3ea282a2a81844677121131f)))))

private theorem closed3_22 : ClosedState 0 238 (0x200000000000000000200000040020004008000000000000000000000001, 0x8f70000011dd24922548001dc00000000000000000) :=
(br 107
(k 5 12 0x83eb028fd2e3611191084226229685e33b484c2d6125)
(br 141
(k 7 12 0x2d0943128ec10c2c4bd606a99084b21710f28b0905402420a88494e41e50286010d83204065518824428b008f8014287c1fd114ac83e7682cec853f87db4bc03a05b43f42068b8881a110340b2ff8a82225710864a211f67)
(k 9 21 0x3baec82128b20521338f80a81494848619019c83e1a88863450a9289f5a109fc3f160f8fc6410989661f339a4949c6701c7233b1c4a7e61016592990844cf8b96c312c6ee921986cccc27842613f99888e5114377cfe613141910a990cc26627884824e4a1c9fc661999c864e62f23c99c3c9842a1f433159c9402b9679358c829ccc223420cd86161dcfe6162e59281a3f90d440b39164ccc40d01a1fc5cb359fc1992c5f22961112f092ac0b1b81984cd01fa09ad0f8cdcb3ac5ff07c2aa78a138e435288ecfe83074088ab51fab590147e658365c120b32c121f628127302d5ac9983f8e4cd763faef2c5331c52a979844187c9c72055641b9e03a04135ad6420a7560ab08b297c5390b29707ad1641b8e42cb38a973097888068ffc32b20cbf81186854e905cb18dac631098444bc369f9ac15088c63f59531198add97ad022351faca5d55dc04a33b984150288c524a12c6a9e30a84343fc99e0b4f068280aa100e4a4e6612034bc0e53d644663868289c270442cee666101170663e811784e6117025022f06e6209138f85d640d4c96c52429e4090a80406664b610151f049081202e6220580c224090242353c894124e128cc424b61094fd0c19868456a044bcd21235042a2115d8d4d24a04ac23f091aa18bb4c9781217a11f770221272928ed06848592e3e1fecd6e2ce5a13c7616293f8d1011fac85c839720cc4398fe5c194f169050c0bc0824308387d06451b808450b9c4dde401b507c29049d802e20a0a4b276d5218c889ce1d9782f0cc7fe0e05014187c3b018c832713f771b)))

private theorem closed3_23 : ClosedState 0 238 (0x200000000000000000000000040020004008000000000000000000000001, 0xaf70000011dd24922548001dc00000000000000000) :=
(br 169
(k 9 16 0x476b03a043e451ccc27f1f848150b3188c763f1311412190043e29048fd646c3712c240222a0c689b8bcc6021b00412161488c941427bc8fe256f978120701610292c8bc6a122503f625816118968090b1283b18cad421255231fc0c4c441f28cc4122d09986a3553359ead0140e2933ecc40320c8e4e11ab87cc605405063b268263e7e12568cac80fe78225a62192f31c59ac89d560b316c95a3f0c4a41627090241a616889d66112d3305259769b83e091c82812008260c25348a4139614b58523e7e14b080487cfc4eb2112d4f2107c4a54894424112ca20a730912e09513f9555a210125cb33525b3446c61084a21cb3587c03c18bc03cb88c124bcb35809f86b1ade43e152f1f8842c630584b5498d5a1201610f8fc28848bc3e425a0c8040c859782552b1c642518834bc020ae533c0a5900ba9250086434aa833f1b770816125398b2120b42a1f128442c4c1096424469709b58b2326967)
(br 172
(k 9 20 0x25c64fe2125c5cc20a42fe9fd64661f211b635ef95f2e9053097842a920b9811a907ec6112f48c2fe4179090225b94b089610c2584e65e318c83e4309572b7018c828d81859651112f568c64b2105ec2861210b9496431f2d0150a170684a053998d2e5e0298eb40711bf808cb21509ac4a5088e513308e165e28a2c946a0a32f108a54516357904262108f80666e66706628978a4162145bc821510faa5cfd714d50340c5733e2e585218a887c5311d499c03216b090c80d29ac81fb07e44711a5d44960690864bc0bec1aa2cb2781a472306d4f13d72d65720a8a98320348eb38ee5970a7be2bb965c466a0e298dab21fe92c420955010052e3103f6034b97804979292c163e0fb54a23255003a787f3419d5cb1ac78324512b18d9f803459fc7c8218c3e42a9091fc5236288087f59208fe792085606084fe1f3120fae28b26121e58c60d1b0534bfaa641a4107013f83)
(br 173
(k 8 17 0x1623064ac2a97036aa04908b44116949966143066422a098241304866dc6a1b21a98cb4310cb99cfc250d84c0caa446224310484242a8c43206154b9fc184a40834622614c432517188d864852a9a44b9cc5c8552110568634af421a9530fe5f1c7c06623d9810d3e8a43f909897a7318c29680db7d16f12f208543e290b0c8940da9854062b0fec2d15bca18820b0bec842406e0c222b43036862b054b88c6a63eb45)
(br 170
(k 8 16 0x3128c9a42614c1d6a8b01017073f8084df443073191f208110d0280c6255811b00a0e1f13808531f06adc4643134503ec54534a2cf241009f8fe30846451911528a208a280c7e862988c18b59850c7ef21b808483f0934b387e568047e0e810049c0101c720921964dc5c7f068630c848c67f149b88a0d149fac81200824526e2e9e002b2e62780c9c266780c147f14602091280c9c5213452e546010686b6684c0d461c95c041ab2973f1f0a637188086400c6f8a430d6189cb61bb0800868a4a27ef212004a6d937288b99c15633321)
(br 143
(k 7 17 0xefd0880d215307f463b71580a610485a610687c02051840a2b23015b4bc0fc83fe523645a160d11819815314c5215ab2100a222108446291755450cd03278cc0a8b0685446427e298dc0b0242e29a3034cc1fcc29908644f0a844328a3f431ad6a1967)
(br 89
(k 7 16 0x59010c822210902b762e1b476590b88c280c81b586a11044b4126e1ea35090c90954d217510090315b58110485dacdc23bd13094560b634508a1212fea0d2a9a42607ce1511aac848654c8b019540084864a21ad6427e0d90ca9a283e0d3f5903f98120a89c560f8997a1711844a25a4d34a28a6513f4312ed62567)
(k 9 22 0x429789c11008024e3208ef2a63b798a643191384811218482202462045622431444e0b848ac32160a690ec9e1501446028b610da1ff04622208c4121aa60058d1e761ff53c59064625e0b15210640a976701600c1fd2886a1849f40a98484d21b21a780d978549402623d40124f0ffa84c056400fa82b18192a8c58c0113c9034551351212183fa0a4bc5e8fe2992430febe992b71b13c1673d860d2142af400908345a5504a5c5f7ea1b35530640698c7ca216a3cc44d068540d319546202188b53d640183f20d1f73864bc84015b83e2907fc85f5ac2135a5c5619673f00501535e86c1b63064fc158f805ac068081c4c6b18aa669239cc5a01513089e196308e026e0f8c40e2907cb4fc1b318022e6925eb05c262d5b8cd4f070a40e1fc81516858acbc6a122edfc0a3f158c806238d4a212a1410940ea300a3f25209a40903158c8fa184e7f066291f2d11c0a17f4128828b0fd18b47fe4e03d6ac80d531b998a41612049f4138f91c1a99198a6028f0701c0a526213452632d2f0091f03188c8f73f8cc7c4ba982c4a0e67a742d0b0a978c2522e420171c5a2907ca2070bcb46a13170c80d0bfc6a4d028429712968ac0d131705c650e042b05666231e4363506a3cdd8414c35ea5b47a88ac14511b88c3b15b082b5da8b6415ac0f804425118da8158496e625e0fcb581509038c44a0110c7ef44c4413808a43e00bf86b020281f0511899a48503aecfe022e0fcda3e430c25e291103bc342814da5e0bcc858481565fb2756ac8bc2e0204858022231215545)))))))

private theorem closed3_24 : ClosedState 0 238 (0x200000000000000000000000040020004008000000000000000000000001, 0x8f70000011dd24922548000dc00000000000000000) :=
(br 76
(k 9 18 0xd7048fc1b92cc6291f2882c0d0ac0a281f45830f6028b61004a283130553f02d48b51669148161b4760b0701f2aac714bf87e2305a640d0a81447420aa567e156d1897848233f849a40d4fc0a22e581f4b94cfc0a366905d4ad405d4b0839281fd2a87b398395427838ed7655299f86255631047bb761590cf9034820ea235230a24541838d70a5506c337b31b08a26bc59701770e55ded8aa0d4b8dc0851411598c0ccd4aac2fe8b1424602b69788a8b0b0935d02058282acb9b8a21b1981416f6c21ce5cee2b02984029ffc6a13061048c417f068b809060b1845e0b790ac16118a51e6d1dc09023e8a0da6e7b05834dfa552c8462e02260d82404a0a0414c214dec46631306ca90d8298463132f25112d4620504ca46b1680d6135bf848f6028b42a62850140a9282c56262905554118545811a43681102390d0a9443e7e28d140b0dad4944c2d02665764d612f430564f1b92c5e165902d0c1f88c2cd2150898c6e7b3b1aa7b08859a506da059889c055ec7b55b8aa42426692567)
(br 165
closed3_22
closed3_23))

private theorem closed3 : ClosedState 0 238 (0x200000000000000000000000040020004008000000000000000000000001, 0x11dd249201000000000000000000000000) :=
(br 167
(br 107
(k 8 17 0x179542e5b904a68a1745d310b838b4524a19174429742d2e98b4dd40e550130c9429190335432530565e75054d05c1b294386300c2c8232d35d01cda622d14c560cb1aacda052cc1c531581c07028bba80998531684cdeca0141f6c30300a2e311f80a0fb06586d36d1380639168723b42660ac061362856332903ed65870a00b54751bc530100219698cce7a4ea651695b6976cc018d874023f0c602130d82a68f85a1727e43e631749a031370c3e43b2442c60a0650bae2fe836750b81c1f609cb58ccc19e08c6a60bb0dbd66ca7a1748e4d044c23a1cc265a4d2b4ccbaea023089d823d0e586ba55070422900b984c250991a559f00b78029a1d1f91)
(br 163
closed3_0
(br 161
closed3_1
(br 101
(k 9 18 0x4482310165b1581955e403d1c6a12b52f4b60b1101e2b035a8280826614082c41052ac62aa43045020b21d1a28112a9783fd088fcaaea7903c820a3098d62136bc1e31550561e4105017705ff0b1889c3f2b6702c05751ce1639c2c0241cd17a552b6199c3c43b502d9a0118904da8b033e03c14aa00984aa3f151d09aaa6703cae0043c82560a052221d0b00cba410a805dc2b33806410a88c580f158299c233ee62590c825d339f8c80f0513554432e8b4aaea12c2c54841104cce1136c2b3c7e2103c9a3c84c00d5c195829286a050dc6a220b06ac6ab0ac0fb3098c0577d50cd1c2455238d4224591c6a11b766a295605b36067c0f1a934171171928c303078520fcd21eb04e09415d8b4522584a271096804620cae8250ec0a083a19109547e04829af542c19a159c61b19ec82037a99c140379b083a9b68984521913825544b2089cc3338283a0925aa858783109044d631008c8ea83188ea55010cbb8021930bced411454f8623a0286c023f25af3d)
(br 157
closed3_2
(br 137
(k 8 17 0x4a121906f96b81f25391d07407d8a67c0f11591d50a23328b80911078e403d3f261231c8ea6d081f2043e0a611dbb0e63367934240917a6c1e191daf16d3e3f0c87e0916b9802b0cffed71f8b4772c04ebbd4c60e87f4576581f39648e8cd1d9fd9c507b611d374da05090241d0f98ec8781d2505ff25b7653b01b8a8c84958624308d9a4308c441204989ffc0788c4407dcfa6808a2dab3e08bb878b4adac4083ce462888c552122dcf8640742213ea08c5b864711d343c6118b287fc088fc62126b031a3098b41a7c2d812b7928c233098cca4a5a9ee7c3e26054322d0f8e847718441605335cc24168548c6a051d0f0c21d61928136eca1fc4a12071c23b024ff67c3e261bed9a3908e1e6566848fcb63b89c2f638ac22125b409697462137971)
(br 135
(k 8 13 0x4210809380b40b4c42c6510503e2e12002820a3a0243a21051686c4440864140e028447c3b80ae8b5c43f3d824224335414270295c0123c9c0aca3e2191cb4ab23a3c42ba0611d5601f458cae85154e3464286d2c3194c4685288092c5c9c18d660ee2030c6d9018483b0aee8d0e3b29b5680d540300ab857f80f2f9199045a1163176102128808258c460dea830ce502c651010010ed98b8f8016305a0a9800b18bfa2fb1a2021d11e187223094ffeb2e203050f)
(br 149
(k 9 22 0xe110242a16f30f80b8c0321086d401828e8060ab2c1e1709824060a21089284659128fc31a6c521973112a80a4d3187f479a0c4a020082c7311092b0ac164d2bfd9a7b038b1847623094462623cec56330183ec0b98c25021f20c65cc18416762b0c47e2b3da3c2e4a20c9c7e3e4d9ec2e8a0208c4a312b318ec24476185c1226030705b4784cffeaff02d3446172123cb602276c68f0fe80c232b00c5b3b4d0165b158485d155447c28f107f4b60232091585c0f18c462e0315a682f582e2b0ac943b025361f01808128a2523c560a04a3c2e422d0b218072a9b46b09e09642e022db7a31c283af1088c1f154d65615ab848b5961d0dfe57f85a118b2230ab155fe3f012283b08808c82e5b09eb0aff090f9ac0c3afd4fc2e0b3583c0f550895b982a1580dac5bcb18c0a9d80ebc462b2a8085c478183faeb15878851121968758401018941ddb8242e5f90eb5e0a8485c2b0f018c64d018e9881e03210ac2a6323057701ec5c309876775197466b2cf0aa43270fe87ff07f4016889f0d9eafb04416272c84c1fd2184b730589c2aaa054d0440a1304c5f6047345d6c57f854ed42eeb3c05e2b8a122d01e8842abff140a0326bb8ee78a583b57db18543c2eae0969fd170795a98022287d0201132581e0789864962fe91fca0e0ec960313728c4ba0b3b864844ff8024e1887c1e26118eaa81237f83cc3bd1b50a25a170c0670ab89b94140588d0221630e9cabd1339482f3519df2d6ec2135861eb7ab71)
(br 119
(k 9 22 0x614f82c0e898ae34ee1711a611315874610eacbb41fe8050a151ad8bc28feba83a309c4566e15858c2c6152f0904c6e310c65e15458492864234744c56634297a3731b081317698c50aeb0207fa3b2f308c6136b0d31d05979740438b54da3b3731c08092f408cb98029f0886e119b0b88e2b0e88a1d00898dcec37358a618e6d0a3712b08883701359c874bd130f08a370980ae8389a113582baaab368049aecd8617c1164720bec8d699df0c62dd05e2a2e591d06412d61ec64f914c22289536ab152685dac85fec31862e07dabfeac3cac05c5685bd04a089803aa44a9b2b098098c52ba0a27c6e633b65bad0614c19408581ff25150022a6e13057b0ba56214549a1d0997414fc6b07894ba152d98c3201d45091c9acec1e5d07e301cf618ba8120f00b0cb7b2082ea11d91d91c05184444ac62a3f08e0f17598ec26c31ff586e2e8547713904158c150dc2627b3f518c632d00eca9862044246215631f84c310085635c418aec5eea2b809d3130c8887e130fc6fa63a2389cb613174d210422a00f613b110917671188a8e81d8b4d9df60887f41d0c2220b0f3ff9c53e6e049f8ea453c958e10910a7c4d544518a0cba0b894029844472122a4743)
(br 147
(k 8 16 0x3985816ee418fe651f01fa103e8c091c11619f02c8e61019088d9f12a041c23f9264a3ed67d46649281898030a92c441508873d9193b8f82a8e0c4062a420145cb247330902d461540844e71283e2112ec84842260643e7373959ec368140c4c2b3e72519025d451b8073e2100c318b95c142679a35062b5a9ddcc19e584c84254c0c818ba4d131ac8e12f21287211ccc6a82c5e4e13531731e5812611ac4c44e30249c220889604ee09f2e68d1f88a3f139f108f9684e250781f259049c2665171b)
closed3_3))))))))))
(br 161
(br 163
closed3_4
(br 101
(k 8 18 0x223b8153e0293c45c74220aac7e831a81fe90a2255032846a7a1f87fa3d0b20c82112b750eb42852f06a222b1280642d097a943c242508805c13e86622520444a060f414a402a16852e5e1e12e2ba13f5d08e86114119044088182c2411252107eeef33e98202954bd4a4280dd4359b02235d901a6c7f6f2021c61d3f5595906550e8846a008640fb7d030d764a110ae8821fd93cf72407818fc4e0ac9efa05079286a0f00414665e0f4066c4f168fc419b1a975d4e45d0c8069700574fc13f4cad50305003061d4f0046b571a1cb5c8e971ec4512cb804665a0d907eb54148e069710dae6d8533878822933b840a02878066c10c0666972fc8fd565606e0aab1a878822d1aa181e05333d81)
(br 91
closed3_5
(br 157
closed3_6
(br 147
(k 8 19 0x209842605032820ca1fa131f8ff5865909e7647e614f28cd61339832555189594d575a0c6592a068c25519e574fc70e38e65e06ae9923f128f998511f0457351c19f828d40c0711824fa2786b0fea097464ea0fc3fa831f07e051187f4bc230283e4183812b0094099b080ce611974646a01704a0dac653c1a50ba8bc39810ae6c159141a32ba1593c7c19068ac6a666abac6a060a220883e0ff4f2125d0d9f8120480c7e254f0684a9b2f1081a211446a063f1f1582bb8e61304c5a2109e4e130700e212700c4c7f1c1f08c4d74056668f29256120c8abd1189451914bff15c2bad3c062281f6030d05104111182984559871c26052b1ac560503819f)
(br 87
closed3_7
closed3_8))))))
(br 163
(br 107
(k 8 16 0xc1fb7fd6a3305c165ec728d3ab55cb5882036919552289087e2b789451ad625c7b164310b484d140ccda4e297310cb60b1304c068d6e975a4130e575bac9194268a098b4ced67f3e3e0be5be4d1687a7e328444c3f09a5c133fa5fddd4174725633316185c1a55070ba17de585c5117f9e203559760c6d6b0847a7e131f07d666b439945d2d0f43e063289da8080d0341caa8d015091452c20f6ca2d189f87ea96497862098ba28a27a02b3f08a7bc84c168fccdec2f0e158c42e0209b09297a3f2a8c4260d11cda996090ff332f04426310fcc33e01070cb96034f40667099f8f87a09984bc0e794f85b0e01251d)
(br 101
(k 8 14 0x188628d25a18134b19852555cb997a2d3f670c2e613110b4aa33b8c5a33986143c3385cb4aa030b1e81e823a02e5a152aa1904972184c447a8a26d522a2bca12fa9110b416c5ba8bc1e2d62c2d9c861a852ce0193d0c3f3387e9e33978c42c13b3a14561e412abc8489718874dfeeb428ab15428c41eee3d02e2b2dc2bad3635056e6ea319e84c440417d9e42214904860b752a89705985d404cd1489c1d458113c7a9708277752a8058daec33f2101e330a84a04651304c447e1f8663f2f52a2d02018525)
(br 157
(k 9 18 0x22c8b729cc7e4314b48228d4d87d16a907c7f07fc3e2f072a43486ee4685114ebea4bfe51b0c1a6321d5a284861390ccb69a0fad52e2b264cc8aea0b87c1f1d95aa85197058ec392882416138b999e66b2b0d30cca170341751024e4cc1c4d82c342202c3476af6183d680833173181ad611468c4291cb48aa1f1383582139984816c134876694b99a741c5b1c98d92023b8245202c04d20f5a4201a971714884628a0681c399ad1a1a632a80f5b2e2b018105cad349ca843f95a8a429849a44e173d8023f0b0d218c2224a5ea75ca5b22b247e1c9340e6a8848a9d730721a8b326a4fedc408b8fc5a62a582e5bd52740e2d04805142c185d502551f908762f4083948b661398fc0e03d0a2ebc742521f22b42805ca222a422e9009dc250231a755a421d550a26089c2e56a350d48740b289082e5e07586041c049a4d706d55592ca93f8c24281128046a1dd9094d30f90127b33358d43527e5ba17fa376714090e8042ff35aac96561a1e349ac0d394689a0f2dc1e0586885cc4d3f1d137160d4978a1e21138108a4e4ed5f6e149341e2b22e86e4397156b16519085848c3069c934091c834424e4a0782d2e6482c845e0e3589d2e258167)
(br 147
(k 8 16 0x1ccc20193cf230ae8065d396900c8e131386b410584f5a3118406664202cb4ee311dc0b13138c4564f11b5bc85a034fc261179278540b2111f621271a50514245ca741204a7f4025d59452773f35da60b0185e0934854baea1383ca5cc65274520f04b851f76a42131a428c56d7e6032700c2a4b518acce691300c3933884b466160acce260996856c9258b4e4fe7cd74e8b42d6314ad439e493cee8d234b4c73e235a4126fb01f939cf89a28f816bc9797407fde44c131e6122d7910a2984339144cc33e4a66a8c6c8bf88d6f205c562706616481fb5a95572798d0177305ca4b48467059847e79250bc52412382e2b8d05a129388d750881c7e855a2b134581)
closed3_9))))
(br 94
closed3_10
(br 162
closed3_11
(br 101
closed3_12
(br 160
closed3_13
(br 98
closed3_14
(br 91
(br 141
(k 7 15 0x1bf2e2150ff4030d8ddee04031b8388a0c8d0eca6f6233897a15c69c4f7060205f27fb568e4520a816170525871d31c808e20b2099c23463e044063e017f02c1f2c985da290183f4408e8a43fa60e88c522e5e3882c2255044022e6701839085325a342d0c7b088148ab395db22b7598c8ca6030d82283430a68f7b1725)
closed3_15)
(br 157
closed3_16
(br 71
closed3_17
(br 70
(br 134
(k 7 13 0x191cc742785c84b4251b03632211685ca4074945697170a71c5a055ec7e4bb5b39783a67158985acb0982c3a12e2e8aa50982c3b76030dba83a805828eb389c2716431f9b025193e8d84cce9b07)
(br 72
(k 9 22 0x104d2088e452072a8229192c44722d2acc81a1c8bc44aada411382241430148a8b25854453ca183b451faa8b4430696ce452a6b7c57992fe901c268e4ef14ab9e02db4c51599ee96d7713b385a3962908484515fb824cf348d2825b3183873070552e030e43ff6b0352e17c5cf211389647039b46a3f3a5dd542d2a93c051881339852a83be82b46de8d4319583934091581cbd9e5511010a5771087f61b4c9645b068289c244c96436a5c502811c50346c0e5e27010b9980ff88a94420178bf722908f1f7773ddbe225e0b95d324f06acd541318b5c2a1b95c844f6718a050b22cbfd18b1dbe22159b59cbc11188d56e2f1083fb338344235f735496670b3907ffb7cec4d542467f829310ffa16ee278c4aa36693dc474c8349f672628cc0a59528e40b6d96c3482020849682010c4ce1a260e3a2a516050b955dc458e84df41d8eb390c109546b5118efeb2430932c292121968092a9090c4c36063388466618bd32092d04c136646b3c4233170d8598ee5138731385d14b4372e14cd568a282cfe12548844c23a28d8882e4c81fa3fdb1c125b0759eda0b999085961cc85c264c82be8732d9142605530161444047c0707c0a3140a12788e82c0584bc838361d03aabb8160714876691384a5d9c33138b4568633852df2288b16a92a8498e3e221f96cc61d0a69703bbaa86fd0a9dc2ec5098884e3f0b019b)
closed3_18))
(br 74
closed3_19
(br 156
closed3_20
(br 72
closed3_21
(br 158
(k 9 20 0x9409446a26c5e971d824d456470554404c326a6423133985caa099cc139b0905caa0982736172aa2c08a93d859640db50162b034b38a12817300c010b134b9784b2287626125204805023240881ab018da6fd0b82e6c2b27d08129b136b215858a856013548a2a314d02434bc17848c5be9b40948288822b502c1116b685a35d57902fe10d8281a732386d2e4f1a859a4640b144225a19810d60579314300c2e009bf52e29096451b3f0ec962b0edcc2619110060b158c92c7e13408450c5d8e73c152b1493600a994217590650252222cd0a690d8c8c4568143051f13d2e690b47e97010d6c9009be4df5b90cfc0890c660c19008021697a91f7d3380507ec8e1f83f7525e8b08e08954ec1121988b4bde42891d652e2d0367e5e4d8bc7eaa110aab79b178280855a94580bcfc0ab9c72a826a4d28b451f7701304439cf00d986211009ea729ab20d09d54f3059660d2dad09408050ae385a05099c82d6b0284c169705a531daac5217d82ff67db592f349c7c0d09627094f4b8529a1487da205cf170e63e0109ab40be55a55010ffc52ee172f21)
(br 75
(k 9 18 0xee169dc0616049a50c1c848a4d2049a51e860842a392a90c242c027e0c604d2190b20b3e9f89c045f605fe6900d0caa02c52c33f7280ddcdf110900c72430896a041f8b4730dc079ab22302534843184223513f770340efa11016b13c730109402fa1686a4b0d13d2f364d09e1a6333430664d51418470b2890d4a630a49e071906412412693c5a024366c524a394e32e027eee17a04446c039c80576ed0240303a0c660d01c1a0b169a862aa420c824318345a8a1525433e93d980d599352c2ff1981c5c0b368c47e0f2231f85a190457318f22f23110905c1a00c2212174d210340fd88472513e9f822463e96822824a1f93446108dc7e7d06ac80c0403fa168b1500442e2962a404520182c6ff06816bb55213ac0481d3616297b319c444ec4c3f045ac2e3887ef2089089a0d1d92899a52e4f67)
closed3_24)))))))))))))))))

private theorem closed4_0 : ClosedState 0 238 (0x200000000000000000010100040020004040000000000000000000000001, 0x400011dd249209000000000000000000000000) :=
(br 172
(k 6 13 0x70fb4c218181e0096cee4403008a94c46ab0b60ed3009248ba3de038ffa0f8b603a322a1ca4a51ff804143d2d8922a8700ba8962937fc398380a1c731f3f)
(k 9 19 0xcf41f92d854034e8690fc80706fa4ee19389ec11d8547107b84469d95274b60b34e181fdd29cc441495146b95fdb849f2733f2fcd2ab44b84860b0064f91ddc898e9390993492c33a9e604152d80c6f34d590c9d2fc9f20105fe9a369c8fe9207e0e888e1715c1e1701006473b0785caf124b0031c81f79e760f712d886010782df44c6f09a540be74cb6033906f16ceccba62f9010760f3903e4a4ea69007049c2905415130305276155b04c762db690c2fddf9963bb52ff9d72162780cb6698b730ab594b8558c7d1c8349a57004d276da04c056c7d09854db749a496da5b2934c762706a39f93abb1d2899509b6c748ffb4b3a52391380b0ffcaf52290bf6e7dbc1051f09cab325a437eca8711b81aaf447d0b93972835189f201058982695518044f93f09c6e130086fd0b730ecb6231cdf5bd24098014ee4bea3c653f8ff276ea0547bde13b45cc0b6a0df727360f4d48fa4716db692574e9fefc7c05054fb069d05a8c5fc89dcc9513f42e271126fb1359256fc4793e40a3ea3da4e913b987d02a77251ede3e1244e04a40a994de92328fc0a9d138977e27c863026929874503f821fc9d4495d8721f6a2d8fcd2130e4ea2fdac73c5bb513c1e5b1181e23b916ed49fefe1181ede1300c08b159c7a042e1ff5521e3e92a0179295671e8108d2a2f9ea30009dada05b56227a0414e4893c9bdc77e161f83c266916c263fe75a839271f8b66d26bb414c5825217f4b63a8bfa17c9a4b6051f0fc2c594940ce82611f2bf13e5d404098042d024a918a41f09a55bdcc37a54ca59299d92cfa05694507))

private theorem closed4_1 : ClosedState 0 238 (0x200000000000000000010000040020004040000000000000000000000001, 0x1400011dd249309000000000000000000000000) :=
(br 156
(k 9 19 0x2cf09825917d91c69439f807c8fed7e4d21c0b13be08c9e2e118fa0d4f0549e633e8de741471439a4fe84895282c268ff54adf4f04c76ae1f8c8089e03248166fe115c93beea0189fe018626e535c829cc1b8ef6cfb4e06414fcea07d37e828fc64ea00f17d9b564ca0adf1ded82619d7230198923064460f4b096d67e7692cdc4f1d88c260f0357079509253c750083d5c27124d08cae0139d2c262e16003db050ec067a933a0e2993ada036791c3683c5c150b83d1f44005642fa64b1305c01054162e9e1301b989f4e13c0eb24d0684eb4d94ed1c267e2873cb20f3781c0dd2a7dd12cd08fadd429c46e3bc14f13c0d26ee9837e5286576a15903053bce7134e9a41f8084e9d2a0b84c3c1934bc4160aae3e13f60a4d698dd05098180f029d79c2c6f0540c260b09eda0593c14fc046d828da7e0e00adbd227b4e84150787e4f90bd29d409f20adfdb079d003db0509f2963b239b06462374888c248c43e8f151e8b81c02b56ca6b055351f2a11e184f95086e22fa08e567432a147782310063fc88f04621e64ae5a41d364e80b0449f26da3f4d20f9a50c9247c14893a85c962ac55464b164147c4c95459a542c11889b13e4d34ae75f8f81c1feca60b118c40325afcceda0cedcaa1cbd9b05099f9481f009f84c0a05d64de03a6cb20a0f1fa79de6db5c1c3ff2307bdea71f80c26045468fd28c0c3fb0c8088f4c7538a3d466fe8bf71c49bc9b0be5c7e23e49118962789e0a4b23070b02676052488ceaae1fe40e6781c8303c1cc42a1f0502e051f130ec4615294323e7e5285f2db9b2939)
(br 84
(k 9 19 0x4e2fd8284f61a74126947f60711608c415ac228f6c411a193e4e1389351e2681d3a64efa3c763881cffb4ac10510c963fd293ca8234ea944f995171f403c44629e0361828ab6d0184d33d2a7414972a294624ebf019e26e9d6f8709f2a078ecf50e5b2550ec12700c435583e55862741a741e90ddf2b820ad23fb0c3c5152449a5106e10fcb9c4f70b9fa49f200bbf824969950142749f32a6949873f16c0b0ec1e624e44b4c3b710dfa48907a0c74b3d0e9e3bdf310513cfe7d1da1cfc3f69391be3d2dbe83c0f1d8a89565136d6e36d0e56c8a37b050c9c034e8595284edd4e9fe4af92219fec0fe80ce40b01b887fb63324b2c36ea6ca803714e8dc8ade2f49643c91fec72d23793a0f1c818441fa0a1d89e3b2589fada57268e2ab06524c69d0510ca55e8e414b6d27e0a9342b934ef6c0fe8ec72490505b3b4795d139eea15c158c8523d139e0fe31f41e5717131f)
(br 164
(k 9 18 0x490fd6217af2b96f344b3c4dce21304dd476054d85816af26c141ac0c9617491d55cef13651567969099f87717c9d42e8ea62ace23778a48262e0b6b2928ede238a61272ca61b9d83f47bde0566c164757828494db37bd7e3d73b50ee69531190c532191f627cdc8d34211ef83f8a88e54d27dd113ad21a2cad201df05086c16927004e23c404dd3ade2795dde372adbd3aaf871563701418699d95439f8c8c6371d936693f7782380b28d6ab509c53ad21109d2c7a55bbcdc13d520aca9b2d8f4f1373f3bd92bf13531a4064f09956db2b8dc260a09bea18261d8080d3613a85360a09805f42c131d860a6d64c937e9c53c144f0d23a3dbc7c39a6d3cae2553db6320100213488dd4c65cd058ca00c88ddbd2a760c95c0a9db12ac269d14c1673bf34a84f2fa2307)
(br 134
(k 7 12 0x4a8fc5fb348076f93f4b90387db903ef82972693f13a48d60316c06d21bf512032723c1ebf328153b07a989847592b934473e937a5363191c26ca7e0dad21ac0f75b6a61bb2b42491393c2c0b298995c140284c0d1e09df97e0f916f1f)
(br 162
(k 6 10 0xef27c89e540f0fdfda495349c82681cfcf6636d1344e693592aae8e5b0fab60aa58766507c48060f57131f)
(br 100
(k 9 17 0x430185452a484fd37e4e48e7781c03270f6d0540148855b4013495d6c378dd2a8d36f7a39d8760085477de079ce073b0ec86da4f7e50b9c764f3480cb62380cb69fd4b072da698795c06ff7080df99cd2764b5b12c69699b43c572d9da38953baac3cde4f43a7006392c9d92c1e13472593b36c3c2fa60183d5c4c1a566551e271ca6c26004b613bf5c9dc373592cb613e704cdad226964d28e767e0b87fe5390d5ce64f01c9c2609c2657470333c9e2704c7227030ce98696d064d203473f6518226011c9b6011c8ee358ee540239a709667950b3a546a752ac83207c9a46e6b6da194210e84564e710dd95bd3c7b1d90ceeab0056c2182c9c6e4d324720d2873d940f7401e7995b61959f1ae96e81c015914c860b0c85efcd382ae0a2780c1e012d9a45fad80c321cc5f24fc2778864890dbd069e030feca7f5619c6ff21aad3c069a2941f216fbc6907d38fdfcdc0b8156c4c518446e720ba682e5b13d37d)
(k 9 17 0x1bb7bc0ae93b9921ca249a4f905b840fed957e8926bba347f4a1cbbc69775aa9c5aca9dcde028fdde8316c7e8ed2019cb880647088547d089a4154e6f423250664a3e247a11a58ae540fc89d12bf2c8782254a0c4f2aa72fd8deee00c7613e59e57059500aa777473eb489e4192cdb6b91ca89247caec16529aedbdfe76f0b5a74a83c9fafe69390705f9bd9239a51927c9cc9fb6dbc44d3fa246f4b936c5dc16248dfa030764ff0593892ee13750ac07c8284ccf2d8b61f937488791cbe9f83b07a7a59e22d87e41faca3ddc0c064ef6c3e845de32064ec1eee137fbf13c37258b64bbf51f389f721604dac6e0987ac40f0313d4e1d93c2c155c1c5b0b92403950554a720708806152d8445b4ad381f91329d221107cf88721cad80c0e137f058924f0181c13d3493de953b0b7ce4b019c89e5b053f00aee85febb4ae7a685c1308829b66d0ca0a0bb539d39b01)))))))

private theorem closed4_2 : ClosedState 0 238 (0x200000000000000000000000040020004040000000400000000000000001, 0x100000011dd249209000011000000000000000000) :=
(br 64
(k 9 17 0x17839142f1b0b83de46f87ba47e115bc369552a4dc91a1ea5d4e837713b48089dc1923e4ee0f95cd283807c8ff2ed0fefa54a95491928a291140e77cf6921085a2776f97faa3739df22cbddba06c26ef97baff417d1e905226149f8148bd4d9b160f924f447bb3d422768dc832a3ec0d2e27fbb8c8294517864135feb4477498ffc7d6ee79092ea34882e6f2ba7691a41edba51f194176d1dabd9e5b0ec11afb112dbedd1fd82f0fe476168303c76f22107d140d0a87c76efa215d8c2e230fe43b1f08898d1190fe4521de187cfc35098776221ac8a64c19270905c4aa486c1edae5238af09038928e3682656c44901e926d077bb7c26ada387f20684e896257045950487f29a59d1254ca3ff0ca0ea5493f1b40a81cfa5eb1f7a704a81d89f5acc6172583c4c2fd1feb103c5424924e23e41f9aab8920fb17b89cb2d1930100fb368654e77010ec1e58b3fc0edb42e57eec3090134a9dab8fa2e5285caeb2528ac3ff0f1f0171909a1d3)
(br 84
(k 9 18 0xb944ca851054a82b2e3b2f13ec0190cf26f824fe541c5ceb9df17a2c9b2a06e570c142ff4cff2fe5e49c6402caa44a20f2297e09070c908691580d152a4a84c1e4a8fb7271099df240b3bdf84e77512ac6a712554413bf45214902e87d72c59c2a4d2544d2f0385e450fec0e03a1c3fb04935e572320559ee94383c8a12420a33c864c318c79eb10b84899244417c89c220be55f6e97b84d110289c64c40a83db42ee53d82167178122a338df29a0a0b8980e8d69c990645254764f08865389441426111ba4e8c843ff49014ae3b0ec1dbe01cfc2e4385edf3fd82b8c6492160ffd0e231f994654981c1e3885476bf0d828fe54268cfb85c26623a0771f2a1718c06264591f67717bddd28a1fc85feba4ee8d228c845e946908e9450cc5dc80627fe2d463362c5b0292a97a3211ff8767d2b82f65034b85f3c3d0ec1e062f7704d1ee32b6900b2a17042923b092db4c828711d90b8e4cf44f9111a8a172b0bc6a062fd572a8d0d9fb2817db7c65db05078a22ee3131d1f)
(br 100
(k 9 19 0xded25952828057d36b7624139bab20a021b06837324a8042a35068bfa36cff20d01f66369254840d85052ee64951d92a3b2b6d6508fbbb4a8015395a849c650df98b379f4420a6e8f170840b133490a374784c8e02b7564cb7e1ac6e5edd32a64fc9967809009bf614ab656e9a8221a9ea18013282a64374784c5d2c0ad95a4014bcca7612ee3684c2e1e1b43d32158ed2aca8f0991e255c852c93dc6132b835678142676994a86e27dd0a8480523fc0f9dd19e0e13892540d73f741f21359a5074d6991aa3d7e4bf5c6b22ca94bf2cca8345946834d532a63b254011ba986c050aaca782c9246d1cae0bea49227b591f23689d9e03ef6d4c14054a8854a5304964d7749534884b24906493ba864c9245fd6f6500a0d2ba2774bf04a849c0e130f0307d1796484d2020681c244e2784c0a8046c27326eac827120901512777187fb370d2bd9837e9bc37e9bd3cdc0525b5c4d1e15ab8bad8761b11c2ea58f15c8e23e64fa2e538d9bb8c47498799e6d1b443322f19e7ea72b85e0786c5f2068e2b8bb285759824ec367d2ce641e4aafc5c0f0042a2e5b4b0c68e176513d3)
(br 116
(k 8 18 0x6d8e8150f15973a23877cb9794685414644d0063a79370063a2638c9c580685414660c5c9c3174a4215c645e1d9580e13914503532871a83c1341f2a06350422b288f654220d89570100ab14d0983c3dc54f237038282b320f25442a5b10dc5c370d230760d1b804dfa4312a6b4d098186b95268ec26c389570b014871a8083a160fa30ec02a52b8db050bac4448295e7f61093203ee44a1cae17c313078871fc88905428ef3c2f17256c5342153b28021b0a85d32a1269be98f72bc0a9a2a2b0b81cae268260aa30be180c6ab61a6572f4d1081c698ae3567f8d227fb4e96a40e0202a3a072f108582f1d1a9f89a2f144ae0207a777)
(br 92
(k 9 19 0x7e5dc2a526e7a3ef398f44707bbf880f795193c52acc144e3b4dde42bb59b47f97351d486aef319ecde07abf389e7d07e56695b90b00f35264b617262fd8886a02acc7eee7906a231d84402f2388fe0c2fdf1962008ff59ea1e79514a9e3600802f2e341b2841a78289201270f001b102bba0dc6d23207864b73782c0b4b06202a3089b828b22e404220b05350764b0c94a6a0a37925b4fc311569eee0b125ae1307c4816114b08e05952f2300405854c805854cb28226e1aa9432130f5701e6d598920165051a8350536c481e132309e02134ab8c9a0f57254261b3297818e8654b02d6c0af4414f105b6a785b0106dc2160088836f2321d8046e0f028ae745920b6b054f1da71ca0a2ba6ac4231a8ee24162f09e056da4807c89fa9e57010c8b657d74180882c76548ecc1da493489950d401792ca844d189246d3c0d9f476dacf58ebb6cdb2f0748d9514432be4a3188eae4a54b9252a1f5329e589f6e42c04950cb4816262788c056daa492322b93ca2a30b0f07d00a795d624317d9671e328066f950c4025b16c0f251eb200a88fa1d9f6540113bf4521)
(k 9 21 0xc4ab0184c5b1512a7d1a8187d032d9bf5940981a381f40d4d950e7e0234b74b62709c05a23109844370980c2c8438808ec2fe9b50e9e236f1d3ba34a4564a24adf80bed95329e1aa655db6ed1943785f6d74f2b9fe5b7761640ccf4f1ba3e42203262795c030b97e631185c2242260bb3e8f51442a507c80a2c08a0f90be485f577ba11eb86aae0146a9e2281eae064691b88020313650d5762282f922909180d0145916429e0ba655cdc0fec0401211b5b6174f2b8ae3f042693f6d2385c5f29a3a2fe5e28b05864f1058be471930026f0d8a67155e8f790eab0d9f86913c05964d15dc13c22dd1d3700cafb0a8ac8e4a88cdd5d91d2a071608c754a62cb4243a24028a8ca350d01a5bb9ce60bd15782a4d32898be74cb733fc16a3099ffe27032b8081f8d56cae02688859fe47ca8c22920db7c111fb7de4d200cae8a2fd8ca470374463068f4def705384fc645b0fca22a4ff92e9c040e3de3f5b5595c04216949770261a25435443b068760d3f06f85c6320ed2c6aae6e914ef96d8ca0b718c918467d1da650e0090e991d8c829b5c60e20c8ec4fdef47034920bba4a9b40ba6ca1b815c66a13031d03438595c6463a69a12f))))))

private theorem closed4_3 : ClosedState 0 238 (0x200000000000000000000000040020004040000004000000000000000001, 0x100000011dd249209000000400000000000000000) :=
(br 76
(k 9 23 0x891e9d83c2e2fe87a062583c7607d2d38650d1d97836e6434bd266d27ec528a08c761fcf329067705da89a1f04cee4d27d87f34e7087dc63515f2a94487c455a06e18765b17d94e451b1dc16e3512f05c260fcc2ee0b8ff87fe268fe526397f0903747828d41e130d10c4609a3c362b4e2908fd054503c89678ac15352e0286c06e3098441e0142e0f4fa72280f1d22958bb054d4b85c085394d7fe0f052fc05569b85f217610720a0d015ba0d0149f6df0bfd2f1ead0141f60f07c1e538483905078580a1c9dada7fc06e7a3c5f326478c272175683f5c02daa4b029bc341b1ca781abf37cf3f10e4f3f6b83b0ec5ff9eb6170780fb7b8ff60d054d0ec9607828ad5907c985dae1bd9eaf3b3f1308905098796c37c78b636cf56d287e17d8e4630692c2ff07e8c636daca05f20e9b69444593283d6a07b750a6da56d9c92e26a7a3c724985f22b7613c141a8a5d83c5e4d0be1c083793fe449105c1e051cb9e8c745ba74692bc213132e13526a9c2e8d014e4276e2dc751a53f3914f46f078fc171ca887e174b09dd8038f26a941d5da58addc3573805b7a31c86a3f4bdd84c2e7761264e2171b8d471612048f1ba89020fcd29641e0a20414769a0ba444c45bfa2b4498552bba07d9d81b0b9e2c97f427f9dc3c0f0d81e6e8f05feca5917b686a6d177f01)
(br 104
(k 7 15 0x35084151206e4d210d6fd120151db43c470be614740083c6d528be4743d73ae48a5983c0f6f0b12e1301878081e0d004749f60784ecb13260b23a6e8f0344c450ba1bb06547568081199434e55a089de611e855a2b50980a9c3e4d4211c45774afe29)
(br 64
(k 9 20 0x1342c9e5706d3ef3c99c9be57ebdcaeedb337d26bb650b8010b41884ca5708e150fb12c8b136878a2450ca385cae4d08e0d1b9354477572d8640427e8643f95781e1c95e4f8c1c80afc328b22944dc3b2180c4667e108432bf11b885f789a970d7848a190061a374379e751d87680464ea8e3bb14d2b859f82551c3c44163b085cf3a8ec04af11078162e9a6528cdeb700444b50b37610b2af3b2bec42e0363bcf3aa695c033a95ec42e1611130724b1a80c8a5ba314417fd1b089a3561ac784324e1245a0c060b09fa2c934ea7eee07a551a078346d932255c2d946a4ea7f917ec24136542c226b459c4b60597ece42d93f69457329344b32854242db79c9f80689328444c8407c81b04ad92c9fa15a743603f850612395d93872653f190111326811a35bae5ce72434e138ed0a5732a28f8fa0f38d06150f8fc4e719c6220b30da9ce3f3085ddc255a45a11dc3b328d422b11ac266f1a9b487922689567a8c228e4d6b0444f740ed1cae161f076d613150ed35440a8443e774aa39340b191b09127ba7d0eec417de1876da4a835941d9f6cd4a65ad0d4dab13eab45c599dab88e851be4b428a9f73c2e654d0107c1b4a28a773b0b82e15328695c454d01212f)
(br 58
(k 8 15 0x16571391533be930724726806651d076599524c7a171d0f0e48e950ddf4890f32b7896750ea244c84b741914391ff87e2707c883392fd8c82e6533dba85329b499933905fe470b92cca9a0b9941f21f92c06655711a24efc2c06192726994261e02078ecda03e5942d8091fe2b89fada393f1bcb6008745c4e943a9086dae2d84c2e152383c93098a22b75d70fc2a0f09de808328e4bfb7080fba8464011e83c563a0989f63a87fe9a65a5a71f)
(br 100
(br 136
(k 9 23 0x4e03c12c32747a39343926ad9942398c1f2e73e912df109f4ca2bc2917340193bbc420d0e747e89c2ce77437ea24fa298f544274e73a6e781e350a21ea704c2d223d0d2cc0bdf09dc8991083e5ce3d1ab88e8ca085ce16030f00fe70b393e8468748a8e6d2dacc1f2e71cac912652f12a373e8551fa2131701e3bcd01ab871e74dbf08fd2448b7e0ee9cc61db73bfc1f2561263517cb87bc0ffedc9c078d40f94893df84711e4fbc74513893c5f85f3909cc210849a162610a94ca393f1ffe13a3834e74d0ecde4d03e4856c02fae6d6f82ed49d149301f268b07cb6e9e8c4d6fa14654709adf03474436e45d1074721c9b8deca35c2d2ed14d229f805d4874ca7e1768b981e67c2899a26507644a3b376c5fd0b89eca4483db6946501f29fff7a73fc8531d826641e06acc1b710ed0b1fde078edcc3691c2f1f4e1139e76174d06fcf632289888bf228b88fd519941e0542fb1dacc72dfcf152e710e88e6fc2c0b3987fe8a4e1d8165b2cd1a2c8a263780c163a0a8de8e5b0982a07844ae8e132d87f42fc2d462e5b6dded397ec39268da4fd385171a0da350fc97ec2385c1e0f98d13e4124e11bee3dcf0f46ff826fc2c234e450349fb2291c746d538e516453f192153217264ca6d49868990d59b7c2693570ed0a654ca685283ec4fb3b1a8542e991175)
(k 9 19 0x1f2499b40fe9c4d6a30fcae24350b9cc7e7a3a016171f84cd7521f85c267f917ec75d4ab1480c6d688fc263b02e9d1d8fc3fa03471503c35b31d9e83d04d9ad92c4996e7472093889c93650af4a13ece4fc32e798c2e11138911c7a171399e271485e243b08a652c095b4d211b5ce93134120f3289603e4e727464239fbce716084ec9a150542f93284816367eee0772ae62682dc62709132173e99e6d0be880fbc6a3a00611ef1d4682c4e36109341a0aa64ca121b3f10a7d1d8583b0b8b0882fd8580c2242265e1e96c0b4b074124a8255c1e2da6e889fb13ec4f96f883018bd43c2d110849386da92548e6d15b282cfc090ffc956f8ecda0e8278cff21a97ece439078f40f1fe507a2223215a44a507c92fc21c8ec2c0b0986ff2942cb627cadf8c4f460565c07ca65b656a32f044e2678f4ca1ecb84822de0889908133ec486e8f1d84d2c3e86dc2163f28978f4742f0bc42163919a722dbe9305cda2fe62c2c37f53a3f03e44e73df219b5ee04e89780f9518121642178244409c7a122a04874ea5611a738c9aa71945))
(k 8 16 0xe6a93dc4d471d2248e4d2f01e761793744951781276990129b12a12563c1464ea2550e0a993295c0b5795e2f91386e1387328694a57b30fa3b2bd2acccb120887e3ea651cb62950f6a1d050b4d33c76372689e5c268dc26611100a2a1b06534cf43b5e64993b5356685af33caf5282a66242c4aa94ec1ade09a2ff0b9709054e26102d5e4fd138c2579d898154cd78ecca1a05abcae65b31634a274ca696a093bcbba8033bb9ce6c28b2b89a16238ec4f62190f14e1e212bf5ee1b0148ea54d02a16a32264c59c9d297e0b2696e9c2e261fd83a090e6cc9a771352fbe478243fb16c2ff57899344f0aea4fb01))))))

private theorem closed4_4 : ClosedState 0 238 (0x200000000000000000000000040020004040000010000000000000000001, 0x100000011dd249209000004400000000000000000) :=
(br 104
(k 9 21 0xa1dbbb0530a4cbb61b685c0b258c413e50c9772e710de61c218dcc4162c42e7b0b18c88544f55a89846c43b586c7961087056b0ddc81c440288822a618b882372071300a36279186e31118ad2e1ede0a80c3d3502e7a05018066b460289a1e2311e0a352483ce44d08d3a1a0f030b3a472890146e46910d986751b41ff3aba472238908e4454130b9b44d09b7e40e1e220f40c15910f5c2918b0d436294141e061601e1a3683c548f03c482846c6028988dd8afb29c44160d015946b85112855082879120708c1e0d13172b1d056488ac7a8fd1d18c2e3d2ec146a218dd181d05016c4460161d9e8f06c0c56230d0b0da1b0535cdb62018dc8c05158a8889205068a40b14c3988315c88d3c030881c6322278c4ca560b8060a350b0146b0ede2441ff310582a566d889b63fd9189a289e490781e1aa786b6e730352e098a8da9604c9b0e1f1bce0349e075d806de531c86f1ba7d282b5c124141adeca3bc220a171500a351c6fd94054d0b81c115f898785d8441e8f9053185cbf3f1aac8e97e0b09ff151c81c8284c2e2ab22fd94565113c2e6e03098787105478fcd4130b1d07e62c06c1f529e18c6ae22783c9f6f14481a4f6fe701e11358d790544e1107a2457d84417891c8d474890e9241d841a92ec43a41f2172692694141e11f224858347a0a83efc140db688fd7082f785ba983c160ae601f24d05171d01e050b03dbc17594bb0da82a07068d415cd2c48f088920fd03835b42c01fb760a2ca782d4c0286d3c6a0d6f4501)
(br 156
(k 8 20 0xa60b0ed1e6a77afc4c59078280d03415b41e0283c226a0b3a8f81b6523c7cdf5d9641ccf01ff990ab5ab41f27ea68014481a14eca11c82aad8b1949a8f248ca066f1d8a696da00c6fb61c99f260736d94ef3f01295ba3eb2339ce79a50b12a396505107e8e76c160ead0f0507c0f81db7bc0fa996e6737058280583e4c042a750fa5b181e1f01cda833399405838788ab20a459e4920580802ee7e61353bc0fc1854020a0393496c22e9e2569c5e538fcea2f01858e1db0bc029d7745eb2018ec2c1f163f3a4c814054cbc85c170f188920920a4b1dd49f9853aee3cb5c441265414263b36d38da174c8c4bc8cdb03ce4e97529)
(br 88
(k 7 14 0xa74f36c5e1106bae1652b087ad36a4aaeca632d7e050b0a94c76af5b07fea898d5e3dab2bd1a631e82dc465071ba781b38b5d3d5ede13cafd13c7fe056518c0a9a018981cddb7134b77e11594500ed22796c5e070694f07dbf102a6d838c62b03b293564deaf4577)
(br 150
(k 7 16 0xa0f95068dc0e5b018059140dd779039188807d716c8fd03a2bb8177705cb6f22f7f0221e055182c088bec9a753b2901ab2a50d4a715d705cc66b0daad6e1b9e8d46b85a2ed4d7073ba780dfe17bb6a4f039dc0c970b81406014127e16278ed6a038bf7054763b8189a154f16d941e177f01)
(br 136
(k 9 17 0x162028396d2be69cbb3a8e5646d5feead8053698d154e2b00f9456d8e40557f08da12c56636d4513ec9ca725a6db9a46594c9fa4b02bba780e0f6e81b5b5883e9c0a8b98cb607c83c16bf2fc1e064e2b41a2a36cc85c4fb1078bfc07d6c9e164535d7254711b9aac51e078984e8f23f6c0d4342b32add70e42a1f44d281ab2b61a48a0b139b4143705868368d415ae8a0e54a99270bb71e86d057725cd21e428eeb53e4caf42836e20282c8a4e0177d2e0e4d08bba1d8580aa61db7ad88b09038d66f45032bc8a1d9140e875bbf39c1203349152e7a0511b43a6ad81c0aa6a34e29eee7e1ba7789db54e2a9a6b9643436a6926593b42818da1a9b435120aa6a785c4d05b5c2a56a7a4c2f621c926ee075a80c261efe2d8a706afcde075b18cde02a641fa1b03a7b683d1b8fd221fa729e2e94a30141bb11aa7878032781db4a70189fa1e03a9c9e0fa503c4dfc24cdcd28d4f02ad20d5b18dfc5ba71a4c63b029f84c028ed3dae0f2b5965)
(k 8 17 0x3746c76150289aea269bd2a077f0a637a95382a3b138f5a4261e8c5bd6c132a41c0d5b82c869a05032547a2b3b9324d02c581e74130aaccfe523a82b0d5b01a9701c0a5e46a308cb675b524d147522948136d81c142e0f068ac7103cb844e79340a760f292dbc8580ff82c29e18b7181c870a40b06ba80e5e46f21781c5481c8de514445b719343b22948b6f207374b64d14942652681cbc4fb050a24b71488ac1605446563d0282d6e9c0314845295484fd3ca1d6dd45b2f03a9c2c838340b050ac548cfddc770387c1aac64c3c6d0d1789c0d2c9942a0f390b8261705b57d4bb9e4527e274d7f09))))))

private theorem closed4_5 : ClosedState 0 238 (0x200000000000000000040000040020004040000000000000000000000001, 0x100000011dd249209000014400000000000000000) :=
(br 172
(k 6 15 0x152db1f178910d95c9e236d02c4615b107fa62118248a87f8ae348cd8a3816f6348243eb61a47c5e7993ef06c0e2f15c5e8b092e4c41dff52123e873f02d722196d421231a7)
(k 9 18 0x2e4875b1191c1788adab97fa71bcb695239ce45270f28a7e218fc25a78ec560f3908dca9cc4148bf66200f4e6f1f89ce417838a40f4abfa2c298779e701e571d8e5fc23721614c7fa09877122f112461bc92dbc8dd0d9444cf20541a5e1d94c5a28af4ba56c4b632658a4ae17a68e42688c5ed65b793f02c527887fbde07bbc26068ec2b8b2f06b235f8344c6b128779394992b8f252161ad7e26472b451928722d88c8884857448480e520383e55a5384d5a1e27178e45285e72512925c7d27ca9344b0f0731210dc474a9ac1a460f1a81357508e40fbe1e573926b1e914c4323a11ee4195093ed4e13c1a07109c82aca0f52bfc082614848e4390484c440794914b901e42457f13ee04c41abdd2a53d2df0263518884a49e811da322c5b12e3d7082c726a5b16c24049a5fd3a5b779951c9c647f06a244b3aa24dd449386a669352fbe544a8e7a5a4154989cb61210c8f266e98c2a47ef0f21062723f848951eb48e62c09139427f6f9cdc81f95c82a12390cfc33193e579c45b9fa5a484fc4e8191ccf708253ab90b02c1e538b072270ba31311fa348bf6b9e904eb26f2185e161245ae4458852ad2091eb28c4fc5b2b812de430584ae7f49489a28393b0a93cb60f0844c1c89d122a1211cb613349d83c86af4e1655c27ffbc2609c5948269d2f5086329268760eca4af0ff238982419484a5421fb633cdf60b7884c6a72191d1f))

private theorem closed4_6 : ClosedState 0 238 (0x200000000000000001000000040020004040000000000000000000000001, 0x500000011dd249209000014400000000000000000) :=
(br 156
(k 8 16 0x1b6115ca8c626d915461157c80ba793ec8a3a82325a798476a327d823f10ff4226151bb858966d9589e7a0b36cda4505d1823db51a3fe22920e01eacd71ba3dec49d13086e7d0e2ca779ba48287a393a9f808563d458f1459149e3f3b04c3c04233891a8a8b11026760507877232580f3b25a48385845078098ab82a011449a07259423903b85ac1437f8dfa3a92f340a3a82a93b607c8e45c1b62414739bfdc215170b12a011c9fa640537099e20b4b07ab8f8244f04c9a114542eec6e0559e4f2b214f41311054670889826e24d0b02c461b074922db29108c3950aec549e071104db253ef08c8406e3c92074e9945cf6e42992cac16111e82a4f4d06c1c1b80a4547e8a82c2316159de4d058451e1fb88a93c4b07b9a381)
(br 142
(k 8 19 0xae519307e41b5fe8464427b9274a791e49a5e2c83d6273023f8544b0157f6d25a2c98960da1db605d41b008645fb26a492a0fed560a8ec8f7524c98086449a1b51de9619005a5ca84dfc32424304fb2100b78bb013f9e80f36a7c0846205bc021b00502969e25c02211cbf878c26d2d81534013bb900b014090cc227ddd87e4014906405046ff122be4fe332a610dda86d1d92496028a0e1d87f17815271a02b924895378ec9242010709242e6a177132151d92c0b567700ea2059e8490b0c91445933aa78083c1b478ec229d9f56c7d7f6f0148ad73f8981e4783d2c8677571f)
(br 100
(k 9 19 0x1bf346d4c8545c7e26816d6991f814896d05ce76c9906814fa271da249a8fdd0fa3bcf51afed45332814b64b1652e560adf436de3f02cf53c2f0da2cbb6d8b21b82c7a2eb602004b20f37218fc7a1ff4020fcad42ce415a796c0138dab79a46f770d2e105836393493e6840372320e4fb2a3e8f52243518977f694f2d8869111c0a693b6f0fa9e150b0f43ff0f09908d20acfa4b0cb9e0a3f011f4de4234b86853e341f8853c0fd3c04dfa2cc05d24f6fca24288dd129e692d85bd76fcac8361934a18260280a2e3b0f53c04fe163f96c137d1f8054f5996cedbd144d0686d471ca647e1c8bc1454961200a554a3d058564505a185e011c51c26054c96ccd4ca590cfc15829ed9a13238020b4b219b872650080a39349948e1337cf0954911e5c262491c266e777e04d2c6e3b0f57)
(k 9 21 0xe5fc169f4631348de6b12e76ae2d93c4fb09efedb45f499e1313ecb67f0b15c990bbb750b6052595c5b23e6e785f462dc38b77f6a022ee54921c8992a0f1bec92327797e7a14c1fd6cd47db843d4bb546e4b0d9841e160f55acd1bc7a97ef4f27d89e0c96ef107c91f638b449e16921f916d22378afbcae05856967b721d4edb6144963fcf05c7f5a3d4f1644f9738ae5fc05b9d72764b57bb0100b1fcd20bb5494f4b87e0b07fe20b5fad8177203460e0a8ac6ff3a865599d8141c6f1ec787e1b7109afe12c7ea22df7838925101c15625b930562d3c4ba880e7e2f5c52d5c1d96c2a0d0547a3f7f010a2bf258f48e3c51c9e513f010583ae4649517803cf50e69a35bce9c4730b17f2690749211ee25ba8098bb85796caefe1f9bc4f2bbfabc4eeabb0113b2a3d04c2c6202994951f8f496ae512b47d55945253cad2bc380c983b12d5cd713fc7e9e13f2da1b2c95d2a0d92d3d94040d8ffa4ff238fc176fe92da59651907450b93d438ac3ff3b82d24f2311787f249781d72723b9172ed3425d93c13dfd766f07ae4e4c424aec9e1631b50341e058e2150d93ed5242f249880ba5bba12ecf245f482485f4a2e8514130704f64873e90fec63422d82ce60e92056852e318bb50c52650a761c3d5ea0c6cf20c50dbee40546c560d858c7a5168e04652dd7e533b8731227d89c543f5709))))

private theorem closed4_7 : ClosedState 0 238 (0x200000000000000000100000040020004040000000000000000000000001, 0x10500000011dd249309000014400000000000000000) :=
(br 100
(br 142
(k 6 10 0x47815660385c0410c1cfeae030908f5b01149fc051704b782e02cb20eae03148e8ae291d4d6293b13)
(k 9 18 0x285e2a90de1a6fb25437465b86ab7298b098428628a345146f782ec9211c4f4d9468d42b9a1e86fb10a4e443d2b0fe211e90ca5427fd2ac522127a328c034a8efa5a200d0c421b0b82946e9092bf96593772543f2b126e9650bbbb7b4826b285c0e6ff1b8511fa7d58449381c26571701858ae2f6e88eb70140e38c9a780a3b06abb285d641f80ceb2a1b0145cb6de02148934f2b808363d098ac570ac6e5b6d01530d7015b2c9a41b4f1a41a077f06ca5bc690c8ad0c8f6dbddba4f2b85d9832a48841f2448423f5915836de0b23c261a8bad85606023a87e35219d49a3aabb285c135b1beca528fd07a32a3458840b8ec6a7a03613650ba8526442ca8436134903e99d02e32750fe2c098bacc0f927f82b4604f5c0f965057de3f10c4226478da361303e97f04ea13a95d240295ca315adc98bf602a93f83dc8d22906d0c1632b6dbc02bb8c60c055f8997ee91bfa073a8ffd9ab9344150fe82a3b4a95e24061602254ea175f8028a938085ba4d20a7bc710adf9df362c9502cde5e7516c9eb7e9a918c06e9112030b01348fa991b9a734174aa18750b85a2c4c95254ec864781b790b98a13a81d3cb7286e6745bceae4020718ab88d653f12ae9930b86a93d7224ebba224fff4e9d8155c5ea15903648838f4078f388dd3a9ede10924535cca9b631173ffc939d51948963538a3c1b7525f2a1324826d1179d01805354c92c2e035714858e8ea270a803563700dd211c325e573a81dfd6448908650c3b4c8141ade25876ae030b09))
(br 152
(k 9 21 0x6a4d04d62057124c27654cb2646099489d09a0da43aa6870300bfabf903e6544f692309ed21d53933a457f83e495098543f2c91cefca49febb074d27a4a8d295031a4f4de3ea244c4eca85c4e6f11c3f951b84c0d649509a88e77e4a9bdc68c5b1a93d1e559c5b4131f89eca00c4da23f7f138e25b81944736dddc9865269c53d223a4984e0fca4c3a065e25566ad2dc9ba87609e0f956b2818380723bf89c246b6685f971575916692750489a32a3bf89305668fc6a49db9a42cb28380eea9e02eb36eaea6022785c7f4c81d5a2f0261d27c81d248c02248054c5b1d806374f0488dbc0507f3fcca9263a870be5b6920729111a2fe2f028c8a2bf1b92a65230fb6e01adcfaca31a251e3f950bac8714793e540e7f2908f6557eb552a7308c5dbc6f87310a602194385c8192d9f2a3690052a910694a81b598d2392bf288388c5b80985066951d58d20ec0c7ede4314c787781986a35dd581c7a924981d9a02e6008a40e07eea57591840e226ff09172cd6922d9a22310080a230cb7b892a1708f939ca85c3f212b6e69b951922152b807dee792bf9d771a3d22241b26136885c5fb7f13853135f8d4e26d7504d6643df944035f9dcde5117ca4813fecc8e1701224764954b987d1d88c5f68f1307124289d525cc5fb290a54617c82e0d0a826b7757f090b)
(br 130
(k 8 17 0x38d6b57d0b6761b3e93d2615750dc63098adbc1798c9e0717ca4d65940283ca8a6270286503e41cfe9e2e0dd640bb30292c2e514aab95e0fc9342eb105ccab22c5249a0d57947446f2cabc5e0a1959aaff13f1380277088e2d17f2acee7e37c44367f2f7906ff3f1edc8fe1186d5e1f90ff5fefd232004ea0e2f2495c6309805014a8dd5c6323b313c0e570648c7abf650bc3257279d4262e3a07e0447414ae07950545c4e32733a948066f278061b89cf479771987)
(br 172
(k 7 18 0x12883b94065c88dc4579bc96031e430f674432998c475623e432017900d1e791c5e2299bc044d791bee506324684e8836c52cff78a0da4565c888c95e590ffc12020a7886c590691f623eebd46249650e0937faac0d278edbc04fc0fd1fa5babdda24838256405cc3f03944950a86ca25b5b94d64713c96c76496f9332c9aaf038a4f2c2179340e09aea17038a43615617f0b)
(br 178
(k 7 17 0x6e7e110ca511f8184f9559ae56f26b24980c9e7104c9e71d70b00c9eab388b60b2889845bc4f0ba54161d93c222fd86f6508c9b681b1fa79669503590702d6e6d125664e1a85fb09add95fcbc56afc6a952d808a43f80cbc022212299f4162f0155a17088388dfbd12b70396e0b08dd808bf692a14f458a4123a0442f94f178b6121d79)
(br 196
(k 7 16 0x72ff5a277adc3d84ce6ea09038064b47f78267927be8582bb7157de79099fa991e7a034769506d3c2c7e13edcacab3d6f010b24e77adcde3d234710db783f3be92320570d0923ba8a4320ae0d75091306d75090c815341349dda3d4211dfc0b1e808388872816dc222993c2214cec6a113aabac822de02295480106d241c52161f81629173d11fa0b8b1d)
(br 142
(k 8 16 0x6f0288d24bb178e8762dd7aad123c4df9448584d5e92258ed562bc992a26ea55b356424a78b675e76f0108cfe470281a7111c6f26448ec1a262ba6ba8481fda241405248e88b95498545e7f092915cb24d04d563fd4c90a17c8ecbc52c209e594a80ad6cc127288c261904eb934930ec8fbef5596205eff385e7f5a84867f8192337ea84d7118045f7be17248e93fc58816551d060e15c0735093e8043200b3ac980865ff6a94f12a230c8bd1d5276278ec127f14a682f908c478b5787f201090c8470c9186dfd42bb0d79)
(k 9 19 0x4f4904c0eb5788bfd0ff4afd2f04795230dbc95e4984617132f2cca62c242ce93f85b48c3e49e2a073c52a093f0ec7e7a1d4feb53a5cc9ff7e2de685e5b5a8749e093adb806574711fa274783880db42a921a8f4340717893ba0a056fd34793b5b02747f8f4347603ac426470babd255c098181c6892cda5eaf0384857ef2244c13b1b30b82a17277f09bde2735de4714935c273a93fc1d3c2c2efb4fe891519524470b8143d4d07db543f5fa640a4c935f438b28546e1305a3818929509abc6d57df8af494a82fbc7aae1f8b617750381d49038d271ef654f53026b6510b6ca5104abced2a015d6490b2dcac95531ea789ee26a86b7966244760d036f0d47e3b37e689e4d028ec1215caa995c1a8efa423a54a206574912248b2945ce4c9129a2c5e3a2d8033b2b09334563f8aeec0f90e83db8560eba8de133c9d56cab1a8fc5e5ba54a7261d037d1d20622cdc8b1d0dd1a5651b7244e39a78a343b0ac5a9dfac8082e16d622a47af125bc1eb7823ed25b55ea7a217e41aaf05124ab57f5afc7a7e7794456bf08e6d57eb55bd5e4e00edaa62b0240e0e81e885f958824146561874127e23ec5e13caf760e09275919))))))))

private theorem closed4_8 : ClosedState 0 238 (0x200000000000000000001000040020004040000000000000000000000001, 0x11500000011dd249209000014400000000000000000) :=
(br 130
(k 8 17 0x79641633c72b289078a6ca4d0584d255e2c833422846e0a508e4fc01171083a7808828cbdc4208464db109b9c40e92461191c4f03b69ba230b08c5c26ea0980c460c8283b09a64052a233f1240a87119b82e59249d44672ae134e5660ff594260380eca09232ca07448b8e48c232385c061304672953f02c460a4a84c460559572f0a2232117a2c3b0a934462c87cae0f07c0f26236def0371e1cb282a655f9b9345fc924323e072cc990f80e240387ce51e65592e5344ac487d25da4200e7623954383e722886c54bc14151183c03fb924721f6d1708b053a85d463e49130ca76570a934191b07c7f9390463b193687c3fc9c86c0c8865473b60a133f29)
(br 100
(k 9 22 0x1d45e992683ff78864722f3aac9264d0f124010745912e24d3a8053949a9542752954275398bac83f01064a565051b40a7332a3c5dbd3c596d93cdd178154c4f6f02a00a42a106b293532bbdd6da481c4989164de89750eede8b6e978180a1700e49050d45c170aee879e84f4c8a80d1275038f46b1ed086fe12646bba5f233a21406992f499d401a54fc4ab8804229d019da14b34482865641aa484c3c8b0645e7388a7fc2f939571341370cbd26072641e073fc8892f8b2641a132fd8ea8b30cbf7bb3a0053a0a4d3aa6472029ccea2e9e3a81c990b896022fda2d3c5fce398fd2649098852f054c85c490f00d12130b9cab85972115182a49598631a815bb4a49650e29d0549ac8dd4685594a24d0f0b951f4a4d95a41113144262e420147e6521196f83fe8bf669217502b3a1bb887a7fce12276573e80a9a0f918c17ce04d05030cb287819694eae7e94ffb487a2e0b8160a27162685ccf4c934769d052647651b79ce16264a864138b3f2f0028bef7cbc429311fa2fa53929)
(br 146
(k 7 14 0x6b030a8bc358184f9179844393db48f260d6550e52399100c3c843507803f740a06b3b613c76b217079481e8c54c180283c0c96c24201f29e57073343b715581c2a51a3770030f17abc07c884a4147e2786c9615173d02e5903e76d72572b)
(br 116
(k 6 12 0x1641a890ed12470695c06058362c4c1e1645e75294d1d41ea1370ec1e0162415470781f32461de612357a9432760f1cab806054ddf)
(br 172
(k 8 18 0x278920f93a8ff23a88ab41c49a12b48937b88de17cdb884890d87fe36cbf7062101444020e320962fc9ac6ae50d4ff356e1f98c2ede9e3884496050c835070f01ceab2ad5700c8462524ea0e47e217ed5a15c85254316079bc4ad093dde3f3d01476610d4323f3083f41c469105c39e6ae43c8674029cfa44ff07195053185c6a38a8d185f90fe2476ad195084237c64c29a07112901a4d012488f01af07e9aa6164ed32ae0384271015c23b0708a491830a1c2e0f970908647b3a015341b07292f0145214bbd76494d3881782a4c2961626ee54044ffaa324dd8b8c6a10c81452170f070b)
(br 178
(k 8 15 0x29407f72601f29359db8b0be484161b884ca8b4f5081507b69ee393782c140f03cd40b0782b089a0b3783e240ac981a0f6b9c86e01806dd06006bb930be48400e4c14f43c011580dbd25941c81b3c052b26892933982115079bfbd6e020df9e8f268288acc086593528c95cf7adc7e028fc2e17762ec16db07c9b524f221059328286c160da240b4b494f224b28f020e026df3688784046d837c2928b813c81cbc0153de415810dc9a1feca22a030063f618d41564b0dc5942227944e2031c2876d3f4d00c4c5937214929)
(br 154
(k 8 17 0x9e57053e83805072387a1d1e0034a92ad07a681500c081c91636d898a1115cca8a524a05760e4d4799e26db390021a154a9028b5b902c62602a04d56f80c79e4855986c26812ba6a740374a76920e5e0780f0d83b3d0e4d4ea493a232f09e32016e9ccc8899507813fe242a990519099024d09f4a84890ca49482a185252a27a54fa079f784041cd13089e0a06a5a6827d80aee3c1503805224b13170571f89808a5029d02e990740dd84fb40bc8920140b887e4cab91c2bb681eec4709889245209854fa2e9a07e9a9e57df75)
(br 196
(k 8 15 0x1c44b3d4691217210f4e20289f12170dc0b784db716e6f491bc5f94f0a8de0f23c480a131781530ac72191bdba57ef00a13031a8727e42b2750378794daa2991b379d520284c0e0173810c8ea136f9488a740ca067235937b9d40d42605031dc98f400c856e8d652699e171327c0a487b26a3e0444b72368442320988d235c59403e695dae940a69022692524886b6a94ce21393210c80a173d9d8b)
(k 9 19 0x1a878101e2303b86052411a4a0472321342627b9ad5246f5788c4995070342a722e285769349990e417ca486d926ec320a61070926d819300a735a98526856481750057303a49780a493783c460ae0a32db073aef839810149a6fb09a4f930e05d22fdab51a9201f21fd934177c2f1c4064f1c866241ca4384e69e2142a591343fb6581018be41fc4ef8738103b7fb46eb285c3693f5a26109934730759bb492041f8af903a9605bfcf76edad0a6735ba79e2388fc6d5916e8e156184626048116e21535944a7a49120541eb3035b263894c13dbdc42a23e54e0424dbfb020c9bada5948dddb8165964e04236a722c94c4293406b270b789323acf4c09783795fefe2534f75125323b2640b5e0aca67605590d5de610b84c3d5c041c8a8d45e0193dd42795dd43b3a978ed56ba8be4d645997d78da17224b227dc9a943c0195f6351eb842a03e5021c48c9503c0d649f23bfd8484711e8cf69662c88c5d0e5e750c32a3f12bba2314d0e13892748e370987818a6e24f14cf46788e9165448bc0c376784cacb743dd93a53449ec0c989a0519ed707cbb5949d7097efa48af593a8bc0a81a6b279b826e30219230051a004d4d63b610762327d846c203ef00c640373cd08c814d03faab179b8f671047028f908dcc4c09936246b0f03531117e4f09e8d113713dc4579ecea48da44a1c0c593299cac0a80c14f42309803130f0aa1c4606840a81e063b15a54736a827c9848655c594873a8d59e158b9b9223081454563e818424382a04fc769a028ac2e911312a0f268281b91a7c084c0b9b9029a1346a482305df11298b)))))))))

private theorem closed4_9 : ClosedState 0 238 (0x200000000000000010000000040020004040000000000000000000000001, 0x11510000011dd249209000014400000000000000000) :=
(br 100
(k 8 17 0x194a4fe1792468ae4140e49a55d9fceb2a0290c2182ca8ec7f0f6f0ae0b2d978b6cf0b9b48bd17f108b67f75093c4421b28414644b80c7a8fb1091fa7504a2c0f2d86fa43d0bc8fd3fea0c192104e88de6346854563d0a492420a1248fd3a90b980a5b04d1b48149d694ffa1d815cce954848296faed42ca327e224ea17c9ff41481c87ce4973234e72c925cc3c6524b440e756993)
(br 130
(k 7 16 0x2a83088ee96541427d96216010990b9953c53da47088c802fe3980471190364319790336217de0e2fc470fc8440e291bc7a5108c36f3de322545fb0083bdc5273212f0234497bcae453420ec2e014990ba8590c808a401002325e046324f075901c14011daba84193994ca89506aec64c66b00b29722151804360d6f3f)
(br 58
(k 7 15 0x13b2aca57b741d28c87fa15e2cdaea07b44c209faf17f0be40415ab4046400fb018cb6ced3202064046cfc4903e45724d295f20a0168cc219b50700185171bd97dc753285f22dba50e0b39a4859651643d6206d72752488f889f1603260153c1e2fd925d2b9a1)
(br 152
(k 8 20 0x713f92a1c654b9419a4f41471439f844051a6ad06714e84584c312a3b01b283d0180a54b2054049fe2934bf8b55b91f203b68b710d57274adc1f2ad06947034a86a693d2e50e430a83e68e764d2449126fe17c8083b02ac53202176f146709c4464ff7f0c878b57f0cb48c33a29070970ab4ab50fd2071bd2e4b9bd1a7e6117f22d8e71dab47f6fedbe9931c20327fa641c045b5280249950bf62e87117501c922d80c56a5e4dfc01c985fb9727f80879196f438b2ab7b9e40ea30cb48e73a0281ca4bc0191a733f09fec2ea4bd68c20116406753fa6830bf918ede43af7815c51622120f20a5293569d51e5c9d475091e4122f3f49bf92429048b8797f02a4c73490f0b)
(k 9 17 0xbcc246f2157f014ae034d1521e1dab8c28e051fc34054d2bddee539c5b88fe890b9d41f8146a1207590fcf2e55b91a1f9bfcf3e2a61240a993b34b78de578141e7a15944e1029c51fe31a3d8fd5ec20631bc47a6f0df26223f05d8408bc4d20e08a3534b12c9347ae292007e27e3da34de2261754f07a0ac1c3c498d234f67311932bc14f11a98c9605019f81e23cd49fec2ae179d43a979d8a23f591a811e13c8d54c51234fc530feef90ff26f77504afec7a6a0f5715e0f711340f7fab0f63c0c018bfdf78d498442a9f16021483c5611002114944802110f1d822833ca880dec1b07a3c4f01005240627b8b7857014386c860a4edbc077e28bc46a03c1c5eaf013d0a60207a3cfe355c80f7f2780c0463496f00297359e58dc471788574b01809ef7996f10ff2e6f39d5671f713c0d9bcf1f7e123edfc1c6543a4809f8c806cfc9afe3b7909a150b86c1efe05292481b1dbc9de052924b88fe17070edbe2b80d3542071e45e152ff5a21180c793b0785584953a9fbf84858a23d0a86b15ca9ec0734ae5be7a29051432a871a91c0a293f9d)))))

private theorem closed4_10 : ClosedState 0 238 (0x200000000000000100000000040020004040000000000000000000000001, 0x111510000011dd249209000014400000000000000000) :=
(br 130
(k 7 15 0xb0d9227151808df6778328788e0485063f8043f9b9ece217908c92a7f831c446130d90c43bf0b5183f38016557e1bdf1bec1c036a0e20dda8088c2d1611418bd02ea27b74ae8107e43070020e75814590866e43945a240da78383d02b9a1)
(br 178
(k 6 12 0x6f43a5c521fc911fa548772160e0361aad44a5c970f81195b6991386113b7836e27b0fae7210dbc4fd3c078d886041c0542072514a858fcec6a5b09)
(k 9 18 0x77c20f688b68768da81b9362ca56a6d899b136b0c078926949c25fbebb4082895268a45fbea90b7bea9255e36bde0681c0d90e5724b6254bcb60e44629952683c764f6afe06d2a97dfbb40858169713c9ae20589e8930b89ed236e0581f025bbf184e6131104e7f00a13ad6685876c2de7b14dde7e779a5c477a0497570b2054ce23780bd6b695bfe716c3f3d8451b164ba24dee25306c1e3b568956f6af7858eb2ba5c1e950bbf930ecae30ad81b0b0d06a4d29859a5d403f5c44a86c779e870b34c9da808070f06934971f46a9e712da041f1687d83f23896c2f3a8e5a302b500a5944a062c2637d9fd6a5200426617f5d92b6a0e221f8dc1e35224df0200da8893f88a052e52294720f7f2cd2e6fb0893fe0e5fc02e24a83ed41c2c8403569e7930e242617883bf80f5345c0a34322549e13dabdf5a0e1c9223b75b515d5a13ff6a8b810fc33edbc1e9567d992a01714b83908641127ed6325b3094858eaad09827a56b522160e3799a612d9ed060e08dfc76520035a0f22421901486610ca36d4444a83c4e160da1b911f61a9c437debf10e1e78984ec6eae5b0c28b3b068d627ca1cdd72448bcc205234320f064dd5f7c1ba88080f2b9b50a07b7a341a68cb8bc5713230bc65fc37ced2e2f230c8760a0115fe950ec0fef39e694d2eae3f84c021ae2227292a0d13458dc1e4aef8b6026884c14c9c4876232f0afde130d8088909919de1315804ef24179d47276430d9f846b60348e4617f59e753b0b83d85fc2c3a84d5c5237456fe293f488fe3608e021114bfa5c0082c2676ae6e5b4d09)))

private theorem closed4_11 : ClosedState 0 238 (0x200000000000000000000000040020004040000000000000000000000001, 0x1111510000011dd249309000014400000000000000000) :=
(br 152
(br 116
(k 8 15 0x7539139d35a07d9a358b0c9bd6c390ad44a67a5d472118b0c89d5ce141a8c02110eec44d4b8542e07088ae16c0422b2bfd750de970883c3e5fb28c328d458fece4954ba8c38a5d5c8e5b01277f083890541aeafe1945919120f2682772026afb898b1126d1c8795c156109bf9487f13ec46070fa65d41e3fd88f6b5708b739b79ec96271215c76293fba8ff621d5cc0b129a1da64460288d1a2ddac4e245ab4546fe01b1710b)
(br 100
(k 9 19 0xdd0b9d44e7a9bf40a9f49eb21dab9342e521f4e4bf64e8a40ab881d644e13b28284e49b6c924d139487e832987f5cc156b8c52e831cc0a311c95efc07cbac92154b994727e52a3c727a11dcb4a3991891f40b17828e5d2488bf054485785940507e572278b030e44e75328cf519c47e164c93472058b4f19a1697570e28f17c496603273a82a2eb62d95c0f9590101403e64c0a390149239039fefe2426a2654024a8057e06ca038e40a4e8e432072bca805649d148d41cbf8a5323501b58049c3c1d85d32008783e45fb0760f91c8bf617ec6fb4eb7fc4f2d8ec03736e2d87a5b00a67bc1f462d8e4b50e7bd3c9d2243c722729050720b4796c03727e1d80c02cbf6726e1dc789d4b834bf76a2c96c16392663ee5cc2de68b77e72b890c389496cff9dbc292d9fc02318a629e78b0bc4ea3458580b8b4cba84b0b088b8225c96cbf706264aa5c3f830cacd1b83c0d2f16a306ffee8a4ff460325c2b172216c2f720285dbc1e973d0e44e02d222dcc4715c5e8bcf010a4322e4a87815cffb7201cf130eaae23dc2168b730cdf816059f84c0b71398d)
(k 9 19 0x195fc02db0de27f9ac02fedb0887216b13725c6fd019a46b0f37804c91c89c2c5b41a2efdc4390f5c25141a2c1537b893e4255346e870537889da3f9ff42cd22780c6232a7473b55cd196289618289e313e9389e3108b0d1b0e1701f9a52fd7f22fc0fc9ff0a685902f49eb6a67dcb881e1ae96e6765415671b947cd1845bc0b01801c59193e4950bdc8980a830992a3d07a5c0f927c81e3884d3a0f952d4f68da448c19bc7a245a5d23509c5a34032887ad26f4a8444584414b6e36ac29252449341e0d606018727e710780a5e8c22119249fe297f0f4e223378e2023f85b31348fca68f9c3912cb63e83ce5fce6b92fc249673d7f2a224a85b7f0069e3b4a8c525be8cd36a0185f63d9d1f42600d885c861342f91d804176f09dc98689738f1b44f14804fe1389124fa6d149fc5d627239df8e60f4aa885838b504d2fd216645a4a47212e534f2dc585fcb6fa492bbb509fedb0701176573fab56a02255f449395f9441c1f914858b14cf3813bb5a9fd060e2901d2692222ec527f070bf55dac98fc047324d2f6ade2731750b75a83e55cb317c816db494e8160e2909a07cf3924c40700854724681d46764d01c2c1a255240ea33782c7203e48e3901b57f2f)))
(br 170
(k 7 17 0x7cea7f13c587fa0dee2373fca2c37189fddb4203f26b27c81b9c54d2fce24a2c370327c877a79c92adf924ef8fcc40d8e4e29505112903f21383f25fb12aa62b389c8df12aceafa50511071c40e03828481207e466f7adca63609375f9c31a02784fc04f089dbc07e4e4390937d812048280c1f80dac7f31622e8471379c826d47c036919)
(br 178
(k 7 14 0x8b7887fa16a92d87cd21bfd6a248070ff8a2d3c38aca644e7b5bef0240f9248bd16c20e28fd75b2783ead23f473122ec723e2e0ff412e7b10b91348e17e7d7278f93872892685cfa05e176c0f1c80a0f270b96e11894f072d4da4913a2cbc2c0fcf6e70ffc1c1204ad947bc52ad8b617f42e0e935907a5d84090b89ca9030b126923082cfabf2fb57f01)
(br 150
(k 7 15 0xb908c6a0f7f1488807cdb8dd092493c3887fe9e0e018d4bf2483ae55c3b13caec6130b8ae173582ae5cc2c090b9739ecdf9e91159d9cf7e04b9d96ddfc7f1add62c6502c3d2b8bc06d632b89bf3c57bf0dd1d9785bdd167503fabf57930ecb26f0904f01e791cde912d9d8077e0187803bf657fb501)
(br 158
(k 9 17 0x32aa654161bda2fe3f5689c242c5126f1113924d3be5204815122544e15e708bf9a4925e0e42f954dc82683dfcbf91bcbc2543c20fc065b8e6e4ae13160547a4e2f00a3f77b8a3eda47c891a8eca6593a9bc06a6827123b078151fc58649f62640a16af13ec0b5786ad8472f078e4b604ce44eaf23db8760f3d16c0ca38e41f16a9bf7f0884924470736e3dcf0fce605bf078f8760d0342d2e1c87816f104c7e06fe028fcef130ec0a13bf1f1c43e264ea2758eba94dfb261c4d47556c98145f81898e27e73a580d3b4c97c49723917865255c054cb9e319593865cf0507237b2f79fa78085d9fe5de92954787c526f23c8fef114588f6b6a9be350ff50ea114a7f44937a54728f05b910fb458bc7c6ed20dd266fef5589c0507f2fe49caedb508cbc78401f24e33720b05e0f98b1f09b5)
(k 9 20 0x24dba84a12dc6f6ab0c6b1e4d29516871ff4fc4adbb89480fc939247ee42d8d9fcde254566f273fdc8bc4f4aa24bb3fa5c77ce0fe4fe3e0e278bc3b7f1387ca4951660d6f2580a03d58f2681129018fe0d75b9dbcdc02bbf9dc6d516720289d7615c9c3f2f10ff46d2595c0673a541a3943e88721b0ab742fb25b455e8727374ae0a5e1c8374f019386f2205436dd2793f39aa6fb907f25e00352c29b8a503d5cf16c9a57214dd1f7f161e9ec0feb8a24056fb51f0e43fd039279b41fce4e491f569fc3717f39e8712e6e8ff10ff40fea24de44abf397c999e870da3bcf1f09ff3fda96aef379314a87df249fc5fcaec7cb51c95cbf95294b76afe72739cfce713752fcf607f47fa4b8054f5f86cb6e213ac4dd2352248ff21f753357e0ed6cfede258ecfb13ce3d8af3f92d9bee41c5dd2bc43fd1b5a2af2f3a9e28f0ff64cd15db357e8b5c82749a94ea0297e7afedc7c17e1fef6d487e41b6a96ee41c5b01cebe2d53d8953e8446dba4fb12c7f1224fc5120ee255eff9dcc040139ad41e0ca243e7307ad7840a839cf4380db8222d95c079ccf16cae0f0fdf8fe2fd9c944e7004fe8e19e857e3e3f83c3e72320fdac59b8020ae037eb51e82f1c9be8f78520a1ad721b7f2fc7a3fba8eae6027e9a748b60219064570126828fc2580dcb88f13ac5876376adb92c2226129d))))))

private theorem closed4 : ClosedState 0 238 (0x200000000000000000000000040020004040000000000000000000000001, 0x11dd249209000000000000000000000000) :=
(br 160
(br 150
(k 8 16 0x2c3af143ec3e854069705874efbeea0b60bcf3280d34920f0b89e0f019bc160b36235ac064d8450c6ab599a066f21b2803050991dce430f6d6fc0e8a90cfce71351ea71d09a58098eb0e6c1d750fe759b392391826cd3c88cde8b021fc4e924205f2a5651d83c77f8284efa02888724d83a050ba48aa5c39099180a170f816f9493a0101e9e018105fe47f90c7e9d4083f5c8a11805fc0140846270f57148fe81005024ff398fe49019de8c0f529a4a411452107)
(br 152
closed4_0
(br 104
(k 9 20 0x2943c0ae9188c34908a1c7e75138bbb1138142e07f19d4225298898da7503c9286de79b91b4130d279522da1c44c308898a8de0ad3a194e0a804e413bb4b04c9e177529c2a539fa5c1e5481422267900d4e756fb99b0e51e0884ca9378190d4e0a618e43c1c27426de07866fc130c9b60c14388284c750985b34ef01a75c63d3befd4c5403098140880c9e1e9111f202a61b20a870184c3dbccb2980f34dc8f5584d22bf03888a3e414eacd0300c833ca9b34036f37730494d8b8221302c22d60a2b4e3582c4d8e5ad7e87098f454fc0f0581c9347f6070f0dfe160a71898fc4d5f8f69d2c740526cfe1703f391d72449948e0393c9205f2220b03a39c84937038b8159b9940e4f053185e6c745caec733649124ce3a35b8c1d1c917362a1e2626c4d8882c347426f20320627e488e4f73d48160338868296dbc8c9d5c81d3609e6c630e0a80c9b0586e9d058181c8f4f051d06e1e2306ee1058193c154e2700d0dbc5b0289de4259e4060b9b0100f7610e6c436f01afc924b27c8dee10df9e8c1d6180b9da8046c6376d15018e82a8707936390388b0c14618e4f21d4bcd9f90e621c93839051386d39618782292de014e4a10f26924272ff49211c3132902b0d43028a4490ac2b133ca18c61c9b278084dac80e684701098022a39a6c020a162304c053caacdb0e016f45)
closed4_1)))
(br 70
(br 72
(k 9 21 0x4ac486d364b05c138a80e93139fb68d4471349e151585e640e439326a17fc29668749815450393b6ad82eae1267e8535268876d4987fe9f6201d32175b26be99a470dd9a15d626e4d1ff9f9772652acc1c228745fe262d92c6a6d27032c42a930552766177f010453fc492c1c1dc8a595981d8a644923935f44e0222562ddb30a81517f92c044c13a289a8b2d82c8a2701873dc5c84036c411d88ec2c02ae0ec4c0f322b8b8b657054fe16110065b0bfc96170b0889a680e4d15d32073f5396c3686abc0e3b7f7716cae4e1205e640a8346a02071dad88a2701cae02038045759ee87fe3a0615c1a1227189185b2b89fdc7707212f1b43f3ba5d5c9515ecc1c711b806110589a4948b617fa6c179902ff2ff73f74dd4b164ae598342fb4dee9b635991ff8fe5fc938fe276fb688e17748771e6d11f3c4f0a1b81d32297d12c2ff1d899719feb812b34c85d5cfe4ca6c3f1d1094898ae997494b0a24b3c5ff2627a6c592395c040aa6404843a4dee93617a5bb1f)
(br 76
(k 8 16 0x281ab6068ec0add2f04611b84bc0eee04c9aa34e2bc54cf2886ad80a3b0789d26772dbc8494e310bc9e6d2303fca7828dd0d2f038f8e8a408cce4d054f6ba480a04c748b2af75d80a3e2fe92a090242d5f6243a3cd4a70f80a3a0f877bc17cbbb0c0186db46a07d70341b3101d316d318d41aee029e89299b13f08a4edb5386a0a0289cc431cad8b291e270fa64354ab684e97e83e2fb07c8270f0f92ad749bb934f23c0b8145462031afb86215479dc0f764f09a171527e181a07478fad8d71ffb87d760f00beebb0f83c4c05668d4054f0356d94f74c9953417c3d301)
closed4_2))
(br 74
closed4_3
(br 76
closed4_4
(br 162
closed4_5
(br 168
closed4_6
(br 164
(br 104
(k 8 14 0xbc520dd3c2a9209c3a934be512ca11d942e350fe930307b70d5a26d0382a070e8b8580305428dc960b02f5a27248490561b28a83503429342e8ea602478346a49278fe611cd245c35278150cca2ac9c6d26d989a436553045d231291b0869e0d85c6a1a32a390a53014c4790b1591b78861702c220ba48ca171482c494305152ba3c17230b159650290c2e1a2604fa308a4948c4258544c6e458c5e42c4982ada6e1d24de44b130109e009e4261fd13cac1562316f87)
closed4_7)
(br 156
closed4_8
(br 172
closed4_9
(br 176
closed4_10
(br 104
(k 9 18 0x593a5246242007cdb8170558f6d483c0507b080a0c1c0556916154bdb83c150349c15b131ab41e890b2241e43868be3407d189a7f44ac41e160e054040121e2d3c6543c481309f6613739116031a730f22c2673290049a0e01c3c4f06a5c1e070110dbe8c0380a1ce60a88e245fb14846de1642138cf384e895682a0adbc694609c156326a9078384b13d596e8f2783c1c006da59051a8385438a764c93a3689569d73468781129876b2b40f070b8a4ea261190c2314a48714ed188c298d0f10c35bc8432099ce0ee443188a4711b81c620e51326070b30878234f4b83439818c4074e85c52161ede00e1692321a8e665590bfe592b91d4d2e668e40fb0fece27f0f014da0295c8e872f33cfe871bd883d12164ba24b20f03c2acac2036a2e42c1183a1)
closed4_11)))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, false), (116, false), (108, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, false), (116, false), (108, false), (104, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, false), (99, true)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, false), (117, false), (99, false), (102, true)]) closed4 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1.result

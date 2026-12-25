import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1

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
def choices : Nat := 0xede7dcb4acaaa89d8c8a88868482807f7e7d7c7b7a787674726f6e6a615046372b170b0907050100e90d08ebe3dd1303e5e1d115110fdbd921dfece6ea06040ae823271b2d1d19021f2fde0e330cc3d32914d7d5cbe431cfcd1cc12516c91012c71e1abd3f2820e026e2d6412a3524bbd218ad2cd4cc433dd83b39b9afda77d04d2e22c54a3632ce34b64bb151c8c694a2bf6945b5ca47c44990304438c2a55753b79f8d3cbec05fbc98a79cbab2b83ab38e6b915d96a34eb06393a4759e3ea1568771a655484f6654ae996c9b645967a95e9762608faba05a95425c40739a835b686d4c89658158527085928b79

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000011000000100008004000000000000000000000000001, 0x410004d5d5548000000000000000000000000000) :=
(br 166
(k 9 18 0xde972a46fb0ff412552e2bb17a79be64432a5c45fc61bed66527901264bb1740d12b7d49c4144ce3b9419d8b78c9522f38f18ff160f65f96f21b946f997188663714921032a249176720d13c433a9cb7caf94bb548927bbd713c9e85986d4944269442c010d0a80d2899c046ee2394e24a07fc6ee75600888b9523d93552e27a0340a2ef23a17e532736faa443068050d730a927251b19015169707e7325218c9fd34793d01ae61b2a4055d8ac4cf4f21fd8cf22e3a41aab1e8dcac1911aed46dc398fd0ca6bb4d0ac862924ca90d0ff42a0a4ae2136e42e8b4b80b0da9035fc290369a1aa9034cd24431eaf41a4d17a4e0b578d8cc64f24225cfe860538af4520baf4a69a054fd52389edd82fd3fbc8883976570c75b8e4ea073cc9dd94cae0a490ba1d0b81d44e20e47a57790ba4c44545b8fc1a67bb03a742657191d43a21aec4405794d10786a92b8640a0bc54a2194d099e4cc3c5d5984c4a370c84a372cc2a6ae27913ce6790042a1f7600884ae9d315e42ec641e424f069e44c6e02c64f23aa2508e4fa49330508a8ea4aecfeb54d41)
(br 150
(k 8 16 0x5da042398a753e673b21886de1779a588646a81433b5e9ba877bd98bf22619a92b1bd3caa41954dd81ff68925526a079e433023a1597a6f15c866a0fb03fd14aa40566bdbb0620279811e48444870897a0a5ceec6ca91d2f153760a008579f1719a826f1e8c8f73c85ef9b9864d5e89c4a06e9a8e634909c8d520c8251954f5d88068579c008ab1a185f1382ca29adf5498d4c2907fce60b5482ede2be49a938f25051628ba90add976eb1295e25930e38d1e8998cf25dd58089a255e9b976535e8d97a795d83444ac378c924563e84a3211ef3192515058107)
(br 178
(k 8 18 0x378ea13379080f16e890d067a37014473780226721d1bbc89e12956c6111513c8621de97e352d3398c821bf4220a0d3c8b80b404017515251c8ea0a410728e6f790b61c3ccc5f1a9328737a488e0c81524f439791d95873251442b0849ebd1582dd25fd52c5ec94a4c60ace64e39b18b829355458a2a0b0f086bd193185c3dd59983c82922783d72f20e0382a3528834665d0d416222e074541a7a0d84416c6878763a1700b0e9284436036e20b9805f616418d3980885443a8a8b4cc64012eadcf62ccba021e2f002361108edd169d4043f3466721e8cd39010882fbd072bbb)
(br 162
(k 9 17 0x3452222f264ec11a52662a0440b521a004a544841110aa4f42d2381a5fa941132025494c7a5d31908535614a5c7abd110b0a43b37976a454a9bb4cc0b416a4993b2646f052e8ce684b1f6217d6e110d028f5be0bd5276932acef903f41a053a8b8b4193d0b0ce765fae45d8b623a3a83f088ca3411468644a2d364161b6e0142dcc04d9014324d8f3d0762d1459ce602822390c0a41905d44238c313b013a934c56f2ed88b878b32937852430112f623b004f5744d14805d2631e82c4a5e0a89425010f19aba170cc165e0f18c17528205aa47a4d11071741914826150cae9085d0eee4043c0841e462fd086a906808c8cd01418300f0b8f50c6f672387a52025d5e8880e3d078040f00b7d0c3305896a452bd2a51fe5f2218e1e3f01108b7078aee40a4a02b64561a7181f67348a0c1767337911a754c94b7c51109eaa41b579cd8ad51bd52c571828cee5b31a808a921808143f211667636252f0a57a97112f43d7b4bae829b31ccf21e884e6195154828f2b937888765e5d0f39)
(br 182
(k 7 13 0x97071684e07007dac4226fcd2b5089808dc065cb53d600efa660b20d081f2cd1d02a2189894040c60bcd13078c4046e520384a3a4d1b81e63114183002070e83fe2a9b0444a037857a0087fc27226372b01e02254b85c3f5103e47d0681f2252b8379)
(br 186
(k 8 16 0x7fadf54838dca9288081e1683c042e0043c5a990894c1c10d44a6571519908dca4071b82ba928854040f2e81c6e523214b7c02a9088022f088e8021e1a0350cc61301e63432eba95c6efe19d7462e50787d0d03a4a4e188441e3504fb476188691671503834cc561525bca8f13010ea070f01d0eb31a97444621700e9a631980322423729015434ca44760e6309bf800874946e07270dd342698f344d5493998d505240710b7c31088b9041f8dc9c620500b1a375f3301c22df0b95cac238df54f716b94a203f217d834cc0f90fe40a998353aa2a66681495f4175181f20d2b06c5a05a523b128085f342f9fec7e0a0e8222191096ad442f18b7c2e56189b9187fc970040a1783c34fc6e317f79)
(k 9 17 0x2d2907874168983ea42e5c7aa996f5e8b4573a87908010f5e8b85e111d4a699135e83cf42d1a82c0849ccc5a5cacd9c0422050146e6f00b7a66a90cc6e5a02c94256d80f278a9a98ccc044d3d09a1927518cd04741a93866eaa64847a0a728d4010b9355db10140272426626920049aaebd0dccc4a0e807bfb443508935a2422b9c8a9044aa2079ed320283fe6a679a03c3aae4d19dfbc852971d8ea6f16aa4114385abde50557b1e254921de4993c9d8bc044912864f20b414f3ca7a562f446412731866198fd0d5e14d3466524cd48a129548d55e94aa6c4190b2504337ed882cb93793ec0b8f170505c16f213487252e8f602c3f2df4d4305015243c5caf40685534668603534f48f5c8a16683ded0d7a4a6f8dcdf320a5e1e8a69a270544a3d19bc958a907a38dd321f974924dbd2652f5e1982fd14a68150c441c4d0bc6e4d0661d00919346e6a0fb0b103c4fb45b96a7ac0081d7ab954904ce849c0787404c04ea2a4e6637354991)))))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000010000100100008004000000000000000000000000001, 0x10000000455d5548000000000000000000000000000) :=
(br 150
(k 9 16 0x1f4168112e34b540b9adc0b40881512370c8e41a052c3c831754a1902131064f0d40a5a74e601aa6355c3f1be341a1560c1aa940a18ae9b20c0354a09441b1ab7536d1020b2aa0855179fecd713aaa275f2fc84f0361daa58345aa6c3d0c2a9bc0d5cd4573784c51b68bfd0d2fcab49361034d533a74bf2adb1104f2ad813acd4ec51b6a2c033cc18820b30e430b4b8112dd625a0506be25cd855510580ff17a5826d45557356b102bf13239020d632c8a499871f4990d2b41a8235552049e0d21cec2f71a7c324f9d8996404474b9ccc64f8ec4cb212c0c56aa0115d061af2729542e2042c04550095d026a00acb78238598c26353b418df4cb7a7d541c872b9ccb2134ba7c2b0481d542cc39fd3e018baa47ba3a1cec05ac6c1b2990e8b411be42f358330637c858ac03c069d4d808de008ca6c1c2c56da3ad5a16c201e0df449ad52c325111aa55a08d2d52438320db44c90cae28c4696a983552b0ad46837d0d085ae073c93a24c46aa8308ed42c6d91945e52c4cc9944532b93fc34d4ad4190c30819bd5a5e3c83fe436b8111)
(br 186
(br 178
(k 7 12 0x6291c218da7a8e3181c388687128136706a585ff0098c4a21a1d161231a099ae8dc0ba5217754052c0d330300114a5858985a37090cd04bc7983fe2115a5944b93362825ae958cd1784804ccd61e3e25a45324379)
(k 9 20 0x7afa0d010b8841796a7daaeaa908821149986c69110a403ffacdb330f05296331154808dd320e0047a0701c5a52658223ff350b2a40f0583f93e88c4db52f93b68427d0be96166a8214805b65f03703a9a6cbefa82664c836279788202071bb693291109a84816058d40bcd1ff86a2b0af34cd525d0d032dc41691057e0d111b4c612c4eda160912834643708a661c570889caf08a661cd4245b404048343ca911070c532149e81c0108b2cd42917a080e3a95c6a967d07ec340d24a20d894120d0c944fe4b4d1325e2928884210d04e5117d8246a4e944357c326630c1c0701d3ca212c321a07c8be281aa586451cb0d04bf80bab869495aa80d04b0c0701c6d3c525607f904168642d3a31444829d0d86a594408c583534510bfe031782434cc07f87fe06905520e013d229030380783a6826e4630394734326614c447e8d10cab521903ccca957010a40e9d1b06d3a51268417d118241f27a274162f0bec560d1987e1b68c64d288ac1a12d3a1f861783cae021b00081a586c560ff28e58ccd47c0383cccaa4128819330111a42d245a963317d9062c1b0085e01266fa025a0b4bdd4548065e0cce83d3d540307a747c4b8c8b48e0eda1da07a7b6848f40e5636a2c11008fee8a903048aefc0429616004bc1e12926590402331f351313e576a808065e27c04d6a90ff6dd01978f82b808dc66326e822016d032e4561aab925f9f40b48c04aa07cb852e030bf4e901a6cbe25270f9983e56002fa662b1b9441b198bed961a0221b0d2b7f79))
(br 142
(k 3 6 0x6c0f93e8d44e33)
(br 178
(k 8 15 0xd45916808dc025460d010c8de4c131288c620045a1fd9a46e0616410f847168185387149466abcc64521603a08b4046e4e979a04a6fd0ff43c871d91cbf24688572238af0fb946806018709006090f55884c61a1f18d0574016298cdccc0f0092b818b46cea4e2bc243e0784434cc04e68ccdcac5d13c3fd6a8a43e4133158440b048944b011b97a225c89406a580d183fd0d8844fb0ecda27d83c23fdb44fb73091560d094c94c9e2e9846f6c27d89eab090d812024a660ba87012ff9ede62917c81843b906c2221808b41d8b40e8f3452262f40213cd592f)
(br 98
(k 8 16 0x1cc47f9d40e0100e1c3c2ea7908db0115d742783c04bc570de44a4340998c6201888bc8cb4034f8c4265fc31a586819789e1b48c2426b505879044b049585887f49e66110590409b506ec35735866c318a4ec57cda369f4aea5544b158e6411bac6a4b16b268f81e0bfcac03412c49104d1f62b330c791298dccc2e8bfedb368087886a92f00fb5f55090362f088dea4074b4149269384f90d2c05261b15803a5a09389fe0dcb)
(k 9 21 0xe64e0d368363a88f95711b2ca3118079609530d196232b868d70e196d2b0dfa31034666b04978660903466ae531fe89b0186801e68684d2f44031985e373b4ff87325a8c46cb0d0bec2256018654622c24c66611fe1e8b0c8c70c2f1b017d8598d5a0d198f53a0619cd8ac3222da3e1293407f292f031e8d81c59234265902659272a9043fa8b1751cbc1540cbcc4045d00886aa4296244aa192706547160da900237d8845d074b54831108bfe1903a5aa5546b9852d5346220f4be31459852c9a9b0c9b8608197d2c632f81b006f40c2e8b0b1745e1a0697cc6839a038594b36ae8188c905b45ea2c2c2696022f552966d1781213b91e8d88620dea2c32a913206190641c82da7d110453554092faf441178c407f4240e010f6d1052c0d5e9f45d63208bc0f004ba060043c425d9b03d542734cc7c1f00c3ebd290b43eaf49c3e12363d0a4758889c12b219839b821869b4faeb1e8889403c24c3c24e0ff40fb09e1e111f335d06ce11d40eda37091d5ca0f089e85ca3087c207db064c66a91522e5483c1c21c98492611a4c3fa1733cd06f2c34133a85c0f7aaa56518841893d4800af59a460d331f03c6ebd18958370ca586e04869585954b2c861f4b07ec66bd2100cc400868c43d56c5242585e8d8c92f8554231ff47a006662774848dc2caa9e978330906878c419848f45e81c444a0901cdf18e299aa8622f049b9741f60cd746237b149bf))))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000010440000100008004000000000000000000000000001, 0x10041000455d5548000000000000000000000000000) :=
(br 100
(k 7 14 0x310806db52294da06796b0a8240da4f526b0301a0692021cc721c9ad7c0c130e4ce188e4546febacd623791081a2ca5492733004da0d191b409108f5cc1906f9849294580c87221e02101b6da866a4a2368a80b806cc1f03516b034da153311)
(br 176
(k 6 10 0x7c0205049421f01c243dca38d48cc039e48c3d0d85c7c170399aa4441981ad4120f0d2b728928f6013340ccc270784d28123d82a060907c0a0347fb2d445b8a8240ae2a93539)
(br 96
(k 8 20 0x12959e40bbdc537217f8252f77b25ceaa90c87e0c0162bdc1fa062481f85f1fd4de8b038ea5cbcdd619ca7ea6a06074915548529733c6f05a901c00f499c0d24a9170d13ce6695f82409b3bac525f81f21a0949bd0b9cd031f06ee3af8540c0af20d8293f3185c0c648414a7c31ad768129484c543e0e751b1cc0e835c8485c8bf456051b7901d721ae9018dea4acca4861f0c80813038054c867300c15253f1e412d2018f8032519212f2a432129e41aa92100b7a013c85567941f068e90300cb22a42149645c2ba5c26052c9ce841af2071113c4f210083401abcbe0152ee867a4374b2be17dd281301a66e6f49912ebe7b18f492e5fd0d790fd5e7b5e97423fc3544df3d454a20171898c59ca50939)
(br 104
(k 8 19 0x1f8196e03c067ea24fc824e6020fcae021d39ba802690e854123e02405f6a88091816150fc02420af6824f4cf0ebd6da4d17c3ab68e4e25f93c1418cfa9b104326230bec58b042b2626b6822c60f1da1131db446153f13cf0fc72312697c7c17e627f86731c9bac36c994926eb011cd9a5d1c5ec4c3100abc3cac00e7a8d5a1fc8df20482cac9f21a24c3552388a4446797c572475ce2da1a51139221d091261a0f0495809aacd075ec86de19c1e1a510484e4d548d854cd178c475d6fc730987193124622b0915a26091f04c3a1602034740d0587c2e0f017519c227103c8473516f8b034271302e21250422b6209c51b4560301bd)
(k 9 21 0x5919cda3d1b00c52220f44cc60203ff005f31b08e783e5240d845be09857cd2446da188440a07368ce0203e59601afc0f965a4a846a4605c44af0118eb9585607c806df1d736fc5d74abc67a11a8291107b691ee85e148880a0127f87a053623d1b08a699c148985d6e020f9eb930446a3d044ea3106d5e42ce0b03c6204c161e2f3d3cd7e1d17462db672d42c45b403e4040e3d02c5c6a5a81f2cb188d42e22560849e6a1d3a80734b33a81c6a0363a905c5e310382b549881cb536908f46c0b5a80c26269498c8359b14568b6d04cc64d73111f09e1d2f95e1af397f744caf1e444be2a57c46112ba4c62af012b3906a13cac0635c127f9b418c9ff266d1f01102c99b5cc1e58a0c4f90b31d4826050be02a902959c935c4341b4d56e024d0d814dfc99c87a2caf4ea6f038e834355b8e43554c9834052471bb4b32614beb26235483dda839a834bc35712955e2f49c74e414b70280401548e76dd2af0140571070523f670f2b056273688e4c217283d241d388f8a848010185243bf6d52854cf0361d4dd73888e4c211184e92120b8d45917b94e35e1cc1c923a006075927825b409271a8d84e166dc7a1a09028084e05048d4aea40685f6691ad489ce49402808443a008940558959a83fe83b681a1d028562342028220fd8742b1a8f42a261ab1129c817159afa80a158b004351d119667207090291ab64bff3d8286213ee64f6061a02848ce1d0a9e46b67d604ae42a1495a018549b821a22011f51)))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000040010400000100008004000000000000000000000000001, 0x10441000455d5548000000000000000000000000000) :=
(br 142
(k 6 12 0x2d2ca1138ace12f856272f86e574b9a40c8c962fd7599807f083e54a386952c0f41f20d7d2692cfc4b12edc8669317f0a60f4b8b)
(br 137
(k 8 15 0xa9191a8253a0646ae29d1aa8b71ed37d83498cfe4e86a903f191a8086c7f157111632198a889741c1b1999cef954a5cba0bd2faa912e83818520345925caea00a74ba27d9d4993be401208253a0f5703a7a75692741e869e0caa41c01628a482223e01882ed039986441008a45f6710924e121f65d682f5cbdca516870220919a48e2fe0f4312ca233078f8033ac890cc30f5d21)
(k 9 20 0x6ebf388187cbe3a86757030dc3625072900e962495e1b4b2b2b894da022dc048205bdcf74167438ae870f8781c108592d486e038185e670b886250709fd2599c9c841ba7c0c0fd652264ce91218845fa2e95c6743011d4eb2b99c0c0e521a18c022fd54ae4ca3e1f9ee973ad7829575f9a5529d5d054061e826604906f9a1a44057e20afd740accd0c6e710490f355baa407f95ad4041c242f19c043e3dc06e46718cce290d0a45e1f3300ab86a9d268f5a4218ac4e66110ad6a021e21952025d1483ee8966d7087e09129943e02179c4d2252925c4126868ce20be935b4675498c02ae004826e29912e422331eb48185248808cc3c15b892225549490efc6491042b74fae8a44fb4c9940d662b8960f0ae561f07cf59940718e59ef8a81924cd3401248ba0e37090da9aa9038241e0782644d232265946e4b8a74aa57213a7d53ee0340465f76f9741c010caba0e19090ff61bb2ae5ee5d144fa321790cba0ddc4432f11070a43d340f3181c120c4bc04a20f96e0f2e9492e36374d877f009332b3de1c320f8a441eb0c4b9d5a91724dd5190335411fe5e86d50135552520f9227c7ce23a89a2e24ad42a428619b495c091910ce2374c812020f160dcd4ca710f80d8949c3eda079aa2c240103c38713390c3e0919c4a091aa48da09872880da80f8081ea400b893a3e960085c37410493934170481c02a2321b81c72ae56227d9b86eba3275c51d)))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000010400001100008004000000000000000000000000001, 0x400010441000455d5548000000000000000000000000000) :=
(br 98
(k 8 17 0x18c220741566133193842071740cbf37250924612af842257100c217500a9239819fcdc9d5c11a4c241a1bbddfc1becfe0af772f08de314b9edcb62498fcc932038dc144cafd3cae13f57e2659c1292de33afca4343e665aa644ca5894e216050447a294e76a12331f07411b51b80d05b41d31a744a0e63e0537bf8e37f330e026920981a641b814ba92dd508392503c54f124ea37292641489a483c06de629ca2504c72beb5492640dcc318180705097f1cc6e29876906e07e8181403250f81c250f9056a296300c6e41038940b0e336b0235336b0d320e7b9b8120882ea73206c0c6eae0981ca434935288c224b04fb4f331f19e0e4a6b2b)
(br 198
(k 3 4 0xb8cc826b)
(br 90
(k 7 14 0x3fa0681abe0b046647aa63783e024bedab8973a8dd4c0041fd0b86ed88d5d9c04cea1a0637a1c260f530c826af3a0fec2fd9be43d0da764c16122bcf4ea0081c64710c87c24130486d5c00844354c15c3c24fa237aa94cdb49d03633090c8f5b5a437294871f336b0c49e6d658bc7a4c839c4370925)
(k 9 21 0x3fc866048cce41439198a617426fe72c300a726961da8481c9ad320bc2ce018cb6acb2504b4247db85049c35416cd3d84829040625712b41604a4f6a1c81c895acd04cc812da858e4823957684d503edfc0901e6f0a4922936193c6581ce36a16330dd4282fa1a44a036fca8c0119d240e032713ae55d1b9c44a0ada03ece24e8440e0847292712500eba079959c655b9c4024a216d174ce962e8ba0949368dccc143401b59aa06d6964d67f0a40ef6358df67f2ca64fcba0b0e28409b486cda715bd284ff499b494727d0b019894150ed205814662e4e0589774726d09095ba2e5d213018945d7693e949e84fa822dc1fb1241fb36f9836fa15c7fa2f012ae534936998286af8015a46216cf59abcae2d42c0a27f9f494053312242ed41271ec27c85a5825712584a161a00c1aba370940e5a80c5a85a4906949c130ff5c7842e99c0c1499c4ff3e938b204939982812073ed0eed884b8ba92711c5ec4d2c1fb20892712093a0538ab82d261a7d125d2011e81e461f95cba5f0d21c06822082fea586c1ac3b502b181f92f90402cc95c367420a483a1b0f5bf36a12da1057c69590085d438998c09054901a41a1648240f00482c609cd6d331f04a0727094e24b2b82c346602e44ae973390e134880e1d5780c024a48894e2160ada568273a090072e6307fe12ae3e4b9463e111987a71056919))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000010400000100008004000000000000000000000000001, 0x400010441010455d5548000000000000000000000000000) :=
(br 198
(k 9 19 0x1997a9f2ea2cea67096090c19ab9ac86193a99c19511290534652e90d5a2ef09ab82a1072573e88c4cc60444d2c644a0277a19069c83cca1200444620949bf80d5081a0e2200c5209bd0ba1a7f2982785426b1b4d0041b1485202d6090e5d6090d01d7a39068cb881bb18390c266f01e7c57098799958092b067032f872261a254b1bc6e650bc6e560ff04a47c83edc222d5e6d151287e41fb0ca3770b5a09bc1e472250dcf2155f45a881fe3283cac7920b1b5882792584c7afe4604d2cfe932cd0c03219fca2252b83edc2eb0d0992b85ecd0e0237097104a2a7d0060f0ea5944030a46e979a108dd9434290799425340f13994574f8dcea0632c3848dc897cdd69f2b8c49f3703d748692666a1b98d7ae1269c413319c49a251905f62511af4ca7b0357a924d0dd442438ea9741239dd0dc86bd32999ac15a7c1e1a0cc3c423909084120f289ac66654d35b1)
(br 150
(br 98
(k 8 16 0x35d8c0e5e4540a01399b64c960f83cac1f028ac1ff8d2f23d15a5905fc3f9a48c21c04fe0a47c9eacb6780aaf9b50b128f23684cd6797f1fc522e028ddc26f211507b1579029cc023cbf9c8264d1fc7229151f026377f41511d657c999437bfb05441c6b218cec3132bc9eb5028a41c04c13f8d8926e1204805c3014bf6cf1580a49678ad5c2fdcc99e3e008f2df90291bf8052319d2f04133c8f256099e70d4c269270494344125896fe7907dc2790866b073c8fe42171520a885fb305d7c23f904a6571f0d8b)
(br 202
(k 7 13 0xb0f8f71495d34150289ac80a3d0f83edd0a8152f0c7303e58c430042f7a10d3c72ad02e8639dd60c992cac0064c8292250021312a78dc0e652b0e49a1f03e160593a503e4ff13e434241f0c6ae1f029370412254c8cb390f8ac97c20047fa47e95e2d448b5e92c8b259597a25074022912e0858140bec2c2a415119)
(k 9 18 0x7f36854241a1b57a2a0d230241a4a3f81feeb19a7f9268260726c9848da4603e46410dfd829ac3128fe09268647f0c935b42e56586fe860c92c9868daa301f266d0d8b050b20f208a4e9618e4261c8f42e37937f1516a15132692639011b84836110a8637d6d1863fe7078dacf49568c647261a048da0d18c1a46091cc98c8f84a213040f7f530641911bfab4d61b88c9d038c82858825688cf67a0890946021b848f82a1c88c153200c1e5f134fc155c4a0fa18681e0103f2319438355a150bf29f6307402159d02d347e2c4ea20188ca511b581d6900894c1bd1915c5f01af56479c30d1bf2a21fe4da7f2886411bf8d2322a391446e0d8384c01abe086467c30d0501c691641a07dbfb057a925280b6d5e8697a0d194d0641f9748f41b3a06a889a036b124223fac834a207fac124af9470c8c7d2c691046e1490516635e9344d4b3f6b08460a892cfc340a92db4720d03482c62085f60d9d5e93464c103cfc6212128fc321adb5baa51500faa15269442401a89b49a67a5864991c8a24619259f86a2c17848b14a5103151286428aba640e6b58206191e9febd167b218681901090041c9fb34518b14805ac12ca3820600a7cc5161a0a404723d45a480203668c862292f44c27849f0e637190688824149e849134fdc8d8041eba44d2c2c8083696111be18f8032bb384c9a019bc5c4b0695de46b0f848789a4b3c89a1b0149abeaf708686911329edbe057b8a46f825797ef44a0d3164d368f8145f11abc3464af2f86edabd09072b)))
(br 184
(k 7 12 0x70b9589c0a41034e95c8d4370d030841c32960f82f07219d4d5010161a432635022211f03ec2f4b8f42ac3029a815111c8850d2c4c4c9a44e07c864379650d56992b931c848e9055c8ac3e078ffaba10e4c4bcb350342e750347fd0712d068c32054daaf0dc983c241b2bc37960f3d4d)
(k 9 20 0xfa0989a1ebeb5318071286c7a154d02d8c265b84d7a4db15903d86014ca9a1359c50bf207e84a4b915680fd568f8c4a44999c4a9129350dcc6219c2960e6a89f60601c9fe4b0c7cec4038787c2ee501d662d5a5631b852267458fa636d22d5a5610c1e652bb10102f032f859f46a824b8a44a74b0cc667128ce4d3189a9eb74b570260a37588d49b2382129ca6eed0822505a793fdada4d004bd27c04e6961781a4b212f42d341ced03886508097887ca499c811432e87c844c088553416130f12617eb84b94f8f868562723208260d05e6701a127c7c8217163212935822f4ba4299629bc371b1c8282f319086cde33852c61a6a14934723e0a58c4a508ce1a1f1c8084ade562b41a7227db05ca110ce3388958d43e020d4de4ac307face1f211318c22691584c3537a5c1f1089d8cbd4d2f0bfb3e0e00904ae0310817eabdd25e9a01899a43ccc752843217a4f43e726eb1e6372f209a81dcd164847c17cb29ca5e90dda5e5e97a728b178dacab2566f9a5260feb8c2e650ea68de1f55a5dca10c057a050437a296f2f330526737dd4cc3a17d6a4d15874330edcbce2c7c5088437dc88bf28615b78bfe0afb45ff1f010f086372b2682c2913466d21906b265ea7ecac9c0be5b532bd3d44f91799b296a07f4ffa196a98627c8de3315809750cea1e0cdb4eabd05e0f7b00974ac1756028043f331a400a19bc7a5e9735210709))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000010044000100008004000000000000000000000000001, 0x14001000455d5548000000000000000000000000000) :=
(br 104
(k 8 15 0x625911c17c7a64041fa1fa34e637d8620fd20baaf439330916d155e8e4393304c251caf40d64133ae281f9c4728d01348449a06160e40d04846d1588c12590e4cd1e058ac66a223c5651208cc05d45976dec0809d54580ff4920baa2f45c781e1720854133951084ccf6de1ccc4268b5e8bcba3ac1262bdb50163904f584d5c7685ce6095147d6a4413238e4ccea004826f3898e264e2b268241c48e4e022f0b1b3b)
(k 9 19 0xa0b87f41d0bf522638ac4f91abd40c7e17010fcd218ab40a1884524ace2b200815b60287b1fb7fdeb42160086c0159817bcca56f23483c013f73b6c4c349bc1f9d702f690b82ab42c1724996f402ab42d7a812b38928810ac6a4e3c87437fabc04050717b2832bc95a7603421421625010881c5c6508cf418bc8ca4a24422a12300fb2b65128188d1e97fe271e71cacda7e0200accba2f1e2aa20147436bd1422b150291a3571011b4363882b980295809cc2b4046505eda1510145e17a4b7848513381c9c038d80602173cdb21333908012c938ade88b9126c0a0f906f03818ecd21726938a8011500d6615798ba1d598177412477b420bc3ab20bc25cc0963ab40ebd0b87559bdc0cfc05940a824043a92379640104f482fd32b486715238bc0828bdc22db1293b44540a0c4e60205e90360a01076008bc0c9c8e0d828a9f80aad0ea6d32d2028bbc8ce024effa13299f64008a2991733b2bc80901491e4ce37a4994030256661b49246652681e40c92464ea32682eb4030b86c2467269e4cd045680a1f9ec9c6af23c804e22b131a76c4a2a1e402572709c05b72bd978e16017d42ff2b0fc3a0740af2518fc86021d8741ede32c045c2c033c8b27e262ebac788e8f0e81495442b18b643a0ba21013781828486f032cc0a0e9eeb3eb02cc8f60505fbdce1fede3bc8b205084773210af71c59011d5244c9b02806260284b98ba01098623ace661662625ad0d54412334139))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000410040000100008004000000000000000000000000001, 0x14041000455d5548000000000000000000000000000) :=
(br 96
(k 9 21 0x3e0a5727b493a57246178681811f48fac9042323852c5317a45b95c2f9e2b119b71c689b40dcd3e3e0ffe46d691c0d240316abc479b0f9c8489f036b89f033527c9f592b3a800acb29ed0c2f3595c027ba7d8a99279ec638e6f2907c0601cfa3bc81249318041cd5238ca39093196429070f6c103598643e752f2cc325998d1c74290383ec6755d3b194924f9251c4720b1d883603405722e79062f2752794412720095cf65d108025d2dca6637b4f57844098d0367043365c874622e4bebc0891d980eba2fd2083f92348cda368f89327f88c83163909167720341202b91d20b382123008e42319a5f17f9c938ade6f406404d27915048da3511824f65a2cc129247339e43db291dac189e4e62fd0497802108b89212ba2e99e2bec9fb8232179acb40c3c818f6ca0e2bf42ff0fe59e4f689e45b8b8f65e0d9ed22ba4609bd25)
(br 101
(k 8 17 0x5cb52dcba36598f02e0673b1c2e531f688591be42c6a721c90d95441b099e41b491cd188e8d03c4c620f8e5171e5a6d80cc6042b23e290787263908b40c10c59740626a212283032736884b2008da42175131839010189c78c826e900657b20b3a433463ca8868566d1642e0f008f9245a288c9061a4c90c436f2c8a4e62616a6aa20d793d1cc658a8e4040c9ac05bd7a0184232790f20d0365064621d170e68d033c9bd6a3506a44e5459c06aafd059e53fa47c85614b69657b1e14969183fc0b5188c534d8d432a20c9240e6719c261e656d0641a9b0d5adcc1b6341)
(br 171
(k 8 18 0x3c98c5a090d4598d10cb41a921b4c68f8d190346a252ac19253c959e8868b355ba355d1d43cd6e62347a527535b781ffc0fb129d40d7a3d358a9c45a0d00e75295e83555af40c241a2d4911e2a1192424072d068f815093a87c4a04ca456731687e3c646c0f85928c69cc6404690c8ba435e929e4e27a0c87d7a790d1a41e01f72596d1f5e848e83547864090540fd2b39ea94876137b052368d1e8127909b9808f2731d00c5a0185f656736b04c0904c04ac1e1d0645fd009447a1d735d39)
(br 176
(k 6 12 0x591281e071d3c8366d6383c568d1e4525d0d98cd42b119b41e01b55c4240b808d41e823e1e8240e4708235510165136f217136f24a0906a5751158240400a88ac12415d39)
(k 9 18 0x2b328ea3938997043689c361315054e4641fc8da290ca495e723515e328d188d42b2bf47c542437f89febd3cb2c16a3250ce353a8e4e2471551982271c9cc5637c84e519ca6c0785f6af98d0b208c856d10c84fd0ed942b390393849ee059cc8232091f511662aad07db46a2b7542a310f8d64c1fe0c43e37c8a80fd7b83e8b0ff4af66a25a1ffc9e3d4c8af9748ec7b662ca18c4996e8ec621485f286266b5baaf6fb9608b91c9d91c86910787fa3156fb84e1f048e4d44307ee62e3c01c7b0be4b4563c63a3c2fb3980af464935e9a40f17c86f17cb357a32652f45a7212064ca1207234a60d0d8d400db8d4d26523c7c245f6782c2d1186416dff3d038a8008f82d262a0d03d1b68931c8c48f2717cb884e790951a0489fa1527196c84a0d6c89cf2ca0d44e5701049e4e40482eb2013c8e4078481c351c80a64f39a2a3e0944fd348a8e68d4428924ca9f013c8320ffc0b1906a8a3c7c8b37b8d68e8b7019281a09352dce40333e58e7521832da511eb987fd032ef03bf6290cad3d01fa493a9bf6446eb6ee462129cc1a39ad1b7355c071d8da06b2144946a390327b228d2bb145e8c82c3e071e835ccb23a0be4eaad19cc5468c49e670323af424750985f65884c8f1ebd192e42f9568f44d8f84835b46c19068cebd218b8a34f5680d5e75730ce1e7a6781c76035901f33d6b340d5c0b318626d0f96e5736c7f4470fac8481256c78df2bd190c4346cad74030e8023e411685fa2348d13208c85a091f234a6571a8941a4f968ea883a012027915208747c04c9ca28d158081f4f1d198f83)))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000010040010100008004000000000000000000000000001, 0x4014041000455d5548000000000000000000000000000) :=
(br 96
(k 9 20 0x25d73644a26f669594588149d4a92188bcca566d084cea322c04631743a2fd04859629ecce093b6505c13ca00d7e095d00e6c86c40bfa060723df8b2b30bd7206476311c4cbe09f917eb197c12562eacc3a6f04b3ec9185081c6ccbb249588148fc2f918bf6842f95fec925620201f6d92699d74d92f00c520a4213c6526ac81c43622e2a6f85de652afc2422588440a9272965be086c534ce315e65902806c45fa09652c41fb1b61fb15ec9b25f07ee944931a7e48c34110085c8197967428bd900c9bb3b1044e518d891a4d0098ccecaba8237f40a4d99cdfd02d08499b2399e2cb901e5cb223fc0fb5c8e6134c994bc9f62e5759c2901964046f0be59a0d088741293d72692109923210d819781701eaa2c7e03e62fd18a7327d99c1fa78097282029a447ae44b3019662208a38145c82908ca1cf15ca13269787402973391e440dfa5e0611c620302725053f2f919068775d6f20497413ec244c924e6269f0e8a3035d7fcdc8420917413427613c74bace72249047619f36622f238e6945293fc34da13fcac11188bcba37c064ff20834dae6c6176e4721d088983a8b4d1f0037e128bc3a67b44be020740a4fb13c049fe108065d010bf5c895621084041d88407aec413268f876673901fa1e7626211170d8029b0885eb92e527ccba7685ec42f9210f82f9392319)
(k 9 17 0x4da345f26203f37222710ec9e790382679ef0445d976e85814acef1f8845d3b17217c8584cac7a0eb89c806296e81c421081c5d1f94804159a015a43a015bb780646ae4143ae66e814ace24a234544a12808443918c04222f9412341f01ce2110b1e83b0f9c45f221138144d222ada2445939270f84eba210652b52934279a7d42c9c1655c2f7225390505d18db80702d3c42071a29a0938561f7136808254685e655cb4938cad9310ec9e723a1201db13cb287d341fb15fa1f68a440ada52814ac2b390f20a112c4221deb2482c121f04439268ffa0a2b9355ea31c9160bd6092b01446a10587cd7059942f0eb047fac12da0fb85ca3903a1ba311807042fd04b8c98685f15048354626bd5463e050738086c9c9a2a0906816c4155582a09129381b2e874553644256d8240912db9c4e40d2b19))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000010040400100008004000000000000000000000000001, 0x4014041100455d5548000000000000000000000000000) :=
(br 98
(k 7 14 0x93368790084c1e560393db63c2f1882c6309959693479808231134bc9ec9a0b8e4758e1c8721f96389a887271124e60207e876210f0a61e18ab8e451011d091ccc6f32b80918b68e46c0a447eacb35b6b446b07faa4450410d4854e226889444d31c9ad9791d0d09273310549e7913cf2e69f638da79212f8181c26068893e37e8effc7024f2e6076533)
(k 9 17 0x6346a78f23c9643479693d0382a0553552710d170e2510d3924c32e608c622d2b0e4a615398b424a50b8fd1a058df21519032b213160f4d6a28f1658c26388c45a2102d1e713f158c9cc73298fc25b451062e61fd8847a39f9965b5040484e34e6390b41219413cab808169c8c4ac8f26b89263954b44248226824268254cc45738c760480e642904cf9cc043ae256909ea26bd63c7a93a36d0ac396b17d86426818ec3a7905c7ae2018f4bc09210d1b02c9ab9748188081cb4d6da007a572178b14cda791ca894615168593f26a6c84398ac0b2104cb4042f1639190e6b20fd88c920f02e1349fe510b8ffd76e4293c80e5fd21a06c1503fc2c108b47fe10f481c4db4a30d410f2418b0f3136d035ccfc591081a10c78e42d74f44439ae8ea5d3191c74920264d2e4c9252e1a04829633cbd806afce05a06121d1ede5ccbc2bb194444410181c4c0939b1cc607f482096d034c66d20cd8b349471b4644106af944f24200d34c62c8e9e4025997fe00825253e6b8354a9a192f0ae0253039342e22105eada0d134324906979083e437fa4cda318ffd63ac9e4319e705ec795720868be3694482799b0cb980afa945b54a9aca2c42aafd2f8b44db1de4adc25139dde574d9446f9048f256cf0d3933))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000010040000100008004000010000000000000000000001, 0x4014045500455d5548000400000000000000000000000) :=
(br 142
(k 7 12 0x466a88780155999780acf110cd9e153106e85f6bee6c7338022f089a99822488085c73c138c7e1585c3a4fa527e4cc5fa461ec7fb1a835010ec982b745903814b908875662e41336506635055f8bc3ab3eb)
(k 9 19 0x398d4673d5c83d6d159446bc633f4171a3380c9a0b13fc567b9d546bc673a9ec6a3a58a44127500c120241cea23511580891cd589ec75942b80db45f28a3ec6a0a2da350137966bc84059e824130383c843d048e978a9132a41c6cd7099345932d9a160602db4563526945bc8b0b8d4d768934fc325a2208edc82eb0483a292c93c02009bc0e223d06a1118f9ab7632304b9f46a4af66afda2514d314ea070828dc7010898e4d1d6508d52570488e189483d52059941404038f64da223288a22f68968895211046a903311b2bd90d14f07f4b2d917cae2fdabe4f5c6a059b7cf26b67446aa224b051617e87f219124123281cde5f57ec989f20a4920f33814a20224ba82645b4d1135954a248170780d88ca0968ec8164cd965a8958a81d0742c4aa1230480a0d4a6c6e704ec86389ff9ea51185824ac028bec4f920b6d49b20cb03cf52858a412560187fedbd628824010a8289a07110e8670118e12a20495cac9b62ca05b440f90a8c85f0c8cd2d02b6d4946460c7306436426bb645f60b0220f749d42fbd768959b4bf014ac15b5c0744a50b00a25528096fb258845b2b700d8c17c92c981e579a5bba41e1102e580302e5a4db6a68c751f817c9449a2331818012d1d3a8ba92620d9040e0918892c64d05a4303d0aa7644102bae09ab912f00a2b9649bb206071102a9ead1cd8e67d7014ce1b40d5f66f4d9378f520a536064731c8e5f1311c7603672301402f30259f2412c40c0180a75e90a4ef9c291fb389a490807ce3924d1a52c499b9264ecb17363001176c82e632108819d59c588140d342f9edaece4d416533))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000010040000100008004000000000000000000000000001, 0x4014045500455d5548000410000000000000000000000) :=
(br 98
(br 100
(k 6 10 0x23c5a6b0da738f05a48a2ca048b552139b4920921658f2623605a07a9c74891ef20b2881448e3d5206076511)
(br 164
(k 7 12 0x518c1c29198841e014664e2b289ac1c013b09063009081ccc215784d332916a3107958cc042764211e84e02b9caea20208c0aa24a358052e07333040733358147a22f211e06173a8a80612278a4108ecba522a0bbc829094183998f222006131e03c5405735119c4e73094129207330191)
(k 9 21 0x111880305009080ff1580300a0c0b1e0147fe97678c4cf2900735442c1bc02294fe80cb100e69997cd62bd90a423814ce022f030145e0d99b79d6445c8da44027795813012f81ccc038180466d619a3d6aa207867d219b390bc8a81783c3b2207cf1585f17d83a0535a8bca4c164a00e45620bed9ab10e8c494165a0883a5a03fd264e0192222071e41b9f1680179732f02d033cb38bb8e4db9909985a28bca4c1ccbd625d33499082c94c70be4456630b4c75f05a214f2fb1f65e4e72f934318181c87ba2d18a5e690ebc82f030ec885c2cfcde45e0045fe0091de40323c89345fa07e52eff34eee685e01042338985cce4456a20b83fc54210bf5056d933d12952600818e6a2d2e2a6603c9b1cc166c882fd4084a4ce060f16df962310583c3aa21202c9fed9026fc5b8080ffcd35945e42223f4060749c8c564d288da2b28809b21d0904c120b269460fd63e8407f205fa8ac9a2a04b2201fd1ff91f2010285afdb45456471e0042e03230bc86e50e844019bc5a4209808ce17318953fa4b918ac89980333028deb915c9febf0080a524e0b046050a49e4562244ccda0b028fd74053691e3c0a4865f22b105206ba0e42e504ecd05808784a482958814cc26ccca605271588c2976abc361dd9090152629089ac2c0a424bc3a0f08812166b6fa9)))
(br 208
(k 8 14 0xb4a5b42d6205c986d0f56d0b58c791877828745e16b12696d084609d9e2b0cb17f49fe4e4f9a90b3c8830780c4f96b9ac2db49467588052d58919b20fd8530d8364fb2b1a101f3534a05eafd156d330b10b8a998666729b6aa5942999853632686353010cd52364e018581622088069ba9168221ff89c062d0b6d410660b5681802592080fd0088c2d63da1888faa0ea620f328181f66ba761bf5aaaf6c8930b268ccbc1e0e3283c2759a0c56030b50b68038be45fb1a42c8d26039bceb4a6d1346f90ffa671d858ea826da18b09)
(br 218
(k 9 20 0xc62a252f08819498cc462a15802bd4663c254988ea4d60448c778ec3dce671939a8b685b643a41f1ea3007524a510b16d280ff5a8141611a4a1e33a5b1010b4b90c99c44a127dadaa3b0a4b27e0ec55742d0b6ac220e26426bf03949d404bc14975b46d01311b004033f294d5af1f80e035d0f28c2a3b1680eac19111d40a8b694321f62d93d01feb50d81416cb0640ff0cd16014031e0883e5263223155491a0083fd290a43cde00cfd1b53ea0b40137fac78aa4c590ba2ff0fe419f3052508c113784f0083e3c0c65448f518d24a3616da4201a842b1900a2d159982c01764d6d12b0588c67420742c662c0124ea40aa888325a90b50b69162315e8b276888f65ca0f1320b2f07852d90536d4d28ba8b08d12938ba3a1ba5159b42c589982c0119b69097259e50b4de0bec043d2424110d8cc9a2504a2cba334064e16976b4d752190e68d164649d960c889442ca928853669799924a91b0a216234a8222c1e2519d28a217d8cc63423f79)
(br 112
(k 8 15 0xd125003b4a35521625272f1686507168e806051280b5265168081d3124817f44a4e065e36064b40ccec04eac53100400c6b797876b23a84d9d99815d352431e8392e029bc03524112e69330c89e510c8bed6484056621927731f9043a1e0cc1dca0f0234985854824e05198083b330bec85262c3dd1752328c51cce109ee62071f948084aad039d4293a972252c457562fb13cc4cc751b001a7998645f61b215d00c1e3d0f44a7b18a94a4bc548ccb4756703d1c76fca90a45a435485e2883924eabb221886613e4a2d257c52c9bc7424818de432383b162dc1e9eba39d78065d128a476673f9113c33859884a73af1fda8624354ac8080b031882b56211b6d)
(br 100
(k 7 14 0x1f2a93300692a90a5cad91b0129fe54ea404f24e00ea42c0b28888668f0a625033c93b28132f2a4bb224da344e333981900c9c03210fd87f65e15dd48f560b40cc42f2984c0e991e81662520c5cd36530fed1a1e020ca5d1499c32422d02cc40c7328832032885b781c4418d4802508b4022327911b6d)
(br 96
(k 8 18 0x8b0b88b12a94da02620923b13018c4044a5e17f44a0e4881c2e2200e130fee44b91b011780fedb43322b1050bc94842445a056d1885c0d1608995620e0b86414964bc223a832524f33c88c5b42758d2994042c804338b4df9a8b00a48534584d821957eafdde272319d95b4509244c9a1f89e47e949a45c934ba5297175d4ce5c82818230300ac95675656d91589080700c588ccbb22a6b84a088846b16a7948622e462c86c2f4a304d606ca3f79)
(k 9 21 0x31f50b51499ac0f908c21008fcf23d2696d09244919e01509248cac4eeb0010891a8d6279329583a1708939fe6946f08874523963d2202378745221008fe4074520518fae6d080313858148887735223d4935a8457e92fd23b04206076306c022fa957f637f80607088364205f50b1bc020043607ea3d9101c020f16e0f5f52afec6ff0313b1b0440467c86c87d406c0c0eafd00c527fd8580322c6003d2911d8845f23d13493d41b179bc6f02fa81876863c6b8bf4cef39323007492349d180e91650840613e40110faa4c03a102269f5cd2365802804fc7fe6900f92da1329364545b405a06c64d51994d65150b68ce37cac46d6528a84aefc9b4687e290b169d4de1a4672916819bc447389c1e67150540a8d01e8d2108856ae061d0ecf32c818df35207eb7ed1d8781dd6d1adf9c17db3a8858ba751d4bfe3b16a66449173011cc1d1ec3f2e9ffe1d01c7a8aa42cf43685c55462b03607a38083a18a651a1b017515a022f6f0b15216009a4362b22418b4153a9be6c4678aab40580c19ec59222b0028d339347ada1b15bf1900217fae025fc7807e49e32670551910da8cd6da3483c9e0bfc9e008fe40143a83778038f1b17e93fe2ffa90020ec0602420081c063753e6da230b074320503fc8f23c66454207436a98f03b53e616004371ed128a95422454a2b0123bf2d02a65bf7925)))))))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000010000401100008004000000000000000000000000001, 0x14401000455d5548000000000000000000000000000) :=
(br 87
(k 7 12 0x8226096d1a4261d04c1387e7990ed0e0fca58863b15c411d090455af30e8ce1cf3010f0641a33178da3b4c8bcdfac515c1e110e84c3f2e60980219091f85c258080c2d25864f41a096d0446e1d43104062b0acd4210baf8454c164ccda1b0931abe38820504c8f0e2fdf)
(k 9 20 0xd94c7a352c8883c16b6b3d4a352100601112d422a3210285b8e0f0b1aecb6d0d84f9a51a806050b6309e73d13885e1601004b2052b01b5f4f008034f008ffc0db153c034ada1200db46a05089cc1e7d06c6fb6312532294841e0206cfa02050be2821532f26c130191b9873e91a8e66300a7b7c3998c1fefada122645e124b590be0521089f418b85f437c89f2da120db1836b446f955bea2dea12137300a368ec2426e615c42130b84e3ac83e4cc5d0cc0a1d1743a711331a783a050be07c99b0cda12637302426179c473313b04e640a1c4242686b21a1379a319f49b07e78694cc1b528b4920905da131a0cb45e063186c7a0904d1f68e08c41d99cf34ce6c7d0ffc3b2e8b54a660d9c43a0f1989af8b20d818ceb5b46b08ab58616358cc750080c5f17c363ff8300ccc4d2c2f98c6307c9982c340db0c220b6d0224fc8248c1a7d058ffc7f6b35410df61e86c1e71130488b248df612633300c3a37d82e87b68ba37d99849ac071abcc765d358df62604ed40607b5bfa08363b019ac2e04c25a48607598715a37c8580498d5c0a02a1ac868c61c44c2c12336d02d1e0284e29cc8202405262b198da732f09be8c8056eae9eccf159997c8209e0675337d0c8b22cf397c344b0e9cc826a4dbdd6a0b02c6623dd049339b15fe0290e380fce79ec625f4f05d2815e399b64678764c490ed2f08683ad9350939))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000010000001100008004000000000000000000000000001, 0x14405000455d5548000000000000000000000000000) :=
(br 90
(k 9 16 0x684969d40b068062509d19aa0b04e349c17e4ec339d95d742f6f19d1e2c040321a918b424965e4e311b046651299c9d463137064da23068aece22218a422168129e7514ae8dc2d0dc3b5d090700e1e110122d0189894bc6ede3e8125f9011575d189940c2fc8382dab08834ba260bf6570ff90e2c04cc570786a2f239744c334c84e2fd9a83403beb641bc98cc5abe94d8646cf272f091d21107aba64865a0aece0237002b2133a1a80e0113be803038b55e1b8b49d3afa126d2503c69018ba220f168980647e91c5a4314cbc9409c9486fa17d834240d0dc1201839d0b0504e460db641e1293f0811be8283c1ba4a0c9cd4da3686df519258034a36a0c4e4a162bcbe0b2990c7d05b9b641e124b83c4c054b0d7113243db2f82c4e1d4344e2609024172b80c57130d00e94cc06849a4af1a57406824d75a07e80b78baf762a1cc30697d64dc093490cb41443378dd9e1b918a302be9fc344ba57139)
(br 98
(k 9 21 0x39d32126b168120b130782103a98f4031b769061602dbc06e9078448c3fa038291f99ba53a11938482c134b074dc2303cdf5e1b0249c0db29e3689c0d90a744f11938482dcc270bda209eae2516b0dcd363309e069b65274e90c241e0b7d052de7302927b12d0132395c2694960ba063db13f9ba79c825d1026a64b3390c1b252ba784c90c23a233dd0d94853258380cb109b36642d570fe869861d1b8060526d215d2183b4f178a4af74c68beccf5c4f1b81c43e90ba661d0f7d074d71b9086609ee64e337d2f6f01c05d747afc0747d880e6eca01d3e0c4b04211d521c78030908422cf47a5c18580e3189410a782ee7ae0618874cabe3e92c4a4e098960ce96b80393beb5f84da12096d42cb42e80fc30eb1df4be4e827781fd3e8998c122be496d13f9f414093f8a4c6258305904340244a131b10ae826220492c4a6e0b42426251d00c1310b7a3cfe03d3c868ff0dc47ea64f6de87688d829ca485287218f72398ce75e073701627411c834449d39db45abe938146c071d0fa272531b5c072e5167f370b06f7e7f396b01c038863c953a0486e724edee202504460e81c5afa1b0881203218d7213e85c121d2d0241ccc090681e0c430ba1)
(br 150
(k 8 15 0x599cc0ac64701cc619258e419258e6e4526d1326e2f06d7d3708835045306ca05e1d6d06f38824e4b0d64e8b018340bf5504367f14b685cb8230c82904c66b013dd0c00d0fc2826d01a652184c0441278f4ddf4876a8118493be8961a0fc2602971bb6859d8f70180391f61b7393618686424966a87313b85f55e3911d29a21a4a6d458d52092c0a43b6207d939fe6945f5692c34da8b0b6f)
(br 146
(k 9 18 0x10e7f0826379085e2cfa178d8370398e2d2c2bdf5ba1f6449e949b2197c5797d3722d72713ce603265642f88e45be9484371b64eb20b7a714c36f30c4e14f4b987693b444d97c9c9fe493fc8aec37d10c2f98bb92f05a8fb1ba6e742410a4986b501a2c4f398261d23c59785a47e974861697c685c349cca74b3a4e038f47b6a9745796974876a2486f16075fa54b0b3741fb11fc3629104e09d755fc24ff2745f212cb125260fd89d96161383a0347a640fddd16b2c0b5b8cc7a1e1f853d20f468f4bc031b8b675f4949d078cc642f9086c963d0ce9d48b780e8e4301d16a12d1746701038f4dc27b0c846961878bf464a7a8f402251726ff5148049cfa108068c642db43709a1c5a4e8745247164524727442de65331745a0fe892e62937b384233018b44d5c210099c5a8607424ce2310e88660084443b6090bc9611344b50e26008446e3d0485cd5039d53044916510891019698e8e169f45e0f5d1300442031f57e7439b1e45327d076d16ecb0da340307d1af9964f1f88d867b0e86df40fd81e3f6187436fa2b8bf6034390c37e605afa8c4eb0df6be4c79b5d6f861e9f6bc37e6d186c16da5b86d1a03ec1fba327f92868099287436af16b9613c86e669128493825af0b4d55786c0f852c67d89accc4714bd93e4108dc25fc1713c36af7363b446f0df864c466e996379d0dc6ff0b5224f0911e88149bf0c99283f27058c9364f07e42e5f0dc1b1f9740c33c2dd337d0dc9bad33cc37d490de035f0047e037dd11246e035899826211bbf88ff19c6e03cb2fa58913f4c8a6237d2d0d39)
(k 9 19 0x12c4a3692c4b226917e5a651487e03e18643f62fc8d4a21252fa08be7b15b22e12d3380e8cdc722d52cb681e33e15f89eaeba0c8a47fb430910cea198b03f0f038b46237004a625a1244fe4305a47251b866c7ac9c0bff861b92942412d45f2de871693810a6d741083d76c40388482031bd8f593f0d281b9fd1fbe1488c4870c9bc97da4ecb0432399f8c62ad27a18b0912d6a93652671046f168ca6d1c108c904a6094da181b0933d693b69625f499b4342c3b2e8425d070043b370307507a086c7a310cbe87a21046d436162e8fe459c008750494033390c6e0d8bf621ae887aa058954ad1af4113c0e0ff5746f8a7f03ffb3795f4911ff45ff5d1751c0f43010906aaee29fc869e08948869901131a4be255187ff9e1d85a87032e8ba0e0416d01174843c6e174023b0b3e81b38037d07e3216260782609b18df6292d4386d20a6c0442475d1b928631fb24b50e4d8650c234364e01212342741009783c7531972c500f59280f7d335d09e103cd13684a8d966318cc44a3383c0e2583f6251ff858680771a11432e86c1a0223f48e5dc50b8b83)))))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000040010000000100008004000000000000000000000000001, 0x4014401014455d5548000000000000000000000000000) :=
(br 182
(k 9 19 0x1ffd0c3b4c9d48e120269f152d04da9aa3f2597e4eb8b007c86436d4194684b7457da59adc41f8492cc76b1b464472184c2a663e11ceff0f8b40c0316898955c11bce4d32abc32e15103fdc471235b44aa504a3e89db425460ff492945b16389ad2ca3248b43e1a1aa57168051c0f434b8dccefa4591f69b05e5f4db6807341a651f334109f0883b88b46e25934e21692d041d039b81a710483ea2368c8084e6707c5a6701330432892dc4045e33afcd0010f0067d2e3e03a3e1e97179d8e21fe8ecdc9f6e96c58091d018862d01310cc430f80a5c038c834744fb89b83a0105ff068c7ac9f8b4b8f8869f711b8483ed7ab7206e820104a883435a883765624b0cdf8993893a631f2b8081e0701e5c446e03f43e71288199445416190102c85b4630f86afc09808dc5e04fad240d0cb8afe6808868198802019b86e336bd529)
(br 137
(k 8 16 0x13c9d6299c022908969741e470449d1b04852872382484cc470c88e07114b83c120be121e01004442ea39082203278ec8e0f11c240e239081f2f9a663e00b69072f0799c06244bc1e0a108f8b90380cd50fe90875ca0508e287e1908a6516874f85e1980e996d458ca19d40a1f0100f64476ba434f10d3e031e0190b2f0bc45b411659aa5bf80725c7a7e2a0b0047600c76210597817545a0ee1d2e02844f4fdb40197d280380ccc5a238b64454471f0852c167f3525c3f3252920143fd249fc1c060ac8c99032cc0687dbf863432ba48a4044f00c1c6ce545d695a2213202ad1f35c38fe08a190fb03439780647504527f10403b911071e8265c056467f7592f75ee02973b71)
(br 150
(k 9 19 0x4d0a89e561a0adb48210c9a2a1afe0941c060a3194cae026b049af15068417d6d091a41a85404d26d650053e17cae5242ffadc820180838861e25c822b80a4f5843d7a5c244600e02122566b282c2fd01e13d6d60ff1040535cf886f72fc8fedf37c8e3f37008643f970901ff6b0c929ea194d1fc195f80bd784865946d874bcc80ff89adafe048f46482d21aa29b34c97e41b84887dd2e0157014009fc56fa2a46a747dd51fa082f9149fc5720be9a82dac0d44872b90c52351720f03a080e5221cca0f67016b006521ba0804640d038dcaf511a905fd2c9f21c6fd9927d0ed2008155c024d4da4108b292dad2e00d320223a7c024d6fa6a02ca114b83c786ffb8c5fc5743dc83f47259736e2a04eca674f849eed6238c93fd64b19c62991bc3809ca0ff9ac1b95c8e29009ac1afa2b07c864674b1b01207fa6496ca9f8f1ac469fae5ee4f01806f709148083843ad462131e4b0f3b0d2fe6b5c9aa6b10d341c28a986ed65708f3526edc3543090f10c768f3593c1c960218cd7d2b90781c7a2206e49430725e184114b4ae402532b9ac9f134bc2201071b1f12e65410089a63118f80232a5c65074121c02631f6b1a46f925c6e00a8c7db57e3201c3e96510d1d)
(br 154
(k 8 15 0x12e2f34a7c1a0a8c5d2da1218c12019f4bc3962e94b04fc78466a2d01068492c3c47178ec1c2d0680931c7cf91ca203f2533d06825be5e15fa5723d6f81cdc7f108649d1054c0cd6361441c0674ae4338e03d688836971a4faa503e4a20d0a2bf46650da08ea6886d502aac20918b41a42076194b208085c5a3a4f818a41f974a45183e51e4b20968640fe8fe034b2086a681dcd268140bfeb9cd0ffc74fec50fc04012b26878028b0d934842524b72e91cae170849e1ec305e9e04a889e510d1325703654d0c45e07109aa3b4397e4ae274243c040bd3fd20607292749a039780050c249a5d1361f21e6ff0c812cd4e90817eac5359b2f721da077dcd268341501806d503c9e4db4ae84812212f896655d4d6d134c615048841ff8552e63cd8b4133)
(br 174
(br 202
(k 6 10 0x108d46236038868203e28df666328a40e6e318ce0f0495894164783421d985f62792998ce0703c1504bcc84ce44166a020b4cc164b5c8dc0e351d)
(k 9 18 0x912809fc0a09e2d25759db6c009999dd49a11c04ba3fd84be812010b06fdb92582f61b1a1c224d4119412024398ccc37199486623f59fc191f5fc333fa0a686657865f4169709d50cc295d05e09432e8a404ec149d4be641c0286c22010b01b0b8a9040afa0f90dcce1d8dca4212ee283fd81a41eb7d012d035d6050c64d5712ec62f990a60729629cac6673b08e2d5711cce760dc5a3f14b1cca0be9980883d35f44f91c117a904429a1696fe3f8154a2399c5eab0785ff239d837656f8ed0e97997d0024127078584818ea4302886028bfe327fd511d2e1106c025205031fc0a1913c060b68c323529150b505341d87f96d1a808149a4a4f802570186c010d959340a8e9700516ea005b49a0095c9a1e86131e03fc41168152c1a092680ff0054a0d1aa58149a421112d94971741fe52caf636d2685e4d329a9684e07f8040a12062e81401088141fe4d0f06e675d01d0c1fec4715033a81ca40dc840c1e05c50bfe43824cace32a381a090710c5a7502fd2ea7b8d9c3c3b16928087e0f0bec0483807543733a5cc6ba5298c1205207d23b470fd9c9d04cc071952e2d06c0a0e5d00e41010d8480a3fc92b685e070c84534258540a37f436122523268060926968a4d63e440702aacca0f188120481f2321a8071b8c85a58257d1a82e12660206e0716824471299c6f227d276d1f4cc0701c2efa0b4d03cfa0b354102207471049a4b0c81d8604a38582d1107c88ba3fdc51d))
(k 8 14 0x652683884434f9943c6eae99cc6f71b8182d19bdc84170d91fa5d0f4446b1695d3e2baeb387a5e062197407934f4941c250369a7ab1472937c9f3a8dc52470b444090d844bc1c0f3391c339687f46e29170165104f587fa07b48bc0f142ff8754332974960e049951c1e038368aa88641fb15e5737e8680612df2f01f1535fc01c5a1e4a114e834120306e14b595cba06ce3381c4b8a194220e754701))))))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000010000040100008004004000000000000000000000001, 0x400014401010455d5548000000000000000000000000000) :=
(br 88
(k 6 11 0x609fce5a22b90dc29607c98aedd3f90c8c03038a4dea62512c051b89a4b4972a180998c129202373b00f4d33d7b79862b67a9839c12515)
(br 176
(k 8 16 0x1f4546681c2d2da20ec94ce723283f67b790053277c8ffa47a5e2c1d808df347c3b01e03871d8042f1d80a0272afb8101452010d2274082934020e1f0770e1e1218ccea24b21c0f0ff8f8ce07d9041f0914c7e391e8ada95c29add5d3e073700c87b9024046d2580c4b1c9b8a8282bdf8aefe07373c93902671e93e8f209d8947336838d8673c8a9047a3c8781c4417e98c0f4bb38f57207a5c94748c1da5c1f94b07ec6ba2d042b0794c821b318a9264b2523104a20dc0a0e4612438443a970c60204b99e70411c3ee8c618c548ea29d04e6846374b81e2c7c1d2fcdf90aa087c0a3c8540a6723049cf08050dc1f679030ce7f149e4093fe68187403149e4c1148f48e067c17fc0cbc0f3be5)
(k 9 17 0x479fce43b65904fae16e895821e44b1e7f248ac5f2460090c6e008dfac3790c1e39e13285f22b89f641039b837031b7d09092124b0031e095181074098dc2e7f234b00332059bcca3981f69e2b570ae17ef25052ae253f11c23b8d669211b5dfd028665194026f4fcc94a0b1fa98ca8125071aa9224cf91cfe261213a3f008492c15c04244a29510308f815b81b79fce4144b159a42b34877342b00db44ec63183fd238acf4c22605a4c3082c5f205130021b1f797f074ca630280a9a1c87c7ac3308987d3c839bc010b8f8ddfc052682646e53789a6ed23844cde269fc0537b4818debc230142fd9185a043d4c89f20f268fb6a882e02985a41491d953e6107e05431953f32020e0a7860e010789e36de0624f6d21808f83f69318ca02fb839b848ca1184e721d8f13fa0ff2500c0e1fc9ce3f918da0ad247e0fe14087c24c124b3887030f8a42ec60f8ac2b1780e2f1592f348c4ff83f23d7bb95444c04477094d6e81373b15)))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000010000040100008004000000000000000000000000001, 0x400014401010455d5548004000000000000000000000000) :=
(br 178
(k 9 20 0x6749966372587754f61392c4ff30aff0403f37faa7b8f0045e1d1b9887c0313e6f4790c3f267af9f7541d8dc64c4963cbda881d3d84f93ea4e0868e54b688ac627d0fee8474f90c311f0fc9bc0103964de6e2f3d8480fc94984761c9bc319daf464960213b5e32220ff43b218c9b8222e40c6c6e6204bd8798f1d032220c8087439072322b733ed78828f60af806121d83c067d313da88593792c3202dd03b13128c8d822010057c921a3787c4301090bc925c8bc1a21a888800f79b40c9236627b0de510ff63d820f2f4c403eaae5662f23f4c2f6378643474545f2478762521c01acd4754f71e184032610fc22312be97c9c24992b8111bb5c0cf20151ea9ecace41d0d5930321c21ebd84dfaa027b1b84a4899313d84398a7cdff153dc7b747c1f0bf4a3c10dafaa2090dad2b51e254c86f03cc95c0c571721852190793a07e4558c30818983083c79289f2b802176f15d440c57370a4b2870993ec86065bcfa37865cc2953128384ea85e870195b84838b2f71490b7b05ec00ea8ce15bbc861217e944324b6f007aa19370d05003011bee7c1b85c8d5e3c97f64151824370dc3a415f5eabc8e7c09a586fee0097e4ec3c818dc3a47e5d52183ae50290dedac06a8896170683c141fe82e0f088dc023ed6198b)
(br 154
(k 9 19 0x8eb73fe8fc7ab913c9a0e59064528263415c79fe8c339a6e8ae318ecbd2b84d7c8f55c2d6ad2dca2a51ca74392e4c47a562a31a74e60e6a2829de100c620ba361d3e3d0cde9f83711c8fb3b03fd7c194ed1ab48d15a747a2a259564f758a24b1519274f403093f6d3acc6375696a53798cd4c9e55a6b1307dc8ed79899ec3c58086d5103fd463482364afb5a3925360b96b4153006745113e6b410081e6b43b98d1c89d8b119e8a8012c9e57a46004975cb5b042b16a29602c960ab6af44c3d9d268c8cf91cab482171e83157d8a868e87f072c8ece95eae4ae319aa0fc95d0f66b20721c06076d011e42fd5c8f474477b2f14d3a4e8e479b91ff45413269b57a9d28a5813b9748c8e621936e4c4289042dc27906832038746e4d49068a826218c61c179fcd03cae69ad35c589a104150d4308457da750cd6da06a99a7a4fc0d25c4d7a8708d5b167a2201c3b1e37688198d1ca7407371662903ac84c44f72384c779c39069e4a24126c56416b73035160f4234ad6150df64906885663b134b11fe148748613088027e31871d852121f860a80ff49e882a1db59fd2c17daf41c9192cd63115049597a091900c2a208842496a36d0b212172b20715c13f81a033fbd8da232bd68528711c772ed65e4383432459acd22f18dc826793d11054d6875c93e0e591d9b813269e5a48e0d31826f7c31d1b)
(br 202
(k 9 20 0xff24f82a094fb1c78b5399180673264fa58076145a882fcea8c4c64b4701ca2210697a490adcab4ce8b6f194c26f0435e8484ebc0ff29839ba31866bccd7592754cd3102e3d5b896b257dd3afdecc09c243f63cd6a97e4ecdb1493c625ec68f472188524b07c685c723d3b151844ff8bf27633b7d6958b701399ca0aea8048e0cde813ba12c339aad0d1d6391e80584120df7590e7bef70717d5a3f3199c620ec7ff56b34ae12a3164e63080a8ca609df4e40905a8818f4b70584f7a0e2746472731eab436bc0482c49071c938349667c310dee0d37cd24b26838c454acdc1182c0c0e09d9403391bc2c07fe4ca20b009bd8439e1268486e074b00c21098481dfc0113806720726ee84b328380ea5371501c2885a951e4b158b1fc1f8ff4ae99373386e070103fd1ffcf7eee56f19051af2fb7995c207fb5e0f67098fa51024335e9f0a9289f2385c1f5e9a09afec1cf11a586828b20198425460d0c98c969f0c5164b4701c076f15baac28b1891cac0380e4a576f238280eb903263615912dcc252cb79b8270afba2dbe6f95cae5c6c45a3c65d607f95a25b09f54a395106832e0a88ca1a19051d)
(br 218
(k 8 18 0x64a63d038f25e03cf795f22a27658663c8c1392c55d6195101e3923ad0ce07ad24864191ca18620f470647d36e6ab472de12020c802191392462123bc86121539372748625d18029d31934122a2488cc434032349f1c8a80872224b07a6e334ec06bc4b00c5b5808916d7decb230e464131888c2a120aa8db401318641c4b4988b2f1bcb83b03310d1b00c1b8cb99bc0212c0d826b1bd286efa3781cfa6d10c5125819bc8ca56ea3c96396b1bc026d191846b030d70e6f820b914cf9bc8e3c339a2a01c2b8540c0e02c2478a50c3901def5ede128b02509ea95c0c1e4327c867e8b0d05)
(br 146
(k 9 17 0x3ee889c9b0b27d1e018dd248607d9c9342421018e4230b9aa13c30d84cd78185c7e021275406de12038dd2d841864d4a4d2947e61390ff94a49818fc1f61fc6f26b75293737743d1c81f67f08c164d04ce43703bf8489544231589401019bc1ff01c998f2b83f014ffa892c2c4302413d51fab894e46411a8c370194d479a5607d823fd66b90710a188f252996efbaa990fc32432356ea602c23e934160fe4e122b358e4631291c7d28a88f4b568943fa3c04230ca589734230f544236b0c8360597cd6461ea88640c2310c99219ff34d6167d0107aca491fc19cd0b370be466f304fe4323c0ff490b21156d0c20e6f4793ed64f985b20b0bcb2610f544dc1ea385d1ede2b160040e1909d797c7b37b3544190c387010384ebc4f8dc0e09ad251860fb6688c4aa7aa0dcce2699c8ede1bcfd7ab82e2fc83cc30de4d07c9946bdfdba860264d33818f42f5e0708d7d2c0f8b27c014fc386e474f8045fd618120faa27c1d0c1b99c52ca9f573f0d)
(k 8 18 0xf239974f9840c7a3c81fa0d1715c86423083821033781cf2064079a1a5e0c5fc466c848e4191848c60939ca8839410cc7846510c85909b0c8efe8f0bf246510ce6a58081fc9d84db21186894190848d0c80832239a960c8463c6c0cbaef4f23ca88008c938383474271fdb21a32476438c97d839a9611627eb3fb34da32a21449e6cdc368f4d24617f87f211518e4410d85f200b68ed1d806f4c232234b0865e7901e9d6106412236d3e80a88f28b039844f90c536a595e80c78008cc780e79511d0327945b75822330a58c223258e4b27f064122333b69f544dc54309be3c6137a8a2d460564d460a8dd44e41a1b83526b404c4b7aa5369452c7f498251e513902436af4551625930676d1c8aa887f94b236b))))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000040000010000000100008004000000000000000000000000001, 0x400014401410455d5548000000000000000000000000000) :=
(br 178
(k 8 17 0xad261925817c9683c3a19db0374f91c0c32bd330688629108d46e0a645320606f222f1881a6486465a2e4ba17cb3436392d4b2508c325960af40d5e8b396231517a024113f22d20838a4654faf40ccd8c132430d1681e8d7b9a261b86c0f15036060720b6af43a018042a018d4030c8ab6af64c0f59ae4078b9f34c9a949ec5a5e1d234488181c5a47ea34ae52ba4cabd0e5d373301fa1d5081d5099dea445f21212a8c562442404895b5057a0098c0e031194212bd02486bd2b258a8be63c004c6bb2232cc83fd4f84cc61d0cb38c48f7511fe9937ad49)
(k 9 22 0x4b1c8be4fa152f44a391917afa5e9744a661201e083933ed72664b2d4913cf21986625792486413aa0a90466209e4b50c33d94d0de9f169947e9ad60df854270822a22516835e409679b40c41f462a0784837845795c4a120693facf0bfc564c2cd0cb41218846f4168d8f402230ba2d23250c8aebd09e18f0a13285f21211118aa8c1fe088540701d35fc0799532bd2f41e2f91293849724b02ff03fc544a8f07fc2f9e12d0521711078f626abd7454375c5e89b5eababe4c4612db659854a4b16896190060107d8b44e8c2a723dd6a4829169bcbcba219d57a9f010c2471bab8ca474f986f42d30cc8483f2e8c4045c86c0c2e0d29036024f84ca75d8c0103c125a170fc626e00932430b968626fae4a6656054a20d054d64312a5994032d07fd111e86dfd3401c2e1b9298c5fe97d2602fa9100c0e0ff8072382667f0046e04e3301e4e2f96d915081eaeba3543e7c17838dc1988e5e5d914c95c85bc5738c3347c88be46e17e46e0fb650906557cad49a2f9134034c8528666fa11ccc2a2919c5e4d12972668f17cc896833b690c5f22503ec16b863c1e4b1502f9091692f5cfa8224c1fae9100c4317f485d22395c861e661a07426a12d0a9fc1a729205a07b2999048fd71ca481fd1e43765331f5445a9ac26a0c4dd1e1b826438f01c6e2d01c122a4f81ccd5aca2f4724d0331002b32fcab43d24d619534073a86c9a079d4cc2e4cc2a7ff0ccca310ab181e5f901174ae9903854dc19878b4723a926b35b1))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000050100000100008004000000000000000000000000001, 0x400400014401410455d5548000000000000000000000000000) :=
(br 98
(k 8 17 0x23f4148bcba0191331b5960dc47629085602660b842020ff250a43fb159b596c62a169c84b234105d3402c78e63f3326847811cb48471a4ae52664dd508e6f2e50e526722244ba373347b68480517bbc966304ab89434e5628bc721bf606643158e66273692934122b8943482149341a41338021291751220121974cd1ede1e00814526d2c5a429478050c1787fa1087f4da668f910166437028468d09f94b430112d04d2996307)
(k 9 17 0x2698df4d5c110cc625330caf4148ddb58a010dd857a1201cdafacb05c0e2fd9f4db1e4d042664cb3852190ac4a198f56b058c9a2a5e94ac13326848ae0f12b34033a9bd34124b0d0510c41bd12866ad02849841a148c4ba0d30968410cc78cc1d2d0695c2781c9c07eab45aae748662b27430910d7a2f4cc9c0ace025b4432d5e83494330c9045a2b4d7da12657a2d00a663a0af4a2727fccc2c10506b2419ab58405590c834ac2405253900a895e6661219a0b68057a05f21136864731ec10699cf55e81c2ec11c834cc278181c33d29fe41a120b225e85ac13352934baad0861a0919cae092e4cf7a252b4ae315eb0808b20ccfc637a12c664f9690c48fd21ab9b95d880ff45c320dfb861e03332581fd91c5c020dfa961fe9b4fa5a19db0525a015e879808a454294fc802292d330053e1d3e965058c3a98a060f368dc170c6020503bd004fa5a66198e40a964a5e87f6014cc3c2d2cb1894340ff89cfa0766814804cd8d8a5cb14066136929645437ebbc4b632c8943473822f49c290086f7b0740b1a874701452016acf9aaaf3d878dc33dc91c578d1b9a4b3488850d74cc2421968644f83834cc1b97454023918b623681d1cde66123d9759cbd4cc9833188081733008b574995e9b9280a0105212053a8641baa430f2b81))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000450000000100008004000000000000000000000000001, 0x400400015401410455d5548000000000000000000000000000) :=
(br 192
(k 8 16 0x3a41482352e838b2b903036e91c829280a8daac437a028f802deac9c8d427f88898410a9a41c348be4c2262519173c2a12d11a9ebd1745a1a8b4df6b90714862b9168040c2445f2a3234ab078846abe462a17c540a73258c80fc938be1115bd1309e1d02be904c13a9726200785225243122023d24402060c5722ff519049c5f25abd256d0546acb2f8cb0505c070b858ab1806cb5eb0c94098e4144a3218d5c2f431740f1e9df27b4317c96958c213239bc6f5e823070ca1887c231787044a4e27f15de430e6e95cc9a79c81f03b48945abd35405c200815d20f1746a7b4ffa18be4472f6e45248c3916708f8f6860d81ff5080948ab6848529f08494120bcffe2fc9d46f019b44fb1b45fa759f09f03050fa3f4014f826ba093b2bad)
(br 160
(k 8 14 0xd8a41e2a0d263572181c8203886422ff01b535f57848ae6a8cb9044021f431744757030041cb90de454607098be52cef07fb321085332572081d8c0183d5c679917cae991f09012677b1b8a4019bf48e093498d740395c842204979ac883e69318642e588441c04d7a34621e861a9a46b938488c9f7d26463210bf23757a3a7cb92f032340246ae8c43c94cc0bc2ffae80e6f9a2a0bc25030b8f60f9a969915caf093180217119285d090b8043c9907332b)
(br 112
(k 9 17 0x1f43600d7b424e370d4d2084d43ebed13e86e360d8dc1f9118745f4110cd49f341a867ccd21490c1d6917c802690e86c4a2e9b80eaf1b80cd45b897cc037d3ccd7349e4c1f1c8d24f4d8ba726e279bc022fd723401613d86fd6291cd21bf645740148c38ce476f08735214faac5fea6ce4617bf303074ba1f3780c03af3951607cbc1fa5d004761c3c030429e07d89f60106f2193b49cc6103f3104df165e170167caf149848e870f07330042f9174cc6911894128093e27f57ccbd8b05167340703ed626f26348a4cc873797a379f06e01cd19af51c0c9c251b8c307128dc21948144b424e01c265705558d23483847eb495d32bd0327931bc0246a7c03e61bda41cccbc2f53c6885e85f423fa8dc2e4f2647f4cc6aaf4c217355360b03fc479a0993c98cfcce407f8159301087e65d578526f2f2b99879585d47ea64471b854bf21f11fa9970869628187cae5f95081c14136d06e4eab1c8ba9f149a48e149740fb13ec025ec5030741f4f628a55e1e03c428e5082a7c6e0e678237848818ec7fa635d0e817e42f9d52f05ec5032c89ff1da1cb20eba9f290a46f69179853e45974661d3b4c9b826c0c6e72259305ad)
(k 9 20 0xdcc2578183c18879bf49f3091d7a2f4e42299030043f6c4117a9e029b8bfc614f8dce6b90363004378093e6f750f08e02670285c420085d3e48edae8189f628190cdc0067c0c437a4a278dc8e9f070ecea218dc757a47258d24115b3c1a063e602730f8a4294fc99b18050057a6e3787998ac964a1b8c23707338942c271582e908a814b94c838525d12af4860296260573e80802274f151c810809bd9e29251cb6c3c9f070f9993e414b0053e160550c6e1f678356415138de072f442be0d3d85f98b2e476435d4b1304cc6bd0680a965f128273ab3c045ff1e80b7a1656cfb1905417808847a3495c7675154b1c857031d9d4472ea58681fe0085c0e3489fa2a0f8d4355589ff9a1a2317431295c85f9398a47c290d33630a447628ba9f0d031848ec57509e662e58c8e4f62819bb3847188a4148bc62c55d239840c30808a5d4188090fb148bf24f62819b9992c720d25c1))))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000050000000100008004000000000000000000000000001, 0x400404015501410455d5548000000000000000000000000000) :=
(br 184
(k 9 19 0x42e072b138a90403eef4e9109847cba0a85c421f3706dde2f1f8bdcd2f4fc62230ecac1a0fb10e7fd069847c0c748f9744e21075880e23139a80e018882a5816311aa94c2004d44e050152e0293cbd560eda65811028185c0e2a561884482b10b1bd4b30ac8140f460f9f46d15838cc7807499a97432748065d1a908734303f4ea1e0f82c64144e02e060687e5d1f07110991b031741cbc2705005171ec98781f03e4bc1e83460ec0ce90d844752b150590b213e82a2e32bd20c7a680cf3bbc2ff65a8c542ec99f41e1a038f4020f184ba423e044d2ed0fa8c542c6a07c119f0101c1401390022a008fd7a320d028e4bc23b36c4070e50c423e055d0722a6582c344e6a962603c973087c1e377489cac540a7487c42019861ee903dd2da4d1b8149ab6a2c1a196890e683e4d17f49e03908280501efa57c2913689a0183df4d49c0f399316436ab079f40789c7205e12b1ae7d0f1089db40ac043c364d028e4d4432bc6d03958ba3fc20f9ca05471fecb91db789a3b07352f8f09)
(br 88
(k 9 16 0xdec40990c057a3d2097b42b1192fa58136d07ff8705934732610c44be3933a452cde12b44c10be41f2191a2230caf52222964ff00607937d0ea030f748ce173918237872e9bc84cc143d078c423e5b46c56b251772e911198bd071884406216317472199088e1e263e004be27ce58260a3108422218a58c088998c5f666198dc0fe8145d1fee28b533817aca4de9a13c4f913393500e0a5e91c331a839786f2f7500d7439088d4ba0201794bd27ce629379740c441d805756605219d43c62ce7982c3e02a4c4ff06c0fc27da30dc6aaf2c95c4b0387f0455341705c0be08aa584bdc8ecce11033303b195813fe4d860aad008f336818052266007ffcca414ccda0b19a663e420b25ebd1f05d5802352689b2fc882e572b04fbb9628a47ccc3c57c9b442b1269f97d13e4afa5333909)
(br 112
(k 9 19 0x7d058383e9e11ddeed028187ccc14dda82591f0382c0a3a0061f3b1beccc0ead0580807c8a9b55a33370dc7aeba943e0b05568763f0e99a68da07268bff7381c9b2600e27cf09857afa1f33ab17c1d052d2731bd741c0219a109e29691285db974a6864141483a0526b498c1c024686caeb57d35017aa0283fb5e7b00466055d1d40a094ae66fa373503037c85f6d21903e62c0ff00a0fe97785f47d330ae06291290c0e6a564e2e504b26f008ac2ff41c9e6f08e57308aabd341407ab1aa47e8d45f22f6e534018053c6fb30c020e7681cd4ac9cc111c526a2c8f9d843073aaf46083bd83b2917fd7a4db30a43b50a1c9c1fb9aad8f004430a4bf2ba0cc323f43438ea0526ae800d0816e47a87292f0ba474f1fcb84337b15a4087225f7287290bd23b78647e5e0be466ba0d50e5e47296d1300a35610c25e19a3ae8c5359721c526e06508de1b1b8070536aeaf535646684d2e66591f210065d008df64ee9218051ab08524d199d5743a97a19085e9d4425e86870bfeba613b0a429210ec2ba197ac874df9448a851686471d984ea03208073523984eade0186f03670208f4d5b5622b1d83e1ae8ed41378e89ff04f07e4ba2b9ab6b4505263a22cfa2fc95dbf72c509f2c507c8a4cc7c27f089e6a610f9c64f198719f8a89e1fd939a81f61f6d0662fca1ad44a560f8861f238753cec3502a865675af052d51dab4bf2070de520fd87010f1740200d3c3a1b885bc520a66af4be1ce6c9f4a3e3d744033a8ba1fdb6c668eae23021a7d3e4c32330564de802d687e5d5780f6b5cdec20ae02c2695e97ab26e563539)
(br 192
(k 8 19 0x4f844110b1ca5c9c1285e6dea94071e80fd3900c260711050854b620444a16390ab084f90888401038858c7c471284ec61289c9fe6a32c2a4e820f85eef34817c9083c21355587d7c54008849f2062111f0c42c0454018057a2f9658bfe3e8abb504bd21c0ca58db405308d59a1783c2239151624e31529846a750b81c112581c1b0b81c2c558c27af4c2051a8080acb3d252b04ac200ad437d8a4540adb5a0781c724d2440a250143e2609bb40e1f3d00ec61f416d1b4561d9c8b2ab0b92c82c628562024a4d6100e161d8f41f42178f80ab10f93472c24226822211f004c2c5a11c26d0b418b19)
(k 9 21 0x1ca913088cfa4d12c147226a4c45de92c3d8d03b6d630d85d279a2a23208e47c375e882171d0dd7a34af49c1cbd1388494a34d0ec09f676ab7497844047a1b49c844c0fe42f9459397a5d33e689e210a9897a312f516071b50c9c5fac1a15882ffc5b3d7a135888208aac6217a309887347c1e80e57ede888280e051ffc1b81d64826f27610b0ce4d7d7a895264b06205a322c2e750393b342c46560e91c320081c26c92b17814010b8644418808440e251084e11285f40181cbe4414310d85cbe670384c5e1104c7d636786e1725272b2317442b10e82f07838ba0637087153c7d0784f038d83225210b99c221384cce1e2fd6f1665d03885220646e085d7a038441e23f406c15290828030b8de440710bac4d7399c2e637dcd35290a43fd339f410d5f2e729be8436d5e97f7ae31630c57a8edb3081b0ff44c8edb5f03c42915e9282531908255febe8bfb0fecc762931b4be252788c96261bc862f904a132f338441efa01e8e4adb0998ec734d40458eb85fd7d1f40e171f5ae07cf597ec4a0453e673f2785c621f4945f90f012b1517a42438d804011480262110045242c614805d200988441b0885d342626878c6c12107c8f89e50974ec0a21008a1bd06e2117ed286e0510b0b39c89f4b9840c2a3ea94c2077987534720181118a945fe03cd2c57a07da2c8b17eb5d34723e674133)))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000010000000100008004000000000000000000000000001, 0x455d5548000000000000000000000000000) :=
(br 168
(br 152
(k 7 17 0x4d0e2496380af4644a268f629249c46554711547a015106ec83fe0ba023738894aa4f52a303292931c64151a4c05c42353a3727388ca8d882355309c40d10c992986af4441c7a792b1245e5d309c40580aa8ea473c8ac4cd408de4cd5206aa864154cd4c4a094864d0b214c85233209445679110706607193c91c0103a489c188e04e0e41964dcac82927181)
(br 158
(k 9 18 0x1dfcf4546607a4635511081d5310a69c42d2ec1cf24a0cec51a88c0a2a02bc93998782e8388d2f2e898627117e45fd62a01c545f9238c4ea00bc998666e3acbc6e33df02eb7fd44e24d152745a790beccc3cec2c839d4420846a463d3fbc82e5c1d3ad623f4ea8814752681eec7f7115964710022115058786e2102ac9420e79251f42493a0259153c93998b81d9d7d44c01174ec87171ba882f07bc85c0fd08e13013a9d886ec37711e405c701e3b0280847bb02bc8dd44057125284023c8020f3f3aabcba2600aaef2375912e01108999eeccce405c4286572d02fbb218cc04ea7600866e57505e99013a9d898c503f5426213458bc255d31ac80a38b19b8e21789934318ad5e025d3b23d8a730ec560b0100a2a3b05ae92838c8b305c021c8ad09249d0450c5accb339165ca21038b8792f728c77c790840f92b8e52243150f042264d1581fa014bc1e0e371955)
(br 135
(k 9 19 0x9421b78dc3487099c828791d598dc8709a640c838dc9415c4971b876377101c077b14b7cf20aa148a88576888c3b6f88c0a2af25e8dc1c8455de4e33a00d08e53880a48051b8ec6471070bb197aab3c81405389e446151b8b8054e8a9e4f494ac1081c4a373c82afd226603239495e9fc397954808f4662a43b24de895c4388a865440e42eae25792b07da87242840e4a4e2b9057a1298cae0ae20291fe8b50a8817068847279548299805793193e732483429c3bd04d7b3238a74e61109a1813bd3d08c92371e805524a56aa2847aaa052f431b34ec8ee205378bd21868df6aa026ab25ee550f5ee4a13ed9ac7288f4e4dc1da18326f058dd525525070aa160bbaa4a990507b25c331b88379541a0a4a3b510177b548e414cc84370080a55208e41a00b1bb45c7615cdc76bd239bc8676c4332a8442b198e21a3b17208567a2c566f7319748e911f8e22ea93b01019128b9049d8e2108b78c6c7198e2052ea3d422f2523caa2a508cd041c599541f6df47bc8aa050ec9e411bf43b1ede4825e8b9188e1fb270461902c7b7f9c9b2107a211300803b6110eca4011d8857a2f8e02826e52b91d8fb61708b79c876036a5421107094328f3d014b30290c040e2e128356a421dbc837d8ec04a233015e5660b391e44f068c8cd3682e7760e221493d821493d9c8a44c1c524048221124dc52c66ebc8a279139670e2e10a1cde0717a373979330c48e5d044a4de7b08ccc0e7903a762917bb81)
closed0_0)))
(br 152
closed0_1
(br 166
(br 158
(k 4 9 0xd42e4b152c99824597f04a2a0919)
(br 162
closed0_2
(br 186
closed0_3
(br 144
closed0_4
closed0_5))))
(br 162
(br 158
closed0_6
(br 178
closed0_7
(br 148
closed0_8
(br 154
closed0_9
(br 150
(k 9 18 0x76c849b46a00c523509a90bf419a160642320784cb2379941c42049bd442a1a2dd1a593986904609ac8de60d3503fb54da08146d00d040d17731eadc0142db23d2bf434aea4468f46aa932828bf479aa59a8f0bf042c054181f21549868df7e8b1914416058d4ac019fb69e55c046f3cac4a928e5c07170d0a8647403b64351e009040a2500d46d90da9006230586a2c64011d00f52193948e292a432b90b338085ff1d95dca5e1d6f3c8d80a07e8ecf21d1ec5121aa4043b6e20936053580b2741010e9e5cc560431ec103f40c02849040402b98d8023a6a0a9656e730dea215051e47434e410b5db2464d36879009a9c8a2833c8ce4d3c81d94568598ea46eb3964f2721a36834098340ea47282069041190964820d0b1c8c8030688465b279064e441a96f11)
(br 94
(k 9 20 0x2b1561b33a78c8292d2188453e911c5aa909331b6be513d98e596debbc8940063605010b9d546b73c862e15f9e4b49c2dd4c9c9ea224dda2d050581e009d89b57aa40c1e1d31dca629e2dc0c3a75008025906d241f973ed270e6531da3ed6aa212004ba0b08801a923ecbe11c714da49d04253d8d23f9150e7dac76d8549e0105402820043154f6819d423f0b3c927611c0cb4247789c0d5ae1209459c168055fdd2770bc998110091b6dd60584617fbd45af27528c063c0f904c5f07e52e317916476310104d3ec770a89995d28412509402261d015ac4f0ba4ce6c7078744f01090043a131290401092d03f0347f84e3d5782f2c47f9e49403f14862a02411262717ec54443c9a58e16db1e4024a3a0f5731f8d36a060a12a207afc3a279284e8212b5d49a826b70a85f578d7ccc7398bed1355133432818b4ea09af14454f2560a009d40fdb1ce6a23a0a9e47a049e5ccbc00817640940c141fb51014ad74ef2e8c4f20554526a96c9decf6e3cb988857814a217fa97a40c054d8e8ec01004b20096777a4549f964ea57399d8987eb30e95e235d18812f6ce0b43f62f8c4ade4cc433dba47a590ac667b0156e333ff313e4423840b523367056db0299b3de40125a30d)
(br 88
closed0_10
closed0_11)))))))
(br 144
(br 154
closed0_12
closed0_13)
(br 186
(br 142
(k 9 21 0x288d1e17d00f923a5128221d90c2e51cd08fd21894039a469600c0e223f1386d340b80c44621f1d2965106cae110043cc4ac43678c47e0b0ec37463eb3c4a1feb710d00c768b02fb67a597e813ed18411d00a8af8fc01a890cd52f8f6947e6a8fc540f6a8fc94ac05a58544117d93faa3f4d6b1440f4b10afc3d058367b90c46e21a7e3de7c1e43234d211079598bf80b4b13966e2144fe15d519e9662f50761167a3b0c9a151394516e234822866b0083493e42dde34af91807e42dde31233f8a95d2806311d801a64633e3b512b8108c1b00436462d1e934e3c20bc62012b8110dea7f1682bec797ea50fa050f258a8977581f3c2275f9580f0b9190e4a2b82efa6393814232b0010dc69185c3fb4e93b8e264bff232120eed28962315df9a22325f2806470bcac238dc8c3ed64f92c6e2121dfeaaf8437d2b803fea1b3dd7d4b8b8025c9ba7697031b25c84c41295c132f3383c040997a5c62366e81c5c131f3f0540a2b2f82d4fc81e4c82fd4fcaf9585e1121829192c0280c2087afe68c47c344b17c6ff5990c7609fabe314b3355a37c86203231f17e81fec3e4bcd5f6b8133)
(br 178
(k 9 17 0x6070167511a5f0867510ff98e17078085232a8c461ff6b6e80089d440e4765091443427424013d511918c0f171086c233180701e28a45c031b01cc6ea19ca48e422a08c0c6ef30391c1ff0903c09c5148138e1b8b4a2461a666280247628a41c1a0a4ceea0afbc8e6303038c60f0d33017f8181c02560bf447574c9cac65c83a5894290bacd1481b3814b197c0c0e07fdc2cd0043c0e2a0d6ff998b94f008a4e50050d2c4cb4033488c05e90783710c6f8a9e016d1280207b148e011b8380e0f2d15d0e3495c76ba06661231816123505f631be998165c968cd2d05244f8bcccc30ccec331920801e929631726626d327fd4f8f57206798ad8a4eb146220a7804cc3c244b175721d8095898f83d01b644e16472647c0a0088d01208c8063e1221c0c01148348600fb8c87d2c1ffc0fd4921c5e371f07f85fcfe8a1c41148146a235100652411b81615014b056054b11d045fa1ba1ce707b74966a3e0fc5b5b8812b692d241bf47d5a588f44a171d9581e1d818356d46904a2f51f0910c3fda48150e5a0b524e2258ac4b15a38c431713b05f2060ad8c123e32021280a2b690edeee201d0c061f10c061f07c04acbc432db9062868b04ae41f00cbad221a383c0f0f9795e280bc1f545d49189c494116327c4721af87a3b1f208980a1b00a1115208989402b483f20104a17008a95a890e472d35298f)
closed0_14))
(br 150
(br 98
closed0_15
closed0_16)
(br 198
closed0_17
(br 174
(br 164
closed0_18
(br 178
closed0_19
(br 160
(k 9 24 0x65f1ba8c1b908e43ac2086c62ff20b6c4a093946200454822504a1be87603885b4c20ed22066f911cce7214a0801149858c26190268e6791004c272414fc8545589af8ce120542f23e1309286304cc632465f0a8c24a410b8250ccc3791cce313b19e444a611ca952c070247a071d08462361102e412711fb9a96ad0ba106fb0dfe022a7310c6fb191482a26078022f3f03e436122195c127b648c43b0058c0f178488ff038c4c6879a0ec8626ad39330df621809ccc2a514876433089a58f8613779904327d1f404bea4486660b35c16c34208499031b07829150c8887f9308bb62663e9a308bc1e0dc5e088c4040d5c292385e0133188ba2f188f9427523b14dec27603cc812284fc626d0118cc22698c7c322237003824de6ffbeb6d094a611f33430bc0e430bc24432580802378040cffe013432f3383c0401038880e6e7e0f40286252e4ec0f575d03cae670d8e4c784ac1300c2a5f1c84c2e8784462397d330a4269601a081883e5f4ba4156a682f313d81c090a58c9a0f09ab8620112c2a75b681d74ec3109f2394b0a4136f17462026333432b0f6c91f58b3437410b0d005826726a4400979341c721bc461f01132c4488be59a02110383901088993852230181c04c5f276098fa4446020900717f8097446290042223134b04c46092b02534011c3225e0d9889a2239278f0de67b14885d0300d1c04012b8a4dc63128541237ae6442e7345f200c04df22425cf497801631f44e2a0d310ae27232688826e9088c47ccc3d39894d23e93801250ed9cc41398d2c66222088cb527391d35)
closed0_20)))
(k 9 21 0x38f5d25e219093bb2134a6df50a21e9d4b0213509359b59457994240181c2497c200c0e2a0a40fb0f41cbc24d401b5c55b5fd7a3e9043a12cca051d517948879588a8af3d6296544121e9d40e32848e87d3c90412fe1d1b15e7a01de47405095686cbd843d0b82f7b1f904ba36078179d5583e94fa6d6b1846a398c45e031b07972590d84e8a9becb3da5ca7c53349651a9d150da78e884241b43cf4123988217399e417972387964472eb2882cb3ca8cc475447c0495e7c86993340737d09782e5703fc3d6d048f9325d1da44f2028765e91071b2d22c090b8e80e2f1287c15221645921049442c3e1642cfa23978244a36c2320a4e65a790f2d26b5e86a0161545b0a885e5a354b5307062060cb1d5a3e0535c290b2d5e853a316815e45c0651c145a9748af4f23c8140e99629645b662f12cf2ad1f2111))))))))))

private theorem closed1_0 : ClosedState 0 238 (0x200000000000000001000000100008004040000000000000000000000001, 0x100000000455d5548000000000000000000000000000) :=
(br 100
(k 8 20 0x98eaaa61254912a9db624f07a8c752461054aa0f0e8ffc26b128fe676cb74d6252f91c5a4e3f85ba9946e7983124667137caa0fdb5c168b239c44c3b425f8844345324b407ea1c6efe4a9154d7a299fdc44a41924fe71613c8398a038b644fe244420ec209b885a278b4548a5f06c846eaa358741f99ab94c3f2b94e0de74c2d488432f2285e4591359741c718f462291096a6c3c7965bb)
(br 103
(k 8 16 0x2b2893c9d0d22aa88e00a1eed0dbf83ba6a6bb0ac94caf20345b45054a2cf02a16a6797112aa84fb1e5c443b243655fd1e25c3fe03f5920ae9aa836599d4361a748abf97838051312a551a3fa1ceb5e1748a791282b4c0523ec5e854a81c55252e8a948ea14c4a1eb685972101cdc48a75763501c1ea64e90a17532ec94931e2a1dd92670f108debc7901cf20b454e8d9683884c351556210420b1f9144c56fe0841744cabbbd)
(k 9 19 0x3b076e85c1a0a83e4b117d8992b8687b294bb7c54140885d4cae560740a1a33014859401ea60edf328ae985d2bb889f6311d9d41fd814321ddd9443c05e2a333a492743c7b5986fd49116490d1902f8b150c88a921ede3721056830281f2a19dd8680b3bb883ca23d4660b766e80a955d86a281e1122cc5191b2f0574c3325d76951b3990f38150b8281b5b8a8ac64940dd24a44f1fb4c5f2e0536c05291f92e221ea60e04f5307157955064df2e94c860e7500a1e00fd43bec194c0a0e028162e9aa1484eade920260a0ee23e8145e71371aa1e0fc220553070440e2ef20d82959926e5bcf23c814199d39878eac5029e45c6e0282f27028d80fd02a5435a621e785ef203cf28bb94c8dca13ccba983aabf92ac507fa5131aa9e40a2a81436f63d84a5706c2c1aaa61028c8e68d199e42f02bd847469ffd0eba235449e334e9bebc3c0d3982ca24709502bb93ed2e3175015e45c050145619950bb2a167904f050b82d6e110d066110d3f016490d733144714b14ec6c1b79e70c5556498454f22b25092271582cfc9e0502afe052482d421e0ae9a98380d6e51b423d8c86faf3d87908110a625054ab79cc9577a10703de6ecb4bb3c8f20d6481f6bb05954c437319e5c40a11052162b4b864fe03ecec4a228a6252b05978321505ee444068cb5ca67fb13d432530fc2e56e2bb070a4472e8b9d5766c83415190f62b76267d21bd)))

private theorem closed1_1 : ClosedState 0 238 (0x200000000000000001000010100008004000000000000000000000000001, 0x100000000455d5548040000000000000000000000000) :=
(br 150
(k 9 17 0xaa32721cc64924a2093c2ff5b8a898011e9f85c4950a09141a1fc92821b089cd26451048b43ea0380e4e79588f4004223dc393151e4d6016fa28b6450d231860fc8a81fe0fd88ce4ab00add0e0b90472ce2093d6e0e0683f07551c8f4b68a32160b6f2672702cb62a3c8ee7907251648e9b0a97d920b0d09c824517e459171ecee13474388a254904c2e6fe924be098591936472485c34e455938940704a5fd8bc4c9d541333b040706a2845138ec922607eb250e4ab633020bb7c006d44c22310399d14a13c82c1959f5809eb8e464a512b3c34651cc9ad955cd1e09b170c92918e4554127004262aa1cbab3990941a3902eb60b1c93b984b1f6f761dcc6bb339acb676652ec24ac57602593f859ea45338e42485de602163d85eecdeaa5b19528951dcdc5d4a9e474ef5d9dc1c5c1b9148c7e793d250bf6a11567aa35b9d8817917ece419c8ca6162e1dc5cce8fbb06e07173c9293a271c8f53c54508baec1627f5ae9d47ca945d8c924167911f22eaa679242e2a650d2b)
(br 162
(br 90
(k 8 18 0x653bf7044f0c8c4a4111993cea228cc62193c994a7153b2650e31293f02a4a796c97c1519c081f91ccb1c4d91dba3ce60b0c60bc119ab0942ab74d82ad95b0ce9e6605864b6336c9322ab2623c8b4770711170a42f1e594222a948ab2e0e07695c125198ba9833989745c0e1785c5a790cc1ca4188b84dec7905c1e5c6c2ae399cb605c7e9327919e40e9284fbcbe0b30416335607e45070cbb48c67653c889e82e1984d463b8b237320a8cf1cec32164262a45015770591e39e82628e64f63ce63db39c92e1901d54293305c32a70cf1eace6119ccce65579dc44591752a2acc964e62e623cb1c09ca845cdb667390d)
(k 9 18 0x5388c3f08dba34168145d8e1e4b22e07b72356e0ba102e070b22e075b0a8148d94941f93db216650465f50a8e643495df1e4088952e46f50b026071ed09e4d905e3868288102a841d54ef05b7d126506ada2825051691c0597142763ccb9f82523df0f6110502fd11cec4b56275f170a41d91c0a2312839fb7c2712814ce47176501c5ff508842e4f09842171383113a785fcc9179990841a1b00862274f0be382e136715331ec1989bc85c130b40a465b28c59552edb8055b3ca04056fa544d14940ee9543e7241cf263915327581b305e95072d0b24e33473b026793373338ee293c8b636284144cce7a720ec2e812788459098856f045b88dc9b30ff5da46ca8fc9c229d93ca41b19edc7e2e16330944d8fcec52021705d9c010d894ce13b714281cf02afc5527e998a87b4c8ec4cce173931cbe6716cca5f1d0d18e265f3d190944fd6c844f2550330221298fdbe111c873b26f954ff2260e6cc3987072655d08f5946b60e31c35360b28c72b6554510e2a895883ff1d9e4ca891e5de7707ed464fd068d909a6ecc138707de38263b16a85629b991ed9ccc191c9545a337341))
(br 90
(k 9 18 0x7e311d9ad24f20dc220e52066f2254e9dc227e2a162ca37169fa9c0384cfc1d3149ab0660723599d42305924ec233384cea0b028c8b3132908c553c4f0a85b25ab1383b3112a62c61bc39dc74ab070cd12671113b0e63051bf69d01fe1bd953b62c3bf6493a1130d8ea33197c8c1d57810b60fe4ccc0aca076ac6203c081f6052305a7495e45c19914226f291dcf23b088753b82844f252970719415058dc3316bc988440fc9ec3fbab1753044f21e4ee2f0715607794e8b99864114e8641417150d04c052918974f2169bcba051e564c62e0a97c5eab08a3c7679318380f12339e40b2e363bb0c768f6482e110dc7fa3b37b0de45985c164382e8eb3491ddc82f029ec9cee9f0ca8a33c31dbc8384c976047fd834662f5f050deb31b468443fc31dbc8999ce44313f4160d2d4c6133b1bca47e591ec76152f9e431928c61a153106ec756771dd2a79113bcc63f3d5424931325122227594e8b89f1d84de4ea67390e41b1cb8c64c64506672ee7904c191988c3fa792985e242789c5ca64a0b9dcf2220e0dca52e190f24e99010768179392f550252791834f209e382816230c99d54b63a83f8777d80fd593c864ce1cc9219052e8325f3c88fb579df95544ce4025231c8caa8547e267909e3f132dc4d5816046a3992e858a8343f204a44c06a4b381a17790662444618053c7e06a9c2a890c89564671d9d3d)
(k 9 18 0x644a39004460ddda4f19118a41b2988c1c2c72412701a1b9cc08b562f200e32369d088322902c1182d42523653072506481099dc94a311af85309813cd8d2b9388e06cde522665c312bc9c81319148a16514838e40b1b279bf9f4c8023949b90920108838e70c5f8e5e4fa0c81c2f1c34290d816df4694cea4f8d83d887b61bc89229298fc4f1cbc85201d9f27e118cc392840c3928684b3a0cb19087216b9e4ad9233c962133ca04921639c3416392d49e2505a48268712804f2a3c75f3d050726a91c02217ea3d27ea8c1a32651ca4c08ca1958afc7249019a3b50fe4794f25055b0021b1ea5c9472099380e3d1cb7d2f465b01b9291829041689496b06aa4b19e42c81270a4b2df891e4c6149e494790d2d8f249390f2538a0a09472634b8282c3d20a0472074900e72410fe49d7c1d814047885876b9630719550d6010be3fb2caa9044c25379e4ef3b98c2214ce8b9be17531e432451b04ab10a4c74249210887e970984e79318445c976f85c6e4c8c1709863bf2493c84179d17e0ef22a3c8453a2124868e4c71289c25138b80e79395f051e4ee492c82a0478653ab4eaf8aa6727274651183452f22f9e5e25d87051717c0e038284aaa321ae6d9213d1caa9f7911c3fd61a1db2b267398133))))

private theorem closed1_2 : ClosedState 0 238 (0x200000000000000001040000100008004000000000000000000000000001, 0x4100001100455d5548040000000000000000000000000) :=
(br 100
(k 8 19 0xa647058676b5120d14c6391112e95c72292e8e08804a43b95d1c26993381e8a2cb18a4b3239ee5929073b0b22f31a0c45e4472cd2a0e7926cbe8a5499d8f8c451c86552088b521673c917345edf223a85c833dc87a95591c438e630703f910c764318d0c54c150c734e71cc91a95235831ca2808293aaa4045e09c278e2f3c98c1c6cc7229e52e008781c44b4a11c864b104a5a1991a9026a70596823a619eb19af219a307a22d6e601ca4c2a92388da9148848e7513201148548e760e5a0b8a57e14afcbd6214b581399837921c42473ab3998d3169986a39731ca2fa914809c44194a5ce28b790ed32b5718f45a8b210ee0233ba872f21107e213994c6202113c968543c1cdc45366b21680401733898c730f1955)
(br 160
(br 104
(k 7 11 0x548bdc67e8b244de7628c0b523a2be40d6d8867e73017c4943c7b54a5452114695258894aa3b29629f956a10a6343c84a93a8e61e21171ec0115c18020085cea7351548ad5401153d)
(k 9 19 0x5c424e5b94685a608c3f379e4f5ea362108a28584a87514022290856342883e40500554f28a3a804f2a92f15e8a427a5b8993391b3d146c450ba65524cda8554e220bed9a27cb4da20159e46d351730d0a22a11068ce5513d491e7614808f52e3a8f4023a6a0bfc352301402a207e52a3f3b93c162315e0517ec4f90bfc4e230b0093d471c29548771fc78983c6a67578de2938c421e679516a1a828eeaaa60f4ee1e1189ca252a93f0131cce628287b1f8bfc8e0e368a008288fe65552aa2846aa2a90508a8c2a1a73390bc390291a27da3c3a11c720d623b0e8f2ab320e6708cce03948463f0279a727602156520212a761df1c4f4a7211070e8a8c745088ee02671cc2a99339e4e4228441c7900aace4cf82750d19c1fa47844e606a88f216478742f39839ba038207e9e84fdaacc69507008f2a502854ea0883868b9588f22878e5a9278bc2a1d8a4fc22ac4c4ee911d08d566f21e443c040b78954152542d221e37ddc1e3ba44ab4e5e0e394ea6200944e61e071704e0b051146b8e07e1e4ee6152c41a050a955448403dee025fbdc14228d4cf8eb71b09c315502f891bc9522915514312a99ab92a8d6dc552f9ee3167cae71c04338093c0e3628a946f27e835e617172770b89cff6d78f54829c9284fe50a484151d8c6952390b3831231e4ce2b02854ea2edf1d00562a113eda602908547712a84f2d3990702e0fdd58c5a6009e40ed30d138220ae61d9d57eb3334cd6739808ce422f00af6f71ec022113ed2a762f073933))
(br 190
(k 8 16 0xf6f211e817453522f2280b4c45210d08456cc03ce6ea014354873078985ca46445174290f45868383322ee88c5d11467664aa3ba88a070b8855475190a98ed31a854553303f6d30e6ea329b1d4cea43aa399cca8a1a1d42d9192813290d0348a339b374ea0f154bd98ea3203ecd9c2b99c04ea8e7604c04b206404b2e6c50aa3375439647607d53b8d5720081c8ff2fe302a07e868450a9bed32420712b924372ae51cea218a433108df22a0d1912a0e6710c3b79c85213338ea47338ec2e0a7c42e654f2cd982e298302c23328352e8a3306a1e2a3a1848e150f0b833ae47f76652651100461079086645870a51fe8b2f79)
(br 166
(k 9 18 0xd844055b8443cb70883838838ec8c2ff289e884a70fe471182c57739adc7a172b01c1471158ec078360f980ab6464a198311700814014504c4fb1899a2c07403828333958146758814cd162fd2369bc87364a0ea5a622f4d92a234d44eb6e1d43c42794505c020f1082fb8bcc2fb086fc57bccbe0f4ee7520388417db5db25f03ecce0fa14524c593b81ea42e753cdb802c750a5c8aa203914cc1402c27726701422e6c941d4822715396a4f6fb9b1c1c2903e48ac71c4ce29013c9d4f438d48eca9591ca62e92c83633d308bc9d47107172b0d2a4a225078ea714508c260f6b11724b33a9baf21e8b34c8f77446ee79072a49423509acb2668399ccc23198841fc8b88be6751bd44712288f043414071d9e475039199c0455e0e792a405ccaf325534b8e670d31d321d8f4bce28a56720a65e710ed2e2f9963838e2b73a99d8e793d09e3d294ba2c33d3211e417051d56a952b1bcea0501c2ed6c9992e4293c8290dca27d8c4438e10b39c966230ea2d4210938724b8385c2702badb878a8210f0e80f0d05854f407d83cce76c1813ed3900a75a91d87e8b2e89875218151445539c59c3c340401fa130d0103c1a45216f19)
(k 9 20 0x298781e0208c4cc209b77042932809c8743545874cfb6e837d918a43bc21600e728d0e9195839038c50f0ed667259db808748f343082db20145811c1fa6f1ec782ee8747f2b68307f21c96cc1015ac620299ceab3650b8a4cd3b0116c350b9c40edf6b1d02b1480e0d1842173580ae310dc8574f06464a0a4c56387aac04420530f352d89eb32503c532b9fc680884010e9eb281ac793b043fc703f232bc79acacdb27aacea308460b18a8e383b149195cac04e5a62a07201278f0387404e0a731e1d41ee88d6983a07650ab2723392b150d6ca39250e4021d16607ea0c17743ce65e0031e0b0e81c8c6b883c74ca2b454e715b99c8c94038842b38adce48c5439318774c6c0b82a8da6078a43a1cc56460b0b8a4141d4ceca1705518a4737e2cc0a1e3b8b0101432a2875dc22daa9cfc23698162d6c710e27602051b04c3a1b3a8c70102dfa2c54458e5cd325e01e1dab1fecb603e74c5fb061a0ca024638acc011e8786232b880765ab391525c3fd32874038f43c1fae30d0b8b9338fed1a5234c541ebf459ac2ede222ca643a07da5c1d4b91cece605cea65052ff8cab91d8778cc73981cc71c81f62965014e6328a71c5efc328e40e461fc855325c8bce625039491dac4dcc8292317ec18b3176733)))))

private theorem closed1_3 : ClosedState 0 238 (0x200000000000000001000000102008004000000000000000000000000001, 0x100401100455d5548040000000000000000000000000) :=
(br 167
(k 8 15 0x733782ff1242e1a56a922bb98d06fe549fd06431ecb3075f6fc2f4aaa60c4539251be8a210baa53ec63b9fe64260b83c16a931805178ff5ee86005f4b38f05a0c56392548b09688a51378ee3f308083f113b8f4991b3997986b907a0ccc3a0759256991eda26562b54152225ca60c944fa39bdade4199fc01f71ed908ff37f0cbeb4c16a23361649e60d045fb54946b3c5aa5f0c928238bc94e5dca4471ebc45f0c8721900ae82db3511992878ee193183dfc9927d324aca318cc5c390e9dc32632bca69505f77230c9c9fcac63334908a330f3f88a1c8f4ffe238bcd6ee7b297981)
(br 177
(k 8 16 0x37238a90b974acea7b2d1941e758111502fe358eca47512a531ffba44abff23fc4a83c5225390a54c25170b05f05d483e540f3d92852a65a07362a208d4455fcd60a0adfd523300a0f3d9751e72111796905840bb24d66e0ffc4aba3337c76118e557528a0b81552220bf47652148b5c61e249752a75509fc520f1dc0837611497aa8de25168a48e168ae3cb902a44fe8a611848435a39743229110ecaa051848fbe02f19fcbc992e864770226172112f470bd94de239ac5a050528faabe2283c2f166a9bcca0f129be1314aa87414984ecbc476b7b79)
(br 187
(k 8 17 0x6e8f4118e9b5aa0b086623bc5258cab1c884771f9ec6b01416db5300af64a08a0c0a7a1fd8785d1c6132815ee7b0ecf9166ff8225946a3b78df2f977912b62e150a0c5124b25040a418e205b116c954c8a914e4045860d05dc0111cc29753797f00a16330a85e321706f3f6e109c40af202a0d078583f3b07d985cb912addbdc41bd48ec1e5e1bb0bbaa8232b0789929b2894e2198dcca92724116e0f15198955409f62fd53d8dd236999a39bc59388f45ccaf20e9dc66213c98e82c60aa2a41251981)
(br 100
(k 7 12 0xcd52993f876a3d7e44fe3fb245a8f2132b18661fd945f9217c785e8f130a2b164c182ddd8405427625bd33bb88d3330d84188a891466a62511471d5a8b9c4a2fe991bc80b31e1914631dcc7669b6b1c56a14ddc7b512f8951c1d0b14c0ff11e9932caf24981)
(br 142
(k 9 17 0x1480874341c808a88a3920fbc4538af8d82d1785da64687c1998521c97874cb0205261394b9cecc0f42ce4e6021d034136f9ed143a3603c8b060bd1e04cf9c0b1e8ab2b13a343aea111bee2363ba3422de008ec6f5b23b0c4c82806dc32829ea34290f4b19755008d8443782a5c9707a38992b029697a28051496a7d2e41b74ea8e710aeacde1a0793c3a8d0a52e4d814bcfc0523945362b319dfa408adbdec639c89d228d07af99a983fb25fa47a25ce252611325fddbe8d014462b199c4051730b7ddcd519f62d0eb7c731a3b13e3a2f23b88aa23c08ac2ac09cd580b32f6204167139067ce461588faa4187fc014c948167356688e44fae11c8af85f4c82852023dcb4c216cb8668e5e00b9e46052470666711b3f052020ad88143ab78ee04e2ca4a23754f63f14c02114707a7b1f829549300b345e8e4a3786f812a82a6d0646a7c1e1c8ef8c8107bd8bcb28e661c93e4725716b)
(k 9 24 0x124191156e027312456278dc172b71108683f515b8cc547b1da5c025eaa108214ae69ecb45490897373a97aa994219ec0362a17130e48013fa2984052297c78024329a3c8f0510cba0b598143757db6af118642a5605058941551554882a6102a463ce410c0443611484787f5ec14b402cc84a661da88254c8282f35548425c5205cd55478525a0ace47ee314a988832430865b1502202290d398587229548743f6066cd4458afc576618dec6ce64ae21c684aa0532434462cc5fe2a2a8a60a4538b4d45fc0a4bf2b316886219ed934207d8a5ccb38302a655417e51e73b95fb0852434ca2dc4c947bf978982d05898218082c3a114882a1705a851e1ba64761d4510d3223920360d8c3b0f2d023920f47915fd24116483c1b969fcb658814fe2672c206a842e273184dc43301454330a8bfc0a85caf242b0e7240a8a12831944541a1626e20df7c250081d730d094cc4c3b54a2f24bcc90b8885a1eaaee0042a76171584a160f03d661b8b4a42d7f550e221648ee162a2d0ad92008587f1739aa8c9958c2d9c9c45d3d872b683190490139468a22b5b1507a2d11c5e99468a94a98ee5b00856bc230de7bb946a645486d65f9ccde1e982991eafa346f17bb88ff2393c5e997b290ff49415b1ca22a251c4aa520da7cde1ea35c6723898c54557f193b1381))))))

private theorem closed1_4 : ClosedState 0 238 (0x200000000000000001000000100008084000000000000000000000000001, 0x100401100475d5548040000000000000000000000000) :=
(br 167
(k 7 14 0x6aab398f5aa050f0050a7882a0cca1c84e71234290433153516681051a86c0f02eaa65ec624a3cbc4295482a04234fe7e17433d885790a50d5e8b3dc1a041c85c15743d325a052a643132c82991219c45a7912292a9078a44c13009740ab24ade37)
(br 142
(k 8 15 0x2ab781fd429eece7b098a47bb3aa90ade1e591b7d6e705aac46aac0a9fa7ed44161f2e06e3ff762acb29869b238dc8ae21698ede11a343d1a84cdf6a9b26ca29d169981181544cdb69d1e9c4543d32a60558e723f0050a3f53872614ba141440a89c46a0d41ff23331503d8fda7ed565a19f366c300a7423359b014b615618665ef61e590c31ac2878b45c050b86a054287a351f40aef33152080a7e710f6525)
(k 9 22 0x26d74ec6224814dc0b52b222ff977940fd01fb924a8b4eb660a9740b2ef712a5a9112f192a57469248243006bc4375388ba5721aa86bc702176fc5a4523892a938858e2af2b928618aaa8b48f3a0c93a2a2ddb6f0b52a5d2bc4fb013795e452e95deeaa713b67002afc31998451648a9428152592613906505fc24494ae95490a52a0a2e43fd4964a1bdca92f21572415995c86f65a0287395c670cb263264a6e5a90b1999b922ca4c054e9d43d9396986a43a8c999287b33968142fd87e163a974e45741128ca880a148162da8a1a54663db549465525eaa1ec8e522185d148d515d5241905a333a930b4860533b54431951558113c523f91fe1febdc86298d19cf4431ea087802a8aa47e35249ecb78c2f0ea4ed3191685e3faa4645a3f8a8cd04b96a885319bf53283698a83f92794552632155372e3054f42541999688501ff835896bd80fb4186fd9d718f4fc3d4aae8c83a8b6854592b105aa2d33ac1c5aa942353a86fd004ba1fea1b8cb4588b5a68aa9198685d14d48cd552424614ea930276149ec548e4178e8f138650afe812a4194983c1a0c8b40a8aa90b19a4835b52080f9d4992a53a90b199e65a83da652190640a72a259a2f25542e9eea50213915521510ccc0a92411442ed48a4a2323355256f10cb30c916c41ba11245d198113a0c93a4c2c14852cfbb35155711302e3f19168d45d81155143f0c9546a7185ee3550e30fe6a5548a5d00d89688a0f548ccaade598b43b610551a4549750028a2eac49219558113c5)))

private theorem closed1_5 : ClosedState 0 238 (0x200000000000000001000000100008004000000000000000000000000001, 0x100401100475d55c80c0000000000000000000000000) :=
(br 142
(br 100
(k 8 16 0x8e5aa29547122a3ce44a075361fca281d58b58544e1b9ca8a14111bac594d4852a8b6631ac26473197ccc5501f28f139c4ca3aa363a61c816b6231a86c2228807e43f9271993f46a722a077b333058d4221e0884c36351d948110f17474d8be353184f6a199c4c60b473bc6a0b9b0be8e11c3c5336a3a6078748a06245850f0ed9b284a098754c36371bc52471b8bc3c0826610d6ee8e0ea8ad40aa1cf63f3331866110e8dd474c164583)
(br 92
(k 8 15 0xc43c7e1ff146b70eebfb7789ccca20df64e6a1e1884cb2373f233242a114aa2d01388dd0a004de1f7e6b3503c14689144e15852cc27851495d6ea223b78c3b3711540a6f3aa7c02719bc3c010d8522a762702722ac3da1cc3068131729c48c0a1c89c2393c8ccc1c9aa88d11d23b887847231c847231c83ec0a9d11dc56420c8cc40b0f1a968b842854d4758146aac3c99489855685590313be092e7159232c43f90690a330f35066ebbf428341408c1a6e851d81171bc46053965)
(k 9 17 0xc29f38a1422a9898221d6e9d47e17a7e34b333a7c8f0e43a14ea4716c887345b08b50a9f0cd1c2d01619f383f4ee9d478d3b0f1545a2aa7c3ca42b9b8bce29155a1cb343914c2712ccec3c0ff76ccea91296516a476da6d4c812dc05622baa9d802b7118119da8c055d642b07f20a0109714938280664c37794d0a01570043623159d8990a5a07e8a26d10a63737aac6b861157344132b698d4ec5f4290b9e0dc52aa56d31ab88687736d2eae3b95c0d07dac44cac992b964ca0a17cec0a17d36a6239d87c0998373aab94c6f118346675298282d1d8cc1ad3114450d81f117ec054691af89fb61bb54a112db4c1682c04b60682a2da85b99919fc22168141a2656a2119be051a995bc023da5cc27292f1e816f214c23601131ec3c428ac971baaab8372373db9023f1a8081a83edcf0a230d8b42f2b34ccc27fc6c044c429560562350d502021e762a720d7acbeab0ac119d27b1ce6b20dfe395102878621169b44a26507a454c2aa5cad0a0b0dccb621bc082b3396cee62651d03a85510f3b03cb2470c48e266cc6e8523ac9d81d08e983f635537125c3a4b99429c308f1c145a3db1d0a0f470141fe814f70e014be46879706862112d17c5a910f530d43737804c2599cb2e3a561b9dc620f41a151ceccc5c38a15645208cd50a1e009d4ae6f1d87fa40ac5ecdf1c48cae58b7879c811c8cd43c653f05f230ca11232b3714a14298703ca68e2e3b95dc6870294c4614a144ce400949642e1d1b336b)))
(br 151
(k 8 17 0x5a32b393c0d062ab63551685a8102b9844ae32409049f57065498138928ecb31d9954c6b21b8c6227dba401598e2bb0291324b4e325ccb3f5664994ed8c095260401912ec38b892456f9953aea00aaa2d088a6334f011046a975d49e71558573e4a329d4e6b3530155265069562a8716d784959c0994ec5d2eee158d40a48904e7024c8745210d04aa2bc927c1fa2e01407e9278a4fb55329c41583ec0afe05a080524af94592619ccac0547817759)
(br 145
(k 9 17 0x22a7416a2865ca81410b4563b0acba1fdafd245cca0d10c2e616fb249550a14c2012d07ff5beab6c8aaf09eb37322adc747b3f7b93bbeaa004c25a54afd0aab06199151a7182d51bf1991556043c23068021719968c9c339915fc599042ec503f6152b027185c234a8025a7f07e829ca6b028a4455481647e93cb4411567395bf92aa0ce2a250cc0a5a2ec212a25410f094a62a988b473af170b4aa611c62dc3578b9d8822eb8cecd691124172b0aaa88e2d05015172091f0d3aa69e3aee0865a9224865fd52450141ff4893a5b1e28614aa1914aad3a050ac0a6f0d19d3a5bca16a6486e32f0b42a2d70cd50a82cace48a0bc0fb21c6954a422a4865fc6fe38107f2d59a88cc73c2aa4572d068ec665e0fe1954939467470a64774207db993a1a33e50941914a8c08a2450865a19e56141130a4ce4317b8c511992e291997a04c2454163)
(br 163
(k 7 15 0x1fdb8c5cc903f4e22d0f0a4ba7116b39640e734b43bcea35527f7a948640ba2fc868560464c938c5a14bbf56302911144a3304b021a9ff034bf272228bf20d58b251e0514bf9727fa949131fc3a2d098a4331581429088392e8644c4a563303d9e04206451c1ff029fc1fa921490dc61c0689874410983a351c85c321a07ed785d74a044c1f3a3384f8ca95955)
(br 175
(k 8 15 0xa10f2c8867204c8e82c23098c434a8bc4d06fe3398c261044c1ee30203d44171cb5c946a3faa44587a1a6414599890ca103f58a1e0e4944c4123c7a48ee0c83c2693025a0fc4c0fd0b58ce54f9652a43098e25939490ff41f9c4828b130e9d84367204713090422165112898c9520ca883bb60469e5363a8aa5b6e613c5a867e9d08878e28516a7c4109277ca24c08bc4c4316acc3c0fd7706276050ecb52a85c555)
(k 9 19 0x1e8a2519c0fd279748f132c9c88e0c8544c594d82f161941613448aa91c434631a9840d4c98d240bc92367224948a871218e3620ad085a0c644c07e81635713087bf8238c43d9c0d9c85566262903452c66a8d62e4f0722b31d992432263387b8c081e6709aa48a4103c9446898c8b1330cc541d412c494128fccd1e517d8307246150caac36548e958d42293c9432170881e190897c4607a64aea22a0780f255ba2a14563dca544221a0780fd4c99c4b6617393dd52570e85cfe360a04eac391723c6c8202657f83c9482461506a3c58b24cc4a4f0646874d4432a42e228d81ff151d2b4921c1de561c3cfe170e833878e4cc2627fd1419c3ccc26392090a1a4a8f15a4c096886a92e82e9d98844e207662bb524c90c3113ec86813b194fb389d09e9d0d29355480d4f4e99814858d83b9933894860a794865e9e11192743f19a453c360b2bc946a4c8c9c8995207ede67251092724a33591753e1da7d9c0d591c83f443429fc3b0990c7e850d0a90d13390341da199d729913192745f59dc94e48ba2d2785c2d408ec64811beca908a04b5ca610b4bc198513c5066a90d174860a1d766a2a9b502c1ab91910cb43c1c8d43c0b6a48cef1325152078fc4a921a5a8b426721f8e42d511991af839231da4f06858b411388b8e9581e4cb14ba430d1282bb8b24e98ca22620cfea20b2286829b90e83cb40ec865d16b3b14c42d1d1296524511383c4a13194155))))))

private theorem closed1 : ClosedState 0 238 (0x200000000000000001000000100008004000000000000000000000000001, 0x100000000455d5548000000000000000000000000000) :=
(br 102
closed1_0
(br 148
closed1_1
(br 152
(k 9 17 0x1c43f908514232b459444193c9271011b85c71071915326454181ed3751cc1c0beea50a079c4d5a6832bcae25455f34de27d5db240b2f9f424a0c2cfa1ebb45a2a4c64578444617165761754b8838f4ac3417254be188f4042e770f198ae6f1288c028320d44012779cae23275441a1e32374121c822503c0ba5c1fae34706317db341a66450ff82e0c03918f4ac05e210f9b0b8188b8bed7c5666553505c42588673687410cc56830dd3790944620d154e2369883455f0d1762207a2da68305868c8e338d2e8e199143fe0b830dd0ba6f20048a953585a14663720c8a8f2cf1871b5a6d0f060b7900f228580f27194580b4c6eaa3c84fb47c18548c939442d8401e3202766f01feab76821365f0133698dd0a3c9850506bb11466aa6b223cac4520107fc331041ae2bb05306bcaec3c0d214a6f235b8b7ef4c512287fd1c073c8f207170261a07d32b01ce2791983ff0e1d4f50f453889c46370b8952193fa27f42e76128ec3331006347a95750f2c8ac1710914dc340e14da2951281ea2858952aea1e171988ad16985c6630df58c1d0524413e85f95dba8460d15fcd542288c824a7a3cc351e009d5e68f413b1865b4eb8c4295434827aea1d52576412b808552110404de379d45e85f3479d8996423209b8e255124dc7141071981)
(br 162
(br 178
(k 9 19 0x39214c93c27fd0e35394c9dc04790047f6aa75002673910c688a39789d5320143a096e7322b04567a264669e8d43839013d954661cbc4aa4117ae9283601088a272733d0707a77396990466b22ccf23fd168a41756e750b1b2f5510bfc4ae3bb9c8cda663153c87b23974523d16e630b16f8918e49447388947a290ff422820e2e0f61c439bb666b189c808bc8d1c88807e908273880ddd03f63f27202de0051c5e9575079009c435444e37a29d4213a8aaa82d9e9c8f31a1cadc540088ec75d393c5e4943911d44794539a083846a199c9f6872bd1a0743bb8a4621d0aa22954824e33a89c8091a310b889687856788f41c8e591552a771487918b38e8ba4123838b966772a9745208ff6e9d5325366474a9741c14a29c44c230044ec715004342c9499802ce63a3cce8e56723c9ecba8d19dba6f71075d46480a3879d82ff8791fe03948ea790f287450f2c868d71598e9915198ea473b07f2512521de41cce721660279438788e3d14e0c254dfeaf27399298da6790741650a4ce3903cc442333d8ce1308a021eea0688c2a39109ec011087aa8522387452711998c930375e5f27a28be2f93fcac3404ec211d8743fd1735e871ffc3cf6de004ea1a2bcf61fed74341d23550060c2a7a289465793809cce2634119)
closed1_2)
(br 133
closed1_3
(br 115
closed1_4
(br 103
(k 9 17 0x2612a921e050529219138104c19079ad1553220c91445771143539491748e58a842a3541898adfc670644c3f90a2b393889a4c09d851613dc14a2aa65532430532405419057ca30214874d40da3d02ab1290cde26565a16874388caa45d22a54526b0f670be5139028a45da901aa90b0aca2be322603d9c26812d4ee5f0b1aa089d0ae0552262f25152264082d522b7702c271792aa10a1cb8a56046a2b3b0ac4a51728155415a74edc69e159fea564450b925ca6537dee2d0b5be3f24d6ea97b22877eeaa610f24483429693c7313d4c1d90d54fef601f29d354e5557c39af13a722b35e51317c2a4518492a9228580fc33504c9d17968e4fe56ee0b50a7f22f2828430b9ac74ba4911456229441fe8a88601129594892451ec56290a928c8520e5cca629553b132cc579302ea2ea045d651daa45a408ecca41548b5dc2ac08921fea7ccab311e5d520fd593708b0607d81683470c75147169a9c50205e745e655582c0505aac130eb4e743f11056ffea15b2a897e7f15995141523915c54c1583c1f215f89020500a7fb558dcb6a29339102ea1712e2a56ca1b8accae24af20981e2535c088545911fd324307fac25a1799407a05ec7e054e84516a24c995c405418bcca8a22a0c0a0b03d3edf1d098651d0d857062f7b0acd495e4796fa448a20494645aa93787)
closed1_5)))))))

private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000000010500008004000000000000000000000000001, 0x110000000455d5548000000000000000000000000000) :=
(br 96
(k 9 18 0x27c2fd168185a655f238659f169ecc2c501f7220a314040fb2a95b2439349dc2b0280c8c015f814482b0bf45f90881d94f6892266416ac41fd308440c314ac041a3920b287b031cc0cf86291b285fa890e785321182a04befc0ed16cc03c51a42e3a051c60a420149cd923110be4604dc6870562908011714813052122f29726707f8ae323110527301938355a5f2201b14031fd98239b2f8462b5a1fc88ebc571899dd3db8e44140500ecc1fd9814544409cffe73590a5ca2e774c33227b940700ac8a5ce44bc154d80799691d6501c062f01d64b9089841d3c536156118ae71497e30245a01cbfa611d7b338570b9dd7cee84e47785f6a56d99ce47b0fc7b2bed93894b7ae0b2b939a12d82817fa4ce4460d0034b8a40e73391197f4cfb60b41f90289ce4a52291e3af8936bd0bac590382213b91d99ce45554030b8e48755b9566b10bb6412b257264171c97f44a384e42fd12d699d54ac270e954651480eb42f9c894b6230f6064f1ec5cdb2d9c872d946af91c9c313b95ab3610681d639189c7fe11ad894be562fd81bb1ac29088742e05bb4d)
(br 162
(k 9 19 0x60adb2f8db484411154f6b9088bca143b7c3b23071b1e9696c2dc74735527028480b51b5da24e232d8245e82004c22d022070ab4e825b424ed11509c0748c028b423d849c4945b93826470397c768a5b529042218e071cb42f60a3101cbc074d8e9384820d08c4245bb9c07cb9ead4a2ff151282f8ab3f2f83aa8f61d89978d825076d95c740bfa0a1d2fe091a2969c8498a8ec3a725b2089b2ae345c828c4e4d202b54625b00929390425945b844b3008ec05970e8313d8183a9e3f17e994535b8fce63c8c1395404479ec9c17c71d0287e179543b722a9d99cc272076b55681304058f5693b291a0163ce646d109c1dc18129c0ff139dcef3b9628d278f07605956c254a6788d3b80806691b014c2160fd1a313b80b283a0509bbc7e3b3929c725a462a0142494ac392d86c160110e9fed574202c8919688a152a8225b0fd82dc42d1c8168145c8e2cf15197c7209810a994ac34ad2da44820d4d)
(k 9 22 0x17fd43a412d3f87f23004261d2d4d91cbe962527c3a12ecd1667018b355250454e2a4727cedacfe0928c05c400e4e720110b28131f97c9c010d85fd3093836553297a5c7a13e4ee72962f929696c650aa5e5a1a0aa2c3297a7c34124713eca59994538d8540e974b2d049163d34140ffeef93087223cda14893fe64c49fc1a00872110280e0fdcf91c5e5a7f03ec7f898f28c4a0468dc34e9a4554b264506b880fb4d05f55a127fc1a64c49fcd900feadc145fe4e891193ec31e2e735126b4d1acdf5505d1e0fb06b8a5859124b1946577448683d829396cc207d80a02849ae9d131e0292c1ec1402c5588ec52474b839014041f6b1658f09c72fe465b07a06c9a32c58ae1062390d818a6fd92aa2a87a0705a59fe241945a4b44dfaa86a28ca2a8dd923b09013667f0ac7874c92586855478485929c4a4b033f6b1543517c2e2563d8149f393b4d2115986121ea8c2f65e3b8f0410be4bc9e24672d81594651dd126e56afcbdfc370956e4b9f438575523bd88d5b8c5667b9f094786e1d1dd169605a087b551ee1c251e2e2f81c37390188bd3b07c56c3bd0b582e310ac79d81b27ce4231cad8722b828b0d0627b031d8f6314590cbdfc4745a1caa10ef6471b09697181)))

private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000000010100008004000400000000000000000000001, 0x110000004455d5548000000000000000000000000000) :=
(br 162
(br 88
(k 7 17 0x1640a028482e0537f98ee571e6aa27db25ec09af1dcc4212fedc8ee6f098120eeabe742c97b2b9d8be2cbb8168c3b02a7626092d24d96af0ec5a6d9ebba281137fadc3b2983a2e3d7b02ebff08f1c14e63987b8e2fac8981d5ff9cc24ac0e6171d01c3f5ecae2ab796d6ace2d8b61da3250c1455b37856457701d64279dcb63b93cb7d609937371)
(br 160
(k 7 14 0x378a54a0593ca612048741d46845b62fee3dc826290d226091b0e9d9721304c41048d9d875cc030242bd6ce1490494148c46c0a772092a41e31dc7a19138e83a8e8a039dc7a27c81f2479bc8c7714a2813ecf42f8232124aa153fcbad9c05b2db64e12561dc4e9914ed82609b6c8d4b8e0391f6030da093c132baac561f845054abf150824fdec9cc27fe78120a2084c54ee4fd33)
(br 96
(k 8 16 0xeb279b1594a5b11857b26f2994a9b018c55f724d8aceceb568ad849f631c7ff070fd361726c3fb05ff8ee7d71501cb22ffd6e2ccfbd958928e0ffe3fe8393c15dcaf52aaca51bec76e61596cd21b3982a2b77b0838766141056770a864ed3c3f2087e4f29f79089879a6cb276ab3f0fc54ab104e67626be308c2508293e8e9b27d8ac13ec752eb08393c1cd841c9e3aee1cd8a0e7fc899176c5920876196da785503028065f20f5865ccbf249cc765b20815de8c532bec825b1fb6c12109042a0a8857db626770b62e3b1d16eba770ea78aa950bf4ee096f67)
(k 9 20 0x3a0381546217b0a5756e01406b24fd9bc438e3481625293783f22a06c054732a54a43a8a0549c1fb71398c27322a08058287ebe0e41770a63b171086d362c93c82028edec625a8d89e251d1049eb95d692d41f92e8c4d72517406776e0594cc54f2d859b9db0765b29dad783fd29cdb98b6ce10e76e6575ba6c8e4aadc8e9b0701b88487e2509813279fbb5b609888fec1d81f2251305826acdb128fe6c292396cce5703f5ab6f8c8eb66f130ea285b149d6765927938ce052aa2db813278742e0913e8c132306c091d99c3a9e1da8d6cef9b6d88c0fc83fd091f987b41fe4ee6323b4659693228574d84b2cbe6a8c8e812130655c093f2f07445148d806aeba01d2ac71f87f260b09d900c2e070b2132a36c9b46abc625db9091d85fd7891464ce2f913cb21d02cc233d64e2045e3d4a874668ca301f3da220e853b63f36c3a17048caa85305a4c15d67b4ee5db90ba3f234989fec2122c9cc26ef6d81f24519012069e119e82a941f858efb30a4cafd6cbb83d098ec1ca4a36f152b))))
(br 150
(k 9 18 0x41018ecce2502f0e47128543b4fa1ce6070205fe0aaf80c4e0fda096d26163b95887b912c56ee2585c073a451f026d12ca74cb2b00e56591648e0fb0b9504c509ec9cd692611b0b236870136aa499e846e4e036260713b5fc32656aa2c85db93385d732cd68949c1d85e5436d60d8d2be4995aac084e1541d364390d36b2475a826072ead53cdf2626c1feaf2b8aeaf7323e4ce578661b2d360312ad806036952c89c9aa80ff2480d6c7c24174833695298418f1ccf6254dac87f0c275b091ad7e17819640fad966d42a5f024ac16cc36a03092595a555f7313027090a9144b03b60ac069b09671a43e0dcb65509593381b6196c25ccde164679b24c9411082ccb058548c688a92cd122a082a0717777f01fe1515427b9b259c6dca826ba122ace894092f8ba372f9fd93e22581272296e61adc1fe04ab702a111a285809a7546230581ffe267387ac9c04c25cc8a2337aa958552289b2412151f193041dc90b2aad12d848b64f3b9bd9c0ee4824ab3a64b64b6eb0a9fc955796d544626250d)
(br 154
(k 7 17 0x3cc0f906c0fd164efda2bb0d3c7e0cb5fd59311f881f60e726c311c7b58763f5509528262fdb2c549304955e2150d1dc130e89f22e5860a430ef884a8c1d04f9093bb586724cd240344d240fb1182c1fb27416770c8ccad1408c797cb61d41c9e3ac9069647f3a80c8f1ad7c8c1a26099dc168a334b)
(br 96
(k 7 16 0x3f22d0841a2b80c2699b903fe17f8352786610531532ab168ca8e4d8e85e3703811f8b74f3b8ee7e9b3cc8c4f90de77af17d95e771ff89db6563bc1fe2313eca527169043b0d8147ec3168354afa3e874b90577037e91cee3b02ce26c3ac777338062d33b79584ff1ccce122d135f01d97378ec5a120b9ac29139f4242615cf67d096f3395e49022b2a9026709954f3055f45)
(k 9 22 0x3ad659408fe0597c8c5a2fad40fb0cf98f11828e83d7f20acbb89e816716ce667bb80f5bd0f1e0a0b0aa0e3b1291b5847108bfc460abc4aa8f812d06c0e232385fe408142d922d7f13068610ffcaa6b5197c8c2993d7cfa1a57cfab563dc89e55a54ae468735f57a797f6e49b2bc0e9b73c31fc984ed101febe321ff9da071380ff138aa1f96893727722cbb46f86464a855769ae4ddd866583fe93d5074aa362c8aa364e76408fcaf0e9ccde0ac2120f61ff3bb582c169addcb2465c87606d3d9726236f0ffe862d0bc75399bc1584249503e4be2557db6f6028b4092cb09f8c8d677038c35f6d9dc7e121916a3898de1713c952346c1d72b58980c24a15fa04ca96ce51d28ee23e4cfd0ffc2c8f258d67f9323151467b1897fcc57c9bc42496c93245434ac2715a5c438127c7a0fb1dc1289d8a0eca211dc10a394c09180fc9397cee0f5dc5227129196837c7a44ca463160467c46a995920b2dadebc1945a8e0e3a149d42306865bc6db78e8ec378840e3b718d8b43a5e43131acee7f18693358bd1c4c772c90474119bdad027f159068c1a3f8cc3a4902052c8b33a35b244a43b24f482eeaa1381d3fac856ee412304c64b700c562641a3610741a15e365b035516cee41616745)))))

private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000040010100008004000010000000000000000000001, 0x110000404455d5548010400000000000000000000000) :=
(br 90
(k 8 16 0x9cc01590984904c8c0c3311a6cbe73170f85411f3e74e07c8cc0892057031b1eaa8c80231a5c5236770cdec8c1b279341c0b0501c010edb8647a4db50cd5a771f45040c3b2754e60601c7aab120321f81268181d74534dbb8882201c0a2ceb16ab5927b08d12529211554a32e808747a09190d73bd6a2c329273976889a6303b247a091f2f022459f6399cae6ba4a042e8aaac172488f5926a7c10282432ca278641ffaaa752b8cc1206590102c1d004b20326d8b655466362ac17265f5294c0ea799a6c5c0114d9e63171531)
(br 78
(k 9 19 0x1f583f66feba9c21188448a321821d014aa2a9c621b11492194cadc3a2293231640600bb55e95450decf012103fa6f110d94e24c3fbae46df9154b23058f4e3d0b07ec46d1a3024024d2ac4cb236dde9f923234bfb6880e2104f891f20fda8c8b6a024423d3a8cb7c75254ba67910d9f822a723471ec10864cbae812d40412d1ab1954eea1b16fe265230349ad85faf93d25460187448a053f2454700caa890fd918760190bac12cad16f99801a4a85a37e0b27e0326dfc98922d50b469c6619165a22df5d3c339e2a4884a4fb1c9a493d12405143601c7e132f379a2364237c53228b2a91a33772308c194d3b8895ecb15e325f4549858284507048ee090424513049dd7463a6bbcee09955b19412310c8f47431084629f90f73c16451b03f13e42cb6ef3b9e851da8191c4236071102f268eeac220e191e8a89a09331f)
(k 9 20 0x19e01606abae10804be89193291207f4644917a1c042042c4a631fd9420293f14b61035e4fb012fc267b8206155af42652da243e0f3e16ed438e84bebf0533d6f05121f30596645b448db4dabe4f61b1fdb38c6065264ab606d5402e30b05da365a4d6c4c5b07c365d890704cca0596ccb820a0cb7c74032eece39620246372062f898921dc0400b18240a3ff2e8870117fdcbcf733201f4517bb839d4262c8a42e02030c6ca290b80c033108f5831590184cf81f1b2b9642100f589f07248048aee2cab50249529942465689dd6c085ec37ce26760f85fedc8b7e6920089fb23127443ebe4f9751c239ddb6461f15f25f6de8cdc481d07008842305025b6229944627fe796f5c776dcd8261715c70c75e04d13567edf06221cd07e042bb197d940c0a117300c1f809bcba734a90b7c2e2be4ae220918b3998122bb3c15d72f11252030aa8933ff3c554a93ecce2e6bda85fa7190a6b65f0d8f9082e0905c12aa2f155920632c5c2fb1d3111607cf5a243f1f0c8891415c8b96a51f07f645190b05db2092473c0a02813b2c9248180bebc8812d148ecac95ac903fa5b17f21d91648ffc7d95340ceb80507ed42cfd938c2f95f2303facb2f87fed90b02d241902a681fd0fdbe2f070e81fd0c50e02099ecbc0c24a7c224dab109151da21880356a2eff5c544505332d)))

private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000040010100008004000000000000000000000000001, 0x110000404455d5548010410010000000000000000000) :=
(br 96
(k 9 19 0x195cdb37ec561278a457c96446abe4b3da18a98ce131283f28d3b8628d489ccefba01c496401cc8578e27074061317e9171222b3eca7812a440c269e13b1f643b610269e13c68c45fa2440cbf1226c4a1f01a7ac9f80849e307f46238cdf1d279b09da203eca3845070533d12315f0c6892f8193cac6c4f1599c4a1580cc4779597c4f1d01d584a249e659ddab0700c33959dcdb3ba389e4a5f17ec082b7733888b81fd9cc24a8c9cb7566d234b62789f5f27ae0631b1c22a353f5cb16105b3092c8ac77414395666452491de1b6173194920540b5c14c8eea248961259b31d36be423b644762cc0836176d896246407019630231802065f67224be13f999f1c7703fc8a560840710f9abe4a62be44e2b188da445f6d9ddee84b43b45a4fb62be944a234f0477eda1848dbe33c8cfc9eb61193cb22d9b41f815d2b4cad90fa04bf5c8903fa654f2ccfc5b118fcd262b8d027b2683ae80e0a40c7625308466d37d6c4fbaca3740c763e5e165a5be3b363d975563b1083bca1ff57e13fe2cb7028e1945b225501c231fcd94d8e27ad908284611894c4922f01c062d78c087cad13b292617db1cda0ff2b09)
(br 92
(k 9 18 0x16881053022f8fc1004c56c27ecb636950086963a6d6e360b930048e00db87447690b71d3b076041d071711a8e2f0080c863c399a49fe5a4e11dc61d37c7a285d22ac416010b938ac1407e84c163b04c3aa301fa031e0c20b238f450b6910e8263c5b04a8cab5a24cac9a454f05f2554480c551b11404ecbc0be586d2f0da5401498b616471e6200406090e85b048e8bc7c082309ec63c17e8251322812a9081701c995a57fb082e2f01a5604279105c8a814a90f9848f989fed70580bcb02f5e3c8a4e0bd2a1d0fc049d9e01b5c2c122ff11534b5245b3275c012495484010d84c3b0209f216da012f60bc103aad230582e3157f82e09613b2b2684f92bfc9e2044291c13091a281f232048e60b2c8249d460113c0a2d038556b8f44f8258b347b1e3dafd5a5a468a6b8145a608b644bf093690d081d038b8a430acccfd14ceec40e17c88084635e35226927f80e3b8f09004121d0ff464172293c56538ac24320490828238f03b1ed10771e07270cd8bac0737d4e124f1086645264d22ad85300e02952982e3fc8e88c9c2526458165)
(br 68
(k 6 11 0x62050d21d2f49f5789387ced0381401cbd356ef11884f5fd81d94498d275b0652aa4938c43e0b6d)
(br 90
(br 160
(k 6 14 0x5c6aa2f5683dcfaaacd2aad293c5662f0ecb8227e56a48ef319e22e13c0c7a290bc11901d6927368fc18a3502496793e580ff49f0464243b82fde30e91845551fe464120a4d)
(k 9 20 0x17c2287f053cc207f413fd6b45fa4687c22076bf972967d4461fd15c223a05c128c0a1364eabf50feb0805c1470b1a431b4adc74691492f5e3f0c802719d474064e13f2c322693ad9881ce9cdb56315b16c3fca7938159429c9c2c0be5834eca550eb2768a6985247593c9806c1248f97801924ca02008be49c232ac0782615b076d229550ff23f02120938103348488119254aae300cbc5b3109ed0810b1900c572f03aaa5bab0918ce64500c3a13048ffc040b2689b7262228c59d3cf119c166118934645b0c5aa1d0c764deb203178484f8d00613154bd0205825848eaff19013b1b025461300a992a010e87e5b1dc5b593b09a3a674f311e35a0502f96cbc6b49e4eca3c4032ed69387f9399dd6cc722d642749558108ca7119845b2ae0c0801811544eef0599fe3b560245f2810256c4d27aa98813b3c5937d3f685888c8b82aa49786091a9d3f201fab25d57aac08230585f69f91be40f919067c12344b75141656c950e8da3f02d3e584b2844f4952d8e6db5796e8d5b24d1649da9649c3c5ec8157adc2e73ab5b2c5b24e1e98415948b30994ee3d2f09d7f42120e04c062358dde0b1b18c366f1482c443a149dc029b1dcc6a631a78523d3bbb49e160a0fca607630755a378a4442c9c8c05eccea013281c7437da05746509e06b44f005de292e81c7f56310971d03b2983024e6d5b03a01315696c3fd611a9dea3f2d82897579ec9cc203a013b9a48f65941d1f2f098f))
(k 9 22 0x11d0984f010bfa844013115fe278b43a1103fa59ed07fdb8d89e27c1fec70280c69a40edba9cd9149bca6d205c045e0fea540ae617f229012e86234afe5be971d17f32a149641e34f13048c9f2123cc441fda244c0e37cbf90294807f4efb5516a245e05c533ae4c69e0a4659611098740412422525a1f13fa6c957d6241c014456eb31d804aa061d6f1b0be1fd09f2db16948043206415b255449f9e82a8f89f2c4603fa5b814040cdf578027fd1a4ec1fd54d140d8573a81e4dce13ea3b49e2e0242e4e088121727eb0621102938a69fd48a322d13e4cb1f4d004526f0a58c1d7702f9530d8de4e26045a47188c0c2394935a46f4f1b01d5a058d08e520108f82463146c2cfcb4002925f0bf506cbe0447e3d0047f21606ab12238a6db5511d18621155857c9d9857f20514e452f728441fe87f4fc3f3d3483a7302cc42253d583fd45016737783fc133082954f41c677fc887c9226673f4d90918c85a7709d648eaf0c936550f8fcee025c94cee591d08d4210b7b443e531b096d36c01c6c024e30e59961f3d436010f9f80207b5a70b00e4910e899e07fabca62985cca9a8d270fdb4a72dd1ad705c9eca24594aa9a4e7687f6270196f36db96125884213f6c8b24912c46e041b1b7bde213d3ac81b27368e9168113f824d0b827b49e26c2eab1153f61fda796e3f3486c9e09aac7f276538049a1704f693858c81700802c273f1539a442204818dc10765502806c4deb2070bfa2c6055a1d0655706dc24f108704ef67448275a83fda28f5387f821fa3d8425b48c04e04088fc042c9c8a77a303beed536363d07dc63da70b935b)))))

private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000000050100008004000000000000000000000000001, 0x110400004455d5548000400000000000000000000000) :=
(br 178
(br 92
(k 7 15 0x2a80c778226326935afc191d80d2a09f045b0305dc8032dac4266943919264dcc5aa6c560923248ce8a9e0a925dc0dc9f8703006260ed696038649282174125b439192c2304936e62d92c2c56d2038f)
(br 99
(k 7 13 0x11e196489f1dc7865923ff064464e0f436326b0ba9f0747018583d190a9ac06561ad040ea08cb184d8bfa7f907fa3c49950921f5f01a6e4c2f2e8557395324dc2ec9b59588e372c826591b12655b424410585c2b0bb58135509770120310ac87a049243386048dd17ca821898c7ff2e84e1f411746496e67787)
(k 9 17 0x2085f41774e82c561dc05861744c6e9c41231046493fe26d687118a877015b08e12a307c629508c39844135a8d54076bb1ec9093f92d460e670a72b2095454741ed546e3d2091e4107092599c8c5c0c4040e370bc8c24aa111ac0fb58485857a37550e5f6b21caae6594b0048a089191e96556d12c470c4dcd62f0f8a7af3db0848020b7f5b0bc7b6b1196e31630f674ce2a060261c551d3f82c91aa96cfe368481887034b05c065b2c5fc5434092e8c49d259b50441733086e5c8de1c5fe6c91ecba21d1cc25d1785e08c90992c2dfc4384c2c82465f85cb24307e478c38bd3e627b04d7404d64fe36c304ddb3a768340e8a164b5b1de131ef980e12048680d0b048d88a1edaa2612b63683455898492dccf302416f619c26163a82aa02cf61fc12d801004bafe264933a2cb6962a322191c3b8f03f4ba5500caaad0d9040eaaa7c7641170f8122b01915ac1915630249ff0c8324b06854055e1e8351a8f659056c5d178e8ba9f04adc82159621513af8c8138cafe18d8984b0aae47fe2fe8f76c3b03f51e5d2a892471d904329f06c0c5d0e8fb18dab520864560fb981b3b1fe4064e159648ec30fa5898589f2d98c12571947904964523d264b04b985e7425aa8540b5b0be265d1d0dc0c2ece00dc30496c4c5e1d1f774f)))
(br 90
(k 9 23 0x1924934804465d0c59234a7cdf2a5d270ce927f1661d493f824653f8009d93f5245f24e3205a283d1aa37cfa9ca4602a70b399bc1cc02323d9f898320fd13c7ece12aa1640c033b278aa3489a5c06138048c25ad4a0482c5ff2e84ead4a964ee0e01c74129e4a1fc63099d81c2c07251500b2f84ab4caaa8b3f924010ee48543416f643fa7ad25c78d3ad8d2f79213fc4e59b2aa83fad0d226aa4602c5f64693d5e0bca8dc9c1189afb4ef15b04c653f55491826f75bc554c276a7d2e3b03f4ce134908efc5b8b29cb792326488dfd4a0588c542dd18651415a77665d090a8742d89c243a928b175fe3c05e5cca2e48f9229bc642e037b005321b569daa8eb56d1a4b24268b8a86d8876cb0383583fe9c460751f7ab4031f8040482e9cb63208dac325b45ab0240ea3530043617038666c45568ec0e22d465b193f9ac7e454947812e786154253a3d3b914c6134248ac95b0aa128b039146ceb1d61a7a94a30b9929e03146e78609026632682555167f1b0d1ad960d0ee2e1e9f93d4ccb07f9a41323151f026465505f5f85c8ceed67fa108d3b8080f2c165b2a8169a3e026026f24b24c34257e9fc6427f9343453935ac64bbbbd0e13268688c552c0c85a3cee065159d4e08c26670b15128341b34a9c3223090644ae623c92b66b060add38482d4632a50691411d3834547db41baad2a2f4b9e68f0d9aa4e9209fea76d74b92e31275510cd25501b7848072c96d2e120304b1e55001ab138ff2aa8f2d84a4812256123154124915492fabf0d004062307eca125a8f249a08c92aa4a0087e432a9ffcee5d096be1)
(br 82
(br 158
(k 6 16 0x676ad3195a3d3191bf81f60030992d4276fec10ec6e0207002fe07eb271fdd62a8b19124240025d131b81fa67192749a3c12455b)
(k 9 20 0x2d47e82450da82451f9ce8476b6b0c0200d042e3f0dfeb57d24c045aa6ad8a802031e905147c0325c1da3c390caa1359619b28a08e822742399351a0bec0eab41228f99d2c0d93e5424a509da5f044111321e745fe3bb24a72b83ef6406674b2d9f44b462344d410bfc9d2607d9ac9301fcaf93a0d086f272a80386c6fbe033493a484934aab240734a5c064f43ea2991a416c8091e1317c62133b03f46c6b16a47136dc3254ba555b1f0910402ab539bc6313f47eda33a28991322f9966453948a0382718ece32a8ff258a869c8a261b9161c2d41fe57013787b071b9a4de4fd1aae501208221d2a8dc9fada452df8a480bf24127f50af4b93e0d3e69146f1bd2e12f160d8a84370393457245989914928704f246922b27049a96324a151d3915b4454f00437ee483f6df2696f047c1867a011326a78dc1b0098c1c072692d24608fac7262c646903ed423d43ff2da49549c4a0be3ff1b0dc0efa8a11e85ba034381f68f4b10e4e3219c121336a2d4e324b2d9ccb22f5681d0a8028f42258f96daf04469a5365fd8fd243e13aa83ff18ce64ec32504cfa1f452d92c1b4696d1e2b26461144d22e0ab4124f920a8c1046412875680d5764c145a4c24d379d6ec3679147c46b61a0436e91f24dcec28cc61903f65cdd2a822541aee7a46a6dba2f0f809bc110c85e3b009243e1187dac4d49a3d421f1507d1e36c6061321f2198c04233e0047a7e6923865745d4f00dc6004073e92c90d13c2180904ecbaad2f137f))
(k 9 21 0x1240612c327a8c2f955041be6544159865541b7d4d8040612da2fa584e9b556be3223150aa7d23ca867957300dbc1acbfe217d6495504118b962823a4a16a9a106d48e950ff2d649254ba9a550951ada4c39ca69a65e8a8dac462a24a85820998c760bca8744a89c9d8822d72d82f36530be57934f0f44f7d00c9ea62a9a26a54261d85eee7fc1c9324243435fac54643bb277c17fc0ff0058d365b8f2300401238762ea3ad8980c11fa26be97238c54a3f4d80c6c7731adc8e011f4b7b52389e1848633f3b9041becfc071e4d1da9b8f23150b64f53a980407462682404937cd24ca7f29c8215c9191244f0c8a87e4f0ce4892121ada32e7c6ae4b58645b23046cb76b5b259e210c854aabe438d646030a864695b8675fbc4ae49979e1a0682fb6581dac09d581cab438cb247fe9a0b8048200b3c2cc7936ac22d64a89afe1aee3b84432a719746152a86cea584d65a8c82d6190c649648b69afe1a1ff2c461926826e4bf86b69966d6783446194b451f))))

private theorem closed2_5 : ClosedState 0 238 (0x200000000001000000000010100008004000000000000000000000000001, 0x110400404455d5548000400000000000000000000000) :=
(br 178
(k 9 19 0xf6e3471f14a24c20318c13018283ec5279ecd21344a1806894e87584fe5e2e47cc225e28c201c06d6231dc3fa35ce8f83e890ff8b6fe1d2f4a85d3d8f9fd128e1e964429507d05a61c61029631b17f562610a4ee1f3d04e0a4a4123001752c949aa06d73e0c68e876b44a6c5d4495802690587cb689613b05d033d8f65e95052d0142a115260aee5b013052d938c4ee1e84cc6223b964272a00c0e0a8b96258147f95f07a26430e8ec171480e1c9f01b08432a4a21c0d2a132180e3d0b804ee1f0a4d28a410040e162515adc488705014768e9f0ee5909e582e545b058ac0a231505fe594116d1414a180c0a1f0ffe318738cff65efe0160feb8c3a8a1867c3a952523ad0940ff9188b438ed1c3b03ad25e864e6113e431480d5a4e5b13c7db424410ac824389075ec7b44a849412189ec34bb80c623da58bfc1ff152d49)
(br 90
(k 9 22 0x5a7b4b9943d0d836d6bfb21297c366b7d2312e467da318d8a163285a12803013f2305d696d843bc9c24960b29c12c29a01d8612613e894093e92d946335934441286c3d279f43fe3b40d848d1431f596c8a050114982a8c62160ff8bf602a8d143b2d8f4948c1de8facb43d890041a4060716d793b2cbcee3f0902c3b8fcbc2406018fc3a024b8bfe6f1d803160fd1c243fed7c237994764f9bc7602110c64f0b12825460aeb044c25a045dd461d93f412d7423788d1e824fc2e32bbcf8ee8e310042d9ac12caee309cc2632babd8c476c524090b40512074256c3b44b59843284805461128c22096b30d081f792274051b29d6c24fe114483b83f7460b26bf8897f5b028023d27b14761bec9e3f1da3863032f0ffe5b08cbb5a28b601fad65b2688912233101f25b05036c6073b8776149859fc9a5b4487a319dc05ad141292a51f04c1165b18ee0109b2cb427e98c012da1c366213a31187a30b845203010282d00b147f564f138148d464a2b4163b59194f45a034d15)
(br 78
(k 8 17 0x2c036ba5894ca00e3d14858052cca059a452f14b9f4ca3f9452d07a0d8f4444e2501c0602a34922b5816910a8843b8380400c89ea4c2100b0a29184b348886123105a49e3a1d8d21125984820635a1cc20e0290b180e2113044fe29209dc261fc46c60041c7aee9da34512fb071da833acb4d25c26070021bb54516e222f4ab5ab4b603cdc493a1301848f82663058633b838042d4b994f52646a308c82653f8fb240b610b47a0113e656b168381fe9f4362ff309040303858c2072f918caa311b5b182ff1183f019688c451182be898fa690584a4d0811c1eac0a651f448244e7f082651261d057723519fd15920fb)
(br 194
(k 7 15 0x1317f88cd6a32081407e81c4605358612d08964026b03b1858820b35996c463108461941637dd9cf90c3d9737b581fe8998cb4250ecee0b932f9ae234984a0a08c2d62c6136b0162ff08c4c825a92169ed8ac2082d6163e8a09)
(k 9 22 0x98c9a090533e6f25dbe231d16a28024d31027c88d2562d62d268023d51ad994010d8df620086cbe0b1e91a9ce318c0e3608efcf4025a650110b071193d4629c2921a8c2d2e650bb58be46c63793c4d2403f47a160dabdae6508822165a9a9600e27c8584cb62311138ca2d9944e9202c0f95f97ac52e4b3296a6a8c54031e99400d15244e4d07e8ca0e07a018f49693968b462db3c4e085ae0b493293c4f948ca43634b92e69148f61c3fe8a461382ff5397d2ce33da5c5e46138582a9a5a4a1649c7b57858b4241451b5a2453b58024690da815f4070198c0701803371203fd26463588cf42ca700663448873cbe926b96d347797c21633ba49184b97c037f02d1a4934492685c0ba4c4b585a589a126d45aa6d3a8c96235b0dfb5392a1d4d6b3f81103a32f8584ffa541062cf074223177a31196cbe1305e9d411e87426074d1500a424eb580ffac41d2ebeadb2848f82205c82215b1f5889c0ba8c1512b10b168650bad83e8258994925a894d12c3d18a77cf252351934b61f0740eab5da920a0196a24b61641456116c3b3108884736583a769eca81d12114d16a0325a08f455a3a6d132a01cdf6ad114513a23caad8842724058741ff8d844d7055fb59844e2504c0e650e8144e2a0410b997b40e0944845acc23f227f04e4a1f09e772308c13d3e5397b29606ca7964129c82230b1f6b063656f87dac0597b1512c32205ab5fd15920fb)))))

private theorem closed2_6 : ClosedState 0 238 (0x200000000000000400000010100008004000000000000000000000000001, 0x10000110404404455d5548000400000000000000000000000) :=
(br 108
(k 9 20 0x9c6c1a0bcd19d542d0501a0b634e814d6b20b414ab8a029254ef15b03208b27b5f83401ebc2c1a3a80e5a87890011b0b1e8357c5944bda485a89004b33ab140d9c079f5510e6724abd121b12809b5846403085742109ac80e2577209184b0181c0566130f40e41430fe86750b4ff7e5d1740cc25e01faf3bf2480200819044cef3e95b527c669512c36b259d8232775505e017f19886615695ab517e88f9a890ddfc64ee92763553a630b0681a0b41c2c09808dc66be0292a49545507a77052e9567c5595014d521a497da863124946c1b1ea242f2381a980a6d78b24be1a064ebe27f0b14c3625058380b49414b18cee27c3fa654a9dc924a0298c053e928c6667761af926551fc5a921646520192c1a19129043f8c92c06f14f80b191192c4a41cd2732829233ba24cc653fd691204af30132b259c522fd9c522fc1448c8bfc10be252c292c874ca072308ccc33b292dad540abea1632896107d8419f2e852492f0ca928e124aa3feac874ba0fd3143aeec91ac322c9546e93121751a06ce9e368552d3f8588e4e0bfccfe373b8740a0e8f442051300c26330c8848205874969)
(k 9 18 0x10d3faac533d381605f15691ac26a81f9136299c13119f41a675f12958132c858352c1850faa7b18958823098c1a57e209f340a09aaa588e9f3c41fa872a84ead135f12b3ec23058ca4fd49aac0bbc69caa2d8141907e51d3e39867c55a4e4a89529219b6434aaf8b92a03f4be8e43b32ab2ea93e953c4b2b903a38a4656104d0dec1d008a4b6ee18442ad32ea84e2105e68b71d10bd8b20c8339abe0da55ecab772910ec51ed5e264e55959dda4f10081b684869272d809011b81f607f88c64b714a8d9e930d0fff22411321b2d9c64e126100fb49818f4321a571202c8e2f4b1645904c1fd23c99380de6cbf264e2b6d0903fd2fc983b561dc56b6414b170a859099540385c4a5a9d9e5387504a9c042cac1ff0ac12ad6119024f1258981434132b57c5fb1605824cd2a8241be289128a4a71c66544aa854344a090336cab3986c2415133cc942920b151209b1454f1a32a85b483db3b145517c4818338972cc2231b59822b14a8596601f1134b3c4628904f94499feb107fcca962269c321225044631799c0cca1aaa14817624b5f8ff22a565a00755120dd8a0517a1c2d127ff013ca8052c83120e08e2f4bcd2d817a1d2f34b661db04fb891185a2ac6050306c3b30938344480986ab3d0b0148e9f448770103884bc3d3488655b44c5b2544cc617e45a951b98c9c5b213340e0177224ee5762fe0481fa7b6291a43892245e52025b6efb29c389eee2088822313150e6195004875f328c8651720b4856230c9f41ff30894b474573382e07e88c573db39284666d785ef6122e46227d9d4be247b18a244a2f2d0333))

private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000000010100008004000000000000000000000000001, 0x10004110404404455d5548000400000000000000000000000) :=
(br 90
(br 96
(k 8 17 0x328640494be1b05f63628640436772306a25559212b08be0d0298513e21b86304d58445cd225c5cea0b8ed2ec69e01ff3b02bb45a5e07e47e0927844044c64f797c892309c241f84b24bc1c0481eac8a344cafa1731c241fb3f0880fd439880a45188bdec3448eac622749af80917c9986240c03e44e190feb8c221f85d121b004259323031f46313a4db6776522a24220eaa2f93c2e1106c2ed111c482401310d044622beceb61251549)
(br 108
(k 9 21 0x118949a2f8f41af30c93595e20b04fd33fa92c0579bc47e255197c62fa07fde22fd328050b3d28c3787f48e770e84f2991b2928ef6e1bcbe1ff498ad255f84b26464d059e80325bb4b5319d93f54f64d1b6b1461911809347a777f03ad6118623a77098087b18b398c9a365a06d62d65b1bc480a1a2b4ca17eb196cfe0e8fcee5a16a68321a0582a241d241d78b75820b4ae460b19c645933dba7809c8efcfc254b2ca03ea9fadd8d3b561259c9ac908de2971ad261c2512be217127a4e99c164d2ff046343afc925a1b41e24341102abc67094b56e0d188083b9ef15925a8907530bc0188b1b147b24b38926b4d05e7b0ca64ce0607891b551fc2dab058c92a9fc6e1632164645a5b2a9d8c1256501312918c8030991968b7127a00149193f8593455891b61)
(k 9 20 0x9e06077d2faa8c8b54a25eb49803e7d5562496150e508a2432962c99c223d04b2aa868324bc922459091e829a70ca256c309d83471c48344c5b2a2ca1c043f098b4460d150fd168943804dc164ed8b2e16a5d1c6e3a0f5ae7d0093fcf3026b55423068a827f96c264b8b649fc2a0a868265a09965c71204b4e233d00c0407c84b5f091a1526813190a8b41c0de2d5ad116f840a2301d39c2370e81407d8149fbd603a16db693e8d2d70eda8f6892f9f5aec304cae3a9f26064a4971c6d2970ef0c5ab554240fe91c3a6129df4aa12827845693c2c127f8d168093978269b8a89a1d49a94174689f2010e8a92aa507d8172c37529381e92e5aac0eb18f4ce1ff0a91867e81f6053ed69b43a8743ffe21199fb566b04d6bd89f69c464e13f54e3f2d9b407fc8cb6cbab04fd7b6a939969aaa0aa27adcb2509017c5c25ec4a633b8e863a7070747e77a12d3b44a2321cc60b6134e0e4d25d58c87b151682415ab0d650066506e613384c2c640b149940b3f5a88cfe2a0211ccfda370a5029b88dad5aee2680cfc5c4b0588c3235bf9e87a92d355edb118c8381625bb8647e02fb770b3e864c23fa126968032f32c4e1b1541c59149fcdc1f61e85c66243fb249a0dda88c0c320702d2e6194c5a2eee148640e17890d1103b6496a1c7512031b85963338b4067f3b808ce890185a02364480289030d3149)))
(br 82
(k 9 21 0x2c1036712e2482609dc3396e692e0a5944b687fd0c503c943c498a91dd287041f6aa0086caa007920fb8900cb482c20073e952093bf8309db8c7ab22d04b6b26835dd12518349a89b111c2a066e068656c1908206150c8a4c696020c877099693d9603ecdc0296091d104120d5199fe518bed96932687a319350e0701d1c1a19449b80e192240c8e020048217da8dac74aa963f935122081d2c690a8940e4d931b52a07238bf26124691c2a93043eb224de1fd2381f91527e82726960235a2c0935a692d26011d27031abee62cf66b09019fc14bc09fa2725af0c23759339f836252aaf83a5b076b5e62fd19c267a0096c4f917c253493e52c0dc6c0c7a0999c2781bec991b58322327cde47134dec5fc3d2d094ee3d06a978191cec0fd1e8d82ccf91c4a03623789001135793414aa165545e378904dfc5a1a2c954471bb8e7c0c8f4043a550689a230682c38324d43a265c0ed89695a08c1f6d62d2f0701fe0bfe2415cc6be963a370696d051401fa1bd78fdac6d1b99c6413290129c3f9659fd26a5005379848e1901bf89f26e674b1708d07e8086c6f120b968268156a2ec35911c2e0bf4ce7e89030d03a1bb3b584c3209abcce030d07fa472d0dc324506c49e82ca26bc7a77047af07f68c35da96450342d518358e85048708b2646a3098969a97325161357a8464af3b868265a0526b4730caab30e434bc4838881fe9345c9e178ec044d588046c171b86764dc9b48ab12d119d4023a168fe2d974487f6a8d8dcbc6101033149)
(k 9 19 0xe7318646535919044d864cc358985ad735b18a9072431842262445a368d03fc04d62ff04e4c3335a0af8010b4020642650aa010fdf484cada6b1ac5a9641250aa422d05fea512b289e128d22ff13f59414b790d2e42da120ceaa16a49286762df8010eb69ac010e9ac9525f4330983f6828a07f4a91e4c5c7a09653093e09129692a6f3a8b412aa190ca3d688a8643fc8365345d384815a74995e192bcbe971b0b90815a7110d4917d262730806ef32846a6318653df46b2ae5865c11285fa09f25870fd934b4261a5b09efa551bcc62fd2684f1b86e3ba7808265b3d256b4945788611849c231dd3d86fa4a05fa1a1b35afbc40bfcaa120492837dc849844a5e037ccd6252794d14610a5d4362504d7c87730c30912b4865bc8422920245955650c84b8953c324213ec124e929a660aa3184e7dade20dbf0320308b2c5a87318b80fd0b6748e6b3d0391406854c222193f9152534496098c462d1383665008ee133d2497fe28a3302f11435467b7f3abe2d829450d6065a1732df817e59225fa284c3fe9207198b4c2464a96154348a0c8eb0d19a485a331bd2c32089146c3a994348a0699865255535e209a8a96a75183621618ca5aa3153c5e6460aa8a1302fd32aaa68aa6f3ab0e76fc357c450345a9d5f7d0ee1330b786c0daaa689e213282133151e88a65cb21cee130d49256d05)))

private theorem closed2 : ClosedState 0 238 (0x200000000000000000000010100008004000000000000000000000000001, 0x110000000455d5548000000000000000000000000000) :=
(br 142
closed2_0
(br 94
closed2_1
(br 162
(br 150
(k 9 18 0x4f1350b6c165f2d83ed9411743a8105cb35b85ada841d65251059217c8b36680904ba60e48034c9357f20fd81b2b26bcc834fda05c06c907f9053c4fa65165996e2bc945fa809068c4d459a56c8a1639566026f0047b1602e454f7b00b94033b2320885548b7885f2550aa475bad8443a1f0745f04154ac368d0116d647a162e85f2830216ccada6326826253383e9ad10dfa2f2aafc1ffd62a323485d1a6f85c33da1d8c4043d46862021587d556c3b23bb88d954d80217109ecab0e15865bd2f5e172566206407e98b54ed2f5e360ec2e776fca8041c3b32a7c59ab42f0e8daf21cfc8131030a70c80a4f241f1ffcab02eb0acb6d9ad2f11cca4097eca4d5b00ae8481b24c324ff5fe09047b728fce53dea87449b55ec9a2e1cc5e0422bc5160b2b269b4641f0384aa8cbb222dca2f730cadca1004ef3e732b2689a8217c8f77e166b597ac0fa2a4c6583f6cf49e8b98a722a8c82320fd862133b8f817ce4ab5a28b0d9fb68160922916329a3684ca7c167a4c164622b25956cb536934b61fd39421f2696d9e5087c9a57d619150d)
(br 100
(k 9 20 0x95c7e0b10bbc2e114693c2a055664fd0842342f11b081470b04cfc13128645427eb64a68922432aa03864bc124f1b0644fd5b02519048d832b6895d6900d12090c8128da051a26070b8fe54191f994210384ca42e0205c0255090c89444866555e0b2993f56c1685807de22067b446d91be452895dc70065df10aa9dba34c7b09720901a9c4a2d08807df3485c1701091a704924025aa6111f93f432610c6092d308db989e27004233e493389219c26094f0fd87c0d318490d6396c4f46afd7033445fb01c26a53b87e5365338bf7b2610bfc54a50bfc1d83bb984cf360c4ae59ab036bc21178983f11d5bb8a124eb93a04472489c774deeb284213675f330cc751db1894b64886c3e8d010421b63110ec22ba09fa5a3344894491187ec3eaa0452a0180b148e330844a4f2a912338147c9ffcdeb20c8a13b95008b62507fe36424a956045b2f0321fb538c8dda222603fd1e310a4f10bfcedda0216bb51222160a6d244da93f423168244a3b8cc263b12a2574021a51a8f9298b656ac25098661311ae8b52a4211070ca19064cb02b6788be412336100c3f907edbe2fa245aaa190ee2532d38cc46b6538586b6842072cc7a1524516f3330d978060d048b466aa2db5c16151f2549179baccc1aca9a138345f6d2683399ee87cb64d06f7a3c13a3c8c3767cb5e68fa12d87d122609c1316a24b606660d09db40d4484c36be4d0705fe5509e241a1f0b45)
(br 88
closed2_2
(br 76
(k 9 19 0xde4a9496e114693f41b03d0846809bd240fc62d292d100d3928de751096e7e058d83b1a4846dae09644042e319a6c41b0376e27e38081bc72107ff58c8018d05f227ca445a8114b3e3c01768a502a116858010b191228101440ac8152542171ec2d9230eed2170193c1365d9127058d96cca0d85c4a05c6cd28d5f6880885c9c163605ad91ba20ffeb194d5192a1b14c442f438080101d2e6911188590226c26486cc90949fa021dc1c6201a117c16a14791968163f2d89e251df5aac64768983a032d0c832af3b8467e22cb3d01fe6f2c8de0bfd3f63d1f8924f378051f42192d01dabf63d421913339848c85b4ab1dc444e010456c17ca84145885822813ba4994d75b01703f69644415846308ec83d86e9e040f96c862110c5dc9e016cd09340b87f4ee925a560b87a1104436c657c8c44e7708d0fc938c42cac812d9dc5673eb8c65fb006023d0b6d5fc9876d915ff56278b6044d310942927964925e0e6d81c4d4f3b41f916b94ae7e1b0afd6330894ac0a44fd25158bf45b026717102651893c0c0e0d93c9a408b94a9825168c93c018c8ac3e77ab09ea513f4c24a673b988ba8d094a63b639dc5c874695c5976d58c4fc63924463f2712a78bfb10f8cb28c6129dd8e2e328c56427ca488b4169298c646b939f84918938953cbc04170c42e022d0c85916bb98cfc0b84c0602ce2204c940c8fc4c464d05a9209e3934a43fa065da260fec0d3c2ffda49ede0d825230318c6309c38c4fd8e670ba266712a78084d75a540a324cb2b1c19328064a1301592133)
closed2_3))))
(br 150
closed2_4
(br 192
closed2_5
(br 154
(k 9 20 0x44ace1d2a4702eb4b6e37f5080d3f91c0adb226502d5a5b811981619a5c8edb920b6ee6317ec16fe330ab931256105b54a2b0741b0c9058ccb1e865345689a749912268d81b20a6ad868952b86c3ac635a25929a0ea24feee9618c77c901935ad12660762f2a448089517008d876191d0363331804bc0cc4b520864c544a69ddc606534149f17b8c2cb5a24895502865342cb59fd8c6d862c81c411d87f42c80c527e0387f436c647225dc04770199a29e64d80c56e3590cc74242903bc59a4d6580c3d0fcfecb44cf808cc4c77448644a85bc52c561d00b8915b2cc677208081fd7982a2844ac809dd2a1d31224cc0cf9a2c8b2b308cc2604cb269ad12309126b4d7784c1c18818ed613f0b21d0b04c1c6411fa133b85b26e52c13331645619bb98c54042a8bcee31b90d1ac0718bb8cc9a0380536e38900c354c7703830d1a59142c332598c030dc9411e772613153466058cceeb50c2934b199371e243b9ff46289c9171641d777798c27863f9ac0d3581c4c0740816770d8900ead35a2e49e8887f0c82466012da4b5901874a90c5b198c4332da2404ec0cd7201368485fa7f136f4b81f91513e67f5b19843af9358d935a5e0658c26098bfc120a4663d4d10e5e97632086959090fe92a13e30869a3317552149)
(br 178
closed2_6
closed2_7)))))))

private theorem closed3_0 : ClosedState 0 238 (0x200000000000000000040000500008004001000000000000000000000001, 0x110000100455d5548000000000000000000000000000) :=
(br 90
(k 8 15 0x2346253129e21fe8ff64313f663fd95c7c3fdbc5ec74b31bfc445f46aac970f8e8c4010ba5c446a8d95c87729147462119f0629fc122ab664188448d9e0c57298ee7b1ec348a3a31ecc6ff1103a074510f90eb0acd2eb20eab826b5943ae4c2697164ea972704d68b4bc0b825326717918282627918942905fa44b3e0283ec1196d8f820721c081291806139ff183006ae1c83f23675ad0fc225c90dc6312ccfe9a640d228fc6a2d67551e22f16594d54a6399d261948c5a2ea5e91ec23a51fd582e2329814440fc9dc1fd9de949e720d8044a15136b)
(br 166
(k 8 17 0x9707068fec6214b6c1a2d71a152e5903610ab9cc9a528531076ae132781c85c8c1b822d359499dec0b4a50a077b25d5c232b96434fc0c771680cbe01c0393a7d0a29ac7b0488e941a069165c145f049b62f0c4a2be5900c315fbf2dd8b026b233500c0a1317d5a0fb01462e6408459c18f79446a0d8fcb2135f02fa9de3116f5ca25914c59d707ec8a3f06af814e61c673987e2157268f64d1ff39a4db33eb80d919a9ce5723e4821abfa60b43669379a81420462366a092315d023f11814e41a4f8a40de90070a2941a04ec9a67d310d0a67128a64fdd715)
(br 88
(k 7 16 0xa010f8f65701446773d83a2ff30fd8361f350d4722a5a08f882e57077bac10b8b272608f87ec6b0a2b8b2570fd893d90bec46172f9ab289e3f0fc025e26c3f6470ad580a8a3511f6150b88c882095f9cce609187ec7b2285e451ff8f83e2fd17fc60c171193c2a7700c3e42b29a8e6045f4d83bce0185fac14b91d8eb20057c8fb0eb1c7b9b5711a01571504662c71bd3)
(br 92
(k 7 12 0x409396f5cc2a502fbd702985946a1a86a0167da2674747d9e26b0c4d20fc8fc9fb279b1155a40b596c3a4d8fc06d19302eb835018beda24d914b205d7650d42ead0d5ad06be460c43ff07e4ee3f02e894a1fc8fc3ff03fd7c65d715)
(br 99
(k 7 16 0x3fd972133d9646281410b8b213391ecb2392d93c84391110e610189806b2360aa6c650b8849c215b3a4234a7bb150a99350264207451edc6720a02922654ca153e06265063b031313e13038707626974c969789e2f01c062048c362f089aa95d27fb17ceee1136b01c3ba4594f6971d78c14174fb8ca61109c3826972d1d)
(br 113
(k 7 15 0x2045f64152af8d40a50abe06628d31cde63188a8725363b94424534eac428185cc43109c68d8084831ad35f33e53207360e97c2a0e48a3a369b971ecc6ef5924c26590e42e7b0dcbed88a410d8c532973580a01593f)
(br 135
(k 7 14 0x432382a01d583f200cd83b01e080a7b37f84e7c910d8ec3a179961015aa172053c722fb137720509c04ac66c7e5fa140b2823e26a0d8442e431f87e174087d5732d66b92e030f8d66c3f0b84c1417dafb9837f84c2fb9f1b69b0fdb4dcc734a1ac027e188d9ddb61faf8ee5f04805b6739bc7)
(k 9 17 0x1c8328873235f030841f9279dc622e0d9c821f11820a2f42d0a0cd6397b214ab28848f66b1881c8c7b396501c72310e66c8529818474281bd81f91688c141881b84ee27e8a84e310aa340fdf38144600a2f531fd88d1a31dd5fa5076479b11c12f607f6774d8c4067ba13900cf62e08c0b3669b6d567311c23638fec0a02b4d5f7360620b4c4673133f1ec089dc973d8c46e84e41ca5c6cca7b39d82853d9974c8d053f1561036b1ad2da942751ee85593a8f74bfce0efc7d707ecce060ffd1c07cfc0c8fba0bc84030113c17804627fdedb1b2731c0a02804fd7c8c6e89fead52a6c1d0fdb60a465f00ca201403823fb4d97c1f31e7a13910a3ba178995047b818a40a3dc0c535a0f53f188193877040887764034f97cf64e1099c17c40097fa5152818f83ff8d9ec4fd392d45054c200da6735f913b8c415048a3476b1788e2f070ebd88e1148c3fb46af8c64f2f85ce523eb87dec1731ca62303310c5b65fd31b81067233c4a404de1707cca32b4c3e17e74d05426228e85a5ef60a85c429f85c13ce18874422f169182d231897c423e17e98d83e294383f0b93c5a460a01c28c6e700c0398c0c143e468a1d0d9031d87603eb4b807e65a17e9783fb01e5cd31f0b8882214804fc4f14b9adc7636cc65f015b8ed4c02a7a5c1d9644298185c9e1181c1fd93c120ff9100e76e523bd83ed31b810cef64d16e752332c0b945e18c2e53408193403d2116b35))))))))

private theorem closed3_1 : ClosedState 0 238 (0x200000000000000000000000500008004001000000000000000000000001, 0x110400100455d5548000000000000000000000000000) :=
(br 102
(k 8 13 0xd7424e02a8c96c24d868d42fd3f283a100f91f429956c1afa5fa0c0a13f47cfaa20f80ac747db5c214bfd20819fa774c4135806f62144cdab83f033591c359387d4c0357074350343b281e971ad0b361fa6c1a0626c7c96275326c7e272085d5e0cec852246a290287dacc255328d6bf0ba1496052d4308e1ba4faf0b4216c1928a63b1281a8154c0cd60c4aafa278309425038514c823141a74863e9e32b444a2f238b52229905ac11358147d0ffbd46b1f830f0d721069a9852c214d84218ce81c9641e7d315)
(br 186
(br 166
(k 8 16 0x1a623024d2621a4ec2e294b8d52b8a6cc3081c5a09236995e5cd21e1481c2d2f4b8241e26560fec8a7d144acbe17c8cf141f50624f339f88664670785bb0d9cbab862f70c5ee4bba794fc260b4c2368509bd87b188fec3fe8c4fc1aae7625c8da61fa254a5611b4d7da40c609dc8c110b81ef10b81c8d4c860b92818cb8b884124107f83b3b8560323f169826d2f6149ce7edb0380fb1f8bc4c6e1c2308c763fb52b4c1a0bed4a235f4b07e361f7048c19d5cd25a17e88c0dc1d306c25f540c5ac161048949c8534c03ad428bf6042d4b15)
(br 152
(k 7 13 0xe3315c73e07a7c4a43870424127409a64b20afc2806812280fd697c0c8ef3d54c90cbc092b05cd257149b8221b42a7c6f92085a3721bdc9f23c38873aa7c3f843e857d4080f0fbe904f6812f6b)
(br 156
(k 8 17 0x3a3a57c0a061707932c10481a091f0b92e1dee23e40a450bf65c62a7c0c8a1fc89681e750d8047e0503dc3ee1701ab9bad34d87c06c322a0412375224e096118415a40f0b816f2af8fc0c7096ab8410f08b487fd816b26c3f03166033485f67d81069157c0f229330e3df288eee5a766a90e47130285d0c9b2f92c9430b495cab5092c847d01208d2413b0e337f8051cead62515c76168be3f6b47c81807e44f661b028b48211f9e17d0ffe8803573489f4c961f1315)
(k 9 20 0x4c90c610f894878a5707c8610ecd1c0fc5338999d133b0767e31314b4311d8f90f8c72cf83c77ee1d80c4a2d1843f3e0c70c5603095853ece430c43e4347870b3170386c8cfaad04915363d8f7a6453e807f676e3b3313b966137b0afb74aac348b2e565a0bbdcf70f3db8c579f1f354971f41734959687cc41f0240e56f62ae5cce4b77871d21c0061f670faa0fa5c3a86570fc62432bfb82ed222139a5a648a7c5fa1ed147c3b0f90c070fcefce0f13b7ec4ba1cc21e999121c0fc38edca7e311b00ec24501bd96978674f95a6c3b4389f631178be310bd3ea6571f03371a4ae876a89fb3718f8dd048f88a62b0c3f898a17048c3dd2f0a8864b0d04cd25702e099f33a5c1b0ee312efa0d1f41bba5e7e5a4e85c1aee09f63e17e8030ba1cb413e216a1bd8280f2580cf60362fb14c6ffc105c0612ddf1051ec43b36e8fcf83e5f028d212984dfedd10ece7c0790a38564767871846e038740f4f9dd84cf66760629f17eb0a1d32250497c093e08c0abf0f72bd80f8ac0b1a9d0987b957cee1ec2369c385dee0a4ceeec54f9eca61737f84c3c04c04125bca1dcbfd098085c45f41101b01df8157cb45f621c128e37218d27703cfcf65a5c8f97852039d90dee9f07c867fb816b))))
(br 216
(k 0 0 0x0)
(br 156
(br 92
(k 6 14 0xbec27b475e4c3f90228185c8f0235d703d86a52893c145afa1a93c4f3480c5fd008fa37a201f66976f559d4c230e8956757b9080fb301651843fe2a4b)
(br 146
(k 7 14 0x6e8a6573b97ec084b4362647079d409170656f152d915a4865791194039d139a4375be84e43525a945c178187c27db495c6dac4faf8d4ea1b0b8dd108fe42a0d04a985f22ee88e9f09042de2ad24381)
(k 9 20 0x15fe352b9f4d12b94c7c7d2b82e57593b011692b94d4435db1a4629e01f23f0fef6c82208fd123553224ecc51db8c3e6b6947c876690fd5c7de90d496e73ee98b6811ab4cd29e3994cb64b1c8ff6f5c0c972050e061d2183e7d20523ea6bb4c8f90f9fa255c2287cfcc13120a246a0d0249e1f1a9f462870f0ea984e2098c135637f8829e3da98d5a66c4703c0f9f8136c1ad35520481dd07ec3e7d068aede890a2db2587c1a7d81471024e1943f60fc91c7e6cc90dc381a091f9aa9881390483e0d1aabfcfa408d81fcbe9023601a0436098d21e754c0060f4ebd87c6b6644b9c0ab9d8035f83ca60792c5f7027d14d3639a51ab590e474301e3b228184107e6048a3529cd8424b09fe1fc91685a63501e10b7c0a25a7a28ed2be22afc6b48845032f9f8c4f6a601e7e7b57d311cd3228be31c35714abe0327fc5f6be8a98f8096179135ec8254c9c57bf0f9a83ee107d140491f60391359ab4969226100c369700dbf4c07d98dec503810de061b352387b629adee97b3238ca0f0198a8ede3e5f8fccec30c4720d13e47c6a5a0191c036f06c3e750a10916f99adbcd40891d5f643b7b08d6d3168623e352848695a4773a83c16899ad02372387e401c08d794031c826916f691421f35b291a1e18e84b26be51aa350381573b16434acb29429140accae7604e865d0c871437e2f048d435c3105028e8716878309ac9e844c2d56994d606e846ade7d030faa500827441a351f5315)))
(k 8 18 0x25c5a07d869c54c8f92e4303ec3e0f95c0605c52cc3e1d3b2cc3e1de3a103dba07d83d83fa0636410ce0605dd19cc20fc11ec1f742aa0146e3d984ee7fb37f80f2194e7c572983dbc1fc88c949f0791ceccf66629bc84038849d36c50ef3e56348e5642b032383513b281456475fdd0148e6113e471b81c6c2b499f4be7221230acce470dc1810143e6907800ab43f9616b9940e4ba1cb54d56108b53c2d26c032d40918029f96be8d9049e446126c372b33954571f23eee4a2431158a45a054498e2510c06051866595641d15c0fb2b1a814d50795c0a4dfe064aaa0c272651295e4852b3810a50e7c1383d5a43894992190eeb280a0290f755a5a892fbf)))))

private theorem closed3_2 : ClosedState 0 238 (0x200000000000000000000000500008004000100000000000000000000001, 0x110000100455d5548001000000000000000000000000) :=
(br 90
(k 8 16 0xca4b18405da95c0e3d3d87ae30f4bd3a0a11a1e46d10993a313b012d0dc86529f43b8fc3c269d012d6b831dc7a4e86ff4f1e84f56028a00e37835b890ec17188dd124603a3b7c1e9717e5a550ff984241705d866e0b854371ed7e35172332b5801c1f025b17235116d063d05a952d12e2076046a01006d481d10281d2cd385fe8ec0b294a2749816cb344172305eea069d46788489323356b33c075a964591396dac0a46a21acf600fe20a7b83232dbb)
(br 84
(k 7 14 0x9d9e17d8e41641843811a96f2e9ca207afc2303e196c8320ca77b811b1c90635a5712d5267101a8c271644e0589d140409c9fa71810c3028309dae8a71a320c8f4e3635cb11c48163909fb1ab3e85923d1d10646ab3a808021c804170cbf074012711897f1058300c0a4191a9c119399f75546c3903b8e9e81e2f061622828b5271c82cd614b4354d)
(br 150
(k 8 17 0x29da97d36360dc1fe85c309034372a8354786528d536d3263ea8c4e3489c54271b86b0e47c35d96d449f2f8d576850d82d1404e046c851be1881856483fe2abb03b02bb076cf43c0aec5c2148e1f93daec254e3f1b2d42abb416b2046e408baec2b4b7024ebb67b5a8982730b683c1814282aeb2d9bdf43744bf0df6e0b83c8a6fc3352ec746e5b651f45e0d49f953b5938350d5ac754451073c12b81c082d06653703647ca04b6d22a9bf2a7c3930751424c6c3aaa352d869181ff06a811b2389)
(br 72
(k 8 17 0x3282a6b0cae1151c8283415054de9fd1042a726a1c87acd29986022a411045fe3549c0c284e138e4ea0be6a723d0d40426d62a1cb3c0a1a1ac541a315b20dd84dc1359060c0d09ce5143f0f6fa8a4d1f49ff5f8730a0aa682805008fc2af10d208270539bb2153a318310a050a8020513dd9c934d4b4a766afd0613a0d861d550ce4239308343f188d56e0227fc4e311a8e968c20d1cc1727ec2a9e2718a3418e0ac8096a27ec2a272d3580227029a9647461028c41ab7764689)
(br 102
(k 5 9 0xfa42a9cbf453593a4c6b0fc0ff2d3084e168fcbc430a01f91f82c187ff440d22afc5aca89)
(k 9 21 0xa71b61d2f84b0d47a26bb454e0d7d17cee06809ae391ac1e6100597470c4886ad92ea7518346c141972c9fa6a0b4497e9b0185522c902766179a427e8aaac0c8e4da4d86730230e041529d964fd653504c9f178182e3bc0e047235299d59414593a70ce64e9cdecd11c988d5f4411c872099d4bc6c3a048e454195422fba151c8f6120a1c8030dd1a1f9d51cd869d02b5c86f65b03ddc24105a56e3fb4ed3c0872160740605054348a93f594242ff356b0e43fbf344720a352d449390a1550afa4f903a772db28282c01b7c7250874020e54e230500b28024b838a11b008841661ad55f1649385e9933a14be1f8461ff0bfc1427e55522853506df96a25140534472361cdb9cc6a0d4143a9b0a8620ea6c2a8581b706267219dc1e024b8e8146b8e42814aa3d9dc6b42e64e03616052da286841a1528a117ddf8d4a72310a17b7c3a4e1fc97c1ec15564ea51ba0aad2f0fe4e4460da10051d07b0fc8d819c96e2b8e81f041aaa108f4624f33c4f8e028a5a1cbac0217cb60a8a350a8774d83fd31012cd363a42adc54173b9ed7e0a0159fe690ab058e6a12ca0730212a51aa9cca5b80ea55bafc1434aaa156eb62f02e692cb7cbfaa4f99c0a8517bd8fc6c3a94c0e17776f80e6916bd8e82e094696482e61971c5aa731c2ab723399a93b5dd8a7cb05684824085f68d208ab50a669da56e61230742e61a09f46185504127da18544802a301d55020501ff2f0009d90df401cf17ea7e40786c7e9f94b828423f4b9dc3101133425e008e9382907552d4583))))))

private theorem closed3_3 : ClosedState 0 238 (0x200000000000000000000000500008004000010000000000000000000001, 0x110000100455d5548001100000000000000000000000) :=
(br 64
(k 9 17 0xab0dc8697311563a550ecc4b5122b8ae4389110dddc1d0383c22898d0f8ae0a18cbe56b148a840d968283a054f8bc361480822060ee43110d838f9060c411cc08ee0b582bf61db86d7c0d93e0f0e88b060c722b7d0a72b1ff81b2b90db76e11830b02aaa288a552d4b20517014e4970f99407aaa0c0a2e394fd848b28e48a0a1b76e17550286a7e1fb9a0ed40559012dc3f1a8accf6a590d4ee8d0e82888bed90296e055519cef0597d5645a7004ea4763862e7e21f2b1bbb0741e11014369601c8306050225605551de0406f05557d148365a047247c85f1b0281b2b508e70516ee8c0e959fc653f8183a015bf78441ce0994731c8cac11d104738611294563662df926ca21b0c42fc95c3e1b8b209a60fdc6af9ef6430d15a24b059888a15e0afd1896451c83b552099c023618964442a99422066e2aa0c6e65c33f2dc221d12cac36158221def27f9a81d81964aeb55510276831b15c862225aac5693c3897120cf6499cc40c9be821bfa885996cf4194da27d89225067fd3715b)
(br 74
(k 8 20 0x53852df7b6d6e3380c36c76a2d58e6c850e86d7c85150fc620db197c830dc4d38013dc2a9c2a5f37a267421846240bfee1312f9bc7f42df40ab8821d27e444e8c0a9822e71f0be3b0639a9f3c5741b659e530861fb3102c1e10d545c043a21c482e010e87cde33de2c11897c3b42aaca1bc3aae0b9d8faa66ee2188d402112b8e704c2acb1c1ff82b80cdfa6f6ff68ae230ae77600cfc8b40994c453e5a94b552a9b3e1452bb54e53f3da9023b597102ee705b3dc6256d4419e2d83d68122f2c078c503b3e2392dd122b808741d2c86cae1144ecb885729804c512299ea34891183004f674a0d5c5767d3d18afb419c453025be9dbe2a563d87b0f218ec531a9ec63ca3db3dbdbe298a623130a194b23d15da889591114cb23ae23881c022a1b4b)
(br 162
(k 8 14 0xd91261b0882a6809008fc220ac15133c541d3183673cf028441d0094c3e14b728844c73995f881fb4081e2f40a98e79e3b8f454ae451ccb2df0787328a785c4dc7e70e63d1ada916850ba853522a626d6e1271571d05c62ab6f96e0b8f42c6b0a038a4ea5e365a85cee350fff67adc2fde905a5e7a7e223e31dcc6a0dfa453baf8c474051aa145438937948a221e80a0eaf9dc3e8a3529c0a5f58e087e011a84822854d0140102e08ac88359316c8b821a84926d92b3744605947b3050aa62d08a515f1aab86ae700d5d9e59010a844cf1442e0aa31568a49b3c0ae70a350ae452d15ca253051444f28828d4a70a16b3e8d363a729bd8e2a28b3c0a234204b342de797c8ea33a87c6b82654285657158139)
(br 113
(k 8 15 0x88026f8dd15b8d4820f805141d2a815da089545c829a03c628185016fc07848d49a456f44c981d08c18225a052a8d4832ac4958851f8d874171b8067c814188db3058d4041f818d9d9e28544b782be52691436aae2228ac02206050fd9342a6f85159a8b301c2915ec00986450585269f822010e9ee0103154ad363f716509d1ec62e256aa1f1aa15361368a0fd8b57c7e3501126458517cac5a20545468e9bc3062a22b1117c8a350501ee74ee797ca26f1539)
(br 150
(k 8 16 0x1fb2248a1601aaca2208e66c4d4705ad8265923a6f0c0dc7df454450e606170f988aa5f1887dec4b27f5a21f3f156967d891b0369b6183e2b66265561c8e6a2c9b2352087c221712cb63f44c3da807008e5f43a41428d66c2df891296161642216354707c541f4186559528f4a29d7789ae34f1fc4ff392b0451c851356cf7363fa2cb6758247cde2b9e866893fa227448a1bf44a27f44c0995f4019f9dc620f61854e178b3c312fa88e872470b9bc8a6e055f4447c960dc3a11c93280e5f833659ea55597c396f32aa8625fa30aa24f6563847cca11194742b0f8aa684b850a9bc8200b2c7fb893553)
(k 9 18 0x5c529ab44fa130ef290312014ca4fd5b07ec1637a5dbe1705872351d09e78fa2f8447e0a17d0406171f8415f1f9e8f8010896c5fc3d15f83f6721a835e50a8e8260367891051a96b78651c93f42fbe894b530e53a65058c60b0f9861d2d955160b0fd87e3527fc16892da88fff0e81eab0b0fa5f3916208557c7e4b1a9fd4c5f3e8fdcecf259dd27a21ef9ca6516e89f2679f744151a80f940902a26030ea9b7806093bad8354b89813b08e0fb0f8163907ec3e0f9683e2d2f8e5f614771fc7c28bf904722d0fd8057e145940125c28e4154c7f448a46fdf8283f60b0dc7d0d140b88874679bc2fb4b689145a0a16455121d431163e3516c161d430443a3f0b822050312dda1155530d41f48a990d961534050046e3d823137ea606e1d33d2d55122d534d2b12c3ec107cb44507816063f852141d0b0742a3f1f4d0440a1e844ac9a01402564d0158a225a159dc620882e6e96aa018afb228f42257021b8062402a59be17258e81ea3462fe89d51d82e22064112c3e9b0aa6014b61f451341f44a585c44451d4383))))))

private theorem closed3_4 : ClosedState 0 238 (0x200000000000000000000000500008004000000010000000000000000001, 0x110000100455d5548001110000000000000000000000) :=
(br 150
(k 9 18 0x8e49a2093416cf409f615d693258820b1590c1eceea78201b06847b3bd6c080f81679f4024b15f08567e0f8047707faaa0997a9c583a0f0181c363280da61be514dce21ac84b3b32874066e1f9350f4b2269dc7e00b29598eee9cd226b3c56215260ddd90d863f02bf07c8e4f15afd4c8550b4994679fe51f4a6798d1a5306e852687e47c031ad76531f1b2083ed242a3dbcd4244283c7c562726b9c69078b23d07618b618f38bf6727394c3914cd2d6160967d085b6937cc096e0f4831e963daac13420f87a6bcf07da2b510a741e1eef93536a650ddc5d39d2209385927904961f95f0bb3f078f8e496160084f1f8963d3d824bfa1f91f0d686bb0bcf33c720b4db49661d04b79a99ebf158120107a6bce531f68bea88efd2143931049dda42b23ac50c3100ac49f219ac7c4716a4b03a3588246d4c093292c877e077eace85634e81530167a07690f47e2c1bd986ce50581f91f03e008981c42a209cf4302bb30905a983e3904b49abf8d651498fe511082634093dcd81209c56933904a8d581f01348fe431604482b25b96e411b3106dec35888844b418ba714f6e8d4982200635d2a21b2b02b4981b4c6c4216fa0161f922dde1331c781f27f02e9cae944110a34339f93f61b4694ed5a604a4c363b144dda44689e1ff1c808024f6e13c4e11013494c11138d9588d189fcbf202dad64b71fda8ce67f888b26b370f60f6b1d4b3523)
(br 100
(k 8 17 0xd12dd3874c5b48d5869d2946a40b2d387f239259381d8f429d619617474c65271ecaa31429682c0da0e9c12855fb5a6804d0995a4721b0890ae14590a2de72998536ec657782c61a34370a12390a64f5289d1a120b16a6ab81617c9fa0b81308cd16c5afcc29b461be50240af8e42f83fad98112e0cc24e1641f683204d32240b58b48301ea6691be54f023e390b0d63a374d0de0b1cb487e1f058e446ec635395c72bb0fe4d5440fca35a663b9c44a25b23)
(br 94
(k 8 15 0x815f85710daacd6b17ec9fa0757f17ef444e0a0b61511680b4a4997dea6a1a80e13008fd6f1e34c0e81705a71f4a932b1a46f1f8022f1b03f90eb4d2c781fe3d8c4ada25a85046ee0fcd181af7b6c6ccf3f0587f201fe1b0fcaadde7ae7b4cac5fb6101fc9f82c1f9355f80a8f6116cd64602fd5a25f0160a1facf3e385b07bd5ec625f6906f9236589f22fd9acac9306a3f276113f413a7afc7e2b6b0ace97787f616bf1ae0ab83e75379a58e232d51bb)
(br 86
(k 8 16 0x1b006631f1dd8407a7dfc46aa1e9dc63322deacc6773b530222686690ef0e04e1c1486d6498120f05fd658f996069c47a9c2584d31dc7ad74aa3bb03ca37d22c13078142576c234ccad13d2ec1eab13a1b6131bd81ebb8b01d8f5d8fb5c8fd3310923c4182d7716d747ce3bb4a68c22100257069624c499354ad7467a092ec4209cf0254cd30a0f865088ffd8414dec625985ff8247fe672325b083ec104c595c1853078069c0135a04d949801f5498b3588163f658594348069c7cac97049d5824fdbb20c3d6100237c8fdd93fa27e8583d7b188f64b614584201358091ec786302ca348047eef3cbb0fa041fcfb6da465b49354c12cf0152e3fa2d4c86bb218551)
(br 162
(k 9 18 0xa5279a46d1a34a986bd39347a6b8b0b3083a030780f348e804360081938d211008130a030043f93f1a63469738246c2fe85fd0483fa36189fd3969a821099ac35824ae368d6f695b90a43ffd414b5858129e2b55613367a82916d3824cb7ab7b4a8c6d346fd8d24d39dbf66a3a934a72f10a1d009a81fe576fdb5c9e996e0b1368d348482c0e188f6142255a2c12311b4d008f81fb046907db0c79ac7a9de9c1dadc0d848b0117e809690796a023f1083f3494e3cd6071106123c7b1c84d601050a51a3f1b7dee76909fb3fc71b35230443f02b64241af2814040900a34be5c804c22fd0742246adc523f0110a842c8c638093400874d51a7a469354c3bc2d8e025326888f84e4f4d87f4544110293c8d288b48d1107aac04149a8c40c40c444e8d0b1b07b9e2f06a4d1372e9cb43103c040e47a6026ac53779881e71ad6acae0201e5fd0114cf4442329eac12018041dc7311b1f2b04f51b73483d04a88044e7e498050b1a2dc040ea62b5a56e0155ca71a10d4cf4532890a6807b0afc242bc7b1c0b2cd2febbcd54b1e6b5591a9c041bfc044409e3cd60214c499f83c8c976152c79aecc3f1a98dd414b35b9d43a1a86b1a110173c8d08ab8084d08805854d441aa88041246baa5c09ab3d2b65)
(br 72
(k 8 13 0xa2341146908f49fb0248b0886e72b83e4b30a3e481102228d4b3e9084b41a988f9693d0b0cae7432b8ae4207e4f4cf138f5a4691e9adbc3e6a3189b57dba9bc3e1209e4fe939f66c8d53154ca9b02c9ed243298e18d1abe9088d210e85fb12ceaab13b09f54c1c1ab49f40b8d3d4d116db532b865613e8d40e571d088963dbf0862200efe1f2f4e8dcaa121480c629d5b8ec7d02c695c049d2194c6e0100b4b53113d832b)
(k 9 19 0x27d16696fc18d4d32749942006212f379879e6ba12457e0a31804434e6a04cd2df831bc0abf1ea9cd52cb4d767afc0786cae4f4688b01d091cca7507b6dbd36d20783f3864e120d33d66c08b4c34fa217f6c54ec28746e352a89b0d8ea1bf57b13c36624d9a9bda42a8da34ae371941be5854e9d93a8d1a83f229418d29d46edadcc68615f6087d44c0ed2099491a9e4787a980fc8c48404cd532d210ab803992bc190c14019a80b1fe40d2e430a0d3331ed12183513853d01d22112b90efc354581fd990486f33ecd462d222c6a1f9348c4ec6cb44e828e7352f05e6b0a468d6fc0f532946a5a13a0f0514d94f69c42b1decee04a96fdc20f69e2e0dad341d4589d07829686a776b00c448b0ca4b2182accb4d6a61678a9d0557024067d0741eae43bf03c178570102f0c781f207fb08035bab9a48617814074e008141ff02370dd543d0080675070488b18adc6cec220883dc63b0233e9717a66b4074e8c41fbed2088022686048053e0f02ab968021112c143e558243c3f2b9a40dae0cac6b0bf6c22d0eafa08a5a3c9d07828fad33b844b44792cf5acac018b51e85bf12cf68b0780f92596b0a6842c08b58744e1a5077813d0382d08985a67d0ec7a68062fd806016b16c2d38b70886c3e41858344f4034f02d62d4b02205b0afd4d4a0510c760282cb4d73a29e9a6f38014b50a9a42015704cb70d8dc22a657002213ba5c2e7d185e0f258c46e29822025fd044aa4583f3bc7b09ac042c14c968b0fc888226236028040177004866911ef23)))))))

private theorem closed3_5 : ClosedState 0 238 (0x200000000000000000000000500008004010000000000000000000000001, 0x110000100455d5548001110010000000000000000000) :=
(br 152
(k 7 14 0x62321a7dacaa570a2d736220d7034b532b876874d80c16b61dad537870a0190cb54de196d14218dcae223e4187d348369a6c455887c4d020711440e98bfc85096904d621f3b09cd4ae231b)
(k 9 20 0x2acb6088597c6a2d8111dcbf43a231ad8d54c164e17d2d4a0e9ed6a5b0b7a24b1b537102caa8f0ea683880cc2435b52e8855a50e4be2f8a75b2fc293f60423a14be0334f8c19386e85329a9023516c856113a943a9ac3d30913a0454e874412351c86a05b64be35a74b2947e528c74d34b400cd4161b86c3a124e4d16ab84d298494eaa018312d827469c9a0184da10f8e4b44d3484c3d69b9b597812aa361acaa735a9385fe237617c2d7ed329d4a05a960c72d3275d934c21d82dbabf698163bd299f607f93aec9a61e72b8225385afda625b7c06a5698e45b25b4e0c9c2769825a9b362c7cdd2d92c7b0b07eda6298fc1b8837470d95c3a9a07e5a23926811d31cc783e528dd3dd9de555387607a995c2f1bb8aed1c02c4f4e732fb8c3c0b5d1836088aa853507ee94be1d0d44e0bed4a3501fe4e2218d4a6927258d87c07e769436351f92f0e9d1407ecd44e2b7641ff4098401ff650fe6ab514bc3a18e6a4ea50f8e4b46c92c9dac444b2b9b8b55d9387c6a12d46712752b188a639ace26a9b0f88a97de1c92d7c6c5d92c9d6c71d308abb539387c3ff69c1835716ca0da6121de135b2f8241fb6eaec72e261528b7448c9d2982445e893fa45258d44612c3f1645698d446be22ab96a6c9a09c8b1fabfc62a65914c8aae18914163929c0353c7c88e6b3762285f92c9ac6bab2992e9c8c6b2ec86b2579b16536072a767c9147a37f85a6c97ce1a91da8881e6713af61ebdc2ed22bff9c6a57851142ba7aaca70a3703e3f2587a4fe89964af0a37a7470a65769899642d3508c46d4359bc351))

private theorem closed3_6 : ClosedState 0 238 (0x200000000000000000000000500008004000001000000000000000000001, 0x110000100455d5548011110010000000000000000000) :=
(br 64
(k 9 17 0x183dd228804b6cbab002175163aad961b1111a5fd1a51a160449f2360d9dfbc6974af8bee103e4a767bfaad28a61717f4692dbb96e4fbff78220fea2408daa24d27b175119e07fa98d23b0313e0f177f448591a1114a3607e80f08cf91c5da4b584e9618fc56538acee224186a3f01664b4aa08b28650f8ac7ea60e9653d0c9b04ef1d9353b0102044d849d471e7f1fc0fb55390fc6113018fe009687eaa760074a8b3d8fc2c0fef7b480bed9e0706ef310b57c6c6c87d0665011b90a2822730476d961b2d42129ed863de1a66c063da6e0d449c7b188b79e3e22dad7c732aad4618460e042c30d7c2c565b33ca639d59dee7678d8becf6d85db82129a884dcedb11a711cb23701e1f5f059b62fb11c56b527f87fd262253ca27f49817b52893c9fbef5519fe4e2c8ad6a9b33fc4421c7cf60f6b1d3500d8e5ac1fea72aa8cb6cf2b73b6c08a7cc308b48b26ed65520dfc2c074cff6b5f679ad28f62b4195416354571)
(br 160
(k 9 18 0x188f41157f8afb558446c7b0446c11051a6223d17c16366682b4b3e2c2f07b8dbe4c8ed9669170441eab349e8313182da46d841106c1d311561f911690a62257db7c62874a1e8fd1a018046a0b1c938b33a87cd4728327c020081b0d161a8f644145b85fe0a011c8d80e038d83fb4e8088a980108c1afc8e970f402264b8ea1829add2f1e7204cbf0c3d09fb3d0b6caac74222109d062f8287461a0ca65f0b65b5d9f4e41c48db49060e8d67c0a0f0442944afc0a3608ac46a050307a98be8b1086d8a7f031a57ad397c4f06d24b80a01031d90cad5514130fc3b34da23e351fe5a990c013a81f9691d8161f1d9cd6a470281f93b8c7757e1e43171448b21829144587e9c0be181f9468fc6c7f7388c1858d4f40b86c22d2354c90c845ba34046b1117cf6311ec146b1e8f8d831b91f8f5a47605c14aa5102e0211bf0f82cd40c2fc8b6b420517e6a455107fce6146387f6a2771ac0e031707f68918908530710d590a0b0a70fca241c8d2fea982b83429ac0a2947ecf69c183fb4e89691b4d)
(br 152
(k 8 14 0x1d93ee22e1f5588517389142b4f55ad8d23d07c2ea629d58884196f3c568a4dc285aa99a4be8a4db093a832f8ae8c0f92710a613192e1303b4c1e984553138acd2e2361e91a4e1f698d407170f4014d8ad3d0c1d49cd51a1a9343d039589a07fa44d6060b87f2d371110bfa9d26a3456d307c56610bec9fb17cbfb96360451a35473b8acc65fc353d92348a228d5c44e468064735531648e862981f0a4d03fd461141fe4d288859769035a88816614e2017f472fe180e3d2b0010ee154cd2594b819b8130314cf63b53a38a65f678bf4e8a0897cd2562d69dc4309545e2b0bc8e2b30f2a5c8a06597f1b0b)
(br 72
(k 8 17 0x134112de780a714d938cf3887e47ed6d3057f8154c9c4d389580a4dcf044b6db09b7eac9e009bfaa72148ac27e0b8147a008f514564d15456e3162daac9bc327bd842ad456b2533d8b98bf856a722c156a0c223b2750acd63a46808398e088563aa66994dded234bbcd4035a8073c5c7fca9c3adf0d26b1d172d806ac350d44e2b174f135a2309a4b6a717ec4f92b05643110096f3c0bc8e038f6135802112dd3e98d26a7a13b4c6908c790e591a08a7e0a4d3da986b3f88445a4008459e1f591659ee28320dec0609829340d79c44351d76e5d38354fd8a7da27ec7435c30f5d2cb7388446d409e0d84d6a71c43d837f2b0b01f65050e993967f043298285b5ff3da87b53348c46a065f27e853053f8bf6c30a02dfd96e22b39)
(k 9 16 0x6d2768f40207f4c0a361e80437b2cfd107da6cf01306cbe8f97a6cf07606054385c28860bcec863ecf2b8300c2f07c4fe982e16060c3508995363cc337416b71b02e3db54d91d0cd34e8ddca0da143ac34e8dc3f26eb2f7d4ce774803596191c56ff9ee20863e85cf022db532b0a6cf85d303d3a0a185064e01f9035321a0e1418c6c02a65620d9e56854c90cb63e264865b8505cb03d0fcb7c0c8600cec0a0281f6a7530473e142c2b08a3477a754c6c1f1599e2fbcb2dc0653294ac53458d85b8886ab1088d6981f10f08384c070fea98d9560b6db4c1710a188a681ff11dc456450b327b515b08c20a7201e111f530eea64333c5f635da6a6cf2746f640fed874e5f0e70bc081938580a5339850451a0fb4c6c5614c56772fd382b01ac9ec53158dbf87f2163911bae5367e5b88865367a9401dc51e1da70287f2160f82ccf9cb4d6ba3)))))

private theorem closed3_7 : ClosedState 0 238 (0x200000000000000000000000500008014000000000000000000000000001, 0x110000100455d5548011111010000000000000000000) :=
(br 162
(br 91
(k 7 18 0xd327847b69b529c825fc43e5693d36393c2fe4ae6cc4b77394e340acecf6df275b3196e75188def697ab1d534639c99cc63539862189c984ac7e0c49b189a96c9e142b8058eb72715829341aa34b6020a5ccc67b3b1f978181fab1c8c51f4b988351880a149ab74713d6eab39b4ac8628d6daac734f1f8bc3518aad36475971)
(k 9 18 0x31029387c6f1cee6694688ca675652942793bb42727b6c8c4f1f29b980823b50293407da81fe050c6840550919466c8d09a4f36054f1d3525d02430c5564fd8f8b3a75fa5d944f1389e032346817351fa355c3591a4c45a04ca4fcd3b2899ed404877b8fc0081c1fd3a939a82966e93547f5a81612b0b2070b9d5cd8e531b6e6c73a85ca69ba535c629b13cd4353f06a29230fc6b6a3b0709d6e51158795a055901126c227aac46db4da34b50c66d564f40b4adc564e279ec6235511d24dea4f409b64f1fa8c29c89ab5204c21666c567252a6988ae2b2d4b24d16b590f0a6a19c6ac53081caca6f61581f92ba94c235390e4fca530c680e98a691468ad9677062e63f46c5a9c2988d95160a11862dd4d206340a39135e28d971d26c02029ec7a1d062467b01f60a560ea45359405698744672c23980b4e03dcd447a710f43a8d09c1fb2687da6ffb3bf388e9432a2c05018c53653678067f6e21515383e3910cebce59a9b9c2ad83a59a1c5a97428788b598b40a3a5b22cadd47e3a81e3a82adb98751e838fca4a54697e272b1a90a3ea12343a3f1a9a74d8c319f88427da965cc27965cce41f1cc6926ee025e0c6ce75b50081405731f8628115cb202052b13d2eab2883f2e96da4c3997fe515327808fc7b1a828a256721f8d53418da872674b9586a9e2badcb203a6074e640a4ce47f6a4d850e54e3f0e4143d39945ea07f8154e564d5b55))
(br 186
(k 9 18 0x36b7014038d5709e7a1f46a18372fc0a3cc2d215cdf216d8436205a47a5bf107c8690ea34ae01618fd32b39c5b23d0a7f23c7d874c4e3ac86b62b2b89c3f1b7d4d156c31df6c3b8f40a3ef55f5330d5c054dbd5a4dd27c5a0f4ba24abe24e0983a131557f2976906c3a617b2183a370746ed2afa6065f4a6d4d6c77b2da46ccf37d3156cf44ad8acaefa9a85a70aa9af5429a61f2696cdf20ce9f42a8474c4a1e503a3ea12f610df37e26b45a6857d0177f2a8144317a34d23e5702a22387fb099563fb87278dc673101ec20783fe6155448de5c971784c0e817689c1789e5c1fd1b0283da469770c418b1c7cfe0574b0c681d2dadc7d1218bb8144e0747c3df48c270d944238f9fcd6432a89c0ab74a11813119d90c3b2188e9d4bbae10dc02cf0d86e46572688d449190dc2fa56515f836512c6341b4681eb1349fd545e372b8171)
(k 9 20 0xa76a7d6191f61a40f53b505cfa0f0df2f13ed3e1fa8030526c9bef3e986a74eca06fd5129e04ff2fe45e311b46a6da4590780e7587a64e15c7e69ef1e87a34f7e19ce1f4f510d4350865734cd93c9e4c3e1aa89b62fdb08d25581d37ca6d7e4c530e64fd1a984043aa30236dccfab715d7e9b4ea347e3593308d86a2d4383f9d558083c72ca6cf81271b0fe993647015a6476f308470285dea4ed109cd4c2d22ac2e8e05e71de6a3f0144f355f902a6be029ded253b530a8e19c80b83da6a74e3973872d303f027604e4fd813087e0aa639e7a8ad8c22d4f9acdd2db293e4f83c86ca00aa643610d89e5c745b0f85a361d0366a3f23a2dac652456d42ad612f13a2b0ea249c2ae99942fb3084ea2a77e3f89b298fad93a1d22cb63e27d336c5a8d90dce57d39314c1d66d1adb2982938fcb6a30a9a2147c27b6dcd3a5135cbea702a526ca6215cf3632ed954232ac394dcc539d350d66ab11afdcf33e95e7c29f24ff626b1ab841f813b1aca65e0be4d68e0fc26a70e01323354f4e9dc72aa07d3db66d8ba19583e536c815ad7454cfa43a71adc227964dc53958e5548c3d1be4fe39154f782a21b946956c931f8a66a8d0e4466987046811aa9ca69d012b1650b361c83c2e2b438bd1c9b3491cdf0c1adf7754a9a15cac6a3f4e87e9e3bcac238fda72c7aa70724e47b6214aa4e232dc8ed21cc4e56476b591cb0eb3238aa2f42a1c8f863f154271f8185766474f046cb2715a9f6c4c75a9dfc569a1ad4e4d1187cd694553db843e0fa9c9a0f702a747e0919d87ea6a55b1b71)))

private theorem closed3_8 : ClosedState 0 238 (0x200000000000000000000000500008004000000000000000000000000001, 0x110000100455d5558011111010000000000000000000) :=
(br 152
(k 8 19 0x4e2dc04370a7f51e87fa754ae43348887eb5018865734888233633c4e023d19e0fb138fe75e142c9a0b41549c9a7107da059e0060d022140c03834d846d58feafe638f8aa0b60c7c5fe163620c1d978069dfc114683e973f278036a42c880e2909cc86f510ed03ecaa81a71ebf87c9e37e5442da434f8a143d46c0ac4ec0cd500603bebfb2c0f9830011b1ba2e0c7d020fb6c0f8440c8e16d24291ce2810f9dc386903bc51d0c1342ca28d0da990cd336b61be110327c1e0d96dfd546ea6572b)
(br 56
(k 7 15 0xbb0f81ff2db3c9a0eb02bb07ece557839640847dac54efa0d9d60442c1985323ea6038847a86139c41f07e1ed4e4372183d00818e58459807c4723e0dab9061dd4c72571fcf29c532bcfb895800d4e715542842f0ac664563e0f5b01c454c11432ba6bf8ef1fec6c6bd9a64f6ad1de37063e0ff98ec361408a677186b55327f7bf80500b08741d36d86041ff0f9b6477f3923)
(br 86
(k 7 13 0x695a8147a08a347a69cb15a108072eecc23d8f1024e26c1f61e8044c6926a0d02061640ecbffa826c2908047a06e7e7ab503804221e8426e9b0881da486fe3e07c1401c4ff05531ed687a4d40bfb283f052c8c43f34827e8fe563cf6a07f28d55a99a4abb50339)
(br 72
(k 8 22 0x8e9cfc23169a4d51a3793c3f29a3ec60a7af82ce4086553f73a159e161fa6c0a0ffb9d3c0581ab8b5b66a10e57f964ae3fb168c49e7eb714d1f614dd27eb76d93ed4ab2acb223639faf9c9563b14b64a73a022fb6c7e0110a3447b24fe720113c30a6292195cbb1f31c312c8a66c3e462c95c629db50b110442ec2783f6bb75692d11af8bb02acd5d1a69b5391d03f208f3ba453b50187e07ad70cb521888f986b5738fce4f414c5fe23392ec2cb71c8d4393494d3c2989fa731a5a11cfc09e3da4a67235c30f4139cb3c7a7e5ba98091a7388d3c74fe1767e353485a2334d385888381132a146ea63d4d)
(br 160
(br 102
(k 5 12 0x1610a53568142dce2b1f0fe028f858ae9c6c07e4ef424e65)
(k 9 20 0x2643634edb1d86038750a9e30f34b561c8954c7a10912d417c54df40102e580663a70fe4317398d9e14ed8073f17f5b621c72310e8d07650a4023f4680a06850e86d3c9c69618d4871103f61d0a64060a35210e807f47f64f6f93ebb26614472f313d8f1b563869855a8f88caa6a061d1bea60bda4224faa9f9ec4f35071b03cce4e8fe14915dad406221d1eb6ad707c2201bbcfdb74e367a165d95cb501e69c67b1f803bdb8da4861bc16f6013b8133a9dc9c7f27191dd8ee9ff07b69219849c1f8b1e01c9caeca0a0280a06c9c0b4a2ff118b96187f261119383c13aedec7e1daec8c6c1fd81fe031e21ab6fcfe5e1391f613afc053d8eeec3d9de3d7e5e0386e5ed4743a83e5c010e814d33e08da6b4fe0390cae1dbf29446ad1a4463abf03c760301007ce57118dddaa80a5080556310e939421d18859820b3f0fb0e14e4029380223059aadd1a1eb423f909cbfb6795c3f903cae9e9d1d118ae338bfaab1fc88c0402d088f0c1d8082d863fcb241ff853903b7661859e860b648c4ee7350c40a3d03fdce5b9199ce4351c88d4e8357003009a8cb2a9388ce6ed0676658d522a707a3a2f4280e57a71194e35db27aaeec292845fe03fc3a37fb8caa4706d236be30edc11e6b0ce452accea0fec4d4cae16fde63532dc7e574f6391a9c7d2bd58085717d5a46723a05fa433e95d4c443507f497070738a7f45a0caaae4f9bea708f03b90469dbe47e2139ec627217f54e3e67bb0ef62e6aed16830111f9a832f0d5be39553b1b075760880a77218fc7cca1fa7436cba7533d2b))
(k 9 20 0x9c0f07d3cd405861d0043a00c3a0b2ec3390e423fc064ead012f01586420bc02a62202c44762b6d44e09f6bb27182fb4f0505a4cd4ab058880874468ff2a12cc0aade34f80b327b0d41609dc9781874036f8ffa01070099adce6849da93cd4165e1d3b1b0044f60a5de20a5685909b61b05616ab0da6c74760d957265e07f8c04e6ec1f95c137890804ca4e5d9a436008885916652b04c8e0f00806ca1f390020339109ee750589f4b9c82eccdf7691ad610c2031493afc432b086723a148163930b481f8609cd5263b308d8863a5e0a46c46040feca76d97c6c3ad20d8c402225b97605111f03fb1b8115c8eb731804110f0eb08364206e7c762197802110221b073fd8291b3dd5dd81d028dc096e188fd32cb3180a34eec257060881c1f1b3b800a9836c271d95680221889df3fbc0ff5486226910822089dc5602ad109385a94148dc0411044371e3e71351c82181f6572b10c1e29f1006162b710162306021492e15d8ce220c2c57de1f907f43f1aafc1fd6102db34a13f3818d2b24cafc0fb871b14a370dba502712b39557f))))))

private theorem closed3 : ClosedState 0 238 (0x200000000000000000000000500008004000000000000000000000000001, 0x110000100455d5548000000000000000000000000000) :=
(br 96
(br 162
closed3_0
closed3_1)
(br 92
closed3_2
(br 88
closed3_3
(br 76
closed3_4
(br 100
closed3_5
(br 84
closed3_6
(br 112
closed3_7
closed3_8)))))))

private theorem closed4_0 : ClosedState 0 238 (0x200000000000000000100000100008004040000000000000000000000001, 0x110000104455d5548000000000000000000000000000) :=
(br 100
(k 8 17 0xb42d91589c416806ba666b4aa143a214b6066e0900722452702fdab4dc0dc60c41e28350a6301263439ddb5363a5296a4548868c612b60a66303079ddb50a660690f0928c7b24ae831d5dd4a2a3e0e891330316b24539156d0a2bd4c7e6607e55a1e1d2142d99b6914a2252783034121d4a8036d331c4eea5198a8faa83e0aabc62691d2aa14030f81f81c19ba883e00e0c5fadd331061f332d61234a64f368fc438ab5e3aa2579684743a8a6c04bad78546e438f42a5b2a049b49c1f308c21f852aad8049aceb621692209a16d4942b74370f8b584171f824b6b985c96be155533d30b651030245995428f8b68506dad48adeb8687b99f75e6d9588343e066b33bb)
(br 103
(k 8 19 0x12a5b9d43b2455b770a5d368196e172e8852ab22372c7464ac8750a6e0a55d6d1d90ca687428ac240a4b214ba348194c510f03ca66d05150862e3f01276210287ca9da4f1b8ba8509258e8f90a7f22a9cd602a9cde210210f490284b3804b8a147c6e0307e87b1d182991d8a81c3aa8b60a8ba3f5b438147c3bcab787e59924de1f870a59ced2ddb55f32166755b14ec8ba3f7602a15324a2d8dcde760626476951f3d8aa71af2fd0aba2147eec7417128a11fbb590d0fee615378a4ee871d41437245335e3b032d)
(br 115
(k 8 14 0x508153a2596d443ea9b4d3a4f05c14cc045f60da6750285cb442814af36694e9cc241f60c0aaa0a2635523be8145c1d99894b60575558680964834e32a052540aa11a85a7537b150e2a09550b52287154a7950928e98ea699cc1a5a0ecbcd3515526c6f15610299879660284466912a9ab4d566a9b8aeab238aedb17349cc61116f5906307cd9a4e66caaccc0eec6d29a6c96190d70ca9db486530914c6d590786ad847532ba140dbb15c4f0bdd9f44f95926cb9149791c3ccc19298b2e90d111f)
(br 112
(k 9 19 0xad051daec0fc155c761f8551b77b2768342a57348d2bb851a4b1bb5d171c4fb56034b683376c6eccc1fad9ccb2294290ae356a5cbe4438efd9d4e292c58a85ad1428fdd56a450a763456d4a2928a4434852d9ec0ff815bf2fe8af62060aea2783c0638a3db4352e8d6b20d95034b60a87b2ec8a84346ab30a4681a8d4e94e14b21d91c31b9376153c74350e96d06850d53c1a0a6281a069bfd670a1bfd677606a95ccb35db6998f85c99c18753506afc2e0a5a56aed62052454e67588141fa37d237e5fa15962907e90a1aea4180d2a5a0b654ba5b1740cb22e8ea140bc6920bf67f04fb15a10b79683508eabb72a86b4153b9185169ae0a0cc75ab953896c061e42b5d1a5b1d03c3a03c0fd5b3f85b8b1e3ec238efc52831989520ca233ab50e2b25d47f1bfc7c9571214b61f1d2140a07dacaa92a712e885bf238ac571dd79b47142a45a45d02978187142d683476b22badc05032983c6d29ad8f8698d4b41a9255029643e6646984762ca54ba6ec28cc7c75bcf73a592b933cc9a43541a14ec07e9750ab210b0662cd2e8147400a15b30fbfa140cdec271a5506614c8b2de7564df807f9ad5a2d2a8b81dcd1a975bcea854937)
(k 8 14 0xcae95054898a2b9a41fa0ca54dc9d1993c6eea3b174b24cb140a292bcb64a5d033a886970c814ad5b818786aa806428ae07dc88686a4a9c522830d0ca882cca8070a1d16f8c3b8aa986dd87f90e9c55a1add8dc3b8328b58afb0185f3094d44320d154b06a19528a92a432bb14e21a255c6530dbb113258a528d41a4f92cd4a0d0cab60c20f65ae1b7662b0998f81f51028e6490d25c62187150e311f018061f0d0f2d)))))

private theorem closed4_1 : ClosedState 0 238 (0x200000000000000000000000100008004040000004000000000000000001, 0x111000104455d5548000000000000000000000000000) :=
(br 100
(k 9 22 0x1da663174a15120f9388f8dc0f4d8091987ca8dc5e710702c9613c788907c91295f59b0428f4281912de0f9b95a0e5e00cde42059bf28374284817126271214ab96c245a0c17fc0d164e07c87c0d96e3c6655308677609e3cab9617f8485786d3c0c3375038ea272aca8626f12da0f90ac209984aada13a1625fc01c123f92725a3c3b6543a1e3e5de59c5ac3687a1e18aedd4deb62707c422a0315c1fb087d4aa39c54aa851f0da574dd68199d2836ad8fc631b8f1981f1f8980c66c22bc7a4321558066225c0e3ec90f8903e611b978c614334285abb60e241f27f35aa90b9601e0dc5f47d2aabcaf22d6caa76dafa92c2ff13a289e0b25a94215d8d2ef024544e1e01fe8717fad44ff13854120e6fd7ca80f3f1cc7ed7032f85496660f8cc0e6e4491ca13a978843e5086fd658f4bc0c271a4841c62365a10a2466550a8aa471983fc5695624bf6018ccd765a3cbf65abb0d2af96391a47d8740319bdb3e40d8f56ab60b0a87e41b199895e94558dfefe1a5deb60676aad2aafb53b40e4b9b80f2aaf53452f822c68f5dee96397f6a6570e8ae2a5a82ebc3f2296c7f6337da31da331f3a8ed13fe543a4f5f07d5f361a58f2a1d07d7d360e3e87c5f55031143d0f88a33070ec19be210bdf81f2fa3a6c06e26e6885cdf469a41c26afb551)
(br 76
(k 9 21 0x1d2ce58a61d0586c5371073a8e25d37003fc5c36537114c3c1c5d87a75d4e5389baa85e0e8dc3d0badd3243e72985e2b955b1d453070fe8a6ab05d4f2d8e8d253950f1854e47e852765b4193c6f3a12a0383074c3c31e37311f02b0de09af2c079aa843f16a500efe0af2cb74f06aa568ea6f3fc88e79355bf1d40e53aa86207ba81c74692980756211b01f3ad59743c1f5905cd20f2b761a4b6530980675ab2f0c2a1032a964c43e8fa0e761414ca94eab2b94c369d55154628b8529d4a0d836eb76850fe938481255154b65fb165c4095f2ef44852a87c1f0487f44f92cb0926d105d3a550181c43ce308361fdaad78aa1f577d058c8ce290f8d629abc846c7a049d4422952a34221e1bdcf2a1086c2f4a83dbc11291ea983a141e954f6319d0d88f24b09541fd18636bc1b3510647cb1bfc491887b918fa7537d04c139d1885c171b01cdd3cb45305ca61b3ead80e7f59384261950aee145b932c456594b1ae9c5d0fec7aa718871308c45c33ce55811388c45f9caeb27d184faa63e0f6741642b5a9cb49d0893a3e8b53fad1842bacd956211b2167407c89c9e13c846e092cceaa81fd278c3ce18436099d2783fa0f92589cb4e70b92c0e1b1f33)
(br 84
(k 6 12 0xcb63c61710e2b50c87c5a22420a7d2c71151838f401865fc51b3d44b6bc67e9ac32109c47c5a362bddaa20febd4f5a3cb)
(br 96
(k 7 14 0x529b40ca6db46a434f13c5c67da0dba851b03f9ab2545b16c1a159faa10fd36210d88e23a54842bcda9e2103e5ab1d4a12d07fd5a48c197a494206e45d25e68a4eac1b21bb0fa6b3536af954e9689444ff52f86c8f91f09)
(k 9 22 0xd5fc7f578442ff28c48423d0e846d40855712cb0f5456c223e30ab48a539c48a61551919e53368fe48f927e51ea713a214a87e429b750a3e620daba14c7cc66c6d03ef12a512b2ac2e3da70fe81ea70bbbc9e469550a95abe7cb06310b9d3b363def5a87f6a7f52d44d80fdd3d5e58df9cda4da7d2869db5b95c071723c37853a56acb1d42e1fd7ad38178b51531b42dba81c74f52d94657bc7503855cb154db4e8f5b42d59393a558fca65e00ead3a9ed703f964f0db761f0311f6b759310aa5ff89aed060a4c2890f89b79d4843113924426e3614c6d7243fca7d20b16c3a01a545cea0b0f04cae0f3a81c060d80cdca541859084f1ea34ab968f0d8cb47a956c4f9950bd26a547aca16afb4ab108c510ca878ab6124a9d0a0b1ded75b2cbb49e36060d85c0f754a80b0f0c97c85bc5996e535bcb15865da3a15c0c425937af0903ed718d364b8f88fb42bbc066100d249bab07e9f9c8531e7e5ad80f1f428035b2149fe42df81f2fb4215391e850c6955a82d6e9d26c35e215261b6105c171b06e5c03fd0a3f90da0c1f23e02d5a3f93faa8c8088185ff121905fe9e8a610dac48656c223e8a1b40f906d4ea9c7aa6577f13fd147e8c4502c328f5fa16540584914435e0b8888b46a2059ce5b09a505fe07f9ac3f0880cb60441dac7dc5f47d059857e8f10e12191585c178a6f429cc539bc24327301612275e058842e2205d5e090b0f8030b1e864120e6e3ed1818a354c488d5a5b68d51529b53b2a4e12a4a9487c84612a9785f0a265d9a54632731b2d)))))

private theorem closed4_2 : ClosedState 0 238 (0x200000000000000000010000100008004040000000000000000000000001, 0x111000104455d5548000000004000000000000000000) :=
(br 96
(k 8 20 0x430d42f0a00c627d4f078fc0901854aa07edf8da2784f748ffc123f20b682107bab7c5ec10d0af4a1ff8952f9d17d67c18421085ce60621b15120e6a924186a0a8246a3f7d49610be0e030a8066c8aaa9852c85185b2308d85d1706322fa8c4e2944f528a9061a1ffd10220e1b01a152c0383d2d54320a0d81e268703c363f06d581a9e52a592aa244864bead20807871044c068904c1b684b028243306860070a5990d243242258344437ea844f24839789287310824fc53b8ddc52f076ee8e2918562c94a8bc6d6b60a49443c1f23e2944a2a051057c0b949cc12d901a070a7713fc6d41d704f399055442d7bb48412298247e7320978440c2f0883a49a207fb5c0335528222f0bcc41f23e19bb)
(br 104
(k 8 16 0x1382c2e02c4a1f048348912835f4a242578344e85834842e46a74120d0b8a87ca86d229860cdc10b080fe98d3a16550fb6914150992c1e450d0512c1a1842c1a060fe85c1e22368342104938fc4b12814a21f049a41a3f0b9dae72a43914dc449de4b430d0b83f39f4ca984d2220e184541a0687c9624524aa0504e9f77b6112102b5f138556e9e0c5461ae606895f43e69094e6c20609d14c2251ee5dc543ca842892e8bc8f613b071b)
(br 156
(k 8 16 0x7f7a495210d28d21bb0f8444a9082921bb0f8451f3f9d8d850b49fc3e4222abeac451b13c7f3a7a3a8152c0d416d21f2548696420be443212f08514229220c0d3eebd087b34908252406d3d0e9d145a4847e3d350848296aa19e6457128c44e2a0bc7599af128285e3e2bd157e150fa2a6593894d405768943e1aa609f6c5352082f4a2504cf5a43506a8a2f1b3b0b731a3f54a417b1498a7b1789f2fe894c4e63610914141587bb294250dc91fd760d2580d210b9442f18a59a8bb2f4e87e255794d1449310c4fe9d229a92c6d54876487ce5439a9b8c917a34e6ae1b1141aa622b481a45bb1103)
(br 151
(k 7 12 0x18a124440a5b93c5447f7104e6112f5715c220da44ae7e318a52c31d795c2a054f6d128e60d0f90e82398d80a1f1a89e41af155321d8a41278a4088bdcc574f14a4b481b64b360c0a273358a924181f7be2aae54c93ba3a1c44777b97f0e492f07)
(br 101
(k 7 13 0x2a7d03f2972385c2ee1d3e9d552e948fa4b0b945bc1b74a755e57730302a0d9d2980c3c7d5da286a731f87fd0d0783e03e558e2a0fa292a96bb254060f5dabe61c1f0a29617019a976733f1250624aece686aa899707c56050feec488bc0a1a15531086c2e691fd85d298a9ccfa458d07)
(br 91
(k 8 18 0x63b349041a210ef940990ca8c43ab19cc6a314489e0b1da24e620cea3b44938fc2442261d8e62695072f04e129d2092a17b4908ce3687eaf45489a44a4e8c4553ce60fe0d040c628853ce68914839422783fa07830c4ac8296aa084d24b2545e0e1fd1ac4b22b484b635b83403676d12a785e2105b982823ae8163c92255f484872f084759d130bc0a06178154c2792b3a2628c0a420317c68c41ea28c4fdb47c34909d40e3f0b8d209974aa0607f4262107124fc27f8552d04951780ebf4c82b78a541736108a0adf949cc129500c7e5e5f8bcc40704c065e31d1104208fdd4bdca10452aa623a8488d098a41c2e429201cbc7c084375ce60905bb)
(k 9 19 0x12416cddd380745ddd19764a2fd4a3515896ef441ff0d4da0b52856b11a8ea892f2946b76e602c07a185ccee67d2735b78a40b29834b6d3938a63994c9c1c7eaf411283551a0ebc35240704914560b0343f058ac1b069200e0395a8c13062707cb5d55fc10a883f92486904109543c9241af4b03d6d37c561671a594c3c468f4a7067356908218d1ed586d41379dc8ed1178ac1b3a3dcd62f62aecde0e13451f0d38a315d94c7a6da94534ed797c312f86848de15ed22e8d6d8347aeeea468828d433a8a4843552b94921ac7837a18791c524226219bd0e03d742e421dda55653439783e6a0e2a4b8a64f0597a743e278d67a8d344a21f5301c06275f807e87b6cf4073a8a306bf0f40d4cbc673454c1642309b5a2a709e2f3d048fce8a853b69863da2552502e0feba53b5e1e82e3d278a4d66d0f05c064f9d154b0855e27450964528d780397f555b44a3f8517f12f3f6495b100ca21628a8c1fb058fc18682a252288a1a6b94a0dd9d1bb05)))))))

private theorem closed4_3 : ClosedState 0 238 (0x200000000000000000000000100008004050000000000000000000000001, 0x111100104455d5548000000004000000000000000000) :=
(br 162
(k 8 18 0x569b4d20e3081a2436a263d62915685a8a8385c9ed165825ac890d2941a6944858f9128b069ac2a659a48a2fd8faa9663b238448248eb722ad490091ef688aa6ab5b2f95609150f5121a0b80f8f092282acb4da883512a301c420d04a3858f849e31e8842edf2241a7bb94ef661eea00f0fcc58aa1f7b57848342f38d0e1e2929c5dadbe54032b4aa0da101351868256c2a518542c7e145907e2436845a7448f83825acbe2507c5b50b642963abd6347d6dd0d1acaa0181ecc0710a06122151d0938d82a5f2b48fea17ac40661490843e5b24821910f97db466abd7db2a30dd73338dbe8d0851c3b8c412a62a0b50704b6d3b441a4544ad9a2a32f856148b03e4d666369c48a0bd560e096b198da1a363ff)
(br 166
(k 8 15 0x2706bf0d62e217120c4275139fc7507d8cbfb28898e28521416a529d4a7d308b8f8278844dfc666b7515b3224850e86d4633448f92c1e8244eb2213b49e210f198a92a67b549017151084226024ed96ad068843c66068e8f82e6f0e0f81f24b6e8eb36a492c0fc18dabc07d93c48af4c8ed6c1f1b03e5e07e94160d25a9c830bfd27868c41a292e25fca214a14e20b0f9444e2a2c9421f2f2882f0792e0e25ba853303)
(br 158
(k 7 14 0x1b246e5de117ec0ead9a22fd9b4830e85d6a2c9d1896c2e13018f8361f4a8dc108380c031f05c7bf95e1b0180dc1c78d21b7115a10feb69b4e8fc170a1221ed5920300c8e952f07dae6e0950d8f83fdf66d0b1212ae2451bb45fc1d189148f449160c7c0380e3c62cb22858377082b221f0e85b452d441f85e0c4e15258286b60d22fab10f818921f9b33)
(br 66
(k 6 12 0x126b00e0c1b51e060f1b4b94574a15fe0e2562264d70627e36543a75a3cfe897087f95473b0127f4928b26cc7f508fb0ab10581803ca96cfec9428494512de358ff06513771)
(br 156
(k 7 13 0x22886d536d10aab40cd692c905c5acabf8e77d2f9a42415229f54407c998630e84d6b2a330d035467f5a91c061504ab8ea170a9f42607a1ab615198193a12a63e00653519a56c7d4204945ae491d07dae4b150b)
(br 184
(k 8 16 0xf442090844c278f41c162109b48130bdc8847a863e02e71691f57b7845098fba82128da47cfa3b0311e153881543b318c271646a6c2a9d1e9427e17471f438ec7127c1e2f108f85e2187baa481c69d6c46838a9ac7dbe5416dc42a926b08a6313226354a9b0263f5b07f54ad2039f41a6d529663db54d856544a9a41ce603d07455b069f8871bf4c6714783bda24bc7c6c00ebd2ae206a6c06210b8b23486c0c1695a300cf3c96ab88fafc43a6c7d123e87e994892c9b1b1f3881c182e0341a2c2ac7fb070b94d3aee5d1f1537)
(k 9 22 0x964822a3c1b4ea37ad6a480c96e203d93c2431747f91516cbe075ecbb064e83f2462da4eb840be2a3a950f490b61e2113a5b1ff82db60e2c070493686079159607b2ce245a3691c41e3d01fa17718247b164517412a703c931603a29d94e4311d4fc223a2979160722b7ca81e9d0493a0fdd28e87a76a34e69b1d4a98a37ec540f5b752543ff26c549b03d369538af83fc25b455b8ca6b62ea94cfd150ef772fa5b7db42cad874be528ad1824ddac470e82d43ae90776b6c78245435a969c074623a542a254e2156b8f10e156b10c18123982fb5b46b451ffa8916116bedad18352837711f91463ad42fb452f8568c1217838afb7d1ab56da76891445a31ffa95ac6c9114d6d460ff621539b416a325a4a0c3ff8b0d17c1a4587ec97131ad24a5188842a11c3c42158307c99837c99914e35a8340306d182d6c0ffc66beda28da20d4900706451ff8dc48f81ffa8ca21747fc22d53ae96d836492aa31e3e2499b741bc195a07c9ae218eed56c5b31964672a05e31336d2883403e5db56e6ca31985e0d4ac18d8f9c6242ba74e626e543a7519878072f0ff54e51b508f2a370d8bd36333f1445d4a9d6d5142e3e2d42a9b9501cdc3a170b6b7d)))))))

private theorem closed4_4 : ClosedState 0 238 (0x200000000000010000000000100008004040000000000000000000000001, 0x111100104455d5548010000004000000000000000000) :=
(br 166
(br 186
(k 8 16 0xec5e448243cf70842e0fd15cf70f4acbd0b12061492e210742821a292c1c711781a140b0f95c4889b903e1b89f707e889a74284a48e227d986cc4507dc22907eb3c714a89693121f85c291b81cba1f42c4819121e321792e921900d111906412d21ff54d2a2f0737d2e9901f22b37428453fe8346c5795c2e161f5f9b41a320603d8452778a308c211d50a4ba923b218b6228447c532e1b4a8dc1da9ade140fe47d3207a1a546e4ae297c3899278493a1114b7c1e2f150da2d98544540c01c7a2a2104b69f442849aa486d0b0ecae6d038249c4f711906aaf2e8a86a960d8ec425d198713)
(k 9 19 0x431ba3fc371fe9663b7b81a7c9f4ca2c0153ecc1c1b2d87b6d068d44f3e8d6bcd22a0601c426b288a8d41a9618c351632260ec0c1781a36066a8b8922c2f9028762e973791617c81f6091f116050b839b85d3182908a10f838c876894c8183f40d94c1c56170222b0d2da06751b24d967a17a30ee2a354fcba0a0782d5e0fc49085e028fec15593d1643fb318b844cc95e9d263b031c43a90c1f6cb0281c17218564c1f21f2b0d0ac1fb05809b78dc162c6f8bf74e0d3881f74a6d164422f0ac0b9eca878f8480fec5e1a0a2b00ee23e1c434567d0fc98c80a1f07f61f388bc4a9ff4e20f978a8382f070b9e9d44c95c3e1a38eaa242e0613cb21615214b01f173a8a8f42187b5e57e10a486018b81c4410975cb8a63439c4dc34379d4bc3ee533ecd6370902e3889848065a9d9c4346c7d06c49a86f95c5211031f084320b1e8ac591b0887f45a859acd515240f5641e4b494c944590786d3097e4324ac994454138a1b90cbc2b8181c170a643070b86a97a44a83d5e0fd255324335c39e803e101c2584ac2995c0a2f4a94812c243a11d23d0d94a4c8609f62e03374480a930b83c241bd12432fe81e7a5e9f51309a83d03d1a3fe8b7e25cde993081964018c87b031504938c6592282e1504b482a4588ab822ad8440d4c7c0bd3aea2637031a741f2937d15d3c761a692281a138aa881812511f3585))
(br 158
(k 8 18 0x14622051e84902ac8d8133d64844161b1a50e2e0ffa95298b9b4c50f51150b24941d19442da0c845b1b7d0369d8f1519064a28a2fe40f95a842893b4c84196dd43e1e4c898565fadb7ca8069d0501ee545dbaa11a9d8144aa18ecda5db31752a696f070980dc438898d8425713edca9d2395e350a85d445d1a839b93aaf15cfa2a0540ae2a217f5f06b614c1642144540a5b71138509)
(br 156
(k 8 17 0x992b818972ebdc5f32574a932434ac39dd8a0a7d08a1feed5a27116c961605498321ce26e0dc36069137806ea019d45f26893e0c754b95dce5321828061371350752f3155daa9d34818ea0c8d5bae15fa5c84216281fa5ede0ec0a692b81b8a45920072615689d435161e82a015de3fe12f033892e09979c5bcd52400f84d6714937076319c52471690383090171e8a9442c32c5544d4138b2286e170267c46a747a421b139506a17110485e17155700a87210a9d40d2882c2a1f8886c6a066b531f)
(br 154
(k 9 19 0x38f419085061a15913580c210183ca2630905c3d108642da40f5c41e0e753485c428629a0d326b4e9a49921b683d0bae8065d871c2ad8f279b41b3a2a0a03e751a730b81c8a03869d406914fd1a7a2287a26070f4356c7195c5c133d3a8a87d710651456692c9924e8f43cb28f1705d3aea08b2fd959443cb2133e388b20fd5680a5b2103b7ca8054f41c06da6903c1609314b2032b83d3a2a0a1be1e1207e49c93d3494d8a0f2a08e5d079501b88866f01e736d3498c0329a54e2f6895b1a90978050c8550c1fd9dc2a07f619ab8338bbdb47735a544baffc2f1fda34dfd2a625835123fe85d44878652451448663ce971171365b6d49a2516449c4ba388c86851b447fecb832da5908889138a3b440d0cbe85cd23892e0f65c167ea669030fcef52944e22ebbcee3f6d0d348713fe8b8ba872c90888de27cfc22890333e6f7d0795035065d4385c438ff6351e83824065e9d06aa60d1a4de432eac80dc454dc0584574098b706115d1fee93a153528dc4090a9c62d1219228e312d64845ff03f4ea17038431a039e8520909cf809130885c0e716f9502a3d228144506be82e8d4e210b74627868d60c0441c548b1e0683d457d8916cd6154e8481234a5406211e899321ae2da114e24b0700e37150b67e2b45a31f6247109531b)
(k 8 15 0xc035b01c2e561f5aa572e81c18d40fe8645feb6486954b1bc062bcdf26c5420186cbaa1449585985df416c601c48de0c3735710e20e751080c01889c41e7510c842c23b7a543fe00dbd2e1b3a8982802b8838755d4b90c2e8f5d4e14c819790627b68ac6a0bf60a5b23a7c0dc524e102e540d81978d4952e80c0f261d87606e31200e52594ca5c320a8b90fec840fd0b2f00e0fd58b8a486b12516f10c0e064560d0771c92744233c0d6b8fdea9307de49ca059bf24d65d07eb882f90d9d48321893709)))))

private theorem closed4_5 : ClosedState 0 238 (0x200000000000000000400000100008004040000000000000000000000001, 0x100111100104455d5548010100004000000000000000000) :=
(br 96
(k 8 16 0xc6037a40eab109f4bc1f23a81cfb9abb1b49c1b90a3eb2179443c0d92c846d1107842175093956113083d4c1c546baec1c10b7c1c213ae09ac1e9201cea1a9605c426b07c8247c14079d8220f4b5d814c20a9840a03b5c124e86c0f55b694d7c0a0f91f10a3ebb0924b5d9081d7c0ade179bc393a1b0b8e75dabc6c966d151901f2890ed9aad448683e2b906613b02b3704546b8ab3467ed6a2433760f8a22b8fb3c15259a83e45b93c362b9a03e51215bb85275761a9854cda572703)
(br 104
(k 8 18 0x6d428d2632b90e22052106c1508862110d17368e914112b9a42ed6cae050d16cfb7e2e1c65fbda0c0522d688b120999d5f0b764cbddbe7309abcec340b1f348d9761705c3611af2b9a4da2a0608434fa00eec2b04dfc48690b836110f8544c862c85014843e0687e24bb09ad6f1061f1dc582404e37ed68ac19c40cdc348743d0a314e8ad0fab03ebf9d25834846901b76695f818746c00f10c9ddd6bac0f90d308b97ebb01434e106986145418e681dbb10b69f4078c6ecc62e61228ce0530914fb7f82ea0483436716685609bf12a1a1f110243fd6085b46d0f8360d7e06afd262262afd16b46d3081b710ea5cc2c5106e252760bc7ccfb6691644c543caaff046f0240a8347c13726f491a4454f0fc188615bf8b07)
(br 176
(k 7 15 0x53ad92d3a351c4ec9e2a0a8ac6d493050e4915b88573a12450154a07d6c59498c6174a9b69c6c494593d4c54512ca252c16c0b4e890b2fa28921a4a6095b1a8a914961e1a4ba1c41ab492ca69c6c690fed4c51a9bbc3c54441c438a92c0a09074962c9f4b671728a807151e9168d120949144137e6e2d43a2b156564f0754c54961e9d03f28b35120e16bf4575)
(br 152
(k 7 16 0xb508fae0a2c0181d46a704516ecfa57a54ac6a4fe8453883c5bcc3462964e3da5b035d46e124580315be80315c9ddee8b6125118ce303088ad2a0181c6c347c67dad422da8da8c7506cb285032546e51a29c4ac6d13e4a23e350d4b)
(br 156
(k 8 16 0x2a5b4f4b8920844d6edf155a9e942872c8b8dd39914b3420ffa0cdf56b042a6f228b337db15c63db8c2e0c5ec1f382754917c163f760bab83ea10a423d2672ec5c750fa84f54c72d0ab50676061b9923e508bd3a3a3a9063e26610d4b6750b36ea1d16766a2661b502a1a274181fecf0490f83aa62ad20d026a61b39a78fcd57c2435568ea1207a5f1096c07ce1a450d22a8709084871e8e81a0645531f5107ca5309142c536b884ae17164ea57908b22e6acf058992b9a87c5153030d4b)
(br 72
(k 7 15 0x1517f16750e8ac240885c63063539d16e12d9b5c45bcb084e20532c0b15854a66d2db8a0e2c6d08814b6c70ace28395c10d3dd42c975a543b3110a0c351b506e3820509228f80e3f0787cb2039d4cb0682c7c098387c07fdc23f16a171034ae91bfc14b)
(k 9 21 0x162b0718885064196cfa1502ab7ae4fe837e839d44fb158c47a0f10c9a4b344fe8161507f4fa350d53fb4e054730f0d838842db69d52abb01c98f8188846c1f33888a5658a80d6c6705490c6ba039dd222b1f83122920ad7cb6a51f338b67762ba875490507d4a07763680e5fc85b2c8bfd03bbcf02e2acf350d47c037d19f76950f95a481d0add95e110225fe966ed2a35bf3ea487ccf2bd79307c8b72ccb8a40a17fc623b4ac985205188072627d83e73704bf0420b13f44f92d8da0addc7a21eb07cdd8f80f07108590710d381e210bc1e53071b83e414c1f20f9a03cb23d108fe0a4c581f835f86eb23383eefba02a5402cb87c01858d456054ae5f98ce750fe4521f01cea1f07c9f235cb830eaae91bfc14b17605031c30e2b418f892038dc42175921c0aaf4a92a922db6c9f58151f13e62c2b4b6f7bb124495b159da541c0bc7def763dc62927657031265f1f4a86749509d9e80e1f5d806075907ddc5d8180fd072917c109fd2f83e9527ce0a5b88562ecda063b958147c158f99c0a718b01405712545d8d844a79ca6258ac5b57dd94cae06628a410dd9f416b6eb828a3897f16ad02ae2ad014ed5f838550717ea06da4dabf0686d0b8380edee23881dda750f5b8ea835d9782e2eca74e6d5b1c6543a17fd8a297b80a10c9dfbae0886370d22ffa5c84372f6f086d29710c429707838de4e2c2101e4c1f2920b6420d6ed0e5e92830d5661ec4d0e298ff52506e224ee42781fa2ade32fb436424a9cc65d3a4cc44376838b1f09)))))))

private theorem closed4_6 : ClosedState 0 238 (0x200000000000000000000000100008004040000000000000000000000001, 0x100115100104455d5548010100004000000000000000000) :=
(br 154
(br 96
(k 8 15 0x8916772153b93ec098685453ef820885c0f092540a1b16b1024221b0bb580a9bc3e1d8b5a0b61bdd30be8e3c12195c3403daf1426069080db403f65fb95309024c3130600642111343812ab2785ea2a70a2f8df27a9aa94db764a89ea616dee1a42068546236170121e112943462178b0bc26c9f61e12110d85dac032fc4847e80ca4b67711fa210d04c2a2e94c882eae0b96c038b86c0f0918e29dc1b163b84f530db6a2d4a01e2b2e6ad61b66cbf1306012bf9950855c060a824a201a7a9c292e1900c1a5f0c9080d1703864449710acc325f760f9)
(br 84
(k 8 16 0x31844551233ed2244915b4340d0c144a486f9bd4a30fe42a0d51530dfee3239642ff832a3158f106a28906988693593c551244c1878d60d0ed064f0f24a9807298883cb7561ac0a162796c3e745c0d49d5b13fe3e9c164524492450d026c9418a83545127a184322a0db69241a0154512370da995c0c288061b2927c196c840d0562fe9de9c6d1e8ab58359ab84541aa21645e07f9564717ebd3944322b5b7102a0d188b25747b145d314edc8ece22e0bd3a450d1461a1b0a8d54cf4e3778f4065b2185)
(br 78
(k 9 22 0x2d93cab5196a4f7d3d13a1ffa784bdca4d4a9e6f05a74fa2a418a69d15950c4c612e2a9b4f01ad5741fa3856544f1e80d4eb5a55b3243a8b189b849145aa6d469303adc48693a81ce2950ab696b37028a91429aacf406057a43f90922ada88515b0760c53ad856746e321fa2444194d9cc4f4e832319cd746e12b62ac175a22052106ffa32788f6b1fa0ca70ffd6c832db2fcc83057cd4ebe930beb94f1f80c65b88c47e21977d09229060956a8e246c08be85f60fd97d4e1b1f4128b1094e07c946d47493c320e210494409109462d1c4194dffa06b63a4220f07458fa7545b2daf26156efd20fed3956110196a3d0493eed445b0be9efa007d6c17dad45b88a8596e83885828b16c5f60b375140b93a303f607ca4c8a629dc6e2101a2fccc130442a2dd4594eb7060a0256c031114e3f5b1b890d)
(br 85
(k 8 16 0x1f5462ac3a9d3885c951496cfa1d0fa71503f6ed01e855b1a8acbe16c3dbc6e0aa78e89e5b4a895357110898b687ebb46e050b0900e917d6896c3ff2f88fb5a86249388dc54152fc1c58bb419dc74388a87fea3950283a313b8fd56b74e518718b02a7812711302a3f1ead9cc154f0385044b641be885143421f7514225f51845950886c48850d1128a162b034620f15814543f0983c2e099500317b9108880e37c8d63102848b611079c43474708a914171f88be817111882e7d70a44071e1b8142512456151)
(br 155
(k 7 13 0x2dc734aad86e5945f6815a355c54b69e05412e23116c5b1466d6a2da78124f1dce8a8787d35a946a2a222e4a96e2a453d037088179cbb57170dc127a778f43205228383a07830d07738c7ab7ce570d048123734a7c4806a24a2b72a1121)
(k 9 22 0x559de7d5298c6d96163e89535dda0f76254606dd2922e8dca539d6a2bab1271e556c4aad8b62f158950f8b44e2c18928b26d2ab70a1c2766913cd5c45e1d9a44c950f6b03c9b5aa152ab64dadc6d3a3a29744d203c8b2e97f3dab66b278581f260da2e14174a9a41e07978edd8485b30a4c3087e8a36178c212850bad95601e3d0a3f0b22886579df41fc984fb465f19085da1105c643bc1e3f3885b1e54711745d8b2afb46e7111f2031ff99facbe75b09255f54411078c4ab63848dc0f75109568363886740941c48e63f1ccf443de05e142602c6b76124254a454aad47e750b80c7b0a360991f2a51752a891dfbc1c2e05e2d5a620b878f4e92147a3f748581ad812711cd3c1e1c62c0e0f171d0bc8aad418294a7485cef5610e3d18ba070b84df483b8c6a01b8c84b52140c5eec479c343d05e740ba6c6a0b94f3b882db4b9d3a02a57145c3c71438bfb459880c9b278e91a7380cd2e21dba51a5ec618a6c3a03b709e9727d81f6262da54de4ae285d4941aed826b27f876b2d6f9cd235a54b878484ab0b1c22b64f4d82e0905c1231a701fd46a6e54be27a35bcd45b1eb4456c2d2a20f40eba7702f9c7122da69cfa46b9cfaa34602462fa6905e360d8c51ab14e82654d206c1c06093485b082f763225d0a930cdd81e93ed4776ee91017a70ca156d9f20c83c2e915f10a91490a41e179541be814189c5222e5dda8958b0f350d1505ff51868841084c1e163f638742417228188d7798adc1a9b078850b068aeac0a3aa141e839d0346931326744f0f171557))))))
(k 9 18 0x176614e877878c6ec07dda2525ba0ffad8e3a103fe92830af7649214e8281db141b4213d6c194235912b5427318dd906bf1a81a215589d775a930a30912ad428152418c2aac854902dd9988536c883642c8b09c41bf485ad07dd8c3226f86ca593420ff8ef1f89f65b79c2b0483ad44a4837e976ec14bc050c26b050ab88970bd6a24032da5c8525a2056e32a611987805219842a48a4859787144a4d5922b156985560f35895bb218bd820556a483fe0a81f2a4a81525c6cc052e802d6a4516894950b178ca100af5bb4ba4d99841fa0561523efa1c7f2a1f85c52dd07fcbb389a4841eba488ba914907fcbc3a7602acce212bce4ab6ad8bab1c5611c7243a320e0841b76052b42f108dfd91bb02a483fe41c4922051852217b7c2fba10aecee841ff032426b3845fd1e97834690c8beb526142f0652a1b19dd8143b02b58951ab0814d60781d43777e124bcce611a78c7613857312e92c917859a0c2c56a18fb15683a226b4bd0a2ccbfad776568288f6101eee281b19a16ecb12e9ad0a0fd11f76359eb250b66448badd19a16ed927652ea03a1e2f45dda24018d68b492f4e81614192496206178395a2fcb6101c952ea14051741d26b5c449007f9b40fb0b58a4b24e20fad25e451234b3d922f610bd2e290641969590f4321e85bb21001d78d5162114ddb27d5a25ddf976d610c2eeb788313a49ad12851880fd649750e8371185a21902a2cd762dd37))

private theorem closed4 : ClosedState 0 238 (0x200000000000000000000000100008004040000000000000000000000001, 0x110000104455d5548000000000000000000000000000) :=
(br 164
closed4_0
(br 74
closed4_1
(br 160
closed4_2
(br 100
closed4_3
(br 184
closed4_4
(br 92
(k 6 17 0x5d87d1a81a48853781d064ebb028c9ad4e09c5d443ad7c171944874114623617cb7ce7349c28b62e060188492de0183ebdd83f60b21fd8180782928935064712ffadca20a1a4b)
(br 166
closed4_5
closed4_6)))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, true), (172, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, true), (172, false), (168, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, true), (172, false), (168, false), (148, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, true), (172, false), (168, false), (148, false), (142, true)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, true), (172, false), (168, false), (148, false), (142, false), (102, true)]) closed4 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1.result

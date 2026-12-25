import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1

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
def choices : Nat := 0xede9e7e5dcb4aeaca18e8c8a88868482807f7e7c7b7a787674726f6e68614e4a47372f0d0b09070503020100ebe815110ce6e3e1dd190fdf060413211b0adbd5d11d2dea17d92be4100e08d3d723cfde27161f18ec12cd33bb3b251ae2311c29c928c7c114261ed6d4c5e024d8c33dcbda392032bf41bd94352a75ca222e2c483f34add03666d298cecc3c303ab146a8c8c4c65d5843706cb9609d4b9691b264c0beb7b84551a6566bb638b557a0a597c2b0baa3695044bcaf5f4c4f4d4953b3935c52559caaab63879f546d73a99e813e5a8f629a997140679ba4907da76a77426559a28d855b957983898b5e92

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000011000000400008004000000000000000000000000001, 0x1455d5548000000000000000000000000000) :=
(br 166
(k 8 16 0x146730c8f400acbb40d03ab2bb935a7681c22310347e314966849854622f9ad3d0b01acd00824b759ed3ba287c370ea8c011c924bb5a53074a64907034178a82a1a023138c0fc979f9e8183a833b80e23008afb47251e6b477c2f3b9b42a17854347f2a0730a3111e387312cd12c1109ad224620fc88c89391f416090f83ecab6b8a99aeeb24a3f84aed24e7a5ced668947c2a1680d2a0218a5c5e85768541a012483892d7668040111868fc44431d99c0220d0ccd22809787c2f3387ddcf6a40fd4c0c4a1659dbe25669895a6681c1f90488cbc1284ac9a87c2532d126a1f07d84a2d6b8360e1f04bb81a06918a8ad352c87c1ff6d9d)
(br 144
(br 186
(k 8 17 0x2dab4fa4913c323d0545a361eb8afc17caac62990223da98101b7902388c4ec075a18c3f52b3390d156be114b8bc3e39cd334036b9b5bc8c27cb8333d2f0f908193342ea47a57158860336b342166a7d6856696f072adae40b5c7fa4fe82c10c08c41c49204840ead1d01f812d8c4fa6b2116c927dd76d0c49e0c47c440f9a25d9aa52b839c99a11158a9228d856fd660303918fa311087c161ab22af35ae2f208449209023963d11c0902313e9081904afcbc49411053c1e2404d08850227e686134a0ca9a53b49996cd335f48c9311a240d24a241f22d4108c620366978d9220957012811221e8904a048c6d643e865021ad7151265f71088d655cd1f9d)
(k 9 20 0xac16b3d700b3b81769e63cead47920ad03f9d4a74ec06c1810d1463d0185a4c1242c249633ae026149eba22bb4869d0ff406193e91e5823a920854ab0a8362340ce9ac1b2b090460ff9bc0796cd3888752ad1901f62e81d5adacd082070c964139f129e6a4a954061c61c361fb0559f520a9659e24ad41c2ccd1196d662f047962aed19335f4e420bb73c2a0a9c8cd10a1412b29d76812ab151b5718e39086cdb4218172ae2b31a83acd13ecc6685817f8e4be55c61f2d3a668252b52664c8420425fcb36e9cba04466624c0642b060403230d2b5268101c0d3a23d721416ab6d1505dcf51849f5ae6d6682c07031020e038275c466d152f2ac092cfff31183e58072786cb6cd11e5839a46a4da0f5aaa122160ecd3e88cbce6e48124b1ced08868227d10a3a0dcf12c12664202242810920411211d5d1f49e0892d2eb21631fb212082c560a9d4fa49044856425b47dcd084be698d436b2cd9d1f))
(br 148
(k 8 16 0x31558bc79809aa850590527563244637f245aeb56121113c2a7d1195213321a0480b4b2e8344b3133ed940d0a8dc5d24950cd9f5ba55465a2a4b52bb65e33c042ade2eb358ccf4abcd3e2321324e29f1520159599d492c90bf4b4730bf77c549197caf3a1200800ac96a767c3e24834640d2ca18420fc92d3d46cd114513b9ed328d2a3e1f413961f4a8045417e82a011129e88e8469127d973aa30046e9739d996482490c46e493a8547459aa467856b474b202412ad120085475de4486a782bab190703)
(br 100
(k 8 23 0xfe83cd60e9547c839a038253e0bf4d41ab588c073e8d5320f97ddc3ff9a5a1506efa20a5c5e4b03e581917a4482fa110387c5f935882579a091ae0720ab47fa4fea982207153327ccf350a815cf5f43fd09f69f96660cd5408d54f5f7345f60661103aa8bf352a32bef8330343fe820b5de643bb5c4f7387f2675184998f83e2a00fb209df7432660ff8540dc6346153b9986c7db604198643333a8cb23d1f85042665953154227d0ff4135b9207d929fd38919e3340a7c2a6e1d05e934314c2a3ba7c08ea8554d68382fa9979642a962306a33cfa986787389550232092a60e237715a8111b7cde9ffa9890315acedf15a6897dc998d43e153f)
(br 152
(k 7 16 0x2d64a7cae1602d22452d69808ac014882c1c3d05f245012b8e41ea34f8887c1d0369e532b8e73c029602f917808d421113d0387c278c45f433d4fe8279e8be49299208659e8087dde4124e48ff43ba7cf4962a87aee4b17b243e4269b253e1f90b3588a6ea7fc7e2f20b1c3e675228d6592c74f8e4010050e354883c3ea363ac968cecc1dd52162b3d08a5c5e410bc22724bad)
(br 135
(k 6 12 0x439e660efa4624533c0fb55809d4463f1f0b708e273c7e3e5c88c0564071f96449188fd043a0b80e3f39048773c021c82c0b1fc0ea4323e94d04cc03cec1c033f5a15)
(br 133
(k 7 13 0x2e44905dc020085415191ee48cc00946db0b0d0161a1a2dd69970bec04cc0d428e42b2a0ccea15011d102663d0cc741a420e90424348340412730787a0d0b01acadb0353c5c0f1d59ad)
(br 96
(k 8 18 0x12a41885de150300c590185c0839339c45c97534080d0b150dca639569799996890189e3701908c524332984f811703f281298a69e0623410c47e0319d2a0dcc56e7f03598ccbccf0dadc02d35900d3c1f99c621603a180e696e93e3f808cc0cbc17c046d7e0b1dacd684330accea5e0b810ce9f1fab5028732398cd3e0ee041f91894c2c46827a209643381568ad5f650909e022c9d4c4016f8cc5e120dc34ba0a8587fa33091c901199ec08e51400cfff56b91f9d408d7f6b12eb05bc3358c3966040a804dd063d0ce3d6f33091f)
(k 9 23 0xb0eb899f3b81b4c3e509d6626386ea10fd8d6d72df5c893c04ea488063e771d2443fe80adc0fb2bb1c5d20f3c0c03d30f9f83d01679223d248774c24350f482570f4830624904ce31770305fba69f31c041c3390cd427ccf8770f8bf74c8da205f2057cf245b1fe9ac047d248851524a045ce61616c7fe6b798026f13d02912985e627fab3705f21b96c2cd291179f434285a4045e0d5d017370b3ec4818ee18868565400d081be66d330dd560d1910c508181a162a9916ca65e608c9075c0d0095482151d02e1d06808174980999052a56188dc3a0d24873c910a2b3e80874ab358be40d64013a9f4bc68be9a4565b02c6b3fbe96d64008be45e674086a1a6484190a9cc156ba850c560ab5c5e2845f21f91b81805b04b7256464808cc5939b446616151582e5d07e46e0772178d647c8bc839ea6953f0ba17c8bc2a333d069ba433a8d259a110c7a750ab386e6b0abcc7e0d1b06e1d2f3796459c30a878180d1eb740ff1510d3e3d332b0045d3a9ea5c8141248d7409fc4202430de065e4133530542b108bb3c172992e2f0a81f2062b3325c2e0d41778da3900796534fdda48584135369dc4318a24823f53950336707aa966fc0d0342d7e068cea624b9c1a150f0342c0d5083ca60b4b874851fa083e57e0642924ee310acaa78a695092334a8b858bc641c7d2d8fc5f598c83ff508dce6194086881155c86a7ff4909ad)))))))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000010400000400008004000000000000000000000000001, 0x10000001455d5548000000000000000000000000000) :=
(br 100
(k 9 20 0x350685ecf1b3b94546153691f21f054179a86c7e4b1e826b4a21f2d01c6783874d4211f0d60e1a8664c3e0682a1b0f0f9dbd92312032ed073e874843e0fc80f0aa20be49a1f11c1c071eeb848892d83c2f3516855f435531ec2a511ae391832418648c3a1da361e351787c1c0a6203c1fd6c9bc1ceb3e8548c760787cc47b378d4141441205357687ec6f3bc7592502a0aac9287b44a99dc4a6d476eb442528d6d98070280d441d068241e90814460fb00a6aed0341346a20620d1b1904bd876850ec0e59311f064fa1f15256eb45e40f54a7679251da6f239d83f6671bf7c659ec95e46c0683fe4a77338f8fe64ae48cb61f339aa3701daccef65bbc8ad48a636c8e0fda8d49da510a45eee32028a30d0941d44961e678c42f07ecfa0a178380f2256879a8a312989dc463f9a54824f2d1015521da0a3d254d9b55a36a205eaa79191e5ba2b4185efa7a6a07495ba470499d52231f27)
(br 96
(k 9 21 0x1241a035148d863e8359a070070647708461ede09fbc0549cf510731ebe8448cea0700e42925b92a595b82e69a8a1cb0ec5ec301c16cd228fa46a210cd451e32fd80d0193d2a0e1113cd43c6cc4cd7689d6e1e8687a5b01edd9a623e289564f76bbc2d17a58f5f44198cf4c41118ac8113d14222deed0d06ba5418f4c52ecf24838e6110f41c4e3e225f462070f8a21b663e834651e8890c43659e43cd43d07d8f66591a86f34e40b8436e25393d8c4311f83437da55fc191b9fc1bed65da1a2fb72ac424a0a28b3c720d9f85f6e2516d0c350b3d0f49a2702834f61241a727b5b948887a0513822a13fcb87e17f83f030289c6c3d2589ce42376cd01ad0d744050380e43b7c167a07a0e4d2c9cb783ed66034c4222483c48510711bd80a1c8447a0887c4a3d6eaff64375900e051287dbe183d079c87c8f679a05f24b22c8a42259e6e189a43510bcb229169cd699ddc0d039240a4b08dec3735bcc1f92e85d014b034440682bbd562dae918945d1c81438c350e6f6abd896fc05129183f68439bdfc141114ca896b402d69c61ff07edbe0692ac87f370dc34372f03446ec07791500e0a17fcb67667089755c83e482507591f8de02a2724450bac9196e3f3d0524d1780a3d2682e54ff2e91d4923282cf43ab3994148bbe568aa86b3229280ed95999c7e290f5748a8e1b99d9ba26a225bd5a590dd662911b34030fc325486ad018a512ceee249d44a5db3b341be4ca7a07aebbe954d66918448fc3fe7acd25988923112c28f80a02a2894372187c4b45231553)
(br 162
(k 8 16 0x50fa1e4649816d463048d5da9a03b5d561341a9e430fbd8350355bce381a1f39250455d3537ee81a80b442c158345e0235cfe6e0d051cc561206134aa2b3185c04a626848a4851ffcc552900a1e01058f30f0cb78240d08826edec0784802093d03025b4b66c03c16596524868e43a0fc81494cf03f43a1112439bf8287f050e9bdd9b4bf2912cad683a11368a4788585c73009d9680507f45e160901fcdd9fe4040c0cb440e090ff9ec53006b405259c81f6865c39bc07171cc28149401d69b41995034b60507e494a6ba0e71cd400d695a0652ad45fd2bab40a4ad159b3)
(br 108
(k 9 23 0xb6033f85d673f96ca23b2c8bfc6700103370689c7e0a36069449609a305eb603035fedc352ba9842270752c62138e43a552c88872572c828226d04e6301f68bce4f6368e55eec03660dc049209392062b090047e374b8965e03404329a0a279240a27288880a0ca0a390d7f1d405f3560a110d09c120325874a41b8292c167e9e19fa3f1bbd92cae3b378e4ee0528a4855191a8160fd10e81e01030921d11028e406de625a0141ad11680c04ee07e462a209e37ed01289249ecc06e780422018189cc3a0a110d258fc4e492ded02c8629924020a0184978963101a627f138881a3f050924ed1024b42711dd4dbb13c024a44474258253f2f30245a9a33875545e92db367681a49090e94c85024441a420e92ce4165daa21a62052502c514d072cf0b3e94816427b325461d311fc3a0fca8d2e28c2d6612a8c3cbc5f8fcb44a9a7705284a21ca44622b375222b0e4ee511aa393464a4211d119502c6268894b295268bce3ed11c4edd2c84af70f11c4e866a0a18884659098c3c17d83421511a8c88829310e83f29321c16191d82bb9b41551fb44a291780aed258bc3d2272189fc07341f77522255995867dd088c82b010ce8832e603019572b530aa433745ab34db38fa9b010486e7d028047e5bb13781864bc0dfba02212985f62506fdd0e94eed3625310337432221b8bc320a01a21012982774675d36958439102844339a9a005f4426b1b81be66689c4a5318b3f52226eacd6cd3f0b3d)
(br 186
(k 6 12 0xb702545bc3e10e6f51390bc5212a8c7f36ccc35b8a21b5b87d1cc3238873566d10dea211847356e72b20447a8eda67)
(k 9 20 0x352289cda288d43c059458e19079683e3d15452620536a381fd907c1e8ec739b30638787d44723bc0a1d510f80a02b54da1d512d4713bc803512b8a27f00fb23258440f769b3907d1ecfb441b6c3a1a5b0f7da92134d44f248d41c3a0a769da4913835eced3b46d46a2088149a0d044199302bca5cd48406924d56e51925da0700e6a117686b34847c069089ca2030afb4d16838d43ca241fb49b1f0b734e4248ac167d01c723e669f4161fd27d80e1d13f40a1f1c80e1d6f668798815abe7adc9320cec6782243264e3e2dd46ae02aa806876c85fe57668f8158caa81fb078f98a3851258f87d18a2537da460f838270380fda83513b512ba35118682ba389c0e3ec7cd39064e6650799b6aa52d88c191a8323507d945bc5b4df697d98ae1f01c6acd092c31a8481c070690c9816ed0500fbd83f684fd1d9a988fa088ad06ab3e98b348c0185ff058ec4f9289513d8246ac36f1b1ed9a658186a052708c0e4b02a1db8cf1aa4435830f0066a121459b263e07c1f21a95d34049440b2f060fa140a91b5c707c169a814af6e8f46045da3e6f058d4e56494189d42f94b935421ae68743e768ec24947b086ce1f350fe41f0480fd60600fd7b5b9cc1c3a35d12091b23036b7071f2500b051287f3c1b51b74d735642c9bd2a251f0ffbba04a5ddaa30f807e8a43e6a57cd33a3d9a984e7d1c83d3502864a20fb3037bb23d98108341fdcd470bf4ce593cdbf694c027b1b58e0129ca8059b97e091908808258c8dc620239b39bd1))))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000010000100400008004000000000000000000000000001, 0x14000001455d5548000000000000000000000000000) :=
(br 160
(k 7 13 0x9e1f07cd5a23f3441e1b46a3f46b71dc8e510085ac88e07af24f47648111e968220fc90b216056fdb87f0c66ee3fa9059c3771a8529e264f49e292c8087ecc08445de0719803f9998dddea1777f0280d19bbadd4606838ee7a1e8a6840a3f0b28c07da08cd2e294fad)
(br 158
(k 6 13 0x2a52a0fb75520e9248255028d4211e97c0ab20146c6abfa9472a53af5d34aa99920bf4820fec5f6a6514aaa47233ad)
(br 148
(k 6 11 0x2a582b1889cfe8ea9010224b0280262494759aa42c10a54a939cf13d82a99fb7082950341fd13cf8582232a9d1)
(br 108
(k 8 17 0x5f39c1a0a17cf45e4b14934647791042694a8d5ce0a4b0896e8297c5e299d158c86a1d83c88ba412f81407e87cfa98520d13ec373d1792cab189245e248944eb20d27c6a5341051645e6d188ae18aa904f429d58345306a09dc5e0abe0292ca228f180af34883ba986d5d64772927d0414bba1d444135471390858310b1a8142114c15dc28f19de54514ea7c510b271cd481a51db9564a87aa504a373cb81f9518952eee4d0142989eacfe2244e861d348ad649a2f9209e8d654866ac1a1490c1e6239058383a3902a589fd0920e31a320a84524b9f4f0842b1e8754d9229988a10be725de537f195222b82ac8a41d08b8c0a9a3f92c3f85a5c57864e02044a41a4d17802bbab852e22b39b446a1627c880e4902894fa4f25879c64f009dc8339a933)
(br 88
(k 8 17 0x348344601e428e321683ef50792c313b948d51da6c707ca23b07f4d8e4a4fbcca277d10b0fe8e2700a231e82e1d3a4a2cb458249124a29705770bc7df410a2a742f330f82c1683ce416471487ddda3525a9252e41095643302c1fab524816b2413d258a43e0463e35a34f83a7811a9122728e54814bc5259012241e31b74d4461f5f89425208bc6da1d22aa9914894d4eec30f8cba62a8a67cec053ba547a0e8f4ee05470153)
(k 9 19 0x2c56299060fdbbab80b1e92c66be232b8ec19fa93e44f05851bc8881c7c13ed543e931483d932b03e1fd13e535dc1e924645720c882ccc7f2396d06456a30d81c861f064442a8ade49a0a6a3682c9e5303ec0c8db0c1615856320b3d02bb8088425fb03856ee36da3e0ee1f2113fc5eda665113c7ac73916a32298787c191135710231c879ad129e2291c3e334489d926a218440b6e14895be0508eaa613b044250b0f8ec27878447bbe3e87a07128ec0bb36f86ee09f2a250f44afdbac702c876e27f8635fb880a4a1d84343aa8a7843e8e6aa62382d439c4bec35f89c16a1ce28e270fddb9a9446601d1a90367a0bf23e7d13c3e561889c2c038f98e163f9251c853258f831778587d8c02bf07b44548e444a62b004563904a0e3e9e14c963e0b3714f441f78603d86a60383c561108ec93d1281c2ddc736e0c44a211dc790ad3c7f2276d1f15c3f98838440a510fa317c0a0f2a47d278284495461f0ca17e89cb42c7154b6c4554b28acae910f9220f0f92a987a022dc0a9e39058041cd564770050b08c02aebf5308b45460ab07efa9a54c8708d187a389c39088045202dc20a3d11afc863b2a8924f1e8eddc312794c04a20c4b58e0290c0245533547124ccc127a99f14da2271989f532f8ef3bd5d545210889ac663213e8c0a53178cc3c051d8bc551689e7cd752510be8e3e3f911dba2705a362903928522f534883c92828cc3c3e11359d))))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000010000001400008004000100000000000000000000001, 0x15001001455d5548000040000000000000000000000) :=
(br 150
(k 8 16 0x11912230330c6a79451a5060ad5996ea3b8555675812c446b52d1b204467591114bfb2a8ed22be489cc83470ca471a968290701dcc5645068ee7a79219325c4b1b0e9068ebe00e45508d566da0d93811f18c5fb0a924ea114861c0e909d483221f18815f409278beda513b9027d0120d288d9f53410849460e5c019da4d020883a760f927d9cc6f28827f97ce2da3e0460fff9b6b3c6f510faba3878070f0e2127d77ad)
(br 162
(k 8 15 0x6b2aa9422ad159022b01c38da851a8b406c9822bf4a319443d21d287ae7a61cc240e0d27e38f95a070892e5b088340335844eca3025f1e4be961e258070e32c0ca6430453c3c8c14ab41a123d01a295a8491be99e796b9441403144c2964f068960d4900f3b56848e6650d5f01c7a290486b0903844ee04ad050b16e2956af8d7ad218287d43279188ade0448a46855887c2d5f0df2df0535a9)
(br 160
(k 7 14 0x1b7b2180c1c4521d4a24070ec88a407f2231bcb0f4aeab6d569be41ab4ec290ffea646f65680cd42414884a63614bb8297b354f0ec2906926051dbd8d8587a089ac1c5e0514a88530480c7505fb93091b3534c288fff0eb51681f22d3931de181e0f56b967651b30f4d3df2880fd5b9a85a51b307f2079147a36761dc564f07316d1f)
(k 9 19 0x438091b43c4b240a3a924460380b5a1fca980a9e3aab44f2997c3c0796d4c2c69418232114924634b4520c9a9105b0846712487f1e18493a834529e792d0ea9e0b224e687078e6398388c1276a636824165361bcabbd80db0cec240a676ea49072a4a4c40195d8641af948a60f0a01ca461e59c42f5604b59081a3e8df562b86dac845284aa4865246126120b1fc842312fd68fa0b0a5d45f7993c5e43491b6d7708c1a2900a420d14be889292481c0a16a216c923f929823da43aa822ed6b0e65ff0302ff75c31ec1d209b41d4f29249440705f2a6490688355159149e524326144f4750f556f253429241c511d14873088387586293b310869231298e2832792ca57c7c2916843290a4c78c0a0df6a618c2e78ba0fb01c52018922fd968487f241082f90701e378607a455dae108fa980ed5a854cc45301f942d584ab4a4094904553248345f23a8847c118ff45607294f7b154d62aa288c8632c240e92751880be5ac8452fa11adcadb417efbc9e35d561d0902a98342350aacc405750079627bd94bc88207d83ff80d5a121d02a98341d0698942921594c48851f54b0d5a0281c523614e7a89a95a6980cbe07b22732456293751680f4cece23e5b81fd29d6a1d5cb51f422c3d3569dd4453528447a5bf8b0cd6cc2d4522d2695c8c4d5294a713508ddc3ca23607fa0e0d24836d306c8376a78364c84078741d4a625f1f0eb232f8254c1a750d4b6232906a0e290a61fc9bc6c6a465f31919d))))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000010000001400008004004000000000000000000000001, 0x15001001455d5548000140000000000000000000000) :=
(br 96
(k 7 13 0x1c221fe955426b14c5508b1b0c3d3ec1b9c8d625583f6559af8ca2299f47d0fd843c6460a13c2283091e88c0ab30350c73295f10a530fbdb0c45218869275298172c2101d4c0a2ab0c3eb35f8fe6dc430887c8e36114fa2d234285ab35f15016b4ec0fc8df604a8862110249e46057b4483ff0f8242f19b710a862ea78a82205ad81)
(br 88
(k 7 13 0x2b018ec914f1143e2b3d0f4444ff13881f0fedc4df862bbc438c98fd18065f028a8773a43a742ff518f1932f81fcb840f2657871f01c52091901fb870fbe9c291064764981ca4830e1f5347)
(k 9 19 0x142892b8cc0c5608d1c822f56874f408d0236065720c8a03531279653ad06681148bc06473a2249a0611ceab422119590803474eaf8480be485025f49a38545ead0434756eda0e14218ad12034ea3ab54c64509984d3104a8c66320491406a62440c82a17089f62b29029068cc8cbe120ec4f903e46c6675e42302f90a8c8241c08bda5c84518651c36157909123568487b158dab4640a4fb01c79299d44501948ea82ad090549a3326125062b108c856530195c559d56854241921948620d14855e575869e2a88cda3590846ad27d8bd862b0461d4e8bc09413c908ab210aab462a210868125561af9e815f4070894c9329abec1d97c6f1c038aa432631870aea5070505c172f19607cb1dbd7fef3a1e24c6dee038f43a15d0b8e550f466104243a832101f6e71994547023a83c3c997d1c7c408a43e3cc46870cbc482f224ec4063f468e0243c8e6d4390c075a529941236814bf5a1f0121f63588455a848664cb517fdcf0e8e365a00c5501b6cd6523328cd60349090ca1d068f94c320e110066b1584834589357eaa19218386649112113a15088ac03e45f3a450aed82fd5a908d80bfdce834763bcc393a1101c88b5794394cb12f01a121fd8d878072129803aa8aca4552d3e8d8c918530703c226b81c52327d2331142730196934474e83e41fc3115541b0ab9cae223d41af9062b5a8b11b2309e0e7b288d6a3210f0571)))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000010000001400008004000000000000000000000000001, 0x15101001455d5548004140000000000000000000000) :=
(br 88
(k 9 21 0x71f51870162a33148f4a62e0b8c8c75693f215510b94d8c536f0da3e1cc062f1f22834ee11024c2030cab4bfaa21700e92294f298a6de421e83fb0d1b4de520f84af8ee5b064424151949464b1985eed2b8a4841bc0c241eab518f505f415948641e7d54a78890fd874ee575323104ae1f0a21f0e85c46c6e711148460e620593c0cb0c670e6f93298330f549448c171194474146d14a74110beca26f5ab0c6647052dac34e91ddf8402f4b0c2a575302f0783e4b65a8312c0a330aa294c7a2445aee510186f901afe1d48b51eec9063d5a8b5d35b908c71c7c56aa41f27716dda5a5683cb6ed298640aa91505e2928d6e18030af499b642a73c035a8ae38f8b13283c06615a8fe995c1fca8ca68f0e764e84e9257c42037084bb80a650bfe1c1924d4aad5f14414542b4e814a614c3f78eae0180f9d32b56a6f1795c64534e8bd5a17f85eb12fec882a0a83879982bad0a657c70fd81e77860accb2600edcec65151f71)
(br 108
(k 8 17 0x29896160e4902d22290d02cf41981a88510d0380b0329016c600c54ee769271090490b0d148c8a919819cc326d4e94220b05ae77514ea24a139948268bd440ce205e069d006365717dfb8169d6f389492614da120580c7a1abe1e8a20e15948cc3d14d466b249441c52765f310a60fc9adec660ec663241891275c1dc3d4dda570c82d47560a2385702844869df701e818153aef96de03fa477880f0308e1bbc39d836c31583cfa1481d3cae01c1b3af11905e117b097112c9e190a61e3a0d13a2b7b095d01256da224613ebbaa4243e864267422435121)
(br 58
(k 8 15 0x32283c923108814311f00d06b10441e0569e30061f21738c40a232c5ce87e32d07a05da442057705537e42c3ed3aab7df00f83e895bbcbbd2eca1d2261033b03bd2ec9d9ec66e300a3b8cc0677b30f7e018755c819349e1e110061ebf034528a33d50212f87f2ee06013aaed21450f406179e658f4d76ede107c60e290a2c706f9a94394c37c60e0a38d4c9e34dbe1fd9bca60fb770560329e39995c8c24848344b2926ca90f83ec0fd4b1c5a07da6f8c3fbb12a60c1b575f1440300c3c17f87f36eee330030f1eadddc22336f3b71)
(br 96
(k 8 17 0x388b50e3cbbd7e1fb0a404ade99d8b6ea16ca405759720cc20517e5b7d4305807f96878969d1e82c0a8ade7194ccb7700c860b3c80696ecb1e1c0706825c44114982f203c3bbc3f60cafc22a7465e486870624605711545abef7da2981c52de09f3b62a8bc1f4a1dc0ff6fcb891c4713a47db08aa9ee71b1045846f7691c2c793dd44de1fc26a81602eaa880a072182417dbb2024bfe4b4e89a5f1ff54ade36cbfe9d77033b1b052623592c52420881b17f4240d115f18c1a5f1882231451d534efb47c533c896793e9bc7d1909607edab14c369e46148ca4f2dcde061211824440abe076064f09148f8a9d6214be110782c240bfc52092d419ff4e2e13b33)
(br 94
(k 7 13 0x3785b8ec11aa93407f72c07cdb9da38db7bb9c40c88c0dedb72b9bd3a2a14c4b5f18b1c6c97cefbe351b1fb5c47c1dbd50e5347389985a6980fe9e4ed1c6c668738832d1ce2121929189d42a32852751883f68e3b1fed51)
(br 80
(k 9 15 0x5a85c3e4d05508a681fe83095f01cc4159149a5709489188312d7f641f8ad4640d87cbe8ec74d00ff588d87c07fdfb64ae564210cbf26b0780f999241612152d562832585c8652be20d6a0790848129e2ac422fc91c563632461047cfa1918cae560b3127f89a03fc165357067061517c761fa62ba0c0a27f97c652885455576308c0e2a8ac2416220affeb03e4072fca6b4cbe450f02a5614a182c4d0c8ac07c1855ceb523576d1b056193cbb9445f0f264462928b3d5fa8ede07f20937a1d72da5319fe0f2d45617e4aa2bd319151bc0b14cea32046f2bf14aa958425303dbe746c068a4640f09157b01243058556d2b03fd4765852ef7b03dbe746c0acde32da3b4eabbb8292b058b132c1a745a0e12b90c9c18ed3a2aaf8db1c7f23f6e2d41e29f4bd81627a6db4a6188a50a0d0a4219d158441a750905bd8d84ed190c325203815d47d315114407a69cd0e5315848460d191510c161d84462df9d14efc0b2d024461a0782c4507ac4b57e498c4fa0516cea8a382b298393a0d9548e2b4e844864c4526a440908d28650f0ae39d89a0791c9a369d5f1fed)
(k 9 17 0xc94c298fec0914b6bb4ac3a8c4a7da1e148ac2c1092452da0f298862bedbf04576a49d7ac03b68b842465a20c5ff7a89f2320b00e56f70f6f1a48a3b1581e168fedbe3b02c3201c5cb4b141df8fe5b4750fec7626adc57ee27cb7bb8433c8c9cc22875227d21a7879ed218acdea6460264c1a070527d230682f93d4512444148c9f50c28c4ff11bbb69ec3c84891e91416110acf2113e919896e8907ed9e1d055703f90fe864f2114a4ea49046ee62da3cf69d6e13c84d0587f421796d76d1832024524d1fea5477b04656bda6f4506492310b02da44901412fa2d8c4d605750f1b510afbcb1345346052330e17f9eba602c8a2b1fed181fe908c44616fabb845091190d7c23189eabefa3f91d68752afe0cb5328f4ec0f91b5722d028eeb903fa692d3b06429eb16c994d5dbccc2f8fe4124386463da31864be315d056859334deebfbe3e3e9321fb1d812531dbd8be3e0247fdf175b1cbe3b1f47947a3570fa0978822f6365729df80d878becae530f8a9c23b0ef4c768a45eb6db144ee129107f61464c55529dabec3c6dbc0ae32911fe97c3e8e1dc6d8edeed16cde078abb43f961d4c50a09298097529ab8322a0e948be3b1f7b0a636a30ba7b1b6f89b79d)))))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000010000010400008004000000000000000000000000001, 0x14001011455d5548000000000000000000000000000) :=
(br 88
(k 9 18 0x95c0903cf74802b78738857cba46e69cf01938ba712895c7f01bb14654cf2b8044b08a23830138e9ab4698080a5718432b70bfe6dbd1c2b8051e7c1da591c1d1af4c053e06a623ab4a60fd8b4cb2489c61673686d64a544e8a03c7044128e01b8812ea3e30f4c5aad2395ca73e1f446090fd8ec871ff44e4988c7c5a03c723ab5468c4ada8ffa730193b0495c025a534a99eb4ad025cc02e9dad180e39ba8c207004a285094ad696ac756d1818a9760193eba373880a540380cdb3e77a885223089d40e3e0c26f766d1189d9e8c798081c5a0fd802a22f0012d07088692401450040a398396c0c54e407a741415110484e13bf9d4620ac142209cf0a67c07fc2d2a1b8788a322a02228753e155304402056180209d3f23769829a62326298e91d9f443380605390ffadc799acb64b088257c621f3392a113287c8a024a90e67733a43ed65b032643b52a5c9c5287fd2a99512d9c8ab446b448030ead53a9)
(br 96
(k 9 20 0x274370b4f9f4a22f84f18090f3b1b1e6fe31010fc05032480231845fc924e7200280bf96c12f6511b5f80251f701c1276258c40e0539d51440e1102ca8fe0ddaa4e17d81f63f394fdb9ee4524a1cbf2088dccb60281d6441049240a033ad5a899567104920501754ec134dcea35c193d5a358190c148a02209348a1bb981c7c2091804ab568041512189fd2e7d4c2e88ca20a1fc5e029f2992faa950148a963f8fe85055586eba0e004fe6e9f2780a3720a147f4f5a83f78786e1f46efe3f031c5e28a0b25dc2ef05a89562703f52c428683b9829918c4141ff8dd920e1fc620a2783ca925ac0b29ad8fe2583614271f9049202a5c34fe9e22058456a25a483e9a178a65b23451f49a412f8ba3b6f4398285009386375f1afcce3b0b627ff187dc50ef609e146e2325cf8189a60804968a01fae6ef2d81ea848a96aeb5f87fd6399c51679a6e311df99c3ff2a029242d2fe42ee625834461c233f9564b73179449c4fb252a49871440e4b048644b11afe5cc0c853e90ea21f41412854a9392407010932b32d61f9973e991bad80d24cc89d643f61cc830193c04b60a0f805148203f51201d59120901f5cfbc82fd5bb3c1949c7ece0240d45274af18c4022a07ed32a247d1)
(br 108
(k 8 15 0x1f80e05358743f3061c3c43910113c7e9d008c90a013aa7424491f80a0105f47bce61600a17c6169c8275b9c95cf6151ec4e151ec3f2059b671ed121385fb7601c3e6f2c73029ac3a3f878ac09150126c869d531c612511c8091b43a7c721c868fc03859e60a3f0496a757f368ee2082ce2a470560b577191dc47100a17dabbd946a3972a148024e0d05231012782c270d170040900c389d74008343c120b4e9d80d048547b6a8dc2814151fdec0d04dd90a0c868266f2c06824629e7f0345404936787f01028c4720d9b51a3b88a2064a236164f9511)
(k 9 19 0x4e0fe83fe01f909428c4463f0044621054e875ed4c09d9e1399e36da031f4729d186da3029c88e0129e88230e8140e8f120bf58e0300e073e1f04f417f1f4ba5208415de710a4648c2909044123e056527d1f1d470824617ecfa092907c03908a51cc428be87dfd64472707e0a0481804038285c0900a7515ec3a0646c3a0480c3ffa3cf81d20a381d44a3838f8e36c80c3e8e02e2a60a67c6f2395cce39a30088e4fdb94c02e3a2f21fc1fa4100c74d605ce6753580f3fbf228d87e370081c7c01808eb887f20c627508c75c47c79139c8db3f4603a8a310585222020641bd6051bcf819eb3189c19016703205f180afdc7446b0e8821f09f1b477116d181a1f1f87e1f4f29b1c540f2b85746766c3921c0746d10581f150bf5a60bf46d46d1531ec25875f41253a31393fa2f3763d8dc011f9eeac053d904894501f58463fc8e9d600c7c741d072adc60ae207e32025715edc0580b89e4a253d10a48ff03697562252c1e3736ab8b44e0bf40e949fc7c4e438621643cb51a395))))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000010000000400008004010000000000000000000000001, 0x14001111455d5548000000000000000000000000000) :=
(br 164
(k 8 14 0x225b12736661fc8f822810286fd24c5e07c868a464d40302a6d442f8f5023f6665a7ca20bdaaa3408a4230a1fa64351994a78c9f6b464a7ca236e9a9044b60fd8114d07ec7c1d1b4523363a78fc03414235ae70fc1fe888f4970a33362583f752064be4b3ec28155a7487ea6cca314897cb5b0e8b6290edb85b08aa45957c8d87c3a7e3307c8573ad546326a08822460fccfbc8a87e332cc7a2a0a8cc8f3e51d1)
(br 158
(k 7 13 0x3ed500a3617e8821d1a8151c18aac153e0903791e4f60799da2a9238290492e21267c27d1dc43c3a238f85671248244705359b14c038553c1206af69f2495c2ab971539bad36815d053edc6a1f81)
(br 88
(k 7 15 0x5d07ece2a933238667123c48655d23824e2238d75552f6548541dc64a736663e8241fd29a3d69624286874930aaa4321b8746a0eb4c670e59531de923d2aa7838aa2213c3eaa2f5883c2487288661d23aa4b2a6d12324c6d3bd18755ad10f6a427b4d4677079da494dac5719825220f2b02a664734ded125901558455ecb26e214f0581)
(br 178
(k 6 11 0x25ba0128ff3306603095b7907fa31a917c0251fea93303323095b790f209335c88decff2890dc120ce6c1cd409068ae350230a3619a982d1b19854eeda519b02277292882415d5a9ad)
(k 9 18 0xd46e9a86cec1fd3b8bc1d0fe46f0d91c9e773c87f20e1a848f83e6f1a81f471a9bcb43c04f5836352d08e3d0711c247c5e326e87433529745e7a2a8c8031b7487801a7cd83fba6a2a1e8c40a03108a41b1687c5e3589e0a1e07818cc11748cc1b1f156fa903cbd9bc6ca233a936e88294707fec902914ae410eba40f43271232fa38fbcb3c1d2bbd80add0301ff816eb2d121048c52076ee48caf613f40ff48a4c1ea3178f2ae3448c3a0120f55d3814daa439f4d545e0e74935a2cf63ab83eccca92c9dcf2093596c091d99d8eae060f60f8138a6cdc3a293a4a9330e838a80f448f604be67374ec813c9ba3a204469b1dee9c5520fb331f6f1e412c71022fdb3c246e151485e2965a042a6f4483ee8893c87ec3fb04b88090a87f74cc09e30129302aa81207dd0f80903aa87e0452025e43e15f2121f817b07c9b0714814292f84b8a39aa981d1981c52f63b9be0423eaa043c1a86e0473949d5420d2994702ce03452539b1aaf848812681c52f621448825d01c966e1fc660a310887f51854660a5f18b8868843c4c9c58461738b5045235094f0371b0716d465f0919902711980c9b1c4cded12a7220be46651924666e0d03c37532f0482e330681115a4834df02d52900e5a3d0925a9e5310214d74520d7b0a5b66ccc2d4085f651c915190ec5a029a854ae517d024a6772fd12773338c0ea21d9dc028441f97b148a96d121d85547541b81a9ad)))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000010000000400008004000010000000000000000000001, 0x14001111455d5548010000000000000000000000000) :=
(br 92
(k 7 13 0x30c873b2d8ae0f112dd920a07f3ba17fc0aec61bb8043196c050e2a5102e5177815d818164e0583d223d8046e07448f9220e8dc92451fdd1123e9fa308100c19c5ef4456874dfa398b6bbad0b074e6011f07f23b13e46fd56a8e04ce1dc774c0122a8c1d638481c9722024ec0a011855a3581750353)
(br 96
(k 8 17 0x6727b00ddcdc067252a662e0181d44c31c96c5a2d9225a09f0c1f2820385c9611293b022510a47a510ffc38080283588dc0a17a58aa122943805228088a232f8f83f935ab07a07da1ccc228d49fa172f814043d34dab8e77d24aaeeb4239dbaa986e4f0dcf455178485e9928808178087d97825ff9180233290647a221c88c12110289fb21ea38524f118723b2887ec516f2380c393241048a40a046deee470de7a3e35ab03d1f008ec0ade27f83e6603e9187125b4385f635755302928b791ddca7a2270cc9ff29adcef5b025f8391105b24f70e1cc1c12061cca82e37039980ab50141c122900d2a0202a2a981a331054d4ab53a402183d2ded9439d99c332999cd4b10093c66720a0083ee9030aa768a1205c655a351181014660045c6665112715)
(k 9 20 0x1dc5b1e8a8e20b96c142b1117944144ef2a328ac358e63a089c44a44b0a51c18828f5acb66e1fc2241cb070b0a34dbb99e143d0dca206575f2ec84240b088241104a38c47a5b910642a05482910b048160582bb9681667470345e661e01c9b51a489ca41481c450437518cd320881c172393e4a464042ee765f4f9499c242705cba063302c12018cddf540b95150221a692581c028681baa334a8a87a7976048ac060d00c563955208ee5e7a0643da20301e197f0d0e8299696fa05c2b3ff4a2e96883e45e1442c57aa2a00bea931c87a0d08814640c8287fad22a5a330273a8c532221c5fda25736155501a31171c8dd1c0c466630e8f4be6c2f1581cb606e0773f52db383b733296cd22b09150312c222d488157308868cc0d04b880b113e86697aa52021388e0dd247ada2728858223689c2c151b87a79c20ddddb44e67095d9327b238a4667715da27b368a816ced7637150b8a43fe06688bc9c06042b14a7c20854ac6e2f331d807688ffa292b05b88ae33388bed763d4557e2feba49f3bec76013d4022b0e068153)))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000010010000400008005000000000000000000000000001, 0x54001511455d5548010010000000000000000000000) :=
(br 96
(k 8 14 0xea17fad9fc390366b96138fcf7322f0b05a724c8d82d1b0f40afe02860fe160fb139ec07d9ed3edc59531ec373787a7392660860b1d8b8dd6466ee3d824a63f94c04662fcdddc0c2d8450c16218521610c222e5facf1bd85e01329bc1206331503416410def6351c854b292348de0b0393cb20d3b054ee01c072473e20a002de06122c81c126f0f1010041a597b2d052688805c32eba472350880b07068a805b177330f)
(br 131
(k 7 11 0x59730ca0c7a1a9365313452023647e883b1370057e377703a6fb2949a65349a8dcba2a060653cb61519c27bd8d85574ac49378cb03089a8490308ae8166e068b1371a8ec1606112d0f)
(k 9 19 0x337f2d854c91ac6a11368a8fcb60a9fcf415774301472037cd622f038a8fc2f0b8fcf42f168a472b61c938187a5b3681fe2d8a49f6f33f958c13de49dc3d3b93ec2a06feeaa172c86a6d1741a050bac96a182a7f034ba0e13f47e5b58b042e7a061e85b08ee8b8daee9b0a958d82f3980c551480c6d6e4413f47627c818badd15a384fd81dba03b787f606608a4bb008145cad9c0e9046a01198182e5600ac403171985e6e7b22a65085917689b8c62c98454421a410cae62b01501bb1735c1ffd242a53622213f50635488ac53470533b8545c5e92b220d3fa0bd88ad041c5905f366a195542ad10dccab22f170b2030673050b2051aad8c4fc2c330ad96bb5305cdeb1238bc2c370eaec1d269bd8217fdced93396ec4554701058fc145d158cc6a1a85c07b10b1124c4fd06c2f05818ba8e0a008546a571159034661d3582fe96c547e7f054b6b22f05368fec1588744447069de82035042e00d8888825b17828fc2cb43c00adbcc5a3f001558a8bec4313f11ca42c27eac4420a6c48e1602cb41a472687888fe53004a627290a958c80e371483d029689c660676f071e8aa5c522703284ac0401148c841608290c208540c691f819b160b782fb9b43c36aac8207e89d2e6e209f87e3721148581d138b82c294c934641e350557409c2c025213ec8e0e1d07e96e851980484441ac0ca6473ba444e020b8ac170a81c442c533f806470508444a12480d2e77108747eb72d0f594f)))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000010000000400008005000000000000000000000000001, 0x54101511455d5548010010000000000000000000000) :=
(br 184
(k 9 17 0x4b0681c0d0533ec2931678583755a641496290e26a0e9e1384114bebfa5c0344e1643294ba7db886052586a029b8a44910838580e37044f99cb741f64399858ce48e20a5c72da299052168e11c2182cce0e0535871040a47eb441e9b8a40e6a0fb08ee635448a43a07997b1bc03904526b0e35a253270b0dd247350db8e78e2d710ba433979c4439e01c0a21cfcb68a24cc05b78171a9f87e35188bcdc330c83d761c051e81e7fd19b88a4554c1a9983d61ec9c86c178f4e46a070ca2f39050dc38c3715f9427b1ec439e661b530e50a068fca67b3d0381a3f179323f258bc2c0694e1c7e1e0b6e1a6144b94cfce76eae89cfe2789c161a0a2b520342c0d062332903858653c29b7031290685e4806e48542c148aa7d48887fd7284347a96837f5870710cd6422982d52522782d52220c88e330ab88030281f61514a993e1c7f65082ce24302c320590d9c1c438b8880733089046e0a1481d712199cb77)
(br 96
(br 133
(k 7 14 0x10614020d02aedaab7214020506b55762a01e0209155b87a0045dd669390d4724b109a4c469068282e76b20e4a41201034140d3d0caa10d0ed8c0d6917870e46a993d867009a8e454ee3572c2a4b3b6f2d054120d02e16212a9493872cf0d22eee0681cd22a1c89f6015c9dc2a71d533)
(k 9 18 0x1d4147a19062490506e9231bb148587a47e81c520590c523d594c85e4101e0b1b1acc966ed4c05298a6dc0b0d66e079c4041a0a2a1e848050b3e8670b5b9a80b1f828a8fe0ff40a05c141e2a86020fc2a0fbb01a069f8281c3d3be180a3d309d8580a3d1fa78763b8540e0f05e0a771e87fd0c05641952272773d078724f0dd4a2f308587265348651b618d45c3c14e7529545e1e80f958d2a450c041a41562bfa53098cee1c2943c86bf294b26a5d18432760a2fcb6867ade092d1437643a0c340f41248631d8be46e16d7c4282490ed7424398b97c2dbe9246e5e1f4cac6bf4d244be827a374730e01e2ecea5418df276358aa5bf75f0518cb63e994870f3556c27fc045fe3601c3c5f94398cb63d391045ff0296d7f86de061790452015fc7a721fd420d268be4a12f01d0485297717e1fd0bd4dc43f9345f22f006020d1f9e806875f9bc3d39070f60fb71cf1745e6b0dc926901886037b07151ba060b0defe3705016057f1ba841c5fa182dc453aa660f115e7179681a0a9879c92fa07fd3c7f5b8e62f1996cfed5068a8587f172f8bcba37054f6016b1fccc0c7d3f92582855fadc9e26524827f6087f6e167a134e62f055740c249cb7028e43f8b47e413923f4f6a51f5aa05b71ed4c0c86328bb3b0321cf8268da0924721e4486ede218149c1489c5c0114d287fc17c8bd2e4153334b))
(br 200
(k 9 17 0x155247e1e834f60686454120dc62410a858266cb40743e4590183f0385b6968277435018ac724e1a8359e7b0d49cab0389c1a826e83f26d150349a15090152585844b49b069c4128526938cb381d3f0c4222a05054ba1a1ed9fa8506e2be6fe07a62973f0443117c974343f2b8d4062d8d4c1138187e911896c5ff9e7f0d431030340a8600c140eaa1689c569a37920da27192d15876072b82e07178ac2c5517e4ae37ec1457071b1345a1206038ab2e9e81cd4373e8c5ac0696ada182e222bba034b52e7b01a5f2d0c5ec569a0680e1e85c0ece0f430df2222b15710104e86110481ff07e4621ffa570e80818b60d03a18160911025b7740e89c053e351f42401151f6243d3980c591ae791fa07e4622a890b0df20709d6cfa894308492150682447240c4541becf40a3106bf808e6110b104ba3505844266c034842bba2d8446a550190d364e0685726df2c068789c3683f47e08939e6ab045ad82f602090aace56058ce9ff029641ccec16cebf0886412e92702f93995c0db3a4c17576b1d874040c1680daa04fded63995f043a6e02717bddb90dc249f974027f264fe420a07a5874122c91fab7208fc2691f27659cf0490e3b0e855268bfc768f9010123b357b61802050be5ae21d9c162e55049645493570353)
(br 192
(br 156
(k 7 11 0x550ec52ba1705d0e1b3f3d87a49028590c050046dd2149a87535748fd1f233985d2091506a161d07fe5d096f030f6691bd34041590c1c6eba662685286079343fa218a87435148240f3f15afd1c01c7aaa19010967f17c8966ef62f3371)
(k 9 18 0x28422030cc220f1b9d45e96154e29a0d1544b0317496567e620bde67f2e0144e3d17ca6437e883c36014346285716ea681a330797bf8ba330d8452252088220d4220d430fc3c1411045bcda9a1d2d1ac561b089387f068281a072d030071bb59bf437f3429e8a866a1008667e199050b2e050041a2584b0b9be45e020d297f01a27da08fcc43da7cce0392f2ca4089481d047e5c97a480106828fc0e0680f924838186a3f1781c23ba2a068c53201806aa1f8f337dd5968ac54827a162492cfe1b9326b492582e0d290b0041a059488875a3b38a42a05c8eaae20b2b1910d420be5a2710a958573201c887e370b2086b43159de6b1b055e5b0434023f8715462e7710f2ac1a3f0b0503a07e83404160e4ffe07c8337b319741a02522202c3a52961a4d42fd3d86f2d50819c4221be522034d07f0d189240d248fcd203152fd223f4d126643f4125968780d028572c7e4192c9206160e34afcbe4b10647550a85c96e20be40d028cc546e2925858d64b03f41a22044041a198a84e5223afc9693712b194f0dd471255cca0821a3f2d0f17a0c4e161ad342f150829aa1851bc965f138ec0f2fa1c4e2a5a0611c06068a42a7f4d388095848220e83343078226bf30340f0c998a4adfc1e8450c1e1d15010440a750a8863d973564305088681d2483f41a5235aacdc4332cf619c32aa3911219683a784105088926e068bc04330b9b46e2a328ad32521ec1be62b070b1ba71470903d15189d4045207048120b0bc0e0b3b6f07617010fe751985c04140109dd0377))
(k 7 13 0x1f50a2108796521e90c3a0f6ae1e3900874860a0a4b41e85afc8644828a46d1ddc05cb2f635430c80a0dc15ec3c12009357e432b150050392e0b1e80bf80e15a114bb92ccc431e83d0f46f853ee3028751c05808545e03d080fb0aa18f69f4b3353)))))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000010000000400008004000000000000000000000000001, 0x14001111455d5549010010000000000000000000000) :=
(br 156
(br 96
(k 9 18 0x87dd64517cce3f492080fb03e2f2280dbc04cc311488d7219937ae7c67208dc461b8fc7f1fcf9dc6772011dcf63f0088c60bd8ccbc83d20a01f66a73238764705814ce02e18d4cc437583f6adc9ffc057301fa4d5c87c0ffa54821f3c8c5948e9e1e1880ad55b80a7f720103071bc6a05837eb0fba5bc6a6649208ee47f9e4020cd3c6e411780c6bd20b021fb8c8547f8040b37800b59fc8ff955517f486e79333a43311b5c7482934960fb430fae862d7509d2d71fdc867d60623fc021181402968a1f80d3e47fb5d045481238841e70d3fd6e9032283fd2848a07178840d7409e76370b22c097d240181f7d68212408eb550857c247e1b8fc62ce1a85faeeb0d53e1a8cc35bf3383ec043575ae4b20e5f8d45b358d59cfd0c3f009945f214ca433e8c7ad3440dc91fe5e410fde40c3711fe02268d586012180306652313c05008dd1fe4d210ca8ff311be051483195063ff588737191c8c0f720eec43519e08c465349c66a3347fae7a47cf40b0196b92bf19db22f3517c8621b282cd36900416118dc8e3f1f16e7c0fc9aa3fe440ec0d42aa1ff964431f3107cb25d3da787a4b03fd4fe3954864631451a61e23fd14fe4b39c624b2f0c4013587f3279950183722b8462037b2fe9051145b3d32c46960d4fc140e83561bf64b07fa554fa69ad7406bc6f6d32386a894307048fcf42783a48ab011348e73072ac84d22f16d723f450502a5d1748407313b0242ace9f1f804056e41c32038fd344b2f050375)
(k 9 17 0x2645e7e6f6182ffbac3ace91059143f0488a3aeb03819a8ce0b0ce0a4b1181fac3a2a0397c46d30067a4b1097c463a3e16cea36dd01b4c2295d42f66a09ef603ab79b04abeb3aadcfc08dd47e120712c7e3d732da0802d30191c69a69cc61bd8d46c8e1e0a69b442a3a04246558f425ecc305413bad303024b7698185fa12d06677b34c0facfeedc44f23fcce1896c0fd62288965d5818028e1f10ec70335003861fc8d44f93391ee9d6e21ac240e07c7fa0721018c5d43d2da08ea0043ed65b3d208568aba3ac0fb55836e26713d3fba020700c8e7e3990607eb1ec0673238bb85229fb8878462f4f9147e2103ba8281e6768846d36180c6a1ab88f8d3711bd9ddc090f8a8ebc80f97ff741f0083ea343a3b78540741237770f81837009ccf411bd828d8cb0246e1500ad9e9b2036e91c143adfaa65824770031b23bb87de5ae893d07cb6170aa081414ad846e611c48097a87f7475eedc02819d48a991181c0e81c0b26996e87d1c4903842ab23a240607a1c16f60a3626a441203ed228e1f01d19ba4539a1c0fe7740c54d400bd91c1e15d181))
(k 9 20 0x47d81f2089683d27ed12ce3916bca1c24b049f697278f50e05cbfea1078ec29bfd9032ac7a2d064760347a021fdf87c90b4370888c7a0787d9c110fc3efbd8fe091e8624f0303c7c2f208281eb08e4ca063280c7e1c551ca0c6e8b8ee1dbe650589a0b0b80cbf3b0fd9d512457e804dc1b832375b3f93cec240f2182c44030f9621160982212481c62415127d8511b80d3404910b6491fea28720628a1979e81a06804b60197a8849b10ffcdc1475e187c3614a24dd9c5b2a8447f2a8bc14793d9445e1fef04504008ffcbff1343e4fc137cbcf4050147a361f006024f1e90c3e0fb67236f3bd96794c8bcef438ddcd7239c485e79a110479171b90e172f1ac8c412906e7a3e621e8c453821ea8412f3108a53edc0487a22161ecb6233d1f124009ac167aa2238047267372fd86671d8368e46de0a4c42e4f0a72c6e034f4294f790ec461d8f83ec7f2b2038eea2011480fb5d01411173fad464114dc0e6b56294028df2ab348087c990b2d354300a0b319ac22fe02c225b22e98225b2d0347dbc591646c4f1fc80a2486424863fc293f7cd4111a87c22997a4361fd306aba012df4d65c76af6177be873298d7e1e6b17482b9249ac6308c5e1fc8ec3d7e00ad8282332afcb61a412484b7818370caa8093727879940fb0863701c6e1e1b93d772cd4cc54055d80d791b93c521fc444e6af60bd0e3d2c9b8a4792891c8c02ee7193c021180444662ba204f411b7b3f))

private theorem closed0 : ClosedState 0 238 (0x200000000000000010000000400008004000000000000000000000000001, 0x1455d5548000000000000000000000000000) :=
(br 168
closed0_0
(br 166
closed0_1
(br 152
closed0_2
(br 144
(br 90
(k 9 20 0xed03ecde3b40e1a053ed68070696d442d82bcd481a7d3b48d64ad03952569d96964d451b2c0e3d0db31f48215278ad515483eb305f75a82190283998f2233e8b6a3118f504c41f0cb049ea323a154236834a8a24abe659033e62b34965b41a162a942ba6906a783a4879ed0dfe17c844ba7913ca23262039e49e110d3eba8d618e186d330daed1f0c98bc922413ba5e146d49166a27942868da3538bb445a92c9181798d49043276a24a20a0d7d01c111e9881afa1541e4d471eacccd3c842b0f9acb2231a952712c86f911a44320cb59d58c6a1f1b02fb66938974ed16bac6aca8e0062e690c9642c574a3b42c5627909c4476a05a2562759988a379a4ae3795de42c3e589cd82ab7d1cd651c339701903f52f0a071088cb356b7e4ce940183203a533419641951b9c88dead01bb5223608694e7522ac0fb0b1181c933280d527522b9b1a5948975139aa486a102cf442258fa7900afa791513ecea41558a0c642d854b3522f06a89195647159cc2a524e1c5664f00d217d034c662368a8fa0d273d2cd867da51c566b615acd628e3ead01c0725c853cfa1e3a0ffc56690b8162b5b109d4ba05ca2595685888d46f8fab45691cdfe62b35859863585ac8f335858d6cc1c00fb91c3599e8e9129b0b356e5947ccb2926b0503e5920db46a412cd5a5907db574420e274f02c9e9b166590ba50f83e0faea387f9b52981)
(br 164
(k 9 19 0x1c55259348764d0eea5155a0522123ed42ab5033a3688502560475205e83ed231b9d1348e9d54a284f91685fbad4e98646768bb935206a211426a289a06b2ad158dacc178188a08b292c8ea45456d49b6e407e4240b796132e463d2492e0a05e06158031b5920918481455f44914b555a9d2748b522b40636b903f223a90e9f40a2a9e2746091d4b2fb55a11958294502c282302d48ef453a9f40a018149d616f214fadaad1b51045091cc221abe1f422124b149181454a956a740a2a958220d1e814553c642292ca41a0c8ae4ca93b07a111b02920b5c9fd3ed4897298536848357c499045e12591ec0a89661ae8507ed44da1dac84822731e8bc357c540a16087b41a0643fbed2c83fbc337a2829498840acbed9d05c29232c814ac1b058360b096056308d49964b27406f574918143adf6e2af23480d6a1be476d9035674c3620a85668e35874f469518896a710d86f920a3948a5b36fb0cdb318da746d156362d7159a39ae3191e16a4ed06942d2a30a24fca4b696c457c5906d1c0623835667a9d1669d034a29d3d7b3b810b673412e8b60d034ecf422423e2287d520d1581a518347c5622408290a811f4aa114096c7d518a9348c5e291935)
(br 92
closed0_3
(br 98
closed0_4
(br 160
(k 9 18 0x6476050af91785f96dafc66320f646295304c881b070a23633090c87b781ec8c6caedf6f3a274a44951a752608c345228c32290fe8ff51429209e6dead2e8de3d0c919584836454e8569cc1ca4641713f4073b11c8a9882ab6580d9dd353faf6049054414d5dbccc3d1c11ce91c2ad6b2cda472b425741984948853c0d4b8cc158385c1a820672cd251568d293568ac1ca42c0136a2b936d1f13a2e46dbeb45b19a395aa61f0322d8175acb1b19b787d447719ae45108f265d1b4e80929178c9ea16df1206caedf0e060eddc4f048d94c15bd9441449e53775187f427e9746c0dbf0c1d8d23be96f6c8169170e187c07a9824773a2e94c320f13ca60eddc0e52ae498fa38661087452ee2badb301c1617088df28b480c6f4d238b38717003c30a86c32de1f00f41d586406de06acf0d44c35d03bb799e5a78e94ebb854375a1206806e186dbca25d8302c2fb2885cba2f693d0150b0d0575c420c93c5c6f0dab5866b5d113b082152ec381bdf3cd7edef617d9441403c8e6b0bedb236deb3618227b5aa241b870905586b34f03fd01b78df86155123a9)
closed0_5)))))
(br 148
closed0_6
(br 100
closed0_7
(br 88
closed0_8
(br 108
(br 170
(k 9 19 0x3e808023fca18fa0cc0442317f52836d8cbce6361200838171b1c9e803331a8f4b61fe87ad527f5f50c3d198523339034660cd2c7a0d395dc28fe5b1e8fa3f24dd908527f1e9885d4839c246c62390306c1760904f40e310b8107a2f3903896190963987178b47a17972a0ff4d65d89d0e8103148f40680a04921219002663f09c1a0707e5fc7a490047a62810b3041a756e83f281249c406c0dfc129b73361e8344e7d034a13d078015c89aca1687c08b697852f849f42f3981ea40d2a0241e070107e4620485ccfb18d481c80d1fe6b3d5486a0f02950b151ac1a7d03d7d06bf80e2a310021a3d188e7543d07a416f0918c0818ef15238c4311ac54f4850a8c47a820a40f399adde6d2d01c0a485807239042c0780a1c7f0e8c77424848047b020736058748607957702e693d0689c66034e42e653081a6109fabb170cc08621971049b15dc095ce286160936302711987821c3a6cee172a223884281c2cfb2a0b57216e259870ee161fda3)
(br 150
(k 8 14 0x1f41ce883c6a5509ca403e5a0858122923958161902ee412220591d4c0a955a20912df432ce2ba98028782ee406858bf41a8e59c9ca6e3760bd9659075d8220701c4e0d08a08bc2c0b158c8da37028da5910a7816112d8c878150b1580c4e130227867398583e5c08948c40e0d1c21643274710a6f9799f5fc29218190b073241d351101e7f139f504662f05cf00e6a1ff2ccd4c3f93c321a4305c440b02d9ca60eee1595)
(br 160
closed0_9
closed0_10)))
closed0_11))))))))

private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000000010400008004040000000000000000000000001, 0x100000001455d5548000000000000000000000000000) :=
(br 84
(br 170
(k 4 10 0x5cea9e4da6a9395fbeb34af08f2b357)
(br 150
(k 5 11 0x38846f3e4f94d2a67b3255c5021d1345222cf87412f227ae52a7f20814264ecb)
(br 82
(k 8 16 0x2e6303fc0e8095a2e690f09e0a324ab3431278fc640553ab59a0ff1b4df7e0cab5b21fc9bc3fa5a0095a19633345cdf663cb3845028881a0537b35fe0478844d39a6d378052d6285c227e7918cde1b95a2e1e07f859c20fe83d260583d5aa7010743456809f8980527d8c220dcd379b426a5bc879098452c0a7e1b8b4dacd3c8344f969fc78c82d796711e0212cfd32cf032ad1f80c78f2ce5ab30901fe193985c191133c0cd86f05599e47e9f53)
(br 156
(k 6 12 0x1667913e163f0fe0a41aa51a9ff30240a811fe4acb25592cf255049fa2840dca28ba492b02ba96eaf5885c17b35486d60d785d666ff50f01)
(br 192
(k 9 21 0x3ca36bc2265338555fd79fe5ea37d981a2781014aa5ff097b27102e3fc9bf842c2212c1fe3f2a8c8dea5057c7626508c6a28408ca29955e271955e065144e65578fe4e3c238df99c67328bfe1109a8a69339fc684b359a4646eaf46ab7d4b46509ef2811fcb7c578dd67c2de6746836e2c085db37e34e68fe59a0d9a1d1bc7a54af36bdd8a4b37afcfccd0ffdce173684582ad81f50f0e61583c6a4c0a77814640739b38320566832a7f55687ba8021824f35e78acea029946b940d7a8deb366abedd32e5052708802cd0cc083204704e6af02808272d5785b1beae33f09c0fb729041d40514fde4089e465be6772892270a795161166c6819eb7aacd1adf1e0663c6267058ea7f66802cd8f4086974794088d618f410739006abd145afe6b1145a72e22781439410320a20c68363f3401c05c59ab90191c80b8bf904ce66c79f829268881c010386bbc5d1f81c1afe0681c721325c787282f2539ac0b411488207ec784f3c9c804267e20ae80b296685aaf6684fd40217ecf2015d1103b6cf80b278349cd6249483cea05aacd6790f232ad418ddbf1f8a22a9c22672a83cfca70e9741a4f2b3bc228a4c7ca01271f9740e8f1344e37970531ab91140406f89f81c0b0681de42683532f25da72bdd4e50081cea0d8f4f1cf7236c796672c79c7148222abc1e4b3f493909)
(k 8 17 0xf27500e110c9c2e2f20899c8b02054f0a4ba1906845fc0681c3cce0b19a0a4b3382d526e334141a32ad8f2bc4f2a78d14ea609829e57bf82938752292c32f2038663cc425808b26f599fe3c07fe024e4f539848207790d2110d02966be59b78787e009380e790080ff07f5260a3888a78713cecbf8c92a212e90406c78881c0a62139e5bece72459746ecd109043e9c804ab168dc52fe4e004359a2205f2957f6699a014f1b828008e54e979a00aa5c46f820c80239111c532cd07ed2a1a478e414c485043e2690f0c9720a0f3e394520b338dcf227395b0af7947acc1fb54a795e25c0b4f2cb8bc96d1eb32bd9e6700acd2e728053c60a65156c9caf0d3909))))))
(br 184
(k 8 13 0x7e070b4e2220f0eaf405088741e1f9943acee1b9016bd21845c2e31acd33481510220533dbcfe597a815301d7a9f24d5c222f80ff0cb88160f02c1e0a0729c1e238e059c432de02116f4572d13ab63471265862ff83d940f1d6700e9e8165af40503cf82e2a05c3d7ba6a76609fa8a852059a1e20446f44322af54c05105142772904b4291fa9af67ca21f814e2671bcce710117f63f338ca1738809ff45ae3114d6052715a9)
(br 164
(k 9 20 0x1d44c45069b53c4bef3f8450e9acea96f222e08e6669c46c126716cc6cdad0340205b308a035e721655205008353b2e26415fc07e4fe0145ef19a370504a77067c25b18741798c6c163298cbe961cc160ae2258fd1f1a05a2837cf5e258745a279d43270b382d98452680b6909028114bfb36e3604a3c4b17e9680802c0ff05c1049ac9e0204c7e7d78e62b229ad5e35abe3ecce53b361c41416348611b5f1bd8caa03fc5c13f661133eda824aa1771017360266ee4e4390085ec10acbe61c5051328a1d090920d0bcd985a636bc11a26360a679d274ceb24f97c2d228099c8b15abc8a7366068248a01ac6af3799cba71050497c6c03522a59b555a9d0023609738e416b30bd780682824be3752a2059f48509098144db88260baf598a9e49d0580abbb3016bd468c179caac018b358dc54a2875453a115c48509cf84906cf85fb566b0b68a0d5197037856a9d5943a2b4eb489d45a3bd)
(k 9 19 0x5e8a95f6b7610370b09e282e2183914137a5e90e94e23606ef5e4c503c937a0211499289a434121a594360e29c4474037b1a0786538868581fb26a186e0fd82b382922b292496150382a0a033b68b455f90d4a06afc92050a8864531acb283c04016186c6f0567a9155aa51058112bae5320515810222ff827cc93bf2c812924999d04591dbdad01601f2c3f088255c17fcaf4a6539df388a86906811bb1fae87cf839388080eab1b82c547e863f9240695c030a00ae99f2c3b7b36469d26208c081a450123cde0666d6ea5f574a04a20a2a51b3e51c3195ce05009c4e6cc8d339c41222826f56e54826224504a8816743c84c138a8d044f37a5ea19c35a0c4933e0540ce86f370480a29b102e0e2904b28e6ce8c38f294d6e0349a0507b3ac84502dbd481d24a992f7a05b301a17af408156618ef201af00271bbb3bd3905c3a2c8273a224e84a881fb73b9408d4bcaf4b33c9bd5a67c519f2048693492b22f4da9b118101a45790e2790d0d822028dbd36c69009e5942e038dd8417a51e5c6bc37c7d981ae520976598fad18a0302725983c4305aa5649d01a1d1b1c84c16b2225b004254447ae9b4523caf41f618cc28a1d3880e82a3465a2fd))))

private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000000010400008004010000000000000000000000001, 0x100000001455d5548040000400000000000000000000) :=
(br 178
(k 8 15 0x46370462685569381c7e6d4d996293c89c2a06a0dce0f34838262241b9d6232229c57a039c4548ead210458338de9125b5e952894d53115646d2280c7e270c964e22a462980d130c90eaf2111819c2e20993ab410c9ab59a23470137a150897a532323d49d89209118a6bd9b3c8e2112daf68c8e0782a9a65788b48f5203884092323852232c8886b38018ca7651c1a594b3415072b552150d311b)
(br 162
(k 9 22 0x2a55e37928078392a1d52af1b08410d59740d9a43c33260f7a21a0400c3b0b564292dcaba0e379b08d5d06af5ced525838133eef9bdc793322e84d5e1d0ca5d0a20b041ac95528b03f263c2609cdae88b8118936c9458e8d7df560e14a4a6b1b3f81f5205cfe0f0254d784a6b2e8251d578b81ae36a12ab407a94680e0d0140721c3ed52f02a91b57c7837d0e360e1e3242175821e6b7381c961ac3a0e3b25b9c6d5e6e439645ad580d5a2040d1a7156908e80aaf0e9ba9bd842c910236b3388b3c71bee1811b21c5b921e0eda0cb94137b0189401f0a42b5538e88d0f4c85dac974ca34069e778dd7a320ea212a34b225b546aa3494e29b051b33abcfc26c1dcb1b4d2ad5e35abdfea45d5b0421d609ad34749c6655f52a67382517dbd94d7a9b368254d936d69a73abc6f7ba91b8f0fdf4548adc40f15b090c1bc3c7e711b54a987b03299565d0dd2f3631c0cb2177b368dc780eb09c664da377d09466d48c1646d8267549f8074680e0d108d87aa4068fc273651034f0fc0e01ced169e1319111bf1e9b0741d5d23cdc221343c22450e90bd8438dc0844f6da4288c26128e84434a31b89481014230af66d5110a9b12b89bcce8746b258ea93f1f2b4461288fd6a8e83455095c48c13f6e2612a8e89fb5dcb1b07ec212f80c051b0681d05ad26c699c05089b68c128b8bd6e4b11be80a0d098fc2daf66439c5cbfb68b268991836d5fed6c1231f845eea40fc150ad6bd0880a1a55b043fd152d6fa46321acfc1aa301a370ea0b045e5b053e8a913231f27)
(br 170
(k 9 20 0x767147b2c6b052d6f61101a1d088bee24b323ecde028ea1f53a72e478744501864db32c8a050612115b23d523b01814af32c3c3a0e04e9846941198a4c110288da72e2a4c4222704816940fe83f6b71a03e5cb63a8c533563db0596ef190432e6b08a791e751493dde1103792342e2f0e86fa90701a0fd1381cd6111ac4e11c1188999683348c827e8e8c42a6041c4e29015a41a31e503f2a9894f074328783fa473b0b61e3781be28d65231061f91daa483893890848261d04c1a191100d06120249e1d0989c440a7609c2422430988a111923db0241e412db043f4288eac1ff78c8ea0607e4429e35bbcb662048622923db7925c426f13814e23113f629993a8b699608749e6b797d1b1023fe8789d26433c47b13c6aa58eb31db080f0881564ca6daa51c3596c527d1f8c5e5c46cf13fc8f8253bd12a70e81e133b21071743a2500e9e0f098284407852f87e4313cbe84d715991c0fc87d067d5f090321311108262e8c3965d1a4a0363832a301a25233888502e544d490289872a4252362c684881250841a89a9438314b88d124b1a030704f1a2173a040946d1889960343a62232a44a420e10a9d461d0908bc821255481a625188825139d44cca11231e5f4116a48d46850e8480bed84d203024225b6f2ce584c9186d4c08d84a27034422222918fde80e00f9bf3884fd211883824bf1a5ec3a3c0c45f6a9070488e760489dc41dc0aa46f92aa41c6217fc4724498c41c1281bd1bad)
(br 106
(k 8 18 0x2378536b34734c4486fc5168f0217e807d309121470d9bcb23b810bc8d4759b880fd6a9fa9aa44a0ea0c6f2c87bc553548941ce70c8fc78a38396c120c58e4a7b118b0368d470753daff7a47e1ec1526364a4691b0e1b0484207fbc4364b46e21023a4107228640aab231ec0d2db6c224a7623803fc4f3a828c715c4298b3a57c764a03814fe09a39b7907117b1cfc141deda2c4402d989425790093f8455fe6f1b71a311c0579a9119380b501cbb06431b7b3b1fac9284a8e8d0760a232703b07048149446f209c96a63d9a11994a61d518436e0cacba949952a36f89c9084f20d2517c8a2128c440d2327bd)
(br 108
(k 6 12 0x270156c65c74224e2605c5aa92a79c1462678f26c24098b9948e8f439d87fb048ec111b824764f0253)
(k 9 22 0x11078b86b3485c1fbfe24083c123b1fec1d84736264e8e12c0e4249188346589d0206918ba11974d61197935520c075506a0694af39e4c8a1191136f44996db37d1c766f1909c3ad7823210681e0c4f1e2ab6c641fdd891e131a1b7e2eb2320d62af91d81ad74461edb488984432de07e50607e4aa1127c8b1472d36f1635e41747f957c085d231e270421d83898251c07188613b2e8bf9408389b78238764c0b1e6d04c6a24211042e25071046211c4a2d55174bf96589a348d170714c7825e46f488cd18de6511e4229ef608465d0520cc417409154a473b013234293814627508e9de6a44b84e0536250242fd126e76f5fe2803a35d574ab21251d07526bf08e34d23baf29c05238941c108282b0148c8452bf9af036f5ba40f9613288dbc8e694685c051034e460181d262e42291d01fa1d0979010c68e895e5926f89530231d088149c62752fc1e47088c906e7108486b29db61123bcd4a4218babc9d8225502c481e11098268c29de4795384c9c8d0a3c828c6a4258130ca9c8de51242208943a522bc8c246d3f53712c42e049a4b48e27c81757c9d65a4713e476f22a85c320f44b882e00e0dbc1d4483b36e227c91d4c09829c5d64944afea59cc12042402c09d5820d1880d03b085c06d2aa878109d835844e235f84813230392e463d320ec485d1189e3c131a0458235874252289469383d4ef236902b51893474222a89b5e1064d1346b099c74531e20ce276913384d184aaf5a8c50bfd5f06026af07abef158e4a4385caa8de36121efc032bedc6ce0943fd1fa3ed12e200f14e289915359))))))

private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000040010400008004001000000000000000000000001, 0x100000001455d5548050000000000000000000000000) :=
(br 88
(k 8 16 0x8a1103afce55f80d0e2e0b44a030065d44a629a596c143723edb60f12814a6228f9820b07c1e4529808221a0283b1853db553b0dc02250f96e0632914924fd364370246e3fb008bed927702038eca6a52d9886e1f00802961101e6317d89cd6af0052c132e05a035793a35ee6fe90fd282fb530b4ca375b5f255a62703cbfa459d4e665028fb3932951b9ca9506a880457a58440280d448f4587fbf8329149c0612b633914de03a539)
(br 156
(k 7 16 0x6ee6433183b338c62f1b88c146c31bd8fc7c3d5e1b84a9e130961e5b43094b616af171748203d0a4b052096d5ef602cf856a043cea0aaf010149407128dc032a40a7c240c00ee2236f01c6f1a69052080a4a4088c0212ca388ddc62d918c402af45)
(br 166
(k 8 18 0x8c777e1148c6c11df8422f2a98c1a06bd9d83703db8975587ecbaf636010325c429752e2f6e08efc22918dbd8c2b93996c1d81694b6d540bd8ce2f1b204ea450103017c28d6c87f2012d1fd8e407a146dc21841442f1dfbd804084176e4a3738c36f6012d06d6a23edb6aa0ba4642db06b1902050143ff779265ee40d6388dc70fda05ec0fdb1c040c06aac5c468b1ed740d079bb2c380d1b88c4b1baefb8940b0cbc70e372d0084b0cb04048243118967f5d235ac6bab1e782ab2e9bbd8fe230ddad97721ff09a324f15e3f95a89fe7b9542f43b1abc57fb89fef61d808d8187b372786407c86494025a3931c3fb408460db93381ff5799d02f6011f6f0861f56928214300a142fb10d5b02f67bdcac90e17f28522fb83725fbb1c18c3d0bef0e3606599f)
(br 160
(k 7 14 0x9bcd965d08835a14baf6fe5110455b49dda838210500d3cdcab0ca2c9a2ded9190e033d88a118b5bc6e872680d546908d6d9443929c88a37348ab651b91da84845e305c0a17d8e413232559007b20d6f697d34aa9445b56f438434ba68148aad5901)
(br 106
(k 8 15 0x3050a3f038298463214821ff578360ffb1d5f7212e1442b7a1ce2820dd57b05e179bf4118b5ab0938264b288a21e8500de80d118892c0f2a0021ff81c141a497b12af5d4730aa25f145b896d6a00473162f0d84a392ab6ce21cc59d8e21c939bfc6947f0b7b6493ed2876230ffb6232497fd1671031fd3d56c68a3888c8627348dc1bb79a4595d4b1c46e119541667a52d80463058048f9b5090d6757f4b9cd6a0eca07fc311fb785527f10de2763339d81ff18c032a079cd444a09939d22307cb88422701c07b901dd5fc755ccb8ffc1317fc3fd397426c275694d)
(br 92
(k 7 14 0xce050ff22fb168430d0b9c65baa53986bc01e5a4d228db8d0c493fd387edec993cc12232d5f8f699068244614664ef549953f1928038246d321184732af5125bd16a06f19281112c850a16af172685a6100b29322fa944a5b578222361e343174e28d1da29382fcb55fcb61b35487b20ffad5d3229fabcaf0fc472e3ed29de578465cbd2e9456cd9a59925114a21ff39)
(br 90
(k 9 17 0x1f88b9c4c8bc03b2c763004ed7a0a25f90225a32160c98c4f973a280c26954022f75b1ec80bd9019dabc9c17328b61c08f4d8c7608dd6c62f80e0991b192ec99dbc433299dc42e88d0e170b419954fabd3431b79c514fc730588ae1388790d5ea200b5f2588cca5a1baf7795e0b7304fdabcaa2e22abd75167e2311271cd5e089393e1342962e71569e6fd1b749f8040dfc2d02cfe268052cfc2212c0a110b579d611433cc3f4b2088c2209452702409ee52a870fd9f8040c31abe646aaf42fb77846649c94e57797a9516894128a4310416994a87abc06a32e168d9169f8883c2aa34eb78b6dc7658c4501c580feba57de208d7f64375e09d17c2d901b38728bec940911f6c6556d8092a9325bb2037492939d845d883d461c1ba2cb436030634501eca1c94cede0898c1eaf0180d282e11824579142495444504cfa430247f2e5d9915e450902a8938091fb98bc0c43819c405044128aaf31ce23b03279f5b)
(br 112
(k 7 14 0x11812e7118bfabfca17017a531f0f180c021685a617591814c77e228b40d1b9145b6fd8284a015f8d14a0332afc5a0212bacbabe0186501afabe48c6c03288dd4ad55e84d5509fb1a00b54621182b28e52d5ea357fa40488c8a4ed3115a60315fed5c7011b6f)
(br 86
(k 7 15 0x5cfc1a310488c0224994c68b1cc5e975a9a76207ca2cdec213c14ef5c99feb52d8c7aaf6255eba86330b1c7f65a06308aa5b171b83730939bc5fdb2af8c42c09029fc23208344249112d8225b3139a29b65f009157e5b43)
(br 94
(k 9 18 0xc14287fa1b9bec052f88c053fb98688a4f1f8efbc1bec3c02bfc2aac3756e08963f5d125ac6b1f9040e0bec463f5d0689842016a81ae70fd2614643dc5f6766505bd52342805c40111b181ff3287f671670ca5b41178aa92be034047f0e12f6250450a3706826461186e236f0b89651038d897c6023f9894a0098ed91f9b3ee2fb0dcc2de36069878ce2cf2a04dac0288426a76b3f92e148a25814478200b7e451fb892d3c1d969154e3f9790a9642a5f55ec610d92c464516c051193f61fbc716c051187edec4aa212e155697358b40411888022339a5ca93831071b8ba4619c1c6e23b93bc2318caa88221ba5a149c259bf5ce9701bd055388ec961fff707fe858710a1325d6a1223610465b3b4527022b15f3bc2322f183f6c60c4232f1692d8c7f612c3fb17d86103e4b7eec7273b1eec665871b9f)
(k 9 17 0x442585b0af93a1c0693a1c1b88c9d0e7e0155016b11dbc49d9c1e0be23e51df0b780d1f92c86be235f8de1b0f013d6871f48c693b08c76deaa4a0c9a402ad004dfa2585f0292c457a9e5297c04b6868505a552dde8bcb503834b60a36cb64e308daf858365b13f4433191962015f10e711b5fb4c02762d0f096f100afd0cf70f044fe5b12c0e2f0283d0a3616ce2e048260088c7ed68673021d93899cec5f9378b4072e83b1ff88d5a0a2d08bf8d3398b4dfa2578cb87a68172ea788d3e37012076311b9c44e10d81a079b9bc14ad1b985ee22cde5fd96f486d7c62167588c230dc2f84022ff9d5540739d6202088d20d5a87f4ba9e86ca34d8dc6a51a6c6a537969c40bc6cc22e0f38bc4de0a048127d1b1f67d568b23022fe5b310e2bd25b187125008b43c6cb88b444b6b516c7b230b4445c07a3ec0ff06f64632a83cb42d01a53b45)))))))))))

private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000000010400008004001000000000000000000000001, 0x100400001455d5548050000010000000000000000000) :=
(br 156
(k 8 17 0x73578feaf37052bcaf894c88af2185b70607c912796310efc7f62c85d6f2ca1abcf24122c09188a031b97e467e18c828a1203d84f26f08cc68eaf0255e6337819c4ec05134fc3f3c9cd5efe14a55057c5d35b8c8e0137b1ff93ebc8a3a914230c883af994701806f60af20712f91c849e0a1e459538dcf7a0bed2abd49010dc612291a2c124049fa208148fc4278288d8c470083c370511af97a8f448498967a3d34b27608cdc52413a4061ff4063fb3f00c8a020ffc5583f5ccb76b2dbc8269249f2a753ca581e2403bd711f0fe4d3c84c04620023fc687fd5e5937004768f1bae82fb116545ee22ac32fe41790507e794682a557a8f209183280c6d628a52008920608d7f25b7b099f)
(br 80
(k 9 18 0xcd1f9c8045d7e0f08307fac514b51dbc4921e652182c05358847e0fc30c6fc7d08452095f0384f00c7f61313c3fb01af9f8285205315105e633f11c063083f0d7c093ca5cb65f26814ecab149888fd1f9e462a23c8141102988ca4707af8d8f846110b14899424223f4508a12111187a256c1f03d068a171141f6258914c6ad02b29646c450b83c22c2012235b07c8622104fc520ff4508a17112cb080d512081fe030f034b2cb4a724a384c6c26681d4403fb62a51da0ce4cd311f5064658b9c390ba7dc677868a1189443390e4433e91e1afc392cb9cc59411248b28a0228813d296cdf90908b34e4623be52a02088046e7d4a9184a114c65b419384b28f81303ec133c8fa7c8cef3728839454f9e4043b1c80d5100878381de80f3591c241a0703ce65b01d344539b280ce44cb5988e65b01ce69a033f0a507985a6973903e4e021207c024e8b2304612076504a390701a27133c81f6460103bd568b52380c45393f057518607ca574c0661938064501194364705b390d8c54514aa03258d)
(br 168
(k 9 18 0x43e53c9384e0340e16c223244be4b430c4ad3b11878810925d9a88b6f121812fab51d27639009ba0c014b03220dfd2e464b9d88262b54b0ec1fd81f3b68b5a84916b14688b083e1b03084a8d8abd1a8b39718e309118392523edc6832708fb06a04244b23009681e22774a6d83c078c67cb24f4b12c62db588b4443f983628b4b22d6222c20428fb09168c4221cc896c02320620ff7f83634500d22d286c248d78834866ecd1751e37129f48b52ad4538f8bac28a250904e1a7f5391e433911230fe1f2373824220f914221a02008c941a881a023909810345d33fd2c4a62048443ea71896acd4b9fc357c51538550da0c0472a70d07650c59a32586768a04496253b22c62ca3e2e8dc961b0124b2de989514091fcdc9c4fcd390c41225965147295014912c3f93ab7340b37334220890c8c5290c46bf3c0fb19a953e8464305938952d443f8892c36d5044349232954c608c765aaf59d2a284f0a0688c6ead248783b0c6651b2d4507abde4040b218314f39002764f0e50c3482370717204391683ca204e8b897d7509c412ebabbd1e96112301f91088fbd1e6e31a1c3144876390d51071de96408881c0465a8804010cb4a975ac888c82a7070887de47d2a98227398c4f32091e47de9609c041a220fa1a27194448a4601799f03)
(br 108
(k 9 16 0x10c4a310036e251d8bfc0505c04959f0185b9c8bfa3f014fe480e4a1c84c3925510d52d01288941f32e2f83c5a0b8445bb66303ce607318028f1147d85fe0d67307b0822ca63019c81a06cacfdbbf80f390080c0b0183872010909c5a0300c053e220ed0672730325f022722e037fb712828250d348231a0884b2d2847e80689329c84815929f5b094be0aa2206b350d84e10fd86c45f02b0c3c5c0100aaa160097c0a3f4f872e507a04956405b183c730e5a028444a095883912888258d940127c140e0081ceca22692424134483fe951fd2b3e81b700ec21f81e54b64a06364f8045f0b9941c97d84ca1ebf1b00b1e954f91e9f1f8045acdc90152a0709d9a3fc96b7f00739108ec6c3bc942e7f4b068be39090300b180a2a9645a010289a763666adc82057f1100c4a8782c06028886b050380d3e0288dbbf80881d85868710c060f3b392f81496941447e4a12055bcf)
(br 86
(k 7 14 0x5abd7c8a059888345579184b450128a2d2923cb6fa608c84508a365b23b7ecfc977d0189c14070296cc47582da65ae111d842301b2acd7d446c8b433564f294325b2785b16b0d155e362648a13ed2f0a1205275139)
(br 90
(k 9 21 0xeb089bc11a88781a0f08b28aaa706af8ea897584607ab01b1886830049693966c4b32883c06896f5f0bd06193a91206088bb18030902b2ad9e26f1d8167788f3e0c1390c9a8134888b8230484c9c7e0f05c760f0cd89724d6f5f03d121f0460327b91342e01b4c2ec20f1304f41ec80cfc6794407b20bc17b2de4fd67533c514bb3d148326b6c5e640bed81a1197813aceab6c65788d0217651b0a246110fc1c2303b0c5e1187ca21a1443dbc17367943e510fcaf590704434e55cb3c8d8c6318c5d946c1101e6505235b8f01f3f148dca8b6953580c3e1188a234184a9f94972dc4832e6209ca992d80d454e1d54f2e5b4cae879560fb7900c01a8d585145818b944a2c0cc356de0c3122fef459253201477b2b34ca2c304275e0b45dc86cb7943e366bc37b196c2d5887ced1406a24e114c2030b422233bd9367ac640c98514061a43c2d2593ec51970156eac08f05149c1da28fbc8ab014462f08eae0d161c04ced5e460d1bd0e0b072fa188b05957650e795905e553b364863b61968896116a64f2b2871700c8a232ed382ffb496586eb65a5)
(k 9 20 0xbfbdea27b0af4f5140ba82e09eef61379343c86472280d0605e5cb60341f4b0d445d1f3f0963f21408345207a0c0e3789c8619ef0456c1b1e130c6a526a0cca4e070684c229384e0803f242c12753a283de40680622b184e8e2cd7c48fad65b97264049496d140a43ef0f209ef4baac86130d65b09d590dde03813e878862193427a555a295e43992ac86f3049e4061f82a2464081b6510836eb4704fb23a8d28386b8f10a0c8a09a89196ce30531044aa836d914450bb1d624187b19062331c5e942ab7b1d628e1c2deb12ca39342363d2d784e0489d6c9e2ffd666f13e45a6148e981e0b22abc0320c8a030f5a98ed9018bb180f57f98ed91715fe0607acd28d85b2789d662ff16fa70ce1018037509b1a3a88610906a3c628109c7907d8c50203a8818c69767a68147cecaf0592400d0a970593c14267e3103c2ff0d5106c222fea2c1a3e0594b0a0a2375e032d2903213184bc0f01e481e46a21f0f61f27078a48e2d249d8613242c060f51eb095f)))))))

private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000000010400008004000010000000000000000000001, 0x100000001455d5548051000000000000000000000000) :=
(br 84
(k 9 19 0x10e1fc80d44408c98cbe278b1f3940661d447d3289393782903809918a6555ea21f4ca465f029388b11848140f02259b8fd1ab4d33689c6378c08c6b1409cab4f6ce09c1fb4d9360e4d869c9176e13673cacf6581c1f513681e5d03c08da51373dd190f5b1e1c89c5dcb478da9b2be3ca3473e23c168fe4db6e289ca261c9b6f0a39604c79b4251cb14da8ff00f2a094d89936ea0963cb4090391e1262cbfd89368fc0d1ab55c270143b3905c061fc82ffb84ff2b7169d9383a9d9381472578f06e730336023684c23162d90fd331826be1b52c0a208141c52376f1f0dd0627ca80ed38102c967f4900f90f3a819b76f0520d5e7345010dfb6f3490edfd11e45208173c022633c0eda9b0eca4025391ba8f64f36a0411a4d16468d5aaea6439ea139c8eb9e510104bb7558041451118fcd)
(br 90
(br 76
(k 7 11 0xf11c46f262044f1637034a8b1a5479fc4183e94feca184ea6f2703861568881c01750d0300604d8a2dc407e9844eba459ba4de8e2e7589b27507b28c263ba818dc54610549c031381e6e070512e124b02a490e71c5a3)
(br 162
(k 8 19 0x6a20be4a21a095b4071e5ab51c98649576035108b6a5b1bda74a4e17a9c22c1044265b415d1c54aca2956ac532a88c13feb4c060a110d1f1c21ff54a8a4e62832f3052d6984e4aa28b5c4712b4ad94c52e944fea51693695451598eaf75030112e5b450732d0f13abc8a1f05258161f2d89c02ca16a1c0cdc0b068644ad30ca4a3e068098a2b5d984a2060e79a2cba6d1e26e8b2e873450881db4021ff1160d17c85d1b8edbd0f7606258f)
(k 9 22 0x41092fe412dcf8018dc34933ee500caf8f7a6d1282104d1a94c615fe2d51ec928342112a0414651681a882127a288a82458846e05492d8834501b6e0649034123789bd128124aad4b74624c26dabd4a8440e03251fcea25050137a5da54144aba4283cae7509f62f451260714b6a8d2a4a820882495250d51224da28dea544b02cd20cb5030287f2dafa0db607f7b20febd694191b80dbd1408a280cf522d18a5018492b0825228c76a5780e94240a5b7527184d205ad84a03a500c0934a8b352c250503b28f8fea52544607f6caa7d5fde081fd8703d0e711d9683e19112153e454a86411289b6ca2bc98325ae21a168458b3ea883e13c73a818450194460a28351f6fe2286406b1b503d2283168dd634ade4a82d76093cc56039f490100c0d0280dfc0b0283e9403c5ad06445c3d688a1b9b5268c17fcc2c62d40827fd8d5f77461931ef40c4dcba94815b076c60f944f5b50ffabe8c9c110c49e9717da04204240e452ba6e1e24ad019e151458bd87129b7a85a194d91851111186939280a158883cb60efb81649f40f129b13928021b81c0c4b7a128dc30928de944e7f0d6f8f)))
(br 152
(k 2 3 0x5a34ef9)
(br 150
(k 9 17 0x283c8a468bd30c76b8e00e251e25291ccce6e67a4cb5c722938c6b12289609139164c277183114ab469ba0d16338472a7d45e3b284e7083c1c2529114dc25659101e5b1782ed4b5e7398560ffc1f6a12f39cc1c7304805b5c756895ad00fa76a1e6e2a16d5e45030b5f11da283cc21230ec26567d3184135a2d71d5a5a1e2b58d18f1d142ffd63a6ad0f0248d07f50f765b873e018dc9619349a6c3318ca0f6187c03128248a43261b89c147d0495eea250791da96a07f2f774c68460942417261fd2ce9b9832035883c3b379651a1fb508a03230940726019157e5c13088030908e3adc88ca49cbba4234504c0e093a8183e193480c160c3164e34be3b23d1a14824428f251fc9f0eb54409b1ab45f408849332838f66d409188a523d8bf7124a2b564da6f07f51a872d57)
(br 156
(k 8 16 0x2da6f0b9c4cf0b99f6a7f91cc54e74880791371140a0f34b096a5a80a7d86e208d14694487c760b07a6308140922b7f40e8f8540a0e2bc1c12295e80512ea066380773738a815210388c210f88f155c054741d4e1cce2456d028e65b570a864847307e0d36198f01c8f23c17b39ce796059637a827173e2494038bfe06224b24aae016057b251263b877a818dc541501ad)
(k 9 20 0x852c1da2c240a24c0a4288e781fbbdc727116a587748060529c0677a70200c1e19e9116710bfed4e6e90c81303078640fc387cb22c0b049b4ea7d0faea3140a2eac6907ad53f4c33cef642587f38ed9872cb090e32030930e96615020302e98ff24e4a9b5c20f711f00cda61388953aaf44e9107ec0c1e19e98d510510f01c641a3e01f8b0e0455e0f34b0926c606a05940a3f6a2f81c5363e0f0b82e4e14fa5fc7730beb67d028f663c9dac683e158c743a7e44562b88fc98420705061d38d63b857e945406506f69b7ab0c0626c2b9603871fd83e5159006d9e9890195fef49380633fa5443e0f89ca2ba8b13627e939c062a513b01fd2c923c78f05946b898c2f263129c8cbe2c8da3e87389d80e36af502120d7a812891488ce23fcc6a1d1e538157153a05b5328959c5570699b853a83bf574968178449c27759b0324d16650384281075ea012d4a83a6b3f99c9cf72c868880e092f8b4093b4085384af584fa2df5204febd16809167322c76bd0775031503c5a22c76c22df500cf8a51d8bfc030792c2d11e90c27507807caff45f078ae2b97a634151d37a75270180806370620ee78bed924a0140c7a885f25108965a310091a714086fec9b141d0107f4b4455c8d338045d4581958566917864018082a034a89d12110d128fe0b018952a0e2e2b84f1a6700b88031289e3c2c9680c04ce7603fe8f1564a541603371ea5a957b81eb2278105ad))))))

private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000000010400008005000000000000000000000000001, 0x140000001455d5548051010000000000000000000000) :=
(br 168
(k 8 17 0x4584b03261a6525849868c838811283a2c5c008bf44a009549d642146a3d9689138021283c84c62e1d02fd1290804271c8058c938d590243a41668b225556903caacd6509c420bb94d23acd491961e730c8ae2e590d11054069284a2e95390e812b93b0929f570133812010e8843b11270722ec799ca6124b66872490349c064cac0093a540e2500b812780444ea1a0345c0e2501da4b50c05fe390f3ab3cba025183a378f2d12922054c4a537f4aa4289138e8153052e03021a2232c4a81151c82a5d159d4ab33dd422430d010868115034ea02894f29838110d248273f924051e7d0340e59c72d9f03)
(br 133
(k 9 21 0x1a690d24ec60692801270382a8f250e64e190581c4a5a0e894841d469482b09b49651a8208505bd8a8c433028d0d8b02af69b2389c4d8189c8f8aa3448090081832571602b021a391a516192125134326915d4702254f80d0f0e5a44a5917c86fd3382dc3165a764f9929b15c4ecf0291122d2152ba2d2608e3978966055cac243498c041225130421243610044da0b0413fc55361d01814f8791669092011d48c0894a33f8827f814f87c282617c899214f87902563213834bb0ea8d1227076e6063c0085503368f5ca7c07dc4a7ae8ae070683601004a5463083d8c01692144a0eb08021e2796c8e25572126d2e310c8e4ae010d810953603059011282c32aa26d7602b71281938720996edc4a0093c3423aaba58e3c06c04860b2a816558127670010cddc0aba8cb46b006044a0081d8c016909e34009328f35dd802b302272125c5d9b0c868a8b85ff0bfcf5475f8e40104836ec2fd10ad64b51a2489390692c382a448344e0c8e51a529f0b0aa391385456320f4f0108b975ec6c4e544a89c6c07c0a3c4e0206584ca0363c021e721c80564630e726348f0c8351a0640fb67e49028f6306a3abe680586404b42790492059b9f03a931aa0207172100ff0f630120fe133c6834252644a42954f1502107f51a564e329699c253291c3ce4172c87b1512a541a1f0a196142712108168d358481e3a0d61004068d805ed6e0281200bdb7c4a8d5d132bb0104894841a2aae4f8123907c684e15038758c53463183401318741b6e57cd71)
(br 76
(k 8 16 0x3dc62a1d03c6e650b8750a9638c54720a14c3f0c394190c7ba548e832b171b83c0ef191c1e7604d0a0041ff2bf7e3238384e3dd1e2c24051841e8e6509cb62e161d41e121718c0a048bc26073b0540e2fee07020642ff78abac44590b048b410b0bfe5f348fac63ec5818d2031ca180f9489d85b318c88b5f0b98c17814a81817f8191c726943204ecaa4e00f90f050051e091f8ec2fd030641e161f9ea0e0b8ddce07c82b0e561cb41c98d7e171901d5713f180d0e8383a83051cca80e059b0aa4e4d752b28cc7571c878c24aa683d0c58804fc0d2fec762aa30c6733f5ba8c2c05432d71)
(br 166
(k 9 18 0x2b09617c9755dca7e05f207e87414052082a2b8b2101226bb2602484ec4e3105f28b398ac16098828e678bc0c03428b9f9c817c858e43406ac8370f20818c25d2b3148e5939094b6891cafc2a8d818e728cec3c3f935825d0f29ab9922539058d689718e44a3376470ad960103f068b8d91c0d30c982a1f805ec8f8a1e658dc2d6439068649c16042b9f8ae09068581a575b8180a722caec822c8e42c730bac912a8d56b760dd82e8dbd8dc02b2390051c3c370085e762ecb201570bd84151c8ee945c0c160407e2e3b17b6c7f008ff244a178fc5f61e0a090493f9ccfc1a0c7bd2c2a2e13804ec0c0d85a7c0657470328b238585c063b399b2d13e75270e92e6b6d8757e274f85fa8d0078692c1736014f4bb949b9f04ce60105a37044b099c956c9314705cd)
(br 162
(k 8 17 0x5f6bb995c8c53d8282442048ff7d4c06808fd2a2506e731b00859682602812be0d61d050498c6d0e5b369514a0e6304808180f0eb841d4283c14077140af6620e0bb8a1d0589c14128b17c0a06039592c680b271aee42706807099f8341287b91940a0f8d2505d1b2a17562870f13809c8ab530482c2fd80b0704a980e091589e347332b239c3657178e426974322d7b010e85973208bcdc373e98295210d0f0421900ab8ec1a560e41716874143c2629958041ce11289d7e12e227ed964ba54dcba0d0940104dd95836010e73b0bfb80f4b80826ef140905c9ff012d0972087dda983fafe72c0336026a7772a0614d0aab068045d16298041abb5d058158782c1c121741c162d21995906c02048ba0336953981)
(k 9 22 0x5182d32951f936a301c680796039820fd2d882250b0830271188147e561ceecb206a61d44cab2581e2b171d9d54c4e090586e3f2189c560589b12ca85c167e431383a0d2b027551726894641412e201812c6c9806473888d057f20a9cac382c814124e162b9643209c52d00c068fc145a5c8dfbb53138182c8e2e238170383c0c4ae1c513e4ec11c8603530c838157414d540e2e09094ed66046c1da378466cd8c14d9ef7cac2149c6c0c275b96e0ff89c05fbb14ec14558783a384eb3028700b975963606432701774addfeec273185fe06472cc0968ba1543d5c8e1d4d80d4c15cdadc0d958876e4ee2023a804a992904420954cac1b035704b9602e3606431d50ae2cd012700beca69e7e7b139280402874a6e2579b227366420b040a373fa9841149ff34210145e6371535cabcae78819b23724334ac864e2e89e56c11382e04995901e505b3603ce65a03f217da7a140fb252caeee4394ac164abb89018e1612a90c09814b6e2560b5139e064e0841e8c9b728864e0f1fe6976064160f6084c14121ac153c054901013329b0120b272cdcf2c082b03e1c145de506ca83ef28141f9a264fc94b1958d3905d4480e1d6ea301c0527aea2c05718d05d67bf868a43f838ba0b6f9601c1403c14caaec37153950240727ed160710129bd828be4711c8d6533117aebf80d46f0962cf2b8d6432b9bec703012d15e553c0e634a64d0fc5fb05710a41a712d419b07e294f015052a09d2c2695b7cd9f))))))

private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000000010400008004000001000000000000000000001, 0x100011041455d5549051010410000000000000000000) :=
(br 150
(br 178
(k 7 13 0x3907a352a11aba7128a55e5120a1567b7f44bca55047d04c0efe1f414843cbea0918088c9748211bebc803ec36f6f2958d2908f0509a9c1347a68c5e4da891e4450b0c94cd846c91d965ea390a4fe7d951b4d67f9b37)
(br 86
(k 9 20 0xc572829148237b241d0db86e6bc4a1b88c7207128291881f64a0509e3aea05fc9f47c85c43625ef02610cbbbc8c6e24c7c4a1b289481d07541b07dbf2624450e81ce203c840ff0c41f143e90ea90a23b917226e58c41c22fe38b141dd52900e5d53bbc822901f6b989e1129c8d5032e4e55e36f212852f27524885448440b0783ec9592ef5114795b4290712903c284c1279897286e6c1f5fd4e0f94a88623083153a4d44461e3e0e01544de540a50a7d510b0e84c1307cdc140643f0a79169488851254d91622449c53626124e10abc72510d89f91c87236f2e536a6c7293a1cda791358f863c5a97c475e139e50e5a69a1ce21481c468927ea5794229958cb2436d7b17d0e2317db20ff007dbca561e4c791ba55b3e249a1c5f616309dca72aca2ce1633904f5e037bf5)
(br 92
(k 8 17 0x699ea0974d12b902847b09546fd3cb448ee2bcb94b117de26f797aa251e496d0de09e53680c9cc5711f00911aef28dd0e79114ea07d5e4e0710e3e436d611bce6690f510792303ae44dec3cae6bc4a0679b3c23ee6bcdbca5a0f83c126d1db88d8f2129c4f23e04c3e9665044a46e07911b4538fbc849c8c5d31880f2237d16276d2504a1b6d5ba24f2373915e578948c2226699347625097b81)
(br 80
(k 8 13 0x24d871c8b049e4236297d847903b7fec55e63254c521c75e44e2ff03d5e02d8962f72a865bd26269943ac62683e0f843a948dc4b0b4a46e111e43e2887d041c9fa1445d13bc9d89b3c93bbc93621203fac7129db78097502cfa26c672158dfa22af82b229c9229a17b10ea1d1f1142d948522a4c7522c49e5541b8d61295510f1625ab18e544b46c1101eaf2313134e62d090ac4fd02e0cc62d197b)
(k 9 17 0x51b88c1e07f897c8572934dec6026463727039c80e12c4e0b449d8dc84272312d7dec348582303b7ac43c5a89c9a036f788eac63e5c9f411b19a49d8e72a2027724212e264229273a80a3e189d50a7babc89d903e1f2c57a6864d211814d2e53d97ec9cda1358d560f0122611038c4c6da3ea20641e4d3b0b9741daf09d169b1f06d463cdf1720b0f8a7949cdf1da89bc18c7d12a29b870dfca9b8f392504642a743abc58aff43a3e026c43e652d49a030f92abcaf149b44a72a255805f5f080c244e13154ca0e1f8503e42050063e133d896324604c6c4d1f02838a72307d7c240b04894256cabd443e72c27a82b3b589c84d12944da362e904e44c3e18806211cbe8fb4e1f23144f62c5063f8aaf1d3c4765b0869ca77d090f790741e45318fe53a0838167d157d70a52017148a2507c22527203814fe6e27950a207025b215fad517e9dabc0f14ca816090121e0b0c954ec0507d783ede4e40ba889107afd78061fc85d0f620890c55093985d6a030c82dca0196a6901f5816451700d5e46a2c63605b9378a44e4ec0f900c28b64ecde736265014f6049c9bd363cb4234582302d8abf84a701c6f6a174946e1fe2048dc0e320244fb4991b1922191344a912d098d689417287c2104c224e7914fca754587cc6ba53a48483e27373901ccb0b8aa4d15918444c0715a0c64164782cdc07114160fe10260753c8c98ba2523097b81)))))
(br 86
(k 7 15 0x2593f205cb0a4833102a889c7c3fe4baa21918c1f759bc5a70bad36c5c400ffb17107d8bf6270cd383f13ec8e62b0fb6cdeb207ca2452f85d6bb26f16d88b10fec9c41fdb32b1b08795c87d848b194dc79c81f94a8d219213bc259ac9facba795f1888c1857c4d2d455f92a311345f0feb68e43cd2229a59407b4d7879cb6a80f2a1f89daa1fb03511b)
(br 80
(k 8 17 0x126e124f1c30e291fa659c76ef2679386117ec43c9bc22ff064ea65134231315464ca0b270eada42dc9f80f2fa2934636558a88ca4d07415b6029583c07c8649a595f1f05fe0f05fe320b32ad4b50799562a25a65946fc1183c03fc1f960536a8da9d8d85a399940b1584cca0f7926d8841090249c1a03b1c094fc84fe20383564754ab162d4478825c27899f227e8bfec422d8b1c4ff8b2be4fc7da6329222d0061ea5158bfc09758b7843ca29cd96c475013ca89798b8721d226d9d4dff708f90c3f1454aeb4523e4dec56989fe0636d8e3ee107f82bfc7c06d38770bad94098fb0b188f922cca099349fe16c3bc80cec70bac5b622298fc2c63b1b39)
(br 90
(k 9 20 0x130253dca13e45a0d5c83f6264241ab909f21fbe51b0a47c268ac364e3101b725b7501d1623a703caa2b18c32d91df083ec061f7906c0d8ba2cdfe5d608691b57cb8062cb3c063601c88495e1e458c95e8b2c8c2430db68f9f805058c812e545a54f2630c8f89a1f0620e4b048ec630b8ed0d56da6f4a80707edca9ef221a54f2d204cec646c790308a120d07ec06148347c9d443f728eb090685c6fb907ec6f2c834590fda55446cdf7a8fc4f93c5bfa68b1f8103f6265169a41e3b0c623348983efa0b07a250c4501fe1f0d98d447e326c88c8b19165b21f1ba708a6f32a88a2b9b11f91623631d81c38328b06aaca20f945120e04a244e2100c0f16114327e2e96458648b1082c225111456193a9876c26120be4a21a28a2c1c61158bc98968b158c20fb0187ca2f2139e406ba87ff72ba728f2a2af0f8f)
(k 9 18 0x25822452fa688c1091bacac2b044569aab41848be2b0b044162e134563f6f0b82c12268afdcbe1e4cb2c21228ec9a6913059961adb41fb0905c084b85f24e0f3b15c78231305a3f6ebc17759a4be3111df9d6af0b82c452fabd4e4307a682f6a5a15844492560e4ce7232f98cdb2becec64093c84281088172d2a02be803a189c4c65114229e6141848866ca78b43d341300e0b06a787a0da407048a45a75098447793c4b54039e44cde7d9503132456120d7fd600c86c65a0b21cfa418144c5a1e0389686450196dd465446cd32dc3cae8025b6dcfc2591fa298779211396f03ea368da4fd0744fd05914060ead6c409259443d3f23726358c26562839881436bd43c0487f3a615fe651b45c9c083a45050ea0e13f21b070f26814c7c4c50d883079cdd4366fa2c4e4c9318816943102f88c92649ae81316c635934320d1862c09f913538da2d6e7e4914a585155914e67e0a0fc52276d095f1f)))))

private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000000010400008004000000100000000000000000001, 0x100000001455d5549051011010000000000000000000) :=
(br 156
(k 9 17 0x2689a3993404b71f7b34c1d5ea247c120103c72f41e08a05e3b50f805212a8a4ac3b0797cdb054d134ea73097b1b03ce6092687c2a83d351a0846fc76a361ccc23e0f04818a8434d0c8ac2904ba86b1f96ed51a4d1d4b6451901e1d4d014ac090381f2e701fe5f0fbf1b7481e0371b98a88a3987a9c39a68e65b09a280c1611904162082d2d8e13e3369f8160193585ce790925c97092909fb89279d4820780c541c033b5712c6b2d83c8a3c81d1fa7ecf1ac6b0ea68a81d1f878540745818068b4dc709a0a6b0141c3a360e96e0e523e4a0730f04a7e234508bc6c302d785f0fbf1b7b01821976bc6c54910798600bc6c32a9e6bd7ed57b1b0131c4b1b062291b01e05038d92c183ca581c6c0722151f0940a170183d8a249e46c014978a3b11878d6735c84a683637e934161181496d55c570185fa1fa359)
(br 150
(k 9 16 0xd3014763e9e5054e3121036260d8f81cad51a068b1318e063e42460f89e0b0f87a341f2788446966e0f844a431c7c5a0f2d6451a060e489cc031481c172e108c422da9341e108c5e7840718c68070f8601e0907ccb9cc08a1c0619b546916e64de31524d369703ce6bd08c889a4da4e45078e3e2a995862d03c7d04b2a68172288c3cf35aa45ce5a322691482029343c4d911f09c92750a83107b1ac47cac6c4da680c0517f46c930e83d8e1b24c0a0ffa36d5078a0141c125673a08b933e2484f24604326311187d8c1f7329570ac1e29c8536514bbc8f2971789c7c0781e23c5970ed1601e3b66d61c11a265d6b1a44a0c112b9d813621d51a1223631b08a6b3a95d8ca4e49404a7d14a897f4f6789078e731f07e1f0c2a0fb149a39ad49a0747c3c2302baabf0cafb07957bd89cbe28874953409732d1b036730f0ace60306d34243eae1591407114ca25272b8f86ff309d4ae2d0902609169f5142261913959)
(br 162
(k 9 19 0x8a2d011144c014d0f83e07d7c02bf0983d351a09da81fd6395bd80ff1847c708b4043e3607ef44c615a8ac2b050fc68960109bd9756f9847c222d4825b0fdea7c4c288f804240ce40b78a4925994251635898640c410680a2b1d698b4ca5e89ce3190341222c871c0a3e074a07642230855ee4361780d7c07f8423f4580d5c1d048d836562600d16be04812c242fa22c56260f156260d0390a797e5703c5636336a294ae738d8c8061e2e1971c2ff08d5cb5190445645005214f0681a461e02844d6231909f91115848d8aa1441c14039043cd6420fc443abe3e9a1947c0fadad43c09d30cb98b66339822bd2d8c6862b1912e4212d8cae7edf328783f0f358076308b165c45bc526120d32d282f095b1f0bf6090241c450ca192693fc7fd0bfce1e51f3b04c3e0701c242e19b101a0945219c23e65631b05c3b02968bc2b0ae944c5b056db759301d94aec51f07c1e2d1b873910a0f3e824472e736989a0e88d2649e3abda80511a68d926b55b05c320484c84132307c0eb12b8286e946c8f8b49a1b01426a2a589afa6ced8b6cac60f8b62ce634940121aec4ec505a4e13deb981d0785c5af627a508a5ac762da807915345fb1b214575f029cc7c940f805b20087cc37ac5270454bc9994b63e99253959)
(br 144
(br 90
(k 9 17 0x3fd236a97315a6019d878123ea2ed4569702e9e0903cae4515a2ed52e7ebd2d5164bad58c2d0b5c762a29d84607108287bcf088a04764754d019f80e11047165d9e3e1623fb0f2c8728ade514ca0c8ac4517c26d9b6113b03c1be26c9167e3b031e3b32614835947c0324d6a8be1145260311f6224d828f9bcb2c74a0fedbe890c63e2d078437898f941f030be2cb856572ca5c04847642b932c812ca3f4a18cef35a8cbda8b16395cb2975a821248cafecfc5e1cd6a1900c3cfc0ec60a009e531a295c0fb018c7510f79093a55db15447cee1c3f5e87f0e0b09c7e057909c920bce65f93019f8f8019d87de4a56c2ba0c572e0781c161917828b291418af2678a681a07651f09a1e07f9066da6a4c7c02bab2b182ec507d0e43c98b45fec307cfa170c83d341f26b2d887d2b8c96478f08ca2fcb6d0ea2c51f01e512bbc8444e70d8a69d8d8a24b8786d360fed96c2d49b6e2c498f9345a5b0dd88d9a5610a5c36d8f8b6ca2287d86d3098785e1f61638d)
(k 9 18 0xab15b04846275069ce4d158482c118a442634b08824059f8296a76320782ee6431ce544e7793c657a45816e60c43c86274d1de19ce83618b40a4487422274d1143b0f5f8b40a323600a0b7341867a4c31b87114d34381201cc452750a56f2fa40c09ab01d0503846d44fb084253c26f0817fad45a1e36320c74c3f14f485bc80b7289f8406bb00c8fd0882c195b7910c3f5f0280a4e0583c0aca26814b46cbf61365cb65f844843620cafd6d83f24f3f0e89cfa0a09f6c205318d510140b7b3bc0b1b1ac1f908556da23cfb929c3ff068a4120c84c563102ba82de57a0c84f558d91fa018c80f0cf485bca887e2ff48fd1d842057b795c826470e628120b1b14e7506908a5e403e407c9351fb8a4ab6cfa311b518d571253649ad80a2904d2af4932693cb6bb04255931880ef73c6d4d8141e014fd36039480de57a0580a31108074a1d407263f188fec4ff795eb7d7fa13fc06bbcfe908b79138183cb201de8f25713914c21940cb70a0d60e213ebc89c060a079d80e0d14988628d01def4e38622904862912ba940507e4aa62c8a943c563a13f59420d14aeb219931440a318464c27d9ac52629a3601853365c8756c529541e03bd26e784d3f5e84f795ea9522bfd67f48aa0ea696c450f1b5f1f))
(k 7 15 0x968d179843b2b739cc0108446a741959cc5fa0b424c2651cc561f110c256730f8bf434044edce020224b91010f93904f20701d221f0d0303422398ac3fb61580c3f1601bed88cd7997f4822b0883401094902207133e82c5c05b98acae28c3824911581a163095e0ff85fa1a12f205a768a4905a67ca295eea1a57010128a651f59)))))

private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000000010400008004000100000000000000000000001, 0x100000001455d5549051011110000000000000000000) :=
(br 150
(k 9 21 0x1860be3e5132a2a055e2fd0455e07c6c22aa99425840985024c6ea228be691b0447d5c9422849683e094fa98092516be85f1d0481205118f95ea217c46090f8d8a9385a4588c56c507c8abe4a144141222a08511b698b4449e342895c078e1d0121306dcf1346b18ae3a364aaf2bc03578da35a6158ca4697790f0361ea62d426531b814d17aae8d07d1b6a04abc610b95d0e28856f461314081817ee28bd571bfd2c624d2d1542e4e36d32c43e16bdd5e7b138d83e4a535f01cae0ac6296078d2f44a12c6e63e90c625d3a86b17d04ea3121074fa07e3ca67d45328361f610a356310f539181d5388ec4516529104dd2c08ec46d8a0a40c4e69128f84caa0f87888815d24cbe5ac31148c248f04ad4094dabdcf1b408ba0e8fa9878b525328362528818511b4d61070244d5d06feb140c1d067c793997a93b134935022f526df7b812bd7d1681e381d8b26994fa1f52cca690322d9e695500681118db1469553e879288bc51f57910973fbc89c0d5e4b01e42072500d5f8e00e910292f140c154b6422923af8f08c0f0714a982437d1625211d18c811287838143aa1502a75d458480a4e0297cdc7c0196b5e13ed6ac6018dc3d2c0f03c26461f134dc143f91e4a4d0f0700e4b13c68fa3ee2abc6c371fbd510149a039348a298475e0a073f0603a24f2512284b791b9d4073a914947c288a43e2887c1c946f1a0445fa370ca0e292522c5e442d1948a891584494734d2f502155b2484891024e6631b46da826fe116f502af328f91a0508af43e135104c1109152739)
(br 156
(k 9 17 0x1e37ea2c2a03d3906456303d7c832187e441f610740ffe27ea474ebd0f065730bc8752a8a4128a07112424147854744539c880a3b2fa68172291814b50b955228603c1c470603d384d0ed3a0c26044fa0cdf868721c5a8e9369c899fe3791b21485e3216fc22a145f6438901cb63104d0d571e01d4e29af2dba90a21aae3cea8953e094ef2114b6360b468463faf5f81c0993d4e369a53b98a8be09aea2d8e06cba7345c985fb0aa3e041c0a57874ca038a403ad50642c17b6d0a9e4ec7c6b0c40fd35a787307a757252047e011b7024b5ee29be37af2f402451142f5e0c496c38b8e250c6372f8d894025740a368b12bc83183e284c4b028d4d0db188282496258b8d87c4a0bb1c55cc3fcaf4025e90f263100838f25f008483fcbd8045d0084c08ba01228dc3b4b5e84b1318a4c020f8e0f9e496440c2180cba99448a420c860f8f4ca2484538ac7af046436593f642290741e0421c84fe8a8101e0e45048a40d5ef21b41d25070957c4605228be05118ed1a25790e61fd9e52ef47c409e70db203091d30d80ebd0f8ebd0267f5d13f04992e96e49bd36e3a28087f3588c6c0080a3e231bc500a3e4a124043b7a00c02055d09824da2317ec4b02ea2fd)
(br 162
(k 9 18 0x228740d04d3814862f825340bf20748402261e5fa50230fa5c703f6513fe818c2b12fa94062f805629a3ea34165a4e08c4e4b008dcbe6901b8a430700ec2632b0307d186e7140c01d8444c6d22b178e84b156430d13dce28b8a5118049cbe04ad8bdcc114d21d2d5f85c3e4f6b7a29cac0a172193453a1413c76a3d9445598c1a090081e0ef65111e510f008bd28181e4d5a90c165a16e26510087cb6734b81ad6f604a7628160582826567d1b4790c01c1b1e510c205b72885c8f28e7898246c0c15995845f11d38551304a3c0e345f2b8078e0529c6c068480d4e430249c0a763e34ac54a2b0598a5d1588c245e15be8c20982d5db22d871b441a70230e576113b648a02b28f8864f8f08a4e0158aa28b612169c471b6a0faad4e13aad4eb6e633c4c1223019f4a73a80d5c2e22af93211d389c071a57c7a69282da284487761447d6a8f3984b02889acd5af5e85fb1b57a3e8f46b0a780e23108167d515e83f1e99432344f3ecc88d7b4e4a21b6493229aa4fd8e616c2228057a73b12a8ba3b5284804c9765554a56363f96c65a51ea4f4c8bc2402bb1a12825bd450297b0a3e4e0d8072ec246d1e4a018139)
(br 144
(br 82
(k 7 14 0x22d8a3e730288502c7af42c8bb52257a2940b1f5603e3c233eaac6d440c0f059a4bd19f31e0ea64173c111f9e47c0483f6791b01d1b4505a1e443f068263d1a368f81b3ea8cbb08f2069e075167e02c3eda5d07148f2960f99e395ea641c978a23a7)
(k 9 18 0x608242bd841e5fb01c2212436900ec113048272183e3efcac970b83113049742ec65f4d02ec08490da51e4b8253644134183d4e2aad4b456f20ee3c2c01c7a1c7f9638d273d301a23039d44c31039d44b1f60c3c918340e17fd2ddb54c1408359631098229edb3ea68784300d22632f8789b480a073e858da892e4b2f9622fc874c322055a9074a21e4d025f028ab6aba0ab03cbb0c98c48a052d88abe0fc4e21932fa06477c07148dff0492c1b916985fd63022a28ba504e4f0880d44bad96dc2c99be0b8e19e3ab5059140636204ea2722c18832280c2236c2aa0692e408e80c1c292ed7a792161a5c887900cf38aaf1b2d48a7941e9af85a96dd43ba6ca009088db080e4c41c980c22aa048a21af117878140f0bfd9694ec7c2b394242767945aa0385823e5408497ec08b098c57a07945f5280ec2a2bd93144daca3e308bfa1b16dca729ff58a3ef22585e0d11856120b8344609cf1b1d48a4198436161fa2d020d04eec4e3e7d5100e360d97626f42b17b763e2d85bcc78db4534a0c09a2a2532860f9a46522c181f0743751558ab5228d222db5296aca73619136cd22b1150c2da2c18c6911e4d6632dc190dd41f05914452ac89969e1ce402819948a3496ad4795e962656fc18458b5ed3b645f49938f8af0782da51e2309d7e565389d343a9142206b500e2127e88a0a269888e3c4197d14ea617d1f4ea0d1fb54974d348782d446c1f16d8a17fe960c6cdaa95846c96c1f74e57915624d1b398d))
(k 7 12 0xb5bb024222fd0241f0d984ec5f908c128b112705a96b0a0c242196838696107cd2cd1b528d245159965c443439a2cb4398ac6cf24e2e0ea8116a28bf40247c228a4e8b5d1a4116db08460783024161f6508c1f5d07d84093741a28fa1302c0fb7913cc31e2e821742422436685de510a24022fd0dc9666824449c111749)))))

private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000000010400008004000000000000000000000000001, 0x100000001455d5549051111110000000000000000000) :=
(br 70
(k 6 11 0xeb1b017984257c2d07f58cea362a0047fb0909a9801c7112e909259100c0315418b5298940c563a94c4a30b49065617fc0253b5d901601049542776252d1b8d)
(br 68
(k 8 16 0xc655088980f31da9e49a1b1163fbc72f8f916c509646070f5108a7502461eb0240f4a1e364a518745a1193422aa047e59448c6e1e5f0bb3612374a01a11a8878246d8c3fb01a8b130883773934a236d30981150930f2ab197c3ae08c59423049a4112898d280804aa83fa0132b640cd2529840f907f4754b1544430b64be06476a0ac0d228ac2304d28a944291182512516d1b619282ffcaa0691728d9223e00dca362515a38d)
(br 86
(k 9 16 0x3fa36c30b8110bb090d628b2d08353cc8ff6bb3f4787cb515a3c46360183e16815061f273907f4690052707ef2c476a391a4065a44987146d4494127c61fb500db34ba60ddbe2a83fa2b650c2222fb225c4ab5616280d118258ac205a197fc932fd8a2cb4e41381fd0066eedeee625075a404e1253a8a3eec06e6252d01ffef89d844fdc53154a630e994ac1874ccf9f51783fa129a60dca3ca4e2505114da23b21a4ba4beb1b968420d4996c256d23b51b1500fbe2704c1cef8444a36d317d826514590b76271ea39df13c78ffc450b00c8f735ac98423a9148c5207910ac1e1874c7f60185427d31c93fd8c450e9a61f228a215176103c2e251be371bf46d6213f896ce40645c1b28654587ce4030b8752387e8e4176a1189c520b8363d90bb651283c2e037300c731b89c0e1d6105c47265897ce6c76a0996c5ff5a9cda45f0b8e4d25b0e58a77cdac896d18018af7c6c4a0456127f8d85db43dc6e7c2fd03ec4a153dc2fd01d953)
(br 94
(k 9 18 0x830b83c83f2ca76170f3e9b23e0dc464b0f5f03eea450a2b14785c8c0e1e3a8740e03a1fdbb0fc56337c2ffc3fa5508df6c46fd2f85c22878fac31c93fd8c3e05e03fb9e4ca765f0fc896fa1fc7910764e3f40812cec3fb278f1faec0fb0f8364481f677b2c73901e361f46c4e4ff03b1f7dc6c721e518ed176401e3c3c121fc7077a29846c26254494488087c450788caa7d09d465100802659393fd8c6c488d807d86ca50b97cfa01c1abfb91dfbb139c8faa209e94273eb6c5f2263010e47cec1b30a3c6147dd8328385c34be457901c8a3e8e87e8c1f25c7bd18c4a4b0e4c61b0bc78df5e8bed3c1a42e0f46f2039559e1b0e68c4a261298c2e1c92d3c118768c4a171313e4b237d9123c8f510905fb12d4ed8edf9112c224534926949155012d0240e0049f9d95d002092aafef817ec02f2362527c3fb00e1e092f9843e20c8bce38022f8011b4fc8efe29da980f27fd1445270bfe4504936270f94504275b09609bb1391af882552db49d40f189842f17ec027d272d85e0913f4c24ff8c24ec78a7580211518fc4a0425111dd8d804257c0117003e4046c9d8cb40d83d7c2ea50f8fa4fda8cc269f7c715)
(k 9 18 0x5f48b4d6a8b012010788d7d1643489680583f7f2412038041e23048dc865acac50ecbec704e125a6302456115ab08dd068a02c022221838b8c6613287c223286e8a8b090ba48766307fe4f4d848093f11af43d221db1c7293b1e4d7a651f1749eb95d8ba0b14834460508ee49d7ac70260b5c9383f79e408f8d80384b49f56a269f56a1fb1763fe86d03265db29b64d088149c7d44328f80965108bd34468b0ad163fd8a25a9da452e0b0f93812070dd5846c58307d178fe25aa44fa0b172d4095d81c47b20ea134dd9228d9378ec71e4a0ac261e09c88a2751f23c0fb0167c55c7a7d3fe30c4944f20e328a28f0f9e42c450f935f4a4074787c0f8aa7d17edd879bd18ba23479363e3bc6d3fe33fc528dad48486da01518733480487cd376011b52efec8012d0dd89b86563a946c218dcd2360480765465aa2085b43e048842fd95643216d1b06d5d8488c6d46a2118263c94092785cfa0fe89a4302f4ad2650117c134d0be637312fa8df4d52e296ab900968ac09807d4c6d21f1b2715)))))

private theorem closed1 : ClosedState 0 238 (0x200000000000000000000010400008004000000000000000000000000001, 0x100000001455d5548000000000000000000000000000) :=
(br 102
closed1_0
(br 100
(br 82
(k 9 20 0x1f9c5298b615474227da31f9450e061f022537b2889febf05432df29c3b847f0201c3a511505e193b01915cb3fc9bd0e077acd03b0a1f87c6f3604a343346537121ca617a2cfa3ea2e1ca6060844107a30871329838440ef59ab3c70a21ff1ff57a0a8343a891f81a194482754a6e2b366d698a9b048c918835eca21544f93b098f07ec7b1f9658e3e0129b44e2ab4ec1f8385e4cbe311183fc538c5ec7e1378ae2c734964be3e09793c41f418241f2038be47dc5854aa0ff06c8b452ad2c6805610b8c446fa31564d271144541fb03f2f2269a4ca04d2c694a93458c4be3ca6cec7c11f63604a697d4a0f906cf3d629484464d2f9a41fe0f9a4ed54444682523361bc1a09c520c8dc636ad0618d07f513366f1c7360f8fca2bd83568db883cb88f30636ad3b04c121fc701a09c531d7c1b709dd2846170a8c426a7b6024fd7a0263d320fd965441115146343e07ec8fd0ffd6e89795b09aa2bd278471e0981d4c5306944ad38c685f635ab63c54151646d8e3886c120ff48ab76c118163417da65aacf5e92ca712b77dbf2506c2b4953ecff73b027c9fe4364ac517095a5664da0734cf3d9240a81872cc091f96679892da999e1f155b6c77b93e5664be215a4d1603a4c321b339d8053e92c845c07e516420e96d22120382497c443b3d3e2b673286c4ab369a347)
closed1_1)
(br 96
(br 162
closed1_2
(br 76
(k 8 16 0x7b57cafc0b9340200a19393e7398d13b2bf1d8193e57c8ec025a1ff27e544f8049c0be7c7e36065ca7cb44f80cc23ff4c9c654390080e06dc408490c02088020e1a10c8c6e0703ecf242823110d24808b811271ac1e023701fd1c8886879011db1cb40091ba97e41070308c30af98ce2c70c713d30d9d818fde803a7c0c6c07258f8041327c0c3c7302363178dc77a61e4306ead0f2181e022e005c46e1574dbde2ca3a83e550b82de51c1f0fc02f2060a214ea023d8730f3a808fc1412258248e16008147d241acfc46299f5e87e73429d4b6bd1f4153)
closed1_3))
(br 88
closed1_4
(br 108
(br 170
(k 9 20 0x6c9a4c82c074347138632b8890c4f1a219c80256d76b9038c40c1343058d84e0d4b8c4e403023f8c4428d818627f018892e540f0581e0b14ac813044fac72cb0c483c7d95030d20982417efb2069d4b2bfd5388b52a2701a380e3105807314997d0c0f2189dc47d21994d234879c812071c89cea065fb1641d8da38270906eec0c6204ebb037283c24b20580cfce63cbb0a4ea1d40c864c1942486758f3932cc40711870c4b65f16cbe05c9aff42383d2a06111f416621789616be361841e310b398d2502549e18748eb98701841070220b97239290c0f2688472e31a3a9f4421d8fa31968d05c990cbe4690ce409098186539008012d034022286e200ce2258d18803851c8437213119525cb62b836014b8182c24009a51617032183c08a8b208864165a0946827a5c248726650b4ca3290c174a3993ec0a87cb888681685308628d252b8572c88868b88d591d08713ecae17488da352e7f07088310add81bbb913a93e111022297329d644344e0201e5c0d8b4ed2e95408943c029e7d03bd)
closed1_5)
(br 76
(k 9 17 0x1492715e87c53923c62683f06430be2c08561f0af8de5ec134140ef2bd33c0296061a4e60643017038790c0c5b8a3981409a9c2e9a1fc51842e7304677fb4c3c861726e28189a69059ccb6040289c5b76e22a21861170221b3eb74c9385a5284a3cca171942e929917e8c230bf96d8a7f90877a710c37a1f271f8a9c807bc818550e811e47d860ab0c4e1fbb08c5fa2989f0f818aa0a171d5020eaffc963113b9857078e89e47149a3fe80acae4376117b13b884b33d3f2206628bf4864d2d1b17a4e4d39a301403015e61c7943b4d060652a7f92b1242c7915f617fc381809a678c08f8cb018ffe138110e3f0504db87f9cf5701c3ee16d82cae01159e40b92446f60101e46cb0bbcfb8d83e3740873c2438030cbca049a3e18e05bef5469cb0872ea385e4da3940879e2637287c190b9a49a00c561f11b0b85e7dc6c1778a1c068d00634997d46d0ec631a7c1f23b2d27c321f00c0a1f0e80e3d9bcac38070186422097b43b8473022d57a347)
(br 84
(br 152
(k 0 0 0x0)
(br 146
(k 8 16 0x6d5d029b21f01e988a03f6b9ab3c8281d6281306ba0e8c118aea2e0c1d03797501c095d0ec2e9f054f20d164ca79174e172108d07828243f063c819fd780d9580c747553a29cc0b15a9c0614e310f1d22a7cac394e259b46d028d80d4f5e922e4f20ffa28754db1a3426b874d1af2031d34d240369b3c140b9519456b12a8268d7f1094e4f5b9b5d410b1c240af737e51a1e03d3cca232f89527c183c2e560a554ca170583ed49524875cf849904fde1af4a83c0f46abc14177e363d82fc84c3c9bc28d1f7104c4fcb5b996751d4831f02fd0f03158e83842229be79e11765829965d1e5965dd35b9965d05990f2992e829141213148ff82752381)
(br 82
(k 9 19 0x3b2a88c234fc81fe1588c9f25ac3b140572626368f04a1d8a0b830240e0563642461105a1d8ac23bc84210389a14174e1584446089360a239935447120133f18c49eeac2085f20a0d18cd8de7bb98f4ae786362c98c40a3e43a3c1f8e85c16071e4ed2602a4c7669831b03f458144cea9e4af7b04fa32098b2460c9664c931f05b099e953c81a88510f8d29f902c390e0d83c16a2439373c0dc3b147c791e41d362886c78c8b545995630e060260f0681e1f3c3e0da9526f1378c8b111c3819f8220308d179e2e8fd38322b0891e510b6287d84e426a9514d21b5722ff1ca1c3c6924858f23f0321c720367d391e0592632030fd88702a4fac4f17cf3d881eb32b6c8c6cb4250f23f0075641538a40e424b26129e4fe41759d49532464ac8c129148c00c1c9714c40f2580ef23b62802f126b8f4c9fa54973c1458ad50ec5092e425248c86306268c44b4e56038100f26310fc146e0326337fbb16048c7d4c83147bcf6131c272310883e46821081c143a084747ff1582e5322820c5a282c1e6f2124e152c4b7781c769e12c84de0eb181cc47201c3a3108f2d453e9b05c501229c56427593084c5ec1d1f368e43ab69f4f289511f53609945e572092301d7b4dbc9492829790f8a2070c84ca67f2316e1f29099c83186ca52c4a073101c261d0503c96b975874de546f319968958a1fdce143aff4da2509a23248482e3108d346f4988c94ac2e8484c446e1d864262e8652a13911881bdc082687424d21b791e40cbd87f4363d83f91b6325638dbea038742abd87f5bc4a9b544f639872da3)
(br 156
(k 9 17 0x21c4aaf3c9c203578dc84250e838a74c934ac86753f84a174ac8625078103a732b4103c4aaf452317f202ebcf2421282c563a8748232a681e575e0e818830e0e158943246760392c4091df80cc4108a4460b1290c0696be09b141e229ccab209f9087521905742cd79be4a0320c28ba0762cbb567f31070fdbe8f0512b4e19028c20e3f03c7e05af2308d1a193797c20ba83948424f08db51e6e14a143a0183b843a876c42283fce6130f1b46c8c4109a0f228d91b14c40367e2696be224974617ed5e2136dc22fcbca546c213ae78280fb8d710f64ae109355538e864c6ba8b1b86e0a0741cda7086c52f63083d622283cff3e21d5358c27c9158a0282713eeb247023e1a504921f9e471190dced2a798fc3f60a518a43f14b8af91e3fa3c1cc41f8784d1a578ec1eba4d8a40e82461e4a47e230ff5e9b07fecf479f8280a23130067901fb1a0a1307f59f1746e2e80ff711b90858a09d6bd0e25478b50300cac320b213b08482752329c925782c0682255f09)
closed1_6))))
(br 80
closed1_7
(br 92
closed1_8
closed1_9)))))))))

private theorem closed2_0 : ClosedState 0 238 (0x200000000000000004010000400008005000000000000000000000000001, 0x100000101455d5548000000000000000000000000000) :=
(br 168
(k 7 14 0x12bbb8d82990b82a9506cd8921d10d9fe2502c021d2fa5075f372afd3b362503412b185cd69527d898d83b8184a860690c5c9f61d5900d19858b877440556684a75085c022605c4d3c0be440163690045d0c3485c4e7432325324359099522e167a34472166907821171902d3a0f0c83e41e9ff62101130d20e608083564444b968bc7a59816b32d0e84c44259d09)
(br 162
(k 8 19 0x134390ba84ae0e325dd76a13d0b5162f3087a5381c7a369a0d8a45eca459c848a13a9e81c120740ff631785d5cc22601a0696c6c260222611944d15cbfe124f09d38730107f45e07f802b6eb72318032cd0b2984538046e7a3504b98bc32088bd0a16b285fd35b08b858a59b0d4c697328c273a52d848364d00ff8eb6f140d59010993cb601dd2397701336d12db6d2e211b00d883a03e41d01a532d38420d17f654440196f2da2db1b85903b445e92c608b280611170b0f05a592fe8721697f42403661e8ca3d697387a6926822b22e1e806d2261e9840e162e894d650a9c210081c2c26221e26c0c2ba68982c070f4f4301c171305cae323b857df286e5edb4196f9d00c4b96c0d661259a9)
(br 131
(k 9 18 0x1421eb4a0c1a3b8224a0d01aa79b2491d3fa50e4a6922694181b6f250227782a92496c45bb825110e96c6c6a095dcd61d479caa725043a8049a2207e426a96104d52736bd0cb8ca6909222b132e48b47337e8e76fa907fb64ef9044b2252509065ba71c9766f61329784f1b748e4920df6bb9123968470b79576368923f4948f925c1b0096f049392b90e403524e0d55c2fe83fb0647036576139e0c322f549dce8524897b9d1665308583b008723b692d03e434a2c6fd488982627290ecbc0c01b985aa129178581fd9d072c9274ed4d98425289f61b6d91cb52e6935aa45e4ea0db603e5a44fb03f22bf75c02a99702ff034ea3806853a868988225cb4956c834bb5cc90d20884d60473b1d4fcbc50620c0e844d341b4796d2ea76b8160330b6cca5e2b984ca27da5cf1474d490f)
(k 9 16 0x3968b607910949a1b068447a0f5ac661169130267a77a91a4664b8cd4e471d1288906a1a9c660d91d841ca1219ac2e21a9c66a108b49e866390cf04ee2841fa214f2d879e4a6d241c6b1091c50927246c132d8e644f404333ba946f1c904267a27a9030c8b2a93985c13068dc82330311d0c290685ce63919810948376c9265030925a3343110523724942335291f05c6060e30d53b6d12a60d2224b347e0741ac8925ec2161a4742e9101a5a9930b342c3b8996cb202198344a32088941ecc2f03f2103130c83d8dfeabf349098846e1626894d61326c753c07478011d13034250993c75b629c3525340b23c3a1a6903426a70581c840223e8ac8c35393466260b2480734443c6f1080c22109dc0d95faeed6b9068cc2709484de22239a52662c88d62e7a26042a734898d8bc64a71dd48d6210b87752198f9d))))

private theorem closed2_1 : ClosedState 0 238 (0x200000000000000004000000400008005000000000000000000000000001, 0x100100101455d5548000000000000000000000000000) :=
(br 168
(br 100
(k 6 15 0x13cea1d53834fe19834f42226178c87a2fc80c033b313e86d1300c2d97d3be8657ca312924ae0f4741a263509076066b04cd61fe90c1c6b09032936b0487fa22a721)
(br 133
(k 8 15 0x7a06430784e39078e81e170e89f3412538359a006ea1a25c349d9a021882c860f12b344c0713804970d4f590b4508350e8d17399a40c86005643c27108257e070e84e5d0590c1e09128983a2507c83fcbb2ec045fa6617540d95c011c96acb94b773922a5c9dc721389ca816192d8df64f004ee1d07fb24170183e41d1686607c83fa020300c029577130b44e132791aae0159b3)
(k 9 18 0x3324bcc860026606252486e01368845c2ccd25ccd2a01a4895f4320d9fd728d0cc040bcd25c363f07a9c744c168085a4a3fa482fa9078c449108fd4631030947e490b1704c75640d562d193368c44c02068b833168325925930cc4a0f109645c0d12ca807968b8940f2f490b0e88d2c84c66e3010fceaa73f84a0d0b05e923301930b326a90161a4919809094e973f892160129c6cec0b718942d1d43f337f13529c9363104c3f9718aca781838fa348bf2b10d22f2de3010bf25905cc362a754af8355f32a442f260b9cd1621004ae428d9ac9f0ff50a37d506fd57109843fcf72a16e72421459ac4c2c1bec265084da42c8df18082e43349221b46e48e519ac5f4d25e008fc4269132a409ba4ff95857c108985a109d41a0113178d81aef2606189d54ea903fca903a27d204df4131bf49fed925a548ff2773986c016689859d86121428c4c9cd138b93f04f350e64f412804b572294940b27a48197277248c65429494b486d52e8352a2e026373697528e80ff46b44c2172fc02d235437d92684d602009ff6731dbe8433ea3404c4a13e9b818642f8199486190fa023709f21921170c9ab6a808fc1a85189bfc730b8646a4280643aa7610835842cf4542502602064aaa51a010c54a011c90e5964bf8183d98a972a1494c91f4b697250573939884b524329a9e8720d008012d49b31509)))
(br 164
(k 8 15 0x178242f0aaa6fc52689655225b987285318445c02548486a5e5a148bc02660f6145e1307e4129784b358401478e4166a8e50a2d5fe499a4a5f8a82f135949b099680afc1a91c5cbe6e961c53452352c8025a34df88a18022917c01631d84891c7238890ae52fca92a8d648543323e42a2d122152d42dd80ee8c739004c65ab9072732d5c848722f2d805aa73154ad480d8542452048d57e145b08a3ce42f8ed628b09089692818c539468d18d0ac991c021642919250b91c02961ca6d1a2509f647a30082d9d83fa2f390c7c93961d490b1a2fd18041ccbf53d2011509031ccd21b4ec2619390e619018a808026d5911b304a2906b7572b3134791aa70a846cc92ae54612355f9d)
(br 152
(k 8 13 0xcc0235549f430d4a34310f171258dce1ad129e0107faa706eaa541c570082618e4862ee1892c48d27d2a4bc9a667a1785e6659128421cc9930a851f244ab20c55d04f40e163186601690b8328b0f4052a160682c32130ccb24d011c8792607c966cc47a64ea9519806cc65a7e3c320104e9c3c1484e54026b049c9594a8a5dc2c84448f3584447a646c4f479da381d08bba7c84665f9d)
(k 9 21 0x47841a1a341d19b083c4c16a521d1a1b470c838110beddc293aa78f62a0ecb80b2951a5c2ab3c95d8ee973f09029d58d0da3d2c5d9f874667a45934826923c3a7a1309fa0ccd62604e6ceea9830c875d4920e27a3c16133f2a4a4c447105f4d53eba85e6308a485499a8c4c9e5085e921611070e8314117936950323c44340303dbc19135703ce685188de19898bc0cfc0f45ec68b16a94ca0600e774a3589892654a96cbc2c0b04c6d5c5412f252b0a178124b0cc2a2c2c625211e298738849520e1d8267316a461c0c06c388d98833086b54072916ce67eb205a8c110d0662664a3d22132bac9f8113a868fd522a1a506260b29433904411039888659149c87e049c8c4231a0b40f1b468f56672151882496964e46222038a50dddb43044c9f528d194748e634da2b8d88f4616521d01603f5929b3b1a818169d1ccb63eacd3aa53296f2614a405e1f90f508182d0a7e491f4e6da1202f0309151f806d21d13cccf57c0ffcfc9231198342ee1424661318be87ed5038c41a1e234243d133eb55d404e7afc3d03812131d572fc66b123c3dec18be82624890ea3a098f0321231038ff756744b1ea3c357d4325ccf248ec8e978f2087349090ec646b131121))))

private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000010000400008005000100000000000000000000001, 0x140000101455d5548001000000000000000000000000) :=
(br 152
(k 6 12 0x15b75dc6a430ae27c501c92380106bb89c6ab70b09c435759c8a8c012684c3aa3479b40a022eeae8eb30f)
(br 158
(k 7 18 0x56011a8e4c2bd03d0493c261757f75fb74012fe311284f257aeeb913818173d0d44d0c6c095e81c9eb70b84c6a1a4f50e448520c6f4210b08592609eef8a36350086e3501848783513c4b2601031585d02cd46c2ff5b878e63c0b813c9012782c6c5b2e8c49e2506f924bbbd736ed18f0f05)
(br 91
(k 9 19 0x1580c631b8c5032f4cbb8d4821283aba411502e5301837148e20894d7261614c54ee319548e174312482169e19fa350d033f526ba35c96ab5c628ed76ec35966d8f1a2476d8844a1d074f11045ae5306cae5a04222ae47c511c221ae22aeda00b1561bb97f4b4ec1a18f152650986c2631101cf561a9c46443b85714bd740b17ec31b0444150b8f0afb03533501a166e121726d7b16a441ca16d99582911136c422e2b85da24d00d8c3998c6a2f03094907fb7747803b9bd0222d3b1bf5a22e350d0ee5329c2524115b86a3808a65c94c5e631d13506820d5ac9e03f4d6bd27ae75c1c2b1b46a3a29b45042b059045c2b3fbc424630b88908121a1a808992e2f0889e6b03a4160a98ab7b12a7cc83b5c3d855bd9fec9fe1d8f0d24c6a294de609eec7248e53c55b9725a0225c54210bf6dcae6e0a06a3cbf530dc0e17f402220eb0c7fb052db3)
(k 9 20 0xc6b10f59445a69cd84309e9ccac3b0bf955538884f6d1aa2c252990f5c1705cac841c97688d64a5200d422b14889382e6905057038a4aa27e958b8d4861a21835752f6840c0155422564d3187a2388c588e6eae4590c2237c92637c90cf7550e7efc6f6398b127ab9d542aa305dc5c37e8d58c0c06307e9bf5423b3d03bbec80a4f8a2845ff1ee281477ba24d54318d64c0a060198c87c6088156e4e018446a014a677df57318220527c504fd5502eee1886112398c474d18dbaa5690296808c63188ac54a6d9ccc64734b08f161044e68edd3158cac246c174595477049ba0c1aa2d54731390c1aaa85c0411459ccab0a92038350147c288b6eaaa957e3673370344a490ec5c013d17802120b9bf594b43d4b86a2e093181a370ac24c6356501a350983a11240a44892973f8b868924586814848b048ec9c17f41c4e2389c34e5842c0b8d2360fe8180e865e8033d5b0344c041d5ddc6610307520af45d617703071aa98db0e9e8033d13af40403534f0063c3b834227617ed994011ac19a4b1371741c241ab2954868303984588b888583d00bb8e6ae27b391))))

private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000010000400808005000000000000000000000000001, 0x150000101455d5548001110000000000000000000000) :=
(br 91
(k 8 18 0x34eb8759582f5c7e6b6d023266a04e4d2e2f21285940df72293215a5561586d3b7ba1d702baeea60d39ae010ab5822f11783503158a908e80b6f098c115350d143ae3f369ac178441b4edee875c02a701cbff78909ac7450b79ae8f3f9a86a68b612ac42c0635f2c0b6df50da350e9cb6cbc111a9b4d69d4d4901ad74e8e96c22159ac4a128a6920ecc85a254dd76d0eab73d8694225d71acda0b2da99a8ea6f0e9621c855bc23a996c4a76da02d7fea53521094d67f3f410e5974cd080fcb2d4f42498f35884c10ad26db116bbf8fe1a190a53bfc0de2319583822035383704322a17fe3a0e96e853a6d2f01b7b3b8554c5ac13ace7690e888536d6b054bc2f01ada085e209296cfd741507626c1c7ac40d3a2b9340fd4937)
(k 9 17 0x44a16305d1d1ffd3516db610b42d7330d28c1cb0273b1aa6d0984354ba8c45b62b934de440c2746cae1339a08162bb99492231942616f18cc2a327034d470c637ea4ca12bfcc29d914d1484c6101802994e984614cd3894318340ea7a13585088b1bfaea686f9130916ae8218cce9d4d29472b017e40e9ae709dd8dd1b271dc5bbe069d09cee0b46c6a126de7b1b1ad08de27a7030a626290a53aee03fc0629012b470ab489d2ba382b474d168d42a0b24c50c9bf91cc23d4881863508888e569d05948a1488197b28470ee28766d7b1a9ce7f26802ce01ff3b34efc89424e062ba849133b0cc7120c8056cac17a089402170639a3d16418941150c5898766f2f1b8c6a11842d9b69329cc5e2a126322a2f488d46120b9a0c8e650b08e115088e2451c6f90c89526ae6713b689958573299cac6f3282dbe06272939))

private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000010000400008005000040000000000000000000001, 0x15000010145dd5548001110000000000000000000000) :=
(br 152
(k 6 13 0x22c8e272b21a44522f05f90390d542b91318369161007fcd7922a83fa8eee36336881feae261083413149ac22332b178c8191a98e3c0e03844045e0ea540747131549e13330f)
(br 91
(k 7 15 0x8341d630161a37050444a00b7d2625073189e3b3201895329b294c13075c420a108896cb467f874cada0226d0703a63550ce0809571e10aad829eba34a4cca7399474d4a75883a0307369b8a81a370d47fb07fb0d1136c78ab074f13c163502c1cfd040b128643a60b5c294ec6f36971f96e3c650b052f07fe2111dd60e244741a053501a066d168746d473b13)
(k 9 21 0x5614c2223d5082a21208f4dc6ba48346e853581a8221a45062b21266241c068b84a0e5e1a82f2e029780a199cddd04fc6b86884c62855415b11599c1ca4058bb040b492d8432b9098c3a0d113680281c37d90a8427b74d9a8adfc67e8ac0fd10a489710e4a6c07492d0f50ab7323f81c7f2d8f7047332cb81605d72f0d2860b154ae2182ccebb3496e48ac1e9cd42178b59c1fa0b075b3825dac4226b9741fb36062a214ce0b1529010747a0701d0415b495506fe2b9a4632a95c44840f47751a387a47c515c95bcac3395b4b683d0f436d28320e2c0cda588444e2389db4acec0a0ae56e7689a41636e115c1fe2d91c5f913b3813909a4041ffb44662729110d66ff24407e859d9e86f93182c3595904166323908d6520e2e0c6830b0e84462aa2a8759cd44c0300c1c560560fd11290063a07139080536959f81135019b522a110c0b828061107eb05dc4c03fe3d7703368a80fd2901d36430acc867d9e81466b715c911d0862d5421290a958084a371489c071989c6e3d07e80e05198dc4e421999cc6353f0b4f1840b8e82c920fd184021d0d0850b32404c2060ae89cc8402c3a672b8045d0606731a82826008571721899040ce60997977227a5085407e8ae11508f45c1d6d1338c4e52571e0225b012b01c4a114901422009590a0c122ae8e6b04a8e33072d8b60a4585c44ac4c158586d00998c692271244e138682c5b2117348894801068b8920a3d0ffedb1b8842c29008ccac54052f19)))

private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000010000400008005000000000000000000000000001, 0x15000050145fd5548041150000000000000000000000) :=
(br 152
(k 7 15 0x637488aa90d2a3304ce489f205554791e10d8542261484c2c0701c764d13426afdd90f771b06b1327bb9981fd42050e8d8883d54520701c2b06c3c4c53b2028e038452202834074146d06332b0171d20958d4662226033770466cfe26292b190bc190e8fc4c920e954c60d2e8881c2382a78422f0849a8e023509eee661eae01fd75898498cc7fbf71789abbba3c6a1b9d)
(br 166
(k 9 18 0x12191d069d058822f05876e61e0d69a620b4e8bc8e3220c4ca6448c80fd0b156026086803ae3d85e1305dd9090fb0d934fc3cd42ec0416abc11566e9e13dee54358903512bb1b88ebbb912eb86e530bc3627a746e320185b782a1d00dd894872c0f0c912770d0bc7425536ae614e8d52636dd179f9821fcd85404c10984d154344210837dc5eae01d280635650f06a651787858d60b158c80a9dc365a1e431ba760601fbb381ac3762e0262e360191c2c1ec2d93538d89ce82ec24e02a022f0315a7460904343f2f0f01e5e32ba508ac0ec58062b1722c561d4d5b864508e8641fa1421e4d648eb78084960ae8172ec2aa73b0f00a681d1d8789d042b0c8762c342782b35a5c4c9d925d3f96c04c16b819490aa689c358c00c59745501a84ae430e924d42e868656dc291c56166704fb272b8d44c5c06336f6271306a684957428c948612bc58020093aec5c05c744c026a0095dcc172b10ab63225d4e3a2d8683a826d0f2111)
(br 164
(k 8 15 0x304a7198a73397ecd65c424d949821965aa14c8ac6dfc1360934212eb04c15084c3a0fe485545637920214834030f6520d1bc912859de3382c208a65c166a5fb5c8d619c5cb626020044c17820d65c266750bfdb9421d5424d551580a7407e85832d09d404520b4ea3f426c866a022905db8f64a9e02602aa9d1a9241a06dec2101068b8941a8da684266321fc067524aa8ac55249fd9c418bcd4018089334aa8ac9d611b0d2360023a119b17e6dc2fce48cd9c5c4c3b03b1799418ccd4e6370b016135515a74663204a363a0bb9c22088aedc04370b0233632334f05)
(br 200
(k 9 16 0x2a10d3a14838a3d8d482a70c572d626108542630575e62e9acdc7f3f0f03fc042bd38ba492085684617387b38ee41134aa9ff1a804263b805ae44285fc1aba0d40ffbcc2a9abaa6134303c02151ae613689b583ff298ceda01211042a8da259c2a01faee03f43b3241074543c7f6087fa6d5080ae959960ac6a2f0f00665429205c3cd65306a25046b4592858160090c9a9905b38e71b339cc9a004d43a07f9bf55549965254560862b17551ad34432d0d4588ffc7e1d0305cad9c055c0d2c43b820345dceba39a5dacab3d8bdee25208e6370bce74e4ba5406fe42a65585e5b4135b5c4a004d40782160fc021fc9a8341d8bb38bf2261e0783426059f86287905120e0b09b395d841402a9a00c1fa690f35ae8741d075a704041301315bfbba652e428e80894b642105ddae12eee42024d0d36c5b2b0e92e07ea144206817040d53a6c743d22ae221322ece6d959340012103bf8c454263f0f448ac2102e010f1517ae996b9d70510ad6d72b8d40d211119)
(br 133
(k 9 17 0x1ac4119fb2ec11a85484742101a2e05c84ba4dabe40c6a367797429214262aee2bcc8d41d0ee061d1ec1a8e2b1a8def87fc2a9fcb62b5089a152db3ae92e1360887326ade14382751d2d8cdb4332d8364404169862c02cc8520d3790c06ca6319a44d432b74c3be035942146d2442133ff9a8b82e6d2b0b02a9720eb82a351985cda021d35c4c1501cfe912d85ddfa159a6843aba058953a0d45416de6d0a7971a8e89908792e27d862ba17454979b6a8082a4a0c48207405745d05a4cd8021d9712b6ae46bbd80e3047542075501004a4290b07e80a5b66c2a1583f40405ca47fac13a8c40e0f1d35d244ac60a5dc6607cb81cfe01854de3501214f08416028085b55035ae010056cda5a2a130c4666d0c62177198d5256e521096c62d709ed7225ed24b60d1b484a42db683fe2a1317026d20d2483c6a574d19)
(br 139
(k 8 15 0x9e822f058412782c33bf967993c4f0320b6f17d59a80f0587fb562f17010df600f98b682190586823cdadc049e1d06a541d2388e1d068bdceb832f71fc1d1517905ec535ca0d56410ca79820b8ac0fd0c9a45404608a9dc35748302a1902a4ff19eaaba944fdee8b89e535d32e5419058343a038260d05e582a026a0549e4107068bd75bc84730aadece1991d2a3b81a0ce6164dce802692b8bc9a3203e42f0b52a013fdef8427f042f601151783f407178d6a60cbd4429e9a1e6e269541ff0ac670d131cc6a990b1549a1319890de174852f326ba6bf9ae00904ee2087fd362e2606e77072e8784c4e80c6b365c99c022bf5dc3fe2e0ac9a131bb78ca781bd8b74d4062506e06671705c6a67830b3f)
(k 9 18 0xd436836eb69bc570d8d40c3ffa1877368da471a906ce660190625d43a4e8251b350185dac610b99c368e83a8f3a4226034d4d23303a1ff378761537a6d9ca50afee0b8afeeee1ff0d5bc6c0c040d42f3a1f819c6db01b043a8e260dd344d348dc373489ade9fd0d69e743a07f466f5035310c8e066d2ea370ea998c88da331a80e905b6ac66d600cdeee153f908fe13068d66d17055c10bfdbc5e2e9244909e185ddca51625d60b7e28a818089d931d80c30d5cce199aca982250ec371ab785f7c0c01b783ff3b8a5899c8e01f71b413a3a016f0324e28215d39c89069d4c3c4d8a90c8e4a8c2171726b1d30ceac469432e5ae95009041ff367f130a79b1d06d4c2a6f053576f4d81801c510a1b387e0fcde5a537b4191c370b818aebf2642a1ff378d6da4a05532bf79bdaac99215d054213491e75240b8d5ec4a473f94c06821e5c95fa3520835cda649a4a410f0089fd53003be3b229e41854d22a8d4cc4fe8686a0da7264a62917a48c83316c588b55374898c19ef8b94e2f6111c210d48a0c2d41a089955333537cde1d83663338b834d43c17238bc4a321630a2c061d8b849358755c8e02318136d0a80d16022b8ba6d474180d4c13018fcf34c9a4c6131743a33016d1767057338ecc69a0cd353a8ea622c4c040635a746b2fca84c32ea08bc88420051c214e8ba2c4c2a6eaa83fc2ba744930937ade223a74ecc78a378c7ee07ca74aa251e78ada369c6c136b1a4405740d1747fb315b54c7e1acc6da022e1e1accfb1324a2cba005ac0689954846b198a8b8c8172903d1699410b2b)))))))

private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000000100400008005000000000000000000000000001, 0x140100101455d5548000000000000000000000000000) :=
(br 96
(k 8 17 0x19a844c828d586a11705c33131797c620bc147bb2c2b31ac333d1dd122e3502ee35541a945e5f1ca84390ccf4e7178bb0caa180cd055486104d2b35561285645c4407caccc319b88e2a52f325643c271997e740aa86c28d31928453e3504477718d416553a789997c029a2695441b75e2aa4d3482866b326808a1555983d3a4d5f1c92c1888a74be52044e5c65f02a7c6a015965)
(br 100
(k 7 15 0x8f0885707bba3cec8f098d4962b8646a8f738f4ec228e1da344490daa5327fc6c666b771ac82d50df2d5469fec6617dcc89e894683b135b83d1a8f1e2a8cc9c147700a262f6cb74da6c8145702bbb4634cc12898a4aa6abe17833777f17aee35ab2584433051dc350da389e3c430becae335e89c6b320d4f447119f21)
(br 133
(k 9 19 0xebb044c5212e6b8b0380bf8c4926ab64862b18486c706a5921aa91c6c4da4154ae726118872311b1305b187993e5b2aa2915c352b9855468a2d548eb32b984d20ff1321916612f4b2351715c6656630b21068335532b0d66572c9cc560ace4415382856b318984055717104726345ed8a42b2b98cc269211318c6925c982719cb9ada2690f462319be5b619b4aa8161329170d13318aa814b23d6537536c93270d34d947018d029c90b964ae361384fd1c8acae938b78812e4ab8e45e3432ba95c341b03e42655148588b2585e349a130eb084e2aafd66128047aae26269b6aa2b002d12cb292dd4af1a00859164d61630976e77128521325a7c03aa237cdd44b35b090c786d8bbc472565932862136d949ce5511d8602596906875011882d8c2a9cc87328f0742e31208951ed62089c66524322608057a5392a25212f58cfe2609b2402b201d1cb249328367c18887cc17edaed22113411548203e54e2b188e486a10d0971736a7d2a96420e474212532b1c780682c7805343c18cca8c06cd62e56db23825258155c84571eb19a44c494d05f2f3348840990924eabd99518783cc02428fb996d85866492919)
(br 91
(k 8 18 0x5c4265269243a0bf24b1b85d0c720b00838428d388136582d04a65394d3c0bdf75c724f20b95240b068e43a0e8ac4c688e73d045e06664969a4228d324d17b9f3cd654774d8262b8e49eee1d2c928d429c84d6ee35a98d654fc3b8ff239529ac37b23b80fb1c8bc398d0e967649451e497ec70d9a8e4ee07dcac799e47c8a68f10d592c0b1ff871a30dafcd69a179c4d287659f0523c05e9518e46b51a5ddecc01208bc3255daed1490984a4f09b5acc1417c8fc3a96034264f0500a69987a8e4e2aa1b9539cb22ca0a8c69331cec83a191645d8a78fbab81934aa9c43659bf1ac53412c99262331c992020e6aa5acc2f8283f92581c6c43689c835d587414320701c3a19bf4883236ae27ca60a0253904cf948804cc4c258ae0749050148466014d47)
(br 139
(k 8 18 0x744c0b52836d1dd02dc51aaabf0be730b158571aca1a9ad060108e2e24c8eaa1324ccb1e0135398940bf59e8e1b590b35c1abf0e8f41d012b087328915856d15990ddca39f00c6ab9ae0e95acc2484c9eee01e649e4b0995ace340bc26efa2730b33042d10df28fb1b8bc37cc1aaacc27e55c666904e3f10bbe6546aa564d191a45617239ac3a0be3c173482e3a56361ac5c994fa1d64e616358cc59208f4aa73313e82c779f524424115d282e478f8d0ffe4b047b76ac420d471981d54ace64d1911caa2fb36107414cdfa07f838e61b1a1975)
(k 9 17 0x2656195991eb322c82162096644322f3d25807770992c3d9f0d50c16218d4130ea58ae491b87486353d27dca77b347c50868e255982c27cacc260b910347a4d128c9d82ccecd3422e1d2683b2a9a49b427a345a4c33649a6eb44f5543d68b2c68c332c6955c403a7d7b1a911a80fd17a7c6fd0b1ab1a56ae24d22711314d99981993e6f41997b1a596a93e5b2565ea3c4e1792038a1074792f6450898a6cc0ca48f43aae04dbad28d3306d1a332b83335bfa3f64072495c5366168e020b9646a39b28aa1862d64260da07e8ff04d45c630b8346e37e8c9e9a2650aa01355e9a423acb458434994927d8d4882cccf50d7c6100664ea11c0564774f8044c552c8e9266604c5c8d7f4d20847551592a398ac268eae5eb052a39bfb08fa660d73c668216298041a93894037a4d1a49a6615936450c1becd630898b89a3300a1a59081b0c95c66262c8368d2395c4c468cd1c642fcb1caa8d913d0aa9157315a27f1e8968ec271598383a3d13926265912764042fca6c82068e9cc2b9844ce6971e398c40e5223b9c2e35159a21598cd28e0107234c6691a804874d95cccf493008c6333d914339))))))

private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000000000400008005001000000000000000000000001, 0x140101101455d5548000000000000000000000000000) :=
(br 184
(k 8 15 0x2f0590c1a8bef4731690ce912998d4fc41019baf82fb01806a6ce3904b06370dd160601886349e89143198f40642315367070e40b3eacc865349106b1bd1fc72191689484cc0718b5c422601e729f29818dc0e824d0cca631294b006ce25142ce4d18868a4444f05b2d761e90c831cae82a3321b88d4fc6b11f26b19c2854830f0175d79999cc1eab0703dba07da7c218a8d41e3fb339fa983414330f50c061b986353dbd1c84403f4d60a14e7852224f8440c08d8b750cb93e93c27ca14bca7e33a7c6a693d08de968f6330d4cebf29a18a56611990bc0b0d7627e0d43598a129111527)
(br 166
(k 7 12 0xca7a72312242f0cafc352c9c828f4fc00c6f92fe0fc0c033142995040b07928f32486888ce9d30802352f0d5047e133dbd01e0a3d1a85fa07a74064bd55e86a673f14a9802c9007544a5b96c732996f54391a929d414d530a8400ea99d0cf53a06852a172db81576251127)
(br 164
(k 9 20 0x123d096092d5f0242a290b84c7ace048f5841904984842d339345f269b97e6717dba1a7a861c4f6211b2f85674374e886ce395502a6e174ed987a610727a1514a18f6159d0723d2d0992c2e9db33b05a67173599426e70ce2e50ac8ec3d99d89e80801c929894e9508054e6115178caba009ed6e5daf67c309c804c6bf174528b337f1294c29a527c61bd128da581855328d74a5a0681be6e51b86e0172b3ca6990ff8fccc1b836e45e350dc5e352ddb05c83b1324a6cab61e8befc2697ced863916d33c2616707febf42984e20645f322d99d722e710ff8cc6ed520c5dcb8df6717f16eac342ce71ee14c2bf0b4c2e65b3a86ed533030dd760b4fd99ab3a2e9bce2735f8ba5b3996a746a4a0a05466d22f5765a5deaaa8f6a15d81835694580e9c3d2845c676609484ca85008029a121e95434150559c174fa14820d212911)
(k 9 18 0x5dae4208593c41048feddc2790d8409b082f16a1c6cde73770305ce6051eaa83ce46a02c5e133911392b93dbb826890f53c422084d33927e5296cbe52661d9c46a16d2e389a4ba355f3f051ac0aa52d97c120ff4d6bb2f815dc8406b5c2cfa09148220d7763f1bc19700fb932eb97405bb0b4860f3f354a664e454131881a331718c62429ac249fedddc6024b81f2314f0318cb9208b46c4106d2a9ca573a482e717f0b05a2e248fe1a53b25040cec199241719a081b3818ccfca72313f0080e1f8dc026602c0c86925e328264b9fcfd3e3303411941732a1805647d0bcb2310b01d2a58109246e16aa2f284ce314310d660681a242f85c0cb26e2c50c820b4937f80b5f338340e02c840e8fb32b0865012f99da43701c6e41031a9d9e88b32968b22f079957cce21091dc372581ccc2a0919c2e4b0497cfcc9899d2149e330925a67108485d07e41342310d01aaa284341eb2150111bd03c16094e8a443038fec6a00664b2357b1723f0fec42b983c044397f51f2c377030760605c94061e41d50210f2d82905be0fc420a2925048e6038bc02370508402123996d72f6062a00baa36b73540e7c33bba7c1347cde8be3100837d5338b35eb5f5405dcf66a9dd1b3e00a42d7133c7720e2a893353))))

private theorem closed2_8 : ClosedState 0 238 (0x200000000000000001000000400008005000000000000000000000000001, 0x140101101455d5548001000000000000000000000000) :=
(br 150
(k 8 17 0x334aaee0c1225931b92c4b2095594688ecce084cc82fe530717082fe151054c621054c4a968f1679e97272d818822f99c248504c3a916d208380fca154fce85d33258240d128da0e4b391884a2984c4a0e42561fc4291066fe25391892e9e676894c1d0c4f05807c8e5a30a5518874d23463d4e1918dd8684a2d964e4ce1225db4b667d8340d852711026cecb4a8946a270244efe539fd0a0319cd41f64aa5c07ca095c98d0d9f0256c275389)
(br 100
(k 8 16 0x298d57cce2f99c6207e51e31613484c340c8d4ae155514c325e0545e6ff7d1f504dc1994e3f776d469fd960741f94c8c5b4336581a983f0ff6acd602b362513ec1f2d10f29a79262bafd9c372784cb4641c270f4322d17af84833071b8bc3219833178b504270ace0c85c6ebe1986ea68f314b0328936a789c26091100d1bc39664adf85025bf126d074124999c1a09132717c626700e1304b772cd4b4ec53026c33234855ac430d14cfff370ba3d068985e7f0cc0d4c9921a78389f134b2143a27068882f5f0904ecb131f41ea72f38cce019a968262d0a9b5dc0d9f3b21)
(br 166
(k 8 16 0xfe17e84193008028516e48683b17964e49472929b4ac15098643cc542d2213031cc2ace098543f1567df32d8a9540c2b89954ac0464808acceda06efea76bc59923706864562a33aa98801851888275ab2f3d0567e37017d818164a2ca483cfc6fca1bc2809396d00c79924b2067e136b9880b9db9cbc041790492a71b03e4cf64b5cc4e7a5298ea584a07c84c2f1f8ad420be14ea67488ac7d158fc5e2e6ff34584f50c1d00e342fb048954e494480ac29a27342310d11)
(br 133
(k 8 21 0x851174e3346838c41fcb63d6748998c42845d9c3a0f328135083fecc54198759cddb3074f5549149a9456b33283d6416e5ccc621fc966631131424ec9151d32e31017dbb998989c271e974541f200da52e07598d0032b1d219ba0300ceda4330a87965bc046b80334eb875ac1f94b81cba7502a5a3f9acf4c4040fc9fd6c92c60b86b31139d43a0be4cc04273a8ac967f062a76b25a5c744c010e9244a1e42309a40e964d247d855d4663d13d0904340d1089c21074b26d1b0f1e8622602b778375c0e2a5da1055ac960203802420d974f01692a71987a3301068c872a73a8e6210c832d67f4900856390d0902aa13f9d41d0ac37db4aa99809421925ccd2a1a0e807310a8cc5c1a4224884020d09d1)
(br 102
(k 7 13 0x4662109fb637002922fd03f491baa854266625c847f2a2e0c6a52d0cb6d0620b286848851b8b8640de164c62cf902f2667613d33c010984f95f0544e8d508cc5519a157e26d23eb08fa4910859ea18aa0a8dfe0205834026204d84843d1c82c391709710b38985c172a0e092b)
(br 115
(k 8 16 0x1702633319bfcf437f8264a4b4185c1c05e025337f9e894fc0b84c9c920bcfa6ff3d29c5d1a998f42e0e35d741997c5d065e0f0d42e0e04c5e6ff3d3f0305f213fc26332aee83d339a85c1da4199a4f403132b04e2e654b849ab17cdfe04d75a4f429988624a0e35c5c62429ac01309a4ee355f1dca6627a00838e4058d929fac87f2c8b83c35cd60239550b839b95637f9a47d630dfe2f098e98ddd31c982e4fd384928d06a02d2be178acd21367164d2c23a8360f4999f3c2e558987f2f0b01f96910a0d429e0e1a1580d4206aec5c1561462030d1590aab178b8d6ba6ff0855096cd7ba6301691a41ac202f6c6e019586a3746b48d6068590a021e0342c5c4ab48422e974f0715)
(br 103
(k 8 18 0x116990c8320f95d9fb5c330a82c1cb3090741a65094458983f2061707390692b8cdacf40e751f8333d04bf8ea1a01d4c7f560b8d223775162e9f3337c332b81c5ce2508dfe2f93d550f4126e8c60f2b8f41c0c093a80c9c07b3591923bd0b54f41a13cfa7a4e75150129c267514c7e75ab164590b9fcc80b0ccca48723b128a6ba4fd8d62e0e0989c0e150e4942419caa1ac299198065d0704bf908161d00834660080d66255915cb21906aa904753f9ac662544ad675131654c1cc41ca721a4cc040e2e251319202124049c8225590167d29a0924ca62094b)
(br 94
(br 156
(k 8 15 0x1752a330725a244e21d3e33071b89d9c0ff3e691331d5423f492e564dd0e8cde63f124665e3a925653e9613e4aa154162e2669179e808aa074044c820d8dd5cc2330271f9be4053e334b5f10ece952b87a570780eea2a95c1f7602098bc02553a94e7507771ac9666420fd2c19a58f4bc2f9eb7426aa1eac8ce8262007d586e91d830e3476ee021d0392d6400e7ba56e9f27b3)
(k 9 21 0xc426124ee2d8c456acfa0fc87d2f4584dfc49179f67cab2de08623305463568b07e5ac040133b8b9cc2cec66690102d163b3486908260983684827530ae826508d31a24cd80ae43bae008b10ea2c04621bf59c010545cfabe6ff02c365095c545e413b055a4dc35989fd4e1d50aff96198543a0d0752e4934b587f13ec0ff2e9be4b24948d0916c11aa856221dba2d60aa91a33b1df7539cd2c137cec311e6eefe390b46c2a59870f010370150998343b1b908f31be4b257011fd2e42a1490846b4e160e2e8f32e80a4a9c3717f28b2c80a34008da946e0b3fd9894e1318eb8b21353909aefa961fc3ff93fa1631070c54e03899f52e24a50d9fdb620b3892359fc926e42d58090a261b8d4843185816e3588942716a5390dfe13348d24217a84261505f26950b58080262319644682cdfeae02cdfe694884d825a1bd88957c2f8161337e9bfc5e696702c822f099980d098b9545e7ffbe813108c45cba0ac5b09e89fd1242ca1538d4023a41f266253f8981682104664f95cc6802bb44b946ab7591254efa967e059a43a6a98c6a91284d67d17d80a240b9a5acfc411047a8f94182c01208f426d60ab5c4fba1070fc0ea70413fcf4f9d4fa01248da595621004fa3f4b974f0fd4e394fc4c853a84c053e05860d080a141626413300083e4cc4d3c011a90426fa02cea02b204c0466598d27))
(k 8 16 0x29f7c4e37e985ce2f0050a2bfe9473a1125fc6107b9d9434191f4fc64955241a65ab22e842615c92378b1547d2d590fc6f94c9246e1b8a83464dfe168050e338b50e6a2b904b3597317c852ba66cc64eceb388ec0d1ffe2c62c27a2ca58b2b30792c30a5c247abe25d166509391641d366be5715ce454392cafc969212763125037e9683cca360cc05fc015319c26421fd24825312ac8646480a8532370490bf6ad1a330124c021a6737f85f3295cdd2d350b464ec1924cbeaa673f309e8b94a591d92d2e0094e33836d8842c9c92c9896010694cc64699c3715068c86e0d3fc586b492094c1ab2054cc130d211707)))))))))

private theorem closed2_9 : ClosedState 0 238 (0x200000000000010000000000400008005000000000000000000000000001, 0x150101101455d5548001000000000000000000000000) :=
(br 164
(k 8 15 0x1ba2d7786d968f23ccebf3f04b672d0dc7a4b13f6cf4ce587ea7361ec7a4b2d8f3523c152aac41496459c49672e64c8542fc85536850dd247d99418292c640b8c8bce69f1042ecabf5994872351351a67bf0d70c8d338f497ba0059b5192f8dea6a1a935464b7d0996867358f432656e1525825b889bd4aa7205d84660b86813172e8e83a0db0f74998371598294e13309243cc56653e39199f83461198741a0a42561f4e54f9fed9c858f05c6e0b4fd98ce1b169f427ba19acc1fb0db9081815850545ab71ec3fd9b12e4b24cd9b44396338e634a40a02b5c972380e8c364c8869c150960659b4c2884a44c2909acc2953815479e9f8f0725ba14428e4d291911)
(k 9 19 0x2490457235562a314f0c4220881c543415069089e41108c496520560a07d70a484821e92582d72f8c40a160842e3505828f456320853626967e0c40561472c622210d214a13d9dc5c099c9ed121d07ae8a1393b8c62c6a7f1e5594e0f4b0aa6718cc9842a56688bc07e95828960f4907b057f01504338150d3cf32583fd670309f42219768c33b30cc8627883464b67853feb87a410e80b4133876142093d545e0b566b80603f6653e240f0ccaeb3031042c2b096da871733c8f90db88e247d1671ec975bb3e65562f03d34820a094e22e4c9fd6eba199ccfe32ee04c05df5d03c661d49b886671599fcce2e2a094ce03f4143c829102eaa07c8645e1603e4c0cd4840151ffa2496baf6d507ffaefe05ebafe159f2af0444cc8bb56539fdae894317815176582a6a064209a861d994f31072ad1e0300b62570f0160a0f3987406029081c217f1e8ccbc9117847cc699c0c078cd0dc5343f908165521b3816965f0842f0f0582cb83d508746606050cd426d431fd6607ea6c1d174141c3c54dc033485426190175701bda1c4a4223bd40c80f8e1d9c1092af8560ab58bcc589310853721369040b43b386d1ff8dd0a620e399a2252ba182a772b18aba085b935bf874548f0e1e0a2b80d2cd11ff48e252b95fadd01a643380c0e1633c38324a2a6a18817189582c2b19239e9a296448648e73082e6472b02f1284c6c0f957338077341a691c3c1415239ab880a5f36805078a91dea3501c38824909b151ff8bc15c67cfc03508ac350c854949205a090a4999c82ae43210f6250bd042d662b95862f59f4b2953))

private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000000000400008005000010000000000000000000001, 0x100150101101455d5548001000000000000000000000000) :=
(br 156
(k 8 16 0x4f81da1109583a5f9429325b9d075d275398bc15a153a7a2a57ccd8692a808c4ae9b258da3592cdcaf3a660ac5419398ad3a124b19929ae014f8da014f8f513361b4c6744a0b070ac196a8941c16199b8190992cccb2152b82c0414571383229449ce6c4a0b89f2d12a83a526a8620980b6ab95a751c17c942466098bc1c6e0e8bc040b83874210497c0a4a2a029943ac33bac878d1059cc5e056025f3d15a102986ec6a838244e1b8240a1dcf89f0dd20bf207c54f8054293cd894cd761d9545e7b2c9422a824131782c3965dc0449c38adea5f45964084249d76f53b338b25b13fcdbf5011503)
(k 9 22 0xe49f1cc238e4f010646609058148cc84bfd2f58d0df61426fbd70060b049cc45430afe0fc809850322e1d1115cc9de732d83f2da06456221d4f01064160752f32035b80a7ce416808dc1454025a4453a0184471199b5a22b1b4617fd5869fc913cbe0b9a456d167028193481444067522c322b01898bc046e1fc5ea1048440404e093ce4344b8ba8b559c466262f0112e2f0125c6d380b1780c96090149012ce3397fad12f864cca407f4440768d2fd8095837d808ada5a34206f96968809690a665f0f5c267154192d110e8ac667219816d60a0be19338d02ce847db94ef359773c041a04d9ca47333975162d0902818acd8030880b25462f80b8a954da56098492c691104c2b6d6880cf78285125745e03420299c72c2468044930b596e7c07f98e394f81a443b0ec44658616c1fe1948f4b44b6ec850286b0e9cc5fd247678262f2cdb80826c10eedc0d2a92c4b2917cd8b64917dd9ca8e3c7700e8bee6cda3d05ce20f9e92b80f2c80c257c2b35908145404c1c712c9161738c6abc48116d15a315daa519dc5267860c8425f7ac68149c02a1605193b4183c1bee6d130e07412710ba12da2a3311ce252ee72034422fb043263102a270c1d6aab85d42c49130e72278f25))

private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000100000400008005000000000000000000000000001, 0x100150101101455d5548001010000000000000000000000) :=
(br 200
(k 9 19 0x6a39a659cb255154ce02c7a092e412a908e620b395704052582a9b31a2cda0209092130532ae412251ffa3dac1ecd5a27a092cd086ea1258e2a307e9323ff99542412cb986a3d398172d672af781f894155426096b8502a25550dc0a6a168c8055541e8df81506555cc3925a7c2a0a84b5873459c5640519bf612fc05b2536025a1e85c4b420084b1e50a9e7867099a964d29150ad8673502c5b213e9ef7802bf0041b92c5fb352c85a445f132d30b5a1812048682ff12574721503f204b18e477825092d4ed602cb049174b04c78260982a34120d2504c5a2f06d422d85518136b05fea30db38743580a9416bf398d4ce5a0a3d84984308d415422a4283496099f04c552d068bcc20d82d1a61730e90a614fa586e730921dd03039130686424393d02853058be4dae60a85c961d049172e90cf455710112d0958e20582432c112219550190e9c1a0205d22021d259241aa305c1a1606a1b3a3c0e215cdb58a8089684391a806145c8a8e44ff388121d6729c1aa38f6111)
(br 133
(k 8 18 0x10f840af845d3f6e11637db9d7472fe19c969946c5a7b0497739ec5a0ac0f9388df7422d6305aaa0b0184e2ce15d1166f90df7ba2b69151a69c19959a4960b199b265421c4a72d46cd809431e9104e8c01670ccd6a350866d50147958029119c6b609d54e03ba0619c668d05428867474713a80b01e385a59493928ca30b851080103388ad9c1422a0b15809266d469fdd19e74240e9becea4d8ace29d09001711ccd89634051299e8c34090e68d6e0251e136b02cd466150d25a8d479c86a0902774720b5b6038b4883903338b8642c9105a3d0c190492217939d859b29)
(br 100
(k 7 16 0x8d095a27a389ac5347afe34320a26c4c127600a37c9c55f25abf6705c1a4b554e3263b17c1fe04d323d178292c645f910640996954e20a169e88f919406552d8f673503aaa7f2d9ac074b67de7258d1acb6251904c0fd299c4d6b9671425507f845c297dca6d688e96e340a671acb625193d154f82ad10c827cb38541537531a24b858d33)
(k 9 19 0x1a201048f42f68839730b948042d209e8266c4a6aac80d2081f21a97cd9644a0a03273012f8e66c3f250b4c30d837399bc5e0d2d35418de0d179cce437199b05c941554374548e172a8c81986cde881a0d969c565842396866414184cd16507e332d0c8ba58321c968323568aa86e82133d0546b6f1986a333f0df26e0d0d4665e1bb99062f0bb082b3816017c26a8d269654c2a1f9320f4be4b1945c04b42d5f8cca7ba0040ff1e8e4b4e1836ee8859a201618022f9b6027bba398d9b1a4164a2c96c7f2221532756b2643147e6fb03e497a25a753506a630106984daa100fd2d1a46ed66105150e26a47469a51e72ce8649a340bfcafb4717f4363bb96ab0c1b06f0c2fc8743301fa9b1bc3d571067c2592c4c2296193fd360995433e44deb62831570cb24a721bec86c7048e2590139e724a420d81a0e91a2e3d1651b87aae22517e1502eb683238ef55c44a320a05424961e8741a09688d63323899ea334caa9c22a0234b6ce60b97432bf3f1cc321a1d05054121b1bfe1370809548305711cb39583533808ea05cbc05879ee90d98414e26bacf178084817fb384c360d84dd4c20a0ba146a0b468cee967829980d219ac7f0105508a8260b00ff308982c5ebe2485fe2e390a53c2f0981f204c1633171a91f74179a93cd64739d889a1505c8e260b671d82a44631d8e5ce2f39a2c2a5f091250a1ac5c8e0a09017014b0fd820b9e154d6dc0905d2c9273398f2d076124482c2f0bf3c263c394697ccbb9152247e6a1a854168d052503))))

private theorem closed2_12 : ClosedState 0 238 (0x200000000000000000000000400008005000000000000000000000000001, 0x100151101101455d5548001010000000000000000000000) :=
(br 156
(br 80
(k 8 20 0xd8520901c62054c82427e8df291049aa3ce86a0f0082a0ad13b80a1c21e2f051527f83a012749d991b51b4404c04df6bf1895f69d21b44553e25d0a423721a74211d4f82f19263b4c8211b9ebb8153e0753e05e13547d503c5617cfc0f7e576182105158a8ee897182a0e5712687ca2c0f91b2b92cfc210906a4f8903ec2a13c820a4b3f148266e74da4a0edc6999d2b81e571580e4ccd95e74da4a026744ff028ae0e8a412579d0424e9ea3965ddef549bc317e815011d81b0504dfb0c0f4189aae10e19280f0e824022bab760281229730f40a6a1d1164241688b64313fa37218282456ed9c354aa421282aba9f44828dad513fc4a620e44ae405b689fe4fd53707a9f0649f27fa693f54aa0200a492b0593c057b0dfb1a02279b84907896733)
(k 9 19 0xd937cc82c028fcdf32369d00a32370486e29171f8296f1eccab89d07c8148657f934d4351b8a7d51c3521d1a9f1aba51f2df0131d550fe4ae8d1d8171a809ef7c05014023a0bb5bb82f92eb646a573380b9e7e2a0668a1c756d4c87b7f3abb86a7b02eee851edea695506535fc2a4107124dc071e8dc2a15c051256038d330acbe0539a246a6adf847a84d59c508249f2355923e47f35a84043d8084ff01ceccec22a6f86a02675703bb1ae4101aea5c96156b9755d208286ca7575d4c5120d5b43a89028c53c4f208060b3d085038ae34b22a47314193b855c7b2ae15bd829b2028ad5cf662174ae8b6f9d03fe6a7e5c8820e352ec0e8b1a818740be42a2b3d00fd2b428eb582f1983c1c6205430740e434b0aa3a1d83b567484368acee425d1b624a12182d3c8210a5949126d076ee354488b572b93092745746ae48e431166d570a8582e85c1765728b25819c73a353f055767b1aa247e44a7484476d0915c2a6b4c8853a351b52caa43295f25))
(br 166
(k 8 15 0x1ac3f50a8c2a0b090e865248743512224b05e1e17c9920991cd40beeed92ae2e15c5e343509b8a2e321e96d749d5891ee414890a84c2f9d0883d09a9e7475760d218220d048224b499304c2f0f159cc220a1933a434b04c6a7a0982f9124d6ed720a7e42068353f178ec1a7a1305d56770be414c43ba2456ba1e8b2131ed590ae5a118a8c340a28cac1e1784c561109068ee4906a8c5484432851c5a1d078d417c9741db14182f90e8d4c67aaa116060f1a968acaa8201a0cbc64b3c6cee2d593f39)
(br 150
(k 7 13 0xa70ba824910838425229d3c018993c667d048d484d729c1249c52f814610490cb8210702856610af640659394e801ddc6642310287f55c6a8e06852cb016342cfa831206806120883c06167d15)
(br 86
(k 8 14 0x2a3fd91392bb04f0b049f82e713680f91115b91ecda11d50a40c838a45417c9fa2674132584466448c88b7707849b484750c8843329c678a059e9f9882f2ec26c9e33f01d44899f81c9eba13c1c4b09816c22bae6ac0b3d279f8b84d418834f449f676e5c414174160a05a59f9121a2900d3a120f4fc52dabe1591c239598c1617418cd84509585467622c8cd94eb238787e15187d45e55e1162aa2fc339)
(br 56
(k 7 12 0x499682d2c80c4c320938bb856430482e062d04c5e6d44dc9c8d41942c432605024053d01c7e0504cd8181909c9814d4ab3580ac51dbbdc80f054990c55029ab882c8bc2452ca0483c59064125a774a0241e6fb5d837daee6c0d8c3987b89c8a8960bce40a161902619773f02c724b2903c29192133)
(k 9 17 0xbe9e756d188159227ca7402a744c922f8141e42a24da329e258142ee40b048ac5a6d9a41f9458c40c0f048ad1c04af8c5c53a124240e434e8c49e192118a2e5d05c2c0b62b882bb80a316b93c1d7242fb3696a253af61582c211e8df170e9c414059d0835526829b47a3205a2c2715dc176d8747a0904c4b4d21b906c4ebb828167b3d0bf64b0f2e59fc605b680612beae03f41d2d1e932267658c3a0f17f6ec9b0260f04dd969fec03f645a03f65bf94293590e4827cb6cac1ee106b494b8596b68165509ac5060a0865603470e9321e01a240fb15eb85642158561e037518cbcdb0e91c1e059e81407864ac87c2ab727213db53a6a10573c235c82396b4c82c991924bb82b130860f994f07f42eb0665422085864050ace75c2487a0fedccc9ad3ddcfc7d2104139771092ca4cc9d2183487e5320e0ff088241104574071706cd43c27b685c2c3234834fa1d1b4e235095f174320b83a264300b07b94f02c9e2b2e8d4d2327e0a0221a1303a9c3c1307f8641600f7716ae40c257c0a761481fe159c4765f088489e09158440a1e158242205192102452d70ada40b0c84c7d0910832430594bb80f098881a194ec0bae290b0440ff0782c42861245336d51681e580b74844868b2c96b546b2e8741a06e0b5c0a1addc846eec059a45e09098375c430030f358741c6dc3563590dc87a22c0c86690c8bfac67309874971c6c5b21e0590b32d70981242078c60f550484c3a9e05b93f3915))))))

private theorem closed2 : ClosedState 0 238 (0x200000000000000000000000400008005000000000000000000000000001, 0x100000101455d5548000000000000000000000000000) :=
(br 170
(br 160
closed2_0
closed2_1)
(br 160
(br 96
(k 9 19 0xd44a8b0ca1a349bca4441119922debb3d0aa17f78c6a0e3d9e80e0f516eeb71ae180c36dece1a8dfe31718cdf17031dd7a0ff7be6f0d192155d06a688832a845bc7be1bb79e808018b6477c298bb7d666f151a8060207f66f0b00d28fe4d2084d4bdca846a1a2900888de435988603013d0864d05dd85fd295046f110f1b3b37c55319be2efe05864aa2fa51161a07034d28200b7c1aaa13244de5b29111bcd22f0065ec93b099e9c82141ae9041997f62f1aef9bc2c6eef8ba6b13a0f6eef93fddfa35905ae3d3f9ae93626e0df25a033a8ec10b5d0c6b9781c3e646095fa1f1e03cea335d609addc04b91b8040d41f55bd3c35c5c2c0ffd32f69e02cd6d7279981fdb7ec506690f379500200bbefae4264b972ab60c7bbf4431042c272a1a209fc9e4c9045eba58a94d283268941e6a0e4d2c2835299c5cfc1465488bd061750a753920c6f459cbb85402060583b1bbb819941cc5e63a533994b5247719c45343d669d090aa1702e4894761f88299b7649c82e4d1543421924b4227512829a8431122dec0ba85548f4ca18bedc04b96084c7f609c99938112d509350602cb47a295b65aa13488aaafc432a9b62ec20e45cde630093516691e8dc12ca044c69a1f98c3ff843b6222e004debf0d04b2878a70893c7b16808173fe4894fe643f0092e7f06db82b72538f0518cb6bf1a87e25308f50c8b01f26ab91327b01c35f8893ac81b7711e3d771a89f2e19f18283610c6d541e13d9808db528f436860f599c801273bcd)
(br 92
closed2_2
(br 88
(k 9 20 0x48ac91078958c47498c8c615a745e327a1eb483d5e808642bbb852027b471dc3307e9840c474eb5cce2b874470e95c266f9348b41c3d2982a130919908a449149325a0994d7a6602da4a8747898cb57e16aba7fca130fbddc583d130799c660a8cc70a4deadaf75302653336707178262b8f4321303dd86877749699c7b08874d24ba651c66da026899d869305a6402275220b6d0729171b4058a8bc1c669d064163d0bc241fa6e004afd110387a0701c0f93dafc45b53a0382d22670085fd0399c021499c3d3daf4043ffee067a804ce04c6eeea30521de13933867dbb8a492b7016d4706fb393840e1d11253b03733775b9ec01058192639338d91dc7804b406f7bb0502c8f3389a645e370175189b3998168f248bc123d3444c458bce66406a2c0a16a845c4c5f6e024e0d2ee66271c87322045120d131481170899989c641dd5c0e2627998782c774b8da27688d64f029a5562177286dc4c5e2901cd)
(br 168
(k 9 18 0x5d2492e150b04cf46bb68d4ea0e70f347d4545e2b26466a53cc3da2aa92160e0f40fd17859b8bb1b81c552e2f00fd53835dc2a058ac0b5c9b5dcf4a7111a89908d6130848601b442cf4fc09904162ecd89f6251e838166e2642a1303a5ba227d8947a0e113444fb4c90e587fb77894172a9b48601b442cf4fd3c6d04299338fc5c4a162b05caa7a0ba950d6b8a84c4464d702f1984fddba07626d38c33136e8b8e52d819b5a219098bc4334456d20b214ae2f0577c0f8cf4108a9a4260e8bb1579b5c3415214ba97bb210bb2d19b3b4f18880d0315974198557426220bfaf11700c545e7a0f42a560f1747a15116dc1010cc01198662606098b8665d8185d04333b90400aed2a3303899cc5e2e2a82c64331dc669103691b674f54c1289854253287444c31db7d4e309045b39a2c94ca1612959cb74059943d9c2d48a0c5e6a9d09)
(br 131
closed2_3
(br 90
closed2_4
(br 102
(k 9 19 0x1be4141a45a680bc2c5677a8d2576e8358a6615dd2f6029051ddc14bdcc80f2d1a455460dc3c322b89bb86c0796c7807a0ccc8e0e2953264261503cb41347b903213059691c192088e52213d454472c0b07811577706eae352d0b51c05bc17199d4b60c8562e9d058660fd0c432d2412902a411719874842903c262f1d056021b084c630a8c025a1e194d0221d4d1984c470795864172a03cac55238886416924e98a1e1ffc020ff004643519858b93a14cd42e161989a54a70584ca69e820eda077040d20addfc620b4aef6472182c029e1a8825d6f053f06a0109865341618774562e628260f951d15c5fd0ba1ff5f8d4a7ea1a83c738784c165ade31586cfee0a0aef6021aaee355bbd9092a0b63c4a8a909fec34448f1ee35677b0642600934ca0d0b8ae350fd720213050f0d8221aa6d720a03a08342c0d0282c26865a15c04f66702cae130c83c778f953feabe47b16802371ab780eb751a55b45fb764582f09b391c03fc6613550ad1d3404eb190585fd618478a858d8642b0cab80589a65b51c1b9d173d0ee669d2fd1c3500858771a80554640440aae8e9d0f0de682f219a55506008d51c264b4c2330b4e8b85e32058ce69334e86447b73d27)
(br 129
(k 9 17 0xee225b10f277c5a2e2a9ee3b37ab8b4bba1076c6628dd54ca9a063982b114d47274563b2180c5e30d260615a39273a2f171362c0ea84d62f0321b18005e23acd4d01aa99a45b74768ed2378ec06696110cd20345b18648555cad3a0fd3c0a6ff1ff27600b0d2663004ec0c5c6c4c03fec61703349cc11d8c0cd2218ad9419854ac6e2e9a2ec4ea11344486631718da46eaa6b90d0aa72a979ea4581ff471b9a4ca0ea148663174d3ac9d0e8b8dd541983a0817032197a984f07f5a4ae3b1a4571607edabb5096c6656085b6745bcda149c08a86ec0c5c4d9c0857e07571995a7411cd0aa6fb2d9d417559553c1d4ad547708ce9081995a745dac4c051b804b103a741a3755150cc2a636917934642b6d8cd9d931d93a1a49a57478b6709e56ef17b24860b73bb6b3898bda404328ad353a375313a5701dac4c5e4d1903aa60d318443215d3c426b046744c5e2e01d04aa2f2b8cc0206f7dee265d8b81c88e605c56426b0054e2a370302a0600c042665169545c6ece410b)
(br 150
(k 8 16 0x11e0b02cff6d70c85ed75d254ba47a6b5c2a97111745d41358afd4f14cbb7094d5c8e04dbd9c339051f916b2decd6544f0c8ac162a0e19d06470b4e88e325d854822f238d65dab924b43c0c82d9c5d533b86f931a8a839b8825d5ca450a42a44d61a899041c03f42cdc076b8446e4d19890d7538ac1ea61917b24261edddac2a0eda3d86e1906b5c190aae84112c191f2dbc570c82c20e2834531d0fbb04c6e0b8900fb53058da6a0188e7f571a94c4c339fca63513278cc329a41172debb098a83908ceb94293c3219c5c5e5d052742242a853af647864130582b39a9380fb00f4713c272aaeeee5cd)
closed2_5)))))))))
(br 152
closed2_6
(br 96
closed2_7
(br 168
closed2_8
(br 184
closed2_9
(br 88
closed2_10
(br 164
closed2_11
closed2_12))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, false), (142, true), (172, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, false), (142, true), (172, false), (148, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, false), (142, true), (172, false), (148, false), (108, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1.result

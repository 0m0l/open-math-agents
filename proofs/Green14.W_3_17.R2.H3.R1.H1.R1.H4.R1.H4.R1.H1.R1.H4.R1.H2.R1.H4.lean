import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4
def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
def reject4 (N g r0 r1 r2 r3 r4 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let M4 := tiles (Nat.add g 4) (low N)
    let s4 := advance M4 r4 (splitLanes (Nat.add g 3) M3 s3)
    let clashes := Nat.land (Nat.land s4.1 s4.2) M4
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    let off3 := Nat.shiftLeft 560 (Nat.add g 3)
    let active4 := Nat.lor active3 (Nat.shiftLeft active3 off3)
    Nat.beq (Nat.land (diffuse 9 clashes) active4) active4
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject4_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 r4 height code : Nat}
    {s : Nat × Nat} (hchk : reject4 N g r0 r1 r2 r3 r4 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject4 at hchk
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
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', hm3r, hm3b, hl3r, hl3b⟩
  obtain ⟨j4, hj4_eq, hj4g, hs4_init⟩ :=
    splitLanes_sound hN hj3g ⟨fr3', fb3', hm3r, hm3b, hl3r, hl3b⟩ hm3r hm3b hl3r hl3b
  let s4 := advance (tiles (g + 4) (low N)) r4 (splitLanes (g + 3) (tiles (g + 3) (low N)) s3)
  have hs4 : StateOk N (g + 4) j4 c s4 := advance_sound hN hj4g hn r4 _ hs4_init
  rcases hs4 with ⟨fr4', fb4', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s4.1 s4.2) (tiles (g + 4) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  let active4 := Nat.lor active3 (Nat.shiftLeft active3 (Nat.shiftLeft 560 (g + 3)))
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
  have ha4 : Bit active4 (560 * j4) := by
    dsimp only [active4]; rw [tiles_shift_eq]; exact active_step hj4_eq ha3
  have heq : Nat.land (diffuse 9 clashes) active4 = active4 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j4) := by
    have := ha4
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j4)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 4) (low_lt_512 hN) hj4g hxpow).mp hxm)
  have hct : c x = true := fr4' x hxN hxr
  have hcf : c x = false := fb4' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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
    (hk : reject4 279 g 3 2 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject4_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (fact_bit fr hl) (fact_bit fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (fact_bit fr hr) (fact_bit fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (fact_bit fr hl) fb
  | false => exact h2 c hn hq hne fr (fact_bit fb hl)
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact fact_bit (fact_bit (fact_bit fact_zero h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact fact_bit fact_zero (right_blue hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact fact_bit fact_zero h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact fact_bit (fact_bit (fact_bit fact_zero (right_blue hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, true)] (rootF 4) :=
(pb 1
(pb 2
(vacF 130)
(pb 3
(brp 162
(vacF 162)
(brp 142
(vacF 142)
(brp 126
(vacF 126)
(brp 122
(vacF 122)
(brp 118
(vacF 118)
(brp 98
(vacF 98)
(brp 86
(up (br 157
(br 156
(k 8 22 0x73983226b68e90558b93027385b45197f30a73887b7261817657c6d5b4c288513a15b33a2e4bf97930a2da538bb39dcd36c7903849998b166dd8bb55cc19135f444cbd03281b4ea97b5b4be853a462ace91f254c7b9b62759119130a26643cc119156c8d09185fc4f95d36c578ae88513a304ca99139d7956ca10a7182384e30608ae97ab6815707661962738e31b6ad8e11421ce5788988994217a29c5991a38c6f8af0e71b63c8578e3644a31ee678438679562bc4d8b31462da54cb28af29d4308995b2f2679233061792ba604be95717954ce72466188985e4e69d22ecbe90f39c91aca38c44c5b4b29793045da862da684be8b92f21b9322b68890aa574c3176af96a1336444cd5d27e182294f730630e594bb85c8c3126afab644c12662cc88bb55cae98306d10a274aeab644c13abc9426d82d4c117a3bc6d8f733cbf)
(br 84
(k 8 19 0x1c63e456c329691c63024dc6ec458b32f6166b38c489f37cd6ad2022bba619530ea234458e70bab191b28231e4dc51cc48a313e70cee91b28256c2cc6f91b2c60ea5b986b4b0a7096a214262b4838ca3ad24297a3c44ccd693f17617155cd6946254898bf27a0be9a12d63dcdb2e22848caae2da5fc8c93f226af8a98e31cea48b5a7a26648c5e4b88ba254d69132fa17a36c988a133a764e28f94f42da5f471a7a48c7b8bf1926783dc6499f37d43292c698256d35)
(br 78
(br 194
(k 7 16 0x15f1ee51c599492264c49e9372b60b58b73725ed3d604b50af9790f327a635671815acc48c0b2a1d24f4b38f332a634a10e90d6284bc9921425e5373555d0990e22446ec87a015b45b4e0b0615443cbc9d226e348749b138454cd8b121773126ad49285cd32216d32e6246d95f13326c5b4709d23cc5dca115f3124ccca8f32dab39aaa097d)
(br 177
(k 7 16 0x50c5b8e91e26681364dcea9b15244a991286ca9e53ea3e4a09bd0af88f1d24d87105f9791d26c4b52ccb38618b32dc2bc6f8b7186362c19671267084444d9d22ccb389190f17ec1b12332064b0edd9773465045996e1872bcc793f1be1a49b0d78b3142504b74dd95574d5)
(br 160
(k 6 16 0x30ce1674a484398d1e6264748618c236d890318db2443094231a1f4b396e31a4cc748c926c2542e95b27a6c4344d88991f23a464a9228430999654d52fa2155d)
(br 175
(br 141
(k 5 12 0x1a263c4cb1a26cf116d3521dc5f9532d4648899532f22643485135a384648610773161a4508c926dc5)
(k 8 22 0x1729b93d179244b684dc9e96d574b587b89b12e2cc44c9f1262acdf1de3245e46497d1725b43dc5097f55cc321e6085dc7b8bf33a44430cbc8f72462fc10c4db1e51cf104389913e28e1ecc32f6788d8bea2f65e43c56d17b6a4430c4ada22630d811812858d13d0da4db8a3567c48993d1c5382664bcbc29a8a989b32430c9e8bc9994d4e1574d502267149e9351ee6a96e2e438a255350b713e3021e48f2f26a8c92ce26a5c84f44f8610f26a8c95b4c357411e08f35473b16b697955c1e2a387895d30c3f96602e9a91262dca484d87717cf71ce59c748c0a22ae89a9114fcbb0169771ce3e47baba1f29f8e92fc6089a84f4d519213527a1c44f9ee51cbc9671026186484087930c4d8912ac35430599192498a38930fe598e90931725f9cd5741533dcada6a3a53f37c3dc5d9a25a8184a986b1364f4c48649be112458c69b130217e4447093d1446643e9b10d2734b6859d993626058d225c5574cd))
(br 173
(k 7 16 0x22259c799230caaee3cc2fc788950878c266a462ee9b9de2464dc6d93f1be4d85a8e961c2d4e2874aee26c3344d8952f22fc6da461365dd372dc246fa88996a7087098933e2ec878db31e2fc6f8708db2dc354ef26e07897e39c6d9b912a30cc896b37a4dcd50ae9aa2fcbe8f30da2044a8e12d5574f436c8999d27a60cb68c18a132444c9e86909527a9193735535)
(br 90
(k 8 24 0x16b13e2da8799f2f222627c38b069a81fc5b8775b44d53d18f2fc8783a4770c24f4e71130af3a415e7396e2fc2453d4dc664b68b5b02132a4b2a6a85f85b53531e51cd51d218f28ebda7a5acdf048af60ee4f43dc711425b822448af60e2bb8615b40da4db062661f4cb90f5acf11353041e630c4d9aa6486f8e71e62fd7d57438448c748710ee5dcb71e607f3546f97d2329eace50c26e59c48cb39ce1ccd50b696b1825f43686f4f4408b91923a47c96737c304a314e3dc2ce5fcb597d32a43c7889b4f44d41f4988f11029e81e53d2ccb3839ccc97d4f4c89672463c48f5b4c310f1ce3a49b9672865d8489bd1f26543680b95b498a6a6549bb02574be8871026f97e0c24446197717ebcaae026c7baba5b9571e66a843d5d3024c45757925e3dcc318226a16d4d4226458f31fd5d0da5f85e55d0e9372b699137ca496754c384d1)
(br 190
(k 4 8 0x1eeb6aae4c4bc85e4db1923bc6faba9a8f1)
(br 181
(k 6 13 0x30e4bc589891f23025b47c83bc5ba4661c7094905b96d2929190f6555d354a1860c3552326264a6a1812465753528660979)
(br 74
(k 5 14 0x126c68f322c9b89b3541bcc939aae83249eaba1cd575571ce6184d55d29c68991)
(k 8 20 0x993621be8d84c86114971488855d2321e4dcc38a3af617e31e55d2326e18487b2a2f64fccd98731e2184ccb72463344ccbf0b763c3a4af2ce246334b38bf31e38248c9965577089ada11e5b9873064f42cc898bf52419a70c2d0bf19915e77b3661d671330fe3445d89996e63c3e89915ebdb1a1d27986188b26cf1157312524635671492ce4f4e08bf0c33c57b0911b62fc619e62ce1be22c7ca6e16e61c4da92ca94205f8f70ee54d3707d18d32ac1ada09260ccc94205b12e1fc498ab48d673bc2ce5249b986177185332dc1b6b694926cc916727a21e59cab93d784e69c2ae864dad38a704ab93d197131092bd9832f2f087091327a24660430d372ee664e0979784d50bd95732a63d371af2624dc9193f2ae6d860c799861ec4f9463bc37c5c8db2fc654e706da62cf9921422ae27aae93337c37c5749889f30c8989b324226b6a1e524c13229a8c88b681ec7399f3255d322525351a23c485))))))))))
(br 194
(br 177
(k 7 19 0x48c5d8df7346a4ca9891894dc748168b926e3ccbf2da60cb398d2d438c26c7981425eccdad2d198729259cd519b30e59c33659ddb30c26cd526263461c739933364dcc792f604e132a15f5a4c69315ac31abd8e10b696b3ca2e56957cdf0918e11e664cb59b17d4bd9d25a83cdaf2ce19e6ece999330659c6a99b384609311d243c594df1ce302509c15753d)
(br 198
(k 7 16 0x1350cf98735a60cb59794fc9191326e0ccb465aca098717239d694f4b50c11422d2174b52f618f2d247877942674bc93732e60cbd83dd81332226b68b715f226504e11722925e51b3065acbd8d896b2f69e96a6aaba06096d2d25a8605693b26c46046496b3b27445a4c098f3329e96a704d49aaae9912a659567)
(br 154
(k 3 5 0xaf86d16d2d49b93d)
(k 8 19 0x2189b0738db26c6b08e11e5e4cb97b60c2bc708672da57d67070ace30ce69371b67985d8f31c27484589b09b1c26f8bd2843a4199384d49b1236a48d49b14dc9f98157c57cad97926e08b3a4bc9cecb8168bb91b27e3a55f0e25f828e9bad2bd8c49e61ce2bc5acc791e62c28e739413a47b8c186b2ee918b499b3126a4bb98157c22c7b93f1723322dcd4aee5f87494112279ada17b336af8c49e6b396a1e60df26c798615a43cc558cf21e2fc6b181332624578b72847485d97b0d6b38d89d1312664af9670af0c2354458bf18657d691425e84c4af9372d6b491b21e1b6244853042463046f99726e1c262431ed891b30e68597332a097b574664d88f3122284b38284358b326cb59671144c4de8cf2363dcb58b5989574a095b0c39ad5eca10d52826f44591b1ee61d673845ec4d8f33043848d8f71be5ac5bb66b4861da33ca504332c58b314259c62ccf96d1b161ce109b3056957c3550f2d53d))))
(br 177
(br 158
(br 94
(k 6 16 0xe714e38cb595d286608e91e214128661cd18245d926cf29652d22c45f84d98f1622fc2c5e52cab68b28b15acf1354528e1)
(br 111
(k 7 21 0x1996d4c79bd3226c5472d60feb2821cd503a53721e1c5812d20dab695b30c678384c7ad25255f2a6234a096a2ce334578e33321370ee5a941354b28db054ca08871265a885332da942ae86784b1aa738334d516a122598631ce2c4428db2fc43c5748c89b2d4c108c8a119e07f464a189b354b29912fa668e70cd1aa5ac749431ce5f4a08a495d286504b32d595087830d0f26ca18e1334a5)
(br 103
(k 6 24 0x19914a29c6184681bc5947d0b59c651cb332a65cc7b5e794989672d431a708384b3354a15741413b26c4b298f38438c709aa5aad22467983ccd5604428db1f20f72822dcd52fc878524d895d1022bce139c2d4c1)
(br 95
(k 6 17 0x30cb71f222c428284738f72dc7488d0f119a23c74abe11630c9797f2aeb696916a0cd2d42dcc7aba55c3355f2822643488d2cc52855c3f981232d187cb1a2d46448c95f30e55c7c9662f66f448ad2b58b1354608db)
(br 96
(k 3 5 0x3c48c9430f1286b28b5)
(br 97
(k 8 18 0x5248c84515726cb89e24bc3c45790f14a3e47b8db1e616c4646f1c221e2325286f28443d2f3342f6ae83853726c7986a8e12820b6a921842282196b1eecf97f3558d1e6578a0a5e17f2ca2849895e4bc6f21e5a8b284bdd535a5946a96a43c78ad21492ca794a39e27540489693c48b3546d89514a1bc878e13345b43e96b1ee31a6c4b296919728e479c21232fe0d64597d0da4d9d25a857423da31362dc7c83549b2d45d8a56d4a10a38b50d6788ae98728e22ce106b334528f92cd5f037a8e26c749491693063a47515b594e7)
(k 8 17 0x4983b37639c3587701fd490c2224b52d238c7b96e36c57c798e93323c46a8af0e32ca2dc6daba4648799a0e71165a86a881334528f91b61a331e17b2bc7387f5b41d223c9b57ce09aa1b666aba5d838cb51e21e63c46a8db106668718718f3354af06a8911062844a88b14a464cd1b63e436d5d2ed6b0978e321e6694e0a09e65795f16e29243caf83cc738f13626044488a43d5d2d25a8a51371e20e12843c96916e3c49b92f3cc8c90f334b305aaba0b7354408b11f229c8c8e33346d8e121e39cb9)))))))
(k 8 18 0xbb16d2bc664d499536232a61ccb98960428ed79891e69b83e95f1d55e56d1ad2da5b96a0f34dca095f2b6282187302d1a6e56cb71876544fcc79412bec48ea9415b457cbb9890f3524ca96d31ebd90f3a40e2234f125465cc48116468cf24478a9256c798c796b1ee3a4bc8c924657d6d2fc43c4d8af07d12a2fcb6af6e08b69791be65cbd9b61e237c7986f93f03b8b31125a90f6b4c1ada4dc5f85b92356c4dc57c5798636c6f8bf22c30c5b965087ada4dc912b67085f98d2463c45ed3721e654a133411aca9d50e128228261c709ce5a87099a27e788c39412dd67))
(br 90
(br 180
(br 158
(k 8 18 0x2ca22c979c22da62448cb59190af3847188a6a86b455cad9412d6b29c235455cc99873125ed5d0913dccf016b5744988a6a95e2ec574b299e5fc08a6a87919a3cc45aae4bcb317b0ae9a37544563c3dc4f83b9aa1762dd3716b3464398f0b687938c5d96622c2dc4f9e21aa204e757c1e66a8e72621aab687396e234bf1372da39c798c4ace5ac3125fce11e20f31c226c7bb5e2bcb39aaa38b68a12cead8ea96d2ce5fc6a8e719eab84dcb59b93aa59c5b4ea937384f7137372788e730eaf8708d51364dcb582ce624b59933065fce11e2354af51c61c3cabe1aa39c67aae599861192e21c4d50de23470863ce11b415f11a2244510a635b5312594c7aba6f85acbe9b328657cc4b4666448de51363ccc1)
(k 8 18 0x38c17663cc0b167b857b1261d3717928e28e479ad2261e944cb330669c234d6b2a62448c6f98f1a332448c8996637651cf32bec08c18ab95f36aeabe2b681f44798727e26c8986793f3345dcf899957d6d0af94735a60d6d3a6c48bc9420479832ee7bada4dc738771e4b7035a67ccd5e4c491332a5dd370c0b5e226d19773166556d1e6bd869ccc9ad5b489ab611a60c0e23dc5c88d246c697719aaf89191b5ec5095b2d64441124596e5f875464b4e63c57cc78b6b4e4458d16d16d3842d1e6654ec88d1a73c2804c59770dab5aaf9f13b25ec5ecaf8e10b4b718b30e1e4e19bd3e2604ccaae31a604ca9f105a2fc799996ec1e66b4f8981714ca9a70f3804d799962567))
(br 175
(br 141
(k 5 12 0x74cd7971179634bd98b2eed69d71d72ca2e4bf0cd9be17c918e31765ac5b8cd17e5dd67)
(br 96
(k 5 11 0x44419e489113dc39cbf01d53d29256cdf2f2618c91d12da60459a263a535)
(br 190
(k 4 6 0x5fa6a5e41ee30c458bf4dd5d)
(br 159
(k 6 14 0x51c67c5d8b71dc469112d6346b68334598871ce37c558bb2227658d59c2e4889b10b71be39c43b1a5f817e23c599aa325812329a95b)
(br 171
(k 7 16 0x65ccc8c68d0b0e624cca7aae85749e9ee61d6515d5c45ac9b8d12864597f0cc9654f48c94333426c3dc33d8b1a23255d1e22ba3c4438d119233c709661be604e918122c2ba6a8d12ec0d19b53dcf3b163a55d06d3c46486bc78a7a5999130c1ee22ce2aba3c4bf0cc8812ca3853d38a66ada31e2fc648fab3e5b579)
(br 102
(k 6 14 0x18f4dc346d38f11125dc899995b44454917e17e4583c8c911259467844ada44c9b96e1ee22c5f81858d2ee7082248b0f2184679772dd6709b1c2624b28c49652f64dcb88811c261cc796e684524c49996353d)
(br 95
(k 5 7 0x1ce2446f8cf06a8df2e4f70899ee3a48b18d0c25dcf1)
(k 8 21 0x4f4cc9491491e4c39791493027493e13e224ea8ab2a62e4524a38f261cbc9be17928e3c9ce22c39c9e88f02e4c09367baf22f223c7496b524bb1790e713726cbc8f21c2458872cc44c1e4449ee2925e49b98127c44c772dc2dcc38489891c29e97933c26e25cf73444d47088716e26ca48b33240f2b897b1d536a7b99930e2ccc485088f1d22ccc3a925e41dc7485c9811364fa6e1d22f69e9790685e16a5373843427b874a926483dcf28e74f4bc99e29244c9a89a989332594a3a7a6f9862ee0d689b31a6a9eec088511e6243dc458738932d65d84f96e06b3dccf1a206b1c27b8e71e237cc362c6486187931233c899c52cc1666a8e71c237cb59a7192c39790c0977354649e526a214e95b4362594e133233c7898916538a61c7096d35218620c598e710e3165accf05d9ee21c2d634444d6989246bb8709c50c08f11c6bc8c58e379dad02d63cb735567))))))))
(br 173
(k 8 20 0x668e91e22443b94711639c88923066913714e10788e761c91999282b682bccc88b282b6ace2fc5acd698f2ce48cb89992823c8c78af21e09b0fe5788b0f24f91305b0f22bc6790f3345f8c397759cb70d19d328e2ecc790f17e31674c9f0ee59cd519e0f115e3ccc78bf21e6a8cf1c6668b29c21a1654b594726e384b29be30422c71843d6d5747986d1023844a8f10f31ce60aae9e85c8b7182244459a90df3ae2ec458d533e3c222cc397d5e46096d39c6c4f096b31e9e98318728e898c39b12460fe6f8cf2fc6a4b68bf4fd351652824d543)
(br 159
(k 5 12 0x5b44d9652e22e42ce748bf12663587336282708f719a19a878304a317e354798e31ee3a535)
(br 179
(k 7 18 0x1fc19e24c5588d0fe7b83f8cf1566683faee0cd3842fb1e9185256d246a08c91be06785a2356d2225f8918871be324e70cd38618f18f6342d61ca089197e5b87083cc5f9aa33c608678f33340634cd8f32bcb30e260db531291965189504504c4b1e70aba19a3c48d8f718230c1ce186ae8e33726c44098d19a355872363dce155c282ae91b37d3d)
(br 169
(k 8 21 0x4f413e444688c92f2c598932e1a25e47496e3063247492a31233c989793355d26619a31e344798bf19aae9430d528638c688c925e789ee11a4c4a49910bc8324c793e2fcd0a6e43c1ee9b9beae9492669a85745f98f356878f75b40e93246683b9aa2fcb68cf5747b96e27aa19412323c81c69b983574d690f2da4cca49190cf07111a50c4d8f155c888f32329e9822ba3dc978bf93325e3c47b8bf1ce63c7982f29a89b2da63c7baba5249797f2dcd51820d51c2ae99a3448b033da116e63c6fa7a3251b)
(br 96
(k 6 15 0xe72321472f673a263cc1be9b8f31372344d9d250ca4855c7b8e90e22e94907392332e63d5d2fa4696b2864647889b2223cd3d)
(br 171
(k 8 23 0x19e60d5d2fa464c897f17f26236a644c68da2ec334b31c65047887892a63c62c604e11c63c49f1ce9e8b88b897d1361c41d24c438aca5c58119a4f86a8cd23c7998f1762fc3245f9e248c679ee13d38a9a8e92626f42e2685373ca48c8797d1be17263c4d97d19248c594be9c561d7b5742ca9e9193347918727a5054308ca7a8d82ca5c53510f1812e26d4de9954dd5d354464cd1a24584d4488e937c788e31e62ba4f4e71f25c4c88d10d51923447482fcd51c6344f11be7b89a8cd1a12ee3255d0669191d26f9231020a719eae88139c7c86fb1e2ec574408cd2fcb889a8cd1d2c8b0e1762fc749ee38c7904990f1aa618cd17663c5f8f71a24580aeb3226cb59aa78a7a38d1b5b41d2708bf32e10f246bb9992e23c56d22260d79)
(br 161
(k 0 0 0x0)
(br 182
(k 7 24 0x1af27a1d239c918f31c63446687396e6044f44f4748e761c918e31e414712221c5b9ce3cc1ac7387928e919aa1c23a4cd3060cd122708e91e6618d11c637caf1161ce48c21e244389aa37caf11633cbf123332354c913d3068d8a387f17b31a51c8f2f262c1f57709e9a918463cdd987604649c2344989ee13622463c3896e0ee578bf04f90f17e5b8c21a22443891a0878f61846f4af136664d51c69e9e21f1354d6a82ae965)
(br 181
(k 5 13 0x2ee3469e93113143c749412fa3c41955dc9e90f354b75742ba43c989bd5254704d5873026246fa7ac6979)
(br 174
(br 91
(k 7 18 0x11118321e3dcc917633c5f8bc87703c9134dc384c49115249f19e2fcd51331ee1970fe9b97903fb5e5e4748e332aa48c18e721e3b9aa2fc678d110f13731e43cd532430e6a8d12262fc678e346c3dd7d5ec4dc1134dc918f75dcbd88b3549ea8e0fe3c408c7711631e3cca3a7a5f4cd)
(k 8 21 0x9315e3dccb9650c195e6ec8985798f306648bb06c4b895e6ecc391330263537354678bf18337c7ba6a46c48c9a837ce904f4df33e9a8c919f1be899aa6846884d43287b0de1d21eda13dc5d9863342346697e9b83dc2344d9aa4f45da6e48c688df19e09e9c69b9c2c784d489b2e63c9b9a11062fc68a1e27a2f2524878f117e39cd51e60d491a2fc889aa618618f333427a6a9c53858718f1c637cbba36071a626b4c3b16beaf633215e2e53507bc121d2a491b27abd87b8df60c2f21864126ad7b4dc7995e22c8db2e17b4dd7d1e2a389b8a492317e292604f08f10bf226c7af617b3dccc91351c24623c6f8bf282a4b066a837a594e990f342c58685af0e161de15eca0a7a179142708911122ca9e99a22d89))
(k 0 0 0x0)))))))))))))
(br 66
(k 7 24 0x36c6096d1d26448c8f114a11955c43d5d0db1de2dc7996b3322fc719435a47899a1372e248c99855ca99312445292321e6c4b88cf1c61be9b9626b48994312a4f4a48898e30af9d26344a9923a21d2704c6bc2324a10e31429e933574c13229a8d1)
(br 74
(k 8 22 0x17e0439aad1ad2634558db1e60778e11eed1870acab481bc7b9de38557070aae54ca4b1a1b643c779952b64d8f330c55ca990f17e5399a11b2926a9e2264a08324dc9c53da368324be90f11a33c8c98330cb58c0a7a50c7199527e4cca4b1a56d350e310f17e384cd0f239c469951e22465ec59cbd94926e1ce21c6190f17e4dd772bc748398a49a919530e63d8d2ee1c47488f0d64883088f26e2643a44caee1acaf3c43bc7485b97b4cc3c44488f0c31d236c43055ace1ad8d22c7099a091ad26686b1d225c5d8f71e279824430c6d916359360352d22242e8b7082c086348b1e63844d99a5988d01663a47989b0d63c91b30ccd324d516b30633cd0a6a26209b24661c61a6256cc939a2444c4788cd32a4d53d3055d)
(br 174
(br 102
(br 190
(k 0 0 0x0)
(br 106
(br 80
(k 7 17 0x7f18626c5787b0c2229c148c5f8df21e1165ac3ccef089384c389b1232d6caa925e443c6d8df19222c3ccbf32e10f3bd9556c33c9187b07f0f62d212cc91c610e186705692cc418f319e19e2eec086357cef07b19e2bce130eb38559790aa0fe3ccf730e0f637c618c926c0fe61ccb98f2ae4f8ab10e1de3d91631612c4589b1c25784888f36d37)
(br 112
(k 5 13 0xb722c9b95b2ae1fc3487b12233c4d90f08b1665dc4d90f26e4fcab)
(br 69
(k 7 15 0x18759c4f8b308626c7996d26616e21c9b95f5a45a49999b30e1ee3bc2d2245ac6ec41ada31e1448915ec681fc289372b64ccb72d64443364dc358391865b49130e0fe2dd692221458d2fc39a316b49874dcc782d9870f255cb348c634ab)
(k 8 17 0x418b36649f8f719e106bb8f305b1ee224ad8bf166918598bf0b637c478911c633d8f1230791e2578e319e37c748bf166524af9675ac37c618b305b17e224719832beb68718af56ca49920e91664f88f19e3cc5f88783c457aee3dc79a8e09fad23dc748f11664f9925ad6d04886482d08633da32ee6f8f157c3cc7b8af0bf4cc48a463f827cc904488f0ee788c910e56cc326618636c3e8329655dc59c5586917e2458d1662661f55b5a43dcbb98f10f2361d251dc31ee2fcc357c30c3fa6e5b83a834e5dc5986b1e64fccaad21be1ac78b0657d6d3245e4ab97b1e23cc7ba6e0488d62d219c7885b1d45d8fa2be6fb1e32a3bc9b8e91e26255b0790b623c5b89117630c9987f07d3dcc48b948c9b))))
(k 4 6 0x5ac22c7508a3cc1566d96b16eb48e1)))
(br 112
(k 5 11 0x27a4dc4b8e728e28226c9b8e91e643caf354518db0db3063a49e93f05527a4fca313d30643caf13d57d35)
(br 179
(k 8 19 0xc10ca604c48f106d836cbf37c6b4af88d3122f300b1a5042d19d3322bc739952ca624b49112be0fa5ec35a4646c74aee0f639c458c30f220c4682fd6d27e5d9e628221cc79230872bc748bf2dc2d612ca09772fcc397b28e33c738db0bf0f35044586b2bca115f24639c3c8770af9892445985a49126662457c7b9ab2d2c59877142fccdb2a4585a4d4abe2ccbb0d89a9714918bb226c785acbf1ce51cd895f4fc66caf92331e67c2fcc79763245981e4610ee35a5ed690f72ca70c8d1652fcaf5dc3bc5d866cbc99923619c910b47b87b8e711e2cd230459893025b55f0f39b532a6656d302b496e0b6b8a48c7b86d0e6af86712e23d8715f30e714b29955ac6488988310e2642886b1690d61695e3121164cccd8670ca85a5f8bb30e2bc9186b24489b1ec686182ccaf5ecf33c4d5)
(br 96
(k 8 19 0x918988db2beb48f104f95b14e5e4899be28e55cc097b5f40aa1d4cc856cdf235cd2fa0f2784be9a11de5c862d7d6542f254c559772f63dcdf2fcc093d0bd93e56c5f85dccab5e664748912ae56cdf0ef2ae4c45e8db38ca14dc5b42844984994737c9105ecdb13e3bdd126c1372f2e89420f72f62ca73ba25b4df30c4dd812fa2da4f4c0972af8458ad8b93064f8bf2be1f29e96d48c1b637c6b1661be0ca2347d1663c8f09d22fc26e6c4918bf1c6ab86f99f31e48c798bf1c6bd98d4c4b6820d3717e5b5e526616d3a44f89b27e2fc7194612336c5f97d56cc199224626248c509ce13e8987797e1de57d7d33d35)
(br 72
(br 104
(k 3 6 0x6f8af0d636c778f3)
(br 94
(k 6 16 0x2b62e9650d648c2fc2a8b726ebd8d397b28e186918b75b4634bbaf26a87889b07388b0e21fc8d8cf10ed19793549a8ef27e5d8a30778e312e21c738bf0d65e44f4c597926cbb9aa4d4af)
(br 154
(k 7 19 0x16d17e264879130e70d23e44c95726256cb58bf27e6d8cf1860fe33c8786ab326f8a33060bf146748b6983226d78b32ca22617e33c599831866f923146e69312344fcfa9cd0cf2f64fcd526248ca107491a4f41ac6194244cbd89b96d14e24cdf12333caf)
(br 87
(k 6 14 0x27a51c4d8e30c30f226c691067785a4c7aee26ca08b599b2ee444a390f69c739235b46341dc4196513622ce92dc8981dc3f9470969b8e71be1ac39d6d21e3162646186b48cbc83f86b2fd7b)
(k 8 20 0x6f88f0e72ec2d0bf1de57d7716b31e444918ef0bb17e17ec58e322660d6d0ef2da48d791cec682d65f8ab634bb8772461161e44f44315f26ec69773bcc31e62d2194d19b628e444739231b64d89e9130ef37c13c39977156634a49112463a626e5249e96b6349197757c7997e508789130c32ca48c738f30f32fc6b1423a48d0478e71566f8bf1e63bccf07788f28e43cc39814f44d9130af8ef2ca61d8d2ee3ccbf1cecb8bc9371ce22639c918da1be3b8db0df1e638c73836c9b0bb1862fc8d1e433b0e46c67833c738bf2ec5a4df21eb6af632e4dcc596930e1fcc786188b0b446c3f8bf5dcc683b9335ec1867498d5b40f27491b31a28e50abe1d2284c1a7e11661cbc85b31e21c5ad8d23c4d8748e71490f130c792364fc5b44dc9e9692da48d5f2d663c8b2ecb7)))))
(k 8 20 0xe627c2cc5089f0b45ac3dc2790f5a4ad8af96b16535ab485a3a4c303eabe624ca99716b07a9e843d6b38a63d13634798af8ef16e39c748b30fe4d827a918c096e63d5f0f713d11e2cd2331e1e4749772ae60d6d10f56c63c3ccc795f2da47889a1e1fd7b15f21eb593f17e5d83d8e7116324970279322ec618bf2923dcb48498f71922dc9b09b96b6058d13731656c3c8fa3cc31a43cbb9791c4648bf1d21e56d07f1922dc3b23e91316e2fcc197935ec685d8bf5dc798d487f524c0889ad235a2fcc19130d626ca38c95b57b2bcd5))))))
(br 154
(k 7 16 0x37cd096b1ee6dada464c1860d191ee4c489aa651c37cab97f226af8124be8b9675370f72ca5b48c8e750c5dcbf9bb2a638c73a921b1754ca99d1429e8b886498b126b68f72a62daaf8cf8c31ee57c8c99e38cbe82347b9be1666bc989626042e4cb8a15c5372260ea9813168c93133636d6d2fa2beb58e326e9e861cbb99b1ee4dcbd9712fa6fa865258d)
(k 8 20 0x1672e251c5286d18259459cbf97d1c2634608b319e54ca3af618718956c7099a04795f2b6d198d15e5e9bd06d9f2668b7355690508d52326683dc4f9aa5f45286d2f408a4644399a5f8db1f236251cbd87930e1b63548c99a3e43c4c157c3c4e71c2ab81de1150f17e4643e444823226c793e4578f72e22254717e21e384be9435956929246ccd37c1f5604de9232be594d526438ca994307c91955cb892326e26e5a4a18e116e36c91aca6694e2b655c7883c557236384a199a3022d26687937a6a8a50788aa48837a3dc70b463cca18ab2ca669f22e23c43555732a3058d029581334dca92b582f4d89a932a524b89bd35541)))))))))))
(br 82
(br 120
(k 8 26 0x5598e2665d86389b1662ec9991763413e0fe1844f8b62ec478891ee638d15d431caf1331764589995b17655cb795f11922c3685d91916e57c8d8931ee4d855c87aeab6857c8c9890c75b54906d51c7b92f58c3dc8789790f58d8130c43c8d8810c24c443c9991b1ee2363dc8baee644988612f20b130c30b124d88b97757c229432320bb43ce08f73bc4ccb29c51aa0da8612f2ab85d96f21e46cc3525755b464499a7e2361d262cc3266908908bd8af2be382ad9371492422256d26261b021861fc224a3858889242618f70c2654baada4c4719191de1aa6042297532a9f9162fe4fc55c309372864fd650a1aa6262bfaea1220c2b688927e4659529c5fc3f96d26622c5792f32a5949088f2865d49f8479de6883c96d07511243c909d24c47244856b30e6c54305396d0f2605492421849b23222e624618451950ca8c88b0c2ba82d97518e1440b64bc8f1164844287514e634b728668ac6668bd)
(br 160
(k 0 0 0x0)
(br 156
(k 6 16 0x614ab87f19e59c388e118250c30c748e1194384a110a0c8ab62fcdb0df29a8785348791711e2fcdb1beaf8ab0db51c678b293f2a614657ca9a467094322638d35)
(br 112
(k 7 18 0x10f192254488c8891061524a719136245822447a92244d89be192244458952eaaf832457b022444fcba8af2924aa6e3442621446485b2363823d88b184588ba88b246c08d111b2be43cab142be8a48d13222848105b8cf156324878d518450a321172c67446114224629d810a722ec68559be9e999)
(br 177
(k 7 23 0x7b8f330ca190f1811165f46f9210df57c0e91aa329912fa9190f2dc14ea497d12a2049080da5fd0f3226f8f31ee6186043ca924c58726c46c6d8678e92425395f50c689193345e83c90f10f68c1723cd2315eb58de88b61ca186d8879d25f435430c638b110f54c8d96e1b623c9b25e33d8728610f30d5f0c32843086f1c63cc3dc748a71e638d370c32325f99a0e32865acc110a464bd03e46188743c3f8cf2862fccd37d3d)
(br 72
(k 7 15 0x1a23329e89a8688b699a5e43d286908989791de3a46a99d0cd534664908c14f47909ea625dc19a4d59143c4f4ad94d1de9b8ca13d226484c119a6147794226e3549891a19a535190534d52da899793021c64647b850c6ab224656d0f7232a699a03c9b63a46f91336245cbca6a6088c8e346c484d127eaf8bd)
(br 66
(k 7 20 0x1d4df21e5cc9b9653247c93328e4f454cdc98528e2928793313356c9e919304324508b789b0aa0e4c696d2f2285754c438cb69310df664c69211192841be508791f22dc8ca6e064911246a488926216d324b2a422f23bc799732462dca19312daba845102308778f7262d883ccbc931286a49911e48ca9a6684c4c92f25347791927a5e8d1)
(br 94
(k 6 24 0xba1a48b97514232c38c9baae31c6794713e30cbea624cc909132b657c879191de6085b42a921052284c12323bd3d)
(br 158
(k 8 18 0x1952ea1856d48ca19191621aa43ca19191e4508f31c618619e5389f92f61c5f92117532a485912867799a0c327e5acdb1de38c464798879de50c9099a6083344d46a87d1826556d54c26c77967346654608d5242a39830db62c23477ab66f80f23162cd0f11a3dc4d9be264559aa0cf2866f8f7116668334c594337c7b98219e264e30bf23244c2c48c8558db0a4484611c6045292484c38db43c458b137c7b8ba921304cd1aa21e9fadaaf826c6d98318e2ec579aa1b407f2426f88f0719426c44a8812ca5c4358f9674599364647b8b7334464b892106fabe51c638a71ee38d3530537)
(br 166
(k 8 19 0x10f0184c92f2ba97d5b45ba9225432ab695b0989be4446d8c3162254e0a1e4d85dcc69b112a2ac7ba66a18a19892ae7a4778478e33026245b9431dea4a6e2ee3a4458f29651b93223dcb58455b5812eaaf8312ba9432be08b8c337c718f326ca18af5dc988879793bd492846c4bc8d89315f4508918918f238cbe9431d228498a92644811233443dc6da320d1192308f31491e6115814fc1e63dc779920df2e643cc90e915e26a59ca4aea55c43d7b15b10f51c4c9bd2aec89332866aa260a717e5b4999de0fe798e9116668d10c715e234778cf0e9192594cd48d21)
(k 8 24 0x17e6d8f31de37c878cf1761842be6488b0c25cd530324df176af85acd5b9a8345cc6d0c210f3256d54ca38b69b1595131193024dc2326d8cf1be07c8aaba867a428993154c08b48c8789311e6d8f31de33c5d4df09b09f11e25c5f9b637c6790f10f38c1be5dc619731c6ba837cdb2a65ac658bf1c633c649231e66e58d28446a624655706f8e31e69b88d2265ac9991950c3a46d91713e28c3cca98a322e23436c8888d1e645cbcb1a9b90f4fc306879192664c49b8898ef16b2662626f8f917d23c8f8a11de8797926eba92151c23233ca3aea44c5f8e31be4dd5b07491936c6788f2f237ca98c298b2f63dc5d8c296d3245f8c5a1e8993f57cc1)))))))))))
(br 154
(br 84
(br 156
(k 7 17 0x4cce71ee5e8c08898cb54c2a66046f9b625443abe22e48c7399e10f36cc18e755c31644cdc942ad9c22ee1c21e4468bf24662c242be87933e234738bf322abada284a985e4a10f262c468df3222fd5b0f91be4843b8cf11a39c5e8be8a12ea0826b4baada54cad8e73855f30c2ea06f8a32f2ba85556c8798634c56ca195f254a397d27e55ce12d408d37cc59915b47085e4612d4b9)
(br 92
(k 8 23 0xbc9733726456d1c22d5532621312fa1f4c32661e48c8619333048b838c19e4393d26e28ce15d4b504c4c143cbe9372321311ce28c9b19ec388b2b66f86091916ab892155c54c9e9871a63cc899310464c117e6f9911e634c98aae48c70821e44d81384b55ac0cf37c99819f06633d8d34cb99371be27c458873845196a2343c8c1232ab92150c0a196a4dcceaea709172264845e4909131792daa99772b619ea18a18e121cdf57c304698bd11a54c1be6d84112a1fc998988952f222cb521e28c439c24653f)
(br 94
(k 6 11 0x26e57c738f70c12262bd3104c557266739861c639c38ca98cb28e43d3f2664d8911732be4dc45ca307b86b324ce8c315b33a51cc09425f44fc4d8af50d330db1a65ac6587388730c30c73a7a27a4dca155ce1)
(br 159
(k 7 16 0x45cb99424f4b596d11a1b65ac8788798326cc91f21824f4e30c919634c7b93d182a984f44a9a616d2e6ad86545bb1660499aa628456d5715316ec38cd8af166b5837d8157c4f47386d93d1ceb68336ca86d8e626d530d245d8b34c65862ce71f24dd315d4e1)
(br 112
(k 8 22 0x62c9b8cf266324c28d89952e643c8998b2f26998716d2265244a9855ac2da5244a91f30c8b16b4f438c3787395327c578f713633a15b284be977534b58bf9772fac595318b30e10e2d93e618b595b2462bccb0579ce3dd431be07526cb98df2f60a326c3988707394e2845193322e37c9f32457c9e88f95321c4a8a30438a35b4a993d22c4dc6991f2be48c6bd9109f23e37d312da0ecdb0919361ecafaf66188fab61535cc6f95f23e4f56b03a8a10823244385d26c51828c9b0e6bd89e8df1a6b58f92cc23e0df4dde530c30c5191f27ca18e71f2be8519310c254c618d330e11f5b4bf95b48c48cb591f14312a698c95f4afaee2be60457c919862be4f8f92ee2ee48d7d1b339c36cb5973246ad99e18634ca685d19e18633d870c326622c739535cc324698cf3b26e57d23e04fb36618b31a62d4a997f30e63d371f2c583991f19e62c5193d1a65dccb55d75)
(br 90
(k 6 15 0x19e3e9311ce24257c124a38fa39cc305d4c1a62ab898aa62264c47393e4d8b697d21e54c9882493639c8716d23e5f55b11f1ee798ab8ab89b2b65e4909872626f9231c64cc9b889a8657cf9)
(k 8 18 0x3e46f8f317539c5985ec43834c738df6349e99930c8b942988a38f923237c678e722638d5f0699190f72424f49891337c7992330c1c644499a1e2fc7992321d6b15e1231ceab9212f244d5b08c88caea4f5572426346345b52144c98873a66a9830c5faae44c1ce38c98adaa987c8f35ac578b6a4246899899a422345198d0f31cea995b1330b9a423dd4d26e21e39d5f043cb98b713a61d81186908731cea987192156d1326212a3cc7386985f1be24c4faea11a3cc518e73921e43cd210caa626e45989f09f1be2cc51b7eba87993121e2cd915b55715f2a636c3d890ab63cc2be2be718f72e6b58738f613e1cd5b44c988485c50739170de0f65187716b33c6faea98aae4388993117b1e647c91860a62ab8618f31c6ad844c8f9be3cc98979266a98ba88793744c428baa62262a98e327c17f6447198713e37d310c254ce726cc9)))))))
(br 78
(br 92
(br 156
(k 4 11 0x708990b6855c8b8a21955f384ae9135f43c991)
(br 175
(k 7 15 0xdb0ba25436c611ce34c9e84787f2d458836c8795b2424794344c2d4708ba8db0e11222fc698db0f247d5d242a985ec48aba485470b5162176346b598b33a1ce2d4c11966456d55cc308989118e1fc658b5574878b69533222d4b591e5e436cbd8b127aa394327e56cdf)
(k 8 20 0x56cb78b50f21f46daba4c42ba6e4c88b543cc091f2423cc998c084f44a91f184b538424247a261c22d53154c30268498839c6489f184b53853f08f1965e48f8302be93d384610f22441a644cc91f232cb50db2fa0db23d133049093151c27a32cb526208721e2443c91f27e60c9b1162a660cdb2faae8649372fa4fd5b0e1226999be0618b517d1b6c0931574659c2304648909de2423cd8d0612f256d3308c93116a2c4e14fc22c709132625f4ad91927a4fcdf5ac18236d53242a1814639c479c24c49eb02624d085f4988515b4c105f9863244a88705db02304e72d42d45881fc951322fc589a636c3057d1960ba91f2625f55d604778b13258b0f92622c491070aea2fc9887093137c58aee1e44f45f9772621864c413130c649c2308791e6bab2248557)))
(br 156
(k 8 21 0x31648cbdabe55c73afa574a995b16a0249575b57d2ba54ccb0708f918e32cb52fa535130308bc8aa254ae9733841ce44cc29c2148bf15b2f25cc5998b23e48c6995f12a5f4ab92117e5a8ab8738b50c1b72ad9792ba5341a4534a38f93dcba97916aaf8bf14d2c56d226329861e409130cbea9a55cc28ba95730632c69860cc31a6fa8589752be6658b372ad8488b550c02e8b1674e09c2304c0ae650cbea2650818637c6994756ca697d15b2464cd831ee7094322657991)
(br 87
(k 7 18 0x1ee5e5192fa709131aaa398724617b2de6a8c59811ee0b534e2dd812de9e87b97951ce11769b9730bf1763e5315740d0b1651ccea7a2fac19c244c44cd52e647c44d212662ee9bab61aa0c928c5b8b327a34c4a88f1aa19232c5b8b51a6306c09421be98aba9f8908bb262a185cd6d0f92f2ad90f27a63549)
(br 96
(br 119
(k 4 13 0x21c51cab8b1136649b921e28c9e8879961a4be921)
(br 187
(k 5 12 0x1131762fc5748b8e72a650c5f473aae4dcaf857513122ad8879f26f921)
(k 8 20 0x2be51cb9931266ae869ad62da5d418e50aba4848c8cb262a9834d5d2be2c490ab63dc51c8f9232e64c4654c29812321b627c658df372b685aa62a986f8f32e64f41944588f0459ce3cc7ba8e2662ccc5afa2d44f8459be32d6d55c21e1564f4699875b48995337c918f35ac16cb989f1a62322425a97d372b6ab60691a6c090f29248427a1a57508caa64f434aba03b36c9e95333639cb998b23e2cc65aae1ce589215b55f30c0df5bc349b9232a99470df2fa4855b0df0df2fa2d49e90f2425d43488eab88789f2b63186f8ab23239d5f0ad91926650cdf1ee3e51315d09f3ccb588b2fa43c6fa624383492121e1561962ac5f93721e4389344c1ee4f46f94243c5aa622c4910f323e4cc9893f24611331634d0f19648c8caa62c41be50c558b544c9fabe24632c5a81a4dc9422d458a62ab85749994327e0fa47c54d31306ab9be6484dcaf9be48cc58f356c9b)))
(br 100
(br 77
(k 7 19 0x90a8e0e157490aa6242918fa05fd9d2f2604b69c2ae9211ac5081f51b657cc19c2ae92154d8b06d87508a2d44a9c244d5b23e524a18095144a6aba708b122650c90a6610e1dc8f87d2f218439caf9c1306604b684512aaea7e050aea2545a9c2ab81beab93f0d69c9246a99b660cbeaba2c531)
(k 8 22 0x28c4f97b2a66d93321e26e5fcc293344c7783546faa62a62dc6a8770f6254518d319639d0f23e48454c658e72be485131130d343c7391f196c594317919f5b4be8df2426c55b15f14639c4a834c6faa628c738dcab6baa7e1122da28cc581247ba86ba9c232c90aae5a854d793166048891f06db026a4908309a92423591f2224483bc6f8e7144e882d4ab6c4658b697333a32c6f9b11ce358a9881082bc84dc3d8b72fa5596b06d5b44dcc089f1475ec6b09ba9a1b5793dc124be81b49f2a6c58c09995b4db09f0521bc5a8df1ce30c5f4db56c1d44089b8890da7b8c09b6508878c59731acab8a11172ae60455b0e18b4657d07f48c1863d95714e9b82858b2f2604e728c2fa1cec0b164a9c2ae8ab98109f18d33a5d4a9849064d49790b787b2ae67cb58a321e45c379b62fc6f90e10f17e37d5706f17537e5cc9f21e5dc798bf0a728d3730c6a57d57531))
(br 111
(k 8 16 0x1aa3e45f8d32864f41c24daae18e34c55aa61aa34c34c61ada1aa5b51326ead84f443881186b68a12f644cadabe23e54c9993d0558b313e1ad3f2ae28ce126244d811960d517e5a834cbb8a326270816622d371a6664d544ca118e17926e34c57c4f4ab60cab9c209127a464244ab2d445ada21e9884dd132da5dc9888793126eab95317757d7b0e12be61c878bf22654c8f9315acc30bf05d48993d2da619c231d1926ead84f44f581464699132a64c4cb15b13728e34c6595b384739b6131362604e15f55d)
(br 101
(k 7 14 0xee899792ae4fc8f8f31b648c879771de08908b102c590f1144889988b2cc1457914629a5384f90f30c51cf0917030d19226ccb160451863bc51a3234d8132a1331a65cd5b2f245d7712327e34d312841832268c973262249815f4e1)
(br 77
(k 8 24 0x4589e84fc7b2625dd5d2920f657cb695d12aa996a36c2922ba9e8872d44a81c41b63dd372855d2324cd133541192546a8650f24f421e2febb96d3023bc5ecc18349a6479c2355475743848c921070aba484b51a623c988ef54c4851f0a12fa1ec9b8913325b4c19ab1aa4840439793855d242a396a30667cbe97521e24236c73a265dd7b012a4f4e12d47791923eae92154c13d226674b69c247d5d2423bcd357c1aaae94d2429994930c08f5748f8ae92148cc30478973847792134caf86647797d62d370b53166747787f2f22f2674509462446d9ce4fd5b0cc8a6a325f4b693112a1ee1ee618d526228cb307986d0c2254a99952ee39c6343984b0fe185750f712a4c55d0ea698a709e97b0fa244f721e39c3a98612a0e71bc47986be88708707522c4a9465a9c2485570898e7354bb089917266464779aa638b1)
(br 67
(k 8 28 0x488e10ef22e4cc8996e46409e94726e2443d88f2d4e11b6137262382b799f27a708f730247ca11e61943c84a87b11629a51c9e93727c47a32ae86aa4226e4f4ef0a397327a558ae8792d46d92129ab682a667c5094d27a8c8b52de5f4988d523eae9215ac21e4dce15245bc60ccc97d1835dcb996d5749091356c13719d142ad89113766443d792faae9c27386d88c8811325d48b0aeaa64f416aa9a26508356a993d2fa1421e4d55749095624243c6dad61530f6709ce56d5f06d93d17730256ccf89e8be5088f2da4c4e104087b2b627c3796b0da1020645f0764c4479c25a92155cc304cd1327e6a97e2c4354bb)
(br 187
(k 8 20 0x95574518b103847c8f717e5987b9421f55d2864851318e17b2de4ccc19c12f23dce12422f23dc3dca11aa1943c87b9812de6348f839d5d30a5bcc0a262bab68bf2d490aa6050a9a6acb68b50f7354bdaba48547077889a1e3548faba484384779a648d6b0574ba9565ec90aa6af8d697d1ce0a33850f2bea49862ec0d344c7796d33a5e40de5099f2f26749194647c5daba31c90ab616a0a316627caf8d321e254b998635462cc89732b61660324a8771aa29c4f8a31ecb53845892155c55cbe85097d14e17d5bcd357531)
(br 97
(br 175
(k 7 16 0x1a11372ae7b9733065e46d97d18d18b09f2ea36ccf97d1229babac08b10599aa07909e5cc5f9422cc8caba166878d30e12d661ca497b1ac17d21e70aba4848f1210e12b65a87090f2ac3293e8988987b9565e424c114249e15743167b90f1c127aae95b384b516236c90ada0c59ab28e2eabd97d574ad8b1384e7)
(k 8 24 0x4644888c9a91ce27d9b37e708b79990f9654c4a7aae8d489e96f38408f5ecb99792da65dad3062dc7b88793e8c86523e484574b78574b79c239d130cb91f17e34c35aba4856d2d413e70a62a9846439cb53847794d24299823c698d52de47c908ae8c724234cb790f2d4988ef54d6b09e97926e36cbe82d4ca97d4dcd59832d613e23c87a3234d1317b2fe5e45a8db5b55d0d548498a8e2d623cbe96f1ce16b3850f52417b11e8c9371b627c6981127790f11e8c93714e27d8b08b2d6b69313844f49b97314623c13e39c8b11e4dd8b06f17e31c3848f0e10f24f8a35b41837955d27a9896a48557027d8b2f270848ca327a60c6d8d313d29ab785bccf97333a464699c23551357490817e34c449735743c96a36c90ada47d5b))
(k 7 16 0x2d68c91e36c988a111711644c398f72cc33262c34c5f933604122d4933785133540ab2b61fd8b0be738911ee1cc3dc2ac5b855ce720450b162da5acb995f06f2d60f6bd824c7389522d8b55d81048caf88a4dd8b1e13ca3dd6d2e611962c50ab65e55d34c5184cca48f70a3973574d33841ceae92256c4dc999491ee56c7d2862ec63a262a644cbe8494c4b50ae95b2860b729a27c5f98557cf735521))))))))))))
(br 156
(br 92
(k 7 18 0xbd17328eae97d2ca2865ccc89a643c48c9995d0898a2704b995d30a226316aeab65e457cab85d5b431650cbc96d5d4cf2d4e102346f8c10c1112574c69a662c3846f9161941943088921ec887096a1121945a97eb6aae44ca9861ce70d31331e43686533e33c6d8bf23e37d6d0e724670ab616a24221c6f94705a9d2384738df56d6d57cc3)
(br 97
(br 173
(k 7 19 0x912842ee748af196384328db5b419e2bc5899d11ac39772264cc5e54739c14d1755dcab97b33a6e4c49951b6919475b4899a62ea1a61d25e8b51b6b6b220498b15b4e918961cdf05885a8b72ee21df515e509b90b51de234698c399e2bc909915b58b0c596a5346f8698e116a33a47ca697931c738c88b511a6fadaaf84cc5dc91a3e36c6f95f5b4bf)
(k 8 24 0x1c2194468910aab98489731a61d25e8f71c2a38a397930e47c91aba01cd731466d8cf18e0792fe485232ee39c6788d1de5d8e11be21e234e48791d233cf28655ec61d911ee62c2e648cc395d3a4c690f32233c708ef1be69828cc687a574368750f71d25e8652fd6d55c06b17634c5f87b11632cc58e15b5572d45e4b985588d1de43c7085355728e1deb98e134c48ca388797ac8822cd319e3e4bf0ab87d11a21ce917e484658cf2d4738df5b55f06a47398d11a33c6ecd348cc58be98d17a5f83a523316384b521eb698359422c6d8c128e2ba5d4a387930e2d4749ce31d53))
(k 8 18 0xa18c11773523a463439d5d29aca8cb2863dd531be0cf1b65cd5361c0ba8af2d46f99e266266b99822fc574d339d5b05b15e15e53854cab95f34c910da37c2aea193322621e4cd5d28424657ccf2ba4cd7d0a197f23e51cc29792da57c55887316ba9232ae15f28e4fdbf16527ec59d914248c5b491913316c195730a0c5a8647ca3abe57491af23166055334cb506d822d5f08a1a58b22637c589a624624c2a86994267848c6999e22c998bd2bc2bcaf8df2e66e4cb56ce1)))
(br 90
(br 159
(br 112
(k 8 17 0x37c6349990f5ac654439332323dc9b8ca98530e4f4c6b62c58879192f228c7b8df13d61c784df93d3a69b85198d2d65b5736049884dc749732ac2a655b16346684989791535bc3dc74ada0da1a939aba92a2857334c604184698e362c7b9993823161edb130643cd5119074aa667cc19a63547b93d1f2b5aba0bc9a64f55d1430f71a630655a6e43c8f96b604b6aca0b98be6997f10f26e3dcc189e98d23ec09361ce3dc3dcd30951d213c518871ee4db1613e09f2557321e21c6fad6ab869869b32173214bc9193064f4d08913e23555d1191f218316e698e35758b56c332336698c912a21c4f4b68f7122598698f91925bb1619b1be34c598c90c9362559eec08b99190d3352615ad5d437c558dc9aa1ec764ae96e3e56b19956d5f)
(k 6 18 0x1753224f4c196b21e38ca395615622c16623ce92445788762c0ae8772cac3953324e721e51cc19360e70e71c64d9470e90e25ad533066493e15d1167488727a5b8bb17e3dc7c8cb))
(br 171
(br 144
(k 5 11 0x16b0fa7488119e37c65917266312724488f93429190f)
(br 197
(k 8 23 0x47cba9d23dc6790f19615b26633d750d319ec3833d7531e8c8aeabe47c5757321e0913dc478d32b629d371990de6349895b23e346698a719e5ac5d5875941ee2053721e33ca30d30d51a69b8cf2cce10e117e0cc87119e4f4e10c22fc79aea28c599861e4748f7074986af8c119616b6ec2a63dc49b764586a96663c7988134d6d1811c15747b8c19811ee10f5d4b28f7302c6a6216623e27c3a59321e618cf10f1d2708f708130269ada32cc910f0cf15d57cb990f3847b9c6057c478a34dc8f9864d8f92b639c47c7b9162b619e23cc334c4f4b5aca5b57d)
(br 72
(k 7 17 0xde24c458df3558108a2345cc918d518e7493d11e0e2234bf0919ee43c5f93d21c40834cbf18e15d1be26cb59233a4c330632c9ea622ca16621c724c309b30e66c8f2a650d6d26e2329e98313d12a33c43aba7085b4e126239d91)
(br 77
(k 8 18 0x21e21ebd8cb12319660c8793d05d8f21233046a91a5f43a8c926243d6d30c4649b92330e123604a118327a31ac097708b1ee6356513d5f41c49eada61838c4ab1a1d4c90c90ea29237c74991166324509535d4ae8ae9c105d604cc8c95b4d30c928c1845946f1aa1e6598e31be2da3247493e0c95d4aeaee12a2cc748752321f4c082ccf71c45084911e618a35ece10e08a30d313e28d771c67093756c2ea2cc4f87d2da22c4384592a1d25b45d146708b693d2ba6053116d1161743e8970e95744f4cfb020fa1ac9f61c5d854c28aea34c749aa738b697d2ba59457cb297d1e430c1a6369c23cc6a89f21e4dd3d15d30227a31d31254458708cb31a438c107098730c658c128cb9)
(br 101
(k 4 7 0x1be2e645c438f7246988d3)
(br 93
(k 4 7 0x8f3543888d10239c38c4691710e33d31)
(br 92
(k 6 15 0x14647c4a8385bb30647c798e334c4f4ba8bb9c2ad8bb824c7cada5f45f8951816341e44498d21c30c678bf3049e8b612a1846993d2623d8e35ac18627c519c24dc438bf18f10e2fc8fad656c8b)
(k 8 20 0x748a31660a31cd7b0878f647c11e29c458815b4d310f1d24c4e30b6b3e47c989be5cc59ad633e28d5b07b9312b65cd6b195302322b59a32fe574b986995d56c3dd6d1aa3d8e95dc6445ad3d26e5cc5185cd6b31a1461dc7b5dc748498450c919e3e4448c10c2ba98111a2643d83d9813065ac458d35749e8e74c42ba3e56b2f62345ecc111234c988304b58df2f6ba8b5aba748bd8bead62053d0712f647ca304588d1be3c865102184988712fc20437c40af61c22cc8b0f6478f291924617e37c3e8458711c28faeaadada6182fa664508e9322204d197327a618a7384a18c10df0594cf20c6a8f308f99e3d88b3843229883dcca993322664c919e464608df2fa43d6d07488d18237c5d5915b55f30c464e08c13126c4ca97d22e4c53d17eb5837c67afa11924614647d7530d6d56c87))))))))
(br 173
(k 7 17 0xda1f44495d3a4408d50d08bf19e47d2336e6446f965372464afaa651c574b785bd4313d2da5fcbeaba738648d35cc1227949e947574c88d32847c9191b12ca2ec1aa64c48a86594748c314234cdf57d130ccaee10ab685bcbf9c95257d2f22ea60c6988c96d4f45e5471d217939c438c9306be8749235cc2a61ece939a9baba70866ce71822ec5c8e32a634261ccc8c11d2133384798e954c8f8e35749097d2be4dd8b)
(br 175
(k 8 24 0xc11722dcc597d0248a1122708d09823ca66d93332aea2616d38270a4643c284e6831ed7ada2e4e316617f5b4509ce3a4181332fa9cd1d26a4b59a75b460d7f3842fe113352c09a35acc19a11d2b68b691365cc323e2fe9b8bf9b117234c718cb5e45b4b996b17247cbca1e1d29097b51c21e4dc458e31361366983dc45b164a9831d2ae85b4d0b9e0f76a4c5af666c4d8604d0b9e3048b022c7d2f6719962fd130302d49aa13d2f260cc9b162eabd9733845e474ada31cb7874cb7895384909736ac8f8cb57412a44d751a6879861971165bcbd89b0d33165ece116f2f24dcc3356ae9ce0d33845e49b9863a44dcab1966f89e8b797530634cc29791d270b0ea9833cbdaba44c62cbd98661c5b4df06fa2647ccb5dc64cb597923ea487486a9be1f24d8b71562ed43)
(br 161
(k 2 2 0x8c921)
(br 169
(br 152
(k 5 16 0xf710e5e4c5a6e5bc918e111622639c7084f916604c319e47c6f8cb0e72fc2fc9b91f2e660cd3)
(br 197
(k 7 17 0x3a55d242102698354618e95746081736045faba6a9165ac648f70e35ec65919022d7539c9088f17e32c718718bf16ebf9191eeb6a262ee63c9b88b1a628c2a87190f33224464822c8c93e23ccb9ab30c3dccf10f2e63a4d3574e108c90f3547382dc5dd911ce6bc74ada70a661ce3a422cbc98d0851225fcd097930229c7b87b99e27a698c6b32ae93338587)
(br 77
(k 6 12 0x37c659ab1e639c6a9190ae91e2925088799246474a262f25ec618bcaba2547488c8954cc8f9c2186304658e326e458509791d2484d310f1921d4538e71f23a46049b93d2ba5fcbc8a338587)
(br 101
(k 1 1 0x123)
(br 69
(k 6 14 0x284238e92465cc478dc9231ac8f8878b58bf44c2dc798931122fc358f75b443d2135469844c9b90f30c5f9723040d55743556b44ce3)
(k 8 19 0x638bf19e03e8c139c7b9565ac5f91957411e55a1e3025ec604d899727ab59c637c2d62d6438551a625451aea3526b4509a11b11ee359812f20f726e5cd7732e4f4e39132fe558b98d327a65cd897f11370474ad6ae83dc8c8e9325330a32f234e5ac44d7f5749993d61ce110f2d62ac6f8635751462d69993d1771792ee44cab2d6ae9c21732f239c388791461546f8895d42ee3596f047af2c08df4cc06123c518b98fa5596b1d2ae8878df30448c5f9911be34d215b4c30678f90e621c8caba37c15647c6f89514234c47979302ba8a31751ee142698c90ab44d5d2667084a86114639c6f86fade2321be3856d4cc37c7096d23eae986ca826e7493d10eae81e4b6aba6045f8df44c47c1be8996d574909860393e42ad133049107d1be6045d45e4c0aba4cce11811a628c0e143c6992323c748e717e051956878e92662eab584621e39c678bf5ccc35b4b9))))))
(k 8 23 0x37c678f90cf6bc3027087918232c7c8df5b450aea1be304718449793541be5fd0f0e1464b98e36040df1bb30e21cca9863e4509c22fc658f35d4bcafa999b127a126604cd8e30c32de6a8f70355db114f29a72de7082de5dd931d29b9c118233cbe8cb1a65acb691917d0d53064649b13d1ee558878e92fab588b1192fa699c221e5f48c865cd497f1166ac9b1775ec4f4bf88b2325596b32a708708b593d2f6878e95b4c31c11964646988f0479831a6704bcb027089e9193823a56d2e5472e64c55d0c31ee5bc3dcb79c261ccc8f3175524919835945751f)))))))
(br 112
(k 8 17 0x26e1654f4a693723c22cbd97324633cb30b691e6197718f22653459b0655c36cb698329a44d5b19b11727ed6af22264dc4ccab98627e438cc93f60cbc9772b66f832c5998313f2f2d48ce13f29a2488f2b65e45510a1ce5e48b28c19e4793327e2cc30c378b311329a478618ca94d23d5b34c950952fe4fc1bc4fc4592ac596d2bc3549f86707b27e2f436c478c39d22a94610c37ca9854d372e633cc311356cd313f13f2de518431812de698c085d2dee8a7a1aa5e43a48995b34c30c4788728c8b0699e126e748cb3024f4679192bca1)
(br 159
(k 7 19 0x5c8653620e6594c19b1234e91962f450869c6998309f14e2bc4d992ae845c698f23244daae3dc65839c57ae67189b9be27a879470df18d6e429c6f99232c39ce30df39260c9b54c27c538cb15e34c878df5ac5ac9e8f70e31925ac2fc91196ae90f2340e73ccc78e35ccc18df036c8713638d5d1be4f55706d8f313632c6f8e35749eaa65ac8794260991)
(br 72
(br 200
(k 5 15 0xb795f48c48ccc9332beab94d3a45e854d652ee34c8b9472865349996b14d266b995b2da2f513)
(br 80
(k 7 16 0xe70e93529b8cb0e71a93ea22537232484a1a9a4f44dca195f19e30c659be1d26656b0604db1d22f43a4d519637d5d12121e634b59195355305ece71a6aeab63dc4cc9e98d52433c5f8899ad24660c1e42f460d995755727a43c7b9823e531)
(k 8 22 0x13d635571b61f23cc778bd1ce2cc5f85ea3e5e55d15308b3e4658df0a38df574b598b0478e75755328656cc11ee898b696506f9472b662c738cb2ca1be39cd88c32ca2ece91828985d96518232c87a62ae855d6d242dc836c9eaba1533a2ae8f726637ca193d44cbc8b1464684659652da4c4dc9191022c4b91e44f419e989136344c4d38e72ca0478df44cc11de8caba0b298563442b72575211941de37c7b95f1e6194e48ccb9aab9833724f432c7ba624dc898634cc9730d6734d326631a4ccc10bf26e89a422f63cc6f8e733232c32c9197e1a689844d7324633c9e8cb1f29890f0618f91ce32d1308f89baae7491324633c878cb1f298b9aae8ae96528622651c9e94326ead9492bc44d191331131deae9212f40c1116ab873abe0e95755b17e21c6f947372b694315d19643d312e48d)))
(br 96
(br 92
(k 7 17 0x8c9893026e4bc98d1bea9947054c4a8d30c26043ea32734beaba4cd132620f91c6ba92108c86508e24c4d89f1beba92131a23445ada878a98e71be51cad8718b8a8e2ea605532b689abe11a62451923123484dc88fb026341f46527a0ca6344692143c6e4c097d196439190df1e63e4918e71d2ba84dcb6b1a574634ea9235c48793d2ea98aae1b94c543)
(br 77
(k 8 18 0x63cafaba5f5372622be2425d4574e31923a513262a39492660a331a31c909b632c648df1e63a437d5f0df0d62f47c9852da1be1ac4388f14eb78b6989484234e68a71c62f55d2323a5130e32469886fa66a986f917266a18ba9192be37c9e94709f22e0df4655d2668993756c2ea23c4f86d0de5f4e92ba22c3290f2323cc2ea22ce921e464be8bda8e698919472a61947790f19637c8cabe3722f438c5d47198b43c9199223417488830c8b9b69190f11a38c5e8719924f4dc9421865b45398f18e5d4e94c557)
(br 173
(k 6 14 0x325235bc3bc6997b1bebb8908e91b61192ee6fc73b32648919a6ab88ca7a51c324c5b72266be95f16d1d23a6674718e95245f87c8bd36262cb68f09cd266738e32faae9211a61a66145f8f957d13)
(br 87
(k 4 10 0x678e923e48c26ea391f3165cc91931574b2943)
(br 187
(k 7 14 0xae90f54ca19330ab9472fab693126e48caf8d330c242624b9aa65944cd132620c744c6f89088730c9997b2463255d071853aa64cd132e64c5472ac21c719130c3246ae9332ec30c899531c63bc918d332c3a491854c98a1e3e47b8e91a6574a18a4a328982f252499ae66497d28e34c2846991330e634a99be21e484ef30d6b)
(br 161
(k 4 10 0x1be2ac45adaaf8f926639c98965)
(br 163
(k 7 14 0x518cb5749993102ac6daba43cc32625f56d05d4b6986ab979156b98d1973226af899834cc18db4655d2ea6e4899310cb13e60c368ef0f92da5f477aea878324798ab1a647c678ef5d5735ac6e4a980f48f2e61f4ba95d11ab69372bebd921)
(br 175
(k 6 15 0x21e465570ae88d2fe33c65aae5e4a4a461d224291890af2a987c8e221e1a3664d09192d6ab93d5d4738df1811211961964648b087ada6c4c29493026f83dd8110f5b4c354d13)
(br 181
(k 6 15 0x1c65ccc38f71f23a51310f33238c2ba649751be33c798d30c92ea36c798df23233c7797d1a6b69864f5570bc8cf43c798f7057489ae6649d23bc2da5fd0f38c2eab696523e5e4df1a64cd53)
(k 8 17 0xb78f731e38ca4a6e0ef1ee634c48f908d1eeb7a4634c2ca2256f3168785e56f1a6908c692111a32c6f9161d238c6d8bd9375741423dc5fabac08738f71d22fd6d16d15d3824847137c658b68ce9853825ccb6b02b78618df2de26e23465830cdb17e21c4f8cb1ee8cabaca88c8e31be32c8b44c07147136c799831d2618e332432c9191a11336c718cb1be5ec38c738df30e6489b97334ca14c44653354c1dc3783c91e0f23243893e24662d751ee34c498484388f218c698f31de37c8b021e23d951ac67a46bd823cdb1162cccaafa4cc36c8793d1d23363a55d11e2fa2348724219eba9761b633c918f332c1ee23c4f8d31266d8538932ea23cbb03c91f13e37cdb2ea4f48b0e718e43c4789f19e37c47cdf88b11e43c678df6349e94232c23c1d4a312638c6789713e2fc33268cc1aba30c4f94243c30c718a722e5d8cb0a121e32c7191637c874c557))))))))))
(br 137
(k 8 22 0x5dcc58df4dd5d29a0df28660d3728e34c7c8cb0cb1543557b06d93d3169babad482faae95f1b6a394360415633d5f61c05b8e930ea18c330aaf9a65fc5f95d21eb5836cafa8eb996518104d87b11a6496f1562ed5f1f2b68718bf2de998bd9c12de61c19ea18c311aaf82c43498f2f65dcdf13251cd317e3829995d1f2ad8604c90e256c4dccc8b690f26e1f4d88932149b13730c7b8cb0df0f917a9e8ba97f2ee3dd3731c09b0c6ba9923dc5f8cb2ba3e4970df0d62f56b16b5cc5cc31cf928c354b98e31965ac8b0f716e5741ee5acadb9a1d21aa38a6490f1f22aaead4826c6496b37c5b98b1f2c086f8f733d8754c57426e5f465aba2eaafa8e4cc13657c5b992234b28ab0fa2d656c8f11662d5315f13e26e61d710438cf13eaf96b1166f8f950cb9)
(k 7 17 0x2a88d31a5d4aea466448787548b96f11a9181a6c8aea5bcbe88d57c998c082ccc59331be43d753aad588d0df28cc91f2a681ee748f930e32d2321e37c778cf2be0812fa1d4e90b784fae657c4d97d3a4c919e37cc71761752fcbe8b596557cb9848c878ef24c4d99269aae1d22ac8788d2f434c43c08116e3dc7ca46748f2c888d1560df2bec89cd2fc37c878f33241bec888d12365c8b0519d23e4c890f5cd53))))))))))
(br 74
(br 90
(br 113
(k 7 17 0x1531531fc97ac616627c5b8478b307f334610ad9a66549b87b84f2ea1855f08f15e6549b8b310c811692a64bc9b8b18cf19aaf8b72442ae51c10d5b2a6698b183789316e4e4ba95d5955f26e0c8598cf19a234a914722e1631bc5599e334a98b498f19a5d55f17556c654baad61812d66997518f2d658cca832b2a8635262ca084331a2fa50448969156678cd2beb39c23c4608b9)
(br 120
(k 0 0 0x0)
(br 99
(k 0 0 0x0)
(br 96
(k 3 4 0x1312be44ce7)
(br 112
(br 84
(k 8 20 0x27e51ca98b798f48c30d5f2822cc4dc919411162cc6192f68c0e644cb393f34c9b8d69893623355f0be1942b622cd339c978d69b52be44c228b319e6554108b0e66845b9861132ce698c325e9c9311bc2f662dad32a19e57d7d18618b22d572a650462ca487f1ce17cc796f28254c6793148c386be953282614baad6c68106114598e723c398aa30a39c108da0de46c5d21c0c26e4a08c18a70738c3106698c2c29315a48d0931ce1eca18870ba4c49b)
(br 72
(k 7 16 0x9789789b2325ad472a62d6c58e195315362d5b2aec095f1ad3125acc58ad8c315f2d66c43961569185186a08335111695ac4e4810b5832678334c093f0e4ab04587f62cb72ceb28a98b493922245cb5aca654a0a8608c95b6544da4635ab49372be1672ae56c4dd63654af85d15b2be678f61e626d53282081066504b4b1659c5989b06b30c6691111157c064cf5955d)
(br 64
(k 7 18 0xd315e379950f31dd11a2c6be98935adcad211b064559a912f10c7998b0b49311e63daae0c5ac679aa6ba94918b2866a4b191927e4c4ca82be63cd31ee58d432ae4bc8d86192f16cb393f1574c48cb4629246c9f859aae0e718633c8f2325d55b1170b1832678cd2d657d4315f25e2ad670e74c46f5943cc1bc9f8cf17c4e4d89191b158d672623ea464252d23624dc9888c8cf2ce4c4ca9a968d650512625d45a4393355d)
(br 102
(k 6 11 0x641c8ab0ada6e634af93e2d29781dc39986b195309893e6542beb49490e5650b49a97745a4ca9f5222b28b2a62ae89889f16e63451)
(br 178
(k 7 16 0x1b90ab08a2dca48c318467cb591711a58c3aa309b91562358b16e316289310ba84da2658c611722dc989860378323899eb482bd8b38209b0f62ac38abe4fcd319e0d323c4d96e9c857c8ba724c4a08f359c0cf5bd432ce4bca98679c155c2ccb59674fd810ad91b15654cb198119ec78ab8cf5ac7993f26e15630c3889b2dd5d)
(k 8 17 0xc09b12b657c4694102ea9cafaaf8ba88d55ca08b58ab524b316e0ab8216048d845272478b302f8f323c5f46b2c62dc5d459abe6188d1842d630c330c22ac33c5593f26e57d8b1165047997232a0b739ca99475d49c95f11a0e21bccf282a187392f2467c53108f0919311fc710612b62ae51c9895b2c66057d116738d698f09aa089891a08a5ec468b301c9815f4468c22e4988baaae35a11ebe88b58cc3028886302316ba95b35a0ca2acafb0a58c988e2678a097518675444cc58f31163889b2625bad215727eda98525e48c39c578979531ce48ccf14732a5f4c35d462c2e446a469c95f28217257cc78af1266b41149fac62342c6614baafa23455dd509a6b4c098615621cad82ad8b262234d68e267ad2b382e94116623431e5acca89362c4685988d0cc6118d1e65c8505952dc56c1849c88d35a2e52323657c9f8698d68e22e4c19472ae4fd8105ca464fc8d94158d67063dd5184389114c55d))))))
(k 2 3 0x38261953))))))
(br 102
(br 104
(k 8 17 0xe193711644c44c28b3ab485a4e118d1debb98b27e8c9230619c21444fc979435a41d42884957471ac62d25fcb994926e7045a49ba864bd7d05104791f36c578c35a4f9022cc59c28c9371c64bc4bc8f27e48cab0a99894fc778af24630c1866992358c2ad776442c61fc2dcc4aeeb393f26e11f2f623db9524d48510db0613841ee21c6186b0722d8af0da28c6922e8c85a4369c25ecc593f26e2de0dc368c31b64fc51a325582a4308c308f186a9849030c693851907a14430ca38f31c62a657c855a4d30998d20debb8db2ad910db3e57513f02043a9b645c61ad209122e5dcc68c3195911695ac18b50c3a9135a49f96e08f50c9f956574909a648d65)
(br 69
(br 85
(k 7 16 0xa993744c4c43845c93151c5f93725e2624dd3f1372d64fd8b0f31a64841a93154c464c398d50c5941c6215691ee8992157c788718852623ca7a0b64cc16cae93314e1dc9787228c574908a33a429c8984cce16448c88991916c911131e54d)
(k 8 20 0xb589b31656cd31b60d315e78ac63bc70815e2dc893847c8c115255c3e4911472cc778af8631171ec464778318891224856b22e2e4d50a70fe11724237a2614e1fc208b915222428ac61de1fc6a8b926c75054c9197d2ca57ce158c1ec6347ba32145692425b9a61aa788778db1e61a60cc228ef594a98f925e48c830d52323c41a648cf322238c8c8f958c988f21752a620ce113724611e3846d9aa465691e23bc384779751e24c4262b29195a4b75753d03d8538a2b48709211b62d64882d8ef2243c8644b18650f25cd6951cd51691b62d2b18ea5740a9654779864857d03187b112708830f22623a8888750fe5481e4c32e65ac998a229c242618852dc578ef48c18635435461912708f90f22a40c362ce124477a32a68574a98f724630cd51de5f8244f115238c5f9311c22e487))
(br 83
(br 120
(k 0 0 0x0)
(br 95
(k 0 0 0x0)
(br 158
(k 6 13 0xc70e118231c618574e11f2ca91e047aea31a136ba95d54c2444495d594e11c66980dc30ad24c41362dc69a6e4c49194332a489561e4878ef)
(k 8 19 0x7085fc7c923292be9d20796bc7491e2fa3e58b0a91a61f2c597f292988709a92925748c99223e23c62cbf8490a22247c8791926dad21f24dc69818b61db535ab48a3266708e9192a18708f91d2c883a8db156224348325435a4c89c62d25acbd92305798f2a627d3727e33d8b0e12c66d8309a1049136649493a45d4718e93826a41e91e2d238c74b122ea2ea73d8b0e95dd912320913625a4e116911262c4291936d1f1bf23644c4fcb78a996f3258b1d225eb18f916327e46cc78cf6045d84657518e2449989d2363024653f1d255a86ca80e14dc8f9b638d690e12425a45a5630e961cc089b91b0fe33c8f92f62c7199216921e73cab931384bab2229257498a221a65a52306987536c288e32463a5890e11b66443a47c93f4dc36cb493748cb70e90ba9696443a9a6169302705950f23a4c950d6505d57703dad2ca8d350cef))))
(br 153
(k 7 20 0xbf21e1ee43cc58e92e6bb8578f71d244c9b1c23bc43d3f0e105ecb789b1e637b2a1c2354b30c313f26c2cc4d92f1e6bdb1656cc90a48b793f1e69b90f3841c64f8d518e3cc7b9361c25b89f88f2862dc87922558799430c243c791953a43dc648c311e43c578879c12f65cc3dd77604bab222fc2b65d58121e7787b87f16e2bcba8d5316918292be99108a70a62a6919)
(br 174
(br 152
(k 5 10 0xba87088792326e384c330e26e1547091b35260491aea5f54d)
(br 177
(k 7 15 0x11431c7b8bf16e3a43906d1121bccab8211f1bd3f0f309195f5245f90f30d4d0a4859af645c1534f49f8dee09aa154f109f9b68c8a493f30226c8cb1213615b31e62d4d1bc21e1fcbb8deba8c922e354e10f10c227e54dc114927e51c4db12385cd0eab2a56d7d)
(br 159
(k 5 9 0x912d2378c933243c32a1c89b195144f29191d232581)
(br 112
(k 7 17 0xde20c518af136166398ab31a54c47835e56ce4a8e4dd1331648c62cc353463cc195f2ae2be48cb3b4626ca985dc610d230ca4a9a6657503913662cbb862c9e88934c8798645c2b66653759431e9b967312ca80ab4f58b33ece9cd079947674e690f15e26dd509bbc2664c09cd59451c42b2a28ef29c11448cad20551ee5984f95b352464baa8e524749921b53e21a461a6e5243aa9b9493027045a4c36557d)
(k 8 19 0xc90d648c1b448caf87b13e2dc8906d07f16e664391d2648695241563dd8911f1663dcc92d20391b43996930d471471ee44451c6f22e54cb48f211756c444d096b55c1bc5d8490d4224390d2e0857d3723e2925ccad9472a61d2c59671ee15f1ee2a98646c6c479a2e47cc90afb526c43bc749a96557d0a38f75a48f9490cac48be8617048ca9a2ce28e8b89b8ab31659c3189b0b726e54ca397b45d89147186b48a39b51e42f659479072445c10478f71666a8b70b72a6788c34f430d4d071b2a7057d23236d13)))))
(br 120
(k 0 0 0x0)
(br 166
(br 97
(k 8 23 0x6054726ebe991192ba9c21662461eeb388f1921e831647ce13861e8d36545fcd199f1472febb84bc54c979eeea91f1f2c59951773e2c8aea2fd6917d16f62c51cc093d1a662cada265dd1b13723e6045785f96b2a6146bd9c15dcf30f921e2245f4548f96548f823cd55a408f96b1b4d1991384d318e14932270a1e1e57514960430270ab611f51ca498b3cc5f8c58878b323e60447d47654c958c34c649d214947c1a62fd632d2b385f8d362c1924dce12cc175464409693848f0478c934ce90798f75d4ca89e8792325a4c89373166990f26d570708750a2605d50f23e4749a9292324c8a622464dc878f30b1a4643c9b96e21e26e5d4d32366259109b91e2fc5992323eb48488db2222dc918ba94931a749363221e4604b491f34c559232b62fd5f0d32d22243a9953256509b1d2594be8a948460426cc38d32e62ec749532b655c5d56b5dcef)
(k 6 18 0xa192317d0f62fa798e31b633cd30553223c93713f13e2f62ecd30612ee79ad232a5485b8e31b633d890b72ee36c6487957c2bc678db1140439c647cafad2bb91b27e2dc989563e45f919))
(k 7 17 0x1c211b12226c3d9532922bc4c4599491375a4caaca709a61e444c5d9c62ac908bf0b38f755c2ce5acd1aeab48398af2cc488ba837aca6542323798d26eab85b1362465a41dcb3abe33ca99373dc909a61e45bc5791726233cb59533cc5f810e27c6798d2a626d81262594e10e19131a6709475a49095616e2743489115226237a1e3bcc3))))))))
(br 106
(k 8 27 0x8b97726e0cf1bc2e86d0e24dc33c5b9125dd4106111e0e151cc5956899630b7172458bf1b62ec2827088f2bc06b2ee288ce85b912a09a616cc318e1864d832e1ac9189b312a0ac61fcf314d2ee60ce68c789b2eecb84497750426ca693732e2eea095e2386189b3bc8f8e9015f34ccbb9aae9751e436857c3486d34c559332862c47c8b92eab48689490d126613734c4d9c6b489e8f2488bf1920de63cb28cf1323dc5f90f1921926244696921e6186188d1729e80e6594649236044f4b91e430891312aeac69084898b1366445f8f321e3e49e8648f917e4f487a263bc44c3cc878e71a4488ef0d198d2ee3a4e1089849244688e9524f887950426c5b992ae9192742fc479411321a62dc578710f24f4998b386b0d3137595890e22bc5f9221040e627c638af604b3035a924f499af60358324891e2be2645d8699164cdc10892341165995b2a63a4998411226549b574f1)
(k 6 14 0x579473c47c8ef13115e738db1860459a62bce71e221caf89b1de38c575193043c43c48c8f71863e5651de488a09132c631258cd488f16350565272644e1))))
(br 94
(br 158
(br 66
(k 7 19 0xd888d18215254cdc8bf2463a5311691ee36c748ef2eaae8ae90f11a1525ec5f8cb2ca234ae9234c4234b915e2c6a18ef1d2539191e206d87f19e2ece71f21b6c295257477a820c892222cba8af38c5f9411d2484919191de3c56b)
(br 96
(k 8 19 0x468e310e6c4c08ef1a62841b66389195d4c45896d15d3a22da26ca1a2645c45cc392f13e48cb38872865f53116d242b58caba8698f10c21f4604ab8f11a64846d0788690fa33c748db2fa3284391a43d315945b427d3122e5f58d12228e56c779432bc1b4458244d48aab287887b8af19e21caf8ca1e234da32daba8e911a6344c439c6798f1d238c6daca5b439c2be328f91ce50aeaae86988989131cb48af11a2dac6ad613650cae94eb1831c4786533e66448aba5b519)
(br 72
(k 8 21 0xae991234cc9391f248c8c8b19693c41132d2664ce9e26990f1f233cc31de0d327e58caf8de4e4e10e133e5a4918ef2623c4b69915042d6a992f18e2bc5d89317e34ca38b716703785b0c63dc5fac65b4498470f66989b30c1962ec578b70ae872619e22ca5b5911176e41ac9b23415f2f643cf11b609b11e0a45f88729a78ada3e4c31c645d690ae97b1a623cf11123e416e34c0d45d3c46d8891f23dd132840ba2dd8d0b915e0fa24ca38c3246788db312aea820c0b1a7891750c2ba32d673bc0d6b494118618425c3086b11e4fccf8c359c9b96311a1c634caf384d5)
(br 84
(k 8 20 0x16d18e384c317244c989411412da368708af2863c432c6787389306f12e51ca993633cd315e2fc9ba2e2462fc899211e2b585f8f158c1b925e6d4af9c2b48a31721532be284419c238ccb19e2fc778f10e139c0c2708b90c587b10659ce132c778bf33233d5715ea085f8f113e28c678ef1ce12622c4f8cf1de1b646c8b8e728ea69372faab857c6f0f14bc458af19e1165fac617e3bc518cf2be39c78ace618be89f15e1fcb18e72261531f4a10738db1c21c2b194730c6256b286c08b58f10f130cc38c717e9887389b2e457c9187f1c650c698988bf5a56d08991b24654c418a11c630c5c9962fc5bc718b71721c644caf17e698c71e23bd411d575)
(br 112
(k 4 6 0x14619431a578a12be618ab)
(br 152
(k 5 11 0x4093f0250aa2d6204195d465282698cb1c60af48c9f9132ae21c15e698ca4c943)
(br 36
(k 7 16 0x1b64849b9532b65bcc68d52be0f10c89652722a932c096d61c18e2c44c8d33c4be8db5ac1365aca38c70bf15e5ec5d8b718e389aaae81326a9e24681162dc308d33c4d5272508b58c714e6c43e95d46431a6c4a197535541)
(br 87
(k 6 13 0xda698cf1d20e26a98d25e0ad8c73c48caba61c9794322e286a08354b29810aa264719e21b56b44c3549c8f131a1e21b491919574538b49192464846986d30c574cf1691e233c3692f28663874831cc31c678ad650563)
(k 8 21 0x469192823c42ac7898e1e25d84786b112698ea8b32ba166154748c72ae2ec6104a6a86397b30e7b48b9410a11760af8b722c638616a4c08bb04590f18ed0ada78aba0534b68aa6a8e33c4368cf08b2363dc30937286518971b631c574154b68c096d5f4408db26c5c9432d6698698d53322c440a322daa0aca1412d631c36812651c551c62dc99574f16143c58d1371e225c738788970da22e43cc71b62e49b16b18e1b61a4388ca2256d0508bb11e39c719e225c6d86d57c22c638890da1b62049b1726988b8db50ca0aea8982e45531a18e2ec7894e1e233c3698f28e36c4b8e714734c8c88c972ae86a86d8a12ec25e1aa2043094243c9b0de638362788bf19e6a93908f5943c4ae96d5d439c5898117e2e53721e1ee33d4734c2da1f4be8aa6c4ae8bf16220473a32618588c71760bb18e18e2fcd31d2618e33c56b0309aa1760de204c70da32cc350563)))))))))
(br 174
(k 8 22 0x36834c1c44cb0223c8b0825ec5d87d05d3a22ec8716e78816eb3a8e4cc5f8e4997312a083c467ace3e4b291a5ec22c2dca08bf34ca10ab9a61412f66985a1e22191e4889b8f701fcf1244448692dcc709f0a092259d4d0da484a395e28251cbd831c3f9475fcc284891e282579531471ee1222dcc3afe24251c6991a2bca9b3a2e53726c2bc5c8b72f657c2ce594ad92248cc4a8254c1bcbb97b07b8d311e2fcf11f236c74848afe2ecc302d2e53706196b2461f4f1242638898b929a18ebf93647d630af18e2dc32c738b7126234d11d226c698bb17515e31c7492313634c5d98614133a2bcdd88951cbd9531860a0a262e9ad2ce5ecc5ac60ba725850b39e2ea839c578d3186a3b8a48c8f8db2f248ada0bf282788f91b6b493f06f0e716e594c285589b09630c5ba8e4dc4791144ce1)
(k 7 15 0x266658a0aca644ab88d9b1266bd8c48aa2363dc658930c23e8a393323650463ca38dab68ab96f2b650cbdb0231a614bf9bd3021f4b6ad611643cbf8579411766c47d302ba89996b2ea45c698bf21e9089989318e2bc8d8d32d6464236ba96f2464cd6d0d331263497ac637a2bc8c81ad6937a3a56d1192b61b469ac615e3bd7551c2be26d4704f8cf1362bd471b689a42618e1)))
(br 66
(br 90
(k 6 15 0x1691d259448d6326e669193cc98823c398af1562c62ac599210b63f99a7183d8698fe235131be2dc7887887d152204e7)
(br 166
(br 144
(k 4 9 0x1772363245a47893657c7796d3163623c591)
(br 104
(k 7 17 0x6d8b126e5743e46397715e2cd8f1161ec8b953137236778c59e1382ad8708df1de5b44890613a1843496d2ee0b136c8b94e28cdf9572a631c77850c289c214623cb695336c835d438432c2a616d630be47cdb22e5382dd690b70648b0f622e4445d86b1a42c61842d2b196e18c3a96d5948c8408632da58cab98d54c8f0f316e16e1ec5dac65dc2ae70b2214727e1ecf31c637d6d1630e11941496d5949134c5a4799ad3165b4b2a4625e1ecf1)
(br 177
(k 8 17 0x11419223d5d22e6d81bc4d8cb09d19e1bcc9574e130e1927199106491919e8786495d1532fe4f46795d21ebaabe1190a2574c693633c488cb2da438bf37c1c26795325e2c45743d8f2184c8854ca39c234cd09491024bc58b2a5085789b0d338c3e9e21c61a62848116e2fc8c8f910f0a132263c811f24645f9be5ac4f44db821a62da47c5f9232047c9c13cd690890f621c588611421be2ec3d88ba46465691c63e43c8bf1e22dc8b0e1162232645750f9246b4879079292594df03c8df464878e321c5a4ba87f23e43c459492dc34c9199e35e47d5d17e3c4a7)
(br 124
(k 6 14 0xdb0df3162dc4593f2ae384249172f28c89b8708df2ee04b0929fb2a8cb1a27e0914dc9fb2a51cbcaba23e5e49e965045cbcaea2454328e8c9370baa3257ce0a7e0e128e8c9163cd69)
(br 178
(k 7 18 0x1e6162718a493737c29238cd30aa3dc5f8b72463cccf020cd337c559b63bc7044fc9b91118f0b727e45902b48a72927086d95f33e5e4458bf2463cc9faba0a20e11de704ad9a91242893e1e431c8909f9c23bc799531bc6d8d305dd7b3663bd3728608e1ac9f84f88150ca4abe17e2ea5bd4323e4fd6937c13f2f6644b49c23bca193eb58f13243256d)
(br 202
(br 72
(k 5 14 0x2049997b2ce61c7b9ad31aa99911624bc50c8c8a38f11e650c5b8a734c3c4f7236bb86f92f2466b56d)
(k 8 21 0x28c9995b2a629c699570204c935a9bb62684b3aba2c497829234c34851574c68d89128c8274e11be2bc69861284788b10308f15d4bd937142204c913722eab87b857567524408274699c23c4a15cd13099aba1cf2f616647c9b1c65e4c91427850f0a4af650cbc8a49112f25eca13729b89b91723647ca18c1a66286509b961c37c13637c248ab23e54db13c228e46ca99c13848b91157458a3226e2ea284b9a8e5e4e094334c4ccf10779e246c5f87994734cc3aaebb88c9230ea33c6d8e11923524cc81342b689993f2da5d5910718f311315e698bf25eb68878bbaf2674508bf1e299828ef89e15b40e8a104f88f08eb696763c5f9be1232662fc7792f5b448c1ec239a713e2fc97ada44c58832458578bf1e217e6f8789e115e5cc5f91322c2fcb99913c22ed3f6b424654cc39f11b62fd371e659c2ce7085dce11151957569))
(k 8 20 0x1de3c8450a9b526e519342054d493848ba321c2508cf1191e513069a6e5ac5b8ae9420db16e9b8d344cb6b1623229250c38c69942708284af8b743c5f99e3cd770918d338430a621a93c2248b583e8df54c6a4b3aee4c4afaba6e450c9891335a2c46995309f0c2718f31b60b5947306d78fa2d6b395b14250cef1c21bebca920c21ec0c9a12924080c23eb5262c98979342b69920b692345c459a63bc8c86ac719313428b902789910649871de5b4a38fa42236c28af248cd88798d31790743bc26ebc8a12e650cd19c299854c4f8610a2284649c233c30ea986b1626d9be0df13e2fc718f15b4778e1162459a10458bf1e2bc9b12eed699120569)))))))
(k 7 21 0xba8f92e22dc464464e288a5943cada4c416526e6f96b36c678bf0f23cc5b8d30d31061e4048b2a6da324bc6794e2fd99066ca196b36d191c63a479b1ab1821e6d8b71de8c86d1d445ccc93721e40830416e3788b106b18bf93f3dc6f89f07b1c522460aea6d8ef5741631459148426e4bc879b634c778df1621de3e82dcb18812628796b2462fc798589231564c4408b734c2dd431deb2ad20812ea102b1b2a508f1)))
(br 194
(br 106
(br 180
(k 8 21 0x16b0ef30c1c60dec592212648cb187f59c358b31425a8690599170d2a395f1721661a459cc08692ea618b958d210451be7c8b695f31a64448cadb72284cf8c79f53362d6adb022be7a4ee92f1e66b42cceeb1e60cb598d58ce111307988738451d130de4796714163451cc695f6049982f647a26655372a631c2be9e95328e06b4f4b395f266634a9b026f86053d2a65097905ac9191ead95307056d755471725e428e6246391375567167444998899794dc3a659c648b9122a39416544cc4dcada8e26e26e70451daf2ca2e48f1472cd3d2be5e4384c68c72be44c99acec08a99c50bd96b2b659d472a657d81284b5057c358c724513142788af857ce095b0d2478b351cb3a421a237cbc86ac7999b3dcb59110478a122c3b8454f4b54fd5d)
(br 112
(br 174
(br 155
(k 6 15 0x31e48c9b2d42acd494111a43c8f33a2ea5dc48af215b2d48789119f31256d632ee504a101ee34c4516e24c4685d4f4438438b711a2796a24423c7ba26c597b)
(k 8 19 0xbc85e55f2ea39c479231d2a498b1491472ee48c309112e638979316fa8a49233e254d410a091e6342925a9d22da54d3d05a9d22823365ed4723d5f15b28262ca9ae6282675232f24882d6af95b35648d493163aafa85d5992925b4f8a821a49d1d51e657c2c6d89c93129e973147362594f8a82b3833e56d4730e59cbba463a4878a3abe5ccc583a4359231661136bce09a1116afa8ee6b02183382624b78e198b30e704c496f1ad232823a4438c097b3dc2ee58cf735250462ccd98d382684a0a7a5d55f08ba92b990f0c0b1614766541352b39420492824e8f7246a68c086d0c09490da5aada1992d457c50b021363cd637d4a08399530da284a0973054cafb025a9417358b0d8aea2be63465ace2be66cadb023cc2bc4f8b32222dc5d4cb5cc870af96a7b8284e488d19666d5f4f53f))
(k 6 9 0x1633aa2be64457c89b727c4a0b62284a48ad8b32ce5ac56cb397b0f31ce4584d9910c25ecb32d6b1861d6352581))
(br 182
(k 8 24 0x2a658d490c3ac6525810711222c646cc311b0ca27438879226a49e23e41d239cca96f222a489eab6292af9671f130256c3a5d526643c4e8e718f2b66aca08f134c3a5a31671d24447baeea38749732ee31ca0aa626650454c912221e257c699471ce61cbd9664d88797b2d65bcb398d09157c5055319b2a62fc6990f2ce6398723c3489e8db2225040df5247c8f23440c29e9832ea31d5f2cc524c38b715357cb9933282444e9056cf115e34c6fa8e1c116a3c93a5ecb59870c39173c5632a60723e46d987282878a09492ea3a454c6d94131d5f23c3cc2bea39e2444a0ace3162924cc9d246348998870c09d259cb513a62ca099261810f31a61cb995f604c4ac65a9412e4504af88d2ce2fc3ccc924609d326af9ab3dcb9a3eae85247111e68c3291718e1e44d8879860ea9c130dcd6054d0c08695753f)
(br 119
(k 0 0 0x0)
(br 177
(br 92
(k 5 10 0xee5acbdb021846e45ec7b98d23d210b72461a66344da7e54caf8625cd16e9b83a55f24659c79a7a5ed5d)
(br 97
(k 8 17 0x5246d8f90b33a4a390f09e96b2a659cf11d260c7baba47c644879376241be3dc748db51ca991f21e5cc3c4b293719b51cb590f4f427a51cc591f48c23e3c5475cc87a9a6982dc67a4660c6c4a688d15d1a6cda8e4bc3e5530bbaba64537060ccdb3e5fca39e2a483c4aea9ab984791b1ee2cc3591725e54d65195302dcaf60c19492e62a9b9312d4981078b52604b98c090f2f6a68bd86399b21ec0a7a11e2fc878df22cd35d43a632c8d96b1b65fc599a31a347c74a927042fe604cf9a9242a497553417666cbd9a66bcb59831d26643492f0e98cb5747b8df0d0aba6e5a93ca68c9796b1233a4914f432cb99831f27945e4748e997b32232c878df19e3dc9168c8fa8eaf854c699835bcbf848abe37c5bc382508b31a123c7491b57cc48af9370debf8624d313d57cbd9beae83dcba9e248457c9091b4f46fa9a47c47c9b85d4349994f4a69c123e1664eabea389e9474bc9b)
(k 7 16 0x1472f64bc87a9a35e5aca698119b2ca6559731225ebd86905ad4760449a421e239dc11d25984dc6d8d357cbd8af19224cc48b31d2c58524a68d498111a788e31b61a4909c11d20db574b594d37d5f1533224dd890b59e26e48b95b5ec8f12f30e54d67)))
(br 189
(k 6 11 0x2a656ce096b15f21e46ca992f3c445cb38e721e4bc9b9755342dcb59531d259d5d16b19b2d6a696730e998485812ce5d4c9)
(k 8 21 0x59c5a9372cac098705897711e5ccb8a8ee089e88f0f16045c8a38b90de46c4dcc589b9670c22e474869635812ee1372cc479772ce3a5a95743c451ca998b2eeae92f6642d668c689171bea690f05dd3728ec09c127a34662ca99771d259da90d2ae93a27a59c97b0eaf84dcd195f51ca98b592f0d257d3d65c29a9085dd6719b2ee9b9532b61729eabac487888f172634674b588f16b2365cc748aa2e4b3abe17226e6998d2becb89b86f474a8e2bc6395326e5b95f172c4a8229a0b5a7a54cce9a32ee59cc694d154648ae96760433a9e9723a55f1472be4f59709e9b92921c4b532253478b122baa0aea1951725dc9b84893765c7b973574c3a662ba46cad9871ce504ba8b11921412de28261cb7ab65fd5d25e748e098129a1411e22ecb2987306af8afade27457cc392254c34aba4785745ba6e3e4749470751161bc789411d2704c69ce4bcb30b797f16f2eaa6b125c4649874cc9b)))))))
(br 84
(k 7 24 0x66c4c4509810d6618cf2f6141362ba96f54c0f6504b79232fa2dccf8a1704c58c319e4dd5b29216f2ea37c6f03d8de6786f8ca99f30e54c6b1ee61867a5eb18699a316929258c6f25eb584e553282c685ec20cc38bdac65b4b32b667c5eca112f08a1758b5a55f1952c633cb58df25e5045acca8871be26258ccaa8e504978de63451d5f59c2beb487b2a626c2285088d39d3f384658c7)
(br 175
(k 7 17 0x6344891a6f89195d1a30866c4ae98d25eb19d23c4c305d5b92ca37d631c645c9f95d31a4441745f88b22e37cb38e3304659722ca5045b99b1425ecb58ada0d5d44dc9197b2d62cc504b299b62c508d192330e5ad63037b16b38b75a423cb28a119b28e58cb5b7263448cc69652d6228fa965574ba98670838c3889110c37863c918a12c656d692ea7092133c0ea5b4c319e38cc7)
(br 112
(k 8 19 0x16f2620c35758915d2eac197f29233659cb7b022dea998d16d1a31b131e68c6d32a9cb721f12ca2845c95357497a822d65d44e45d58d2f61463a43589f1a663c9b54c4e4ae94159c504c796b59497b0e6446b4798b398d66cc381bdf50ed98d30c799162cc61cb58da525b90c0b2a64456ca498d61c48d5d39d630c5b0e9f8a9854c9f9363cc156d7a8e2ddf528256cbd82822458b26c558b7941122ad97b30d370c313ebe8504b287b8de6346d16e23461891064c4fbba1d41d4c32fa235472ca598bd83583888b34c5b8cf56d8b0ad8cf11ac59722720cf16e5f55b62ca10491421b44ba622b60c08cf56c469176e46f0c33cc3ccd999f282be8c08a16b4c6ace4bc5ac228618cf1832ca22ab663497ac628e316ad8ad931594d983d96b58cd68b74fd69)
(k 8 18 0x10e988b739c6581c8190df2d23dc9891a1232823a8a08b3184608a3a62748f130c30cb58e327c44c9c8cb4441143684d96b0fe6f8cb1e238c5b95603687926cd316e05bc8f26d232364bcc31691d239c979823c471ac63cc37e478bf28e2ba48ca39754c47984c93f11a5d49c97d1472de618f358cc681dcc39866f8e316b1e65f4b489092627c719825c8c690f1663cc6f8749823c47192205bcc31e663c8d92f21eb1989013e4d93930c79a464bc5594121eb685d3a4898df1c6638479311670de4c4718f3234cf)))))
(br 178
(br 156
(k 7 19 0x3ea5f4b1937484ae8d195304f36644cca9571bc63c5b9692ceae8ad95313634c18b2055f6cc1f4b72fa2c634cbeaae2da54c8b91b2b6575671d2619c22ec788cb08d9022ae59c7395d0da57c57c368923799e0da26c7492106d5b4789820df27e708e924248c3047494326cb909910244cc7)
(br 96
(k 7 13 0x7391918e1212343ccd315d57c8c8c730c34c638750751b5311191e26b42be37c5f47530c79a42b68698e91211e2469111e61e63c56d5242aca189f12f2863c41be878f11a61a6a1ac64c57d0439b64bc9185514e1a65ac7992f30c679312bab48cc8f13bccd)
(br 192
(br 112
(k 8 24 0x2d216927e44c619570e2698cf35a16b30ca9859cd310e58ca9a7e33c5baba9e91f2d46d8f929a08b50c678f318616230d3d2ba668ae8c3232af83e95d15d2da47c589aa8792f14d2a650c24ca1b360ae96a498c316e50cab03555d2d46690f2ae28c6f8d315d21e30cab62c2dcdcaf606686b27a3a4d52eeae94d1bead84502a861644d493d39a6e4db2229b8c79972ce55c6189f19e0d350dad0f331e1fc2499abe86186a4a9a6eae88d91f1866b46513664999)
(br 159
(k 5 11 0x4dc3127a53723e6687886d9872223bc6f9373346a8b74f45acd68df1e63e421e3c56b1f257d632ba4dd4d)
(br 166
(k 7 21 0x2ea57cd59777355d27a4bcad8f92865b427a56c7ca2647cb69865e44c49b8f935226e262ae8f92d2c586d8c31be9e92112f2462dd0f04dc369b913c228f925e54d3127a2425bafe12326ed18df32a6a4aeb1224643ca19372baad8bf9de1e26b4908f95b42ee6cd3723e4bcdc9c12da3e48d9431375a5791372de574c48f92d256c9093d61c67c9788d9af31658dad1f25749098757c4448788f0aa354af9791dd163355ad1432367c921644cd)
(br 158
(br 180
(k 6 15 0x3c4ad9c12d62c69086f9891562c64c4d316e3bccd0b591930c6792315d3c4718ab1ce2dc7996a46c9781a6668e71b543)
(k 8 24 0xa99b96f426caeac6909672da4644c455c5fc3c48b13ea98b19572266396721e5b46f97d30c2464dc7888a1c4e71532ae678f30cb9a32ae699132ce4c4c897d2da464b90a9a6e6e4be96f2fe644b69672dc30c6d2d41b448c558b12ce55cd32da1d22ac878e31e61b4c487486d19e38c799a65b4b537237c6d8484d3644778b396e1de144cc91119e3cd7d3342c6909673124645744c5530f148c2266987139c4f8cf2d43689b9231531b66999a2a659cb71de5b58716f2ce4c4d19b91de46458c899190ef232618f316e7881a63bcc33c48cb0e644bead62c65ecb5a5e03b48c355130da15d222878e92463c4798ef1910a25f4b733418b44cd32325747499b1213ae37c578bf13e33c6d8b71dec3874afe39cc30cc9111b65c47899a39c8c8d559c48ccd98b4dd5b06d1e22e25a99523235543))
(k 5 9 0x18b37e136a98d38f12ea1363ccc69e962c24ce958cad977)))))
(br 187
(k 8 23 0x324788b71a23cc4f8750aa3e5693520e143c8b9214bc5fc26c418871c233c5b97f35253ac6574ad8b597b2b61e4ba95d2f246cb4b0e2daab8325430c69214bcd89864448b8d12baaf8779571a65f8286d68f91a2356bc8750aab48bd95b2d23cd5d0ef1e62ec558c314e34c6896e0e11e63a43c8d35748b8f91a26a4a1b1e9b8634ad8f331e27cba8f950c9b90f2ae15490b220da3e417919c7b96b5a4e12da484ae9112441491d2488b32ce5d42a9c1242898f935226e14926c4498623e34c3095b2365b98f13745cb5827cc926e3c4a48b71f2a199a5b42d663c97ad2524e107b9751e23a4bd9215241927a4b5a3e17f3c43488948ccd22617f75cba9232d22ea3a46a4898bf1d2a495b5ec2c6898af04499a1862bcb7525972429b88f9672e41fc6989109148cef16915e282c79171ee59c8896b3848d957574d5)
(br 90
(br 158
(br 112
(k 8 17 0x30e16336663c35af62ac68d1b6c43665ac9fac659cbea920a09132c661d6b3f2309b127e1aa34d370712dc58c9f93719a124d89a32048445b9491631e69b9413ea444c393f24463c8893f122afaba31e2264fcc79a646c978c30e233c57c1fc67ac65fcad86f126d68a18459ce4fc8d95b13f2c6b58d991b25e5adb90e314331656cd315b33655c979861a33664fcd31862ac9795f62456caf99e232b58988b198b6ccb5b22379021572b6de8e09bf37668d6b35a46c9f9b5262ae8125433724c42866cc989a626261898b2233c6f2dd69)
(br 180
(k 5 12 0x31689923382908b328622656c6a92316e668a19e209b354918f116e2e44098639c4849196b3822dcf3)
(k 8 24 0x11e524c89210892323e83e95f3160de2acc70ee4896d2866a85b4791021aa664ae8510f262c898812dc3543c96d0da2052310e0f24447888127c204cf05b46986991637d491d26a86d10244840879a2222258d5d2443a46f8e30449aa678810a491278abe1be2dc788d550ccd15d2ea0b721e464a49aa3c5532364bc57c5bab61e223234d5d222ab8346bd95f2326a92f19633c26c228913341e66a8d319615b2fe46ce91e643c979361bc8b0378cf32a479211212324887d1210fa3a88d87d1763cc3c891334388b78d31ee43c979361d926c3786b57cc715f3322dd8b0da19a3cc748cf2cc5acdf58c05135a26cbe8793a4798af97d2343890f322908f11aa1b56d1022da3c4e730c34c624b687130c888e316e33d3113f0fe3346996b2fa48cbd9b90e92625f4c48df2261d238c8b13e4d89095d22227c6798e1b44dcbd87d3ccb6943102464b9)))
(k 7 16 0xa08cf1372fe5b8ab84d9725fc932225ac16b16e69a82ad88d8798cd3248884dcad99215b1ceeb9e930663c8d96ea096b58c0ea1c4b72d62b659cb5891504b483a53755c889c21793dc488bf1a6192244cd282918498c3b1a31c23c9b18b2f226c1d2618cd3241fc7196eb18e154c57ce09952ea5ac3244899a8f888847cb72223ccc795b334444c79c25ad3f))
(br 102
(br 100
(k 8 24 0xd888f923524e093f0d88813826e4c692f5eca1856cb498638d131c2354b6897a420b48613844daba1e41e43094337c778f10f11de6199132a13126e56cdf1863c43089fa925746516b1862dcab9aa5b490862c9f9492627096d2425748127c4c4ae8e11aa4482045792f26c7093f286518a495323e62cad85a4db37cb68ca96d2426c4ad9912d2618979692bac3ac60754c454d490da3bcb69211691c29793f16b1be47c8d8db12f1c637c6d96926c438b49c2b18b59a92e65e4b689ba92a194ea6845)
(br 190
(k 7 19 0xd31c21be61ce092f2d667cd48b71c23a8a492108f67c6536256c704878e9332b68748db1c243c1fc698cf1c21d4439be29cb5ac62c65b54316916e5d47c834c3ead27096d2ae58c2d25d4d3246b58d18dcac615670b0ec581d23bc7530cf11630aa3c531)
(br 200
(k 8 19 0x1632f21792ce63d4370406da269bad27c86b42f237cb59a63c5435a4812ea28668cdb9ad38265445c7998f1e22c5632ce48cab9a235a5acc69751f29f96d24216f2ae61c98b1234c23cd498757c778e11631c2ba8e096330e4c5711b12422d645cd48e1154b332a122384484ab17e1f2878791e257c5bb161711e2368f950cb68244f90c250c2291166434c4793117e48c382709863822fc91ad631645c91b2a3325b4b199550c778e08912da3bcf12053d)
(br 230
(k 6 16 0x1971d23842b657da9222a484fc54c3594936c8f9a62fcb598f16e0890ea1e4b731e788e158c3858b09b55c62523)
(br 161
(k 6 14 0x11716b0f33456327e4f49b85ad630751626c43458932a3543442a8d52dcd31130f24fcab1892be6fcd99ad5d47c869cd31f2bc86f84510222e58d6b1172dc788f94f569)
(br 159
(k 6 16 0x17960cb5a9a43ccc97331a2d637c6d90f2da57c1e25a49e96e5fc6d90f1495ac7096d352a683696b21eae97958c624b896d1c23e531)
(br 171
(k 7 20 0x31a344cc9a65b43c8e10e119e37cb5844c1028999b37e2c6204c323c598f319e9e9a647c9182c4d31e69889b8cf1e647cbc9312e23cad213d1aa5740ee54cb4ade6990f30c539171a2788ef06d87f16627c7c8e144c8b91105a4d48d136cd34dc8f92357c35426247cc319e3ccd31de27cbf)
(br 175
(k 7 17 0xcf9c1635492b662cba9370f25e4b683a8654f4664a99211ee56c8d97515d63cd996d2f21972e65fd2311726e57465c8d91e2363dc488812ccb7137122a98a6b165b48f82dc40875362748b319962c8fb0e5e5631a27883b6634d30f91becc9754dcad85fcd18df4f56323e5e56901a269a6e56c87ad26a4b698d332524e1)
(k 8 22 0x2fe919311de44c9796d26e24248ce09672625b53d17b3324c4790a48a72e654cb392f1a246cb715d3062c4d30d327a625310d52a66356d047cb752435440811ebd99b2ba9b95317e5fc8798629c97a7a0d33629197325e13d48c878a71a25b834d4916254c9793d316c3a9a13d32a2c46aa466348fada14e3458f58c1215256d3121622f65b4ba96f32e3449098d3125bac60e91125b87f18e3cc5898d21ea991f25eb58ef3c41a36d4c7a9a354cc87087916e22d130c792f2c6899872ba70461ce0963316a996b43c2dcf117e15d1a22c4cc860c5996f2e63454d44cb1a6e69868c799830d11e669a9a58d792463bc8f9315a427a43c63c79ac6788ef1c25a41e237c698e158c7794d4dc27a4dcb72263bcbf13d04798b35ac398f1a245c8f9373c4b485f8d3136cba465b55b)))))))))
(br 112
(k 4 12 0x11b22239cab90f2a64dce6855ad64fcbc8e9)
(br 182
(k 3 4 0x27a4fcab98d)
(br 177
(k 8 23 0x2ec5f8e71e23a415d4f46db1639c3f9111922fc74abe31c324738a494d25e7496e292c4848869292698b48df26c1216bcb59692443e8524f10fa1b4dc9695ec5edbd0b762cad91e1e21f4b30af1363244c8d114d27a504416542466452121e0db244909af21eae91f3122920bb4dc8f31655cb98639a70de3cc678df56cbc90f23e6981ee1bd2325e5ac2dcd395722e4bcbb3c4534bc92f324b985b9a956c525b90878d125e788db0dabaaf60fa2cc6f8918df23408668cbb17331c31cb32dc8f8534bc9492e647c9134c64abe27ab484783c89131c458c90c92422443788b126698a09371b4234798a49a326e62c7c96957c4456f2ecbc83c4b486d48d5b022cd89753c55f1b63e4b48c90debf92f23e37c9b30c2d63e8e90698bcabe48cc497b23e48491574b92322924f543)
(k 8 22 0x4dc6f8af18e64469a7a5acb99492ce32411e5bc749412e65acb3aba099574878d108254cb3b2a78816e5ccaf98d352aea9a2d23c4c88a995f61d3d2920b75741e2645214f4a491a5acb38574c3abe5acb3a824889e8e7282282ae87898e1e2878749a6ad92f0df10f1e2674ae9910d22f63c45891e2cc3ea4239c7c8788788c917e1fd7b1669b8bd8b156c4443a4932ec3e58d11731cb3aae2426ccca8a486d32222c7c91e1f2524ca9a91920f111a2e4caabacd9836742beae93d292a991b2820db23c7387d0ae9711925a59d4dd570db1be39c2f639c458f90da5d4afa6e3e8c9382bf832a2a9e2598e925e1e234cca87d192ad9364644f543))))))))))
(br 152
(k 8 21 0x62481162b48a392f27e878bf246574788878f91e25747513331a1846497d09f18613e30c799461864cc308bb9372864cca913ebe84f8c33c5b10f114726648c789432ee6c4c90c2c08745491e64dcd685acab9733245f8f12864dc9f0d6902152124c08d3324789862f63852f5e426652458c5b90f116788a12042e9790a92926046d62410f35a4dc91b025ece89d9392384c6989524409620649bf5e4d89f110266cbe87215461aba312604709f26445244dd430114e93c44486d6242a85ec919925485baba35637cbcada3e4755341ce4d96b0e115239d670bb13625e504e11471be504cf58c384a38708f12a4cc96b55c3843c4708d890f2e26649f98f3023c4457755d05489b51c3c55d0b49c23c4ae87095d2f6754a38eaab878b32634c30c310263845d5d25e46ca19232d65f4b697515d11a28e6197d384788cb0229d2639711472a6678c1654b5)
(br 177
(br 92
(br 158
(br 180
(k 6 15 0x2ce2e26a9be66838cd88e11be6a8708f631c22c3688d102384f32464bca0856ce11aa2ece72d41c22a44096a618282da96a3e4484a092f27e3e4c588c8df2823e5433556b)
(k 8 24 0x3221947488d2ba909192820b5941574e111a464dc8504afaba48446877497887232242ba9111b44591e4d8484ee98b1326b4d319e08f2823a49faba484659167987081e6c08da7388d2823ba5057509195f26c799410fa6a9b95b4c886d49baba504bab1a0c6aba484ba8863cca091959c484a088d5f42647191119e638718e10e90ea6bc7b8df1c2174919191dc638708a39532da24cb58cf2463b8c72322294165411a7392318232c3cc979161b47186a9be0da6787386d13622c37c979d23549198618663c978cf31ca08ea87d222af9195c433c718af27e17d23c3287d10e29cf3204b507d25e3e43cc7c96e1d21e4ae9aa0fe38c908772325a84799e2325f4918b525e33c798b759c3e46a9212c4cd039c9796a234c88264b51b5711f219a3e4812421aa045a42634d52d48c8df35a3847c85d9ce3055f0cf4e4a0a8611e33c618458d359ca08678b5334a9))
(k 6 12 0xbd95b10f2f666d6d0799a32d4e72ce1a448cb6a220f666c658db18f302b995f1c23cc4da7e2b65dca38b72462ec6d8bd8df1ee2fcc58db19a64817cb99af316699e612616a2dc20b021a46d9369b941))
(br 174
(br 112
(br 156
(k 4 6 0x27e62cc789b06fb2a352ba8af30c39ccf)
(br 166
(k 4 9 0x28eb39732fe56c4e8f7246149784cd)
(br 158
(k 8 16 0x32a804da9c90a09f5284c08613621672fef096d3625045ac379b12825b44e8df57c37c970d08af1c6c69a3136c38a0a6e26e61d812441815ede1334d50e70e70c21c4a081a87d0e2065492cc5b8738df1262dc7712311a464a093f0e316e1ed53167166204798d098730237c9f88ac183698d2ea64c9f9a130ec789195327eb58635b52ea2855f34c1662bd2326e1b4354751020f61d5a10b326e54c40b0e1aaaf99a0ee1b44095303686f16e24c4911aa08e70f628268cfa87b57ccf16d2fe1c4d195b09b28e5984d91b28e458b797f3169b8284451b448c6c4c39a9346ca9023065acd09472ce3a4509415d451c51c9b3466355f30cb5)
(k 8 23 0x46cb796b2ea5a89197567c48ce70335af48cc49952ea3a4898e728ebd8748d18f31362263884551ca0ada19646cbd8e70cd14232ca0a46b385ecc09771e62be4d8e7382a3b2e0c24441d237c578cb1a626c1f48b51c919224689194154c5d4f09cd2bebf98b04d91b0c25ed471232f61d228e48db52eaa4953285791492da35243cc796d0c26c5411235d55b1b121e2825d479857c438f32d4a0ada56ce903a8612ea43c4395b2d47999a1b1505670b53dd3f0b70af99548c738d32265045b97f1d25d54914132a3cd3f21e13f284919d563c88ae615b126c08ad942234a08ba97f0e932a3dcba86b2d5490669750870fe2499f1225088d2821be5fd1326d37))))
(br 77
(br 97
(k 7 23 0x1d437d953025d5471e22dcbf9112465a82be624bc9ee2444986b1765bccaa6e2be8d868d5f51c45c9bab62ea654ad9e93124457f17f2a65d51f0a389157c1ee3795b2845985246f31617c6b11e47d230f1192444dd97f1b65d4cd82cc47a469e8192cfabe5ed470f122e3246f9a6b68af96f12232c6d9230cb1b648ca1504d50bfa9257c48cda941356282ca9870df1d247d5b2fe62cd55347384f4918a723e184d499a3c50f)
(k 8 24 0x2be3c4ad8a0b1261c504a4878893285970f16543e97b2a63027543498722236d6d0af98151ca991139c57ca995b0f15b461c579ce5b8af97b30e3c4b32fe1b62ee5b9532fe65537354608a4835e5b5952fe57c5d8f748c48ccaa8e54c2d431c5d8f71f291a7a37cd52320f92fa54d7536c292648b50db1426a8f14fc35666cb88b89775eca986db2e6542f61ec6986d2426d9171225dcc48f116abc82a6244c49b62cc6f62cd52fa9b816d524a38a4b36624e69aa3252326e05da9254cd561cbe9e606f91f1d2444598bb1c66aabe4646d90f06d8c916a6aa6e3cc4dd8906dabe43c888f32322284dcb53e4be9231824388101dcb51e20de488c922e4dc459aa36cbe9192dccd))
(br 102
(br 155
(k 6 14 0x810ea2d47c8a385ecad8ee2f636c6f9476ac9e8649472eaa987498b16648c634bbb2eca86d9e61b675cc0b1269828ec09491765dcb51921a448ca38b31712a65dc63891312c08613c46d96e6a97d)
(k 8 18 0x23e3cc3f88791f1d4678d48b723e6bd472be05087b1ee2cc45a465ccd30e92dc1121a45082587f22d236d41cd224348a148cb9aea16e1a65cc3e8892d41231ec650aa508696546545f91f19e8d847c56c771b63cc8f0b51e64583491f2ee3cc6d8cb5e44848797b1e248cb30b523e48c478f32bc32c918f32f63f8af9cd21e54c309791d259cad8f71b65ba8e6a86f98d18e4447886d9e50919aac68654f116a43c6d91968cd30df1d22be48c639423f851caf8e91872f6c08613540c23a4d51a62a67b8812d4349191b65b838c6fabe2fc918a392334c5b99e0db19e6986916e51cf31533e53d15f15b2f61ecaf91b1be36c5085986d1b6a39aa2d4c9038c5dabe3cc16a379a323e16a22cf31e2699aa16a64836d0f0db232b98ba90f1923c46d8f757cc48f32dd3f))
(br 106
(br 97
(k 8 25 0x604a699b28216b1b65e41dc67a4651cd191f17e3a5492a662c51cd1a7a5fd5f1871a60bb8c7284478b35248fabe62dd5031669a4654caf941625750a391f21e604348a395321e47cc5b1269b2a03dcc69952ce625a95243e9112d457c911955fc3cc74a424688796723e5244f4a9b021a427aaf9537542bea3949282ba834c79a8e61cc591f655970a094739a5b91f56c1765fcd389148c8fae631265c7986494109d242698b718e23c749b6312316624e69812f25bab628e31d9b06d94108d23d5f2ed3711721e54c2bca98bf21e5b843cf12b637c798e90d64845f91a5cc2ec5fabe12232a8d8e953466c878b751c4dca38afb06598524b3b5260c1f57532a2fc45cb38bf3a46f8f317556c6d91ebd8878691e644424645cc195b39a21ca98f73c48f96e1e256c878df1e6698db1d228e68c8f8913163e4749531b6af89197b1b63c459c748694f4bf03a5a323e3cc91a8e649731a31be3a4a38f35056d)
(k 7 18 0x34662cbf9770b89812ea56cea8af51cd30afa8e56cea8e72dc57d7b15b0cb1b6b3a1e63461ca09811816355310f1b639cbd8dd91b68cc68c68e954ca0ada0e751c54cbf97b5dc5b42d43f8e91b639d8968c5b4a0b1aca85248d96e34cc715f1ce34d731471b654cbb8bb18e31a51c6d8912ee5fc930458db0db2824e8f163462da318e5dc49836d5f22e5d9472dd37))
(k 4 10 0xc1048cc121e6987d19633c8c8468e937cc3)))))
(br 158
(br 181
(br 97
(k 7 16 0x3d8f93462fc54ca49a31b448caf96d2fa464d18ea1f230290857c6598b484669a35d41e25048ca8eb88c7068cba86b6bd47246384bdad26a86a87b15e5fc5d5490d546c2425d4579aa34d470f732c678df0a095f1d2d192323662ca99c231c33c6991915e32cf32d41bea39231473c4b797f07896a3466a96d0e919e384a4a46af8bf2cc2ea654b51b63552f)
(k 8 23 0xf94649192f12333c7987c9952dc5f8f112316e2323e46db7231c788bf1d411e3dca18d325e31c5b8913c4718df11911922c6f95f1f22321162d84918e1be5fae2484cd149384a09aa0c0891aea6695f2426a89186d14e38c6f92f0f327e48d753843842da484d525e3cccd2dcc6834c469c25482fe484d508a2a44099a638ba94928248c7998132a6782be31c79a92484d510248c6792f5c4b51711f262c978f114725e48c468f32824847896abe8588c72ae33c5f8f128e48c798f925e0a1091286464f9242668e12826a838478941204384638df1e2548384a15d4c09210bab7a6a86a8752322a5712d5690246504789e6a48f92d2484a19aa3a4498bb182282718df17e0d538479947126264d30d51022a4504f92dc34c525411e6304548f933c2fd2f14931caf))
(br 195
(k 8 17 0x1212924642f69191921e3e4334879191e233d530c8a6e46cad89b0dec18a98cf5c4534b88f95b4978645232ae244cc92f3425c4644b8baaaf98618331e50c286c6abe5c4db37c2ae57cc337aa086f9190c2604d89c226e4bcb88e12b637ca0ad224260cf787398306a8b7152234409495b5ef6d4524548816546055316f21e1b32de354e91ee5fd2319e3025b4df1ce36aaf8ea98131a3c55308115260473a5e61865474b061d2464604f154cc78bd84b3367545dabe33c63cdf2fa2a4408e30d519e2dc54a5e668b48cd19e18633467afa46c46d8318d63ca994129224633c97b022da4bca98a4b02634a0b2a30256cd5384b5)
(br 97
(br 111
(k 7 15 0x36ca395f1195d4cd1370afa921b54718b24cad96a0c596a3326388b2b69bae201f5752b621ce118e5a95235a28e604a69b368c2a47c9b111eca85ec4696d31632cb52cd910bd95b0a91c26b4e0a8e5aafa46ca084d95b0ba93726cb395b51c659912369c8354cc8b897551ccd0a0a8e46c5b48d941332ba8d52d569)
(br 175
(k 7 19 0x3161b668ca08c71162d5af4dc978644a0942a39aa33c3c45096d28269862c5ec5d98b68ca096d3548f05bda3282346a39aa598d8949282264468a48b692f68ca08db354504b6aea2fce91ce1a32a607d68ca99412a47c9471d2ba98d35a1c13164bda34e4a49c22fe3225a4709aa5d4658ba8baafe32cc896624523)
(k 8 24 0xad8a089911a2da235953a48c8b395734651c68ccc9d21164dcf316d504d50d30d23a434ccb96d1493362057b332ca85b4cba926649b9193163cc40a8268d752361491f22445b8bb0d6484d51a631cbd98b1e631a1752425ec7c9aa919471e6cf95e2ae54c654452828784d8a936c3461147c9233549090f1b65f435411e4d8db51c9b90f34c121354d6a463cc6d90f2da2a454cd365d6f0604d51d2a997d15729a6b4c09493ae1e6d797d1571d26e49c97d5b454b2a68d7f045aa63a47b82a440b2a504b503699a2d4408a91491f2274408a9654a0aea1d234d5b19636c589a31e65f8d18c71e643c548f933c5a4878878f33465a57b4bc08b1824786f15e43c5519e2a4408f139c0af604f08f90cf1a31423692f5d4cd0e49812fe33cd1a920c2409410812feb496a16f2ae0650f63798d33c282ba9694bcb52a469c978cf0de3826b4ba8da0ca184a94e4e1)))
(br 83
(k 6 14 0x1b633c878a192f3162fc698b121e24643ccf0db19e2c46990f1f2a48ab9472fa4bc5b83fa9231c878ea3a478b2a08116e1a6524be99a708cb18e0f639c6594133c304408c719e32cb8a223ccb5)
(k 8 22 0x2927881543786d58151c889410551eeca8504e71ee54cb795f5242dea3a4224254ce33546084845a48c8afaf6645472ea63c285710ea1e4978664c6b6a5d4893545488108c9a1112244b68755242042892f2dc54b2a668af93727e27ec09490739525257513f26e15e4e45088f2922a4c69ce1025255309b235951492de2bcc58b75042045486cce75d4284baa82b4857d2f28e2a64bd953342444fda328257cd538444c5d95b25e32c8d90f0378910e72b6549c23046a871ae21c231cbf90f11aa4b2a1c2224b88ba8d535a5c56918e2054115325e2dcf333cb505ecad91b6643665244693656c6a9c2304638cb2d41f226ca3af650cb6818c288690c2c6abe14234d710f95a41623549b07531cbe9692be2a445aea6683547096a21e2d4a98cb3342d46697e438608cb2f616a7395e10f63c43c6384b34ead91b2a657c658db33cdf06c42a9192d4a09aa3e499)))))
(br 156
(k 0 0 0x0)
(br 106
(br 180
(k 7 17 0x4a31c438e2244c69950c6235b90da0f73223e4678db50cbf9734846f8b69910bf192645211f2232b58d68f917e324df1432d6508789911f237cb59233b246587362286ca99a2ea3442298d0da1a2798db1ee6547c866ada4643dd5f09b1426f97f30c51c8c8f9246284e1)
(br 112
(k 4 7 0x12316b28e37ca106d464309b1)
(br 160
(k 5 9 0x1a255cc692f18d31257c57c578b71262ecd10da8990f)
(br 97
(k 8 16 0xd1891334c49231a31171bea98cf5d43c5951752ee67cc39a1346bd85d89191f28e36c879a61f28c88788fa32ba8a491b14723e3dcc8a464647c96eb38324c886116f28e78aea61c48ada2be5ecd49a31871e2b6b0262c1e260448d752bea4afe1892f647d7534260445cb797723e464c196e2322bc8f86f19e37d4756c56c3a44686f19e9192f23e10f23ec491911aa387488d19e19ea392f5ec1b63dcca8f151cd30611a262d6d12323e4bc368cf14734633cbf95f5d4ca8f960573)
(k 8 18 0x16b1f2754ba8d117e5fcb990f14928e31a5ccba89d2be46455c63ada31a39c8b344286ba98d37a4845797f5acc086d21e788df0730db34c28e919365b431c6998b1b65b86997e4641e25cc6db1250c8c96d119285951f23626a48c85f8e3624ba96d1b63e55f0dc95f624d89952dabd8464788a16d4b69952eac88ba9470438cf17ea48613223e4bf8d8aea6055f21e6f878991192464274ee9812bed898d17537a6354318138257ca12422426c48c8d32be91ad62323c45d8cf0c92325b812543624b68a49812da33c879be242b58bf8cf2da5acc0a466458705b9a636c8c8e31f22fc12255c3f9470c25fd5f37c5247c8ab98d2fcd88a12464856b22ccd)))))
(k 8 20 0x26c36cb715e0db48cbb17e464c88cf1f20b111e6d86590e196c89531912da54c6590f2feaf81fc8121e46569152324678af17e6f88c8b70d8a323c4648788d31be604b1246a48f95ac43c6f86d087a92439b11c65cc6783691e3e42fa7097347cc887cb162e64bc8b8cf2fa64445cf950c7894e1c654c978f917e3c43c4f322c6b4d18b71f25fc2dc708c952434c70ada57c3e48b1232fa324879b12b63e49b09b2fa57c6f8bf11654843cdb1be3c4dca3262cc89861be32ca98a18a920c54ca487195322c4e97722e2c4d31e21a63c4c334434c639232322dcbe8a90369623a43d92f3247c8bd92f11e45c23cdf18e43c919b60e334c748bf2462dc7891616e23c789492e62cc578c717e3e4f3062cdb16e8c8bf1e23cc9197d2d21522cca19193256b0b98b597b152a398b34c6d90f1f22fa4bc878f926caf9191952b66f9860a99b645cd31c63c451cbf98b25e47cc30df1a6418f934475))))))
(br 187
(br 156
(k 0 0 0x0)
(br 106
(br 174
(br 155
(br 189
(k 7 15 0x3daa6524719d705989b3c40258f6654eba927886b1f2918c08c595b17e1ac69aa6c799a07b27466923091975524b53840af18667cad8d33ae7889b3343599d51c29ac58b328e0d363c5b8790d31862bc912423c59d5a4136778f11be0a127c3688916671879057bb637c788890e917e27d5365cc584d99d56c6a49d0ab1a63a46a59507b1122ac77524c9)
(k 8 17 0x24609f21e334b986f274c38df2467085f8e32e602531c438bf1c6d58b92dc5bc5bc488c731ed58c31be698ef05d491b12356af8b73342d4bf979122708d59a61de37c649531a62dc44cba8d3326ce97965c2dc7095e1230f2669132be0cd226d599b65c0f2ceaea1de68ca98778c93122459d65428ed79952f2bf93a4d83886189f21e5a46f9c22342d46696e61c48c648df126699211de0c90f257c6986484f30e4cc6f8b754ccd26d8b033e3d9de34cf11753122a6cb8d3674e686b07790f1be2dd5362c61c6989f09f0f667cef5e4282ca9793855b0b31493165a4cd17519a39c718b957cbb))
(br 92
(k 6 21 0x1d256c9088f91302347795621cca893236b48b71be2bc708e759c7482d56d382384e79215e54730e57cb9941)
(br 112
(k 8 18 0xc48925a84f8d319e898e95047b92319a16a234cc891b0e04a7245a9415a4e098b5b43bcc78faa1e32a75c087664ab51c91a821ee48c8d0ed989376224e0956505691231e67d4a491319e234439961232bc6fa365356717b12632c9194157c196ba96b11a24416a26c4899aa38e72265348795f5fc5047488d0e92d46f95f54c5a421e39c4993351d6730e524af91b14948c5a41ee4cd4759cc39492be46c185236d5790af0916547390f19a3dc3dc4694148c73c9198719e3a47baae34c8d869aa6b98a392329a28e48cb52da3562cecc91b36234c30891246a0848cc399a39a21cb55d55b)
(br 163
(k 8 18 0x2363c45565456cce9491f448a821363c448b363dcbf8b385ace795b1ee59c5790f3bd9b0378911a630d5b05a96e07f56c418af3bcbfb12918908b30a16248f936668778d33425e434c448cf30616a32c778f166d0f04f8793423f8f71e63bce489148c1e22d448a465b87b8ab1be38c4e889324444ce93616a3c44e89b00c2eab5e704f11f26586759b136698f744c15e488918f72d4cc90f19237c2bcb38e92826acba8f73bc324a08b591b2ea2d4b38af3c47c8e91ee5b8245413324d8778771e644c7b8e91573c4d330d6d0cd059cf12461422aca4b3a26ccd66d7b0558d30cb16e63cc4a2646d670cd9bb244348792f6376b38890912ce6746690f18934d130af1a6334ce8579e6236674df30d6d078ada4845a9975fd69)
(br 186
(k 6 14 0xcd5247798b2a6099b3aa099930e56cab949192b697f1412b6b38a09330d626c7c81121a5951ab3923bc50afe5ed4933490a4633a59d5f)
(k 8 19 0x9d1e21ac2dc6f89b30d6d1d25348999b2e604b48c12cc932e246bd8ef26624661cb719e444222ab99b2663c45ba260c348c48c8f9132dc5e4f11922e657ada3522445f9a119e19eab93315f65c7789999b44c57c5eda12262dc999990cd6ac649bb5b43344cc914442dacf8bf1be0cc98767ce4ada19e69981352ab8ef5ac57b6a22e39c4ccad8af1de788b723e17f13a5ec578691f23bccd48c1662842f69197317eab8cb99b332ad8ef334c9655490749bb1a66546497e48c73ccc9c10d08f13c27a59d5b4a493317365c4ccd59571a6c78b68d32ae6259544d410af99b12319e445d532a3863e479b5e0c31ee509de5cc999130275233c43bcb59c32fe57cd599b30c89ada0328831be1b4d316e3bc3c99a64a9226648cb48b31926eccd99513a26689a8246d67))))))
(br 104
(k 6 11 0x45c871664cc469e203e97631cf12421a40fa59cc89e24dc739222422ec73aae11a186488e72ea4dc5daf6898e1)
(br 163
(k 7 20 0x19666c29266aea2bc9094307c9493357b07b8af5a4c085249b88d242eaade242ba8d591b2325d49bab62b646c9089b1ee488142668f71d2cd9891756444899d30256c9b9215ecc307c99a2748c9b52ce3c4a496d2ea1691c24659b302bd8912e62e65a4469196456b0f11de5b4ba96f024c4db6a5d46d5a4d309b2324c82bcbf979192224ad91b3224847c99a274a48e71b510e2844496b15634d1937c3362bcf126e46595)
(k 8 20 0x1be57c552eac084689d6a43625ccc095b322909792362f227cba91930e54c7baae1c150c879734cc286508ef11226cbaad26696d1672d22663095b1a66c4c881f43d88711a2654344de50df1a6234578ef23250cb6b2a07b196524c595b2366184dcb99e25d4898e31ee39c7c90f2823844dc90ad25b5330c25b84847b9410f72ea4cc890612dc64a26384930cd19227457848879286325330e11ee26cda94170417e464cd3e450c61cda98d1ee5ccb4a6643d2114132a4c8335432826fb1e286524b69753ca26617567c5797f1de789196547c90f3225040911f2284ca97550ccd5a4142644cd3856b))))
(br 58
(k 7 21 0x4f8811122a47d306d78a73bc8f8464ef1e6b68999472a62a6778f323ebf879ab60c9524f1030d472be2dc7992f236778da9a91066face1e62dc778f13025254311926e27cdc8ab9de16e166224538b74dcab9a609f5a4518d32ad8b0a48b486d1ecaf8b125e604d49927185f9f21923c443c99a921b47c9d213318e618b11f20f129c5496d21cd1)
(k 8 21 0xb38f31deea902b68a38a4aba2dab58b391f2a65acc3266878b68b495326cc59a611f43cdc8d361c34c4f97e22e23eab8ab18935a654ec9c23bd192be054cdf1863ccc91c2744bea925a4af9b91692ba1f4779ad1a24658b4dc1f113e45c81232344b5ad20ea992345694cc464718ef28c28cf9292a18745492be74854c9b95d30c718d13163cc524688a359c21ea49d250cf103e95d2fa464718f316234dc91b535a3c9b93123244082046d232655690b11020e4b49e2184a10bf3722d24dc698811e22dcd1142c8868c999891e134656cd694206143cae9952666c4c90ef5fc15b2d66c4ca9de649e250d496040330f65b4c8a8655c9796b1a6b488da3211f3623bd19102a48b69d92fe6453319116e3cc6447994211715e60c699923cc1acc316eb4a6e22e5ec678cb16e46cab8d157c27cb38a32fca9))))
(br 197
(br 171
(br 156
(k 4 10 0x1c22a4719532ba204c791117d22eca8f1)
(br 202
(k 8 24 0x754ae96b5d42d259d8f0c399b2225ccb4aba738a08cf2e65a4d31623dcd51b6286344cd0618871463346997d574408b497556c6da6e26e878335672ea3dc74b322f2648c384d8c343c8d97d13d30e5ccb590f19236ca68a90c6ad23246d89b33261ca693d3353f1691672e66a97d332999435b430e36cbea7a534b58971923348793715223411a5053d1aa5ac689a627a5ecb5b321373545a9972d6b485ad3d31ab68a097d0cd21eba9691696649bb1e13d3725a49b8a919a7097b16965cb6aa62c43354344c61c6697d1f2608be94d0e734c548b113f2ce44c43cc397d2d664479a7a534548d15b4f1)
(br 190
(k 5 11 0x1922322844cd4d21e574e116d15f31e31e46ca91e6204679c22da44d6b2820a93127d4e15d4b5)
(br 186
(br 199
(k 7 16 0x6a8d315d27a68c6899b2866d85487394136c5755328632513068969354408a31622ba204dc8d1162a98db192664e10b51ce7c875ca0a9a5a49e90f5ac18317e2eccd464739410d53ba32cb508c99a484a08e75343548c9dd29aae8e883553d3849b1e250d1710f2860a6a3632c6d8de224518c91ce43ce133c16636c53933196324698a9384f3)
(k 8 18 0x334204709f52d49ba7a2da3c4708898a31c233c7c9790ea10e33c4f8d51f26d9193354d05a4d523e4997b10f29a354a18e736c36ccb10f1e6354618e72663325746a9c24daa61aa36c40a821a22a4cc8db1e630c9984f4a09be27cb797308b91913e3e46da7a504bf44c15d4f48f8d114234c9999a142186ae9c53723447c96a664e10a09191f23cd3d1b634cb911f2da678a98cf43d6b0c096a3e4ea93709b99aa68a697f57422e47cae9a643cdb332eb85e4b68ea952354ae921534a19920f126e3dc7c8e72a68c8624ae9414f49b9a6324cb85a4d519a11916a9e8d51a247ca99a643c9b86990f36ccc8c938583))
(br 106
(br 144
(k 5 11 0x1b62341b6afb4627c34c5bc8d2d616af287b8db1a616a46b122c4c08cc8db24d3d26630263d43)
(br 104
(k 4 9 0x4dc998e744cb687ba7e2266d85b4f12baa68b1)
(br 182
(k 7 18 0xb51e27a4c79d506930275433a1a5c53aa16a234ea9c29f91116b21e3844993d26644d5307995f32643c499672264f5c53aa7887556933216921e24ce296a27434c878b31762fccd4fc99834ccd12659cf11e6c782fc59a7e64aba26659cc896b53422223278488b12d19e979422e3dc879871b65accd2ba64419a658931c62ec6da7e7c878878a263e543)
(k 8 20 0x9d126504738229bd3ea1ce38c49a7e46ca09892d4504b48f363c61ca090f27eb384e88719a43d5b1a110e54cad8cd31e3a469a6eae8ae9a119e24c26e668e76d4a09f53caa68a09531eecc81b666ad21b67c83c4b48e13521e5c5169197714d1ad611a5ac70aa62d2c185a9ce2d237c73b123422ec6d99705a4698794f55f1ce45c6d8b92a6e2a820b519a34d5f1c29b8a08af9372ce5fda363c99aba18d2f65fc6daba6448c86355d1be4cc8b93d192ea88cbcaa683069e937574649b31f26e4734d09111f27048cb1e6441c24f499abae29e533229a36c36c8c8e14dd5315331ea093a1f2604a998f50d13))))
(k 6 14 0xe70c30750ba235895b426c624d991b5a4a08235a15743698f31a2ba3cc368ba204679c208d282644c69c25b4c486c4d19c2635691e23cd6b))))))
(br 173
(br 156
(k 4 10 0x7d41112feae96d31e70913654af8f1)
(k 8 21 0xa08fe8bf9169191b27e7090f22663c504df30e4dd5d1525f4b88a08e299d32a4446db3227421e2749f911664e2ada38432a43c898e1334f937a1d53026648da7a4fcc391f19b2de45c799870ca8df2363248b9831e23a59d504a991f30c7e4b48e727e33a7c5411992115a58f169282798eb9231e661d6b13f60c4ddcd0c18e933a6c5410f35a4668318e934c5a5370cd1d24dd0f654e10d321e604eaa26ae86c4488d115e7895d32a7954d0b49711bc3c4b130e3aa50c99a9a57487a426a8372c491711b21e48c8b8b564443d994f45349f8b1232998a69b93326494308b91b2426e4cc8e74f48f98604fd6b16e34499923464cd03a233cbf9a948c8ca7a7155d2d44f5913725f4878c93327083c47189f1c234d3d14305b8bf1ce3c45aa7abf8484e796d4f58713d69cb38de8984856d3aa66437c61921226665832e2b481aa37ca9a7a534beaba4fc648db30643cb49994dd75))
(br 161
(k 8 20 0x1c23c49c92104994131e2dca98cd19e6b4e1226444909711ce1f20e71b637c4f8b71661ee5d87b9a6b489d44c709aaaf80b775468ad2a98b10d59bf2fa285694dc1845788b464d696f26626e36c9795315689858ada2f25ecb681021fc97952eaad2644589921532a46796b2fac08409e23e4192b49d11f21b63a4c08ab1e234d131d418157ca999a0f934266ad22bc27e6346496d1224cc5098133444cf115e0b4b3a1a4cd34d6b0b70f15ac6484e9b6b78668f92d20f35a4b79816dcc695334213a6daf615e5bc7b97b2a636c5d89331e27d213554d)
(br 156
(k 6 12 0x9b987384718df06788b2fe4dce11c61bd532fa08b3ce4dc6f86195331a698cf3855f0d0abe63cca95316e9f8f1)
(br 169
(br 77
(k 7 19 0xae84f445941306ae82dc6f8b125e4f537232c08504748e3126ae96925e4cd8715d5fcd50cd0d78a71d2ae96a32431e3255d1b6698a32820b52829e8c25a487aea0ca4089e95f2825499915d3025058d0d547c464d59cf2466447c8df1a66047893d066aba5d44bd692f609f99a25c74aba4bc8ca660d627a6191f3c4d515f13a47c3f89335a5d44fc6f8e92ea9994104f8c348ca08ba8a919a9fa7a5a9210b51e22dc7394143d6d)
(br 202
(k 8 20 0x13d0ea5746e47989ead631a6991921e2c4d507993f282ae8d11525a4b396a37263487ae618d3357923e66429a2d4918a9122ea81b73663247f47c8ea3553f534cd16ab489189197f27e5c4d54cc0b499b2e6e29413555d6345044fd3d39a7245496964c244b48618914f454a1e18d3726a83e93d1625346899a788c104fcae99a9eb32b687c97f1c618935e5fdcf1376355d1521b91aa6698d2ba2d5690dc97131a9e8e11525a5990bf86f5745493a3042d6ae8a961c58a262ba4f4c690f05a4cd1e2a699931a5fc8793d5b48f8c899909baba6645496d73c344609991525c46496d634589b944d7b)
(k 8 19 0x23e4647cad248c9983aa64919356b49732d6604918d111734c78ada31a8995d1692d64ccc09231a234cd58b4981372899a93623a80279f51d2c099d2755f19a2dcbaa6e21e16e998c322636cbdada0ea83e9831832d4b58c919666a7e1c2a09135b4908684ceb9e2f65b88d4dd8d13730e36cf31412f68f834c5099a57457c6f8624709412eae7aba8989f8f10cd13a244a08d14cd6d0e10b49814cd6d1b661c6f8971a6bd921534d50c6ada2a4708b88a93623c475087a7e384b58b688d30234c668d089d38271466b1aae8199342ae93f5b4453c43c45b471478b1aaeaf62c41716a4f28db29a3355f3025acbaa426a8af96d28216b302da870a7e5d4b884f96e2a58d08791918633c36921152ba95f1be5ac4bcc784d342604c89413725ac9fada3796a2da3c4bd9213cd3d)))
(br 175
(br 106
(br 144
(k 3 6 0x2e24589f1a62753d)
(br 155
(k 6 14 0x2e263434ca0b3a64cc48bdbae2e4bf9810d35a41ee30c4f8b70feae8df3022ba5a46f8de2c419a48ca08b713a5fc3dd815749b034c48a7aaeaf6344e1)
(k 8 27 0x73cc78db38a2e47c56d045b1a36c6ac6d8de1724386913615d244878b54f4a681736c4c08e33ce37c5987186131ef096a2345b49b39a5e55d29a0b51a62cc36979574932821ee5e4a09a20438df2d4658cd282da8b72da26d993853f05a98f352754e29c29191f08d16abd8384a69793352f0aea7a5e4cc9410bcbaa1a47088d2823aa664f2a7a5356d22629a9791f2e26056f07098d3625ac9199a44ca0a050d38bf4fc8d94113f236504e1226534bc80ab33a6d4718bb34e3256d3353f226d1aba1133344fd5d6644bde509f923334f92e227e3dc978b13440e1192444b5a7e5e48989f97f2f2324b59112265058d574b506d8fa29abc8b30911b618cc19b363c6492f24630c8d81a4b6979236ae86d22224c19a244c7aba535233327097126c1a131eae9b33ca9f8c32363848992f2e569)))
(k 5 11 0x1e238c4fc6fada44416b684b6941574b487f4f38df136e086d08a685891375f4e1))
(br 166
(br 106
(k 8 18 0x26646c97967059c9f8da284cd09d28266c3dc9f93659c6257957406d2ac5099a2d244cb3ababf84dc46aba3e42746d0668cf2ea5e55d1623cc8fb1eb99c20b49912325d47c99a9f923063c64b825d56f1a2998b491f5cd6d09793f5b4708f92ba1232265742fcb692f3e4c38df33458ad275c6793d089aba3e478aea26ef2b0218f2d2ae86d23259c2ce2355d0b38f925e66ad2464c89c21f2b68e089b91315d3dd691a633c9e9e56045b4918b11b6464b39a246d7b0ae9411224f48f9814fc9996d226b5921)
(k 7 20 0xb68619c226ec38b71de2c46f89b12f13725e5e4a117926e3cdd51365482c479a6e45cb69a247c8d9ad1f20da3243f92f0699b60c222c4f87f2dc548698bf1e21fd9f1464bc644c95b53f05f8f306b16e3a4779922843c9ad20427eb48f32de5497d3223447ca660c94fc9996d226b589b8708db1462fc718df19e34ca91f2c0899aba0bf16e3aa6b59f1469f9332d66049782f248d69204549923443445587f1f25746e5191a334cb396b44c75))
(k 8 25 0x19ece8e105a4cb96b1e66ac910308c31de244d59a759cb98b596e5a4c7b8a1222dc5f9232e6ca8cb96d5d59d048cc7875385670f250a6646c9b89b11315e61c8d8db26e5c91f03c56b1b6634c386f43c4d8c699d09f136d1ad222e61cb58691b6ca88789b0ce9361fd69112648ca9711921a66d98f1cf22c27cf12d2b98b393715628259c9b8ab2dc2e65056d63c888931ee28228266c498f768cb4ad670a7e5ec0fe3c4d516a346634498cf1ce6183556938661cb58d31e29f868ccf8f31266346787c94239c4b97b18d1e625c458f733e5598f11a6a88884d142187654912d236ac0870d815d4ea8cd9ad2de46c7b9952d2c796a0739aab49871b69f84685bc538b748cd096a0a748ccd0bd96f2d2624b50d35d448b1e16aa08538a316e146558c33cc6da6e708c797b44d3d))))))))
(br 92
(br 158
(br 180
(k 8 16 0x1f4978f91941f56d1623cc1ee4191912108a1859d1ce19a484bd88d1216441f22dccd24215446b3a39c8f03d9a62aca08e750c1f46189f1be2c4718f218d3421f4348f9334a0879286b69aa3842da46d470ea91744cbe99719e5b5572f61165f4c696d18eaf8b69412ea7c4c08d51f408b17e6198d18e38cf69413123124bca38df282485751aab6ace3aa6b4755752e2354908ad96d57c3cd6b18ea1837c4387d27e709752b6354b885188722656c8139cb5)
(k 8 20 0x329b62047b8e317e34c3e4589b91021e4c89435b47481ee47943484ae94115d0f25056d35470851cab9a91164fcb58368fa3a423230cf331ab3aba0d33cc6f846c8b9d5126908da91a2421b4c110261811e1f4af8e9574a097d1be309c206d1c2ae88139c10f1122285d6043287d2826a8b5b1ab68ba98113631cc68a38b59b355c5d4d99ad242af8bd95f366b797d68c5741aa5f4cab466347388631c7d44c19a484b589b1e66057516d654c68d5282a186a9950ea9235749088130d712d44645b8f908f0fa50d6d2fa1d51672d622c4dd3f246c09c25a9521c22ba50cbeaea1d2ca88115257d39))
(k 7 15 0x16aa384d891851c4495334c4d82e947246afb025a8605471e66346d8b715e0bb26647936b499a0db28e5ec16e36d5363439c7b84111a4da6e56c16ab48e759d13089a8e5cc9f844d814dc44c4687d5a43029face18633c7490e7081e44da7e37d1f0218af23e27e558db11f1d24d889334c90c69a944d41))
(br 77
(br 173
(br 97
(k 8 20 0x574a695f0db10e28c9b9192fa324738a68e7192665570c91be644be91916a9993a13d48c7395f22c4f5692722a427a534cd2725a4368a91463251b08b1b627a5346d91e39caf9a6282464cf94716f61c0db37ccda7a5347896f0f1324a09471bc5d4b48e91e206b2723a46f10269c6d9be5bcd305a94267c1a646cd55355f0a139d13091969074a46235471e52f23a5411be282af9190918db1d213aa0aba649aa02297d2467495f0da2a53d2d43025aa4216f33e55cba94d355330f14e56d0cd0d5332b69212d24e51f)
(k 8 20 0x34d432463a446443cdf26e574788ea22e48c3c4918b10f6ab87c97d32268c58a1e34e5f47c9172263cd332ba23219236d132ba3aa9a1371c6194af8d30ba2c47c848d5d1be644a195f2325356d3343c4a095d3360e755c6494161cafa26078a264dc918dc9912babaa9a368a18c909d1921922d8d344cc706f8a68f91beb699a2be505132445b4de9811e21950ea4f4e08324bca8e4f56d33434c73a26aead22827149197526e1d2648b69375353318f0e91e2698c9484d513f2661e26489099551c918b6a8247c9b84dc5d474a4657cd31493ca0af1e222c6394257d1304522638438ada1ce5c5432426a8748c728632c7196e0c137c5d8cb16e4387491a2645f4c78aeada37c5795f2d2122264b69aa2ec609263cc1c66045ba262da2fa4dce116e668c70c71d243c9b95e3c4919111e60a1286899ce3049f4f4b5))
(br 171
(br 109
(k 7 14 0x2c4c086fa8657445c6f90f2ba3a8a495f0da644be93d1532f61e4c8ada44cae857c9199b54cc39a32f61443c9131d54d02708627c458e32865040de1cc479be51cd31ce2926485ec89a8e3a44b8e727a534b8848d6922625c7394d1b49f9435b4d5)
(br 115
(k 6 13 0xba96f2da67c44c468e95ec5b428d7b30ce11e22ec2924447885987f2da52488aba244a68c944c2d458b362ecd5)
(br 121
(k 6 14 0xa693f23e50c3549e99929250d371922a44cc648753222926f470991232274b48cf947574d527a12323230cd530e5d44f8c11de34c8faf650d6d)
(br 100
(k 5 8 0xa495f15f2461acc330e4fc5e4b697f3220a95b47506f9951d2181334caadaa49aa5754d)
(br 79
(k 7 20 0xf72d29e94d21e2320b515247c9098637d53286b685a8f105a82ea3dd3d2d4a698f1bc888b344cb68f135417f29aaf9172a6204888a91e23a51317d30e3dd6d30d7b02be51d75102618e333457c9e96a63cca85aa822be8b8ef093152504c3aa68d8ba8f72361865f488ada38cc70f113d1de3c4a09aa6580c0a923e84532a6695d3549c921152918c1)
(br 73
(k 6 13 0xf71d25f446995236504619c23c45d8df0b31de2d23dc8c821c5a93d30d6d162cd85349e9865d8ae9be2862cc718df484d5)
(br 67
(k 6 16 0x1bd9b0cd89d09d51c5d9111e2618e335429a618e321e1191525f4788b1222618811c643d6d334534a090f2866f86698211935438c6f93d5b4334a09c265923)
(k 8 24 0x1d23a86f96a51c57c718bb18e2cc7883a4a398654c8b8e32825d478a92464a18c195329250cc79be4dcd514126e3c4b101b58f2d26855d1750da51d4d1be28eb88658ef1ee1de3dc999430d63d9220e328e8ba262a61bc1be70ce697532257cb48de24474a8e14d06a97523252547246668e92e2484791521c45d4ca92343c7515d1a4be9860c31e207b8d348cafa926554d334be9712425889e8b484739a1be3298640878817661aba6a8812425345891ab688c9d72a628e9e97922e1d4ae969332050a9aa489e98f1d244ca088d2daae81bca986d1c61d49b8c357458ad228225c46b326a9390fa95357cb48e92824dc22654ca099545c1952fe37a8e618342b6aba4684dcaf941524c788d5f411a23cc337d3d2d43a48f9431be5e4a4875332574810a39492fa5fc9e8ca2d4a93843a4464c08898bb1c238c508ef1d2ae9aa53511))))))))
(br 161
(k 7 17 0x102eaada16e78874c788f7204c6abe06493e68c9787b22eaf9491e65f4a92323023cd911f21d55a43a47b8f944c75031c64a36668588a11923c4caad24cc1f2654cd2821b63e4789415a45b4b7a664886f8c91e2684c79d132a1ee34cb78e71b6898e15ec4ccbda426a8708588f30ea5c4d31e21711f266829a6d8f744cca9531c2698e72823c4d5028e5ed211ce6a91116e898669392ea7081ee1ac3d96f34ce12a4384748c119aca9712d53d)
(br 90
(br 158
(k 8 24 0x1af2de21e7048ca8e1832f6334bf92330c898e321e39c9fada26e60c0e22453727e2322dccd1d2bf8246bf9832ea3a54730c48d8728232a5d4c493f3c21af2f69b98722289ade708b793716f16f2326a90f44c0eab5e5046f91e3a55d27e2dc37d4915248487ada12f1221fcb696f44cf10ae96d2824f8d338c44c699111c6638cb08898660823c749c266448c5b8e90da644888f33323c8f10878f144c79911284524879371be2ac912422a4cd0d31c639c6f9415c55315d09914232c719e2304be8ae9b315d1523a911334684bd9c13ca7d4e1087917226da9472fe794c48d0b1a1d2ba8a93324e4918918f148460adaaf8da8c197b1e637c22c6988d9b10fa624d52ea708c1067d836bccd0708792266a8c117530c799660d32ea63c6a9c273a8e0698cb16639cd18c166d132f64dc91abe0cb1c66b460a266aca39814bc574909812e27956f05486a975385834fd69)
(k 8 22 0x2dcba893222898714335233363255f2eab69950cd10e0cd0ee34ca1122a4839e6257f32e34d3744c714a486ecea88712270af2b68439831370d6898af9691920e7b3646d5f246245795b4c306accd226b693711328444c909222648f09b9792fe27c578df142708e31e65ec1acc197539c919212cc2446496932e74cbd9c1132ca8c78871863dcd48ba97f60cd591b3265ece951c6040df14266af274d8f0d7a6ebf9232423a4c395f222a983244884399f2ea32c7babe3c42dc7997607199a24c913856d4fc5a4c395303421c4afb6ac198931a61c7893f122654649235256d50454c9f8af92330d1f))
(br 106
(br 144
(k 7 18 0x5255f33a4cc05d8e31eed799f31e9ea6e4cd7b0d09e2b78624c0b3a6ccaf8f154c54cb489b89330654cb7aba4cd871531665a4a3818e3a89d2de57c3f893284598598932355d65c091132604cea6e3c457d87166302b7a7ac88674598f11532be3dca398913e2ea63cd48f11562347bb3aaea6e5357f1d22be5d4c9)
(br 72
(k 8 18 0x23448c13d29278aba5349794732237d6d33407b11a2ac498e14dc32cb6aa62be3c43796e3a4a3822ebd9471c29b96d2a6478c39ceaea261d21d238465a262a651cc38df5b48f854c6f1be47d1b30c0de34c739170d31b67189317615f1a66248b9952465e53728e35aba1133349b88d16e2c48b13f18e2c4499be0d631c498bb037c78ada48ccd22622c5b5b55346d048c78aba1b47725e2ec1b644d5d24cc35a429248c6fada44c7482925bd3744cb686d5353315d01c661c6f8af6755d44c5893d25e4ccbc93f5b541)
(br 54
(k 6 17 0xd6ad248ca991f27e7046d933322b6828eb49335b43b9622da7889d0f10698e3302b4a8e4cc6f88707b1be21c652ea06f4d5a8e37cc1ad26a4c39753347898609d34c999411e239d1307091f274710d22655d)
(k 8 16 0x9e97930e3c55326e47c23461893192534bc9750748ef27435aa68d92f27e13744c468a496d3c48f8c928e226234524b69e247c6494716c534b895d1923c44b8ae8c92745e48b8a3953284648a391919245c8993a34c4b8df16d1b5ec19b3265ec888e744c1d2664cd38448d41192ae93f0718e71be898c954c7f03c46f8af13a5043f82dc3f94128455899674698f74dc46c288789861a450434aa6b6aba4bcc70b130e36c6f96d27e48c70831e36d37382898288bf9534fc91992ae8bc8c953448c51c6392327ae29131e445cba8b31cd2a648c97ada7c80e224d372daae9e2b4826e60c9f9531e2508779691e24fc749926683c56d03ea2dcce8f69bb02664e11d2504504c92740b795d284cd4dc38819aae9831f2274524794dd132821e26acca88d282b6a9a46533))))
(k 8 20 0x16e28e54ca49953847c854c879472924795d32ab69816bc7489b95329245c66d470598e91843eada604d8874b2a16e63ce2879574788ea232123232b69620999795b4b11532461e4789421841c2b79951423726355336264a921332d25fdaf07893323c2f6879491e22f65245d9a6bcada644810b10356bc9a775491ada6c49b9026455f0708812fa3c4bd93f5249e95f3a42665e474a1e7c84fc8b92327c5b4c09192466c4c894930e45d5317909193e64a664bc798b489197d322999863e4a917d08c8da5249187c8f2184123755691f25248109f24654ada8f8a4aba0548612929f9b62dc8b8ef2461be48cc39a343c51cc392f5ec1022a56921e2a66197b34c998e91233527c4d09491526487894928e3a44bcaf9922dc7c89e88f36d131d54d))))))
(br 87
(br 161
(k 7 12 0x19e5b4c09cf23e2d6624cd8e916e3c58d0f13cc27c750999370d31b4cd16b19a655691812de22e5bca388b2eab4a426a878824237a26384d50c08df23639d690d31aa10248478a262ea709710e11b55b2d4c681e2899aa4448b8f331d3d)
(br 143
(k 6 16 0x116324b4848c384458df27e5cc978bb1f2b495b5d56d24266851d2311e61c439730d20d31f156d412463dc87986ae939)
(br 99
(k 6 14 0x1ac8d8e91a625e9b859d231a661c8986a8d31e233c978e922e9e87184bccd1e26a9215349c86a8f12725bd4123606a8e92dc2d45b8f923645cc322633d3d29a27a4f93956d6d)
(br 173
(k 7 16 0x48c5092166c28e898c922ea49332824dc21c7497314128e48c5f99b0cd11eb4ada1e4909e61c639c1ac54839d1915238c5b8f92846f1b91e63c4ba88111b3546548c848cc322e3a8f921e3c47487887921e6448c9aa16e354748cf13e484b533489ada15d3545d4b51754e45484dd5d0b398f2d5e51e6644dc8a92fa5a5813853d0ae899b9e6e46f1e62263a843c9b92330e5d4dc8de3cc999e508796b19160ccd8de909aa4e54d)
(br 159
(k 6 14 0x9e90f29a524978f326e39c648a68691492ba3c8749831c64f85a4878cb4f4a696e32419aa69332ba6445758d1e60e95754119239c0e91e639cb4aba51cd55cc355b93856d)
(br 181
(k 6 12 0x1791e25a48795d16d1d48c98d14711926648c5b4f31e2634dca9a6a870c7998d5743ccc398d372b688c9690b51aa6e51b0789a690a8e9e8898a3851cc398d0f2ae94d236b69aaa092f)
(br 166
(k 7 18 0x25eb682a48d8d32462464bc718cf59cb9ada6049b96f1d24cc6f0cf63448c8b92f1921f4a49733cc33d5d12f13e38c7c843c91ad23248d879232b68ea0e215d3225a4f2af622c8d90f3341fc7b86b17622c999472ce4bc8da262d20c929266a6619a3c4791812d2504b9a36b682665a4bfaf6384b392357451ca097331a8d922484d5)
(k 8 17 0xcb2d4789835b5672429183dc679c31f23a470ada2465b82465aada4848d19239c384669a60918972f634ccb1223a56d3cd4708b17646c5a48986117e3a46483cc30996a39230f246d6d5041ecc791317650445a6e1e238c739170bda6e2de5fc49b1aae8574d51ce5ec4847986a98331e5ec678f9574cd03ccc319eb38f932218234c6696a0aeb9e598f3354d78358f33a433c6a8e31a62dd1b51c97ada2ea0912cc5d4cb23664c32d832f6ae8a91c915d08b59cd79c15a439e5a8cd46c54a8e4bc0619892cd471d23798d25e9c8306654b52eaae98708caba644f28659e66e54725e0bf96aaea6e2a5813853d))))))))
(br 67
(br 173
(k 7 15 0x3846087086191327c459431022a5951960e9181524799712d42fc6485a9813845051323e4dd5d0e153450c5bc9998f30655c50d8137aa695d48437d3f3541371525a53d21e534328f638ce68c93322d2664878e90752663454d0b89954f42dc5d93343cd5068c8d98643c5d88b8cb1bc7997d4f4b528628664428e43c7191f574798db2865c4d53242e63a487a7e24255c48ccc8863ccc897d1235a53d29a47cbf5b4cd)
(br 181
(br 161
(k 5 12 0x5d4de9953221e22cc67a263848c9aa06a8c131a5a8ab1b6898e10708f12d4a92826553d)
(k 8 23 0x65467cbc9b91812f247d9b1a217937a604d49d13c2a48d12be3aada5a4ae81de9fb3e59c1d23dc43d83302a39732ea61828eab99b1565048789d1b633c5fada2dc718df44c43c51cba91b27e3356d30237a32a60cba91b31eb698127e379c213f18644ca0ada59d8d070ada798879c733e16a5b87b8f31be43c3689d30d1f2d20ca8f12324ea263bc03f9e24cca0aeaa49e95b45b4910cf2de6f46f96d27e68921534d5048cb11c63cc788588c319e2fc78aae3a4c8ada5c4c696905f96d1fc157236634f1372b6991334334af85b4a08e1634799175749d0aeaae61831a898f332aae981322488575135a43c4c0a426a86691b2261023ccb7059ce10c091e27da30dea3868c5bcde97d32a6046f51c4faae54c5bcf32464bcc306192f354bb18203c9133556d2fc1133c48c8791eeb699607b2921222a4de97d5b4c09952ce708f3246304cf0e10cb1863b8359172264f88b952654df2d53d))
(br 141
(k 8 18 0x29a47c22e37d671d250cc88f11793926045f973119654c89230ef1c645c755356d0bb04645baa664c2a86d34645a263bca1897055ccaa9a5743485f912b68c93340bb28eae9173c46f85046daba3dc9e8e930c068d9905a659e237c5f8e9574a1a263849109e9191c26686d09e94928e7882fc7f44c7091f192ae8658e111951c648db55c0475b49123e3848c85d47ca32324caaae6193a0d9999524b896957ca1a426a8af9530cd16e47c23e3a4baabe618af93f1c2b38b9aae54d6d1832fa55c50cf10b493f2ce708e90e9354a18f119514716e67cbe92359c7b8708bf3a419151d6f2ccc318f32259ca99951d25f4a191755d6d4f4b5)
(br 93
(k 6 12 0x878d524248c48ca195f1629e848d3d57448c6daae1e243c8c9234cc19a9e98325e6181c63dc5aabe169242ba9812665bd4d1375741e2a191955c4846d8f70db5757335513)
(br 69
(k 8 21 0x156708618d10f21fc3587096d24c5b8af89333628474a7e4dc14259c748990f2525532865c53d0499333265cc5b86d1c43c83e92f2be1624649e8b717e4bcaf996899433c40fe3bd5d2860cb286899422c44c93a36c32c798e91de37c66c7493a38c3846b1261de5f93f26e16d2ce5249faa69e8b6a9a36c3dc788cb1b65b94324436c9b9433561b62fcb7484d506aa7a53448c749572862466049984087930250c998caa68a98db1be4cc5343c84cccb15630c3686b2442dcaeae6789aa0b71fc3c8598a7153286558cb4f4b509fae6444a986b15d16a54d3d06f0d6152baa9a47cbf5b4cd)
(k 8 19 0x4e9691ee709861be6583c8709ee2dc384a1a7a16a38451ca6850a7a0fe2fc79a824dc648b723eae93a16a6f8574b525c1ee468ae8b52743dc2843e8f727471a2625c3cce132c6d811f086a388d222618b75749e8b515d19e4bc9e97317e44416aae89d2ae898e132c6d9220912ce51dbb0914f4a194d0b71662c5811969f8468162cd9e2324cb16e50c50c649572de6d8df484d51911aa2e6ae8b50d50da2d53d0d532c534db11927e2dc918cb1b61be3bc7908f8ce66c3c902196645331a2322a18f10f31f22dca191912332c50c5b88136c688649523a8ae90f2d255c5a5670dc8fa37cae8a90f23a8e92869e851c7893f27c5b8e10df4f4a18e08c92923e45ba9a24423e5cc7988f97e45d5d29a0452d2a386f1f4cb1910ca5e4b4919292324a195736cd505b956154708408cb4f4b55b4cd))))))
(br 72
(br 106
(br 144
(k 8 22 0x4f47b94909eb023a445c4f4e699d142a394926ec49a619b67cda9cf26e54c59d811a32ae6a44f5891ee4dd832b63065748d95b26e60593332af8d18c09a36bcad8e95bc524b58625691e2524b79532be9e93361c3dcb387b91b30e6655f5fc604b59332bab98b59811894f5911171be68c3e87883c463ace3a45fb46aeb2e312534f09912fe0a49e2ae9332b6645c53ca1e25a41e23a5c519eae8aba9a2beb393368cdc8a6962bd81be5a9172d6714558db5a41565ac6d98f34d4d26ea185255f15d5ecb983f88f1d2b79672d64cc5349ba86c68ae93727a2bab499116f37a64460d6910c5ac308b5087af62d2ab8c4baa6354d7948d)
(br 54
(k 7 17 0x3c419ab4ada1a61841ee3a4a48db34c8f9861813c434c388c7162b487b97b3026a4a4b1a898a386b24650ce175415b26ea39a61ab17e5fcf12220d32366689322639c6d83a4c30f133a18644cc198f68cd31bc79a8e15b2e648cc333e99838c5d8ab0ee11c448df34d3f5b40e334c9b93327e10cc68f306f33ccd3841730d6635c52b6698c718d52438451c635c96d4c189f947312a4adaa086187147d5d)
(br 180
(k 8 20 0x28e4797b1b60df1b6668b557c6e48d97b19f0d33666ecc359d6d03eada7c98105fada5ac13d3356d67c1ce2acaf8d351d131132362acdf2661bb36a89a8215f44cbc9234dc1a637cc48cb26e5ed1336c2da59ccd65467ce296b0ddaae504b3a2665431e9e99a27e4ccb59be5e4a985b9532be9bb1a0ce0ab2a659cf11be8999531c36ca09331de0b538477855cc191b4f4ca8bf1147c8db6ec11755cca953266c69a337cbc8674af9a31c2899794dc33a44dbb26e2f6698791b609e116674cc91b5b4df06d8935b57951cc308b18607b31e45c34979334a08d0986b69e6ae82dcbf0b72ac6d8630e122c3aa89abaa683888d2da0a3b3a1a4a69d544c479372f24fd5d3441be12c638db44c7c8638cd53543)
(br 104
(k 6 18 0x2ce50c638b70c3176bd97f2da8993f25e6541be33c24cbd9832d637c638db16ea48ab95b2fe6254d2a633a0ceada3e98968d4726e8988f2f247d5d)
(br 160
(k 6 18 0xc795328e2ceaf99718e1a30cf67d733122e64cc9b949635c5574f2851c998c696f23cc38c498759c7151f0df3c27a463cc396728e57c63b8a3126345ccc398d6d4ca8f31b63e4c31c247c22b3aae93f29ab6979)
(br 174
(br 143
(k 3 4 0x1a59f10f246618df)
(br 155
(k 6 10 0xad8f315616e2d44998615f5fcb78d33363842ec6daf60d3346c0831e788bf5ed9d5cc2ec57cab15f54ccd8cd8ab2344986f86f3361c4db63513)
(br 121
(k 5 13 0x778770e72d461851c6591636c3b8c717e33c348ef051cd309e5a9c230d6d)
(br 97
(k 7 18 0x1dc5a90f0aba9224c9994713d18e4cd0f44c3c44cca999d30e56c07922c558c712678ace7780f2788b51c24ccb399d2748f1b61b65fada16751c999af0d631cdf11311a2dce90a38cd17e36c749875b579036d1b28e3c4236a397b2dc51cc08df23d1316733a3c41962ed672dc5ac5d99d1be4789197e36d6d1d224611b51c6d9575b5792a631d5f06ac63a925fcada2661cca92353416a22631c6d93a2ec7486b19e2fcbca9254d73)
(k 8 19 0x27a2d42b663c9e88639c26648c9e8df2d467b1acf8c19332ce6ac2fc6daf654cad86054961cb986a55f0bf30233c3f97f65c28eb597f35261ceab125ec9989998119eb98d48b38e9524da97f5342dc558cf0bb55c9991ed185b89322233c6d93d1332fea6953635130d78bf3c45a8e11b630233cd597b08b2b62acce8e751ca998727a89851ce90cd33a3c59f0664d5ad646ce18e73362ad470b51e27153d17e8983786ac67a8e5ed131130962ac308cf3846d91e0e922ccda66d187888d2261c53ba3349d1b6246c499515f60c6fa920b3b3e5a8db4fc274cc8df27e5ad332a6c686ecad9a32666346359f33491af2b685b86724667c8d82dd4919e4f48795344cc7)))))
(k 7 17 0x30c798df55ca98c0bca45c50d951b619b605472220c31e64fca99e236dd50b518636d915b444ca396b32a31a4dcf104994744c749952da59cb522e0cd5b49ba7e46c5b48b9b12b691a923e43e4b594326622630c46d9117930e48cca96b525811332d627ab69953c54d)))))))
(k 7 14 0x1e244c2da604d695331aae8cda7e46ca09c205256d574c89c24082daea85b55f28e5484687b2d64fca0aba708f15a44bcc49530ae96b30eb68f1204cd0a988b19e2ccc3aba4e4ab92f0748b3232709411e215d3848c957282664878f130c609435b595))
(br 112
(br 156
(k 6 13 0x2da08b2265fc9f8de5d56932a0de6349faba06f31abd93f55c4dc6997b2baa98152dcada6049b97556c27e5d4ab15256d5f)
(br 174
(br 166
(k 4 7 0x16913a2ea67c51cc7af21ce48c9d2d2c088d)
(br 158
(k 8 17 0xde19f1a663c48cc7a6e55cc3b02022b0291879a6e1a627c9198d19644ad2195362675410c24e88d354284399231ce12c468228da22c59861d810c24f8368cf15613e7045986849b9663884dc71947604a1033cb5b0246ca10c2bfa2637827c9fb027989b96d33e0da4e89316e0ea16e9b94127c46846abe0c24640c88d1c423c3689d284c303b30e4dc2b65fc6136257c6f1c93cab69020321c4b68282288c24fc8cb2a6d436b1a0a12be50448cab99f1e64fd8318114244cabb1a181114f298d5adb55a4b5)
(k 8 22 0x3dc51cbf95344c266248918d18f313ea39530f31865ccc79872a6ad8745230879a31bcbc8d31e6a3953266ab87986f4fd813342be48c459f13aab696731e24639d7f2f6654186cd8e31160e2285230379232ac668a17d46643eb9a46da31e63525b4748b6b321162264cc716047d5950c31d267cba9c532ab58f3524a985cca9beaad8b68df1260d311e66c1d4799421c4af8936059f4fcb51933065acbc97b3021bb5b4e6a4643c4f93f1672a65ac89b1a3cc604998f3226ad827ec68f313f2661c5815b446c23cc333e1567993f59c68d5b16d2b6ca96ab482ce524a9a261291a04588311a24c493625a4ad8611bd030b3a2859538a54cad93a89a8219b30e5a4d595622628e4fd9b3765cca98e299531e25c30c89b46bd8a98c49533a55b60537)))
(br 204
(k 0 0 0x0)
(br 158
(k 8 19 0xf35a445807d13ad198d465812be6e5490c215713a6187494327eaf9531624dc6e48b98932a54c58a3217d19427e2dc6d95b184449372a62c5191d41122c5193726a8b69f21672b6644a98b131a28d6d48c1a6a18a131a1d46a81a62aca691925e50c6abaa30ada1f5695d4cd0bd99b1ee46d7d0ba16b5d44dd810922343ccc699511630c9f19e22e33d5b02a62ac4b87f1be2ddaf18405d724615b57546c60427c6fa322349b95f4fd491372a657cad94116d26ecd8c6995302b58b597b2b659cc31371371cd3f14916e63c9197d46c46952336d68a495306985ac432b651cbf98637aae1232a6b383996650c55ccf19a57c55cc35b48116b30622c9f97f1a32fa5fc739d52da4fcc0aae3363562a4eaadaaf8a396d236b384596d6b4684de8ab8a38c31912a4c6adaeaaeab483893f1e61876d4cd97532a3ccc685126e0d31662acc6a323cc9ba7e48d81354b5)
(k 8 17 0x649d26c42ad433222a437c6195b3222a48f03d91e38c5587f09f1569989987f186c89421336449d0a911e50ca719134451cc892f2a65fc999162322746482a4df23e4f9331132ae5388c8a9192618b495726651c54b12286464999162663252316921e5cc558df95739259d3f26650c91b2221ee89f15b43461c8a181cb7a714af88b0da6b5790c325e7945e4d8b466497d1573a230d9117f3e58109d2662da604891160b5ad21ec619230ca4788b28e369490918ba98d785812842462244f91975461354cd)))))
(br 182
(br 90
(br 158
(k 8 23 0x1e22ac498b728e38c0e2a4969704f28e66a8a486f1d21245b8610a2194f28450452422cc898e31be3a99a24248c2886116e5f47944e87988b0f328e334b8ace1f48935431c6687113e1f4f11ce0df1a65bc35aa609f16c6fa8e4bcab8698c71122925d46ab46af95b0da74827c4788b1264bc9187d354668e71d25998607d2ea618e3149234c106199a39ca90524e095f2d22dcd09e51e4d51822423e8a91741a6478a31661e48d8f31e239c8103e9aa1023c47999a14916e4488106a8e71a63cc6791951ca99871beae90f30c3347984487d1022ccc35bc5492f0798a967c1717555d30c89ab61aa3cd3f0cd1531be21e56d472d6684c31e6644beaae0e930c678a94e4464918574c3524c16542a4408a995f1be3c4ca8d533543)
(k 8 18 0x16929254c8f15648c48c788f319227ccd95f0c95259f0e72662beb98af9d20d366c8d8cb11656c389ab1ce10f2dc388b31d239c1c44e84b2ac8d84788b0e61c4d368d472a68983b8cf0e92465cc649a608f0ee32c8d91357c7496e24c47c44cd58df0d647c9190f2b66987487b8e968c8f96e1a61f44f8b71663e5691e6a38b9a6661846c749870e719e634248711f434cc35254106a5493aa3c98d1a21447886116e06f8e9524790c23ccc331e1c48d09f0d30fe5a4bc95f67d3f))
(br 106
(br 180
(k 7 14 0x13f2661bc6389e8619132666342522427cc907d2b62cc4588983c8c91b42298f1bd471e6ae94312326650c1cc8996232430869112a686f8e2aba54c1f45b987534b391716650cf90d6baa3aa67477a6650418e899a21160cd196a394133a89834c5e46111a24c79a8e504c30cd35acaaba18138218663c71574a0a7a2ba9f86893d50cf1)
(br 153
(k 7 16 0x1751812f2329e506d16e30e795813c4ca88d11728e5fc4987317617e5ac748c7274348e7087a8e5ac638f32461a4cd2a62b663ccd96b18e3cc22c54d8d1e631cad973282619de13f28ecf8a08f72fe898749410e92eca39865b8328491763244b91aae919)
(br 159
(k 6 13 0x798588f31b6ab90f0f90c21b6324699911b4684c799530e644648db55c87a9a23e15636d0f0b713e1bf5ac7f2becfaba2b66f8878cf8db5758d)
(br 174
(k 8 22 0x15723e5fabe1f47381de61a1e21e4ea8e33e22c59c478cd13a5fcc498633e2ec45827c5987122eab95f2fe638f35ac112af98f0afa260f3ace2cc47a4646cc35acd08918c29e834cc311e6bc4b88b12321e5ec4b88b33ed18f351c23634c5d89d30c9310f05ac74b468791b2f6a3816cc30fe57cc3ace31cb712322651cceab63364f4919813e26755314733e8f9e217663ca386395b31a24c7307f1d23c4658610790c237c732741162dc6391256c5d9230c759c3086995b1764988f0f132a634248f31b61849d30d4119f0418b311256c918ef1cc8f8db2f63cccda8e17f57cc18bd95f19634cad879055879274274b70e234da323e3cc6fa8e1e237c6da820db2749330c4b99229228e47c9d1ce25c690f331a17651dbb0e232459830c8b17611643c5d96663c38a2647c8d)
(k 7 14 0x14908a8c9910c2179524d09911f2322324490c23223e4a4b02a68335472ea112ca9872e248cb594328228230cc38114b387911a1c4638bb12661aaea480fea48d111a25d7b023c4998644c6bcbcb2a624689b552413a24cbaa925ad8155c6f50f534f1)))))
(br 166
(k 8 19 0xf90db03487b33cd30722fca905fad2408398d3092604408e32c45b9230813bc78845cb58a3204548692663e4f30bf21e48c778610a23c4246b48b11e62ac7886b1a6408524358bb204c093322cc3054c8b3e244c8bad22c48c8f11f21523c4c334446cb485895f16e5a4799734fca18c3079bfa604b99b9162a393321e48c78b2215638c6d85baf20da5242d8db50c6187f0611863c4799462d66b4558db2866549d152644c91490a30721fc7c9522c454c7494935a36c7c8f217b14645c619792462c4db16e3bd190891952f245cd187cb7250cdb0a99471cc89989186226dc9a10d26f8e33e2b48448610da246464a30db1122cc7486d1466186da5e5a4549920290c323c719175a43bd1934475)
(k 6 13 0x7c8d31b935e5aca18778f963c811e274450c6996228634c3e4811623c4aeb8a2ae30c8787d09d31e37c7c9d159ca1b2a0379822dc448b146436a7f4615a43c88c8fa16657c794449811bd5d1d250c75))))
(br 174
(br 198
(k 7 19 0xaf85516e3342d2af89e9490fe27d5713d26eca9530a0abed49330af99b34c999535bc6a4ca94129a4cd6b15f3824cd7f1831ce66c99ace26e59c7d0b31d26d4282a98f72362ccb48d32de524b5b2a67c1ce69aae4ccb3b2e27a4dcb599b2661a666c9d0d211ea98d799d0b74dcb39491b64cda95ec2dc26eaf926444334d58931c64f48792136cb48afaa663c54c8898f0c799b4dca493acb89b95f35646ca6afe5ac99967604d5)
(br 91
(k 8 22 0x5ec8db46061ca0942224c7a7aa994931c4f4d306d88923634cc756c68d5f17622c1165a8a994712661a6e2be56c3465a8bb18e2b669a4263c51ca987d4dc8f07b91e24c468d20a118ecb8c39333025ac749490db4dcadaf61b61b6c08705a968d5f09998f2b6bd8a39532d6af91e4e9aa0e95cca387485d947196d1abe1d2bf8a39e518eb585ccd529a5a46391954c3a48cab621e464db3342be4dc748e711628e57cc391b68c6388d8c75acd52cc0e61a6d18bb18e33431c8f1a32d2334c78e90fa39ca087122cca8b594118e5ec748f930e39cb315f33e56c639332f65fc9d14118ea69aa4e567)
(k 8 20 0x3dc7c8f10f14f4998c716a39c524ba86d9752925f49b8e755c45cdfaf628e31c4dc5f9171be6ab2e0bd8e760c8b9aa2acd591b18eb399b036c6f3358f1192fa6547388d9492fa4654726e292bd86a8c321e5a4739a366d6f0d52822d44f48794132e29cc3066ca09aa36da351d6b0d51ceb9823c559cf282718c11b639ccf1472825f4cd8db3ca31c73ab66982e65ec6998663cd51191421fcbe8ce8e951ccd0b9b9a349e5033d492fe4dca99aac086d4b89873545d45a97338259c679490862accd0e31f239c6d9c10618691a65089e89328ee097f1373a473ccc987504d50ba9aa5f54d14d59da968d5f06f03c8c30fa5ccbf98f2225a9210d20fa5ec5d98f15639c4f83e8788611bc30c8898f094b52421a5a33548d)))
(br 166
(br 156
(k 0 0 0x0)
(br 106
(k 8 25 0x1ee3a4b38c957cde81e4df0c245ccd1e22ae3e8abb2a63ca082be3e9e21a4d114332a524aba8e15725e51d4960d752662422be464a494731a50c6394121eba9335ac1e265433487b2221ea3957306baab631254c679951171a21173343e88d6d4ba99555c99ae61212ce34443c7b8df6cc8caea5ac99afe1e21e2688d32925fc1b47c88b9953c4909330db50c43ccd8d32feb5b1a121334788d132a4cd895bc24219c3086d17627459cf730c5243f92137c2326f99121e2648b861654998648c70d2688a49432fe4cc87ad6bd843cc198f2fe908f904659d2ea7c8b10c21a46486188b2661f4a11f1224cd32ab48af9372a60fa7b85bb466547c85ccbaa8e5fc9ead64cc57c9b995236a18af8af98d372b59332864589083461698d2fe9087c99a54c8b09e8f926e5b99530d910bd93334654cc897f2be9089ebaa65569175292292286b497f21e9089d37d81)
(k 7 17 0x15b3224ccdf1e21be23c2a6a4a321fc11eab9692662fc9b9522dcbf86794716e325911a2d7833ce31b62a633cdf322b3854cdf1e21a214e6d9ad5a4998ab50c7c843d492be6447c9d202248798636d492d2204d3099b4628c78a861c63a4999561fc3c4c70be95f1e2749191b65b829cdf1ee20c3d92f0fe27c638b31f22fc5b9521b637c7c8c734475)))
(br 181
(k 8 19 0x2b651cdcad21ee2fc7891b0d19421e4449b938256d6937a3e41e21e4c8869484a093a6a89087d0df1e22be71b461aa3c457ce330e3796a1b62d23c43e9491f22be4646f941274d51bd19a524b51af33a3e462434c66a423e457ca389f274d506a97d1a63796a61aae2821e2b49571a6638a385a4dc8c71b918eba9aa788a90c323619eb495337cbe8db06aa8e2dcab8f138d811b934631c292698a955ca18f965407d18e788e33343341e85d0ca1c44c9890fade89d2c4484af95716a1958d)
(br 173
(k 7 14 0x7c8b71d421e668f117561ccf86f94322e265bd2821ce3e49d35414750c71aea5a85a8e73323e4e2afa1c628633ccd8b7334a385099d2f6382c89692866ab0230221e2dd752e25043c4738f95f466c739a663c3e45493a1f245c618f11a663d6f2723059508b17e34c3f8930d338c738f1282274b1)
(br 183
(k 6 15 0x22e1be3c47c8ea1ee51ca98f90fe5c408d1762cda919aafa420f93356928639c789aa35a6f437c738a1aa657d752d43c46f8e718e30c5595f1a65a5870ba9af43c334bd91b55d95)
(k 8 19 0xf161d1b2821ce2fc6f92f2860f7644a18cf1be322718718a96758728e19a5042a8a0b3ac782d4c31f222e6a8db3462f646c6db0e242204548f91ee24c5d8e30cd36c69b1e51c51d9755d75064c8d9aa5043546f89f2d473aaeb481c639ca08a967430c9098f28e204a08e31523e4738db55d751751171f236c73aae5ed690658db2a6ba96912646cdf0b531233a3e5576558307c8f71626a97508baeaa984646d97b1f248459aea5f5570ceaea55d870ab9475d5951532366fafe1e2045cd88bb6a52119a2a473986ba83c4d519e0e72cce091730ca187d06aaae2dc8b921334b50d52fa242ba8a91626f9410599c1484704cd96a50c348c68db3362ec558b1335870264f11f23dcd55c41b65087911e22437cbdaea0de6345588b2d4588bd8ab28666d9f5a55f))))))))))))))))))))))))))
(vacT 86))))))))
(vacT 131)))
(vacT 129))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, true)] (rootF 4) :=
(pb 1
(pb 2
(vacF 130)
(pb 3
(brp 162
(vacF 162)
(brp 142
(vacF 142)
(brp 126
(vacF 126)
(brp 122
(vacF 122)
(brp 118
(vacF 118)
(brp 98
(vacF 98)
(brp 86
(vacF 86)
(brp 82
(up (br 156
(br 160
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 90
(br 158
(br 175
(k 7 24 0xa99365d40ad9c238d6d2a658c9b12ec38eb35c6f84d9991023ac609212c44982a663c9f9ae70838c3d85886b28e64d172466b8eb5b49f062c9b1d66b9662e4558bb0d717258cbf0ad9c23047587045d4be8f2708bb1ae48d6331c6582cab68a93846f99e06fb1656c908c3a46b686f8c72ea4856319e2a4c3)
(k 8 20 0x7586f8eb15518e5ec9b8bd384c49952423123acd754c3ac35c6189ba2618246c878c31d65e92354d6507249b8b2708810708bf17635c8d8e9555871860e14dcdf0e168d630e121e51d3f2da079af6384898bd594b68cf28e45d5708daa632cb2870aaa43c618aa9a317e32cb759c1c22ca66488b2a554d71822049090f0d72f423c4f879172284578d71be44c8798e32c54c8d93f28e71855cb69c22f47999e16d0da554d706d1e6654c117a33cc356c384799630e12fab28eb50c3ac9b923031d532b668ca192f19e6557527e18e2f46792f2ea68d6318b2c663467c3d8bd1be31cc4aaab396d384a9))
(br 173
(k 7 18 0x799771c216ec4874913242aa95f1832ea4ccf116532a589ae11f2765d49f9e65f84ccf16445d8df0e31f244c6f98e2be644b91960fa32c5887195e2fc7093b22667819e4ec5f9833c4459ae3accd8f90c10da60c9d88b3a44cc9d99913a61ccb9be51c2c4dc84e99f2ea5f99357cc3)
(br 169
(k 6 15 0x44c7d1d12f4cb95f266226458708c19c135cd88f318e33d8717eaa8af8f150c48caf8bf1f23cc788b1274266e89a96449f981)
(br 159
(k 5 15 0x4ecd717e3e4608bb1725d55f1e232c758b99e606fbfa18b2e62ecd72762e4ba8cb1d6b6abec6985)
(br 175
(k 7 17 0xeb50c7c81163049197762c5d88d35c759d20224bd3a56d1966046fa421472ee37ce930c2ae2e4d488b31e64d6d2fe66cd2a7616d1d66185d97b1963ac88aaa33cba8bd2fc5b47897517637c6389b1d62fc658e916d30c594c09c93aa5f4f29ae0eb276cc97934a6081e45d8eb11632c7cada4686b9910b22ec638bf09a444658f1274b1)
(k 8 18 0x3a4be92121e2f4d71be3e55705d92e66c2f5331c2aa98515517350c19e38d3b2ee70431c708bb0e161c718cb19eab9435b47901c243d8755c5cd7f133312bc9ae08baaa6b99b2463acc31964583a41d61ed4323e48c999ae0e26f86791a32c70aaa5787586f99f1c66543e8cf4ec24232d6d075ada704718cb1c40ae18447c879a5302369862c49b0f11c633cbd55c5b45e9213123c5430e09552ee15ce916215643c589be33c1beaa8cf2fc658b92343e47186b8cb5dc38d731d68989991f614c10899c22f4c89211e232c60cc892117a19f176484918b15b4bb9e2ab93a2daa3975))))))
(br 154
(k 8 20 0xe322e1c667867874aaa6097d1c20de63843c539c2658f709921e6d82a4e115e43c7b8f119415335c9d8e161c3d91713e31c6590f1e24b828e99953385131d6175384578cf1533222bc538b913e31c6592ebc87b8758e91b62dc4eaaa4fc8795f22e3c4678cb2fc43c4ec5391721e6d8bf2463c447c5f92322e57c7898e1ec47c8b93f2be6595617e2ac1d23acbf15631c6d88f15eaa90f1e202aa7645c4ed6d3c4cf0bf3162751f1231e233c89ab651c2fc638ab0ab2a42a90f13a3c467abe6189d836d551ae5e491878ae651c6f57d143302ab95b0d731e38c439791591c65cd8d2fa6055f3043f85648b9771ee1d24cd8737aaa91f2864fc3c47191755c38d5b2ec2e45f90f1963c4970e31e2638e10f1244a1)
(k 7 21 0x35c4288b26e28c578973a42fc2b2af8a31822bc5b9372aa25ce90919ee36c990c729d87063abe1bc9b8a90e91b65f90f30c3dccb19e1062a61b64dc4892e8b9c2152604539c613a214368e32da304a19172be30cab0acaf61825b94302f6619b635da50c238d5f04d92330250c48cc1242c3ac638455461922508638a915651ceb)))))
(br 159
(br 160
(k 3 6 0xba8d137a54c87963)
(br 94
(br 178
(k 6 14 0x14635c5f8cb0b51d638c38c5a97543c9b97902fad667d7307b96a2e4baabe6489110f2765b425cc936c39aba8e9276214b69c216a5ad3d09b8db1c220c878c93354d)
(br 124
(k 3 5 0x879ae38c70937)
(br 79
(k 7 19 0x38c8786128e3dd7513b1d61847b9e210e3ac4d9522ea4e851cb528c3dc1e24c4e30c23dd752143ad593242322545399243c9b9820f112e274c9182384634b682ea7b8875e5532d55f17e32c137334a131a2da26c3895b1826642ea3a460adaaf9372e24c4b510625c658bf0b53ac87a7a26e2da2da4f50f2f2116af98915f50c384b9a6e668649e24654d)
(k 8 24 0x6043845d4c09ed33a32c98992b996d0b51ae2fc5d45089517e3bd0f1eeb5933362029ceb17eba9834dc6b9311dec393b13305f8cb5d4a396a065992a98db1ee6093b55c06b96a1ae25c4c99232c5f9b10b6aead493b5e55357cad816aa99823bd1907593b3625b4c114e2fc8c8d20cb54cd285d2beac87584c8a72626c47baa6789170418ef1b6674cc9c53341d655cd2b0e58d3707599a5f92f21e1712ce5b4b18cb0e226460b021c22fc6b8e32a6075aea7087112232c60ada31254d7157c35c6587b43c1c258ccd1825c5372d53d0e31ee1815d4d285f8749565e443cea8bf34a624810d2344978ca0ef4dcaf917286508a999b3c4302f48308deaf2724dc9a50308d72f257d532feb68955d4c93344cc5f93d22e26e54c8b88b334789524654d))))
(br 175
(br 104
(k 4 9 0x2b22446d9651c258c2dc6d8a95d4788d5)
(br 157
(k 5 13 0x778e332eac8bcb02b69a536256c08911e2cc588e95b4d28bf3626056b3c41811663a5915b4b5)
(br 90
(k 8 21 0x1d272c4989b1563acb95d45d4598e93161751164f9ae7b8758851262ac8d0d554c1aa50c748f75d4df0d71261166a8b93043542e8788c10ea6a4749ae2a651c25d8137cb10931563dcbb0e30259621623a57511a54ce79ae3acb70a99aa2ac8b8e316e2345c9961763acbf0f71d27c8748c10b59aac08bf0609c664c458bb17e32c3ac7496e588f90b118212e2c57550c9bb1a04d9ae22c559aa3a48b826ab599919656c708cc8cb2c44d4a98812dc608a935c75866cb899935470881152b1aea06d0dc8850b117e464590aa312214a185528eda94935599102b69911531be50cd996316310a2043f962ba86a9631d6b885d4a4971312384b12a4048b6a4647097535465ada5581525d4875b42a4b58cb2e2b18b1902214b70b1989665653353d)
(k 7 20 0x2da56c4590f2d623243d3d16d36235662c469b12ae43c2ec99534f104fab218d3625955722e43d3d2e4708b18abb3256410655cb197537cb28b74dc564ad8cb1be3bcb18eb2fc62465851cdf664709750df61cb295631a2c4508e134a1651622858137c0c958d8d0290df2d6f483425ad791dcd50c2c08674ef9a33126a4c6b4a4f4da96561c594da9632dac1a9220445c951112c625464aea1812ea6f88b23254a9a43ccd))))
(br 84
(k 7 12 0xf7156244719171de1b645d3721e1ae38c1c62fd6d12a5e46ba6611a13d54c6d96f3ac8ba6e0ab0f2184db1c63248b8ef46487a9a1922e4708bf31237c7c90f0b69923e45f88d6341be38437c708ca0eb4dc8786a66a7a344b5)
(br 166
(br 102
(br 74
(k 6 12 0xf317e5946d8d11811592a65b89b181284ab22e2343acb299122e3c83847794e36d0f0ac89f22e3546146414923e43ca18ef29c8bb02464c9)
(br 177
(k 5 11 0x68829c578bb5cc419e23ca3acc919b25e6246a97e6341b4648e325e878df)
(br 197
(k 5 10 0x1a4a98a99594dc979a24f42c46a8eb3c43bd8d19234a4f581)
(br 104
(k 5 14 0xbf2ae4dc1a52ca51cc19331a52ca67d7305b9a5235875b4ac99b3cc779e216e3bd8d)
(k 8 26 0x11714e38c579e22dc524c08d51b64f4b38f143c1224cc4d9533c4798df20c0c4965524e08f75b4759e243c21e4454929d7308b9652e650d6d2a659c7790f1c21e2604778789172dc43c9b1b61432e6624acb4a6d4b297532a55c579e6a4b0e21e3848cb221e6354878654ac9021e45888914e675a52341190c2444bfaea3549796f1e21e2c18f31be45c3bd795244083c4888c49e65e48ba926d58732259c4643699d34a6d5732841e623c21c6a9172cc719e243c6f8234b2a923c4a70464d525e624b39732f2235491025085bcbaa661e25388785390f525871be4d95619b5244086b2362dab98eb3123bc6f8c49172b2266b69673ccbf07a4dc98332a5e56d1791e63acde8f11841b635d733368b83bc46ad646c978ab13636ca7232595491be6481765fd494ccb99651c254c594538ac8e1204b70798a72a6ba95637c1433665cc5ba92c09b645d3710f26e10f564c489b90f604e48915258d)))))
(k 5 12 0x6890f12212e244688f32661664590f17609145c999791a25b85b8f726c1f4ac9572661b44589b27cd7))
(br 158
(k 8 24 0x5f88c8e14dc55cac8f71de3e46d87ca1e1c23e4a4a6e2a64dc759571ee3bcbf1111823e4a192f11a2fd6329ccd08b90f35c46cb18871ee4dc879661ae7589315b1d643c9b93e2ec97826e50c4db2a45ccd2ac16c4195b12e2ac19a75a1e4dc7b96e25e54c7b9172fc0f72a6ca917334cb0a1935654369171175d4988e93046547b9171c2c685b49a93756c9886ba2e0e314e2fc749892b62b65b99719a2e2a1b026345c58b262a988b9564bd8716316e304f32d410f26ec08f32d49905386d34a1561b4b1b467943ac6da925c4cd06b8c14d4378ab1763ac354cb17e3466e4cd06a86b312334a48eb3845b8b90ba1c4608bf27cb507593e54c538db22e2fc558b10b905b96330a54ce135c7586b8b12e245ccd1ee16e658bf0cb0cd54cab2d42dc558ef1d645c6d982baad60e133419a3acb7949384b51de58cdf)
(k 8 22 0xa38bf266b691f13e8797326e37c7b8ac80aa1e55916655d6b2de624d89732748b854dbd3022b267c7988b1d256cb994735c2c45f8429d25ccc89755ac8b8f75b4f11c216b54ca38e9074ae6799170971534ec8b85898b1662ecc1ae60708bb1366b9622ac59a3243cd506a90f1e2ba8e91995ccca83d8d516b35c26c9d9662ec5d4eb0b5aea3c90f146655572ca2ea1aa45c578bb32ab99192c4c91930358b132a54cd75cc8c83c45e54732a64aeaad81662ecad965664ba9e23e4708ab14613b2d672c709ae588b71192f2c1b0e37c43ccb061074aa65947988d3246a88c8d52c4658df1ee3e4c10f11ee5e41221fc598890c22ecf11ee0fe2dc4d9e645cd726232c758df2fc1627091119667c5f8f903e8bf4c5370eb26e43cb589890f1d63cc9b8f098b32650c6f99b30e6c49baa6595753023dcc90ba8f72ca2fc6f8f91223a56d11ac889b96d5e43e53b1371d6444bc8f72763a585634b5)))))))
(br 94
(br 160
(k 8 21 0x18e70ac61c2b28e4ada0e121eb68eb2c62da4098b332a98708cf3426e47192f2da43ccc98959c54c3a5632da3ad43051ce158d5f0b38c3332204d717e1532be708c331c6589898b33c75aae1ae3aca18cf0c25b4890e10b9023c7f2364b81a8832d4b79ae1231267086f16e2d4c71762bc61ac608b1262a64d8b9384618b555c1c246c7b92e2d4cb0f72ce2dc8b8db2fc2e4b69b301ab26af8b517e2bc6b86d8d755ceb1571d6778cf0c48cf38e5acc59b32beab8eb2da19e22c41ac64bc9b9c62aca9)
(br 178
(br 166
(k 7 19 0x6b89b19e3283a44083388b2da788bb9062fc48b0e242578f71b13122866a4c49a56346195f2428d8186c4977372344f12466a4069372329e26a4d89a51a250e115d42f6694b723e1d25b4d499145c4f58731257c6894321e30d630308ca26e57d911231e2b595b0614f4a19796047088d8e121e4dcaf979186344a195619e5d4a184488319e1b5871815e49099266919)
(br 96
(k 8 19 0x1231de1de55c4d9794ec0c2345634dc33c7589b50c55921083072184909921d61e233c988ef26416c6b9371d636c7489730c19e3256d2b64c4718419de3a45b5535ac4ec308cb1d6324989811e231c7186599e5a8246c68871966046da626f4cc9a52be5f48ca2e1ae5ac9b8b69373a4758618cb2ac5ad0f4853503086d8e32a633c74b028796b22e2d645cd89574848d8718d293257c618c72d6b185552118e38c779562141c655ca1b023acb508d9372c62ae9db0e50c4d46b8b531250d6b22e8ca7a0ca4647895523e35c32c6b8ef232ab8c9035c8793d4d5572c64649b96a13d4d4668ef2c6b58749711313029a93d16a464b6aa626e5ac36d1f3ac21e9e97319297833d572a61ae9e8cd22e4bcc0abe50c6c4d15bc26235c678c92d63acbeaae54caf890ab650c3ad79075aa6186af8ab1de45c989434f575)
(br 186
(k 7 21 0xf735c718eb1c236c6791755c1e29baa605a9814dd87324b5830ee68e13326a55322e4c57317357cad8c08f15f44288795f2b61759d0eb1b64dd4306123e48cadaf20e91c250caf8919123acb512326250cb195f33456d6b0eb2153d)
(br 161
(k 6 17 0x428e90b6b32625631560fe26c3083a84f4e316e35d5f2d4a98db1568baaa604cd0b54d4b78428e927ab586343f8b7214c48f10c62acd1)
(br 183
(k 7 17 0x2462ac878854f48c84848c8e14f49a99d23e46d550d71d63bc708c91a25ac27a618db1a27b9bd23218648c789371a23ac7096a33c8d93155c58c19aaa97321e4d4b72da3446b86896d3bc648e12321c233c688cb09e9c26b86047896d4d4c32d46049e8bf1e25b4eb54c54c33c63a7a3acc485a99a3c416a6b8eb21e1d29e92325e4dc6d8f119a619811a246d5f)
(k 8 17 0x16e3bd3b0ef3623a45b478af22fe618d10db1ee185871c20db33a428e931a3c4459231de30d3755c2da428e90b51a26241fccf13630cbc96d5ec1d2cc8f118645ce6a6e0e922e30c3a56b634184f10c3b1a5e4cc93b2dcda9bd54d630e91920851d29db323c422ecc8f119230c9b4bc1d630ce91b63452106c467a26a99590788cf2b25ac5aaaa5e57b3025b435c6d9916241ee1592da488c71766193114e6784c58714e748e30f126e43d210bf1163ac6b9210e30b2b689d8e31d63a49bb124c47096aaba6a1062ac8784dc6521ec08851872d648c8b8368cd195210484cd3a47182647b93721e748711c6a9871ab64d435c7182da68d2326e45ce948438abe21e4dc3a4488d70aa1ae44d210e2af91b55c758e12d44ec7096318648c8b8894653d))))))
(br 177
(br 158
(k 8 19 0x7b88519e31c6b99a4843acbf2320e12aa43c7c8e925e1845f8a19192225094e2a666caf9552865b52130ac381c23ac389435d454981232b590f07590f6047b8bf09318e214378eb5ad531810e13345fa5e34648ccb061575122aa97d23261cc09370e2719210c095338c9199e5a86d8cf1d201d44097557cc096d2fce90aa942909361b63ac7c96b10f1f2264652a48c8748a905f8973a46587118e23c4cabe4646796a618878c72322325ac7c9c63dc75848c6d906748378aa88f1d2c3a6e0a71d23acb596e17b23230d8726ca189096b06f19e3acc30b5b1a638c39212866657130aaf9420e911e1bc639862145392e3465ad7515316e1c4748cf06f12622caa90f38ca19192d4c1)
(br 166
(k 7 20 0x97a2e3dc7585985b1362dc19ebb8b75ac689e22fcc48318831ae3a4758d116e2a4644b691626cc48db61c0c717626c4387b3c45fa2e1d23aca7312508b59c248c18955450b1a6045ec7096d30297aa630e8781422fc290b2224909d22a4c31472fe54d19)
(k 8 20 0x18f0de31dcd0f91923845085b18e2fc6d8cb6347885f87f1c231d170cf16e1c231dcd61c0d21ec2d46d8eb0d21ec5d5d419e3acf112f2d43c4648c397335e5d4aca5e1a58d2da428c1119106284678db6247c85b98911612ce950c4bc2143846d8c116e3dc71b1a3c4d113617e3ac8788793621e6245fb1a33ca703e47b17e15c549195acc38448bf2dc4783dd8933c3a430eda88f63c61d674bc5b4d08f92142dd0696d1d2a989b2d44bc2b91917e3e46083f9af3eaa985f8c933e3058d1e210a66c7b88b14e679775e53b0718bf1b65edab2b25dc3a4bdafe1f20c25fcd2a5e3329d8b71b65f4bbaf261c17e2fe6bc6daf2baaa63324846d8f17044bc7b8bf1d62dc6d9a217b1ee43ce31d636c478d115e2dc5498218d2ee695871e2c488b8e10e15fc45bd29b8749191523acc3)))
(br 158
(br 90
(k 8 18 0x1212861422626b93723243c71aa61c61d232c87adaaf8878ab2f65ac638cb19e4649b9311c6c08879210e354caa92f28657d670d72aa38d5b0e32a69d854d7538443c60430c679875547490f35c21e54ccf38c152678e909b2da3a4d71862aa38c910d73049f26e0b22644397d0fe38c22662c749c632ca9ada2229d89d8c73055f035cc19a127c31dfd16d57d7527646461cda9532dac08ba95b3165553723670aae0c35bc302384cc8bf61c3a4c328e186554c393b302b58618cb2da26cc155ceb)
(k 8 23 0x3bcaa8e3036c7597e6191755c46c6d8e326e13e1544ec9897d2da5acc389da6e5bcba8224224cb17687919534ef23636c3023391b3a4c311620c3625d55526e061a1e464ef1b613b10643db12862dce92247094e0db46cab3341d25ec638ef25c605190ef2ac71835c6d98656c3ac36c6b986b7a1e12e3bc54ca70d70cd0fa24c7c8cf1ae1de254389590fa3e5191bc6d8971d26191709d8711bcc385b5ad5730426e5d4658ab30cb58758f744c35c749371d643c678ca9082ecd7038c3a471a6ec396b22eab921232608a684dce91ae36d5721e0c32861fce923231c8786119c55c7b88310e50c879193049099a186758618e31213e47592226e57c8c955384a1))
(br 154
(br 78
(k 7 21 0x909371b10879b118675a424cd5305b4d8a464dc7589194326e324b55d49093155c4cc4f89b9c2ad89092305b47122254c2caea5a86d8908b53acc31922648b82fcd71d6bc98557cac88b88b26e4cd9d16d46417954c6489f18632cb69d6aa830c3495348c648db14e13316a4d8c719627c3487118629ceb3042ac879de16a5d4f1)
(br 96
(br 52
(k 7 16 0xe914e32c1a87a26643c308a71de15665b1a0eb1ae43c5388f39a1e8b7931634c0afa1d61ae9990f1de328f11c60ef1c656478a1e4843c4909064dc45cd88ef1e24baae1e22fa27d570e321eaf87199635c5f4988f148c5b5795d40e92fa5c4479893dd2130243c778f11c621e4c478aea2623c47197d0e34ed5710f1ee554778f1184a1)
(br 186
(k 7 17 0x28633c33c3a4f121e3bc718eb2861e233c658ef0eb32471ae65f438caca6eab82ae312c38cb5ccbfb9a614919810eb13e3bd3705b8ef43c7892312130c65ada5e435c75a66a983bd231c65ccb68f1226ad82848b99d116564308bb19e3c4658ef27ca985a9a526e3acce97d1e2226564adad66198516d33e16e7b8eb5e55f)
(br 171
(k 8 17 0xbe98918633c3a4988611d613e29cc90eb31c6591719e12e624b59b638d8d24228627c6b8e93024c44c43e8e32d41d626c6590e20c4299d324634ce88726656d770cf55490ae21432324f93326e30c4882ead62864657b0c39cd634c092133a4dc488c95fc604649212f6b9ab21d236cde97b11937ab593354c3a43ac7488b21e28c9f1b61e243c518ef1d636c7498611632c3a46d88b1221d238986918718eb0748d72e638d8d37a43c6d9195ad530e30cf146324538cb1c67b96a186564c490f4856d)
(k 8 20 0x2ee5fcb597b19633c45c6b8c30e91d627d3321e48c67b1a3c477830c51a6651d6d2624ec6d8758f162436cbf8cf2763a5590eb21e33cc487590f16a33d7b0e92765ec6b97f0eb2b23bd6d23243d330e91ee33c779192463c43a4678cb1de4647b8f115c43cbb97312a6f4898db1ee48cc09864c43bc43ceb1d2464c0ab2b7aa61e2564678aa8acb0e2b2c697d16a5b454ca19172b25fd7719e90abe06daaa51c9b9890c954c27ceb19e90ab60c91bc4790f0ae45ce3))))
(br 87
(k 6 14 0x3a46b89090f1e24f86924638c618cf0cf15238c6b9372320d722e33c61a42aaa8e3845a93b091a42624778c319e38d5b)
(br 72
(k 6 13 0x7b86b8a13123ad2115712117e2427b8a311e51cc318b2d668c598a11061ee478388b36c44aa767886188330e778e1)
(br 66
(k 6 16 0xd63a44c92319e24633c551ee45c2d636ca39d610f2ea29ceb1e248c4f8cb154678f74843dc3393b2a45a875833cb51723dd75246464789331d245855c379924dc22cb530a43ce1)
(br 90
(k 8 22 0x9997b30e28c9b9d233c78a42384484749110ba38428c679811c2c382ea9197d5b48c955196264c49111c64dc678f13dc45c9893724655470916ab83ac998e11ee2ea3848b2aa485570eb0b588f35622cd730c1d62a85d1165ec9f1c233c88abea3819e7b97f17e1d6645811c2aba760748d71d6ba87b88b5b4aa92155c1e238c758e955c88abea180e118e33c5baeab6a4661c71943232614aa9371e24ec898708c09432f24cd7518161c4d9552623c49d87488f30c15535cf732c266ba9793ac551551753ac7896d1d238c44c408e93848b54c48c788c314231c899372be33c38ccb1c261454c4f8a327638467b0e1e233c9d8e122d5b)
(k 8 20 0x30e1f451854cb69b13121c47b86195313e262c48832da53447b0e29c5faae678b587f22e276999d238c4587593718628c33c4c49f2465ac1a4309761743a4618951d6174551eeabaea2d61ecbc8c31e21ae3ac898551e26385586110643c648f111f3acbb12322e22e47c999472ae56c789861e21e27497f61c604ac9895e45c822c2e9d63a4898918f13dc659324b830c479b631c659462d61ee28cc92462462dc459ae45c5d4f10748611121e8f130cbc9895b43c4cf4844cc35c48c658e34cc9b9193dc7888c8f130c3c4719324ec3c4ba9d62463dc3ac478f125c5593b17235c8c9165487187f2a657c4cc3da464dce1)))))))
(br 166
(br 192
(k 7 20 0x8441224848b8e91e2b699d1142debb91725e57c384488c925eb691b7a4705b111b30e57c5b4f126ea183464bc3723bd3325e30992b6845ab66249b8c322e57c509a50508ef192309b112321e54ce897726e57dfd644192b69e23a254c5b53325ebc85cd3350d75)
(br 97
(k 6 16 0x2744f8a1055caf92f5ee1113328c678bbaa6ba98d04e9e26c45791e087b2257ca393734a285752243dc5f89094216444828c33aea2fc4e9b109d2fe704d29123dcef1b64d89107b1465d4758db2a4142ab8c713622d19)
(br 69
(k 6 13 0x19e26c71975226344759e21ee46c908e90d23c4918a92ac45c5b9894dcab850c7093e4bc385533125e435d331792866247093650919)
(br 151
(k 6 16 0x4ccd48908ef2f61d23bd771b6384c49312da3ad871530d89592da4ea66ba8d10bf0f62ec6795e09516626d8f31a2da6497f3dc1462bcbf9ab3845082fe6acc3b1eaa96f324bb9530a95b579)
(k 8 27 0x26ce31522ac5f8db0e9038c9f5b43da6236c8caae1ee31c758ef2fe22e3ac690419e23c2744284e8af2724918a91d6685750649c2244758aa870aea548d72742fc9b98b0c917e48d8f3dc9f08796d5d45d49d0c93dc4dd795dc1de32c419b5342aa88f1ee3a4718eb2de55cbf875b165dc3a4ab1422ee43d8d09d2626c47b9e2a98598830de5dc719471562dc38c558b75ec5f8d71d22462dc31c7b86f2ee38c558b75ec5f8d71d2c69172bc2aa3a50f0a9aaac69a5142c4a661471d63a48ca220c2704d2afe31a448a10d22463bc3bc4d9234cc9b8eb13750c24613acdaeaa393e28e5d4d29112e64647b8baa66bb86db122225fc789230d236d8719e2ae0aa90f26e5dd751d6284611e231ac49b14cc98878877aae43c8c94361d530bb3125dc8b8cf2bc1545adc12da0b636ccf2a6624d291946ca71572361332ad751e21a47787891b48c13a9991b54c8c9a228657c3f8d126626c748eb31236d21)))))
(br 66
(br 124
(k 3 5 0x17533220c74921)
(br 151
(k 6 15 0x788f70db2423a48f16632c2c8c90eb196564e0831c758bb4ccc922424443cdb1923c46790616e5f8999212d42fe5b43c5532e23dd332423042fcd28832249b33206f324ef)
(k 8 21 0x45c4645596d0d15d4788d88f13245ac788c95dc7b0d110f1923225c4688eb362999372be50d75332a98664648999132ee46c8c93b332de8678bf1e23243354d87062c688832dabaaa655cccaf20f60e11e2ba9b154ca18eb02c89b5d4758709d222448ada5a8609230e950cc3a4203bc878830f11d63d8592742ac3790f16e3acc10e122c3ac77b0e2fc21cf754d332ae2ae2364cd7b2b22a623c5f97759cb5a7657c3a48d8b50b51de3c4649331ed430e31d636c748ef1772d537634304678bb02d4379c63a4758f10fe649660824d89119618222c8f038d332423acc922433c7488916e18c658eb2fc0cf6c489236304908eb06f3245a8f120c9f07b9e238c758ef246484999371561e2a187b8eb1c646ca98ab2f63c53b2f246469)))
(br 96
(k 8 18 0x3c4324ef2862a43c51922e1a21164857922ee985d8eb1864f8748d722e30c458db48c55cf71471d64bc9099615e4ec38c7793b2f2a991f1d61f2688a95ec3bc28c7190610e22ccb2865ec8ca6613e3e445c659231ee3e4878c215643ce904114e418918db1d64848b030a6643c4188b1ee978c326c51ca18ab25e3dc718e68f71c69d890ab24c430cbc9cd1b638c7b843d531ee3693647c8f07594e32c618bb0485375e4e693b106186624bf88b4cc21c8b88f1ee979360c213e318ef1364bcb593350c47cbb97b464a10f1087019192378833bc45c4188b1a2a19191194cc27cb783d1ee20c458c326c950f91d63bc718cb11630c8b93323e46491)
(br 157
(k 7 15 0x3249999d116344192e78ef09f0f91ee1c2688ef0c4ad6f28cf1bd5766455c72d913421c2ac92f06d8d11f23ac78aae4cc778bf97d2d62d6c79370a98a30fe70a6630e5ac8d937266bd8ab89d1b646c77ace3c45d6258d061cf29b155d9934a1373bc5a85511646d8d1d26186258d15e3323e4bb8590a18631de3847897b6258d55d790c91ee2ae43d991871e21c63dc78a663e48d92f1749b)
(br 161
(k 8 20 0x6392125e46cc926e4643a42cc4a8d715e649892329988b17b20c3c51f0788e94cc4888323247c90ab21066247892f1f254c9089788b3a49b0e91924dc8caee04f92f2661ed752423a4c92325389992134416b1a49799e1c236c2f22e92f2423a4a726622e4cd7b15338233c33ad664b1a03a49f2de89b561ece08a319e4bc5f4cc8f16241d29996f14611620ccf3824bc90ada0e946c708e354c184a99d60b689b38c7491b2663ac7093e4bcb5953634b50cf0788ef1121ed753123ac6109111e1fc3396b1ab1ec788690d47492f2a6176909421b638cc48f90f9384ab)
(br 155
(k 7 18 0x17b784979893163162e8c38e92f654cbc9176646341422eaea43cab9de57c274488f115e18e2bc75a6622cb70bc88f4cc66445b121c62e9522de3a5772420eb0c4aea48ca94cccc95713e5dc9788b1f236c3247098d152778f122e4849b)
(br 151
(k 7 20 0x3565fca98810fe63457832c5faa67597d24239e694d88e91cf62cbf9bd3666dd131531d261c54c749872fec4ada2a6146bc8f15bc2747b8af31c36a63d751d269490ab2312384384d8aea30c639ab15eb385499f2da2dd7108b3563627496f1ee4d8de8ef36210e5c4508ef1bc2e2648ef17478816d0d4a989b5d4e119e30c6d8e91e2879211bd1e23bc5496d2f2625a551c30d31)
(br 163
(k 8 21 0x5f12a2841c23e43849f14632cbd8af152ba92134a3783f8cb1522dc8c8749563e5170eb2321c638435c611d62e8aba3e4848b0ef1d6384d8875b9e6645787797f1d62bc6f23e33c9094e2a64857705dd595d4788558eb1572fe5ec758a991b1ee2c887ab2cc8f1174909a211b2cc538ab1461f2458709d62bc6787c8e11963acb707caea8f8268a91423a433d1f1331645797b16d1167599f1215dc9f2d41bc7c8f115e0ad97b35e5acafaeab6aae4845b4ac9d21eebb8cc87c9191ee3846f2ee33d6f5e41121a2cc9b134ac48789d2484c31171565e46d8eb3123847c8831121d636c709921f26257121e5dc54c879896649084e8671ee5e4408ab21e062484a123610228cc33a49b)
(k 8 16 0xe91961de36d7b0eb1ee3bc578638af2623adab1232323486b9191d27c832c489de4848b91930c1863a4638c95d4908619160d221c61919274579460d71bc3a58d18e484b7029106284789192e22d648c458eb18b1866e4bfaf618eb89170a924645c7c8baba93e1ab5acc18c7af60af1eec19b133e17f5ac7baf60f91d227ce163d8d0ef3c5891c9312344ac8b398f62c8787f0e91e23ad872421ae30c658b70f663c1bc6590e6c4f70f10e32326c4618eb1bc8b0b7196384638d70592ac324eb31230c9d54c0f64e8f91891c22dc7c92322c7b8c38449713122dc3092322c0c23c474aa615245c788e91ec9d2423dc5d26d33))))))))))))))
(br 192
(br 166
(br 106
(br 112
(k 4 11 0x7ba6e43cadb4a4a8612da998a48f726645979)
(br 182
(k 6 13 0x18313330e648ab1be46de92f2a49b91330f22ec6384cc7d3dc4d8b116e17e5ec999d511643c5b9863343aa61d4908a3dcc89755e42ca6444ccb18c73225d42690f30dcd614f1)
(br 161
(k 6 15 0x1a7484639d52ca8b96b35c5ac7789b334bc99d26619a4ccaf84ccd733a19a284e796f655731175d43c56311712e3bc6387b2f23dc4eb222420ee654a99d231d8735e0c2718d796313a6f99233a3c537)
(br 177
(k 7 20 0x25e0711d236cea9a939a38d4957c0af9d2a49ae31c6d8e323e25c5f8a484484d3a47b98643c524879161f4b71a321ec48918991a136269cd4abe2dc3964d9926bc6152f21ec387b8e306191b1c6a491f25e43cb75cc9e8df)
(k 8 18 0x12323e37c9a89a90f0fa1e22845795b4cc26a789165b85249a8e323e5b8f75cc2b65e4f151c2427891f1e4648668bb18612e67c27cc69a7524c59e237c458f71b11e238c458cd1beab90f57c26656cbf8ad98662c879de47c9a8f70478679372fe5090f30c4c89a9371d24588d957654999e208795f2eaad97f23637cc89793167799a0e0a4246cc31166546f8c5a6e1e2484c2a664d85789d3665e4ce9850c23dc9a84cc879de3dcbf8e930c26a9b8749375248b0fa5b8618af25e4cc34a62cc79952e68d9b921e4cd5b3223dd7b1494f55915939a1f4ad90f0999173349aa6e5e44dd9115b23e5e49babe25e1354cc3e9792dc8f9530f110f35c8fb122b65e55f61c47ca995f22e4d457c5daae26a56471a6632d731ee46d77)))))
(br 178
(k 6 15 0x78a421a50b748d7f2542dc78b0e16e75478a6e2c63c49793762c5b49b99256c0c24856d26ec8846c952424bcef1c1384a18a195b26e3dcba91b30eaf979)
(br 175
(k 7 17 0xe081dc8ba366ac6788d9b119e384950ca5cd4912112a6743d8f11eea193711b2426c55b16333a3dc62cbd99d1be4dde95fc26e6fdc121e484c7b2211b1e23a52105237e3dde95b411633cc188d9836ac47c650c35fc384ab10f2fe6fa9263cc898b61c137312fe95243d75)
(br 74
(k 8 18 0xac89f694709530a914e4bcba8510d22247488f8d71b63ac7495b0d727a4c4ad8e95f4650f28787b8671765ccb595b2363ac6b9172fc07b1ee6ade932a4bc38434afa6e4a982fd952a6ada66418d89732ea2361872c62a4ce9c16548d9c2a491f2b61756553722e648bd97726247cb58ab9ab27a5acb191f1144c49e93728e56db10458f74ccb1864a8e2b6a992123eca8e89775d59112130e714b78f72a622e8d87ba6ea18bd84bda521e3c8af11648cc48f723630c43c3398922e30cbd8f72364d89091b50cab0a18638bf2362d89b91e3ac6d94e15e31c2ac5f9e63253322e2a67049087930ca1)
(br 155
(k 6 16 0x9e9232f65645bcba9532ee194bc9de34a6aca99770af3fa3293d3840c1aded29952ee9991724636cd59532dc5bcbda865cd490654ce8eb5bcdc9914cc36c79923116ab8ce98937222ed29752f22ea6494356ca9)
(br 84
(k 7 16 0x879de3ac488f330c4c4a195b12121e1e6f48a303cc6148c71aeab699d16d3ad33117192c38a3917051ada5dca19214cc7049e94365418645c47a4650ce89775d5910a18653845f8d71c63ac7990610f29238c759431e69993d186558dc8d58cf382d28a98cf1949e8f30db20c559165e40cab193333a1e4df)
(k 8 19 0x6f9b111b22e51cac92f2866c47a4a392f5f433e46d6b36256c779473065649ea4628e67c7492f43c34e27c8d9ab27a60d6d10f27a48c799de06524643c55a6646cb716d3d24f48d9c24bca1b0e27a2463c4453621e260de91be625631a122e5ace592328e3cce79d11627044bce89837a57352416d27af49b148c8784d9ab2b64bc9eb0e50c1fc588978c37a57348450cbf93d1e22fa624d28a39af2a647cbf9171572366198948c878979332a63c4bf99d2ee625870919171e23246558cb9943525950e927a5b4a981fd2da4bcb995329c653846da1e16b33c7596d3c448c789432ac45c678612fc45ca18f89f92d645cf09b13bafe96d352648a99fd28e34ab693d15336cdf0ef3463ac4f4a12463ca08ab69e227abe8e90d2adab98ab06116d0b61845191f1e64488f2fc2da779a9362649865e575)))))))
(br 158
(br 84
(k 7 18 0xb70351662dd230329862d4759750ab94725e50ca99d62acba92344430c418ab17e3dc6b98238c6d9171c231256c54d911ae59cbe8cf0a99b5444b50f26746d9be2a63849193b0889b52cd6303acc313e4ed5762c0b25f8e10bf444608e356c6d9174dccd)
(br 112
(k 7 18 0x5ac8b88b8a752418e2bc478e945c292b58b12eab1a460d626c6d9174dc58c9783689ba92da8b1841a922c5952ca2aebab0e37c558d29471a326e654c396533613727648cd56bc5ecc69d2c28748ca96b15e784d29870de5d57f2dea48a498732a66c6e5472226792f0cd1d260c639be2da56cbd838c4da6ac585ed353123346394968c7596b2c618e4b8f71ae26a524a18eb61c274dc8971c6444519b14ec3ac6395b1951c63a4bdaa64ed3755cb5)
(br 78
(k 7 17 0x2febd9873265b4609750f30db2c6264619ae2ea16a30c669ae4d96d1de9086d17d0d52fcd28ef1b6a48b5953121354ac8b91dec29351750f72465d4cd19661ca98c10c313232cd893b1d635c5aa921b43047b8ef1d6c28ba8b59a328661c778c72fa3ac659829a8b922e8c82c65a8e92425d4d50452223043ad492c64843a4a73348ba6e2a65d45f4d7ac63a4df)
(br 195
(k 8 22 0xda0f726e62d3b31e6a96a0b33161e4c316a33c8899a36c7489baea1d6694889191d2b696b22eab8186ab9172ca2dca999a37d1b0ba91b18e1bc879c62362ac978cf3bc5b8df59c04d8db694caa765248baae46c918c491b22e354df08799a77ab60cd1533acb692f19e1367498b26235d0f5bc0f735d2326e908b692125e05d8f748c4844890f4dc588c125e54cb72ae36ce911916e0b7464b538c30c0e91822fcc32dccd136758cf1beb18b18d52ea4d543)
(br 155
(k 7 16 0x8c87baae2448788f24236216f28e79ac65a8b73542ea619590fe3541ee26c798b730cc122266830654c97ac6704b51b671830cb2953106b190f061ac6564d51c636ce91752de5ec2ca5bcbaaae669213bc0bda763dca998b1d2b296f2eaab92105a95735430ca399a60d6337c5ec4843bc4d8b715e5f99a1d61aa2c44f9d238cb50b19532424d9bead917)
(br 111
(k 6 14 0x614748ef2ce6c4909351e426c778e098b2426ab2230456c758e9111182524b88a11d2668d5242a386a89933a5f47481ae5aa6a60a7622c3164c4509af2ca54c7499a1a71b64d8e95b563)
(k 8 21 0x5d48baae43c908369b10c769418645c6f1b68c8564489aa304a989b43c43c609431c63a46d94e0b715e778e30e929c799061232ea56cef1d24bca988791929c8b8d71e65f8719432ac38c8b8c49191c636cca90f26ca18f32849099a16635c368cd05d98b26a6ba464c487835c87aae2dce310f18255c71887adaad92f0b59a1304889b10cd664878f74eca196a1426bc2bc31a4846d9d23ccd297b654b596e5b428e12e1e4ad8c32bc48d6f095304d51ee8c853a1e14e16b6bcdc9a32ae5fca496a049a324bcb513636d0f38c2bc7b9a32de55cd8a86b186b96b0f33322256321e3dc43d212b23bc664a39211e645c7b9432da16265479a225d4cd644304908a38a32924845b8ef3a46b82dcc31ae1fd171c61064847196236c7982c643cb59ae1c49aa4650cb55f41821825b8a130c6d87f13613b18e618db464908e90c31110c3305192d4eb)))))))
(br 90
(br 175
(k 7 25 0x45cd08cb0708cf5ac8b89b1c632cd08e2ab82fc7c8f75ac30cbb17226c658e332662c87983354a99790f71c643d8d1b15f46c4718c38d72fa7098d2f25ad430c317e43c5ac8789090f22e6b8ab15330c65aea2dabe98d1b131a5ec6593a4dcdf13219235c5c88b16e30c5f8993ac3163546796b1c622cd71d643cc1031e6fc6f8b333ca98b95b49b9b133e6a8991822a62e49d2fe9d911)
(br 178
(k 6 22 0xd71664c47c89d93116638cf12327b92121e45c2c4c998b22e22cd492121e4ec6d5b43e9911326c48897516b0fa5d4d898726ea99791b1232a1985)
(br 190
(k 6 12 0x7896d2de37c1b4b6a1e7041f219e3883eb52ba9c13da6c4c59912da1ee5ccc198b06d1f233c71aea37c9b93b30557)
(br 198
(k 6 18 0xa49231c262c2a6b697e22c12355cc1ada7b81f4f1704bc98505f88b15e3dd6d1531d637c709172924eb9218b292a9813b1c230c3e93148cf722eb698334aab90f1495e4b11574dc1713dd5750c5e591)
(br 96
(k 6 15 0x2fe7045fcb78bf1be1ae62c6198343d530459ae29c758758c31921f4919963e46f8e31721f25f83887d1369d86a88b1f226c61a1eab84cc6f8e355c5c89f1f254d43)
(k 8 21 0xc71f2709171e233c589a10708f131eb597954ca4843c588b72e66b8b328e9994315326645c878c728651c788439310aa2bca18578fa648bf10f32c6f8879491c24c4a199e0d722e3ac5f9e2618e21be22c599790d623c4e87129250c4d8ab94928645c798b91c222c6f9ae0c71762d61bd87186644d785d98736620ccb93b3529188b0d72766446f94726c718cb55cf707b9750f237cc793b54c30c9d84d0d72463c4439172255721e2e45797e18b54ccf89d99311632c6f8e355cb13542e46f8f91d60d714e4c4598cb1c63e48c80ee224f135c988b31f232c9d55c6f96f3dc518354658eb0c199f2926bcd51d62e4baa664e8af21e37cbf1a32de4ccc1ae60d51f21e29d8eb55cc18df61c1e2224a49aa32c988c31d638c6f8f92c490851c7596f1c6ab95350d89))))))
(k 8 19 0x26e50c77aae4cc35c6f937266a49732f21571f222c77a46794a19190df26643c36c9d8c31b4c90918f72bea99491be2466494328e18e1b4878b911e464c35d4bcada09b2e6524c92323e42fcef09d8ef2fca188f1f21f4ac8c94cc9d16b17e0fa998c31e40c61ac779232d6ab9331ee5ccbc942043c8fb3a60cb993736245c4a949356c68af1f42ec5985b4a4b1a23cc319d2643b9170c197b1562ec598fa17ea49592869993a0459bd35630c4d8b30f245c7d5b49b9435d4f10619b12d6274d49c12ca3e98535e908e1))))
(br 177
(br 166
(br 102
(br 84
(k 6 10 0x10621c679be12119e798f7186918798eb1be33cbf02298324633c3097e3c8718af17e07b1b6c69be0bf37c758b330cc91572ee3246191f24645d19)
(br 97
(k 8 19 0x2922bc9087499f1629190f1d63cc6f8a488f8f34846fada09130e29ca485f11e748b30f10792f6748db48c2a67588926247c6da1e5b8788f74645b4758df23264879879b1a33c7b91914924246cb70f11d62bc3392f24646c8f0e923e3cc7b88d232b68df2fc17e5fc5796f1832deb69e247c7582bcf12eaa38bda5e6887894923236cba86d8eb30e5ac8b9a31233563dcb328e47cb70f11122dcba9d237d5f02dc4792118e1b4b6a927883c9ee0ca8c8c6811e909572fe47c50a465ec978bf65452460cb7aa67543c91f61c4bda30f108a5d55f3a4878db14934606d34a5ed4927a3dd8d37c9b)
(br 104
(k 6 17 0x3c471848ca397716254c7b91f17e5b83dc3591e4bca397350c5247f3cc708831174441fc759111c21e6a1b1a31a484db)
(br 111
(k 5 11 0x68d9b32a694c49b10e15548b9435242be4c4c921e31246c36869057db13245f8c224457d435258d)
(br 195
(k 7 20 0x979171d625eb68554cf11a5b4744d8a921761b638c7494e64a86074a926449eaca56cbb92f1b654c638eb2865b867cab92118e788db62436a6949197b2ca644d89d51b68babe1d247c5f86b8e91213aa598b718e36c3c8611c66c51726c2a6744c88b13369194325e5acaf955362708708e91c64bc75a1e14e62519)
(k 8 19 0x18d14328e524759e24643c57508c91f2465d8c709198e47835c358bb19e31c8c942578e9090ada2866c48c8d2aae5fc4888f3c45fc979c61232ae799433a4b30bb2b651cb791f1d22ae378db11f1d29193624236cbd84791f26cbe98b0909e24646397b1b64bd732dc0d7372595213c4ea9751b65255f0b78f318e38c679e22be6482dc598c715e788c91b6b98950e31d236d570e915e57d7b63517074b2a6c4369171491623dc3ca324847885ec5ad430aa96ec48524cf9475acca95718eb69e26785d4ca8f619e1ee26c5d91a1ed770db0fe5889095723e3a43dc7491f1c2b5aca0e91b646470a92a992f3243c4eb29c2425d4578793a455cf10afa3e5b91b2b6464678368b731233ca71d65f87898912a484678c69211e23ac8c8b72aa16e6c5535ad0f))))))
(k 8 22 0x57cbf0fa264a392f23e16e5ecc48a113222ce91553cc44c24647cf722e2145896e22c5093643c176b995550c2326185795b31a6b8e90a0a8648c8c9571d25d88c8d72da2ed8512f31c5f86ba1e11a2244e8d71d223c5cc1d261a9243ca084ba863d833c910cf15e4684d12e4182ca2249135c748bf28243d5b0770c25d8c72dc1868d91917e33c638bb22e5b4ab9410a396d306224c311e2fca08c719e5b90f2cc106274268891d25b9191e643c5b47483796d25e3a44496e43c8c98621e898619192865788c91321e3a48f1621d22bcbf85b8af6348796d232599160c746431cb70af10a468a3ab650c4648b18918951dbd28414231cd70bb1d231c5088b25e6189928210aab84bc3798644c588da4d9e238c6f8e1))
(br 158
(br 160
(k 6 14 0x1713461c637ca181626f8aa2c82247487915457cde9b51be38ae25248c96d35433c718c724659c59c6138418e38c67a922e4c8952204b5)
(br 84
(k 6 18 0x4bc6f8b71671532462eb0a5245245ba6e0cf11220c758b71965a8c326e37c32c5ba5e0d72d46f95310f1d62549198616a46a2219e4dc918c30619be4d9821865f99a1c442899)
(br 198
(br 161
(k 5 13 0xe916ecc9752223846086693b2fa3048881b516e6a9eed19871beb886d0df1d2444b11d63855f)
(br 112
(k 5 10 0x14e074abe2c430a925f4d89551551be68c8d9495d4b5)
(br 90
(k 8 18 0x284718b11be2aa469aa114be9111a332a48c444cd0aa89b90f25e619362caea305990c31be5ac6b99937254caa9230bdb62684e89d216d57cd29551d21b4c1614199142444ba88b33411ac2982af844460a7644c8d92f5ec61459a466782c4c2937354758758b1334b713724621e6b85ecb69867596f17b61c718cf0d71c61232a6f29d13a46c4354428b72dada8b5aea6686643ac6baea614c32221ee6a8b71d260abeb8875975023511332af96d1d63a4c10eb1965b84ec458cd1d2af9c611a2bc67c8799b19622c5b9c66791b0cd18291a921552762dd7b25e5b4f3)
(k 8 24 0x8d1d22f6ca9a321e5ac48cde97b35257d871872b24dcb68685553625b4f91e629246cb69be5ac43cbf1550e65ec993040c718238c53aa632c679be25e1d638c9b2223a419e468652226e56d654d1830ceb1d235c6a96e05714e444d29be2daca8cf1ae0c130cb74ec0c12d6244e930c5d8af11632c6790f10636c2925d4b397165cb697b65414e36d952843086f1ae3cd2309b15e2462dc978633a4ba8f321e1d632c8991b37c37c9d80fc2b92f0c62dc399d26188519e5397e0889d64bc71af65b4448f91ae2bc1ac6b8e326c748618e91ae354418731b65b8618a71d23ac48460a364bc428cf2fc1a4588850c269422cbd96d176ca8a118e2bc6786f1ae91b0e2925f4aa89d99b1763e44d85db4636c554608f717e1d6618db37d5f1a50ca9e96c4c3aaa32aba87497525ebe9715ec30c3f85f8b78db29cb713b5ecba8ca8cc91a704c39b15c5974dccd))))
(br 112
(k 5 10 0x68d2f2362c4a393718f28ecd8cda4616b1ae37c6152455caa8df0ca95726e37c61524cd)
(br 111
(k 7 15 0x1822144195517e3a47c8d51712ca5f46791a0d54ec6d98f0d551c448e918eb68cf86a9c63dc2c4c318e32c32c871b611636ccf074b9a6c4bea8e28e354748c619618c7587f2fd5f28632a68c51d372aa5f41d236cc7995182cc9833466156d0899aa33c658a38db2aa30c748678db1fccd1820d565c2d46aa6e54d7109b95319633cb56155f06199a1c4d19f20f926c7595b2d636c8d97e50d75)
(br 195
(k 8 20 0x5f87715532a48cb50d192f5ecb69432be0af88f34e619364444888569457c5d8a726eab8d295726e5544691643ce92320cf2345d8c71d2464464a713671830c9785a9b912268cb72ae5b4879d238c3c26a8ab986afaca0165656e4aa919354888b118e6b8539b618e21e1e4b12aa38235caa88d0c65bc7489b66c97888aa618215f444b718e5544286313636d6517e7582be3dd232aa43cd70c716a2744285b90f1ae3e4c28de995664c8aca52437aa9ae26a837257c4d9a330c6b9d2669430b28b7354cf1531b626cb69433ad21)
(br 117
(k 6 15 0x26e30ca195f3045d4b292111a1650f2878659821825548caea484234e930cb585951136a5f47984d9190deaa87984dc87831654d1b3218668cb58f35c49788128657d752d41d2618c12fccd)
(br 97
(k 8 22 0x11909b11e35cc72ae1a311e25c4d8f35ed2109b19655c16e26d211221e45097f02c91a5d5373a48c8db1e666832a7049b14959c5896b3a47987983dd75355370d51ae5d41025b919335550919a5224be89b09097548c9b9aa1bc65830599242b68d75bc978cf2d4594c89a52fa4dc979a30319d25b88d93719a34626c5acd519e3cd7b4848c816e2048c96a32c36a4660c9b87bb2a68cb595719e3cc97aea1d23dc8c9a31e65ac979575b46d97e2ea2ea32c5f4da9a32d6554d096d1a73825f4d1b325d4e923236ccd0c587d0d60bb27666c4f1962e2615a12a65b477354598459a502a8a67a4c596e1c44b8c599718551c9793b13b12e4bcbab464d9d25a85a9620cd2421f4318971966a8b91b62cc7c93a19a0b53363341aca11ae6a8669b62ccf731d5f12119a26d0f)
(k 8 27 0x6a866a322fc55ca19470a18b72466a4b8985354a396d1629092f0f30a397b2322dcf31ee9197d0b70284e91ae25cab9e690881222aa86a9961e6a985b85b9193cc3ccb31025f8b125eca9a30d19aa9b82c4d743c35c16e2845f8cb065aea5b56b354f757c3cc26e57c389ee6a8b931c21c378b71e632c18e48c9b2d61c45b82dcd73cc74aea60851caa8f625e51c2aeb5953286af9551474dca4aea718b89572921ee9085b85b9ae242445556542fc658ba9c6d190f33cb50e30de1232ae67c9790f20c5094311a1bc4bc918752fd9519e2d47994e0799432aa6a8d72d499)))))))))
(br 102
(br 155
(br 196
(k 7 17 0x17533233273cba95b33655cc199f1a2798df2461362ddb306fa922546d4c199b13637c73db32461367b8a930c2dc5484daf27c8d11991ee54cc199f3cc73ccd92f2a638d876341876ed992f2be85b86f936244538f318e66cdb)
(br 186
(k 6 15 0x17ecf98303d9c23ccd298e2fa5a9970e31e665d8d0af1762dc5faf632e57cbd89796e665791be0a166cdb1aa37a6345fd7710f1eea99592fa17d6d4cdabe61821eac88bafa2a88118636cd1)
(k 8 21 0xbb1ee62c718a7336978af2de37c6546c46a8e967c6f96f2ca34abbb9a0f314ed98bb9652de6486a99f332594df6342ec3a47f15e31c4d8551c637c9dafa1425bcdb17f1f26643ac9b28636660cdf1871d63446f86a8c117661887b0617638c9d9231a2bb830cdf0f66cc8789d9b51eebf95710f5dc7c9832464d9436340f72ae37ce91a226cc32461557d053936344db5ec2cc5f97b1ee66478921045b1a204908599e2154b51d61925d81023d9363ac2a98e34426c689b608f0f73546088b1a2c697d17606f8f7634cc8950b6484c126cc357c29c1d42d8732925a87917e08b16626ce08185b5524cc8d1102618c73c4286524a99212b6749e602348f3a45f986758db2dc1062fc3588f0f71861ac9b1c66095219b16e166274449e6748d89531a256460cc89af25e366b798b2f63459b214e1)))
(br 161
(br 80
(k 7 18 0x15e1ec678db0d51d22bcb98cf2364bcb30f119e5d8678b32be5f45d86d0b626c3d8911d6464ca9162e645cc799107989b2321fc43b323c5a119b1212fabb8f62425f47486d1029784d9190e93842a881654b513b11a3a43d8bb1c63ac0d44299536ca70b51026f88c830e26c438f3664ba9c2204b514e332305951b637d89)
(br 196
(k 7 18 0x5e4ab85b8f13440b7166cc8eb57cb51c62ee47c799761e6638af15f15e4686a8c733e26c578af9872ee3cc5796ac68a70a71cb10261cb533c6d86d44096a9785b4d2ad60e3664d2b0e1d24648d0c38d116e5ab1a2bc1ac464d131c2327094e36c2266458733d8f0cf36220cdf)
(br 90
(k 8 17 0xc39770df45c2426a8578f16c47496f3cc11ec38833625cc332daaca5b8524789213543c5b133c6c45dc40b425ccb2890b1619b164688a9102485954bc2cc7489b14e31c72daf2de2422a4408551b16bc6f0429aa6c4748b78a72dc67b0e1d63a4978df2de41866c638eb664b286a8cf34273d6d5cd8f0908f136a74afa3365b4b98978f916e68467afa5257507cb324841bc1bd1725e4d83556b36226c66c4da5e638749753aa6c4bb0cc8f1354f49213626783e47b8c7152205b51a2464b71e924242abe29217366d990af93b30ecd87585dc67a2e4ec7998766d49684be834267d77332a4b2a3d22d61b59b59430e33e6bcc3b36cca5e2ea4ec5b9a21aa1b461c6f9b11a21b59b36ac7866cda9b12925dd752a58d)
(k 7 17 0x47c6787b2ec7483042ecbc96b634d71d64583d92f344718748da9771a21ecbd8eb1ee5b9660cf22c978d12bc4bc1c62cc5d9b11846797345cc703c9aa1ae38c63a2e4d857c708af86f15ecc8f12e66c5171b11d65b84588518e6d87b8eb23431c75b2a8c831c9b15e0c738cbb06c47491a33297b6a46c679732ccc917703698f4bc9d9213245b8eb12f2de63cb29b62ea3244699e23e5e4609f25384d8af14e2a4df))))
(br 144
(k 6 14 0x16ab68a11aa798eb0af9d235c7599233c618618c92be35467af636c10e155970e957c4296d3c4354af97b2da22e608eb14e2f62d45096f04d0da6a91f21e618db26c304a9)
(br 84
(k 8 20 0x17b30e304d882d4798db18648d891926c58d3d206b99e2dcc689b1af2e6ba86f8e116e1a8cb2d48c8bf1d636c3046f8e11d61ec6d99211a6346d9d534a5d5230c90b9b722e9890bf19e32c5789b3042fc6589b15e33db13cc0e6608bf24661a9205a8c33ccaf90f06f3aa61c5d16b5f5890eb186186798f71c6608c386f9824d85f87b1c243c6d8df19e2466186187319e19e3850f61c4188b3d2186bc83cc618591f20df2cc5f8f71ae2eb125a8ca8db18230c9b192312304e36353b1b11822fc6c4608e321e1b138c618c11b622cf48e12d6c6a765d52f)
(br 151
(k 6 15 0x2d46082dc61b323e47b8cb1923045fb1a3c4324878cf122214c68db11631a1b44082f2214988d5165991023c59b2d43a4c48af8b22045a84daa6618878f1344195342b69311865a8618b763478ace9d975)
(br 104
(k 7 15 0x123117634789e643c8c88795f23645c6b9f2246664ea91f06a70845cc496a5cc8d90f1063c443cb995b23645cb708d96e5faea0833621fcb71e66d86d8788db23e5b92317e234c30b32fe2bc5f86d90f3043e4438db32a3041a98762436d5f0f315f1be384799b115ec48c10c12dc6d8e3634788be86d8f31ee48cc130d3b)
(br 97
(k 8 15 0x2fcb70da36c6386f19e47c6f86d879830b1a5ec8c91a1b631c7591f2dd490af0b60732dc8c8eb14e1cf1025bada5f86f19e37d3b0305490da758d51f237d0f0e919e32c6d8eb0c11d26f91f17f1d254c358df17633c7ba765d55f03c8f13a46f91f1231822343a46592316c3086a8df1b549015c369aa184bf1be2dc37a7617b1766ace923e3e46d8df0bf0de23ca98c696d6ac6fa765d55f0f11be274368a12f648cc70f30f237c4686d0f31be3dc7c8790da9d8448bb1be27648c47b36748612d42de6f8f143c9b)
(br 90
(br 64
(k 3 4 0x16e5cc508f1)
(br 157
(k 7 17 0x678d5362654bc8b695f1aa6c5870d515e2fd190f10685891aa5dcbcb367a4ca9b16343c45fafe57d4917b2da1ee1b42a8e10bb166cdb1a464f90309f22da6258d1e20e161c3f95731ecd9e61d226c8c8749163cc2c96e16d23267cc4855654c38f31ae0be99b312bd91a1892a63e4d88d561ce163478846ccf879b0ea48e12dd67)
(k 8 18 0x3dc6f922748e13826c4246708b71d23dc6f8a117e26c658c68cb3e5991e208518e47cd51f237c3e5191532325ec67817e32cd524430891af6c691a154153226b69196643d9231d6648b98550c21d645d8d15b0b5b72ccaea70835d231572466c4cf624788878eb0d097f30e55d6d45c91812366c31664e126c18418973362624788793cc6c4899992363c4b98e90f32463a4758f9167385950bf0b232c3c8f91d638474ad62a62ec758f31d2c38ba98d2362ec7887b2e68b96e0d8b3e3a45087945c918458eb1be22e48d993841232fe4d8b31763ac66ce36647899244c1d2b6891b1a3c5c91232263c4cf17917632cf90bb1875ec3c8cb1d646cb757d49)))
(br 111
(k 7 17 0xe10bf1c28b97b52416b2fe38d7b2da378b390e0592623856d0608af11e38c6f5ec488a16353b08321e32cdb0630fe2cc4591b33c304708c71aa32c2624397ec4826c6788b1d65ec658db304f49b1312384488638b31962fd9908b0c636c708c91363dc7187b8631c6cca765d55f)
(k 8 19 0x384638cf1c615e3ccbf8e916f2fe59867c63b9a33ca99a53621c25e59b2e6ba8f119f18e5b82be719651f248c7997636c5b83545b0f648c7c98e4d82ca4d8cf2a6b68b72322347c97e2da55c5fcd8b32ca8184bf19238c7895706f0c238c3543d9e2af82ecf10fe3cc7496e356708db635490a98ab91f2de67c4488f1967995f19eb58db06f1c24ec54d75464136464d51e62bc7185cc598952444099e788ab8f32f26f4c68788db1e65e53b2a6508608cb23e3c4eb22c1b47c8e10fe31c24609190f175992eeba8719532f2429c23a4d88f116e16e11a4d8bb2fc16b18e918c93845dcf118267a920c13248c90f1f22fc38c608f96353b13b14221c8f9d611e284384cf36ca7))))))))))
(br 182
(k 8 22 0x4ecc191321e0f74ec6391f21e44ca99173a25e4d09e25d45d4f90c11862745acbd9951793129d9a13c5190f131e1ee35c6391364c8b8f9044c578c735c7497b3c47c8c636d430f71ae0afa765d43e913524378c722e7887c9750de38cc113b24636c8b0718f90c94ec63d75304df0f72762ea1bcc130c9b1573420c4b321e4cf2be5fca99ae3f87c8e32be48c3c54128636c878e90fe1751221fd4921e898644b398f1166f4a49e29d89718e1232326090f0f23e8788c71b64e87c8b25b831c878bf1a260a5e1d140250cd092f664e116724650c12e624f72ce9d9131864bc8d)
(br 112
(k 5 13 0xa09b139a6e468949164b58290d61d20a4d887d274c28f9)
(k 8 21 0x2d4bc9e23e43e4459be38c136594f114238c7c89111aa08cf8db176504788b317e17f62c5d8e91b63e4c34dc3e4b388d13a6c48f8e304d8af0c22345d9b113a43cc34dd7b0e30af11a275372d65040f62ec908e92be56445a925aca09e23dcb7068b325247c97f06b9c93827b93a30a3e4bf9491b672c5e55731ef28ccab25ac3622fcf73065acbf8952b22bc5d8f31c633c565675ec0fa274f721e5b826d5f15e183524228d12ce4bc9d3c43fa763566bc6bdc119e19e3cc37cca9b6a486b8df12e8b8e327628237c5a8ac9418043c46d8df22c7182d4d72424689d15913a16a36cc135e9db322823c4b596e12e38c6f93b26e6bc6d9175ec6d4d793b1b638c6f897a825ac33d7508916a2359f63c234ca9c11b64857350c1ee9d88b21e2dc798389931061b46894321e2dcdb1d259c3f8918c30e30f71166c4ab89526d3b0c34dc22cf32d6332a184d89519e5ad1323589))))))
(br 78
(br 90
(br 112
(k 7 16 0x1490f215c588d52324445c83d8b11362cca48a19472ae28e878ab89f28c710c72e56d0b10ba21c3588b19423e5b55328ec28308e916256c09b1e4c68b935c4c4c71bec28ca8d51ae51c9889ba92aba7a1851c43c93d5547c8c916d0a9ada2cd990fa6c4d1)
(br 104
(k 4 11 0x15723648ca188b11a51d6d18d4ec97921)
(br 158
(k 6 17 0x8791b292b68f71754840879122c4d535c909d22e427c8c88d921354888cb0ad8b15d4658c596b09b28662cb58cb22e57c4faeaab91b37c749823cc1112d622226c38aeaab8b7304eb1352365253b)
(br 154
(br 101
(k 5 11 0x4848f9771aaaa8b9aa648c10f1be608d51eeba921246ab8608eb1bead830cc116e444484d52f25255f)
(br 111
(k 6 14 0x9994310f26eab841ad616d2762e4c1aaeaf89315611f0ab1d63256d54caf8b3262222644a38b323e3549b9172be3e4adaae1362cc559474cd75)
(br 124
(k 2 3 0x44c60921)
(br 99
(k 5 13 0x9b286999371e63ac0e217e465752422ecd714e2cc4daae2e4a4931)
(k 8 19 0x16222c648aa8b304ec229ae2ec5393e2cd573dc2cc58b220d53aa3ac64835d830faa995b292645336f42fcad94722e1745888787988b2245884498644cd50c39ae43cc90f22e41ee2fc91aa650ca390f04d9ae4c43547598622d571726085fc5c8eb322ab9172f254d5f5d42e46495548416b1d6242aa94716244d3321e4eca18f71750f609b0de3dc5f9e25b42c8b930c6488d1622ea47ca190f62c9daae2ea1c48b85d1322e55f35d7d01dc3e9820f13542c899175550134d53161656d2ee2e4918eb2ea325533222a65ac6485d0d72aa6a91f26e4c475a1e0878eb35c9b8c95d40bb5b4a197d2fe22cd726e7b86bb062ee5b4a99752226a48bb161e21aa54ccd9895b49ba762aa1744c9116445c84b8c90ba98aae0c92a66b9172223ac2da1f4f71323acc31665f4a48b921eaf832299aa60c8a7622c3897522e30d6d55cbc9310b69752fa45c88aaea18592c58d)))))
(k 7 18 0x5f96b15726c8fa92684c881662ac891223f84d96b52430b326f428e1dc8784d92f2a6898c32324485d0c217f4cca392f2a61be3dca390f16e618b22ae5dc2ee2dcd73a451cdf5257502a6d588998f21e30c6f8596e56d0c25059922222637d490a9b325dd4303687d08adc9111572ea624b6977156a48b730450caf93b31234a664e4ada3242fcec9e9224bb9e2c6921)))))
(br 102
(br 144
(br 158
(k 5 11 0x28e44c6b8db2ce1e69194326e0618a731a60885332224749d6aa8d5)
(br 166
(k 8 21 0x918524c4a6616f2ae54cd197f624a4a4643c6d8ab859286c88ea99f1866bc429a91d25247554339264ada1ae57cdc861362634a19592f60ef1ae2ae6f4c58a6ca8613623acd586b9171e22f674b1a998b795722c31e3ac3aca999299b220565e1654be8ac97b634684ab4cc2ac779160c931a99b2254cd8b0e1d2184bdaee2da28e46c919de3aca708d2a64bc5997728e3c4a185495668843c3d983156659231e232a6c4bb8d11d6bd8689c155c14699b1617b3acaf9a11e211677b0e0ef17e5488b12248c648f16340d15ec78a8e57d910918ab1642a9c1187324a709123c564e09a13226c4bb936224c30a713e48c878c336d550648911d2bd94315922670478b1a644d5)
(k 8 25 0xc395718e57c50c8d98b2cc5d8a90bf0c60de48c5f88126e18c530c24d97b16d23e184e088d15251cab196045da1322b69b12ae6ac26c5598b16d5acc8b0e54c4bc44d8f2a61922fc9b246299d23543cc789795641e62dcd59832d654d9122e524ac9a1214be8164dc979156644918c897914ce91136c4ac8d51e2c684388513622e3546489b1bcc115211a154898e932237a3bca4ada2263c58d3625f57b4cc214609a21a2354db0919571067992f182182ac9131d632c6d8438d522617c3cd3330e5591612f0fe24651c309de648c7196214758db29c0b21a4788412fc658b305926c26864982224c3)))
(br 84
(br 141
(k 3 4 0xc30bf37caf85b)
(br 158
(k 6 16 0x189222ca87938a554c68694aab1a304c310f09f106ca82cc65b2a1e5992ea51c665310459191821ecc33ac6b8534b32ce4c4ef0df1821827a57b2ceaa9171b638557)
(br 166
(k 8 16 0x1232faa48d12321b64c46f9554dcc8822e37d552225f86c5551ae5b4c92fa2aa44531131684384d89950329865f87586f97e3841a99235d491a20b32a631c618df554648aa9363dc658aa9492a691956222c8a661550c245cea96b08a5e457c57c778eb30c45917525572861171be1de25e30c9b1ae64aaa2de5dcb59531ae87a6634406898b554654ccab0a9854cdf5dc898eb4ccaf8759132be36cc5aae9b831e60cbf96f2ce54c8baaa5ad3148d8d)
(k 8 17 0x778d71be3245f8831163442f64f95318645c708df1921be55864a5e3453304f8b31ee26e798db18e12326e618db634ba8832f2ab8b68d88d115618f7f4a99d5262684f3635336244bc36c97b1a2dcca82fcdf1e62323245f89f45c3488b02c9316fcf48879e926ec699531246aae0708df226a4b725f4e286486bbfa5e591342344344a98cb17e1a4ab25e6242627986f9313425584bc5593731e798e167426c598d111ac48344638688c715d8925e2350f149262684c932ac6a662e8344d09b13721bc6fa66186ab9990d722c26643c6511a1542ae4cc651048315721e06a43c6121c478999170c23cc618df26cc1))))
(br 124
(k 6 19 0x408890f2714c69310618db1ae59c60ada4c57523221e22e31c798db31229c6f90f0db61c2fc438f31b660ada4c49d8b6b2a3849b8b6afa30d57)
(br 158
(k 8 20 0x1471de26c748db37c538554749112445897d6543a46a879232228c11020df1d23c98d1b61846b8550df32a59c8c95b16440aea1aa5f4694ca84ecd5554ac8a994732a22d752fa2ea7a437cac9aaaf98629c6d827c6a8bf43c6597d09111a5f4c314e36cca8d7114408ada2e3a47985d4899112b2304c314e3a46da6eabb3210f2de57ca39175b46b93b2b21111aa45c74aae4ec91837c6b9171d2ab91b2464ec70b1a4648d13b0911d21de3a4708de36c588618df1d636c9b17e478ca9b1276b38ca22e36cc48e90e11d2c69750e10b26f8690349231b6608d7106384b15f4564a39172ce35c7497d21e1195b5751e549)
(br 170
(br 64
(k 7 15 0xe11ae45c428a98770b2748df2923626883a46887b3cc779e224626c708df55c8d8748df25e5246899943c214cc8d136c26e624658e117635d5716e46826c3d89f1ee644689de10f2a6778db0aa33e7886da9217e68aea234c3)
(br 104
(k 7 20 0x11718d3624ecba9171ec4cc8d2a617e21ca38c119650c3f8a68cb6349987b18e798478f714e1e2a394911648c5f8c6a6e31a99826ec69231e23cc7b87555c999821ec144c683ad8d4cd4d04593317e77aea224c30bf11e8d81ac6588331630d752761e61fc30c2cb1a3c533236558608c336c19621c7598b5d4618f11b61e630c7888d4cd2f)
(br 164
(br 109
(k 4 10 0xfe384488c137c1d6624a722e1a46a88b186ab91b)
(br 97
(k 7 16 0xa991917eba8232758ab2cc5d4bf14632d332361d631c22c649deab8c11231231ec2dc8c8c10f6154449d65385b46f08fa1e4dc5f94d3ac4ec9790f2ce664af96f15f12f2be5bcb7634f109148c8f0d51660943187b0e61a4308c11921e4a691a1824ec648bf13b19618223c44855082c691a6f8674d28f26545188d1ab34a634df00a88d2b23c9aa3043c47509a23c3626957505b88f116654f111a6a9121de22c6099648c9b)
(k 8 27 0xb786311a57c658c715b18e32c5daae0608613bc4691906f354bf16e3844488f03491311a224709aa598ab13111a8b82d6624f131a4ec6f11a6b8708eb0eb156c69960c93848b8d70c4a5e54c5b88f1ae45d8d31c44c9d9951e2064aa660cbd947246779133624c47888d1e4608611ae22451ceb3122f2624f08328cb5d4e126d330c90bb236778bf25e16e624c68bb48c384bfaee4ec1ec45c70a5e4d8ab1963ac2dc8d29c09b13e5d4d523e57cf11de32c468eb156458a196d2f655caf91b11b2f64ecd51c21d245c6499f18246cab2ee1531ec6c4c49aa0ca1dc599172ae7085391b27cbbaea6f86f86f8e135445cc48df17e32cbd96b5b41aa31c5d8cb182b68eb1c21e2779892864dd950bb17e46923262cc831c25e3788d29c6f84388d2ac611223a50f)))
(k 6 14 0x48c8b8e91d644c30c748a71b69d83bcc950c1869d94322e32c8d0a719636c638912263ad9506393629c419be4c457cdf8f71aa28c56caf8f737c538851e65f84eca195f1e6cda6e19513b25e224d530c6d89b14e3a50f))))
(k 8 22 0xab96f03c81aab22142ab3af49b1312d281c1266148d72c448ada6f4349b1654037b2ad2ada45c8910f3121b6618ab9472a66f8be8c91c23a5332f21891e24d9432323bc70a6e1c25ad2301de618db3563c9191c2308ab94325ee4995053aae3ac878790c27898306d8eb30c708831be4cd890e91be32c709562ae43c3084c4791e254cb39de37c888eb1d25f8a19311d2814c92f2b6aea1e222e3247097d28646c91b2a3365f487b4a57c3c443caf9590aad28616758d1912b22240e96d0d09915b59517907598622cf10f1352a49915d4810488af17e6188c8eb1de0478b31bcb99e2a38f3162ab9331b63841ded298d362918ab8db4dc37c5d5332acd1))))))
(br 112
(k 0 0 0x0)
(br 157
(k 8 20 0xa4ada372794e69dd32a1131be2ad357856b2ce0f31be1c4bf0fabf833ab69832fd7b16e1892264bc7bada4d9b10ab11a48aaa9982356d04589b2f66f89910f30c778bf9134ccb39955545543ea7a5e47caae1de2346d8ab286688688f94dc0f32325f9e534417f32220cbf1666889f176264a099563c1e66886d59c50c77aee1de6c42b28c9793cc5b4c69bd2fe27cd290a2ac5d8429669985fd00b4a6f4e49c11a22bcc88688af6745b44f8c33063ba7a5570ef3c26253363459c7483c87f4cc579e6292bbaf62dc5042fe624cf95b3624bd332eea49360610fac795b15b16233a5fad617e67cc4af66c423d4928e3062a656cb15fcbb8b59592ee51cb315906b9861f44184507d11eac8bb99b6443bada2da4dc1f57f035986c8943634588318712da35c418772ec2aa5b4c30ee4d84cc8c937564d2943312554b31e56c5574d4f1)
(br 158
(k 5 15 0x8d8f939a2aeaa8aaaea01e45f1f22dcc311e22c4c8d72867b9171b690941)
(br 160
(k 6 16 0x44d332be226634b70ba87731a57cd71062be4788d96f32a4dcb318d2265d43f936c29c11a20e9162b691659cab821ca48a490f1c4c29ae2ea6184cc8f977524b705ba2630c4488b26c114ca9bd66555)
(br 96
(k 7 19 0xb58db0db2eeab8619135cca187ca8e0991beababe56c5b88b35c1be4cd6d2264d81c46d8c30fa3dc918b735c4cc46936ac9792422b27784f9230344f117e37c6d98d2ce38aae1e237c31a365ec54c6186f56d2f66c4898853c421e48cd74d5330d750c11630c559e62ec6f8bd8bb11644d572365248791a23655c11e618be22c9b08b0ee3dc6d96e1922b2798991a2908488468c96341923dc6b25e2ad6d3bd55)
(br 144
(k 8 20 0x2be899232b26544683a43a4b75ec6ba6617e5653725e3cc35c6497312e345430749772dc3e88b26c5fc1921a48d30cef02caaa2345549b9433241862fc9b89b12323e50cb3564f11793cc30cbf9de3e5350ab17e6a44590f1130e96342ac399a91964590f0d796717e344dc9e23a57557c3826bc648971565cd8d50cab860c4d9575658732a31623ca19671d236c8784689b0fa2fc59cab92f2867b8db1e6acaf61d265443d7b2665cc658bf39a1952fe59ca187d3dc6dab21e243cd70e961cb70b71362fc878748d119230c9a8a18f15ecaba26c88b99872be43d890d130e4cc5f90f0c91bd2be55cbaa8e2fc97986778bd9bd2de5d4468c338268cab8a3b2a2b65d4aba662ae5d44d9162ce35c6197f382654b748d4d)
(br 171
(k 7 17 0x2f62366b8971a21ec4798618627c318772ecca835cc317662c4782fcd722e9abaa0c317e6444f87735da9035c378830ee23cb5ab221c58a6a344a3a1e1435b4c68631a24d458b262266c4ce98d2b25549994359c51cc395f0f623c5aca69372ceac9de22608b85b26648c6b112618bb17c9b)
(k 8 21 0x11e1bcb392f1a2618d713528e28e26e51d352ce5546b92f30c689955d42cc11a4dc8cab21892f2a687784d50f2fc89aaa51c43cc9ab2b688f30c48c4f90f32609321e6199316c599ae0c317c9b1992ec4d42249b16b2de7792f04dab27b953162458c486b989554554a388f08b35cd8a6a5e4b70d70469ae2c461ada5ec35c8b2322263245d8bf26c1951ac3c97b564ef058a6a5bab606d5b4779953126c45b88559d3305ecacace22c5ba9a8d8bd8ef16e4cd431752f60f6d8983312654c389115922e6558d1de09b30c458458892dcc3845989244d89171476555505f0b322c5d84bca9aaa4d4c317e0b732622cd725ebf86c58731a1123a4648693624bc42aaaca8665593bc3625acc48de215674cd49))))))))))
(br 84
(br 102
(br 166
(br 140
(k 4 8 0x618889130ef324d097924645d57)
(br 60
(k 7 16 0x6f2be4d88706a2a636c1a8b320c6186d8d719e4a854cada6636c9e9171861dea49b91ae9186f8a98a986f37cbba6636cab0bf9a32a62f2ab99232c229d60649beb68a9a264bc3bd772be2be47c3f9d65f82a63d97f26c598638f30ef30c5988912ad78a9b06694758aa97d2be695574dc37c4586498636c758ef0bb8bf1ae3ad114cd91)
(k 8 17 0x3bc3ac999312d626c6d8b58db19d8d1212da57828d3325e15e798b723633c8b82b64cc8926c2b95f21e244519be3acbf05ace11be624618d11d643d3308b1965ec5786188b15e344659be44c23c619d69087986f8c32bc45863ae644c718eb0e328d75057ca399f30e21cbb883554a193137c70a3655816f554a996b36a645332ae34a55cc8b0e9882bc55a66266778db1ae45d750af041b0e5bc8d9de90a462f24c43381ec598952ee999ee0d751cc593106732a48c8bb2218657d792a606f895754f74cd750eb2da6452101bc638f31ecb31ae5787786d8d71de20c51aea384cea36648998c3ade0eb116abaf226661d833562ae60d8b1335dc5bcaf17b57c54c5dc9894334a6446517b2fe51cb79536bcc18459a22fc75854cdc95f324918eb116345575d537)))
(br 158
(k 7 20 0x338b343c4a91b30c38c919211c25a8619571067b8ab0c34dc13719d572422d47597e17e464898a39174c4418eb26e384ca8db0679531621e45b8cb11221cb510636c5f8ef18637c55a36ba83c8d717523243c678c317e4c438c7ba766547093755d1108d2fa33c9d8469861f245c6188b0f920c468908eb5ad550d748c155735210c31aeab8bf22eaf8234559551866f9174dc46c7923222e2fcbe9955d4c1)
(br 198
(br 155
(k 6 12 0x3cc8b977035a421d6999991132463e55730455d890df2263cc7598b2a62fa57c91aae5dd751c61ee38c879b61e95e53b)
(br 161
(k 6 15 0x2f25cc7b8ef1061acc109b10636c9796b342ba88b8f76743d817c3787f22e3046f8af4ccab0c48ba7a45f4c49954ccb50ca8df1d63122e9e92d599067982a9869)
(br 157
(k 7 16 0x11e2fc5188916626c3d85f8e11b62ccd118619c45830c7c87b98f3426e45d624b50c31922d4459e95e45ec7b88934a1fc61863cc11163e4708c31669185f8d11c65590f0f72d417e37c518ab18626c71982648a998f2f638c7c8e161c3241f2c7ad655d790df1a22ac7188f2bd33)
(k 8 23 0xcf1be45cc1484459892aea483cc7c8ba0bc95731e26c4397e798c31be43c7c9820c361cc887b15438c8b10f2bd3305fa6655cc79133363e41be3e4878af4cd890418e34cc8f9312266083e460a66c597759c33c6186cccd89b31e4c4759e630c6f85798316645cc78cb2f63dc6f8f91c61ee7095699aea0678c3242b68f92ee608524618b398f186174a9ada99b1226636cbbaea2665ecbb97522e70a4618905b9895d48b4cc8785507b9a10f9262c48e34cc8786a5a84591715723e48cc10db246c4abe17e43cc48b52ea0891967090f1c62fc77a664c52f04685d0c311a1ec918b555d4909b06f9824187789b17e4381bcc11ee1ec9f15e1fd33060a664c52f17b674c9))))
(br 96
(k 8 17 0x35c7586891719e1dcf30d10ab1ac67a4217516e3e49d8de2ac32c559be0ea4bc559a236c5d51f20c2bc6f8db23e1de47c6d8778db262918df32c6b9161172fc0bf1ac419e636c2b9a2438678d70de48ce68648f90d710e2fc7b9e6cc87c8db1ae1ae54c7ca66ba92a38c4cc8b91f1a238c758db23c30cc48bf22e1be38d1b21e25430c458df48444cbe98926e50c35d471b648d750c91062542e9171564bc7c8c31be0df0723cc9f1461be3dcc325e3e5754cc9b)
(br 144
(k 0 0 0x0)
(br 186
(br 46
(k 8 20 0x23c6789f1ae5dc4d867a322fc2ac0df2d45599e36c7c91e2245f85a88b1f2899312ee26d1b0c79e63e46f85b9c211e38c688df2ad331771332366b8db1333bc166998db26d2307c96646c7781bcb5232998eb1c636c2243799e136344df1171a237c7c97e08f17e37c68a665dcab21c1a44f9892a6246ab8db2ee9b83d89f13635cc383bc9b46c10e6849f0651ec59a664bcc909f1c62dc6792f2be1a24381e64386d4ccdf9562fc8c8ab92f3426488c8b716633c6f8519922fd1305b58f4cc9b89b98754c97b160f7066268310d222c8c8791f22663251335d79)
(k 8 22 0x45c0892cc458e35b438c758f35dc4f8d72d42a63e46587b16e30cb51568d92f12f1f227c6186f8f318906bbfa27d913425aada5f5331a20b555c5584a8b31c63bc6f88f1873cd3362c2e6664c4861a66524be96a2553106b91b2665a823c6fa665590e0ab1e621c4792f13e2dc6b96a4182ac8b8d11be9997e18616c7c8f33122ac5a9773161b630d3111b1de33c458db15643a4637262c3ccc58c75f4a986f9131c257c918db55cbba6e1336e4bb84f9231564cc268f310e2ccb507b2663cca991b1846392f186648619f52364bc2ac348cb1de38c8c8bf5b579))
(k 7 16 0x1362345f8f90bf45c4593126e19222c8c8bd8db2ad1b137262136aba1e2a66892f1bf24662c899951de36c688c30610598c310e5aada67428c758f92fc5f53705a8c3704da9c9654d88082dc8cb342b59951d61aec3821cb31d63bc448cb21e2fc590eb1be6387b8658b231cd113636c5d55d89)))))))
(k 7 16 0xe47c9131be6242a648d6d0de37cbe8268791d61b5570622da154f11c426c798bf19644c7587b89b1e22dc7988b5b45c8f924242822c5c97d067adaaf937028c7d0da1646f8b15b49b90aab985384484989324441f410e70d8931e62c988cf9432dea09a11740f62e89f0352ce88889a924d49baae9e8d1))
(br 158
(br 160
(k 6 16 0x6fa2630c5b8e92e26a86f95506b9556146786f9855b5533164c4a19712ca8d8eb045cc19b3384d887918689aae2046bcc999b2be2ae57d4315f30651d9731646599)
(br 90
(br 198
(k 8 22 0x16b38263c6bada2f62dcbfaaa22261cc783a4c11161d2bdade8793b1131e63ac9d818b37cc322233d53276878e155c35470911045b0e8b8aa9114ec1aa898eb5d422c7193b22e3a4c107596d1d262d532464ed0f57c0cd4ed572363cc8b9231d22eac59315f4b88b7931276978c39a334e7448b96b31643cc797125e5f4619312aa16d2facc94925e1235ed3b2e2668c116e57d670888cd8eb22637cd8aea3055f2365acb397150c4ec0d51864f98b37c334458f33ac9d8e355d37)
(br 157
(k 6 15 0x38cb32a663c26ca389f37c5b8b68f71552f633c7197d30e35d5f1be0f71be1bc798e95556717d362644f284dc9b28657d9b2ce2c5650d534a31233c6f0aa654be96510a3cc45102ab911)
(br 112
(k 5 11 0x1231be33c748639471533a4464a38bac29432fa2d63aca991907189745ca993762cca931292ab955)
(br 117
(k 6 12 0x222654ad9472aa4644d84448c9863ccaaaae2b626ac587123257c0f22ccb69472be6698613635cb695523230637d8b2d657c8994355d75)
(br 121
(k 2 3 0x4bca1947)
(br 171
(k 8 19 0x6f88510f4c59924244462c3e8a39ee46c3dcc481f4c59be35c659a357d99137524b58af94926e5ad8721e15517e6a4f72341aecc96b464196d18c78896d4b28df21e464ca83dc718df1aeaf91932a33246487a6a525755b4d5032d6d57c06f8cf28643cd522ecc99a1c4e31d25f49b889a365883a446af64d42ca27cda9a933237ca49aa35c1beb7893176332485131ae2d6a3adaaf90f0d54dc5ed1b23261826ca18b113e654b595311a6f8d72da3a435ca491904986b26c8c8d730c98844c8791930cb39312863a56d5d4c1)
(k 8 22 0xb7919262aa82de7b9a1554d482a8e316e3dd752921c64445b99a19a614dc8d70618b72ea668d726aca96b1213dc3a45b89b43c8c8e35b498aa64bc0de214588909ee43c679191a32367197d12f61c6fadab389a8a39a93261651ecc998b37d2119a2dd3704d8d71be908cd2ca464889312da3a5430cf96b2ca6547d31e624878e329217516245ce32222dccd1131ae5f4389a530e5ac5b98f22e2ea5c4908b721e748b792137d6d56c26c6595b067aa64dc5593125e26ce316e3a42348789b9552f629c9b19646ca196b06baaa7b83a467a465aca1ada9098208316b6cc6b8a9ade5ecc385c8550e2d49aa2f65ac589b53165942c42e46b8ee1362c46b98b27cc119a32cdf0c59be878918c132262448c8999b61c13671ce919644d752d633c428b10bb2d650cba8f72dc59cc398b1c63a50f5b55f)))))))
(br 102
(br 83
(k 8 22 0x45c564778c31d68c8db21e3320de1d646883156479311be0ef46c7caaa1861be3bc91aea634c114245c16cba90f2ae3bce9044d0f63d870c38f936218661d7543d8b54c38c6f8db16e232bf98d0c311119e879191421f25558d55d3b25e0c31de8796b1131f2ab8a10619de3a47c87f1b62a6554ac8cf37c26c3f8db16e464ab011aca986879d6cca8e1d237c9d8e31f21863dc7c8e92b2ab8db4dc31636c4d9d63bcb68608e91deb5874a4628521075a32a18e1)
(br 144
(k 7 18 0xa38b689b226354c328645c3bc678b696722632c7498650c8b9822bc0c635c35a2616f2bea99d633c6d8ef286c38678db20c2b64d8cf0fe5342be619d650ca12360df1e63a4a11de45875ad60db1e626c5b9d645c57c8b991116b691b286354ab0d295b15b3bc6d9860ef1f236cc35ec234b595b06bcb38890c222cca8b3234c33bc6db0e0853bc8bb2235d23)
(br 155
(k 6 22 0x608aab321472de75aea4ec11e624308b11822ec4f8448bf21e779194ec898594b79deac8f313636c8883bd6f10f346694caaf61363dcbf2fa61d8d2eaab8ba93b07b8ba8ae56cc31aa3e41825088336d5737c70917)
(k 8 19 0x3842f6598bb16e32c8d10636c384b88c71b65d4a11ae09d98d3dcad86d14631ca69864d8ef0c34642b65b477a7646cc58f722645c7c8d7070a2e1d66188b98220d7555c48c654d88af0f62ea2bccb5ec54ce09362ec9d8c10c11760b6225530a9b2aa38444b2b323053b3ac7ca1e17b3325d55f30615b2347c87f19e31c6d87c8e90fe444e59b51c63bc61936a98b693116f1d21cd5bcad8e95642cd6d0b32aa284418c14c59951c26c2aa594d52fa3a4791826353b37c3060b693628cafaeaa99be48c9d84646d8b73dca18e10165995ecba9be8d9560c496722656d9907795b2ceb69135d4df2761863bc1131ee1ac2b93633d7b16e3bd552328d82265bc75aaa2223ad652b25f43546f95333656c678f75b45348997d2d63e47bb1a15343caa8f95d48d865440a763e4e930c8b8c11173cd570c310220c3f8cb10a06fa7656488885176cc8f208d3a4a494d1f2338658bb0d6608d71de332758cf57cbf))))
(k 8 24 0x2b2879495bc26a43caa9532921135557b57c0e622cc35bcb391708312a46c899175ad57055cdf43cb892f2d650ca4923236236f0ada1be26e2fc6f8d7286ab843d532ce4bca39435b491aea13722e508d716646c7c8f71af0fe2dc8d97e62c45c65aaa68c1822ec5553530c8bade05987f2366f8b71f2aaaf622e1b62fc8b8feab87bb2a1572f65243fb5e704aa846cdf1865f93617e2445d851cadaea555350bf1764d89a96f22ec68b70618b937c4898d15e6557b64451c2cc60d3717e26c8d9be3e48d11b5ac1866556f1b643c8b9562ea3dc5b9490652aa5ac5b8ab11a1264d84d9cb156428508d60f74d45589b16e45aa646c57c429a921ead8554c69376f4d492213731243dbd2ea136598d718eabb0e50d21))))
(br 166
(br 102
(br 74
(k 8 21 0xca9170550ce6a4ca917184284a198934a20c648709433123246d9b122e33a923440758e14cde1392644610749771deab8ab25e45cb59432be33855c719331e630c6136245c64836c6722eeaaea0c326261db1122384b58c59772ae54c919373aa999ee0bf4cc6d8ab3458d1171d6344c49230eb1493b25cc67b2a59487923155210a4a665d4908245574dc44c1bc478f72a630c91891a6e2343dcba9214bd332ac8b0610d7484688384718cf5ec7487797656d0f28614e36256cc6a663a4689174dc45c6b8a71a23dcbf0e116e30cd88d11c62669b83cc74a664dd432acaf0e31b62922ac5f9236546896b22e30c192eaaea4851b054c88a6659caf9c22ae3ad490919a93848b9b9292354613223c86891f0c4995384618c21e49186197715955d3728645d19)
(br 104
(k 8 23 0x8b0a346c4784788b11b2dc638ef57cc322e1e216d30d1b25e5f87b93316f22cab88d85bcb71de31c6b9e236d6d3629182e654c48d571b6c69169b89791f2664447987b8f31624444ccb75643dc778b75dc8b8999212f69184597722e08b18e35d231c637cb78eb22e2fd4925eb685f8b725e20c7babe36c16d30cf11c636c77a360f11de7991116236c8da86c38e10479a555c458b7464232618b11b638418667ca39572be50cf11be38c708ef10636d1b15926e99aea2da48c2346d85391637d870f11868d8bf92f1c221c2f8635552462c8c34ccab06192311e5b8b122220c7081ace12463c46195646423c918bf4dcaf)
(br 144
(br 87
(k 7 16 0x44cad9432fa45cb284183291756489af61431bc5dc830832ca53992047a86624a1196558ad92f1de6247897e0f32ce45d7b2de35ce09a931656c29d7f48c31656cc915b2fc978ab1965942c464a460c95248b9a10e95cc5583a4429a14ccbb8f122e5f82ad432cec892f5ed6d0aca8e5b4978a722656d0f04534a20c5f8d73620bf4ccb39772863581de788d55648b0e92ad871430cf20cc389997e0cf1063a48d2acdf)
(k 8 22 0x2ee57c618564b69a9316af8da85b441863136558bf5557b37c7786783bcc917e6f98331262cb98c329c6d8b598918673c979532460c4a9250cf11b662c9188996d16d31250cf1246d5ade55c8b0f10b613e33c6385b22448c5b445d554cc8f92f2cc878831be35c2246488523e37c978cf29c12f554bb9de6a4c494236c5b4978eb1de338618cf16654c33656d6d1b69185b95323e558a714235c8b0e91563545b8bf1de35c6d8eb23e2b25b52f57c3543246a8f33bc6b8ab17e3523bd2f62c19e37c8f8d75b46da363622c41846a8f331635cd896631c7582cc6b8830ceb68651d26483a45b8b33226c55519255846c22cb58c254cf10831564bcc91b63aca750c5dcac89995334255d5535248c55cc196f25e324d49590ce22c4bd89356b68b698325eaf8998df14e54d7f23e2eec884cca997b4bcb2b162665955b16d2a68d88d8df26622c1e26494e6243cc6d8ab6554326d87))
(br 198
(k 8 18 0x1c2184508618b11e22f6a1a3643c136234678f12aa3bcbb87595f122554bb98645d572860aaa6657c919650ac87594eaa83b8ca48c4d8db7e4e48c22a854cbb8b71c248cc490f1b66a46a5f9392308d88f11de0c23bcc30779a337c618c4b2a8791728633aea17332a6acf12ea48ca98e10e12465fcab12355c8b0c922e37c45ca18d1af6ac8a195f17e898e101eca72be37cc911719e5f8ab1b62443c4b71c2bc822e6946f8e18455965433c4d8a98cf3c46d9868d81be3a4c322e3cca18b705f8f31c6309b12ad332ca59c8d9230ac96f0ab37c718e94cd372bd49)
(br 186
(br 164
(br 202
(k 6 16 0x6c4308a134a724708b39a51d2be94323246c918ac8b11be3cc779771d647c748a12864cc7097d7f41363bc1de185d13122a9af2f2788cf9732865e46f9af23e31d1b03498637c74a1e1e24bcbf2663256d)
(br 193
(k 6 16 0x5ad192f654cbc8f11de6246d91b2da11125e54c54c2244d8ab26270977185b53126c5330a996d6248c8789b13926a48c83a6181864dc616d4d49b137c119564d49b325edaafa3ae3c5a5)
(br 191
(k 6 15 0x48c878f106f8db1162bc8f9772b23097905e46aa6646487ada5dd9f0ab933184d397961d02b7219b35e9190f432794ee9d92ca5f4dcb4a2ce695a9)
(k 8 18 0xab9672a62ae51cb3a1e2ae54d372e6266919191e21de2a61e22aaae1de54cb9a66618d89a32263851b0538cf2e66c48f8ef50c708ee8a9872226554e8931154d996d1c299af26a43a42f27495536218475a6646c5b4ad91f26e48c8b9b11b654d1919b2326c4a98ac9c90c26c4bba66a185188d99e4bc28c538cf2b6919533bc25e5dc878ab1869995b23636246cbba862b69195326c19b23248c64b6a309a53841732664bce88c2b694334ad4b0e1e248c538df0f114638c538e92ac48c8d9331d229c6f97e1be878458a7162184509872da48cdb1571423bc5f8b6a4630ccf098a6661cab9773841de48cad8db30c70a32c48a18518c9356148e10a1b3e61c9898918447cb39af1d250c1772b2dab92709bd262624650ab8c30aae49b93124c4f08b71e6385551313c23245b9896a57d))))
(k 7 18 0x1311662c43285eca9aaa445331531b62fa654d89a326c4796730c2aa564d19c235ca998b18645c74995352918c49b11b1554be8e92fc0414cc0e98936233d555e43cc1534ccbe84108a57ce122e658bf1d61114cce30ac97d1be36c758751e47b93616e48cbb9653a41b92a6b68f23dc7488f30cab1312f2724a11570cf32a051a8e54cef55c8d98622cf1))
(k 8 19 0x2666440d55ecb39136c42eebd9734ccb696b3dc102bd96f1ae62c5ed770cf50c176176245b15244645199e61a3608a6c46c42a8450c2be8deaf22dab28b3b2a26659cb79b940a564c48c48c49862da228b5bd25eda518333e4cdb10999316c579073cbf8a34ccb396f5b4ad92f1d2312114565e96957d2ca2ee4cc8b8e89331027c56d232caa92c388d92f0c928645c3242354716e4c4a1989694d895330630c8986c4cf1de50ca98678852a650c6b1765dc30c9b06718e558eb61d4929c1868d95e1863bc3ccbf9892f22da4c4b9955312d29b125e35eca89b2b6a49530d511e292488a3186654112694759530ef25e6c587525335bc8b))))))
(br 112
(k 0 0 0x0)
(br 144
(br 145
(k 6 11 0x1332ce2665bcd10ef1e25b8d72be30c6346b9220912f65d4c1ab659cbfb0e55c51c6181ee62cb9885234af5ec59cb72ea55d95)
(br 195
(k 5 8 0x16c6f89b2365947b90f1851de31a489333060d7244c1b2a55d59)
(br 200
(k 6 16 0xbf35e554a38b71361545099521eba818e35ca995f3c4aa8bb19e655431731d243c5fab626a51caa93628651c5f8a12dc50cb9af655d13)
(br 197
(k 6 15 0x25e5fd592ee6c5552be75416f2beac9653c4ab9161355548f91b2ae57ca10f1624d48af92f2a655cca8ef5cc32c6f9590afab254cde942bd967)
(k 8 24 0x7b8a4967266ba8af955149372cf9bd2ce6a487b1a15316b37ad0aaa59cadb1e21e57ca99355cc19e1ed752de185634912ceac8899ab2ce6c4af8d73466a4878ac9be2365acc314329263d530e956c5647b99b34eb79332e6bb887845c6f90f44c789594d4173346e79ae6ad5f1debf8d4878ade6f457d750bf91f2dcad96721eac8aa8d12665cd771472b657cb39be23659cef60c3bd572ca11e3446594319e37c3a43e96e59c5090f18519e2d657c8994231a5ad6737628ee097f2b637667cad96750c3c4cf86887d57cb711b2ea4cc79ae643c2bc618cf2fe57c879c12866f9a35657b07d2362aa44c3e8e907b8df17e43d592357b15917332543045aaa4d8a4aae17e43c78822caba8e6192f23677b2a21e2b659cba97b2ae28457da332a3a49994344d89)))))
(br 69
(k 6 12 0x2ecd718621458ade21e215751362924cc448d11351ee44cbc8d16f44289a8f71d2345750dea665d4878ba9ae5e46899161c58ada30e26a48c7bade21e3a46898d5d559)
(k 8 18 0x6ac8d8468d2ada2923457732aea8d291326a5bcb7142106226264bb91b26c558999762ae50c1862097946c1868d9331e5d53223686c4429771de2fd1b59c8785ed1b2bc244a19912363dc43c688792f206f1ae244638b7286a48b1694c88855b457b0e236284af8b721e59c578638b728659c2822849146c5790f44d8d03eada4dca182d95330e0c35b489aaea488b96d16659c2d8a10c33a287b0a12e12e3bc67aae688724b99a12824645089b1de3e90f6557511b1862c45b8ab1572662ccbb11b1ae59c9715ec5811a99a6a644ca84dd5713216e43d6d32261461c778c916699850b2ad28998af96721e619850b72aa59cf715e2be19e618ef46ca1b1a21e13715656cc71762dc46c9b12e6185785b31a57cab9a214243d955d559)))))
(br 154
(br 90
(br 112
(k 7 21 0xc2324f0ada99833c6386b91633e7bada5f431ceb10f1e63e46ab16ab87598b2463dcbc869d6b3422d61d47599b31623c918e922c7b8df2f2b6aa61cd2fa87aca2f22ee35c5798b48d5b16550c0795acbb8ab33c64828c64aaec58458af35c1e5a12b65e51915728e9b8664b98df0f716220c5c8e311e3a451cb35ac759532ee5ed5757c15e1e46d3164c585)
(br 198
(br 161
(k 6 19 0xeb1ae649111261ac638e322e33cc10f313638c6f9ee0aa45c4c9110bac888b1a915f61c6f9531c65dcd50e316d15f1f4c13229d8ba8b98e333ca304ed5f2e6608f109b1425f5870cf1aa459172c41131d6b59825d533)
(br 175
(k 5 14 0x7598219b1d6b6aea31c6588b1f233c2d632d6d48c8b9370c136222d3b1133162c4a499f2aa4ed0f)
(br 157
(k 7 15 0xf33545d39265d551922c56d0f70f31be5fad63ac718b59913c4b882e9311aa67c678b10996445b44fb16262264c926e38c3626257705d16268cc5999594b8835478b325c4d08e31be0c32c42d8a70d624c6f8e37256d30557)
(k 8 21 0xaa8b70b98b7734c588b1931f23ac6498b11eb6875872cdd8df1f4b597f30aba98317e292589915bd53029c2e8d50d61947c86182b8b71c6468f93a4508899172e62dcbf0f90d629c498eb1f432c7194616e186b69ee60aaa0bf304c79a91ee43c1ee3cc71ada63cc38eb5d4eb85dc879825d4bfb060cb923624e59823c443c7b8bf30cc7b7610f5b58b16d645534cc0e21b56d075aee2e4bf8748c717e988c992321e3e471ada2ea6586b97312e6186b8b91f238c5f8cf19651837c7d07a234368f90eb5f4b13045ac7893305d9ae26cc98f909f17e2ccc31be1e26bc6099e38d6d01f48f9311ae37c5f3263e4718cf5b5970e91423544d9551ae47cbd9335fc4c4aab222febe8cb3dc38c468f91d6355371371d635c2464c471936609160c11ee22cd8a3e1e222d3319f1aa75cb997f1f260d5513119621c5fa2e2aa38c679175f43553762d57))))
(br 190
(k 8 18 0xb691f61c798f92465ecc98788f31f21be38c4c9d91f2625554cc19e32c8791f4842b6608550ea9653cc6798b31e9081823688d30c67aee6baae2922c4558b71f238d3715503daaa1650f6799173c4b58b987b2d65d45baee30e899aea1830c5b8f911690855d435d44c82aec3a42226ba97b30434a594589d52f6174678cb1323e52162cd8abe2ea2663e4aa87d11a89856c45991664b7856cd716622cc315eb6a8e2864cc878c31161545783889b10f1461624d8b71d257c5c8faba9d61495d4b68d72463e5311552b61c633c4f827c5f8e35b4c88993dc408551666c4d294355d3b)
(br 175
(k 7 20 0xcf19243c91997196ab8e329256ca38a38c898f5d487ad645c43ca9a264ec54c879133ac2d645c2a8bf0cd96b22e684e91f233c65a42ab85ac758c88daab95b2a6ba9865e448c1ee9187b99e143336ba97662d5721e3e48995b2924ed870c315619e684bc9853047c8a99132f250cadaea4ecdf)
(br 171
(k 8 19 0x5f3766bc5d98b1c626c9881c43c93132435cf104c5c93246d0ba1162fc659a145c6f862c998cb13638cc89ee22c878df355750649ee22c6fa423e41623244889b1c64c49f4ec3a426c45995342045a46644e91f23cc6f8611b5751e213e33c3e8bf11f17e33d2106b87d32a9198b322ba83e91f1161ec6796632c8c8df3dcc30ba9a914e2ece91621d25190f11624215c518f22fc13663cd524221430cc89315d4459ee18622c22d5b0cf2ec638f319f5ac2fe6198f4cca18bf21ec486a9f211623c878bf3ac6246a9be0cf31e23c498bf1461f44d8c93dd3b61c3ac988bf24643c1e2a987d19e37c4c4c912343cd088789b1166a8f95d422c5890f48427d3b10f06d3425cd210b98da3e57527622c75878955354484cf0eb32c1f4b930cc1)
(k 8 22 0xba8354dc8cf891aee6e4a390f1be192ca8f15256b4cc21e3a57519607b2de7b9ae4c47582de47ceaa423e45b9d217e5d4d530c1aa174d72623ac3548f8cf30c8b54c43c788788af1d6aa80faba8f11ee23c5d4cb1166193154d9308785d07498f2266b9313263acbc9231864584ccc326244c718cb3dc6faa6555891752f20da18690aaa1926bccc8e304f89713622c5b9ae23c618b7a46ba8df0c93aa214d0a421d671c3a88f3263e43c4998d51d661a1ea987588b1c643c2a6879795d547304b28cf8bf32a2ccc18d48f317e43cf08d55d403b9951666b87d664c792119278aaac387884656f31e38c6fa663121f4de8b58df1e235d21554a3ab61ae2cca39491c631e2fc8797f6653b0f32ee2c46484d17516eea9890c9182685131723e41ae789754cd43))))))
(br 144
(k 7 16 0x8989b0d721e5ac691323e43082f8af3242feac9c12f25089b9e22463bc4b8af62d551552e25e4aca862262ac22c4d8f31d23c4998cb3523584598625cb9aa61e63a477874af225cb904cddb1432f63e4998a16f5552e26a4b9854c9b89360c62ca1b320af284658c2993376998f12864897f5648d)
(br 120
(k 8 27 0x5cc588e95b4a382b667cc39763594710a3bd3b04ed8d5b4509370a10c7142498790c726c5988f5642349b85711223ce90b68551b10aa6957f26c1364f84f57c6797625c2ec3c8b343c5f98609bb0e5ad592aa4c9170ac9491221fc638b31766b83a58730cc58f705d812ec69862ed6d1664695555c33e9daf6166c79472860c7ab2624c297b0e95b48d56c5b5730b687d1762cc9f21ebb8779832f643cc395b2ee63d53012e618c71567bada12a6f4d2aee2cc5b47b96256d7f18d2762766f46d08537a2ae358e91ae0d702fb9a7b9a96346d54cbf4cc1551ad8d17f4cca389922e3dc6c48b8b311e3a4488bb0a9ab235c448b311e9985d88f43c5f986b78af16d16207d11223d6b2b65ccb79470f754c5d86b88d1865b86b8ef15630cc10b72c45b4ac94328e59a6645818e27d5735651c8b8c315e33e5cc8b8b598b21e45cc315e50d8d1f575)
(br 198
(br 186
(k 5 12 0x14917b31643cc322e5ac999431432be5acef2e62b2bc8564719791231de26c7d3256d)
(k 8 29 0xbd86b8ba5ac234b68b12e6cc92306492363c126ac98924665cd88f70ef37c37cc30ef1be2547d035c578c310e468ab554a990f2262e47182ad8f18635cdf192b6ad65241c62fd6b0b91c63256d292bd9af18f30e5b5790255e13a22bc898508bb156254710e32dc5f8ef5559f1bd0fa2f62dc4589f17e89953071a2648c7798334254ca499f162b6afe5c42262ec2e8d7554a48acb16b786bd53292bb8c78b71de45cb7a865cd330d89bd66445859467b323bc7d09b1162764ccbf0b8b92648e317243c48c99962b684d8ef1c62e45f933292ac84cccf8b15b4af9830db276ac89daf6bf86f86f90f734998879922460d74ecc921e45d552923bc43caf94938c4ccacafebb8ac93b11613321eac96b2765c47d28438cd884c959362648bf1834cc8bb160cfa766f8bb0d63bc9991750c2c477ae637a08f30c4591a3a2284a99432e262c17662cc3235594dd57))
(k 6 13 0x778c323e37d6b3422ee1de878f724663d3312317e23c48c7c8df35c48c6d8f730d571bb23e37d490879ae524d799d09b1f4c90b7aa65acc795b30ebc8879492f2a3943)))))
(br 102
(br 198
(br 161
(br 90
(k 6 15 0x5ccba9cb2fa5dc22c2a99e1d219e45a2e33279844d993623acbbb1e4ec3cc7595f276688345993623cc7baca0cc9871eeb69c966d8909da920c92f65dc3691acd8d146c3cc8b9a112234533)
(k 8 20 0x15927619e5b4cda42788e10718c755c26c74a4223633d7b0bb91331633d572425cc3a457af6649371b6385170304c926e718648f13dc46806f27ce31823c4c946c908cd9532f24bc0febc92f324ef1d63a45b8e129c19ec39652a65d48d8d509b304578469650cc93e33d1b0db484a71992920fe9096f4dcdf0df11a1ec6a8c10eb1de3cd21053a422ee8d9935ec3a46f9495947b8abaf219e1b6538f35bc3cc2f23bd77484aca6eca8cf87595937a14e3999119ec397b0e937c29c5985989b14e6f8e946c7095630e5eccdad60b59822bcbc9751ee6493701e66488d305495f45b85bcc926ebd82bc3d8d53247887592ac78e131231e5f4ac97b3120c148470ad655a660998c13c4559891de7991b1b6384d1))
(br 155
(k 8 18 0x6189f1d63dc6093b0c345c688e32661d66649d9871ee6f9b50c31e238c758b79b645c36cf72664d8234c11b60df3057b09d9cb1363ac6d8c31a2cc83ac9b3055757c33a3aa3dd9330c6f8d119d2624595f0f355c758c78d13069d95325e778918c322e5dc6a8a99233064bcbb8d53bcafaea3564cc316b79ab2ee4ed970909332f23e4c15ec6d89d9a21333046893b13322cef17b3a23543046a8db1d2878f15d43445d88b1f220c5593b2bcaf96e2923e46d8362bda623ac68aea54c3bc7c98359433ecd9832343369dabe5dd89)
(br 104
(k 8 18 0x1571de1de654c18f32b23ac3bd770ef594c131248c2ae1bebb8eb304c48af15346caf8468db1e6acaf61c636c7787585714e38c57c7897933e43c719b11fc778df0ef63c6daae9d87785b9e643c5587886b0f631c778bf1748b82fc8d0d231e3bc6b1861dcc11f22bd3308b0ce5dc7b86d933624e10f31f243c758e103d9e66c4708af21e3e5330e10f63c4598b70e155c8da762d46d90a05554c879671c233630d7b3626247c83e5332ae5ccc181ab122a659cabaf636c608c323618677a9257d75)
(br 196
(k 8 18 0x37ccfb3660cb597f11339e5fccfb1e32e16a708ef59c5cc678df34a384438f31b664c91a9211b1be21cdd923525750b38f72a62acb71363846cc609ab3368987c8b51ee9d86084599f2ae21c708af48cd98df1e261d6d1672a62dc60ad60b759cb9b62998bb8df1de0df19e694708f31b6ab95f246a48709cf1996c45a8d996b0b759c7797f1b68da761c22dc918351aa44c609d11532be55c9d96a7c83e4c115e7441227c8f12d41be6093b366d8a66bd82926f9772466953b048c7996637d4916b10e37c59c91a92385b134a3e5571492da998b6a5e7459518f16d1576554919f2921223048d9f26ed3b2ee2da3e4789734bd79)
(br 157
(k 8 15 0x4282a9be22c1be2cc8d11e22c2249b30c29c439bb1aa4a8ca8c112a3326f88b63c11620cef1c2b38b69832fa1c637d670aa5a817f27cc1356a98648e10f49a11be6fd9d5b4d88d8b2eb38b392a99838464b322546f87b88f1b112a609862d41566f8e31492d42d427cbe8a137cb30e31e23621b4b526c6d8ef16e8d8b39832fa66ca99590c1255335ec7a45a85531e59c6099523630c9989b0b311b1863055726663d7b3e4332af98735e654cd9973620778eb2fc5ab32ab8609d933e6c53313317e26c6091b3e579)
(br 175
(k 7 15 0x4487f0c22ec638d7196236718db1c26ac242c39231962ee22db11ab7a44486130c4bca985fcc3aae64c2a861192b69772d455cd596d2fe5ecac92f5e41131d6664bfb06ab9210b6a3655d933626ac54cd79cf356bd8c18cb1123bc7189b564df)
(br 119
(k 7 17 0x67a3663cab8cb9871532feb799f2ae2b2be9950baaa660cc3af648cb9898b62998234618d53aa9992a123322b6959187355210244d8bd221c764c58e93629098f3a217664a6637c6785f89517f33aa4854d495b49897536255cc32eeb3859cb584f8aa22cb98cb1c23dd334bc354488c318f3c42da32c2a91b362a997d33e5ccab97752579)
(br 112
(k 6 14 0xa48215491532ce32c919731f263c2cc3787711220c919953dc914cc30e4cc6a89116a22d4921eab8ab8d50b7b42564918c70c26442a8c94cc9892a1132d643c64a66d882245a8855244a8a4b326c575)
(br 189
(k 7 14 0x3245b8db2b25fccb8d88d9afe65c759774846fcca99d1d22d4f4a1e37a6548d97f33a5d58715911a33c5b8db4c5530c333654c7c9b11592623e4952da1953e45f8e31be488f10df1f2908a49531e656426254cac9d2184b71363c587031877336618e32f2654d8879a421c64a8f93053306f8db26c2d46f9755b4988798b51be33c3fb625e557)
(k 8 18 0x1be3cc3a49b0fe43c43d7532a0c1484ce8d516a5d52f2aea496b0911e2136608a99575e4684abb2a0d619627c6b9821843a42686106a3c4c30aa90a6629254c75861d4926c3f99d1575d47b897957664c91492664842ae6aca9a921b4908fe16a354458f32363e4618f726c6da462da1aa65c7c8a98ab16a48c7cb56999310919ab24243c54c4f8952e663cc596b65c7ca666085249085b52f5ccb58eb1e62da5e58f4cc4c55361c4cc6595e3dc524304448613565cd331e265d750b7ada1e23e53146c484c587c9ae242658b30c122e4bcbf06b91b1b69895931e5dd9759cb7))))))))))
(br 186
(br 104
(k 8 21 0x1fc7791917e1de5b88786f31c8d8f113345c4cc890f121e3e42b90e26662470a861e651ca991b21e428799820ab3cc7090f4bc2ae29c9510e0890b62ac8d8c22e851ca99c220c5b90a3045f8f117131e5ec658bf1de7992f5dc0fe2acf31c21536650f1e246d590850fe50cac9571e66d8998f31191debb845933304c30c31de2fcc49b90ba17b0aa62461362304618ef3cc2d4851f20b518235c519f24bc558db2a6a1b160ab1d615ee79c236c1de609831d650cd28be9432f6c5a6655d37)
(br 188
(k 8 24 0x9995717e7c9492a616e4ccab8f9102464709997343c4f08789d237267cd280ba30c5b9563bc794ccab9891c2a48184a32f631c2925aaaecc86905fd532ae2a6b5a925f91906f4ab98774549372648f906e4c48c34cd491f2464c15b40c316e308f12f63365cc8b96f3266f4cb98734a99a92ac830cd284f8cb304d88e12aea49d61c26c4749890811ae7c8c79592d654d4362c6f4eb9ab34a6c444cf91021021e4b517e1c275854d6d102778cd97f30665cd58eb1c2805089b134a64a5e3163a4c48d291335e5fcd89ab2f6625492ae7b537)
(br 155
(k 7 19 0xf26acbf9130d23043847193e2b26a8eb17d2b6c48649c7226bd8dd95b54c3cca98ef25e36d8715911354c6d95f37c3c4be9831b64bcc48624a997b136998db25e4a8fc9833125fca190f5c58b10f664254bd953102312508ac8a997b2463dcc126c2fc8988995910236d0f2dcaf98628656cc58a4ab230ca982a9d12e254d7b0e31aa54cc145c3545c4d594973d77)
(br 96
(k 8 20 0xdf0855c5330679871f230c64a9263ccc8df5b4898a490f19919248d6d2264d837cc4aa6226ab8a998733a1921e434ada44c54cc39135c47ca66e6851c5b8db2a627caf936d88194378308f9154c4ae2c5829c758c30df1864d8cf1de51d575dc0778aa6c4c49135c47ca6645d2f0ab8b70b72e29993e11609b37c8f1926192f4c430c33ad896b064a32624899315247caae17b564c49131d60c2a48f94cc9508b99e3e4518f3045cb58f31aae69d1362214d09922ac7c96d4cd43)
(br 161
(k 8 18 0x898db1c262c5ec354c946c694d897d2da465330eb3120ba3a4c90d21ec9794e22e3dc7098934236cf90e6ada62c7c91b25ecc820c6784b146cd8eb1b657c6a9be1172da5dc518f30c27c88129236272478999102c48519b10eb31272cadb9a3923c4d888c997106e68b746c3dae22e2624ab93317719e664f31715f45c4c7b62c58758b8a36af8b8a5e5a861ccdb562dcac98b2dab58788e923228c5b46ad8b0e131eac97b1461f26fa66558174bd8a3324684b899b2d419e29cdf1b63c4b795646553)
(br 151
(k 6 15 0x16b3847898b29c6d8c32be29230c9b0708b72faa49a11f262c385b1044835385892e2070a926847c90e1f25b58f0f72de62cb32e26249b0c33ac30c759de1c22fe5ad6d32533)
(br 111
(k 8 18 0x30c4098b2b632c2f6598c326c1e45186f3846787f02365ddb333660d4726c408519b136a43c184c4a66524409c229246cb89aa31643c8d99e2da62c102524e12e268475a6633c8d91354c1d23790f0c26196a1572365dcd8a920deb88a38d505a98f30e384cc9b154c6d9060ea46c6f26c0ce31c518750c24d98664846c9b1461571021d47b9361841a8a330c2928b9312ae4397e186624d599909b18639aaca8e28c26c618c59b354c524c495322e5adf504d8e15247c8c31bcac9711469991b2ac5fcc198f2b26c55f)
(br 100
(k 8 19 0xb31e62846117e36cd888c96aa480c7174748f2fc9b107bb62b8a6646c3f2309b12fa0c231c429b15c4ef0b518e36c798eb0fe3c4779190789b145c6d9231593541aa6d4c997130efc9b1236675532eea48378bf31646ca9b3207f0de67d4913e2923cc551ecaf9360c717636c8d87b2a644c2ec3daee6c5491572ee31d710998b5b3236d493928c83d84f87b1b62e936538524a71aa5f4af8afb9a4a8778f10c213316a54c2aaf62665648c9aa28c309360615256d2be1b4c3)
(br 67
(k 7 14 0x5aa8e2ae2d46d83f8573622dc7799ea49710de5dc7981c6598bb1b62fd5745c1de4f8e116e0ab2de43d312327c84f8a12b24280de309b1524c78ab28c524d08798e1342ac98b3623e5530e10fe43c8c8bf1c63bcb8ace99855cbb8e12b254d49064c795b44a9891c23e53336262cd5)
(br 199
(k 6 15 0x615b4598f12be44c1c62cc57a6239a1844c477ae2bf8708ef17e2e2d894634a26cbd8d89710aa694d0a6262cc4b563ac17132e26dd7185592da999770708e93426244a8f94cd53)
(k 8 19 0x1ee35c658f12cc3e43e49b46c8788b9a50b375c3843fafe3bc384cf29c2d6b69b30b767c798eb05bad67c9711025a822c708db1863cccf06257734a0ef5b4bb8e134a6791355cb30c70b6afe2ee30c898918f13ae4d9712fa2d8bb8c32260e11c63c59b26cb311b2fd5745c44c7c844cb696636c9b1de3841d63cc748e116d5b61c2aebb8db2462dc61c8b9191472de5993623677830b12d8a92306734d8959030c79b06b68a33ae5f4d896b16c3a4ac8ef1c63acb31b16246c4bf9892b26a85588999f16c878af38416f1e43acb50c25b8ef362232564d518b625711b11862da60cb58cd9c238c5b1db2fa5b48998b2cc75c5c4b335461d890d55657b0b6ba21f20f220c7b8e917e5b82d461362708c596b186559666cd674cc43c30cd79a13629981e638c5f9c55b4d09b14ccc497721e4d98b0b8989322684d88f94cc619871892dac595f74553)))))))))))
(br 196
(br 204
(k 8 22 0x4ece2b0e344a39b31e5366be98b32a21e63ce486b8eb1d25a8d287490e2cc7798f1d6e68898db1863bc759a50ef1b6384599a510e9d8878db51c354779b31c22cc7598b1bdb9147226204418bf18222cdf0df1c236d870734409a52d53b73c0e11667c8c11869d9490918cb5b4c59cd1646d9a21932b636ccd93648c37c68859396226a48778592b626ccd99f1bea3826c7b96a36c879c2b6b2a037c4398f30eb68612d4788c126c6da8639a16a304688c30d131ea39495b47583bce1ad63858b26231e67c70b0e1a2a19e61aa164799431365c5b116739a6c4e396d2263e4408a493b1b62043cc9d8db3444d90e147286689d73cac784698616a2fca19bebe844cc31c23cc6d8cf2be48c9899f1be2da44d4331c2e2cf97b2fe6d4c191319d62c989954dd57)
(k 6 17 0x1771de618b50fe26c798cdae214ec789112a20468852479440ae25ad3b1572fec58b5a62998e0afa2ee13b30c5396b19e51c44ca38cf262a48951a2276524810b996b1aa63d871a299b9ad296d))
(br 112
(k 7 17 0xde31cc58790aa4dc7486f9aa0de22e3e44d8df0b58316298f246b62749662147042e674afa2e63ac798e35b4518552d44dc4f8f71a266cc70758a70b514e4f8f973c638db0748852349b1e64dd871832d6744b68e91191b632cf95e42da5a8c911222e37c518b52f2204e95942d65e44ec4d9795b4779b5226598c71172466585aa9216a7a4d89795ccd508d11328e7b8a1b0e3163cc8b2fa1eeb687b9aa43c91b2aab8af)
(br 161
(br 85
(k 7 16 0x37c67c399165ac4d9d23046a97708f0e6644638cf1be205870538cf1be60af62d42f65bc6f942344af08b1824bc5a8af2140a719914ebd965564df0b314e254f13623a51b079a5e3546387b2de16e3ac4d97318e1be42a423e533)
(br 90
(k 7 19 0x2f662c3a4f31a220463879ae6276344f1242214bbaae2dc5b4354598e339a5f4748791be112184e68e9102da871838c6b8f23cce95b475aae0df1e622c47881176cd8d14848d0458ab8ea184890651e6184a119206f382ab92f1e41ee3cc648ca8df146748615b47892166c9b0799122843cc790f321c3d8b725e2a87b9471d657c788bb86b8d528ee78df4856f17b0d53c4758f71f26c51906fada25e5bc14645b1e644f12fa3e533)
(br 80
(k 7 16 0x2ae48445cf11212debb8b792f1b63cca9b164ecac89099d65446c4846a91b37cc72e60df09f0d223c39982908f11571ec97afa0cf1b6674d29920fe27c748df0f319e3793745d7b0bb2fa2f65bcc95ac0c73251b25e3ac908f129c3cc7583ad950f65f4c89923c533)
(k 8 20 0x1d62265b44bd6f336594f10d51d222c4697323656c5b8f919e36c3a4718b98671d23cc3cc74b0e649bd03f8a30f6789bd5dc898db55d170a98c119e36c45c26c638f7106ab9532de4ec6d8cf0fecc9926f88f96f5ac0b3242428c13cc8d9191f22bc6d9a21cf1de31cb987b664788cf37a3dc6d8465951a237cb58eb5bc2147496b1d61929db0e1762dc8c8332d64ec978eb304cd8f90eb1b655d3729c27c7487f15718e4646f0f12d645c2d95318e2364eccf16e3dc758db1f2538b68a331618e36c6795346c1deb68d5484df0758db0ef5f5214dc3cc7c9191b668af61e60d714e608538d761c4d8c70f63542bc6f8c1214c901d62ed2f5c5872ae51cb99912fa25e7b84bdab33e3cd6b0f61e6bd96f0c599f1821edab63c519e23e533))))
(br 195
(br 119
(k 7 16 0x2dc31c1d628ccd8bb3c5834cc186999791be43d53054cc926299b1e57c678176648d51ee999314bc2a660cce8b316e4853325e55caf90f26c25e22d213cc30c64862c60d5b64d591d654c97a6e193484978bb2d633c539532ae46d77)
(br 175
(k 7 16 0xb68cc8bb73c6b8c323e33a27c5595325e2da674a997b3547c8db0db1be184c317b32e6acadb3e4d875953464d88d89cd342bb8be8c13623a46d8f91d65b872d9934a5f4bc9592ee0df1c62d4cd936464cb99133e0f70c246467986344f155d3b)
(br 77
(k 7 19 0xdf8a731e22c5a8c7b362fa6fb329d88d95326e2366d46a9772da4dd212765b84ecc31aa38c5b9170a70d615c718a316d2d45b9532b645d99030c891be15c718f74ec6d8eb2623cc5c49b94913b26e618a73c48baae2a656c798d50a70c266c42a6e908215211c63c474a1ebd86c45eca99835249f0da2047484595316e204c309b9573065bca9ae26a855d7163c4a92f060ada5ec42a429985244a9aa30c3e5991d636d19)
(k 8 19 0x30c798d50b32fc878df0b51c633c538df3253b55c97822c578bf4cc8d8c11f233d210da88126238c2a8a313e19e1bc79986186688a71be9d9170c91be6cc559172b226228c71830c6fa7629cc922ee7a362b61ac8d8ab1aa47c6786790a56475a42bd81d674a4226643c9d91b13b56ca983c460a66758de15318231e254df9a50bc54c448ab0c2908f94ccf30688a74cc599992424c48512112f08f25e15c5388533ecb97b3ac688d52264ec6da6e0f156c5588796646c9898e2f65b48d93b5dcb705d9aa254688c31825ac5f5572de46ca986a86d1824ed7923e12a3445b9172a65bd7719d2d65f45ad6d32a17e1e2ab8b71d61a20b22546b8d155c5b8f973d3b66519))))
(br 153
(k 8 18 0x525cf146305bd5bc1eede84f96f2dcf318e1aa3cdab06a93131c7997d0a9ae223c4a831c61ae26a85d1a27b8d88f33057b0304ef2326a869443ada4bcd887718e648eb053982a48811a23cc14e0e8d11023f81dedeade4590a19d3065f57b26e2e27b8619b11e645cc19570f31ee26ebd9b15c4c106acf7182b89aa4bc0f7182bd99325eb8b1e2fa17497ade2a665cbc97d35e5b4c78f708998b1d63bc97b7ab79161ee4a9361de5b41f2748d56ac30c77aae5f4b7822c6192f67c11a285953426c56f2f627cab8d7023c5b88b654bc8ab25eb68d71d66c46f0ef2ae07337a648c35b4508b79b11bebd93660816e978c1246b69912fa31cd88be860ada5657b2bc2de578a992f13e324c121521)
(br 155
(k 7 17 0x9d9860caae25e4c58459a263d3b262cc9210c328e48d6f1792a61fc31e909573ac9182343f8a7182344c9855485771b62fe3445d8f11b68b8618db31e3e53b0d8aae5dc8bb3abd8ac866cc599f2de48c6d983665571cf33637d9d2eeaf87799f026c648db6c4c15ecab8ab8f314e2a959026cc31f2608909d231c6d86896f3cd995f405e67c22ebe8851a22bd7b484b7)
(br 151
(k 5 11 0x177342609d91aa6acd89473161d63e46a8e916a878f7)
(br 152
(k 6 13 0x29254db11472467a445c798bb3a47783bd475bc4ec7c8db1e61362ac8d8ef36236cdf22ebd89d82cc7991a1be4daae2dcc311734a5b46f85b9b12146c4cd96d26c30cf33041137446f9bf5ecb38ef54d99)
(br 96
(br 77
(k 7 17 0xad91b37aab99509f1f2a381c65b4899171aa524c955c878db2426f8518654dda76184a496d1be28d5721e1be735211e20309e2465572a6bc846c90af237c8f30c484759571be458428bd882254328e314919637c7ca423ac5dc8f99b22e2dc7590f3c4a7)
(k 8 22 0x31e37c689de6fc7ca7627629c5f89198632467ada62c6a82765f88b1962eca38cf1925e461ada45cf30c32d647c8b8f33c43bd2122611f2f255d6d2d645c798ef0caada2ac758c32423cc8b96b362a398b226b786f9533065bcbc87791939e5e4d2ab23ac2325e51b1a26941c635477b32b68618ab3acce9b151cc581a2468ef6643447c8f155d3b23e3cc8baf60a70d11b6489175ec33c5f8df19229c7c91322eab8689e24848511b276344618688f334a5b45d81b55ecb7afa5cd471765b48d9de45cbca42bb87b97931e62c3dc78a763acc18789730d15b48523e23e5b4899b12f20eb1bd47316b789d9132d645c62d7d2f247d7b2eeaf86a8ef0eb23e2ec748479791d610629c47afaa3a4221e47cbc8e92da5dc539173623ac6748b8d70eb2147996b3625dd475bcb7))
(br 66
(k 8 20 0x16d2f244cb59191de2dc6d85a8a31f2a3859cbfa7629229c6d8b7564688ef09d8cf18e2dc2fcdf3556d1b333e44c37c5b18e3259d2be16e8baf601fcd538d191b63bc538df1130df4ecbf13b1de2323bc6f8bf1b6b6abe01fcb503eb69192be448338c70aa3bcc91e636c5193617b5ac6f85ac6f96629d473d21163cc6c4b68e91e6cd8d514e9d91a336464eb0164438c2468ef1b66884583f8812d436ca71a2b288c9f2ab85b8408e31d2b68ef3622ae464579b12ee2365a83bccf29d490c92ae204d8a7622c689e215e46d21)
(br 201
(k 8 18 0x11f2de0c73c4798ef06ed9911eaba762ae22c479132de3e42dc90b9a6743cd5951c5dc8d86d08b2deca8f726c13e28c918ab2343dc5596f08b15646cb78f7654519362be478af16e749862b62de5dd531b12eeaf97d0788f9354bd8eb32e57c26cbb8796954708c9b51e2aba765a88f9132ee51c13631d9923e16a4197355c4ec799531d64842768d9215b416e7497330d7b5e451c8c8eb1f208b55c7c8b721e5dc2bc18c3f8af5ec7c8b751c26c5587f16e43d3b3a4a7031d6b2b2cc9a22da26c7788b2ae27655c519cf13b1d662c1aa5f45195f33abdb9e468c199b0c311646c7ba7615f55c759212de5654703b2ac3093621e3bcc7664df)
(br 189
(k 8 19 0x3ac688f31e222608d32a37d13246564c31f23cc5b9d21536c4ca85e4b788997932a3bd576648fada484d52ee02696a30c1cc719923cc37637d1b5659916e48467cca8f31860c346d490c22b25ac2da43ced96b664df08d21e3c43c96d2d64657119945c5b5796f4d508d8f73aa525bd322345b1074b3275819b0c4ed8c3292ccada6c5a516b2e643cedb3aa386d48c87cb2a2043dc338a30aa23c6a98607c947224e929c354b695f5e43a4618d50e905f9aa6756d3dcdf1a2cc82dd711021d2324479863bc688465b91060e95b4be88333eca826c418b3355b11de06f33e26c779d2538d796d2bebc86a8db1de5b8bc8ef3aa54c30b7e3459946d3b02ac5b8ef0b75f54722e5b52121e18e1b437c37d5911e9090f354af)
(br 171
(k 8 20 0x7c9491023cc638d16649080d571cdf14e33c758678671462ec6588f0aa46c591e614e6746f9473dc28e378df11e3cc2b662c6f1963cc479aa618a48593459923418ecc85dc5dd490c25e4368953c47c9aa3ad1904686f366594c198b6e46385fce7a765cca49190de31c276ce9e2484d503ac3dc41a7660cc58a49230ce2d4f483597d39e9d8d8b162cb325dc8d17674abe1aa3ac3ac8d1b637c1d26c4688cf4eca498b1d637c6f0b52f230c409e618644c50979362354a3a4247c8b06a9b12f22041d855066c489cf30c3f8833a46f0c919e4ec43c53b9e15b3364ec791ee37a8e31d9924246c798d11167783ccc5b320a4afe234918f222e8d8f3020432a9d9e2cc9215b4306ccabe5dc60ca39ee11a37c51b16619d206f17ee69952b65dcb683dd132425dd473161121643687907888d11ecc9869d831c8917e3bc3f8c331628e7b92137c57c2b6bf98f1ae5bd4729237c1e5793164848b3549b)
(k 6 13 0xcc97719d2be5f4ad9b12ee5e4b59bd1e6748b69b111916e36248b322ca6c5212ee6a83bcb58b73a44848cb9e2da1466c478a363ac908de242bb8f304846fa363ac87b324d83ac748d5186878f3674484ac99d69547))))))))))))))))
(br 112
(k 6 13 0x316226b9953164438970d6284a4b3218422c6783c8622142c82c86f2ae3e49b0638e319e3c9665240a9a6643c978b238d991ae504a48fab6985)
(br 144
(k 7 17 0x1f21134dd5f16e16e978d59c12a618e22c7b0648ab44d990f76bc5ba860e22863c4879372ea5797f3bc0f6244df1f23a4558cb15e46cb586f96b1d2a187d0c22ec286ed8f918226c5d8cb22c2bc30d932fe6ec197316488c91821f4f710a2ec3bcdf5ac2ee5795f50c4cc308972ca524d15648d)
(br 70
(k 7 23 0x21e1c71ac3389f0e62bc458f71c630c6f8b73061ee4bc438a499263d6d1f244c1135256d26cb99434cc0ae33c6186d0c238c358950c35251b0c18df4eca491312a99844cb69d14ccc92862de9baf60cf885136cc837cd1392255b10f359cdda7645c4ec7ca66266648af84d9773069d90e44c5248ba860e31263e5134dd5704d96f1be674a18d14cc29238d1b16b4cce89435ed59)
(br 182
(br 96
(k 8 21 0x16a30c2fcb3b1a3bc1ee50cad86d8f3246465931f222cba9ae38c2d49197e2d661d671deab90f25e3323763dc778f29792865ac77b3259d8d4ec1ee36c5b9a21e47c855d3b18636837cab9a22e9131c6bd8ba8bf0b5a8ecc889af61e6c78ba86d37a3bd670c6b32ca8788ef5fc22c618f11dea987786f38c07d2ea38c5710e31c5da925ba662863dc6f83e86f8e3634bbaf651c524c783cacc9c94ed8d2ea38c4594755c63ca388b1e125e22cac9d134217c718458fac684ec6b1262ec44cccb5628e3ccbfaf637c71a926f5331b32de7c9362663bc6f47b95307d30c4593643c5a8bd8792dd71)
(br 120
(br 183
(k 6 15 0x2924cc54d4313651c2668b8b528e46d131330f623c2247d30c5b8c695e050c7f31e57d8d35c558851ee3cc778c316e1332b2a498f26c8b)
(k 8 20 0x16b1594cc1de99a1e50c1e4368f718e4b8cc8664d2a7645c63949186ab9222ae4cc8b9761714cc33663cca89b0eeaba765a85acbf98d39a26d9946c15328e7b9170f246461b320bf98f4ec851496355708ba8e43d750971862cc559472365d4a49de5056717121e44c638b31ae524ba96e2bc5fcb38ef2be2ce5fca38fa5e43450f0f31760a2564308fa1a22ec749492b254c4d8b76353322c3bc428f313e2e24d98d29267c524b399931e2dc68afe2e259c1365a85a8fa30d9955cba8af1992be344bb96746d931750638f3186344ac8b54ccbaa323bc2fe22cad9834ccac9412ea4d81e5332dc22e525572d663cac86ba66a1b0e10a31c51ccca262fc8b9671870da46c5aa92e082f2644cd93e344c39472fe236bb8b89913823458f02ec619ee2cc8daae67a762660cf2d44ba361561fc6789996b2867b91b664bab261de33d670b32dc8782d4899171868d88f2bd7b))
(k 6 16 0x10f26630c5f89b1c61360833dc898f30b22145989b25e2299214718638cb98f2634c4a922e67c83c9891f27486f94928238c8905799222421cc990f19e389191c62dcd1)))
(k 7 17 0x2b2a49372ce4bc9d85daf613b2ee32c63aae7b8525571565d4df0831567c819c458c73c47c8fe2a6304344b51c657c8b8db2761e22266089db0e45c6f8e331e22c888db0c96555716b2926553350c2924cc879825b8a488b1b60df276458b71c65dd1b0d72762dcbf850c5b8e2cca6619209e1bc9998231c5b92a3e49b03895e3ba46cab8cf1569d822d3315e50c4cc4589715e4bd3b3c4ef)))))))))))))))))
(vacT 82)))))))))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

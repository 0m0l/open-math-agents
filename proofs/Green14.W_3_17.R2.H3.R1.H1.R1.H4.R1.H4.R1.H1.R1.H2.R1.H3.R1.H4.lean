import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4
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


lemma land_idem_right (a M : Nat) : Nat.land (Nat.land a M) M = Nat.land a M := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_land', testBit_land']
  cases a.testBit i <;> cases M.testBit i <;> rfl

lemma land_masked_left {M x : Nat} (hx : Nat.land x M = x) (y : Nat) :
    Nat.land (Nat.land x y) M = Nat.land x y := by
  apply Nat.eq_of_testBit_eq; intro i
  have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
  rw [testBit_land', testBit_land']
  cases hxb : x.testBit i <;> cases hyb : y.testBit i <;> cases hmb : M.testBit i <;> simp_all

lemma lor_masked {M a b : Nat} (ha : Nat.land a M = a) (hb : Nat.land b M = b) :
    Nat.land (Nat.lor a b) M = Nat.lor a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hai : (a.testBit i && M.testBit i) = a.testBit i := by rw [← testBit_land', ha]
  have hbi : (b.testBit i && M.testBit i) = b.testBit i := by rw [← testBit_land', hb]
  rw [testBit_land', testBit_lor']
  cases hab : a.testBit i <;> cases hbb : b.testBit i <;> cases hmb : M.testBit i <;> simp_all

lemma land_shR1_of_masked {M x : Nat} (hx : Nat.land x M = x) (k y : Nat) :
    Nat.land x (shR1 M k y) = Nat.land x (Nat.shiftRight y k) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
  dsimp only [shR1]
  rw [testBit_land', testBit_land', testBit_land']
  cases hxb : x.testBit i <;> cases hmb : M.testBit i <;> simp_all

lemma shR1_land_shR1 (M k1 k2 r : Nat) :
    Nat.land (shR1 M k1 r) (shR1 M k2 r) = Nat.land (Nat.land (Nat.shiftRight r k1) (Nat.shiftRight r k2)) M := by
  apply Nat.eq_of_testBit_eq; intro i
  dsimp only [shR1]
  simp only [testBit_land']
  cases (r.shiftRight k1).testBit i <;> cases (r.shiftRight k2).testBit i <;> cases M.testBit i <;> rfl

lemma lor_land_M (M a b : Nat) :
    Nat.lor (Nat.land a M) (Nat.land b M) = Nat.land (Nat.lor a b) M := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [testBit_lor', testBit_land']
  cases a.testBit i <;> cases b.testBit i <;> cases M.testBit i <;> rfl

lemma gatherAcc_land_M {f1 f2 : Nat → Nat} {M : Nat}
    (hf : ∀ d, Nat.land (f1 d) M = Nat.land (f2 d) M) :
    ∀ n acc1 acc2, Nat.land acc1 M = Nat.land acc2 M →
      Nat.land (gatherAcc f1 n acc1) M = Nat.land (gatherAcc f2 n acc2) M
  | 0, _, _, hacc => hacc
  | n + 1, acc1, acc2, hacc =>
    gatherAcc_land_M hf n _ _ (by
      rw [← lor_land_M, ← lor_land_M, hacc, hf (n + 1)])

def force3Raw (d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let rd := Nat.shiftRight r d
  let rd2 := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land rd rd2)
                   (Nat.shiftLeft (Nat.land r rd2) d))
          (Nat.shiftLeft (Nat.land r rd) d2)

lemma force3_eq_land_raw {M r : Nat} (hr : Nat.land r M = r) (d : Nat) :
    force3 M d r = Nat.land (force3Raw d r) M := by
  unfold force3 force3Raw
  dsimp only
  have hd2 : 2 * d = Nat.add d d := Nat.two_mul d
  rw [hd2, shR1_land_shR1, land_shR1_of_masked hr (Nat.add d d) r, land_shR1_of_masked hr d r]
  dsimp only [shL1]
  rw [lor_land_M, lor_land_M]

def force15Raw (M d b : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let b16 := Nat.land b8 (Nat.shiftRight b8 d8)
  let st17 := Nat.land (Nat.shiftRight M d16) M
  let f1 := Nat.shiftLeft (Nat.land st17 b16) d16
  let st16 := Nat.land st17 (Nat.shiftRight b d16)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) d8) M)
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) d4) M)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) d2) M)
  Nat.lor f1 (Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (Nat.shiftLeft (Nat.land st2 b) d))

lemma force15_land_eq_raw {M b : Nat} (hb : Nat.land b M = b) (d : Nat) :
    Nat.land (force15 M d b) M = Nat.land (force15Raw M d b) M := by
  unfold force15 force15Raw
  have hd2 : 2 * d = Nat.add d d := by change 2 * d = d + d; omega
  have hd4 : 4 * d = Nat.add (Nat.add d d) (Nat.add d d) := by change 4 * d = (d + d) + (d + d); omega
  have hd8 : 8 * d = Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)) := by
    change 8 * d = ((d + d) + (d + d)) + ((d + d) + (d + d)); omega
  have hd16 : 16 * d = Nat.add (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)))
      (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d))) := by
    change 16 * d = (((d + d) + (d + d)) + ((d + d) + (d + d))) + (((d + d) + (d + d)) + ((d + d) + (d + d))); omega
  dsimp only
  rw [hd2, hd4, hd8, hd16]
  set D2 := Nat.add d d
  set D4 := Nat.add D2 D2
  set D8 := Nat.add D4 D4
  set D16 := Nat.add D8 D8
  have hb2_eq : Nat.land b (shR1 M d b) = Nat.land b (Nat.shiftRight b d) := land_shR1_of_masked hb d b
  rw [hb2_eq]
  set b2 := Nat.land b (Nat.shiftRight b d)
  have hb2 : Nat.land b2 M = b2 := land_masked_left hb _
  have hb4_eq : Nat.land b2 (shR1 M D2 b2) = Nat.land b2 (Nat.shiftRight b2 D2) := land_shR1_of_masked hb2 D2 b2
  rw [hb4_eq]
  set b4 := Nat.land b2 (Nat.shiftRight b2 D2)
  have hb4 : Nat.land b4 M = b4 := land_masked_left hb2 _
  have hb8_eq : Nat.land b4 (shR1 M D4 b4) = Nat.land b4 (Nat.shiftRight b4 D4) := land_shR1_of_masked hb4 D4 b4
  rw [hb8_eq]
  set b8 := Nat.land b4 (Nat.shiftRight b4 D4)
  have hb8 : Nat.land b8 M = b8 := land_masked_left hb4 _
  have hb16_eq : Nat.land b8 (shR1 M D8 b8) = Nat.land b8 (Nat.shiftRight b8 D8) := land_shR1_of_masked hb8 D8 b8
  rw [hb16_eq]
  set b16 := Nat.land b8 (Nat.shiftRight b8 D8)
  have hst17_eq : shR1 M D16 M = Nat.land (Nat.shiftRight M D16) M := rfl
  rw [hst17_eq]
  set st17 := Nat.land (Nat.shiftRight M D16) M
  have hst17 : Nat.land st17 M = st17 := land_idem_right _ _
  have hst16_eq : Nat.land st17 (shR1 M D16 b) = Nat.land st17 (Nat.shiftRight b D16) := land_shR1_of_masked hst17 D16 b
  rw [hst16_eq]
  set st16 := Nat.land st17 (Nat.shiftRight b D16)
  have hst16 : Nat.land st16 M = st16 := land_masked_left hst17 _
  have hst8_eq : Nat.lor (Nat.land st16 (shR1 M D8 b8)) (shL1 M D8 (Nat.land st16 b8)) =
      Nat.lor (Nat.land st16 (Nat.shiftRight b8 D8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) D8) M) := by
    rw [land_shR1_of_masked hst16 D8 b8]; rfl
  rw [hst8_eq]
  set st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 D8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) D8) M)
  have hst8 : Nat.land st8 M = st8 := lor_masked (land_masked_left hst16 _) (land_idem_right _ _)
  have hst4_eq : Nat.lor (Nat.land st8 (shR1 M D4 b4)) (shL1 M D4 (Nat.land st8 b4)) =
      Nat.lor (Nat.land st8 (Nat.shiftRight b4 D4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) D4) M) := by
    rw [land_shR1_of_masked hst8 D4 b4]; rfl
  rw [hst4_eq]
  set st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 D4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) D4) M)
  have hst4 : Nat.land st4 M = st4 := lor_masked (land_masked_left hst8 _) (land_idem_right _ _)
  have hst2_eq : Nat.lor (Nat.land st4 (shR1 M D2 b2)) (shL1 M D2 (Nat.land st4 b2)) =
      Nat.lor (Nat.land st4 (Nat.shiftRight b2 D2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) D2) M) := by
    rw [land_shR1_of_masked hst4 D2 b2]; rfl
  rw [hst2_eq]
  set st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 D2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) D2) M)
  have hst2 : Nat.land st2 M = st2 := lor_masked (land_masked_left hst4 _) (land_idem_right _ _)
  rw [land_shR1_of_masked hst2 d b]
  apply Nat.eq_of_testBit_eq; intro i
  have hst2i : (st2.testBit i && M.testBit i) = st2.testBit i := by rw [← testBit_land', hst2]
  dsimp only [shL1]
  simp only [testBit_land', testBit_lor']
  cases hst2b : st2.testBit i <;> cases hmb : M.testBit i <;>
    cases ((st17.land b16).shiftLeft D16).testBit i <;>
    cases (b.shiftRight d).testBit i <;>
    cases ((st2.land b).shiftLeft d).testBit i <;> simp_all

def stepFast (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3Raw d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15Raw M d b) 17 s.1) M
  (r, b)

lemma stepFast_eq {M : Nat} {s : Nat × Nat} (hr : Nat.land s.1 M = s.1) :
    stepFast M s = step M s := by
  unfold stepFast step
  dsimp only
  have hb_eq : Nat.land (gatherAcc (fun d => force3Raw d s.1) 139 s.2) M =
      Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M := by
    apply gatherAcc_land_M _ 139 s.2 s.2 rfl
    intro d
    rw [force3_eq_land_raw hr d, land_idem_right]
  rw [hb_eq]
  set b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have hb : Nat.land b M = b := land_idem_right _ _
  have hr_eq : Nat.land (gatherAcc (fun d => force15Raw M d b) 17 s.1) M =
      Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M := by
    apply gatherAcc_land_M _ 17 s.1 s.1 rfl
    intro d
    exact (force15_land_eq_raw hb d).symm
  rw [hr_eq]

def advanceFast (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advanceFast M n (stepFast M s)

lemma advanceFast_eq (M : Nat) : ∀ k (s : Nat × Nat), Nat.land s.1 M = s.1 →
    advanceFast M k s = advance M k s
  | 0, _, _ => rfl
  | k + 1, s, hr => by
    rw [advanceFast, advance, stepFast_eq hr]
    exact advanceFast_eq M k (step M s) (land_idem_right _ _)

lemma advance_masked (M : Nat) : ∀ k (s : Nat × Nat),
    Nat.land s.1 M = s.1 → Nat.land s.2 M = s.2 →
    Nat.land (advance M k s).1 M = (advance M k s).1 ∧ Nat.land (advance M k s).2 M = (advance M k s).2
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | k + 1, s, _, _ => advance_masked M k (step M s) (land_idem_right _ _) (land_idem_right _ _)

def two15AtFast (M u b d : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let bd := Nat.shiftRight b d
  let ud := Nat.shiftRight u d
  let b2 := Nat.land b bd
  let u2 := Nat.lor (Nat.land u bd) (Nat.land b ud)
  let t2 := Nat.land u ud
  let b2d := Nat.shiftRight b2 d2
  let u2d := Nat.shiftRight u2 d2
  let b4 := Nat.land b2 b2d
  let u4 := Nat.lor (Nat.land u2 b2d) (Nat.land b2 u2d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 b2d) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 u2d)
  let b4d := Nat.shiftRight b4 d4
  let u4d := Nat.shiftRight u4 d4
  let b8 := Nat.land b4 b4d
  let u8 := Nat.lor (Nat.land u4 b4d) (Nat.land b4 u4d)
  let t8 := Nat.lor (Nat.lor (Nat.land t4 b4d) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 u4d)
  let b8d := Nat.shiftRight b8 d8
  let u8d := Nat.shiftRight u8 d8
  let u16 := Nat.lor (Nat.land u8 b8d) (Nat.land b8 u8d)
  let t16 := Nat.lor (Nat.lor (Nat.land t8 b8d) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 u8d)
  let r := Nat.lor (Nat.land t16 (Nat.shiftRight b d16)) (Nat.land u16 (Nat.shiftRight u d16))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))

lemma two15AtFast_eq {M u b : Nat} (hu : Nat.land u M = u) (hb : Nat.land b M = b) (d : Nat) :
    two15AtFast M u b d = two15At M u b d := by
  unfold two15AtFast two15At
  have hd2 : 2 * d = Nat.add d d := by change 2 * d = d + d; omega
  have hd4 : 4 * d = Nat.add (Nat.add d d) (Nat.add d d) := by change 4 * d = (d + d) + (d + d); omega
  have hd8 : 8 * d = Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)) := by
    change 8 * d = ((d + d) + (d + d)) + ((d + d) + (d + d)); omega
  have hd16 : 16 * d = Nat.add (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)))
      (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d))) := by
    change 16 * d = (((d + d) + (d + d)) + ((d + d) + (d + d))) + (((d + d) + (d + d)) + ((d + d) + (d + d))); omega
  dsimp only
  rw [hd2, hd4, hd8, hd16]
  set D2 := Nat.add d d
  set D4 := Nat.add D2 D2
  set D8 := Nat.add D4 D4
  set D16 := Nat.add D8 D8
  rw [land_shR1_of_masked hb d b, land_shR1_of_masked hu d b, land_shR1_of_masked hb d u, land_shR1_of_masked hu d u]
  set b2 := Nat.land b (Nat.shiftRight b d)
  set u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  set t2 := Nat.land u (Nat.shiftRight u d)
  have hb2 : Nat.land b2 M = b2 := land_masked_left hb _
  have hu2 : Nat.land u2 M = u2 := lor_masked (land_masked_left hu _) (land_masked_left hb _)
  have ht2 : Nat.land t2 M = t2 := land_masked_left hu _
  rw [land_shR1_of_masked hb2 D2 b2, land_shR1_of_masked hu2 D2 b2, land_shR1_of_masked hb2 D2 u2,
      land_shR1_of_masked ht2 D2 b2, land_shR1_of_masked hb2 D2 t2, land_shR1_of_masked hu2 D2 u2]
  set b4 := Nat.land b2 (Nat.shiftRight b2 D2)
  set u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 D2)) (Nat.land b2 (Nat.shiftRight u2 D2))
  set t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 D2)) (Nat.land b2 (Nat.shiftRight t2 D2))) (Nat.land u2 (Nat.shiftRight u2 D2))
  have hb4 : Nat.land b4 M = b4 := land_masked_left hb2 _
  have hu4 : Nat.land u4 M = u4 := lor_masked (land_masked_left hu2 _) (land_masked_left hb2 _)
  have ht4 : Nat.land t4 M = t4 := lor_masked (lor_masked (land_masked_left ht2 _) (land_masked_left hb2 _)) (land_masked_left hu2 _)
  rw [land_shR1_of_masked hb4 D4 b4, land_shR1_of_masked hu4 D4 b4, land_shR1_of_masked hb4 D4 u4,
      land_shR1_of_masked ht4 D4 b4, land_shR1_of_masked hb4 D4 t4, land_shR1_of_masked hu4 D4 u4]
  set b8 := Nat.land b4 (Nat.shiftRight b4 D4)
  set u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 D4)) (Nat.land b4 (Nat.shiftRight u4 D4))
  set t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 D4)) (Nat.land b4 (Nat.shiftRight t4 D4))) (Nat.land u4 (Nat.shiftRight u4 D4))
  have hb8 : Nat.land b8 M = b8 := land_masked_left hb4 _
  have hu8 : Nat.land u8 M = u8 := lor_masked (land_masked_left hu4 _) (land_masked_left hb4 _)
  have ht8 : Nat.land t8 M = t8 := lor_masked (lor_masked (land_masked_left ht4 _) (land_masked_left hb4 _)) (land_masked_left hu4 _)
  rw [land_shR1_of_masked hu8 D8 b8, land_shR1_of_masked hb8 D8 u8,
      land_shR1_of_masked ht8 D8 b8, land_shR1_of_masked hb8 D8 t8, land_shR1_of_masked hu8 D8 u8]
  set u16 := Nat.lor (Nat.land u8 (Nat.shiftRight b8 D8)) (Nat.land b8 (Nat.shiftRight u8 D8))
  set t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 D8)) (Nat.land b8 (Nat.shiftRight t8 D8))) (Nat.land u8 (Nat.shiftRight u8 D8))
  have hu16 : Nat.land u16 M = u16 := lor_masked (land_masked_left hu8 _) (land_masked_left hb8 _)
  have ht16 : Nat.land t16 M = t16 := lor_masked (lor_masked (land_masked_left ht8 _) (land_masked_left hb8 _)) (land_masked_left hu8 _)
  rw [land_shR1_of_masked ht16 D16 b, land_shR1_of_masked hu16 D16 u]

def pickMaskFast (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15AtFast M u s.2 d) 17 0
  let guard := tiles g (Nat.shiftLeft 1 279)
  let t1 := tiles g 1
  let p2g := Nat.lor pool2 guard
  let m2 := Nat.land pool2 (Nat.xor p2g (Nat.sub p2g t1))
  let ug := Nat.lor u guard
  let mu := Nat.land u (Nat.xor ug (Nat.sub ug t1))
  let has2 := Nat.land (diffuse 9 m2) t1
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

lemma gatherAcc_ext {f1 f2 : Nat → Nat} (hf : ∀ d, f1 d = f2 d) :
    ∀ n acc, gatherAcc f1 n acc = gatherAcc f2 n acc
  | 0, _ => rfl
  | n + 1, acc => by rw [gatherAcc, gatherAcc, hf (n + 1)]; exact gatherAcc_ext hf n _

lemma pickMaskFast_eq (g M : Nat) (s : Nat × Nat) (hb : Nat.land s.2 M = s.2) :
    pickMaskFast g M s = pickMask g M s := by
  unfold pickMaskFast pickMask firstPerLane
  dsimp only
  set u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  have hu : Nat.land u M = u := by
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only [u]
    simp only [testBit_land']
    cases M.testBit i <;> cases (Nat.xor M s.1).testBit i <;> cases (Nat.xor M s.2).testBit i <;> rfl
  rw [gatherAcc_ext (fun d => two15AtFast_eq hu hb d)]

def splitLanesFast (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMaskFast g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

lemma splitLanesFast_eq (g M : Nat) (s : Nat × Nat) (hb : Nat.land s.2 M = s.2) :
    splitLanesFast g M s = splitLanes g M s := by
  unfold splitLanesFast splitLanes
  dsimp only
  rw [pickMaskFast_eq g M s hb]

lemma splitLanes_masked (N g : Nat) (s : Nat × Nat)
    (h1 : Nat.land s.1 (tiles g (low N)) = s.1) (h2 : Nat.land s.2 (tiles g (low N)) = s.2) :
    let M := tiles g (low N)
    let off := Nat.shiftLeft 560 g
    let M' := Nat.lor M (Nat.shiftLeft M off)
    Nat.land (splitLanes g M s).1 M' = (splitLanes g M s).1 ∧
    Nat.land (splitLanes g M s).2 M' = (splitLanes g M s).2 := by
  set M := tiles g (low N)
  dsimp only [splitLanes]
  set mask := pickMask g M s
  set off := Nat.shiftLeft 560 g
  set M' := Nat.lor M (Nat.shiftLeft M off)
  have hm : Nat.land mask M = mask := by
    apply Nat.eq_of_testBit_eq; intro i; rw [testBit_land']
    cases hmk : mask.testBit i
    · rfl
    · have hmi : M.testBit i = true := pickMask_sub_M (N := N) (g := g) s hmk
      simp [hmi]
  have hshl : ∀ x, Nat.land x M = x → Nat.land (Nat.shiftLeft x off) M' = Nat.shiftLeft x off := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only [M']
    rw [testBit_land', testBit_lor', testBit_shl', testBit_shl']
    by_cases hi : off ≤ i
    · have hxi : (x.testBit (i - off) && M.testBit (i - off)) = x.testBit (i - off) := by
        rw [← testBit_land', hx]
      simp only [hi, decide_true, Bool.true_and]
      cases hxb : x.testBit (i - off) <;> cases hmb : M.testBit (i - off) <;> cases M.testBit i <;> simp_all
    · simp [hi]
  have hlo : ∀ x, Nat.land x M = x → Nat.land x M' = x := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
    dsimp only [M']
    rw [testBit_land', testBit_lor']
    cases hxb : x.testBit i <;> cases hmb : M.testBit i <;> cases (Nat.shiftLeft M off).testBit i <;> simp_all
  constructor
  · exact lor_masked (lor_masked (hlo s.1 h1) (hlo mask hm)) (hshl s.1 h1)
  · exact lor_masked (hlo s.2 h2) (hshl _ (lor_masked h2 hm))

def reject4Fast (N g r0 r1 r2 r3 r4 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advanceFast M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let off0 := Nat.shiftLeft 560 g
    let M1 := Nat.lor M0 (Nat.shiftLeft M0 off0)
    let s1 := advanceFast M1 r1 (splitLanesFast g M0 s0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let M2 := Nat.lor M1 (Nat.shiftLeft M1 off1)
    let s2 := advanceFast M2 r2 (splitLanesFast (Nat.add g 1) M1 s1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let M3 := Nat.lor M2 (Nat.shiftLeft M2 off2)
    let s3 := advanceFast M3 r3 (splitLanesFast (Nat.add g 2) M2 s2)
    let off3 := Nat.shiftLeft 560 (Nat.add g 3)
    let M4 := Nat.lor M3 (Nat.shiftLeft M3 off3)
    let s4 := advanceFast M4 r4 (splitLanesFast (Nat.add g 3) M3 s3)
    let clashes := Nat.land (Nat.land s4.1 s4.2) M4
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    let active4 := Nat.lor active3 (Nat.shiftLeft active3 off3)
    Nat.beq (Nat.land (diffuse 9 clashes) active4) active4

lemma reject4Fast_eq (N g r0 r1 r2 r3 r4 height code : Nat) (s : Nat × Nat) :
    reject4Fast N g r0 r1 r2 r3 r4 height code s = reject4 N g r0 r1 r2 r3 r4 height code s := by
  unfold reject4Fast reject4
  dsimp only
  cases Nat.ble (collect (Nat.add height 1) code s).size (Nat.shiftLeft 1 g)
  · rfl
  · dsimp only
    set z := collect (Nat.add height 1) code s
    set M0 := tiles g (low N)
    have hs0_eq : advanceFast M0 r0 (Nat.land z.red M0, Nat.land z.blue M0) =
        advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0) :=
      advanceFast_eq M0 r0 _ (land_idem_right _ _)
    rw [hs0_eq]
    set s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    obtain ⟨hs0_1, hs0_2⟩ := advance_masked M0 r0 (Nat.land z.red M0, Nat.land z.blue M0) (land_idem_right _ _) (land_idem_right _ _)
    rw [splitLanesFast_eq g M0 s0 hs0_2]
    have hM1 : Nat.lor M0 (Nat.shiftLeft M0 (Nat.shiftLeft 560 g)) = tiles (Nat.add g 1) (low N) := rfl
    obtain ⟨hsp0_1, hsp0_2⟩ := splitLanes_masked N g s0 hs0_1 hs0_2
    rw [hM1] at hsp0_1 hsp0_2 ⊢
    set M1 := tiles (Nat.add g 1) (low N)
    rw [advanceFast_eq M1 r1 _ hsp0_1]
    set s1 := advance M1 r1 (splitLanes g M0 s0)
    obtain ⟨hs1_1, hs1_2⟩ := advance_masked M1 r1 _ hsp0_1 hsp0_2
    rw [splitLanesFast_eq (Nat.add g 1) M1 s1 hs1_2]
    have hM2 : Nat.lor M1 (Nat.shiftLeft M1 (Nat.shiftLeft 560 (Nat.add g 1))) = tiles (Nat.add g 2) (low N) := rfl
    obtain ⟨hsp1_1, hsp1_2⟩ := splitLanes_masked N (Nat.add g 1) s1 hs1_1 hs1_2
    rw [hM2] at hsp1_1 hsp1_2 ⊢
    set M2 := tiles (Nat.add g 2) (low N)
    rw [advanceFast_eq M2 r2 _ hsp1_1]
    set s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    obtain ⟨hs2_1, hs2_2⟩ := advance_masked M2 r2 _ hsp1_1 hsp1_2
    rw [splitLanesFast_eq (Nat.add g 2) M2 s2 hs2_2]
    have hM3 : Nat.lor M2 (Nat.shiftLeft M2 (Nat.shiftLeft 560 (Nat.add g 2))) = tiles (Nat.add g 3) (low N) := rfl
    obtain ⟨hsp2_1, hsp2_2⟩ := splitLanes_masked N (Nat.add g 2) s2 hs2_1 hs2_2
    rw [hM3] at hsp2_1 hsp2_2 ⊢
    set M3 := tiles (Nat.add g 3) (low N)
    rw [advanceFast_eq M3 r3 _ hsp2_1]
    set s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    obtain ⟨hs3_1, hs3_2⟩ := advance_masked M3 r3 _ hsp2_1 hsp2_2
    rw [splitLanesFast_eq (Nat.add g 3) M3 s3 hs3_2]
    have hM4 : Nat.lor M3 (Nat.shiftLeft M3 (Nat.shiftLeft 560 (Nat.add g 3))) = tiles (Nat.add g 4) (low N) := rfl
    obtain ⟨hsp3_1, _⟩ := splitLanes_masked N (Nat.add g 3) s3 hs3_1 hs3_2
    rw [hM4] at hsp3_1 ⊢
    set M4 := tiles (Nat.add g 4) (low N)
    rw [advanceFast_eq M4 r4 _ hsp3_1]

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject4Fast 279 g 3 2 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject4_sound (by decide) ((reject4Fast_eq 279 g 3 2 2 2 5 h c s) ▸ hk)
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
theorem cube0 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(brp 174
(vacF 174)
(brp 202
(up (br 182
(br 178
(br 196
(k 7 18 0x6dc454db8eb4fc9882d64fcb3b324c446a2a48cb18ff2aec3857ceda7e62cdb9232622628ab5605a9fe4c4ac8eb4fd6f1871734fca989f8f5316455cd64c0b55bcc9a7e344a49631491a27f864cb19fe1a4758b3932d899939457c758ab2b23c6704ce96b3667f99378416f2c66ac8a96757c989594fd8d)
(k 8 22 0x5a99116118a7a53f0758d321e6fdb7246382345a50b98b56c56303067056b246745b12e66d58734258ccd19d30e695ab0988cd923334bf8f51d6684bb97331d9315f54c1de3d4798e71d64fdb15ed490ab9937a40ce9327a47f9c137ec395f176684b9b6254cd2a9262cd906c9a57a4694e099d08a93136ad8b0e58c6c57b524a982c2619932a6a49d6648b089121e2c2698b39d61226d88f8eb21422ac3973364584d19632e66888f9ad36a614d296b346668abb820ab1fe2d4850b592361d613da2f65acd293f47c264919537047b45a9a23b666d73524c5b3227e664a491f316584ce9732f6ac979))
(br 196
(br 180
(k 6 9 0xac8cb2f42665e9ca186474dd19d22a3dc7287fa7e688a993f0e727eb091d0c92c25e96a18d2ea5e8cb18a548f5)
(br 198
(k 5 16 0xd91ce2f4e593f3265646593171c91864c9f8d950ca99315ccd58a90b9a62788f5)
(k 8 21 0x54c458cb1b63e5571530d22f46d8af27eb799330e3143c4b595326216b61c7b93f0d131ca99632865a82e6989b333a4bc5596af6a921631de524b539e28657c8aa3a4fd610c91572be66c674d5b0e48cc31ee4fde116f0d11ba3646ac979864c54966465cbc8bc9ab17935655c6298e62cb79672862ad315d430e5bd151672865bd75175366474c3ae6758bc860ca51572f46e97732eba9ea33e58c2be98aea47cdb9bf2de2ea5248f9232c6c396739264cff0b799954ca18cc8ff2a6a4a661d61df23e25c5d8f12f531196524b1865d492665bcce96166c4c5911993262927f8eb2c64cd730638b117a64cb793f3ac5ace496326664cff196c3898a461231620ca2c5b330e33c2d648cf132cb78e2124ceaae356524c99a22c26e9ca0ff33260ca195334e57d752662ae5fcb399f2be724e503953155d930ff15632c7b9a76dcce8729332eab78d39432d662cc196f4fd59)))
(br 172
(br 206
(k 6 12 0x1c933664c1965e8c526234454cb3a86b48a19a72fe2bd7303925a605132bea86cf8b499736e5ccd49a1382ba86c8d11ee5d56f0f71fe6fd3f)
(br 104
(k 6 13 0x429e231c3425ca86e296105594931e664b0b4a9f82929f97d2862e5c55ec1e9392d2a7e48ccdb1a54c2ae5f5435a439c3dca98ab31a5ed432925e5750ab15e5a56f)
(br 76
(k 7 16 0xcb3d42c2a498d2de50c7b4b99432ce3c4c696f2bc3fc3ea7e6c89f89fb1a292d28ab93f31c50cbb1492a6c98309671e2be96f1a52be36c918cb1a639c6199b2a6f689f9493065bd612f4364758d31865bc7895313f1a68a9921ce3d46c89993f2de3f8ab13f11ad289f953584c516710b5849188d09f9ce5bcbd0d92de599332fa5cc638b09ed66c658a198d54ce5)
(k 8 17 0xd92ae3fc6394314354ccd0408a5334c513f09f9f11eef69b547ce38f08a53c463b1a1e25bcab844b4a216a494317254c5259b15718e0e648c6597b2ce5bc559cab48728eb19639c6e96f2bc3aca999242864cbe8f737e48d4331611534e3164f8b357c8f97f4fcb79831a51eeb5ac23162ec7890b0585992a6a18859972dec59ba1ee48c6596f1f4988366999b22ac679311e234c39cab866c859b2a19531963e8f92e465ca98f914932e3e4bb13f1f250c50db31fe2aca9ad62a667cd0a662a6b797a2a643cd097f2be66ccb96f27e55c7c9922160fa774d090b1cea19533157518d18a5bc524b392313166caf96f21450ca98a9aae65c54cc52fe5bcaf98f5d5790468f12d669ca49a61231a6a198b5841436cc558eb31e4ccaf94a14336478949157324cb8fa374454db8c52f662c3c4bca925d8558f11764ccbd5d41a4694db91518e3c4a99a72ae684629975d4e49225bcc3))))
(br 176
(br 198
(k 7 17 0x15f7a42a64bc91bd2b48a51ee348d58f7176454c996f2c4402b99a72be1dd35273ce5bd2cc9cd34a48d8f3a25c43ac729cb25e39cfa93230e3dcd499319a5c4d90a72c65ac2e4c58ab0a21a4799691b63e46298f23e5c4695a733431ecc99335234a62da73fd3f)
(br 193
(k 6 13 0x3dc66cbe92f2ea54cbbb3a15e5d439d0f0af2eccf8c39b735611a28c669ab22ad49b2394a48ce96f05519a6189930e75872b263dd43)
(br 181
(k 0 0 0x0)
(br 197
(k 6 14 0x10f2c619ac98971a655c68cc392f36eb4869b324747b8eb1752c664cd599922a6c8b495f192f489796919266457dab22a69c3e4afbd247d3f)
(br 98
(k 6 14 0x21e30cb78db1ba16a5d86d8e723ed29151ee3ac3acaf0eb3342de454ba9ab6a46acb7bf26c855ccd1ce3ac7f9ab1ee47d3f)
(br 89
(k 7 19 0x8919633ce51b63e434cb50b72463c46d8d934427e5c491b0e5cd7f2ee06d99a2ec789df2ee454a725e5fceb19923e5cc9192f3fcc991d0ff1d65cc3acd5a86a99750d923e6ac7b85cd5f23e64d3f5bc5bc7591d356524a992358c0c716a47d8757c579732c60d917a324739d658c39caf50cc3)
(k 8 19 0x16a36cb199a4bc7b8af27e0b891f4fc3244089b55c5bdab21e21e2ac918b533cb199a4744bcb191d1562fa264b19b61ca678dd1ce16a5dd712465d83cc73b560dfb0eaf92333e4fcb899a2e2b19a63dc19a4744c9de39c678d31ca3dcaf0bd0669531625288f0d9b569f85e91d2de5d8d315e39cb894e4bceb05c59931e294a49533ac5786696a34469c529911922f4a992f264d950c2ec8a85a55730e58d4915715733e4fd692926c4f49a91b31ab48cb997127ec996308f8af33e5393f32432c6d9575bc29297b0e14e36c689b2668539713ac30e9f9933fd9d0c392355cb197533e4bc39c639531764bcb1a3e5cc2ac8f88a8d117a6b4d31151e62f4b51ce0b89773bc6e8e755cbb0cd16a4b88a9ab6dc19961d5f25e43c6fc87a9247d9f1151ba6ad631152a6ba88f92f5bc3742acbb9152de778e72bc454738dd3ac4bca99711922ae58c5d96a3521a4498b71922c661d7116a398d29d12e4d950cc3)))))))
(br 164
(br 188
(k 7 23 0xf10da9835a43c59b3266942f478b4e162bd8ff33c4c85fcdf9967580eb54d935d4d28ff36c3c4d12fa0f13445d47f9b63acbdb560f11531e2ba97b2f4469150bb2ea3d4b51155dc5d47a88d16a689a634a6c83fcbd92334a5e88d1e27283c52358c34ad58e50d11fe3c43c47a9a516a344855a55f0b134a364e0b3210f1e270c8f8ff31e6fd693424bccd)
(br 186
(k 6 12 0x31e60d53183704cb8d38b125e66499a623065fc979d63da4bc4bc5bb064cccc8c791f352d586ea4607d22a1346e86943c5b999324559861ed1764ccd2ad648ce89531a234e5eca98eb3564cc98923324ff)
(br 226
(k 7 17 0x5f48f86fcdab625eca199d342ab863ce0943306cfa7e4cca99b7157306cd85eca98cf1ba429ed19223a3d44296a30c67464a661ea1a4619a2b488f898aae38255d7b1565a4999431bad2850c7a8d11baab93f3065ec7f8d897b3066a4a1b6606896a364728dd724c193f67450da56ac4bc8e99d23e4c45ac7a9a634221c979ca294394c191d25e758e499d0f523ab48eb26647cd3b564fd93)
(br 180
(k 5 13 0x17d16a5ec998c31a225e668689a611a2145a9ca4fc6cce19b71a23256312323ac389f9230a958cff)
(k 8 19 0x2ae665313924bc6c91f31c43c759932fa4bd531a23d47284546656b25ec38df993266bf8bfb4a16b61c99b362623447a8dd3eeb9861cb19a1192afb061831a25ad87266bb86483bc3189f224998813347a8d91d634419a2a56b126262408c31a2389e224623eb18eb2663dcb99833325dc97aa650db10d58a716b7acf132631c3341ca6845797f55cbd98f744d499f07b8dd55cbdb92be93f0174be9c33c56b0472623952337e69c6e92f019223a46788dd25ed8b0e1532d6ab8eb26660c5acc1af6cdb3a1b16649f83d4d28dd19ad88c38993da66cd0b3a63d331a118e2ecbe8991ee8f86c47b9e2c18cd8d354cab0db1923ac9793f1a2364704989990fe6ac664b1ae61a2d28ab25e5dccd9231ab32e47c69c988ef24665cd2ad658d870b193f0d127e3bc851323645dad65cd7b6c41e25f4548c719738660c33453899152365c961c9f8cbb36b5953674ff)))))
(k 8 17 0xb78996acb998f2ea0c96c4ba8994fc6591f0b513e36c7c8991e65acb88c39ab2663dc729750e50e557d6f2e2a1aae0f1724db8db0f496a324248b110a0699ce5a8851b6e2ad21b62647cade6c40d339cb507896a324248b118e3e59d07896a4c9b110ac98b496f3da6c47cb1a10a192ce9b11327580c70b15e4d88d24297a1961f4589722945a9caa98d88f328661c728850788b54fce48855ccb791f1962ee6c4db99330e7241fd6f10a2d62153f2e2ab89785bc97932d88e554d99))))))
(br 198
(br 178
(br 224
(k 7 20 0x5ccb38de8f71a67f5450db1fe0cd1f2605396cc8595f02cc6d9ea3ad3923a6047c8b128a3440f531ec390f19e9c99a5acd354cba8a29aa2ce272354b396f54cba94566468c6a859c8798a3fc6c96b1aa345531cac486390f0cd1b6604eb1a221e738f70c796730c6896b34c7c8d50b9364bd)
(br 102
(k 7 16 0x15925e4dca995f62c8f8328a995f27e60459a727a8268f926e2c44898609f97b35559302b586c8eb15327e5bcb995f342f48c31f22c4c51a20ef1b63e461ab254c699871a2394cc8eb1b22723647ca8a0aa2346c8f922561)
(br 242
(k 7 18 0xeb4fcd198b2ce4c4a99632f63b2584bd16123a7c864cb59ab39a4c53f2a661c54cb5ade58c7a82bc98953564688ff06dade454eb2c676cc98f52348eb120ff1d69f95323a6acb598b6641b66ac538eb10a14e46ac258c7a91d36454d6917f3165847f9590d94fd39)
(k 8 22 0x9f8b996b0d330cb78758b59a6c38e554ca2847c4795334659ca2bfa0ef39636439c7f9af1865eab2474c505bcc9922629fd2ce18a59cbd28a47459c18a31c990d22253723ac49d628a4758b584564de86e4b921e598af9632ea4e5af1ca0d330e215531ca51531075953306ac9391ca2b239427ed7bb24548f97a47561072ac258c7a91d1fe514dc93109c90f25e628d5172584728d116f24663c6897a5ac7f91d54cb89a15cc3dc5d9732c2214728b08d0bd26e4c4a3a7c83ad3f11528a5648d1392c26e4a2ae66c8b79632a648c314d12be1b9564a2a3ebf827265cdb9153bc859b3564a9856487aa658c588d134c5c4979870d2214a29d63942c6ac97a47432665cdf8a1514d91bf2b24757b0852f65c4b08bb23a7c95f62dcd))))
(br 176
(br 196
(k 6 15 0x1cec08d54dc66cb391f2de58ceaa7e57ab20bd0b79ab2f45196369d3f3fc5a4c996327e4dcb7874c53953365712b232c2f4788b11ee3749f92f60450ca9ae627eb39793ac22ac396f1aa48d1d)
(br 110
(k 7 15 0xb88afab25bd4315915928661ace28634491ac66048e8b396318a57cb991d5ac16b564b88e7162a18b89591623e567058a865adb70d92d62ce9f8cb5bd9913f18a1963456323ab48b88b12ce39c2e24bd451ce7c8bd2d231450c7b97f2de59cd29631d657c919b22be5bc6290b1ce30d5962c1ce2545e986314ac91d54c34a57c539f23ad37)
(br 210
(k 6 13 0xd38f72de9f97d2f24e41592545288519a7c5cd5141b247c9cab27f8668292d2c08148c517d2f2605593ac50c668c38cb18a3fc728cd1f2af9237445e571)
(br 159
(k 7 19 0x858c527257c2de1ce364d18933ad5f30e6acbf91f0c736a1caf48cd5cc5bd6925e5387b9c71cd63c7c8af94319b15e42cd931e47d595ac1d6794d5abe47c9782bee69e53b269d592d2b59af604b183bccd17a50c334ac9635acaf8ac9ee5a4d10e998a794c98d130e5c45cc3647798ab585adb31de3346c8b48d92e2264df8ef5ccac8a32c635ec9b1659cff)
(br 104
(k 7 16 0x28a4dc7789a11d10aa18729631ee7f5455e454c9b98117a19a729750ef1ca2245e95e1672be42ca98ca698f75642b2a19451cd3ca54c6599a475990a98bb17a57c918cd50c7f9b20bd564a9b6a0e726464c8796f1ee335433141545e91d2a63cc6383cd433643fce51452be699811ee4a969)
(br 181
(k 6 17 0x3dc2feb99a63e4859931ca0d98f97344a90b1e2a28ff61cb489bab22864dc7bade58c2bc3dcef1ca179735452d257d81063d79734f596732c39caca3e1a731e5bc7bb9a30e5cc5d8cd50c7f9232be54cd9)
(br 195
(k 6 17 0x1ce16f63cec8cd3066ccbe8db2d20f4aa68aae639ceb0e51ee39c5bcc799942c7c8ef16f36650d715149c8ff073a86286314c197d1f24c9232a6b1937)
(br 74
(k 6 11 0xeb1fe514b48ed9a72463546cac61e650c758ef5bc34ca996721e58cb4b0228a286678a28f7364758e51a617a275531ce23a5148fb025a4a7)
(k 8 26 0x2be54c5647790b2de30d390e50c0a8a4e49195f3bc6c863d4542c5bcb18e707cb9e2444690b514a99860e7514af8af9eb23e42ca7195cd15909c9d62f2acabe32629ca9a1659c8fbfa0d91ca7595923a0e71cae697f30659c9195f3ca54c5e91d42c7793218f2fe4e4f298b3bc0f2bce9caa6af8f723ed986184bca995f2b232cc0af223c6c96723e6691d1aa2f5b515f21e33464c5bc991f2334604af8cd125590668996cc48c578c3565393141e718a2cc87bbe057c8d19a4daf230cd798b6ccacaa62ce29d4534c19a03f97d16e30d5f35e2745d97a2bcb99716ac7b9a73aca288a95913269c738758f330d670c314e48db723a09cb56474bd23e272474a292f1eeb9b3e28a5e4b391f64c5143ac7294563c8f9695bc264b78db0af1de47c73986b18ac97528a366515732e214ec98a28f75bcb192336543)))))))))
(br 184
(k 8 23 0x159392764cd9a535e71cb4850d590d58d31864cdc554c4c56b1632de694d965c35ee2858cbd9af47c7a9931e25bc9bab25141f264d6b175216b7b8e3343c46696327ed5829cda97b564d962c286a9ae62a608d1ba214bdb1650c668d931e69450daf5645bdb5354214d28c328a3d2764f68d5266da97559c28a459331ea50c6d8cd31e3645648f96b0f517a39c669532ee4cc8526e63dc50c710a364698618f11b2468cd1ea2de63cd2a8a6a8a28f52627147f8eb0e7ade3c4cc9d930c99acebc8c59431e6366b18f6b326bc5ecb19996d450d790f12f26997557cd88758f51f233c6d96f17323589)
(br 180
(k 8 23 0x6e4348e510ae2863db316f42c50cb790b334d78b98ff3ca6bd8726607a91ea18cd25e6ccb9b1617d5e4668d318e4c46796f13a61c5f4e71fecba7223e5d4c78a196765c0d365c658e730650d392ea59da95642de754ac87a9c938629d8b31e0cd31e3146da1e5bc3ace199f2dea1af29cabe38a65c4e85887592f1fe66a72143366764dc9c723e604715641fe0449d930cf5334c0a72afb6a58c10a5bc5d47f96f6a4daab22e64bc73a721975648e97336d3f1430e4b2e68cb78628b38ff3ca3d4bd356ec8d19d97f47299354c34c348e5112286ac8f109b3d24e9736d58914324632c50c5cb6a6a8a996718918a6e4c0997143215b53742ea3354318a6d4d1)
(br 188
(br 179
(k 6 15 0x1949d11a3c46aa8a36a11a54c4e99b28a63d59262a18364bea8628acb8d59812e6bd8acb12758a29232166d4f29ca28618f1eaa195636a235452ea6985c8a1ab23d4515d93ca314cd1452ea6895f)
(k 8 21 0x1b950c85b9a1a665cc7ad612f1feb9bb21a66acd51530528ff2f66c8d11ca54c6d88519a354b58f97656311f1450b18f76e4be9a733e33e3445e9a68fa864c4ea85d8d32fa54d331632163946c91f28ab78b58b5b4e2a6b785151f372315972fe668b18f518a2f58109910a34aec8a9878b12214e74dc5bc5797f2f62165eca1bb2c7ab21432fe65c7896f26e6255918f37a7643945d9892de508f91b23c45645885d85d9862b232b9aa29312748eaea32e42cc48c499b26e214184c79ea3fc4eaea14336c9797d3664dc50c5f8cb63c8583dcb79cf36473b2e10b32ee799a0eca1ec799734d734e41d6605d531e48c638918eb2fa69d430eb066ae61eac79db302878678cd2ee1325d4eb6ac39a3b25e8cd2fad596f22c5bcff066936764764678eb19a2c50f34c5d436cbb93a3925dcd30b733e5f4b7916a1a725ed5f))
(br 179
(k 7 16 0x36e5bcc9887885a5e54da93742641b90927b4c31a26eb524c57d36aa283cca99ea32c8f8788e50d29972f6dc8ff2466dda95ac286da8cb97b39e5bda930c354698c50af18a514a9b6a68865cd539e5bc4ccb79cf28ada93163d5909999b23e336eaab2c487c9a11d936a64c7c8b9362265b91a52e65f4a99b11f2f48859d321e514bd9532465f5596044fd5f)
(br 192
(k 6 14 0x1af2725aca994526eac857cb790b54d730bf90b5bc1d95157326e4ccacaa62b25fc9791f382af9b165c2be34c4e5b52a6bf98a28a315310b593f35e47d7f266c48a99232be69c26e688a15fd63)
(br 175
(k 7 15 0x588cb18e3d47f97f0ff30c3d4658d32862863fcc31164e86acba98f6a4e499935e50d7d1a72fa4e4da8668eb21e5f4d79836a42c6b593934e0692726fcf56a4da8e3b665f58b1c765c71d7b18b26ebf835265cdaac64e4e7a865fc2faa1a1e5ecb78d9aeac78b19a747d59)
(br 224
(k 5 11 0x16f1ee2e664cd30dd33214319e5ccd32162747fa72ba9890f11a64cc738911893ac7c8b993a2e4c5)
(br 196
(k 5 11 0x39c699432665dc759af1fea986a9933aa58cd49af2a60f55bca18b5b8e58d971372626bc8fafeac91d)
(k 8 24 0x355a926210b5ccf2a721ea6bc9997d2165147f89796f2fe2848f99928611e4cc4e999216515391fee6aea13f28a6a4dcad664ca9834ee69a919a9f839ae3a7e64cd49b737262826e66dc73729f9231ee778cda1634e4c4d49a61a74fc9baea19a42c5e91f34ab797d62c2d6794b794e344a289f9e56bc9bafe39a50cb59372dec785fd0b17a47cc79eb6d427273c9f99963cd389d24627e5f5a313f2726a4919153ae5f58b2febdab20dd2f669c374a98d12d6be88d6a4da8514d126e2f65149b95362c63c9f97518f27ed198b18f32662c8fa1631ecf96b50d5958c3569c898898b7a34a31e6e47b94573430dbd354918db9b919648cde9f31db47c7f97b0ec9aa47cba9232f6d499f262b59530d5372314a2b6a31e0f72d67a97562c9891f2a669d6f14526ebfab214334654c9b97b246acac616f54d770d531642cd79bf336216b786c9fe4e53f25e6c597)))))))))))
(br 190
(br 176
(br 210
(k 6 11 0x784729ab18b35e5d4c09395647f8a494361c26e4e48f8a395e3e9ee0a4b72b4959159604ba8c91ab61ceb0539d65dcc09693163e4dd)
(br 195
(k 6 12 0x47c4e55f0af326778af9432166e4d12d61ce366a48f72168e842c9ca86b18b1b063fc1c3524578e750ceb1832ae6cd37)
(br 192
(k 6 12 0x1692b23e49c8b527455db36743acba8e53a6af8d985c9532722cd5f0d79867596334c57c3ba77cd3366ab99315925e6cc7c949394b1a162be3ad67)
(br 201
(k 7 18 0xd99794743bcacac624660ca496b28e395370669de43ca989f1ab1ca58c8599e48c23ad5b1e60c674b8a8e2c651cf723e5a54314723e5c45a51d26e525750b19751eea185d97928658c9ca16bb8a18931de334658bd11d2b24dca3af2758ff)
(k 8 24 0x6acda9b92f219a2ec7b9b1474ac829cc19b3565751fe36a374b59770bb92f3bcb38c31ba33c6d90f2d669ddb0e57b4738a1a724dc2b2618b11ce5dc979e254d6306ac85aa63bcac9a716b50d631393526ccb395f29251d750aba862ae4e4df9793bc5250f2bebb9a62b25248e86696b1793366fcba92f2fe60ca496b316d99dedb8ac8f935622a36a5d55955cb182be50cc3565391433aa39c9790b1151a66dca3aae3c49caf21793725d5433626dc9c95f5dc5d4bb1fecf8a19b914330c8e8a196b2ee474a399a2ae6dcdc9492c64e4af91d157292474ef67c7fad226e5d415f5a4ba9d333aa49672c61ce2f4cf8b950dab1431de334b39b72c6c183bc7293917a57d7519f11e2ec2eccd36e51d6929c58c39466a864dcac9475e4eb)))))
(br 180
(br 110
(k 5 10 0x58cdc9c3392ce8e28dcb3a6a56717b2bec5838b0a1a51a550c2ec9997b34a75aea3941244e99a47d49)
(br 104
(k 5 9 0x10b0731ca7245d8cd0cd1ca2bc6ab3aa18152dcaea2f4bc8194448715ec729fe3342ea3547d32549)
(br 106
(k 8 19 0xcf1e63dc779532be698f51e20739432a6698f71f45e96a25419665c3d4c7aa657c618d243c9d0f52be3dc5a98e32450c8a8ef17213a6499712a09a3bc712bc5d8c18c18af2f6538c322a2ec30caf97b18e2ed671432f6c58ce9752ae6f4dab2e33a3dd855641547f8f535611d3dc7f8f50724b84e97613a4747f99223acc9870bb5d45a855c978b52d639db30f550cbb8baaf62ed931ca0cb13e23c918bb91d2a6ce92f32650dab3322d623c324408a765caf87aa86c384091d2d4cd5247947a89895935250c7296b255a5)
(br 114
(k 7 23 0x5644e8891972862ec979232f642c4e88914ece8db0bb9594e4653026684e4cb94354c14e9c89d57c978cea8e75851c9195f25e66b0a2541564bdfd081194c289d12a6d4c09723426e56b16b05a2c4328b95d45a85acaf9232f64bcba8b7524ac8e72a62d4ff)
(br 186
(k 7 18 0x6acac9632a661caf90f33e684ab91f34c2d65e8c930e55cdb06533c1626ccbd9bd3aa162f89a53d454cce94304e9ce2ecbd3ac3acc906796231cd2933153324ff5245dc979312aec5834c7b8eb1723247897b51d67037a5e8b11f2698db50cb38a49430d4a926f4bd172b58678cb19d0c2174e729c2f45c9592866ccbb91f19631c9ca6619d564af8cb1d63fcbb91d3240f534c788b91ee27463a623fc8e96a55d97)
(br 100
(k 4 8 0x7b865aa661c2544ea921ee30d591493ac24963)
(br 92
(k 5 13 0x34898979274d08cf19711e50c30e58c578fa274e731e55c6d97a2d42a6bc8cb15e614c795736a66981)
(br 90
(k 6 13 0x1ed3026e4bc84d30a1647782689d23aa48cd03923a3fcb18f567408115e738c73725e89d19a152335631e63fd3916315e614f9)
(k 8 19 0x6944e44e5332d62666e57708b57d3113931eac9a62de1431ea54d311ee5648b33c2a65244ea6233a272afab26187a89c9590f565cd290b2ee59c5655f34cc70a18638f912a9c9863dc7aac63fc61c3d48792f2de5dc538a49bd4e5972f66941632a6f28954e4c394757ca19d627250cce8f730e42c33a1c4549126187d36c57c248af97a3d459c29243c6396f30e62d3957c7a862c78a72cb90b54c22a674bd1de3dc7887d51c57c7aaae3264545d8b350c3fc7a99e474b10c595f06d8f133a63d790eb1b63fccb54cc0a7247ca38c38d32a64cc3ac9997713a6f5e315336661d9d5247a842d5328e564b79a52f6664b1b260ef34a2a4a49774cc1e69c8f55e4a38db1390ba224c594e1eacbaae0eb2ae9c8f508f13658c5d87a8712165bc8f92e1872be5c44e9122c4a984d0ba698ab1526184e9871565bc8fa662b234ccc8af23e53a865accd)))))))))
(br 177
(br 189
(k 6 21 0x70d5f1ce50c0b899919e2952f23ae699d1f25dcd4b5637259c529992726f4bb8738b92ee55da130c1864e91d2646ea8a4cc4ccc196730a515593020d4b563fcd099119a474bb99d514af9232166c4c19b53446756b)
(br 161
(k 7 18 0x1a135e61c17ac78c32f2ac9a634626c5291f1ea668454668af2163945dab23dcd51922f26bc7b9a72be68828a354c31a2ac9911526e86890f1ee454728b50e514a668dd2de2a4cf1592e26d8d18eb2debb8728f71ba18639c668dd344678738a91ca27475932978668eb1ba33cc796f1b91ce224758dd2bc3547c96a264cca3a2e26656b)
(br 76
(k 6 13 0xbc8f13166d41f44a9b530d5f07585dcd1b56698c71e5604da8f157d530e51aa57cb79392a6ac8454491f2684e498f1526ac5acac93aa291d)
(k 8 23 0xba824c678f7354ba9996cc2d65ccea91f0788b123e3eb66bc89d07c94239cd08f1674ba8bcb322946ea160bbaf25fd6b2ea1e23348f8dd30cd31791793921544d9712ea2944a9721c4b51120eab661d62bc6e8f16859d2a46cceeb621791ce5ac6c4ba9ab31e77b662f259cd38e72d661cc796f42c3c4669a12de254b597907c8fa5a95221647cdd6a45e46d9c91ba6648e8b597519a2d6474d89c919ad99de6886a8f11ca6746e8668a51a2375b364454c658af2de674a28ff1d63bc5b8779a633c55c699a719e42ce70cd0a328a54c7c8e533c548b714539c578d31725a8db07d36a77c9199d0b98cb3bcc88e7514a98a98a994534ebc9d334cc298b30c1a62c46698b42c7f8c34cd3912314a4cc55c5c8e71925d4a289514a2ead996f1aa2eaaf8a28f51923745e91f2be699862fea985b96f2ce34c14a6148f99a254c32f23862ecd5192374738db42c5146690b34559))))
(br 179
(br 172
(k 7 17 0x3dcd517a33c7591519a2ec2de6644e9aa858a196e57c39ca395336655c34a6dd575e4334739b730c5e9a62860bb1cea198647d7b1bd3721ce294b79bd30c6a9ba0999472decf9d58159d1028951f23246e9a6394cc9bd6041ee3945da865ecde8710af1ea3945c9a6334d1)
(k 8 21 0x12f51c8f83ac32a8ecc8e89bd3aa11d694b78b51ee2ecd530222a605c55c44c81f22dc85bfa7046387c8f36744a8c30ceaf261cdc8b51864c9aa17216e2a48e8f334abc9a21435bc5d8d493a604e510b1aa788344b79872a631c799526e87286ea861725b8a903ccc316a7c8b961ccd052915112fe8dd352335990f112a394ba9991ba75815343dfd3825c8af2ae28e3c454b3e5e4ce85d8a927467ca38d137451ceb0f31763ac738d11e2618cc8b91573e447cc30cb15e6fc8fb0e0af1f44496a669a60e716e42cd51a13526e8c31d61ce42cde9311aa788cc9ca19d23e2e5a13326685c9992ae264d13021aa264689bf2d6699915ed45))
(br 184
(k 8 20 0x604de97515e3dca28f10a9aea674a1ab20af8bb5648596b2aeba9b60c99811e25eab25c8a285bc7897aac8b916a3e45647c8b91ee5d59339218e2d4711bd12a57c3dc8e8f516aab8c76947944a8591ee3c47a8f92ecd51752662d4564ba8fa6486a4cf9c932650cce9a5564dd0d51ba54cc88d297b176714c0979564b595f33a6685ec37466a1639cc08c099f2ae99ab25ac3922a4c8aae4c54506a8bd5645d4e4abe2c4648dd16a334ce9932d6a182b23c4d51eaab8b533a4c499af23564cc9899d30243cbf8a298164cba95f54cd30a991f6a4e495761c6943dad198f19255d43115192734e48f119a1f217b3866bcaf9753267947d2deac96b2ae37464b4a6ab32286724354ba8f7285b1)
(br 110
(br 216
(k 4 6 0x1c13326443566990b2d647d53)
(br 175
(k 4 7 0x50c50cc31a2394668c397b142a48a9)
(br 183
(k 5 8 0xa187c8f755c8f830c5798f1e735e47d4565cbd86197f42d59)
(br 187
(k 6 13 0x28664cd58d523a3ac728ab99a42c674de8bab2e33a5d4509732fe47cc594355c6acdc9750e23547c99754c4bca998664545)
(k 8 19 0x1ab0d555c1b756497b2e42c36eac92f2a66191d1d60f915251557162474a985d91d344d30c30c31d6cb8bb1ce8aaea0d3176ba80a95d4e49b934235549352cb9475156b055d755241aa4dc638aaac854855c618aaaca663942aeac96b0a928ab991d34c758cd69450cd990b17f1a26e4859e15648e9a108a8d12163355925eb996b64c514ba8d513a4cc618cd1a643c8f85ac8791f524c8aae1424545d82a93a254688e09b935251c8aaea1c40b72745e8d150cd31ca37a33cc299aac817633c878c326c8584091f1ea344d31ca3355923a4dc97b1633675af62ae6948a9330cb94334aba91d0ab91534a355975148fad6c38618d10af1761646989b1a22055923a2b27a8950c22923263acc795322aa190b05d96b274d32f61b35648e92f2d63d4a29ab6a4bf8ef97f28a475575d466b322b22a4649ab38216e2ae54d7326e1c4508a93723e5751370e247d6b2f664581)))))
(br 172
(br 104
(k 7 22 0x57c85943294ce855112705751760a51123dd75132578a995f21650ce48bb3946a8ba8f1292de8ba95f1aacc83dca98e6972675752bec08a190b0bc90b37aab9a614a6d46a97939442c919471764dd7f2becf8da97933a154858ff64c30c858712be354a9ade044aea0fabc91f176308f126e57cb797a38a5147299937a294cd0515bd1e25242a9aa3266f4ee997382ba8a29ca2ea3558b0cb9c15d4c597a3357b)
(br 189
(k 8 22 0x5d5491322e63d47c87393936626c988f90bb26257cc32f46494534c34c514c33ac29250cc31fe3dccf079a866f4a499a11f50cd196f2ae28a50ca38a195738243c8a9ce1ea2f44e8f72ea3fcbb5cc524cd1151ee47c29c61b3e334d38a194923eab8d191f5d450c7b9a929247d4565cd508798f372ba8e709d1662fc579431f24cc61873a1e57cab9a629434cc91d60879865e95f36a9c86199e32e2bcc99573347bb160e48a51d653a8e4e4524cd614254f28af30a3ac354ff1361aa3e49cb1642cba8ba8a18af19a7047f97563c4e56f4cce5)
(br 183
(k 6 19 0x1aa3bc758992bee09af0bd30c8f93119a4e47b82bcd51861c57933a5fc4e44cc618bb15e514989393bcaf8cd0a713248c9c933395972a60cb97332c798c74cc618c919e36d0b)
(br 192
(k 6 15 0x4e8bd23e3d49b83dd9735e64c192264a13bc674a29331ce3e47a9391332f46689d34c5d4388a127285ae62727945d4c18cd272794c336aaf82e5732ea794e5)
(br 201
(k 7 15 0x1570d51463cd7319236c3cc638798c71aae0879b664e9de31e67c779471b63dcdf8eb0ab9331d643cceaf24d9a350c55cde8ce9435cccc99a2f26bd530f92725d430a714ce8f955d7934c62c2957915731eb984f8cf31c39c5d9495fd0b)
(br 102
(k 6 14 0x38adeaae2723957313957c57cab94911651d991393ac7149c8892660798812e44e89b30a6a93933230a4e4cc8f530d5734c3949c9b9674216284529bd55db7)
(br 175
(k 5 13 0x788e527267cda9851b33d45248a9391e26197931618e50ca48e543c5d44a8c93ac13930cc5aae5d4d3)
(k 8 21 0xa9a8e42c156455732a62a6699474cc4cca98f12866dcc31431ea09992e2ecd51e231cb912a29426cdb0f11462ec5d50b28636c9d17a0c59aa6744cd7525c6dcbb12a6981de50c7c93a2ec5c8953545e863cba92e37262c8f976254d330c39499272ab8ab8352705fd1ea999975d45cc729b737668ccd933316bc8db9b360c704d490f36e63c7a9970951791aa254449c134c9caae5eb4a29268cbf8d197f27417621e698c72fe55c788ef354728728991aa42cf693ab9b32063aae176a1899949286859aa0d29aa29463923272578ff1726d4e50eb13936cbc8c71c92926d4c29790e69733e23c4a4aea674bc8aa6a8b98db2865e4639ca2ec9d19b3725cc675792f432ea18bd17336a5e4c299d07c8bd292615bd24661aae14528e539315fc2866a8bd1e64a9a6cf8a49153164c49b94314326e54cc32662ecd28ab90b0859aa789150f10a730a67c5d9c12745e9a62eaf680e6698c71f5a55ccc9))))))))
(br 175
(k 8 18 0xbb28e1793d43d5995245bca9a723325d4979435dc344e51fe3321fe729c928ec081ce55c87939684c19c923a1aa714d391f1ea43c799576ac7285089c96647cff524a398b5ec34a6a8d10e2704548ef9b33327a8cd11f19f5acabaf62f64c5391315d4394e28cd2725d4cc9c9604d312f061b66254698668c30cd664ba8c71e71e72626656f2ea65aa69c81fde721e2f24c4459a135e50c4ab3ea48c89c917530d811495eceb09c8eb524524c09e939215334d391fe3ad97069939524759752ae47d7f15762c34c9895761587)
(br 188
(k 8 20 0x1bd5145142727ba8626c9990b0ce89b5147f9ca43c26217a4c5431ea7056f29226cde9d6a989c9c11aa694d58858bb3263c44d8a98e58043dca3953186ce93914a2645486d8f32722e4a18a92741949c99a1462fc878c71e63c47bb56a2850c5c9aa3e43889919a2a4d29bd0b99972ee778f71ce6f549474356694788af3545a9bd3d55706aad60bb2164e44ca8a4755706692f2a6694d514a2dcf51575bd9903347b9cd1cace9a13d2664e09c53266f4a99a551434a6a8711526f438a28c5499d21638265b266949c84e458b9a2a45c9e2a28354548db19ec99a51e20b110e33c619aa36c54a926f49c99a2f413230c51422664de8cd1e2344549eaab87255714540254cc7a923b67a48e99328e5accfb3a17e65d395ccd3)
(br 171
(k 8 24 0x35e7b8dc997342274e48a934cd29c11ce2ee6958737a1533560d78ef5ada112e47cd514a5d5491522926844c9e22ee1cad091f14a5d4d11723d25bca3afe21114a2a4a9ad66f45cd810de97b5ada109d36e3557565c5bc3945493a2e5395141735248f8b9072ae626d39152a29c137a2fe3241ca76d7b372a49c137a6d57711f26e1c137e54c9989ca86ce90b5dcbfb0e668bd9bd2724cc5ecdea3a705851bd0d59c11ca66a8a5acbab221392e65ad452eac5835577382254e697517539a42c9c96f266bf834aa3981514668a2b3e5bc8f9c95ccc2b321b35d44a8c989d50c724a1839cb5b2eba91e1de2bc29c638bb3422bcc293a6a865c999816bca19a50d78a71027889734a6a89961c23c658ef12e27c578a7334f5)
(br 169
(k 7 15 0xb798f36c3dce50f71eabb83dc7aadec985156f2d64c5871e639c354b597523a3447397342c3265148e9913161475147a9776ac99aea1ab43d731432fedf9a614526252423cc399d334a71863243946497f316356604a38c35ccd33ac5ac1323e4c89423547b8998a71e62a46189d18e3dc918ff26261d395bd97)
(k 8 23 0x1aa31c648ef1e22a43bc988cfb326f46791f0d49311de324bb89197a1ce4e99f11f2ed750d56646e59d3c57b04c91d16a47cd519e36c5eca291f3c4474a92667b8bd9451a104e8b138229450af67f976728ba8132354ff5ecbd23a0fa72b4a11d3dc99b0228a65c8f93137a2ee67d7543c684f48514878a917b029bd5ec3c4f787a9b9352bb90f33eba8f68648b13c48eb3223a28a2f48eafe43c61b4a3be7bc3d4ba9c9342cf8cf933342bbb0269847d9d0ceb026e4d4aea4744bc31c77b3a37a0b31e648c7f8f51a6705753924ccdeb9a78b2e18e3bc7a9313924747393360d871871a11623c4a18a91b6604490729c13322857b0ef1ea2053318e30a4cc68419dc9192ceb0e6a9bd3344cc33aba90b392475833423de77cd7b3243c19e3bce0a8e43cd99a63066848e9c96948f8ce98523ec38e51870e5354de99a51593))))))))))))
(br 110
(br 180
(k 7 17 0xcd19218e335dd16b6a42a642d9d18eba87a98119a6741ea6aa8e30d851a223a42caf9971a21a61744695f30cc091f19a1435d48f8cd23acc854d9d12a21450c469ea23a30d630a1aa6bb9aaa488592f3121d64fc7c92f192a18ce96321650cc31a21a660c9fad61924544898ab088a92f19a55c7b8af2c64fcb58af97b0999b918666ca990b326ce97b5d43dc859892f6c28d1564de91d62c3446393f2b23d56f)
(br 176
(br 197
(k 7 22 0x5647b9d64fcb582e6d594750c628d12d635661b6642c6ad0f09190b364b5b0e58c23a27c7ba8e315570a3a866cc628d12465ac8eb262ee30cab9533e42ae3dcf919119e48cd90c32d648c6393f17a4750b5bc10a668c713f18a758c357c1a2a29751456ac42cbb95f246b78eb69475457c978af1b25ad1534a5649f9d32a6c489f9631866947599211d50c7c9590d123a30c85aea58d83)
(br 181
(k 5 11 0x1b2604629a64fcaf9430919432bc42c514bb2b24fcc495f364514cb18ab78c38a4b026646296732651d83)
(br 196
(k 7 16 0x16321e275ab1ca4fcac8689770c52b2b196727e8a88a92e23a3ac9796727e5659f12f2cec1830c758e74545293f61c1a23dc7289d50c5293f2b2b799313725e59cbb93f1a2d286bcac8d91a2a493f0cea923147ca3a59d81)
(k 8 22 0x4bca4986474638bb1ca4fc14ea291d18e29229c6891d18e35b3a06190f5148e8f94bc9195332623aa385384bca71860c358c7590f2ec91b56ba8669a328e564ba99319221e61ae21151eeab8c92ea58c7caee0f73ac9191d60c16e2f4619f214e344a39772466c8c95bc514bb93f11d246db99319258c2bc588a5156204649712466689188e9f266464adec3a8629264c7c90b13f50c50ca498615e364918c314550c8591d344d312f27e27e3a6565752e260c30c9f8a51a2b78758e71ca525771771cec38669492ee4fcd350d5f0d9372324ac85c48e9872ee4bc63a161876acb78d11ce60caca8661ace22a1235d466915122a18d49471023ac8a89129cc505149fa863143ac6290248c33461a5e3e5730c515930d710b88c50c72ae6e47c986345ab246c397f14318a48c50c1f446ab23ac408a5122e69ad5bc5145d4c359c3446c92314a3e5811ad1a26e4d4aee325a5))))
(br 194
(k 7 19 0x5ac668eb03ad376746a90b2848f8af8d32160d5284afaf6618758af96b13a394a123ec4815715ece98a9b8d31631ea6a90b2be14ecf8314af8de87158c879b733e9b9860f6b3ac0b4e216355931330aa3d48a8c35ec3244a8c31ea205991991566f4d393f1cf36a25cb9a6e64d891d324669ca38b1b2655c4cc8a8cd5ec61b16ac96f)
(br 184
(k 7 16 0x17523e2946688936216f286334c08a561c8faa62ae29c3e84743eace58cbd9756a56b0f69813b2724de9b118e388c0aea618a98c364439a578d31766a81f4bb17e31c5d4a70e216327e55cc08a7734da9360c0aea539d61451a6734bdad618e4dca71b550caf1a52867a8302ba9c918ee685d4b9a8a4cc639b2618734d498b7143e91537a6687a96f3da30cc0b3aac989)
(br 200
(k 5 10 0xc7342274c31a22a40a22944d91d14242c5b9b2c08d5)
(br 192
(k 8 22 0x18716e42ca28a10538b751c7c9a5216bf85f97f28e4cc0a9162688c35149994934c5b93f5cc2b26990b0525595d48eb3217f34a3e5af32643d452a60f534c5b8c951d6b0d7aea1c4dc8f9216695772de2b23e53715723e2a65ccb791533aacb122ae6646acb9a8a28a70c878d334a6248f9592ae5bcb9a2a33a55de51576c57b10b1b12926998933e43c9f9331534dc5b818e30c999832dc6990b1f2acaea13334e254c792313a42ca9ab2b786754526ebd97765c62499899b2e2d648d7b2162e642c9198f30c8f86745098f10a8e91f61c2a66246891f3726bc47ccc96f30c7c90b5d55958c47c6687b4a11628e877c8f9b35d55957c1a12b2b59b911d2d66197b34aa2ace0758af65c4dcee9992de0eb186fa8d9366e699d5cc7c97f5d4c5)
(br 196
(k 7 15 0x1863ea77cbbaae35a57d8727e5edab0a127e4dcbf99f36e5d4bbb2e674b58c395314323ab597b07f47a9991f56b2865dc75b266758302a6cb9ab4559d11550d6323e33e64ce39732be0d27b43f86cd8b286354bb65c62c9fade06a8ab2bc6ca865bc9fa2a67559)
(br 172
(br 183
(k 6 12 0x4557b216216da8bd90b734ce85acb71d642c29c5798f4fc91b2e2ea2dc469a52d6619530cd87f65ca2a6e0f92a642d7519a6295f)
(br 189
(k 7 13 0x9f98f2fe2fe47cd294ea28508af2c628a36eb197f38224666c9989734acb8ab5d48a9aa0e71a6cb9630a299366ce0aea42cd1042c8aae6ba863d4318aab96721e334af9860d545455cf193f65c6948aa66344514c30ba9635150b24657d8b)
(br 175
(k 4 10 0x3ac1769b9471a63ac8a8c323e50d75)
(k 8 23 0x2a69999734e30c688891472acd321651412358c9f9a565cc99472841a26e4bb09195e35e66d4533234ac78d335455857a8e64ca9a8628639c7594721623e3dc758cd16e51d9d2ea454a988598e4cc18645469a663dc7c90b18e54ca2b32043caf50c858d334ed28186a297533e55d431a642cbb145674d5061a8a664999150bb36a6aac618e2fc6ab26b985d831e51caf285991d630c54d432161a9525970a99d936aa1a2ac18b19e538229ca385148f93f29c234d134c85afe1423ac6194519a073b826957565d3706c8f90a72867584dca193a364cc8ab352619935d46698a0cd3528a84ccd518ab999d0bb2a63e49187b9231f26290b18628a54d575d4694a1899ae6334df9d61533dcd392343c3d4b999d19b21630ca991521e5157534c4dc85afe0af2864ccdb93f65cc19532164dc91ac62ea51c7a9371375cd9362c1aa1aa664c30851ee2dcd4ad6b997f16b45567))))
(k 7 16 0x1ab16b25e32c578c716ecb9a53a217658870cd53a254c5490f32665cb1a863ac286b595312f3ac6a86a94358cbd923097976bb90b30c8f854ca194e3444b8b58b58f92c6d4853b565d8b59ab1470a75ec75b525482ec698d933243c7cad629da10a53825ac7c8a723e525930d091f0af13e43c8f96e26cab8d32165d95330c59c7997338236c8e9472a62d6286ce9c128ed0adea295f)))))))))
(br 104
(br 172
(k 8 20 0x13f14654c7b8d32ae5a4a38f503fb662ac4a8d910a186365810d96dc1aa4bb7a186ce9932de3fc5d8f52f44fc664a4ac207f3362e45196e3bcbd9691a6664f31ca2c25ecab0852c69b8c51ea6f4cd16316f1796dc8f9864fc7b81b65aca38cb15e2ac5b9a6b0885286664b197b1ca66a8a0a19724dca98e6922624579ee57c788c514931630ca19612a66c86744896f26e7b8f10d23cca306ca3e1863fc9110a2249b9612ec1ea5599d0f15841e2ce8652a62e49734d75)
(br 180
(k 5 13 0x788ef15ece8d55245495f58c4298907f8f31a65e8ab8629ed674cd31262d6519d0f52c4d098919231575)
(br 188
(br 206
(k 8 20 0x37a214469d55241a4548798e531e54cb5a860b5b66bf98f2ce2d4d30a1ad636c7fb3e1b758ccf8f125e54c67cb19d53525acde9c92a6b999b65d4506985499a39545604474778c510a2a5750cd33e525471ee1ee43cc8863ccfa8ab99231651e65aca49473fd7b12310a23a3bc7f9472d61ca36c7bb2e5ed455bc1e22f46390b08e9471a6a2b2e31477b5e5eca186cc7645a8f737a7259709936ca197b514b1ae62d6c49912461db5156516113e50c4c8f732248cb2aeeab8f5)
(k 8 25 0x514a488e8c56647a8514ef17a3d50f28e0ef286a28bd1aa2a648cd098f19a16a1aa585f5342335990f50b53bc669232bd1d55c14764c5d8a9234a99ab0a48e22a4cd2ce1611c44cb020e2069514638b90b55851d55c628a28c550c43ccf8fa3d4d335a2be474788b28ff2ce1f4b58f12bccc8474669672bee285d0fa6987fb5abd8a49ca3dc2a634ab091d5147b8f55bc19a58557152724a481f4d08d516a73816b1a5613bccb97b2ca54c7f8a93354515f15239c668bd1ee3d54358c1aa329b5152294628f50fa335bd0f513728e57d610b71fea48850589b935a3bc7d1ea8e8a95d43d4789930f5594b796122a1520f31a63d4248c7524a1b7a694e497547589))
(br 186
(k 6 15 0x39a6747f8d91866b450c1af126788b534c5b88926e2c4f51fe42d490bb3726b4ce9532c6b08d486a4779a11f5fd1ea704ce8c93122a51d)
(br 196
(k 8 20 0x30eaf9ed2d65ec50cdb96b5dc5ad9337aa4839d1d1a636c72839cbd34ab09bd0474c3b5ed290f19d5ec6fc59b320b0a3ad79d32f6c991f1caa4aca26e5846a8cf1121643543488924469850caf8fa584991525bc1a62d45488f524c596739c628d9454152c39372be47c6990f0c18892c2235873727b4879de3d44746c9bd33a5853f2861bd22a5d8d31aa2a49b90f36c7b8f11cab1831c9b96b0db176324d9ac28e8798a324636c30c578f32f5651653169faae33a4547296f286a98a5)
(br 161
(k 6 18 0xa297755cb598315761cef1b23cc5e8e70bba3a3648f9452d6698b5a1e22a6ac8585d96e48cc18349230a26690f1ca3643e8e717a5785ac6c8db3353f1732ae47cce8bd2923646d8e758c648f7)
(br 177
(k 8 23 0x42d9d26e2cc8f8bd524b798b042d6516647d493165856b061d1d16e0d547448c61a163c59d16647d4960c02ec468a93bd1d18643c78b3a2cc8fa92bb92f2a614915761c3e90b36662c0e59d14a4bcef1e2364a98c51526685491d2a6c881aab28a56bccc9c9152645450ab8ef216c398b2ce1a1302644669b931631d652c2bf86747791f515730b0b3a324c88a4b9e314859535dc42c78a466985dca9a3a2148f8dc9af21e0f52dc6d8d32a66694526e5cc35460ca99d96748fb0e1ce364d59771b63dc7a8a28c734cb30ce9af28a5dd493aa2e49b8a2b7a6dcc58754d891f524abb0e5bda11dd3dac88c9302b2b2e1872e63548a836e63d9d1aac3a8a55c9b8c5316605652ce6457b1b13ca6b44291f1491de2347a83d4b318a47db11aab2abe14536a7796f18a42da9)
(br 179
(k 6 11 0x1ee06c91d1927f8d35953f1913025854507984d18a6f48e8f133464b320d951cf519d22a474d290b2be54da9)
(br 175
(k 7 18 0x55c9f827e8e9776646490f183524d6aca03351d524b0a7e35e70466b32c08264d88d5594789ad5ec1ea47ccd22a47422a598c53169fb0e064987584c79a33522e40ef605615cc584c3b225fcc59532f68e88f97b5dc789a61cd594ab8cb0d2294e5)
(br 189
(k 6 16 0x1de39c798d93fc19a9fa8a3d42461c48f9fe23ea288eb4a1fe11d734dc8ff51ca286cc918f5525875fc34c6a9495cda111f37a6b46ab32372ab87ba6e3141323dc6aa8e6f4a299962c16f6745951f5fc9b8c53225cd81)
(br 183
(k 5 11 0x664e08c51ea3dd472a611d1fe674648f751c9fac2514e48858c533a325a9)
(br 187
(k 7 14 0x11d1ee65c19a2e48f99f34ab08f51e23dd470778db1e62246c8a93348e8704e49975acd31eea28ce8e78b0b3aa48f717a31485b0e1971eec0aa623a30c0c25845da3a30c7a9491e26990b0cca3a694de99a23a3c47b95231557)
(br 193
(k 5 16 0x19a9f96133264cceaca19a2d63c59d3bc5489fa1647d492a651c878f7)
(k 8 21 0x474a992f1fe1a32163dd4907fa3a1a66e56126e3dd4738247d6b08eaae2a6794b323e3156532e0cd37a4746a9b16943d4798bd19a584d31523bc2cc788a515247c6d9531ea878f70871ea31c6a91f1fe584548ef216705931531863d46690b152ce8b09a92a643c5498a21631491b3e1450ef2a6b0a3a6f47aaaeb988e8ce86691d19334c7799d3829f93718ab28ce8f711d2e67f4de9cd1ee1a63dcb333a70462aca47d6b0ceacaab87a8c53525847faa642c0f5372b591f03fd6b23ea4957684a9981594d4b2ec3834c77ae655ca990b03353f21e55d655ac54b2229251c728f732e58454d0b1523bc0469912a6794e0a3a3d4995946b4da8454578b36bd1d584d30ff0ff26eb298a0aba3a3547f8f5594d4b3a28e3dcc387a83987f1ca31cb71ee2bcd49662923dce499f1eace85953f30e858cc98a65c8f8cb9feb5afe28e6acb98698d5216c88f68d56645147fb2633a264d28ff145474a990b5858b))))))))))))))
(br 162
(br 97
(br 74
(k 6 18 0x1766997b1fe42cd91de2c45486849789b2ee5acbd90b3646a8bb03a2ce39c50849154a482a9d60ba548b12742d62a4a99432e21c4d31aa3ad1d)
(br 172
(k 8 20 0x2687d3bc8599b28621650c8fb1613735e7790b286c7850d7967c5bca18e18b758d730712c21348f922604d28508eb2a65acb1b3216121e489a617329262de7342764b18a55ec68426e23d393bc8f91a1d66645ccb5ac618e2ae68d0b16e5aca18f3112578b08a162c5cce296b65c08955d6127267cd323e38a285671392cebdbba37a62c364a190b1c91b219a6a8ff1765947391f5cc23eb99b93866dd8b58c234e483499a13a6c9430699cf5e4cb91f1ceb9b3e09b35e285572ce2ae2dc879531972ce274d33358107786a9a1274a9b2e0d09b9234284d53bc69c5089d1b25acb758d6f0de9c13426caeace8b9)
(br 181
(br 183
(k 6 14 0xcd0b2ac62ea6a8b916533cef0992ea799810f1152335570b29de2645c8f131c65c5f85fb36694bd9433643e465ce097b674d69960991726a8d908d11250c458a91dec58cb0cb65d870bb18e364db)
(k 8 22 0x5cd0b07894e79d0f055cd93348e89d2ca0f113a29c8799a778b72863cc7395e1e22e43b95708ab1e59cab8b11e2498122224b085d3bc3999f2f2668d91622e44e8449e25384996309313a67cd7967684a934c3e44890f16328667c87834ced9b721e50d792ca46975674cf0668a71fe798db1e22166798e07797542d570ef19a2c45c9a634e6f4738d31aa3e45c937286b18788a91b21cc4c889172d08664cd2ea2646c8b91aa5cd652ec2ec669570d558c4dda10d29b23543bc79999334c3aca09b1f255ccdb3a5d4cf0a197929c5d8cf26268c50d7734cb3af63b622c3e4788d387caca668cb1b25c5630f91aa59c7387c8b1674364cd1e20b11f2ce8cd32d571490b98db55c8788e9ce19a6f47896734d792e2cf8d28788cd2bcab8d32c6bd80d5524ef1b2669751e21f2765710778d9335b961d97))
(br 169
(k 7 14 0x23a66c2de294d921eba97116f1aa39c8f9b627230e5d4d39af2e259c971523c4668ce91f21e35661c9887d23ed98b9604d3049aae58c528db16339cb885c98759423e698c71e2295811870db19e2345c8b514a3c4a95bd970669d63c4ff)
(br 179
(k 6 13 0xf30d91aaa18758f119a2ec6ab2e1aa6f571043d9d4bd772ca0354d95942ea6052f2a4ff14abd86945289d09d334eb1972ee42d630eb1f225c8596f1e6bd86c98e2ec6a96e34c354b9)
(br 183
(k 6 14 0x18f17233a5ba5e474ab8d08669f219a284b09b25d45caca0bd9b22c565132274788a93fc5e4a18ff11d35a47d711731fe6445caca35abbac626e5cca185948f9121f25087c922264528b918e2a5872ea274db)
(k 8 24 0x28643c3bd1d19a2dc5291f0ef19a3c47f8a50bb14a31d615cc2dc738d921634c1f2b99791621c48f8d90d91f25a8669aa34c19a3547c9422644487f9621a65a91f17c216c39361b6c58ce99111f2166458763c5cac619a3cc739a53b64541ce5090b1a62c45caf2abaca1f21c46c88911a2a40d22c26647d734da8a9054b9a36c578a555c2dc579a666ae20cd1725c45299d55d811a92c21226046ab3aba83556332e4e8878778cf23eb18858d5028d6316a1c45b9de3cc588a11d623ed08af1633fc139356ce9b52f23e563302cb8d9334d2aca5c577031e2dceb1f2668cf1ce9b8d30b70d91f239c5d98f5947f48eae2b1832e644e2ae2c7aae294354b2971352ba89d01d69b8b31e6604cc8d934262c7c99ab29715dd7b)))))))
(br 76
(br 120
(k 5 11 0x32eabaf2146b19871622d439c8585888965cd89a62ce34cc99571d663d7b1673267f85ada13b24c4a9)
(br 172
(k 5 9 0x15e2243ada10eb2de394511fe08b6bcec8db9732de3dcaf1fe6a86c885284134858b78ff3549d)
(br 106
(k 7 15 0x1ad2863dca391d5bcaf1fe1ee5c89b0db1eedb847cb78d91f2858ff286c99a50bd96f28e579db1fe2d654cd5957326262858d305d936bd8d389f2f632ca38d365c394ff2344bca996f1e140ac79993560af34c1a6d99972165dd6322a738f716b28e42c6986f5ec7fa3abc88784d9760bb26cb9b265bd65)
(br 109
(k 4 5 0x13632c7f9b20ff36450cc0b5a55c9d)
(br 101
(k 7 15 0xaf14a26c274b39ca2f24c4b39533e41caa38bf98707d2e661c7598123ec7aa621e5e45988795e4c56b0ce8935e4b09912e663c2748ea16b196734c3645a9676941ee3b2728f91621d65bc58aca46834c859472d66c8b11728e9ad65c394d08e73b264c589310d91ce395793220b71fe3ac3e889364738b12745acc38d31763fcc99151126444bcc99f28e9ad19d2d633a47d6558d7b)
(k 8 17 0x2f61672dc28cb29471ee3e4bf5e4b08b297b5aca987396b16b5ec549812ca0d29ed3ac5daca2f27b5672d60428a328e6e4bbb3a25c7d2ccb717e8e88e87594e2ae6b4bf2740de4d9530b58852ce62c39aca5e45e5632ee55d1d13a2950b0524dc9993222bcbcaca50d1d13a59cf305a85a8f32ae42c5f9b28e855c5f9b2a382c26ca8e43c7c9a11572722a58f5dc2ee2a45890b475632ce05cb024e88d1791ad6048a8a9136c7aa61563dcab8b716516e3dd7321e07d3646c4989a12ce2e49d21ec08ce96534239429c5f8733659334a16334a64c5f98106a254d92a433a2bd1d4556b34c6b43fcd909b2ce27c798ff474c7))))))
(br 181
(br 203
(k 8 19 0x4dc67b6e0508e72dc549763dc36e6c8f719e33465b5e2ea87ac62c668c26eb195319ece8b199a3dd5706a5af1e25c5632e62e6724a4aae2c6dcb621ee334599bd6943bc8e8cd3463dc39cd697158c39c334cb43d9f0879761db58ca995733685858cd1af26588798f3bd6f16306dd6334aa48b92ca364b996e54c5cc6c9fe2a4788778a91b243ccf31c394b984d9633727b8668bb1ee2944d8e52ea878c734a2de539b60e776c7296f1e21f2b29710d0aca668639b60cea9242c5c8d9335b961c0af39c668e51eea18eb9d33721ca6e4b32ae39d631b92e250d875ec5ccdc8b190f2a48a8f11c914e66cb999a22a5c4ac8858db2ee21d733723c4b38a38b51de36ccd67c2926e4b29573344ab4a0739a3354548b73725dc4ab4a5d57b0a91e2334695b961cd3)
(br 189
(k 7 19 0x7baca4c4bc86758734a262e0afe30e17619a1bc859c733e5dcaf1e23dc216578bb1ce658cf5243c47ba2a5982ecab90b14229cef1561763fcd519b28e5bc538ff3646f4cd9961a52ec538f32ea67b261aa11a5dccf1522dc2ec2d5d33723dcbb96633ac390b58c5e4c39632dea1833ab28ef2ea6a54919e67cbc98f2ee1e61567b8bb13133d7f2c651cd30cd33a55cbb9a530e50c2f2ceb722ec34a6e4cd34d67)
(br 210
(k 6 18 0x1222d41422d4b9286778db02857955cb2a3a16727e244cc9493542fe5245db42284b89a32e66a4a38d902346cb964bcf90a23c4a4ac228e5bcdc9497f46649f9433425fcc38d31420d93e561854cd1f4de895)
(br 183
(k 6 9 0x157334c99c33cc594639b10b52ae31d9b18b61c6da161b23e43643dcdb61ce49b92f2a18c39ad19b2ea584989ad42ccb)
(br 161
(k 5 10 0x4545cc428d933a6dccd23a58c5d4d899911667ca498714e6e5a1)
(br 208
(k 7 18 0x1525dd9d11d2ae3e4668b90cd1ce59cf10698b3112ce9ca33a334d917f0f92ce5255732c604ccb9a1a66387746c94923a6a97567c0f96ccd33dc3c4bab820cc9e15e4b89812cae69b111519a2359d22daf0675c12ea6984a99d42c39a6cc8aacac5b0e15e2a45d8788a967537)
(k 8 17 0x33ab9aae33a584b997537a564cc8b51992ea5849885d9b762db30f3366e09815940836bcd397f0e52ae39c6d97737a106d7bbab18668705af34ec0ae60bb126b996335e33d9f0f93cd790de99d1631e622dd31cabc86f4d8b5e61c51db359455ca398732c594c764c52433c5d97319629d5711d292664bc98e1deba866c334675795cd572bc55c658d527409785899a23c8e9065d8bf18e18e3c4a914a1d314a6f4bab6e3e44595ebcac61f258cccb0e858a38e98d54744e8d914e16728e564b288d0b9365b31128a8b991d06a8af5cc3bc2bcb11b2ceaf25d85a8bc915275811e231e4fc51c9f96566436c658f321651d9f042d9f21e65891292c08d78db58c1625390b16e3b6705dd332c385a88f1de36c62ca717936259ccf292ab84085c99d2162ad4716e2241723e4679e642cb517329cb19872bccd0cd1b31e22bcfc91a19a3c5472a4d30ef10b1626cd9323a51c95)))))))
(br 195
(br 90
(k 8 19 0xe733a2dc5cdab23e1b2524638cd19d11e0f3674478a152432c891a64c4b7594bb8a50c89a936ad985b8a532e42ccd5c433ab29432c22ca6a8b296123e659710a323e50cbd8ab2e2668c09571524e4d363c33664c15e79b1e2cccbacab7832e42c5f89519a3dc63a3a34db30bf1423dc978c737a2545796e2942e25799f216c7ace21631e4746688f5942e2334588a542c59ade65d630604b2b5ad999d0c09a65bcb39432c6c78a50d318e6684bdb32de58c728e733acbaa633a364558b332e24c739610f31ceb38e518e2a4585631aa54cff)
(k 7 15 0x13a3343cca30c0a3a14923e2acdb3344e9a62ea685430baaa65480a1172dc8b170498ae63ccb096e1b3234a197119a09b54cdb1961466387792f1aa5d49c9fe2e65bb2e17359450c5b94619a5797513a4bc63a1611d17211f1122c4e51b23e47599ab2af606c8d316250c788a96745c91a18e3fc594eb15e668a535a286a9aee0f318e2c47f83ac892dd652a62a56f))
(br 74
(k 6 14 0x6a9372f61372f6644a49aa0e8551521fe3ac3c4ac8cf28e5786c9531d6b78891391f25897b1524691d2e208f0ba364c88778f11f226c7fac2468a90d3474b5)
(br 78
(k 8 18 0x778e52ce584a196329255c9c99a2c65645b9491ce3fc58cab9471ee50c798cd26cd51591e62c6a18979432723dd972c228eb79571a128e3343297e31cd90d5156a9855cb996321e6a8d923e59c4545db1e67c67c779631725851d0b728e58ca48ab334d304d8bf6745282e91d14a6695207b97b26d9d1571b227c5d99a7c84bcaf16e64c7f8a18eb2a63fcc99b21b22fc659531a64e4e51525ec1b2b0b5a25e50c564ab99a6b47f9532ee2a454c8f8f325e858ce0cd50c8587f99d5659f0a999a1c46c97516e1966045d8a91f51d0bd94319a2dcd91122a4ba8d523a2e4d0b222b25ed3729c3e4a48890bc8c726c448ff54ca38a386a82c8812342e8555e4b09b20ff54ca38cb0bac082c4a4aa628e365613023e5ad1721b25bc7f8f33022dc7c8bb18e32c5c889474b5)
(br 172
(k 7 17 0x17326e1fe2bc1aa5bc5f8cb1e242d7327e4dca728417342d631d63943f2765970a4bb250b3a54c62ccd9dd2f65cc3899d3cc54ccda860ab0cf172b291f234d30b7b4a28e54c8f90f1fe2dcb7ae62e24fcb78e562c2ae5bc5b8855cc87b2e33e5bc7f8b733247d7f1cd2e6bd843c42ae64fcbd8cf23ea1829442ae669434ca18fa5793729ccd)
(br 169
(k 7 20 0x63c478931ee36c3dd7106d8f93348ea163b219318ca7072838a8e5ddad1f25a8bb97119a478db17311532270d7963cd31392e621e3ac69af2738b894a332474c98162538b51565247c99a69b0214731e24c879a658c528db1e2216739520474669525cc539d63e46a95718ed585bcbba163fc759ca16ab183ad7939c6d8f71711e216a29dab2c61915e4bb97363c6d83346d8f15e4a934c16a3e44f8db1fe66b02cb87586a9a642d75)
(br 179
(k 7 15 0xdc9d928642c588dc8b934a1ce216ce9aa8e858cc78ff2c250cb99473ac728f1334334d303cd9d23434cb88b1334789522940bb3e4528b95e423a738cb2ea23a3356319e29463a160a527e2ec478b890b2c6d49b216432c798a5176234b09125b8798af0b97a46f5712ee0a511a2dcf32247ba8623a1e65c4a3977364788c72a47282a4cd34cb5)
(br 177
(k 8 19 0x2edb316e6bc3350b1ce17b2ec758d511d39c499421ce2c45d8f12e25483652f2e22e2549fe1cd4bca508e9762bc6584bc778af17e32c69a3a47ce713707c8e642cc89374749308f1ce2e25842bd7932c8f87397e05d8fa33db318e5082ed792ea19a39c6c991594b899718e47c9b1732de23c639ee19a47d771ca5b833ab99915943da644e4a3ab8842c739733926451d1713226e4e499abbb1e1cd09a9794a09c8a52e2668e73bc3c43c4e75ec598789523541b2b2961352729fe5a8db)
(br 183
(k 7 16 0x1f23fc5958b2d45382f26699d51cc58ff5cc5d4c9aee36c1fe2d4c58cf1b6669477044bc3e472852aae5a8db42c51c8e8f725e5944682ae6a4b0b9a668fad282726e47fae6b2b2e2e63fc799a509c8d53348e96a1bf5e451d8132e2ecc78a555d7b0cd1b23c46d9522723e4758d91ca23a6bcb996e2946d88e97714a36c7b8e555d43)
(br 189
(k 7 18 0x1b24dc16a51c7b1563724fcb310b2722bccc8e51f23645e4f31d634d7334a668579371ee2c47c8d32926851d2ea1226847349b85d8ff1b26647cae62e6524d3334d50d9a6e0d31ee3fc7cb3a334799752725ab360f31e2394cd0d1bf63cca916234c334ba9390b8965364788f7454a48f96cc32ea39d742c51c8e832c5d88d6cd1532e524d514717938a50d1d6fc19aa39431e6cd8b893128662d8f1495dc27e3954729557)
(br 186
(k 5 11 0xf69b71626041b2354a199728e6a59d2d43ac699435e451cbb96518e4fc75b262e22e4a9)
(br 192
(k 6 14 0x2162ccc99370a521e4bc42d3f0b29decc8b32d451c7c99b22c28e7790b2ae3fd7319d1220915849c8db594d32e252414e36d472a40f9244a396a16e524a10ab99a588bb9712a51d)
(br 187
(k 7 15 0x6c92f286c984f8669b64e452aae23a6f45e4e88d93826c4ecb3a65ce49aa23a1ca2bc7b8a5584cb8ff67c55c9cb224dcd285990b1e650c7383dd8f14a31d570a51ee6c9930449c92f22a4cba8e2ae6945ccd288f64c5493963cd314716e3fc7c943394b5)
(br 197
(k 6 14 0x2e4548d908b2bc6646c8af7754728621625e42cc7aca55d731cd2cab88508e51b247c9b94336c1aa63c54a8e07b96a29c54a8e4bcc7ae650cb893f4743e4b298f152ce84fccd33a09f99a674b534d7f)
(k 8 21 0xd990b1a6346cb9a508131ec986c9b612637a6bd9332ea39430cb8a55e4a18f91b632e32e68da50e68ef1b634c9f9aaa18d89d96bccda3ab8828e74c8f9654fc858a3aae5a827e7794a2ac5b94e0b72863e4a73948780b32d4b92f22a5470a38f3734548f9286b89a63ac42c43d6563c1de4fce08a123eb28c721650cab9b625e1e62dca18bb10b2fc55daf0799de5793f25e6685f84d3642c2524978fa6a98f1571526da3a2864e4a390b06d9de7a4a38d3216b283bd472164bd932ae2a59d0674b0a7e5c4b70d918e5a8a93fc2863dc738cb21e31d2f1b642c6986d4d7a3aabb3eb985e4644b9aae584988f33bc474b085e5472e2669a611d1f45cd5765c19ae68694989791fe51d652c27782a557166cb83647cb5e334988c89496742ec5493933a1b22a5475e4d32d57f)))))))))))))))))
(br 172
(br 76
(k 8 18 0x34d732fe60cbc8eb2a616b584a997928ec089f8b92be4e56313f14e51c524a3b922dc6c86c8d21fd7b13f28e34c619e21e23dd6f1631150d34fc75973272d289b848972194da9ed604254988d921412a1a4d55ec1eaef9315bd6516127230c7a8db89718664c9c97a31439459c5b9611892462dcbf93732e3fdc358c5e4b397367c5e4e193737270485b263144e4124d985f21627242d9f5ccc59832fe4fcb58cd97359c4cce19731ee42c7296e3163fcb090b64c18e5b9231ee34cb39933aa42c5cc858f1364648e516732632cd558c9d6159d)
(br 97
(br 74
(k 5 11 0x2ecb490f14631c2eca48552c26998116721e584eb2de5e834c9c8d91aa2d66047396155cb496727585)
(br 184
(k 4 7 0x1a72c2668b92be2a6604789312c2ba915)
(br 85
(k 5 12 0x28d532ce4dc6390f17b26c454b3a8608d2f6274b99432a6c78a9ace2e49c9a62de234ef)
(br 155
(k 7 17 0x13a37a324eb1731391d64e9832c2784af89c96124657d6333455c16e604598c5335635940b765c9c93317aceaea16308b594ba866b064cc43ccf67432e60ccd172e49a528c0ef63c39cd38bd2ea3145bac61652ea778b706731462581386b580f43398a2dc5eae6ce86a92321e4e44f8cd172e49760df99f2ca669de57c19a4e8a52dc5c98e392cc84787114a5e433e508892ae584638e71a463cb717a314af0354ef17a594c4b3a7256f)
(br 169
(k 6 17 0x274649430deb66674b18c5175266699432e6724bd19a6fd5705cc998f12f57533258cc088a965172b4b1e59c154669631d660458c364638d331e6fdbd1d65a466a2acb96f)
(k 8 25 0x36e3c465c5247f96163c7895f2f40d365cb998f1de5857530a6f48595f0c5aeaa19392ca37ab5aae59c62c17ace9bd1122e5572be50d691752c22c2698cb973324c198f2be0af90f3645098e2e47fa7259d8117506a8ff26660d752f4b995f19a18518e2e5731fe9c85c97550c55c6fcc1a8643ca499d2d6b085e4399e26d4d391f2c2224a18b934cb3b3e39250c136ba9c92be1e29c8baa86349bd1fe0d51a6a18ff29266af615737a724532cecc87882f634cbd19a788ef55caf8d795f35431c85843caf9e26d49b67ccc8afb4e3fc449610d31fe284bd90b2be3bc7a82999d3558f0b099a648c495f2942f51f03346c8bd2c2b9b1e57c57ce485cd8f1fe48d9d62c528349bd2e5390bd1615d54358c2d6624b099d3aab18c49736f4d28684c19bf21e6cd852c20b9b1e43d9d2c25ecf12be6f53911f17a34d431673fc6cc7889d2865c8ab9bd23ecc91a0b1973382e78550bd5d4c4b3a7256f))))))
(br 194
(br 206
(k 8 16 0x62c9c8f32661230ef3346d8f34ddbd05958b55c7f83dc7f9655ad3f2ce51d6907a8f72723acef13f0cd2fe858d31d6e18e79672d64fce196962c7fb262ae266b88abae659cd38d38c74e4b4b3e1333da70c9bb2e3bc348d31e21de0ab4cd9b1a63e4cd216c0839c7c98a334386e98f71966a8cf9af196c1865dc33f63bc7cb1e3648587bb1637a3dab28918cf1ea4fc6696b70c11a70d9732659ce799f3fc366e19fb63cc587fa7227285916b184093913718a624cf98329d610b49473da2d24fc9b98119a2e961274c9)
(k 7 18 0x1c11e65ec8f9670d562cd3847d471c955c99869cd9a72b986aabe27e57ca389cb667758b29c3666aaf231669c6d834e3bc6db7a62db33556b1c334e5fc34999524354ab93928e69c4f973058cc9b666a93922c594b99792ae3543555f3161a4a74dc4fc7f8af23e28e4fc7c8f11ea26cc58c723e539792fe1aa3c48f8db18eb585e57b5249b9560a3af24e4a489f98b272538c523ed99575845842665e45397326e6a9816f571))
(br 206
(br 186
(k 8 18 0x3365949c9331f2c595e1aa3e4449ea4dcb083cdcd2cab79530e71ca2ec7a87398a7f83645d9020d9314429ed65ca18c90d2244eb13908b2724fd972a67886c85d96534e224a9ad64ccc08f1272584d30a139a5bdc113727e5a432ca38f181c29ca399266cee8e71f24e45d87586d8ef1ce3ac64b262ec9ca861ce3e43dc789421372eca38cb2c25bc638f12bc7f82c8db1927598a2661a46485bcdb8b21ee2bc879921925bca70d27b4d51391b632c878d51e21a4e707aa8639c9c9f2cb82ec7c9aa133354738492725788942c69ca391f2667ec5d9393da62cb08f11333022d63c4c0b9a7b5970788bb2057934c64c5858110a4e47896f0af2727b4759811e25bd971332c23c50b16b14e5ccff3649d)
(k 7 14 0x11a774c489fad21893fcb4957157335bd0ef292c98f69731b93665a4deb26458316dc9377b4da83b69b8731766d57f6f4b08c59732d651c9fad227e13f1aa778c573d6f0de9aa3ac6c8f518a3fcb793f1693345eb2653829cc99db2046c8cb90b1fe624db99358d79))
(br 102
(k 8 17 0xb7b9a1a6b08c53ba1d62ac2f25cdb50b93162fcab96f0b928e5ecb989b17e27c5b9de58dcd3553318b1bd2f64fd972e25bc55c6591f2de2bcdeb361e65b8a195718a5bd5316b15e524b799e2e2584a98c51d64f8798c52de558798e69aaa39162a69c86a8a98c71a65bcbd8ef4e4395610eb1caaf86a8df95f26c8f96e1a628c6395321e2bccf13926655c9f8d527cb88ab29c22c538a493716b3662ad6110a57869ccba7e5cca994934c759630b58ef1fe62ca38691f26aaf60e6b02664c59832e6b0bba27e4dccb9cd1372f2558696f42acdb8692ae7a86c88b3145cc9b8b9b2e5a4b798b4e565)
(br 222
(k 8 19 0x50cc7ace525af3365cc6bc9b98932e5cc5cd435d40d2cb9bb326326bf9b52a6624b48695752ca6d4c49432d21472f66a8f118eb984d931286624b4993266a99376cca703e8c513a8a869b262ec2446298e2860e5454d52e43c4918c71372ea524bd9563cc5b859c99bbe2acbb1a650caf1932c63be5ccc99535d46a9feb58a394316e43c7c8459aa2ae5d45d89d18a50c5d5970f1292bda620a39aa3e5c32bc0c5734639df5d4eb0a48d52a6ba9fe0739563c4a9aea1a53736a36a55cd39431572ea58d5326e2a63accf9931372a6ab9632f650ddf625790a70af5acd29492f2e48e29a51f135ebaae227211654cc99732f6d985d9815ac95)
(br 184
(k 5 10 0x1572864c5972d64cca98c587cb5254d6f0eaadef8981)
(br 74
(k 4 7 0x364604ab98b2de365a50eb1b229210ad98692bca7)
(br 228
(k 5 12 0xf726658c699732a660cc086aaf215e54c9fafe5ac124488c91b229589)
(br 177
(k 5 11 0x65d752861436bcafad64ccc4937272137624a18d527248c8a9651ee36ddf)
(br 192
(k 7 13 0x3e8ff1d64e45bcc19472e63fd971572de5fcb589c96f26eb9812464897122d98f954cc51a50ff2deba89ca2a26e4cc489d6c4851c9c93f1ce2ad15266bd8b08a72f23484fc9c9b35d55f0bc93370c639651f2266a993f16b2f65ccbf9564e4d3)
(br 183
(k 5 11 0xdb1ea5ec9f89f9330f115e31c5d8db2ac348f32be3addf)
(br 189
(k 7 16 0x179246a497f18a51ddf5d49c8ef9152ae6d4af8cb8f751c455431df36a34cbf9974fc4c47a9764ccd513928e48c99b4e24651c51c9fb4e50c1e65c8cf1ce8ab3e1a72caa387894e50ceb0454488852ada50d22862eccbae64e465c69a4657c51c518bb2be34ca199ec58af923156354ff)
(k 8 22 0xa98ab6cc3faea2ea62c6a99b55c3662ac738db1b23aca98348ab6dd7550c5d4b7055db31a72a699aea6dcd30c1aea58426676c679ed18e54c789a526e6d5b337e66d5762426eba82accbaead286ccb08f1286ba9b734d8f060cd994ebaabe2669c84e47c9531564fcc5aeabf823e63d331fe36c1a657d151723d47894734a18328ee18db1d62be3d4bb1e253b66baae61a76cca1873815e63cf7354a98e74544fc629e22866c8879c33be364788af93f6243d5651fe3e4bb5d45d4cb9b721e684af854c9195f5d4c593f266efaae31654cb09c315e27e5fcab34d6b1392e64dc7396b1d32c24e475a8613f2667b8ff196314a19d334e4e58909332e31d5f08b21e3e44cda72c228e559a618a18ac48eb1a64e4bf8b5abe0c51e22e4a71a62ad734559f))))))))))))))
(br 176
(br 117
(br 188
(k 7 14 0x12f21e5c419d2f4669c3314529732be19a57d376ccc48978a709d264b9830276c6cb6660d9f2caaf8b782c8991b629d9314a1a4ef0af1de57c3342b34c1020e4288495d4b888d6954715f33a2e46d84bc4f97aba91d11523a1b272cb19663bc57ca391d3145c8cd08eabe5dd9f5cc1b2755752c65285e91d172dc89c9752e66e4b892f63d43)
(k 8 21 0x62aca62c8e99d0458cd2c657c1632f4934e4b3b662c61f43bd9d12a2cce9a92618a98ef15323a62861c204cf9ad23a4e5e52eaaf9665c45948eafe1debb89fb161a667dd329c57c14e5fd654fcb883156525e6698b2ee59da515f37e3b25cc8a993594c58a993f2ca5a59d0c932658d1d35ac4853ade17a2c44f8b711a57c8e8b911d13a2bc6286491d15e5989517a2e4c311d17a4fc6b44697729439aaf96f23a4fccd2e2538698e58c323aba9cea18a199d0a48ef23a324ceb5243c5baea1752d23245791d50d9f2c621e67c4a9635dcb38778b912ab785255f2fe5dc5b8a199a64cb794e11d1862e4db8e73262d2b7a86c38b995f08eb0e5a5436258306685915f364b291d132628334a51a65a473a862de67c5c4cd14336e2dcb78db172335692ee74ca997f3065984a8c50c56b466b4a12a334b89810cb12a74d6926e366255a564c22c698b799a6dcd299362d47))
(br 127
(k 7 17 0x694458f33bcaf8c59670ef1ca36c599671ab2de59d85316668b79736746c86c9a9192264c54fc1fc4593f23e5bcbcac654c1926649c8991b29f95364c57cc596718a3bc8e81de314cd5953f2c647c29cdf9ab16b4fd9d2dec38395630ce97a9f95334a3c589)
(br 159
(k 2 3 0x5ac69989)
(br 192
(k 7 17 0x524778f11f254cd686987990b0fa3dc8f0ef25e628b30b32a64c8699872d2132629ce0bd51ca98db5e41e9192d7a92c48f92ce8e8778454d598f35a42c8e8f92ce47d536cc6cc8587d334c188e95723e59d891894bd630e71e2394324588cd2a63e4b392f085aa65acb398323eb1b662ae51cb58e5066a92314c912a3e4ef15725e1772d625549474728d96259d)
(br 177
(k 7 18 0x728d92924dc6d9392ae54d1530a48cb88474628bd19a364f18a3316979530978cd4757112f2a65c4c36ac06191ece8e71b68e8cb2165fc4a8b323e54d830ce8cb3bc7b8b323eb586749c9de47cb98f75bc2f4b8839c6da868e85dc9c97150c34d5330c50c9c92f1b23c4cd5e45a4978628d92865e85ad496144bc50c978c31b6d596b2f260cb7a3a39589)
(br 142
(k 8 18 0x39e5e48596504799a5e4658c551c19a518d32d47b9ab0bc99a34c5e5731b65947b9671f25d8b899d2f232467855d1506651550cef31257c858c71766a82f49b8f729c6190b18e6dade08b1572d42d4539ab2c46485a8b98c5334af1a67786745987d3dd491f2b48798af1a659c7c8db9652ee36cbb143292619ce0c8b1e57866465abe3cd572d251c524db90b28e738a38f72d269851d6f2ceb5b3e16539c6488f2ee54c918f318a1deb785dce79b351cb396f2a6b481ced59652deab96962439c8a8bb21650c50c919656643dcb98bd1e6b787397333a2d5695e41a6a398f2deb58db64c50c525d911e1de50c69b7e2beb290b35639c594a98b29ab264858db64c366a48c5216b5814e36c658c33bcd98e72bea494360c3bc51adec38538c33b22445a848b3a26e17264ce716a3dcbd0618653bcc919d3e575)
(k 6 15 0x1de3cc3e96b16642ce99832bd471cf08f2e652479b3aab80a73bcb9bba5ad4934ac38c98c59732d642d871562d642d9d35a5a4d29a654c5ac5d9930ef0bb80455d492f23146c93967543)))))))
(br 184
(k 8 19 0x891723e4314448f92d4c796b1e62de27e698eb50c085354b93122247c8f315205d4b939cb78f5112624699231b62a4bb50d5714328e23a4545d9b51ea2d47caae3fcb786a9733163fcc706f4bb50ca39b61862e4a397922a7597a1fe2345a47c9b52de31d576746043ac6db261a65bc715871b60f75a4d518a8aaa60a92ae998a71f22d4c913f0ef31c6c9471472bc11a26cab9934fc919761764748a9a61473fc478a399354c61cb7b1631c6c4b926e664eb0f715e6484fc7f8cb28e738c71473644fcd308d3541759917511a314d8972324b50b933216f1ea3146a9811f22e53154c648d930c4fca3855cc099316f4fcef1a662ca98f55a42bc3e464a7e4dc2be2cd3f2ee6d98b1a633a6c49b9d6538a9986664cd08e8cd3324dcce97736aab9635e565)
(br 180
(br 97
(k 8 26 0x2ca5dcaf8f117239c3fc7889516510b5ac998b5aae63cc380aab29febd8d0b861fe684a910f4bd9d38a0a22747896a33a57cc3a3a1e2648ab8d316b1330f177d9d2aec3977064b0a0af11a724bbad659460caf9772ca6d4f6b5e5e4ef58c4a8f535455c4a8f5665490f925e39c2ca738d51f2d9818b18a9c91f58cc39a64bc6a8f31311524bcc3ad63fc648f90d336cb7b2e21e455890559a62c45c8c91fe4548e94631c0d34c462b3a43cf115f2de61c5c98f1921922e45492632c4e497b2e1a62542a89898a2e464aca474389d618a27c2c6ce8cd1d6cb88fad624c64a66a98c58c52723aca99991562d6b78b925ea182d66ac5b90b32500a924cc7a9391f2314d087e497a922ec9c9891723147cb5a1432ee6247faa600faef9e231c998d53726948f9795ac8b21e54c859435242c4a1a623e4b3862553594524c596555caf97a47575)
(br 102
(k 8 26 0x538c52164cc072a924295f5acb385dcb58f50ca3bcc191f2465cd492be538c50eb10a36c2486284951c15f5e4dc97730661c72a929c8fa4ccff17935661c538c90ef0779735ec918cb30e57d853fc5ac3fc59a6636d632ee1f47a8658db28e14ef69932be2be07d1661c4bc88f51caf94edaaca59cd504bc548da9aaa483153f28e61d5f058d9d59499992778da84d1921f4b29a63e4b50c99731661f47a8c891e31475b3a57c9cade13912f23ebd8d328e57c64a927885e4c38b323e5cd6b1ea0d351c7a85a9870b50fa5983e9935e4788f5524d518a59d993161b63cc919631ea2465dc998bb90b2c6524b39aada96f14928e30e59cd56640db6f4afacac58f155c2727590b1ad58cb78ff0a39d63fc8f98b29c3c4b513923a4796b25e1e651c788a713914e324eb25e5bcc38ab9b628eb5b2e3145bcab91f18a998c597916665c8f8c52be7aaa606dac66a85b8af4e54315f36a615c5)
(br 117
(k 8 21 0x28e4e48e9492ca2de7f8c70d999333a6fc5b823ad9aea6757351c639871793224e55f0c5085274de91d60cc596f2ee624a194e18a2e5331ab2de0b963c6ccbaabe59cd32860d32f48e8bf15259c4755f286274c50d5abe5bcc715f2860e71fe2e4bd31661caf94311e2748e98a5385f8ff13e59d330c70d359457c3894318ad69bd0c547432d2f65c33a43c6993324d8954c18754ca48852f4729431722745b8728b913a61d6f07289d2f462abe6d8625ad38a50cc9)
(br 127
(k 7 19 0x266a493a4e4ef1392464bcbb872a8e5bca9b2e16e51c62b4a6241e213f5ac998e5675495ec19628c678db1922a54958c2d65e5492ea6245aa3a2ee0cb9c333e3bcbbb3a7247a91d366b5ac64fc6d8c91771ca10a3944bccea3a5cd7b354999761ce524648c719e54ca385d4bd1752722d49d18a1492ea4e4678a72cc658bb2c45d4a98b53247649c97523ec3835698a7ec49476b55f)
(br 177
(k 6 16 0x789572ca5c8c923a4fc858b705e89311aa999916e2665c91d316738a496b33c2f4e51b6034263cc399722d6b4754925e6a8788a99a631c6793f2be2dc8e8b91ca19d0e28e9aa5a943)
(br 214
(k 8 19 0x5ac5d53306a99f30ee19165cc58860cb98f72ea614d551c36a454d53122f49c97557c628d49893c23e818a3dd472be8a9b51cea18a399d1b93122d4589790bc9e2e18c5172675753d41ee64c42a8e31c5d89799d10a33ac3973326a4a3a1eab287a8f919231451c30e3d4d552462a3a594c4b322cab78314a18db6ccbb898b1217e63c7aa661e61e63d4c79492865ac999771722d4d51ce2d66db0e5bc63c3e90b26650d9318f2d64cca18b91ee64ce517543d53)
(br 222
(k 7 17 0x1b565cc79871b63547a90f54cbb8314c4aa6ba81029caa66d43c4f56745acba8db1aa59c7ca3a1913aa4e4bd2f2312a98b71f255cc289797547451ca99aae199916b2165dc8e833a9c91d1ce5acb3a624cc7890f54d8b062c6a86abda2e4f52f543)
(k 8 23 0x34c478a7386789ed21e2bcab9471124e4978804788c970d753120b11523246db864e4da88a9b551c4fc778648a716636c5536aa19892742f24bcd52ae6245891a59451c5494313a2f478ade62c1a6cb96f19662450c69b0e1a62fc65989274354428c99bf2f4b7acaa98b289318e193594da96713f62db315365cbd8b28490d22c4548d5266c48a98d550cf50f716a2f44283dded16a5ad3f1e62ec16e29cb99831665e51527e2f2d289705ac428f325ebd9872ae1549fb3a1c4b51ed2f255c7a8db30642cbb18739e6942d5732162ed935240db3dd471e6b78b78db15f10a5bcf509798731e6a8cf16a604548db2d67b85cc6daae5ac979872ee116b7b2e5d47caa60b98953226993f51c7b45d9a516a4fc4a85a9af0fa67491524e70c38f53543e5790a99eab996711514ec28dc98a62599034c6498f57c42caf8c516a3d4c988554d3162d1d))))))))
(br 188
(br 178
(br 204
(k 5 13 0x2ea0de96234c3fd531b69c8d50d696b1aa47cdeb661b63555358c1b69c9471aaab9a11f2474cd)
(br 201
(k 7 17 0x1391aa11d1ea4591f14e1317348eb0228e4c48ead609912e51c5597a29ce718112e29ccd10f35e31c669631475d4c50638e519ad7a166255303348e947302d7b6658cb98deaeed38d792f2f643c4bc878bb6f431c5a8bb3d451cc4a3a334b996362c11629c66aa631c14ea98c72c6628ef3125ecd28a99892ee58cb9b16758ff)
(br 171
(k 7 16 0x7aa72de8d9115474ce8c31aa24623a4b9816dcba8604af9892f4e50cbb9a675630b92ea26461836c5889947461ac6395370c493965cb59751ea58c5d830daf6f48e8455d51ce2ec6a97536e43c7c85a9ea4dc2ec699b73128eb66c586045c96a302624bd1b24e5b5057c812ee42c798db6bc2a63e451ac69b8ec9812bea381e62c5534e47c9a534ccd)
(k 8 18 0xff35ed59b50cd31221e3648b1862d5bd3aa3543fc4c47599d2dc6990b5d41ea3e48787c99ab191d07291514e43c6d9bf2f4668754879b53826fcbd19a4d9d6402604b189916a1721f4b11863343d4618d50e23344c9d523aa493134c26426466a724c4c5075a725ac7a915262c490b18933a1ca3ac62b6e2166690f22a34cc8887abe2463d46699d7848d54c1a63ac5baeaa38474759a53347b8e51731621a13353934a7f8990698f7262e69aa07f8f5734ce96e30c30c6c9d9383008d321e3ad7508519a47469d9d26e1ca364ff0cb36a3346c98b1a67598151d7b))))
(br 179
(k 3 3 0x28628631d1d)
(br 183
(k 6 13 0x36ca38c714723a32c6199d2d6ab8529ad0b718f19e31cd09ad16eefabe4bc7786b4c098f2165e99d048ddf2f45599d50cd0aea61539)
(br 171
(k 8 24 0x1722a632cc483cd533129c9bd2ee988de8f526e3123e4af87cb7a98aea3661fc638af8db17e30c5d87d16a2c47786a9433d4da8269a63861de9b87d64cdc86d937604de98934a17a1ee6245a9bd6fc3bc7ac0234c19e6990b1de36cbbb266386ab32a4a3a08d3c4454e49b93547287890b15e9c83c5311f2ba878b6a1891ca31485aa66d43d5bf0f564c7898e312234a99392463e4628c4a3a3953767450c4e8e50925ec699470af8b50fa674a39731b65dcef3aa694cc9aa16b28e36cef214788f51854e4cd)
(br 177
(k 8 20 0x7ab5a5c8e70d33026741a4918d989b35e42c699236acc099d15f36cbd0758d30d919a618db19633c7bb668aaa661465cbd98926e39c588ef0bd2be474458ba96e36c4c9ea057cba97a475533062fe63b665dcd08b726e36ceb01de23491b3a1c4afa1e7888e8691e2639990531b613a3491d1eaa982f53723e3d57530c7284e87598937a36c77a3a1de3d4a9aea13a6f4618cf1b67547795217a789fe0b7154ee9b908b15e2d4618f52e62649d3aa15f2fe8e9b711a285990458f5474bd0c31eaba88595f11a6b4f1048dc94759335454c6c8e53426144745ac728ba4e59d10a2a636c3e86d8c3372754cc9de364d51ea0d55acf133549)
(br 201
(k 6 14 0x4ccbf8a726e50c6d8625cd33a7a8ff04cc879e726c43b9a26e5fca19d642ccea925e91d07891d1b233c6d89899d23a63cd305e9895d47a88d23a6a97703c57518e5e9773949b99911d1ea394cd5256b)
(k 8 20 0x50ceb2010d53d47f9371890fe5cc9b99d2862465fcc794333a7a8ff10f10f13e1fc7892f3124dcbf9d63fc85a92a9835624ceb1fea99470c48c754c7c9476b55f20114757c9c98b15318a286af8a49312863145c9a63e43546d8af90f1723e4d33165e99d3d47f83126994354ceb27451d1d5d469442d532be2924e4af8cd36a17536a2bcbb97a334ce91d5ccd31533fc4e42e6d9aea6e45fc9c8d31e26b44e4ba866a1ea994757ceb6042945889d1ce364474789fe4dc6dcdc9a511d2dcd508046c97aba98610a43ccd08d13263cba8f134c1ca364779ab1863d475816e8eb926998927243c78a92af98b5ec57cd68cd21e35a9c8d511d1f2ba85d462aa651d732160c51f2ba89923a334474d534c6b41ea3ad4927247575132a18d08ab1324bcc291a0b59377142c49c8a510a66975524deaf60f11b2a49394cd99)))))))
(br 192
(br 179
(k 5 11 0x2de31c324ff31236a388b907fa8e54cc89b95ac39c99186b299d)
(br 177
(k 8 18 0x13a0c75251d1722a66145c89933a7f8c90ef0c91eaa48f13342e4668b734c0ef2be47cbbb420e71fe3c5af60c6990b2eaa4ad626e11d6c49c92330654cce857dcd23e19a39c7896acba92c3855d3715f2d635ec18a983d51d272639a365c6bc9c97312abb8cb9531a63c43d49c9a721e6387a8e726cf29772bec389c99719d32ebd8b593926c57d772cd490cba926e46295710b3c47c82d6ce9b32a63d54918a55c9d23aba92f23e6180cd3bcbd90b5acb9a929983468e8bb9972cd4918a794474daaca5fc5acc18ef2ee2dc2d669d872ee8eb3a47d89)
(br 178
(k 7 17 0x2d4638e534e5bc794e09ea364366172a393f29ceb0d93fc3ac7c8d94744fcc79b33b23fca391f15727e3fc6489f96a5adc133410a33424bb21fe9cb6a332272324cd6144e48e8cd1a63642465d498a3a1a666aae27e48c698b52aea38d59bb1f242c629d937a3348e8c91b23dc57c7957f23e69aa6cb8f490f2de3669b8a9b7a1fe3651d0f52725ac4fdcd23abfb121d97340c36bc12a9f8eb2a634dd3372f69754742a655c8533591)
(br 186
(k 7 20 0xc49ea0f5624ff17f31260c4cc878d3524b790b54ccb83e4d99532fe51dcd57c43c989a13723647c96f55c3d41ea4c478b0647c72b1217e4bc9996f23e2fe47cd317231485aa62feaf835a47d49624349b2684648a99f228ecb85bccc8f94c5570ff1314e5912746751d)
(k 8 29 0xcc9533066ac5a84748f93116636d9730a1d63cc538b53258721e16e43ca99a63c47286c80eb1cedf90f1763cc7894eaf90b1ded99a1272624918b705b94e6d8e508b1b664c878b734c4cc5a8d30b51b23e8af32457c778e518e624999feb986c8e71b63fc758af1331d654d871ca32643c5b9a6bb835a2f46d98ec389b8c73ac648bb0d917a698f121e4e415f474a91de42c5b92f21e34c9cae65dcc31536744747f86848fabe624ce9532166c8cf1853322645b9b630a3dce51472ae54cc784ccc72dcd311d1b233c624db153312698cc98326e624ceb823959321eb586156b3d26849c8729a13d23d49c93f57cd28bb97334248cc28f5272675970ab2e647c549a134c6744e4e098f2d6bb8fa3244299a1ea0e519eb58f12667f9370b59fe3d47899a16a4cc4c87d32443c989575cc698789d618f21eb597333234cd598619a47c9993f1ee324678d32ad7b)))))
(br 194
(br 178
(k 8 22 0x1313948e9d51ea5d91523415f4dc699866d46d4e88650c334e6d47f8c93bc698d8abec386c4c39aa33a2c4698921a65587103542e94e72a3ebd87a91f1b24099a15f2f6192b18f5334dc96aa4804923e5799a1ee658cf1d634d49192365471493162e5931ad5bc7c82e62add335e6746e481335390cd23a23a265b50ce9c11b69c99321657ca3ade09b8c7336ce8b94e46998633a474ec8c93dac5aae1d922a4dc991470d91922ad3f0a716ac396318664cab8f91574e44e46c5472aede91d335990d90d527eab8ea91547589)
(br 102
(k 8 19 0x59ad628e1c9354de851ca16cd6b0ab963355733bc8f813f674e991f30e7f8f50f34756b13314abb87a8d321e4fc8e9562d655cdf9865cd7b04d8b59deb18f52d4284598cb26622c6d4b538647c33a618db1ca3cc91aae69ca38e99b117708b1ca60ca38eb2ae9b9ed3ae70cd3b3abd93f30ecb8619870d222caba7212318660c7aaf665d2f0c39a76b4d0830d6323e0c32cc8faf60c3122e49a611f36a744649cd58cb52ae11655c9f8d324658c29d971022d5873555f)
(k 8 19 0x17716b28e6d4bba3aab855cda97748c274e98f71961b26e48eb7ab582ae3fccb93730c69b3a7247aa66123674b523eb18d38f52ae163354a39a737a8e8eb64c2666f5b316a47c36cdeb2e1aa324788a13564c45aaee4bd870d30b53542d46a9b21aa51c738ff19626ec38f70b59fe42c9f9ed28e6c9a72747581ee3cc779aa3642bcd35ac6f56312f2ae61a3abd8724daac60d51b2265c93b669d873120eb58ccf9cf0a91b21aa3ac9bb926257b0325311d6cbb0e3d51d57c1aa69d6b05dad67f8eb394176988911926bc7a8d91b755cb181326a8d911a8a9bd312b58d798764d99)))
(br 102
(br 200
(k 4 8 0xd55bc728d351ca98699632eeab8c3)
(br 171
(k 5 8 0x5384fcf516f5acb1b4266462c6aaee05bcdb62d392ce354c3)
(br 97
(k 7 17 0x5ac5ac6a89111a5b875abec38598248d56746645d90f5ac7a8ab5ec2be6ccd39772d643c579733bc7a8c38971ea2ccff1871d960cb998e3548fac6091354d312f18b34e3accc96761cb989c98a2e6246354b9a9259c8f9a65bd53)
(k 8 21 0x36648cb98b997731c6a8d95241aa9f94757c0b110232cef1b2a48ff61c4e4b91391e60bb524ef224524c91f254c0cb17661cef524859530a49de64ac61aa58c448711f2674c585cc79a726c46aaa66986a88eb326743545247a8ef17e9f83bc349231eaa495e0c523e4e573664648a49b23e57b05991f11e5dc4d99d1564dc674b7525872a62725ec5793f16e4dccea1e0a993f2922cd7f23e664b99ea5dcd309fafe292b9b26342664bbade18f1fe9c8b799951c5db162e62e60b71f4b311e64cc18d352432e9c88554c0d2428d32a6a39d6538d78c5b9a2ee76c8796307296e5ccbb0ef176694e08ab14e6d8b30d503bcaf27ebd8c729c29c2dcb31622ac8b0538ab3b6efb0e7f863847d3f3ccb990f1b158da732634a674d32a6a48f901ead79de5ec69a9259cc58c56656b))))
(br 177
(br 161
(k 4 9 0xcc86ad1d12e64cba9c9524c592f)
(br 200
(k 5 10 0x57cc78d335e6748597aa98af8e51722dc779ad23a0d318e7946a98957cb591f4fd65)
(k 8 21 0xb98afaa6664d08cb8362cb9332a65eb5e1ad23e3865ead67f8eb216a491d0a98ff1ea326ba8e522aa496f3162de4dc638b71fe57cda8d889b8e747472a923545c96a1723fc26e39d1d1ca3ac2d5391aa3fc8fa920f537a6d53955d870f6b5e132da9756656515316b26623ace88a92311a474b33563525dcda99d60c2ccd996b30633a3dcd92d47a91f52436c5a89918e3e46c9932de16a354ba8c72fe5cc6c9492de7a8eb0a4ad664cff11d2d6c5acac4865c2a6475bd272c39236741a63fc5d97a1a6758ef1aab286ccc4a460c19e2b59652a66247f97aba8ba8a93d443caf8afaca5dc5dd751fe6bc578eb16e31c5491d2cc34c5da3e33e2ccaf87a8eb4743bc9c97b2d657cd7977306292354bb9765bd6503ac738a91621ce3fc918db2f54923a54d9d5d53708a8f12ea7249c8bb93933e31cb335ea4ae60879af30e57cccaa6b29c9352c58d998b23e5bc8ea5e59cc3)))
(br 179
(k 6 13 0xf71ea176738eb47431c8a8bb23a324316a38996842d661ca98e74759113f15e3d5890bb34a7045789722a5dc54d9d34c624558c918e54cda8cf664674eb11d30d65)
(br 183
(k 7 17 0x3e47293f1fe51cc49571721de63c7c957474ce8c489d2163fc32e50ccf9ab13f3ac5d94e1d64bcc30ff6b55f4e416b36c7790e62cbb8af28e23a54cd908d16e51ce515328ed6831477b724e4a99971767f87f8f71e66748e9373162bd8908eaa66b4c304749b8e5316704d6abe51c5c94e30ceb0d966565)
(br 178
(br 204
(k 5 13 0xc99d91862c56b61cc197b0bb3262148a88a8c55ecc3ae662ca98c9aae1623e575)
(br 201
(k 6 14 0xc19752f66940bd39c639b111d42d532eebf8ceae63fc34e54ca73ac2a65acd28b59736f48ea92c48989b534aab855cd98eb1fe9c851c85aae5cc8eb426245d8a3ad66b58b)
(br 189
(k 7 13 0x16a3cc7a8b91472921f28e8c91463953708799d26e4747cb665dda70674598578972be53a92c187a897146474778c948c4fcf30a4976675733fc2d61fe3d4778c91aa5d8d321ea49860c90f316230cff1a6a49a71ad27e34d473ac6845a9750d526e30c7398955d8b)
(br 117
(k 7 16 0xda9376c4eaa921771a557c77a9234cc5846aa6538469862a64fc9b8db97f2e623c9f9a5316644eaa3a30cc91872a66286cca9937186ba97f30e454c5834cc336ade8b98c3a7e6d4c5a3a6758913f2e42be6dcc59531a63157511a26547)
(k 8 17 0x5ac508c534e292324629913fc34d1d14928e62c5244e47c8892d4b59ea2be314dc9fe1374fcd5953475750db34e3fc1f51d0ff2d6455971de2726d4d302d4d31b242c7397a11e5ac738d9b2e4bca4b6e45437e63cd98e734d0f1fea98d291531615327e69d3936a6448a98b1b2d687f8c5153454c5a3aafb0e0ce91d18a57d315fca396b2ea1ce3e48ea6e30eda8c39a5644bb86acaf9871765d4d2a6234a1aa365a128e5d4f50bd6458b55c4dc6a8d90d32be15f2d639ccb99134c87aa6c389b8d31311b63bcda9371ce9c9771b2ab9860c92be39c6197a36e8e84b9ea2bc475750da8bb2f41769ba3a23a36cf555c1914dd1d69455ca9ad60d9a6e4e55762c57cb58b99a519223a674c3ad61e6354b98a757d3f3fd89)))))
(br 186
(br 142
(k 5 8 0xb91522f65d8eb22a31c7c8c58b93321725491518e67557)
(br 78
(k 8 19 0x593da2a43c45d8a398716e43c999a6d68bd1b612f27e4ccc98b31de69cd51b21e25a9430408cb16235459889764a197a7a82ec4915236c6c878933324ff1dd25e624d98c98eea8e2d5af352cc88793318e26631c6a8cb1b65e8c49d313e19d1a6c394726e5fca73ac4ccff1ab30650c6d8739fe9c90b54c3e4a18b90d914e705390648d519647c7a8f929c50c6acb54e5ad57c31260cc897743c639331b630e7f8548bb92f23e5d9153321e2878788eb1fe43c8faa6a4831c7faa647ccbabe0e721eb595f4dcd09860db3b23125dce895f3425ea6266557)
(k 8 22 0x17b33e4bc7398314e2cc5f8a11963865d90f0d38720a132ee6b122d4d512332e69c999d931c744c4843d6b2ee51cf155c1a62c4f118e32c6d8d516631243c5b8c71975dcbb2861ee2cc6389791e43d5315321eab9ea18e2dc998a919239c6d8cb1331665cc659232ec2f64d8bf11e6c899aa67f8698658b3352284979833c44cc698c723e5d8bd8d34544dd0f0ff14236c478d32664548f99d28643d5316b1eaab8b595736e76c3c5155dcc35243c45dcd31963dc9998313326e7f90b4e4714c7937366306978ff2fe193366d78d314e5fc9786994330c87a92758648f91435ac61850d973569c88a8d51f250c5c9570b526e3fca18a9b56705397355f)))
(k 6 13 0x19d39a2ae65ce990f2beb59b134a19f65ce19dd6f469cafae66642be5e93333a7585fcb9abe5ac61c918c71a518e284ccad6c182f6d4b0634cccb6e30e55c9b96b5dc6cc6656b64d1d)))))))))))))))))))))
(vacT 202)))
(vacT 144)))
(vacT 131))
(vacT 130)))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

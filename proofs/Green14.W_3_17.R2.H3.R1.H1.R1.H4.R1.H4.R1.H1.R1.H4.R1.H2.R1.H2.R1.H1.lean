import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1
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
theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, true), (90, false)] (rootF 4) :=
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
(vacF 82)
(brp 78
(brp 90
(vacF 90)
(up (br 156
(br 154
(br 92
(k 7 16 0x7799155cae8309792a634cad88b10f17d34a5843a9ce3bcc31322daae91f19428eb986523e55c194a989534c134b9917286738ef246032221c4886a738ba88733e185232b2ce86530c45ab61a56f58528433a5b42910f2dabc8950c25740ca2848b986574e70a117e4ecae9de2655f099043c589ae618a739c8d)
(br 80
(k 8 18 0x13b23e5f4234a729a4cd5530213318d3325dc468d7565552262b24cdbd302f49530738f744c9d8cf93b57cc28e099938a4cd555e43bc1464cce71de2a89990f1de254691e23082a66a57343c738f70704e2c0a1243498d1b654ccc89538490aaa3c48faba30a794bc9530c39773ca3855523e6044a9862aa3845658d0e11e2a689522c44c78a2e2763c4779472a650c99b7a2e612a694909891deaa8f123eae9221ce3bcd49752f631c90863a661c22422549115723ca39a923e2eaaf98618632c4b87f16e4cc63895162298d31e21c13fa13b674665bd2f6f498654d591331e23bc638c217f08335c6d8a339c69a262ea21cc795319639c698f12b22fe25490abe2be48ca9ae606129a6f4ae9ce2551322d5b)
(br 70
(k 6 20 0xbb3625f4c2a4617c5f88b2264fca99472862ba31e8989995d0c25f9ce6b8cb1e20b117e699de1622fc6b95e15d2fa2b2674d999731660cd398f5b4c2a4650c18426656d7728654cb094744c575590bf5fc589ce2653b)
(br 190
(k 8 19 0x6f435673823cde91f79432abaa38c58f71b667c3dd5550c385571433bc30c4f99b16248ca18b08b31572aa709a9286738f709f1b62bcab17e3bd3b1e22c255466c7b8ab28639c58861911146538bf36c2ae5348f9792867098e3bc658f11471963bcab8bf34c578bb97929a51cb08bc9610c245ca3afe6bada17f3ae43ccf9553065d4d48bf1212fe2fcabada6189922e3c44ecba9772fe574e757c3bc55ca38b339c5f93324617e39c898d322ea68329435cc26634c4c9236ac5f95735d81)
(br 120
(k 3 4 0xbf30cd88cb)
(br 50
(k 8 20 0x162709471462ec558b745c7b9330e107ba66308cc86118938ab699134abc88b8951b62c4b0b626b836c54c4f9160a4ba95910e709962fc7781746591256477aba10f1ce7095d1123045f8ef29c44c9909993b36260d8d37a264c48738ef644dc9590e1322b68c48ef37aae8d20e70d251cac8bb35c50c998ab28e48cb98bf45cae8ef13229caf0e12f22fc779771b12665e4794dc9812b26f4cba26a9834c7790f3223dc5fadaab95d1791a6555610bf96138451a3e1de34c518a69792babf9570e715e3bc51aee47d5b0478a339cae8f71dea383dc9b11229c4a9472b62fc5b4692b25846955d0919c2478ef4ec634e48b12c25d4ac9811553222c43888f11232d6d0459c2558bf15339cae8708ac8e11ee6b8bf12a3bd3b57cc3)
(k 8 19 0xf65e4a69531b618654c6d89557ca18ab0b68b117e254c33bc89844c4d85d0c322e1d4950951061e8778e7136634293845f828c3492a0a53b03dc8f9226f4c30d082938473aba2ba3848f8f72f24589d88722e5cca191f2265383499b22e5f9b611706111e2cc0a4cc8611c44595b136254c33846993b1e90d267ca99b6265590e12b222643d3332c3847398918d34a794aeabe1ce54c1a6708e72b26191716e2657718f2ae6145b89922e22d610a699934a614a99c2b981744b9c24857935c4ec644bc887aee6b87b87381a9c243c291465987397e29c24c8b8c71c228c9f070c0a31a6744915256c698bf0f717e332f29c51c42c873912618564e132c30c57c9d8d714e738bf36c33e4cce76240b22fcc31964ecef5b555)))))))
(br 66
(k 5 11 0x21e5d42cd55074b0a5d4b3847a26554db18e32c778f1)
(br 83
(k 7 19 0x749371de1ce50c559c2aa83586bd612ba5b4a38872864fc5c8bf36c878ca06055333e51d7515518f2465fc95574555571ce4fce10a999f27e51ce12a4a18e907528655cb92841572fa6d8b310622c5b99f1ce708b915e0db3844d86393733e2dc73aaa3a49f96d15eae862caa89b2fa55c579c239c9188f30c284579550ca254bf58c146aa91a1c2658f1)
(br 76
(k 4 7 0xf12be4bc638cfa2e32d59)
(br 177
(k 7 18 0x6b8b317e2aa738554db2425082dcd2942638f10c299f1ae154e126e3a41d4bf1552b2738951e24582fc479422ba65c9b98323654cdc8c715e51c788d309b9c1372194e11a66c4956144dc67c738e118e59d5d5d42be5fcc715e15f384789225649095755428e7097d1ce32c5f8f14bcc3)
(br 174
(k 7 16 0x4b8611530c22bc4b8ab13e148aa83786a1b47c94226e45cbda0539a6948d05ecadaaa708f921e3c4554e711a8996d1992ce624650e15640db1a64fd8b384ac96d21e3e4788e91552b27385544a86534c748c72bc2aa5d4898e7384d49592da6bb0a1d23521b4ac9851757d4c4942234b9)
(br 97
(k 8 24 0x34c050b1a4895755436abe1852aa2bc699572a64bc559373845f90f1e21362cc5f99b39d5922605ed852aa708e756461d131376255b00d4e117e39d5558428c54c6d1a6137384cb98b15634c5f94d1532aa3c4beb0e68d132beba828ccf9ce68c4a8cb0ac92f0e227c5b2ce226369c21461b4ab90f11a34cb91e2328614638b348c979371ce2b659da33bc12a615230d321e89857d8712a55d5935c564b0831cbf8d317e50ab635c33e3bcd8a464bcbd97559cabb0208bacebe9a516616728e32aea55d6d)
(k 8 19 0x34c7c80c89f99f18e50cafaea17b56457c47aa64bc5ed8913eaa8899ce70834a624a695f5d45f8ca153565550d317e57c67c8d9890aaaaace6b807f25c9b04aaf6639c22ac5f8d715927e4bc4f9962f834c9b88f62ccf8a9895604d4959035162658ac97e2b22547c85f93f35c899424385087094d2f6328a9a8657c44cbd8508e7385551a415f34c5097f5547c92209bab262c2f6a19370a497aaa4fca38534aa9135d44a8ca5782b2ec8a3384624dc9224686b98d146484bd9135b45c834c384698f91ce624d71812bc5cace4fc9b86a4d09c267ca698932e51cbd9a55d45f4dc93f5b585))))))))
(br 194
(br 106
(br 112
(br 172
(k 6 14 0x18eb682ac748b31c4d294923437e66dc91d2124619a5284244878c329a31d670af88b33e30d231ce9e97304d8af1ee5088d1be34c9d8114bf8492f23c9a50a17d4c31669b89d8cc85e9d26748d1844dc6590f11e59cd1)
(br 155
(k 7 16 0xaa94d3362cc1e4a699b21c31c5b8c99732a62dca089f2be5590f44c1be30c37936b18a38bd1222ee2265b94738aaaaf61361e48993d31e27a5b9414ec2dc2ea4d8f30fe4f4aa8b767c2f262555342bd85b99b2448990f04f122504d162c0c5b42c497f382249a51f21744a8bd8c71a95dc879791e44ecb18df18e524a09a9244a10ab3163dc62cce9131ee4ec4892a13d31c489425ed81)
(br 170
(k 8 21 0xc224439c4d96e2cc54cab04591718635d4767c67c60cb387f6acaf82cc5b9a12ced88b38ab2d654c914f58b048ca99ae26c658b332ed89f91f928459d891532ce5b95f16b1066ac6996712a284184379671e45988798621e48c4f9530c230c6899666d475dc2347b8e92ee166899c165432a2f4705a148d630bb961504738ef04d9165b8d10f24f41425b8d71a27b8f31be27a43cc31131d21a4b34ec35e6949d9632ea7b4e289d94734a5eb121ce2cc579891562465e8ff9a5196a383cd672262dc74a76d88f48af9677147486f17762c8995332b088618df5857b1410b72c227ac79bb4ec33243d3b5ac4ec9e9a560c664b09dd59c8045b93d3ea58cb097933274848cdf917356d88a133e705a16342dc6398d1731563446198d19631c2dd2324549)
(br 157
(k 6 16 0x1862f4558e728e37d131ee33e63d230b30e71be898f7246cd9810792f6504971231be26c59855897336a0891b4a39c74b064f435caf96110a3cc59ace2ce1861de45a4639c6f8b32f643ca1)
(br 80
(k 7 13 0x31654c4f4bcbea534bd854d8b5046a4bb94116331a5053d57c738cf8b331a58d3f0f729a54cb198b5cc14ca98699532f4638df1968789f94d173356b197718e10f15f5dd995056717533e4fcc697728e56c57cc69c32ee53463bea5ed81)
(k 8 21 0x2a611333e66c7f18e3c99509756c24889a9238254cb598f3e22cce8ada1be4886899911e2263bc749790f22dd470479d22ad3f196878a094917a2345982ad4116689b0e2d630c6b95327e344f708b8b71ae4fcb6a8216e1e4e721e36259ae617b1ee5b862d3f63ca388d8bd16643cbdb061665248990f24c524cd9815ac658a390f2265246595614944c7b9a22fe35cbd91b2a62ccc318eaf85b9793165ec55a4603f94727e3c9ae0c360c0d6a393f136b095e28e5ccab1a602dab65844d85d504e909b11e35c2bc4bab657cc701ce6b8e90e234c4b832ad9612f428239c34995226b096628235c348e9524c092a0d751c7996b3621b435c7388f244918950f322e48cd30711267485595f1e41bc458511562444296e12332a8786d30c5dcca9132cc7044a8ab32a3dccd96d31d6705995f5ac6b95b16b1e62aca986c52315654c9131a2ccafb165b53d))))))
(br 157
(br 174
(br 189
(k 6 15 0x1b165419251c4133e44c5b8f70ec0b597e36c916f47b97a704c68a49c121e5549b9772c25b451cbbb062c243c9bb4e352704649592da6f989362d2981)
(br 80
(k 7 19 0x57c56c4d9de2ac599632d6458aa8693527447b9594cc12212cc49e91b625c9994121e5f87b15f3123dcab1666f82aa3088d4cc6f9c927a2824f5971ee564af1c53065ac9e9331a9254798c909b36c5b8f71a511a4cce08f3564c30911592aa6bcd59c1634428f3352b38c489b9553bcacb2a31a5dc15f26e564cb9227259f1ab634ef16e7049993d15b73581)
(k 8 22 0x74b121e41d24f4ef2eeaa8625ab3ae694336cb8d5b4ac18c49d244c6d8ebba24f491063c48b7a27c79a663321e4cd8c793f32ea09a543c918db19b24663c609ee34a744e099963463ce496b61c36cc38b739c7453d5b42b6c78db31275ccc9b133e2da1de51d6b33636c3bc8796d63cc4b4ad4867cce8db2444c8d13320d88c1584e48852ee5b8b08488c11864f44a90f76cef3327055565461cb196b21e2da5ace09371376948d5642b2b69893922a67047934a5049e9551a527a504aa92e5acbb9b157c3125f88f1826646f87b9771e6664af1613123dccc8f330ce086f4e49d1312b09773325b95f31a16e07b8a630cb72bebb9611e6a095959c57cb68e91662dc99b021a52b2208952ce15e238e92aa1ee26635c879861843f8772dc2aa59d8d36243d5f0e4981164344af18236c5b8ac9871b631e61cf72be6058b2ce504664c395f392604e95b4c9)))
(k 7 16 0x1c13328cac66c44885b8bc96b09b192779834cc2dc7790f26656446c5b9335fc648898df21e7756b5ece09195542a669c8cab26b4c194935e5fccf9771ee9a8cf96b1229f89790f1be0df244c19194cd610ac95335a255191ee1363dc488a14fc9b81de2da3261c738914f581))
(br 202
(br 182
(k 6 19 0x3c4658998f727a10f2662c849324638913a42e89e94721e48c9f8cb266348c11a20cb182788d144c61854ca396723e61c9f9e2ac9c9574c894d)
(br 119
(k 6 15 0xc3868aaa46c9ba4264c9f99927a37c3c55d07d4e6a42a397f2b64bcc393730618329a3726f57b26e90aaa26e7d55d3324f4c3)
(br 189
(k 8 22 0xe097367cbf9471be1e237cdca1e4bc484998d11be33670cb9aba2c65547644bdc91476b52114928eae986ac81210d2b7b625754d29266c2aa6499b342bb91b2ce58c5256b25e06b19666cbc8e93c5530f124239c6992f5643249093325e6e5871212b254c34cc325eb9a262263a48f92f021ec18d32aab195930c689e237d910619591d2788898999132c66444c9e24dd4d0bb99b2b25ad131372ee51d632ce47d5d163242dcb0219b28eb196f1be45d99)
(k 8 20 0x4a87b19646d410c144cac9550a0aba2665744d98b2464dcadab2c393f2de3225547390f0bf0fe898e92461e23dc639212924dc8f94730c8bac60aa98632cb5ac644c51c8f9e20c332263cb7a466c4cc9b922e554574898a11231e261830d21644b98a68c36c54770439a644aaa8e61cad9232de46d971632ee525530908df58c8794d2ba2b2598b19a729ac59790d3abab99774dc3a5410df38243d3f34c21e4cc90aba304aa91b06594d574b799126c15d48d1711651c6f93f322246664de93f21e32cc896e2aa3c4e697315d51c60d3737a664c358c9eb122423dc8b854d8728eae83c5230e91be28417e919865ad5922656cb791b11b1d237c8f96764451d730c723e5cd530adaba5e4b094d4dc56d3f34d81))))
(br 182
(br 166
(k 7 14 0x525630e8a927258723633ec88878cb19246ca38b14fc30e9996b0eeac97b17f0b59ab35c5796322656ca39e543c28e5995922e3457b5d44fc67c2fcc786198b31e7b9874cc4cd3f22ee69632f6c08878d133e6fcc39e522e58d67)
(br 104
(k 6 17 0x999671e22eca08f90788870de1d4bf1663f95f29251c248db1922821eea394944c3e47b8512bc62cef0ef2be59cd79c1392524c3)
(br 97
(k 8 19 0x17f33e23e624cdac619632423cb09a323e36ca9a1e2cebd8918971926ba8e3027a461c488c39992b2309e205a2466a46919b17ebd8c38ef13623c2de919a928e2fd5f244316af96328e54c5fa1eae8d198d2b254d914f45ac918cb34661cb7a6a4bc28e308898f719260848c7b8f22b2e08918f132e32c478ef62cb3973575330a995f2ceb782de635532be22e9e91b07927aad82086d36c4cd2313d31a3cc6d923704bf0412ea3dc8f8f327a36ccb0590af91f244d71e637c638f71b651c5d46f8f7382999361ae3064f443cb5aa657c9197e33e57cc3a260f2ba87c9c136c8f09e9e22be51c788f91e4b304118b7e46d9920f8b426f43c5c12fc0f27891f1e6658d591f1e62dcb318e6a56757541)
(br 177
(k 5 10 0x1be2bc43cc397329257c658a395f19648c32478b1a31c57cb5a1e1bd1bd3d35d5d)
(br 111
(k 6 14 0x22621e44d3d39a69433ea095f27a4ccbd8a0a1e36c21e5ecaf8f2598c110f282304c904996719236cbf21e57c4f98e2ad5d)
(br 96
(k 5 10 0x4921e3dd332ba6945746d8e71c46484d0a3aba4bc3c4a390f4cd13)
(br 174
(br 100
(k 5 9 0x27e43c998de5cc3aa1753c46385560432c7b96b52468541164d7)
(br 172
(k 6 14 0x1232a651c44ca39164cc8d1472ce4cca48cd91b21e1844f9331332cca38999732dc4ccbb35c4fcaf3c41e5a5)
(k 8 20 0x1220f21849e98d26654c5b9c11672d667c9989b11a2ce488610912dcbf50467cc796b1224f4a387ba4627a1e4a9b361d2133196a096e66d830bf5d40de2cd232ee3ccc6ace7885e854c6d8e21149b11a1849714714159c36c919c927a5d55327e738282788f31d239c910da0dad38c72ee525870f11225acbb8e713f31e4686d9231f22664fce72dc31cc0aa627ee4ae628211a3c5830b763c61cb393366c659a72ee0e91b659d3f3925d56b0b7392234749a727a31d5343c73c659a32ea43c3c9a7302664d49c913d19636d2314154c67cc696b34639c87a7e51d5f0789f12ead09a914770447cf493f31e51c6dafe38236d0f079092a0b4a2de694c397f2be35643c2cc6b8832ee26c73a8e57cbf9536bc28e35c699ee1d4c390f13d57c6d8e7099a82c9b821af382a396f31e57cc391e1cf54c43c23d532be2cc6599f50499b1619330657c4897710a31d4159d13)))
(k 5 10 0xaf899aa651cba98d184589ae0a3a1e5bd412f69e9cd))))))))
(br 192
(br 174
(k 7 17 0xac9130b1b365ad4726e69cbb8c91be54cb991f27e0f23c48999b0f13360f266c78986bf85259b0db11f32ccdb265ad470bf9869b84d9a754c66c4d9534fd5f1592b658cc3862cada6e46cc39672a647c9f9a61a74dc9f8b1a92afb2e27e5ac7484128e37c998649c134e13669d5329259c9e98677851ca495f30c8f9732662b25fc8b9672b64f41369baa65ad1313d2ce51c8f97f58d7b)
(k 8 17 0xf10df2d63dc5ccf115e9f91308b37a3c4bfa421e246457cd295344cbda8e1592d6674b799f35e78a920bf8d757dcd0af98656426a5f8e95acc90e928499858db95ec4ccaf9de142564af9ce1863bc74b0e0ef30c7398725ec88ad9352421a64bcb793744cac95f1332d626667d5b2262bc61899936bf9530909532365acad9ae508ef13725e54cacaf61a51a65ec5fa2e5ac5086d1320bf986a49137ad633c54d027e4c9e231c90ad626a2264c8c722e39c8cb0e26c35cba91928e2c64dd4d2b21e23cc90ace36651c8cad64d4c30c33bc51c1662dcb39af24626c5092f3c4b78ef30c8baf61ce15926a699971363bc8c828eb195925e54cb7986bd8ac8fe78b2237d3d))
(br 177
(br 158
(k 8 19 0x2b2704de9e215918e5555f37a6b8bd8699325787998d31ed488d95d15f1ae34c6cccb91b2458d12f28e57d7b0fe2ba639215ac4846855d1232be4bc90ad6c383dcc79471b634d131ae1a648c8b26c25ec58b319626c6db462ba6e4c89be2aa4645e843cf1244ae866c8ca8ed18c991b0d3232a994d242c38063245973666991933643cc1a6e2b230e534d194232c5989b0d89e268caeafe15943d190b313661cac8bf23c798df5ec2b291947232b585acf14bc48c3dc9b1911b13dcdb05f25e25c2d98b1ae3e46d9761473c4cb3361423366cc66cd9b1a794f71b651c5986a5b130e47af60612ba66ca118b25e4791921e32c59b4628e6448c8bf37c7948c9230cb4bd6b0df0d1b8e2aaeaaf88d90f2f64bcc891931cc3)
(k 8 20 0x1ce43cb58879131d248c6b8e7162488d12b21162dc509171d262461a9228e0d89a51eea4986564c390f2262b2b58a49a217f17e54cc33163a489af61ab11e6195327e4d8564dcbd6c6922788c18a399f48c6598f2ee16b196a4abe66ca982cc3c43c8db32c4da8e54d131471d232c9f90f0b58df564d32bc61c348b597f2a661d5965c48c9f9a9074abe66cf112339c6f50f62443c8f8f71a626caf8b598317e31c65cac8f71be469ab524c30e923e23e37cafa8e18644c2b659c3786b30caf91f51cf12a6bdaba2ee57cb59871d26646f845cf11b639ca98bf0af8cb2f647cbb96b3c47b8e72dc30d233120952d6484f11ce48d5d24555019659cc32b278a9a978c99b12a643c6f89195957cbd8489a111625cac8e72dcc485eca991e2ccc58564de86b3dc2fe78af661851d7b3163dcaf2aa1b662c7b9a517a5558957537))
(br 197
(k 8 20 0xb398f4ccba98924675c8d889844cc3b5648d335346244d8d32be47ca6856cb390f44ccf86a55d29a34dab2de489755040244559193046f98663cea95d5653308991f575411352322ea898d31dede848d3331a47c575592be4d89995d226bdaa61134cc44c908ef534af96f4bc3ae54c911665cc6891914157c9a9211c12a644c7b89134a3d248c7b9b313634caf93511a6955529a1530911666947911a266bb8bab2e254382918f71be43ca109b142649862e67047b95eaeab29b89794d2ea504b591915325e5357b0c39412325fa36035cd189b0b35ed2323678aba6e4aa95b25e4dd594f423239c8b1be43c4d9353721e24f4aeaa6704d284ddc12324d4c69752bd3f)
(br 187
(k 8 18 0x2a9a329a5046a56f16b1d25e4cf9192ce5bca0a662de57c5b8d11351bd704ac9d730c778d31bd28e44cac8ac88d30c9b4841332d6baab2244d294909096b5648b96f554c112134a5ccaf98d37acc857c6b89b37a909232266ace09372822665cc7794d54d870bf26e534ac82a95939c7c8f71d228e4dcac9a62a64dc91abe5242826b8e90d228e4dca99672d6acb2e2265d451c9b9412f2488f72b20d2565974cc09548c7494d1cead81d2484878de30d5b3965b95f196196b59ab2aac486589b30e3065fcb395330cb59deae822648aba5d45045bcb73124654746c4d469cb5999704978aa8b3382574b394729a57c5751b25e618489a92b254c6f89994d2b2ae9671333a49791b44d7b)
(br 172
(br 174
(k 8 20 0xa396b3464f427a5099b04fcf139a43c771c4d714733e66da513d2ce11f57c69942e0859caf32410f57c579135ac4d91a1233264f4a39a938266cd75fcb98de8af4dc9995313728e3cc9e9de2be2be68d3726669444c8f9a55d44696b2922be9e838e9199b18e46ce990f30647ce0abe51d7f05d8b34dc9991f5cc66c8d94723e5cc99ace6188d9a117e70cc39732663865cc5f98329a6347993359cbc9530f331a27aa39732bc59d131360a399b59c4d98654c89afe47c524b996b266d2af613344ca49a51132343c4e4a7a266b58af8d737a44cb593359c3c48f9875ed97)
(k 8 23 0x484af92f2ce5ac8c89091334aa69530a99351ee34474aea2aa534a392135c8b14d2d64848993212e59c5b9474cc15e3dc8ca6628e5349face5844fd6b1d219930e909471367791a04f2ce4bc9b8b7226909751473bc4dafe33e51cdf1870b598d18312237c7b8ab13660a66a982e667cc39932a626cef2329991a0f74845e4ba90f23ea982429991f2beb591a2ea4cc6d8f323eb9a6a5343c48f923196bf89b92f28ed29860f11d23bd752ce24230d4d1be8d81de2bc6b9351e663c8989b35a9997f2f24dd552be535c106093226cd190f1be9e82a63ccc31ce5353333e48c579213823a4bf8878af38252443d3565cb3887abe47c484cc8d68725212eaa69992fe619a351c2f46499134a3a52f1ad17f524b58788db382a68ef46c16626cf11d267cd19474f409a986aab1a47ca393d37d7b))
(k 8 19 0x322534bc9a52661929a9410ada426f4698b08df1ce56c879a52ce4dccba661554ccb796726ec395328248839d212665e48c8cb2ce3a4644a38c31a64f41cc999e23046592234826a66cad98f4ccc38d367c30478b52505730489a9192788db34a4846f57530e3446f94146c34a5fd470a090f0bf57c9f16b32c3c4a091b2e6634639eed485ac43c59a8ed2b7a0d48e757c32c7b9a658547236468d48694dc0925347b8cb51c9b8af93730e3c59b0afade468a0ab62bebf93618f36251c9b9ab2f2684914cc504b7aa63464f4b58c72c226c9b8e913d26e69b2eae89e95b2661173366c491554b991b2ce090922aaac20915549ead62aa23c7493554c524d095b2be4dc6a4348e954d5d25e26621ee89732ce4842667888b92f7459f5357b))))))))))
(br 154
(k 8 17 0x535332be36229c8b931324698ac90f0f657c710eb2fa5841244f4de955185590c922e9893b0d31d629c989e91ee2cc6d8998d716629c615b42b2998db244c105f8a74fc7b93317254843cb9a665ecb795f2ee4ec564d89ce262099b1aac9826a57529a5f57909b8e71927598d2b23dc7799f2762eab9873844ce7304789911421ce9d9731613dd336045648b9b127a2b245c6d97327656c4f55f0c9584c106b9812267597d246998b92f64c86987394e4c4e1)
(br 192
(k 7 16 0x2c4464bdaba3bc788248a90b22e47886514245cd30564b193734cc32623a4778a75343ac738e96e41ce1a45c8a1464e118e1f5384ce85d1ce194574308a722e5ac6b982246789b929a4a8d298f3722ba918f103fb3e54cdc9a6153284a68f14dc63aea1b10c23c4e88955d591)
(br 186
(k 8 23 0xe11864c49f8e72aa0a995f385b13926647496d0ca2aa2e4cc99639cc4aba3c40b95b42c9315748793727e54cd315527e17231ccc989574d73520cca46b398927e51ca1061c78aba9f91b1c93326e4a6a465ec2a4788d32f6555531a91e26e4a08a94dc26e384e29555755b62c2624fca91e22ba618638b128e6349f9ae3acd489f9421d64bc9fb16b58aa8988f96c4cc96d3523c43c4c190f0e11e239c6d8eb18eae9a30f110f32c638eb1665555f30c0979c2458eb2a47884bca928e3c44bca399661ad6b182aad89c9142282c496d384738989d26a5170f113f21e54cd31ae26243d6326e554c1)
(k 8 28 0x3bc738eb554b68226bd93f34c749e22821d2aa9590994644c4b6989244468f92261413624ec328591367c8992aa3a4d706d861214618c11d2264aa9ce1721d2a09550db244469d62be3ac738f717234cac9191d25089194112a186608992da788778eb32d5d0e71f23ac4c8850b68ca5545091917f336284749f52aa73aba18664c898853c41c4918851b66583a47c937574548f11ce464a71472aa32c42a9a0e92aa2455d2fa3c4dc8eb3221b66586098eb5ac606f26e4ed890f48b7464a09f52a60414656327659c9889f93728226cfa8b714e32d068db2da3ac9db12362e28e21416c4e48d231c1bc6b86b18ece8971ce3125acac9230ba46445ca093b2c631cac922844a117233a2e4610699532462dc2e8e762cac9633820b38e239c418976c541141284ce8b91b133a3092a04a8ab1c4c498f27667c75b62284342c59471b1342695ab30e0b70fe1758b34c4ec35244638d8a62226b1aaa3a4e1)))))
(br 74
(br 160
(br 84
(k 0 0 0x0)
(br 106
(br 174
(br 72
(k 7 17 0x1951bcb709e9530d71ce48cbf2dc8b10613d0f25b84b0c65d82dc7397e47cab15e15615e6b89f16e6386b85130c08b35cb70c66d8f31a61a63cc6649e9c250835c8991f06248938478aaa694bd18e3cc11270a8e2ec04a14d832262fc44c9dabe47cb718636c9b)
(br 87
(k 6 16 0x53186344a38388c30c30e2688c76ac1d2ad91b2766a4ea8ab10a634610ee0c21d5951424f4e107709f65c7d)
(br 97
(k 6 18 0x1ae0a1384b72ce51c5582ac698a13846f055c63a7a664308d712e2dca99c23255f0b322648c6493e06393b0da3c9c24cc8f1b632a8f8bf0a694260cd298d2c26550f)
(k 8 22 0xc91a608985d3a44d9c247caf8bb0e6324ab031c2d8792ac5dcc585b5ac524ea88918eb183098b2c61c4bbab61ee1c53b3842c84907b06124c5d82ec7d1921bd33059092459ae26631c6d8d719239c8991f26c7896e0de17428831c8f9264ec7d1130e131c3084919234cab0e60b4a10bb8639332925dc4fad6584b993f1232665dc63ade1a50dac593f60c27e57d8b18e5dd673841c24490f05a1f4508496541245090f0fe31d6319713e4fcb386b832654f31772662dc638b192323e6b9130e757c9b0508973847389b24643cca89f8f113659cb731e9d85ac4791312c399472ee1fc4989f2be58c58cd896e26c1fd3b061142ca9d2598d28b7977664224ccb3a2aab580842087b89706489634112aaae6584754598d359c2a610a309120e2a69615d42ce56ce0844c8335c6131c061064894f45097a1a61846b8b7192344bf))))
(k 5 8 0x26c3f8af6746743b9492ce5bc911c12deca858cb7aaa5d53d))
(k 5 14 0x388a133ad2854c91b1658c63aea5841d4328591ae312309726a4cc931092312584585a5142488f1)))
(br 104
(br 106
(k 6 12 0xc30449e231c619212448c8af0ef14322664871534554649612b20bf23e4887d1862ec638db1eeafaba03213b2bc31c308512ac1746b8e70cab4220d67276184911cd05a14489554e1)
(k 8 24 0x464d31061bc6d9231521441449b8911c23bca1b2a11926e618bd0bf26611930c2f479bcad88a9222c8830c548b61fcdb5d430c2f4708516946c57d102ae8289372862f448d951335d434d5d2ac9086193728626e50d77137286c595f137286ca818635c5f86348c20c5f8575acbd32a3cc3aa760eb17e35cbd63c50c1c29b9435dc1a661b161b929261943654384798754ed7d01122a46f43cc31ee34c7988315e35d4705187d15e2244598635c5d8831e62fc510a689130c1c2449192f4798755642bc5d8d745c152478771ae1445d87f14e6d80eb54c3097a61836cc31161eca704dd773161255d242186ba93b266778510ae3cc418d71762bc224258512fc870a318e17e5d87787a144708850bf534579021c2304578bb17e3cc778f74bc7888c870a924dc979332762324ec97b16204788638af1b6a18d32ad55))
(br 83
(br 94
(k 8 24 0x554ce9752fa694035225553c2694be91931c554308309a531d3d0438708ea27c9782dd55136a987b43c385370509c2558bf1e214223628c4d86b0f677a461d6444591f214d286184e114d16e4f4ba8611423c5551a41dea6843ce155434a87a8e0e1554d2ab2448c0889182b081a4ef2223844f4788988eb1c2aa94211934a708f12ad5d33446422430a6a738604449c2124608f10bf9430d62ecef060835aa677889554cd324156aa87f2461a43088916e1ce44c5f9891d6262385530a11926945b8508c92aa6256f17e9b85fc3f8bf4f56315551c63d3b01a4a126258d371ce5849da7e1424791f574db15d0ea05ba6e48de534aba81ec378890ea0aaa98e11466486484f87b5d4cc956246184a10d23c42843f87b45c1c2648a121e1921244f95651d5d554e90759d239d21)
(br 109
(k 8 18 0x7c8a92a6478855bc50c3f8d328454cc394325e31254c4398713eab850d632624bcf7061ae67c86388505155ca104f98f2a6624ba9c23e5371d6a68c48d311e1fc8f86193e11e1fc348b599932e624c393754c534c4afe5849788558c31eb191b23e27c4ec4fa464bc989ee3ad551560a99915d46998d1f261c8ba9a4c43ac8bae69f85fca496118913e9b9131a654c214519532841e48f07f51c9f85598923e34ca99ee3ad4d13b19227618cab17f13e12447a6e2846984f9311d62ac2489b65c26d895555d)
(br 85
(k 8 24 0x3a4e098d2f69b8a11f20f62dcbd89b9772d648d7f1bc7b89f25e2fc2a6464aca926442a6708eb26e2dc8cb1a8791b1892329f92108c96b3ac91a7a3c412f186ba9c217e3ac2a648ce130c8ca6646c90aaa25e3ac3ad8d17e4848c8754ba9c24855527a43ca391b13d2329f86049e9c261ac22aa27c9f93d2221c24f48898e3e478a862aa10f21c8996e30cd308c9c227e5f45f818e378c92a63dce122e9b947246a68f10b59532ee2fe624a99c14dc9d9c245ca39230eaaa81a4898f72dcd3048c6f2aa65cbb8b799f21e9b9532767084930d5d02ba27d371a647c97b4a4fc918758730ae508ca8a698d4ccae999554e10978a13320a9d23c485)
(br 174
(k 8 20 0x3848d8bb1e40f262ca49c2488464e11ec4648905fc793847598b5d4ca84497e079123226464a4aea62cc09953848b9423a41234648795332a12330ca999528411e6189f51ce122e9b86198923223243c448c13122fdc518b17e4c4879c55d4ca8684ca9c22fc879429e89886091f1427588c9892ee19927a55d232c6266b597d2ee3c83c869284e111945c74862d231426245fa6e1de3045dc508c331270a762f64ec4ecef1d6654c48c11423a54755417526e618a393d2625b88b27e54ce11de698f118b2f61d28789b27e46c8f91719d23e52474a8e03e8a11ece148c5195306c5e508914210595385371a6131246a491f266584384698c34dc6ec5191b1e2a38c78a30fe2fd3b554c9)
(br 79
(k 7 18 0x8c9771f23bc3bc61aae1d668c74ab21495dd53316232c88bf0b723227e7a56b3162cc1a48c9de08a1046194326654ceb1f224474b1a48416e30c5b17ec093709f91b1bc5f83bcc31f2879374f478830c0e19de4c4898b65d8c332478aae0c10d2464c317655c78a1e2fc18c5987b21e2ec8998d16b0f644c46460b1a378f118d1e264860a769992155414727a48435986779571f23c523)
(br 67
(k 7 22 0x30c988beb020c21ecd28a1152604918c92a6baad622c74830d332ee4bc9f9533bc8d8bb17e0de2fc654a98464e1524a198b17e645750bf604eb0919de2ec7591b1f29086983bc3298b1a661a1e21e65469a6e16e5f8618bf286509171f29e8f106f25e4cc16130d6b3160f697a1e55c30c4592210f22e3a469aea3a81d687957116709171a63bc5ac4591b1763ad752423488b97e3c447c779210619533bc3f8bb4cc3bc3b87f176978bf32555)
(br 61
(k 8 17 0x3788ba9a2d65dc4dd332c654c7789b96e51c3849ba5e648f1066479384a38f10c328e33258d3b0ef4bcc9054cc692130c3998f1364ecc94cc1bca39171e23493755430c9994722e0f42483bc8c92130c384188e9554229921863ac8b8bb4dc1472229b986348f12842aa708ef0e912f5549e888aae3bc9f8cc97516e3a5476545fcc89532aa1c25658d4cc4cc74a7617b5d49081d4b0986aaad60ef654b593f0ef2321c2b59915d4909923c50f0c68513024dd4d1d27c82a4c08a10f210f2eacc8795544c435a7a708ca9a31ee5acef0dd87b96f27ab591b30c730c90ca3dc3c86b26c384ab8795dc4f53b1f23c523)
(br 52
(k 7 15 0x168410762fc384778708ef21e4853d03ac2082f28e70aea485550c63e48f0eb24622c8d8bb1d262cc88bf04791f1948d8e96543aca18f732a22c5fa7a0e11d245c7bac61ee9988b17e46c0424ec429c213b4ccef17622c698e9236c6aaa0bb236624c31f23a469a423c4b7)
(k 8 22 0xef191232382ca879116a99891f221e54c4d8999de3dc759192c646c62d1f1a61c22fc7c875112324a30d31370d6708f923cc304d88f2dc7782dce10de4c55302dc6f384908631d2c4a461492fe48cc31de3aca18bda6e64411e3bcc31f24dc8d8eb6043a475a42a382ba2e17628445a5e0eb4448c8f91142a646c3bcb0a764bcb58d31bc1d470937232a387092148c2841e88a2fc3ac46c6f21e3c8f71f224665448488a1e4bc4bd371f234cb74f47882b96b11645c6981bca6aea2324d8999d634c518a115332a5ac5086b23c2fc6984d8a30b5a6655cef2360790a216c6f0b2124eb5d47530c34c6385717630c5f8ef28618228c18d3bc3f8f117e4d96b54d3332419b2d623c759535d4ca848c4d8a35d4c49191d48d9863c426c2a65dd75332bd91b1e228cc951c30c508618e10fe28c749921d53b10f1661c23a4cd8c71e23dc9b27622c5d8bf4bd55)))))))))
(br 69
(br 97
(br 115
(k 5 14 0x8c982154ba9551c22425cc3291908f24243c99a4603d2ea604cea9a584208892aa1d4309c264535)
(k 8 25 0x388a12620f4ce9610a128c44c519332762fc9b91f3dd3509b92309d93d0fa36c2793557c9194755cca9331a6384a12b26a82ba4bd3d27615634c50a9a708890b72324882848723eab8438b74cc0d2509610c23e48f05092f23e70859112ba8a30a12fccd0b717e548508cd17a464c108c93b25e6a8b71ae79848cca8d31c2508890a11564890f17e0a315601968444922184e12f41ee4888c8b70f7575332ea10e5fc8faae23c5185097e668378b717e548c15542aa9a89b2c61ee3222dcd73546695921e48d2117505494251d4d050919534b093b17e5d42fca3182ae84eccc9811828c8d317eab83aa422ba4bc9e826eae95b21e5fca14ec4f4aeab216728e4f4912ac5748c95b34c1c251d5d19a34d570a1484d53bc2a4508ab34a464242a69191210f6b083507b0ea478c1554384584910f630455abe01a87b464548c11bc6d9111de15ca3aae242334518c12f4eb))
(br 107
(k 8 21 0x7895532236c2fc3045f8e71c41f4aa8f70fe122378930f62cc1446915d2e6484aaab29a80de48475490abe2421fc3794727ae29a55749a9e21e2aa85b2dc5ac6095950c51c9e82cc5b9e251cababa4d858cf1644709aa0a19429e869ce71ee9a8d5039d5d6949091215d27a739751aa5ac668699ee3a5553221ce7097a1761bc7b89302a9ce3dcbd1723cc17a9a89d91728e316379730789aaf4aaa644799530749cea696e0d53c49b0f717a2e4799421aa24cbea862a43025f55d3847ca6607099f5548f99b262ae92127a6447c8aa8aa93b574a994d2c2654c88e10f12b64ed3d3550f)
(br 92
(k 5 11 0x24634c978f90f91ee574908bf2dc8c8444a1242464bd1214d4778e9)
(br 105
(k 8 19 0xa68d24f4a12f55d0b313f2ae54d8b0f306b1aa51c5ea9a17e2f5170b593d0de2fca39aa2f423ce12a65d55d03194d0ea2f4cdabe1bc5f91f06f1e63f85b8bf23ea9aaa36d6312327e66c1426a8e117a51c8faba45c2fca3aa605b242439472ac6dab26686d87f17e2de51cf126a0db3342fc60935354589210d53a4788b98ab21e3045faaab58224d519a17e1ec5daae3dca38a39561aa9a95b0f131a43c6d8e95ad5d44c55ca98611f211243c7c97a65458a622c62c6aa9312b22425554704399aab8588f12422fd530738f70428714646d9c25e87895b26e2eca38bd10e36caa99a304988554e126236c8f8bf1d2a98f35749b)
(br 95
(k 7 19 0x34a3c426a3484d44387f284adb027444daba554ca8b98892d669d590f755c8c8b595f46c33a2ac8d93d22655d6b04d94957c2456b5741553124893323255d6b21cb1850995246634554738f116458961322b3a761191de276aa94d2c616b2764bcef2e65d4c488729a9981fc9996e3bc7b816cb722248cd289b2c29d81fcb71ee3bc43aaa2ad5d2ae6a8eb15d45c7c99a1131363ad5d1526d931)
(k 8 18 0x4d85995d0fa5b8db1ee077ad626cb196e36c26c7b9130fe34a7383f8f334a43cb3106ae8a112e9d82883687f3021ce3bc3f831284b33841227089b1f215515d564ba81fc9fa767b9633548b9e20f30ef2b244cb184b354f11f220cb31b613b1e64449e8f63dc898eb0965099a19a5ac758464cd5343342b2244d53c4508e12fa4655d0eb14225c7090f2320e15649093d39d5526206d8f7554ba9812fa304508b3232ae9211e29a97a16e20c7c8db1421b60a136c598b721e3a55d2664647b8f12f4a30f70a11e64d44398904189723c9fa76ae90f23215525e43cbf9aa4f4e71de5d83dcd50f70f32269785f1132463dc9785f5345353f23636ccd0e91ce4d4bb07999a90817c51c598f72463cce135427e7099a2ec60478a32ae89e86a8879422cd5d4ec50cbf8509c22c42f9213bcab))))))
(br 174
(br 100
(br 92
(k 0 0 0x0)
(br 157
(k 7 16 0x77106b59673bc3f86197e32abd8bdabe292284d08e95f43a4619c933e1e663c249de1fc5fac216e3bc559490fe1b416e734d79113024d4d4ad6565330ccaaa4dcd495f2b260ca490f30c3a45553315526e6348798660d610ef1866a4af86d2ae6642ec558c330ee0ace1765842aa2fcef1b63cca486b30c748b095538a63cd490f4cc3bc619a959cacaf66a89a96721e1de1de3842a93e0ea154408592c29a8de114bd)
(br 94
(k 6 19 0x4c44c55530266a6634c6d8d89a12b25844c4508750b2195752423420554c53326e51d5506b95b302189211126c48888523e554b08c117d2e635cc19591823c46da6228443a6a37845)
(br 106
(k 7 17 0x3c57b2e6a48f328e54c34d971de57c3cc698ef5642b66fc8787b1366a53504d9ce1bcb71a5654d70ac9de3ccc3074b4a1811865b9aeb08a98f31761f4bf8db0c58a12f6e08224e494d292105f90f317e30c69b82ca86540deca86236dc108aac9753353706845935ae08e91f92ea58469a6e51c1fda515f26a6baaa0fa36c798c71ae1a654c799861865fc6d9a91ce3a4a39535ec2dc6b8d31e239c74aaa1ee3cc6d86f1421ee618bf4dd63)
(k 8 24 0x6183ccef4cc699231b645c30c3d8999834c411c708890b21fc2d89f22e1bc7b8f33a416c3196727e2eeb583baf646c6947496756c6542f88762cef09b8ef5dcc389f27e5ec8c8d2a8e57c61cc33ac6983d8d326645c918f335cb704922218e5d87f284564ca9671425dc5ec428a13ac6b9172fc51c9f91f2be564a485fa6221e4dc9f8f723e2fd951772be30c70aea27c3ac7ba3234cab0e12321d24fc8f96e27c3f8bf1ae5183bcad8bf06b1866bcc58f70b2f08d31429b91f2c20eb62c794e2b5268575262a9847cce98f342d689197b1b634c618eb2323854917b1d20ea09b6c5a51af2fed69195dd4702ac518eb1bc28cc35dd610558bf6543a97d05f8ab1b6d899927c664ba8d330c1b657c69851704c12c29b8b0875b16e28c79470bf2eaa997b2321d63a4bab427046197d1313041952a675b16b0a66aa845)))))
(br 92
(k 6 14 0x14246465450a2e0a11224648bb4a184bd0ba1812b2618613522846d93131a684c48888c49c5784d2b3a3ad35)
(br 96
(k 8 20 0xfa604378911de5643c44844893355417e3c4759de3a8db2226681aa779e244c488c71d636c6b97a2221e25e8ca0bd0aa36c7889b3357d0eb1b61221e20c95935436cbd18e9b80c9572662fc114aa9ae1e231cbd25c3ccc30ef17e2444188726e2f4988eb19a5085dca49632262fd551e245c22a320650ba2dc44c368b73c48c8ef2b236c891e60645647987714244c6b8b71b64893106baaa16eb19311b62855334c0a135c8996e34c7789a8ef1e234c449190ef13eaa97a738e9)
(br 105
(br 152
(k 5 11 0xc3156214748b70c2186aa93d2a62aa4fc9e953384534328591551a4428890a11c4bd)
(br 169
(k 7 16 0x1ae09b23209b2b62dd4723e534cd1ae619175dc384ad88bad61551e25e93636d8b0b591f28e618d718f24643c8f94726c3dcbf14727e2fcdb29ab1866826e779232f66a9351736fc7096f23e619175647488c91f13f1ee668238871ce3dca3897384ab)
(br 107
(k 4 7 0x7b27e4f4bb85086512222438466aaa1c4bd)
(br 177
(k 7 17 0x1a47ba463cc3ccaca6e43c6d8bd8912ce3c4b998b1b68b86d97e17e554d499329a51c9b17616121e59d470c69c28b9660c34f40f67a5552b21c22bc5b9869b8618b726ead822e5989b355471b60f71b62dd475348799a1c27048c9ad16130c1425f45f9869b830cb0a7aa38a38c356ca697a0c32b26a86a87b51d1f0c59612e636c8f9aa31a6c4195951e237a7e07b23e5b8af13613f29226cd52aa668931ce36ce9)
(br 94
(k 7 16 0x1aa6ac1fc6b1664fc87845d3726a56ca38db44c4dc38459a8ebb8ef03590f166709ce0b218490870a2e5083c53708ba6eb99612ce29aad8384508fe485472324fc44b02181186284e11de11948c879134d430c7786199d2854705546d961384b997745d3727e23236cc0a9a4888c97d2ee1143099d1aa2ae45cf11de0c34d46a9ce0f14f53f0598a133a6053d29aa391f2ce5d559)
(br 102
(k 8 18 0x1422cc5daae204d699b1570709aa91aee1e21e4a69196043c57d0b73522fc30abe0378811fc478c316e2bce14f41ecb985d8bf5ec5f4878af16e3bcc34dc1a4ab91909132ac086121e9f8ab846cb315e6a8f322e1a72847b86f16e6182443b9aa184438c326c3ae3dc709190b730d775ed471b60484bd9aa464618f35dcc0a8e22e28e4f48757c10f186be8a1232a398b2e6a691f0b74dc23e379ee4fcab0b39aa5348b87991f29a694a49865f48c9752e60ceb2a51c2ac4388f1763bc6d9aa4f4c34dd59)
(k 7 17 0x15729226e4f430ca695727e50b0216ec58378e927ead88f07959c186655472ce524c5aaa18451c308b704d8af2e63c87129259c5b8de5983858f18617e30c6d8bba924dd5708d8db73cc09a557c1fcab8bf15e1ee619421b643cafad666c4dd4d2ce030abe5dcc31b69a95b15b1420de63c8796613636c449862bd4744c43ca49752e6292d291f2ce17e27e579e228e3cc709a523e59c26e2be5bc799374f4e123e5094930d59)))))))
(br 109
(k 7 16 0x1aa5e89f146194668b71e60fa2ec33654c3087a708791aa8786a8668f31762f5230228d25346a93119a9b9421aa06f43c248f71225e8a318e2a66246a98112245c7f23e20c9b08b97a2ec3b8cd09119a3547b8790d51f48b93627cab03c86114226cb722e0c30de2dc6a87f284aa97d2f4e7016e4895707935c4493f2ce379ce4ec618d2834a6a5f4618408691422fa285171867397a5f84ed5f0d21cc4d9a511327610f23e5b8c757c39942554e9)
(br 99
(br 117
(k 6 17 0x1530a220c3f88f2ae1ec4489f08c9c22249989f09f44c690ea2048f8bf222119384448bf23eaf8bb95f06197d1421a43d9c29b91f17e27cbd)
(br 155
(k 8 20 0xd2bd8f21ac5d91901ad61102714e0981352166378835ece11d227c798bf07497b0795d4ca8690695549e9c25582ace11de5083a4ca9562fc2cc34a16e45d552ace91de1752267089330c5d8f317ebb8558bb5641c2334619592be558bb60430c2e82aa0f4793847b9590ba57c2fe1e4b99c21c2af8b796e3bc2ded095f34aac92255942126244878e91763dc378bf1423cd633540c49c13425590f17ebb8f7332aa9592321ee3841c2558bb244a10e11ee284be91958c5549aa625e88c85e8918bf3322f4508c33348caee27ab18aaafa4d55b)
(k 8 20 0x714c491909886148c8c8f35342c6185752c2624bbaaa27a5543cd3323632aad9572ee778bf13e35c14921e9181c2ab87b2ce2dc50a467b8ef1e6bb814d1e4e126a3bca160427a9197f23e525590b31361ec3846186f3dc30ce097b4f45f90f58cd512317e4cc3bc8fa3206b384d49590f421e708f72666a87091931235cac90f1812b247c89a6a176555332843844f8bf4c44f48c96345cbd0bb8af2b226d333a43847797d232554c497714d2321c227c8b89b26aaa83c8e92aa27d314cc8f9562ee47cb9870ab61de4182f69896337635d5526c334a6a323cc35c799172fc18623256533384b1a1e3a43a48b89f23e2fc799331de1865648f93d48c5549991f2b24f50f043ce11d24cd5517e47c9b0e1464ab54c2c62c6618d71362ec0ae2fd493342324d4c329a5e98148c3549aa3e1aa8d8b19812321ac8da2e3a55f)))
(br 94
(br 152
(k 5 11 0xe11021552ea674e10f4190d21946c49e8852222dc669330d73ac891e2117554e9)
(br 107
(k 6 15 0x33407f4d4af9ce1c4708eb28448cac989362244af90f33a1e8e907487b5ac16430845186ad91b2766a88b843c919991843a8710d218634254d0f3063dd3527a284b09c23ac3ca6253509b10e2cc3883d142708eb24555)
(k 8 20 0x8f1ac3d8810ea9a90f2ce3342b27348f88995917657cc4a6e0d62ac8faa60acb429b91f26c9f8ba9c158c1c477a7a4d49d9aa788eb0779190aa164cd1222bc3487794726a7883bc8c99a244704c49e29991705dc9d8ab07a1a4e1354e70479c22460321a4e13bc1c217c578a32ac3bd0f07a9d8971ce6181e8970559c2668f13ac1ee5f89721e3c47386923217e25c8c8e730c8b8e958d5514d2225d4b08c48493823bc8c8bf1e2534cd2b2be8758c3194444708e92ea484c091724626e1c2999195542fca991f27e39c564ef0c356c56cd2b521a15ec3bc5b8b25642a612c5b8b619c669569b8e8aaa186564d4a766a8386112b21171866a9a51ce0f1354668d2125a14f40b653488a32684035604f72aa384738f1355350450d210e15c598831764eccd184a1)))
(br 106
(br 80
(br 157
(k 7 14 0x39c7d0a63dc6195f1de4d47098107998643cc68afa6a0593bcc39dd654d28c0a6e1c24d5550cd0923826b4d28e71e2998e16241223e8c317e334ab13334a26aaa98931a59bea3526042fc4dcb39232aa778f330c554ca9a51f46049a9a938451)
(br 141
(k 5 11 0x1867b8870c613f27a2bc6f0f110e2bcb99553dcb719a3a429a5dcba8f2708ef)
(k 8 22 0xbe16f21ead9ae3bc7b85104f1ae44c7b8fa14c8b8f61372ce2bca39de39c26a488b71ee3bcbf19a5588305b1ce1fc9b8ef23e23e3bc89ab6484384558d70f7694298614cc2ac7784b2fc930d628e62cab95327a09e9772a65cc1ab42534fa8f22a651c5ec998f655cf71de918bf03c9c25ed5b0e12be1eca38a4aee1c2c68a491721eb1aaa0af21e1e41a9c22fc7795647c1e12aa918ab3523c855c5faaa51c8f9a93dc56cd49813bc3bd594d4384b19353cc3bc5583bcaf1e621c4795517e4895716f1de5b8909630ef11e2fc439a9244ab8b195eada6e61855862cd70964dd7716b1562fc6685597757cbd91f26ec086b8e70bd9ce4fc9b8ab384384bd8cd0e657c88b4aac8f31de06f16ca695728e1ac558bb8ab17e55cef1e65248f93721e25cc30e117b564789a926e2ad350b715f17ebd9370bd9331c273a6a30d130bd9c24dc9f8970fe3cccc8bf21e3a473ac604913c30d6b1e243c3f8e92bcb3)))
(br 97
(k 8 21 0xab96667c4793d2c6564c090f3845aca995927a51cc08bf15b2ae66c59aee779890a48f255cac90f0ef2ee21e3dd475557b0878bf554d49814d43bca39590bf21e23e4f47b28eb591b0ef1ae358bb57c3326a4ef2b234a5652330230235c4486d1992d624cac9812ce56c59c438567797e9d8554cf8f72e62ccb394927a44c999c2334c089a8e113e18d3bc910f69d89190f26a47d592ac0ad91f2924ec792b291b4a2224d4348ab1121332dc9d8ab10e7085f93b2426343857b32a55cef5549b17717e58c9d9e61562ecb18b309b17e1e648c5b13b0e12763ccd08b6c38bb15e44cb19220e12cc5daae156c0857d5734aaca6e07b24255d2317e6a49b95930243c97)
(br 89
(k 8 22 0x302184bb8693c45f8ab1ce13d30212c999e243c5f8e71561d2604738c214c3e96e03c9550c2bd8ab27e604b395739ce10d48e135c5f9814d43025dc9b9c23c4f30559c24f49a91b3bc2667082aa3c8513856b3023c48d8bb22657851c9a94d3164f52330e5548989f97e0d71e637935126384889471331e24d4c0a46ab89e8c0a22af8708bf22626639c898f6246aba6e4d82bc89b8a1c47087387d0a644477b4a2264dc5789b09b1f4998ef19a654d29e2ac81fd5f0e128e3c57b1af15e2fd3715f2361c2a493755417e47d7b0f10fa908490fe25cb721e042aaa1249fb1a694a390f66474ac62464443c4709261d43d83d8512ac1e44987b31a1fcb70e12c21b12c26bd7b35655cccaaa03f96eaa959352605674cd3b)
(br 157
(k 7 14 0xa25d82aa489ce6044b87f1ee634b703f8ef30228af60f23a4e104d8e92dc5d9562ce56c2ac318f2554888511b41262aa9a97e1ec1811d260cb39cd3bc3e8f65b85f8448d71d24fcb726c27e5dcb38af0e26944d97e334ab0b71365ecb39112ed33)
(br 172
(k 6 11 0x16b23647cb7176045137384e70e13cc7791f69459c9988d8ab2665b8bb0d71363e8ef19733a668cab4a0712ea51cd28de4cc8f9355ecf1)
(br 177
(k 6 14 0x144e71ee21e0f13169193f23e25c9b1bc3c43ea2e184b70e710625c8b9761d21845d8f71e69b84d88317615f2aa23e35c4f26cb38b71bcbf)
(k 8 20 0xaa8ab21e15639c8dabe3347797e07896f2e643c708792be6b8511de3787d09990f17728eaa9c244cab02ad554cc932dc1eccb8531263bc3e80b25b8bf3bc449131ae1372ae45d776242265b9d2aab2a0919371de3784529a444899a92fc4848989f8e92a647ca383c8e148c738971bc8b96e1232fc48cef4cc554a68e72be4fc9e9351470b61f47396e6b9360e913721e0debb9de04d8f2709ce28e4fca49e25b820c4f2ae1cc8889f2463cc26c891de5f85dc0fa709ce5b8e893f2fca48f32440de5b9ae1de3dc668bf1ae5ac3bc5f8a226a23d570898d72dd470e1156a4b52136384798ef29a07d23e3dc998532265ba8e4fc2fc498668f72ad371d25259569423626cef1ae246554b989726e1ae8796e1de5f8358e71e2288156379170a67086b2441ac2449b44caf024c9e891226af8b735c9984d93517e4dd171e62926049f95f39cbb)))))))
(br 85
(k 7 16 0x16e16e598611862841ecac99516e28ce10c30e11e23a44ccd8a627057d0c30e12dc7b91f15e2663dc5788f8af3cd8f11f6243acf113eca87507b0ce28c488af48c8baaa1d654c4f8790eb4641d20f6758b73853722e0f2194be8a13cc43c508af48d4d13315330cbf)
(br 170
(k 8 17 0xd70eb1d21eea99773ccb7232232714488691026188c81bc8b8f63cc791230d24c4509d128e5dca49a11d25984f89b2bc51c6b5771e6292109867088c83e8f238a1ad1e5232cc5781a4ce96b3840f2708ea13b2a6708eb26ed6848b2a204c306132a798999951ae4644097eb08224b709b0d27085f9871c23c4ef0248752ee47cbf1e6384a39d609b9e6224b73a40d2204c31e2184a16243625dc349c2204788553420d8c22708d71e6b08509d22fc35c758e90b706a78b127057d)
(k 8 17 0x3ac3e90f1864643423ac879194446b8ef10f0ca2fc6b8ef13b5ad6118b102c4b8a0798f2144248ef3123ac87b4a1950686b8708651ae3cc91b163bdc55d406444885092195950ac9a115e28cca9c235ca117b3c41d52b2d49ad38a16ed88af3847580ee3c8830b715e4d817b2c23da463c96608c9a92265dcbf8f259aae708eb02d87d2dc798599c248b4a0abb4a3c9190888bf262524790b20878f2524c48b33027082c9deba99579432afa1e66b8e91372b661cb997d2465d48888108c8f23ac438551461440c33ea229a51536a443de51e4c0aea654e12854d)))))))))))
(br 97
(br 115
(k 5 8 0x3bd812ea5542445d4892f6285350a39572a66b8b927a908e1)
(br 84
(k 7 19 0x21ec691127a21e57ca493d25e2ccc71ee36c758f61c25b8af17e05f8d31bcb58b707b21c5ec75554579e60ae6645f9de192194608989132a6ba821c979c256c7583296e2bc2dcf30398af1943bca9aeaaa8438bf15e1bca121ea6a661d62bc9995325e5245f93d2460fa5ec5b8bd8ea1a63bc878d20ea1a49e9535845f889246aa8f94841de3790f11127a36c0943dc2d93d182779111bc9b11f21e4641e6a693d284871112fd57)
(br 112
(br 204
(k 5 11 0x2a662cb5aea4ecc39950d506a5f4caac616634c5093128e21c478a332aab8c9)
(k 8 21 0x912fe31c5789f057ca496728eba9112fe31cd896132a34c6f25e2bd6304c4ef136ba85d4c710e19421cc91491532d65cd3117b2ccb703c9754dca490f35443c3c8d515e50857ab69980a2af87b1223e8d326218e6544896615e50a361d50c22466457530257cb70239475aca114703caea918eb25e5988795eb1a9a0c22bce684c4ac9231e5ad0b32f45083c86107b0fa1916c43e9595349b1425ad0f05b17a2cc8b96b58c9e9490ab0448d513e1f4398c22bc55a1e21eb18d306a81d05a349423258d55427c0f63bc4cc8894723e37a32598c906f2842220a69e9552843090eab81a4c09b108222421e5ccb3b622842887d20448a9a122aa8778c21022bcab28c26250848a3625e48c0c2b199135e54c979470b3142afaea0f265451b024dd4d08794917a28c50aea3cd5506bc6f31a8c848c5711f28e6bcaf9915d4c09372b6a68185755555717534c8f))
(br 117
(k 7 19 0x4c42fc3e9471661e4b72328793b2d656c21cbd86f14621e484b7232a68908465ad29260d753221913bc448f66245d49093b5eccc8bd55421c6487b17f23e8cac626e0a35ed5506f0f214d3d17e09b8de778c710e23e224bf2668caae0c58a155cef0a12ccc08ab17e1226645ea42af83bcb08f230450887921266a68ba83c8d2aa8ba95526647cb08349993bd571812420f25d4c08d2af91e668b9)
(br 119
(k 8 18 0x2e628c9b98b25e57c8c97f2b654c704b08e09912320c3a425acadb2a1e4c69a5674bf99a15329a5fcd54d43543c95f28e4d53d5642665ac9e99a654a9a620f2332e08fcb2a31a20428c5d8a10f226c919195d4154d09a50912eac69c11a5142184c69c14c5330979473326341a94224428448aee9099a13648c5ed6f0cd26299921304382908ca8398bf13e5dcd5a4266992aa8648324598c159c0d460af621ea98693353b0998879aa34c4f5d72ee5ed59087881334bb8c94ec2b2484bbb4661cb5abe0bf1021e4baa7a4cc5d8c91772d65ccb08bbab66a93e1811a6669212ea1753354d26aa38669954c41bc4098d13328e695311955dc11e6343a99a4c4bb91126a6092155557)
(k 8 19 0x4dc9b4c4b794716e2bc47857c9b1e66a8db14243c1c532a3cdc13126a8db14243d3d2321191666a8db13e25c478d723616e3548c88f0d5232afac619a1c46a91943c11f2b63e86126e4f48794246447c4f9335645ea6a6084f4a69732ce2b62ec4d87926651c7b8c935c798879232a60f31f2ba90f4f56309b06b8f3284c4a7aca83dc79a6a624c6871584d50d327a714cd2b2057d632846b9894f5494840c11372ea1a66092f58c6694235c9a82fcd326aab82fc8f91b5dcc596325e44447cb717748c9b354324db09b0c90b71b6324cd6353b09a8ab2766a9194cc9885ed6316f23e1bca3aae2dc4788f88f17e1bc51c8f92f26c9a933276464d53cd55))))))
(br 144
(br 105
(k 6 13 0xf919258c78857c738c95349a93d17e6a8558d52aa17aab8c92a60d55557726e524634a397d3c4cd0cd162ac8b9)
(br 94
(k 6 14 0x2843e5811926b8cd1e2554ac8738f927a4889a86127a3e49b18e2b229a308a31124f47c95e2e42463dd3526e3c4554cd0eb1925f5590e71f2334788eb244228aa8f12ea4dcbe9591f22fe759362e533)
(br 102
(k 8 19 0xc69872c2284879911172ee54c9190f322322a18f96554d0a18a69472923a4758555ec4ccef6545ec918ef05b8d73245563418c4387b1172dca90b71decc99155417b27a3ccb745c44cbd9774cc3bc7485da9aa193e0f69436553322e0999de225c11e2154cc8eb674c697b025e634abb9e25e355873bca1a6645c87a9a7755907797b1ae3a48b8f33366490f0d24bc7c93d26e19248c1ae5ecc94cc8b8691d2aa8f1312be8266bd8f13124f4899172dc5ec5ed333124f49b17b3ba634be917564af8c493d2a4ab)
(k 7 16 0x46c5f8e72aa4d43e4bb0751d23c4b08b72ea3e4d499531250c9b27a0e72eea68f12aa9983e8f11352665ac2ea5ed1757c78b02332aa857c9aa9a4f4789552440d2aa9a927a7446483e54d27a3c581236c681ec559ce4ccb58e931ab08b59972e63a4788359572a65ac8d9735ec1fc559971e20d655ca996b2365cd7b0759544c3c45d91b2262ea3c4c68d71c11e65787898d26ca98ef4cd59))))
(br 96
(k 8 17 0x3c4d516231c6d8988d5232262ab91b45c0f916e6349e85b84527a1844135c89b022443bc6b46353b22699ab20912c243d3322e3787888c8d52b2244508f14ccbd32a9a8488ef05d8d710e6a95325e6686359517b33407d28e6a9e239d57034cd51ae27c518bd3351b12216e5ec6992f3a49aa2e2ae3bcce9b12ea0ef0de1895d47519435412ca493e51c8b8872462a5573340be21c758d71463dccd2f42a631c530c224c1ae624cd0ba1146a8de0ba48cbd8d51ee3bcb70fa4d8a99890ea74808a5e89b1d63a58d2442ec5192316610e1bc488610fa5b8c49362a5314cd55)
(br 84
(k 7 18 0x4fc7c8db1ec2cc478872324f55709fa9a584aba1e66435c27e798c753454c9787b1c21c2c691b5543cc7c8bf55d171231d63cc324b70d22fc478af16616e6b8478d755c438a10a10ca2bc759563e45dcb59132c22fc6b8f943c2dc5785b843b167991707f0b74bc5f99216e6b8479831aea9855cc596b5340f6d68771ae2fc308d219b0de1fc9793b1ec6b9921561247787b54d8d55533)
(br 120
(k 8 21 0x5d43a4bab1a8b825e5eb4a154308778899590c25b8b32143aa660bd08128ebd93345d890989b10aa465173824cd7d09f01643098d21e5cc2a92f3a44296e9987d07d3bcccb2a0f34cc4cceb1a6464ab0635330fa31a564b30b72ec1f44cc7793b1a41e8510c2e09910bb6641e699b1234251c8d9a6668664cd2b27a4c898935c0bd156378b7334348c4a664d8af0931761ec8b8af13315e7789993609b4cc57b121d2ce8898af34d9511b0f49aeb18b9a2651c59cb58c6af627c6b8bb136625330fa2bc913542c4508af122524c68aa87d15b2b24d8c498d2aa28e634acaee2b2b78acae66ba662aa4fd170af1aa4ccbd4d40ef2462262d9630e2598af1222ecca9aa6953d)
(br 204
(k 3 5 0x1632ae384598ab)
(br 170
(br 198
(k 8 22 0x3846483490f1422ac8d9432a6e085ace91e62bc5995317a36c26c6c4bd3248c8749c9122184598f355c8d8bb09f2fc55a2e0491662ec2dcc71ae8782c8262638eb3121cc978b70ee21c4f83cce91bce11843e9561d65f82fcbda263bc2ac378d74ec1bd892623ac910e93063545e8eb2d625eb39430e11aa2f57b0c71d635c79aa62623acbf5641aa7089131245c75a320c710e3cc578bb3bca18eb19510e1f4e128462c8b92f074ae66a82087d0de1655304387b16e1f4379de4c53b32533)
(k 8 21 0x26e6c48c8bd1ae1ae3ccc917e2ec0d56c4308bb6ac5e9a636ca987492317e7244646497717eeaaae2be27ca393146c22645c7797d1d251db10ac9312ac7789b0d8959384c892313e51c779461b366c8c98b5fc4c47787b316d5b1e1c246430ace33a2f4262799476c57b0ab1420e90f6d8a62c4844c989593842aebfb1e758f09931d65ecd0828c559892dc734ceab23ad8b1aea98ac8f72261a45083c9922b26b83d959142988eb1f5330db0c8931312639a53ca06118e70959342696114cd6b1571591b12b26497d4ccc49170c238549))
(br 158
(k 5 10 0x3545c8af176444488f90ba9c235cb089134a2eab1a462be2ac8c821cd313e2fd5723618e56caca468b90f)
(br 105
(k 4 10 0x23248c59d7b2e662c1fd3f15646cab8db)
(br 119
(k 6 13 0x508e10c21a48c9e930248cba8358f30af5ac5d8c910e30254d5b31621e4bc4c5531532c2c585d8af17a43d5b26c3062f429ae64bceb131166354bf0bb1d64bc5788728533)
(k 8 24 0x12f5d46b89f4cc0631469996322e5b8bd1ae26655c6da6e1362ee354524eb25e27c7b8f31ae54cc89172d65b8bd5d426c4cc799171334dc7b91b2dc26cbd6342dc5e8a30be58c4f9171ee3cc4bc9b91726c758db5ecc9059a6626e2bd4328418c0ca9c218d810925ed333a4d880f26388713e2bc5bcc49a50f2184d89915d44fc648810d2184c897b15e0f65996e99a6e2ea3e4e0848a666c50f031c3095328e18e184c8aea708732f62bc7ba6631a87936558758bda6e45c7c8d721e5f831c2ccaf2a621d33045d63266638b31e65b83cc33a56cb0959292d28c9354309534cc9b17e1e628cd70ab1421952ea5cc7b89f15e558d717e354604a14cd891b69187a4abb4a34a5f5231f21c243c919e91f2c697522eaf8488f91aa45d19))))))))))))))))
(br 66
(br 144
(br 92
(k 5 9 0x9999232c5b93d1472ba234999ce9a845c8d142668d1)
(br 77
(k 8 24 0x1371553cd331e21d24d46d86d9f28989e857c269433246097927a6a8bb1961de0c1226aa94d1de3acac8f12342aa648648d52ee5e49b8f13cc578b31d444cac8ac97748c7592f1e22aa3084528e31a662f65b4748eb28e114a98fa2da2ee4dd3325e50c8b8e91e25e4878b31d63d85f95f0fa4f49b90f06497e2ed231e2438aa81553bcc391f2a6ca8d52da0d5555333247d27a45cb71f224645c5b5331552c29793715f51c266aa96127a57d432b2558354ab16e3acaf8f936ccd0ab17e4f46a8db0669aa3e465814d5508a5d4eb4ccbd02cc9a8bd44c5da2e3ace70f71de19a7583c4cd3cc7c83acf10eb0f71debf97e26e645632dc57465a1e1d22fc77a4626a48c6a8e9176739161ee43c7c9231d223478848ca3aaa36c758ef334a7)
(br 87
(k 7 19 0x1912aa5845549b90f22645d3507d1e25b8f911713311aac8cd28446c358ab166a18d13540b35ec558bf3522dcb18d128e17e2f4cc8b713234559354e72da0559e62263553314e51ccd3a42b24d4389aa39c7c8798b58f91e656caaa6a5083d8f92b6554b71963455d05ac558cb22e24d953523e45f95b3542dcb699a9e83243eaaa61c5890f1e21e648c2366a8b71121a55d5dc9e8a71a2778eb)
(br 94
(k 6 15 0x1d6ac8894d4bc99119a04397e2cc659793ac7b8d51a20bf176748cb1a23ac6d99aaa829d6b13245d3d029c598cb3ad350db33468ada0658892ea75ab26b4668d104697e2ece91940eb246668f7554ba8668d13255d)
(br 102
(k 8 23 0x1431de799663243a4799331163444097e0e7a665e4b195f3ac8997722e344408e92465d8db14e1aa36c798eb26607f2f65089f16636d4311629cab18d14657c8b8448f114645cc921e344538328a72ae5f857ceb14e558f90d114e43cdb2461772c6468550ef19236c55b2a29c7c8b19aac88878a724636c0eb2fc55881234638551a236c53aaac3a9a26e534999472c644c658bb1e607795f2fc8d1171fc5199211a44cab1f236d5d0ae9d60b311e2ed5513e344f356435445cf121e1f4558c90691de2665e4458ca6648b97e1e25396e1de2c4658b323e46cb18a71a245c878db25e784a184496f16e754c69870e95e4ac9a10ab2864bc8b2ba6643e8684ac8ea98d35ac8a661f4c914311a8b8a71a236d555b41e65847c8db22c2c644d551f2ae8a70538aa919171de0e91e29190f5b53d)
(k 7 16 0xe71a208d2fca18c75642a8690a165445c50af61592fc8f15d32a4f82785f05fabe788db32c748558f91d25d82ac22c9e8f60d25543eaba738e91f25983dd5d0b245c6393307d22e3b85f1962cc478bf03899d0fa2787b22cb7))))))
(br 84
(k 6 14 0x50421c2993f13155cbd86f15e698ef0eb32c639552762aa5d40993acbf14e2c5311c24f489832a661ce5d56d1132e535)
(br 92
(k 5 8 0x758c91de2da30a6a0f92623287914208d2867cb2a668d1)
(br 96
(br 77
(k 8 22 0x2dc8b0fa3dc538b643c16e565554cc228788c911a4f4ae9350f12dc87a260b72f47ba6207b8bd3545396e3a53b04c474a6643c9e97e13317a6a96e45c638899174d4658c619a7581de28e668f74cc658c727a43d554bc0d55549aa6631cdf05e85e8ba3dc60c279bd17a3dcd55546586a8a722e37c78a7a05d2263dcd54d44bc2e9a727a45c7b8a74dc6983ac469924f46a9371553c49a8f70bd4ed5721e21e2842893d1e22ae9aa464383c45e8c716e6a8d31d63a49313322634c788aa87b85b0c2464468d31d2ae8451e26689a97a29c2aa2f49e99a2dc89a2e5581147897e2cc4592f27a0c926e48c559a51a60bdaaa758d334a18845574cd14e7983482f4eb2ae2a61a44b8bf58cac90f55443c5e95d4ec979b626643c5e8e91b631cf9)
(br 152
(k 6 14 0x1492ee7049d875574878468757d5551131d645c53832469ad61d2ae9991e245d5513d0f1554758c95d4192778eb112998c72f25e995)
(br 67
(k 6 16 0x3540c903516e27c6faba22d5508a3546899a5f8778d11d6478558f108a3ac3e8b10eb0d65e8db32c1e2246aa8ef334899351ce53843cab16e37c9995717e1aa1aa2ac8c88d0ab185550eb26629c658db232ae845334a1)
(br 52
(k 7 20 0x1e632c758e726a1aa36c9a8f71d23ac55c918ab2f632c7b8e921e3ac4f8db0cb1de5e99a1ce5382ccd50599aa2f44f99a32c798eb1ce99aaa0cb11e29cbd1947c87b8eb1e63a47787485f9e63ac6d99a15645c4b8e71d29993b57422e3cd551331beae8f107886a8e2598e944c5545e9d632c8d)
(k 8 20 0x788f72ba17cab8df11613231c4996634426a738f71b62fc688444e71be1352b237d553723e4b31a21ee508f14cc7317a1420c91a654cef1b62347cabe5cc2353726611716c878511573c45085e8ef29c112285a5232aea7a1231b66a8750ef1ee2ac3a88d1d236c538b643c6882096f11614e4ec778d12eeab874ac636c8797a2da1d4468ab1aa1e63a47b8d50fa3445f8db104524a111246428aba1b114e6f42b8754eca18ab0bb2a622c5396e2b28c8e905099232c459171563a48d0e89de37c258ab11a17e2cca988d1be2ad3b22e44c5baba3442cc5d85f0b33dc448cb2f5330e90ab2f4b18cb1a243c6d8f31436652f554cd0d111a464142ae9de29236d3d08a1ce36c658d12f4eb)))))
(br 120
(br 154
(k 5 13 0x5bc08b54cbf1562dc9b22e1362dc5988b1d64ec6a8af27a29c30e7593d1aa4ccd49325e995)
(br 198
(k 8 22 0x1570c2324659410fa226558af3544c93d262262534d281d22ccac91b44c579aa4f4539411964c55513208b9413545389955434c538995344f56d1ce2bd630998992826aa763ac25e27c13e4bc611ee99aaa6497a17a1a49d8af2621a63dc798af1d64c5430baa7a5889eada2341d64c4bd3bc6488a19535a4ecb6aaa1a627c468b145c9e83b226d332f655c77b2a32cac8ac83e8ab1591a4209232c6114cd5349e8af355490af082654668bd0af674334798eb554d1)
(k 8 19 0x3ac77ada1495b45099d2f63bc698509491122dc5fa2eca8a992f13e16e69815c4f92f3244bc4f8890de3cc8b96e2cd330fa16e1f4691161d634ccc956aa93d14e34415e3e8d327e1591de9993f67487887a7a0ca8cd28646477a66a48d1143159675995541fc99845c225952eaa499a27e504af21e13b17e5ac8b95f179334579755246882595910e1f465b32aa93d5b443d6305d2d61bc5f8a1126564648b107b16624c2cc9f52421c658c93441662fc648778bf225493355713315e2dc459592824f415e648b30cd5349e95916e24654c8b5249b35410f2824cd6d3540d21c46a8e75d53d0578a0ada5dcd51ce17e7b8ef1a6282344cb0d34c5550cd28c27c1a4d88cd1262ead09aa48c73aae13d10f28221cabaeaa6843ca08d1355551ce1ce57ac60999631a26aaaa9d81462dc6a99a8b8a71160d2999363ac03bc9b1d2a99a513e6b4978f74cd55324bd)))
(br 102
(br 158
(br 80
(k 7 15 0x46aba37c2bc7b21e46450c8c98e45cd50aa83f9a64655d29215d15d684ba9aaaf95621e37c43c8b8f32fc538574d53421449d9312ea558eb21c0c721ee0975354db0eb53412f654a68921e4810ac8df1166994311a464b1)
(k 8 21 0x6a92322e1d44faaa704b6813658cb316c518eb21e37c8d06f93b2b22ec5b9aa694ae8bd074aba2f4758f35543ac778ca448b69232ea4dcaa90f2ba10f2ba6a8f31d64f82cc658bb3548d07791726eae87d18e43c7596e3c8a18d31f24c4ba96d02aa6ab822dc8c9595743559927e3ac378f25582243555f1d61d55534a4641d4234f334a465170379121147591637c1aa43c8d0de5d40b643c379aa3cc758f25589188b8631de48c7921c45d2f0792322242248b22e4f8ae9170f25b97e1f245c9b8bd32a554664b6a460f2234aa9a62dc778db29c0f32cc539f20ef5d4aa917049322564f315d27e564b69992ac758f2288ca8759635543cc7595526e57c77b1a5d4a196d0aa99143cd49951492fc3dc6f9192866545b8ef1e63ac6db624482348c8ef1e623255959574791a42da535a517a11aca834cac9e636c658ef554879912042f426ea49311022f57532a43c7c88b90f234b1))
(br 170
(br 104
(k 7 19 0x15914326eb18cc9de17a9d8eb1470e157c8d8525233bcd88a39d650c998758df1662ec28a7645dad1632763ac63aa615e534196708eb2f5770bb0af14e2ecd30de438f30ef2fc634cc9332763ac12328eae824651db15743fb2a534593cc6f8e123417e1046b0ee2bc148511662348106d8eb10221ce117e6652f)
(br 64
(k 7 21 0x15e0a45592f2662ec9b0bf1331ee4d9431333b23f8bb2f41344685305332c379c21965eca38bdac655ca194d014ce12daae9c14cc3a46f11725e599e636c384384530de2ccef0d308e18c2bac79c12ac2342b97e32c6d89f1666f8778d30ef1241632d65d4558f654c3f8872ae6f8530ae31ce1070a2e3bcf31b6534979332841e62f4658e1156518558bd17e2d8df1b61c25086d8bd34c8b)
(br 109
(k 6 12 0x43ca68d522e0f24bc8b9562f44584ec709564bc8786a9be4d84387721e1bc3f83843caba164459990dea992f2845d84d8ae9230fe55d3b1d62a637c5e97f58c3d83d9424bca7)
(br 94
(br 69
(k 5 13 0x18d2ba4bce087486f0ae12db114617e2dc5b33258c558749432323855705f8c2698eb)
(k 8 19 0x8f08d26e5f8ab87f28e2dc6586f0d223ce10ab2ea16e3bc9d8a392f2a648c55ad645c610a190f5ac3bd873a4a70bf0ae4bc708c91967041564691328626c45cb386938427cc91ee1de9793b0c70ef3dc65aa6d889885f8ef262748c90354978ab184348cb384d29530b2d8aea998328831de1bccc8c71173a45b8148d51662fc3858d1a44223087486513e4ec4ec978651ee0a44fb62c6874a2e648591a6bc85386f1961c258445c3dcba8899196ad6b0d6a62a9b629988b81a4e129c65a8e0c2584cc9632629b817e15c5b89f6c53311e29c385530d228c558bb1aa2cd3b57417e3a497b621364c4b085f89b3ae5fca3b62ba874a2e07b8e922e325b14cc3846aa6e464698378e951d5d07089f1ee9986f06f14c2fccb54c1487b8cb0bf2862cc5d9d25391203794e20cab18e2ba5b8bc8b71a4448cb15f28e2242493112f2765acac95d12f35a5d451c4daba31a5d5536c533324eb))
(br 85
(k 8 21 0x17e32c4645b8cb1c217e30aeaa48418772321d23791708d08c9925f8cb37d5d116030949574d89c245c7d1660ba98f23e6494711a28e8d90f0c26f876d5d2927045f8309491ec4692f0439bea9a6603857511a6fa92ac81044685937c978d53a435437ce945c9b06546134a32a6b44f88d1be14445aba7094e13332a32470a9229251cbd9192620f222ce10e14eccaaba50843c658631666f86f0379c25388b34c13620cd28d0942ae8790ba89f142a489b91f28e0f63e8a109b17e27d53574c93ac05bb625e4b6a6647c9b8bb93713326e3b8b326c69828c8f86f1661fd6d2ee1e547574f30b707093148c75a921132a665ceb0a99c24646f9973062dca31aaa38649231a66942dca391a9b8384a399714e3f88b0c235a54ceb1469d8988e11e599)
(br 121
(k 7 21 0x10e3245ba2e3ac4592f117116224438b75b445c598bf55c18f6c4bda625e47596d026d8f0de5b53330e27c3f83098d13e11a1fc6f2fc5d8a32ee1425e4c38692d63544f97711e70a7622e2f6998c387f4ec16d3253326d531661d622cc39730de2cc1d6379172fcbb96e1990ba714469952de778e14dc2ec5795734c3249996b0d232c698b71660d52cc5b96b4ec759530b30d23857751d5d)
(br 91
(k 7 20 0xa69b126cc90449923555d11e0c90289921e4989de4ec7b81e4979de3dd3326c43c708651ee65825e124ef3248c9d61a47d0de13b574cc87b136598524518758d51bd332fc6981bce11462348b06996b32a309a533222c276879772464dc28c9b977246378d3116ae94e0d319223c4586f57517)
(br 204
(k 7 22 0x709aa8b8eb1231762fd570c21a51171d23856d28e6a95326e14ecf86ab8a3bcc59311d6ae86a8b222654c9b98b02fd133166a8e155cac93127c05927c3db8a1162ec749aa38453a7617e2ec1245f8bb3540fe5ad5d3841beab97b0fe598a72349785f9570f62ec3e92f13e2922ec378cb0a12bc7795928e6a8378770c2708a721c2ec3bd231631763acc9143384539530890ef324bf1571c29b85b55d2c654c142ae8bb1d26aa764bd95)
(br 79
(k 6 13 0xb31ee31c5daba2fc2fc890891842342d87911246457821c758f72fd3322e1126f87d32419643c37aba708a7)
(k 8 20 0x1122fcca8bb11612c308308778f628c5d84c4b69ad0b21e4289de3e8d33240f61bd5d3841bc4d88b2321361fc7b992a98a701d4ca8d3574af1230c21bc0fe4cc8d9be599aa15ca98bb0c909b1530c26a9d25fa2e2ba224378d30fe28c1dc2c9aa0b21772fe44c7b2461fd5d2cca985714ea38458708790b311632c57844ada704708bb5742c9aa348116384538bb1968ba9232a5843788b06f1a632caf17601bcabaf61ccc9116d887f2461aa0de48db11a6578bb45c5b4d086f51c5389186faee2fcb35748d03d8bb146284cb8309a10b2ca91a54c2245d87b35437ce116629c2ec266d883dc6a89b2fc5d95f574c91c229d8d4ec07787f1462bc6a8f736238575324a3830a1ea4a5e01e4308b2a992f15d15d2923ac6326cbf17628c34c378df06f8ba1bc459b1149324bf1761a651c878c26a8284268c90deae9c229c87))))))))))
(br 166
(k 8 18 0x8c9316c4694d88b10d26e54917a57c50c9b97916257d9110f1be124518bb0db29c589f2119162698bf3445742c82c9425e4784ae9752f2284708f94dc919b9322ca84446348ba926857505ed495d4b097728e0b28783c8594dc5d55f694655b91c134a50cca98b1612f202a095491c24d992344354708f348c17931a6e4451623bc649235d4ca8888c932aae9423e82c88d1424ccea87d1921233164dc64bc25646c4ac83a19248cac88995b292324a104906260c7b95f2b244c698450820eb4aae80c42c848db11f4c91e129250b2ace81e4d4a922f41e41e5232e662c5eb7222e5ac2a6558db28e27c449be648778c95e445c8787d57c37cbb95322e8c9911190bf2323092f3456d)
(k 8 18 0xbb9de3e4598e148c1924ccc198f5b4b190f4fc16e444791c2234458bd08d324784cb1662ee778d28892f23250f51c2e626cf0987325530468b6afe44c249111c2d285b83a50f2f6558ab9135fc5ea8e0b691a445a54fc444348890c25f95357c36c5d8bf08b17a32a524449362cc4cca497e9182dcc91062cc458df17eaf8708af16ec383a47d0c2234458e11be2461f4b32ad3b0f08ca9233363cc9d8ca8610c41d324d28918db2b22ac7487986111236c5d8b73247d4dc384f0830af631c9989d9491a50b23842ab92664309330c42e6cc89b8709a12beba9133164ec46bc2028292248791660c55f1de2465253b147192704919591b69b84587738431c611f4a1))))
(br 94
(k 8 21 0x3488d1320d226426cd339c4f41a93536c5b4ce86111a664e919626a8c8579a26c416b0625d5e111ab697907a09b1162dc6586f1c432cd10c70491d22ac5b936344659121a21c5375542465b4a393755412d9d1a24785e56d0d20610de29c73b32332774889792c213e354738d311636e01105552ea9a9c21b62643089a9aa794baab22ea234d09990919c26849baaa5645d4ac9554f4a691958c1c21121645d1967244caaa2345553d1a2758266b685f89f09b2ac26cbb10e2bd5511a4f47c85589f0d239c7c96637a224ef132564d509a8448a75b4408990923855536c1329a8ca1bd112b68e116636cac9a29d8804e4aaa5d4ac8748eb4f47ca6218b2f247c65931092b69551ee384c9)
(br 157
(k 8 20 0x13f2be5ecd394131ab69950190a2648deab222c4cc8906131a22422c49a1e112a095f16d6642248f2b28987489b95f2f639c3e9551124d9761592263dc9e93643c4cc3f84ca1e26664843dbd564bf0611be21e5d8ef23c07f30663c9992331aaa90f3bcac9a213237c689594dc1848798d1a2a095e0616f45f93d2840f21a44397e1f454ca08888790a21c4349be4f437c36c998fa649360450c23249e97e31aa095e04d95f324738bb5b48985f91a5249b93d5641f49e942558e10f71b61126949b90f3bc4cc4387f21e36c524879372f2ac87ba7a508284af1c216c6102fc738ef4ccc39122348b2dc0d2878bf06913322c5f98310f504ab9ce3e4748bd8e9155246998448fe0fa225570ab1ce1242787f11a3d93618d1be39c79aaa155352998778e70c23e50f23448c7f07f2ee2fc74a6e31aa095e26626e46ab20aa504ac87796e1e63bd55284b3)
(br 100
(k 3 5 0x53467487a8e1d29b8d1)
(br 172
(k 6 13 0x37caf97b18e27cb316d2fc2fccb17607d2f65b44d9ce31c4596e0fa1bcb997922237c33a174c71a626e694699e12dc459421846888d3842da47c3a468a1ea39492e64d4a6870a6e57834234caf2853d)
(br 112
(k 8 21 0x32c44ce709b1ce24c3da822825cc5b26e1964dcad95343c21e1fc2a9421a4870de34c59c7388722c1f42d88918434c508f70c70f23dd6711e1041263e8411a61bc870f722639c9b08722d5509989f2a651c9f9373160890f6658e744c4388988910e348fa1bc5e4a3869a6e10f2f28988755444d492844cc0fa174438ef32c5098b55446857c2295521e50a824fd671be22c28e27c7793f2465e4cb184ab08703a19629ac58438998f2aa94223c4dc5b9365782e91108795313e89ad657ca499f163222579d22464dc0ee2485121cd1)
(k 8 18 0x1363a63488d89b0fe1a4af91a31e60c8895f2da6a4535575ec4f88792629251c4797b18e3e4a0ad60411321a4db09b11a4cc26c8b39c7b80dedeada654931bd32a2643495f0db1367390e5f85b43eabe45cbb19619650426c5f9411a2738688cb51c4f8aa8deada3446392657817eb687d1cc438699352bc1127b87d1a45b4348f92342826395f17e2bca39362822fc308af1a66595628e34c5f8e722e1bc1365f8d31ce4490f1f211643c3c9871365996e2ea6549a8092a0b2a32d3d2f21561f25b8e91be2cc6f50f07918d65d412be0fe2c6a095728e658fa2fca1))))))))))))
(br 154
(br 94
(br 76
(br 92
(k 5 9 0xce9612665e4be95b18738aaf8648610ba2be695e5574eb)
(br 109
(k 5 11 0x17d11e1c4458911864dc6981a530cbd8c95749f8b12fc2fca7091644eb)
(br 50
(k 6 14 0x1c44594327a6b8608a18eb1a6f293d1047889099115d06b97323eb59792ba2ba35c5bb2e24cc93ac3bc2490f34d5905ac9993b48cd71e23ac9e8d208d2fc112644ef2f644cd314e35d31)
(k 8 25 0x6042f8deafa1232be1e93d644468bf0c089130c3788d22cd70c092127e5f8831ae758ef15d0891d629c77b3a6485f4d71d63bda906198132cf107b88b106789790555775742325553d2feb584888956c6055f11e584bc8aab22619131762bc6b8eb05514e3c4aa9929d86383588f04ec6b26623c879e24984888f2324591f2f25f8bb0ef0f66945784b0149e24996620c449130c71062345991334c304909ae3ac6742a8a732423c6989f93b4f4f293314ec882f62cc479864ecd29911a6788c92261de758d75542ba4cceb10f1e248c9e82345195d21e5fd9d27a35c5f30cbc91722623e644898d71d634c3c489ae6a98266788879d6619131ae48c8baaa65ab22b20f651ca193f24654cef22615d2b254cc327e3ca112304250aa649d635d31))))
(br 83
(k 8 19 0x19912555172464ac94d13d6744485593d5d4beaba026c9b8a10615657b484284aaaba2ec9d8c139cc901aca983d86b1925f56b1363ac4f450956ae9c2638f1048ca112e5649e84f56f21c9f89f16f2fe4f44f93f21e55aba0b72d62343d913242878195472665b4f13accb031c3511215e4b8b30410ba1fc43956ae9ee1212aa9b85086b10e48c619ce157246739890551c248c6489188b2e498aa62fc39d7f1fc4c45082b244d370bf2fe9e865262554a1192ae87597f4841c2328d250c6f0e7246554d99590c328c888b6972366a99310e767c8f1311a51422e4bf1929d875a3e1315e4d895d4fcdb)
(br 69
(br 92
(k 4 6 0x2fa18454865111030aba4850f0b74dceb)
(br 152
(k 6 14 0xc111a3c410f30cbc9d635c708db2fa658a109b99f28e63cc39d6384a6959312644575e55542aa604dc99127e6d8f113f38465)
(br 50
(k 8 23 0x1571572b6534de95d4fc5e499a8e1862ea484893222a5530ae93f08269cc12666453b1612f227a45d5f2e64fcad9750f61aca988727ce70893dc2a8738ae99129a58490912ac83492113724634ca99131172f29093b2a4609360d2604908358f71a647c309130d34849d9525f834a44d5d152041226cc92122e608898bf4cce723c2b244d5d1521ee12327644ce7574692847885e4beada21e51cc085fabe618d71a648c8b8db32c30c918eb1ce44ce1)
(br 80
(k 7 14 0x57cbe9331872f245c9995b39d131c20892e65f5132f248c09448ca996f28e4653d3841c28c97d2464dcf757414d2f2488e097d57460a26aa8898d72be23e4fc9995323248d5d1371ae30ea992327e4cc4857317931a695552b67386853d33270ab21ce4cc8b9372a67886d8d72fa5545f49e9ce2b64cc8990f13d2faaf9822d6604f113d332554ad97d3853b)
(br 101
(k 6 13 0xae8eb1ee1c236c7b8488e11a689aaa3c43c4518bf2ea3dc6dada1ee0bf3ac918db48460848ca921ebaaf20af8a997910ecb9d635cc31a648c1c4e122e36d59)
(br 68
(k 6 15 0x2b217f65c3d97339cd7181332564ce8ce91130cc484a302574564b99666086d8574c69aecb8c68f76c4332304349891224f502aba694f2959355550db1d6624d88e704ac8975)
(br 71
(k 6 12 0x26c6a9750aaaba5d4549192668993b1823c4554589191822b25d4b686d24234c588a33c4709860e155422e5749eaaa909751521571ee704e14640de1ac9f304d7)
(br 65
(k 7 19 0x34cc89531aa4645f93630404f17e11c750de2da409ce15ca988c8bf27cd7029136354551912423846a9220488410e26b9ce4685ac5d8bf4645592332236d590be9912be5e44f9572e66b8624db13e758e15547887389b17d3021ae28cac9d6ae8f10d527a70a76011cc11226b9ce3c46a8ab1c248cb3)
(k 8 18 0xacaaa1472debe981484e71c23dcba8234389ae11a5646a848aba1aa564ae8d211a548d60e224469a32117354f10db1ee34c78a3e15d3546b8574b79ce898eb0a936c4cc69921565550ae93f3c53b2fc1561bd131571865d447113302c893f2463dc788644bf9ae4fc78a7621e44ca393d27e758388a312e1d41284127e354e12cc2daaa8b68e1181574a18d3322354485550f423e1c2999ae34c70553464468c11e22aa2346a93d3022ba4fcf11829d8a394317e43c9d93306a8db574a18c155446890ab615d2ea7394311aa9a261b635c644c08f165c1c45f1a6384609755642aa2349baba304998f13ac9b)))))))))
(br 50
(br 112
(k 5 10 0x13f26639c89899a864c42663d89f16e2e4738c226630c3aaf231a5088f)
(br 92
(k 5 13 0x6d85b55d0970966049d87f13e2663d8a316e1a85d39c4f4ef)
(br 152
(k 5 11 0x15e2dcbe9a644c3249d91f27e6d871142246112ae8b117e6445745f9e236cc315911a8b8d7)
(br 52
(k 7 18 0x13b232584be98645c55c1aeb09863bc788eb0d74cc8cb021890e264cac8ef604879552763ac34cb685d276788d89812763acc12ea36c44d7d15b2763048993d2ea554a15740a317e738eb0cb1d6dc88f3226186985f1bcbe9b108f4845fc5197d45d79)
(k 8 17 0x7b98121e6b9132fa3bc2b2316c09d644c438ef2fa0c8aa8e71ee1551ce3dc47aba2a4190918c6991564469ae1ec411de998919332b62ba5f46094314289a2e1332ea649e2222222649591e25f43ac788ef15426c2b2ae9a52fe6b911312645334ec3c4b6890a663bc44845c249115b4aa8cc9891de3acd29550c244871574af07882921e1de43c9988d26c388ad877aba479822fc2c8a91611e25884f55d3225d489159284c30e716d182759330eb099ada6097d0389825f4d2aba6b8548d32b22c4bf1331d656420a4212335c304549ce4783acc32fa484699171b6658a15e44cc8b84d0a698657c8bbca1de3c475a7a16135c9d8ef1e2bf84ccc886b2be54ca396f39c7b8f11dea188c9fd5e5b1)))))
(br 153
(br 170
(k 7 17 0xd70aa739b10908489aa28ce70d29b14ec639de1e5244a15741ae28c4ec779661de4b8831562844daba1ce3bc8bb1a6085184d8d717332e30ce7484d2ab20831124ecac95717d184e73ac2e65bd5936235623c5ec479867044d97f4ecf10c8ab25e4d28c1362584c90d52462ba22451ceb1ae6191732c43c9d8bf96626c658ab0c20c24ec558c93dc2cca30d5284e1)
(k 8 25 0x8796f1766186107f11e644908b66b81ce584b99af3326256d33aae8b6afa644908f71bc1362ecad9ae3bc6392e0c1226ae86b89b1723bcaeafa6449090616639cab09d8e735cbf1aa16d3ca778f70ad96f1766245b4f72faae99135c8d0c897517e54c309ae758ad8bf2fe184f2811a1bc3d88f1ac43ab23dc9098650cf1020cbe9753855d1824847b8f11d6658574a69a15e4de9811aa3c40e7094f2aba354788a393b1862f25cce11ee5d5132862ba2c4564738d72fc8992156c1aa4855b1ee60461674a112321e3c43ac814291ee384ae81aaf21235e43d97d32c5c86b8f71ce384895b4c9))
(br 120
(k 7 21 0x9b9992e66955913b28e48c7bada60433213b26c599375653d01288d1656d09d9234f4b695b30651c8f13d5555d05ac5f32e9e9553ca56c1845fada6056f16d5d49098645c2fa5d5231de51c5f81643795b26c5f88f2aa0b25d4af564d313b3242ba61b621551668b85b8baaba1742513d0d426e5d4c30ba478bf4c4134eb03d95b12e9196d3620872be56cb996d12ea39d62fccb)
(br 96
(k 8 20 0x9d9ce6b97d23231c778d31924c43bc69919224348324931a67b89b1aa2f22dabd8b6ade5acad9472ae224d8824248c9ec0aaa91926e5f58d2ea0bc9ce489420bf88d35d571de3ac1bcad8711462cce75dc5f53b17d2261c4ba8a11ae36d31055c659de3ac65ce7634ba91956435c8c8db0d72ea9e9310fba325d56d1d6c08554a11661425646396d07534c519de3ac6586991f1962cc4692e2ea1245191e4642c29191328e25cac93b11a694d705097748c3bc892f62cce70490aa2857d574c30adaba4fc5645192255d17)
(br 119
(k 7 18 0xc1a764f555354598e117223c4486589b1668c8e70f734cba8794aa9c2508be98327698854c3a9c234c5348d0e11a6354a12eaac8ac93d18e119674aa93d13d1662fcbaada0e71aa5cc9ea6e43cc1ab26187093f2fa988eb1594ec17e27c4d2aa3dc4c4893246f)
(br 84
(k 5 11 0xc21ce50870a2e4fc35ca391326e3025b4e711a3ac3ac6b9962e4554378aaa6e5b49195745d21)
(br 174
(br 100
(k 6 21 0x35c4f8db1ce0909611ce1ac492aa5b4888d31b66041465e4d8921124c08db0949b17e2da39caa8b23dc3848895528436caca76142988cc9212246f)
(br 190
(k 5 15 0x1792463dcb09371c212153434a2662cc48889611729d86bb92604988c4999555e5)
(br 80
(k 8 24 0x5346a8878638cd9b69b9732b6488bf8252ea3559917919d1aaccb1604a6646a8705372325e4f093d30c9f89ea2eac8245e531a684e099954c704bc95b0892f215b674bc89af2aee0c69791b6379531749eaaa246232554388a38712aa2fabe2fc5651f0bf15748c226384cc9866253719927e1a4309212ac2b26a8d731c6d8de7b8674de9993425549e8c58db1bc64cb997f33228d1715514667d5b1472a656d7544cc485e5132ea2fc4858933228d770d29992421859d27a3555939c2fe684ba98f246ab9ab2f65dcc189ead65e4a68ac9751aa4f51313d2ea35466d372f6a393f2a60d70d4e08d517e18f4f4af97906a1ec559471b626e9f8de7b8908bf0bf27e36c35d1718663cd09894f4e70e11b64fd736040e73ca5543dcaa892ce98935c24c709b627a604bc8c49ce3dc384739a12f2af8f0ab261a760424f48b8e12225c931)
(br 109
(k 5 9 0x19b0d225c7383a85526c2443a97e32c9889899b13630c8b84909b385c1)
(k 8 19 0x224d88b096d2b22c24d8712a60af30c32c9f2a6358d8af21121ee6b89b6640e2148890de54c830b09535ac5343899d26c8f13d2b2226585833323dc5196670835c384b0989174a693627a5644896628c5f9ce0be58427aa395f037ada4f4cea264dc9f95907554ce10e19a9674c49611462fce76042da44c25cb68921c45b89eb264ec909aa154332b58bb12e7044ecd50d50ea4d89e86999f11921e54c69a26708f723c634ab89121e704e49211c45ac1d46a87121e4849e8de419ae26e34cd894712231a6853d14732643cd58b6a424f4e71ee28cb308108b9aa7397e1ae384619d621e1c4758f71ae2c2684898712da5dc418a345ccb1b13b2174cea62aa817c3388f09e955204f735c28e4849ea1e5cceb1aa2b25ecd88692422042a82fc3aa2630cac93b11e2cce71593ac988de2b217e23c5f0ea8b91a0b693d604489a50a45b9a931221e6a4c495912e1a4c317e2c25647591a184b9)))))
(k 7 18 0x51c9b88f9870e25bc8994735c55851cd72da2fabc9371792f66c4c0abe564e71d612328e4d9662aa5f4ac91e23423e51ceb1b66588f89e9ae2fa5345e4389231766b8ab97329aac89e94d30e604bcabe73942142224b69612e435c5f88f9472be4f4a13545ecba8893021561fc5d97b284224db1922aa5bc648b9993176aca6e48cab85e5612e517)))))))))))
(br 112
(br 182
(k 5 12 0x39c6f8d30d32cc6b90f19d0bc9ad2de999772be54cab1a665851cb995f685e1063899a4634cab93635cf7)
(br 87
(k 5 9 0x1232b64ec5bcb59477853d3325e46844cc3f93718e7baaa18631da5)
(br 192
(k 6 10 0x2cc6993d09133a4f42457f13d2a65fc4f1132cc31c43aae9b82ad373064ccab93f5cc4f49985985d3564ec5589e8f7156bda6e5cde1)
(k 8 18 0x5ec6989190f2265ac43d8322e2ae4f4d4abec58899755dc21e3bc7bb161ecbba6e27a9d81ece72d60ee54c9d95b18e5087393326c6846a4c59552853d10e0a10e662c63a26c18baa4626623c3f8632f631ccf87782f22cf715b11e1543491734cb70cc877887226224638b70deaa93613f0de43ca98c60a99228998e34c6f88b09eaa627a44d5f17710e9b94730c3dc9e8c34eca11132be67c9986106d13e618cf98e2aa18577051c4fa2638a695791deaa9233624f57f1555ccb0b06558584cc9ce1fc5ec638d322e63caf97f0a16a5370d351c2ad330493327046398337a3086f5b1342316554a14f4b3021c3c8fa30c4fa2634c5344589f0a151d0f1a114291996173166ce8cb09ebf27843795326634a22c3884904534a5ec7b30c244e083b9a51ecab16613344d732fe27a5e4b997f6a4cc94218559))))
(br 87
(br 111
(k 5 10 0x18f3065ad130912f62ccc1a7660460c4ec3d922508d713b2d65ed5904891a12d33)
(br 157
(k 7 17 0x43c7b9330999764d8c905ec48b1eaa9232ee18488856c3f10e4dc2aa5b5bd26e6347b8f11f2bb98627a1de1a555264bf0e716e3242dd8313e1ce898aa8611325b48d35c5e4d29375642f63e50f0fe2da5f9a522639c44c5fa6e6046949bab25981e63dcc1986554cca7a2d61e4c0a261861ed5b1774dc5ed592855d)
(k 8 17 0x4f55d1ee15639c3c437936ac83243255d584b68898493621f4bf84d8d72dc1ee6256d575552329991f2920f116e6b9191a644cc98999211a644c7c90f1de4656b1131325588997726e6448c9365ed470aa97e21c3c8c927a24264c9e9e23e4618909e615513e124184b72fe665213bc10e5cc6b9131f2aeadaad84cc7b97927a644c389b1de5ac59a42a180e25cc489912f2aa8f915535c11a115331e243cbf91f564919370469752fe1dd5927a44d5b4843dc998b71966040d628e3e86108a738f719630d132b232e6aca38ab1ee30c2ac61973316ac95b4dd5d2841e2324b9aba46499858ada3e48782656b12e21e5e473843dbd342cd9a526eae9335653f)))
(br 157
(br 159
(k 7 14 0x122574b68b095b3363dd890ac8f75b456c8cad6c788c8c083c55f5756d34a15b674b68d7232b5b1621e464e088d63416d34a244509e557c8798256d7915d0e0ab26046d84d992b68aeaf2c383364d9de3e46d8f71be6358309116d34a5ac48b1a3c57f0b689934a6c4c0ad65fd91)
(br 189
(k 8 18 0x12e6187f1062cc0fa1b5552b25b49b0b331260c30cd2ab22b2b59613042fc648bb9365fc48c7b95960406912e4495911e2aa5b43f9812b223c912fc6c4bf93678a661861ec6d82ac9b97930d5f0fe3046f8b682dc469225b4613ce2665b58b09b9e2584468692da619791873624dcd4979694bf01576a43d9474f4f11f2619a52262da69c2a9be2da5e5832cc1664d85fbcec0862cc09bd3c4d29795645b4ac9792aa11111a554bf2b24d992ae86184188f12e2fcc110f1662fe78a661ee1ee44cc30c336c3f8aa9792665f8aa9892ac0c33c53d2aa5e4739132cc69cde87b0d4a6ed295537cac8c9574a1)
(br 188
(k 6 12 0x61cbb8acad65fcd78ac8c90ef17e508df1ee6bca3b021591e46b42e9e10f22b21e47d2841ec28460922665550e732633a65c3ca6e4cd8107ba226656d0b69552fc6087b0a2648ac99f332604d89a560d5d)
(br 191
(k 6 11 0x284af8e734a2b23bce098108d2aab6977306c68332ac9813ba694bb86a4ceab251d6d30cf116d136794d69572ee56c2d66945098d524599472ae5886056b2ae336bb8ab96244cad96130533)
(br 187
(k 7 23 0x37c878b70f66b84ccb726c464c895521e418788999822c4a10f11ce2ba2ba1b49b37c26e52426b024c8692fc2264c8df0f63241e24d8a14ccab06b9130f239ccf89b1ee1f4af8c9574c68aeb024dca19493225542fd6b13e5d837c509813320d25faba55cc89660f71be6b8ab9811370b08df31300aaa0aaaa622ada60434aba5f8134b691a1e23bc6f991226a99361991e25f87b2cc44c6f8f72aa794a4991284c3)
(br 193
(k 7 17 0x15924663454c1762ac598bf61cc79475acf109e982585572b60df38667c6088955469cde99f24655d892b2634d89990c6ada26cabb02136634c3955332564c9087957624ac98d36266455d812ccd28ac98d3126046f90f2855d)
(br 181
(k 8 19 0x1de56d5721e2be3bcaa98930237c87aba1812b2ab8ae8adab2794a498615f2466bc6b2aa1c49e891089a6637cc795f1226b93e608878a11de5885743f942558c098d30e28e56cc31ae44c07f2be7887d4f47b93315643c89aba36cb70c58833466095b08d21e36d5d2665d8244c088d0c6ae82b2ae9b12b6604489133ca58461222998a496121e5543c4d288d2443499131a18123218cf121c990b093d2be6055d3226f8aa91921e644574c88f1245890aaaae4cc469911427785b44f448aae30866464ada2aaf49a533e244999593022669195f574c32fc03fb1a4cd5d0afa7aab99135c778605e70f66ac898af9a52aaac99130cb3)
(k 8 21 0x55cae94727a64430e3c59d02fc59b9e6ac7b9136755d292af83dd331be48c7783bc9b2ac3324cd8f04695d302608f155c2b2674e09992aa234c08df5755f06134e2aa122234c11e2abb0e1876b46b4e09131becc86113d3926f4ab9e2464afab65f8e099930264cad89b2aa144468ab98713656caa89f1f49997617e65cd798912e604dd8f72aa0943e8a3a665b87895f2c47941beae87b1822345bab236c1be69cc7aba36c9b226246784aa9993bcc90a387d2666ac4d95511aae8ab95d37cb3012e4f98226c3c8359592cc1ee24c4f9e25f8dc8db555571131ee634e49a92b26041362ccf12aa605930bb078955302ae97e2cd5757c55c17ee2aba24637cc3936648c39592bead855c9991335ac0a8e618c69876456d))))))))
(br 187
(br 80
(k 8 16 0x1ab13662c2797b2a62baad8a19a615b0ba1f55d37c7c8f70ae9361ee2fc3dad61331925d458b3a45c1f4588ee37d5b09331c659ae2264cca69472325fcb98f12ea1be3e5370f91be31c3187b56c08d2a65d4ab1369b8cb2d656cef30c2442d656cd7312789735245cc778c599116b0f67b8f91ce37cae86f9bd1cead8cb35d5705652117e6b989089921574c49912b2738f29d13226f4a19471ae0faae9ee1e254cd29de2ba6f88b8df3125757b12155d55)
(br 119
(k 6 14 0xd31226643d8cb0c6a6e5e4b5a425fc136ce8b3574ab81ee2463dcbf19626d5333eae9872ae21e55c59a8e56c28e5d464aba55cc595b5bd6d)
(k 8 21 0x5546f8f70ab2dc5d8304638df176ae93326c878ae9432426443048baaa2ba50cdf2cc7c85f8b70fa1ec5885f9872be5bc3e89995f24c3d9ce31c7c9911be0f71e29987b0df1f244c7b87b57421e4987b1665d4c8aae0f65bad62ae1ac5987892332257d5b21ec581322fcb58ae97f2d62c87b0ee2f8b73c4469173225d87b81bcf11ee9994722e37cc89192ae4d85f9592421ec878b596e1be4d88b97617626ca39eeaa9ae0999764843d95b3c46f8f90ab0788915657b1bb2e661cd191735257cad8f71f2b688d0d324c5b84cca49e247c7c8aa8f723e3e55d1331f25b8244f156c1e21e553222baad616b2f6878f937cbf0f91130f756454ca38b75b4638f95741647b97935e1f47c8df3569985b4bf0faab9110f71f24dc648c11e22ae555595fc9b07c90f35c5596d04dcab8f2484aa96f3c5592ccc30ab8c9554998d31ae1ee17e43caa85f8b711ab68d7166619e245ccb)))
(br 197
(br 119
(k 7 15 0xaba6e2acaf99918726e55d8d3821552aeb59029a55ccb091a2d632c4d87b9822ad532fe0c92a66944696f6755d1532aa6ac468c10879ab35a5d533246ae9830bf2a660c55ae621cb78ab953087a66b58ab5fc48d5f15356d6d)
(br 77
(k 7 17 0x564af93d3c47b8db1923cc739230c8ada5fd5b13d1ce244afa860c934aae9b123448cc891919261c1f4c898712ed88b154c2b6584d296d57557133024aba55d6d5543c4ba9111f230645c6daae2da60c6d8f92fead832c4b9552f2534909b11f2605232aeaf8af91947c5fc8f99735e21caf95727a36d530238c93225556f2f25d4a997f4dcc3)
(br 89
(k 6 12 0x2de4842f663cd5aaa9993708997b4cc919ce3e479943045cf12aa57c7c93730c87aae21e55c4f8b695739d3f)
(br 80
(k 7 18 0x4f48b96b2e6624c89bd2a62be565872f20e754c2d6618e7226aca1e17f31e43cde98d54cb9a660f16053f0e726661c50d7309eab27897953424645d3d057c5f9a93c46d8f30799226ba7aac9a515f21e6f4cca264ccad839c7b97934a89a6e11f13c698ab33264aba27a4dc6d88f2f61862424585b1e232c2c4458e72664645acb98713058135c8baae10f266608c90912fcb98ae8b71827b84dca19532f219930d7b634d2ab255d55)
(br 101
(k 5 10 0x43c9e92308b21e4f5570b717e1ee57c8f92308b21eababa36d6d05d9e245c6d8f312e6b8999752de34d13)
(br 107
(k 8 20 0x11712158422e184c6b02af84cc3056154c8b8c3abebf88b95f31a35a30ca68912beceae63ca4cc9089129abc82f94317e09139c898f724250c8b1e636c618c911f2865e4ceabe43d6f048b3a2349e8b98c32be13f6749eab278ad609e9e2584bc9a511a48ab61612fe11a36c91674ad89f8b7246304c095b4f55d15327a30c7988d08b8c21f49e9430c32ec54ca18bb29a5d49e95f126b585f93d2eaad843de52dcf113d13f3dcd385f95f34e2291710f27e6f56b2b62ed5d10f2b6648b11b61865bd915b42ec7b8db31e186af86095b176738ad8f321e30cc1953574564d891a08797e2ec6d8f77a4de8d4b22b58c9162ab84cc8b9432be4585ccae92116d6fc8b21e5bcbf0fa2ba10e4f4f12dc3c47b97655d55)
(k 7 16 0x11660c5b8bd9792c2464ab9732ea5753315d2fe4f45b93348c8f8ab93743c54c4ccba9973063327b95b2de6446127a57c45c555bd30661c9e95f13330e47cf71e62355d5b46d8f90a994d26667cada421532663dd555740fe45cdb1ee4cd7b0acaba60c99ade2baba861ca997539d7315d43d13)))))))
(br 80
(br 174
(k 7 22 0x5fc798f71b637d9d02ac6fafe685532d660cbda7a4cc66448cafafe65cd49a111728ec09ae2be27a33a4f56f51c37a5d4cc9af3c2ce9a954c51d933063762de604a9873a8ecd993306cb82be64d37604bc8f71476acc199904dcafb02565c5784d489bb4abf8cb14d0d26946049e95954d7b2d64cc1c57857b18e09996e738fa32d7344c5651f17b16b30e1be48873b425edbd5542f65e4d49ce34d5b)
(br 72
(k 7 18 0x5e4a18cb0b58f719690a2607ba42898878f130e664bf88d0304deaa690aaa4f48fab256c2ae9e99d302af986055b365ec5b95b39cd290f1e21ce5cc1e2684de9862355934aaaa6645c44c44d8127a6f830c8ba2617b29a61ab24cc21e564de85f44cab09b9732b6619e2308ac97f2e6186ab93f1331ae44d8118126e43c778e70de90f44cab29a27a6a4c094d15535239c451dec6a4213d0ef1e4bdab2788778f132c7d)
(k 8 17 0x1ce4649998d0909172469e9331a421c588cb1ee36c918789190db1ce278cb0f637d531f44f4612f216b162524658fa2fd7316b30e45c6fabe0b317e36d7309095b16ece8fa09e1eccc9572bef293d1be27a2b6694de92126e61c8f95f1f416b57c5b9e23cc6d89992123e5e42978c1f49e9563a61e6609211b6bd8b597b0e63dcaf95b37cc356416b286af8a98d361cdb09eabe7b8e722e4cc36c1f4c89ceb995b15907d3a24f4deaea1791f48b93d2b690933292604c144c179484d28fa16b30cbc8e719636c898a68bcb0e9085cc618ab2265e56f31e1cec39a54cc38a56c9e99f29a48caf97f34a619915ec6fab255d55)))
(br 89
(k 8 15 0x1e22423c5572f2242b08919571be4655f2ba15711a3c4c109f93d28e78aba554c8ada1963cc4593f08b266ae82e6739161248d16e37d591570f91752aa3c55727e6086c4998b72ea55cf109237caa8f95756b05ed6d4cc154c099148464c9998716f2da5648795f5ed5d13313712622cc196b574df10f3e5130d7266464aa91315d33631c5f98124244d5f16d2464855716d242b989086053d2aa44d4723e2daab9235bc9b85748d0c25ec2ae484f148c8991f1e617e23c8789f1be44d37564564a38df2ea29a47ca395557430eaa8f323e909131f246448c789912aa485575acc3)
(br 119
(k 7 20 0x1372eace88f112704634659bb35260ccd90f26e604b99750fa13656c78982a985f860aaa23c34aaa9e5292b59912c25cc8d1874f4382999371365cc3eaae08f66c7053d3064cd5d2fe1e5324468f10a9aba5f89b1562ba192a383c55d266d79571f455c2d666cb78b790f54caf9572fd5d182aa81e25f8c13561f4a99754cca393d56c11117e6ad552b2aeaf210e21e51c4d9871165b8d323d6d)
(br 101
(k 6 21 0x24256c7b84ccad9232aa5baba16e162d89755acf122e36c798559732ae4643cc8c95747c8793d2462de2dc5f80d7afe3ccbf5553322e57c8f8458f32449190f2b21ee47d5727aaeada13e6b8db30c07d17e34d5d55513)
(br 77
(k 8 18 0x5e428e7b8c922e898788488492461ee7889e947234638f930c54c8b8aa9be898a9b022da6483e4912ea6a4bc8d33029baba22e57c574bf1b635d570bc95f232644918db1e25ecc31ae0e71b647c7baba5b84699923e57d552b650d590f14fc3c4798df1ee2fc30e48c7b94d28eb69210f12c23dd592b63e46f98644c0bf9832f654d5d5b4488bb17c1ee61b2635c3c4638d72dd554cc2fc0fa45c9144c6085d8d32da3c4c092357437c8b8f31ceab86d9551792aa54d232b6ac846a7e24230e5fd531f23dc7985d479ada4843dd5930c89a662c48b)
(br 95
(br 69
(k 8 18 0x16eb787f126879ae4dc479790f92268caa62e6574b78c095d2c22ece716e2d623c3595d30c898c38b715663cf74cc918af9a329a564b089713357446864446adab9a7e21e2326199155c27aac84d2da19d22e66cbf9b12ea789a511a9f95756c29a4884b8db33657c2a64dcaf9e237cc3226ac85ac739132ba63c5646096f1cecda6645c38661d5d322ad95f246b68ac95f18d2a6484349b333e739235ccabaaa16f2261ae5e53354c6448c99f56c9b854cd72be4dc44ce71b656c6fab20fe644ad84d2f21e2584ad9791653f09f95b266134d7322ab86f8488df1a657c9b95b5642269995b2beb695755487)
(k 8 18 0xd49551061fcb9ad62ec9190f0890de27c4190f1b6604990b6992694aa90f1b63e55d10f1f2468df22e0bb156ae9832e62baa99330ab26e57ce716b45d1310f2662345ecf11132464cc2f8f95742a645d7b3362aeae8f95b42ac4b88d5cc226234319592ad6f0d72ba17d5f08788f4cc9e88788f27a3e49195723e9085fc46ada44c6fc918be3e55d11357d6b054c91abab69131f2ad9860bb17c878df0e72ba2ed130f311a574c312117643d551e21bb26e57c7c91330c9f9562b665cb98c322664444da92be4fc2da226deaba5e4d399116f23e1fcf127e87ad64380f28995d1373c47b98645c9f8b588f1ee39d331172acb7))
(k 8 18 0x19239dbf1544888d1752d61c47c8db5b49e955035ada2344195b2e6788ab93f464226554998f110e36d6d1224848b17915b1b6df8448712aa2448b5645844648f98645c73890af25bc39d731211f245d5b0439431164f49f85d3c48b8db5ac382ac96d2fe9989e96d2e627a264618be6a48b88b26656d5d0f72461ce45c45943266b6aaa44c5b46c4a49e210e60c7c9b1226ae91a5d86f9910df2c239c6da1e588164ada661dc4844693d0f1554484998fa4648b22e1e236d6b15b26627a10e5cd6b60438955061d1356c649ce3e451c8797931261caf9732466daba1736ecad8a19330ee1c4f1564b7)))))))))))))
(br 202
(br 106
(br 157
(br 189
(k 8 23 0x14910f2b25ac4cac655c3f9e26446c4e79771372ee32e46c99afec68448c11b91dec689927a2fe70472cc39c72b2c6a662ce74ccf8991beb1b326b43c477947266deaaa16e0fe1e248c4c8bb2661fdcf79c33639c4887f3c466ce191a20c4b84cc8316625c55c88bce5f82dc4b8f6d28489561222ac7b8e913230caba6e2665643e942778c09b130e1eccd81d773cbf6745ac6db2e18679aaa2d679cd1b4acf8aa8ce9a5302564b69a91ed8f0bf26e2ccd1859889302168c118626e5644b8f66f8ce86f8bb4dcb698d2b28783a59d0e198767474a9243c1eece8e94dc2921f581284d495915918243d6d1d762c3cc6d8bb0ee33625cc359cc90910c27045dc991552845b4b3955317088284c788d4dc798605371e661d972ce192c59a52aade95eae8234d88b6b4aae9913e430c6f4608bb1663cc619e21472343e8ef0912da55959192167122779132b2578db574d1)
(br 161
(k 3 6 0xcd55d8d156aa941)
(br 192
(k 5 13 0x7796b14258c3bc0f159c56da331e7795748c65cb3957192c3867489aee55d3712330659d61574c89a5)
(br 177
(k 8 17 0x18239c6f87f1f243ce08a38e7664c8ada16e3c41165f88d13207d0c11ee5f96e1beb68af2454918f25e228b58a116b5247f5540c2664649a938243d6d2ee1ce33e1ec9f9371924d85544691e2244d9373a45acd28299a327e63c3090f5b4bf2dc4fc5f93709fada4897610f5b430cb71ee57887888aaa1f4ac89f90f60cb30bb98716ec49423c259c788d198d39287a7a0bf11e26c578973063a460c4b98950423cad8af61c9b96e1c91925f8af0fe4fd6d0c90f622cb6a1e27e16e878798e92ee5047f2cd975741ee30c5990f1265aca38c95749787f162644d1)
(br 159
(k 6 13 0x4d9ad1ee564b3ada2dac18a09831ee584b3b1617e5982cd6d0eb8f7175412dc5646dad62da67487b0e1411b63dcb71e626ca1)
(br 141
(k 6 14 0x9195931e5f8df282f387b15e1be5047f0c11570fa564bb8c91be668bb98d2bca49de08b2825f87d0bf0ee2bcd71665b86495718f1571ec579a518261d6d26d5d)
(br 195
(k 7 19 0xd15b40919596355715e304308f33325241862bc631d2b58c90db12637c56c8f34e48ca08af26d6d0a095b34a624910aaaee6349ea1e3dcb718f28239cac8c906bb1a5bace2d643c59cb715726d975742dc2247b9366f533)
(br 174
(br 91
(k 7 18 0x10f70cd28f11eec1a8e15543c3f9330c319a26cccb3e48c7b856cd72925784ccc93325faee21e1fc7788b133282468ab12e1d25784b9ee2fc17ebbb3e30460cb6992b08bb830cac94236c5fa1e2666bc3e8b31ae91ad60fe68cb59831b133e6f46c46c5ab1892da6c5996346c4648c1584bbaaa0789223dc6193d2fc3e96d5042b63c474aaa5046b8772bd670b589b2ee5b55508917e284b38915058f03a42565cc491334a2bd37)
(br 87
(k 7 18 0x18335669c79ace43c33a184418d10fade8555bd24d77020c3eaeede8aa99b624acb2e6a41f47b93d266a48b59773062ccad9a934ab08584e98f7332bb9a963c3349189117e9b843c91aaa336b38bb9332c243d5b1c31e264cb3ad62849bb1663411e2fc3bc7387d244511f20e92fcacb4a32468ada155064a824cc7897e3347baee0d2245471424dc9b)
(br 100
(k 6 16 0x6743e86189b65c499490febb8292aa90f0f666ad65642aa5f8e712eb38e90c32b260c879561d29b831e4184498625c4983c5331261d4e484934e4d88d21e5f87d0bf21e5d8288491a23f89990f0c234443cdf2ad6d)
(k 8 19 0x1232aa664bf09b2ed570bb1de3043e89b2aa2464459963ca3832672489ada505995dc1822ec554a087d585e7332c183ce63d5535669cac9410f1041977554d388912e918d7b1e56410648a227797eb38799e724643c149664bf0fa77ad60f734eb689b1d226426ca09d71ce67cd388e11234459cbbbe231a24cb59a32eea4911282cc8fe1ec11637c689412fc2b25f8d12463dc8d028889292445993ce3045dcb39831ee619de2ee79c60ca08f130c66854ca3ada67cc19824d95631e37ca090f0d218437c3c55513e3ccd28512823f88786088955cbb9370304cc98321e91b620bacb8b595534a60d4926e669de2ee2ac4b8789772fc5558f1831266f9371235049b2cc28e48cac98321e2ee6a4ac9492aa5f8608879865589b03e9993344d90f2cc9b9de4f4a1))))
(k 7 16 0x1ce4dc11a51c344a38b31267789b2f2ccaaa504147524799ad3c4578c691a16719218f59c49afe6c4ab96b634579de0f11de1ce65cd59472ccd88e91ee56cb5a925b9610cca467a47b9470f08e664cc49471ee55c91af2584d89366f533)))))))))
(br 160
(br 174
(br 80
(k 7 13 0x4dce13fa1c2aa8d32ea0e11366a4cca7a34aaa98958c266aa8ab9672c69e8e913d2fcba8aa98936d8b0154adac69e87d2bc5542ea7085905a154b98d327acc86109e8d30c236c5bb926a4ecb2e8987b95722632e1d4598c73859d)
(br 87
(k 7 14 0x1846185131234c104659c22641fc558c91e22642c8bf3440c3164638d12fc658e1244624709c101056d1c2488c721ead9371329e81ac3b88f5b4698e91661c24da8e136184618fa1220771361bce91966b8c32dc5b4aa87d1562643f8d119626d13)
(br 89
(k 7 15 0x13330e5bc9f8e12261a64cd8f0e12da43d4713327e0612aec788927e51ce11a62fc39b2e1c23a48994732e1d21f48994763d6312315632c5bd3d2361d2b196e13d2ae0924fccc9c22c61f4cda2622639d472249b11317e43cb691f28e4ccc3)
(k 8 19 0x524ce93d38207f224688db08d1cf2ce22ccd8db45c910c211a3a46d9761a626ca3a260a48cb4f4910ceb923dc78889324b393328e344c35b444c45d6d1361867540c8613241a626d132ad9709b1d244c6d8991923445507f0c23e867c8793351c6389e89b30c918f70933a4e102ece92366b8674a49371f44da2622643c9f8749ae22632d5b23e32421eba95b0b23c4c35b42467c470ada11226c9fb3ac587087d186aa81f56d31626c87a7a3164884ccad8c7246b697723e44d670878f75b4659b6061112244b3ada06bade43c7b0919ae70474859192184dd90f5b5d52925556306393613328e6b9d21866d84d93321c7b81849987f3a44d8c714734d1323c0eab685dd6723654c9984135c67c3095527a898e92fcb7))))
(k 5 11 0x2aa1475b4bb8af27e1222c4a395713d2da5f85f9472bc9fac627e26cb38faa48d1))
(br 70
(br 172
(k 8 25 0x3dc78a42242634784c58af1ee39cc187b097121292779431a15b58d5553327a242242c398d0999371361ec699473060592458d19256cef5549e96318d2da4f5571a935a4498618639c788738f126e5fde518455ca486093d2aeb089095e1bc554739a650c6b8e92642665349e8e7524df1bb1be5bcd297f2da43ca38e927acc8aa8f128e47c8985549e92f524d699930c1bb2e6784cc8c3484a4860d21534d28e9555331491ce6faf61de634908909a5554d11c93324dce11470e78934dcef1c21a31d255c70bc23c53d197014942e084139222424865c2099b3c444849392664e0a7a5b47084a6955d)
(br 176
(k 7 15 0x778c92260c16956d27a3855d0aba7a27a268e11631c2e6b1a15d1e66e48b1964cc242574e71762fc65a2635c778e1554484608d71962fc779320e1554558c90cd1565ac268e12aac69be1631de6955d2462b69b8e113d2c638490a922ba5249b8e1246ab9861de384d1)
(br 104
(k 5 12 0x186324a393f574a692f07b8bf1e64bc87986bd8ef28626e2a8e1)
(br 137
(k 8 15 0x2b66999718d322b684ccc5aaa1495548db1a3e543057a865cc5f8c316b23630cb6b1a37c242aa8df1f23c4b6a7a56d871211d23c42fc7396637c6189b1962ed571c21e26a41ee385551f299827cf71c26183a459a424c85552121e3e56b1bebd84dca3b3a55434834889362128125e11556c4d49730d096b062598ab704a49c227a0959702dd8f186525550b726e5dc8bb0e5cca699b2d63364dc74aa6bd8ec850b1e5ac6c57728e3a5a50bb8e733a5fd472a64f4308c15b55d)
(br 174
(br 155
(k 6 15 0x1420e11631e63846f1be22499aaa1de37c69b3a22c2aabb9633530299a0cd5dc5556311e2ccc30508e90925545b963334708484cd1e234c4893617e244618de578c48e1142525a5)
(br 87
(k 7 16 0x1551ce1962cc3c4b199a90847ca395513e32cd71c24884c8fe03f92155478a8e12319665d3d352b18c4b16508b6ae610e5cc9185ec2caee324b697ead83c4708378615b4b193d51d0f0830bf2cc478ce95526c312aa9a9292509214cc5dd4d16d1c26953f)
(br 100
(k 4 11 0x1553323c4d490f1ae5243356327e4cc6956d)
(br 97
(k 7 15 0x2d6684c6aaa24634c709870cd1ae634448f7555771d535a1123dc2ce9998727a244f1094d2ada15530ebb86842534ab6856c9e8f748c698bb97e37af604f8ef3346baee38448cc395511647c798df27a598bf55c5345b5492a647d7324216d3c4aa8f71be38444837c478b2bd85f8df2ccb994d58c554788285532ae9e9470e123c5b4b329a47d0f)
(k 8 19 0x61cb99491171e618465aaa1d217e3c4748c14f487ac612222c5f8798f135e29274b4ab684f49990f2fc4f9be34a47c8795517e23c7b9760c213f2fc65ada5583a49e8cb58c3e4608890bf0942aea48e96942245b8c14cc3e43d93f43c658aa90f12648c7b9761856d35c708c584c88b30e3854929a1be19abd93d51c35c28e59cc7ada5bca69e22ac6f8738ab3a45dca697e99822c6f86135c524799331d239c524bf29abb8bb94d62d5705cccd2ce3849eada6c4cda7e2ee2650f0e11be39c3044c8613325b53d28e5349f8f10a117e3e44ca1e3a56309e8e958d212cc3c4a394d27e4f46b8e10aa99b29a3c49113d2b651c6994d2a66693f14727e708de12224c7393f1ae6f85b43a8a39ae3849122c554788a393f27ab68b68bb1be6b8664a4aaa48ce155c58d21069460ada9183dc5f8bb15616460adaaa9214cc9b)))))
(k 8 18 0x242242c88d709a734d298d14304dc57af655cb792f3bcc30a48978f32d661a42246325570626248db1a35c4c9a5554cc8a393f16e50c7c82bc664bd8892fc166909e6aaa2e3dc2aa3c49ea923e4879ae27a199554f309b25e7b90f30c1a11925ed4927a43d550a496b1f2668d72862bc73b1a6fac622e4fc7c8b18788b23ccc392f1be4fc74917664c882463248b8e955c4bc182999171be324cd6354955407788f38646cb188b334590a2a4a9ab6827a5b5230822254921e2c622c55b324dce1))))))
(br 174
(br 155
(br 87
(k 7 12 0x324a48e16744846690f32634c35e2452338ac4aaa13e66d131554f42843444d9c21ee24d1309e9c224c8989162cc08c963c5fc1a637ccd5dc525810ef1be649631e21c2694e089127a3c4aaab6a386ecc795651c26ca393d66c154e117669559)
(br 100
(k 6 12 0xef17e2dd770ef1d258cac8f11ee3cc5d8db1f41762fc74aee714ab9611a6aa8b78db2f62dc4b90f1be16e5645659d2aa43c7b0bb13e1f5571a22fcc3)
(k 8 20 0x9e8ab8e931e6bde11f209b384ab8d304f8d317632e6a45da2ec78c790f1d2a999b5ec292508f08f16745d99b5cd1307b1d21423c5a92c2524384cd8778c717e34c709170c79d7334d088af083095b0ee21c4f8e90fa304898933c59d0cda263045f837c3087d356d89612b666875ccd6245ecad9a664d5509b2ec5d4b094906f90f2859d1131212446989f5546888b97e2ccc35dc26ccf8c727a33a3a4e0af66ec28ecd8bf1e25ec0debd9a563c5da260d899334a2eca4aaadd874b36bb865ca396e6dafe22e34c1668b8b78c2708a695727a63d130d49553843857731e70463da51b6bfb1609b2dc5f85b8830fe31c5f8d2aaa1eccd0c71a6184e1069aaa51cc59662ec34c0d65bcad8e12fe9e9552846889e97e62c599863ae48ce0b12b1865c79975136ce93d34a66cbf8bb033636cc316e38489b3ab99632ea1c2724ddafe27af08f112131a186384898db08b21e36d7379cbfb1638279da528559)))
(br 80
(br 159
(k 4 9 0x2dcb995921e10f34cc4a7a1f45245796b3bc709a5)
(br 210
(k 5 11 0x58ca391f525fd0708d30ea164bda2658c5ad1f0f71c2624bdaee3a555)
(br 172
(k 6 16 0x19b2ce524e11b627a3bcbf9212ae525c10c399f38e6ec619c34f57b3169187094928e2dd130e718231c878b754c73ce19871c2a697304537a62c524b3b3a9991f)
(k 8 20 0x1e24d8c91ce4f4708b78c4afe63c5f8b196e0489c2378610fa30c26cc595b2dcaf0d70779c35dd550fa1ad35ecc9c33849ea92918292c48ef0fa3c259ce10dd95b5dd7f48c1de2cdf90b2aaa8e33e5fc8b8df0778d31be6a54730e45c63cc597f28e37c8bac6668a38a3bc23e4e15ec0e133232d7751c6ba1e16b2f61a656cbd9235dc6daaa01a6c499a2dd5535270474aee58d4747c3847791f10f382484918685552cc608789a93321f4648ef3423046b8e152577316ab835ccc9c12de9190f05ec908e1554d49c15dcb1a8ea986f91733a554348ab8c714915b0c4bfb82604e1070a8e525971572aa66d7b05ecf118ec395521e664a3aa68983bccbaaa5ed731491e20789e1625232e6ce81567046196b6646f8f09ad1ee6ecab97337a5acc699962ce15543163a4c48e724651d552ee54cad8385552ea6a4a396e878b9af63026a4a49de99843c918e12e61773c5876754d))))
(br 159
(k 7 16 0xb697e3dccd8ac9892c65b41f44fb0e2b25590f33423e1bc7f21e344af0acb3a0f634c5d8f31b61963cc7b8db35c6850f5b44d857b0e64861c3e84588330e34c579de3e47b9471b626d6d302288c38cd9ae2bc79a7a1ce2cce1)
(br 100
(k 7 15 0x33a3c4aa90f1230cd9af08248c6187d3c59d03c48b8ab16e2cb823a55552499834c2c84d8e93355558c35259cb9a9254c38643d472a65cd9d5642925544d98765c879ae1e261cba85d57755c60d630a21e2704e4826c2495530ce0af655d470d72ce3a435c779c12ce32c74a8e19a3a5554cc2ce3a48f99d382a3ab21b63a466a1e19a35c1e2ea8b74ccb995554d6d)
(br 210
(k 7 15 0x49b06624b096b1e632e1a332e79c78adaab8ab95b2aa2ae5acf11d2c38246c18c72f669cb5ac655d7f03443e9e2144bdac63a51f52455cb09b126636255d833121755b473af6059912e88e7352584e0afe1c95541e96112288836c6b8e139247c598af5b60d0478b31448891f2aa878dd97b29260ce09c9755470910823044c98b2e6ac94d)
(br 170
(br 153
(k 8 18 0xb79733825588798f1ce0f32a63f97e2ec18439c5fccc9e23f9563056d0362684ab73ce11831ae2ec619531e6304c6ada6658b0e731a30c8787b96b5b4609c165c73c79831a6add1306449ad1ad334cf9c116733ee282fc893a460adac48b69210fa44caf0a48cea2630d6d0632a617e5587b1bc6b82c9973b25258d09731c39665cf09ad3266aca38d5b1656c60adac49612dc3cca38578c333e44cc69b1524c4af60ad9570b2304cd1ee3a45bcad9ab33e55c608f7684cc9495b470947067da13323dd6d14744c44c7087d1ee5b9492ac9b)
(k 8 20 0xd11de664b09563a431c248c1226344ad8e91c111622e47cf1156304cd5249e85acbb97f525630c32ec2da43ca48df2f64f4d30ef2da22c6f8f327a31cb18b68e9524cd18659851c6d9c527a66b2e0d3186764779231560ef0c230444aeea38db3349eb120f12cc3c54735c3bc668ab1ce3c439c6f8e93423c4d70890bd99a5dcb351c9e8bf9531495ed1326c35cb099d088ac635dc11d262456c58c459133dc738e9524074b3e48ada6c467c3f97712ecb834c738f75dc4bb12312184b68e75ec30ccc87d43d470cd09b156a398b2364f4ef2dc35c748ef3121ae3347491352435ce08bdada264898898b30c19565ed8f43d471a25782dc57ac6342a99c132e1662acb3af63565ace1b120cd2da4f49116d5ed471233f2a48744c69c138aa4b3217b12666ce71772265ad473325255719943ce1))
(k 8 17 0x7787445538226644a9222623c4895730e48c63cc39572cc44cc3074b0e5b8c398d3bd3d1492e65348d95306f18254cc58ab17368cc6ab23e9dd10f2e66b8c38a495335c8799b624714a495733e344659d50b31893c2292e099915e66b860fe3bc5f8c105f9de618c697b44c1222895e0c9912ab8bf1262bcd766c2dcb195b0c31af164cc91f51d0f1575cc32c66cbf0a399a6b4918e92ce1a4b306096b334ef16e35a33474ae6998ce9493323440bf244ce86acd97313333235cc15642446b8af16e4f4adb0eb68bd9c112333644c44c7d54c2463cc498b7244e09130fead9570618b32c61776755b27a9191314d1825b55938aa48e197b2b229256d9b4cc9b)))))))
(br 112
(k 5 10 0x7a29a5ccaaa9243c58c9794710e0d45783d16e2ad99)
(br 182
(k 8 22 0x5ac7b8e4ba25e42fe3bc6497930c57af667c459ad0b98fe30cd112333e3926acdfae660c99867cc18f735d3f1332c667d8702f8bf55c9f8b72d660cb1afe2c630c8d9135ec4ccd69e15646fda1694f121e0b597955c3c466cc9aee0ef16e61e110ab967684bf982624789c14cd8d5241365fd491de17f2d6a49e2292334608608df11636c7494314333456cc3392c486b8cd63d5721e1a11926693351d9909b31a2926fc8b8564f133e2bc74a6643ca3b326b57b08f8f73347391315e31236ca993623e48c7491712e39c124bf2dc324cc8db2d66f87f2865356314925e50cd15542c666c55d871dea49ad1b924661ce4ad64fd3d0448910c2554d1644644f9)
(br 161
(k 7 20 0xf92ea4fd3717911313e35c648b71eebb8378d75bc35cb30b313e2dcef12107b8b71dee099a35c2f290b1e624999592d655d8d13d1632b262ccd0558e71ac4b9573725258d1de625991770a11662dc74ac64cc37c5989f1ce89af6345550ccaaa31228e61cb196f0b31323447786b559226e09dd2eebd8bb9eeaa8ac9634dd212bc1162ec7b9ae33a524cd0b18911a6578ab2de332998689c31e63357b555730d113d35c37c6499a56591)
(br 189
(k 8 20 0x236a482aa90957292778db1eea38f330c186a398d23e16e6351b21e5792f15527a1ee51d1b2b64bc9b1be24237a65cdd8e71662fce29b918317e715c11a53e27899931aaaa66242634a990f2ae4bcd10f12b6ba81ce2647886f60cb598f0e726c8baae4bc2664bc9b16e5acb3a9a0db1ce72c9b13e52426e5b8888b72b24d8db30c2429b8c767c4cd73236aa861d5735a3e429a4f583524748d10c333299ab608f30c738e922e1ce3e474936a9a26372854f098734a62c2b64dcd89e226e4cc6f9170d43eb3a292484ab96b2ce8989187044f89117e618e9484d691715705f8e748537236899a51a2aaaee091a923e826e5f8630f61bc879860db1670b223cbf1962cccc98639c7496e0f6664ab97f28e4bc9b1be186a4a7a2ce6347890f1be26c5b86c474a428b854c5d96e324ac8f71b637cad9991e6618d155563)
(br 77
(k 8 18 0xbb889aa64bca38779890b78f725eaa975312bb9861de54c97af21170b731225d375549e8a487b977336aa9750bf1f29183c49e922ad9860df2b248d5547c312aa93d18935c8985549118e484b791f30d5325e0919a69e8c934a39d470fab1831a4849eac651d5532227a47c3e8e954c5549e87d1d23dc8fb0e3bc6f8f946c1635247ca9a9f8bc86fab25dc8d9891de51c9181e2a4aaa1be48ca69170f647c379a651c524cc9a55640f11deaaa92694cc9755dcc30df27a6b86d8df2de5dca386f23639c39d5b44c3eaae147246135891212c27791315b33254c5bccc98b2dc8998955533)
(br 107
(k 5 12 0x67426b120b64fca388b91b2b6564b087d48c879891ce9e87393311b48555)
(br 196
(k 5 13 0x1472aa664ba81b617e31c6d8cb1ee5b8788bf16e61a923455527eb193d)
(br 170
(k 8 18 0x13716b0c31573357928474834d592ae58cd687d2cc51ccb27a2c666c3f87d2de3bcab8dc8994f4a3b827741ee9b99b19646ca39672e60cb55db344d210df07897e36c738df28e898ef12265c67c378db2e622c4c8c323e32c2fcf71be2262b647c738f71d25f9772d62425796eb18b395b2e65ac8f8af1632b65b8ef0af2b637c77aeec3a921961ecc581edbd17ee08f131a56c0f60e625ccb3bc738f131a5b9134cc2ae61c2e84118e59c0c355cd6b0659cb9891a7ab18a3ab2292b59a6242694e093d3bc6c42e96b1dec6b321c128e2bd2131a46cd1)
(k 8 18 0x788186224f130ece84d5247c89b98f2d651cd28d6859d4730e62c8d96b2ae4cc66a426940618aad99a531aa490f2b637ab39e2ac9de2425ac699a50ef34a030b662bd9d3c55922658c7c96e1ad1f22248d89130e5649f8d167426b222e617730ece84d5244dce79a50a492f2de62d2115e2ce5ac524adb026f43d99a185593bc4849f98d2ea3bcd296e3e4a10ba9ad292634f118e3dc8990f2b2584b78c69595ac8b844c4cad62ce618a39752ae44c2aca996b12251cdf16b33656cac9230c5a6e5643dcd99a3336ab96b2b633e37c87a8eb19861be57917284154738df0598af484658df3160a14847cb82b1959644d31913bd3d)))))))))))))
(br 170
(br 174
(br 109
(k 6 14 0x419b118234c648a715628430c9b0cca8ea985b8691562853b0c9276b087090f03492222c408d11c25588913d0d2698524a393b1548f942c481a470a92664d28bf90f16ec48538891a23256113e34d37)
(br 112
(k 6 16 0xbb9d21f578459cb58c739e635991e6715890a3953666112c221e2dc184e093d1af38e70c9b9c537a705e1362ce9490d22921a4d31923a8ab)
(br 100
(k 7 20 0xcb97716d04a3a54718e6c469414726c5d9e53f2764b59572b6bb9de1a51822243ab62bd82c8890df0fabb9ad3ac3a4a38e0b861d4d68655b426c6f8891d6619d15242bc5d8c30c71764dc5704edc13a2a485919437c74af6124a10ef0f6182174d2874adaa38305cf4dc484208891be4dc2698669961)
(k 8 20 0x2c861194209231663457b102674d08779970fe3c4409a127c11a17f38a3cc9b8d2778513425b4c130c342798a70b2204448f709f2d654c196a99733ccbb8c33c422e204d08353ccbb8c32fc45c3e8349d26744088ba929b90f2dc13e18645c8d304e29b166433a684a38af16d3325dcb73cc6646f986698348d11ee3bc40923027cbb98211a30c7887f5ac578814ecf303053b3ccbb8c31d65b86f881055d7f304f312345d3308b8c31124683bc4087f6bccd8833c5471231363dc408df1771ee799172c69b837c4097e3c50f14715e2462a851c609230aa3dc8d1026194222e47c6f8e917751c5dd371024f4d30d328e48c5d6240811962bc8d4cc3e81942357f1a660b126946886888117e19d2345fa6e2c64dc449a648cd2986b0832d4716d22e30d330f318634c5389f1ee9b851c9b9331961bc2eb12524a11a24ec918511be1d65b44d84d98645c918f72665846f93b1d4ab))))
(br 204
(k 8 21 0x24258c51d6d1de1d21d22e90f1c258c778421d23d9571591b127609b1762fd1727629c1497323ecd8708a754d6321e0a323e6f8d717614328e32cc122e5acf31c229d572343a4c39370799de1473249193b1e6b6aae3849f1212da3bd2f12f1a2234510871a658c4f88905489f11232c91aae43c8d30c36260c4f85d4eca193716d362a393d02e9b65acbf93b0e115e43cbfa6e2fc3c47593b26e5b89d8af3cc8f94325eb1b121e636cb19ed11e43c6f8ef0b68f11be3cc5193b13c449860b6aae5fc9198637c1e6b19bf28e9d8b722e764525ed21e46877a5e1f12463c5570a23cc9f1a52764bca996d2f60f30ae63d171d622c9192f1de5b52121e3e26fd573a42044ec5d0eb0ba5b54722e38448c7096b2da1c2c6887a7650c336dd95b36e6acd9a6e21e97ac6c48978e9286384c493d71455)
(br 112
(k 6 17 0xde48dad38236c47a1e2aca18d31332ae266c4a1128458c2ee50c5348b849624a9705491a21a2dc834c91b5ab08b18af2f67485dc55c918a195334308a927a497850cb391727a4cdc1624a92c234455)
(br 100
(br 177
(k 6 16 0x1d6608e90832e62ec8d8d70de3ac6197e56c2fc2e8e94ecb08579970db1d6bda6e17b34a2a4d89771d630cbf2b6a6829d8d292a186183988310e1fcbf31e50cdf)
(k 8 17 0x50cc88bf0919ab1b646c748cad89ed0a19de35c89aae099a46b795728654d931432266986b9171e62bc6d91f15914e3a45bb2e34c3ccef0f30ef4dc5094917e15d7761c37a779533da03b8fa236a68918ba4dcef1d245d7722636c75af61d63a4999495b44cc51d6f0c164c1747991f1471468d82b677a9299af607598627cbba9a17451c8b982ab9e21d63a43ad330c78f326654aae2ee524ef1a5564484aba360bf15260a76133525432da1534ccbb9171d22424ee113d222e3a43ac74c2237c570a9a662ae9b93b286508aa5858d06991b2ae3a4a70a68c13bc448a130c3bc8db0e3da5256d2262c264c6b4a718230d59055372284a99472da30ceb0f71be186224ab9d62de55d3727646c6c4908b3a264ecb6a92197286724d6c223dd5907597b2a4449e62423a43a48b93b1ae55c6fa922a9616348d))
(br 109
(k 6 12 0x13e1eccb96d1b923e50c4daf612f3044083f8b725eb195713e1562dc4fb0e0d23044faf67986241bc878df1ec4f8c4a5e329610558cb1ae27ca90b2524878509211e635c6590f0b22a8d2c69a5)
(br 85
(k 6 13 0x13325e2f25649996d292bd83a4349e62bc53a8634c34c9087d196344f10e921e1447b8d31a21332da07f3ac578b713ea18a38d134c345873cd21236328df)
(br 79
(k 6 13 0x1333bcab8ab8e9292c693706b8e92365b82bd21157634479de788918f120c0d41863cd2f23e4dca991b0eb5ecaba420d6b0e1848b9522f61ae8ba4246c45d570ef24646c249171d2a48ca5f8908751e22bd0f)
(br 198
(k 7 18 0x3a4488c123655cbd93b1a234c1de6fc97afa63d370779c148422e35cb724622e30c5387d21e23cc12a4690918b997d246a684916d2ae37cb191a61a921533cc8d90f1e21ee618d15e428834c7996b246618b58ab9492a46f8fa94d35a3acbd8a997b3cc8b8df1d29991a175890cb9863ccf09212daac81a6619212a42cac21860c35249e9a616e149234a6c229b9610df292c49088eb1c32350f0a234455)
(k 8 17 0x2462464dcd10b697e6acdea661de5b4bb15e2d65fcb785d9572debb88128e32d1709b8eb28e5cd532ee5b9e61de34c998408d34dc584bb87b48c1d65b47316b17e6ad231d4c30a38eb2665b45991a4bc5082925645b88f2343e982204b08b08f31d63a98650d930a11372ae1ccef22e08d186225331a22042dcd30d33161bc779774dc509e62ee54c61b22c38999571e645c3cc61ac644c34c3d8c10c33cd590a998b6cc4787b0aa3cceb0d129a0b71663a8c134c418eb21e2fc409910ef17e4dc918c115ea4aeebd8a38cb1361d261c8b3125dc10e5ecc5aa6624d292f45c5dcd288b13634415973cef1a6624b69a512126632cd28652843bcbfa9221e4bc9b1211a26943291b5dc34d630778ea194b597728eaba9a0489de2dc2ca924843530cf1)))))))))
(br 158
(k 8 19 0x16316b1e630c8d8ef1ae918a306f8c358c778a34dcae87c88f1d23bc538c31ae1c23a53755c3487083f8b122e37c748ab1e69b8a32ba186574c4a46508618ab1e6624b68ef2fc087332508b736ca392f1e6574eb0df2ba3e444c658ab246698b71ae3a42dd890d25b477a1e2465ecc791127e1863bc588df1d6444a1baa35c35c6f94327e7cb221e6186588d33c41242ce36c7c98635c748df2a68787c8c32d654d2322e0a92dc618ef1be3acbf08f17e2e41483bc75a9262c748ca1453716b24654cb39432ac1be3bc708d31f228aba1d1524978524d08813ac698411e62a8e93c475)
(k 8 23 0x48c878eb1d206f5ac9f8eb2a6558918ef2fc1a42e9e21d65dd370eb2fa4cc8794326e648ad9533665ec919672c6bfbca07585d3c43090f1c234a68c349525cca18c9524c4ada06485d3c4fc869524548e13c25cd790bc9e14dc789a21e2c88b69b12f2133644bc96d43cf90619231924447c97d392175e55745e4ae8f11493aa6b4b69920d2a8e46ca98bf25e36c999b1524d695d5ec558b6b1250c153524dc9430caf29ad4dc1ae3bde51a1312b6a461495b4d3077a925e46f8eb34a2da3ccea9d917e48c9b8df324be9523e40f9194d49791e2f296d34475))))
(br 144
(br 92
(k 2 2 0x29c65)
(br 50
(br 102
(br 188
(k 5 9 0x5f42fc608db1a65e850c689e63a834c6913e2e813e9b93328e714509e65496d)
(br 200
(k 5 11 0x5084dca38bf344f31e23bc648e90f324654d330f117a3241a4f09534cd6d)
(br 204
(k 6 16 0x3cc658eb0f636c5255327a4bc3a45d8759a27a4658a76b41542ea260e91e2b18d71a22ac4f8eb15f61cb58db62c54c4f85d51c7783eab20a750d6d)
(k 8 22 0x799165dc899333a4758f11de584a482667497e2bc4cc7f0fa3c46b8ef14e6483ccc922e14708b882609336f42ba51c999e6b09492262848d0d22f41473046e4348bd17edeb6274afa5b40eb2a635cc94cc459173361a6b58d117a3c5590bb8eb15e2857d2da2f41a65e8ef0a4b5e584bf1462bc5d8a732460c5dc2357d2daae8b69435ac564788e93629996e438564758d31ae648bd22e142748788eb1de32417a3ace891a7055d26622e48c2e9610d22f4a96342d6345595b47b0af1d23cc8b8a30eb4dc878b997e19245c7497632c78a5e12f2be22cbf14e029c8d10e5f992778a19ae2be50d1708b2267493e2ee2848996d2b21e63247f16e29c658a388d09991a748a726c5b4a90b7874b1a5b4348a113e798a750c2da798a734cab1611522dc5b49b13e29c5b45085d3ccdb))))
(k 4 9 0xc886995d2da3dc658f1246c0955))
(br 158
(br 182
(k 0 0 0x0)
(br 197
(k 7 16 0xd70cc8aa44c5499a45c738ae8db15d322c798112632e644af83355f2f66e55507b8f948c6d9a3794c7ac61a95746191735ca181d22fc50aaab1ad66a9890604e89a6898d73121823e46b989069942624b58411e232e625811d4aa97aba83c450abe58415d244669aa45c6d8e75542a6d4aea5f42861a67b8ab2c26a95322e2c47c8db5ac54b8a0a197d0ea668e7554eb)
(br 226
(k 7 18 0x2aa17f5d55d22eaf80e68f1284ad8d70f2d4aea6a96165ca18284aaaba45c7397500d237aba50cd51022c453b525857b31a6442866a854caeb52ba85e8c313245c539b30a995730c738f92b63ac6db063525848b95b2eac7af61e21aa3acad9436a55f61c2a651cc89432aa1553223487913223ce09433dcd516236c758f95ac5557d)
(br 192
(k 6 12 0x918551ee508f113716b3822d630d6322e699430f70f134ca18cd9ce36c50c739372a62866baeac384dc919d11ce35d75382c88a99475ec0e72a6ba96f45caeb123bcd5)
(k 8 20 0x1a91d12bac698f0baaba56c8b95564cbf8468912aac8836c8b86d95d2c22a9aa3ac644aa917342664912f4534bf8c11d6584be9173355f015768c8b8796a4ae961342745753225bcd565c45cb081a422b6245d550e89aaba98f3225f57b06a9ce56c66a862862f660c3c4c888d2c266aaa035d5f30650cd0879355a9152bab0e14307155457cbf99730e13ebd9433dcd50cd36c75ad62be65cbd8af9ae1753544897a142342aa99a1aa2a42464dc7b9471b63e4d50eaaf8d30a395331a66d972be2f45bc509613355d06aabe51da31751ae60ce0955152c882cd232ae54cc19471a157451da3147292af8aa9476457b0aa8eabe9860a118d2ea55cbf0f32cc749aa155634509a90f13723a5752f41a6aa9cd5843347c9475f40aa5d42262dc789aade8a955475b22b58264d314e3ad4316132246ca183ac7499a57d5561d63)))))
(br 106
(br 87
(br 161
(k 7 13 0x187356382244689ab67444cac8d335e6f4c79895d47347b95b2b2f29910998f726c778898cd23c4c8798cd2cc4cc4f9911ee6b8534a38c23824ccc6ab262c5ad630779ab5ed8f15922ebb8309172ee469912841ae39c7534555)
(k 8 18 0x998a39911ceaa9a90cd22639c3021dc469911ce30d132c6a39a628e3cc999630e72fe3c449a264d853426a463c4c896135c3e8508cb2aa2aa3e97b2c61233c43a47d1472463346b87d55473a921e51f4aaa662264cc738d323c3dc788e726cb706197351c8d9de0aeafe664c3975186918c194d30266443d5d186a3821c4b89f29aeb95d4cc28eae9732aa69848cc3a924cc9b07d1e230ca38284c695d29a30a662ba7396e07890f7944d3822463dc739e50c189f32c3bc8f1661ce534b99421bc4d9614cc5ed47554ae91aac8525e52aa978bb98b0ac9e22b22acc79421ee4698b3120e95b0c32b23bc7d0912b265c61861b363dc77827d8f17e48cb1991334564564ef1d2ad8234bcaee684ba9632b25fd8b55537))
(br 77
(br 153
(k 6 13 0x5554301fcf111a5d51328e48c2a6235552baac83f8ae87d18cc92febd879577123135890ad99917e61c97993554ab95d059334ef)
(br 69
(k 7 12 0xaa95f12f286186aa9b629a4bcae95363c53418633563554b715551c535910e91ce51c7784d2866748d09b98f25eb19135fc574c896131261c61a4623664cc692f2462fe3c45b8c10fa58d5d18654c5748d0b31762dc4b92f50d59)
(k 8 20 0x2aa16f3c46d99a12354c7b8ef30c1235746d8ef3345bc8f9531de618de2ee58d470aa99a978aa84d0488f71173355558d370c191b2a647ca69e51491424bc5ecaf8bd382284c6aba6455512f58ccd234624714cd29a33a134a38aa9c52ea51cd745d7f091aee3125ecafb021b416e8b8d32f62ecba9d23bc5dc618ef0d7554afa8e1de55426860c8baaab19754dd5b1551552465d59104d2c6554c90e91e518258cc3235610469795545556330233a73477a9a35d8b0c0abe28ecb8cb2f611e2aa9b8b79ee36cc30292e2af6534a38348f75555d09baf66f4c33221ab5ed7f1bd130db15548c6585549b92329a54cd4aeaae8c314725e2ac554bb9811f29b8e75ec3e47b9132aa4dc51c9193739cb70b716630cef1f454caf8ef30e28e60ce09812eaa683c43bc5908247cc319d19254c8f8ef1f55d56461cd79612be0c71b66681fc5b99a31c6bb3e46c4b94755543)))
(br 192
(k 8 21 0xaf9432d607355f1f5c156cd18509b9186668a195b19ad498b0e69591a919a64abeb08a38cb2d625d7f26667445c5b8918748aa704c93724cca1af615f35c66866933284b09b962477835c619331de268c48ef67445c999422443c4cd7541dd31235c918d2564451a92fef29331de2be48c778faba8a18c31de34c54d9d2eac386182abca3bce0b220b3b8a0c32e6ac9333bc1337148fab25dc2854765c2fe898f26241e2918792e66b97b67457ca48ef1f55d)
(br 197
(k 7 20 0x19a64406b4bf244c18cd234e294d2ae704ae9de9985dcbdb3a1f45743aeac9b13567797b17b09659991555370634e499111a334d89dd2baafaaa7545ecb08e73aaa6ac6266c48aaaea1cf12e23cba97b38a2ccc4b3a10f11ea99771de11a5644599a44d5534c6b8688649ae3345587792f2de5986686693322e5ac699592cc2cc4b9563446d8ef55543)
(br 174
(k 8 16 0xe88faaf8aa88d5ec1a431aaa9a957c2a657cd08fa6a4a688d5ed1307d35c1f4e281e2715132ea34464b3a1f434b52cb98902fc22cb713e899896742fc5e8d71e230c684de9611ae5fcb198d74555034d9d65cb097b31ae28388fa48829251c9bb2e1bc6d87c89b90f34d7767457c6d8f30de9d236c7998d5ec705790a38611ae52441aeecb9335540d2748db1f2e285b8fa6682cc6187d1d1182509a12f26355523677826e5cc8794226e30cef09b8b71de5ac99b8acb8028f2091947306619de468d767457c778fa5ed59)
(br 170
(br 187
(k 7 18 0x15b26e46cc890f2ce17e30cd30649aea1832455a8634c674af9d25ad930bca2e234c68af9861a6c89421752be46c4f8d716661b2e05e4d09b135a6749310e1ec599c13c4c31ce3a4b7097947234ef061b0e64c2d62f43d883142e0b1a5841de3c44fb82bc8d71d20f62cca3b22668668b723626e3ccc31de51c63559089a866449bb0e3457b)
(br 119
(k 6 14 0x5f8b71961ec69ad65fd9d0d3196bc8b32f610ecc899b1a33a5d47949b8e233a5e5c105f949244a68d31491ec5595b26e51c6b44cd8d29abd983234c3)
(br 72
(k 7 16 0x54c6da266ac5355717933233563322046ab2744eea92645870d731e6446886b8e22354316b07baa66acceb0e64cc78b3b2260c284ee87128ebc88f196698a386f1d22fc4f8b726635ce70b992328e3895b09796b6341b65b8d33dcc319a1865ac66ac6cb85843dc7111a6444fa261ee2ac358a49132c66446d97e6186191e31a47ca38cd1ee6448b8db32c2346db3a2662dce70f73457b)
(k 8 19 0x2d635c6187f326382e89910b599933aac9a618e2cc748d73225bd430de9831863e86b9993065fc34ca9ac65bcb3ab2c682de34ca19eeac8e92341792262fd5f37a6188f116035c7122cceab2788e722e3a4b714315f29a6f4a1aae36c5b85acd7b1a5fcc79831423243e8f316b17334c798cb235632b20f316e565c15e4cd0a98d756439c6d8e91aea192f02ddbd32227d431ad2b227d5f1ae36ccd0ac8cd22e69a6ec387b89f1762cc44d594cc29250cadabe54c39cb70999612dc699751e23ccc30f111a6685b8d328623466b1a2a650c5647893730cb58b991b19636ca48a19731e632c8d3356365c34c5f8b319636c748ac8659a636ccd1372665ac3e8ac93326e27cf71e651cc31593457b))))
(k 7 21 0xb083064cc91986344ef1a62aec4b3a0c9142234ac9432c2af8ef21e48c57cce90f2b24cd772d633a4cc77b1e55c134bb9336242aeaf99d2d63bc999135fde51bd2b650cc484518931e5fde51431f477aea0c931e57c879892c248c2c243ca197f635592eaf2af62c2133286284648ef3341dc398911aeacb3a5d5870c31ae34421e47c7795f2c244cbaa8e15744cb19433822fc779235ac68bca61d91)))))))
(br 42
(k 8 20 0x2864bc64ada61c3248b8d111aac9492fa16b564999491a25ec56418756d592da524bd986344ef12455c564f10db1432de75ad62be3bc36ca705ba925647795334d870db19233e674c39595f57b062d23112e79573561de325872f699a9a1432ba5f5a108d15f09abe96d0539d64bc8b86f5bc6d87d1a258cbdab22b25e98211a324267029cd1132665255d684e90f31a121e2f4e914248c524af97b1d29b8758f33b25f4a697b1ae998325332864dc4dd2f0c927cef6340ba1c545c539d2304be97b0ef27c29cb598b28543068982a4814e3bcd313e3454317a3aca391a1b65f44bca999b2f63bc4fb0e1de68a6ecc85083a86d8eb74c6590e20c20cbd13e1f434cbd98d1e674af216b2666488b0c6a6658cc30c31132867a56b0be89f325330a4688db2f2c8838a9baba29c2f4d105eab244d330f317a4f8978c926e57c6992317a619790778a731e6488b1a20c93acc364561)
(br 120
(k 3 4 0x690b2a6979)
(br 188
(k 5 12 0xdb1a26083082c9630d21f4bd9e6714759522667145fada2f42925f89f28635c6984f9a13cce9)
(k 8 21 0x21e292059525a130e72461cb1a5e574c90f311714e6495d122468b591714ee0835c459e645c74982166688469b11d6344bd0999925ac758d117a0758d117a2fdbd2667057d6c4704608eb336674d8a92bd8749490ef2265648d3823ac8793e0c11a21bceb3162fc6484fabe19d3bc759475ec0fa324c11a29b8bd9773263724dd8b362918bb94d2fa5ec9b30c25e524e91d65ecaf81d14ccc392f5b4e91864d8b79932f6a183a4e0afad884cd7f14654cae95918230c6c4ae9591d646b1655816e798b345c458a70a71162ccab1a22f428e29c609de619a61e62f47491303a45917a55cc59436f44bcd695d58c999132b2beac216d25e164ab1431a62fd6b0b097e1f41643e8d31bc40947246618ab99226c62c9189798b30c51ceb29c1926856d2c2998d716d45c5e9522da34421d6b13e30c5384789b3ccdb))))))))
(br 96
(br 152
(k 8 22 0xb598722e1e2ae9891230f11bc588c71d4bd035d8d1de328750a91de45d7512328e55cd31e20ef35a3dc8d1d636c30c6d8d31de0873bca72f41923bc7b9ad6343e9172a46f829c7790f31255c519172f4789ad1be2e8538db0fa37c550ea35a12322c3a46d87523c4196b0a91a64497a30e17432563525750f1061d7530d0f2c62921d446c4ed872de51c6f14911a6e5775ac27645c4f91b28e549bebe8ba854afa5b43ac6b8618e95d47886b87888b1bc9f2f45f4d68ba0bd624a48aa02493e6f41a8c90faba8ea1de2ec558eb1ee30c5ad590aa468564be9e113e2ac8d0ba5b448c748b70de22c619371426245597b2f5b94cc136324bab9a1843e8508b313620c3e8c91543a9e62ea17a1221de3a4a31565b47b8eb2342246d8b730c2ac9b8db2464f9a507597a17a36df51559909daee2da2ac6d8eaa485ddc1199186524e08f33bc26ecc8c965c69afaae99aaa845)
(br 170
(br 34
(k 8 16 0x2668c8438d317ac69a5332ac848c7b89312e664d12ba2256d1664bc6d87b8d698714237c5f9992924cd5908716630c4f87d1eeb685f8735ecaea260559de66444a7644c744ac9421deae92218e1be45ca191b28e43c9189f11cd715d0da46437c55c36aba2464595335a31c36c5f86f5ed6d13b04987d2845595d37c9118d14928622ca9a36ac84ec9798623cbd0ab95d4ec979de0f737c97851c6492332622d6d1de2269d86f5fc48c97aa6186635594cc9b)
(br 72
(br 42
(k 1 1 0x117)
(br 58
(k 6 17 0x288410320ad7726e34c524d09d637c6d8d717e03e8d1674889be284d50699373349e8eb1ae5e8bba2e39c19a558db1ce2853b)
(br 106
(k 8 17 0x2aea4845ce727a37c2e644c4c8d319aa497e1993665fc468b75241894228611e18d3b186688a186389318635c4f9be3bc9ea362261dc66437d49234a19111a62920c4a10a14dc34c739de4f55763415b3062f25ac91b329d8c73bc739131ae1de35c7386f23e31cbbabe2ee51ca493b5ec30c668ef2d65dc8f8cc97b2ae9d86b8e71b644c8fa8e23e4ec8d5b55d0a48ab1a20de3bc6f889af63dc8d0d715916e30ccc9892ce24d3b05b84ab6aa612c2dc918ef1163343e8895fc50cc497f1131ae39c4597a37ca16343bc6f8931ae44c5ba052c231c24cc18c71862ac6f575330d31dd19a2fc3186d37c17b524df46c4ec379492da57ca389d8fa4dc3181f43199a4dc9e97b3bd5d0ae88d0cd0ee5ec7bb3618cdf1de51c3e92355c1f4318b69de2f48b1472268b84bc284ef63451c334a39deae8778de08d635594cc9b)
(k 5 11 0xd11ee37c5d34a27c234c322e13e7483446588b2b627c5b91a7786f8ef17e48c51))))
(br 153
(br 106
(k 8 18 0xcb97b3125ad8d0bd0fa345611e60bd634cca262d64eca1913048c7b8a15ac459de50d8d19a38a5e435cbd2dc38a6646397a5245f9611a2bd9c156466450cce8cd23263c3bc5f8d11ae46553226acaea276525570618bfa921b5190599864bc8991a17e4bc208c310e1f47b96e25e6647b8d13bc0de919b31e2564468c91892f2ba99a15919a3bc468618ef0e71ae21bcac685992f16e22c738ab1bcbd0d117e5646b85b8ef5d4c75b433430c648835b4638b691a35c8147156118e18e3796eae85ed5d2924bc8983dc558c748c18ea499224664c930de3cc5fc559232de31e3796e19a2f4778f31be31d530c91563cc6f9c1226a392f5b424c3789da8e6246d16d0ef2f4c39830668fabd85847bb1a469c15649b)
(br 174
(k 7 14 0x246b689d8bf31e18b34261aae1865b4f318b0aac69de17a3dcb796e27665cbf8f308315646491adea98324d6a7674462c379c1464d091a0d727c3a8a715630c8b9be186898bf9ab0aa54c48c5b9532f66b53b226b0844cb691a54c6f9170891e622cc30c305e92370cad8f331e6848d1549b)
(k 8 21 0x6242a42882243a8a9194799a23ac23c9b1be618748f71be037986548770c629c5e8f10d23a4a19bd1d4ab0750752dabe8df136a483a88913645c548e90a21745e96e0c21d41d6ba952224c90344a70ef21e4388b11e48c6f9862fc2f4519921d235cd88891d6123634a90a24d82f4a92321d4ab05f11e43c4ec5590f1ee5496e2f2624c693b3621595d475525530d10ef2a42a4c906589b54c518a121e22c478891065ea5e1d630c5590f1ae2a41de64917077b0e43c9185510d8d07591e3dc4186b8f70aa5ecc91123781ee328ab0c92465fd751165eac231a4ec558c30ea6f8559e64f863ce0ad61a26b4e09af1ae44d672f6113232dcafa5ccb08b598f2f62dc3ccc317a37d890bd1beb68ab96f33e6b4be8df1d2345490491ee6b41a8d106252559075ba22a4a48d106139a4bcd9ac23cc564e91548d)))
(br 182
(br 106
(k 8 20 0xc694704f9ee34c7388b1de37c50cbc97522637d9906da8656cb59231ee3358f0d12fcb3aae1752de36cc32268792f06258f2ce37c77b1a3353b05ad490da3888d16e44c2dc5992f30c36ccd17a18f306c6a1eb18bc9a134a1232ea3dcc59bb5e46944955c36aba23e46cb79592ee50c9794737e2ba1e2b19132a65dc17eb19594eca192f0d2a924bcdf98f17a5746d6343bc6d8bf19b1de22c6da9250ca38df55c9b05b8d717e344f71de1aea198e19a39c6d9992b209b2ba25c6d95930d3b1792921367b9591b6a38a98898f74ec29266a8e564638db1ce4794317e19a564bb8ae88d2b23dcbba766b46b5430a48cd5d547332184df0f73457b)
(k 8 27 0x1463a26fccd8df1ee1442e9ad38ae09ab1231eee597b0d2ae8ae8ab17e43d971231e62fc6fac65643cc4d97918921eb18df5f457429c3eb2e236be90f1231d217479ac637c550ea1163a40de2a48c8d32463dcbd89b1125e8750a22d6468df0aba3237c558eb1e21a55d30c28cbd8d32ae79a8e175124558a90d234c7b822cdf23451cb7afa3c5491770652ea1d4a938a2f4292cc87b9491543a8a494e075292759be1f46185e9490fabc9c55742be2922f4538ca1d53b58cc904fa1e48c478d316e32417422443a8e4ec224550a21f49b36c324518f12a62ad430a98a71963a47bac63bd2f))
(br 177
(br 94
(k 7 14 0x78a2e36c39c638f73540b73dc6f1163a4248eb21e29c30c5ed0f2be15f31ec6ad6aca7a0bb16e3a43acb314e1d6bc99a2221bd592c21e25fc4590f1d229c9b4ec39c5b8b312e29c7b87593631c619891969784d8d311a3ac438b708795916e624458caa98668e72b243c689aa4f40c91e24d8b71a666aba31d37)
(k 8 20 0x9b8de4687723e1f42345d92332434c6ba2e2ee3257913d2ba5256b14e26e45c919191a64f4a48eb2ae1e66b47b8a72a4870a716f11e29ceb1ae32c3cc9e9a6a984d8570ea20c539be4bc25ecc95d1966888f92f0a21966b4a48c93ac5f4d68f3292bd86f8a70d23cc8f8d11e252491aae6186f88d33234c4da1e01d5891862dd3727abe83ab5a50c22c91a921ee3452f36c31c4690f1591a62fcd28ac911344286c3979246a48618df2858d036cdf1e2ab99a0c7634b727a18d222525a5574292564d6a260f32ccc31b11325e5991a24f57b0f7246574de83488b9b12bad28da13d2926255d0da6657b0df22e63837c78a924f55726cd5))
(br 187
(k 8 18 0x9b95b19248c28e4dc6f986ba91703297d324b59130619893ac918a317e9d820cef33e27c558d71923a4758d351c8b84f9231be6943bcd2b7a34d3757407d0de67434c478044ec9b87d2c2524c917d061584a498948c74aba43c2ba619be15d324618618df2343e8a931a50d6b0a715620c3b8bf1be174d122ebd84f8d717e344bd84f8bf0ef4dca3b5e246c18e91a67980c66942585520c574a19172343ac570fa2ea7c43ea92648d1149075aba5d454a8e11a4d8d308d11234cdf30c30c8b8e91ae34c5256b21e2fc6f86490f1e235c5f93e4ec3258f21c3a48b949186918778d32864ec4f91717e79aae0d15d48d95d26e1de2345ba7631ca194906ba8e2348b8ae8f71dec78d117e18d624d095d525570c6aba1475748b8bf55c4dcc71232baa495926c0c9136c69ad4ec9b8a1ac2524ac82f58d35a37c8b95d21ec48d15ecd5)
(br 141
(k 8 16 0x17a3a49e8db1beb78b72d6c69472ba19a35448c6193d1aa36c0b659c4699ac68a31beaea762a619a28d492d62b651caf9e2ac8378ab16e2cc3e8d11b63546f85247b8db2f23546fb1aac84f8b71e28980ca2f58d3c46f85e8d114636c8f30c17a30cbc8572b244c5b8619892465e4553342fc7b9132b22f4379893548b864a8e4d88b89f67d7b0ef08d27a354c68a31beae8648b71a66e4b08e928636c6fa2656407b98629ccd1aa2fa30c5393e9d94322e1be2fd895ed8b)
(br 172
(k 5 13 0x30cbd28e4dc235492d6137112618df0ba48c30c6f93e4bc8c8d52d6ba93b)
(br 197
(k 8 19 0x17d11a17a5f56155cada2648c1863546d9971e61f5992c25f4b38d89790fa1d45e8d51ce444ef0618751b6668e73446f4c78df14e3457b0258db6c4beb121573342ae469ab2a619a60cb5923354ef16e28c5f40d2ac25e58f334be9926b57b0ab9462ac35479af6c4aba9d85e4c69133543626f57530e5bcd99132760714f2a7636d89574c398d36645d7b0918c91b6aeabe08b73c3e89f3361366aaf21891b656c6997f2be30c3eaba43c2eac4af6be8ae87795f3acd1335371132c25d44d93b4bc27a2358f22e22ebd97d33662543)
(k 8 16 0x2ae574d297d0bd1543a96125e234744b59926689b9470cd14755c9795326c55d493541471b64f88d33543055c5bb7e66cb58a4aa66b4cd19f17a1b5d1286bd82f4de9e52be186bc8c495f24611223c3e8a765c551aa6683cc334d55e4cd8deafa2fe37c6ab12c786681d4cd3baaf97d5ec354c197b2feb08174d10ea36c6a85f4cd2f430c7985d0ea36c6ab12b58668bd99730c30c739de1de2fc7b85d0ea37c6a8db625670798c698f18d0de5b99abc8c68ef16e17a758c693eb58bc9d13ba149334c935abd82dc469ad3343eac20c30d8ba2af88d3343247d35a68418654c5199acc9360c999f2d6155992c21e667cd68ee6acef14608f13618664b366b57b2bebe8be9831120e92dcc38f7123234611571b66eccf8a316e155990ef376b5823c5f86f2ae28d9959c3cc5e8d55ed895753b))))))))))
(br 158
(br 186
(k 8 17 0xa187c8ef2925885122e1562e4699231b62463bc6d8621a42c46f9a52c2624f929222ebe87c8c30de36c3e8ab246548ea04f8bf5748b8e729237d572c204a0f937aab9a12468cada04a734a4ac61425248c9bd6043bc55844cf9302232a4989284c70285132c66c45992328e61a1e6a82daaf967026c65b0654cd0a263acaf8ef2daab9861d648c898e729c3c491ad63123a41bca106f3c4518c70b68d71de329d6ae8789a509796d57cd0b460c0ba2328d5574194c08be98e3ad6b58cbd)
(br 80
(k 7 15 0x1ee6644658122e09333e51c6baae46c2de734af99b55cc322e6249da922767c86a4c0ab229231c2dc738695640d2acace0c23c48b9c133abd839d135fcc4b8aae81be1a55d564a48f31f24643e4afbcab586f9ad0c304dd8d37cb5a923e5e537a57563)
(k 8 20 0x1661f5a31e62246b9863463cc5b4ac9be6691703e46f91943d6f2f64ec3e419a35c5f861755191e2b185246d9be2f47887788b1ae1be3bc6da923e469986ab917045ada30e7cad6c69bd09d8c322e6a4e2b1ad888791710f1aeea887bc2b0866cacaae2c659c8d93f24645cb7b1a5b4d6845d8d2da6b5d505b2da5acf103bcb19865acf12f581038b1a1bcb68f31ae19a11233491b1a1bcb68f31aeea8b6a052343cc4957437c778f322e1ae3cd8131c2ba5f90f1867349104482919a754c096311a09b9591bc2f93b3c4798ef1f24bcc322e06b1de6647c98645d7b16c1ee6195d17a2fc51c8887d3bc798db1490be2f49b8ea98133237cdeac6378ae91645d571173022dcc71432449b)))
(br 155
(k 7 16 0x2445f87d39a2dc498669a92f69d8092668bf122ce9a55dc3c5750cd2eac08db1331222ae7047d47baa651d1327605b8b631daf2ae19a3bc911f4a10489811f5631a502386138269478b3a1c4a10705a5276ce91aac82dcf11ce2ac2be31cc7875116ce9422be735592c66242dc738c71762fcacaee33a46afe18e1f4c9)
(br 100
(k 7 14 0x234a393f0920a489f30d591ae0eaae634136ab86d1b63e82244d98636c5f86da3e4fc1b4208b715636c4da8e54d6d0db0db30c368788db1be27c57c6d86d13e61a8ebd83586d1ae63835c714368452ce39c89082b688d4cc2da2dc3e8772ae918e7035c6d8bf106b6b1a55d5f0f308d1e6ac85d17e35c6f8db26c55cad8d71e636c5f8492665087b8f31ce2ec6d89f17e4cc3683e86d2dad28af9677541f5615ed3b)
(br 80
(k 7 19 0x5dd9d0fa44c9f95303e8899d560466a924fc778e69a527e51ca9834afe5cd5924416b17e5fc6b977524a998b2465cd9d0fa39d570cea92bd8d48d307d2245b8692b21aea393f3c435c8998e0bd96f2a662cad95748c8997367465cc48ef5d5330c328e24caf8b708f48c5f8f32b62463e4cb8e71e6246ad97b2442f25dd5f1ee3c4bdb4a4cd3b)
(k 8 20 0x16d1de51c34d3f1ce0bf5b4e89a92c29d8ac8a3aee3cc8f85ccb71e699844cb72b23363bdc51132b2d29772c61de2665b9cd30e0ac9135b4e69a930661c61754d2a76159266b697323ea98899a6c6820c3588f34a9d86d22634c44c7d0c35b411eb69a5564674a99135d57b0ef27651c3e81dccd226598618da4fc998871aeab9e20448293345f891674b682b29d89122634ca397b676051cd0b0a4644c6984fcbf33a47cabb32b68af99939ab1839cc1adac58bd88712244d7705b438966f38ab88f166525994ec18635c3793f19a23e24ada3c4b9851c9dbcebdab2d291a078b1a31cab99f22236ccdabe5ec9f811ad2a46a38468d2a8ebb8d284fcbd947694a99d55b56312316e4fc36b0219948c5f8db08d37d3b0c78d32f66845b9e28987148f93f342b68190a39235b478a05234bcab216d2b2292565c5246789754cc9b)))))))
(br 84
(br 102
(br 170
(br 58
(k 8 20 0x61cef22e1b1106524e11ee03e949384a73248c85385b34c5fac61a64643e9231921061ecbd1b65fd5711735c29cbd8a49895ac708c7aae2aceb0cf87f2e6624d29a16b48d8a68db3eaab8d71632f5790c3196384419471b627c698ab37c2fc5788b0f61ac3e89b1310bf2927587d30c89917035106708770c589b3847599206948c6197a1d6464649ae2de66c538b72b620c708649d60de2dc798c30f2638a396f2466b8c496162d531560810de154c31c26fa6618636c34c871c2464d1)
(br 42
(k 8 20 0x918d313e0d35356317529212f684f497553427c29aa98ce4bc7990614d1f43090e18d5ac6346fafa26c7b32405ac97ac6ccafa714d09915d4810d22c622ce29a10c310e22c69917184bd03d88713e2dc618bd124308eb6242924c497942142312758891a6308ba18631630c3ac2eb12cc8c685d58c312a68c246c8d153186234ab8610612fa5b4b1b121f45ac2d65b85d06a48c610fac6a1e2d662cbd95332266cd59890c69571633248c937754a4aea17a715995e429a59cc31e637c918c92a619246491aeab082e8379171b658c174248652f6c6b1220cba9190d734a36c5f5632f6919610b091a714578491b61748734417437c8d1d64645848c93b1d616d6b0eb232fb83ac6b91a458708df1d6c786198b11a3ac8cafa24635c758df25e418c59132764bca11793aa584c914d3122dc4f869131234b699d3cc324bc8bcb22684a48d15d533)
(br 52
(k 7 16 0x1d63dc3b8bd1a6538c89531a62bc3b9422ac1dc4f8b71567983b91e2fc6b83b86f14227c578659d623c6b8bf2fa99836db131235c3e9174f416e3bc234c30faec8b591305aca1bb270ac627c48d5715635d4d17911a2e81e94d1ae1c2246a6aae458708a988d2d623d8b3125b49d8d74cc8b8a687d0f636c6589d96d4cc30d573cd8d)
(br 153
(k 8 18 0x3ac6588b15608f0ba988bf2da35d230d697b5858327645c4c49d8a695e5b4f30a48d6ac21758322e5ac7996d27635cb716b2ae5842e8f327648c4c49d9de5b49f0989231e63bd4d63c63c2e9ad17a234524c785d3ac534ef2d65b52f0bd1de08b3845d06a21e4dc558cb061764b70f313e35c3624685d6ad2329ac48c489786f17e6498f16e48c2dc9198b35c4ec798cb04787b6c4b73667796d54c6b406a6485d4c40ba14e648af6b57f0a715e15e29c5f992619891312c244c618ab1e62fcc48d72dc30c5f85d27c5fc3245f96e35616e309cd0ba988898f70fe48c578c327c6b97a2d63245bcc79d62862fd132da978709891921a2c89790649ee1c2c38d73121124dc4789b37d8b54d75)
(k 8 22 0xc38d30ba1ac87ac60b7156156a49375343446f8ab5d5770659b64ec19243c9194e34c47ad61b655cbb93b5e46891710f2bc55832d632dc324f31ec48c7b8df0671362ac6d8431be0f5f712316ee189b9e62fc458a485fa6e37c9e82f477afe0b69e8df116abaea618878698ef0bd27a3accb15e3d8bf055d471b62fc4597a618b196e186798ab6241965345f8f30e117e6183f8eb16e2fcc91eeb18ef4bc07b324458bf24645c618f312336c9eaae4f8d586b8e12f45fca1aae5bc4bcab8ef3129e8eb93d3124f95302e8bd1b66949192f16e9b93d13728e4f4bfaaebaac20d31ae37c2e8351a243c65830c3d8df0de4f4490baabb121865ac5e9990539c235c6f8d1186b186f8ef0f66246585d1a20f66196155c55c6ba2e0d71d63441a8cb624d896109f1861ec458cb55cf36348d0ef1ae37d1b)))))
(br 158
(k 7 16 0x2464645f86a164618df0d731c6d8619d6172464be92357c34c9191917a36c6f11b2fa48cab0bd1c236c8ba6e23236c6b9171c23e88c8d70fe2ae58c348b622e3bc3eabe232508ab11930c6f8eb0df1d65f85588f17d1b66fc588ab3364bcc792362c4bca3923156509174dc65)
(k 8 20 0x6e4a4a465f45f95f232b1af62c66e48cb1a0649793848ba923e48c8bf55c5fca993f30e5e42fcf964422c3e9ae0b61fcc89de153324658bf1566f82926f8b7186648bf0bf2ac988795574dcc89d60e11d66192f22e51c798db1132ee9b9a22da634e29d53b26441136e4eabca9b8c09d93121815fca98d7b72174ef1ae645234cc46cc48ef1562362ac5b9531dea48bf25e48c645311494cc2eea99912b613e54c588bf55d376c42da764af9920f2953312999313bc6ba460df3248b8f91868c84c4999a51771f5e54dc35c6585e56d166bd8df34c23655c77a322fc919112624cc5bcad89898b55d370ef302694888fad88888c31de3cc6d85dc899117953734475)))
(br 186
(br 120
(k 3 5 0x1d45b15e6987f)
(br 177
(k 8 19 0x64c4587f25c738738eb29c1366e4349c250857cc79a506a154e155448ccf8f93420e7385570af94731eb69a154cd715e1ee54c3a98e1b639c918752625f8584a9aaa4c4d30d195328e1d41a84114234c919c23dccb05d0b24c429c658ca5c8638d89a12e46595759c5559905d8c72465ecc094226268c458b134c14234ce132c68ceb0eb2f632c7b9552fd6b0670e22623852f0be2bc34caf8e71d42a6684a09c2aa86997e35c2fc6b8f724665817cb91ae32ccd8d33422bc554bf59cc3)
(k 8 18 0x18b2ae1c4226c095f0ab9c2a09890c222630c1a9a145c7c8ab93f2be3acd71ce50832c2f85511b0da634d72268b832227c73a26ab999504504eb09b1962fc9194e2ce35c6589f1de46c5f9862a61a63bc5386991eab93f0d719630d5f246d886b8ef2263ac538c32bc14e6045d0c25c86b8cb2d62dc778a72462e441036d5739aa08739572f6634c48db5b45c98126e48c691946cc618449d562d550a39173421860c3644cc9422fcc48ca34c3aaa098718f5acb39bf22eaaaae4fd31)))
(k 1 1 0xd3)))
(br 192
(br 106
(br 140
(k 7 17 0xab93f31a2ae6348b851c8970cdcace19b386a49b93322d691ada0af524a998f1b13121bed0aaebd95b0ef37248d6f19931e51d631a108a342d886175452470aea04937c5108894737ceaa056f4284619631defa8524ba852449aae58cba97f0ef2fe5d5b116cc30fe5acf1)
(br 210
(k 8 17 0x6185133a6c40ef17e3a56d524c90b6822e3e8a1524c91dd5f07495b1c2a48bd05f8e91c2a48bd6ac28a4627e7544cdb109f9561dc509471863bc7d4dc0d71d2b6a920999ee3bc1de2ac6d8fa2fcc91c2a48bd48c5ac378ab1422fc979ad17aaf8f905bd33166284918fa57d375fc5bcd593303e9432ae2595f0ee2ee63c9194328ebdb8218661d632b217350c5b8675430e234c5b9cd6ad6b137356c58d587719ac88a495f2465ac618af1492dc334aba8e19a2bcbd2b22deb1ab606d2261fca391630c13e30cbd896d587715e27e67cb195730631ed58777356d04ccb7382244899637342295f1323343e8a496b33abd8ef0a499a1ae57c4d9160b5a92669de26658cab9a17356d5fcf1)
(br 226
(br 100
(k 7 18 0x4397e2dc57cc3a7e31c1ad23e26cbaafe3c54930c17f2ce9991f2b64fc63ada61c31d5f0c20db0fab68da0df1861856d55cd705b4ef16e1e2bd8a4936e7826c6f8fa983334e498f5b58d1e656cc38d5ac29d8d09331a132e69dfd2ae5ec47c5d93b0bfb0e57d9f31a31cb9b3a54d5915718e5ccc69532f60b709e3f8c70a23e9423fa55c50826cbfb3e63463b3a16e13656c7996131a2dd9d4ed37)
(br 155
(k 8 19 0x4d8e122411227c6d96e56c7b8bb18655c598f919a3e81762fc59abe6259b18f226d58bc8b364ccb973037a265d4acb162bc798af973312c69e22a66ac74ce09231ee3a6ab8cd1c20ded5abe5ccad8d595b2e67988b99f3567845795b31c70457b1a62433e488c715f1d21c49f8cd2e6c6870aae18e55c07f156e78f718eaf9732aecebc23c4184ba9170f6598af1f4a101864d8fa2bc63862d9d284e10788f767419a3eb9a6ad5f18b6257f1ab28e724dd8668db1a16b4a3b3a33a342c69e25857b)
(br 195
(k 6 11 0x4d98b0fa3bcaf8e117a584624cb8ef2c22dcafb3e1e63846f84d8f32ceab99f2b612333e4d9ce39a56c4d96e9d8c7)
(br 115
(k 6 13 0x2a63ccafae61de26c9f93b15328e2643e89b22e22e1f58d57c54d732462f657d593c42be48c4fd7f2a65cdcf1e62263c43e95b2e65657b0612fe6acbc953634a1)
(k 8 20 0x2da13f33e4442ae2ec61b9e2cc639a6b6abe4cc3e8ab8a38bf15e6c4abb0664c44d8f03515717e63cc993f136b6b3e16d54d9716d2b248d8b16d2925657b1e702e8bf79d3b1a1306ab8afb3e2aecb8a9ad6276c79596342bc8b89d98b3769193f3cc564334bd8bf2a6af98b27e8f85b8ef19f3625ecc691f0b722e2ccbd86f31a47c7757c79ace2664fc8f8af8ef17e5ac5ac3e8ab4fc9991268479ae62da734bd99f1672f63785f8b75247998d0d747c9f8618c69ae3cc899335cc674c697b5657f3c41490de3843e87b8ce9a63b86157c7043794913691833e55d235249f98b5fca9b9e3cc0e119ae7b3a19b3569d9537d55b030d5f1f51f15f1c2525730918f32ae54d9d23e5cc3cc4ed9d2e678af62462fc7887358916e33abd8e132e32e30a764fca997315f2e64fd7f63448c2887d0e12ea34c5f959784bf91331ca1)))))
(br 200
(k 5 10 0x1376aca997f0c2ce8c90bc8b72ea5e9e20f130cba8e71be9e86d)
(br 80
(br 198
(k 7 13 0x3a4d68bd1de55cb18e12d648c4dd3d07138258c246e092f4f4c49e23e43eaa99c124639a9e8524a9b3a4f43123dc9e9c1675370c7a7a47c9f9732bc24430953382a68c95742a65bcb3973524978ae88b4dca195f09bb364bcb39432beac9e21e250c6755d4cdd5)
(br 155
(k 8 19 0x33a51c7999a998f92c60f662ccf91707b24651ccd1b62be898bf19218444c7095b2449e83a6e793d0fa56d5719706d9ab6755f31c31dad159342999dd1e162575574754a693d1432668996322c19d4ccb1957524704558bf1924f42fc558d3159784a38c95d55d37c5243847b9132b262c9e86398b0f60fa3dcd3b2e774c4aeaae834d5d56c7c95e4ec0b261cf108b22662c6395b0c91b62be3c5593926b4d783a4f457c3e8bf8bd4ccc5aeaae89eac62a6336684cb98927a29a624eeaea4ed5d0e15243dc798c91b6438384a98ef1bcdcaf60c71b63363e9232765ed5d372af8f955cc3)
(k 8 21 0x32cbc93d13d0acb3a4f5d55743bd6b14919d22e47c97943754b5af631250c9e89793f2b23bca1917244999750fac386246991f28e5d4cd0c71e29e853454cb38ef31dcf0de98e63d890ceace4cca698b2a61dead8bc94d2ee4cca99ae33ac4baaae8aeac6159534cc9dd2c66f4d68ce959266534a998b2f26fcc791f574674f1372bd82f634cf15248f83859d2eaaeaae4ed2319d1895d47c87899d1e647c5f9531a633aeaabab982c82a8619737546b93b574c90acb3a1f49e85b8c916637c5f870b123bc58ca39735ec1be18448b3a57870899b2e2467f4a9bba34cc4aea4ed5d39c0c927e55d4917a2a6705d5674ba83c251cdc9c12febcbca5d4b59e23e4e688997f18e1572ee31c4897313f1859d754a993b5755f)))
(br 155
(k 8 18 0x13d1f22f49f88b1d245cb193319d1f53d2684d68772b2648355742b23821443c889312aeb3a4f45745745753d44d7b05659d27aaea7618640ace93d22c2449e93f2bcf10ce87109ae683bcc79595749f8af22e4ccaf9e25981c1574bcb3a4f4b78bcabe564f12c6c68ce93d3122b222648c66aae2bc9f8525634f4f17943ba648790ce947574adab24cc9e82b251cd381d6749e9a15759701559d5755f2866257503093d0e27041f4ad8d327abaaba6e4e1)
(br 185
(k 6 12 0x55c77889b3a28e5ed6d1864ccf11c229a5ec698ef2b21923c4e08c335a4cd6d06a15f35ccd9a154c70aba2ae3721f4b58611f2668e116d16b1de9f95329a3845b55f57575)
(br 195
(k 7 18 0x9196d27a73427657c778b739c4ec334d69671ee5641d1ae3a4b69920d55d09f8a494322ea6b3a4ec2864bc912365bd3d19d27ae08ae93d1a657c779592ce50ca49170c32264f4b394355d531c11791a6564a18ef2be4891618f4f49d8918930da60cb78c92be61ada788ae9b9384998669b918e50ca49230afaba50cc91892be3bca19e24cd75)
(br 115
(k 7 16 0x15e15edf8af8af2c648c7516e22c9e84c88b0c922e56c5d8d32242093327e39a1144498909b4ec1322c95e34d230648b71dc88953147222b6abe0b32662fcb71a63bc3508b22e4cc9f9d238437a2661e24f489312919ae44caf8e15d55d)
(br 175
(k 7 15 0xfa5b4eaa92648bd0ceaa66ac356a4af61535e4d58565491f4910b1a926b85249f9575e56d0d88c32f58b11717ead97f0c913660cc597b2b648cac96d1b4b59e2734324489130c9226104449a13c4a988f82c8412a67883a27654cc78c199f324e49cd3822a6c49ad18eb682c8990f26843356d2a61a8e10e79922ae3245b97f186788a99674fcbb8c75d55d)
(br 145
(k 8 20 0x15b1f4d899d524c927a08d9572a62bcc1ada58c45a922f4778e7ab22f634c489a31de9e9e26647c819ab69593c43c4b19174f433e3dc8f9593c41a8e699b33e55cc79ae1ee59d895742b2ae85e4649cd0b31a632c55b06aea8e2ba0c95753b63c31e66c31ccfadaae959236ad83c4a4b3abb96f3bc1e21a13c4e69772f26245929aae9632de16739a5e55d5645742696f584574b184d2b24f45b4b1a76ad87c8ef132a48888b133a135332bdd507741363e96717e54cc5ada34ca69921de6c4f10444a9aba6e56d55ccd05b4ac9923c4ef0f12ba47d4d27a3e4c30ab8c33c4136524448c32a62dd5d0c2649ae65c57461b12ba8e1)
(k 7 18 0x16b05eaf230cb19572fe56c9e96b5342b233a4f5d53bd5d2661532ea5655d26650d9715d28658cb593b62455cac93d2762ba4f4c4baa5ad8d149266564bf9570d789f68d3d1132864f432e6bcc7a7a3248b97957499baabd8ab98f3665e4a19170a99a13665e95d4cca484cccf9130ab5d55d22e32c5ec9988f30c30c438af15632cd30d716645a8e28e6f4cc8af22645c8f94329ab5ada1471164497b2b22b22ec5f8c91ae26cc793f5746d))))))))))))
(k 8 21 0x69c58cad9332d6d2923525e535a2f40e131e918df4cc9b95d1a61d6afb560f12865e94930e575532220e94cc9b8b683853348c6f937324dc8a11e22463c4ef06f8ef28ed29532ee725572ba57d7f0eb18636cae8ef1331dea18df28c3ae5ac919ab2a6a49b91c257cc5b622922f4d89330c9574b9af20a98fe6997f26628cf91370aa384a995f1d65e4b68698c32fe28c999f2c881491f4f1794d68b59a722e68d6d189074ada3c4c49ae30c798db2ba0a351cae88b19646cad98b2d654cef48c5748b8df1862fc588ae95648c78abe15735ab69a616d57cf91d41d636c8b9623a43c96d1c2464e883c4084c317e2ac30cc19a65acb69897d46d9a13a2ae8184e11862c4534db1049fd37ad29c924646434942734e88f1112232624e88db57455d99194384674d48e6835114e89e5262508738692867884d8ae9631d2919171ce624574c48e922e3bd370ef18636c75afa22e48c3097d384652f53d))
(br 120
(br 186
(br 104
(k 7 17 0x51cc49491472921098d25e34c4491930c50cab0bd1863bc8ca9a26e4bca39632920fa30c891b13122f430c59c3aafe6c4c898955ca18ac9896347787788f226bd8bf95ea68b58a3aee3cc8f8a38bb2b62be3bd7723e65cb1a1e15333e5548f97757c7788755cd898914737a5349baf6ae8b691b27e4dc8f86196627e5e8bb1542b22f6b6989087adabb8f323ea39376a4d5)
(br 81
(k 6 17 0x9b1ae8b87d28622c9788ba9229c8c8c31de1492dc649a514e464619431de31245cbd0ef22e58a9a4f4312408cb23222e3a4a192f1621022c589232a6877a7a5745388b9232323484bc61aaa648ea668e7)
(br 94
(k 8 25 0xc328205d88f27a5b4ef30ccd054d6d2b25fd1319a4c4335551411ce9e8a71fc30c4d8bf1de57c3547f0b6aaa534c495f19a87b1a10629c478970fe06693d2da77986878e75ec1aa34d552824f4b69430c314e25c47af60c319a2bcd526287ac61ce50c6845f8cd2da59c878ef262226b589f28e2cc26e51c9889f334bb96d5542da9e923312a688791e39cc314e564a0aae0f67589e8439de1c427a4fca39aa4c48b28210e758a732c1a64c44f9570a110261aaa2fe6ac69465af619630c5797b3124dca09d1554d50d49aa39c0e2d08655b4988698d562c5b4988a98a12d65b4a39316a4d89a53162bd7b10f58c7589194105a4c4334b69363accb4f55d07508317e2ba27c5587b1fc7592f554c9)
(br 106
(br 189
(k 7 20 0x1f131a624e299d1d13166a4a396d4f4bb9590af0a99552fe1531e43d89f5e43e8ef28e5dc978b661a926b468c7989b2ee19b51cd291f33a554bc9492ee6685b4c79b1292ab9bd33645cbba262aa6745b547312a994d0186378b721e2fc5799f684ee9ad29a5dcaaa266253713d3523249198929a5b58b0b694934aa394d5643429b94d28e524bf91f09b23c5fc5f95522647cb312e16e47d0f58d5d)
(br 198
(k 6 12 0xa0a7a1414f50f352cc85e56d35245c246619792da6a56352423261cb6a92664b586156418645c6697662c658c92465acac83bc899866a4a093d52557)
(k 8 19 0xb11dc5f8a48b13226e4cca7a13d574cd0d591726e26cd196b5751302dc775757713f23656caa9995641475b45089b1deae8a395b2465dc3e8b135c8983b95e4f57f0674cd57434aaea26d88229413524fcac9ad17f27a59cb986f11368c9b91f5745fc9baee1863bc8caa62ba1148cac61232a6ae83796e3bc8c93762c3bc6b8e72262dc5d8bf56c2b254c89abab581d2a99731ae4fcdc9a329ab68ae9871d235cf29b95649195b2d615954c9f92f2463bd8b057cd72a648c50947186ae9ad58c58916878918bb3322a657c4f8ef34a624bb89191b2265acc58ef2cc0fe24651c8f86f2eeaf8ef2cc7d57451c3f89f24628e89a2e2923244da822922ba54c8d94d57c698a99130a9a3643cc58cb3229e9475b45057705f8cb24623ca3a92b195930d57)))
(k 8 14 0xbf31a2da62c9894d27e3f92f075aaa0d41fc2d88f93632d532ee7989e8b70f627a26e4098d3bc2aaac8450b30fa2245088151c979d66184fcc697b0eb16d2622ecada7e7996e30c7793e14919430d3d2c42ba1f4758cb1861d2bd8ea558a395905d96b19640aaa4f45655d2da1e50695549ea92574449991025b4eb43c3621554942a16d31a6e4d6af2564e49b1322328699430b71563cc3bc9b17ebd98d09b2864bceb03a9b11d62ad4726e62c9895725e3faaa114c9)))))
(br 170
(br 100
(k 8 19 0xaf154be9ad112748748d70ba5b42dc448d713e2a86b8a31d497a2e0979de3cc9b0e90ea4bcbf17628c558d714d27c6b4448d299138245c7992f2b2a685d14635cb6b1a99812f2f4cc9de34cbb9572922a89f0ab96b31a4bcc39de34d4d146538578d71f42da564ab9de3ac519861862dc669bd28203f9562ec0fe2c8d735a5bada0de565790b699a5658d4cc196b69130c32ed570448d69cf362378f316d2b2c6a661a6ab8770fa32c362a49571fc68af61d22fc8f86f1ae3443eac60cd1562ec5ba7634c9b89d9bd5ec0d322428ada17e2ec618d716ebb9635255d09b8ee5fca491b2b25783a4164d68771fd5d30e0ea1bca08bf85d17e5daae3a25b42eea49bd574d6991332bd81792fc5934a5b43e9ad16d632b22a66342a66b4cc8cb5b46b9b125e44d492ba5653326cd5)
(br 177
(br 196
(k 7 17 0x6b4b69cd2ba2ba5256b31e5f44ec9b89b35a2ee1ed172d62ba7991f1172bac7af60cb2f4688516342dc5d0cb11226c40a1e17f06924da10a499117a32c8f8f72824896e2bc8793b2f61b42aea49411a650d6b0c88d11329d94163cd5)
(br 190
(k 1 1 0xcd)
(br 94
(k 7 21 0x1ce574a08d112e176cf8f73544c8a9a9a15323e69b2211731e34a54d412ba6a94d26c45c73aae43c3dce91d605d9ee31a6955935408f1766a8e96344899a43c644d88f72cc334619a63ad5f050c9e93b2b25aca09aa2e991132534578f72623acb70379aa33233457a2e22eae86aaf229c334759a22766182fc619aa4f4eead6bd86446891718623247d6b0f73225b97b3556d0c69162644bccd12e55c204c326247ccb)
(k 8 25 0x2be34cde81bccf9b157c6989928245c56418c69926458a4aae43cbf159342464bb15e2be64c6b8af21eae8c391922e2bc699412b2c787b9191a6332ac99137ab582c8b5a92a18a499937a694524aead645cc7af625e504cb1491491b4578619132ce47c57af643c4f5572cc27a37a17f694e894232d5d0306c68632ee61bcaa48a48cb27a5356b244332a491934aac86f55d0f29a50a233232db32ba5ac915248b199504b70c68932d6a4ada0a222418c8c96d2ec658b315e688a4837869292ae8349ad2b25243baf62bc878524a69ad1d23485b55d3325357b01e4bd9b1694309aa488eb1021d4bc87494e43cb715d35e17e5fcd6af64bc1ed0f1592445256d2ae232d085dcc19592d6a488125ea6986344cd))))
(br 189
(br 104
(k 6 13 0xaa7606f6f41bca4b1a236c89a55640deacb161592862ecf75dc2ac5d87b1ee2e80b628c288c596d55c99a9a1f4448810aa6186587b2accd)
(br 101
(k 7 14 0x51c798355492fa6255d04095730c5385d1d644cc58995e446d5918d3121493326b4c32266c4c48a99a529aac875d531e644cc79366aa660a4a8e54c4095b2be2fccd226186634b699d1025f42e9315744c9595dc1862bc525593549e9130d55dd6b)
(br 117
(k 2 3 0x5347985d)
(br 121
(k 4 7 0x26c4f9862bc5f4c89790552bac495909f664cd)
(br 187
(k 6 12 0x15e698bb055cef534c30ae94930cc896d0b32ba1f4b6a8e1d134a6f4b6abac79170308b7286e894d2da644644c498d30cdead6564d5)
(br 198
(k 7 20 0x37a2ba744af9b337a9d96d3126a82865e9493322de5fdbd34a6a89da7a45d590184d69134ccd527a2bcae8990bf9ad33a574c49b14cc4c8af4ec98b1e0bf16e332534369866c44ec5b913186d98af09986f15654cd9b964f4ec94d15e50cef37a6a8a99a65742ce6ab1215d744debbab597d)
(k 8 20 0x1176cce295d08b9a6898b69992bc63c228810d2695b12620a6af26c4ab9aa4f4ae9865f4355910c3332c482b244c59a6655c8d9aa4f42a62dd8f236205b1312c593b0664c30fa1534cd593221861f4acaf26a86a9a629c02599b322deab2774ce95d354990b682fc3e8770fede9c9132645590ba6745b9aa5593105d96d355170349913321f4d50b6aba644cc9173126693119d36255c2b2cc95d3626a88d8ef14e6997d31239cc30619593548b9432ac54c54c8993163cbe95f2b26258b10f3164c49b9432bc9d8dee782da3781bcb74ccd51330d3335173121ceac8525790fa4ecac9b10ea5593113b2b24f45e8d89a605fada4ecd89ad2b26a9894cc54d0f2ae13326e57c9d93d0d2624d5574739860d32666195d3123a43493b1cebe9360b707d2b26a8a73351f)))))))
(br 101
(k 8 24 0x1891866c4979e62ba66428ed09b319a3cc6ba665045e86199123647c6b8f359c6894903cd991ae9991b34aac83e9932b221e6c428eb697f17f62ca98308c32a66c5412dd5d12f186b78a988b0c634c97b1e899aa4f44cc8791f23666c0b72b26a8d74cc519b12263ad530d527a1fc878eb2b2af82dc4cd592fe6a9b121e28c9e8eb56c9b05d0b68d5b06624698689eea39532be6a93105e4b6a8e524c899d25e564d5146b7aee28e4bca985dcc79b12264bcd526c79a9a17a2a6266b697711f3324cc97a826a931054ccfa6634cd29193549e95f5641134cc228af1ae4f48795f23e4bcbb8990fa344d5262c797d02a635c898ab0fe694b798f5646687b96764cd8a664bc8c8d32be47cd52624f56b63417626cc59aa18d2d66197a1de2fc798b59aabb98f03b93d1ae6a8c3136438a38bf0ba62ca093d0af93d2fa1f44b30c7988127d57)
(br 104
(k 7 20 0x2cc5d0458ac8eaa688930c1ecab0ab1662bca397f2f237a6746f58d2864885d87f1e62761bc6b44396f22c8797e15f31a39c379265ac79ace286c79471432ac598a386f3065acad94321e57ada1bd2de55d6d0bf1764ec5aca3b267b8bf8ef31257d675dc17e21c578bfabe50c9131215d4ec618378c231e57437aa604b4cc5786f5fd6d0f72cebbb162da2ccb7b224bc57c18635d53286999a5564d5)
(br 105
(k 7 17 0x23cd50e7156c78cf9b12e65f4b71b31bcb58ab86f2d62823bc799861862d6378a19e6204a999ab684dca38ab334bea621865ac9899f05e9224c55d2bc1894c45399a8f8988811264f43357d09e8ab44ca9b1e4d86a93d1135cc4f4f4ace2aea185389b2baa998f2fa15d46c8b9435ac4cb1a26e50c9888997d1563cc73a7a54d8b0bf02f8b72ce51d6d13716e635ab44c28e3cc988c7a6eae8a18b32361aa3087714eab99abb8328752ee6b959)
(br 198
(br 76
(k 4 11 0x13b0c31766948d8d72be50d5915e574d5)
(k 8 22 0x35a5648b8511e60d71662fc6183343eb1e9d9592a6b58a48cb919564524558bd16663caca2632e764d08d72264898959cb989b35418f2f29d94127a4882764dcbf9532ee5b86f3166a99a08f27c3826c4d29aa668eb2625e86a815f3ea67d3b2ee5b9aa6693106a9a14ec759313bd6b2faae82ba8988d95e15d1ee668ef15ec79aa15916e5dca095d2be6a9ae15d2824bc999bd15e50cd55ac354bf8a362c758f32620ef334694bb913354be84530d6f06b8af18632e1f4879a519d63d3b2920f71de30d6b30e79413e3dc61896184f2b822323bc4dafe6cc15d7b4ddad66cc3345989b276c78613ca5b84db060b76ecc189b54c574334898d73dd67292565331491433dd6f32203dc749835fcb39592869991b2f5bd3556d05b4cc91721e59c59c9e9266ab4219d142724489aa0ef2ee6a94d22e3cccd2625b56b039c7787d1aee097f3549e84f82e9129d8999ee4c438227cd53cc75b1e5f557))
(br 77
(k 8 19 0x2acd885b46b8de22c6684ec9b92622c669762cc18cb73541221de6c55316e6a8eb2f4be82ac3d9e613b1eebf92f0664c9b7ab692f54c61c9799f3d23dc89b060bf54c8b8f31ae524cc9135bc2f46b999564d54cc8785641ae56cc596f2fe5dcd093d22648aba6aa3602ccbf8961dc5e9911ee4f4498de6a86a8f30259aa28d1714ec7aae2ae54cb785b4d89ab30e2f47ba665dc9b93d25e2ba4bcc88f709daba11e5bc8925e3dd332dc2662c93d17a4bc4cc9793b3dcc89261b4ac9aa29267caf97712655c368f72b26449e9ae39cc3)
(br 143
(k 4 6 0x7590f23655c5e85745b99a0bf21e66ada564d5)
(br 187
(k 7 20 0x2ac5e8a72322dc2f4c31de1cf1d2488504bc94743cbfada1bd0ee2cc5797f6b4675830fa59cef2920ba5b46adbd65c35a74dcf2cec48b387f342af83e9ee04f9865b8b69de57d9f0d72d650c7789b9432da598bb16e5040bf1663dd5d2dc368ef30cc88b6a92b78a494117650c28e7795f4ec4eca0943176c7aae564d5)
(br 94
(k 7 17 0x37a734478b7973232695594cc24c5d8b355c4ed5d0488b311e3344399f3826c4d29994ccae84988711e704598bb55d7917f30e33424c61aba5bc1a46696623c174a388f22e33443aae6456d35430c43c3dcc892250c598691335642de9988b94756c5bca0aa650d6d2362daab8deb621994cc56d573226248d85bb622bde53546f)
(k 8 21 0x3d8b335c2664f8b33ccb718639e7786182cc448512dc618353cd8906b0ee20c3e956133664c89a1292534a091b03e8cd16ecc9913caaf9192862862326687d5e4244348cd29257457ca48690bcaba59d332dc644c59bd2fe2dde51bc19a6f5792fe15759c52466af2505830575bd09abc8bcafe6958f32228679a76232524d2ab21a1574b78c192651c6857f0a98af2fed0b1e724ac8ae98f61c5257932219a1c524ca3aba46cb7b820ab4cc87854cd296f4cca695f62c51d5b30e1ae60c2ac6b312524a3a2e2a67785bcad9594cca69410da61cc315e50c22650cad9b331e564664a4ade99bca17e8d8de0d7186998b33cc2266ccaf92663cbc8c3292292665472d6645575b4d5))))))))))))
(br 177
(k 7 17 0x488af1423e8cd17b5b487861ab21193365b48d90f29a4bc4dc97af6c69bd0aba92d8a7a5e41f41f4c886196f2466b4a48cd5b48b0ea0c35b45f95931a878a10d690f5b4c696e2da56468af662417632cad97b2d660d492264bd7f0cf9a111328e43c5f8cd1a122e74b82b68a102f4cd2822bcd69131d24894d6ac534c496b15e2fc9f937226bf85646484b26cc794723e43cbf8d09d13525fca4ada5357b575a5)
(br 174
(br 189
(br 182
(k 7 18 0x9eb3648cde99d38210f1962ec5f96b16e9e94733ee29a512316e694ac9dd52431e5dccd13651cb387b8bb1f46888796e9d84eca98cb1a62ecea9a52ee59ca496b22ecda260d14ec8b91f06f1a23a4e0a8e56c44d492bc3364ccc597956434aac8892dc525770ac89b4ecc910f34ab59a113b27a62c336998cb27aeaaa61a57ad4730cb98ab9bf2fe45c6bc4b8d10fad397719263cb58b3a3e56d87)
(k 8 19 0x9b9672921e656cd89a931e1642534ace9a128e38a68cd28e795731a695a933e5dc2453315303c8616a4d19b1674684f4b1a56ce89570de99f684c6b8a9e87395f1f45dd492d6898a49d12262f22bcbb8d89ad2f2e182fcd497730cb72d626e648bb9a563c79b3a1d53a25e4d699a60d8d1a90648d1744f48bf674a38675493523cdc559c35a59c66b8a694c198f6253b0a4b4a19744c8791b1a32a643dd515e48cdd8d194938a7858d4f5590a99372dc999a506344d87932e3cc2bdd5236d0a7aac8694578c96353b13b63c6954d0afb52684899a55dc3569db125e58b))
(br 77
(br 191
(k 5 11 0x4fccfada65d59226133246b6b1e2da66c9eabe4dc524cf95727ec48a69492da4fda5)
(br 172
(k 6 14 0x4fcd29495b4bb8bba6e2da6947d19b0d70da5343b91b29244d6f22c55cb691b09e9a11421284dd9d6948d30c1b4dea760fa22c388b688b38a2bded5e45b5330d393f5b444c4f5872464cc9bb8a47d53)
(k 8 20 0x18c2e8a122c2087924632454c598fa13f1bc5d94117e634cf88bab624667c658bb22e625570ab19655c5d8af5240911562bc7d4ec3792607711a2d9920cb2764896e1ee55cd589d91a2fd3317904a19626648c5b95f27e2f4cd2761f5c554c1ae2fc7158d33e66d5f2b60bd19a66c91b8aa9916b68246a485ea6e244cd2762662dc488999ae4ec1d1331ee5e445d8f192b684881dd5b4eca6866a6ed2aee0999a1246668f70da1eed287d5dc9e827aaf96f282096bb95b48c57cbb9872b63dcb709198316e1f4cbb8aa98af8bf26655c2dcf7082498ab89997e64ada6189b93d15f33627a7b9bd1965bd6d0b72f2cb89b9335243e85f8c326e6f49e9262da34266da50faad89e96f0cb2de4ddc554d13)))
(br 87
(k 7 14 0x3bc4dc9f93b094564565130a2d285084138a0288783bc91382e2865d5919a32e7048990f7558d1e61bd3d05597f316d28fa276c484687d14718618446a1e1d228e259a52460e920c9191a564910691c524651d0f1130961a4910de56443cd2b423b85e8b327ebf82ec5927627e799994f4684ea828a7647d8d05f9224fcb591f5256d)
(br 158
(k 8 28 0x35e59cd4b463cd6d36214255c5b86f33e43c5b45b50f1d333659c879b1276abb463cd83013b2ae3dcc18b6e0abe54c749590499de6fcaface6acd399f0871d259d8f21eb687456d35e70446cb72a6b799d32e37665c74857c91ada3a4b3b426c4a099d5ad8d15f24643ca993b16e26e4fcab9672762dda306933ac699f342122b5b0e0de1cf246504c390f5b450b1a6b88d92316735ccf9a72a6504cb8af86baceb58cf9235bc9b8fe2b222635c2cada43c0a130c899371aeacb1a3526655733e199564d4b2e32ece9b11e6bf80e8b82c69a95ac44d6f19d35a6c4c6afeaf8f395715711c55c6f2a643c27ee68b768c6842aed099f34ef389363421ed0b5ab68f313f2a6282c68f326e2daaf90f65d8b13b352382b78f30ab9af0e2b46c3b52b68af9bb2367041a335eaf99f2ce55d9323663cd49a75b4276d49c12a6c38e89c160d8d06356d2ded4b2e1596a58b362685d5)
(br 198
(k 8 19 0x1591ee6acc79970cb11230c6b8b732e6a5d5226193174748b317a7542cc5ad531a6ff9970b324c24c65997166184b71332a646cd724630c48c1ae2fce587d24630c16e8999f1d2d0adae2ae6a09670598c31dd3345f8e29a734a3a4b7226b686696f11aac8d2afe0c48c3714d29232b2b68ac8b6b4a668e2afec188f92319a246378ac8bf30c8b8c95dd4915f15917e2b26a4cc98955cd585f95954d6d2ee08d1deb6b1e1ae2eccf88d3242da6a4d2aee0ac97e35d6d142a996e16d17930c5087d5dcab95316d3243eaacb2e2dac7987334c18ac9a53526656b0308c917e6a4e09af5b40ee6c55f1c133ecd99735e38266987044ada4ccb70f3b8224589715674ec2ee5bcbfab21236743e8ef2b254c324bba7619b6758933537)
(br 182
(br 97
(k 7 15 0x75487a0150451ccf9a15e451d9911b33256c2fd411bc684b594711a11a2fd0f02c9992f2a38bf67da30cd1de624599471922fc804d795f21e48c48c649831ee2fd3b28ed2aee34a6f4d08cb28e7b55907b95917ebb89998b141165c554c4cccf9a321e6957f0d7b4a62ca38dd947704bf8acb32624d095306496b2ee9d9333425f8a38ef67cb3aae28e34cf3)
(br 91
(k 8 18 0x22e37a999ae25c2463425dd730fe2ad3333443c8b860dc531e624b597f4cc4b87f17332cbf0a392367ca985fc3b926282cb8488e9266a494768c8b14727e43c48d3311b17e61c8795f2d654cd71bc47cbb82518b2f260cc39232fe1bc4cc3f8c393f5fda323ee2ace14924654c479474cc8f9ee2fe4eca990f0de4ccea97334aac88b94123e1bc6b869c590c632c8d8a49532b24597e0de47ccf90f1dc35c3d8cd22e47c3791e4388799f22e33e63c2cd932d651d330de9ae5dc59ace28e22ccb0c211232c6baa65fd13)
(br 94
(k 6 13 0x7486686b0a082eb4e488f71fcbf1761772d65653b23e388458d234c1221a4bf1763448f0cd2cc0b25dc4687b2444581fc3186b08a664590d218445a2647ccb)
(k 8 23 0x2ec2ae3dc8799f23e3349f9832fc5d8d32264cc44c669a9332744c197f6956b19d06b4bf54cd5967266c49a90a0967624899796f42265f9ab2fe67c998d7714d299963c17e3bd3321e27e57c3b967246d185f8bb3cc2fc5d95f0ee44c91b3e27eab9a5684234438bf8ab8e2aa65fc208fe3bcbf1a64989f97929217e4fc778ab226bf99f3424cc1a97b4bb17eea85db4aac84cca48892fc5d88d0fa3bc2a65fc591126b99205d8b23cd3f29247c5dc8d8a493e54d131ae324cb05dcbc9d521e899963249d8ef51c2348f8bf2be43c43d2307f28e60c9982a98f28e5e5d57b40942c95934a6844fc48cb3aae43dc13346f4b58cc98721e6f5ed18f342738bf0ab0ba12cc799b32c69a262ee4fcb99672d6d58b598b22655c878f314727e3a45f98f21e57cab96b226d29775fcb3))))
(br 196
(k 5 16 0x334798a49370cd4cc1bd282e791b18655dd72d64ecd59832463dda55dd9d)
(k 8 17 0x15b1de32cd48bf0bb2be2cd37342ce8ad97323e57da526613767446cb58bb1491965ad9d57d130a49736745e4b9857c8b4ddd7043c65b3a2fd5f44c33a4698629268cb396b4cca98e6afeac8ad96734655c68d830d4b3a69577055b3a1f58f16714930cb30a48c92ee2ed7917716761d9d2d6af8f34ec33a1f45d953564799771662a6a08d2a7e4cc0d459c879862cc558d28b59a53a6ceabe3cd3b62c564bc9492fe2fed287f0d59662e6504d491f1496946497f2359d35c34a524a98bf95337a63c91137292378af98b2fe6f4b5b4616b0eed19870b396b68c913529d8618b314219a6b9330ad99a2b660dd72f26acbfb4abb867cbb9224cc4cd8b21e5cc5dd371737b4a997f5644fd1f674b70deaf2694b79733463cc8f86c4e687f22e1a13364ec8d9ab6a4256743561f435695772fe2a639a1f4d099a0d0b521746ac498c96959d0fabb8f323ec586847995f23ece85fcbc8fa389a556597))))))))
(br 158
(k 7 21 0x1cd2b654cac8c9854ca19132443f8af46c2da59cc393b30ca0aae19725e2b2524b6b0e6189b15ebd88795f25e55c342ab96f29ac399ac69bd36218739aab84dcb79491af59d5721e1571364ecd697b0fa2448d96d56444b0e50430c578d72658d37a6c5c50b393b55cac99d25e2366649793708d9671de27d5921e4ec4ec9355d8d37a2ded8bca4fc30c5788b3625256b)
(k 8 20 0xc22443c93f5e4669590bc8d13167059d81435a4fc668b79472324fc269232b210430af2264bd0b692326e50d6f2322464645f92f26ebd9a2f283446184c84c8bd0821e44d2e6e891a2b21335245e9132dc8d8504bd0da5658f13321ebd8d11592264589193f3aa5ecab95962c6ac5f9c9159356618af21ec3817c49a6655c878791572be5bca38b130630e5ec5b96f30651cc315ea4afe1ab0ee05591670d332f655d7f524cd5b5a511939a1c155c324878bd5ec268b7266f28ab9335ddb10669ad292ce84d1e528234436adac48bd90f11b09a4fdb1043d6d3629f97f0c31c143c668a155da56445bc524b9a661436756b0a4ade5acc897f2e659d770a1979674c896b2feac82b2b79732d6999532cec58c79233a2564bd96b1e55e456447979292488e0b222663bc879a530ebf85dd491874ccb594226650436b162f6754e09913445656755d8d))))))
(br 174
(br 92
(k 5 10 0x791be36c750d89612daa09a93420d72c2625b12da50450931194bd)
(br 100
(br 106
(br 157
(k 8 17 0xef30c998a988d0c233459c999bb21e0999eed2849234c30a49860c36948d60cb0ada1de234d280b4c791a54c7982c8830e6c3adaac87490f17e2924dd591990e9504aa96106197e1f4688e72b2878368511ae344acb1ab695e1a243c4f8771ce5d8778f31d24cc14c2d8e93064cc24ada266ac81f4aaa66578739764d8ac9a526e43c564b39861de334448fe0af8db28e6f8fe61cc193326cab10f26e564b389b34a5249995531a14930e5dd9913634a28abe5085544d9d21aeb38c31ee2fc35c73865ccc9556ed3331a18d714e499959d6d0d71363b843cc68e2af23e85928468cc69532be30eb394926eac96e1d22aa3cc185790e93d25e4d48555859f1a236c4ccbf1555b42c2ce81f55574cd28998493926c49b0bf68c5258d60c0f3554739a731a6a4af1760ef2be2c961352558b759c2ce6a4bc9bd0fa34474adaac8ac9492857b)
(br 80
(k 5 10 0x9b94d382524ba9a5334292634ba88d34a18ab208a0ef124acb4a714a48fa19a5eca4866ac64cd55)
(br 172
(k 7 15 0x6944cc18ada5f87b1b634c5d851cb98bf34a779861333326754927e13310e3dccb1d2a395e1472bcaf9ae2ce5fcb989985da7e51d6d1d2468bd8bb31646c17cbf07d3166748795318e47cc315e35c7396e1492da62cbd8db1aeaf8af2a629247c6d8f318e55ca695348c48cc32664d85d59d11a75537)
(k 8 20 0x754228f26641123a57b2ae43d470b709b13e2245d98e43c5d4c6af62fd370b711243da52661332925b9ae21e1f48b8db1be16e5dc6d8bb3421de18a921a108a5dd491e6998e91332f28885244689997b554749112be2be5b93627c448db21ea389197318e26caf95554c5046ac9b1a234a7544d91a136bf846abe27e5246dad609b0da43c6d88911a189d554c3083687b06f97e3dc6596728e2c90f03f88d0da43c658b2188d10c25785244d9333a46596e6b8a386598b554c38a4ae656c51d5f1c143cab81552fc6d33216c878491a27246bb4a51c8d1a62be47c9183e88930e57c879de31c6b96e0d32ac51c638d72825b9c91b6a98799c92821deaf97b18e17e19c63a4636c9b30d6d06587d13634463ada1a706d18e635495b4bf07d1ce31c7497609b112748a49ae30c6596e0b7524918db1e654d0682fcdf1a63ccc329abd8a48504c37e4e48e975563))))
(k 8 21 0x5dc759a552418b2ce35c62da52be5e5b13925f5e535a329591c236217a3ccd685eaea3a4bd85582e8652f228474b5a34228cbd19d1a6146d09791d25383a8651d65e450986bba8e0d88ca28c4f87515317e194a72f53b0bc96b2ce3ccb69d21d461b8a1ad0ea27c2eb1658c37a27657d991543a97a0ea98a6e2322da30ccdaf21a117a695751d42a9c14cc634af9770ba30ce0875524232525751d2be87b9991c23b24c45d1d5292764989d25f4266124d29313a4650d28e11d6d88ea1e48d18d33654cc593b0c223254ce28a39372c67149d83226624b621e4384ce8b19a11c25e8610bd8d71247091a3a8538e913b26e54cce8922aac2aa845))
(br 104
(br 106
(br 172
(k 5 16 0x1732922924cc918ef19630c7090f28e2ec910e1292cc91f69430937)
(br 87
(k 6 13 0x17b48cc596b0c24dce10fa1fcf70888b58830ee32c47a8e4fc9b9c243839c5b4bd90f5dcc69613bc70870a829d913)
(br 157
(k 7 16 0x48c2eb3a0966f5551b6504184468a088d2a64886d88d0c25e5130f91e636cc322208d09449b32b6821c8d0c22da17b2f21fcbf1b70296112eaa81de36cbf2446bb8a5e84b8489370f35548791a5d8e10fa08d2827143f9112fcb300bd585552fc9f8892443e8e71f22da57cbd9be384ab)
(k 8 19 0x6b11e4686592e20c7384991127e5ac4fd670613321dcd29492cebb8504888e71861bc6395326e5e4e144cab0d710e2acbd8f32ec1ce62d5f2f64dcb31b61de5f83f91b0922a62ed131962a6708f70bf5d4cf8b315f21e1ec7992331c5ac9199f0f924c6d98659c2fc43c17a2ec599ae2ead617e37c638b31762ac9331e44c88a6606d2262442091a12c44c6b9995dc1f261ace11a35d7f08d10e4cc6d9761231ce6b87f0fa30cb31c20df4cc918db2ad490971de1fc6588789121c898db1ce0cc95f38428261ace44c871be36cab10f2cd470a987d1061ec5d8771222cc59c8d35d3f5b44fca397b0fe32c4391326e36c738e686346b95521e44cbab9a07c967634bd8c748c89a924fcea8615b4bf00b43f9ae44cbf2cc2f6738fa2822347c8f32ed63))))
(k 8 19 0x5f4288f30ba32bca2f4708276c487517a9186517e0ea2045acd097d14911224881624c32ea02a9c21d66ac5799f1ee619974ed6117518e234708cbb1618637d3b54c6982f4cc9de1c20e10f61ab12174baafa13b2a631ce11762fd8f0df38a69a6e06f48c4ec35d232f43bc468f70ad99d356438b31d63dd772da5d4699861de20c759751a637ca70c32bd4713b17635c638ef08d0fe5f8d30708b3755373cc34c618bb36c3cc6f81fcf31be3a8e12ad55))
(br 106
(br 172
(br 155
(k 7 16 0x9b0db2dcba9a9276e28fa27626c578704b19772e636c558fa3b8bf694694fa89100525ccb7b8a48bf2066c4b1ee6fca395f725c1276d29f1674a104889980f62fc2c86ae4b824eda56748d0e4b9a2ae784ce9c51dec6a7a06d714674d49422357f)
(br 70
(k 8 20 0xce839a6ecce97ac6ade9e91f2e63527657b0e490f4f4b98ce9732da1d243c44b1a47c66cc597729258ca69732664ec24b52e684a16b2764ccc6b3a17e2ecb58cb0e8b9e2c977047133664578e70f7266224c18d615f21ee0a7ec58739230af26c5d8df099a766349f90f2fc8f1473064fcce98b15e1c42bcaf9be22c1de5bd2330c48cd19472eecc8c5a6643cb313321e39c379472ee6b82fc4ecb73162f48b2660b2558d33a56d01aed18af1126856d525730bd8df28eb697347da5)
(br 80
(br 115
(k 6 13 0x3325fce697534a1b60c25590f1365ec1f53d2dc156708b732e57c7789b2f621e48c55c9197b7553d2cc1fc879e139a6953b0ef2465ecbf0ef06f0b213cb71664ecaf)
(k 8 26 0x77b9e31c44d772661de15757c9d8e12f2c68c7714ba91f19d27a0e11de23b0e17a36c99b060f721e3cd3d62c1bc779332f2578611830276ce8d7634658c757d6b2de26ca397902443c8af384598db21e9e9532f2c587793b30e55cbc9e6e297523e0c30fe43ccf98b1b6458d70cc98d2f251d5f70c4f4779e62bcbaafe918524c3b3a1c118e46d9d31a684a68ab99f2ce1c49d9791c11de1c4bcb4631c31da123e635c52eaaf97e2ea47c1c4e197523e36d2314721e21e31d5f1de36c6f0afa365acc58db0f73069d9864ccb70b19532467047989b22c5789195f2c647c46d5729a54cc30704ab98f35243d6f1e660d3d2a65dc8f97929ac581163cd2322646c784cc8f3352c998328e9e97910f54c8f848dcd525c52ea6985d54906a674a98d35cc37c44cc32d613b31a9e99d2fc8f87d18e18e47ca3a1e54cb9975266cb831651cd49c537665da14f4e0af60bf18e30c879333165cd9d1731f5a5))
(k 8 27 0x4f4592ee31c4ed8723e0b796b3dcc18ef2225dcba9790c25f8e121e2dc658bb18e1a643c6384494d18e3097530c4ec6f9131c25997f23eaf9730bbada5cd330a9ada6745b97f2e67145d8db27647c7d13d13b714b993315f1ae5cca99331332cc5dada3841837155f2e64ccb739c16631c5d8b75b4e98cb23e534c589f97e2646187d0e11de376376618cb44430e61a760fa0d40d4ef5248f98b15f53479a465cc5b43e8d70d72767098b1e63bd3312327e0d49d8991762465e47f57b2cca38b6a66292b981fccc9772e63b8c593f1bcb739da5))))
(br 157
(br 80
(br 189
(k 7 14 0xfe43c6343faf25b83090f22659848cd48db2fc26c67c7b8f65b85f8f325c21e708bf1b63cc8f30c3125e4e885f8ab0c2669bd554d4a660704aab126a4bc8f72cea398639c6d8ab37c43c558f3113244634bf35239c1223a5474dc164555bd2dcaf)
(br 91
(k 6 18 0x7d0f71b6618fc8e96749983e8793324cc077b0651dbd1ee3e911186164288495e42fc618f70f26656369426cc68f70db1ee61b8a4f4554c69a32be6256b02d186504504c49330ef30ce2aaa6a567)
(k 8 18 0x2aa4cc4597914159c308cd1b63bc554a093727a1f239c2b8cd126af82f259ce69556f4931e61166689b2ee7797e27a21e54c9b93d1231beb386f90f5ace10e11361c226cbb893554d2abe0b2144449bd1e62824dda52342fc668c689bb4a665771495ac244709570c6a46aaace779861362f2e680d59d695a90778cd1be36d8d10e3cc4d9370631b6aa9a51f4164bb8f71de0b395522caf9225f86f9771c2184cd17726e51c708db27a4d8889232d69987d12310e1dea393d0aa92217c99ace619560d218c9e9a9030a666685549987b31a778f330c3e95e0cd6343e848ccd2665ad4915f44c9b93d09f9774cc87b0603bce08f3126ccaaa39d8d3525056705dce93366245e4cbb066ed5527a4dc48d6755cb3)))
(br 89
(br 189
(k 7 14 0xe0a7a0ef1ced6a6626443c9b8bf1ce16b28eaaa7a6f81843c8f3554266918b726e51dad30c6a43ba1e4ce9c26f46356d5556716d34a6c46945712313226c4b8e930e3e47397e09b132224c69771c2aa8e737c554d89a563d830738bf2dc8896b44c2aa6a4d28cd2ce25cef1be2fc7383e8b69a91d22487f3ccaf)
(br 171
(k 6 16 0x898e91263329e83a4aaada57cb09891cd4f4bf13d39c4f4e126e5043bcaf9415ac9189183cd555b4778e759c246708ef0cd43d83)
(k 8 18 0x879333322661e66eccc99a9194116d0fa19ac69331410af1c26648d37d8f0618cd43cd587f10f3561fcbf30e5b88798d362664668e92261f5115dc28e665a331a6ac334c59d73563a4d198f5e4bb91124631a5fabe2f22dc7483f8b72fca087d58c2c2785a9316624382b1b1a6653d1892f22f215e668b69612225f8974cc7983345faaa7158d07d2f21ec1c2aa9c512ec6abe15f2827496e1de2dc5f8c32ac5dcbc98d2be7398759c59cc795f38a6945dc4cd8d0c6aaa4fcef12357c4cca08ef2dcbf0cd2262ce63c9f9d716e48d331c527e69489b1a5582fc5b3522dd875ac3347386c4cc94116eb39112fc55897141136c793f0444b097e4f56d0fa44ce28d2a8e2466687799963d0f1412c21ce43c5b8ef392705553627141c2264aab926c5a51a52aa6658f63583)))
(br 87
(k 8 18 0xa084dcef1ce0e726e77ac24783d88d13d384d71671672f2b08bc9c1312334ce8e95dc59c739a515521e704554cc8b20491ee618df4457717738a4fd6130eb697e24639c12cbf12362cc39e617e1f49b96731661c2643eb06334889c50a2c6816d4cc530fa3bcc3a4625ca383e95639c9b93627a1f4668e12ce5e43850f1a51c22da4d8e287bb4a9187d50425c918e1083282624708972f46b90f0c498b43c6959f5dcb08488e1635550991c237c43cc68910fa385412ac11a4f4ef1c29bb1e1de67c30d0f0e91be3dc998f32c22663f8799771067797e099aee5f87d2ac3823bcbf1061f4558512264f466b1ab583bd611766340fa9998726e39c9b030b7a6b8c32dc62c798999361de8783bc6f9365582ceaa9a51e69190f25c264708df1869b8aa9a52267383f90f1d21de3cc4189b48c43c748f3352b58e72fd7b)
(br 85
(k 8 21 0xe150436d5511a11630c5e9673bc2daaa8634ef30e39c9194134a34a5257b0ceaaa624d29a32825adbd08793f2be6f8e722611a3dc91986b683dd551a4590df33244c3dcc35dc266b695f2ee749a903a5111261749197b244348d62821fc3390f1be1ce48d6d27e44c61ac215526e57c30c6faf63e49198d164cd2fc334184184bbabe5ecbf1de17e4c87d20c1995549e8239992ee1e48895f5b4349be48c37c9184515f31e5ec791c23a49f99a2dc5e8aa877891234bc85f8ef48c8894130c9b)
(br 91
(k 8 22 0xbf122023c912b62aa1657b73cb38f707916caf9de36ca09861232ce24cef1132fc244611232826185f8890ef1861856131aaaa660e906950f24657dcf2826347bada5ac2824887f0d20b4554a0ac2b38b39132b6504919a52d69997e4589994109157c22caf9832662be11e61caf93d224459ee36d2326c4f43d88b2829b8468999772825f9ae1ae1dc35c87a46708b09b12f6664bc8ef2aa1123321dca09a526cb08d71b6918fa3064cc5ec51c26d832c2d284f89b1deaa95b2661ae26cbb0fe3e8504d685113661ca993d11a2665fada08d12256d892f20bb2458759c8b39c4cc3f90f1b60d2184778db2fc1de5faf659c97)
(br 62
(k 2 3 0x2464d8e7)
(br 112
(k 6 15 0x4fb1e6947385aca38695b4b39611224f44f8e70c2468b0977136aa8a39672ee5e4b592357c35cb090f26e25cc3)
(br 93
(k 6 15 0x1ae4cc619110919ae30c88824c20c4b91648d6d35211a618e2af8998619ee3a49b9360e92aa4d8793cc4cc87874abeb58b69892f21443498d36c738489331861ed7b)
(br 94
(k 7 18 0x21e388db15f244cc86109f2c24443084d8cd2d65dcbd9113a44c8308592a660c3a9230ba4444f922aa83dc449ae0f69981d43489f10e5f87b16d1ae1a48891261817e48d6d3e48b07797e3dc4493223c74822c749335b422c7786189b2442256b132aab320cc97e35c74aaa3091a21e2ee5ecb089b3a412324555112264ef20c48c244348b69b65f844936184779ce1992ce184348ef22497)
(br 189
(k 6 12 0xc322227c6d84db7aaa8619491d26a48d0db59c0c31ce9189f554d4a661bd554d48d21ce36cd38610998c35e4d496179d6d047a4603091a26d232223a43fa6637ccd)
(br 175
(k 7 14 0x31e6b44d8db554725a511a4444f44f43c986918498db0c2a08aa99d06a6940a26f8e944491855d6d13636ce987f246d1af21b16345545b5412f23ce634d1b1e2c9a959c48cb3837d5534e18c55567352c6ad61f21e4cc89922250577)
(br 102
(k 5 10 0x4dc1de59d3348c8890f15513e224831231fc48c889161616941e4878fe18d5545dd233bd6b)
(k 8 24 0xdd86163c919c127a714d695513d33a6a4d6b866ac5053f056cf89571aec79133926bce0b9e3ccd5b3231e36ce0b4a69c70c55c7991ac389e9c531618f38ae699954d8d13727e55c5549b9a536c5549b83533ac78a9b0e0ef136ada4618579063c91ada1412464d88d584c69262aa694c3079047624d899909248cdb60c2aa1d524623434955376e6861332c6adab1831248aaa6a46ac73861155186505e71bd3d26b479b3236cd3adab381e4619221c124c308c1b9ab68674e0b9e1fccf8ef044b9a6184526c35ab689966415754cb09c934a6ad6d13367455454c37c4491ab68611df0099963d7718d31665c7992328243c9982243c84a0e9246999836948d0ccaaa4cc2ce65d5534ac68f309e96724cc33bd6b0618bc96131a65cd8aaa48d5734e4fc36c458f724643d8f1bd15531ad2ad616d554ccace02db9e8798d2ae3dc998694d690f5b4349be66474aee61d11)))))))))))))
(br 177
(br 189
(k 7 15 0x2846f99b362342ba81c233457b62c6aaa0af8508fa918d33dc748df0bf8d29753423ea46709135248b8b69a51232da694cd51c814468918a130643d550aa99b2ee624b6a46a49170b32ce2854730ca683e8bb1752dc66c9e87d34e634d49a154c5557715e27aa385d4f72ee54c5d49ea8e619891ad75537)
(br 80
(br 99
(k 7 18 0x1c257c6da82aa857ca086113691a7a3cc1bc8d9a52fe18493070a463e848c359c21f4af21e22e6991305788f48c8b84789b3348786b30c0fa1bcc497908f0be14cb99792ce61a4645c45d131d25b866a3e1973843e8ea866437aaa6a4ea84a9e94d23e5e55315b22e1b656d752fe62537)
(k 8 23 0x9baaa1a69e84d86139c0d251cd70c24b85ac6d9235549e8aa93d2823f81a93d0aa9223358f1e61a757c699b62aab59231136658d21e5f835c431ee1644d84896b2ea30827a1dcb397f38523226534d29a92a647c9f9370aa9b6878de45cb7022cbc97a708f332c2be56c65a1e524d088793d554c6851c4d9ce1b6cc82d94113647c791963dda51f41c94f4e135234c8f8bf19a1c27999926e44c1c21ec1c2d2b92249991fc6f8e70cb43cb31a9183684ba96b0e10c21bc6f9175543e8e8b12578244e084dc91967306489c16353d09b9413563eb4a6240921e52321e4dc47c3850f37d5518d23e798e49ee28e164658d32ee664d191f5d4c3))
(br 95
(k 7 20 0x2d659ccd9ab0de9193f21e12243d410c2b68b98b59235547493f21e66913021e5bce09a93926ba82b68d319aa994d1554dc2bc6d8613365d4c389b90f22669a7a2aa3a47c9a71962da7b84f47b89735ca6a46af85b47b8cd48caf90f23e2aa2c265cbf9754f48faa65342aa488cd4dc57c6986321e5356b30c27a6b8a08ad88b21e669d22462a656d1339c2da6b9863dcb7)
(br 89
(k 7 17 0xcd48ca09131d221ea388b90f4fc1471755bc316c696d2ea31d5f2fe7090f48d3d07098948cd290f226498aa8c703c9c29190f0c70f2658d292e5b831c87a4647ca398607053d29a709a528e625233cc08d66cc49362dc878e910f62c5da6e1d24dc8990f28e1e4e7)
(br 93
(k 5 11 0x2820638f2618af26c35cb39793127c8f31170b630c899a61e62466b92e16e3a53712327a57ce7)
(br 87
(k 7 16 0x27e5b8f313245c3e8832e65548d80b71043e8f61ac66a4625c799ae1172f2534c70da1bc35c8311a244798668748cd0b21bc7993f66c4994d1be6989726c1234f4438b72aa708c31321f44b8f732c48c44cb739c56c3847b8df26d37)
(k 8 16 0x6642089119643c919c23dc6d8e90d723e30c249170c23a44783dc478893323a56d6948d06c4b09c27052321e4dc2a648c6f465b62584c4b1e5ad411131234f49b9221c27056d55417534a3a56d3324489911a1172465b58f1866844c8db26e4f55525c2aa104489ae13f1b651c3f8411326b92e226699ce1a648c27aeaa051841a6b6a2e1b631c2f88d1a623cc30d30a22246592322c48c878708e9504a491f5541f223d231ee3e83850f1bc23e1f25247b9772f261c8f98e3c93608d98e51c9f93622c878cb2ce22e43d550cb28e47c879864b84b98931a23425c4584b98911a479d29b846856d1323c36ca98930b21a336c2c8f22342343491629256d5535c1d25b461cb78e9554ea85f2449b39cb7)))))))
(br 80
(br 197
(k 8 19 0x749221d23dcab89b0b58f315e748f724701b3205597535e37b9e634b58f35fc6247998d136d582fc6597b63cb5a262d656c5acbd8bd8b72be3e58948c8d8af8618df34c7391731e24c32c3e8c32cc8d95b1cf1be1f465a1e89a7a5dc2aa624e11c517a6946d90f33ead95f23e0790b26255534a2f43ccb317e36d57036c5faae8d9a923e48d8d0e93565bc3844d8e955430a6607c8794f4879c2695755041be9997b18d37abc8a09875d4ea95721e282bb91f1d52ea5051315f37a65cc6b8aa989199d2bea682dcd0a7a37c748f71e62ac16e43cab44c668334ab1a61843842ca2ec788b0a6975282ce86698955437c5586b0b744c87a7a598bc8912ee79c22d1324c16e63da52ea2449e830c668f71be704e1116c486698d5e57f0a0b3a0f71bcc6aaa4f4136378750fe3a43e9131865995e19a24cdb4dc4f418c8789e8a645c3796e1754f4b397f34a5e4cc9562bc694bc9992cd3f)
(br 137
(br 189
(k 6 12 0x4445b95515e4f43e85b94d0db17e4f47bb1e1bebba6e09baae184b30912fc5794d10f1f45b9ce2f25dcc69a954c6845d4aaa6e2fcb98bcb362e66958f0aa9662fce735244533)
(br 203
(k 7 16 0x2ea6844689134aa09112f25fc39c69ab6292af90f15f1965ac6a473b1a1f439cb318e28257cbc9a563c99aae34238aa097954c27a8795f030a1e26d790be2cc22ccb1ae0b343caf89b1164f4e715e5fd4703d96e22caf8878af1a6a38a998f16e57cc692637a2fc9e99b36d37)
(k 8 18 0x55cd593d0ceb42ba96b34607f51cbaace5fcbc9c22d62d6534d197363c51c8795764c57d672f25fda915f0de3dc738931be2d66395b08d2f2664888259a65fcaf9862fd771471be4f4739733822ee5e55f54c33a664ba863acea086b8c74f422caf97309b1b61ecb99775048798615f1ceab97e0fe2be36d571ce498af0bb8fe30c578772ad9f0618e728e2cd9b2ae0f6558cf8f72ae5dd5f1a60b31a6a3b260c32ac6f95f5fd37061a1e4dc7386198f1ce4983f8e72e667c4697531e6acab22201899f554a69732ac9bafe998aa9ab33252436cd28932f25fcb396b6a41966d8af8db24c7387d67c9b85fc911c12fecc9114cd8d0bb90f27a3824f4aaad6a38c72e61ab31e292b58bf1ced2a6617751c6393359c45cb58e72ee2fcc7ab61a543c5f899a8e4f4afafe0878ab19653425385530bf85f8af0c2d595636ca995f4dcb7)))
(k 8 20 0x39cab9ab2f6748598ab1d234c798379be5eccd1ae705550aa9d266448a8211f1732be5d4d318e668d708739d4915b0fe34ca48d748c0e155d472f616b48c698cb156a49790bd18ebf865ae628e5ec8d96e7b8a487918e704de8af9ae384c68668d714131c184bf986624d495f5d4a68cf8c4a466ac8b97b2e657c8dbaa28e43cd499335666caf95b6656705587948c48cb58ef2f663555048aaa6b9412fc2b62b687973282ce8504e12f66f4d0859c739972827097b352ce9895d4535a5122998ba8a3a1e61cb9850451c99996b395b23628e4cccd95b2e6878c39415d4050fa0fa24459cd291b37a6390f31aaa8a497534a5540fa919470baa929986129a6a4cd5ecaf0af17a1552ac5557b3a417a778df1e6384bf8378df2bc1366384b10e2fc578d363c2661c234cd5aaac487d48c1ec5e8d30fa3cdc133537)))
(br 187
(br 155
(k 8 18 0x638930fa57c5b86f1be01f4ab384c71ce34c6a40ab2b6638b70f2aa87d11a709127482ac45cbd31c698f31be6683a4919c23341e4738cd1a63bc39c9b2dc684e497aba86698d0d255412ca390f1be3bd9b0e71a64d8635552821f44db1648c26c1ed8f352684334e087d51c91af6598559a90d31e618e778df334bf0f31ce5d874834d4716e6695e0ab1a62bccd1132dc6843d8bd0b7234a08de2466a4d0aea24c2fe37c9b15ea38638ab21e62c2dd7b2ccc3)
(br 163
(k 8 17 0xfe3b97b1223e93313e708bd9491222263dccb15524647c7789126cc306f0915548783f8ee27ccd1d21231de3dccb12603799a67d551410cd554bca4647c9b03f86186f26ce11de558e92f434c7783f9e6246998879be2264d8384aa99a44cc305d4b39de3cc6f9a933470af65981ecd32b63bc17f2463b89f38443cef32c1c2bd9332cc19a67c8fa4644c9b17b0cb234878d330cb70cb0f31c23bc309cd0ef34a8786faaa668798f71323844888730c43c918e110f30ca09a52ccaf08312630c798f91ee62455c7b8cb1e62bccd35c1a6878df1de26c5786b8ef1362cc9996e09b3842ac4da265e8878996945543e9a55ece7)
(br 169
(k 7 18 0x5b4d70878d72466256d3625f83dc5f9231ae64cc1ada43cc70ab17e47cd095565caf8d3035c255b4708554bf24cc30c7a2645c4f91f1e635c6192332c384ba9231f435c2986b9c91961856d1221965f8748e126c3dc639861f4cc96e1c963cd0891196d482da56c8d2825f8d719626c5b89190f0ce9cb37e63cea9cd356a09a95b4bd95b5d533)
(br 175
(k 5 13 0x2dae697b022e4699a1c25ecb7176079234c318d5fcc9a462f68f99b55468541)
(k 8 20 0xb58bb2462fc3e8aa87d21e2aa32d6b0c348d5b0708c3386aa9992ea1ae1863a5553526655b226b381c23bcbd9e12343b9ab48c22e4d96d0bd9bf326abad61362ecd5a4619a264ef1c212238438474ab657aaa17f0ee91aea1751a62cc6398655844d5715b1c2919cea487b8ba8af5ac2463ca011ee1eeea9755b448c9b0b68e148c26d75524bfa6614123ed28ef5341662fc6f0739973843e8bb17e17e1d2598cb17617e47c659ee1c2164af3ae4683856d2b634c91b56a0b1e2aa12330ea49415b41ae26d412fe48c8d95538456c2acbfada2ed130d30d321e5f83dc8987b92321e5fa825248d29a3bcc324c23e504708e71d2a491b226055674b68e71c218311a3dc618bf704d58e11611ab56c7b8e1535a52ea2ea5e4614cc2bc6b8e71de3325f94d59c15b23eaaa92bf96e0e12ae2dc2aa734f7336634cc9ab1c256d2315715e2dc91b0e4cc668708b73926c57352511)))))
(br 197
(br 155
(k 7 15 0x30c55b4605baea7054111a684bd87bb4a5e49b011cbd8cd2ac5b85b8cd1ee8446fafe4daaa0ce86d28220936578f309b2665ec1cebd95f3421fc6c4bc9a126d551e6126335572cc684c69a91a91c22348f19b19a634235a92825f845cafb1e66c499412cd13)
(br 169
(k 8 15 0x12e31e4fcb59ae27e698ef21e1de1ce57c9e97b30e4d81f466aaac68f71a65b84fca09831d239c5b9363cc779561555fc8b9571a64fcb995f1331de27cabb06658558e71612342ea634bf97933449837c798e926cc6956186186384ab1ce5eaaa13d21e69cba93330d411cd2661c22fe4d9ad554385412dc09b555332be4fc8f8f33365cca08ea9c5634cb0cb95f31eaa8593aa1c4e28a09231d534ec68d39bf2fe63ccc98d43cab97e2b6384998e290f6346596e6bada08d2ea554bf19617ebd85d4ab8b697ee798d30e2aecb8cb50513)
(br 166
(k 5 13 0x1ced296e30c5996b246709570c23bcaf8c19570c25fca096715f44d9d)
(br 137
(k 7 22 0x282694bf1d21f5571964cc708ab96f2cc498b72e63062bc5b9ce2beb382cec196e24cd69a52de444ab0b722e0c31bd831ce2ac57cb092646832d41141222b9873926155282ab9672e65ecd290f16e4cc598c191a15f2fc9315e378af8b695f504d2b46282784e696d3526956110f1c268cab63c444bf96f2ce4f59b0af15727a57cbf1a63361f4b39332cc659a9346584504e08f91d255ad61a63a48782dd832f661c9999b22e37860d415855b)
(br 182
(k 8 18 0x4b9ae244d597505b96b704c78c4afe4f50f1c1356b982cce927a13624cc494135ce703a44d96e2cc658bc8db31a21ed299a2825ac5f9ae9f91f246af86249f862674d591f2ea23567021e244e18bb16e1899d35c67c8d91730d410c1a82d285b8c39ae45ce7336ad8d08e098f2fed2846a7aab8798e11d235c87aaa246504b58f3312784282d09ad694ea8b986243133a2d6785a5504abb820cb136c19a524663dab0c4a1131aaaafe4453317f0f230cba8b58e93c26bcbf9ab62426c79b1e2465ad9b0db1ee6b4dd97531a6253f2224f599)
(k 8 16 0x6fb3a43ccd9a72ea4fd6716f27e2349e8b363d4102f4469a563c798c350487aae28255d731412c26647998d0c7ace5bccd89b4cc45c618685171865990f55c3a4698999793325049b0e93cc87ab62ce584ab8918cb16e2ac3cd3363d7f1232ae2f45589189f16e2ad8f31a88aaa27e59c13332d6755413d2c2b3aaa4fd7f0d891132e7053327eb98aa89f1265cc8d93f21eab82ac61a66504ea91a1ab4cda513d10f55d5b60c35c4793f27a34c43c6995e1672ea3cd232cc3e8585412aa5d4d289f93d5fcb70c697527a1fcb32ac50459cad9571a6aa9a51a55d4cb5ac1a12d659a7a4fc6182f44daaa1e41fc2496635d2334a46d5f))))))
(br 182
(br 97
(br 175
(k 7 17 0x1b62ec3dc6d99611b19a31cba94748c378df12636c9b08f9ee37c4893d1b66983c89711b356708f718e34c4696e1362aa3dcba95751cef0cb23624c5b9ab13d31c51d4111f28e55d6b2cc234a093d08d8cb234cd93d55cbf06d8cb1ae2fcba90f50553)
(br 169
(k 7 16 0x87a8e724898db12eaa843cb795732e9991f2fc21e17e43c70a66aa93d0b78f71125ec87aaa35c8d23e31c47cd790f25c6996e21e1de5ec9191f21ea393d2ac1ee5b8b789b18e1bcab1be43c0792eae69c1356b797e38ad3a8234e5d573)
(k 8 18 0x554d5a464f421ecd99727a59cd59890aba464f48d19f2ae2cd7f0f733646cab51c2aa384698ef55ca393d31ab589e8d08d088d12e4d9cf33e43c3dc9e96711a558779a63ccd4a8ebd84d8ef1663cc698b70b59a32aa7787089732cbd8db43d8316b1be5ec1bc8996151c16b3357f03dd8928eaaace5bc51d7b48c3847b85acb789f28e48ce12ccab03dc791225ed4706699f11ea3a464d8b788f196ab8c48c496b5547997e998798f72ea47c1be70c9eb0647cba93635c598a396f3125d53310f22e51c4b8db10f32c714b317eb398d1bb61d411130f71612ae778dd98d6653323eb984f43c91f34c6f8cb1412fc48c8d1de27abd8a09114cc37c7992e0e1504ba9995cd5b)))
(br 87
(k 8 26 0x1834cc3e89151da5032c91a6659c59891384704709a51066b8b7b1aa080d319a4db0620d4719731231c41ace222c996b23e1d27998d0df28218488b1eaa8a3826cb79132221f49195699863c9e8f26b8de0f332e9996727a4b83345d87128235c598cb3769981e48f84ab38912260fe9e91a11351c2447099647c1c219a6ba666340b735d3327acfa46bf8aa847c639613823c8690c2554cd27a44d7b0cd06f2229997e2f62ec44c3e8df26ce730e0639754ccb09475ac598bb23e1c22fc8991f32c51c9e96123ebda1e11a3dcba9ab2fe2fec78c79496657311f0d28e148c4b9ae45c4f4b091739c6f8f313d5ec39cb584d92350488a661a639cef0898f35049991731c27a35ce11e65cc438d332c35c778bc97b30659cc38de4443ccb09c330e47c88ad62264990f1ce5fab618712243c799d232cb393d18319620c4b9171e65ac1ccbf28e6b83c8e134a668658b70de2cc32cbf5cd3f)
(br 204
(k 8 18 0x2922225242518e0c6ae659c6ac8fb1264d230cb1662ad6b0e12ce24c6d82fd5f2ce624709ae64cc71361671366ed232dc32ccf9c111223e5acb716655c63d5b19b2ce5ad4919d2ae1c4bf99f15326c55ca990f114b591f2f5475545cc43cd188732655cd0b8e13f5fc5d95721e6b89b17517ead8a3b362b66ac56d4763c5d42898ed28558b313648c798df1ee1362cc659672e65acb718e0918bf31c5ac6590f2a6c68ad9ce51c798918f312664c9b55443da517614724659cc4aaa694b596e2eab99ae998ce91729251c888db0a3aaa26ca49af0d3292b39872dc5d8b5abe55c7388b9ab38226c1cebf86110634cad96b2ae70487a8e5e851d9b073a66d596b2cc1ce525332fc21eaaaa68993d)
(br 153
(k 8 19 0x1492c25d43c9130e71e6c49410cb1e6a98899260f21224597b1961848d17b3365ac48c8b2fe778498a09532e65acad9ae12312e708f732c3bc66ac25e8878bf9531e648c9f0f710f2e66848d2265f8df1ce1c22345f8e72f4ab07393f2ce48cab15532c6f866913342bd86597b63c1ae1849fb1a5d56b0cb3bcb30e097f5ac8884b8b322e5fc5f9ae3bcc71172922a6918f30591166b91322228225c468912f4196704b786d17a384a9831a2eaa9232f63cc7495609354c899112fe6382591111a113326a085fa46444792cc9b1132ec5042ac2d88b0e625ce10c73a49186589711a48cb30658971ee2b6cf8e677856d132a6738ad9a52d60731a59f17f44cbf055955226334378bb224478bf21c2ea55491ad62ec659ae2b62fc898ab0ab3dc9f85f8d754c3bc9726cb7)
(br 210
(k 8 18 0x31e584d49972f266cad94118e6346b4e4bc244cbd831c8799f1dc9f97b048d8727e7158356c31ce497b21ed395709fb3e18e27e47c5f8df67c56da722645d830e8a823cc9f91f61cbd8f09550a244c66b1ab5b8215f1764fccd15b21e2ac73a2617645cd58afa824fcc79ae2824fc8f826d5f2b650489b56488336634bf1d263cd72262ac5d92606f2b64897b28244c5ec87b825b91a39263cb09a92f62ae5edc151c55c0df196d09c12c25ecbc90f3847b8ef1cea3a220c731a55d5f0cf8e11ee5ec559792c2156378b348c898e751c31eb9a7e43d7f)
(br 70
(k 6 12 0xa4bc2505890f26a4ce855c4db4245c2ae5ac32d47282385a124430aaa3123a4449230e91c251c5e8b7312225410d0989282444bf0879ad1e4709892cc5d8bd91f2dc7998d55425)
(br 170
(k 7 14 0x2be28e6693611f28231a708f31f48b9963bc3063c9ab16b5fc888a98611bf33e43d13504bf0ab8e721e6b91315f6ac44d7b0e4a92c688d95728e5ec5059b26cb315f10e334699171ce504799760d71ce3bcbd8de32c55ccd9532f67049b23e09108709135d8954cde9c9382a097a236714898714639ab31e64cb399f44d410ef21e1968985997b1bd4723e2f231cc99410a98de47c8b9562fc4b8a392339c44c5fab64d826c910256348791f35cb7)
(k 8 18 0x4fcd71c287ac22922fc3e863d4730e5ad0f2e6d4851d0f5e428e1f4b717673854c9f8cb2aee18c708897970d0f2e62f23a59333e1f5a119f24647cb38af8af89324659c1223fab62beb58cba1e184d72fc2c27a4e499b31247cb38db244309c10e128e7e4389c95d4bd044cba98910e3098d3848b8db23e33a104e49672ea43c388f72f45f99616b24647c4d91b35c899472cc10e4d9132ec724196165c127a1ae65cd398f2be32c89b9e5850f0c484a1ae32cceb8a4882ea64cd39af5850f54c0943849f99f1eee29236348f889923166638ce9890cb1ee47cde8db2466242513d22e48ca9b8a0ab67c8fa8e5d49b2dd41))))))))
(br 189
(k 6 12 0xc787d0a2ce91108899d17a5e4d2b1e1832b636d8f2be4459f31aaa8aa98f33e6a44cc619172dca691a18d2be5f94d1bd35287ad633a0e117a5e49b0fa32d551d253553)
(br 203
(k 6 20 0x10f2ce708e95049e8d717eb59ad1ce27a2827349e87d15643d9f60ccd86a54163c34a306165756f4d490f2fea395308315e2fd3713d13d33ec6abe2f21f49e88d17e4d8ab96f2ce5ac1964dd5f28228e5d56b6a4b3)
(br 70
(k 7 14 0x2ad5534a56ce10cb136684ad9cf2c2cf857c9b9332b64f56f037b3a2becfae6c7819638557266cfb1a0e133657d5559c634a993326e4f4b096e0e132c578d49660e71be2ad6f15e4d8c68a39834cc9b96ec98698ab1ce2dc879372a6c3843cb58f7155384c195f6957f)
(k 8 21 0xab2a623ca49171a657c5782d6444b381dc87a8e54c554a69112e6504c7b4ab095f2ace11b6658ad8cb1b64f45d8af35c384a997f15e9b8ad8af1b634ce7031d5530e4dce10b59a11ce67463cb5b4a3c9416a4b315726e66c504d186d8cb67d5f2fc57c308d32a61563065fd472a659c43cbcabe708d298726e17f51cad93367cd4854cd49a543c9991e748505a930e4dcb31ae26e54c5595b39c56cbc94133e6f4b59612a65f96e34a384749cd27a2aa26e2fd411a50bf19639c70aaec18d48d2a66b5b3ec6813751ca69a62fd6f0a693732669aae61c694a08cd993282cfabe16f34ca0ab618e2dc578fa1661e45f89b96e738afaa60af51c5f83f93d31e1bc738b730e7095f5fc9b)))))))))))
(br 102
(br 170
(br 109
(k 7 16 0xa154cc48c30753844f8c70a10f26f8124a10ea3dc79a460a118e1e4618df1c24da6e122418508b734c5d82ae63c552760fe55c4f98b1864ec5b9ee918d329c122348bd0691221f44089f1d4709560bd624d297d053a6e51c5593b1d561)
(br 85
(k 6 16 0x2ee5b43c86914e32d472924c434c3b8469890ba4589f17a9b8284619d69993b24637c23234c5f899ada4ec989be524348eb17a3a8e1)
(br 121
(k 7 13 0x1a4e10b305b9c235c410fa2ee2c8ea194234579c510e1945d9421421842893d05842ea765d4bb9de2047596d1d4bf0bf186584bc93117f2de5e41d42e8810aabeb162fa48cb795332eb183e8835dc18621d8b2c631c989532ee1de329429b85dcaba8e1a42ae22dcf4dcd3)
(br 176
(k 7 15 0xaa58c06a43ca98f21f4408bd0d217a22c8d196154e1024659dc31169d9773bc0aae29be17a6242a8650c2be82a97d17a384eb0791ee37c4ec5acdf1ee3a97d232204bf30c1de5e99f11b1d22dcb58cb14e44d4734c16e31c698af0f616e539533122f42a9c23a47585f4c4a1e2345e86f97d1025f8d330d37)
(br 117
(k 6 12 0xbd18e2dc2344886918e5d4751892be2dc75d8d34231c3129daee47c625370490709424648faeabe86f57723e3326f53751cc3)
(br 97
(k 8 19 0x1f44088d0f2010eccafa23c492844488d1540d29c11642f2685332ae57ca993d5d4751e409b18ec48ea488468911c21841ec2fd892fa9d82fcb726232cb597554d770bc97d4ec5d55f13b2eaa98708b7a462f43784d99b0f61f55b5dd371890ba8ea312488e15b41751d4790e7b122cc915dd4705388f194708d209b85e86a5d57762498856cba8570a21a43e892184e28aa509de17e2da08d43ccd9375dd4703a99d31a2497521e0ea204bf5ac1d4329755f4df040862d0f16e5ace299b342a99ab5d4d3)
(k 8 18 0x27c0841a8f228e4ec579061a44683ca6f4d29c520d75154e10ca35c74851c9188d1993822dcbe8aa709174dc199124e12843bc2dd172fc384328f71ae43c748708651d245c6b96e1772627146b8e92f45b88b86f1ae3a98e1d23dcbf54c1de70808232de13846b8e95b41422447488913628e244638b7276539c245c17e4ec5d89b1dee7a6ebb87b826ce13bc4ed532ee0553848b88b1769bb1619635ca487517e26e32ac6c481d4e11132c69e826ce14dc3845d0bd9892ee245ab27a29d470538bf11643d3728e5b446c918bf23e98aa63bcd317d0d328e43d9913b1022bc638ea54cdf)))))))
(k 7 21 0xaa20c0e88f2284889231b6a495f2f2714444d29231e6d88d28bd225e52b2328e111915e2042bce116e6247795312331c3ea744d08f21f4409863ac6a4c483c8d72dd5f06f8f25f8d89a131e51cc49cd3cc37c77a6e36c5e843c988f23dc799230c255837c778f31ae3c9b110f2f62f56334c3a46d8e89471236c4b08ef3124dc748a12625e837ce88f9694751953d))
(br 172
(k 0 0 0x0)
(br 186
(k 7 15 0x6c439a1c5410a98eb26e4487d4c496b6c42d8a10aa16aaac5848c890d2b92184329d550474ada0750ca66477aae4fcb6a6216e5aca995f10f2da284db17e21e658708d18592d61b4b0b3e43cd32f61c20c22847531c43c9b8bf3ac1427093130c28236268555384e758c714308692624dda9)
(k 8 23 0x6c43088c93b26e51d571191565197b1a167c50808a1c4699572a6c689b684910918af26e4ec490c211e30c6592326e1b62ac61a7648912362624d08b393b112f286a13b73ca389d9226ad61022b62684c738434260d232ae4ecef332342244308ce94135634cd08696c51301156b33e26da106a284bd86d97f19f124309121a6b08c73dc22461ccfb4228e4ed61146738a997f2f6624a386da7619b245613420c72ac4ec5b97e624c5ad632ceb03d27d4d6a464edb10c1a464dcc399f1d2d0822445584e10c196f282584bd97f48c9b919142488d08db2227599906852326e284e11ee43c8c95f332264c3074b62184e09ceb187789f24650445c698ef66465))))))))
(br 58
(br 104
(k 7 16 0x638ef26626631c61111055a322fcbc8cad88328f917a36cbe87d1ee4647f0e11ae3dc0c43088b1ae5e86187b29c6383795e20c0de3ace14bc7986197e1a63ac3dc3d98645c6b8df19620c45cbf1e64383d8f31963ac4183136c37c308f32ad55)
(br 124
(k 7 22 0x2ae28c6390f2f666cc38bf10f14e2cca195630c40887a2636c43cb08811b6c59a134a784d893124639206a708650df464d2ac615325e4cc619365e4524538c316263cbca321192fc878c357ca38db0ab2e668cad87f0e922eab9790588bd5aca3af614e6d88134d4d)
(br 94
(k 7 19 0x758cb0f616cef30c6d8a70999061bc6188715326cce8810d223ce115f2da4fcd281d2d8859554812fc2d623d551ae36c694a693d2da328bf02b24c46b89f2c2aa8c2204bb8b14cc2ee3094e41a4627a2fcd486749e8db43c5f8c217e20c328e1162e4a6e21e30c1021bd5534a3ad331aa55830c65957106aa88f1ee43c779a60bcb5a34c6d8eb5b44bc36c9787b29c13114631ce16c53307087b6c579554229922d634cb9)
(br 64
(k 8 20 0x10f1be57d6d362648362a998926c8b91b2d636c458cb15e2cd5527a2fa6946498916236c3e84f9531922da62c748790c26c54d4cc3bc70ad6918f094908213c709571b616d26c708dc8411b6684708f28785fcc18df1e611d4d0be649860af2a636d5527a0a32a61e49e8b355cc34dc2462dd6d3626241be4d89f16630c97aaa4f4ab0c934a061133292a98a33bcc315f37c674d09a53120c325e27d79105550618f25f4aa8f33129e97e16e0af1622ac7f1962094917e22c2cc558b137c8785f94930cd3)
(k 8 24 0xd516d246124558d31a92b23ac79312618564a39115b57922e1b92fa6a46134a648324eb3126d84cc539d63dcbc8d29791f5b10e11de0d21a53625654d2fa232694bf8632fa4dceb1e4c31061193623c8e135406726cab8eb30c6b9171d25f84587f0e15e48b95734c1aa5dc4f90f3a4ab1b626645cbb8e1017f6e4d69a5535f92626c4bb9de36c7094e1b630cab0eb1c2518d715e2c61e4b69aa3629787592f1de3628c96d2fcc95541c21aa3cb7245cd297d3a2624589b14f549)))))
(br 170
(br 64
(k 7 16 0x524189a5724e28879bd3923f2524c91a63085e85d0c2525790fa1a6688695cd1e61a63855721e0ba5b4509be2c6a986b90f1de13e2dc648423e86f8d33449e85e9c53a430c708e917d38a2f49e9a60ae54c9793b13e26c7990605d124a16242bc5e86121e1d20ba3a45e8e155d891a2468235172f636c3e8ef1be3d236d6d1f562cbe8248bd44c9d82e9171be4f9c567599)
(br 104
(k 8 23 0x12ce11de4ecbb8d70fe3ac458759064bcbd03782a0bb2768794d1a62ea3dd471164cc759232f44898617a5183d92f0a693330c3f8831de35c7b97a5783acbd2fc1ee1fc658a31d63bcbd10f2bc9788c843c8caea634e1122619330bd2fc871e6053491baa6e47b25e5785d1e62fc5105d14d0ba3cca48b191b26637c610e15658d2341e663c489ad234248e107f1b634ca189da6e384bd11b28e55c8792f17e3cc2885d5d56105e81dc419cd3846d87d4dca49bd5d49d8564b598f384a18bf15e37c8c9892da04937237de105d186c59595d53323655834a714352f4449bd1892a63bc17ac4b1a524a18b6a8e17a2bc599bd26e524174578b351c30d2f1be878de05d112248592ae292309a62ea54c6d8bd20c30cf306d873cbd0ba9b949176ba84dd7529237d630d30deab9331e60ba15ca992f38a3cc8321c0c42ec5d37a30c8d02497a50cba8e158455)
(br 153
(br 186
(k 8 20 0xc4afa2fe624518e90f215e4bc3d8c26c46c4232d898d2b2385ad2fa6483ac3ad7f29c659b117e4f8ca2da4bca39231ee3841e57f312564d50bf1963dc45c919472b230c9b0613625f4df070ada624ac9aa55a9215632c478831892da7146113616450851db10d886117e8996d8457f3ae5640e945c978eb1de51c51ccb8ef316bfb621c23a45ac4d9476ac6ccc58eb5fd8f01ed8f2625ac618bf6c4c89612fa6246bace1d22625b430c3d88f6c5ab19b1796b57f5ec518624611c2508ca0fa93129a48cce8a1744b084f9bf25e262ebbc235c611d62a97a05533a354c6a921121a4ce9233425e42d635cd999d784918c25e8184bc99331aa49a13241123846a8615240e12f2cd8c26b4ce97a1cd2f58f5641ee3bcb08c88478d717ed799d35af097ac5832c7588f1ae354bd6c553)
(br 121
(k 0 0 0x0)
(br 100
(k 6 14 0x1b91be764e89c11946a837cab9432a635c61ce15347481d6988f70925eb1e1d644cc79315ace093b1ad355b1)
(br 85
(k 7 13 0x10e5ec3f97a5247585645e9c2538830e122e30c9b1960f71d65e8770b2508df1432e60b2292489c15b43065eb160e1149244e0ada2855307b21e1fc57883116b586182fccb92f31e48aa6ac85648b9b133ea49be17a5253b17b1c230c9d8a1184d5)
(k 8 20 0x91869384618bd1592fa30c43cb0919794610a48913842e8e91ae5b42346185250f534b714935a4ec535d75643a52f10f2923a46f87593b3667799705719637d7b2daa988b8b71964bc62d531d6b58b0919292be848c989191d65eb1e0df1de8785eac2174918d727c08d34a4bcbd292748d70ba7046f8eb2da5f84686581750f2f4e10e10ba63ceb1ae37c384b385d2a65ace9624650bda261ad2ce1f5a10e12458305d8830dea49b73365e5890488f71892f22456d2f58f043c891c220c3125e4bf2456d54c38444cbf048ada9190f106b58cd98316e08b2f58f0fa37c3bc7b88b186b5a7635a0690a4910e69ad2f21f49b922a9ab22264ec2fc41a1e4dc6135424426e59d49564c48b397b0e1625230a48bd2b2685672f29d8c49ad5f417b4ec748eb2f58f1790e92de5e4ef2f619d1d65eb1e4c4a698954c48cbd83face54cc48194ef2863ac6119717e62430922b589d9ad2d66245f8f74bca1)))))
(br 188
(k 8 17 0xa38438f74ec558ef284329d50aa5f46243065ac97b3e6c4cd88b92f2ee564cd943312c6a9a1b12763258d057c8b3125ac3e89b9b10b71c2bf986ec8c90f2b19571b11c217f5b470aaed09aa0cd8c236cacb1a684552faa48308a10655bc28451c9b9991aa2856f30c9d89d91926e5dc508c91b61a62fc9b83d96d5ecc30e917e5351755c31c748a71d636c5d4be8ba97d665370c91d29dac622e51c6d8d30bf27636cab8eb0feb19162ae45c308ef0831562fd99244bd)
(br 177
(br 97
(k 7 15 0x5787d19621c8f92f35410f3542ba7647c8b97526211a9b9be3ac6c44497b31a1bebf8d89171bea69ad070a9a1843846f8793542aaea0eb5d55b11a0aa1944696b16e48c8b0b59591597a464818c9b15e7b9aa5fa9218e36c8789d93d0c213d384468eb2245f8ca06a36c6a88f0d56658722e1d621ea9898b32142665751b634d6b12333210e664318cb3dc912f43acf3)
(k 8 22 0x11a22e0af16615c9e86f2a66f9232846d8b72e63a4d50aa5f445c7b8eb4bc1aa1446d9e61b66fb121e91ee5ecac93b15e6f8e907b8eb2f65f8bb037c439aa6b43d8c767c2a9731d6cc8a98eb5d4c91c229a2ea276564df1d26a96617331a34c70a2e5b8db5244bc6387f0d2284a193719218e0f636c9788d16e26e6a9363a44dcb318d244e12f466c4d8d71c23cc5d86b8524ab92f32ce11e63ac6dad60fe3ac489be31656c5e863d8d33255cd52d608d10ea49be3acbf22c2dc32cbd1be1a66d8c78bf0ae2dcc92464bc8b83325244f4e90ae9193b0deb598722e0f72f465a5e21e22e7096e2927585e8df29245cdb154a7))
(br 171
(br 139
(k 6 16 0x354329312da184bd1923a45d8a19132626f8b698d29215b524df30c51c988658df1862fa4598f6345d91a1431d25e94d62c37c709890e15fcd08d331abb86a8324b58c69e93554937cbf05d0bf5b4f3)
(br 195
(k 7 16 0x5245e93d26227c778eb063a924f429ac68c71de61ad61923420eb31265c8d5ac634e797acca760a733620c6488b2f4a496b29a0ee2d6df91f34cdb1990d313b5ac778df09f2fc2f4b098632afa1b15245acd096d1b65f430c7497a0db2926a8bb44c6391f286cc97557c3626256b1de4dc98836c898ef29cbd63c534c78e91aa244534bea9229250cc7aeabb8f3)
(k 8 17 0xf327c6183bc2fc50a7634c3bc9196d23cc313b1f45d81f53b21c5ad8b0871b627c5d91650cd50aa04930c9185d1d22861b930c2fc5d8df1dec6a766a80d4c31545381862d87f1d628d3b26e3cca19924684c4d899260c898a397d306598bf0891d20bf27c6da264c45f4989d75d56b175047d6b2f65d4c68db37d6d14d4c4758baafa61837cd99893422ec708cb1de3acc32fa1b13ae6ccb5a9a5f5755dd4914727662cbb8db04ec65a1e22c6991f18419929c6593d384759122fc650648f7234ba93d0e1246328db18d2ea4f46984797e1d65d4698bf27a439861ae36c7486f28e1fc75916276634634a3916534915acbd)))
(k 8 19 0xc3362714d995b16e2f4b591f2464c49b8ac8c31aa5b5470a39aa5ad8f18f1365b52f0618d531c8fb0e0592926196d1d20c36f4ac9772daa991f26248c4bd6b0d51de3a4c7a6ec684f4d52fa0e130c31a224e12b66f9b10612fa2a9235240979672fe5cc6531670836c348a10c2154558d538477b0e6197a17d524a99f538a07797330c74a8e5e98d05917a1f455023ce129a5e8e93545252f5ad750a48db30c45ce91de16d38e67cd894322e36c32a926f88bad61be624be8244df3664c4c324616e34cdb06f9aab682b28b9d234c778db2f4354f48a16b44ec7491718634c6dad6bd81de22cbd5ac518c31b605f97a5243193627d1706c44f9171b66a96b524df5d51b)))))))
(br 106
(br 158
(br 80
(k 7 16 0x186624122624df5240b79832f64ed5f2866fab248cc4b3245c58c918d097a1b9534e8999246a49895d43cc708df2d6684fa870aea535911432465ec236619c5634ba8e499929ac88faa76070986c6ac66258709199b34659ca1c0a715bd)
(br 200
(k 6 11 0x38a3e4d886f8b68e11a3226618f21245eaea2da0ef2eab68f22442cc128f32348c8af93f38a50c2287a445162b688c91331631c5f91115636d7537d99)
(k 8 21 0x13f0c2564113292d8aae5bc5b8d8a2e4fc891621c35b4b09171d222c248d890f27648cf916d2464ed4901a8892fcbd9e123248c87baa4687983bd8f2862ae8894727636cdf0a38db55cc32f606fb42b68db27ea480db1566f94363c3c24bde95ed6d17b336ac817e2c4df5b53b036d5772ccf9e12b2c588bb06ea9c5246cc84459937a5aca48918778cb2b648d99292dc8ab9c216b1962eca9aae2ac5b91b22e444ad8d08dca926656d06f90f15630c7089b3e58b0c33bc91a322f57503d96631c578db048d4917abaad610f2cc1be59abe34cc30df33648c798f70df2b2af8e92fd6307c9be3a48b9754dc1bc4191b2c63849d8918b722e6b80f92cc6f0c62ec638b7224589360de2dcbf0c33bcac8714c32f61f4a487c92308ab68919495d47911b21e1f2ab83088b16e48cef1d21f22da2f4a49a11f2488891d2cc9b123587)))
(k 7 16 0x7c8a4aee2c88911b21e4649b91a1d23092306d91912248c8bbc256424461392ea832c6b8db1be4886114217e3bc35c5f96b1a6464f92ae525772462fe185590d46482dc6f22e5ac918ef149324119246f0892508611220621ec5247cb06192ab8e9122284acb4a3e86f9172a63bc6493724607917e34cc49795247c9c910f34251c6b52317e29299afe079524891921856d3222f575))
(br 158
(k 7 19 0x44c3f9170bf37c558a324643c55c8c8bf24643ca70892be4647096730c55c898e924657c58c578bf2322ac1f2b193130c8b9895f4b6b321be43c45c45c8f26c5f9670e12846e5871de624758e92faa48538c30619a5224709de2e47b8f91ae1862c46b9d6124162778f71f2cc8e922e10629cab11721e3ac538ef1865f8cc8c30c224634c70b9a4c4a10479863bc8b8e94dcbd)
(k 8 22 0x37c2245b4c48d2174b7049116224308519be2322dc5f9d623254cef30c306634a391126e5b47d09234c21e5b47d2463c96223e50c3091706115e56437d110ef30d0f2462fc9f16d1d63a48c861cbea1e48d6b1a645c5b48798d3126f9563126e4624df30e1a654d6b22e6d83098d422564c91735e54904cc6b88922e648694222c4d2ada5e81a622ce1184bc8a98a32f2b6b221192f228c878c212452498b924cc63caf98b322d28e49891ae4c4c89795b4f91531460bf694be98d3aa6b5632f24cc2fd3702fc5b5ec778a30e14cc1f28c9337e46134423248c77877897b4a5e4c9524c588c9f226248cc59792c654ca186b8db2a6464f9222c887c8ab286688b18c957c67c989a517768cbc98905f8ef55cd14ddb1)))))))))))))))))))
(vacT 78))))))))))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

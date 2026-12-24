import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2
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
theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, false), (156, false), (84, false), (66, false), (70, true)] (rootF 4) :=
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
(vacF 78)
(brp 74
(vacF 74)
(brp 194
(vacF 194)
(brp 90
(vacF 90)
(brp 156
(vacF 156)
(brp 84
(vacF 84)
(brp 66
(vacF 66)
(brp 70
(up (br 154
(br 94
(br 72
(br 103
(k 7 20 0xe24f4b33c4698c109e97318212439cb3196919172b647d5922605649eb1aab9e2988618992fc7788795e2e448c7388b35c4f46a8ef18737a534698e717e3bc8fab20e232c738c127a2fc778a68e754d311722bc6b82d96513e2cd135741aa6c4b69e22fc664b68ef0b31aeac86089f44c5c8bf5753b)
(k 8 23 0x3545f8cb14647c2b64cc0824f89726c658d33c4aa8e723eac8b309f873aba624589a69882fc619a65786988b1965c8578bb17e2ba264d319647c9e9552c2d2848cf12aa39db10ae8b321e5bcd88c328e56cd31468984393d2862bc9f89b93d27e2bcaa8498ab13620c9b8e72fc898b95753b10f13d2aa56ca995722c4b8554bf444eb04593315e19cbf1961315648989f2ca739ae2ba4cc598a30588872de45c618898af13eae9ae3bce710f3ac658c48aa9a12b65fc98999276ae8251de28c6593d284c107895614d2beb694707885f55c5593f4ec8991f28604f12e1bcc3242aa88996e4d84dc9d96b23e618cb2660644cc986908cb635552845785fc9b89923eac97e13723e4988f8bf5b4898cb1664fc2f9b134c15c4f8a10be1acb293b35cf7))
(br 107
(k 8 19 0x9927a4fc8b93309e98f55c9fada18f2fa4f55722e588ab93d27e1771c6ab95f6bd7f0f72aa3a44f88b27a3ac8787b9311d222c9e8eb2fa43c4cb92b58beae627a5f498a862625548bab2362564bba260eb15e2648934e32c7b91727e22e5ac89abe5f56f0c190f27ab6959226a987193f21e3aca191711619f34663c45aae4fc8bb5e565650e91d62322aa44cf71d248c794b293d1ce324ad97324658475ba23e844ca99ce22e6497d246988418f71923a4464c48d31d222c9b0e90ea22c7392e1d27183a53327a5789d9132d6724749330f709e38c4392355cb31d6b688f9190eb1ce264e1aae674999a513b1d64cd135655d)
(br 92
(k 6 10 0x1131ce698458cf2b226639cc38753acaf1a15b4618598d3116354ab8cb25c192759591ce3541a8578d35b43546993d25c6d)
(br 105
(k 8 18 0xad9431326c42265f55d1592fa78a62112113162988ef0909570f66a48991e1e23049310e1823c48b12126e23c8791f1deaeab256ca117e6182ec4398618617c8b1592644c46086b1661823dcef1c632c4797b27e5587797b1c64fc65ada1864b8bf1a40b155c3c477ab62fd232a651c8f89b88baae43c5355d12154c5f91f2b65855906a8da2fcad88b982898ae97d28e38c8b8438992f66a44fd3d3c45fa6223e23e554a995b1ceac8bf0e74c4898ef25c3049f96f1e2459360ae899565211862fcaf)
(br 103
(k 7 19 0x1f4c11ee1592e63896d1960417543889e96d634d88659af2e623c7d1476942c55b14e788b317e0f117e51ca31769089e96122632c4f48990f24239d6d0ef1963c490ab229c598bf5742a655c658ef2c2ac96d11356c538b317eb798614651c4385500ef2aa2c47130c8bb1aab9130f12e6554be8e71572b25f487226ae9829887255d28e0ae95b3c49094216d2b2ae96f262598bf30c8b12128648cad8389591c622453a763dcaf)
(br 101
(k 6 15 0x898fa1e243cab9472bab68878a3186ac9822fceb1aa25c0879d6619e255c609172464586493d17e9f854c899471c65f4c122e48d31)
(br 97
(k 7 18 0x24c878b311e10f21c3797b15d31a5ec478d624cad921564898184aa8491c4ad92127c4ec898692661b46088f1ee5783a49997f0871ee2ac9bab2788998c12bc8b13313655c4782ae5746b3c4116598af1de9e8559473dc89982b6824255c610da7889b11e4b88997e07112e7b88f8ad96d3bc4baba448ab8249332de22d5924205927cb791f3dcbb)
(br 87
(k 8 29 0xe95b41927592309b13229cb29a926e3544592361d2113b326584a697f14e47c7b8d52260c59335dd211ee3543dc718d501ee9b9335557b23ee893d304555832fe3e8608bf2c244c6906a822c41392aa987232609215b4b985dcb08bf355235740b727662c438e70f62ec6a8a31c644c38c9d8311aa276e89823bc448fa1a43a4c193d2323c490ada18261cbd98324247923574226a386935248c9917ead8324ad9ce8b87b829ca39929082e64cc449552ca749d629c6a9131c64655d06a4c94843ac6a8e323244d5d5ec1d23c4779aa559230ef43c5fad60749132d63c5d13ac7b864460a2648c8bada3556f04ecc129a43c8b91f17e48d5d4c41aa38c17ca69ce9090f26e3a45393b1331aa32669c9d933304bf91f5742b673a2eac811cd89650fe7489d95b1765ac4d98722e6a8b11c61175645ac9993b306ae9732b651c2e660d5d28e3c4879655b4b09822fd3f)
(br 69
(k 4 10 0x4cc8727e1820b316e1a44d98215474a266a8bf)
(br 75
(k 6 14 0x24228c749133ac6093f22e1de3ac8914e17b4c49d8a3199484609363dc5f83bc5d9832f62d85d8b34ccab86d1ce2fcd5)
(br 93
(k 7 19 0xa31591461f43f9663bcc9162043c8f38c509821fd130d503dc788c92621ac758a31f55d22e43c9198248409f1d660aba5bc87a261d6999360226d888f156af91f3047896d2b2ae84848f9593048796f1ee3556b0d51ee45d3f0879c648c73a66438a7)
(k 8 27 0x1ce2644f9d629c51c908a119c5f8f727e0e3090b1e5ac9b96f2fe3c475aba15d2acb5aa63bc749572ca56c3ad611ce2263086709b1de3ac879461923a47586aa261875748996b1d2478e715d0649371ceae9bd2c2718d50f71d2498c219c43cbf9732ca3aca37447d1332261de1063bd870d6286554b99614cceb1ce1c644c758c39131e23a4758c94dc8c91f1131deb997f5755905597b39d1705f48f5749f8eb21e126166224991ce1f45748722e2ba45c9b22664a621aa1c60d6c690f0748c9635131d627c24c9086f11327cbd9231ee59a660e917b16e66c9989b10eac9211ee649192460ca6a863cad97b35e57c5b86138c598eb44d5d5b4c1))))))))))))
(br 72
(br 92
(k 8 16 0xa3933186b086f9650e72e63bcad9377344c87d186ac8b2a7a1de3ccb685f8ab37c6991f1d21de35cb69731be34c7f02d8c31962acb9a262fc43c738df21ccf18b34a284ad95f2ca0ecb9a423c235cd291f1d20df23e264d308b27e5ac9993b2bc7f1e11ae47cd299eacaba2ba4fc39c37cc38e94dc4dc7f19e47d590b59b5564b693d50c99873833d5f1ce4dd5d55c5ac0fe6f8af57499a76c684dc9e95916d23e3caba50c909132ec284c39431d26342264ec799592daae98d2be3bc748fa13b3bc798e92426348b0bb2763cc45a6e30c930e727a59591)
(br 80
(k 8 18 0xd71f2ae8ae9332aa5cd5921e5244dc878d32dd1314d0b79a9312909732b65251307888b242ab89090f33247ca98d629247caa8a699d484b999e1211be47cd4a9a3085bd9d56c2aa3bc9f1be43d335644844f46790f14d48460ab2bd826656cdf44c61c698c11de6648fab2ae98601ac438f7564c327e788d332c08b1366f8f91ee89830d3726647cad81a8695543dc4f8d65cc748ef564a497e16f2aa17b72ccb8cb27a37d5d44c28648cbf8b98c35349ba4226632c8f8cf57439c998df4fd59182524af0ac9373c25555d13327a5b8ae843cc59e2304bf95556465d7b30c0f13a46f9a522643c1fcacaf62aabb887306ae95e2660a415e24cd28b227c45aba5f94927e6453b)
(br 77
(k 8 20 0x574738e91e29d89b8bf0f71829983055d15d182999265b82641ad3d0d727e47c8b97e6084586f3c4739371be0574ecab27c2861ae32cf117e9984dd3b23e0c11e23585727e32c6b8bf1ce47c7493e26e5348f8c12dd5d0ae982abab248451ca196f1be3a4738d344c0bf1d29d874a26276acaba286908f12bc26e2b25b48b9ce3e449aba304798f70699ee25c4586649f12e35cf109e8f327cb78971ae5548faba6189f8bf4cc57cb091f2865547ba4244cbb)
(k 8 19 0x116789130f11162ba5bcbd917242b28d30ee3dcaf15d1ce4fc6c4aa9491825d8b7074883336ae8bb0e93c4879231be3dcaf35c3cca69591ee48439c30e594b69a92b20ed5d4ec44c6655d30c8f93f1d2558264ab93f4ec8f93722e44c0ce22c4ca7644c9b95923e2ae57c9b9de2ec74aba48444c9b85323e4f4bb9864f84f8b7099076564698e916e30d5d22e37c9092e0e91ee37d593065ec2fe6fc8b1232c261cbf8f72ee5ecb6a9a52487a6647c9f88f8e908b096aeab61771ae594748bb1e639c5949198637c9b83faf6aea765797e0af0f22fc898d35744cd210f74fc21e2dcc315e1ee908788af5740fa47d5d2663bc5f98d1ee9f955564cb))))
(br 92
(k 8 17 0xdf28639c6191f1325ec4cc6191f0e71be47c255b4ed899b06ac847ca1997564b9937226a98564bf59417e30d590df1864d9170439335645f97322c5cd710a11c62648f9735acc18bb55c5b4b28c324c44c35c47cbf1b4ab9331231571be5bc498bb4dcb98738df30648d7f2f613755cbd98338c8f9335645c4c492335a266625e15b55d073a8e62cbd874ade61c9995b2e61166b41426f89357474aa62a630cad9731d2b28558ab89b3044dc739a60fa27c999c613450cad99e30c498678678be48c1c8d32642647f0df31a5748f95b1864b8bb0df2865788796f1c655c4dd612b64cc1be61d372865bcb9aa648c8b56521)
(br 80
(br 87
(k 6 13 0x908f12e65ec17ccb85cd55564bba662ba5cca68b78b787f1c63dc60abaaca6e0c397b19eac98928e5bd2150c9f81a6ceab25749f890a66ad8ac93f04926eae83f98321e4fcad9e29d949)
(k 8 19 0xae85f9e5292157266ae95b564c10794d316e32c7b8aa2e651c9e95d06316627cab0632662cc4f8d60fa1a6ac93613e4cd5b0df1ae2fc498e326627c8b292624c144c3c4b782e6908b9aae077ad6c69732ae99ab262418727aaca6e47cb99332aab88635335245dc4dcdf1de2262ac4d86b1c55d0919192924ccb99133ca37caa92134aacaf63cc27c778f31e255d5b30451cb996f1824cc1335bcf11374840df6752156cb984f4ad94932e21cc8ade4dcb9aa6182d282d65cc788f72de6659d31a908aa1d24847b95733a1e2358cf13724c99abaac9166184f4d69333123a4adaba2cc9f8674554d29432b65fcec9c127eb5ab20705590ba9baae5fc9f95b2665549eae22e2664aa9d933abd9e50f131ac49493053b))
(br 77
(br 137
(k 6 11 0x2ac38ca98af56434c6f8af0b71c62a9922862dca994722e3e47183e86f8d35b4ac8b35742fcad95930e5bd3316f464c1)
(k 8 23 0x34c9b86b865cc31be1be3cc934ec2f8c58bb0ae48c8b1c6ab82aa4f8bb1562bc598e32a63246fada5eca19770919871ee5dcbdab2619714cc8b855c998bf5b47182dc7d1324f4b295b2c22ca5f8554df132559a54ec07d3dcada46618c90f734c1be27d5717e1b4c6a6e27e684b896533a19d36a685571a63253723e23e48cbdada19d39262c619b555c69b4a4cd5957427e67413d1c42497b0ca6191f266ae8995641435653327e1ae4f41ac655756d0b6aba61cde93f07793f4ecc9887564bd8fa26627a5253b23e50c5b95604795b13e2653b574b78b70ada764dc0fa2766c4cfb164f96f1ae23d5730c5ec2e9434ccbb1d20f72f64ccad91f5749f815d5955c27630d593243692e45c698999492a656cce94327a2b24c916276579e22664dcbf95d23e50c6f8e70c903e8b7116ce9823c44b8d31372663dcbb1710f634d5d30d21))
(br 87
(k 7 15 0x2e660c6f8c31562fc7b8d8ad6aaa662da56c2ee9997b0bf2cd3b28e5cc1b53716d4f55d04ecb98fe2f687aba7882d643ca39656f4ad8fa6a52105f8b319e5bc718cb4842aaeb85cd8f2ee61cc1961485330d4a4243d7b091ad669cc19494ec3049996d2765ecbf91f57474ab20e930e3e99113245c2ba1949b98321e3c46b85996128656cef1c6ac93d3053f)
(br 75
(k 6 12 0x5644c8bb0b31ee27c5744fada04986f1cec689e96d266ae96615d24c9f564ad98216632c7b83dd592b64c8458ab8998931be47c44ab2599821e232d211762fcc3)
(k 8 25 0xbb1563c89996f30e2fcb9ab23a4991332de5ec8b8f913223c8785dcbf9730870da22d5d2ace31be1170fa5589f21e5ec24c7397b073a764f96f37c7c966608a38bb13e3245b499843d6d4fc1e243d3d2eeab81f42a96644c9909d973226c6845aba2ba194448611549f05d8a484598b26639caa9492ccb78bb6346b02ec9d9a155d3d2665b55d09f2de56c5b90f17638d73564c135c51c99813cc38df26e5981e41286111e43c4595f0e24faae5bc31a6947123e22c27621ca49236348f9661495ac459612e6998195372da47c99aba5bc1be309c313223d7b2b6ac98216e1be324b997b1e247cb348409311e5bcb588b304b344c2765742ae2d93b2aaac8e27b831a684af95d27cb78b74f470cbd95b564899123a4658bf1a60cc8f234d591e21e60e24ecb691e22c11e1dc43887b8622d592423ccb3226609562ecc3))))))))
(br 202
(br 106
(br 180
(br 182
(k 8 24 0x143342c692f344d68cd26612222cc78899c93129991b2761824982dc5999a9190f0e14fc7383053f12630cd30f72ec2447095e0caac8558b30f730c5795937c27e69c7bb926b4d79613aad289f9bf34e66c9d8c313b48c8b9990651822ccce95e34a754c599d564bf09d9e1186174798df34a5fa82ae87ca9a147282684cc85646885915e195f135eea8dd98f774d29ad574f10ce99a3aa6099221e3043ddd519212262ca988f3aa30c608b71ee43c738c965c498578a9b2e48c498c92fc6b4ac8ea9f13349db3a3aa28e6b4c49572b23dd97126325e1282384b9)
(br 176
(k 7 15 0x489b933a35c708893342866251316e3bc1431a664a423e44499aa6865cee87d3340d2c4a263849faba1a2534698a08df63c578c90cd18239a698f91a2bb93f2c6385a5143183484a0860ac6384244ea99ac6850ca986918d344c10b205d19ace87d36aaea760cd2a6bb98f31661ca093f3c23c27c4b3b1214765ca093f192da87d34a384b9)
(br 161
(k 7 21 0x3722246b8591e65dc51c3788b15e58c5c5ad17635cac8b71de3dc1bc5795916e6984bc9b3cacc99a0d7861236898ac86916e66a42c685dc7b9ad2840f6226d78d31ee58ccca420c58d0b30fa1659d1ae648d11c21632363e45b88b1ee3445da261554843e45b8d7244448e102f96316e909926d4cd282a68b9)
(br 173
(k 5 14 0x9d8f12f618234d1305c47c93322e30c9b32e58c7099a31665d5d0b1971332324bd8d328e669e634555)
(br 140
(k 4 8 0xc68284ce8b23047c8e133407a6887c99a5554d)
(br 200
(k 6 11 0x27ec48ef1363125ccd31672e6564daaf634a3bc4d92f1547c8e107d49ba421a665cab96b3ca4ed711c227635cf933555)
(br 112
(k 4 9 0x2cc9f8af0bd89baca142694f0aaa674cd5745c8d1)
(br 189
(k 7 22 0xce8a11be32c599212e22ac2c8d31e51822453b14736a3449dab21ee34c4cdbb36a344c30c3a6634d130449591f266b2e58c76cee99337260cf29ad1f2624a68d102dccd44c68b764840d330ebb9b91f21f4488b96c4f2b3a68c5546ad9d34e44c7bb2e58d37159048b623ccd1a761e61229d890a2658cacaaa15556469963535671132b226e4ecac92234ccc96362c5649b9a31e6b992f)
(k 8 18 0x304cc8c68cd1164bcd798b12e30d3b23658c19aac91b2c6cb84bd212e266419d484b8a665786646099b29a51cc1a42618d106897155c674b8b1e9d865c9d94d25e66aee7783349b372794689130659b51a2a3aee634a69636243ca669212b224c565971e6698ac9870b799d32e4db5618f1a2634c38af5553b3462ec39cc798315d31e8992f312226344c68c4aba5355315d4fc574a69891f23455762c1deda8669130c4aba345ab306aa82dc624c1b7a6695e0a68df6accd34c186aa9892ecc3aee0f916e624cd58d37050513624574aa9a61e555455597236778f30c682c92335a3cc618b3192344608f72e2565553bd3b1970f737626646d896743bc6893b554a6aeeb389b9d91ee594d29892ae45c999dd39a32e504504d344c19a61c8d95726e908d13aa54ccc8d32ca68d591472822ec8d96527e6b834d4d58d73)))))))))
(br 204
(br 172
(k 7 17 0xe0b7a2245925e4fc4f443dc123e70cb68e0a92ae851c9799aaa88fac62bad28788e72921a5292334bf1ae18639659ccd276599c10c913b3c4738d7304c5abaab8b18c69231a936a48aba344e11672aa56d330df0c33c41be5acf68e91c22da705492e2669335557b0e59a11a254cda98b2d663c58cb899aaa93f2aea183e2684cf8f15255d23e50d73050e1525e488c33163961be609872de28e5245f96f25ef696333521)
(br 187
(k 6 13 0x778d31e25040a0aca24d3b3bd672fe5cc9998905f92667d6d0f73862ce1fc57891334ab8b3ada2da37c73b120af45c6f84895730cd30c9282092da8d72da5f8b998709274a921d26949187d149334e1)
(br 144
(k 5 9 0x5cd172f62e62dc4da864f45ec2aebd96f1e69e9864bca3989)
(br 112
(k 5 10 0x61891286122ab92f13e43c558749230ba1f42c62bd4927e27eb999aae8d1)
(br 77
(k 8 19 0x3cccd1c62dc45aaa4649e93b58c48cc7ade50ca092f27e16d27eae8ae86091f1ee4eca093d25eaa9a5286b18b196528239cdf1a52ba6244f4aa8aa94367d6d5bc9104cb0e117335550c594361c14928eb696315e2dc2b99aaaa36bd85ed6d074ada504b79835753303126688b5249eaaa3c4554ae9434eca0864861aba4f4c78df1162fc73819a6098b3065945faba4f43c58f4ec9f0cd1ce5749e8932ec0bb324458d327a6689315d23e4ccf11ce51ca08a493b2ba22d232cd57)
(br 153
(k 5 11 0x82b6a921823c4599830c49231ee305672d65b8304930c23dc4385f8af122554cd9a52e63a5495b55d)
(br 189
(k 6 11 0x27655c28e54cc366c4ec6f949132284578264f13c2c6b0e1a22fc5993d1be30c089165b129251cab8598df1123256d0e319e1fc15e6f8f30b6524a112245d6333555)
(k 8 18 0x22c598699432448792f07c8fe2449790f3344646cc9128e43caa92f14737ca0a7a4fc13f47da536a4f46d4aa98f27a17e23c44986698b39531a75ac5ad830b3b9e694adb1e34662cad95531a69c3125ac9fb1ab398f2dd3b08794759c51d7f13d63c9f9a51553dcb99f119a3125cc3249f973635495b4141554d19476242aa3c56730658ca095b1832b668cef4ec4f46846498d27e5cd495b59f5744f4aa8b591b1ae4655323e4bc1c650478b1a694dc9191e69d89e887864a92ae8aea7e4bd6d0b89416349fa86c3851cc32d627a8c9a528662450caa8f8aba56ca993f5b56f13d09e97f27c4ba7607d1c6aa92328e37d6d0aa93b28419a3bc6f8bf5b4c328259823e634659426693d0e91ee2445f8bb0e491f09198667d5527a4f99ab6a9218620c7c8df1ce22c574438c91865f87f0c11d2334689666b8aa94150d57))))))))
(br 172
(br 174
(k 8 19 0x489c23c4f091f2423c26a4b79a331a39e5798b0cd1721848799d3842c6e7997226524a992128e69859d232261a62bcde9492c6484a69e2bd96d1631ee784b68a494d3c49b66c3166747798f54c3bc8daae3843c4b5a924ec9f8f08f12a658cb5b2e47c7856d0ec9e290b0e18d30eb38668d71860657f4ce9831d2578d336a685492da6486a5fd078a923a4c59c15b5a51a52763a4c68911e20d355ca396331615e58c699d26957107795734a9198f28eb797f1a52ae68c3d97f2ca184e14dc34a4591b19634cbd96d3c254c674709c909b9c13d2fe96d524999e116434c34c5d99d1c29b94d23658cf0b4647d73)
(br 144
(k 8 19 0x143304cd0cb9a5286ed913306c69710b58b72bc8d9135bcb18d314313216e2645793734c2fc6991f14326e2dccd244998a991b60d8706489f1222fcdf2a638c37dad2c65241ee26650cef12eed9831a658c50c996357b016f2fccda664dca392260cef1a658c4ccc6af6618d114732650cb79a513222c698a38bd9612e222d3325e668a199d28e334912c63862fc458d330e2f6a992f2c6619360ef236b79631a655c1be46c6191f166ed8d314955d870c92ce3c46991f31e48cab96f62c55d7f05791b3bc2ecd330e58d830c316632c244878f722630c9f0af1ee48c618ef2ac5f8c38c325c738d10f71a230cbb0c33162ccd30898c3554879be18678af62de3165fcc3af658c674c59a63c4a1936a68b9)
(k 7 17 0x2da4fc6f93b7348d9192f6a4844c619335ecd0830d632de68aaa0a6a664f48d8c18af58cab8709191be55c7796d27ebf84cd553524f4695a125e55d7b2caa49710c25accd3c230e43cd6834cbd9a958cb78612d6264abb1a30656cbf97330e58c5790f2ae1a20d49108d913344509ad5ec6b49b1a62923456d534f1)))
(br 157
(br 189
(k 8 21 0x60c748c197f0c9aba5fcb1ada3a5230ce9551c62cc6746199aaea8e09b30e2644f9832263a55d63c2ce27d5d2c66484dc61967574648f125c12e0c163c918a1166578c399e2264caba0cf33e2dc9b8bb12e44c4daba4bcc317e2488985d8e316e2cccd1722fc7f16d18f3165b4cd17e61cb18c11f28783dc6096712e2463043f97e246174738bf33c8785c4d8b3a3a4c5b1eae8f955c2ce3a4579971673ccd1aba4642aa5b4b88f163ca197f25e5958d21eb58c996b3626b4c78788578971cea38aab1e59c87aba9985b4c7aaa0ce2bc3245589205f936aa9373055d37c26e58cb38d298b1c66787495e37caaaba19726cc587b96e5ac978df6342dcd389f1be1be1f22c89f634bf0918df21e2e45f9a557434aaeb526458f2440912fc59913574d1)
(br 159
(k 5 11 0x9b15e244b087ca1e39ccd887b121de3c56b1820cd2fd87)
(br 72
(k 8 17 0x438df21e13e2e45f8df21e58d6d0e92c637c9b28216721e58cb6a7a2fc738cd1d25b8ab96318238c285472ca525a526e28239cb18b59653166a5a526e38c6fb0e10f334608e326e61ca08df10f2ec2c258c7199a60ce48a1352d28b691b30e26c609631d23ccbf63c0c443ccb8e72ce554871be5045542788714220cc3b1e17226c798e31ce30da51874dc3bd23063da7306779871671d2b697e57aba15334659d6d26e284a187c861b921746f93d25e335551a72c21372ca5f85589f33439cb08ef60d235743e4ae8df4cc344779432ceab85b4e98a11b160c9baba34461ca1ace3dc7cb1e15531638c6f9655747c9435ad8d)
(br 171
(k 7 16 0x1e237c7394117243c22d37126ae9430b921e3047183255d2e22aa66b1a3c56d1a20648e31be39c7796526e60aba0c119e43c9b9230feae9e25983345b47187d1ee44c9e9822fc4f45f9261163c42e56d63c3a47891326e4f46f891b1e24cb35749b07c8d128e48cc125c2ba694304789ee13d5749b322b694315d6c4bb)
(k 8 20 0x2d65044bc878b599aaab1a2da27c7c96b31e2ce3e42c88b1425acc799a9983363c4b30c129224d7709999a305473bcb1830ccd1824cc2cab18f710f1de749330749e225c998f7182a3ae207f19a7845b36258c3355559cb70cb949376668c131a05dce95548796333460828487aaac696eb5837c7ba6643c57b062ee59c5f8784d497713e69d231bec690f0f91822e4af5b4304998972ce3dc1be1fd7726618d5556b26e60c2dc788b343cef0c6aee3a4b39c135272487ada648b89772c23bccf86724619a878bf17625c5c4284788f943caf0f1356585a91c9352584ce99221e6ac7ba6ec787b96d3060993a5771766249ea82ae8b598925e26e4f48998f12326e63ccd574a08cb95b2da37c182b697f2b60c11a25b96d246cbac68782c8f92d69994361c58cb58b68ad889192d88998a11240cd2256d0995ac5099f306788649e72ca524c1575a5)))))
(br 72
(br 120
(k 7 17 0x509a646c998bb1a50b22ec8da9a2666b8d10d11a6065942578d112e2ec35af64bcb28e90bb1f46b8cd58c16e0ca694cb10658c35c438650824fcaf0e962468aba13f15e58cbd95752468a9ab685b8d729a0931ee5b8bb1d24bc3e91f58c23e5dada2ac1d2b195b2bc9b)
(br 104
(k 4 10 0x1ae0b9574a194d25eb686b25c558e1)
(br 198
(k 8 22 0x4bd63334709570ab1de3854326613325e1d25dda12ae6254928663d6d13d2666b83e4ae97b0e915e4847b8618ca1f4e693d06522e1f4e132e5ed4958c1893623dc779c3555495dc18958cd2a921495553318954cb08e95b4574a68e10aeada99aae1cd58cb396d595230b6a6646c9089997e1de384284b39212f63bd5d0e115ea68b697724299a4634c1c2ae94916e3dd3f05b99a35c5ca86b980b72fc74aba6b94325e384909ce18f352ae8df26617666c7498b2861a927abf8df25ebdac69b85b953142624ab93707cada624778b72fd41)
(k 8 19 0x45c778b70d31de46cc31be2366245ba9a4cc09b17665cd31963523cd7b312618a19652e5630d31821f438c5d8ab55434d470ef34a554a38718de9b9332360872822fcb72366b89b9411d25241864d8af196485550cd34a38cb29411f4504b93522d69e84591f16b34ca3b6a26e51c5b8d29721d25cc918f330d7b58c3a46984f8870f60f63589316448c678d31be4dcbb9560a126e438e92bc1ac3a9411a63a4558af26ce10ab30e34c608f91be7842362dc6593f11621c7393e6b89e8ab0d648c658cd16e618e12c60e121caf1410698ab554cd1ce4d84396327e39c6f8129636844ccaa8c32bcbf07d04a2e4e913f2c21332aea49e135e584bf33e292749a90b721e58c9f9d518235c5ca8e505a55b55d))))
(br 112
(k 7 19 0x1233e448c99a925945344793f2da55cb08895ac55c5796d34a6c434a534af19e524558bbb3a2486103119e63cbb8df0d898d0825988f1232ac6995e26c4489f17b11230ca12c2525550618df0fa1844fa8e4fca695b0af5850f03e99d724309b15cc34a509b10af2ae188614dd5d)
(br 174
(br 160
(k 4 7 0xba3dc2bcc31763444c93d)
(br 182
(k 7 18 0xb7266c48692c22ac0c30ce448658612ac578b193d31e54c9993f3364d9e2128f93427244fc9e9a11c6584d48af0df17e58cb08ca0ca7c98228e44c5cc879872464fc7b9e2688a397208f9ad2e2a3be21e26b499a923a4ea9616942ec4d9a11a1334e48c133a2e4c9)
(br 119
(k 6 11 0x34997554674bf8f12ce18226c9bb2ea389094726e1420d2578f75ec15e3298261d490c113661d5b07f26e534c390f54c1a6aa8b921eab91b)
(br 77
(k 8 21 0x16e2845988b1864f445c3e9af1be2dc61a3e0bb93e22d9f17e22622d7f1be2265799b1633242f6898f763c58d8b4dc2e25789f31e47c4dc918f35fc48d9b1d237c7387b86f18637c749631cebda8e1af4dc624bda8e1135ecd35bc2361d24f48b8df19251c9bac6669130b717230c48c789371a6bb91316d5b1231231e2c48918e60f317e37d7b31248cc10a393758cd312e17e3a489916a98d727e08faf6624a38b30fa37c60a9235c5c83794717624d1355c1be2cc3e94915e668671d23dc1946f88b2de55c3065bcab982aa99b44d33)
(br 107
(k 4 8 0xf921e5799a3042fcb38e728e09e2cd7727e998bb)
(br 87
(k 7 16 0xf718f0f748ccda8e61c22c658b90b73dc30e668cb19b23e61d213c47382f646c5b88b335491d2aaac61e2305132e60b71d251ccd27a44c13d5ec32cd33347f56c27a34c2e473af627a658e31660c33344caaa22d4743c38c598bb24613c6f85f8f70e71ee45c5f8e33a460ac644c51c22c608bb58c6696e2262265d8ab0bb5ccc595b34d3727e2922dc4dccb9a519a3dc6590f0e71722ccdf98333643cb58cb1763057b44d33)
(k 8 18 0x27a5c837c8799a2b6899770e321e6585fa923c448c7b1925081e23044788951d132ac49897022d9b2462d6b1a8e5cc44ca39211729b93f0f10de3254934a11626e1bd13246aa9660d116c69860a2643c66832ccd27c17e668d1126304b19162ec18260c5d8a121e8993f4cc4fc9e90f1164b96e34a1a62dca107199a1ac9f1961134dc9997e0c119a5cc8f94d58cab9132aa4ccb309f17e61c4dd1307f58cdf11313e5d8719371d232c1eca107d58c6845d8cf44d4906fa6e51c7891f292558975ec10f21c678f717e48ca10559231e2a394d26666c8798726ebd8bb0e92dc1bc5ac749375ec284b717621e49a2612123e56c5d9a60f123cbf8e95ec5990f17e37c51c8791f2b62b648c2c85b5eccd58cc3)))))))
(br 92
(k 5 11 0x5ecab8a38aa5bc668df1265ac7845087996b1ce2bc5519a50d630b71266e4ab96b232c6941)
(br 182
(k 6 14 0x6e4c38d713626613e3dca39131d22bdc1324e4a923444590f0d09895249790f2667041a13da704c4982a499a5045ac789e123218645c6f9e1232669414f58d)
(br 210
(k 7 15 0x16f39a0d43e95b2fe5cc22c7b8f12dc2425ade55ec07d116788995247cac62422c239c9b9411e22c2f28fa735771a228e4cca189a21e3449086887312e2bc9790f2425ac410718bb3245097319e2ac9b8b728e3e43b65ece0b7a324748a19472e250850ae6bb88985ba6e05930c891d22846496b064a2e2ec558b71d25acaba862d6324448f94cd8d33555)
(br 187
(k 8 19 0x778d32462dc5798f03a5db166bda8e3263bc7242cb3aa48d89471d2284a49ab3c258cb7973236cb8578a386f2845b8e19923a543334ee844c5993716cb58bd98926e50cc78b72d66692f0bd92f28665c778a116e66827cc3992308991a25ad2118f1a2878335a146c1be3245cc5cdb11de624c1524c786155ca0b1a0af2362dd433120fe37c8796b0b99a6154c48e721e9088c8d13c56312117e3c4286909de2dc688bb186504c48d35bc137335434cc754c68b599a3bcc48d755c51cad98f16e4dc9985b96b44c59ca395517e1849b8a4ab66181862dc7899a2fd216442665ac5b8f71f2668991865d8d15ed4d)
(br 177
(k 8 20 0x50839c8b9a633cb30f11ee554cb0fe3446f82322863447baaa5958d3043f9ae16b1be5c487966668a195511921e48c8b2b646c34c7b98932ca095e1d22bc970cd19612e2bc4ca425f82dd8d09944c6697619a2eca08cf25e2d662cb993715e47c5d86697331234c5d9372dd211832823446fa1e0918f74848f95b2e250aae618748f105f9d23c5171be22e37ca1099182524634cf1962fc5d83c4992cc6fa260bf4f4609a91e651c9785f8df16651c79a9228e4bdad1766182ecf1232b88d1097a42304ad8bb17e4baf61e248ca685bca119250c50d7b2322fc3065eca18b70f916e3a45988b0b25bc7198f2ae2bd8d3355545c0b24858916f34c4bcbb23225e2fd7b30c23261ae20c95244391715e24c739be5049b)
(k 7 20 0xb58a1aaa5ccb38c4943242534ad9411e29982327c9711e254d8d1371163dc608bb48456ccb9891a64d8d15bc2b65c49e9422eca18b893717e37c73936038c6199a6f4a3942909b12ca6356b55c176264b8aaa2ca5345faa62e29992f0c7a662ec6592f1e23dc6095327ab79670b2a426991b1671556345d96550c5249eab60c321e90857a9a4f45f91b1a64bd6b1210b2344b89652921fc5f8bb55c5c4a19491ce304a992f171292ab95b26d7b)))))))))))))
(br 178
(br 180
(k 7 15 0x33a6b4164488811c6248a189d9566242ac7513b25e2a98f2b2608778f30ab8e31f4c14847083289f9a22bac486895719248cb5b4a1552e69b9232c6bd9a32112ba67419c518f34bd8b05ccbb93f4dc656441e628c539a2a18553aa4854d)
(br 112
(k 5 11 0x1731e1574b69910a485558c5595704096325e194879d22ad995549e875)
(br 174
(k 7 15 0x292328194d3242649e130e624919a50d71d63a4c785acc49af246608f330c1245bc798a70ea1243acc493b6953713b1de3acad92322ec38125cf1963acf08f72fcb71171e6304c49a61b14dcc49232ac8785b8f717e3cc34cc133d3d)
(br 204
(k 8 23 0xb392f26e5bcab9d25b46f8a722e1a530d5909092321e74989029c5792f1d67490f30cf13c22a84ec46c778eb15643c90936c39171633ccb58d89af2e676458d3b6348f890b1e1e645d6f1b513b305370ef31e3cd2f1af5b416b25ec6ac6c484dd1719229c758df12233c608d1236a184f8a309b3cc8b93d14e33c3a4b68c12464dc9e986ab811b7b56d31a43d492864ecab8d116324655c276bd8b72d650dbd31a1865396d21e7482c8c327a3ac68b124bc11e3a4f33b20a73a4249863253715555)
(k 8 24 0x5b4b190f01e65b4e91a233c71ac64bd5552418731e5c4e958cb0a7a2da0c32dc8d8811be5f8550c31a23a50f1a663c30cc494d3225852354c33662cbd92330c8b98f2de0bf16e618f31be38c778eb31eaaa6e1c66e4f69630b798b2c661a6eac812125e29d492dede8892b6618524ac96f30cc109216725e44c518eb19646c8b1e656c8793712326e8b858d2326e538d896d5bcc78b397b3461623cd532b6b58329a2a69e212f794b594326e14d25e5acb19e643c8d87198f2d635c7b8f31be67858c6fa923447788b1e66198914d292704c489093e43c678aaaab1a1de5b4d295b2865bc9b8194bf1e647c6f8e31de1be30c79a6e0618df1842e8f71825f8f3090ac63bd372860c4524a18aa4ed8d554229920f322e3bd3d2b21b110263c79a7a304f131a5c4a1aae1373ca59cce9e24f53f)))))
(br 100
(br 176
(k 5 12 0xa31761b92c64d8d309b236578bb0df2fc518dc99d17653a423d2ae98d)
(br 180
(k 6 11 0x9985d942129630f31a650c99a42a68b59570619e50e4f69422c64dce696d7c4c10f29ed285710c3963484d894e1372ae4edd9332684cbaba0ef1d62bc7b87b8c35dd971211d59d)
(br 174
(k 8 19 0x7b921051a32844d09823a418248cceb62724304e49b1246b89a107f0ce98229c5b3bc1d2538c316e2bcd31b1695470b8b3a70432ada0ea7085d88b8a315b794c11d2038cc130646dc31ee3cc91af61d75ecad9c33bc182bd8a70ba699a134aa3bb21d21fc47c6f8a71943aac61993365b49998261cb19b13ac52473c749b15f460c679bf1ee67c5ddd3316bd8779a51a53763dcada8e5b8b89995b428c5acbd96d7fd671633323bcd896d63c31a3a5492e2685871b133a33a53b2e9d8d793b055dc35eccbae26c43a8bb8f317b525871872922ec3bd3b2bc7b9633320ea708579630fe56c4d95734d37)
(br 58
(k 6 11 0x9996611b3a47187f1be51831e4d91b534609632bc1244483bc8f8af2c63a5491472a630db95345ecd8b3a5389985915e46cbf)
(br 42
(k 8 20 0x16f23e3ac278a18e322e34c6784cc8fad630d491024ecc79661825d8591be0f34cccc92123656caf0758b72da3cd211ae304524b79d22f6384b7933694a3015e509d25f4b6a42164a4ae2077a3663c578e34847b81422cd7b26e908c69bd2b67b5331ae0eb1bc8faae69415cf73049f18f11b13b0c23984927c64caf1210bb16e3cd7b2e25bc2ec79aae8b8a688923e7b4d298d0d62ec5096f0ef17647cf3037c1d9823bd491025bcb6ab6124c31a116d2de31ec38af37a5c5213da999360a4aee54cac963186908e11ee37a7494e1662dc619970cf28e38d131d62d6ac8ac9912f6e48e59591c31e65b5c98159d)
(k 7 18 0x6f9171e635c318b89211472766358f2b646c0e6909992b6418eb1ae33c9f06b8e927cb70731825ac8d86119e1243f86084d96b276c68d72b69995e00c260936285333bc38cd31ee3acbb1572365c4124758b715e74846c2bc309e6a48eb092c69860c30923ac7306119c6f87f09b1822243f8bb2bcbf03042f9121863589f0febd9431c635c188eb1be5181847b9ad03f91f34cc38bf15e58d21534a7))))))
(br 204
(br 42
(k 7 16 0x4847595916e55c8b8758f32ba5b4ec9ed51c142ae8c34ec166698ef1d62dd4325e0d325e799191be43c71a9221e4bc718f93da50cd10cf123102149344b48d3574f30688627c94325e4f4758e362458cb685187f14e1de50a464bc878f93a4184524a994725e5a58938430c7c8d122e2bc6f8e30a129222c4ec4594e31ebd8f93a44f4e795d1f226c698af1c637c70b1227d37)
(k 8 19 0x2d2284574df1a228c878688a31f248d570f316e345631492c628e43d7f2423e4a192f1b91f2be858c909e630d235b4c10c315e204508d11871863445f8f937c344578a12f6798ae90f26e5a49797f6344dc918a155c21cab8f31be3e4a192f5b41022dcf31a2b1b120bf2d643cdc8a12329d917079a762444fa8e50c408799a237cd708f0e6224558af10271850c779231f2ab8a38af31e3cd7b16e43c16e6948798f34c2bc87b1250c1426190f5ec6f8f958ce90d702bd6330c879d2ac86897b2865ac4f80c450aba5a4ab0449b1196575891d228eab96305f8ce47ca730ceb048d636242e85388795e1754913e55ce1))
(br 103
(k 8 24 0x7b828e224df13e3dca11ae28cc11762dc7c83e9e63842844795716e77848c69982ae81a6b48ac969304a130c1021647cad20fe5a4bd8bb11648c8785d92334c57aba1ae3e4718e155c43c578b71f2b1b121ee3e435cbb1c237c5a4c30591be6988316e4883625dc618615749092f2d255cef1a645cbf0a328e22c708ae93b1be15e22c5938c5f9560bb91b276c4922384449631c63e46f8af29c13b29a5f9de34c5cca194e384558df5841711e62bcd316e28d21089182ae83e4978e15344bd9d5a4484b48e11f235caea1e0d327635c718ef1c2634a155c1c6878f327c4847c8e11641a665cb190f1c22042caba6347cb120d71c627daf2ae38469ac213b22c618af0579a64ec2e8b7246448e129c55)
(br 85
(k 8 19 0xe116e3ac18c6898614328e2dcb79823dc708608f75a43f9e60df304618f72ba1bea3a3e0e12423e46b09238c3dca70e61be3cc708312423e4918c22049b0df0fa3444d85d1c63845903444d93317e27cf318632c6f982385611692e23dc284c78835743f8bb1c6578798484d698f2ba798b73ac618bb0f92fc1c2624619d63dcae96d17e8f8909be1c25745b94e38c8b0b69e63dc6f9591c238c5753d0ac8c12c238cd118637d3703e4e15a4909172ba38ca70718df1f25cd5d52429c708e322c29cbd9472b238c38c478df5a54334c2dd1b17723e29c1a623c4593725e11e1fcb096950cd13cc484659be1210fe68a923e43acbd8df16423e17cb685911668a4638c28c19c8d8a361c9984f9232fe46c8b08b18623d6f11b34a34d733a475)
(br 121
(br 104
(k 5 12 0x11728e5bcc595325e3ac9b98222c26e5f92f1169d86096127623c2cc4488f2ae6247087f4dc55)
(br 180
(k 7 14 0x2424ec485672ae9996b2c6286698619212d645c698f92fc35c5d88b97e34d8f0d32863b23e4a6989166b58bbb621f2ceaf61de5dc709a50c12da45cce8812fc69aba26645c7c8778d354c3ac478f71c261d5d1762b64ec3a8eb2a65f8b30bf1a62cdb31871a627c7b8e163d370ef11724650d771893ad71)
(k 8 18 0xbd96f25e50c9baee1d255c448bb17e3562fcbb9732a630c6991f22ea492f286b68999171a64bc458eb069a2ebbb0e0c15b45085b4c13bc5d8e10e928e4f4d313b2da3ac524208a315e16e2bd3322e0d4752fc3bc608811c21d45f8e92cc3a4778e11ee34d3706099b30e9b8d31c20e10c5a558417f146524c115e6b8e12ae2ec4f4d30508e91d62dc871025f8bd93b2ae3dc5f9661d65fcc38f71c29b826e6941dc390c4651a6525b16255d06b1a62bc778608d3574708be9571a63a4448e1524b089d9422ee2dc5089d9370920e45dc759423a55d6242c22c277982384749171162da55dc129a177524b09a62929b83847c9490c5891558d027865634ab92117616f28445caf11f63c6588f06ba2e5746f16e698618611820fe4ec6095e2ec5b8752fc3a4478e12f6624484748c12ae3a8bf1865987082cd231865f4a14dd63)))
(br 112
(k 6 15 0x2b2704d68d10c48d13c2309611422a848cc785529a204b30ca2bca385d1610badc82e942675690449b12c661c7b8925a4458489692c654c9bac20c24dd9d0694e0892f09a12d21892a6705e1674b09491555d)
(br 117
(k 7 16 0x1690cb1125b52113e1461544f49d91923e4cc9bb862fcadb0e0bf4849d95b23e1642855328e45957119142b185f94723e2fa51d7f0f629c2856313317e4faba14d15470cab9823122dc5d94d1822cd632b651d7b08b2c255c3d96d1d229c304348d11d571)
(br 113
(k 0 0 0x0)
(br 119
(k 7 14 0x74959524688b5aae5843454d0d12e23056913725e4ecce85a53325e51c284749495dc9d8bb93b5edc30e92da4bc9d8d122c4dd572b62a826c698a748c2387311e3a86957f26e4ec5785246134229ce906121e29cd282fba237c9b8608af1361647562413e9d8cb5855d)
(k 8 18 0x29234d5d2865a4998b49b91a632848c4593724234c5514e1361ec3f8af1a65ac2a8752b68b9d205189b1022845f5bc5792f12f15e4588f0459571421ad490d32d65f4a3aba3284587703397e51c9b1a623c7516b28e2665acaf2fe1555b14d06b196e18750328bf3126c54935ac68684319121ac398cb102112204bf5740812846e4bf18232ad22c634c224af19d1822056956c0b6154a106a1d45791624456cae93b2c2624748449210ea578329210ea459466f8d130c5fc458f708b1365f84dc8995925e5acc36348792128614925e51c9b8c1116619431d42d243c9b9822ba634c395913b0c228c8b16956c5653721e619be1332325a44ccc794d16e5a58d2ae50cf92366b8998ad98628c6b8b726e43c3dd232bc9f))))))))))))
(br 144
(br 92
(k 8 15 0x1cf316ac95701a8655659b17656cb181aabe9b857c674abb162dec398f32e1162ac4d8931eecdab256cbd8ce9611be26c8d91f1a61ce3dcafa2618f6755951da505599b37a6342ccd32feac8acac607d564ad96e3cc16ece9bd2fe58ccdaeeb28a98e3306584a18e713256c6f96f18d0b26c44787d28654c7190f1ce37de50c598d21e618618991875a4a1baab186f91722609319a5acadb3a6b46f42a9691325ac91ac66a8369632da3ac7497d2d25e86a9872d26c5915953d)
(br 117
(k 8 24 0x1771771543a859875176a195f13326e1bca38752ee6c4c31e6037d3327c3a8c33246590f5b44f4478bb1e62fc9baf6344518649a527a3cc1c62ec518b30ea6491f2a62fc79aee44cb6aba13717e4d88f12228c44d5d0ef2ec8796e60819c9f09f0e92dcad98f17a13e609534cc6f8a32ba16e70cad9331a22cc2fc488a30b25dc7523e61828d6d17b286c589f3cd8709b9366c4a18d158c2fc8b0aca6e60cb594d23e4cca394e1375745097328e0d1574bd9432e627c979471d45ecb68a7266164c32ac192b78bb1a21e631658cc789b0bf29d554dcb584f4c496b62cb189b14ea995d2b244c8faca668e7)
(br 87
(br 161
(k 8 21 0x11b0f63bd5b17633c1870eabe96b28e798df1de2dcd303bd5b324978bb4dc4cc3e8df19ec788b17a0e92da798df19e5643a95619e22c979171123a45e94e38ccd1ce0fa6a4668b496f3ca6a56b1132de6a5331330e71ee3cc8bad226cc90cf1c622cacb0e039c9b1565adc3116b49be2b244cee86f8e71de3dca39711c47988b1775bcad85ad59116cb8bd99d116cc835a3bc4b8e72b6b48cf56489b0e187116ac8e91eeb98564718525cc4b8f723622d6305eded5643c8832de2b244c5bc798b7126cf89726c11cb09132de4785ed591165bc8986f2e663417c71997182cc94258d8f09b0b32f639c67ab244c44c8f18d19f44ccc88d8ef1ce23667ab25088b9592d622c7bac6c5aaa0df1ce625134f4d5)
(br 172
(k 8 22 0xc78f71c66ec5e97318f30626cad839c71b1a1e44d95b2dd9d2c2999630b58b715656c4d9ad4cc8fb0e26626cd996312e22c738c34bc5ed470c389b4cc25e3c487b1a5a4d09c13165cc39ce35ec2de3bc5cd7b2ee5853312f30e6196e58cad8c39a646c8f8b49772c2a3a9a17331e61cc696b2ee47da5123594bf98b0719335dca396f1ee1f42dca3b4e5fd3757428ebd91f1a617b33a0da575672b6a3ad261cb28458d30ab1ce51d5d2c25fd3737c51c8d8bb8bf30c106508a713634c4789998713e3a8ab37c7192f0ae91f524a3833ab4a8e5acc39be18334a136648bf30e778e34ccd50b19235548b8f12c2b282dca3b4e5fc61cad8d32fe4bc5e8ab16e45d554dccd)
(br 153
(k 6 13 0x618cb1066f94715616e32c1d4649e6634304304c92b64d8648ab37c29c449d24bd6d1f238c2dca6826e488cd554739872b61ce30c794b99422ccb59a91962ed7b0b7a6e2fc6495b30e4da263bcd5)
(br 155
(k 7 17 0x5d9a158cbb8e73557b0508bb30cb7147147334b99c63bc22e3a455973334d3038ccd26c4f47b8ef2ad870354a39835dccd1166f81832accd8931762fc3788b16f30e45c6f8f717624cc49366aa26488b19171be2c6226ce8bb9cd1d2d2973575a90918e7226246698ef116aab161aa624be8554c39d26247183bccd89b1be1f4be8e31b122e48cc38c19871f4cd8619a638d9d555773355b)
(br 151
(k 4 9 0xcb17b0b72c65b4b4aca38c2fca3aaa668e7)
(br 94
(k 5 6 0xd319ab19a512319e45d5b11318623c4d8718c31a52de8991755547)
(k 8 20 0xc69653324f42d6664b097121ede9d52e6a38699a9624574b08e72e658c8b8e915622caa8284618831d2489a622e4d89e9632e63e96f14730e45c7884598730c478bf0b726d5b31a89860cb597f2aaae97d2de0fe2ec678df13638c5f90f14733667d552ca61d5b0779aa194618bd9892d648c8bab60799865847b0df1de3cc9b23638c574c78f31945385991b1e20de3c4a49915ec584aaade37cb9855ad22362ccb99c626cd551d77060aaa30e45d5b23eb6830c8ba26c5834c78a461552e64f4b596134c29c748c33326a4d0af616548c749b32e629cb591f21ec489e9555b5491c635a7345a4c8baaa3ac615b2c6588cf2ee3a48f8534ce96148d3d1823244517b1a651c5b8448c10c946c538ab1c61660de5ccc91e26a8112594b31ec558f113629c8b98912361c71a92bb86255b2c23e48f8e35b4c584d8b2989354b588b1e238d631d4cd)))))))
(br 77
(br 100
(br 106
(k 7 19 0x61839334c68c693262cde8ac9994cc7996306199a339821e40c322e5a4a1362668b75342b258c918b70d319cc11592c63a4788d330d5d15911b1a637cb191751c9782dcc14cc2dd430df0b317e34c73aaa898e60ce9cd34a5649baba668d31beb288f89f0f219c798bf1a657c7397616613497)
(k 8 23 0x30c6f95d2ee4bcb499114711723e3cd7b2460df51ca486fb1a38c48ca49a134a5f4c68aa60816ebda6e3a4a6b0e13717630cc130eaf92f18f17e51ca494d14d1c6d5aa626e5f4d2837ca499733638c9baba45caf8aa0de6998756c1be47d7b2de2dd1b0a306f91f5eccf96945cc38b31e62dc5da8603593e6f8c30ae1d45e8b317628634ca717e2dd1306529a34c718ef0c14cc67c3a9cb50c97ada033982674798d317e28c5d8bd4dc7194314e684a985e8d35748d83cd4329a1943a8d32bab6b160b61d41d4df11b16e3bca392317e2ec6986f8d330648d4d29c618194c14cc5ec718ef1871d4dc9ad0cab0ab21c611738c6994e2dc5fac6aa845))
(br 88
(k 5 12 0x1a638c78ada58c5dc978f33725a4b18e31e214e5ba9a66959)
(br 80
(k 8 17 0x1a60de4ccf31be0ac8e90c63cc891631e6358a6902618bd1c62a99a06fa8e3cc7886f1dec78558d348c0d6ae94d2fc998699912463bcc30e70489872f45fb1e1ee5b8c11371ce182c786096e2a857c8d94d15c55499b1e34ca18c36346f86f8bf28e524a6838d3717e609268985b8f71321f4378ae99a19a3dc7988b30c78ac619a0ce998d283915318716e095933764bc278bf2441649999a618aa8d498b2b66f9332c65fd4d1cd33a0f72ded29631a69b97f574186609322925fc28e54cdf554a695b14d4cc534788f750c8b564d5)
(br 76
(k 6 11 0x7c8c31d239c1ac3a8bb06997b2be3591f18d17aaa86f98d1163dc78a9a2ed590f71a60f72f58f0ab16639d4715d0f12cc6096526e2864ccb29561ee5fab233a554bb44cd5)
(br 172
(k 7 11 0x137266534778a71a61d446c2a8811a65e8b75543bc4dc7797b2a6aa8d2965069b3a58d371375fc3347397f62d5d11f0c10f256c388bf5541472ac91534df1bb1de5dc5757b1bb6642f6aab0e31e5dd5b15729a17e5a47895d5ed8b4cc2aa6f8e750cd5)
(br 177
(k 7 20 0xf11ce618b694d574608f70d52da39c8992e0d53467b91319a39c911c651ca1822ca3866af66a8e71f430ca391f32c4bc56ccb9a339a5749e87d0ae5bc9791f5948781e2488c130c8b94326e25cd51ce38cb70788d5334a38970669aa25cc30d3097354a68755743e8f71ce19a488e32cc0f35545b99a09335434cbe8f91c666aba0f723e3ccd530c739760879d238c61cc790f1f250c978e3554cd1e639ca7)
(br 197
(k 6 13 0xf3304408c39a62f4538e59b11763cc8da861e65bc6a8f125ea68778d32caae9330624409861d48797d0bd34c718df4f41d22ac6fa663e4a18e30f334d555b4cd)
(br 212
(k 5 10 0x3e8e92665345344cd4314d0aa3348f1be1823c45d8d329a334a39663a513)
(k 8 21 0x34c538459763bc5e8a396d102718698a71c63bc6faca6681f4ea86551ca99492be47c1ac5d87792f38d5512317e2ec0d348d491d247d5d29a2dc8d837cc11562f5472664886686909f0d31ee2fc571be488c30c31ce37c334b31a63585b9b317e5d8598c316e2fc558e70b73c43dc7c97649a266a8aa8df1822283bc5bc879872ee44c2ba44c879d2b28d52dc7199a0e3196608691025e8971be0df1962f42b8e312325e4dc898df0d647c2b8e3594cd28c738554cd0d269815530c8919638ccd1be3cc7394e06f98723638ca68d35546a834d5525eb699a0ae22e51c8b1ce898b68df1aa9996607393e58439de51be34cd524455061c378df724dcafa6c45dcab97d27a6c5650e91c62dc14d30cef1e244c718e936237d652246a85949e99a28e43c718f916e44c8912e0d26997a1e42fc6f82cd231be1bc1d23ccb48df3423e56d2265f8458f32dccd02cd892c28996d17e39cbd24475)))))))))
(br 72
(br 94
(k 7 21 0x4bd9d1691f40fa2dca113e3dc718d11a63791f0104c9ad644ce31a2aa8c69553aa0d49865089716eb1a7a27a5dc8f8d12fc27c668d1584d52da0879c69e8334689c63c53717e56444cb35940fe668f71824f4b184f4d52846886696e14634d612da2fc598ea091b3a5a4b087baaa6aa6627a5dc8f95919d26651c8f9cd694b19652da15627c3784f98b2c6284d4a7a2c61fcd09590b334ccd2da71aba08b2844c8d11562fce7)
(br 102
(br 34
(k 5 11 0x918f11d25dcc6a926442fcb39992c63a53d1821e237c58d3d1823a959)
(k 8 20 0x19e584ab05594233c5d96516e38c9f08b2fc236304ae87899951c19e37cab1de1bd8f24631a624cca925087493320c5d8b7069aaa2ec9997e33246c69acabb84dda52364cc4ccc387b106aa82e8ef28657cbd87d37c7885fb3238c674998b70a150c5f9562aa574918bb1e21e22ed5f0ab50c2ad9d1553bc5b8c106591b554bf27c1de3c46f93e30469acaac8a386f2ca1165f8bb16e9e8798f11c66243eac61761f4379130cb1f23a444cbf1be38c9f03e8b72da798cf04338c63cb69be5587498d2462dccc8d12c22ee778678cb1c637d6528c106678bb16e344354bf0cf2acb0ab219e2fc5dac60b72461beb29631e2678f929c44c7896307d1e6a69372c4651a11be34c37cb31a21661ec519de2363bcae8d11a62ac378798ab166304ae87d27c519591e237d651591a646c8993d2c66a8e30718fa5888b8ef1be38c30d6529c75))
(k 8 20 0x4cc8d96e2645cc688f126650c196ce97f2665bcafab25941f54927a1a657ca1ac255833ca493d2c255b1a1764988787d3a43dc6f099937132344f72fc15d22cbd8d32fc679be0e312643c7b9332ec678e71822ac3dc8b97b1765f8e928637c9f0439422ac51c999371565945b8d13dc634a993337c5d85084f4c697e4dcf71be4f829a5755f2846892629a34ce909b866474aaa5253d3525347895d3125089958c2dcbd89989b97e34433a6948f9ad0de13caf9426faaa0fa17b284df5745d8d29e533237c8f8309ee2e6594cb17e4fab21422acbd96b19662c9985b89f0fa32c2ac1a4a12f664c688b70c116eb58cb635553bcc3)))
(br 97
(br 177
(k 6 18 0x154ac9551162d643cc3955312574c11e2508b735417e47c4597b051d3d23e359d21714f4f10fa6a8453126696d0aa9a91966694e1823dcb10d52ec0b2abe7892f23e17e3c49e8e92dc5d9aa4b8e7)
(br 94
(k 6 13 0x44c6c42aabeaa9892b234c19c17e4ccb091689878ab2142608bb12e6a82ccbd8bb3553d0aa8811e2748d11a6b68e7)
(br 106
(k 8 19 0xf62ac5eccca8e17e5ec3e8ef1563324fad659410e1eccc942ad8b72362ec0c10fa339422dc3c4878cb17e4dc9f0b724c51cb086d0f23dc609560de34cb28b70c117e5945b926458bb44c2ba5a48f94223c62c28ece8af94923e324a39776955d55c3d82dece95f55435256d9d15d5a49bb4ac1860c6997723eaa9e55c41ad5c4b5987554979a9292bd96108f94d2364cd772de306b595332e0bf3466a4aea92bd92f63448cae85b8bb18717e344ddaaa9b92f59439e668a48cd2bec68669475ec3cb32ac87886989651c5ec6f13e2d62fc931762dd3d)
(k 8 20 0x2be46c8722609b9135ecb58cb56c23c659de3cc9f15b19e6845b86598246ca333211e27c65ac219928ead8b32c229a46cb087b1966fab22c23a49b8f322c3ccd115911b5dc799a60f630e4ccb59c325e664e91965388d86b1161473a5171170fa518304e92b21f4ab0f62ee61c5b88b184648d316d3442da8d8b6ad61ec998ab0610f67794e3a8458cb1a22fc5349e91b1be0ea154649231deb785bc879a530e68cc6a925c4b08f325ebd8f10bf0f0a46bd8f31be34d5b19918234d575b4304c68d30c117e34d3723625ea6aee0b5aaeb68a68d32ae46c78aee5383bc5f8b337c698ab56565))))
(br 102
(br 83
(k 7 24 0x1be3bca199245c5e8f915627a5f8b98872b244ce30b69132d263c0ae3bccf5ec9b9231d21d2a98b6aba648bf1f22ac5d8cb16e698a48cb25e56432b322861922ec688f91d24dc9e8cb34ccc9230ab1a22ecb591b5b47792f266c585e8bf0892a64f45513e19e5592f16ec382a8a11a2458459372a65745d91b1b935a1a62a9d232d630df0c90ca2ad4919e0e32d6b19770c94bd4d10f2c64dc898e31632c46f8ef4f565)
(br 88
(k 4 6 0x1a234c6f8c925e2c63c53d)
(br 177
(k 5 10 0x2be0fa5acc693d7940bf34caf92f22c47c6995f17b2fc4784797633d1715f57555)
(br 85
(k 8 20 0xe929a46c3e8e32661c6b08918bf0df292508e90df292ae8a1a9a46c5b86f94d1e234d47266bb825e5ad5529a61c4f9e64cc6f8f915d28e6781be5ac97aaa4ccc13325f86893d1beb691317b0435b4a19331a27185b8e319e48c698bf1be3e48991632834ce91e20b728619c6992f0fe1ec34c3f9235b5551e26893303cc69acab69161663c47d0c113e23ca38899aa718df1d4554a1850c665490be5086937c998348508b25845f9165943542c8b717e3a859517266286458d11955906518256445)
(br 105
(k 6 12 0xce8cb8bba9254cb99373163245dc9b9731e662c64b4aae93d1232ee44c44c7b08b10e3045f99e3245d8bd1e6aa845)
(br 80
(k 7 16 0xef2be37c8796917ebb923050d87236ce8ce92f0cad2ab239e5dc79832abe14757c61c8daee23eacb4aae8eaa7a19911e678d51be13337c9f0fa32c2260fe4bc478cf50c659c65e8236778df19e45d770918cf22e44c6f8ae32c226609aae196616b266354e30bb94632c4f9820679171be2b8d570cb362c48c899160e93545e97e2ec19c678bf3cd55)
(k 8 21 0x30e46c778f919e1e633c25e719923e487ada1c6898719992363bc6797632c2dc8d8cf22e3e41e645c9b8cf1f26094d25ebb9132fc2da23c598553cca18bd1c64bc6591b19ec58648d121e3bd591be1e633c5f95922638c6f8cb22c3c45d8cb17e304524182584f31c653478aee44cd12ba3246f877ab2b283063a54d5dc0f923648c8b8ae598bd19e3cc89816c59a864bcadadaaa86654912f5348d85e92f22e3c56d226b2856d5d1e645c8996e0f11e63e97622e44cbf0df1aa6581be44c448f9554c11e299837d650bf44c8b0b318237c3043299e2f4458cb16e0ce2dc6f85998222c659aa29226eaaaca19e664bf5649f)))))))
(k 7 18 0x73a2e5ad6d3523c41f439c438bf21e4dca38f11165955906094d0de12c5b87b0c24788d8b707f1ec6786f1e2598cb0a38e731a5991615b2a653499ab232cbf2842f4788749550fa599260e31965947d05f916595592ac46c564c11e24f85f89908b9331f45f93e50c598932ecd5))))))))
(br 120
(br 106
(br 77
(br 153
(k 7 16 0x1560bb31eb6b0e30e17c498ab4fcad8d08f227e2ec2f4cd2b63bd5912e1e648c4bc8998654c5fc89ab645824663d3b33eab95322619a44c44da556ca49370f7176665770c127e226d2ade153276608971222ec648e95ec2da6a4a4b4abf8b68d716e32c24cb309fada4dcbb0b72aca997b5655d)
(br 72
(k 8 20 0x3621541297a2dd691491e5634deac60d8ad25e94955c16ed99230508de68d632b229297a9a1371a6ac97719a44cb18a69372c61d44b82b8de5b82da3389b94d2264f89730c9f8e716e5e8cb0cd09f30c2f89316e55846c3886b27cb191312e35c1875ecb693e39c6b8fa5d91f0bb0ea1bc7495eae8979130b763c3a55b0898e92da5b8a69371a691aba8b85e8af06baba4f426e2dc3b8d715e39c91abaac91325e50cbb05b8bd142ae8ae3dc09bab24f98650c698ef0de58c6b8d64581295b0f247c7489794d1a61bc7396309f23e5d8ab1aca19320b7524794919bd33215e57ca99ae50cce8af89f2a6276c7b1627635d572de9e8ab95d2922dd131494bd41)
(br 54
(k 7 15 0x13222c6998b23e0491ae3286f2da0d6966305492a62b69d9123523c99a1ae4ec44c8b1d223e59b1e05931635cbd9860b2458e923e264bf8b68bb2cd590ac85f0de23c8f93f2ca608e924c27646cb795322e4fc2b941126b691f1325580e96d1265054d)
(br 171
(k 8 20 0x2c65244498615ca105e98663c11f1e6da8d615c30c699261a68989909329234c6b8ceae9820711a6ae8e632404930d5d1323c9410d70c92824f824675cd099a44c48d4d27a4f8d730c4c8738d72f60a6b164f8d730c35c99286ac83713f2828f86185b4bd95b5753b23cbb03c94d30c2ecb797724617615d5908f2dec5997159316c18478791763bc9329a47c18247d591d24f489a9202185b6947d0de9f8d35741a639d5d1cc35c69a8259844cc48a1524c8866913575171590c618659821c35ab25043797a45c97)
(br 189
(k 8 17 0x8d82ec5795b5749794344c2bad4826e3795322eae99a30d6305258d2ca62cc485d2262dc748c95753b3ca27a4ecb1823cd0ac62be186624cdac644d4904f91330413c791a69b82f4c1a463245ba76ae834d5d2368b82ecad9864b8b60c916ca986909baba45ca995b334a1ad20c32d258cbf9172de47cad9531172bc899a15756d057aba534ad92f18634c574c394d2cc748342618af2de63ca9a7a5340b65953d26463c7d34a56d8b02da7a4bde523e50d59)
(k 8 24 0xbb68ca6ac613b5dcb78af9d54f458c748d28fa27a37ada0ea9a157d3d62c8994d0bb9762cc5b9591a662d3716d2b23169b84dd5f32e44c8d8ef4f57f2a60de34d1f5741371925fceb8b7524cd2262ee4dd4d25e8b9430b69765948da8229a45c0fa1a4b2abe5fc8b95326e47d5d25c1235bc7b8b71d223635c8993b2da35aba45c1f54122c3bc54c8b8d229a26e17ccbaba45c9f96319254ccd19726e54c1a661c8d99b34aae9e515f2ee499972c627646d992a64bcc3564564899630b62764fd5d22ead9432820be0d69af346774e098f356324c4a76ae9410e09413426255d634794d98cd66d5f27e29a5757f09eabaad8a0aa628244ca993f58ca18ae8bd226505175b569))))))
(br 80
(br 72
(k 8 22 0x678e710e2d25ec9f16e5e94914906a17a3e86163426622cbd2924fcab05ec668cb1ae22d676d4d29cd2b66249986997b24646c46cb7524c5849a7e31a6956305d28e27cac9772b658d371d10c39373065a4c317a218f30af98613e44cb72f6d2a7604a69434ace8b213e21c458863cc8f956ae807d534b4b1a4fd6b0aa2d26a41bccb8f3684e8aba52427c559a929ac39bd16937a34ce69972921a66a4bd8bd96f2be2ac458d328e89abaea812622c9b8d325ec6ab2137634a3ac66f5e54f452444c438c68f31a69e9370679865a53b11648d5d22e794af)
(br 87
(k 6 22 0x154da9491495ac31aa4a9a1232d6684b8af634cb48ef0a4a8eea98934a6746957f2e662c89844cc18e9694b4ab64fc3345b8b1ab656445a6e27a3cc5245657b16ed2a76ae9e5)
(br 69
(k 7 18 0x13f0b49864fdd50af85b21eb4bca0a39732d64dc979a52de619431a644ccf9332f54d1d534a10f28e46ccf8c591b29a51dd52e6af99734a6182cd3729a43c6993344c56cb58cf13d6d4799674ec6d4c693b34a5ccd75742feac98927a6649d84ed8d26631a6b9872feaea9207a154f2844c698e72f4a4a9a34a43d5d13d25e4dca19492461744f56933563)
(k 8 22 0x1bcc38f3292cc82d25ac691712d2668d330c4cb1a062155bd0c10e643c2643994961dd50c6ab231aa490f18d29256d710668d36356309309e565bd1232be2cbca1fc18458c8997722e1635a4611aeaf8619de6242b258c7d1cc3f86684c9632f4d35340c310e3bc5b8d72262ee44d976d4c4ace694e6860ab64cc2ae5ec8785f2d22dc6f17b7541bcb89a936a89a7a1a647cd2a7e17b44c5b9594dc11b2aeaf95b34a47ca993331234c9f9824dc3f9262b26949b8668c155c3f815ccd2b259856ca3aeec48d72662dc7646095934a6d4ccb520fe2b267c1697f30469af6a4815cc788659c7996913331a4dcc795b694524cc9829d86991b29244c9b93b29a1824ec3eaf62f647cb58cb43c5fca6839af643da558d5d))))
(br 87
(br 72
(k 6 13 0x794b293d31618b33a4fd5d56416558d4117723e1a51648f8712c6b6aba1993725dc8fb3e6c44f48b95d2dec6959524d707714908e24c7b90674844c5356d59c979232b6618bd)
(k 8 18 0xa0ad21fc5a49f9ad2e2ac96b0b592f286b49e50ac96b2cc4c8e9196b1b1a022c2487f22643c692822643896618f2864fc5923c2c622eb48d21c4d2ada5ea9a22627a748154b48690e26996611334a2c8f323c2b69d9671f427e669a936a4f4d70e9116b186254727a634334684bb86131a648598e91ae37a1e3043349e8b311e32ca08c910e196ad9135a41fc5d96327624d3f5b419a21d0f1ee6351f19727647cb593f2c6694a68a397134a5bcc691f27e5347f1a532eb48b691f34abb97318d0de5dc698bb4dd595744fc3c88b86f0b25fc5b54d325490c398d29217a524ad9871d2a698628e47c89833c218bb3346943e94d5648f94922628e324b39592269d96621e47c8f15923e51cb69bd3a55d0c926e564c59130f34ec9e8a4ada0de44cb31fc2daae874a7a276c699d1ee56416623ca694757487ace44c6592f14747ca1ad645d7b))
(br 79
(br 172
(k 7 18 0x8d88d9560ab5347d1922dc27e4bc998792ca6691362ccb0c393b27e276afaba2ba634af95b5343f9ae0830ee62c9daba6084fccb1ae5cd1f02191f3048f0266c591f244cd2ec164c394d07d0c251c9e8d2a925fcb99131492e68f9371132ed5d14d4cc6643e97b23e2925cc9994d6956b0d74fc3045d9320d48cd30c8f8d727eae913594b3)
(br 72
(k 5 11 0x2ae2be5b53d25e33299889848d4d3323ea9251c5b83e8b74fc8f81dce92261fc3a49fa9a4f4d7)
(k 8 24 0x16d1ad2eea493b0fa43cb998b2264dc3f93327e08f16647c6b8f21fc9f8f72dc3cc9993f2ac5e835a60d4933e4fd6d3164dc2cd3b16d20c10c798ab4cc47c8f08f0390e2124af9ae2ac9b9ee05a104c68cd0c214926e6191713259a266081e48d93f1f46493326e44cbb0998c306197b2fe2da67da52caa493321e62c9f8f26699623632c2d87f27e19646c32cad8651ee46d772da5b8308c32263ccab17a06112cbb8c92263dc4c8c32ed4d0f32d62f4f2843c79039966608d71e62ecc303598b2d66acc18490fe4fc792d21ae5b8bd02495f5749f90f30418643c791ee5a5131bc0e22ec6196b5b58706099a1643e8bb0b69821c4ab85dbaaae86696d5ac3fb1a0de6f42c98d1ae4c9414f417f51c9b95b1494f49d8675749f90f11b27e4ed570fa2f4e90b32b63dc324d717632c35c978c91de9d92e0cd0aa1f4d7057cc6aba8996932c8b)))
(br 75
(k 6 13 0xb7196878d125e25e2a8f306954726660c59d632cc6f0879663a4ad81c4ce965126598deac86891e08dac63a432cc394311643c99ab2378bb35c1e61bc7d0ee4ec748d72442cd1f)
(br 73
(k 6 15 0x524ab98646cc16343f8226688550f23a49f916a682d8ef2ca4fc878bb16921e2ed130f223e60cbb96d1deab87f11f0d275444da52ca3bd591d2ae8d283f96e3a44fd4d1de99839c458b31824f45da264fcab)
(br 71
(k 5 11 0x4bc50cd71660cf266598c11a607986d3347918219cc30d32b25a5131a22ecab)
(br 85
(k 8 21 0x1221865ad6d0cd0fe5ac488b23cc9f88b8d116e50430c6585f2ce50c878e91de3456b0b71a23a49130e2de16e50ccd18699822c688674cc778c362c1ee3e83b9863452306132220cc48b70ee9fa9a0668d35b42da2c98d2cab393d27e658779061475b4a69730cd2822821f459352b398b26605922c77a763044ed3f2cc13f1fc61ada7981fc488ef27e34ccb1d22dc4589d822c618f26793f18259a92116304618bb3455d0590658bb1d23e88b13345c878af88d91753487aee4eccd0d10cd1d2ae93d116488748d312229a65cc893d2e6139864386190f27e2642cc590b6ace5cc1e45dca392234ccb0ef3a40f22c9772cc3a44ec9993f2ccbd8748faa4aba1432f6634d11d219a1e48796661ca487b8cd18650d330b39663a4e68ef2fe62d5d05930e6453f5355909f96645cb99533163a51f)
(k 6 14 0x2664dca08ae87925eb58c922618d2ba34c912ee44cbd89d8b295d35c6591358c3c92f23eac82ed130d710e176aba7a2ba1ae5d87950f27e4cc8b05da7a4fd655643bce915734c574792cc99)))))))))
(br 102
(br 166
(k 8 25 0x524154678bd1d6ce98922616ec582f4558b34c42f659cbf9875749f96f06558cad96e5dd170c58ca1d248c2ab3a624c30650cf75c4c459a464596d16d1143bc74957166d988b8eb1311946c4798ab1622cc229a51375758963c624898c317b2c65fcbba2e2264dc8b28662d8d0bb88998331a5fc9b1c62cd3727e58ca1ad21e628c578b127e5a456cab91b2ee4fde52da15445cd898735a4c4c36442623ac87ac66748998b2da6442f4ea9135a45a4d2aae9e89e9912d24fc588ae95b1e620c6588f21e5786596930c32cab1692f6524ae9666356b0ef15622e5a49f95d2ee50cc6ad607a4f40e8652da50c9f8572dc1a64c51763c2bc378c318f11e5b97725e50c5745533c28c0e8b58c8b1e3298b2865b4c929c2da22e30ca7194d1)
(k 7 18 0x1311313bc6597d16e56417a5645b9863cc6b8eb06ba763ac1a55927c578378f328d5d0f31622bd6b156186598619571163ac878af0f32921fc9f9992e21d48793e18635c419220f30ea244c328c3ac5790f2cc559d206533a608891d22483a848c97875122619d2194a70598f314445))
(k 6 15 0x30ccbaba4c9691d6534ea9990e30b23a8650c32466b4bd93f31eb6833c268e31964fc990ea6655902493620c7186188b33c578eb0c313621ccb2da1c62c475ad61ce3ac61966608e9)))
(br 96
(br 34
(k 0 0 0x0)
(br 178
(br 94
(k 8 16 0x1672ae08f1c4558d13dc9794322e31e5ec8ba6e1ad28645cc79375dc45c9b5a41169d98f2860ab4ed9908b1d645cc7ad23242444d861aee186759614dc15e38d6b1a223e559171d4cd0e91a63547b8ef0d52aaab8718d326e8b8738d509112f564988e71ee6183dcd32aa4656b15b1ce5aceb5a4b08994f435c718718d727658ccf1cd0ca988b186bab2698e91a339c758778d716334c7382b25a4498e326cc4a762b2244af1865dd3713b1c635c73ab647c47d673555d)
(br 102
(k 8 19 0x3dc798d293b2fa46c678d537c9f917524262618d731e564678b10920f330c892e2b48c78cf22e1865bc5ec878cf22eb18f35242d659ca18724bc31e4bdb139abe8678c32464486ab5a56419e58c879be1aa3bcc31e6a4b1a1172b24bca198f1be2b29e8ca15464824861912b5ad227a50c698eaaa8578ab13e0ef5ec6998934a5fce686d2cc59c1f57b16655d3b2a62c62ccbd8b1b526d4b391f31655d5f07d27e54cceae65a41e62fd3b2c6324c785588f0faac8ac95e2dc34cda9692cd3704386f22e06f1ae919e61e63a4889863ac9b15b1594dcaf8df1d64f8354718ef2ec6b8eb1be1bc35caf8df1d64f8af8bf1a659ad212322e37c9b8e31d2bd86b8e9624af11118651854c919a63acc495f1592d69d9561de3dc578ab1ae34c718df2c6678b18d326e3a43a4911465ba7aae850c8f92f3cc7b8e31de37cc784896b22e50d5721e58cd1)
(k 8 24 0x488c90bf1ee2acd14eca485fc9110e59c54cc79ad2d26b877877a9259cc304ed87286b196724643cb496b2bcb7ab21a2524d89174dc5252f6349e82d261cc18d71ce24479a4665c5ba7a2f661d6734a2ce6498d09d99930e5c53d31ab187856730e5a5772e647c2f656cbbb3a55cc38c916e122c489e8b358d370f735a67c738ef2ce1ee59cb70d75ac1ee3e99234d4907795748c65d690ec9e13b62fccc8d361da523e5cc2a64895734e6d4d49632e6166bb99b2fe9bab2ae82453b286236ac86f93614937cb595e4bd6d)))
(br 170
(br 104
(k 8 23 0x39c4c86186f6f4e996304b8df2d25756101bd6d2cc5b8df35cbf09994335c61861ad2ac861a5e2762fcf71492ee67cab91b3162ec978d72864cc9d89d9e613b34a7997e5647587991717a286b086f0ae5ec7ca6e38c1960c22ec3397e4bca194717d1ac3b91f3cc478df2b238cab1171c637c5f87716e07723e50c979e62f4718df04dcbf2e647ca39e623c9d8e31beae9561bc750ef2763aca192f26645c3bc9d9e60ae5ec479611f29b8e315421c618b758ccd)
(br 153
(br 102
(br 176
(k 6 19 0x3e45b8e93662ac7192f0bf98951cb58b72f621e37cea8c335a2dd8d2ba5f474a763ac7982dcf322637cbf26e17f17e778f32ae65c74a4613b5744ec5fb1a648ab98b2f644c75ae217b0fa7349b9ad2f559)
(br 172
(k 5 11 0x17117a37cdc86a9ad0c90cb1864dc38c7785e8c24db2650ce88ca16733a1547d3a30286a8555ad8d)
(br 100
(k 7 17 0x1bcd696620c1660ed3b2bc0a11662fceb1ee5eca493b186c697106b1b10961acb88ca2ba6a8de4f83b8872ec5ec5b92f0de2f44f9460eb1d2ae92f2d21c66a8778bb17e2bc6f8c60a49a160d5d0758df2a6ae9691cc9f15d30e5a42daae969194771692da13e38c552f4276ae98731a524dc8bd1c6bd936038c7b97ad88ca39262c62c35cbd6c4d0aba5b57d)
(k 8 20 0x2f47c8778e31aa3e4dc8de0d718f2e25acbf15662c6d1f27982dc2dcb3354749171860ca2f48b1962fc14948cbe9de4f835c8713e1545f8e317b3546f06ec87524f31f2c687998d2f6284598f90619de38c899171f28c8748e31e632c598752ac10e2dcf322e3a4bf5742dc2d8a12e22325c4799867587b8eb1de0f735cb78e91769190f06f30e5bc8787730c35cc78bb2de798ab0650e922c3cc759760626e4a48eb1f23096e0eb3166b56f2763e416e3e46ab1e45c9daba1d63e5691ee0e31d6aea8e1f28783a4b798f48c758bf55c8712321e3e43e58f0ef2da44cd52cc1769198715643c718718c21aa184d88de1f230cb35ec44c3125bc5797f1de4c4f32f64648b8c30aa38d5d2da3e57d26c51c898ae8f731ac58a39133065a4718f72ac4f8758b72f4bd8798e948c38d7d1aa3e53715d342524b894711728e4d86f13b15626e378af3ee56c5b4898770d65acb330c634a495d3e4df))))
(k 8 18 0xaf4ec624bd9491f238c5789f44c1deb68f94bc458bf6342bc498971161b45d92f13e1762ad6d3cc2bc6b8f918d2ba674574459477446f97115d0df59c97a763eac204988b25e508bf63450c2f53b584910f713e13e25c5b88b1e656c579863785743ccaba4624c5b8c94ec324a49a10af16e71a2616d30e60c8998b55ca193713731a62d7f31e2da4dd71038c5b1be6253b2264dd7b3dc2763e47b913286c6a5e4d81296d0da244d687d16128614925e184c315e778cc9be38c2f4a486f28626cf7089b266f4c39cb1132922bce332e3dd7b63559))
(br 111
(br 102
(k 8 23 0x878ee11e1b4678cb186c6a920da525710770c419ea484188f17e15d3731e51c38c2b8cf4ed5d0a194926e51c8d8c30d64ecd50ea244b31690bf13645c8faf619e12461a921f220ca4ab60cf186b4a8e23e51d5d13b1869b8cb2bc30c658cf18c354ac86a96619e578328b315e0c31bd4774c1d4cb22c3e4a48c32263ac2d6685473726346a8c31472d2355c330e46c3557b19756d6d2fa45c5a4a18d518656d772b213b31aab815cad8892f6a3867c759bb2b644a760e6194195475b4c5849574184f28b69120d465c655a4c90b5a8e54cd88c30f91d626ca48c355d0f0573323365fcbb98351c15c7cafa565370a18866793e0825c47c8a129214913e5c56b19e30c7c9471945dcc58652c25b4b89591d45ac0391953b6348b91f26e51d5d0564509712c2b495d6f4e98eb22cab)
(k 7 16 0x222674508ef32e58c378d75745ed8d09b1262acaf04d9bb22635c57963575d12921f250c8991113b22e46cd091f26e1bc6baba0de51c6bb7a794444cd8ab13e5ed49244163524b590f2d2c6ab20da2c65acabb1a113634e19670de67c8f8d70892fcababa2b25c427cd2aba1b4b303086d6345f84891f2926355d5ed6d))
(br 76
(k 7 12 0xe722e38c30ccb11726213645c579c61de658c3154244989231611ae32c26c71a626246557435c45c618fa186489490e71de30c4f96b564226bd98d10e2bc6b8379471470f2779221ad22658d7b1c117a778d76f4a4aba6a8eb)
(br 69
(k 8 23 0x3cc4d8b35744bcab96d1e6619131f237a43ce316d23250cd707191f19e558489692e22ac898d717e34c5243ccb48d71c61c8ca1b4749421de33cb89691aa1d2599860b31d230c508da578798f91ae2bc22658d5d2e25086d11f17e3a47c86f15e57cbe94722e30c16cbe91735c718ca4d82c67991f0de2fc6b94238c19e1bca11765ac918d717e6a8751f2ab8b68e91ae38c3a9460b59422dcb89862fceb33444c618718c31d666874a465e85247189b1ce6a8779471ae2e23bc8fad20af17e1d4e958c7599aac8ae8f917a5c42d2668f917a39c6517e2d66b810c4391f1d24bcbf5b45851306517a1c5310cd0e22fceb0748d722651c918752d63accd16b3548305b9190e91ae2ec5f8f321c9b8eb3345b43ccc322e44cd526c3ac8b8d71ceac93e1d630c988758ef1172b23ac79a8e524578e325e1f238c798af0fa30c3ac5f8af0fa38c798d357475334cb)
(br 177
(br 97
(k 6 17 0x699aa19a798e92f6119634bd989122ae88f2840e21371c4bbafe5a4979aa3cc74857cd521e3cd7b26c5b8cb0bd9e61cc4790f2cc75834c5b99a32c6b8d517f5dc6791f246ad8e7)
(k 8 20 0x2864f4668cb2625e94922e1aa3429e9311a639c45c718e70dacf97b3121ce9b8378bf4ec74aba3cc39c368bf11e7587197b1064bc8783353b3e4a48f311b45c1c639c910718e75ec4891f1bc8b9375745ec498911ce2f68b97e3a4758cb2bc35c8f8f316e3a45f8cb22e4b863cb494326e56455c5f9922f43cc648bd34c63cbd9c60d763c798d326ebe99a33e06d634f70e32a645cb697d3128c9310e34dc38d7b12332c6486499f13b1926a9373cc03699a3793b3546497e09123e63ccd2261bcd308991f334eb1d2ae9362462464bcf92921ae31a2dc5796931e244cd45c39c578668f723c38c659311ce2fc39d7b1bc8b8648bf3ac39c718e91ee9b87ba3eae88b8e913b324979370ea0af2f65a4cd2764bcd53ccb3))
(br 171
(br 77
(k 7 18 0xa109193723c9891f2f4658eb11f324334f31de0f30f321c9b86492326e3a43ccd3154cd0f32924dcc593d3546f06c4dda8e75c9197d3349e9131d217f1a64f4d99133547106b3161a648c9e93b574871660ef07e1bc7994716d11244d490a30de52571334c926e0da27c7b8bd24635d3130c0a4947574cd3a4718668e366517)
(k 8 19 0x8d95b1e61ac6a8e914228ccd2621d2bd88d8831e656c1946a94228cef1a632c4f4779371ce3a46992213d12639cbb10e12311e47c3799a5189713b2264c47186691e3bc35cf32cc6586a8e30bd2464f4bb10e1ae4ec719311de44c47966b58fa28e4f424d6933228c4c48d8cf1964f8738e319659a2e09f1766a93d14619a23cef1d23cc21c8f8731d224c6b88f1de6983e84ec89931284cd3242844b8a32264c4798d32b69b86a89d88f3bc48847c358f33356d262598cb1ce618b583cc5fa7650c9b8574479894eca1b1e1e62bab0871aee6c4a1afa17b2beae87d07d63c87a8e1e673cbb8752c22fd71334eb))
(br 174
(br 117
(k 6 13 0x4dc13e28c798518f317e328753245b8ab0c31561e66246195b5f4afa6e44c57c4d85b8b30af99f26c7d1860c3142bb95f2da3287532455a8e47ccd)
(br 155
(k 8 19 0x2ee3e8349775a437b5e634368d3113074ae2c997f30e1690dab8b2e2f665cbfabe17b1d267c55ae2c7863db1246674d2b161de5ecb48b71d2c4844cc316e6999917722638ccc8e91d12ee3a4c5af6c687797b31666cad9b13821d26eccca7644c71afa08baf63bc559d238ca333413628cbb9131ce3e82be66936684c68e764cbf9890e731234d61073a7644c5b9891de578778e931224cbe8e730cbd0898af38c5f8899ce16e749222ee5bca988b9d238c5e837a4634c3bc7b87530d31)
(br 72
(k 7 20 0x9e93b28c3bcab1191564989717627c38c6a95e06b2de45c5d8ab27a6a8552261c49b0718ef334899660ef1422ec558e3334579961de2ac658b32fc2ac6a89f1962f49199e1ae98826c6f34c6946585d9362ccc311739c2dce9)
(br 94
(k 7 16 0x67c3354702bcb59de3e4658ab1a11567b838d7b1466246a8d31bc3dcc33357702bc9b19e5f4ef1f202f2bd7b16615e1c625c778af26cb08c32ac5a426cb08d71ee328751661ee3799228d3b0d72d60be2cc6f1a62ac6186b913354146649693122ac24c26c5997b30659c77a466aa76b689e9ce1c615e35c6f1360a999215c59c2f97d2d65dcc38de30cef3348fa6207198d22e28cc9334e9)
(k 8 18 0x23232c5d8b323e15f5dc9d9f23cc98833c8c9465ac6489898d0ca324448af1bd6d14722e56ca983dd8d57c8c8c904f90e3246526c09b17e32d77262a493d0c199213e5988f17e9d83a8bb15e8d8cf06d2d21932d29d989194a10b32de63c9e98b19946ca30551662da6c42bc6245793623c65bb6bd8c18f331e2cc6796d28d473bc3cc1944d8b711223cc30de698c68634989924f8d3199284c483257b31a2dcaf13127655830d3b2264c4a38891de51828cbd9922a9d222e2ec5a4bd9361d45189e9310af27a34c552765ac6499e718664b09834ec4f47b8bb98d3bd6917745c312668de0cc983136778f34ec8998603bcc926c57a7644c44d1713e1b437826d3b2266183cc6198d3069d8bf22659af61a5226c686f2f6665490e30798ab3348993e25c30c3886191f2ac698c696910e6691316928e649360f73ba3cc30d3b5a4af1d12d2694b30d32d22ac3dcc317131a9d913292bd8bf5b4d5)))))
(k 8 18 0x15b21e3a48b9490e93622d63bd691eeb88eb1173e43e45c4a49862d28b8aa1d4154658751532f663c97aee19234cc31d65b4f3060c7787a3e8c31710a1aee8b84d98622e30c6f16b284cd0cd1ae6b48b88b9f2c68b88c36641b4c6ab22d6b68c68bf11319a45cf92441ae618f91c645d493541c616c7c8cd2dc9884f4430de778558cd27aa18b091f2ee598cb0578862ac7b8f9226b78778bb19633c3bc718c919e8d90f226bd8eb09eb1a33c0f45d92f1d62b2694b68d29ee6a89796d26225c559961a525e7799e28e4c4d31a52b265cc39b92da3ad5b5a426d1b1ae3ba56cb09ce19a7484ec75ad2584bd97d1d29b98628e38c7c8d51ae2c23e432cbf8cf1f2668d5186b491345cbd)))))))))
(br 174
(br 100
(k 8 17 0xb491b15ea397329238caf8bb1ae1422ec5b8b358c1de2cc5788333416ead9616953b08faf662cab89d91f57cb48b48df584999362c65f86749d8af0d716616e664ce8bb16639c5b1f4284738caa498b14928e4ed672d2ac891879b4a2ec5b8df0c396619457c249be47c5d93e13e1049f8e317639c35cdf0ca47d5913323e37cbf2ce02d2168836953b35c62cef1767b8618d723e3dc5f92e0aca6630d2307d33a56d690ef2b23dd732bd6d1592c61b41ac57baa2fc2ed572762cd37)
(br 155
(k 8 17 0x27c34cb8a8e2dcc59570df1eea98c68d498d54c999872ae62c9318d0cd5a40b351c5fbce0ab166a39c617e244898932bc2fcb76953b16f1c637c0d619d231f238c27d470ee2465786f1be2dccd1330ea694ad8931a618c9d86b2fc59aee0fa4f4489a103dc69b5e37c9b17e62c5c8af166d28489421ce44c7c9a517e334b71471662e451da73125848997f5ed631a50d2a763bccbaae1a5634ab9a627669c0ca6946d58d136af8c695355c55cdd9bf32ec7b1661d690e696957c698650e71de2bc674b715634cddb4ab78d1ae608e2fc9989b17638c3bc5995e15e6faee0abb1666cbb8b313658d5f5fd59)
(br 185
(k 6 12 0x9999733e5b5b515f22658cac8ab15e284adb4a2d63dc34c448f723e1f45799a0f71e6d2ac69fa050bf1ee5ad53)
(br 172
(k 8 19 0x15f09191357ce7a7a47ca387791f27ebf85c53d28ec79532ee1de5c43bc388412f42bc9daceea84fc712c616cc784fca997e5fc919de24658ce08ef7548f8ca28e67c7791f14734c37cc185589106f5a53f2ee47cbf0ef2bda50e0b322cc8f98d11f18d3065ac2091f5b4bf0fa1de51ccd8af1871deb58912c691858d231de3297f52427aab89108b122b49c613b246525a508633a0f265cc19472c6524525a50b5a318b5dc379ce40a998239630c214911c309de2c62cc8f97e34c1bce31a52921bce70e72052cc8f95e5fd7b)
(br 177
(k 7 14 0x31a5086b2262cc8f81362bc5db4a669670cc97f19e47cb38a10dac69ee1ae1f43598b2ce284599e69184395f27a738b68b913b67c524cf8ca1a536a54c398b735c3584594247c9f9225f8da86505c96122e5fcf331657c739136957b)
(br 164
(k 7 17 0x16b23e44c60ccdaae1b40ccb4aaf8b5aae2ae598af26651cc48cf9bb166634b5afe59d6d48c1a526659c378f2b688739c31a2dc48abe0df23eaf93f2ae24644cb32ceb69a60ca2d62bc8f8f317e4ec674daabe39da55ec4ec489472ae56c5b59b2f64cc44c998dd8afbc2b6b6a19577)
(k 8 21 0x6f99d2e25ecd0abe1c12f6dead29e933077a4637c898d75dc39c24cb8983122c68b49361363ccd8a7612651c488ce8b4a8ebb91359c1234ed772e233a59c2bcef226b4ab6ea8ce9130bf2261c65b9714eda523e0ca2bcd296b0cd1ae6257718327a6243bce717724654cd30e71be34d7b1331772dcbd92316627ada9a52fd6916b61d6116932e3dc3e95f4fc3445781e663c3895726cb595316e2ecb38af35db50d49ee55c4585a4ab86f3dd471a2d289e9d534a3280bcb5b4a6d4a993d2ce34a1043493d0fa59c688791c45791f30c08b51ccfb4a59cef1133aa3aa329a539c11255cb399a24444c651721562dc55c899665ec5ca8e1475a45ba7e6984d899b6a13323e48db519469cb497b1ce37635a6342d22da51532be1ce27c7993335c9d86bad69f8918d2a764fc379772d647caf2fd6d)))))))
(k 8 21 0xde8cd2f60cd26c5cbaa28e60c62cc1b1a2cd6315613b27e56c2490f2864f8bf0bf2bc51ca19662ad6d0ac93b19a39a7a4d887d26c378a398f3062bd63126b496d13b2a64dc498ab63427c1bce719e2ad7b5c45b4a99d52b212216c8d889aaec6a920935b4f09490af1725ec55ad2b08376624978e235d690d8ad27781371664bc87ab235cbd1beb491b2dab882d96f52479891848b1a137634bdae22da5c4d887115e5e90f58c5a4b397b2da35c51cb495b0de61cd890f3bc1763bc4599b1e646d8d525570128f31de4bc49ad26340d351d691deda96d03ade9860f91221bcd30fa48c51c9f86f07d6f448cbd1591e6da99a2d24bc8996127e30c458f90bf0fa30d711711a68d87c8bf55c34c559be23648c778918ef25e3ccc30f92c22bc779691f4ab8df6d58d292b58ac86f05b0d346c9fa923e46b81ae30c7bb0e37d591f2ab86b8f95ac1f23e9222e4990508d719a2b6b88e75a517)))))
(br 102
(br 34
(k 7 16 0xe9186246888d49631ee37cd899e2c6124f31c23126c448c494dc3cc678b10ca1d250c30c678b11c63ac7995d4edd9664384558591d61224c42c8e1625692c20c8bca6e4651232f63cc778d31d2384c48778d331a384c498b7855d09faba5aca19ad1a6065204ae96b17ada83299d64491ad224613f2d2525e52c2c69a22d6204c499d22648d3d2daa68c9)
(br 104
(k 8 20 0x17e2f44dcc30a32265bad21132c638458ad2b995f069a6e3caa19732ba4fcab246122704f08da87d22248d6933a3a96d022cd58b728ea698646c7c8d722e232718df03924651c4888b1f224667c1c95922e16b31e3788b24645c7c9475a54d0ba2dca70eb2463e46b8b71170f621c918b71741961a46f07248c292c69332fa6745d16e538aa0f628e6744594d29c6f8b71d42664ec9b8b717e23621e2dd3b3164cc34c598f916e9b85bac61162fcf71c61ab12ae85389106997a2dc1f25e97eb4851c4599f1464ece117635c6f89d9c63ac2dd8b266ae8af8b308b14661c478ef2f651d6908b30e51d5d08b2dc8d8d330d611991d630cb094726e22c4dc553cc50c14ec49610df51ca494334c16ea1b161c2b69590eb17e5745ba761be31e4096b08f8df34c75a8e2dc91819c4323e634dcab2a68518f32da6acc38b717e9991b061d772da2fc2f92f3cc718df0699491d6bb96d27638c6faba46c752ad55)
(br 178
(br 174
(br 100
(k 7 17 0x2d24fc3c85b8bd1370f2bb8de262262329491ae1e40f23e85f9bd1d65a4c58d71946f1c23a49f1be1de35c5ec9b8de37cb48e12bc27c34c708df1d260c3a93624647c8d9633063a4759665a4c308daf637c8f90f24661c9f9462364fca989bb1648cb489f9c25384dc6f95e0e31d237c5789b5248d9575dc4dc6989b96e5ed590d498d2f65c5f962c1e69b843cef30ead9674ec4ec378df1861764d89d95e3ccad8d75a4d5)
(k 8 21 0x34c7490f12321e54d631231231de37dcd5dc2ee918355a9312b586a92326234d531776644c56914d2623bc759225e84c42e88f34c2ee918d3244748b90fa7982e8918bf1e6bd8bb9de57ccf16b1de27a918919692627b8811d63a4af98615e33a1d4c785ea7a5a4d3384246a99671c24fcab1773120d52d2695132ee3ac9193163d370f305dd3726c558af07d2e46b8b337655cc18664791e65dc77b1658cad96735459cc38e912321e59cc69aab5a7629a1e6918bb91f1722ee62ce957c4c56909e8a313d18629cad977694cc9d29b853a1e27a62c8793f2d25dcef0cc97131208b6c4c49872d29b89b8c317e22cc38f70f2a48b48e956cb39aa9d89f8888f32d29e9d65b8328618cf0912d61e4b7694f08e112317eb4848d6921e384bd96723e1eea49a52e617f396ce9a52de58cb985f97f2c6bb98f13b2c654cd6b1a66c55cd2b529b9aaac97d))
(br 58
(k 7 17 0x48c6b8eb19250c1c26a9164c4bd034c708af1ae5ead60da9183697e5f463cad8bf156ac8b745c34c9e93f2866245f94d2462dca70a692323e4c4bd09e91f26c539a631248c698b727aad9860c91c62ac5c9aa48d7118f27a5ac55426d4d0bf354891726f911)
(br 83
(k 8 18 0x48caa815c8d8c93c2aa949184b8861c8b8b727e34c7b8eb1c25c4c4a7a0a19921a4588b72f491a9a17488ad20924ec4ec2dc919172f4a49d2624678eb1860ab8f2554e90e938c7588bad29eb3227e4dc58971149664df0308778e15a41172d66ed556c43bc7091f226b4b1e22d4d13d186888aa8a69c248c5b8c31de4882dd891114f41deaa98908f0da164699133ca47d69534664b493723e56498a7e2485b4c593b54c6242e8cf55c22d2f27e5f85e93b0da30ceb1572d24fcbb93727663c458bf156384df0e135a37ca693f58465)
(br 180
(k 8 22 0xc91c22ac2d8eb21e2aa54cb991f27e4c4a195b2f4cc8a68d51e63846982a9231a65e89d8e16645c8b122c1c6a69310ba27a6a855057a6e47cab8cf2b635c9f9631312fd8f14d48c3857d14d2dc48c2eab28b85188b93b1925784595633c5c8bf0448912a62aca68da2e4d537c0ef166225231924bcb88b71c26a8810aa30e44cbd98b08b18715426c698eb3245b8bd4dc8b9232d6a684dc91a9aaf831a9d85e8df4f4d55641545d8d513b2fa5dcac96b27a354ef19629a44c758a32fc22c7b8d52cc5acbe9592465e8d9ae2ab81ee60cc496316e9b9aa1541922dd372465ad4d54c8f86492316e4dc9e8c492326e47c4956c9898610215511)
(br 204
(k 8 16 0x748748ca1c21922bc559aa3e8578d5312d886f8618a32fc7185784d8af1d643cc31beb1a7602bc5d8c25ac245b134d6350c2fa174578550fab1a6e08b17e4f8df15b19e3dc30e4d9766180721bc9f166244c31925e82a90f1c233c6f9461b31d72c6d89bf24661a6e50c26d1755c27e5f5593623cc1b1184d29d211125e2249b9362c457ac63bc879862aa2c64ecbe91b19e45cd88d527ea49be1be75879959088a6e57cd89170bd34c5898637d570cf848ac67490f1de22213e33c6aa9228cdf16f1be54d1727e1372c62cce91aa57c878b122e37d570ab8ab16258c599864fceb61d3d)
(k 7 15 0x2e6798e326e0889c23cc778e95245e9372ae618648ab236354df0da1aa50c489735ac09b936718cf1e614917a7497e29270ac60ab13e244a197ab581b15251b5bc3a47090f0da3ad6310f4dc799861230489aa584458e14eca19370aa5eaae1465f44f9371565643547497d524df1492ae17a3a4b093b1aa0da2f4496c418992aa971))))))
(br 170
(br 176
(br 184
(k 7 17 0xb99de2ac718d51d243c44cbb97e1567998f0464b314e51c7910243c518ab37c9b843c6b8cf28e5988723238c918b98e91aa2f4329de17728e3c881156684df0bbb7a9b95e18f37a9b9a12ae5f4b598b61c67ccd85591b0bd4dccdaee62cd30aba363bcc799f19d4dc342bb9372ae14e60d8f0ef65c2fa694cb9de33c6b8e32f4cea76648eb)
(br 195
(k 7 14 0x6f8bb14e7c81646f102194bd0653d23acb70708de2dc748748d31563bc6112227a7cb1a0e154cd298933eae85b99b0bbaba3ccd8b1e9b82a63ccbdb1a6958b4cc19414e384652be19139a32ad25e95d3240e96c4f09891947c8385771e6aeafa28657ca99d533e63c734ea99f31e248311c269559)
(br 97
(k 7 16 0x46c4897a04087a2fcb595eb48558df2362bc4cc899572d65993706f8651aa48c5b8354ec899372fd5d1d60c91de2fc5991f25e579372ae798898df02045eb169d9132fc1ac4ec5910255c759662de6347489daba57c18489aa628e48c8daae4d95922c70caf8cf16e5ac458bf1be0ef1d237c79aba0ef1d237c578ab16e2ed7b4dd77316564d305a46a8cb2bcbf1160df2442a8a71d6598f318d2ae754b78489a12de48c8faba43c22cdf26d63)
(br 83
(k 7 16 0x48c7c8eb21e09d8eb122b190f3847caba37c4dc5b8e92d64ec978ef4cc28e14763c45855574e12bc5f85dcd89ad26e918652a62dcd311b1d25584ed5d1f237c246578b71545e99e2d20e31deb497a0ae63c39265c70b065a53b1ad4dc5ece9316ae87492f4ccc9)
(br 85
(k 6 15 0x7c9161e63ad690b49aa1942d223cbd9aa2fc7c8cb1d65ead61e613b22ce11d6ae91b11b28e1e4ac9be31a22cac8bd34c34c45879aba56481)
(k 8 21 0x13327657cab9662ec5b94d31e27655c459591763a52308b31255c5e9332b29b90f03a55d46c759924f85bcc695722c1ae918611d23ac7793b26e2c610c4086517a17a5dc911123a47596e2ee3cc89983119316c789b8e31223ac8f93b58cb321e1162049b861089a8e4dcb31e66988f89b9691a6378eb266648bd92311e4648f90f1de4cc69976ae93616e35c9d8f31372264647489b8ef2dedeaba2463bd1b28c1ecaf9572d660c9b90f2b258c698910e1204df13b1634dc698a32660bd1f258c89aba2048b1d637cbf03bce925e3cc718e14cc6f8196625672d65ed3308137c678b71de34c2765ad8f1aa648bf064a7679ad21c267c5b838c8c8dec78bd89b28e5dcf30ca3a44cc3e9923bc58ca391f34c6f859c89a6637cbf18f1a63bc6f8bf2c69baba11329a99897ad60f62fc5e8810caae98d1d216e3bd3722caf))))))
(br 121
(br 85
(k 7 18 0x1b4385690b326e4c427c599373843c8b75742e628c74a465f43a47093e1aa598b70da30d8b07529a1c23a4618b62ccccaf60f21b4eb11711e3844dc3f95328e11e12c57986ae9a616945c7089f0fa3ac6186d0ea355871770a10ea1d65bd8b2ee5b4a486d21ca68a186d1a6c68c30d51d63dcb35ac284b68b69aa1d43c9160d3116a686d19928c81)
(br 81
(k 6 12 0xc317ec485d1925bc2a8e10cf15d1d24ec708eb1869b830cc90fa3846761c5345356903a8652ee9185f9893a55d2bc2ce26645d690649d2ae874a76664af1170eb23e33cc961c3e8b35ec2dc5787796f4dc8b)
(br 79
(k 6 14 0x2ee3dc598999763a40f74ec979860f22ec758874cc8b97e16e63c998e10ae8bb16e6353b28645c999312eebe88b4dc4ec45cbd94d56caf)
(br 89
(k 7 17 0x2fc50d171160f61d21f4cc9693543a88b58c0bf1c29d91f354748e18c951d5d0570d622c5d8cb18915e3a43ea763ac30c91af61845a448c3794722e30cc391616931aa18c358c2c6578315ecd528415e1b43c96f3545bcab8ea51c22cc309d9573bc5d8f711e2fcb691f14960c579472c6ae8eb01543cac65bcab8f71d251d5d5ec9b)
(br 69
(k 5 8 0xe11961a65d85d92316e1d47593635c22e5ac5098d534af)
(br 93
(k 6 12 0xaa3bc3e82487d20421cc911230c22e4cc40b121de34c8b8aa5084cd2318607cac61ddad0b630cd31de0f22dc409335742fc698af102648978bf3ac9b)
(k 8 20 0xb192f1d63390e1694dc7593323c678cc88111718615733eaeafa2058929a4cc534b492f2764cc1fc998b26a97e2da3549e9ad1171fc7544f4a11c23e44085503689b1ae9d86f1c25b44f4c792358c7c9aab481943e8a13547480da919aa3a469b1e2b63424ccc998f2fa9d98b0e9092b69990d55a4c90d30d32fc9190e2f663c368e958c3846b86b9aa3a5890624beaf6b1936ae84bd6d2c61fc5b47ca661966185ed1761cb5a9a57830c699d25343dc3c8af26e58c758408f95349b2dc08f8d558c9b19232caf2ae1420c9524a698b1f232caf4cc1692bcd505097b3545b8e92a65f57f05d1d2c9869aae0bf1a61dca11d22dd8905f8eb28537574142699371920ce1dc478cf1061aa33caf16e9d86b1d6c3826c7098b1961a44493b036949324709aa57b620bf262ae8551a60f93541dccb1a63a4af5ad8d)))))))
(br 77
(br 100
(k 8 18 0xd50aa3a48dabae18ae9171c23a46fb1e184362ae8d895d16e30c5dac6276744ac8c24c429261cb698b2621762dc7798f4ed5d2c61845b5ec09231eae8732cc6f826e48c69aba3c86529c17437cd52fc34cbd09f0ce27646cd89de5daae0ce2ec6f9d605b9431be309d21be2bc978c315723650c919d22a9461866b42e8d516d0aa2bd5d2fa9985ece31be0b761c6f8e48aa538b78d5356998a4986a68778e11be2365195730e3ac674a488926655cd51d42f42e8128408ba534551871c23a82ec538612864bc2a875534af0491c62ec578ce8a10af075710cfb4a54c9b98704a28499aba6a850d4d1aa15475ac60c22ec7185d1660ba539530af534918e117a1aa3855d34d69)
(br 97
(k 8 18 0xc695916e1d22dc8914e29a3a4e107794e489331762361de47c6f86f34c4f8b71764cc2314d1d21de4ec3bc6714646d5704914e489332fc26e3c9712a63843e8c5aae079142385694cc124369331371e45b8bb92311b5645b87b8df6c4bf2240f48f92f2ecd5022e4dc5d92355d992d2e18aa1875ecb88b725e1712b2184488da6f8699c23a86a8df102224748d324638448c48c551021c2c48778ab1be4dcd51d20c262c9b93134c230791de1b41b4b31223dc3bd371be5f44097eae85d8b71be1d4408550df16e5a448cd88b70791acd50ea0da1849190f5744097eb18c3828ca11226c45f87937c48ccd95f0df2fc871874cc5646a97b2ee9b8e10ac97719c489231c210e384bd176698748e117a2ec5bac65355b0998f70ce56ca993b137574b8a460eabe83594d0c2a38284a98e129ab491b5644082ba2c8651d41d4e929a4dcb70b4a9a384a30aea465f437d591962045b8bb58c8b)
(br 85
(k 7 18 0x61c598cb0e648c4791f3543a8af16e3ac07501e5bd3c22457727654cc3ad2ac8e13547c88137c142244b7a8e62c8d8718af2f47c9231022dcaca2e1c22f43687522e46c7494e05d2f66a8b701c66a93e1dd471f248c5f8b711e4bcf70e10b71843a95e54cb785f8b70af1f2c6b0e3ad33)
(br 83
(k 6 15 0xdf3845f8b72461c22246f8bf0e12bd3319d29a1c23e45f8eb07c97a2fd891beae89116e3a8e90aa0b18ce46c9188b0aa2bc7497a2445d85d16e2fd17)
(br 153
(k 7 17 0x28e29a43d8f2cc74838cd88912f4658b70d74ec6f92f3dc5184094d1be5c4355831312b29b8b71890e11c61d54d0aa354bd0c493b2da328d516ec685b9471472fe26e37d9d0aa19438cd516ec7aba26e5355b1d2578878ef25e54c6c498b1e0f24bc75bf61aa45c2a8e91f24bca9b1ac387c8919370650da1642bd8d2e2ac8d73543546b8eb17427648c5b9aa4bcb31d24587192f1d63bcbb0750748872d23dc48ada44cac8893548b8eb13b37cbf)
(br 91
(k 6 14 0x449aeb19370ea46c464878811d21ee3a48793d26262c9d9661de3a48790e1d222d630e907486135c3aac62cc9126eae8eb)
(k 8 22 0xa698b28654c9791220469815cbb9872b20f46710228c309c23e5690d758c28e4387b2fa28c9188f2c638c40aae24434cc39592c63a8e917134a1543088bb1226e1c61f49baee3bc368911160e11226988b5b4b193b1ae6a8e957426ea391b1a61ac3761ac698392d23cb1e58c3a8550bd1be2da58c9198d2d261cd51632ee61c989ab3163aa2e1ee37c448791892c63a81575b489a8e69827c6b8f21b4aba461c21e5631426aaba1172b24ec919aa154979165986a91b03d8891b13329b8d35a5470550550eac494d1aa8b863c8993b2b61be9b98334213730658ce1624750ca06d0c64ecd089b87b164791c66aaba1c2748658d313e3bc71a1e57811628c6a8f9634e90ea5a42766a8f719f1ee43c74ac60918de54cbb9aa34c8ba6e0f23a44591721e55c8713b0eabeaba3ac684df1025f827c8d9572fa354e30e30c227c354b306aa46b186a97d4dc3545e97d21d5d1de3acbb)))))))
(br 143
(k 8 19 0x2d20d534a34c3f9423245988b38455855c8d9664c45d8598bb45c13e709162462fc8795e28e2a66588f1ee618b48f72ac2bc5988b2f627c648ab02ac7d354f75256b0a38bd98d2d2599423245a4bd8cf1165783e56908d9aa6257b102558649461422bc518c92fa5645597b0c92f62ad8d2fcdf050cb49be3dc978bb28418f2cc5fad630cad8bb27c2844f92f18645835cbb25e22caf0df2364c4979460e131e23d4325e4c4ab61c1a65ec679aa35c5d821cbf1764f84896628c16d694d08a13544f8cf1a65786b8d32dc5597d0d51466482bc519895dc35c518cb1560d51565995b1ae3256d37d470b74c55d0cb2c618629a4bca399652457ad6186c383a9162ac15422c5f90e32c3e43a9592acdf29c624b18338518c361cbd0da574eb)
(br 198
(br 100
(k 8 17 0xda28c678bd16e45cb58af2ee1ee15ed8a661332366648b8e11ae3ac7493e0e1266a68a68e9332184998aa5389986525e3aca31be2b8a48b725e5ac578bd2660a758c5791b1465ac99a9a1d2248310618da4ccd69490622ecd52fc1aa4edb112322e4dc4ec6997a1b498aae0e31ae2fc5b8eb1be3a46ab62b1b1e0d0a764c59d3622662da7453b3544ecbd97715e33254dc319961c6c4cc97d34cc7a6eae81f4ce97a664664d509997a37c6a99d262c79ad13357569)
(br 174
(br 155
(k 6 13 0x1493324c45e96f3165a4a13bc7c8758f90d8953112664e91d6f49232dc0d88c25f9d23e57d0bfbf25a498874b325ec2ee6ab623ad8f)
(k 8 23 0xb48ef23655c699aa3a4d2b42664c48878e188b15e4c5235241c26191b0439632845391623cbb8bb8ae28c7c8bb1ae2bc2ec61c5db862cc57a1e9d8d093b1d25ac9889d89191661aa607b8af22c2ba4643c74a6613b2265b589262386694cf9d12f6384659a13325a45dc708866a833c9997711e2bc7b9aa919560b198633d891a535e918bb9172264f4a993b2662ac578f70af1564ecdf0891f26d4e08df1ee6949e9693d25dd970248310c222ca11223a563354bf0779d92be1be384cb96314638c5d8a7624624518a76b423c378df1c6578c4b429d8e91310c4a763acb48f91d24c4bf54c32e1f265cec9aa6853b2625591701956d33e1c265d3b2bc1d1624d0a764c4cfb562453363c71c2a9230a231e708e9262be82bc879d21d2c79771312ee44cb1aa64ec1aa4c474987166489de3acb705f97a30cb194913b2924cc918df624be85596316e2ee748e10e31d237c89355b1))
(br 216
(k 7 17 0x2bc6f38c5f8df1860de37c61b1228c5b8eb0bb8832c650cbd0af14637c890d2748d686924418729c8b8e91d634c61822c7b1964ed33057a9a34d6f13e55cbd38411e44cb18af1067488929a38c6fa922925ac58d3d26e15e6ccb9a66059d6b3369995f2c646c27d571635ecbb9532f58b0bf1c608f2f4e11be9d85586f34263c6f8e10e15ad990c7aae2dc998df224d5)
(br 153
(k 8 17 0x55cb38d71672ac48c29c2e8e370c6bafe32c5ad2f0ef13e4bcb396e027cbd1f232c5b9aa48b1e2cc1be1bcac96b354bf0309492b2508a716e2440f71fd7f31e17a1656f13e2dc5d8a748c38cc48eb2fa54d371170ba2922f4748b70c26a9ad06a5f83854907b2763ac6188618638cac96f2d609152459354ab0d73e48b09797a3bcbe8a98ef25e29d9b07495709229cbd5acbd8449764ec758878911d63dce105f8593542fe5acd511e7b9561ae29cf961c1ae2ed230bb2d6ac8b71d22d22845a4509490da1bc9187d3543d0a126e534748b722c16d184652fc48c32c9f1d217a8b8899562dc38c558a10a13545ba76089276674b497a37d5963caf)
(br 139
(k 6 14 0x369490c211b2f4618bf16e5bc651f25382fc919375a46f93e23651837c7096934c5d8b191b29a918bf25e1d29b95e1d25a4ab070a922ec0d52cc8d8e31769e9995acbe81b46f8bb1f22a8d563d57)
(br 111
(k 6 12 0x21e9d845aae4dc70c9d8355f4524368e909f35448966030afa07f4eca49ad354a114e3e4bf0748f91c24594614e224378bf16f31e34d431d22fa5ec7ca6e57833c708b213b2ee564708b21b49b949354ab)
(k 8 18 0x708ef2fe0b76ece3b1e9d86f53b4f46994d28617e3547185087d25ea18f093b31232ecc874a86c785f8a71f243d5315330d630d332e3bc58d8f33231ea1ade15629c5f8c31f23a44ecc499958cb7817e53ac643d530d350d7b13b2c648c7084f91b1663dcf49863e43e84c4a159c276194911a67058f1975a429cce8708598fa6a8508bf21e29c75986ccaae1223dc778c31a62dc558f917e0d32a63ac489c23a45b8f905ea763a44eca1af6332564a69a163c63d535ac3ac368910a71662bcbf0bb19e45986b18564d086b29a2dce92d629c778eb12f15e2cce128663c30d375bc124539771f214d1847c87d3d20cf285670c31d638c70b32b58cc8e15f4534748f92d6c7aae137354538a992f1aa718a19371372d62cc913bc75863c6a9891945189138429cf95a587)))))))
(br 166
(k 8 18 0x3e4369aa324df1c22045b8bb1d602fd7b2463593e32c54c9792317e32ca716e2ec1c62c9b128e29cbb9567b85b8eb0b20b25ac758b76ac7b8f91b11d637c1562ccd514e3c85b8ef20450b72458dc8bd8d75ac8b8a7022c559aa3c88910228e649be2467787c977384af1b10752cc6a8bf1762d650c9195e22e5b82b9562f4459a62ae54c91ac60de29c196bd98b2d62ec558a7142e18368812fc7089b9230e12acb685f95e5e8eb0590df22e2cc2f4cb142dc96b22c2848b8b710237c578bf15622cd32c66188b8e316650c38c6a9172ec2f4eb1f20ca174409b11f21645b9565ad87)
(br 196
(br 177
(k 7 14 0x8122e63c3429d91726e29cdf30e5ac7c83542bd4937c7b8a71022dc758f906a0bf16e3ac618f91be538af0f9122524d56e5990cf18648c5b8eb15f14e43c1d22fc718cb2bc598a75249baeeae89186d1220b74ec9ba1e0d51d257b625f438c4894927666d7b091a6e684a719f63dcf)
(br 174
(br 155
(k 6 15 0x5ec378d315b5dc2ee5a4cdab622caf26617f1222ecad97173cbb8bb8b3156698a70f74cc45a460e973c248eb2dc27627637b9e17ebb8d88e12bc2fc458a734c5b8bb9de3ad8f0a11d63a4d89871cf6657d)
(br 199
(k 7 14 0x5b89d8eb6647b83394e6c4448e11662e25f4cf96d1ab34a6c4f70a71163dd990f71be5ec5b5190a71968792316637b9e1be2cc558a75dc0e117638c5997b2fae78a74ed8715316e2ac2ee37cab16e56cbda8e6987c9231c61de37c4783d93d32c6944ed992d22a9c22ac4085394210623cb48a10da35cd50878ab1c2755b13a4af)
(k 8 20 0x8797f33e246e188d86a9c32f45bba210f16d30c6f236438d08b718632c46c6ba46d28879232ec51c5190f37c7b85257734c1be1861fc3b92319645ce7b862c8f72ac37c9d86188991b1d2a38eb27a2d6c58df276e194e4cc0df28e46c89ace5edcf023c878a121ce116e35c28e45d9b30e5f4df1c62662dc919aa3a55b2bc0df0de57c55ada245cf06aada45c5b475a8e4f4c593315cb305d15e3a43541de919871a657c55913122598708e929c06ab698b15e37ccb15309130e57c4f9535b49d8dee79162766844083a9661021aa22c8d8751023e4488cb2a64f4538ab5acdf1d61aa7486f855dcf1d637a660de284998af04594229c7c8ab37c6b8e90cb11246cb71d6438998df1023a4d88755f4bf)))
(k 8 16 0x2bc519a51a54c4598bf2b6122184758e105d1225248b93d354be861cb98f75b4c593d26e3ac2245d8d530e9db9e19e37c7c9871c24c4b6830c6bb9e2a8599aa22e5ac7bb161c23a49e8cf1f23dca71bd570d69cd21e4dcbd19913722e5e8f92fc28c758892dc3dca71661aa1aa164bd1f25788109e8368bd63c224b708bb1e2cd6d3541a8af102dc8558b598614e2ec5b8ef10635c71a764c4a183685917e2ac658e31f21c2328551aa57aee2a650c1746f8d526edc82acb58b717a30d472ae45c9b9435dc51c372a39772868bada6980f4b6a8654c384d893b17e6f93761d69)))
(br 174
(br 199
(k 8 20 0x45c6712258c5b88b1a622e43c4595e2ace913b19b2625ec490b20920ef1ae28c758e31be2dc494ed770490f228e5eca70c2748aa34a5c45b9470bb86f16e4c45595e61dcf1d44ecb19b11221b41be284895c4b98d8af622e34c5f88b55c58c3066acbdada285471bc284b88af1ae37c3248785b1221a62b6578de37c16c488df2ad4722ebb9aa27a4c49d898aee34cf29d106a9de3a47c8df1d628cbf0b49b10ca538bf1aa6484f8cb1a63547596e2f634c7c8e11ee37c33c518a721e2fc758d31d237d772ad530c38d35dc4586f0d31163dcb31460e1164ab17135a176bb9e52bc3a4b497e0d30e36ad7765caf82a85b15e28cd696e1ab31628c6f1167797d06f156674b49b16641bc558b736222ceb4dc1aa0ab354369ee2ec1de37c7b0c638c5d8cb0e12ac224b72bc6c4f09132dab982494617a2a8911165f43dc2cc8b14629c13e6588b1c64ec5b95e37b9e5a533)
(br 190
(k 5 12 0xcc931184672c62dc0c24f9ee34c458362bd8c222c7795e0611642d8df2ace9)
(br 100
(k 7 17 0x338f71691aa3dccc8eb2c64ecb317637c6782e8338ad96d1d22cd3b067176bb9aa1de2a8e11be3ac20c599ee4f8e79972e667c9b91b1760e13421f5773ca0ca6b4891993bcb4ab6578748509632da664d088d963342598619372925b430da5342bb8bb3544ec8d9172663a97e15328e1bc99b9e5a4bb8bb9e526658c570ea194a70b496d16e37c758de2ee248b697b16e748748ca0d72bc9191b1d4a3)
(br 91
(k 7 18 0xb61aa2bc538912a677829c489de34c6b8de0489692b63c8a330e43c579de34c354d75dcf28698bf2b61a629c8b18334254c539772ace906746a922778d31120ca1545193317e56c5788b3a41bcf721c2b65788b30e5fc5c4ccabe15e61cef4dc0d55dda1332b18eb)
(br 95
(k 6 15 0x13b2aeb69312e21aa379773ca0a713e778e92ae1422ad5f32e4381bc8989daee6a8f73ca59827a6ab4229cccac619d316779bb2c655ccc97f4dc75830c748f91e55ac6f1566f881)
(k 8 22 0x3dc7489d90f1d25988b27c354a1013e918f730c478e31be6a8d31d21aa3a448966cc8122cd9633429199e09990f5b4899aa0cca464ece128e44ca49312c650846c9d93e58cb330e28e58d7b1bc61c7b8e926e1d63dcb18e926e34c2c66949d93756c7b9865081fc3088d93e6a89133a5986987933d770a116b664b6bca2c627c284b18b2244354488cf33abb9e51740e31dea49375dcf29761a11bcbb85d1473c234c718df19e67c8986f67448c3a4918de2ec571161d43294e1d24dc48d1b1f237c4585d06523622c2e8de5dc678618ef61ca314735a28e1024c48b8cf36244cc596621c6f85c471b4a6846f8d510f3a55b12322c51cc397f4dc56c459373625c4b18d088b3a43546f9372c6248dee784ec9190e37cb1848db14dd772bc54c918e126e51c8b8df14e18315e4dc7b9aa0653a4519b12f6292684309c237d47102246524d08918e12be43c678df15d77164ab))))))
(br 180
(k 8 20 0x23250b7a58c7796d050ac66c45797a6a81b45e93d1864bc1ee6c46fa6615916ecc9a54ec2f52f22e5f8d317b33234c5b8bd93d1a62dcb98b25588b8b73629b9aadc851c369aa1aa674c796d16634a5b450a764c4979433dc1711c62c845d712845e9aa57850c5b9aab186a8c316e32c5e96b06f92322e6a8bd31e29c5ba6e4c4a19a62da63c3548b8c3262bd8d32c64dc5b8eb0d53bc3cb0ebb82bc418e3142734b68b68da6a82da9d9be45c1aad89172c650d7b0369570fa4bca184a29d871d65ad770b89aaf28bd3242da2cc69859843116dc84f8830fe2cc778cb5dc5dc479562bcd514e708810590c21f47b98715612237c1962fc9f1220d6558b71ae5ccb6b721ee2f46996315e0dec38b717632d77354409f207a09251d8f2e230c55)
(k 8 14 0x6fa2e0762cc6e48b949564989862764c5b313b286c58ad8bf5b46ccaf8a98b733e20c30c5992229c579316e56b14928e22e7944885b5ec519b10c337287ade12228cbe8d30ba0bf1161be22ca11229d93d3545384ecd517629c2b64f4c31a632c5d8cf17e8bb9e0a122e34ce90aa11727cd506a9865ad8b0748ca5183294e37aae0af16e3e44892f21e6a82e85e8af0d321e4f4978bd2448b9aadc8a70aab18d886a86f8cabd8618eb26e06a93e3dcc917633cd0a76ab90f09893b0a316629c98986bd8c58a71863ac9b93b55c8792f1bd87))))))))))
(br 204
(br 174
(br 210
(k 7 17 0x6727e68c6f86f1c247c578bb156b68c38d093f2e243ca398f136b68b6aee2fec58458bb1c237c4d8f34ed57051c5f91f48d6d2ee62c33c48cab1762dc43cbd1ae524c1a76489630cb1c22fcab9492c62bc51c5d8a39231bc6fa1ead822e5c4bd342b6963306061ab26a55722e58d492eeb982ee43ca39c29d9f118b56d69)
(k 8 19 0x565713266740bf1923391b17644867451cb58de8793f1e467464936b68a399f30e6349d8f327e18d7d49e8a393d2c6378f328455ace0ab54c579631423cc60cb18f37849f9471922b24d9775fc4fd1f1f5192116384248b68fec6a9217a63c2253f16d1365dc2cd235244fd7f16d62c3cd3b2ce0c21e4bf90f1429e843c49385570a11962ec5b91f1a319626cb18df2fc23e35c7499d5b44fd7f0bd3844fd672c6879222da58cc78f32221924fc55cb187f284488b18b32fc578ab5257316d31a1475b49b2ce1ee48ca996b276508f91e60b330643d3b2d651cac9c21972ccb5afe5dc444b59591c26f8b58cbb7626c27cb595931a6f87d0bf5dc9113b3243d254cb597135a4fc9eb3a4447916d5cd69))
(k 7 15 0x2c62d8ef0508cb24451d5757c2c632843889794978458872f42fc698bd3bd691872b627c57a3213e2bd0f1e614209d8f24fc2fc6993f26c8dada36a26d632cc51c9f93b2ac5781b116414baa284488f29122da6185590f6754717eb4817e30c5957cdaab26f8af95b28e1c61c632d5f55c8d92301f4913e45e8e35a517))
(br 85
(br 172
(k 8 21 0x3aa03527a6f86b4a1b4a46c8c8fa1844ccd2ad6a688f8610df4eca3848c9f91f28e6f4bb8e372474b3a1e443c43cdf18f13f1be63d8d136daa7a2f630c328e923e1ee3a4bf0fa07f30670a46a485352321e4fd7f102bc2675670610f234a918b329237cb3a66292b98998df2e618f122d29f5384bfa6eae831eae9431862f44305717e63c650df27e2111865e8fa5ac3dc618df1475b55d694574978df18634c2843693328616587012ada4f4b926c28eb694d1e5691690792d238c1846f8e363470aba29237c3695d0910c25b4369061e54d0a11c6464a1a6617a3a43c9661a15741c65c4a1969634651470b32461f54926e4cc748b68e314250d4d694591335848b)
(br 157
(k 6 15 0x2be51cc7ad630cc3ad22f626c5b947246384b59890d28e15a43846f8e96256d0e95845a4b58384592c291ace07b11e1e47c8bf15e91a921162dc6fa6e38d5d)
(br 180
(k 8 16 0x1669b93331a4bcdc85b93f13f57c97ada14d1be4bd6d16438c359363ca3e48b92f226b384fcbd92f0bab591116e19e919375845b4979371867997715d22e30c2c8eda260b91a6ae8c30b22665eac21371f4598d31861a63dd4d5dc122ae8c322e4d8b88b31db3762cd6d3cc0be2bcbd5cc6f859d832e63cd3f51c5ac898b714727e2e4898f71c222c76c9f8f2246384a10b75cc1c2b697314244c5dd370bf26c798458df1e5b5575530709771e6b58b71714f543)
(k 8 18 0x10f5b489846d6b2464fd4d0c18af1a92c2b698948c59c5e9f53121661f46189f23ebb84397b1a647d0f08d88b23e5e97b57c6fa8e2465fc99a9a21e65c8995f23e04d96116d2322643c8fb6a535530b32a659c63cdd97121e37dd561c312384a383e98934287ada9f8658889132fcbd9770679c21e48b91f1e62bc26d8706d5fc7c9670b317e2bd7729a91a922463a4898d305fada1f53f26654d730af35634c34d770612ee9184fd8f0f25c4a39b5174bd8b74dd5d))))
(br 77
(br 72
(k 7 16 0x38c698b905ea7ab48b745c3a45e8e11de16e3a8e309f1f41ded28719421d45647d16e9baba1c6312b482dcda8bf1e69b9235753303791f1beae8d31d26183e93728607d2f47ca7a1863bc1ae3bc6994d2f5a506f93b13e5f837986af851c37aee44c9d97b1c658c6fa6e0df18647ca6abe4dc7197f5655d03855d22e58c6b97a2fca1ad20e31ae458f91be1e41c635c8b1beaea6635848c88aba5343b9591a62dc6188f8d33dcbb)
(br 180
(k 8 19 0x44c7084936a1c22e42c97a5c45b82c8b90d634c378a395917e45d7137c0df3bc7c98915ec786c49e9892fe44c9ba2e22699a8e17b1ae1f56d22e918bb2b22dc2f4a153432eb68a11c24fc27e448da22c9d8d717727e44cc5851c8993745cd309f1ae918f32cc1776d5470f748c5dd372e469417aa39721943e8e106f38caf13b2221e4bb0bb15e224a69372dc48cb683398f11653489aa61e6674a9a7e057b4a3c8a14ecbf08927a15e9b8bb16e13765cb90ef2a637cbf27614733a64c888495b4791972f61e57f5655d02cc798e31ae4445fada4dc3e8b696e2ec2c23ca761e62cc128bb1de5785794222205b1e4c3a762855b574c90890b228433a448796c43e8194890aa22d3d1921665345647b88b0f25dc5ba6e1ee3cc6f9112b25f8708cb9421e4d30df0ce64aba19234c5b95b1590792be56cb18b716d3d5c434c7988f2ecc3)
(br 174
(k 8 19 0x1ee1722cc648bd8c92bcb098911b23e2bcd89615dd473165349e8384579b127a5bd8d17727a63ca391f5ecc48c7b1633e4f48f8b70f25dcbd98929abfac617b51c9e963316534c38b1afe47d59063c5b2c62fd7b29a5848f93354c1e4a68a48d7266534c5b4a4f55b0f72c216d2ee58d492b2584c38b095b6947d0ef30c45a7611f2f67b8f31722cca68c92c2ab86594d1762e4c59b53621d22cc5d8c31e43dc6b8ef0bb2da62d6308b13b1b4bd9571765994d48c1cc3c9a517645c22eb68da2364fc8b9110ba56491aae5f8ab93b1766347256d3241423a4ab9ab2f63254947c0492258d1161e455cc796d2fc8897128e5342da55c64a366accd8b72f651cbb98b226d2afeaf84f47931a6d4376448e10bb15e2489d9612e255c7969458c699922665b8328b727658cb89b50925fc55c368f2ac84ccc496322c5782b85b16630c4928537)
(k 5 9 0xbb96126e4cc648e16c41be448a10f91171be338bb15e3e8c912455c888b92b21253d))))
(br 180
(br 184
(k 6 12 0x17716e2a65f90f19261c2f69b95b2765088995e4fc65d591471ee57c5b8d31663e438c5e98330e33a2f4ad9972ba50b4630650c9d8564c397a3e46fb6a7958d1e61863aa734a158d3d)
(br 174
(k 8 19 0x19648c6b8f71161c219eda8c48d74f4ad9a527650832c6b85e43c9f843ceab2e694ad93b284b91872ae6c4878e127e12331212845cd365cd2942598508b31a65349f9e60f3142598df2b29b89d91314d26e44c6b93f4cc8b86f19644465cd294d1de4fc9d9422cc48cd19bb1965acbd93b34aac97e13b27e56c16cdf27cc90792ee3dc44437db52b23dc6c5a529a5f90f0e12be5ecbba6e17e284c917b0e63cca388f2b6384a69a66183dc3cc61b4a2be44db127cbb01f42f87311e2ecf71ae43c1e53727cb70a398b29a2c870d6d29ad2832d472e444ca114722c5f8a38f31424cd5b27e13f246c6ab234a16117e3cda51e4c68a14ec2ec9d8a12b637cc90c5a7656c698bb17731e3d86f16e31a918f74dc094ce9a5384af)
(k 8 16 0xa196b1a645c5f97a5083dd6b11932c2fc3e94726e459230e11ee38c9b9431195ad591be4f8c90b58911b45e8d32c609b8d65f96b0fa7b9860d28bf2e67c8f31de48c591923845e8a12bc13e244f917a2246196e0872b244c578791163e49f1223dc6197608b2da67c7b8378fa2fde516b1be6d4ea97238451c4dc5f8de2dc878b6a464f89193b1be48857837859464ac827ce11c62fc5653f13b7948b08730e48c9b98f15e0af1bc2cada8b82fcb19ee075196d197b1124f8bb1662bcc32f53d)))
(br 174
(br 100
(k 7 14 0xa11ae91a8e3521e5492be21e2856318727e2ec2be67da55243cc35d4729257ada15e17b51c9987959cbf9730ef17638c6fa92ac87e42cb3a32e5ecc38921e4ac9630a131a5c43c9592c6daa6e1ee3a4b8868c749771e4c6a9256cb08e326e37c16663cef0d715b3bc5da1e4dc6f86b87d3ccaf1f93c2694ad9492853b)
(br 155
(k 7 16 0x2ee61c998b73d25c4708bbb1258461c9f8f763457c5e8b89b113b65cc397763470b6a3163ccb089d9595dc5643793f5c4a3862c74aee5c49fab65fc48c5db62d293e2b61c2704a4a46116ac8bb84593b2eeaf8e112334db509dab251c30c3d8bf19c30c490a3ab64ec3d922d29421d22dc5dc9db1e3921e55931a48c5c9b50e169436a0ded2b925095e1c22463dc5d8df1e48b9b11c61c2578911422ee1bcb18b351d7b)
(br 80
(k 7 19 0x2b22be65c30912704ce97109190f1be1848933abd8f313f33ab391f14727e61da10ce891892f09871231be1c665c878e91e630a7aea9a517b0718b91de34d471be4ccd0b4aad8bb8f334a9d8da8af0b306f186684b597f33a5ecf0a4624a922460921f5492a62c69fae621e4cc9f8b9ac621e6253d1e634a9d8e11631be4ec79a9217757c61c8fab221e9d91b17358cc30c79de1863cd8b48c91)
(k 8 19 0xda5b433ed28f2a4860d4731663c9e83588f23e5245d8b626655cb31e62d62e4a395b34a32c5d91b1e6bb94d48c8785d90f1be2dd3f022cbf97326662cef48c55c1b55f21e4ccbf5641862ee60c6b85e2ae59a4643c1ae9190f61c6f8e34ec32ce11b1077ada62da51c21943ccbb8312e4c693d1635ec5bcc398f1b12f646d4729a47c46d77039eb695923e61da51e434a921b13166247f0fa2e47c8eac0ab39660f927e3c91f13f3a4b183c91f2c6124308e973419d2da5854723e2ec9f95916d734a68f2ea85db4a11e70a1e0cf8f21a5491a64fc45c8f93f1e63a4bf149564328b95cc33ebb9872f662c1721e4b6b4aad8b697b27a5858f17b362b398d0d734a2ec7c85d8fa30c70a1e9d95e2da5fca988729a44c618cb0cb186524a398719f30ed28d729a9190f27e384798bb1be38c91))))
(k 8 15 0x1330af5bc8b96b16b55c3a48787d14919216491942b18ab88b23627e709230e926e57848cbd2858b06116e2ae37d8f2d646d771230fa18448c9f24426648cb09911be2dc2c9222bc244248897a448c9b9b912257c6f8d68af286d28c92323e887923352644ce8c20f71de9f95723630c999235ad5903f9170925f8124a14645bc285632c2918af0bb15e45d3721e21e2ae5849b8b724643c9f1227c830ca11572366c49d92327c57a920308d32865edc92844f91b5c53d))))))))))
(br 106
(br 172
(k 8 19 0x2ee58c738bf9632769b96512e26c6b8379771872c69b98634a5248d95f2f635cb697e2263845585c9492642acb29be1167489717e2dc378748ef2a615691874a8e137164e10de618358e92922fc4986f0a13164f46f8e112e1bc749864d9a628e73c9f8524b686f2ee6b87497b2ee419ce48c698bd8d32ca37c39d8d1235dcb911331a21ccb1cf2d2524c39a52465097309304a1d4278a113b44c7493326c2765fcc596e30c11648da52765944d9721a64ec918e12853718d1365dcbd8d316748c20c9f8932665ec4d9ce2d65dc6592329227648c998e71956d2fcaf0b726e5ec8793b1ae2ee4dca48d295f26e4996306b5ec534bd96326e5f8b6936739762e648d1f)
(br 93
(k 7 19 0x31a3893d0b24fd6d1321744b82dcb5abe27e35c87ada4442bcd31112d635d6316315e20c9d8d737aaa88b95f2c634c6891119635c87b4a7184384398f27e27caf8ab1325f9ce0970ee5dc3d96e1ac5c8d330659cb58ab21e276738c35ec8f88f96526e18b5ec9ba7630cd28cb3cc1c6578b693e45c9f8d30f322222cbf1862be34d1316329a24c889ce47c9b)
(br 87
(br 155
(k 6 18 0x2e66a4b19172dc3a4b912662d1303a47d5ecb19650e934e634e74ec6f8bd98b3bc0fa9daee48c708c31130de26c3a97e1565cc3d98b116246b185a47796e48c5fa76384a1)
(br 143
(k 5 11 0x1d23cc9194106b8c31d2535a10e95acbf10e37caa97b)
(br 67
(k 6 15 0x44c4b8d333a22212cbf09d8b728e3bc738fe33c888752e43b8e10591d24184fcad9c22e6b193b0659c2379422264ec5f8164e127a2fc8996332c32cb713b1963b87091320d55)
(k 8 18 0x16d07498d2e450a7634c708831960f234c748c31960f2918e209b1c625c419c22dc65cb08e11e634c30c798d31729e8f23a428e63dd52e631aaaaf6624384bd8d30718fe30c7987559ccb58c33213c87a7a3a4b499d59458cb9839d3b2e61bc8b93f14958cb71a630c70b4a173524b68b69552c6498698e72e65946946987b2ca32d8f67434cb18e71bc5fc4f8878e25ec6996314732d6113b1d25ec6996363458c9b44c22222cb91862ac4197712626c9f8d737c5b4445330861e63a86b85e44c0fe798e958c738508d737c276778f32663a46f8e706f9655a4878e95dc4ec459671a63bc6f8e9524194b19651e64f41beb696535c37c6bacea083bc73a4637d5524cbf0a39892f626cb48d344c30ce924627e3cc499671d25dc918d72fd4d))))
(k 8 21 0x37a46c338751161266a55f0932ee7788898d2ac26c26c972d62acb90d08771672ee4dca3b4e1655f1de44c2fc4389b2e4559861564dc3791f59426c8f93703593620c718570fe5082ca9d9330fe5f8e726e55af60592843c8ef172594b686f0af9372e4b68d744c9f93e28e5dcd39672f628e46c3c85d1ce2acb933c08739a4f4593321d4a10f27087494726e48c6d4d285fa263847494214719e3a5131be558930a090f44c458e70de2fcb705f913284558e124624c7486f1de2dcc3033c7397b18637c5fa2648c1646f85d3847485fb7a1c2a394226437aaa22e2e474ada0c32e4658e125c0a38ae1d56326e5c8ab1c22f42fc5cada30c498738df28eaa8ef0bf1bc9b074965246618bd47cd3))))
(k 7 14 0x7647590f0b72d657c7799e4dc1061bc4d86b264d3246093384b18b317e4c47783848cb46b595916e48c6b8ea13e51c98859ccb13e35ce31de4ec6189d8352d2674b09231de4c4d08918cb114cf02f89b0de6993b0a32bce10cb16e26c5f8d73ad55)))))))))
(vacT 70)))))))))))))))))
(vacT 131)))
(vacT 129))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, false), (156, false), (84, false), (66, true)] (rootF 4) :=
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
(vacF 78)
(brp 74
(vacF 74)
(brp 194
(vacF 194)
(brp 90
(vacF 90)
(brp 156
(vacF 156)
(brp 84
(vacF 84)
(brp 66
(up (br 92
(br 160
(k 6 14 0x7c86a46f8f91b631ab191f34c3e828e6f89316e9e85d57c1b66f8f31a958d6d09e9772bcef16d3aa57c6f88d1670fa50b42694d5)
(br 70
(br 104
(k 4 9 0x4845f9a52b24c96d12123e2cc7388f25c64937)
(br 154
(k 7 19 0x13226e1b4ab9a10f2ac827638c5089b16656cdf1764cd593420996945d87927ab885f95d5b4499822b24f450c8f9be1762646fa663724ec74ada34a485a13222ba634b6926488b696517e1424cd5d1591d248d2122c57c608c89228b8738cb1d61652b65647596d246578cb484bd)
(br 158
(k 8 19 0xab43cb2922ae9213724dcc89710918ef286609161d558cc6932464484ac9651de2b24855d02d98d1472ca48879574908f909b166594c6ac66fad21952d62ccd49472d222c74abab68b49373726447c8b728e4651710f0df0df6a4ac93159451c7c8b696557c654b6a2e22de12322da3acb190f48422eae90f10f2e2cab1a1be45c7796d1a131a5eccbab22ba6c4778b75c41c66cc899632b250c8b1d637d655a40cf24645d5d242ea9e508b8d3574b8919654a108c959654b133413248d212ba5b4b485a44c93738c8c8e91ce3bd651d65e848c8b8f71f23a438c7b8df222b28eb334a7)
(k 8 19 0xe7192af8b72fe1171e6b98c92beb183c2324bdb3a123784ce9131de37c8bb2ab38918ef58436aac9175a42feb3916a385b8ef2e699848d4727ead8909572ca634749b128e58414237cd88e91268993f0a11262dc999211d2ac8971822b2174498aca6625c699662d22dc6480acea6e1923a42b261c74b4a5a46489716ece8ac9b509188e3045797e30e48c608b739c1be635b159411637d9d0f2d485d8b716657cc959c4dc3d8e712648c3a4718e7192bd8b758413633c4989734a22c578b73bd5b4ec7085b8af9a71962dd591e6384498f708f23e43cbf15f11645c5ec91ab23dce08e751c382ac9711223043ca7622e1e41c8933a431a6087921e21e4fcaf8f715e6f8e922ef08ac93b326584bf838ccd22c33ca982cace15e478669666f8a39c116e48d171c2b486f85d93b1c64d8e93256d))))
(br 80
(br 106
(br 112
(k 0 0 0x0)
(br 72
(k 7 14 0xc68ab37c37d172b22261f48b92306946d9beac83e92369d4704b9be1f45b88b84b24657a6e19a9981dc439a69f8ef09f99a16e2e9230c1564d495b27a0ef6d43e85f2b6b4a762ce57cbf95b2e64dc27e5642a9be9eac6ae85647d22e27adc8ac9a97d4352c68e9694266aeb4264535)
(k 8 21 0x2b244c32d2109097158cac93b12309b15656436c2c99a484df5a410e2cc4d8d319a2bc6fad28ba7a07d1be43cc3ab210f0f27d46587f44c19a89a8ebc8aca7a17b1231e6755594f4a9ad20cd34c45c6996e3bc9eace5cc27a89ab604d9821fc6687b15e0e30fe9096e34d1334e1560fa34cdb16eac9231131de5ecf70cd1be2bc7787b03eab22ae564bbaf2fe93d13d5a469897060a26318ca9b8698f303e8b716cc14fc48c3045bace56c9f83ea6e1be9eac60ab1846f89b34a19e1843fad210e33c598610df2ae719829daba2c6564484484df22eb49570b393d2c6668ab24643c908990fa3bd5d0c12b60ab07233c918b11f4748d309aaca6a0b1aba44cd324243c8c8ef1ec4f4a19191230e633cb89829d9162ae2b22d222cc11b53345a4d497121e694ef57533)))
(k 4 9 0x54cd31364646d86111450c8c8c1162ca921))
(br 154
(k 7 19 0x649a90f21324ccc386536a0fa174daabaac805537c998971161b4b5ab28c97111909716618cb98ab1332d62e8738ca0871b63ea32b693d5d4908d08ac95736a32b4a08a2ac25c559b519436aba6085e46993d634132634588fad2922644708738af0ac8faba83e8c896117e33d8754c39d650a991f3ad6d1c60cf2bc5582f91f17e33ca70b69d636c6a92319e2fc9312e2be5b46792322c65122384bd)
(br 158
(br 60
(k 6 14 0x11731650c6f95d3223225acaf8f712e37c551de9086a8246b48f321e3ad712c46980aab484387b16eae9aa694638811d643c9b15d29c232ae85b94e20416e2d91618c1be29d6921e4d8eb2accd)
(br 30
(k 5 10 0xb58b72c63bc4b8a18ef2b2608d30b71366c46f8d8a7656477aba26426519)
(br 180
(k 8 24 0x718c105b34c918bf0b732e12e24c9d879b2e458b357438d171ce16662ca196b48424cb59d53bcb180af5744d95f1de9b91b27e558d30e309b99a69b1625c7586a8ef2fc7387995950c8c84c4cd1d6484c10650fa4656359419a48c908bf1de45aea0ac93134c77aca2fc58c5788c8651123bc4d8595c4136b198d0ab5c4ac9820448cf23c3e872194b38b35742fcb595d2364dc87a426a9be13b0cb8e30fad099a2cd5d09b11e2ccc12c65d56d1651362c65b45b8eb1de4c491836c678b12464c4d316e3bc5f8b59172625645ba863ad65334a7)
(k 7 19 0xba854d632ae020cdb1de37cb3b62744690ea114ec9110db13710e48db15d55d334334d897a204574af88d95b2862cc228df5d4a386a90f0db1be1063e8b322248c54c599235d55d28e3bc5e93b6c57115d06990f2863a49b0b08df0fa464b38d5574908aeb1a558a18d22ba4443e5672863a4a3087a42644ba96216e1543f8b694359477834943164a73345d4ae9190918e9694b8991484bd0cd4c465))))
(br 112
(k 0 0 0x0)
(br 180
(k 8 16 0x9d913316276b38b311e26e2f64cc55a264ec4989984d8ab07a898e09a54ec4b8930759d0fa066a8e898778bf0f2334459874ecb708da760fa34d370ab59c34c9312eaf82cc4b8ab126324ef2be9f807d2764cd9d4dcb397b2ac22caf16725c0fa2f45f96e2cc458db1a6498651e62664dab2079246bc8e7034ccd1643e9231de558448918e726c8787f2cc1a63c91e1a622cb701e52321e2dccd1225783c92e24c57c5b8d38b72beac82dc471b624c1e46f95e9d9532fc5e4598571c61fc4fcca9b513f7846db2e1e4918ef3256d)
(k 7 16 0x910cd2d6264888db1d2b1a7e48c26448d791ce4dc4b8af97b11365cab382a3889a660e31cec59c123e11f5e5470132c58ab26648ccdbfabca6e34e0f71e648ccd8ab7f5795cc74ab20e926c4490f0b08db0fa4c9223053b07e5d91f262d792ae584ad8e923e3bc488d324c23eb09b51d25e44cc8f91712357cb9ada09705a24c678892dc7d1e451c16e9b86d23eac9a51de0b687945c37d332f23a49b334c9))))))))
(br 157
(br 94
(br 154
(k 8 23 0xbf6f4559a536217e54cbb9321f4c69652f67589b15e28c7b8579aa1d604693d2b29b987246ae8f121e5789703bcaf0d2ae90f0af1ee9f9562ae43805355446aba4fcab86f1e27191e11a08715e4cd5d0359653ad593246a8e72265983bd332e2594989372be4f409927a4684f5552acd51923a448cb28af1764baba1c67898721e4d9820e726c27e308993521ceae93d2fcbc99124406f1222649faba25c879826d8998e92ae4c44d8f122c0fab58c11c628c458878bf574cf073aba4fc39c8799e538e1)
(br 96
(br 100
(k 4 8 0x224718ab0fa0358873bd3311236c9b0ab13e3c4b3)
(br 77
(k 7 17 0x2ba5e427c19a15c979de38d331160d52ae38cef25e418e91e2aa811a4f4789aa1f45b9323a4458a759426e3e55d1164b8b4a1e2660870c67186a9de2bc348450ba0578a388a4bc4385d354e34cc4f8a75548789b8a727e43c8c8450c2b28f12ac2444192f21e25cdb)
(k 8 21 0x4599a2bc489655ac0bd8ef19a224af1d668ad255c4f8ab0ab17b112334469230cd11655ad255c4fad616e2361ac8c95e3343dc448cd11a1d32ca9e8892f24c9c6b18e911310e3dc498ab13e10e27d691e22d23e47899a3ac74a661d63444c8669161ce4c44bac61de1d63c44599a99833477ad219ab19332dcb35541a51eed89de36c2445b8ef10e36ce70b313e11a479a94dc2ec718870e72461c4678912347588b1262244f86893236c344438eb1323dc4f96e08a65c719131a23a4758e72cd5519d0759ce48c16c7495f1223acb34f56507788719ab49331161221bc4687111236c0fa1bce31d62246696e2be2344f8711de59aaa13711a22c59a7ab295607795e3dcd525d5d12330e4dc879192863a47580d670d233bc718eb0ef0cd19e48c39cef1f48c90f0e29e897554a7)))
(br 117
(k 5 22 0x2444180fa4c4a188d1d26493ec388b112344788594a994e36d0f16e14e3f887ac6266598bf1de4f45793f)
(br 153
(k 7 18 0x438c91c327cc58bb0d61a2ad8e3038c5bb62c79c90893923458d3dc1925a4e31a243c47b0e2cc3dcbf1160ef17e578a98a3384459d22447c85b8bf3c427c5b84d9561f427cb309b0fabd83a4af1662244584d8298bf634913340e72f62acbf0965643e9132222347095e2d23845d8708af11a5b8ab12238ccd574d5)
(br 159
(k 4 10 0x5f88f21e564719790fa578e110f2c2384cd)
(br 177
(k 7 16 0x5042365a4b311623c43aca5b42cc5b8739362442865786b2be4644d8e91661ce5a56d554d519211626c7489188d1d22dd3d3341672da5e4d511e33cbb1663842cc718c93355d02d6b49aa33426c648cd1a219a26cb312e232578668af5ac2825acbd8cf3556d554f10e95740d519e499e2334f71b65f87483e4918f71d2c788b0fe33c878bf554a7)
(k 8 21 0xab9712d208715e4caca2d202497731ab48f73444c89f012eb49a2264af2cc5587b96e26ca0aaa6a8c90f7236584b696514e43c0ae5a44191b38c558b706716e2acb30e10db2247792329c23248c7b9b129c598f13448786792f1e23246a8ab1f25783bcaf92321e4f8f91c236c5b8579a226d5b0ab1ee26c598c919e61c6a8f12fd553343bc74838c48cb715e28c4490f3847c8cf17e36d5508935433c5b8af17e40861c8d9c61127b8cf15e2cc6d828c5bb6236c7085f912379921b628c5f8f916638cd10052aa93d362c788d19caf91b0bb3bca08cf21e0871a211a564e31c26a8cf2bc354971b60b69a511a498ab2226a8cd0de33cbf02fd6909633c468871c2579ce48aba11a4644d8e916633c111574e916e464b497e1191ee709a22d651c3344c4b728626d553c48b)))))))
(br 102
(br 104
(k 4 9 0x7b96e37c608af1663cc788bf)
(br 83
(k 8 18 0xab292234c687f2c66f86f01dc3f9230de27d5d08b5a47c9652ace105745d2ca5595724615931e3e42448db3643ca39562bc9191a3bc6094333c1b42c9472ba50c8d8f705d2840ba4f96510e46c979632ba5d87f36c464999691d643c2ba5a4999c246c7b9122346096e18d22cbf0aa9652c66f85a4b286f234cf1d648c31a5b42ad551428c9b62b23acb69235743f82ecb19f24d8bf0b119e55cae9231d28883dcdb25e33c5f88d2dc234588bf3bd3d)
(br 95
(br 69
(k 6 13 0x23c4d8df1ee2ec358e908d1de1ac748aa9692f2aea6611a2ac998e92845744696515d11a3056d16b2fe5949e9de464599691beab9aa16b2fe5e440831a575a155437942778b7146678eb)
(k 8 24 0xd667c3084695325e1a4379de2cc758910a98696341423bcc79aa918eb1661de15e54cc91224446f5746f84d89791b2ae06b37c748b30e66a8f32845d8284919194cc6f95e4388d8eb28c262369571ee1de1ee6bc448a30f2aa93f21e0611123cc51aaa4446f5749f09999f12f2844889b5549e86f95e4fc3bc354b09770deae9991be58d7b0df0368814cc6f9635549eada57c8c9115a42b211a26c7b8f26c41692ba468a11223587f1eeb59aa0bd9191ac9b3242ba5848c9aabb82baa62baa482ba5a58d149564d557c26c8127e2d265c234c69595ec37c0fe6f98725e3ac4f8f7325554cc27c6f2ac2be3bc2da4fcab354df5941643056912211b0f22445593d0fe378a3574b704189b0ef14c3786aaf62049f14216e1e4871311021a4b31462ac55c7f232788cf))
(br 69
(k 7 20 0xae88911a4fc4641b42da463c49b1d236e19ccf0db19eab8468778f92f23a4c39191be4d9663ac0ef574bc8df2ae6785748d0cf1ec4092f1d237c8c96619e5786d1d60c66d8ae86d384a116914255c634379870ef1ee23c449871c25b9571f23a4758b314714255d5d555330e926e4646d97616e5747491b26655c6d93d28c58c8d9571be58803d97928e57c7baaa70aba3a4998eb32a508999661c25945da861463851b16e4fcab)
(br 80
(k 8 18 0xb49922ccf28f307f21e61cb49aa4bd7131a19758c8d94934a9e86d1c215626c3d8cf11a2bc33c7099511a1b56918f0ae385632ae2c63bcb30d515633c33c598af156c6830e8c846857999156a38db5c4d55a458c8d95732a234b14f4df0cd9361bc479230fa3ac318f31b61371de43c6f9aa0ef21e3e8df1d6c787793f3ccb30e31531fc6f8610378e919236c759795243caaa1d21fc878eb15334208a4687f1466f86f5ecab0324878ba48c55aaa4446d9760ab3541aa36c5587f1ee4f55f2224fc7490f26c26e43cb33bd970f72f648c879992ce52415c1746a859146c78e286d88137d931775ac4f88d554e10df0df32e468f303dc7996b2f237aaa7086a8df3bcaf57448ccb971382694bc90f2b63041366f83bc718e963c9795e0c10da57478897b1ac79560e92ae71b0e28c5a4979233cc2ba5a4978e93243c97607793e2acc3887354b355533)
(br 77
(k 8 19 0x27cee8bb0c63043042d9de0fe2ccca8c1087306779535548787b8b327e2aa2bc718aaa3243c7bb1e0464b68922256927e57ab611a2bc7b10e6f8bd9610ab953292b697b25e61c51c77864b1a8c90f1eeaaa6608131a54c5181f55514661d5d324f3059b1a0913cc4cc32463d33112579de28d5d1d291819214c7c8df25e354d6a66aa90f384554db15330e4649790f1ee1de3dc1062b8aa8d51923bc5793f56c43d331763dd5d1f4b70359471112369e84f8f770cdf0fe0e1362aa9950af1aa1ac362aa9be26eac90f5740c12b26f90f25e3e43e58d2ba2dc74aaa9991b07903e4e298d5549e95f5a48d94337c99b0ec78194d29592be304998e921eae91b15c9f95625e2dc3d87f1aa3ccf1)
(br 81
(k 5 11 0x718e91e615643c91aba1f4af2362dc0f3156468b7236ae9234f47893f)
(k 8 25 0x1330354678648cf234a19371d6c78f32460df1e646b0e0a391131a6f98763c648eb4648d87f27e598db06490f0ef2cd5d27e5b8574af88d11b27a4dc469aa33c9fb1e718f1169232354368f723648c9e94927e43c1aa5ec7b93721e2dcc912261c91aba5d86f92321e0c116e598df0574918f1232608b70f613cb330e38c5d9aa3e4798e15553327c192ae9690599de37c448da43c678bb0a38831be2ecb34cc3bd5b1e63c4718718df0cf1c64dc918a63cc48c8787485998731a38d554cc832341023e45ba663a46f8f121e3848f2bc1be204708354d693713e708df07f32457879182ae9c62d23c4758b72ca33c3f96618d292aa88122207963c2ba6348db1e11c8f2ca1ec3986b0fe598e91c2468878c38e11d22dc23c4f87d1221227086f1023a42347c8f11d61bc239663245bb1eaaa664fcab1192c6654919490da55c7c96511918f2cc6d8ef37cb1))))))))
(br 112
(k 2 2 0x748b7)
(br 174
(br 72
(k 8 19 0x1491b16642921b4892b25e51b1352be9f84688f1ce27a2fc778f91ce2b239c7793f10e71846967594ab30426e21c5593f11e7190f2822c636c4d97e0fe0fa5049b3ccbb133132554e91a21c62348888f10e43ca09230df2d227cb69131ce21c469821de3a4076498ab0fe1d2bd86fa6a20c8d06f98710e48d554f4b68498e710637a1d4d388f27a59d6d5046d4ce93d0aa99d2f249ada5ec3bd6b07f21c888e75a4bf0930c639ca387b0fa6885b49a94927a5f82fd6937c719791a24dd592bc38c2a8d10d111a579351de67857c77b321b68d8afa7e58c13657c67b325ec719373525e4565a50a9aaa565330fa6089e89eaaa504af15f15927a36cad9bb2f21f4af8beb49420fa23417643c4f89b1f4a08688af1368988d39c1f44690f3bc5053310e2fcb7)
(k 8 18 0x9f9e638c45936344738b68c91be44c3688f27c2262fd5511a3241921b446aaa9993d2bc1a227d550b65b81f45f8ae324448930ef1ac324acaf644c1795b49195e59430e21cb68fa718c91b41ad2f2c796710654c348b713eaa9594cc30e4f45b8792bce72ac16d2fcc3a461332fc2fc3c995041234898890ba2dd6755444c64abe16d2345b57b266ac8aaa7a1232264daae598478b31be27cca8b703e86508d23cbb98b2f2d283eaaa3249b0c911a564af4dc444b392319217c2e99534a27c3c81e47d2660791a4af22656462d9533a0f227c89b5ebd84dce32ce39d5f0888970ba324ac88a0c92aa6f88313e3cc6889724649826c898fa39c5f8f2b686d8bf1131b62fcceb2a17c498ac8e72269985b0f25bad209b9231122342b8f31de2fc9b55c2463245b8bf26c5b1694cc37c48dad31a224678710892dcaf957554a1))
(br 96
(k 8 22 0x27a5e42925c53d0fa2bc2ae1261c4318ef1563e93d21eaa97109f4d4df27e0af1421f244cb32ae21c9a85b8ef26a3eaaa9981f4788f719e38c7c8691562dd552e2156b39432c20ca9590ef10e3ea6646d552865c49e95eb58a48d68ab9f215611477b325245b9352b2aaaf2c682b26647c8fa2dd8d07d126306ac98d15f5ac5ac9190f0aa7ca7ab486d95f2463bc7b88d15e2d68993d04b97f4cc878bfa6a12eab81929995726cef55413326c57aaa4f4f10ccaaab482f23bccaad243c5b9711f446b4ab681f24f43e8ab37c24646839265550a188f2da4f8b114239d3527e29254c1deb68978af1de469531422da4f8b7555330468f963426c7793311ab68cc8db2fc5b93d5a4910348ca60c5b90f0871ee1b56d07d0d636c4c8579b12b2b4922174d1)
(k 7 17 0xa08b124424458c229411de5ac9a9329e97e1134ccb70282b49354f4bf11a458588da1d23e85b89a95e678b494905fa662dca088b5549a93f2ac0af58c7793251ca48af9495acb688993d2da5055527e4d4ab9332cc17b6349795e2dcd1))))))
(br 94
(br 154
(br 112
(k 4 6 0x1b644c34c899363bc578658ef2f228d55)
(br 72
(k 6 13 0x7593f23234c789170f11b6738cf13f2663047596617e3accb0eb246464788af0c234c8b84fd172a62fc6d8a31d6739363bc34c3c46099e0f1182679324fc7588b8eb32c55cde89b27e1468bb225e531)
(br 152
(k 7 16 0x2d655c6c4baa7e34c6580e334cbf87518eab8a345c8793622c45c5ec2fc5b94d61c9e9362bc0d6c39d64c8c796f09eaae3ad9937a0748e322e6bc8713621e4dc918e922d5716b3326c4b88b5ab24f53f16244d8d0aa8c938c3a47198e32c698cf1de4f4d892304f8a70c927e2db1a0c654c91aae3ace7574226649471de66458af21a632c679471d61b1574b594328e44cc95d4c1)
(br 87
(k 7 19 0x3ace716e24c0d2309560d2469230eb2eead96d23e2b231cd48f130e3dc748eb0e932445cd488b14e38d430e916e38d5b0a71c617e56471ab6b58788c92b6678c38c72b633d234845dd0f17b1d631c4486493e3dcc89231832d61c64855911227cbf8f72461d63245647b977634baa8660a6610f2e6644aa9792665b4c915d21e485131a6a38759470c90e91ce45d593053f)
(br 117
(k 8 19 0x47c0afaa63e99247c694b291f0c596d1f4c961c10e16eac99236c7386d8324570d2558831ce3e8a73055d1e20ab12e3bc598a391327c1d23bd5554cba8e732533026e5ccaa992ae90f1ce29cd29826a57915f30e3a454cacaea36c43c5887784f85f16e5d56d2b243cc91b660851cde90f29a4f85587d2a63bd333c56b06490f19c7897e2262fc57430438d5f65c4fcae85917e5b8931461c6574c997954c304c89b6ac83eb524c86489914e16b23e264c919c9e844c1f4bc9755b438c8f86b564c914e608b79212ea1acf117e63855429c8f8ab1435b4d49592244c8b109b304db1e245818c9f9a90de6c43e93e51c898b714707d266a9aea28c44c879475e4cb)
(k 7 15 0x9b8f75d46d899324559872be25c878cf17e19e7380fa3169990f2acad91e1564989985f3a465823cab13e25c3597b1d23dcb30879a519e21c3493738c7494e1c62ac2348b8c72de61c4b8e926e478d317b43c9b08795919e54cc95d4c1))))))
(br 152
(br 158
(k 8 21 0x10f25e51c61cc899f2ae39ca3ade3ac57822e51ce91226447190f2ba3e4cd1e23ad7b08b28e504789171f239cd310f28e4bc8b8f91d639d972e21de39c3a4638698ab18f38c748e757475aa643ca38a3aae4bc21ed899925eb19822c639cab8bd8871963bccf1a61c49f8758e730e504b8865575652da19e664aa8788e764445c7397e1ce3c4d32462aa3e4698b11d6b18a69232f68783bd572e258d5d199059196408691d63a5415d451c698e31e22ae51ce72c60c139c2d61f52f33646cab95d22e39cc799e48d650e32863c473850c8733c45c778af34cb18388cb505752da3ad69)
(br 170
(br 69
(k 4 6 0x1d238c9b8d30e317e558c396f106574eb)
(br 105
(k 4 9 0x6b42c9570824d8308412ae32ce11c68b8ef)
(br 95
(k 5 10 0x2446582bd331224d83393e16b0ba5b51725e1bcab1590de5ac3f88d96348ca7099936448eb)
(br 85
(k 7 14 0x611223ac648488c115e3e843c579c63ac9794726c5b8b311e1c245c488f1182658338184609c631c9b16e2ea758308fe0c116ea9b322347894e46c2461823ad330524bc9b16623c384cb1335d40ce21c999c2538999e22a61bc3f92f45d69)
(k 8 20 0x579691123d8bb19623c488c12a614e2456b19e077ad661c5b8c119e12f384cb1d65388f122878f10b745c64812243d6b3bc5b8eb0c3ad62bca999926e45ce107c8c95d4608af2469993e0c12464f8f91d23ac8b838c51992a982a66ed7b31665c75ad26653757429c15ca988f0af18271a6622e488878c38c113e2ec4891b3bc67aba1de4dd9908f15e266778a71c2b4851ca7192304488bb1464bc5b9d62363049990f32c8d08797f1d69b92f0574c921e48c75a6eb48749231c23bc9b90f55c1d28b90f246575630b48c13247c917332a380a40b65b87f1f429992a98376304ab8e91f299a461c6a98759ab51c978f120c23c578b70611c632c758e14cc28e61ce12d22dca72349b)))))
(k 6 15 0x352362c68f111645c46c64a860ca2c4d31225e4b683c46492f3426c4811c203517e1f4c94cc3c41a87d22c184a704d9924495d1f22c575)))
(br 117
(k 8 19 0x2cc7792f61cb593f1165b4688bf1e212f324588ae99108b6c4589b910f162b4af22d26c49788b14e1a458b160ca36c5fa3e0bb9331f44189b14664a8634478aea28e4bc6d8c10b71b651c8f8419474cc24271816d75182136a9a6615f106a398723eae93e648998e91631964bce123468825e1986f1f44488d08e07f2ae21c278611f44918226657c9b2cc11311a9b9c23244f8ae97713e61c5b8c929a50c53aea518338c1051cb991f0d250c67384a70671822348317530e30451cba8db29c9b0914bc38427cc14cc0fa4d8b72ccab013e1bc9796f19474883384ab22c5341666087f4ccb18a33c44ccbf5545540e917e9b96328e6a4ac93f57451c9f8b15acb68554b19a91f45f8e92da8794336c5b4c394717e6a4609ce30e5b5411963c53d)
(br 77
(br 96
(k 8 22 0x11aae857c3349795e21c234bc8c91a6b183eaae15e6384f4ac9564bc6991e43ce30cd24636ce915f26e25cf75540e916e8b90f33464aca19a3e5690af16e27c6a8931324f4f106a8db23e54cab12e3249f9591d20718cb15e2dc4faaa4f46999a565175d40af2ac6589751c8f93f1923a56d0aa8d521c6d86d88f12e48487a2627c5b8af22c1e243c74a7a5381564644f95d25e2323c56d2b28995324608722e43ce319627c5b8c9335554cc1e54ccaea4634c07d65d3330e55cc92be5942292f0a75dcef)
(br 153
(k 8 20 0x1212ea5b4748ae8af1592ba51c8b2ea61c88a263848c8ef0e31de3843a43eaba4643bc898d51f23a47191725e25e5f85b8bf1e24bcf70f71835b470b0e2423c467d8711756d590bf07191a4bc788b71844f88928e45aaa36256c1de0a463ada16d5a57936256ca19923dc5f8f90a38af384ae9710e30ef2b238c9f25e648bf1ee3a47caaa35575038e71ada3e4ae8e92ee1d2204bb97e18e48c5f9b12aa649595d42fc788ac8c717eaab0e1c62dc7091922d531792b63e4919430af1162fc0e15d461564899870c93562fd2f16e3e478aaa3540c717eb695924618e5baaa50c8915335a68ccf9572de4bc5f98724616f5d49795730eaa93f1e2354449de244830b795d3847c8b78f70e33562dc65a8e28e6ac7ba5eaa8229aa2441ee0b23a57517e45d55204059385551aa24474ab22aac38aa88f28e2aa354af50ca98f10a38cd8f75d54d2323a53f2accd)
(br 72
(k 8 23 0x2d20526988d2363847c8bf09f8e31fc8f8af2823bc4982aaa39110fe2bc5b8aa9772268b9c63bcab09e90f44c5dcc391b33e44c9f99a418970e327a2dc898d312e2bca08ef234464468e312eb180a4d523e5e430ab227a1549f88f12e2bca317e1c219a5593f07a2fc4b8d32826d84695327e36ce75740570f631c148ab13e46c5baaa6682dcd5504f10db1ce43ca69232be5b4055aaa7893d11a44c419c63e473a2e9089e9170bf12636ca981f487aba36d3d44c99)
(br 160
(k 0 0 0x0)
(br 112
(k 7 17 0x43c6524623414e2354d5748c819d752d231636d372262ba50c6d82ac87aba50c9b8ce2bc9194e0db19c5b8af45c7b8a398722e2048d0830a722e2353758c1de8795715e3dc43d872462354d5540820fe2bd5d2c655cc6861d372ae29aaa114d30d32465948b)
(br 76
(k 5 9 0x468919372ca575211652de4fd3d19245c29aac8e932232427a24cd516e3248b9e26a513)
(k 8 22 0xaf4dcb191f2c2464ac8ba97935a704c38e32c636c5a42b96d1c646c6da8eaa9923dc748f91aa1ce0c938c748d5334d495929a5b52109f9472f657d6d2b613e564d88c725ea18af92f16d35a1d42dad21fc0fe4f85b25e54d7506725e55aaa0ca21c2f8c711e59410c8d8c385f236648ab5549e88d20415663c46caba8e4f49782b92f31c5faaa7483f83d84113717eaa9e269850ce32ca5fcc391f2b6464918bf1431432f663c1a61488f11a409c63a4918b75556313713723616ca392f0eaaa8d305f95d3624bcbb9635543d9d2448aa93d2ca21c3d88f2326d8d51f219a27a3e4550a19473349b86917e698698f125ec3831c648a38ae1ec5b8db335632b28984f5132b251c39d6319257a2e08317e3bc890554a19752da748db334788ef4f47394e08f28e234908832463a44f4bf11711a225691f21a62c69e94d27e4dcb491716e6a9193344bc5388f15e2fc5b89f1aa0af17e2dc9199aa693d3c48b)))))))
(br 112
(br 102
(br 178
(k 6 17 0x15527c4688b22e34c0c2a688d2aa558d11622ba4fc6494626e11aa695d29c1a234c8d1160d34dcb594319622d552ba3245543f95f21e2bcac86b10661cae93714e34c6593f2ad69)
(br 83
(k 7 20 0xbb8f91a236247c44cfc8db2b26c57931650c6500cb43d7515e36d472864cd6d15310e5fc519bf1062bc6d99926eac91310f15e4dd870cb62c7b86591a19636c3289988d2fe5dcf70ce55836d3728646465ac62261062bd690c2224b192f22d55)
(k 8 23 0x1a632c5589f9331a6244ae96d2f2184c8827d333c20a1a111432b25b5332ba62ce327cc91a6baa9a0e3043db14cc8baea664c381ec2d992ae8af11e1472a67186c4a9aea664ab8f616c6c4ae9964193e36c698878672f620c658c71d207d38c8f12234c13e2bc4794338d8733255832c2d93e2ac4886b234b1aaa11e16b3242d98b11a464c38af2ba13326e45d7530e2bc35a1ec9b91738c65ab6aa84191e4f823d750fe4cc5785799f3164cd5d1a60648fa1ac4b15e9f89f977043c4b195751a665956b48204308ca11232c22465aaa8c9231d234c8b12f3445a44cd751a6234689621921644595d11e3442ba44c8333245c234bb93313e3bc5b94d25ec3851c9792320c479172bc5a43092f102458c9554a3)))
(k 5 13 0x5789f0fa0aa99d3163790f11a54cab13331c919963bc21cd1))
(br 72
(k 8 21 0x16e27c5f88311e34450d2116323613e24cbd9532c634c4c91b11e788c12862c654d4155412e43d2117e3c4a08b34f45a471871a2e0f126e5a51724636c3eaca1e21b68ba7a1ee46c9190f16e1c68b8a31a21170fa44d8f1f2598ab9171a228d6d1172344f49792358d5504f8a345cbf0b6a7e055923354789433dd554cc2ee43ce31ee46c5f8b314627c7ca326682342fd215345ac5f94116645d3d03e90f38c468bf0e311aa388f08d17e0f6246678bf3c54d1a60e31a65946a9322fd3d22eac95e09f0b711b28c5596d13e9e9330b296632c4f88f0de4cc1bc89a6e3445547d13f11a418a3177464595633342f64dd552ca53451d3d08d96b3162349f9aaac95e71aba12116e2fc468ab554ae8d30f62ec2b6718bf1a64785f8ab1b634ca1a267382864f92f146aa96511b25e594a1aee344ef)
(br 177
(k 8 19 0x38c6988d1ce3a55950caf1171d2324698d126e48ccd16521e48c6d8d12321c62247c95e19a10f38c688931a6588cb0788e345c19a24c5b9e248c5f8f95acb30a192317e57b0e224d514325d4d0af0af1622245d96518e5d4908db1d248c9307892138c5d8e91b62dc6586692319e36cbf22d3d091aaa1992ca788894f48b8909553522429ea264c82dcd89231a214333c91aca788f91b64644dc5d8b70305433c44699e3e47b8db246aa80b711a6699e32cf12264646d86d97e2da62cd78e90f91b614316e6091b19a36c46ab2aab0e9e94e0498af2d654c5b90f28eb69a91966a8c90d2a086d8d51f2204608e9074899754d2891aca4691907190f17e57c698f91d266aaa2aa48c6d8a70db2dc8ca6e226534e71925055d)
(br 87
(k 8 21 0xf12422dca68608e95745f9410e321e46ca393313e1ce2cc971560f71c62ac2488350c5b9162343dc0827196b1ee608f10412ac4691e2fc2345f9320b30e223c559ce2dc8788d17e17e17e598b711e234f153434a3288d0b48ca234c117eae8e95640f913e3242fd1725e5a5552469993711724633d5b14d1a233c918f15d43c48d8891a23dc998889564846482eeb491b1927888d23211e4bc238c92662348c8f75ac558d1555430718c91f2a6a7e2ea1ee44c3dc6893326e48c87aea63cadaaa11a48c649195745d48b0d52ad4716e668554e91172865ec8996d15611350ccf16ec3816e788ab2326351b27e24248cbf08b0b323667917246b4ad611927e3a5652ea1c639d551592dd5d2829e8344b48688fe31ca09e23e4d30b707b1063c49e91b48c5f8d313328e648ad88f29a1145f8bb2345385d96b1462345391b5dcef)
(br 102
(br 81
(k 6 15 0xe91deb694322e3443bca18d161c1de2fd552e68d8b68ef4fc5b8f91b63c4156a186896e3e46d916064afe43ce31f23bd19)
(br 83
(k 7 14 0xf15d46d9213324fca386c46099e20c558cb22636cb70f121e3dc9187495d4f42ee51c898e333228e46c9092f5b4e916eaa91a16e344658889c63e46dad20e355455863ce308d93f38d4d226788bd88b11a20ccf16e36d431231062fc2fd771767785dce31b648c4f88d1de3e519)
(br 104
(k 0 0 0x0)
(br 69
(k 6 15 0x242234698418870fa5585744084fada224e31f2b48304e34641171e221cbc95d464469c611e27cae88108f1ee598e909f10e4bc7b88d4cc908832ad5507b8872ac6788936c5b8cb0b68b32662048d23234cbf)
(k 8 25 0x2f64fd19304789c62fc27eb687d1ee51c899d234c04523cbd9c62dc5f8cb2341e29e94329a0ad97b1f445d4316d2bab291338c468b73248c816b50c8c8f72ba51c8d9131572f6484ae94723659992718f918232c6a8e95543dc5d94316e4646a91e06938ca18b716608d8c2718cf574658c120c2dc8c97e31615d09babaaa99232c8d93d1d23e9de4f8598f11963dc3bcb491e5d4b29230ef2ca46cba8db11927d3d08c93f1a6718f92260d338d3d45cb102aa15c4b21e3f86c42d2a3aaa71a320fa45ccb16e09baee4f48caba7783f91326e4f49f8b718e418899172fc9f1a6448224c899f0f750cbd9133241ec5d87888d45d551961ee6a8c104385f11eaa8bf1960b30b6534c917e1bc41aea2ecef0e923211a0e323c418cb25e27cc155420474aea17538d4316e55887889106286ba88d2c533)))))
(k 7 18 0xc72acc11d21d22ccae878a9a32c5f8d30b243874871362534ae88d18e3dc50cae95f2322346991e2fc658d215627c891a20c73c4328e31a234cb103e9e25742cd550c717e8c9320fa264469571a6594d4a823522fca18ba9ce0c719e36c8b8cb2b2aa8b69a95d4879823c43043c4e31b633d6b2822ae6c45f90f34d3d))))))))))
(br 102
(br 83
(br 103
(br 119
(k 6 10 0x48d6b2f2438731e216e2d634d4318b2d6919471694bd6d1c21a64bc5f8c785711a3c4978bf555771772625547b)
(br 70
(k 7 15 0xb986997b1c2a392f1491f2ab94306f2ae63c4bc5598b2dc70aca1592a6a392f16e0ab5ec4fa1e50c674c79b116650c988e31beb28f94f45f846ce311e5ec358af21e1a66648d88b2ac5b8bf5542843596d0b31222846998b5344c42d622cc598d58cb4a9a55d651c22ad230e315e2ac51c879591a6a992317e2dd5d)
(k 8 24 0x51cab85b5ac7191b34c2ea59549262154f107096238d5306b4cfaea15c43977122594a986d0aa78969242b680b30da8d962444d34f40f937c709a616b31e1aca99a678aaa0a398262c9e8144a48d2574439471b4d31c2458222979692ba55ce11ec44cb493d36c28e46c788e644c7c8db0572ba59478af608b34c34cc594315d2d250ca1116aa9c2558bf045a924f498858955385230524979432a634931316788f917e43c3c46d8f62ac1a62c6489c229a28e5a4ba9875b4bb9631631ecf1554143484a48570ca1232a6ca8a495524654db115662c693c53d02924887b554e1574b7)))
(br 120
(k 4 7 0x3488d96329222d4d34c22c484558d338cb1)
(br 109
(br 80
(k 7 18 0x8998b2864f8b11d69b9231a65a41475749b92327c698758292c5952420a1a324f8b14f43848f87f089947464cb97f3162ba55ce127cac8d35543849f9212f64f52f07b8b1464919551ec5549e8a492127aa990e1230cc9695d4a686d4f49096221d63)
(k 8 22 0x2f650cdc9911ee6959516227e574b487b91b30e525531f25b45643a9691532da1f436962baa3219d4dcb999528e5d4b695934c392664b89372f644ca39432a66c4ce94d1995b47c8418b15d519051cf944c4d88734d3d07598f50ca38d32ae48415d2ae708df44c7b827cab16e3dc9b0b286913e3dcabada4386949e88fb0e559573ac34c8d97328e55c67c6383aadec39f21ee97922aa89e93f1ee2ba4f4288b697b61c7baaa2c43f84784f1be1fcba850c8d95323e4fcb717c47c3f9361be5748d93f2ae439a6c58a99691065b4bf8a994d2365fc41a7a11b2fe37c3a88f4f46bc419172c5752f20ea23631d5355416f34e61d4d50cbf96d5cca38ca8831be9b85b4b498722ea188f2a61ee9e81fc8b88b2dca9aaa37cd358c1361a4c59122c45b48f94715d2aeaa8b13847c81229e879162534a39215bc1bd7f58d23))
(br 91
(k 7 18 0x8c9431952c6594c888d2869e93311927e0f2b18ae8590f2758f726e34c518830f72fe5945b1361a64587b9562d228cca8831a6594bb86994363c2d2344cb1eea687b8eb17530e65475a9250c6996925e22d6326e16b51c9b9432c63dc99922aa9c213662c2d9553bc5943c9751825f858c911364dd17)
(br 85
(k 8 23 0xac94254cd99113847ca6e1375d5691532b25b50f23e0ac9b34dcb69c247d872360509af574bc9c262c7c85747c9c25b5534fc444ba9591f24d8bb91b2265b44c43843c95d0da184b4942ba89faca47cd30bc9691163dc9993f3852f13f45c4645a4998f71a12d6524999c55744bc4796f1a637c8f9160f2664bb9695d4e155412f2caac9314447c9130718f73225d48c9314449b1952a6664c388d2ca759554f45dcc79110524a12da184e15d4b29172364842d25dce15543e46f9554f543070a92222184b497f284c8822cb496134a4fd5d2e6292244d69432da34d1116d2c59524214d2862349ba225ed3d06988b2eeae97529a5a55551c2da5d458869854cbb8e626cc72d222d5538523)
(k 8 18 0x8d37c4dc5ac4dc4dc8c9125a5751eea684dc20d531463dccaa4646448d492864bc2c6525232ee4bca1a9a3d84389795929250c9b8f61ac1de919362864dcd104694321c4196325e458978491360f631c3c86f28e4bc124452d2508b49123454d2bce103e48991b464a98baa8e4f88d0e10f23e46f8c6942438344459c2978b48910f21b56d022d75236a39a648c48ca485111a1e4ef24213f1bc508cb26e34c8d92145c28e8c8d32864bc468378d311646c88a2e3e4779234f4b1))))))
(br 80
(br 158
(br 88
(k 6 14 0x5649886d29a43cc68cc975262534369be3ac114369e929a205691e64840df0f644ae2444a686d14d1023cc4599534c90a86292484d299523222c699e233a3c48d)
(br 64
(k 5 8 0x4686d92f2a61a6798aa9d28b854c5f9a6458ca8eb0799955649892145d43)
(br 152
(k 3 5 0x8d1e237ca194d)
(br 117
(k 3 4 0xf325e23511)
(br 40
(k 6 13 0x1ec5786095327c678db11129a3cab89532424bce309b86f232ae9573dc48c88ab23a4798678db17654c5f88b15d48c574a98bf0471ee679231b6484871d20fa1fca98bf26e1bcf334a4bd63)
(k 8 27 0xacb2a54c22646c6d8ab524b590f1a12be21c8990f1123042f662c6791b226598c715e2fc5596b37c3325d5a133a37aba64444c6997b554232a391314727c5795318e15c438bf1b63826449b94d232558b215d55c8b1592322bc5f95530654c6d8ab1822aa31c60ad65757108c8678af13726ca69561bd592c6c38f107f2d6908658af19e31c6d92f1164842c6a389f1475c4908db13f2acdf09b9235655d5a415e2ac3d9e255438c7b8af22c3c52104385532aac96308a1a631c6d89f956b892137d431872a64dc5f8db03f953242559c68b9aa17137c43caaaba2c62bc8994d2422c62bc259162c92315b2be634b585f0d658cf29212262c627c5595d38c979235a417eb58e345c08d94737c459570daaa86f88b5a4d317e43c2bc5f91b2863792333c5acae91744450c889e63c48d))))))
(br 88
(k 7 14 0xbb9631950eb3bc655431172b23f8d30a19e2724491c2ba98d15735e384af8d322c50cd6869949124149a50ca1d55a4d29750caca90210f37cb19171731473bc1ed4334a22d954841ad675430ef33a22c8d1c2998409a52325246d)
(br 153
(br 85
(k 8 19 0x1a53840d4ea95d0f31165d40b2d087706a3c8912927080de70b5abd82c9494bd550195372924c4aa9790490b25e4aa8790d45249fb42244e12423c54d0a49c20c644c7489125eaa81b913122a690613129260c48835859292aa9c2c38709a9081074b666343848cb1621d595543162449f9c2a693154c0fe5a44dd3f30661caa88b0f2a69d62b2322564918f32d2a68e91e20f31e23a47b88d565550e32aa3dd87048a6e5fc37cce9912d221e48a9a122aa8a68f2708564c68f11ee3ad554649b1691953229b8f1051d694dc78b5e2443547987f1be1e6468234e95ec1ec6f8592927089f55543)
(k 8 20 0x9b95b34a3dcac8a48c11ee5648d2263bc1ee61d590f34c45d45f8af292324c69232ba8c818264b5a7780c118e1fccbb2a51cc927ceb09f1960989821fc7b992354bf0f6a9838c8c8bb2ba3bcc1048cb59875657b1de6a85d9a1192798799d64692f5544c4918ba9e6354292648bf2a63c4978f32460f317638caf1e24686443c953724789debda9a14951c799110a4b6a648f112f0e31572cc318a30f62bc7b8ef324798c70578e90f645cc92ed5550c1aaaa8ba8f70f627e5254d0ef354b30c908a22c4f8d52325dc8897e2aa464ae8ef2bc8713f1e6694ba8f11530df50c778f72ba3cc78aaa4080e95b34a1024bcba8979311e55519106f88b2ba40ad21e4368ae8792626a4c688a5e54d0cea9a3a48c84d524e1))
(br 69
(k 8 22 0xcf17e2c648c5b0cb1661ec6d867947246ac96357c36c2354917e2cc6792325e5ac23250c9796b564ae96316313e4dc6d8b2b482fc7b9aa1b64dc5ad4958d570d32ba54c4f95720415731a48c5b36667a62aa86f9431e2634918788d306e50ccf1e64bc5d89f17e4646d8af5341570f63a56322646498aaa368a30658cf1e26a815cd51024d8bb0bb15e19e44cf129aa1a4219e2d637d553bc36c598bf3ac3541b52325e7082263845b5a41b43c94701b8f24bc79ad225e50c6986d44c98835a1ec3c902b49c2aa8ae8b48612921b47981b86d2862ec578f11e633c7b1a6ac931057d6938ca18f117e34d130632323ca9a0c25bcba8791e2554eb06f8cf1ec9780f644d991d2534e10c246c9b94325eaa9461d61e646923484ab)
(br 70
(br 170
(k 8 22 0x18f2425997b2b623ce30af16606d19e6b4af18f2a65acbbb2eb489bb3231e5356331a0ee2c65790e2b60fe33cbb95765c9f37c3423bd5b2be18227c69860ab644d472a626257cb18b19aa9b9235746586f9ee0cf27c34c9b1962b87b89f2b232c3dcc919e3bc21c4d8f713e9b93125e5f834c4f97b03d89b246578bf58c16d310d628c59a2e7981ac9b86f17e6f87b1462cc7992f3ac3cc6797622e37c4d9c206e35a48cae95f2264c4bdae628c8d9992b231e57c8d8b495f23645cb5ab23acc58c7a8619e6652137cab)
(k 8 15 0xafb5244d6734a2be44cadb3a19457c918e10c11e638c598e12263785597716627cdf5242ae1fcb397357c798ef1c29f86f889b6a3ccad93f5a41be1bcbf15e5643d8308ef14722e44cc78610dece9231e6598564df0ee48cab4dc484a48778e157431a50c7896925e46c89b3a598b596322648cbf1472465585a49085ed5d2420e9be3c5591632421921a8778aea3233cbf11919e3cc7595627e708bb12127e5a47790f060d7b0fe3cc77aba52487b6a0cf37c918f31de564708ca578248c90d2aba6451734c1e6699ad292464f16554d))
(br 64
(k 8 18 0x43c3c8cb0fe54cd28524ae8928b810ca98571e4df1de1563cceb0d2917125c90d336c5d8290cf13e57cf10b48f125ebc99119435247cd089b98b5a4a9949574789432423bc37c378eb25e4fca19211dece97534a0f634a6d4ae9562fce08f11a614c5d8caca826c6995338c798cf1b638a5d42fd590ae28c2a811c2f8ab2a669857146678db37c3781ec6f95615ce10df06f9c24f9871663cc5f8570d32eca984f837aa60f31c2a9b0e558db0699955a4ab95f1e2a6a6e17e15cef03d89f2eabb9131d258c6d8e10b32ae54cdf50c3cc709312be5d45e4ba8cb1e6a68e94bd55)
(br 85
(br 161
(k 6 16 0x13f5245246d03e8e331a5646f95e382caa4219733e5e4c598d37cb595f1d65bc8981b46d92f45c31cdf0639be3c4bb91346d751173cc45c648db1d23ac4db1e38555)
(br 159
(k 7 18 0x1490b237ce11a6ac8879372221aa648f30eb0dfa32ca8651aa1750ee758af1ec798de1aa6f89b91f1e637c9b0795193ac6f95f1aaa984655d1be51cbc92f1923c446c674c68d526e3c4afb06aca920c96747086b16469917030b16644b48daa6931)
(br 155
(k 8 23 0x799230b2708610e11d65bcc69a52b25cc43cb48cf90f2d221aea0df574a48c38ca1ecaf149232c180b2ae9c248879969032857574a49170c2464d51d63ca9a31a3547b8db05a46f146704cd891574e15544640792ea5ccac89138c748f318e4f8c111945d5d1be2ba3787f1ee6355315d25e45d9915d1d690848c38c758913848c87f0c11c2b4aba4842b22eb320fe31caa97b3dd5f15f15e54c51c1c20d57728eac864b1a57c6d823d5d262a991137cd3)
(k 8 19 0x2ee554649c2ae9210c245c33cbf9131211bea68c38e12f663461ca6aee3ac898df5555f0e11be654484c6a9aa98899a62be2be694718cf15e66ccb96721e5a447cdf56444c6f1233845dcac8f10d50ca99d23654d592ba6f9a62b25755f0309950d30daa992122eac9360ba992184bc95f26ceb044c489991d6378a3574ac969385550b49172e6ba88b9832e669855430aea5a4bf93648437c699171e2484b995e1195745197322e3c46992144c2325e55d2365ccaa9ad159352644ce9790ca0d4d31e63c490aee21e5a43c9d6a6a8e0715692d638437c368bf1821bce285954ca489f174a69a5555310af93145d2f))))
(br 112
(k 6 15 0x2aa45c0f6918c912351c9889187b14710e27c64a925e4cc9594dc0f310637d4d0f2f09991149f8cc87b26226aba04fd8f1e62aaad9310755d0dab492f)
(br 67
(k 7 20 0x4f8cf2e60ee18c918f311e4bc4faaa32c43c45c4bc7893721e718eb1e60eb5748d93f3bc38c778eb4854d0cb0cb2be4dc879231f458c6f1d607b1d6648d51963dc67a5eaa8d32cc06997316437ad247c9093721e57413cef2362864645191b242242779924c497aaa15d354888cf1a61a66fa9a578a98f31de44437c598f31d66492f11927c6797e01c86f19eb18eb554db)
(br 61
(k 8 19 0x5248b97326e7049193f09f9a63bc1d0fa0d31e248c8c9aa3243e93f0ef2628d96302c8c92420e8351e23fa9a1ee46c988ef19e08b91351c9b9b30a4aba565a53546487d232ba844cafaf64bcb19172d6c7aaa3cc0fa484748f71deb58f350c1a70fe63caca6e3a4798465472423c54d15d22646cb18f33765ed552463bcd507193e58cc91ee4d8ba96325e48425e5749b9923cd5524645c699760c91ee4dd432320798fe6a9a61aa46c13c7b91b5ac989de0ef0da0c21948ca9a115471492c648477834d4726e1854d31a1de34d5d27e6a8cf37caf0cf117554db)
(br 151
(k 5 8 0xd51962bc7b8db2be0dac6833c6db3a57c988678db53517)
(br 166
(k 7 20 0xd513e5992309618c5d82265d8df27c918b598d19251c2b8631e248c5f8cb3551915d26e28e2ec8d85f99ebb9de2924846f9d63cc1492428b8df2460390791de38c3e9121fcb318e3c45f9233547993e4d820c798654c6a9213cb31366a8bb032a424fc758f327c1bc9150c3cc8b8df54c6988c96b35a484db)
(k 8 21 0x2464dc9f8cb2cc7b8db0799572b247c8b9132a62fc3042b8cb1ee48c638bf57c9f26c4dc638bf2a656c20c658b30df2be32d492ae54c5f91b27c318cf3bc6985d8eb11923632c9887799e378d681f4c92321fcd519e3bc1968c9ad24226cae86f9172ba38c37c71ad2648cf0598af2f2d685987335670cb989b10654cd519e77a8e28e3bd3127c26c3542a615d771f4ef1d228e8b8d348c0fa62cc39793bc699e6123226ae9531be45c678d30465772261de464718f73249f0f354c32c5719e34d476542bc79837c779572be4d95b0c928e0ae2fcc79235dcab95b3547995927c758d34dc13e4d87d19e2ec699b606b2362c62bc258f71be3f9191de36c6f0e319b2ae31c759be6346347b8e95ac2d66f88c9822cc6386f9de6a87b8bb1c66d98f0ef1c6678f327c27c8b8f31a61f55350d55)))))))))))))
(br 81
(br 69
(k 7 16 0xf91191be598cb22e27c7489b13d222718ef14730e1ecab85baaa7085997927a6784f4b10ca554db0678d13cc44467b161e24791919636c7c8aa85b10e708e908d1663c4438e911e4da4612316233c8d16e558678891a23a4bf)
(br 141
(k 5 13 0x1191e23e47489b0e323220c5b89b1a232c7c91a2ac4c4748d12fc778234ba9a2324e1)
(br 120
(k 0 0 0x0)
(br 95
(k 5 11 0x26e1ace91a248c7792f13322e37c8c8758df54c488ef13e22245c6fa7a9f8cf)
(k 8 21 0x2663845885345ba6636c708df324384778b10fa784cc86f48c3e56905d9532e62c4379c637c708e945c2c4b49992e24f47c87c9b63aca99231de385190b73441d23cc758df3247c90f16e3bc708758df0b319e4bd0f05da923ac3855d1f29b87d53438c758e92862dc77a7a464918db1171d63e49e8db0fa37c9b1a2c381c632c3a94713e14c6f9c23a4798cf20c8b851ca18b72463d92f19e594c90b10f63244d8cf25e45c5b8d115d48c778f35349e81d24192f16e3087516233cad91706532c3cc7c8e323c45c3187b25e1d44447c93719237c8b8755349e8b71c64d91a578324b316722e54c7c99622e1e6599531f24d87588321e324db087887ada3ace31f23cc779761e6324778eb2dc2346485b8ef1943e96d1f24bc3257562c2c44d8b71f23a4778f34f53f12327a3cc11e38ca193d0ca6f865a2e2222dd5d19e3cc8d1922ba37c8b87715e1f21b6879962862dd3d4fcab)))))
(br 77
(br 69
(k 8 17 0x9f0df1947781b8af1763ac790f90d51f2114c1051cb49571f24f9824183e4a49593545b81b9571e4708eb2342dcab8e354d1907c9821821ac8f91a26e21c2d8f91b63c9571662ec3a46da2e918708db34c2dc16e2e8c69695e4c11d62349e9e214929a246ac91318c4396325e484a98758ef24647c7b96e5f85b838c2dd475551925e11a1f25b8609591f2ad9472ae2cc5d8e948c25e2cc4faaa7884bc4bcef3547597e1231e25b8e91c6a9a6611f2861ac5d9553cc7c8d31be38481)
(br 153
(br 85
(br 159
(k 5 14 0x2da384cdad226e51cbf96f31654c5a59b16950c7c8ac96d0f251cd51a9292645755348c931)
(br 120
(k 4 6 0x812fe54cb496f04f87761c54c4f9823dd55)
(br 169
(k 7 17 0x1691d2384918ce8a48a387f2d26443b31aba8912420e31e6bd8cb24627cc10df0878df32ea3982ac86a8e30ee3cc7c89f655550eb0812ba654c6aeaa682eab485f88f5ec709be43c6349783936a1147f62c534dab0e06111e27c6f98253531)
(k 8 20 0xa6aee3a423c3a9311d2b782dc75aaac384dcc18ba8eb5bc48d6d534b8844cc59311d6b7aaa15d5dcb88eb27c29abb98d2dab089ba421db31a384598eb24270435aee5bc5bc75aaab48b78d51d633eaaa5e31a555873244882ba4c46fade3e555304354328eb1d22ee1e47587995e61c908aead22aa9786a8df60c74992244554c15641692ba6bc59a9aba8f7122304749190b49922da5658f0aeaa8324ca9775d4d4921064ada16c3d85711e0ece315532e2ba244e11d24bd595ec2aa0ecbd9bed58ba9962dc1fc2bc5b847ab24bd7b3564dcf30b48f31c22dc3faaa75a8e1752049087d06a9929b89118f2261e43ac7496f1ad31abd9715d4ca8a38f9304204b88e91d62dc23c4389f1821acf331e3e58b55543))))
(br 93
(k 7 18 0x9f26e16c798ef0ef4bc5b49888104f9aa3bc40aaa4449b86a9554bc5b5172fc4190f1f24641d26aa461aa43c8c85786ab0e19216448b1a1922aaaa564889231f24686093f13f182182aaada464748f921e48c870bba6e0633248baaa20c879231f2354b7)
(br 91
(k 8 17 0x3282bc7d36a3cd951171e6aa8d51e2464324c88f932a244788488ef5550f0f71e660c3cd371f243c4dd5309f0c63cc6a8f121e1ee3cc788d55dca99211f2a6b0e2de0613bcac8f31f2bd8b7b160d5384bf8f31f2ad86498d10e43ccb87796f30e708f9262a98f11ee5dd2304bca68c2778f91963ac0f251c878f9555191e23dc5b07093f15c3bc988f90f724661c4bcef5546120c3ac1d679aaa3dc7c9172345d4918a992325e33e7588d1e6aa97722e3dcbf)
(k 8 24 0xf102a87f27e3bd4d1d225e1fd551e23acc90d53e428e4c46f8c723223250c778c74dc8799257815328e1749b93137c778731e22265649b9aa3dc7993e15c878f9554c10a99312b21cc658f955409f51c9795b18eaa9371554648795e4184f813f1d4d53242049b91127cf31552223bd2f0ef0452226093f1023dc5703c93f1644793154cbf0788b35b48c8114a99920c92bc608450ae15e32c79a8e29a484b8ab613e3dc2b8f332aa49535b4ef1d29183dd6d12238c748b68e30ca2447883ac648c21d4788f96554d08f0f926223c3d92f0f31923e4751c657835475b1e3e4b30751be5f85998d3dc1821e4c9565550d61de4c4308451963e4788e315c8d0c91e60f9184c11ee38c2da50d750ef32a5646096f17e234788eb25eaa83c477992304d51ee3e4b321c2d2449911a52da5a47c95d25eca89b9172461d4a4851d312da564a49692243dc6487515d2da2195b235550e3354e1))))
(br 85
(br 159
(k 7 15 0x2da8c85947c98d2ba5d54d1951d23e53d26e6f8575692ca4f4ac8eb1e22ea324ed99331eaf98754c2323e49146c5d45d4cd9be1d69ea862ba5c4cc8f914d2c2489530df0df38c708354baa9aa992f1f2b486a8f70f71d61acdf22e9b88b87d25e22e9bb0e1a6788ae91757d8b21e1be5d531)
(br 120
(k 5 10 0xaf17e27c3e9953245a4b792f354c78b712112238c9887923634d4d)
(br 161
(k 7 15 0x15951c8d9872be1844682da0e4d697931a649b15a57531e3e4708ac818e2458f11a3e440aaa908a98f95a4baa9a1f29e83055527a1be1fc5b8811b64dd7b06b1755b48993128e1be4bd5903cc8fab2704811752be2bc6b2623e58b0c128e6dad246d17)
(br 151
(k 2 2 0x3e569)
(br 141
(k 5 10 0x648e916537c7c9172a607b8e9574909195654702b96d555310574eda8e484d54f44c575)
(br 163
(k 7 17 0x8c87600f9690f22dddb5546a8e91c6648c10c11d23cc8f21e2bc7b84849e9ad0da2046daaa47c5a432470aaa3dc9e87657c464b4931070ad2aa93d038569554d195d5dc3a48d0308e132aaab3229a90ab208caba182675212ee4f55960c17b0db1e4709975a4aeaaa4f490aa66f80fe1ac6dad24c4749211552f24f4ae91f1b63cc74ab2bd91319711332e5bc748df2b2ae92154d17)
(k 8 19 0x1171ee070aee48ccc8db3245b8af1823cc7b86da2e05a4d52e2635772be649c527a4446d9be5641c22dd772e221e2bd8f1a61be36c759750918db1e61d98d5a54d27a11a3ac0fab490f2423acccaeeac837c7c8c215c7086b0fe53469abe1be57cf762c4f45dcbf242c1a6e0cc86398d27c8795932460a6e27a2aa244908889c61b6cb9834dcdf1551772465ed3713d2462fc40a428b89198f11744c3046f9d61be45cc1b16565690c901d5171d6648b71f23844692355411a3c846b62304e28d31e6b4a62a988b9232321c2535310b6b1a5647491757d1f)))))))
(br 91
(k 7 15 0x28e1e4c393f3bc184d29213ac4dcf308d93f15cd53241123ac3ad752463dd4d4642ec9e93114d3ac7c9191c2b4815c8d80a24dd7715cc11227790f1121631ee7c8d536c2be27cc93ac324e15543bc6091b1e63849f83e44190f1c2aaa8e47c6aaa60f31660dca494d169464890b60c7086709923c49e8bf11a2ed17)
(br 109
(k 4 14 0x1d644cab9373363548c86d21eaa93d11e44861)
(br 112
(k 5 11 0x5745756927e1b4ba82b2192638d34dca487f25e1f2a3aaa8b90f)
(br 67
(k 6 13 0x1e63bc2d90f2463a4a99920d323e2463f9372cc25e58cc926e1fc6986483c8c10da6988113e799232ec6587991b13e2ec4087f2fd171711f24f4df)
(br 145
(k 6 15 0xf32d20988b3236aa98b29a31cc927a244608572a677851c57ada4dc2f65a4a395e304d304f42297e2cca393e748579213c517)
(br 151
(k 6 13 0xf350caf931176304788af17e15f5d49b9530c715e2fca99633554d27a15f19638c4faaa4f4889591e2468f9)
(k 8 27 0x1de46c4dcbb3247c83c8f921e0435548793f27a3dc7c98231cdf1e22fc19215d2b65b57b2bcd5057cb68bf2361211be16c638af66c8da860df5dd37262aa866c909372ba46ce315e37cbb8bf5349f9924f809897b236239763049b93e648751f22b8183242524e31be4f8af3247c8c61ec0ea2cc5d8f11c664844cb69691beaf85b1e24f91a0f62ed6527a0e927c3a45d91a5ec2ccf197b2ae37c4683f9371a62b8bf5355945c16d26e17e15c22aee648f927a1ec4f831e6997b2fc478e91e24f4b289f235173cc1aa1ed171e65a440835517234a190f4446c43e86f9a618327c8b8d332413e449f209b8a69a64c4b197537c3f81de329123543f93e43cc92bc030873554c921e3e4df304192204328e92bc1c66490f1f24f86b0b68c12263e4358911d26a8c945c8d0ae0f937c9e81d49f1ee45caf1c63182d2224d326e8b9e6a3826e5246a9310c246c39aaa648cb06a9113a4bf1c61f553))))))))))
(br 69
(k 8 26 0x50c344b71be38c6d868846587102344b719e1e290ada22e33d570ca8eb0f24656d2ae45c6d8df4f40b12dcf12ae3cc468df1733ac7080b116e37cb491e5e4aab3e62d6d26255c9794328e3acef099a32718e927c0da8c8f12863a4286909170104f12cd232325546f88c9431e277845d550751663dd23162998e92344cc8b86a9173c43bc3bd210da58c99a461941e48123caf07193e344479231e636c5b8ef1d69b838c4f8d12343c97634c5548c828662d4d262205692c4468d31111ee48c678f32263c42d89e92f24616248c9b87925eac9310371c6a38b72263e479ad2598e908991a19e5ba421661b69e8468db5543b88f16e7581755508c8c138c59917222468f92463c4588469763cc3acb74ccab09791a3c49087785549e93116e7791a2624487ba262427493e0909aa2dc3a47517633c8d2ac534ab8b32d21ac999d634cbf)
(br 85
(br 153
(br 71
(k 7 20 0x81162030923574b48f3102aa8f10e098d1824449788114d5649893762c788e35ec8d07c9aa8c85a47887f354888aaa323e5130bf2dc7580f2aa94d102444878aa90f0749aaac93126ebd86aa3248c8d1622dcaf0e31d63cd43)
(k 8 19 0x2ba1e4a187f12211c9f07b943182134358c70dec79661be3cc2cc918e90f32a6aa878a5e464f70f22dc830f31dc10611c8d05dca68790792d24645910e6a91a3581aa3ac5b9822048d1921e465088aba484609d211a4dc8c8c91fcbf0888591d26942281e4d52225f91a5785f8b30b30e32bd952623ac1bc5982fc3b91a7487d05791a15ce31d63245a4e1555870bf1e62347b8b71c2147564ae8e1087ada50c648f92ba385955348ca7e0f92624653f0708e33420d46faaa464328106308451be3e43b95eb4871a420cac68911732329f8f1234588c132c1312ba184e12e246429a464bc97b574a18b21147d0f21d6114308f729250cbd9192cc3e4b10d5304534258f716244c630eb2fd75))
(br 71
(k 8 21 0x1be36c36a7e4bcb28812f648c878c686d92f1e62056921e3c5591872462c49799f1a61e45eccf9e25d41ee37c9b943232ca9751a6ac8e1534204464a18d31435b4798f91c2b4aaa1d237c0764fcdf1e22cc8b88bab243a8e0963851b18b23621c5b9231e63a421c5b8f329aaca421023a4ba8878918d31d243c3c97b694d5087316aa838c799172be6a955246b4838cba8f74446792316e36c79843c8d3a437c919a6ac80b257d3f12c438e9236234919c21191c2ac8db1a69baba16e286554a6b1621c708438e31e25bc9f91a34d3119929a4bc9b8f71821e48d8b72323c40f2304a69c6b48bf2ea50c69a2625e1191e27197551c46537246222a18b71a6384af11107994326e5b478b2a4f53f0f326e384b118236c1f436c6f16e50d5325e234eb)
(br 186
(k 6 16 0xa4a5e0b110660c59a9a555370a68f122e3a47b8b12cc898749c2a381592269b97b1d651cc9316524e354c0759c6b48e91823855550c0fa2ba464c18f71be59a9a9f838cb12269e86f917182658bf)
(br 95
(k 7 18 0x22e3dc11a6a8cf0d64c45b8eb1e630e37ce91923c48c86fad2a9837c648cf1cc4396f1d61d6898f11131e23ad3d2d2af92f057d59262574df1922dc758f31ee9b854c7ba3243c59498ad23a4648f111934a2dcb48f11921be3a43f96933eac96557d3f)
(br 159
(k 7 20 0x7588d1be0b6a9a50cb29871c2649a931e57c9e8b693d3ac578758df2443ac14d32e61cc99531f46f9924f88d20ce315d2ca4f4534f10c6a9a5e4b28d50af1f4af8f1564cb0f14c45b43190f2324f4708912be2ba4f427a878f71e248b2a22e23445d8f0574910fea690f27a11a4f4878d61f478b2a65b160eb2daca8589372ca3c53d1aa43c114978d515f594a1ad20b71ee3acac92f6558b0f14c4b3)
(k 8 19 0x29a0ce1e55d242155655191191c25884c55d2424bc9e8d51e22bac38c11ee4881d23dc69a46a49691be0f7534aa8eb16e3cd3716924224238c7598f1e6aa8acaba3dd4714d1ee5ed2f2861a61c633d5d24244c3e8df28651c78a7a0875349e9132aa8d86f2cc0e91c6ae9692263ac57992304c39212862863048d9231764f4788e316622648cbb8fe3dc5b9221661ee46c911d23e47091a4186f8e12d61e438467cac9132ee6b4910fa30490aaa1c637c1be6991b2446088d88d15e70aba1771aa46c90a9a5ccaa8f70df2356f02c4af182665690aa97937c7995d1aaac879aee5cd7b1e21aa242aa8f32e63c411ab68df2b25fcb797b2eeaf83cc9115e2352311b1bea9a920b315d322ca8798df554908f151c3dc8b9552463e55f1132ce5b478aa61f207d1beaeaa6c5a7a1e637c70891aca3c531079aaa3c47b8e14bccb))))))
(br 95
(k 7 19 0x1370f31d64bc9e96e3bc6f826632cf31de37c978e92344495e079aea073325552463547ba6600c21ccc933eaaa667596e0648b35553323e1de19cbb1d23dc8d26e1171aaa49371ee2ed5f0c91ee29a4445d92326eae91746401cd55324889d6999170eb1aa45cbb0eb0f32465dc7888e246f38759921cc8badaad8554bb8812463c46aa6645ccb047c999d63dd4d2623a53f2362463dc748ef2362cc9b91922e9e93e2ae27ccf)
(br 87
(k 8 20 0x7188b9c22dc918b328622e0c93855d4645a48c96d2461e69e95523615b1761cc8d992ae9de0893a43846487b0928c9be26e07bad6224ef1be598f30e12461191e648c895546a9960d55ac888f90ef1aa8c9231e63255b0f32ed3311b19e32c20c35470a3222e9b8b119e484649be0e90bd921226aaa8e378df0cb192b4834c4f8b75ccc3a7e3bc51ce30708ef5549e86516e3251903d8c951c8f8b724633d0f1174dc5daba123574bb9a92265647c85554d08a2cc8c8114e148c589962ec2621145d9de6486a8832627986a96b10f20cb98773a405922e565553161c23e48bae65dccb56d3323421c318f11623bc708831e648c5b8d323c1623e4aa88110ea692f22e3c4d1)
(br 100
(k 8 19 0x24238e3dc5d96938246c989de1fc8c89096e31a5a53f06d0f11de46cb31b631c87aea3842322343f93f07d5a4e316e8b85a4449c636cdf0908a69212927591b2cc47cc38f72ae46c989232ec1715d4ad96b2925ec9892f26e484bb1c22dd171821211125d4e937d550f71d222ea485d8f716e5a4a98c15b42dd593162b29b8c71472a647c8d8524b33acac854cef4c411246cb318e3dc6f17b26e56c8da2ea684486f22e31c718bb0ef11a20c638b71824c5375546d8e11beae8a687587b2ea07318275aaa5ec6a9662f60de09e55c2ca9a759c6384638df0448f7524409212c42247783ad490da204ae8b75d45e4438a6aea45c5b923075aea14d2f55430eb697b226464d52ed33)
(br 70
(k 7 17 0x9f9372467991b1a6688e327a4ccaa8ef0f11f267831eaa96534cdf08310f23c3c89990f1be0961745b8f32cc2cc830f91c23bc878df19e47b2a1e63ac2ec408b71e63ad952463c4778834f4b11aa0cf20c2466a8e919e3c48d8f31d65983acb31063cc9b8f722e5b8608f91be3ac708f132c2cc37c3f9960df1aa65ab620c758f11ee385331c60f31d6998ef2ec9f)
(br 93
(k 6 14 0xb71de34423cd30778d12c422e5747b8f216c7c8ef27c22e34c689622dc7b8f91b643a321e636c9e9311d29187b8eb1e6344aa8b71d23bd370688cf26e34c779622248307193e2c4918b71e63bd33)
(br 79
(k 8 21 0x5a4908719be4f41d62c57525e33cc396629a4844f4a9877b0e2455d2dc0b32dc74aba9f8c10b49213163acef0ef2cc31659a2e3045b9e222e3c46a8b10ac98b2266f8eb3043e48ba7a16437c379773163acef06aa7a71860cb493727e444a39be3c48b8cb3165b438c8d9471ee3c47ca7a57411b224659aa3c45baaa26e4f4ef1d659a3203e85532cae8f7354534ae9473bc758f314d14d3163bc555191ee4485b384638e30778f711e6a9171c61c23bc89a1e58a6611b2323dcb31d231c2ba6a9312323047c91732c1f4678e920c1de3ccbb8f718e6aa6636d23)
(k 7 14 0xd3594799333c49e92f1f23bc758c78abaca1f43cd690a384534c5b91b2463c53d0df07b10e20c3eb1e48d551de6783c47987d2cc3c45990f21c4193303d8eb2cc70a6e48c8c8718f926637c8b86b1b61d63285b8eb16646cd105b87f45c2388333c344358db48c8f0f915f16636cdf1de43c36d191063c422e16646c6f2461947ca3243c6d8830d53c48f4f4b1)))))))))))))
(br 112
(k 6 12 0x3a91a344478b72bc6f8cf0d302e86d23634cc72ac688df44c1426648d8d331c368878d32dc468d686d0b2196344872bc31c578595e5590d32362bce9)
(br 137
(br 77
(k 8 22 0xe918e0fa2fcdf0ad95e37c55ca994745c2349e91b57c5f94213d11a5249a92138c464a18d32360a127c318db0fa21c358935549a9be17b11227ca38f74dc1beca95b17eb486f89f17ea995f35216e2345f8d35655d0ab0d2564d48da0db2a66fada22e1f4319372a636c45c9f11711a64aae6086484845b992a6965182788c69371663245f81062346d2ae718c93047894d1be9984993326a266ac844a7a2be4dc738b31562be5e49997e32a5c53d14d15e6653506da86594a3b229091904995717ea688d8ab2429e9e24c84c9471b60df21c3e9352424cc598bb11e2bc978bf13e6085f8b30963049e9e20db17e6089f196a98788d32664bca3ada2dc8b0b8999324b486d5041ec4f8e91b60bf3328b87b2843e8e707d18e39c7b8bf2dc3a4738578d328651cb686b45c574a189f2de3a4738bf2648d8f72ac3dc748df30e4d53309316e2c634d4d2364f4f105b8c71f2ae8bb50491)
(br 72
(br 80
(k 7 16 0x45c43c609591e29e86389f06f2365b83591b2bd5d0f71be31cae8f14cc2dc8b8d332c3dca388d13d1ee3c59723618232c7babe50c699561373dc748cf19618227c67b322ba234e71a637c4f4aa9592f232caf322525350738cb2bc8d851cb4aba718f91b64d4699331bea682366da7a234738f726632c7884689f26632d4d2fc31c7c8cbad223541)
(k 8 24 0x23438c1ec5b83087f5747b8e32362ec748fa1b44695e1ee4843384682bcb695f574c88f7133484e320cab15b28e2646d85d2823c4609a629a1bc998f71d244874839cb395325e5242e96e43caf86d1d24dc788d32aca094323c2dc749431822349f1622ba6447388d1629a8af98d0878d32aaae8b15a49082acacaaa6a4b691a6e4c8a7a1762c457c879560be27c368752f26a5210bb1566a5350db2dc0b27b8df2342be19cab1b637c5787f17634c8f2fc2daaa96516e2822ad4935a1493dd331a20b715e788bf316266aa93d22e5e5210d30d327a5dc5d95f23658d552ae54d5d1b64d4cb))
(br 80
(k 8 18 0x4c9821be0e246caf8db1be1fd211e232c3048b12115646c6592f19e3e45b9661b64646f95731ca08fa0fa5a429257cab90f1f4ac837c3cab2b88449595544c98219634c5595f32a2fca48b7242788b599922e2642fc8d8b73c4908a483c46b2924445bac65bcad88b8bf55c3c43eaeacab0e5053d07d2b257ca39791552e25d49e9bd2b654ca480e71ac6f8cf1f58d27a5cc4cab260a6a26a55ca18a1ad245c2bc6d88b2eaca86396e10f654f29576446a4438cf17eaf8738d308b2fc5b9333c4dea9a1d211b2dc748c72bc6f851d352d62dcb31963dc6347b8c726a5e5552be2fc4844d4d317e31cb98bd93d0b65a46399516e34d3705ba6e45cad94752439c4f8a49a52e6ac86d8d328e4387d55c2fc2597b26a99833cb717116e55c38b7a655553055d)
(br 76
(k 6 16 0x4d4c394126e39ca18d11a63a4af0c127c304999432ac2b2654a1a423a4699763521ce3c4af1591a64d4872fc17e3e47491a0d2344564349214f4aa9e212157c7c9471d234ca0aba1a937d350fa5984f5711a24cd19)
(k 8 23 0x458cf1ee2ec7198229a2fc648b714328e38c3e93d30448438834cb690f4f4a18af88917e50c59a6a608e922c1ac718f11ee46811cbf16634d5d2ac6882245b49ea6a4845b9573047482c97e17e164358bb1d23c48d06f8af3047c8504b11f29e8588f9534305352cc2bc4695705b9a91666499117e55c46a4268817e344af06f88d15e738f92ccc11d243ca0aba498a195f29a2fc6f816e39cab9c63e9432c47889e8f722e608890af1962828d87f16e2ecb30bb1c62fc6f8789824695d27c45c38c67ccea6645cab02fcba999292114ab2f62ec5bca3a6a99ada045cca96716e18cc395f554e32ac5997b1a6ae8df2b61ac2242dd6924243c5f9b62322dc0fa4495645836c598e617c2a8df27c4d456c5d8ab33e50d211e24cc3584d4c151c27ab690f22c4847894d55ca09623a48f)))))
(br 174
(k 7 21 0x1330d6344508f3305231c637d4926a39c9f90f090a924883588d1663445091f19643d4710f38265c9a8df27e39d3d12113f27a738f329a1227acc991b2f65acdf03eb3a5ec1e49f98264da52e6b481561e5731662de48d8b2fe738f727a1c65b8df4dc32c738e328e4dc2d2679426989e93f0f646c5d89b2da51ce9)
(br 180
(k 6 12 0x2dcbd8a18b723260a661827189b9e23cc12223c458bf2326887391b16b5ec2663cd5533a61cdaa8659d215347c4c18bf11a34d3d06d1222349e9372323445dcc694729a1c65fcb38bf5ecb2a4234cdf)
(k 8 21 0x28623c5b8f71c69090f534b691b1d2286524c19351d22c643c7191b12121e465872f2a68d326460cb68718b717e3c4b6a9a68862c879435353f0b69822321a23d932179534609423a48b0df8f30c259c718d11321c49aaaa2ee5bc799230bf5ec554739420c25b8e330ea68634908fa608e92229985acb793316d0e233d872fec6867a6acc816e38c6589b266c68fa2866a43b86d21e1361361e9e22fd4d1a61324cc748cf4d4c884849791b27e6f4879331d26b4608fa5089f86894926626c7193527ec69a566491055236464698bf2e61e24d4598d319e2ed8709a96f2d6aa8a104c8e32866659d1353dac686a4ce8bf5359526e90a662d62fccc850c998e716e908f65b48b1d24681162ac5fb3e7894926a5bc3c49a9c12465256b4f40368d150c8c9355549e93711626d8d14d28e1352845f8b32d622c8d91a1ce26a4694d26cb2a4234cdf))))))))))
(vacT 66))))))))))))))))
(vacT 131)))
(vacT 129))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, false), (156, true)] (rootF 4) :=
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
(vacF 78)
(brp 74
(vacF 74)
(brp 194
(vacF 194)
(brp 90
(vacF 90)
(brp 156
(up (br 160
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 154
(br 80
(br 72
(k 8 18 0x639e53023384d8bb3022a8709961532b66b9822aa1556755b1c251c8f86d8cf0e23c456cc68ce0ce69947182b98708bca76af8b9b026181b4c4957555171172863c47788b99d1de7a555312605bd0619c23c43c4673020cf1b623c8f8bf30cc09a64fd4d1212b244c44cac8ab2b63bcc11131131c25648f9862fc778f134c564bf91f2be6daba2be2664ec6f5551e527e57cae93b2fe6f55b302738ac89f2a62b23dcde981094e1056c9d953564908cb1a6619e24585d9a912127e57c571720c328c639c23c41ce45cc32ba182898d72f2678999812ba7782aa4ec779864ccce8cf48c789813dc7d)
(k 8 20 0x54d5930439c5d8bf61c32ca394322c7b8d31431131b611e57cbf9ce54cf1ab215d1131b4bb0ac936608c715232d7735c12335d7721e5cc7397b26651c39c564b9aaaa981b68fab251c73abe3bc789860e95dc6d9912fe266ac9434ec28636af21ee47ca1862ca19112a64eccfabe2be22cbcaaa55ca93844ecae86097b2662a4e71de152564e31a63c41de3c57328e4ec35c908e929a2a5771131de3c4a3aea5ec0fe9753a4678db2f655587564ae91331c47ca391334cc30639131b57905d491b3a2a8db18e4fc33a34cbb85d11628d792aa549c2ad854d732fa3dc6993b09b1b657c70870890913674d350d811431a62a64ecab91f2265493f0d31ce3a4b98cb1de4b84b8e90da35c9d8e69bd2ae5495f18450c3e98e0bf12331c6d0ba92130ca90a92662b25e4ae91331c6156c5d4c09132a61b4718e922cb9))
(br 70
(br 116
(k 4 6 0xaf061ab66344cc8ba46608eb)
(k 8 20 0x4cc43c6a4c8aee26651c879832aeb68a9955564c327e2b610f10e4d9831ee5cc12243c90936b691f30c2eea39430fe5cd131962fcd30eb21e44ca395b0f728e5fd330919ee43d8702491328e54c2f88b3dcc30c30eb1ee13e1a9225f83dc4cb9239257cc1286be82bca9a4639c75832cf71d648b2204c9232667b8cb1d6c8952133196b691327e51ca98bf28609b5f4ac9ce43c7596245cd70bb95b15e50ca39612ca5fd130b2b7a1f4998998af17e51d6d2867b8eb05fd9739c75ab21b12c2618991d643cb14ec15d1326b9ee20c9086b9ce43c8b8a31e228e35c8b97b23c6987b8991de30c7893b2cc4ec08f0d4c3106214438cb19c699172fc17e27c908b139c698850aa32c7887886b9554ec8f91713b51ca19660f7244608a91623e9160d63c47788511653828cb314e56c2ccad8f7214af33c0c339c459a60b30b67388735cbe86d08b95b2bc6588b33c2fc9d8eb2a4b9))
(br 190
(br 92
(k 6 9 0x3388b3ea1d448c550baa1e39c1751d4db17e518c7286368ab923157184574b095f286368739231a630c708bf2a465)
(br 192
(k 6 12 0x15e22cba9870a934c878b093322e5f9230548992c28b8a1b0e3ad5f0db1a62ae879232be28e8b91330428e1f4a9162a68a689933255c44cc12861c2264619a624668d750d31ce2ac5f89957d73)
(br 84
(k 7 16 0x1a62aec597517b3223da3ad5702fcc18c32426443d0daeaaaa1f4184888a30db15e47caf87117e618cab686b98b3063adbd0e108311e39cbb89934c558cf33ea186d8699862fe328f716d2423dcdeaeea3816d5528e50c7398f0ccaf21f56d37a1831eeaab0e1b65b471abe16d1ee5e4692fd3b)
(k 8 16 0xaba8648c78855d211e260c9986b9eeaa83086d19eb08554584aa9ae3c5772761e234d43177194691230639235dc7b8fa21e6743e9232647340b1135e533a55c551230ea3687a3c4584a183d1e29db521e24ec3a4789ee1ce2fc658f119e37a3e8b122c4ec2ac5f8973dc3a4758de8fa2c48b0f12f6a385887d57cc3032965162368e91e25784094734c5ec748db1664ec99843caa8da6b9131571b63dc7499f1de3c5430ab90f18e50ded57d875b41e23dc758ef554264388eb58455c5899e43ca382864c97f2cabb8a190f10f5dcc58d355ca38d207b9ae38c678ef1d63a478b7a1e20fa5e4652c56d3042be60c9d93301498636c329163dd6d2265cc579752ca5742bcbaac250ce1))))
(br 200
(br 92
(k 5 13 0x1d228e44cacb9a5e44c9331d622e34caf10f5d448ca70e31d248c8b0738d72a4c3)
(br 192
(k 6 16 0x718eb04cc6130c8b8b15b43bc7595f0d7162b69535cca18618ef1ee38c91af231a2647597929a15444ca18d305a1ae2a9232e651c5793b1613361ec4498654ca90da56465)
(br 172
(k 7 15 0xa33c5cd09991755c9f95b27c39c14ec399e5899b2be2ae39c55c8b99e33ee09860ab1b43a48521e26454cd19de38c54c9986516632cf11d624666c738eb2b630caf5dc55cc791f27e56caf8758db2658302645561c7184d95334c4cc4c8e32bc75af61ae244328f11d626635c599c73266746195e54d730e31e24fc554dd94d16635cde95361d7f)
(br 72
(k 7 14 0xb69331ee26436c3d1e23bc7586b8e71e23ac2da5fc6b22c778164658558ef1a61eada128550e717e3bc788d31124d83c44c8b12663581e8eb1de448250aa26d3b0e6ada60c6b91e22e32c9983dc898eb0d5552ccc31a529a21e5356d0cf06d99f1d61a885754cc88b9331d6134ccba26c4f29a555579)
(k 8 24 0x12311632c6390f1e21964456d1470c19475b448c5f8e95dc5889935cab8f145c28eb6862ce4a9a56caaaee0da3280d4328d2448ab81944917e2cc4488b1b435c69ab643cb10a38e75b4a93062aa4c826630adabd97f07555b29a2b6ba8abb2e51c59adab9843c6d8ef15e2cc678f15b53b2a60811665348b878830a0531a2cda36ac67adaaf8264652aa6956130c0af30c429175dc535a92f6d884c90f07ba6643c55cad8ad8bf1a62257730635633c548b357cc30e921e898308ef1d25787390a2c56d09190f19eb689915e44c698ef10ad4856ca68b32ae409e20e90c21b6428f1152b68994ed8709190f1de3ad3311634c8b8698d750c588ad85388b2b64cd5539c9f8ba8e751c06ad591116233c2a51757c2ee56dd52ea51c2ac679c157c4cd8d30d79)))))
(br 105
(k 7 16 0x898898cf17e8b8898e12a645867ab2264564ad8ef1c6384af06091315513f23e44d173849b05f91345ca91562c44c8738991de384af194574f11172ae1e25d4ab9835b4194bd9793525b5612e624235d5b23e0ca244e1067a462fc8f91e44c3c54730c5d4d2b021594844289710e24c38cba9592ba4848b13230cb9)
(br 85
(k 7 16 0xa91c23688536c609431431f4998384e71d657db913322e17f24647ccdaba29cac91736c47cbf89b152244e110f28657cac93322e3eaaa3c43dc7792333e286bb87495e57c8b87d1e2638898f72aa3c4cb1550b31521ee2e4778711d229c5788f194e109132c194488b311e3a4518af4ecc3)
(br 95
(k 7 25 0x146678e94ec638cb01b14ec911126199e35c196b684a1d43289710a3a4638db1552ee5b4af91f3ac6706509d91f22e788d72f20944299e1866f4679963a46d9161e25e463aea1e29f81749095f2a65fccd9165dc22cf71d6146184242c6aaa0a35b46934a32952034aaa43cd29ae30c7895e2764fc8b91f15ed48bcb021bd266758a30a92bcb9)
(br 195
(k 7 16 0x14335c708f70e11b6d581b4a69c2bf9111212b25c88794617243cac9c12be60451bfa1ae1c22bc831de14e26ca1827e55cafb7e458b735c708af14673b72030ab270830cd70ef56cbd830442a765982053b112384a72421d233c518af0d719ead99b242458909522ec24254c8799f35c429360910a726c54a7645ca195336ce71eeaa80d56d2e62bc16250d3b1ee29c7795b33cf1)
(br 97
(k 8 18 0x22655ce71de3a57f2b218d3163a490aae1d25657f15b312cbada2a655c60b0619e3a439c67982bd835ce71de3a5771772b63a4af1ee15515e748e7276788588658a313229c4d88f1de60830470913594c08d28eb6243a489a9a21e694c0ab254ca39162bc7b8f119448cdc8d19173c57519f19e44c7797f1d254c39d972ee1ce1aeba8ef0a313229c7798221e6e4a99552a4650cf18e51c749e20e93847895b18e57ae615321e31c789363621ee3056d0e9554328d71c24f8e717234660c748c10f11d63a49d8e12b2aa9662b22e4789622463a4ad8585a51e2329795d41ee90839cb10d63dc652a55f)
(br 185
(k 7 15 0x1530e139c9182be694d0aba54cbc89139c919823066241c27398b45c62cc1aba18256489891b16625cd2a61c23ac90af2cc87586d8d743c918e11620b11465dc75a6626654c384e321e48c8b2a44c8609591b626431e7390f1323a55557444c7392329c651e20e90459474ccae87b1d62646522e6b88798e33caf051d750a91165793f734b9)
(k 8 19 0xd719636cac8a30d72bcbc8778e92e43bc65b166052321e44ca1845c7b8e11de2bd231d644db90a90bfb963bcae92262443c909895ec1d6488a962c574998c71c6565830db2b245c9701f55d2667390f2f21de4887390f0e72463a443d995e4b29892be60c63d591b6b687389914e32c8b8ef25cc10ae91319ecc89095922650d8d1332b2bf88999b2460a92a6329b61b63846b9d2bc8919332b255d8b06b9ce66c8b9230e14ecac88b8991c22a4db25c4cc8b8599432ae4cc8b8a319633c916248b07492139c9198312e384ac91715b1c24ed432bc54cac9eeaa82be3dccf2aa60cad8e91364cd3b1963acf1)))))))))))
(br 83
(k 7 19 0x1870ef5955326e09b8db1546091b5ecc48a944c3123bd5d3ac136898eb1d25d5811175b45754727e1e23ad4314716e5b4918aa8cf11ac38a912f11e33c3c47497e6194358c3ac3f8a913630c51c8b92328633c8312e2fc468652bc5f4b49472860eb1d250cdb19e2344b8c7594b90d78e7194a19630b1b0e3ac918e7554e1)
(br 76
(k 7 13 0x738f91223dc7894308d1a5121304369432be329ae06510a6255d0c71ae34d873025f4a18ef2bc19e35c4b95f18e368891de5c83c4d33121962ccd29573bc58cc5a6e30eaf8db3021ee3c47795f194c31430af9671e25ed5d58cc6878860cbdaba6446dac6488bf9832a633e7191b56444c56ca196139c718c70f125e50c8514318645c9795ec389791b3bd55)
(br 66
(k 6 18 0x698db2445b45f8ca2345c9471370af0e92e5652beac8ee9c51f21c62a6488691b623439c469d6e88b92d22ae4fcce97f32e58ca992311a11a664329ce3a4b3ab21d6d496d1deae8f1)
(br 177
(k 8 23 0x2be1b4695870eb26e36c678479c217273870aaa1ae23c678f12cc3843295e1b61945797e2ae26eaf8cf15e69aca2f656c9791b5d43843a23e959352384bd9370d72a651c9f88b2ea194d318e38c748eb0f93525d4bf1e20bb1b4788e139c9b0b2a464fc9b8e91c63ac5f8f10e139c679472cc4844897212335c5f8f118e155154cf28e1211e29193f0ca6995e0d097b39248aaa194ac9c128430e385653421232aaaf8e15d432eaf99b19e2bcb39a634a6655930651cc30655b55d)
(br 174
(k 7 17 0xad8d332e51ca11c25fc5fc6b8db2eab28708c32ae56ca3b3e1e20d3234559c211a3c4eb0788db0a9b126c4bd9613acd09225a415f45c898db34c559c259d550eb1c2ba85a4d098318654c3f8bdabeaaa46c58bd9232a66a4b386b9a316927e43cd326e1227091a038b0e45c609691691e29f923695830608aaccab214733260cb39891956d)
(br 97
(k 8 21 0xe73044883a55f26e54d875642f6af9572d228c578cb22615914244cabb1a62460da509b95ebd92270844d8b1a561d5b12f3ac48cbe9a918212317e4dc6d8d71c239d873161d518232b0244d5b0788aaa984d8ef19e2ec748d711a194aa8bf1e23dc1de4dc5517e60432b321ae60aae19e3845f8e91b635d670ef1ae18b26c5584a0cf2c44b8af154709a613722e7092357c59cc58eb1c22cc3dc6395735c908918e706dabe46c37e3e5a5236adb0e55cc105534c384910651d278adab28709a91d224635c142709211ae624c895561d530a99c239c89955346ad8ef0e134c788eb2da14d1b4c090f14d5b4be8f12aab386d8d30d319455a8e1671d6328e957d75)
(k 8 16 0x15731216c3f913384ac8b08f90af9a661ce11ae664910c79a6564c486d59c8d857d9f226624c109111a1a6194cf8e73847486995317e31caf9ae15f19e224d32462fc74b162462d2ac95f305651a91a638454826e908e9146328a1942c08a992f33e5ec9fb16302b3854ad257d7503288d35c748e118e2442be5fca698b1612d2c19670a923622cbf0e727c372604698e72a4e114644c655d56d17531267cc096d0e92462ec678bf5ec9f9830d71822fc91869ad23281ec8da4622c1c2aa9663a43a8ab17eb39472bc14625c6d18e244b9)))))))))))
(vacT 156))))))))))))))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

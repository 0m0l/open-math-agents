import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1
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
theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, false), (156, false), (84, false), (66, false), (70, false)] (rootF 4) :=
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
(vacF 70)
(up (br 94
(br 154
(br 112
(k 7 15 0x30c8795b26e4f46d9592a62ae54c26cbb8ce27c2a98e07526c1548b94727e479460551aec38d53622a610f51c9ba26698699b6aa88c9132220ba17c8799d2b26993f1591ce4440ceac9551590ce63b0e4fca3030cd534c6b8ab9232b6639114f41a65fcc30d26d94215934c5593b1d630cb302e86b10e2ccb2a7a36c465590c254c0f64f44994220c3a8cb0762cca31d6458444ce937604b29a92b6266ac8d0aaa354af)
(br 72
(br 80
(br 153
(k 5 12 0xf154cb99a52ba17e9d9812262e4d50570ea56c5d9ae1791576355528635cf7)
(br 69
(k 7 13 0x19e5fcc48d728e54c6a85648988914648c5f9663555d0698e74dcad95315d31a54c54cc48aa989e215723e23e50d6f19e51c5e52331226e57cc6aa6909ee0ad9895ac738b35746b8f74ec4c41aecb85f5644dd2122651cad95315d4ecc1)
(k 8 25 0x3c413e62cb59533c4608ef55caa97733c6986a8ef1ce1a626e778e7574aa95b23e618bf8d528656ca997b2aa5e49f8e74ec2f61de54c8f9550f66195b276534cf28c4c44c4c994d2d65cc8f86a8c155c47c9b9555bcad9864fc8b8cb17243ab21e52de34c6598609b8e70d4e6875564098ab2789864fd3b574bf0664438e695b34a554d30aaab986c88c69732f660433c5f97b34c54c9bb3232c65ce723e2e5210c32de51c6785589f21e6086ab0e50c1fc678c331a5bd4d1374ecada2617626cad93f17e6b86984493b2a656caf98228655d1727e0c165c3f8d3574db09daba14d2b64ec909860933222cd3b26227c5d9211533a62d656d5d29a484b799119ccf61c2fcd327e9e89f8d72ee44c908af8cf15344c6b98928e17723e54cbd96b56427a354f14ed5730cf7)))
(br 96
(k 7 15 0x13e1f4738b135c1ceae9333bc35caf0db1de27c5891326c224358713262dc3dc7d0da43c459661de32cd887d2ba3a84789913e35c6da761371d639c39d7b30c39c7789b16632c6daba1ce574b58739663ad570c343c39c908db0de1ae32c599861d6b5839c778db575790e71ae33d5916b43d6f0899592a66b8db14621e32c9b9571b62aceb13645834d312b21867593245c35c4d8cb2a65fc878ef18d21eac8a34cd55)
(br 153
(k 7 14 0x2a65fc4785649b11e618ae96d0bf93625c47986ad943054c4597b17f2f66953b3c4484af2fc1ee5bc909e22ec5795926d551122e41762bd552b61ceae9ae1e235c8c8eb31c30c5c8d724644c1ab3c4eb21e35c8b156464cb)
(br 69
(k 7 21 0x2ac91828c3d5544ec51c9d973154418b11a64fc1749f93d0618d326233c4f91f574b797315d13e6447b93f54cad8a989f23ec68b5a421a8752fc2b691858ada3dc5f8aea624fccb0bb0c31f4a19171311aa4fcd326cf102ac5f9b663ca3843c8f95b2ae4dca393b0ec418db156aeaaa4fc789d618708b87a5e5fd5544fc6a9e21362fcac8f15743c43c49baaa1e233d472cce7)
(br 159
(k 4 8 0x2649d9171311ee698eb196788db)
(br 87
(k 6 12 0x9e8b90aeb16698c710f4c4898f71d60bf564678eb0d71d64dd5d56c2322cc90a264c46b8f71d645d470f11723ad431bd19714620ccf1c933e60c758ef13d3543a8a35553b)
(br 123
(k 6 12 0x19e1a651d6d19609e95530c5897e26c0991c45887f11e5f94333d3b13717e26413d14651cab93632c598bf30d5516d2ee51c3e8cb3c521)
(br 76
(k 6 19 0x6a93b0b104a0833125dc4f8b1155871a61861aa5bc2f8d319cbf18e13e2dc6387b17634c27a13d16216d3b186ab99e59804a9d99e34c5b90f2fc8f14d22e34c34d5d21e28c9b0bf11e2cc69a4232cf12263ac6b8db)
(br 183
(k 6 17 0xcf10e19e9e8a317e624f11b60d327a354f11120e71ac8784f16228c9b0ab14639cbf1b60bf3c4cb1872ccc32264645c8d7061aaa3c4eb)
(br 30
(k 5 10 0xf139c7593633c2c4ef0b11de2fc39c6791f29aac9312261362c4ab9ae36cd3)
(br 198
(k 8 21 0x64c8b92106793d336788ef1b63ad570c31d647c988f15ec1d67895d59489981062d572aa788ef3064dc6d97b1ae48448c788b71dec39135fc1ceab9113220a326c5f8b319633cc317235c8f9131370aa75890a9abb8ae9870d734c89ae61890923548991118664cd8aba19330c759e2a984dc919531b6aa9215e43c49e8b923236d4319316e30c778eb1b650c5c9131aeb586d8e70e7156c39b11de35454c589b12aa624bb9653221e72fc3e9aa13e5942485d07d574c481c44d98624c418b1355873c53b)
(k 8 24 0xaa4d8b330c5f819cc33ac15f2da43c9b16632ca39860758971a6338b693121e4ec9b05f8d333c8f0388ef33ca302a87b19cb30b13626598619919c19c699621890ba9d84929a4c4699663ad6b55cf10ac871196619370b919e56cc38cbab236c5f9ce048d8b326ac9472be594c096d2ee3895b1d626c7382cc5195317e56ccf61c698989212b632c75a9a0bf26e34cc36242fc4dcb996d2b6c38d3354f106993722239d311ae44c4f413e6bb0e6c4eb0ef13d226619171e2c48c1863b0e1d4a31b6aa89e9832b616d2621f49f146594ad9892ee679370db1e228c6793d55439c6a82fcc307d3121bccf3c5874ed5d))))))))))))
(br 92
(k 8 19 0x15454c3487b194db19607d3ac0810ea649d630c508ce43c4cc918c30c92465b47f2262264dc5f84f87b14e4cc679c630aea638184368652644586795b10f5656b2ea698132ac9472842f86d354738899370324d08fa30cbc8aa29c13e54c499924dc61b0e22ceb1a6354970c92665e447cbb89f30c918738c30a71862fc649d63386d8c72460db1ce758c719d870758c343c5f92322c38c324eb1d230d6d28c50c39c3eab245cad874ad65b41b4748ad873a8e565c70943a96513d0d71d65ac698cf14e5d4bc959116a1869ab647c9193308b1c126eae95b51c34c75194af)
(br 87
(br 159
(k 7 14 0x14e45c2fc9909f2da3bc7d0990b697f1fd3b22e6a8e31732b65b4589a613e1a46a9191171ce2ad590c91aa464588a31c64f5610f11c643d6b1592e638c78947232ad8ad8f121e5853b0788a33246a8d72e643d650ac95b2768c90f2ca1ce355735b4c1)
(br 173
(k 7 17 0x45cb591361cbd8cf1c65e4698c317e48c5544c98b26e25c918bf22634c718306aa9213a225c7d2466083a45f84b146648c33c430644c7d12e28e3ac6198314638c679e22fd3b13b18e48c6a8cf12e34c6b8bf0e92425d45f992b6aba24609d9ce48491aba5d48c9829986b8c9119192b58bf1a648c678738d330d6f)
(br 157
(k 6 14 0x1362fc9916d2b23e8f70748f71843b29e955264d517b28e564cf1c61ae3ac618bd869184888cf0971e23ac991121923a8a32b20d53c4648895b4c11590879ae38c6a8c244438ca32fe3a533)
(k 8 18 0x3ac718fa1aa3ac1f498aaa48d5d0c91c62fcc89312f260c62cbc9613063547195530e3063a47195530478ab2bb86482ac758991466491930478ae61171e2ac97d1d219234c564789aaaeade1af3123dcacaba38d4d08b8c95646b8d309f3ac5ec3f98b19e35c5d8ab2e6564e70e70cf0da704c68550eaac8f71d6538788eb12e4ca862461662ac4d8e9704618718831541ae3acc91021c44c83291238c354ab1860e7534bf184324588990e21f4918f718638ca31235fc28c8b9771810fa1925198d5642421d4619122266346116b24630c77afe28c74aaa60a660ab12e4cc87a263bc788eb03d9d634cc916d5ec162264678c90738c366cc144d7f1551e2b982ccc19111734ccbc8e33ad770789aa33c69ade0f71d224229c7490f30459a263ac1113ac9f14e33cc90d51111c675aee1e269ad61d626c4ccd4917324698738749211cebb864ade5d455573304d716b4c547))))
(br 157
(br 96
(br 159
(k 5 13 0x232634ae8e95e47895b1195ac1d24dafe3dc1e29895f594575610749122be3c4759623dd6d)
(br 189
(k 6 12 0x6a9863a4648a71c61ce3244f8a98e91924d8c328e5853306d8e922639c61b3e1ce38c6d8e957c4f8c957413e648e71b630c878a73ac2243e8a722636ccf)
(br 80
(k 8 15 0xa995b3022ee13161cad99d2665557127a302674f29a527abe89e9711b63bd6b55c4f4648788e726e5e42d2fa19e5e46da621711c69e9791b639c898fa13727aab86d044cf28e733e2e9ab1869bb02af8ef57474827a5e467b3a69d8d1372e24f5572aa4ccad8558d726244ca19332b65e4705555ac55553171262794ceafeac8ad8e91311ce57c4f8ef5743a48793d0309cd2aa5e4f2abaaf87495923c4fb2e17f39c22c4b88f2fe35c7385d16e26c559aa36c5f0f13024c49e9795f469)
(k 8 20 0xeb1d238c38c6486f19e3dc77877a66574618f126413339c499232323dcd71d230c878f127c1ce2643e9ae3c48b0cf13e43ca304587b89f18661c459124cc51aba43cab06497f2247b8550fa3bc970ef16e44c6d8f70738f726e38c3dc71b1a3c4998ce22cb10459ae3dc7493e1ae4b861871b1a3a438d3330e22c879561191ce55ce321e5191e1d21de35c758e30c91c6c18e955c26227d5522628c648e95743bc758999ce232618a32fe555592cc2fa28d5d21e44c43cae9863aca70f11ae36c354378d71ee1ee35c97054c7d2fe6a95643d331d209e95316c7d16e2b22249710636c748e30444af9ee19c6d93d0ba11e788fa15363499861112328e92ac2ac4193e35d5d0f71b635c8c90f61c3bcde89f3249b))))
(k 7 15 0x19e30c2e8bf8c319e21cc78ab0a157cbb15b1362c4b68c925cb58519553123545f96d1d22ba25c998b11424d8c91c67b817624c4f87d3ac671ee1562cc4184192e43cd50bf05ed592b662449976388b116667b0e3564ccbf8971ee2fc1ee3e8993553f04f942624c096d16623c439472a610f4f49b95b2da51d5d09f8e73022dd532fe3dc9e93631e0878e29e8a32b26199e3ac8b))
(br 69
(br 80
(k 8 22 0x1862fc5648f8bf06915929a554918aa47cadbca158930a393d30e554b59432b63dc5fa26be8898ab9ce5acfe95b17c554354baab256c9b19e54c39c3dc4f8e719ebe8930be10f39c538f723e17c4f8cf184bb1132aa1b444c9b97f1543e923147176354bf9ce56c971461aa39caa9d209e94338c7d2662e64cc1f55527a56c23cad9c63a4a18b78252ea38c74aa689856ce71d24fc184518cb4cc35c8f93f1794cd5d24609e8cf35ce727c65c718e90e732e5acc393f07d4cdfd54c43c4f8c32ad591592263a44f9366089181e8cb1a66fd531ce45c679373c445c4dcc30c326ca9850c678c3246ac95528e1c6ab95330531)
(br 76
(k 6 13 0xd21b4379332420d33055908b937304afa26061604ac9233dc748698e909193623c678359962cc433c41a4248c3196186608f11c6759a90eb27e0944b9230a9aba4fc759e23a531)
(k 8 21 0xb311e21c4b9a62fc4f8cb1ee354a98a309713e6b832d5513e0d30e9089a6633d8b2b65d4d293e738e31b66b8598cb04dc9995662cad8ba91954ce30893545d8b3196898d70d51ae4b8fa6088788794727e3e8e93c4224608d89532ba2fc74946112558e71a636c6b86590f1ce33cb330c2be5d49f21e5bc2242a9b638c6586b8a719614e32c36d55224c11e209f12e3044088932cc33ac38cbc96d2461f44b8d30691b443cbc8898eb08e33c4dcb69232f2388526081f4759867899123219e354748d3232b78464c11963c4618cf1a6186358e90eb2fc5390e0698cb1d2619e25e4899915649f8758f1186999312c43a47b8d50e717e3dc2a6738a998644cad9a607a91ada0348cac89536041c6aa8d556436c30c6da26588878879171f420d131d2608485231464cc7485197f564879e21d22c454c8797f1d250cf14c40c23a4588bf36c718cb0184419b62c579304998f13ac9b)))
(br 81
(br 159
(k 4 10 0x32c3bc8793661c0873243e9322ac738a71c675919)
(br 153
(k 4 9 0x32c6489f3043bcb09732ba5d42ad6d22639cc3)
(br 77
(k 7 16 0x5d1961863282e95d5d47b836cc31d621e9183ac9196d5d47515d194154cb067325211312263ac5dc6d99243c36c4b96223e464898eb0c9232b790f54c3a4878ef48c44c9b90f23cc102fc6498b0de36ce921e3bc758e7242ab8ac8eb2262fc778e756c55c7ba8621e4c463840ade23c5f8ef54d87)
(k 8 23 0x156478b71263dc4b90f3046582a85d9de43c5586d94e32c3098612e12e788e73ac62cae90f1562ba658bf26e1c650ceb1ee18648c738c90551ee51ccf484810e71e21b61215648f0f732cc3073a422ac758cb1d23dc8ca264c4b10cf2de3dc749210f618232c7b8d22422fca690f1de2ac5644dc90af632d570e71b6a986d9792263a42a8f751c564658db1dead9865081d6718cb039c9b89354ccf95723e1a4c15543c50f1ee464918fa0e320c65a2e1e247c4b8ab30c45c6186191921e6d8f723c19e1ed5d1ee5988991f24655c36cc30608c32ac65a2e09098289ab65083d8cf1860cf23e608f732c6d94e4388b94328e594ad85d8eb61c186678c930e328f71961ee33c3c4c317e32c74a422b63ac604a187195d4c44c4aa92321e285590eb1de1d6b7aa656c8715d1d64191330499))))
(br 75
(br 117
(k 6 13 0x4cd5305642e9024c48faba788b295313636c7393d14e30c9b820cc918678b0e18660c658a7266266184b997e2ba27c9998f56c8f9470c096d2b254c658bf06a2a62fd872ea648b13c467)
(k 8 23 0xe71ee43c5f8cb0af91f3dc7387391321e3e87b88713e39d332860c2246584d2ab232c899331d24c947113132ad9ae09b4fcbf8931621d43789f2b643c54c7387385f0ea36d6d2b227cadaba0e71366d95b19215c698cb1ee2c435c6593e18e34c9b8f723c196afaa643d13157196284be8438d71ce5f55d21e9887394e26455cef3041d2ae8bf21e1a66ac4fcab97b1a63045087518e4dd5d0e929c3a46985d594659367881372f645c659e25848f92155c47cab97b23235c69aba2ae48478aeaac88fa620bf3c46584d95d1ee242604ba97f2ba6d8b315632c55c5555d62cc19ab57d6d12117e1962fcf15cc8981ee484a1156608f114e27c478bf0899d23549b196a98908bf1e256489ab61573c4bd93151c1d25648997517e4787b93e9990f0bb24643ca9856cd709886336c5d87d17b51ca10b62ac538b33047893339cc3))
(br 76
(br 159
(k 5 10 0x35634cc08bf1ee6497f27a3542c421e6d9d63c43c53105d2c2464d2ab23dcc1)
(br 117
(k 7 15 0x2be51c618db21e1b612112c3088322657d0f1e221e5542261acaa8db324618c2ac982165112bb85d8b736c618a7106186af8748c327d872220778ce44c36992242242648f110f0ae99230c998788cb1ae29d9721c35ab21e249982a9836cc921e3f8bf)
(k 8 16 0x610cac09ae1ae30d5908994734c9b0c71132864ccd71fc35c6186d1965f856cd326654c34c7b9ae7185d9133a42840c928469b026b85992116135c899432664dd59034ca9947284d70fa47865855ca126ca39331bc5747b8998b121e54cb28afac25cd811572ba4cc574610d656d5915b1920835755326e2b2afa26719823bc10f2ba9ba7a5fcb98cb2d621eaa95b2660b63dc21cad98234c9b8cb17ea99e227a5acbd89e937634cc8bd8e910e2cc9baba56da90c30e92a65acc721e2fc26c4f4c3043ab24f55d34c34c34c9e8bf55c5b87493d0a69a6ae98643d871432ba48cbe822e719bd1deab94326e5555910f2ba4dcdb15d35c5891330531)))
(br 83
(k 8 23 0x48c2ac588811421ecb788f3a4c302d98644c6593717e48c6d883156186448c902ac6144c65942908899571d6444bf93d15750c1cea19235b42ba44c870aa5dc588e71133244f97b51c27a19c368c72acbf8ef1d6ac8594930c607116c3383d0759c63291228438d4717c3ac3acae8558e913e3ad752de89aa60c72ac918f71de3ac6907d0c63bc2a88f30c18627cb286d1de43921226678226679331ce43861869156478749263ac6b07190e48c2ae484cf1d6a98671ee65982242534ba97f2221d6ab836c878c130c738609d69b87593d1ce30478a861133047b8f11d61e248c87a7a4446190e5d88986f12117e3a8304a386d15643d311ee718659d6192738db26c10f26c7598236d3f)
(br 80
(br 152
(k 6 12 0x13d21e2fca3986356438564bd8e3574a385986192627c33c738d71c64789b1deab84da861e239c4d89f1ae43d3f15d0bdaba2ba6197330eac8719894f48995554cc1)
(br 120
(k 6 15 0xb9976304c6aae43c7b8d306988718eae8e929a9e95526610224cae86d0870ea24cc11a6a9899ab65d448537)
(br 96
(k 8 19 0xa193632c6855b2d654c22e4cc879365cc6595b2a6174b59792bae88879532ba5d4ad9432423a41c618436aaa26eae8cf12154c57d5b745130439374842e6674c32864dd570d72262b6738e95bc2426190f26c9e93f13d2e64dc6787512621cb591f0e735c31c908e344c9faba0898c926eae8fa12148c899192aa4dc87986a988787398635cae87490f1c6b9a6610f2d65fcaa95656cef56427a4dd572864fc21e30d591ee6acbfa662be4dc6a8ab9ae38c89933039d191965f4d72f6a38af9734fd5d1132f610e5e4ba8ab06795f33a24d5d3dcc30e35ac9989b54c1f4ef60421e05f26c0a49f2ea448a99063bc2242a8de23c30c7190e2d8bf90f1de6040c3266c69755dcc09ae338918778d330236c4dc9b2244cc8b90623c6d08313e3ca6f4a193f22e4cc870878ef1f49b2b6554611752f26043cac08e944c1941aab23bd5d1753025e57d0f0ab255435d5727e43cbe9214f469)
(k 7 15 0x2b2739171c615638c7f1130d719c1c63dc618d336c38c69ab60d319e898d60bf24647c9e95f3dcab0c30e243c6985f90f30e3a85f0a69591a45b9124d8c2638618899793a41f47b8c313e23c128d222623c4f86526c99834d5d22e21e47c8303e9ee34c930be33c44c9f0fe26c23e6b86519cb5933184bb))))
(br 79
(k 7 17 0x3ac3399235487875825224610eb1ee2c4f10ab95534a6b9311d23245b8c726e24239c589811aa33c658f145cc11211110eb4c4c38f75ac8b9761ab2fe648d51621926949e9371624647b90f1e260a7e0890ea308d51761ee2cc3489b03097f5b4634b9ab2aa92321e32c778b1304324f14cc06a93731c9b3c487855166194678ef1d632c6b8678eb1d235c909122fcc3)
(br 71
(k 7 18 0x34c638c3043c870d2698d722638c8b8879131863e9822fc748699331aa788a193f07d305310f10fe73821e564618ce6087f0cf28e4dcf117e1472f24dc909332a6619ce4c4b10589134c46196615934ccb8e917647c1b6608e91ee5ed37022e30c6d44c989821fd472860e31d239c618dea626087f54c9f87198b2b23dca18e917630ca987f4ccab)
(br 73
(k 7 17 0x324918d50daba86a9233045d8651ee1bc7d05d8aa26244c3395727e36c7b45c45c5d8f71de36c638378651de3c45717e26c6a8d32ac5fc558f11aa44c918f723e4fc324898752463548c8f7224878758cf1aa45cbb2cc3c4878ef1b63a4328bf1663acc30eb1e248c6190f0c7166778bf4cc0ca43c778eb1d22fcc322e44c3c475a664c4b1)
(br 77
(k 8 20 0xe31ee1d43dcac8aa2c45b4322554309531c65756d0f42a8ae8ca2ba185812b23546d1e21d234c9e8bf1372623bc5f440875574879861866f4718788fe0919ae648d50e93c47d1129098e0571ee1a46a9235744646d88f8db5646b98623e48caba6244c30c1d21a45b8caae8748c922e38d571210d5464649555647785746b8b7195312241a64643891f22eab9621d23dc98a7e1123c50f30438c564b6aea3dc35cac93722643c328c23243dc748ef19243cc10811d20be5fcbd8e71deb690f3c448c8893d22e2269b8b12869888b8b121e35d3f2ec3c43a47884dc9099236c5723e1a4c117643c7388886d0ce154788692fa379d62461d235cbe98644c7583dd6d2b23bc89aaa1d22f90f1231c6354608f1186638878f127e324778eb2ed33)
(k 7 14 0x8988c8eb1ce618748e330245c648ac9551925fd3713723e325530f751c8c865a26ae8d896b21e1920db3255d1ce759194fc5ccb097f1ee4fc6394316f17f6347baaa2dd3307d1ce30c6d8eb05f16632c7197f304304a98eb2862cc5f8c31b521))))))))))))))))
(br 72
(br 80
(br 170
(br 160
(k 5 12 0xeb30e384b396f26258c1c2625131862fc6d827a899c246cd09bd34a36cc71de4ecd5)
(br 42
(k 6 16 0xae6093130e534c884ec65969262ae9211ae61cac99138c7b8f11911963dc29a794cf3c46d9862d6758c391108b22e698eb18e58ce1)
(br 102
(k 8 18 0x1130c231c908919172c6386053ca1c25647d06f23648419e69aee56445a8e0a6a1e45ce14bc2e83dc459a631c70845c5f87f31a698c111648d5d2c636d3707d0ba6245a441af238448d6307b24636d5d123116564618c10f658c6daa624255c3847baee5654706f28e1752f27a4d8634ac88b11e26c4398635c26cdb19e38c30a7608718eb488b0e12f22d2694459531823e83d2ba1649b0c29982c63dc9d99e36c8b13611645cbbad23842c86113e35c22eb491b2ac2ac6d98e31e31c898611ae99a860fa19638cbf8c118e1853304dcc31c631c5f8cb2b27b861982695790c119631d5d04dcf71823e83d26c8d8879572ba48cc589b34c4cc8315d18e1f4418cf61cef)
(k 8 20 0x2de3c42c86f6f4ac8c19e52b26f45b95305d2b264490ac63dd371634bc5bcbf9111b6564a98f761c2fe444a6a2e1bc7baf62d25745ec34cd29873dc6da6e1966acb59994bcc31ae18d1ee1ed130f718f25eac9369983c4c719e2ac6988b23636c6ba8634a5a42fc9b95b2e65bcaf90f28e338d31827780ab2d27895d6356b0184ef6343dc9b4cc2eee88d29692ae31a6095d10e778788f72223bcaf84995f1b6a99366184d91605d634d2b121162dd914ec708cc9e52d21ee276664cf3c48898903c5a51366249d9315a4908ea0745089e23e4909693724ec7131235d6b3544c44ec989c61c4789112c62d22d24c4e31e23a8b193b3125ecd513b36d5d0cb2f6484b49431e22ba1b4789b92b23a9d606196f2a65ac6db166987502e8350eac59aa31c695633853d))))
(br 160
(k 5 13 0x8989eace30c2ce708b9186da9a517e36c8f8312664879a52b659d132d2708db31c7793b)
(br 166
(k 8 20 0xa38bf23e36c4dcbba2e03846991759c8f89b51db558c06f564c49a933e58cbb91759c8fa3619d136669171ae9f86696323e36c5b84dc7c8db30d9d39a35d870d32fe58c47d3f2d2b588f8bf1b645c564978db61c6b88ba7e44d7915b226998899631671c46b8e139a2be5cca996f27e384d30f119a4d91630e58c6b9130b199a44c8d8fe1812b61ec9b92323622ccd1ae634739c20bcaf6788f90bd93e718d71b639c9b0e12dc7d0e71b654c6796f2365e49989b831c473c4cd1c235d430bda11242052164c3b1a6446696b3c46b8f90d33853d)
(br 158
(k 8 19 0x169182ac92f3123025bcb391b25ec387342ae46d8d19ab48e68d699d5a587564f11f261848c609c57f4c49211f2b583e9c233e5bcbf818645cd31ae7085a48b9a6718db18eaf8708db65c2fc8796e1c238c2c8bf26c18e57c62d972de63cd495b3846da6e26e28e4dcc1b4232c668fa9a144c34c2e91316ecb9e230e5a46681c411c3d98627da144c754e295911b1a645d693846d8f91371a6718c15ec22e23c619a622e1bc8d88b2f689b12ae82d25ed5f3c4718b73120c3a6e21cddad21e23356730c624d49910e116e50d8d5ac4dc8788b30422cc49672d62dca190f6053b09b15f28e46c9d92f3dc7c8e132236ac3816e34c2a9e238c708f96d56b13b1c61fc7c8d318e3846bcc5a6e30e36c9d99b26c68cc59670e137656ccbb9a6a5d557563)
(k 8 20 0x1823843c4608e151c2c9cd06d947694639210458e12469d93318eceab636a674778b731258c48c8d9c219e4440aa744919592d26258d674d485dcf10aa39cb198716eda8e10e11653b18eb385a4bcace1b648445b3a699730bf1b605a164379630ab384334709a6b3a7e16e5ecc48d317230c6da3e1de27624c379823c415666a7e05d28e719c258c698a989b24618b22639da357c9d9160559130eace86a25c067334d29136744b9b561c6088b07d58c3849315f2c69098615b16e24c5586a5f8789572f654c778bf17b2c60d4cd2b663851c3f88b334d089316e48466c608b726624d1318e1162fc8992116e22630c5c88b17eea80ac48698e336d37)))))
(br 96
(br 115
(k 6 13 0x2da5b8d31332865ec6353b0c6ad25bc44d7b5644c9170b725e36c698ef1bc2bc4c8d358c4ec4c89f17645c698b75dc6356d06b89f0de5b8ef57555)
(br 75
(k 6 14 0xd2a76574908f918e34c618d7030c778ae1ac7d22e5749b1b60d163469912aa87c8c303aa4644ca38d52765a4b689d8d33bd5d1b645d3d)
(k 8 20 0xb594336a624d49990d71de2cc458e31d48b8778d72d645c3321f23aa32b2ad21462cc5b8d713e4f4388379771a63dc6189f1d650c7c8c49311d630c8ca7ab48ef04f89901e93d2acaf564b1834cab1328984c85d22e0da4cc718f91de5593607d31a0dc977246668af0e2d6ad2344295b41861c58d17b2c24ccac8cd3125b56909b46c2dcd8b4a22d3b1ae6a817f2bd5911244c999562644f86191713322e36cab26c5a53b1ae2289998913250c34a1bcb719a57c6990f38c1bc6689b1327790622e1ee2cc7793134c26c6b9652d22cc658ef1892b25a51924636c8321e3ac5555418e30cef1a6021d132244857b0de4f42e9560fa4f4389333bc6b8719332c64c49d8988d72329e8711aa3a8cc9693426249d89f1541a6898d71de22aaa0f90f91663aa32b28334ab0aa1d49882bc378752dcbd8cd1a64c5552320cd1a66a9e52aa464989de9b808a26d552624fcb29566d81a8718d71deaa87a3ad5d)))
(br 174
(br 115
(k 8 15 0x17e5b8d35e47097f19d0fa2ec1f45f8e12bcb1a6e1aead8a089dad2bb85f8d30aa384172a086f44c9088b16936c504a98ef1ae3846d8fa4d8708ce8af1b63bc5fa82b08579dd05fa7644c699e250437857878a264ec6b8e12dc316a0ac21a657c5daee58c3c42ec6b86ac4ace17634c4583788b1ae438db1133c44eca98db5045c83c44595e36cbf18d18f34251dab2fe2fc678b90a387d2bd7759c33ca98b91e2b1ada0871b6b69232f64845b8e115b2d233ca99a63bc19c578db2fc4ecc194728254c698e11b64d8bd8e11a62242e88993b2464d92158d55)
(br 119
(k 8 20 0x9893231c379e257c698e31c22368c8eb3021416749885d3123a89b8ad9372ee9d8618cb2ee6689e95b2fe4d8618cb08f0de46cc393e25c4fc186d0a7a4dada1374ec27e51c6718727ccd18e34c34d770bf276b084d8d330e46c9f8698bf36a9eada27e20c1493b16e27c5c84d99f24624c558c71a64dcbb97ebc85c8c71c2b3826cb3a7634c5c92eb4846cb69230fa5dd3b0e131c698b9504d50cd1322ac5993127a06a9234edd11668d88d8d28c75b59916d61c758e113167c63ca39611d65dca30679111a6989611d630c708aaaa8a093b1326245b8491d638caa87d13306b2f226c23c9193d13643d690bf21e0da5589b11ea08c59794dc21eec9691c43e9a54ec4f4b697334a07d08a558bf1a6b4ab23842fc2188f1361c2b092e1a24fc3e93d13d2f20a81ac7d10e1145f93f28e78859cbb87d4ed4120c1e87091103489b1692c2de96d10644443a765f81d4c4bb25a53d1d91f555354af)
(br 170
(br 42
(k 6 13 0x4d8789315ec918c597f35c708a312e12e4f86b8e13ac58c9897b19e51c418f113e30c3c4971d65984b8eb1e21e24d8830de4c4cb)
(br 117
(k 5 9 0x1c251c618cb1b61b6384579472763a8558c3196344458b31e22fccd)
(br 152
(k 3 4 0x7757b2460b7684cd)
(br 87
(k 6 15 0x9f0d319e27c909473c416b0c25fdbd51c998d72767196311317e9b9231c21f22acb58f122245c6189f1ae48c8c8891637944dc9d8378871164dc9d89758c6184595b1868b9473853d)
(br 177
(k 7 15 0x22659ccf90f2d648c6793b24236c54c918751110ea354d29a12d648dd107888abd96106ed232fe4d93b3853d0d50e11e218636cd51c69d99a0e31e230cb08754f48f9661762dc918db1611c26853d0e11c62fc7899a2cd37)
(k 8 23 0x998f126e38c1a22cc7187c8f165c2fa8e4cc5bb121c6d896103f89308e57c8d8c719a30cbd9771a608b1a631d13186658d13c410e4cccd1ae7186b8618d7504998a08e3222484a38d72464593614726c3f92316e1a657d134dcd508baf65ac658c311222c6345991b2d6196b788911b5ecd096162d3d08901164d97e51c3f8e322243c4b8f93546b93e09e8cd3c471abe28ccf24632e1472464d8cf354519116f416678af608b2ee33cf12dd3b13b36c19a26e1232ee3784b2a60a9411261d41e9aa226229a60d33546b8b720c6d90f038d8b34c05d27aa38de30c1992eea399a5049e8ce4cc459aa344ab0b599a6644593e08ba6e06a5845b88f4f4d32cc02dc599372242cb169e9a64b830c149561d4458db16e2cd3b11911632c4b8b328ce1))))))
(br 178
(k 8 21 0x2ceac8b319a6988989324656431cb715e2cd3709e9aaa093f0a6b165e45991f58c1690da25cac93633a2f69b97934a5acad9670da5f9aa9d8d4a623021872ce9d8b1abe34da319615e6a8cd33c22e354bc9a61e2bd9972763065ccb39a91e2604b4977276af89e93b2621a64fc98a823c4ab38c264619d61d635cc683537a47c6a8759cd09a78b1216335262cce93b4f42ac9893b38cf914d16635cac89b31a1aabb83544d96319d25c418ab30e36d3d504e10b91c22d236c4b8d71322e48f87893f12e35c4c8b9674350f459cc096b31e57c418d71e20d746cad95f346658d31593021c6d19660a316627ce32e448c6b95e1e25646b9362de6a4788db302cc96306d97e2241745b8bf26cd187d1721a6658b31ae136124af153352c09631d519)
(br 109
(k 2 3 0x2f65589b)
(br 160
(k 7 17 0x16126e1a6658b93166bcaf85c9d55cc6b8b4832eb18ab2d2c196b6d4789993525bcc4a7a0ee9136d4d29773c4b097e316624579a12a633c6b86a4a39ae18f68451c9d90f35ca98d3316da9894f422630c2c9693122bcf12fd6d23e12e1745a4d093d2ac5a4b59a11f27256d17e2e4169276558d70d49e9630899c267cd4b1219b2c6c49a923e44c9eada48c5f8b975567)
(br 180
(k 8 20 0x9f13f0d332cf118eb699a3e46b827e788b718631c7c8d70f12fd6d2c24d89f8c733e30c99961136161116558c713f27c2938434648cbf8d751c34c878d74fc30cc38d32f666c8d97eac86d4cd17ea6822c9f8fa19a718d117e2e53701797fcde9775b4ad97b2fc679e2584708e34ec1a631c418b70926684f0d62462424dcc31a61ac5b85d3c4714ce8e10c71accb1ae03e9372ac4d99a1649d8d738c5c8684e2981362c584fb3a5f80d631ce12acf94f438c69818b1c6439c230cd31bc46c9f8d129a4ec71b1a1a24ec99aee27e48d6118e186634639772fc5cace05b97913630cd3276344e12423e45c92e2da4cca693f0719a643c78a7a484d289e8688e30e31a6dd8d70451aec7ada65c4fda55641c2718d14dc34c1e97213b27e4dcf12fcaf)
(k 8 18 0x2764dc5dc63ace68410c639772c66857b0cf11e4dd9723e08993b2dc699370d461b3a2ce5ec9f87f11b16722cb72c634c44c6696316e65a7a2bc5fcd095919e1a64fc61959675a508994d19a694a991f2ee4fcb199625c7d15323e1874fc9db8a2762397b0da4f42be19c7f226658bb18e2466189e9a61162dc2dcce979266898c311b23e2dcbf27c4b85cc4723e4fc4f9232bd6d13d13b2bc19aceb0e5fc34c8b9232feab91b29a58c9984ed3d26e22c8d94d2c627a9fabe15f27e2bc7d17e62cea9b50b723d970bdb3a5e55b31269415b2c6d0a7a5fc99857c9e9633349da7e1a61c4bc88b2664fc66c91baaa9ada47c9b))))))))
(br 160
(k 7 15 0x35654cea99d0aa694b682ce3687d0aab692f226634c315f1332765b96711354ca18ab9de2c659cbbb122de1b4b3ada2a64bc9b55418663c114c398f26267aca354658b58b18ef2864ecd49aac6817e5aca998b246b18cb2dec69672cab68e31633ad3d)
(br 153
(k 8 19 0x1c61ec598ab03795733e718c31f22dcb09231d63848b05f97b1065b82fc5b8832f6c68bb4ec10c6587d11e6182fc1f48b18e788d71c643c1ac4788b023cbf10e7b8f90be20cb72accd0cd12e35d212863422dc17b4ec1ead2558c792f3c4908a1ab231a32c908ce09d87a6943687d3c47c8e322c9b04594713621c5b88318e32cab1de224879c20bd99710631c295a48997f17e5782e6458553025ed131ae1aea181062acf106b2fc2fc448750fa5b9431ae18c7190f3342aada1133c4a38971f20b69555a4f70ce55878aa60f13355913f2267193612e5dc789372ae1f2c388b2b261822cab027e4d8fa32cab21eb49c228626c5f828e5bc295a4898bf554af534d5)
(br 170
(br 42
(k 4 7 0x24643c4b8eb30e2c64846196b196788e1)
(br 195
(k 8 25 0x2dca691f18e16e31c6ba86242b08d30b72a65a4b682acec88f2c6c688b2ee18d3444b87534a5b8cd1ae38d3b0368e71569d8db0cd38c6b91350c699aa31a31c598e31191a62ccc488b8c31ae58cd53353d05599a27a36caf97734aa18b49632ee44cc796d34a9780bdac64bcc331e5e4d2ab21745b9e23e4718db4ec2365348989316e788e30c716e3347c8e358c448db54c1a66a8af1464f44b8bf06a86d2767898619a6245b4b495313ea193b16e45829abc98f34a4f4ce8e32da6a8f94bc6d84f4d51467b8ea27a228eb09929a25e908db39c9b045c5798f1b6698c498f17e9dad2332ab8b494325eb797b026c9d9891a2789aa4447caee2a636c19a694979aa1149e95926c68543222b181a26a93b1c6788f91b65b8eb4dc16e668451f239d3108791b564186c69a54f4758618cf28646c5b883166344cd3bc0e328622c308fa5588921e4dc8b8b71de1c6344698c71d4e1)
(br 188
(k 7 20 0x22cde85d07189f25e2ac758f150c9b94727669428669adab49210918cd58c3357716e3dc6885b8cd34aac8ef0e71a63c46689b22254c55a86534d88688cd2ae35d4714319a2fe54ca691126c658d71de19a34cdea8eb7826c6589f45c51c5f9372c6618669aeb48ab861ad2286b185f95e1693c43c47d26c8b0878d32d6b68898e31de2bc6b8d150d991029a531a5ed692c616e4d8c69a556422c5acc79b15a4b199a9d832cc322e58c4188b384d5)
(br 76
(k 6 12 0xc68c730c5844d8d74846d850ca38871968d9170d3196b19571360455ac4da7a0f957c3c4458d350c35c3d1533224f49b484d5)
(br 69
(k 7 21 0x668a19aa114738354918f117e3dccd08ab69310d54ecb08669d62c2618d30751864ec8b8d31a2708788eb3623851f0eb1b627a4dc6d9312da464bf1ce17e4f4af1c232c519171aeb796308b8e1242668452cc27c518d516d07a90aae07d35473845038c7ca9a6685bc619e22243e923354229571b61aa708e745c9b)
(br 177
(k 6 16 0x27a1e21e26a99a25e1ec8c95926e30c5b8db24638450c4dc6d99a444918c31f22bc3c4971ae384d545c4f4718a18b717e5b43aa42b588b86a08a444b3)
(k 8 22 0x13b36cab2864dc598bf1a25b42865acb318626c5f9a61431062fcab0bf29a45c9b17b2a6534a18d35641c2a394317eb69373540d53dc6991f28645cab11706a9de2dcb68e33dc9f1462cc1a68b9367884d85ac4d8c334c7510628c0711de3ac3597b0865f8cb30c71917136186598d114678aae2d636c719611591a235ca189b35445d3d2da3ad210bf1211a250c5f9aa4f451d130bb97b1ae5a5475ac9886ec2b2558cd3447188716626cf14ec19a688873bd1b0d526251c3a9d522e12f2765945348dad6ac96d13645c9e8eb262b489b8bf1a630c2d6d28710c25fcc68cf17e30c89917136bd93d1d65b5212bc1532d65dcacabe2dc8b9192da50cf126236c738ef1d63843bc788988ea1141ae36cd508a39d1726c1562fc9099a3ac7386788a598a30d722e2265b48b89b1172d62fc61a426a8e12bd6f)))))))
(br 158
(k 8 19 0x694c499d117124cd0d31c6124f10ba464484712c201649b15e5acb39860ef2762bc699310c357ca19632cc2c6619963521bccc9e518e2bc8333c758cc9932be242b59c6788aa0659c2624b69672c6618709f52c65956b09b16e18438c5c9172ac4190f054908b19b52ca5349d89db1a2421d53324d90f28e4ec26ccd13b33660cce98129ac6aae2b2594ef0c3ab251d6f05f97b0b23358b32e51c778ceb0e6b46c4d69474ed6904b98b17e4d8af58c2ac2fc8d8f70fac38af8554ecb28cd2c6b381558b2ce58c27658d6917e3bd875b4c303eb1659cb296d14d38a54c53567242c685533a50d6b3c4d5)
(k 8 20 0x17b2867e4919891a63c4c083d2da0ce9371ac1a6b19872ae4fcceace16e4fd790d120c4dc9f96b2b634c6891e35661c8d93f2c63e8678d127eb69e20d32ee1a6619561866749f2c62c4b580d61f451c3e91630d6d335795a40ea1ac388bf31a1543e9e25785e4c897b2da789370f144c6d85a4cd38c2ecd750c12c3e9230919371a650ccd5a41e8b496325e47c9089b9e23e4c31791432261f4f1322458789321c636c738d318648d5326c1865ac38c1507ab49c26a919))))))))
(br 76
(br 117
(k 0 0 0x0)
(br 158
(br 92
(k 3 6 0x28416734c4d8ca35565)
(br 87
(k 7 15 0x8b97b18631c6a858c8d9175558d0b193f27631a4c4d4af6c39e228659c48d87186908c09650e91aa2ccf15ac0d71bcaa9131de8c8638ac8c73bc989191c633cf12420cf2624dc652aa5baba24221e4655d22e30c5b92e21e574639212625f86382a9362cc328c317e2d623c5b94711235c61a426986a9a52aa4dca38a198d34a1f4aaac65bd41)
(br 144
(k 5 12 0x878e716e061b1a665552cab188996b14d284535910f11ae0ca58c748f109b30cb58aa354ae86159581)
(br 96
(k 8 16 0x13f2b62320de48d9d75432b022b20e69375646d88b55cb798645c23635cc35ad8d2c21de2f61bc21cc79131946993631c30c276af9890655ec6b93650aba1de30c6b88916116e25c878c72d64651306f1365f4b890f189155312b20be9a635cb8a6244c565611b61de30c6386f2c226c6d8d7154574d55bd550a195b2ae8c8ac9430ab90f2466b9595f48c8ca3549889898716631ccc84d071a6232c651aa7886384d15b26e8c863c9b8d7564705311945ec418c73526aaba5556504498763416c63aba1860c315432999285d508911e2bed8bca2621ce3dc639ae0ca3555d08795f46443c6b9a661aca0b7232ae96501c6e09dd6c4652ca988174448d7634e0965565550d324650c6a9130f15545b97b18e2be34cc35ad63)
(k 8 15 0xc31d2d198f0c313b1b4a18e95649f83a47788b21e6193b19ec099916728634aac8e919407d3425acccb4aacaaa2ca2b25bca09657542ca22d631de0fe8993b07b24622c8784593b61c9f87f7558135419643cc327608e2ec6999e664328498590de2fc2ec9d96530c08b10e0b4a130cd31de15344c9d88b26c31c3788b21e5956335430cb5aaaae8c98e90d327e5ed9d30e21e26c6391329a6a474b0214d1d2c08ca18632c574b599eaaa621877642ec438390c21f4c30c31911961755907398619e24c650d2368495558d)))))
(br 92
(k 4 7 0x34caf93312e11323e59c9b9a64cca1)
(br 157
(k 6 12 0x246778ac8db1064d83914704b89b46d7b1261191995ecc88bf392695590fab19573c43521f4af2be26cac95319e56c28e3f8c317b1de44c3fabeb38578972c220caa89b3055d)
(k 8 20 0xd355caf9532363823490f6043e8bb0c22bc30e6955715e46ca189b27e4cd5907d15f2ca604c315e2b650c9b58c35c3f8c095918669834d131aea182595f0c71a6a99360d3136c09590692b2a19330fa0af8d33c48b0fa25cc31ae50a426a41192be2bd131f4778d30bf2661a65ec5088717e308d11c630c46c6997b0358c74845d91b61c9984cd8d22c51c69b4a78870490a6646c4389998d25e36c6b9215bcc156412ca982bc8dab2788ac8d72464bc778db3049b1210fa1a43c46d9862862fc9195e19648cd09911fc8c85ec6d8c13129b94326cd899911935ca0ac6aa8196224c09a6734ceabe26c2ce6989b23e584e6889b3a618d70fa25c0db1366994254c31c699472f67883c49b30444cad97b28e13625c699ee36c749869b891a664fc34c3095e1471f555074b52a089b8f121e2fc579a53bd5d)))))
(br 96
(br 88
(k 7 18 0x48c8f077a1e3c49b09b1b6388d311246426d2108caae57c3e43a8d7052adad225c464789260ca4dcaf9192428b82acc30e326e32c758f11d24d9192865388b1990e234a3295f0a39234c5691e20eb1ae484788cab683c49b14e25c3a869b465b5635d444cd50ab2323c461878aae34c34c8b0af31c759210f10c73bc449213543c434c4988b242618eb5d56b)
(br 178
(br 68
(k 7 19 0x15315659c651a55b49892f0ef3462acb08a7262738879d255475a7a13d1d23355550c06d98629cb4a7a50c653721d6aa91915e4c53709e8ca6e53f16b21e3bc6183895e2cc4d8738db464334688e31d2538574aa8db1ce22cd515e4fcab15d16e3bc974ec38ca18d30f464845)
(k 8 18 0x23655cb18551ae0ef22e1ae54c6da1e4d8b30e318650ca70650aa90f2d230c738caac95621e3543bca18ca2d243c73963554af1433ad3d0919cf13643c50cae8ca55463a7a9886a90f3729f8b089e9462cc499432be3bc1632ae43da32c29e94329c2bc7788f0e74bc46d8715557c3bc9e9a32be8793f2ac1ae2ac6a9865543bd5d1b63dc719369d8b4845cae8931bcb08d51690e930cb09170eb1ce538ca9e9430f72623aca18558e757c30c919de19a3ac779312dd554dc36c4d9172c25a40b643c6d88b1262cc559861365786198e0db30c7196b2a6b6831c6f21e39cd70e73553d4641946b835c61b1a45d5509182923258d6921e484b69750989d243cdb19615721e4d94335c639554f49704dca186126c9d8f729cc9))
(br 77
(br 69
(k 7 20 0x1c629c5786d8e31aa1d24bc7c8f11aa1155526205f57c9792327e47c8707886926251c7c8ca1149f2841f227c7493b2846f1061b64b87184532c2c636c438f927a32c4faaa6b8eb21e21e23c25c4786d3c47c869246224b68db34c34c7c96d1aa3ac25)
(br 83
(k 6 20 0x1c658c7d2863ac4bc5790f05b8c354c30c3f30e0ae30c630c31bcab92f0c325ea38a99570de186a392f154ef1f23ac2626195925e15e3bc8792f30e718eb4f43ac348c31ee4487155474845)
(br 153
(k 8 19 0x3e9e248c6b8ef2b21e235c71ada1865fc6b92125c0de0fc219864bc718d71f22bc6244f8f71864485fcc48c365c2f8ab0de27cbe83789f4bca10613ac1243095325e2a6718af1ae25e758f906d09621e1bc870fa38c6355311717c7588310f10623c7ba5e508aa0d24bc578b70ef2fe4bc11e3bc7d2dc4f8af17b25e4b8899069d87b92318631c3588312e24ca98871e217497823c16ce32ac8c88319a44ada2323c44985b9123789792311e1bc5b8cd1991ae3343bc9793b1ae3394222461c4188713b19ccf9c623248c7795e0725b47783d31a3c4a99c125d5935555)
(br 139
(k 7 17 0x6a937106718f12aa3349789f09725e2bc7d0cd22474a2616914325e5a4ba87187488f1b65089f154cd08aaaab20978af13e668930c715e27d375557712311236c4dc4bc7c8b78d51b62dc5788f4dccd246aaac60e927a19648c4f93d1d22aaaa11531)
(br 174
(br 152
(k 5 12 0x61912284ba8508611545ec779232ae58c788d31421422aa7aaa845)
(br 157
(k 7 21 0x26e56cb68af3bc6b8db1c61424fc7c49b8e49591b620c93362b4b4a1372f6694339423325589730c1de6a86f2f638c16e6a8551de7945182a67788930c518bb1d238ccd0d235c6d9420ef48c8989f11228c6d8e91e2418718e90d217c6189f1de06d0ce5ec8f18617cd52ac154788890559232d23e9aab685a4bd8c33dc9e86125c1aa154718f11463e95e15f2223e88a32555)
(k 8 20 0x91989078ada35cd52aa3ac1422246da463ac89ac619958cb49894641a90e23e85d0caaf8778db336ab8508c758d5915927a58c5b8d71061ee2dc9715e2aa658db03bcd52aa1a4a123e1631c6668de698334378af3542a619c3797b1f4bb8af38c698e91de0891423bc4b88f0be6a8e930cab2fa1121debb8db22638c9ea323ac0ae2bc918fa2f655cfa9e52d248c4489f5b4c951c31c6d86d986192114eb0c92a63ac698891f238c2dc919133557711307ad481531d6ba99a6a4c0abe17d2463e86f5fc554758b734a3e4a39891aa5fd6f0b724657ac60bf9531de3c4a115f32eb49a5355594dc0ab15e27c5b8bb334499aa35c758db1924653f)))
(k 8 18 0x1473025849795b2fa4dcef2a63e4748f10c98cd18e788f924218155cc49712425d41ee51c6f11eb183dc6daae5bc9096361ca106f13e17516d87224224ba9de2ae4849b92f1de36c0a10fa498974eda33625d428444ac63823bcad9d5077b1a335a3072acad26a8ac92303091311e668d71b63a4348909691772d266af2a38ac83e97b3342249097b1b6c3a6e1de43c909134bc3348787b887ab2c38ac9231f22f6c3a6eb1812e248f93542a90f19636d6d0cd12661c2be6a9870c21546b86a85548c35431af636c7d1990c23a4894ec36234cef1d235c6da6209b91f1de3e47d242bc9b111555))))))
(br 152
(k 7 14 0x2865b47790f1861a643c619233124bcbe8c7a8e32831a4384792f104649de47c6984bc324c488f0864bc653bca10918cb3bc698194ef0ef284871123a577020c553bc9f1231ce25c2244321e1542d246c2a8e7624918de2466389f10f112698634a71462ac638478715ece98cb12e77a7aaa845)
(br 157
(br 170
(br 176
(k 6 12 0x4b9aabc8d118657c8d8678b725e324a195f5ac16e3dc978c918666ad21c61ce578eb19e3255d0618d13347387127a113312334619aa1158d0cd19233cc4aba448ef)
(br 187
(k 6 12 0x19d0ca508750a32dc29c7784f889465570788c31563287515e0aa718c78753257b1430eb2ba538c358c5e44647783ab7ad88a1ac64bc2ac5196eb48af8e71c619a30d2f1112462ac66aba33c30cef13e2bcd5)
(br 198
(k 8 19 0x1570ef12e48c7b9535a43bca188c8cd14e1bd995ac48c334ef59c35c918db0cf1eea1ac61531ce4795712eae8335692fa46cae87bace11e2ac2b8971bcb71191b64f45746d8cf1266a85b8670de3289711322ca1835c4b943355bd0cd1ae30cf70ef16e9194223222c61843cb496e4646c4c30e29e8ae8668ab2ba218c3354890508ab5ac4b87785988f1de2ac4b8866a8448c32463dc5599a0b30ded696b31e3455957c48c8c8f90979792d256601194448598ef12e15e21c878cf0c62dc738971de0b8668c3224d55b4133334bf9de50c458e71ae2dc7595f1c330663d5d0b48b30c25fcd52249f0678b735429c55aa63e43546d8d116ec485b8cf11e08333c8794e25d1306da323bcc306189716e5fc6f28c2242a8ef1467587c87111257829c599124faf61ee25c35d592da2b25a48719e27c778af0b313e2ac778af10c45)
(k 6 12 0x5ece798f15e3c47955906916e3e44484188f2ae5fc329191125084648927c458ae84f97d55c5745baf622c2856373ccd))))
(k 7 18 0x5087788f334ea89708c942224778af15616368c6dad225d8d2c22d22b25a5231692f60fab89677143bc4f9230c222c20c6d8b716638c778ab715a32c2b5823d5f2f620c5d89716e1ae918e719e27cad85a4bd88f1165085093e2e25e4b499d16e9b8ad96d6942d0ef12e1233bc738b7284ea8b6b4a0b724d6906112e38c3bc5b9a50b53763419e39c61b4abb83bd695840e75a4b72bd5d))
(br 117
(k 6 15 0x5a4b59431e230c7796d1371e239c6b9432d632827c3bcbb0aa584ae85b8d75ac650ea28c6d826e4cca10ae4398629c16e38cb590f25e3e8cd19630c77a7a11555)
(br 87
(k 7 18 0x38c9e84cd552f628c9e86f12e43d4726e3a46481f2b48a30c31133554727a5dc30d63555190d50d525c8d9de03789309271aaa19a5b8e91de0ef3549756c232334779aa3253f09724222c22c418d716e3bc6499a1ce5844b86b23622c55a7aa1839c879691944b8c71560b70e29e8c7156345551c611489)
(br 158
(br 177
(k 7 13 0x284598cb0b722c698cf0931a65b46391935c634ae8ac9691a6aa8bd8c198d34254c8794734d75166618448f70b719e31c698355192a631c699ae1ed2bada95512325eba98650ad61c6554369a50651066994333439c464cd2ea30ca7)
(k 8 20 0x30c1de24c4b88b6349b9d515716623c77b46ac9210604679a62dc36c718d316eac8d731250aba1861e22b235d5d285712c218631c1120d23dca11ae1267542a91b25e5983dc77b1af2986acad216e5ec3292f2a612eb08c72e21b4a184496133454c9795f22eacaaa16e18d12eaf90f2de2baa992f28e22ead845cd355c1f4668971a6b0869953604346508ad9124594344c77aea1991f23c463aea4641de44844aea61ada27e2bebd87898e21c23218633559116508891deab9210c35a469cd70cd1663bc6b85b8ef2da35d5d1595a44592148c32cbd8b095733469445cbdad2acaaa3025b4789231232da638788e90ab34c779865a4aaaeab583347b8cb1f44488d8a189f0ea3dc748b7112668c31deac844850cb58f711248c655b4658e95d4a7))
(br 170
(br 102
(k 8 17 0x2dc2ee4bcef16e3e46d94605a487106bc88784f06b1964189f3bc69aee23ca111245c21c558bd9235b489833c5ec619232f277aee23ca111232ca71170ab19636d79242ac8ac9571e234c5b8f922c2d645c558c914e28c5bb1a4bc3bc558d511635c718c9112b68779191aa1ee1c62cc65887176778612844488b0ef11235c9f5644bcac8ef585330f10f11a2b68635332a6484ba8c689f5a5590abb1a0fa909752d22f66f490ad6bb8458831b623cd30e308f2de4bc8f91314e508b713e558698db2f63dcbb9a50f929d6350c27c6195f1de11636c558de5848985b8ef1561bc21c5b90f56c29d7b13e0892ec3a8ab5a5770b758d37)
(k 7 18 0x465bd2463dc11230c7b95d16e33ca11660a11664bc67a862dc33c612bade8598db19ebda263e8618d328630e5ec479192d60ce30d330499ae34c6192322c5e45bb4a508788e32cd5912e11928644cbd88916e5093e18d34a1f4ba94277844cbda8e50c7787b824d332ee5ac7b8d318e898c32256d03e88b2846b85084589711e2ccc34dd63))
(k 7 16 0x7882f64cdb5285672b667457d1315915656d691de0c310635d231ce1deb49135dc35c778d32c644d610d71de25c33439c698cd5a4895b5470d74fc54ca39611130e33362d23c4cdb2ec686f0c598f68cc9973694638ce9cd34a23cef5641a630c418b739a5a46695656c498f1176bb82dc17b1c55f16e4fdb5284e689758d37))))))))))
(br 178
(br 160
(k 5 10 0xcb18e6e4d695d17534c2ba3a4550d2665a90eb276b68674c78aa664d89692ea588d5)
(br 174
(k 8 24 0xdb2462dc4f5590ac9234f48f97329a27e22c71a6e4f87495e0eb1b69e97323e538811a22e4bc81f4b927a204a6a421c44f4a6813d32e4dda31123bc6998d2e4d51a2204a697723e1c21c21bc6b98b1566a94d1a61c211245c3e859354a6936634bb91f0a4cd262b4848d372626c4148bf18634c2dc678c32465a42622dcbb9c15e4d29692d64fc919636d4650e70af2be6784583795f26c498c3156186579b119a69a7a7883d057c9f14e9b9631c14c4d88da8368b71d4b49121c14dc989233624081d4e08af1ee4fc7d2ac699a5131102708d29466497d05d0d258d19)
(br 181
(k 8 20 0x2ae9e97321e554978aaac6634cc848cc310e3542ae9e9550fa668eb21e7789193d3324bc58c7590f54c22e9e8eb21e5356906685518e38c75a7a908f12dc2ce91987081092354749610eaaa8aa8d13c53b0ef1e20b696e3bc7599aa6a7e11304599a24c9e9623acf150c3544082ac5b4c088f2ce5e53f5350f38450c3a9752423a443c5a42b95b1948d843c9f1690ae3287510f54cc396d16e5385a49f0ae2dc3a9a92365586d4b9a864c43aaea362919211f419963cad9611f490aaa114409920ab902678d5332604c68d14645a4718b90c30b122cab0ab1662c4f108f2ce2ccaa889484d3)
(br 83
(k 8 17 0x384b49312762dc77979324458b092317e05a58726cb0a425b475286448f10d2b0e634d88649a52c268c225e51940ca87877943325b533a336b68d79bb2c22242a88b1863448baaa4841145890f1de146174368f70ea3bcbc9921c21d4448d12dd6913748c4c4749211963e4b497e24678a9a1f23dc7188b17e2da246668c7484788e70e730c554748ba91b27e2fccd45c1ee668af15317267c578eb25ec393f3bc36c919212da39c7f06d8eb0de14667cb6a42c38f12dca1858c899021b5191553853d)
(br 97
(br 140
(k 3 5 0xa68cb33a408d5)
(k 8 19 0x43c9b1563ac738ef0aa97526c35c758cd1de2a6b6a1e0e71ae3a49b1deab8abab21d23dc6ba360f15b4ac9751ae2e4d3078839d7b5549b0d88bf48c6a8d717269ac69e82ea9e8ab3021143e8ef022c9b1662acba9e21de5d5231b6a699a988554788af1c47792f2360b13c4d312119ab18558cabe815960cad8f73346a8e755c5586a89711636c7393617526c5586d9594f46a8b934c5d45c9810e91b639c4b8eb55d5f06d9233343ad3d1312f6aa95915e1362ac5c9a6b785d474b461d2aaac69b8988788e75ec8f8a686ba422245345893d2622ac4499a3545c91f34c758ab8d51371d64f4be923262564ab99a77826c6a8b91d69e87123eaf83e48b8d74f48f8eb2bead87594d262a9ad20ab1aa5a4224409611662bcef1626681d2624b08891561f4878db26ccd5544ba760921a519410f1949b1466da9a1462ac2ea32c6508795526c519b622c8fa9ab48e90ab21e5e45786d354e1))
(k 8 23 0x18926d632ae2ac5999908f1c6b49211c20753a44dc5f93134c890fa2d255c2a8650fa2249096334417e43c9b9363444ec6d8cf55c908ab2d21f579121236b0838c5f91b1b64bcd887d45c908f13545e490833c328328753620f115e749025f87c9a61364dce31b68b8d10fa43c46c87956033d1b0fe44cf126e2ac3e8db45c6893f1de3842a90f28c30236d1721e90804dc5891e558ca689c22fc7891711713ebb98109b1622246d8589a25cc3eac648d6919266a9a26e54cad8578e72de54c154be8b12d2149ae5545b49f8328af2aa749690e334c554899561d2ac8db0db116354579590439b6564891027099a4653d))))))
(br 170
(br 112
(br 69
(k 7 16 0xfe2d257cc39570b6987064b79366a8d6ac22cc2e95d0e30d88ca1d49d95d1662bc890aa48c7590605b30c58d171b61895a49895f27a30c8134c3541943e8a326247c3925e27c748eb06a8fe1aab791f18b54c4086a92305e5e48f29a1a434c538cb1863acbc9a558c9d92f14d27d692843a42e8a107d11e585690e318603d5a4a1354ab)
(br 87
(k 6 18 0x689061ac1d46191723c3243a9172ee34ccc9365745585b87186929c4786193e1364cc418c958426613630c358d30f624823cd325e62c9d83d14e4cd615a49e84b18e20c648ea448d5)
(br 177
(k 8 19 0x21c09d98663c71a1e32c418c919c890a71891546a8b58cb2ea23e23e54c538aa355991241247f28430c658f711719232c6d94e0612fed893d55c30c8b8cb2f23e8a11d618d1d26c46da2e3f8cc9170fe5e4d526c2244dc9893d26c7503a93b2624d8811424f41243549b16e29c7f0c2ae8c784ec9e94d2864dcbb91f25e45c6529c5e4658b5917694a11921a4174218c72046c4bc84f4a9ad65e5751371662b8812b63f83243f832467224a71aa2046110f34569)
(br 174
(k 7 13 0x890d2184408e91aa1752249b09f136224c38a33328c8354354b0a46ba9190d5232c390606127c988811871ee224753241fc3088126269821e9b8925a46387b93b2b62d21a4bc8bbb423e8fe3564f4a98248c7664b4867cc59c126634da12d2c48aa5086387f0c71843485a4c69793324ec7d0d231c17518e4f49b953124bc8fa1647f284ab)
(br 180
(k 8 21 0x26c26ec48d52244081a46884bc6726e21c2d8750b598b26e3393e4488109898b2f2338999372f23a93687aea1125e4689ee1a226c09b26e5e4dc87f10e47d751d63446716e308618b30d226cd509b16e32c81146558bb95322e7349b8565331667b8ba9530554c423c3294e2625dcc317545c67099aea634a33125343548b93b2eebc94227662c2a87514231c0aa284558fe28d75031c5193656c6d8b7166baa2e362bc82c3088fa204102284ccaea286534a39312ee3ac408ce328755acc91b12ee2049880eab798926c7f0b7931284c31a22dcd30a11a25843a8c908c943224408c48eb08f354a11563384c4b698b136338448c216b1663ac7513e648309564edc51172624ec26c3acb09313249d93e23c6884d8758c329c43c2d91e1ac418d122440826c619915dcac931276624a11947b88f98f34d87)
(k 8 19 0xc232cc58a39ab284438ce2dc29c408fe5e429cd11872f26ad37030c8929c3f88126c09261c419792842244198f16e21cd89232d654ca394e2465ecc58a117b3165387f1024dade0b38c71662489b06a9ee2cc2a8a15d47f4cc3dc3dc7d18e1a631c3e8c91028b933029a4ed7f1b64f48919c4394e1542761ed7f2f250aae09bb3226cd8aa618b54c4d8fe07f316ba95b5bc19c34d3d55c8f08933e62cad828e339865e5ab03f88351d5326e0c916e15437850aea3fa6613126e21e3dd3b19c32c7f1064f43dc31e1ecb58cb27a338ca20c8917f2d651c9887f2855727c177246309a50de4196104928455c4cc418d15d4b090251826d0f09b3249b8518d120414e32c63a1e45c9e9120de6b432c539124f88b87f34c75))))))
(br 152
(br 102
(k 8 19 0x15d02e93e0b64cc9b082788b70bd9361ec5b92f1560e096d194918f6ae96b1de0478ca6b465aea31c5b8f14cc5741fd631de4cd5303726c4e0a9a329de36cc30194a696354c978c35b48b20429a6643938217499866464aeab68758db2365b87195e2ea3a91209b9632e21557564427a58ca68db5d46c4999e206715661b5a1b63a8831661557b0551e265861806145c619362bce914e3acbf0ea44b120650ba5ac48c5f9122da7145b5cd36264aea0d7174618648c33bc1de35c5590223c4496ec3838c7585d29c61ac606518e778ab1ae1d4718892bc136174f111248c8b5a40f630c4793647cb594719e2dc23ce31b63bc26c550af2241a9a607b29a2ac918c236c2f634ce326c758a688f07d11ec39de4ccae85acaeaa64bc659330778ae4bc309362a614c659a619f1c66985314632c918d71b63ac979160e354c9791e08f10621c3f8cb3bc9f154a1)
(k 5 12 0x578c70cf1861b4639532d62bc812f665c748b5845947284d3))
(br 117
(k 7 21 0x15d07f2be4bc574f133250c5b5692f254d75061d4328eb49572ba338b0a760a18f6ba85d0c235c6514702a8ba1ed3326c31c7482eea193327c9d88361c0ce4f92f5d412f322248310ae8923daea0cec38ca5089786d1760bf26e704b49615746716e1d48916b29a4ed631460a192f5d47f13614e34563075112458b736c32c3483e9752661d48730c14267cce9a53423c477aba50c9793b0a125e30ccd2b20c3334578711e23bc2aad65053d)
(br 157
(br 102
(br 177
(k 6 13 0x6a8a111e43c9b16e1e233c878b715e3e46f5741aa23c3088126c579862b248ce90a110212326c5b9d23e46d9163441c63a4891191d2508574e31ee6487f21e2fca7)
(br 69
(k 6 9 0x7b87d27c518a70812ac2246b96907b8f92fcd52324d8c69430b32464d8ab96930c354d72662665f48da325085a4978cf284db)
(k 8 25 0x21e20c5f8718db1ee1f22dc6d8e33123c46f1aa4cc1f50f26c3122dcd71e233c718d52bc07516e2bd9d324be9deae85743c4878d53323e93e2056b0c78b09b12664d8f132436c896341ee4d87d1aabc836c788cc8fa3545baba0c91e2c6a66c3826c8113e2247b8bf1613322bcc385d16e2ccb688905d2662249b3256908903dc6d4cc2465fc449d236d5721e11248d1b1593549b0bf15e1d4b309b0ea27c448db5a4c31a2061a3643c5793650c5b8cf0ba344918db0f91f4a309b13e28c328d50d115e2fc748ae9611b61745f8d119461902558ae89b1de36ca98b0b1e1c63e49190f2245f8e929c36c30c0de6858d2ee1de3a4c355d6b06187f1b6c485ecc48c31d243c7886172c7787f2fa2a8d504d971354bd8a30ef1b661b2eae8354c30e91de6643bcbd8db30c3eababc855cbcb1a21c3f95d0ef23221c3f8ca53830c6a8bf1367ba6604d8ab11e6ecd53dc1aaa189b1b65e52f5a4a1)))
(k 6 13 0x2b25042e8e305d0930b49a22ccaf2261758d0b35dc2ac4185fcdaab22bcd88d24d8678ef10611da50bb08e4f85755f31225ca18ef16e2ba0c43a857cd2ab24589326c2c977284d5))
(br 177
(br 160
(k 4 6 0x4d8af1c429c4b8af4f464881)
(br 155
(k 7 19 0x3c450a265a44482ea56c4498e2fc5984bc5534a2246a9761aa6da2e1925f4695995743562bd751b65bc5f9a61b66896102845f89b5f4c6a2e3e47b8878f71a229cdb2d2c48908b71aa584748f924636c8b3342dcd0a7a25e584888e90cd0d52bcb707499abb8d997d2d23c58961c15f0c22049b1a22cc5399a2bc2fc8b95304757cd99892f6788f91ce3a4c3)
(k 8 24 0x11635c11619c3698918e154ba99e31a5dc639c63dc74845a5e66a8625e54c7c92116e19a35ca98d324645a7a0978b718f32436d1950c48c748f91611d2c3a7a344cd1ce5382846a8e750c11916e668d725eb58e74f444c6b8f91ee2dc7393d34cb30718e91e21bd38c6a8db45c658f73340f11d231c7c919142af88f2d247c978db1928b88c8f11d253839c6991f2be8b9aa4454327a4d8970e308f1c6a187890f17e39c6b8d32369e87b8cd3549195e17d1b643c9b1ce1364643a4af90f3341b634ccd61cb58668e71b65ad2f4f4c30f1091af665caf8d0942354e09193355d)))
(br 87
(k 8 24 0x344c48bf1d235c362584d59670ea3d9063e4648778f927c558e30ef1c630c1e2778e91c647c8991e029c4faee779131ae46d750ef19e2dd8f0d756c718fa1d243c718c322448c8b1a611244c718878d32049b0878679611f47194629c44848c61a9a458c91a622e4d8998e327d590e32ad4707d1ae464324539331943a8d11a63bc11c448f71de3a43a8d31a426c448e923233c7187527c55a860aa2cc3a88f1ee22e4d8ab24614d0f11a230d773bc899611f4448f91c69b830ce919e38d2f0788e33342d651c24ad246c2d2b58493323a48b961335594f41ee35cb70d21247c89b05ed870b35ac24cbd89721e2cc61092ac91313d1265649b09b25e4f9e2334d5)
(br 187
(br 102
(k 8 20 0x779690ef1a6ab979242146688a70bc986b78748f113e43c28cd10febd85394232e6748791b24259cab8448ab1ee46c5b8d31866257b5ac1d23bd870cf1461fc5d4d887f2d228c7483a46b8aa1fd530ea648b4a328b8788634da9a133aba9e932490ad60355751461d49f2be719562a647c6b98f19e3e4d31a2a185ac22e5c5432da26c61aea0b58cf50cc7989195875a47486aa421a228c4d96b3bd2f08d8b31d22dcd71e233c5188c8f738c28ccb0e910f38d7b0e31026986a9de06a936b697b21e28c678b71753bc7d0698ef1aa50875112204749863441aa1d464936464698b71a2558725191e22dc7481b43f92332428ca116e22474aea53aba1a20e326c619232c2ae90f0778c314e624b09235746890f1541ec2b24d8bb284718f91862dc689a60811aa2dc4493622e30c4194206726c358e910622471aa62ac3c43bc518c30ea2a93e1120b74bc558cab48a761d37)
(k 5 9 0xd71761b468813c2e93616630c559761a46881ee8998e46ca394278889))
(br 77
(br 107
(k 6 12 0x7490f2463dc54c9997f12365c408e9192a385a48da2e4cd43143354cd03a4af93e1d23d8811331993a55333559)
(br 172
(k 7 17 0xdb0a9849142392b88aa9988b8f134c1c6999163827b91b1216640aa63d751c65bc4589b89795338d175a44bcaf91b0ea54c7496f0e3242999121421a41e222ca11d217e3a48917619ccc8974cc8d9aa1a69e88d8e903a8e945ccd88d8892f647c8b8f72be6185595f1d23bd2f08b1866d99a2fe1165eca111225caf93d2366a8e71331d245c618892c236c4cca19aa4f48d836ccd12e46c618e722c69aa6c3845)
(k 8 21 0x37a4bcaf86f0da78844a7a3246d85508f0fa2dc9789b9533664bc21aea2ac5f8559863e46a8748b722e44828657c449422dcd51f23a43a45baa62fc9791628651c4584491e3e4d30550f646c5f8d33244dc5392f1926d99a0c21b46d8d20de25c458224b48650718c32ba40989155750bf1c6458f7043ccd87f3bc559022247b9191c621e2ac7b9b61c645cd31f214636cc951c2d2744c919630c5f8db21e3e45a58733222c7ba5e07d22c7b9e22be1a628ca99690ea31c7b13e1535d46999236cc38f71691d29781fcbd8e92a6718f12ac7ca861a61a6464c397f25e2fd9906d9c650c97ad21f4d53356d)))
(br 68
(k 7 18 0x5347b8bf0b6d88c74649b8c91d243c4844586107f23246cae9aa30ca10cf29c6d80de8c88751c9790f1d2324a18c308c98923620c8788b38c618b71f216e3a94eb688c88c91b3326a84645d58d2c246c639c63a49f09b94721e718b72c246c3a94e344284a18999d238c8c96122c908c356422c719170e322eac91f34ccd)
(br 172
(br 97
(k 7 16 0x778c71191165ec4b91b34a5093d1752d602847d17e205531b45d9a538228d330999e23443aa32669210638ef1b639c7b91f284d30699472849e87788b1b61d433a5d5976348f86a87b14e464308ab0ea63865a5e66840a4239d69)
(k 8 18 0x24c47822c5b8d33c4d29426a917069b0e354998870b316e29c3f887156354698678e91aa3449991e78843ce91aacc846cd11923541b6c38f72362f64cd43143236a98d32858d10f050aa6153284b8946998718bf1a63dc778a7345750a11ee34c6887516b1a6a68d503fb16204bd8b731a31d33146266344538810691aa45d9f316c3865871a660be62d871713540a13dd4316e34c336cfaf6b58518d31ee3bc539a2baad208d9693bc7196118e484372718154bd9c633c368b75d4b08ca648d508b9795d474829d8d23e31c550c721e4848d9aa0ca3c46a8c74cca127c664408752ea1a68f8d117916629c698d13dc344698a12be464e306a8d21692325d48dad65e448d332858d0d3232b088d9d24599a2be50c2d250c9991931a47c57c908672366a9423445b875334d7))
(br 182
(k 7 18 0xf728e24c31c4b9860b73dc348d114622c27c688a321e30d7533a08d8b70fe36ca31ee688c904399236ca711647d471f20bb16e1564f99924236cc94bc1de6892f1ee2d6648b594d2ea1ad5d4908ca4f8f950c6a84cc6983a8cb092379c647c638c31e20f150c978ef0878c7312ba9212d29988b18647ca3204cd)
(k 8 22 0x3343e82acf719e36cdc9210db1563dc6792f31c1891b1a65040c31bc3e8c73346d07b921166534748c7266154cd0fa0cf1a6638b70f646c738ab20c438c22661f436c7f1862665746198e34ca088763410633c1869e8e92864bc9986119e3299a5d9421763dc6583c436d432845b99a204a70f11b62ec2a92607f1066681b49091b2847c8b70f10f167cc70f126650cbb0f72362dc7899239c7d27c0cf38c6589f2364bc618f93347394625c664354379e21d4b08810248e71c6788508751572423a47f3355f04099a354b70b703dca116e2047f3346103dd1925e50b121b6a1836c378f92c21d4cd34c8b))))))))))))
(br 186
(br 160
(k 5 11 0xef15e61861aba25c5886a8e319e0e2658678af8eb2a6784a1ada1d4699022c53d)
(br 100
(k 8 20 0x2a61ec1847094226226c54cbb9122842dd370d88e1302a9a86538778831311422ec2a86d4ccb595f0718cf16e3e8893628b8d5875aa6564678b595f28e54c8bad2a193e36a6c4d695334a6055d14710e3dc6789b01cb6a56cb682dcef1ae574b59172249f2bc26645c9b95d2ce57ca193f38c6d85749f3ac644699422046c4a195d54c2842bd33153322b5840a2e59d692ac5b4308a113e5184d8cf1b62bc26245c6716e2bc30912204758339b116e3ac988812ac3d8a32ce1f12ceb49312852f09889b8aa4d854cdc8fa64499ada3c22dc9f9ad102284579c234c13e2043d96d4fc67a860f62dc45c2f93e6c470abe1c633c4ccf71b65b4af8eb4bc50c804f09d525eb6ad2bc811cd28ef2a62dc19c7b06116e3ad2f0d708e208af06716e2bc392460fe2bc8126c1a8d28af0591664c47494e2dc8916d28c75)
(br 112
(br 30
(k 6 12 0x10e15b2a65b4f096928617b35a54cb48da22cc326c4c4a70b4831312da9312846445b8a111634422ca75e465)
(k 8 21 0xa9ad62d657c7f1163e832c1536d46d30c9b0558b130c8f16e27c27c449231365782bd2313e45848d9129c624a10fa0920879c94ccbfb6abe8d134aac8618d8933224509e56047849b98b16229c6b4a15e4650ab16228455d370a33164c52319f0c25fc638a725e2bc48d6b58c4dc30d63156af8a996322e18645d371f53d05ecd29ab2a6674bca6e7342ccad90f26e5349f8e6aa63f88b12338a3c2d098939234d3d2855d18b28e5acaf8d311e444ac8689230d32f22c4689bd246a99c5222c8858c53a469e9995b44cc62c8f98607d1a647c6888b2462046716ec3851c589235b48f0c5a6e6ccc499128435a57cd78d111e6fcc4b6aec96b3621a232c509a359c3229ba861f26cc35a2c4d35b57905989b1424dcc595930cbc96b35423c8b8b715e29c7c8ef1aa1d4b595f0c316e2bc8b8c5881186b693134c63c58a6e0e6942184579864bd6318f2c616331e31c779aa918752864c47d4f569))
(br 161
(k 8 17 0x26cc798714e5ecc68a98b1204204cf1d60588db2a68b9366989f05185d25e5ec4789f38c6b83f8d32f2678db1d6508698f92ac4fd330d114e5b46b8698d1166694b68d711c3a57b11236c7c89f1d43c49b827c99942694cd2b20fa2848989f33c368b995926661cb697926ebd80bdbfa6689745cc397928468b221622665b4c89793356911235cd50a10ea38c578db0750fa35462ca98db35ce70668ef354758204388b10ea224b49311ae458af34c4fad60db0ea1843f89717658c789ce27c7b8c729d3d)
(br 155
(br 152
(k 5 16 0x624618b71b67e4758e9162224be9c93023bcac99104088b13e29c2c9e222475)
(k 8 18 0x61cc322e8996907795b16e6a84f5130d49463449e9533bc3445653f27a45d5f0afa26c88af9131b63acb72d266a9a1b61e22e4448a10f112e2e45b953564779aa0fe0ef57d591d624656ca99b62dccd2c21aa2e47586d0eb3c4c70eb97f564c09895f55d0e715e3ac7b8b08e715e3acb72be16e484db5ec19a56d4d2d254c5999d06188b4f46ad4d22251cac8db44cd30cd29a36c908618ef0909d33225a4619b69e9d606d8de68d5d1425651314d1ce45c27a564a115625c7b94d44cd362c1422dc5c99a24cb09211762bc1de57c918b7334564898b71122bcd298e1b45d8fa1b50ef1a26959106a93322e2ac759ad6d56917f2ba2dc68abe31656c689a666a9abb8788e71a63ac7485c4c09e21a62dca997b2c232827a6b4ac9862dc579a537a734f10bd95327a508b921e34c3098133434af093d39a449890da6a97d57563))
(br 105
(k 8 22 0x44c66a2e0668bf12e21ca155caf8f706d8d526c408b12ce2ac57ca68713c490ada2da6b98615609319459ada35d6b0484478971e2574878ca1d56d54c0cb9362bc4b95f167574b68afad635d2330c89ac615b2ce328f11260da26c5591f1265651708f13643c7783bc6d8ab3346d30c3022a88922e3548f95925c1869e8d52bc67cab97b15e47c558f112e0caaeada02855d21e2c4619732d266a9abc844cc32ba5dc498d75ad4702da718f91968b99a9f89e97209191322e174a38490da35c2d0a125c2e4b31562c4b6a7a09f9172469e94729a2c48f8db2842c4509566682c4598a1186a391f27e7886a9615640ca354a9a7a1c63dc918c31b666845d3f23e44cf126c8b0a1112794b69911562c47c87c97b11248c6d8c309b15e7795d16b1424fcf14f5310ab31a5dc8f84506a2c4d1)
(br 119
(k 7 17 0x56c3593f136578c71622843ac39c588ea3553d0b796b3223283c4988ca14633c448b108a355915b42da99ab62ae46d672f21333b668c228b11e23556d5a41d4538b134451c5f9670b5a8e55c5f92f4c432c749d60a996d34657d0f30c751aa9e8c58f1131177354a130e5ccaf84c4a10eabeaba0f1564308a14fccd)
(br 175
(k 8 18 0x1ae27a619792b2919131a210f1d239c6525e5d8a690f07c8e9116b18b59171572d2b68811d22262dd632fc35d0f11321e61a7a4bc4f4a69b60fe2ecbe96b1a27199a14223c458b712e226644b18971131132b65ec5b8e322e3446199a25d4753419a574d49422dc738e312e0ae8b73547193625c658b358c59c26c5590f2d632c5996912e6aada2c53d3c43c43c45c8b69a316925e30cd19aab1a7a638ae8c317e3c42d618ebd889196335632da1632daae8cb1e230c654f4eb04f4b68f91b6ae9912d23442da58c8799645c5b8eb3c45b4a693d2c62f2b48eb1a25f99a25d3f)
(br 189
(k 8 18 0x15718326219e788918db312d289195eae92f0919912dcbe92f5ac8b9694f43c4658f91b638c2842ae45cb499a2bc899634f4a706ab226e45b9695ac48cd09b1112ae8d15341eeab891825e9e92e78921176b188b8db56c879860328d525e30c285232d23e4cd5353309e8db38c7c89706d9ee4c467a4622e3a44b8a726219a5b8a13c44c46d9a524243cc351c01b69e931194beaba4bcb48d143c5399a30c789d614d2bc5c8b192328e30c30cf14f4e7)
(k 8 19 0x16318e5b55d1869e92f0224c4a9a1471bd3d2f216e4f57d32230c33c4494d11e5e48f8f929c68861962328588c30f45099a05783d2244097733458d972a607f2d66e4989472ae25c0d72fccd0e27b8cab6a4612f26266865d3d19638c5096e0a321e48c65867a7a40ada34448c4d82bcbbaba2f245d4d2a631c4d9aa3e8eb18678847c758b11ae344978bf5b419e788e31b6224588ab21e48c61ace0bf2044fcb15e426c48c6d8c322eb69791f21ae688f11d45080bb18e30c7d3c56d1f26a88b8eb186117334718f11d46a9630eb262b5a7ab482265798916e788611121b43c4508b90da2255d0bb24659c57891a8e58c618f14f4e7))))))))))
(br 160
(k 5 11 0xb695d27a156618ef12e22618eb195e0f2ada34a54cb4aba534930ba5e43793619e3bc898c70ea534b1)
(br 68
(br 180
(k 8 17 0x2845d8db1ee0f716e709161360fa2cc2b8599165ecb386138426cef18e05f93b1eed1b9a1f44fada1ee4bc3e8a158c879861a65ec478c324622c5ec5b8fe31d170634ef1c2878b68651bb1b61fc599174f4419362ce6949d97728421c6b8b717636c0fe22c9b1b62dc309a64ed3f16d34a6c4bb93b18e27e276b69671424f4f72fc5dc5b89e959384458719b64ed3757462c6d8bb0c22fc7b8d30bf26e48c508b10fa4585edb561c50cae91926c51cfaa7a0fa2c56d04fada8b83bcbf0fa43c5084bca38ca1d43e95d0496c49b1b66187b8bf07ba8e6193322e5ad7718f0c228e5ac4190f38c7b8bf58d4d)
(k 8 19 0x604e11b62fc1c2c09712366645649f1b63e4638bb30c57c9f95b38a62cb187f2b23e8c09370db28e3a49189f176618618fa1846501a64dcad957232c086119cc313745ca121e0fa30c45db106793d5645b87f3122c44f4d29176c4308ca0c250c638c32841de5cc879861843e8b994326e4fc4f587285815346c49d8b90fe1f41bce095b2e65fcb093727c5ecb195b23e4fc43c48ca3aee58cac95b4dc35c678ad9869d84fcd28f751c9b97b2262ce9d89b8cf17e31230ac634c7f1591b6638ab947276092184658e91b63f81a95f2b2674d09c5384699890ac9891941a8315ec87a7a50aba0da2ecb08f7026e9f9cd2b63f942ae9194cc26c5b87516236c3487d1171b627c5b8ca3123849191928434c9f9730d31c21f42e870a465cc9984db4a50aba0c09a56c4ae97f2da4d81a63087d30e4ccaeb02509195345741595759729a4bcb184d0ba1471fc6d8c2509194dc8b))
(br 75
(k 7 18 0x2322d246cbd9332c64bca130c12f754a10616341543eb0e6c53d01bc48c369591665a4ada762d2579361fca38d269458c2fc2493315b16e9d93650aba27643c6192f2861fcd11431a216123e3a47386d1aeae9721426185c9590a135c7386d26c5884f4a98bf2b2b192f0da34c689e21e245c618d327a2e4ae95e908e1)
(br 174
(br 112
(k 7 14 0xab0926944d8150e31364fc2cd631965e4d09c516322e1562ccb19cd124698d22761bd29ac09892f29b89ba7a332634d09791813125e4697d4e68ce06b48c8b055a8e4ec4788b18e56c13d0e4bb9991f42ec22b48bc88b694a1)
(br 87
(k 6 17 0x5521e19a35c498ca1b4738d35a40e31deb49721ee1d2a395b2464fc1a54ecbf93724c638b491e534ad93f1772b61ad473bcf10d12d29081bc1de45c5591f29a4fc4932e714693c4669363e83d)
(br 93
(k 6 12 0x1e23dc57c668b723c1c49f16624c73821c4f89d8e724630c39c4386247c3684595f36231cbfb8a348cd3c49b)
(br 99
(k 5 10 0x618cd0491a4479633c45b8564c48d70bd8717455f4f4d294d069ab21ee6da6e2364dcd294d58ca1)
(br 73
(k 4 8 0xa9947284c357c5b82ac8b0da698d7)
(br 77
(k 7 13 0x6d8835a447c8b97b26e27ab191128e08a47c2f96311e2fc6b1592a645cb19c62b647c3bdb527a36c32c598d71d238c6d8fa3f9420e33342a8c306d9471fcb48c3284379a613727a2f2604718e9242af94219611cbf8b313e39c20c30c478d2b689d8a99232fe58d5f2845b9e219a33656ca98db1ce48c349692843696d34c8b)
(k 8 20 0x34c7f33459c6995b22c8f81b61fc553348fa7e4cc0afb46c591611322cc31061a630c8f0de0c3106308750dece87d1592461bcb30739a66da6e02d2d619a30c6d88357c8b0bd99a44c22cbd9a6aca7a0fe02b2c69e23a48b2f63bc718db1fccd4ec1ee5f8cb2466b84dc5f8e922e22c6d9233348f8618830e71f26947891669ac62dc4dc9f86f22647cbb8bb91f186698ef05c8fe34c8f0f7017c438fe174cd29a4cca11862da484431131bc334618715848b0b70f10bf1b638c7f33477a7655828e46ccb17e12134632c748fa6186d57c3a8b703f8ef2e4378899770e34ec9f8d723e0fe56cc391b0de5dcef28427e4ec9b969194753349f)))))))
(br 166
(br 112
(k 6 17 0x4cc34a16cb18b74648793318634c4188b5acbc99102c8fa0fe4fc9994264469826630ca134a9191609bbca674fa947285796041fc6588311606b2665086d30c162a38b75e428e458b72464cc878d3186b58af5a422c61)
(br 80
(k 8 19 0x55cbb9231fc339690339215647c8db22661826caf8e31de31ccd2261fc8b9691ae8d82b26686b92345cb58cec388b8ef1a69f850cc716e03f99a6a46d8bf1ae39caf85b95f18ef298134ac8834c5f99abd92345c19e1844f4c71f233986b189b86b98e44d331432a64f4bf91b2f228634d6f2ae4cc5ccbf9811d25e4b593f08d95b1d26192134ac386d4cd2f2a193356410f10d592426f489989322604a18a18e91b638ccd1230e269ac607d1e254d1324622e15c7c8db28e618789695e49993635c8b)
(k 8 19 0x638e91de788e20c72c224238838ad25789f23c3441d244caf06890f2bc5d95658c21e57966789262be50c166218cb3c46686906696144c484a195e15f1d2788cd30cab22c0ab30e20c57ab224c3781b4c322e1bcde87515e5b4693c4669363821fc334579e243c6c4d724613f28651c4187f15636c7b99a44c5792323c18e5dc918d70fe2bccd2260e21fc738788bf2464dac608244c3487134d170f70aa08313655c14ada58c7d1a62c645c4d9790ab1a66692144c3c4368718fa3a4af0e2458484898e35ac6989b1ae498b48d717e24c2ec71af61163dc6b8898d71163dda550c334ef0b598f1765643689b07b8c71f5231c6668d75b438a66344b1)))
(br 181
(k 8 18 0x124588d328e21c634bd9e256c1e2634cd4fc9082a65099a5b418d284d8875335b558c1e21592847cb1a6c4c899a485570388375642a838c7b8ef2e417e7b8db1c634c1f4349c21e234d470b30e12e2459865081a4a10c21ee61d3b0870fe3dc4bdb527e1d45c98f564ab13f1a60751968c8d322c35c9d8fe124b1032e33c8b0fa48c5c5472f6da9421d56333450d215a41576d47d1632da46c90a462fc23cd31c263813f3c4918f723658c5b99a4847d2ec1fc2492332234c16327e51db51f4f12422fcaf)
(k 7 16 0x55c919376041642c42c9a6184348674c58c7384a126e2fd6916d2aec68718e92ac2fd130738919aec0a4216d3022ecc38c39532ae1845db1a0c2349e21363bc6686115e7483342d89b18e789212ac708b895908b21ed089b8c73761a65ec56cbd99761c8d93b3c490ad22761875a4ad95322cbda323e431c978748f93227548b0c21b66983e47bb6ac3ac61692362b86b2c61670fab4916709422e4c3))))))))))))))
(br 102
(br 80
(br 190
(br 170
(br 42
(br 196
(k 6 13 0x21cbb98d262a48591e6384b18e4858c9d892cc9025e40f351c70aee1823c53b31658c1743f8e118234d3757438533)
(br 151
(k 4 7 0x19b1d614ebb96f1961863dd6304ecef32533)
(br 187
(k 7 16 0x17638cba98d19d29a61c3e8811c65d58f0df2f2758aeabe0ca97b10e28d472beab88b94e2b8484870da204324c39231461a4a69373bc21ceb30c2ea4f87891951c988cea762b65d55f33c292ba99d38445c7b85711731a5d46799248c56cba91f09b2f6a393730c5d4c69c2698918f09c222ebd8619a650cf3)
(k 8 23 0x2ea22d990f323e31c518bb1ee33c8112114664855c759495d4908ef2764cc870ef2264ec6d8df14d077892ba9924d8438c226644cb193b3c43423c4afa263acb1aba0f72ae5d49090e1b4c115706d26655d750325cf11657c2e8b319638c6dab29091f1752d6484484a1ab24c4c71d63c45d430cc72624ec8f95733c62cd09472be33d5d01949b8573244187926c7888f19e608788eb18e6fc55c9d95d204f309d995664ae9333849f1212ae4646989099e5e4708439e126e30c5746193d29a678e1322185750db3046907085119261857cca98f44cc596b27624655cb59312768d93e1575248706d182678b58699235352104396f3364dc6796b2c64ecc15e4182144bd97530c70a6613e798bd9190d20f321c479866fc679315758d))))
(k 8 18 0xd599372204f08559592668c84cdbb3aa5e54d064a32204988f31c11be3cc7059b5341e49997b1926093e1e60c63ccc129a1b4409860f314e4f86094d0f630cc93ac38c61850c4f8c32ba60b82464690e08694cc8d851cc93ac3ac618694ec325313bc3041fc5f8bb14626c570f62042bc6083f8a337c6b99e10e72440986157175575ef3aa19656cc8b2a61cef0ba87d2ba5e4c39927581f5213b257427c6194d102e09e6bb861c799631166b5212ea574e91632662ace09c2372714ec9991820999de58cb9982205c14bc7641a48f8cf2663cc61aba2323bcbb8e15244086d26218589))
(k 7 24 0x336ae9192f656ca18464919b334ae48f31d27842b2185c93722c4d30c93bc324eb2863c270908919655492620d38a3794fea927c4afb024bc185891b92461465fcca9de1951166bc98a92708a4a8636a18470b129996932218137e66d7119b664749433121c6a489b96b286798a496938434aa39871c2535310812865aceb25e9e9ad))
(br 170
(br 202
(br 177
(k 8 21 0x1d23844647095d48cab821c8c8579c2244d50aa1aa648db18d246464708e929a3c47590f30c1a636cd51d21d261af608f8cb0aa3a58d1d64647890f30c32c269192fd530355c11942a97b0d51e2204c31b69088f92311f55cb58918d50aa245771b61d65fcb59a112243c8ba326086f8eb0f638445cae8c72425ec6f9533542a855cd536c0b62fc650aa204639212f643cc326d490919b31992d270b260e1136618db10248d5722e9b80fe38d492d2382244879828c8cf2ba9d8708798eb2de3a47b0478e345c9d88b93b63c6f8db0df1e6679aa1d22aa86286978a49c10a4b32704a998d5ac3847990f18d47c384cf1ee29ca6a46332724b488117f25e5d830c5d94325e63445b325a4798aa354609b61d63c4618e108b8922d660dbb3563c5d134a3369b93b57589)
(br 174
(br 112
(k 6 10 0x61c3ac9b967664e29696249e94913738a33ce099928e17726e3388b2924ccb30b31a5342b49c110f664a48fa2bcd5)
(k 8 21 0x3549b91310654cc38409e20aa44c9dad21923c4918f31d2a48a39c527a4dc3d9d608993b2a66f9170fa30cc11ee6d8a4923266133246a49922d24cd9d0d28c8524d531e0833043045ecb387b1aa6353b30e27661d775241745f324694e78e7987324ab98f4dc355530878a31061fc3d8f71227957748c524ab8c3aee798c70649533425a4aba7631ccf3bc5c4b4851c7baee33a784ab9cf4ecc78cf182779190eb232e28878d56859718d1b65ac15b2aee08691221341a9c93043d84d8c110e244d515620430455847cc915e618648cf156538f351c2e26a95b17134a5a5934dd7734c34c638f32ee47c9d8798eb1de1bb0d42485d1820ba3042f97f1d62abca1e626e2ac9b2323a632c799a6cb84d9772f63dc448d3525470ef15630c3dc204f35dd2316728e0d51c615c5d18631c3acab26c698f736d89))
(br 198
(k 8 19 0x8c97f524bb96b2d20d51e61ec4fab25fc97a4234c27a9096b1de3845648996b4cd7b0a48778d32a6909e12d23a5592ee918bd8b4aee534979992fe9b8232b3a929d85a4638d63dc77877af65cc9d85ad211ee678e106a8ab1a621c3d8af2de3bc67a424cc9d9920cc8d3564bba427983542a973484db06948996f354a68e91de5ccbba42c7a860c32e63be151c203047799261aee2fc458bd99e1d229c708f348d4955c0cab48551c22ee5e4308f152589)
(br 105
(k 8 17 0x708385693725c4e7a26a38b78ab28e28e67cc195b05f28e56d9329a705591c22f6385990bda26c4a6e2b229c65c53b0e1972de15470936b4a86113136c3a92065189192e785bc3f8618f6fa8bf19263c9b0d289aae0691165344096950cb7a3e1710f331e70d975a4b786a8df156156c397907b15635a798cf5a5430ce9892de8b8bb29a3c4d28a70f129a694c49862ad370408cf6f4799b90c961d4905f9470ee3bcc30a1a426f89194e16b17662d212d267aae38577)
(br 161
(k 8 20 0x16b1b733231c70953182b4861cb58c75a53309bad2c492f0758a71c2b4b2e079ab23323acc927636d371692f2cb8c3a5e5ad8b06393b5a49992f23ec98ac96b19e1361ec778cf18e65c70ad24cc1ecf35ec44c565691c2226385330e192f1024d8709e65ac8f8ca5585ecb59711de90b1e39e354999931d61c24cc8b8f32a63bc67b0e0af48597121266cf82ec5395315690b1e0e31d2aca5eb98de8f32d67844dc6495e2d6c38b582bc3d86f1ee6a85570c6b4f31c2b4aee1ee36c7087091f1942a823e5c4e08ca558f74bc674a686b5c333a3ad691c256c79aeeb78bb8d50f624256cc397731e3cd9d1214dd57)
(br 196
(k 6 14 0x33248c593544eccf0ef3cc165371c2304a6ad2032a7652430479a8e204ef1c248c679c155c1ee304a6ad26d8b584ed6929a464db1773bd87)
(br 77
(k 8 21 0x3a43d8a385ec8ca8e17b485231eeac9aa1d632455099899a426094d102a98759192ac22e908f723222ca69b61212f65fd5930c5a53b0f75247082922fcdf5ec9190f1c230d990354c921e3cd4723e21ec78b48df21e9d8db03842c8af2feaca8e4ec328812ac51c99a461063ad37099ae252443cb78eb0fe9088154d9316f2b61711d2bd8e1332525170553323a45ecc12921926752129a3855331e396384a497b3cc558a49b62d29db0e1aa43c618154df1863c477a6e4eca48e15dc2425dc709de978292619171024f5991c25a43aca69493bc45d21078af65348b8e15dd57)
(k 7 18 0x5a4664e793d2764cd713546d8c91c22d23ac7b84cd711d2579de2d2a6826e7993b1d63848c91f5a48b0f32d22d216430c6756933277a6e4f45a53b29ac383cc878c32660e98237a2ac2e8c11e6a483dcc388b1bd4dc6094d2922d2bb9deab84cca38f318e6656926e0b326e4bc60891354831860c10f630cc918e758e78df1461546743497f3264dca495730497aee0f325e4dcbdab25dc6795761d21))))))))
(br 153
(br 100
(k 7 16 0x1822047bb5a2d26349d9aa1545254d02a9a5382acb0e0ca2042a95e2626842aaba0eb176c18a73821ed210d52ea6942a94d1021bc154a689b4bd8b1ad089aea6a8592e25742aa321535d4c695d2422bc5fc90b0e53435a5e4a498d0891d2c38419eeac95d3545e4619531545a53b5ec1ec6f8c692f156cf8c98f7322634bd98f30e0e3194a75641ee9796b1e62ea644d2b1ec5a8629a574e1)
(br 85
(k 7 15 0x408f2292c69693846083682baa6186c38e33122bc758c10c24d83cce11bea185a54d1fc15ea485fdbd3122d66258b15eae969159159182ba96914963463a321533125fd4918b31220ca9aba2b2b89361849081ec74ab244d430d296b524b88598bf22c1744daba1853b0f714716618559316574908564e317e6cca3916147384b889b2a64bd3b1fcd5)
(br 64
(k 5 16 0x3842245d98654cc4a9a0e91c21f4bcaea1692f26e4989862bcc89c12866254d0ba1865d82eaba48465)
(k 8 24 0x30c7086d6b432cb49c10c231c51c918a98df27c71a76226564ba8df0a49ad2763c83c892184b49860fa608e34641161941a84d2d23dc9f38411618c398a49131348f1ec4188c9131fc3843186f0898616bcc188327c44c798f6578898106778e127c3fa761ec5ad4907487b5c4a4ab2599aa15431a704328d50baac9310c6891116a49c2a685c4bc98d35473cc693e64c9786a8f361cd28eb4842bc634b306f31c3ac518bb1942a92f50c3840c19a5485692eaac9130799234858f15951c524ac9ab1ec5253b05d43dab2a492154c51c51d830de1ec382ac93b0f661861cc999725e51c458c1565535c42469d95313b10654d8f574d50aa4d828e5649b3542a829a304ef1c2d683dd591826a85530c242a683048792f56443c45a766a8f72cc0d65ac54cc6919564d52fc1c2d68c11712ba524d50aa1aa30d212bc87))))
(br 188
(br 166
(k 7 16 0xa4991154788d531250c8caea102154ab8d529257cc49161aa5246195e2ae136384648aa354d3031e5aca19c24086d0aa355692ae1431be30d6931a1b431a618aa354d31430670fe154e13257714726e4bc708b598d2f6b79c11aaac8204e89c537a644d09ad18e5657516b634648db46c1a12a6b49572be6245535a3558b)
(br 196
(k 7 18 0x650aa35a3ad75074c698cb336744650aa7147597b51c2f63dcab99f18e3bc699aac7aba055574f3031622c518ba4d8d323247c63aba204db040b5a1b63c4b58613542aac60d55746b4524269ad354db0da154b5b1a2ba51ce1)
(br 157
(k 7 17 0x788f30de0e919664369690d535a197316ababeae8789692ba3cd871c228e22cac8b2326a48348c91864643c4cc9d269470851cb59e26a8608aabd8575ad15721e5a48c8e13543685558c2bad68ae949182564d68ae87f2d26d98f15d372305572d66a86d0aac687e4cc85a1747085511655c81)
(br 151
(k 6 11 0x15f0458c31ee6ab5a3846b45acd50aac6999040a1e57c77aea1c26342a85dcd50aa3045dd6950d8b06aa8615563)
(br 155
(k 8 16 0x15905c4d51c2acab63ac2f65a4d56b4ae8a38d32b22b270b1e1c128e4843f9aa34cac97b1d65586b4c797f1d63855928e55cb495d3cc0e12be3785558cac992121354564878eb32e5ec51aea0df2c63adbd55c2f6a999b33e56475afe2b228ce136c2ead6830cdb2ba64ccd86197f2ea1fcaeaa631ebd8ef3542ab1a0a99c23ad8f121564c682ba1fdc51546a9922c634c5d89f28657cab8a309f5fc708a736d8b0c797f17f66c564c69a562cad9aa15577)
(br 112
(k 5 10 0xa397b2b61aaab86a9530aab184095362d9931a5a41692b65ed472a658cd53166b55d)
(k 8 23 0xafa361a655cbbad6684bd95d3542a8698ef1191a608db6627d212e2524aeaee242ac9753543a6ac8c30d25cc8985511638a2b26aa322baaf8ac9de678464d50aa564cc95765c32e67d213725d446cc89d52ead69495ec26cac86991935abb84d9772925ed7f695470f71e2664fa82aaea136396c68b4ad60df04f9161f587485590c389f484b894931e55d771492b25dcc79661d23bc7b98e6aa8608ba866a8551872de30e5bc2a982ac9e628651c4d8d318605a31a0d34843cbf2464b89a53826a86d0aaac9b61363bca48f30c30aa748492041025a5ad1471bd55c50d693542a9c50555dcac8a3855574c90bab5a7142ae6789b2a65a4cc89f3546b4609712a6648634d51022eeb48eb2ac28ca9855136204db0a98cf4844f9752d2664bd9e6c58694afb5a0c92f633cb5a3e45c36c5d01ed7f57d1b3541023a5ad12117731a6b4ac9211e65cc4595e16b2be909492f637cb31b66aa8615563)))))))
(br 195
(br 166
(k 8 17 0x524d08811d23847986194331a4bc539b633c37a6954932424236c798fa1846505fcb492f186908e11f4d53220c95241c2a48c90c27a4a98ca645310c916938445c4bcc31b64d8709a11aa6983548d9435646d8c95242fe61a32b188c8d6b36286af96b0bf39e5d5530b498629cbaa5e1c25d459cbdad2184f362c50c8f95b31a694af9ad25e0e1154a335654c564c89ad1c25d4f304850f236329560409916b5431432ea6995f0c33bc7099e2423242a82a9c2465695dc18589)
(br 157
(k 7 15 0xaf182e28ae8ca1c2354d08810aa2c81c24f870a92574d50aac68619b33425742a84649f0f7102384c336c5986a9a158c9786a8550e58db27c408e157497b1e4d83845d15d097ad246c9b2865acd52ac63455c7086f8c787715e6aaf658cb492f26c174b4902648292649ad0df63cd5342155770c90ba22c6846483557b1c2ae93650cf3)
(br 155
(k 7 17 0x6182424d97111634cc3355593121aa0d5332154c49864d9b61a53546d97b0aa6258d05d8bf1a6355173cc39e6647992131a34c5d3122266a9561a65ec4faba0a992f0ae3cc27d17175c51712b21c2ba8c113e32826c698835a4ba95d3542ba564d50aac69922622d23a46999138262470b5a25e36cac9aa22e29c34870a622ab1e15d1863a4c4b5a22e34c3bc699921c254c77ab2624619aa15577)
(br 151
(k 5 8 0x32431836c634845a4e10e11aa4844842a8e930c9b1431e63544d88b24277850c709aa15563)
(br 187
(k 6 12 0x324348a48c3262ba8a49312c6e69e92ba624c7b5a156244ac8d3063992244224bab1e8b8488ab5ac6aca98aead65ec5755b1192a650cacaea2d6574ab0c6a4264a926a855)
(br 177
(k 7 17 0x3d257464a9250dad0358d318646d6b2ba1866b4bd98d2364f5830a498622e484ae91b2cc638bf57c43ca491b54c648cd95b27ac7823c459a650cf31b60de0de45cc327a50c30cdb1435a4a98f331e4d85ac6d8c11e2a4b126a855)
(k 8 20 0x2d634cd50ba36cad9ad0379aa155431431a6c78608bf31a37d530524718f71b66a8de4d81ac6d8cf50cab0d50aa0f131a664cf50c3553d0a72ac0da67855a864f4d322e0d3354db02de4851b30cd526d5926205d24237c989531d2e280b42eaea3a4908ca408778a98d51deb48a9a6279838c6991718e484d50aa05d1d63a446cb4aa63555950c98820c9f1e630cef0a9b8a1864c465092408a99752b21842a82a6aca2e36c79a860b4982a9a624d95d3243542a9c50812b29e9c21aa50c8d8ab2922fe5d58d13d2d63245f8e111b2923dc709565759f10f18d484bd89099d50c9eab2af855cd29912b2af9710318db35a8b829c70ab257d9b36624255a864c45d4574d08de1751c23551721e4d890975635530d55ac242a19573cd8b)))))))
(br 64
(k 8 20 0x14d25e3a4d68df14d262ea83a4ac94d26c7793b14d0fe3a49f15d2d233ca696b2863bc65aee4bc4f0d69b929abaa3ed28749e97e42ec2ba26cab8bb21e3caea1f45d0df22e174ab9c225e6b5c106ec8f88b5a4d69215359101c2b48f1175c535a05d13678969574a6b120e115318eae9d211222c30ca98db45c6f845d691be5d47d53421e4852f1161a46f83ea9a2e8a684f8cf14c6187d078a2e1a54314d3a45343f8e922c5dc418691167797604d8bae294d62455)
(br 100
(br 174
(k 7 16 0xa997b232694cd9a11a657c61b8a2ee0bdbb2d6ad2464a48d6b823285ec77bf25240fe1f457b265d5371692fed29aa664524ab875abe5ec3cab8aa61713bcafb2e684b4a7603fa92724bd9316b41fc9d95318e4dcbd9210c26a9190aab18e1)
(br 83
(k 6 14 0xc70fe1648f957714a69490e31b6908c10e345c29a4848326e304df14d25e384a496327643853445d431a630c7091235a2d2ba8610af1b646470a9a28c870369212923854d1fc65)
(k 8 17 0x29231c3fb7e0c1354e2ad645ca6863498a9251ca18a346c354e29372864ecc58b586aaee9094d07998f26e50c189aa5358d55c5ac4c4c71461b437ae28bb98b354714759310da618e129aabaea2924c42a94d07f48450d571492628f8d29ad2ee4c5472761571a6bb9371ad51c988e145c2b2a19470eb4ec988a4850d212925d54d5dc51c709531d64c4c69c527661ad6bd87186d15e3cc70815f50c30b325d4d52a64bc70a2e0ae1ec3f8c737c1f43aca68ca3842a86d30d630830da1ee9b93b02a8b21b49094d5ac634b79733165dc564af0ef56ca696318b3ccba87b50c1c636c79a2e13b5ac9b9de33265c639630f6a1af60ca32e1554726e50c3d2d68b582c8b30c6cb9aa1557729a35a3542a94d31eb19a638569)))
(br 174
(br 112
(k 6 13 0xf25a431c5d71428e379c10ee18c3cc4391631c37d3717b0f255c8b88718e0f29b8a397722e1bcde9375a4b3043c4897b51d7731654c31a5583f9772f659a762d29b89e90f26eb18fa2bcd5)
(br 152
(k 4 5 0xdb15634c5dce897b30434c55)
(k 8 18 0xba524b5834c6d9496ec6f92134a5ec242a38cf57cc78ab67c5ac779190464dd8d2695ad0ef0d31be6ed7b1496241fc3e95e13634c309710c33921fd8965cd551c2aaee1aa3cc4db1607d1211a62bcef1ee6a832cb48d315e18916cf71e635cd551c2aa460fe34cde8618ad9932a61891bc448b31e64d8d30af13e619aa15577332045d7b6f49b316169312778d35dc799991d61558f1131ee34c349b617b18e62cad9aa3121f4518bb17e31cf30aa91a6e18d0f25c4bb9aa0aa07d17e37d773541bc438b333c0d22a8cc9aa798625493325a4c59832d6c69de0bd9122f657d232a66a9361690de3c82d23c9aa4db1e0b498f3549b36c5dcde9993063cc4d8ab2be1c53bcddad616b2e23cc8b14e26d8f09b1e66db2e0b59693066245d715a10ab18613cdd97b0bb96931a419bb1f5a54ec18f1a5ad1750baa924f42e9a65ec48c48c5d26e31c87b1263c2f64d90f4ecd50aa46563)))
(br 112
(k 6 13 0x3285d156564d504eca992f58cd538ae688781946385d67ca98eb21e17b2ae2acd51f42ab321aa6fcbab1aa4969)
(br 121
(k 7 14 0x13e54c97ad21431212ae919aa15461aee69428634ccf98f18e36cd50aa30d631575bc23c5d85513e51c9eaf64c42862f6524b7a42ac9892ae2421f47789f19e2ad771861a61f455a8e2d29893b05b18e23c5d88b8af2a6698c358d6b)
(br 85
(k 8 16 0xde92f1691d28b8c719924234c51cb49372a66fab22425ac9b92f292bb8bd92323611f24260ca99371f466dcd090a8e52463aee6f93618e33c6d8c7ab22d6524c78c71d2bb847ccf98d2d61fccb96937c5ac8b98f1d2bbaf6a189b92f0ac9772424bc3c88b5a54362c25e3dc0ead29d8878df23e2d645c5d0d21ee36c8f8df0ba28e3dc6934c1a68d92157c7580e4ba97131a6a9d226e57cbb95925e4eda50d31d23ac9d9232361858907d0c26254d1692362d29d9132b218d31e62cdf33c6d91f1d6a1837c3e9aa5647586126c65)
(br 109
(k 6 14 0x1b418e1e43797b23e51cd530c5da3209126e4643e8d50da0e455c909866f9361fc08b93758cb892130c3695937cd30651a61175d4c69211a4a7)
(br 67
(k 8 16 0x31a3dc9d9471a62921845f84d1495dc9d9be2928b82e2624988551656924229cbb84c45d2762bcdf33c5acac93b0ac98d0de2c8c22ee34c0e9492422684ec484d531ab58d26186a85d2620ba14a9a083354c48e30c1286624cbae21712924ecaf94316663cd50f70ba37ccf5dc7593155c47c9793b27a32c7b8f495931a54d49069ad61fc659594842a618c7bad6679230379172426a986b185993b2c623645c4f11955c18c7b0b616645cab89f22c7b8cb1361fc4eca49170f632cb18f72bc1aa6f96b05d34a53475a92634908ca1547d)
(br 79
(k 7 17 0x6187f19f2ae3bc3f9161de5d463a361773bc3fb4a4841592be62c7193b2e26347d354b30c30fa2e23dc638c335498af60ef484a4855d9b21ebaa9a50c05c5691647924226e60ce695f2d654d972922be50c9d94746c0796647b8c14ec90aae2e260c4ec7b15e1752b657cc991b286b8b9a5aca4850d7531a4847baaebb84d9372d6638908fe6a9be0e31be48c8d9aa33c3c46f96b2b25dd190658c717e304d50aa38cbb93155d17)
(br 166
(k 5 9 0x31a33c6134219425e1a43bcaf136909490df091aea634d0a923e9aa0978df2ccba8bb1545d)
(k 8 19 0xb4963050c7f2cc8d8134b7b9a5d458c908291aec794726c51c7191e2bc638cb0cb18ebda2e12137c23d1727626cc689d9371a61a4ac8ca11b37c35ca192145c9d96313b5ec4ed0f0df26cc681fd172762be46c9093b26cc689a598f62d61bcc79570a333e56434af623c3554928e62c988599c61aa4ec329531462bc20c699212c61a6268af11e1947b37c6e49794323e35ac68598df2369d93106986d3c46f85558c8b05d1be5383d94709d9aa5992125e0ba538c72ee7799e1e92f6a492116323644ca98d31cd524d69211ec23e31c8f16622cc69215ac8b84586f09e0ef524b897723eb5917194242194484c69aab58d26181de674d55246b8779631d25253b2ee4c41551748c2b27789b0fe48c30c3f86f95e18e1de51d5724659877b425ec564a9b1aa4845cb315e19e54c8baf64ec6188b0608432d231c9087f37c9b5c434a3ad750df2d622d7131a1b42d63bc6f95e908ca1547d)))))))))))))))
(br 106
(br 166
(br 174
(br 188
(k 6 14 0x2b262c46c5f90f2ee62cef0ac9e251c9b15b38457c2bedaafe704a98c495f6ad3715928e67446d8108d933564ce9e2bd86797b11717b33d4734c5dc5ddb55a40d4289690d3226559b61b5236bb8e0ab25ecc9)
(br 155
(k 7 16 0x22c3ccb31922fc638e315ecd93624633a2d24fc3c8fa54ce11532265a491abe34cab0651472be459532ee7781a6c78bf186525772267041f5235ec30cdb01f422b3abb8db2eaad8378d30f313e6945f95f12237cbf8af8d326d590d31571a659b1e2d24cc34c9b2f637cab1b61de6483bc6188b12c3e8611a622e63d692bd8b)
(k 8 23 0x3246558136a15957c9198132a58d831471c2bb8fe9dd5d46acbb96b34a6d40fa67ac66546d89f8e32ee558af992c380fa3d91715e30c57c4f8ef1862bccfa462b26987087f122194798d715e37857cc68ca5f89995636c64a9247d7317727e1777059531e28e4fcaf9232c6c18b1b0e31e61c919635d56711f266c5887973316384af848cc39a56749b23ebf8e08e12ea6a451cd08c930e30e48c7095e2fd9d56c1e21366996307b1e234cb30678df1ec719332acbf89195e0564f1402cd9876d4caaea0cf79c579332fe5f83e97f2be684bb88933a64a9262c51ca498156c44c708d3266b9af60db2be44cbba920c5a4643c9f8b2184694308db1559d6242be1a644db50e08f35653f59d69)))
(br 188
(k 6 14 0x6ac655432f63bc7084dcf08f2194d334233ac38999871ab2a6654c3981154784e13721e2c4aea0aa1f49b9331571a66db1a18755caf98d356bb8795c10fa684d699d32549)
(br 48
(k 6 14 0x36c6f93d166a39a63bc3bc3f95e1a625e779161de58c7d0d31de56d7b30e4cc44c479592662665646f88f2bc5981f4b311e36d631c137a6ac479635ad43)
(br 153
(k 7 18 0xa492109b9235bcabb1a63c5bd891c92d66b5751691c2d585bcd58f12d6a4b06292a98524e12b26d5870b7a42c58ac9ad1692d6a1865b1262d7709b96f524908625772b2c3af60e11925dd495fc1f4ca90f26e61c3bcbf1231924dcc31372bd5b0f124235c6583c4a1bfa6d43bc71a42d68bb8d716c5f8a4871a86558a492130d73)
(br 69
(k 8 17 0x27a61c77b0236cac9230a185597330e5649188a329b51a5211ad31a9f83a45793d0ca9085b1232fc52490986465630df0fe1e5604ac99518626c91a423e8a48f205913657c6f8bf069b2a7046933a1f4978ef485690c692134c48c699364dc246564652fc27e46d590e144cab17322638543244604478348370d60944498613d604ba96626e48c4d95f1372321b86b0d337269425112246c48ca2be1acc49a511b0d636d8d2441de328cf2fc644b493d1221947787d48557)
(br 72
(k 6 13 0x48cac8ab17e6989b87f34a32c699ad38437d8d0d30b2b4809648c6d9a6a48908592ac5f8908c3b4a5a55f1943e846d4924234d4304fa464dc6984f97e11b48ca19371e26546993f2ac9b)
(br 180
(k 5 9 0xc89890d359cb98ef069b860f479a866744f49799d61d21)
(k 8 16 0x1211f45cc6746c9e837c3bd2146d6f06f98122ea4aea1be1363bc418c30830ca69a422e656c6191b6b57b021c479a619248cbdaea175175655592ee3998637c30c46c8b8cb31648c329a690aae2929f81fcc893631c2ae3e9660b3524df0654652bea49210fa0d33224d9a52b65cc57d1919cc304d863194bf58c12348463a2e1214f4484650df26e3e8d638c45ccf1672b6242bd8fe0b28795e045d5f55c638ef0bab4648d831595fc3c4748df5ec22e2bec08ab37cdb1a5685491e457cf497508c9a53c5952fe18e655830694d31c2465572864fcafae62c647c779752fe918ca832a8c8ef30cf11672fe9195f33a6857b15f2b26342e6a191b2463e93d2c623648d9d4856b06797f27a6540d31de618df22eabb025dc5788b8d307892315e378b126d6309b0df2245647933abda922862be6546f8ef1864da422ae57c748ab0b648436c559be418909170ad8db55cd692130c194bf15e18645cab23d87))))))))
(br 174
(br 157
(br 189
(k 7 20 0x8a5a4309e237c87815c3f88f1c22ad9d0c265c6192304f8ab11e3c9b663d370618ab0c31be6d98f4dc79af213d1e248c2e93326e1fc9b0c25f8c78bf13e54c419de09b11ec386907d2cc608db0fe38c26c6d8e118238cab19537c19e1fde72fd490df0e30d22ac998df19e18d8f09b2fc799492bc3045795330e13636c832d2524c9037cb49791a4419de384384788af0df1a441b8a1ee2bcb4b2a61d67)
(br 179
(k 7 16 0x1ee558e90c635c4387b1b60f26f87d0b31b638c678df0df1565fb6a2d25ac25862448a466189196933c2bcc788f1723d8cb8873241f48318d0918870f67045c8cf2d6c697719220db557cef18f1861863e8f30cc91b2662bc7996658cc7b6a70987)
(k 8 19 0x718db1be2469e97932e0b8969634e7822d8b31ada87885508a0df31e5c4a38e31e4c4ad258c9b4f55f0d28f265c879de1b535669579246764a395b1711572e25dc91947674ad87b1dd34a30ce0af23c8cd9532d22ac26ce099f30466cce9a56ac3043965a4f7675710ce8f232467cabaf21d2b88ab1b6c5830c77ae2c997757c36ca387f2465a477b122465a58712328e31654db517757c9eb0214712243cc397730c3f82197721e1fca39661bd21e61d5928e28ed2af218643c3f99217e26cc49560f62ace304f8f73bcaf1b6cb8af8af27a43d634dc2d6694bbabe2bc1af57cdd999634579832662d658d9548c57cc18c11125f83045fabe6ecc19333240ee5dc5f9c357c58d950836949ea6e61d4916318d5249983dd691662ac2ae4fb1e9b90f0618ab4dc88af213ead8b59af0cf11e58cc7b6a524ad9162bce1)))
(br 155
(br 109
(k 4 6 0x799130c358c1161c6afab2122484438c758c9b)
(br 85
(k 7 16 0xf762c0ba1bcac89138469a8e27e56469832b4a5a43088b27ac78ac98f1875a4e093f1f46483dc6f8c113634c34c4db1e3258b57c2421bc998e2ad231d5927eb9830c698df384af8cb89f1c24d83f86131d5307f1be2fceb8e929251cba9a509131e1fcb99c13857b0c31592fc3c8af17727c5988b06131d23)
(k 8 17 0xc31be2fc718af2f251caf9de58c246ac9172262b2a3877aee57cb18af99754c1222bce12bebf84589131e1de38cc15e454c3d8c999b2be27c779536bc54c9e96918e2bebcb1ed593603cd5921cd304f9872ea918619e60ba48cb30891e63046f3bc5780d8e11533bc6982790e15357c54cef1a6918698f32a63bc3eb1e1a657936c58579690911a6c58a48572debb96318e27c112e79a31663a4cf8ce8ba8af1ec3bc9b3125a4d28f11a61a93763d8c137d771db1d20deba98958d4715331645c5f8c722624631c5795338469b1ebd815e3cc698c30dec59363364cc30c65d530748c11dcbaa92bd81dea9936c5aee0c31ee31c76c7b8fa3cc7484d8cadaac664848c6f98f0f6ce866cd287f21ece86551c51c64ac628e708b187d0d2b3a195772bc51c8b16331d5b)))
(br 153
(k 6 9 0x9f83dd23524bc8919c22e663cc590f0ba77851d952ee4455916b3161472b662d233856706bd232fea495b2a65cd7b)
(br 159
(k 6 14 0x15f21e1e243c2fc658719830fa4d87f1972cd5f16b0fe2be3bcf15241fcc58db59c3a278b4a47d5915b0af1fc1755712215e879c21822cc43cbf0db5cd63)
(br 112
(k 8 20 0x911665ed4731a55c8891706190e444550ba54c56c117136674ac8f2634454f4a9ad2236735730b330651cab99f39a27ab481865996933eb39575ec2ccab89b2d2af85ecab88a15f2f6d087f27a59c578892cd591992362ac44457a92bb98f15f2ce63cdd8af1495ecab9690a48892cd591495dd7f18f54c20c4587f33e2bd731772d22bd5b0911a630c5995b2a6166af8b489119634c44b1ec5815f33daf1a660c3d97f2cc478af0d4b1a67cc797f07d0f6e08618c757d3d28e18e36a5d43e97f524a3af63aa48ac6918659532c634c2acb18af10e5ad6706b56d0f)
(br 177
(k 7 18 0x14923e45c918db0c49d534ad19792ee32c79851c578cb122788f731691879aa647c48c6d8f356c33c8f8df21e23c5d34c13d524a388d8de484c597f2a6af86d8e31be1fc5f9472a6c493613d2fe37cd29532ea1fc9b1f40de1f47893632c3c48795e31c33c918e91e659848c788cf22e3797e0b645c8784f57f22e54c6f936618525b52fe56ca9992bd973)
(br 164
(k 8 21 0x1592265dd870bb9a62ac57a8e0ab0ca3f8c31365dc1be4f467ab25dc888cb35622cb59a62fe47cbf0bc8fe26c609a931a6acc3889b4a5fcbb8fa0fe2ac7b91f36d5f057c8fad6c09771773dcd59470bbabe3bc79b326ec302909bb64c34d8315f28e66c3bc57b266ac5dcb391760c12c888cf625d52ea5fd230ef18e26c09634c889cd0ef1a6baaee91ab61a607b0fe2bd773bc59831c4887f5dc578fa2fe6241362acd5aee22daf27a15e2ee2bcef312cd8ad8ab61cd28919a51f4f165448c31c798609871ee2bcbfaee77845d5723636cac9a6b980fe2bc7d48c1fcea9112465fc8dabe2b26987b95f08d9de57c3b85d5cc8934a648ba8445b52eabb84d97f2ea34a33cc10a396b6d4ceaee44cf11e72fe46c578778af30cbf1135cc1dcbf8445235dcc903d8c955c9089115e6988997737d7b)
(k 8 18 0x898890aa43c6f91f03c4698c366c6d91b13689abe62413689869ab65fcdab2e22630c7d2f60c357cdd8afafe54d591a532e778af8579695eccd9132ee6241ae229a90fa88afe8b497b0af1822d25ec89b3a228aa3c833663ccf95f6d5a339e1f48f8459e6cbace2b651c21e37d7b56448c9b0bf1be48462cb322236c36cbd94734c67c3e9360f708b2cd235655f0afab245c8d90f2266381bea38e92a6698c713636c7b8a3a3645c79b2e07b8f322ecb9a61bb51cc79135ecc4ad29e973))))))))
(br 112
(k 6 16 0x11b1f4558c715e54cea8bdb6a654ad822ccf15e9193707d39a61cb5ade30e684918c739a2bc5ed9558c604ca9e511b59c4657f25e2ae46ca99be0912de154c316244b1a11960575)
(br 180
(k 8 17 0x8b93724236c665591e533a64c57cc68c72b261c6b13f15437c78b328c86d86f923564d315b0df5657b09798b38c33e8998b171382ac97b1472acdf26c5d4c39990aa67c1be1ec79ab2698ac94724278a862465aca18a3834ca1a422b64dc44ae2164df18b15e5ecad82b38ce0a26c48b58f70a3b32ab97b22e4bc9b86987b122224b59b61233826986f89b92f115712d6ac9860f22cc5794317e61cac857cc197b312da9e51141166f8873766343dc3c4978b24d8f330c3c46d8f33127945f88c81154726c565992f650cc38db37c5ac6f8f721e332ac8631b661ae29d838c8b1814847b8e695918778c67ca3ae26f8908b8a322d66d49b92334c6d497af623248d7530d63)
(br 177
(k 7 16 0x9d91b28e28e54c54d8f34c35e6349d9592ead1af650c67843cdb276292bf98b38213b18e5ec5528e1eda357c33e8c8c724657c46437cd339a2fcde8c75c450cafa42b58d18b8ad623655cbd9472d66f8909a315b3365d455c7b51c4dca9a1e5ac919a626e5d4b88c724216c5f86f2de2326457f2464bc9b0a38a3b4618d992465ac9084644d9b648474ae2af9860c311637c71a3248469823c6d9be22c9096207b9593024bcb89211bcc326d87)
(k 8 22 0x8791b06d43e91730e5d5a339ec08b11531c651c6bb32ab855c8b8b30fe59c418ab37c9198e0df55cca98f27e5ac91b1a0478af1ec7b97130cc78b119e43c55cdb16b6348b9371562ae26e114b591b37c46ce09372e243cc30ab162c3ab269846cdf31a36c5c5372462469089092f27e55d8709125e484f126c5bc55cb5aea2eac38f714924615b2fea392f246ccab2af8b586d9212d6ab8b89a152454c6999b1e268cb58cf17163c8baea16b524a98e31533c47b8cf61c9788c8e32d663c5d5872223dcd0abe0afa326f8f156c0a4b466ed1b32a43cc315f37c55c309d532a43c6992f2be598ca90f115595ec2aeac8ac91322e31c23689953665191e26554311913651c37cb5af62b259c618c155d3b))))))
(br 158
(k 8 17 0x48c9b23265444ccaa9a2261d68792326e12f65563372644a68a21231247883c4b4ac645c989a64645ec7881e2b1b2a714b49a646426ceb6640db23244424ac6ca92352468cb59b92323ac91a9a588619111d25343a475af605acb8a623a5dd114a69953122f6a990f34c8105ad81654e28f11b522248c6d986534dc9691a42222294d1a529ad98b89d531e54c919472ba204a6ac6af8308e28afb321a43c481114ca94d50c5a432ad796722e7f4da8ab91110251c8ba6e48ce69b9524e1)
(br 200
(k 0 0 0x0)
(br 180
(k 6 15 0x6d8b12467848f9c23e987312da9790df30e18650cc38fa754e48550d79b536650cafbc2714dca010708cf1b6324618d344cdeb5abc9f134a62481)
(br 188
(k 7 14 0x8c83cd592261e22c4c32224d99506d85d2223cd7b5242c4c4a623845746b4e1604794de94932a384c0881324564a98db102714d68f11920eb1e233ca9a925391950c6ac3c46f99e36c79995222184649531c221e55cf29b96045cc9b8acabe43c8c8e115d3723c58130cd3)
(br 192
(k 6 17 0x17335e2e66ecd19e12a65fc9b9c245c2b6878bf33c5ccf29a61e22aef297362430c5388b0b5a1e2869b97f215694b10ba6d81862c5d1392708691a668c4f8ab19e36c78a463fa50c4dcb99ad784c90d2bca9895f)
(k 8 20 0x5749f8cf286384ad98b07917339e47c79b923c4678464f145c4dc8c98d30cd28e12f650cb58879234cc4dc888c2da875953119402694798c957433cd59bf3c254ca3889ace618ab8b1aa651cdf1591e644cdc96b24654d3306ccd18f1136324a1b5e56d7734ac3826dd12b24641e2174dc93722248c8c8811a6f2b92ca8102445952c632491bcabf8da9c92a66546bc799e22b25dd370c232491878478861192384589536d4ca9ad34d8317f2c644cbb995159444308df10f35e5ccb19433258d5246343364dc619e22c4648e134a43c30b6a0784d31deda8c95743c4d28c32b21c2e49230f21364dd111623247d0c2a4a621b630cd6851c91855ccf91321ea393717348cd79877f4f15246b5b526218589)))))))))
(br 77
(br 92
(br 158
(k 8 20 0x2d2444ba87f16e0438911f26f921354758ef1e622e37ce92625f85a51731a3cc5643d8cba6e61c1be21cb6a8eb4aba2da58cf92426983544785c490ada56423d632a61b4750f66f8811b12322055d2626d86993102897d36c3e4ab8911821b5192a64c43d9111d22fcdf26e4184842866d9830f62cca98ea1e4488908912a63cd170da6988122220cb103bc3cacad282da9d8ef1a6564449aa4c569166464484698db1aa8ba460f2224ca83c9692fa4dc8c8ea0698ea2243c8b11de9196917d50c9baca53828e56caf8b3084749531d43c83a4f929c40a1e1b651c879371650a21841e84d2f61b5592361f2594c78790da24490a862d246cb29114ec4c4a39712b21b4888792baa985ecb795331a0f232943236b68ae93f2a6114bd9372865656545c26e5ecbe9432325a4750c117d2864fcb48eab294e204ab)
(k 8 17 0x1fc8b86f45907f0b636c5b933154793122440e88b8f708b1a62dcc4b9a17728e2395916ebc8ca2242dc2291e09b8ef1165bcbf95b2a63a8914cc8b82bc299370fe22cef2cc1ec22c3f97b51c8b91e47d2303246d8f717ece91731e22c32447891605371d22b236c5f8c91231b62ac3d8e31929dada2ae5646d8b75fc08e4ed6d2262265988f1d2a391f57c2dca98ac89d8515e49189131238236c0e8913127141c995674122ac9bb1063245ba669b89d8d315727e16579166b082c913246ad8890ac8ea1e44491e0ea24454c799e15645b9231a619751c3dc5b97ebc85f8b70d310e16d970aa17e54c8b93b26666c2bcf71231fc5d8f2478e689f07248c8b91228e57cab9231e65989d85508a1942cc718ea224c95b569))
(br 72
(br 140
(k 7 14 0x31a2e8a70521473e48d95d15d1f245c4f9b15243e5332dc5342889f38a4ccb49ad0a690f144169f2584c317615d13e1b58f06094e46c7b8ae45c3dd3318655851c99b12174789692c21b416e30c9e9330f20a4b0aba3843e8d32cc3e4d89592ba46c788c32ac75)
(br 85
(br 159
(k 7 14 0xe1292564b08e92da50caf8a48b71a657ca18f92da584748ea3c45b45b47594929c409172ba32a5b48b8eaa693b1470ea26e5648d953286a691f0fa0e3564708e923e23e6f87d16931e2dca491f27a7899f5745247c8708e9574a3a6611b1bc6d8afaa62dca3a2e4ecd5)
(br 141
(k 6 10 0x7896f18e1bc6f9470c89aa37d3d1532624ec9e8b716f2f6a385bca99aa6549e93b5655507c8f155470a862be29c354f11ee2aaa387c9c25754d)
(br 153
(k 6 13 0x36ab49491f22923e45b9591e49084dcbf94716e304918f2ae8788c733e30c194e12862dcbd820c6d1f2634789ee0ba2923e4a38b70f71bc90959354c10f95bc2b23dcd899531229ac6a923e4c792161d55)
(br 123
(k 6 9 0x2ee4ec1656d2f617b1be44d375342da534d697b5bc9dab226e204598b698f5348fabe179362a68408e116d25e384c355547)
(br 170
(k 8 16 0x1b11d24844848b9aa0e115f276ac8f1286359891f24c58707c82c875354328a70358750ba4c46f2b28bad23c4790a71d638c1be0e45b8bf5a4d530416f17e45c3798b5b4af9233544ec524d09d31d644d892da076cb8378db1d637d5f61c174b087893d2464eca38df354748651e4174a386d86f2da524a392316e2fcd53040863c8378ba70aba18248c4ec9787933230474ab20d509acc8c151c3a48130c36c2426a9310f6564df0a395370c3384d0368ae479860ea5380da6a88151cd084d0ba36c918e1574d3)
(k 8 17 0x2ba65cbdaa64bc9d8e10eb1c237c6c4c11a6af943069b4a5ec8895325e4eca195f1e2286755691d42425a4aeb1e48cb6891abe47c2fc2e9773165b4918766341bcc69a62de48c5f96d1e4a185b91f2465b454cbb8b77d44dc5758f08f26247cb68f31d23c8d30f348c6f0c322e48cf12861f4755342f661cc6abe1be0f41f4451f250d992422d23843f8b4a7a524d28608e31a61c6af8919375bc6f8708e31be1da8e1cf2fec58e3336246a397b1a50721d4b486557ca9ab207f26e1d4bf1c69d8e913b0d354c8b9e22be5bc6f98b2a68faba0d323ec78db16e1a6a392317b2be50c6993d5642fc3e92333a3e56d534d5))))))
(br 170
(br 105
(k 5 13 0xf12d22de19c772ba3a8390df9372464797637cc31b63043d8d5)
(br 65
(k 6 10 0x29c2667ca462fc778f10918f12dc5f90237c0b62245d8f12ca2c63dc6386d84918e2b8bb2422e84593d2c62ec7d2dcd5)
(br 145
(k 7 15 0x3045996929a2ec0b71aabd9573a4b497e36c17e1c245c878b62cd6910f4844855704d0c22047485f91f5a4908b3176b189097f292a681b49083d3558d30c0f7354988da3e4524b6b1a2a690a6633243c908bf18217e2dc908ef1d4a70608e11de3c82dcd52fc1766a87535d5d)
(br 109
(k 4 6 0x1f4218a31be0ea1f2618812c638465)
(br 163
(k 4 9 0xb78d89955a4909332ba53440875)
(br 112
(k 2 2 0x538a3)
(br 174
(k 7 17 0x6185f9aa0d504ccf11d231cbf54c9f63c5242689897746c4dcc193331e6849e9531e430ce58eb3561aa3123a4d5b0e47cb78eb54c54cc18c11d69991b0eb2daad97e43c4f4a998926e3ad630a30ea2661f4d54ecb713d04dcf927d8f05256327a44c8d9a138a5b4f121e3e4758e90268bf21e61a765b86a8df3055f)
(br 199
(k 5 11 0x2c645cb716629c6242c64bcb745c242164d54cc538eb0209214cccc9de5f8df06f16e35d0f)
(k 8 24 0x1830f654c378b198e5b88d9a12ae13b5e58322e534a488b9135bc9096d08d9372dcd0aee54c978484b757c2364dc5b86f3547492f5646241d254c2696e2bac611e0ea5b8b19d23bc33ab6618564c1a922ec7b9214cc2daad94325e0b72366aa7617f35e25eb791f2dd5314325e54cb79b157c61c9b95f2a662445c6195315b366c4a921348f823976b19162cc5388f86ab4204314e3e475a6e5b89e8ef2da2362265b5172ee5bcb756c2c64dcaba2e4f44f49b8ef30c6fabe236684c68ef2c61ae15c5391b1d63bcb71213545ec7488b3423ac7793e1be6856954c16e3bcab9c530c6aa761aa3bcbd85714e37c1a52420749f3544094d1d22c20e56309a6180e4b6afe4f46f9a557d591532d20c314e484e958c1aa204c35bc7c8eb4bc102618d50c31aa174c6a924843542baa60aca92484d515945c9f0458e93125b4609ab54cb78eb4bd332fc0ef1d4a68c130d0f)))))))))
(br 106
(br 174
(k 8 20 0x5d27a1141e244d3d04532e30d3b043246a994d23e0de47d3f13b18f2fe48d531694fca4a661690f230d8332e47ca98459794ec54d335648897e1f40ee3a88916d58c0ea7882e8655252309f9e269423654cf134a4fc708ea15d5f02b6329e248d495341d42fc919169d9472660ca1d43c88929a51c0ea32a7ab485f93f47c3e96e16927a5ecc3963157236a693327e29248cb493d0b658ca691f22e4fd5f3c445c8897e20cbb0379231532f25fd592fc3e81946393d04a4fc8f03a16423c3e9de3e46d8419c25b89195927a22cb193f1e620c719769b8d3)
(k 8 17 0xe5993224dc7c837cbf0bf0f223c35917162918dc937302a486f8d33e4650ea1132c632a420c3734908f9030dcd16430c698451be7c891a4250c650618636c4895a420c7d11b2d20de15c358e958c9b8750fa7881d4c797e2664dc9e9532d24fcb196d08d85157c9b96908315c9097e13d34a7896d09e9e257d210623a96e1be1a66196d0c30ea9996927aac8ac8fa22e1ac8f9b623ea38484c493e0f1242644c593728e5bcc34f44843c49eb0e05d986a4ac6bf8908f1176368b18c30b73a46d8e154c4856948d4d))
(k 8 22 0xc09b10a722eb48791e656411e3cc98b12564b0892444a482c4889a731e29c5d8ef27e4c4aea1e3cc9f1023a45a4a996d1de3ac9b8a72fc1e45d8b126e0923a47788993b57d5d1ee1f25396e0e92be22243d5d302d29b92c2644b498638424657c97b4a78816eae87c8f3484698e11b6d29b90218f71a6c48e13aab48f10909e2624c08f930c75061c9b93123e23e4c4afa1e6d8c78699213c4a9a2e588bf0f317643c2ec8791b35c759371623dc6d8e12dc5b4a18f31b53ca575691c2888444979a5262879171a623e6d9431e25388895d1912dc708db11f11f5a4c88f143cc30d32ba2d25745898636c17eb19572d27b8a748c3c4b48788f945c6f90f05a4af9ae47c8796eae85b9b60f145c2426f912698879661e261c698db29c2dc6d87892158c6948f8b75a4ae98627a5b47491b1a636c7b8604e91b65a4c348c16ed285749fb4a18656c671bc7d1d54d)))))
(br 97
(br 88
(k 8 18 0x1b628cab9211a62d25b4ac9632621e2ab8ca18333245c559be888810ea1e648c7886f8e12da21e478798e11e2c58a3091a8e4bc7ca6221e2dc7888f524650559231de368a321e4c4ab8f11d5750810672ee1c2b18b72da46478a920df1461e46b0fa4bc33b162da2b243d5f1e24657910f067146918ab1e22ec8f1230da2ec5186da328f8a49ad1591465fd7d192392604b7a461de324e496f5b4bc9914c419c3c86fa324dcb68b6abe0a337d691161b41469993d3466c5231ee1f2558f31e218b5b49e9a63a85d56f23655cb185b8db484b688f97923655c9b83c8890b2e2abe08123e55c90b4a3e88d91f25e55c37ce2abe5b4518909b66484bd131c258c8fad20a99a656cb69be3cd110bb9532da484df25e3847895636236d235954d)
(br 68
(br 105
(k 5 11 0x4f44dd5f21e32840840abe1aa4790f21c2589e9312ba654a68610788db2ee0c4878ef28e3a8ce304a7)
(br 166
(br 180
(k 6 16 0x2de57ca392f06d6b43aa384815d40814ccbab5a57cc59a322c57c999a36ac6c47097515520587070902ca8384810da36c8f92359435a409c10e122d532420f659448d6123247d5d0f72323c45f91f1be48563)
(br 174
(k 6 16 0xef0a39612a656cef1b69185dca397f1be1beac98131236d751ee9b8989593166045389b8ef55cad9892c654d8703c4a991f5fd7543c187356b2a924dcba953316af84dc651e28c8e1)
(k 8 20 0xe11ee51c4f4f1046cc95543dc27cb79595ed230f1192c882ec6d8e11de37d4961c1925bd490e098127d7b2a69b89e8f72ea46c3bcbb2a6af86a8df1466844086d2b248cbf0f11c28caae2ae5dc9b85549b8e11be648798e91ee37c2d9952aa1844097e28c7caea07c8f21b42a98d1e254c7baaad58ba848d4955ca395b2a63848b06acadb02634d89595245fc91aea2927555505528c4c5531f2c3a660ef24647c2892f1b63e4645472beba8c6aaa55c1f236cc0aea61d530644611548109baea4ccf10f916e204369c28782eca990e2921b47c8f129cbd8b711f2fe6388f8a761c5243c4b31762048f25e37c1f2184c711605b1926a8e91be5989e8c39d23e4bb57c3a46f97e0f22cc18ca71e287ac60df322648db1f21e26c4ca9572a622c8d9631d42da58ce091b3247c92321e1be46c5f9c1116524d88f32463c47555521)))
(br 135
(k 6 19 0x3c93134a6c4ab86fac65a4750574c59be36c5b9491e45f8a30db1be28c650db1461be28c368cab0861102062c0faea2dcb49c237c519211d437d6503d2ca15c368b31beb188117e24aaa324788c1)
(br 140
(k 7 20 0x5545749daf60ba9812cc5da4636c5b8c918eaf86aac213b1e2aa86aa7aab8184ca8a33563c45247ca76aaaee2aa5d4aeab247c5249b9592da1aa9d837c70aaa4f55723ead84f55d2d231ca495723ea98af88f1572aa7891f17e37d630ab8c90b3146564df2a630e6bccf9e2154918f75553303e9630de5986516e3e42ba354b49c237c608b48df2363dc608de3246d8a355547)
(br 175
(k 8 20 0x64b0e5bca397516e31c6f8b695926e16e31c8faa60753c53d0611160ea3dc6f8551d24ec3088b0da598c1554a3aba1550fa3dc7491f0c26388b09b98e30e3dd7b1be59ac608f23e6a93d05247b9475fc308555547793d26e37cb355c9081d26491f5740754ecc19491ac8faae3dcba93709b95d3023a8490c2598b72425f870864a8e3c49b817e36ca392326e37c59354b08c12422053d5a44f49081f9372ba4f443891822cf1226aead21b4ac9aa3bcbb)
(br 180
(k 7 20 0x17b2da1b46d9892422047082ae789aa384908814f43841b49d8e10f22dc7b8789766a81b4d53048f89bade3869985bcd523ea98709dd19247d4704ecf13548b16f2ee5548f8c958411616e5d9aa584354c11b647d5b5746f81e65944dc671164ec9792312f2da6649d95756448c648b756c2da554ceabaa98b22f65549192f1b45c5631be6a86a8610df4f57513d0d50da5b55d0ef1bea9921584bf)
(br 95
(k 7 17 0x13b15b3a47baaa37c5dc324ac8f90ea3bc369231bea9811e2dcb79aa37c5193119453a6e0df1d2bd86d56c26aba26e37c7486f86f0d522c368811ee08b13e3ccd51bea986132a28d554cc4dd211370d647c4389b8ea2f65386519f1ee5b92158c3c4998aa9211d41e8788b6aaa37cc91552044586d2b248d57)
(k 8 23 0x6bd570ca3bc8f88f8e156c4796348c6bc8985daee624ab95b316192aca6e0be324748df11e47d4718716e13e2dcc91be9d8788b71d237c4791f54c384385632ba3bc16c7789f0ea5d42c65b8471663bc2d9aa304ab92f3c46fa7a1923c474878ac65b448d53060992355470f1116998384c961c1ee0c2194e932abd8bb8f1192ae8d78f31b606498222c5d9aa2046d8615b4c4aae31c3cd332421547093e10e5d4ae93306a9d266cf123c36c6492147c58c9085b19297829232ada484519beaa83246f91b23e4bca39aa13d1d23cc8f8e11de22d572c64bc9b86488b1d46f9662ae19432478878aae19555182538b703286d3c4648df0b311618460832861324369231beaaa664846f))))))))
(k 8 19 0x1e4b88f92d24842ec4ecab93d0d62ed230ef2ae9b83246b176b485b9370d62ed5f5742dcab86303ca46464d51b63e45388f015cb30da6a8db1463790f1be0631665a47c86d06d166a392324223cd514e55aaa1e21ee54c37cc90c2aa86a83dcd50ca1346f11e47c6f8d6abe5f55d1461b4878524919132b20510ce1e46b1e2ae9533325a4d514e3a4ab09793d2d26a88f21e36c6f8ab14e57c74ae2ba819237c8f8ef574b69aa1aa154648f31213bc87aaab28558bb1923bc45)))
(br 153
(br 88
(k 8 18 0x50c9b90f06bb5a23c518b688f724888f72d2919b115b2f254cc49b13721c2b68eb7942de565371ee3cc7596907935ab69232ac7c9910a190f0624dcc93121ee62c3c9531de9186b83cada3ade50811c61b4798eb2ac7c8ea12f2d2ac82f62dd372daa49213240631923cc788f75b43c4c59ae2dc7d07b8fa35cea88a6c470a4625e3bc2daa49213241aeb497548c8306b99248cc5869491a92b689b96f2d20ef5249099248d8314955d870f31c238c9b8df0e12dd53083169564c38450f748ca99212acd5)
(br 68
(br 124
(k 5 13 0x1e44f9c237c878e91aa0c21be6ccd098f5fc519535d4c6aaa484c094d)
(br 61
(k 7 18 0x1c6d6a623dc478e92b650c1de4dca98a9a463a4b49923a991091aba0f213c978a31be418612d22042cc9d92f18e54c918b71d664891a2e1bc15e63c75276878649e22467baaa16f33e4fcbf8a61bc8c83dd232323989f93b2ea48c1f437a9a5546f9192ccd516928664448c9089f554f3)
(br 151
(k 6 12 0x5a47998b286ba9210eb040aa65bcbf13b1e62fcb788115e2de54c40aea648a49c20c12d2b68e11466ac578b71e6a389d87943d55)
(br 169
(k 7 19 0x3049fada4dc7797e1f45fc418919373c44796e38c7482f64dc6b8612626087f0ea4f88116f09e6ac45989045ade5f9371065b92321e2ea37cc709898335eb498d2ea484232154c926e4858b1596546ab0eaa83bc6486126222c9f15d2921e25a4779aa64422c638795549b93121e5ba9a10f554ca8a30c24fc4583c95d0c222d4d38414d1d21d4c916e32c2dcc11161c2c38eb554a7)
(br 187
(k 6 11 0xf11d238c6f8f717e5a45d83c4d71c64dc5f8df1375a4c10918cb51d7f0c91e63847b85b8f317e3dc3a93e1923cc7b8708e90fa5b9473554d)
(k 8 19 0xf3182aa96e21c176649233063cc45cbf0ea06f992ba8f11162dc7b837c2a992579870b71ee1d478a762763249b8f120c4ed0f17e17e3849b8af3cc1d651cbd8ca1bc242704dc989292328ba6081e4f348d5527c33e50cf126e37c22662c9baba1b56916f2f663cc3874ab69182dd6f2ae2f62dcb0ab216eb68b494d4fd8305f93f1de369e601f49f1832dd691e4709972f652416e2cc8f0fe2fc6f8c9292aaa760d71e45a4c951c1bc7493728e584b68b484f95916e9d8b68f717e6258328e3cd555c41c6318e1035d9b2de5ed6d1c29183c8bf182226ab93f16d5c4a4b061665ec658b699244d4706f2e214c3e87f11632c9b9e62462fc6f87f4ed7f022d551c15349f97f5b4899372b22460e30b648c9f10eaaa761064ec7487d26e5b97616e2d2ca8c91822922dc439571929d8609ab30e6558317116ea3923464d5))))))
(k 7 15 0x1561be35c77ad254c798871ac71ada0f75a4918f31e23bd7b1372dc2dcbb0ab1be0a21e45d86b18c4586d17f0f312cb48de2d20df2cc4956432e15ca48af2462f65988b5b48ca8e1565746a8f31ae32c0ae77877116354b724623c87aa63e4be83299516d5c43692105574c658f711729c7c90f4bd55)))
(br 83
(br 109
(k 7 14 0x7d19c699231191375a4ab93124603b37c9892358d750759494dcb4923117246b19310d355c5247c8d32ae2da369231d4524484c486d0aa34d69246b2a9a07d0aa8c9611233221245186d2d20de1e43693d1f25a4751872c65b4909235954d037c979ad5d4ca99246433e625951be4dc7c92f58c0de64b0e18e3244c5751163dcc39371371161e54927606d1163a855312b1abaaa807519d6527e15408c3f931534b134c89)
(br 85
(k 6 13 0x292aa8b71ee3e4228be8e11f248c4c4758ea1d63847c8df0eb1d47892359437c3ac1dca99c25b491a923e41925ec2e9235247b8df1f23a86f91b27e3dc7c8eb1c21c63ac75246b2a9a588e9)
(br 91
(k 7 20 0x708bf1de1de16c9b9c90c23dc5f9691d43bc70aca3c41c245cd888b0921e4bc8830aa48c778f11923dd491f21de4bc788c9246b287093723e50cb48e90ef2d2384a18f926eb2912a684bc9094709225e62c2493b194ef0459693843845f8ea3c42a8c922555)
(br 61
(k 7 16 0x24622e1f23bc97a1e48d751e20f90da4450f2323c48b87c9171d43247892f22eb292353427c638730ce3e49d92f1551f2124748ef1d6a380c9575552d27089f162918f10aa99232c9183a8cb21e3c47b95e50c758ca2464bca181847d3225a4a18e95d451c4f8c72864ec5353725e48d551541c2918e31e28b85792327a1744f8671ee3e4758de44845)
(k 8 19 0x4f4aaa1e04c4aeaaa43cdf3243a8b61621b43e8751d243c830aaa1e1312c4e318e9b8639e22fc09f0ea34c7482a8e916f1d5553247c912114b28708f905257511646cb195724234ce31f2a69622fd170a48a4aea28c8b9924f44f4b11820c58bb30e448ef325552223e45fa5e1621f458c649171a62ba3e43a9912254d01c64f8e90ea448ef25e648f955547013e1bc3a99244aaa4453b01d2b28d31c204227d553248908a1c23bc34c65a9a27cb148c22e50cb88ef1f232c9196238443c8892310f2463f8ea3a4246588e1594788bf0e11466448b8f10ea5a426234c8d9232ee1d4979923e48baca1a620c7590f2224dc45c698df1f23a86f88326eb29232c54d0b48aa594ab8f12460a191b37c0b66f93e3c42b8d31762fc15c698aa1d4979923ac524ae9c21b48955487)))))
(br 69
(k 8 20 0x1621d4578b305b9123043846f85b31e2dc7945c065176368f95a54d15f2921623045c4be8b71e51707929255c5a4ab9aa0ca2d28b9572254d06082dc65534ab912ae85895d15d2d23e42d8d52dc51aa6ba8ab8eb1be046cd53049f1462ec0ba57c6f2cc354b72a615e9d912aa82dcd09490fe1493542dc2dd4d3cc9b8e345c890d50ea5893d3c42c655ce10e11b65344f8e914d0b65b8bb1e47883543c8bb2dc7884505b0fe3dc708af0af5343e4409632ccab8778f128c2dcbb2255d48c2424dc91848c3785b276c69a127a0b6a464f86f27aab85985b29a4dc8995b5a43a5592a627656cb70fe6a8eb05b9aa1aa3a92326e0d72dd630b71aaad85343587f35498ad255d171be4497e14926e55c1d5173545d8208870f32465bc2047f1be9e96230402e87545cd50aa2ec895541172266a91227a1be48c9094d2f26a962a3862d571e258c9892129aa986f88102e84f0fe6f841534bc9b6194d3)
(br 68
(br 166
(br 174
(k 7 15 0x918d31d237c48c4c451cd0af63e95f5d45fcc79893421de4dd2313757c564b0ad22d258d4735424645c7498e4845183e975146878c191f0ea35d6916918e3c4f72dc26e56cb71a638c6faa628e34cf907c8d71e27c4654647087b9192d2384db)
(k 8 21 0x9f8db1aa46446c23e878c90feba8d527ed58a393f21e47d7f1753029e8878879b6c38a332a2b21a621e4c57536cbb9474dc0e63dc518d320470435a3543a9b66988c8fa36ad223e46cb4a421aa464878a390f27cb304f9923848c95e06e4f938262c651aad887d32a32440864ad252490aa62fc51c2c6a4aae46c5d89b92f02cc4b18e6a92f5241fc638a36b44bcbda4254c6f99219251c3c45ed5f5d4b28a326e1e2919212c427a7043e90226e66dad2420ea47c6f86f27e4bc3c8aa92f23e37cb2919246b196608f8cad892f0d5246b18c711e1e4bb17eb4828c6b4751f216348c7caca5895e1e237c3c5ad3820e31532b6c3a92705570a486d28e66d754fc37d1b15e0863a4308812fc48c5fa4223667c3f8c71762bcb4aca3e49f1ad292324204b28fe28c909b629215e4fc6a8793a46b88f9f24dc8c85f9461aab48db2dd17))
(br 88
(k 7 19 0x14327e6998124243c989b63326446088c98135490a8e21ea98b18d54ecca83286999d0aaba8d528e9b8608a195f332ba834c5935470ad20a99a66aab21432b6b49952f60d330e1d4b2ad24dcac94937c518e10d31c24646d0a48f33543a8e132a5943688155c524899d52f661cc6975182384368708b48e1594ba88134cac92357c7c92145c418f1)
(br 109
(k 5 11 0x554b48f71aa2d243c791bc8b84f8a30c245c28e4dc3c8d5232aa93d37c2a6aaa1e608d3)
(br 121
(k 6 16 0xc395b182a185a43c8bb3542a8750dab19212a62864f89b9431925b83246a89f50cb79235ec27c1c2c1921525570d31f2355470a38b348c9085f96e3053d)
(br 124
(k 8 17 0x1e46f95313f1a522e3849b8df5953d05f8b71aa1be9b8e1574908b69991d26245f85f92145d630df6344189b86f8e120416e4dc70abac786fac6485875542362dcc08fa1743695306a96e1fc708df194578de30631c3d84f8879663c9b10ca2c22cc5fa3254c519213023a88792115e1b4408650c254c5d9a6165574194308555249794327636254c698ea4fcc092118124228c5b8c70c21546fa6e1f59509ea7e5dc988555171beb184fd171be34d5b25e22e28d430518c72dd530878d51175ecc0aba21ed885b0da1845186551d75)
(br 139
(k 8 19 0x1d2978bf0e325e5186097637c5749e91b13d21c574c09190da6c4a49231d46389789baba4f491ad22d21c655c8dada44cb1a8e0c923e56c1a657cc95548727a48cbb3544f48c92323613d34c8718e057232ab92319231c518ea7085249f8b192351ca19373547b0d30ca3a4b488125e3242a95e13128e6f8f11760e32a65a4608df1745506f9924dc7885b4a997b26e64aba5949e86d2463a4639aa3845789b8e90da26eaa93d2fc48c5f8c706f384908ea4f85f83a41845dac646d5527a464c70e15a44fc989ae27a3849b94628e4dc9193d484b7)
(br 174
(k 8 21 0x2ec578e327c3d8b72c205b1be2e8aa1d4749230918471ee21d4927e1b4a987f0b60da3bc2e96123e5bc1e232c60a7a2be9f87f27c5b8de37c3bc7185b0fe1ec7b82ee5f95b1c64f8b71bc6fa6e16e1c637c9e87f2c6a98af8da48c38c6fadaaa832c7187d18e37c9f03ea7e31cb09372265dca996e33a4f55509fada554638e322637c9bab6b48d31231d23242d8e32ecd506f1be54cb282bc6f1be54d55069949106919aa70837c5f8ba7d43a89186d2ca564648470b616e324bb0d70da2dd550fe2d261ca99c62a6154df1062fcd521e21e70867c3d8e95ec5b86f17e1d430427cc393f16e6482a9be20c5f9aacaa761492be6f8379aa48c6586104f4ef3540fe35d551c2184c91be5990f10f2c63dc1923a8d71d2134790c21c21d47b8fa5b8a30c92aa664878751d62dc7b8a31be0b313e648f71be60a6e0719135a49e9aa0621d4279be184d30b09753264ecdf0ea384af05b8a32a65a4e146547)
(k 7 20 0xac9751470ea524ba87f1bcb317b2366995318e2fcd521e1750afa8e46c379492ea598c73540b628e4c49d95b23246c65304638753242921fcd534c1e48d88d9aa31815f51c653248d90e43c5f84c4c954c5183d8a315555))))))))
(br 88
(br 166
(br 139
(k 8 18 0x1492ca5e4d3034c78ac65ec3c5575d5190d52ea1f29f96f0d551cab8658d711f34d531431aa5945b4d32feb1ad21531e256d651920caba878aaec883e95936a2042c8f927e9b8378d327e0b71bd530d52c68c93707936216e465532c6b48698f31b6abb0e2921af194ab83fb1a38cb6991324788b713d0da164c8aea32c2dc909495947c8ab8286b2921204278cb2f60d86597b2c6a998b14336c8f85ed75104d357c37c3f819c2c9430fa35436ada47d692421a6c3850cd30b22d2484df2bc1f2354b28d35a4791e212f2de61d6927ea991b2ac16e3e8525634449e8a32d20a335c699373c523)
(k 8 18 0x368eb2924446490f01e5192be6346990f5d46a8525752ca4fc87ac60d55255736c57c3249b97f2da64575232a38878d310f1a66d88797957cb690227e58c51cd709fada4dd7931647c2f2b687d27a3a94304f4d31922c63e4368ea6daca1ad0de34c6d3556916923e23e46cb4aca5f5210c922243c26250cc932210f096408a30b25f43e8ea0b256ca49193554721c2421f250d750eb286b298731e47d6914743c336759651aa1b45d46a98b0daaf8b4a8e9f85d4c193f28e3544b27a8d9562422f66c4b69651023aaba87f3245d4c09b927a8785d46a93f27d370811a643d690c930246c9896d13723e1b5692ad53))
(k 8 18 0x1b687843cb6a8eba8d513b28e1a651d5b13e565370c79b621eba8d51a6c386d84dcc093b242a39aa14327e6daea1bb2da35547276c786aab2b48b48c12922b25247f30e34c3326d91118b33269aca1435b488aea4855f1371211b95d50f54c57c57cc59314fc8787917b32a485472362be6ecc39191d648543057d652c2b4a7611b355590651aa4848d93154cab0c69a61750f267c4092357ca386a96e3e275448cd55b428e8c9812ca2055b0c1565692360da20451c378810dab480fe524d51e4708750da5651955c908f29d52ca1215b4ba9232f6af890aa6222ac9568b8f1))
(br 34
(k 4 7 0x9b95712326e11e6d93f5a45d887)
(br 151
(k 4 12 0xb190e0fc989690aaaa97b1f23a46d8b7)
(k 8 18 0x1562dc7785b8ef092bd88d93f0ee23c6d0bb15928e4446d21c13b1e6ae91921d570ab0c6222368db0438b7574bb09ab482ac7793d38caf8b748445c6b8b71b63cc918f11de55c6f031956464368a490e2429e82bc908de4ec31ebd9560b32ad471472466d87790e1ae21c246b695613c5d827a76af8578ab10e9b8438288f21bd695746b05247186551cc9020cb73bcc388f0f11c61445b8db1563782acb317629220c5596e1569d91157c145693541926aaca1690ab3c4d54fc2dcab88f1ee38c1766488321c6d8184652ad372320ab2ee5949b9c63a479a2e2b824619457554b28d50e316e23c749563c4444a30479562dc74a2e1aa0946d9bea983555d2321744eca1921246464b18308b714632855554be857415c6527e3a4ab04f1ee484b357c0b71e6329564653701bc2b84348c6faba0795748b94705bb723285555431e54c9f9432ad655a405b144919561bc3c90e43cf9)))))))))))
(br 83
(br 92
(k 7 16 0x2862dc7485b85909f98f3125c4589b62dd6934c5a48c9562fca98ae91916248c792fa21e5f4a18ea9112ba9887d26e4643e4b72463bc694eb1941943ac5896e161242328e90f29197d2d22223a49088a3bc5ac8b97d50d65)
(br 72
(br 170
(br 58
(k 7 16 0x344bb96123e2925dcf10c31d25849d88b23e36c7588d8c1246bb96e0db5a4c78c116e3ac2dd191e2a182dcd12423c47f0e30db1c6b48f10a38de584748b4890a7a368630ee43cc30c347cd306f2ee34c4bc99a424ecef1950fa06a0f42e8b36244584dcd318f58c4cc9793b61c1e88b344e106d8a3a924f499a322dc19c3c9e231cb09171c648c36c9d8c7ac622ce107927661c7088b2367788b8df1563c471865a2636c1c2b0a7a4dc8f94934d5d)
(br 95
(k 5 12 0x9799e16d3126b4b716d31630cef1d61fc6934a2ac6f8f9)
(br 97
(k 6 13 0x19c7b83e4169c229a2bac60f90b22b84934c3686893309229a0d47591b1a428b1a1f2ae870965232cc8c10438d27785b4d696e34ca39910ef624f1)
(k 8 21 0x2ba242918d243c6f8f911f33261c5b49898f25e4ecf7091ad23166b4b1a864f4979372924ec999c248421ea49213ac1d66daba30463c8d92121e15c979de19e7896e31a266c49611210f70f21e9491692663048d92115c5d0a69f25846085d1440e13e468ad2664c49211829789b94924651c584f70f2624608eb236348348f90691445b93b1d66947081a4d13321447cb121c23e53322c3ac71aba5582e8a310f05bc3fad243ce134c9987919931e4ec999ee2de8d92f1de3c4b70f93041c637cd31823e4288369ee1822b91b2ac1b658c8db126c4b09231deae83e45d0a628c658c10f92dc0560ba709568f92f1de3c48b07c9b63bc7897704f1c236d6b25e43c9d8ae84bc8f8df22c318ba3e4c133c870e11331f21bd4318246cae84cc7c8491be46cab2ae61c6082d06f2dd190bb18237d0f26e36255d231de3c49f))))
(k 8 18 0x16e4c4f11be3e4758989e527e47cb69b61532d64fcd317e5b4ab0c31d64fd0f04dc8fad2584c6bca23e27e47c9796eda96b2da524e12222da3c52316936a5b446ca996f27e5a4689e22d25ec8d956a1826e6d9a611f1943e96d21e5b9110db2d29186d4788ca1f4a49112daa18ea1160c14dc879592225858b2621b634c3faba1c208727e698e12c2d793163c5f87cada222918618bf1a6384989de50c484699431867885b8888f918636cb48b1166698ab95d072788ae9de2ba709431d53d))
(br 158
(br 34
(k 6 13 0x558d31063c4a18879112464dc418f11fc1f21de788eb21e478df26e11e8c94319634c651170fe3e4709371b6332ac9110db48d65)
(br 88
(k 8 24 0x43c43cbeac64dcc58df15650c43cd31e224643c6f8919564dc778d31e23f81b6c586d1c6b18aba621f23bcd18e32e243c36a321e2a188c943156708a18d321e4c54d0c5957286ca9d61de5343a8ab26e1fc6d8df2fa3843acbe9371be36c559191c2478d352465054ca6a1e6193f24212f21e484a99e24ec3e8c327e5b9170fe444719371f237c6d86f90f1de1de37c8b85927e4dc8790e2621648b34c70843c918ca5589d8cf2462dc8b8df0fe3e46d8ab15929a698e15a43362acb7ad23c48887d50d65)
(k 8 25 0x50c789211a47c88c8b71542dc30c5b8c60ab144871063e4752c210f2861c28c8f72d23a8304ab92f43c8b8f9286385650e10da6641a1312ae969384748c72423a9650e150d550ba8e1524b492122ea68df17518eca83a88b1d243c46c5790f1de2ecc334c0f6ae8b71a62ec878eb0eb1a68c8df4dc23246cc316e1ec7c90f2762ec554b296932c6f830c6f054d6f1d50f3ac4645d8d34dc8704ecb2858ca98b71ec4593b2ca5a475574a48eb384830eb0fe4646f8ef2fc1947791911b1a644c34c518774dc4c5231551b4638d18ef51c753c43c48c8df1653841a43791b0f643c5f850d633c46533c1d47b9591de1fc5b86f2863a43bc8c8753ac5549d9c24f83f8c70da0151fc2b87508f0a22dcc317637cd3058c63a324c5752c20aa1fc3a89f2ca4bc6faaa23248cc3a9a4dc8336c89)))
(br 170
(br 68
(br 95
(k 5 13 0x117344698bb0b61fc7589f1921746f8f90998eb1463a43ad210da618f919237c75)
(br 103
(k 7 17 0xb643cb28578c31c2a69430ba4845183e87086e0f65947314614946c5187325e50cc10e10f2618c62864f8a496509f46c979ad1b428627ca387b37c7096112158cdb1f221e4bc3c8e11b628c6096e0b728e2bc8c9e248c7c8db22c1828c8b70da3e4aea760692c65ac3d97507b0a2788df1c2a195d08d8f63841ec618e10d26656f1b6a383c5212c65d43697132a9785788316e2ba62cf11b648c8b0e12ba2dc6d9234ec55)
(br 69
(k 6 17 0x7f27620c8f848ca99a636c3293b58c9b8a32420e628cf91d64bcb714d27648c5d8c126e3a4718df24216c9f1610b63664ec74a463d8f1)
(br 105
(k 7 14 0x1be47cc91c23e45b87083315553061aae2de4846f90f54c91a921c2a188b86556f23eab96316f54c55ca19be6d821c3a8c9654a9b1e2d21947182a94d0d223ca98df36d3704787f2d62bcb7b2a30c1862bd955ec6f85dd495346d8788236ca94d35a649be1be6d85a4e124238c691f23285d55331e32cca8cf97515e30db11d547)
(br 109
(k 7 17 0xc62a64eca3a322dc518a384eccf9992eaa199248c68ad23840ca5943a94d14d29215c51995236cd8c332557030c2d8c70da37a322d21fcc91be4bd631492765842762e9613248c89d8e10ea44d471472c262c9d86aae8b193b0de28c0c630c70a9229a5252f27664b0e16e332384c94dc664b18630fe90827c378e132427c378755249193116e51c16e534792926c4caa3e2c64852f1461fc4bd3b0194b49c264a6e3ac83)
(br 65
(k 6 17 0xaf5ec9d8e30bd95e15c4392f27638c550de37c328f6063af647d230de35a1ed471c64bc3f871a766480e1534b29950fe3c4c91541fc9d8ca3049f1192ec7585d91f0fe46cb7)
(br 145
(k 6 13 0x32c6194d3623441e4551b11d4b486487b9775fcca8a32d21771e4c48aaae85a468af62b26547c9632ee51ccb2bc1692a6998d1332534cb26ec582bc519869d82eab798f0f243c5527646ce9)
(br 79
(k 7 20 0xc316d22e54cbf99f1860fe5b8bb1d6ba87c8c961c6085b87f4c48d8c38c38f7182b981dcbfa322d61bc7f55c1966188724246d5307516e65ca985d43d4900791d4a69873626657543cb49c2484748f14bc38a1759918237ca691b0c92361ec6f8e3194304758eaa38328551760ca2dc5d8e91be64a860eb1c61747c8ca1d4ae87f16e9d84ec5dc6fa86484328c11862dc749923c537)
(k 8 19 0xe4564a683a9691bc4bc58c1bca69c5332594c310eb58a9b160de564b1af63ac2ea1e7081941d6379210ee28c7530c4cc8f93129a4bc1e4519990650f2574cb1d6708e943c3047b9870f245cae83dce14cc5da3246c45d430cb3e4b700c61e5f733270ce1182618b30fe37c2c21dc598af30c718df1828ca7614d16e664578a338474846c6922e7894323238c6fa8e2361530ae2a8630de46ce90c33844bcbd9772c651c17638d2f0c625e51c7f2362d8b70de3d8618e915e2bac7a7613b28e46c4ecbab5e31c7b37cc90618c703f9772ca1bd3b324e115d0a990f3ac3acbb07521e325632766196e3e537)))))))))
(k 6 16 0xbb93b1d4478bb09794321e438691561b4cf12123250c3188d86b1667b89093b594788b29862ec558909330ea1952332445820c9d8b3236484878a321c4788b2dc2dc2ca23c6f1d4368ab28e758f9))
(br 68
(br 178
(k 8 21 0xdf324978f90f145c242698ef27e28c4bd0f26e3e4b709f9213244591b1d23c48b8f90ea2dc7793e2ba48422c3782723635a524978b623c6533c4bc3845b8c95d46985b8a9992b191b30c4dc674c68752865ccc091f2da484d336c4dc7792f1161161549799e23e2ec8d88b26e4f88d8e933a1f4b693f21e3e47096e36d870d69e23e423e98a1e36c5d53731a15490b2206d1a2a186d8cf34c618789212dc77ad20ea0ca1554926e3a4778db48c4c47c91f0e91165a47c8ea37cbf)
(k 8 25 0x384c922ea495d055c879921bc57947524d688b33c2d633ca9a921c23194710f35a574671961b4c308c98d362a486d2ba2c4db0708c90fe654c69b11ee36d492326e4b726e5a416b346d29b9524308878bb5fcd89732d28f8d13160db19e184709a5524bf89b8e11e2c59696d43bcd88e12b20df1b62c49b8e1524aeb4a14617f524aeb02788618b134c30a621c247c6db221ad2ba2ec492661fc5185b1a643c524ae9861b4689690385b562d373224786985b11636c6f98b17e7c83625898d2a6a49911a62ee45ca98f935a8c9691a2187146a48d13c46d53750c18e4c42d91b16e54cbb9de2621f459981574d692f13115725e51c78898ad63d98645c748f909795322ea489f1f2a18d11171e22dc478e923e30cd3036a322f6699232ae31c5b9b65a475))
(k 8 23 0x37c778e35b47586d9594643ad370ef13e07d1ec8d8cb1d65e48711e36c5586d97f48cc493708f19665487a320df2fe54d192468f84797310e4cc9b8fe96d2fec09312f270a920db1b4c59f234c464b6864b020df3248b9371c63dc708db1d61de5b5952a6a48f91a65a54307c8ef1ee438db3445b4146648398c923632c7b8ab0c66198922ea48f90c936c464648f13161f5690788ef2363dc418db192a496e0db1562dd693441d65b8df1ee9b89b8b71e254c758f92da5a477a8616b3bd2306d1a212422e38c8c8d15b48b23e69830c8b92330246c6d8c91f4551d4384a48790ba4446981bc3987f21e444698ca5596d1e20873bc6d8a493f0e32362ac6f90e10651a862d269992484484524909e23248d8f71de22c7c8d31b6344b713748d65))))))
(br 81
(br 92
(k 5 12 0x2323bca18bf0b71de3e48caba11b0aa36c4ec6d9232d244463aba5b8df2863bd65)
(br 72
(k 8 22 0x9092f2d23ac678d72860cf18678a364fc8784dc8b8ab0ee4bcb494327e47c918b32da458312361f4878ea5b81125f8f324636c678d722c8788ba7e3c48d8b10bf0d71e2ae9172363a8484bd94921e305a50ca5a4ae8df3bca1a7a38420c558eb1b6344b686bb4a1066941f244d890f15b4bf2462ac6d8eb22c187575891f28d86193343c1e238c48c8b1a42dc558eb19623c5d06711633c7190e1ae3e46d8b727c6fa320d262cb08b086930cef0e91e233c3e5331c637c77a861873e438cb09131d635c598bf5747885848b0fa2cc8d8db2dc38c59a8630e4bcb08c72ee778e11d555)
(br 158
(k 7 17 0x749371571d44bc32c5da1eb29553bc43ca995b2424dc7491b0aa5b8e1046444aea879be1611e62dc750d216e246caaaa594346204418db2c2ca8ef1193563a8194638752dc6daca0832465baaa2aa18474965384895748b88c83f962384ab02262c86715e46c798f930c3f88f2c20c32dc654ef5d4aa8df09f07492322c8b85f0ae5b9191be3e475224bf)
(br 170
(k 8 23 0xf325e32c788eb1de23c1563a9161861845d8f31e21d6558cb21c7187194911e43c5599e1c61c61d4ab1e23bd4302ba4cc8b91b5cc872422e6464618b71692326348b25e4cd4d0d725e4cd8f11916e584a693343c651472363cc978db0f315e998eb186649231752ba19c909f209893361c3a88b82f87f13e45c6506a1d4c921e5b9d219236c4585d0ea1fcdf1331be30c7c88b16c15e5dc688ca31c5983ac2787f22e0b28aa578750febd89f3a4c921e3e46da6e1b62d21653314d30cb28df2c22d25746f8af1d4e11472a64ec3d92f1c60c2194af1822da36cba9230ca534609a22464bc8b0c115e344f31e20fe4bc3a4719191944bc5332438ccf0af1161666787f2a636cdf20c1a23ac3e45b4899370963e4c32423ac8b2363ccb71be13e3c47c92308f91646cb71d4bf07525e13e1d4978e91b6648599be19256cc78df4cc7c8d150c89)
(k 8 22 0x1171e203696d5a4ac8b72368c9a232c4dc8d85538c3443d86d1e633cef11930235c6496d1063c47c8ef50c43cab8eb35a1c62cd890aa08332ab4ada0c31d6a4a320df26e4786316e4cc3f8b319220d7b1561de36d2308c9de45ccb1f23a8e1043c9b9232da619de2dc8b88b156192a18831a2385650c316e3bcc88e90c8a8e4bc44c318b7524798d70ef322174978f328e988918574592042e8f322cf11331e22c46f9060c31ae3ccb73446c42dc4586313e4bc799e2262d29910c316e47c6b9170fe33d691f237cbf05baba5242dc7895d6b42d8c31813a4c90464bb15e718e90e94cc688ef1f2a1820c458db2dca186f8491de3e5190fa0e930c6497b2863ccf10df1163a47c97e5a4751c202a9232b6618f33bc6486d55d1f23cc5d8d71b646c6e46d8e91d49f90f0aa20c6496e5a4a188f93f2863e4589371b6688619c20b72263e497b4a4fc7d59489)))))
(br 85
(br 69
(br 170
(k 8 20 0x4643496516e2cc7196113b48c798b789e947262534b388130e585692361d206aadab48fe4647597e28657c8c8fa0c691b1f2479b630c30c1cc2393b18648c2e9615a4788b71d4d101bc8f95923cd1332354e113b1312263ac3a96e27c8c83ac3f9191744f91e1f4a38a393126e7188f9a648c4ece15741231ee5f87d048c7b8fe1849097e1f4b707f50cd51f2464688c31d616e70a661c62fc758e91c24cc3a434aba15d05d2dc1f97e38ca19aa4187c8e928634c5b9612cc91)
(br 166
(k 7 18 0x2d648c6d875874a6e2ec919691a23dc678db2dc318e316927e698619133844849f9372e61f427aaf95d27e5aca1b4a1d6b48e30b68ca688689e23a8ae8c30d898d1d2484ae8ca19124617c90ae63f97e50c7188984fc6f28e7192334cd523205987f1ecd8a3234c999231e22d23c43caca06d464699332420595b4908d32264ccb3354b1)
(k 8 21 0x18b5a4af9a66345a4719732be27c910fab6848c915242cc5b459a463c5470e328e3cc5b8c14cc1d20b74cd8b1861f491ada44d531471ee34a67448873cc683cb025c9a62dd594dc2e44fcb398d0f11d248abe1690ea5f81646952330e7b98d2e45996e3053b12338415f3363c95308a11e2cc9134c244b71c2464c683c4634c8ab2488b30c1262ba9651c29f8368b31d23851b15d32248c368db1e65f42286955d0ea384b08f124481075236588698b70c6aba4fcb69672862e244d470793cc2266993738c3e4918b70de3c4798c32cc708cc8e12c4d5113316ba8810c493f1c2ae8b12eab0ad22865a42c4af96d0caba8e13ac38c74967075b0e604ae8ea5a47885987d2863c4d5484089aea5746a959242af91931a1aa464911fc16f0f167d652324884dc599aab498d2423acb72fd3d)))
(br 71
(br 170
(k 8 22 0x1ee48c3dd491d5191532361a45b8f92caa18cc8b30354acb322b98f31a1669d94323e6f82b23e5692421f23a9a64ecd102cc719431d6b48b71d46a86d8d2608f712f2f634c6f868a6e4c462498aa644ca193b61c23e6f97e018d693843a9211e24ec748b315c5f98611916e304c39435a51707596e1f28c9611861d6c386a8f950d330f917e3a43e45b8db1663a94346c73c2dc748c36341bcc69aa1a238c4c5cf2763a8758d547c2f64ec6f31ab083c47527c918379491d270aba488f3)
(br 166
(k 7 14 0x2423cc8b92318657445c6196d1be5f8e30d32da574919a20d110244cd30f246d4306053f6943c868ad244c4f4f10d31be6a48da8630c750c309f2fc3682b2699be45ce303e8632dc719434cc3843848f8795655d3548c82b2328fe48c598e31e205d29243c7c87d0feba91b1228c88c8f108a1fc7095e1d61f43f8e11e4b1)
(k 8 20 0x27caf86198b5648985f8f116e9d85ba6613e5947991f32e61d532464885b4af91323e4fda51e65c83e86f9132e43783f8bf16e219330b70da34d8d09f8d35b45b86558479ad21d236c7b8f34dc1bc63d3f2762ca5b4d289f3a4a49c21aa1d2b296107931a10f2d24dd652448c848953232a1876c9b8f72b24ecc69530f21b4b91fcdf0584d52445c98d0e31472be36cb58650fe6f85b87d1bc1aa36c48d8f0ca2fcb593f102115a359569232ae86d8e922638c608918df26e2bc6a9132d236c71943594baa2e0f11aa489e60909226986d17e6181811655d354718b332a48c8c9c207f07a18c4894937c799211e23845d4488ba98137a48c7f24250c798f11d4524ca89121e328c32c53d)))
(br 72
(br 140
(k 6 15 0x1532d232c5d0cb236c49b12c20517554d31a27c32c8d95d30c32c8d8f71a421ca686923637c678f720c1e4b0a6631e524788524999f24ecac91b1e230c5b8eb3445987597e38c75)
(br 161
(k 6 14 0x1f459869879166b491b5949e81b4d50ea38490834c7c91b2ca6d8b71c22423ac7187f16e3c475344748b35540b7305554cc484b9)
(br 170
(k 8 22 0x1210b71c23e49782a66f9175a4908f15bc384354c789f51cafaf630ccb0b781595a4e11861d4718d63c54726e699a219638c6a8b73042625248b9212d657cdf1a22dc758c12fc6646f8e31a630c7086d3dc38469b0e0f11ee5ba362f62dc918c31821310b2a992328e6589d89d9be5dc788c3344758354d338c1470c627c3f96b38ca48c71f46f9c2ae83847887a0359aa3f97e3ac7185bb1e61c35a2dc4f86d354718631c27b8c11a29981e47b8fe30ce919903e49e93b29a61ce15a4908ce304748f723616eae93318711f28e61d5d0f23048d844cbd8de184f71332be4dca38e137c369aa4186f8b72b230cb3)
(br 178
(k 7 19 0x16b11b2dc618f11c212f17e47d6924246c788c353436c758f11d20e91e21343a8db1e4b70cb38460aba27636c26e06a8ca2c8751968bb3e6cc9d8eb2dc708df4fc5b40faae9c23c4e313f24654cc593d09f8812463cc650b23593134c1b627c9fa6e59c8f86f82ba8b8ca1d4b096e5b448d2108a57d3d2e45b45b85b8fa1843595f06b5346196613f2265b4652463c4d1)
(k 8 20 0xbf23643c7885b88b9f2b48c31a62e41c68b8c32c29087885c87d33a2fd6907996731227c7f1b62dc3a4798b72e547147246305330699722dda509e97f1b6af869ace4cc47c338c130e48cbf1bea4861c6986d3c432c2dcbf694af85fad227c6f81b44f91f0fa788db1e634c6fab29f85ba76030a7e27a59c3086b48c8d8fa7084385d2e60fe658384bd8fa37cac8c786f4cd0f27671836c9197b34c4f83f947385375741647c8bd9231ee1ee63abe2dc4f86d07ca6630c7b91b24245c1fc3a91f236ae8a495d0e15ac8ba7e6581c29faba5249099138c69a9a2422dc48c708c70c6276b497330e13b664919492e637c48d331e46091b0f31c637c238634fc30e3c8c127e9b8b59230c251c5b9e2ae83f86d8634fc5247c9ee37c71a9a1b483)))))
(k 7 18 0x34a1f29182b9975a4b98919770b247d530b49c321e5dd6d26e54cb998d13b26e6f9171374fc8fabe5c837c9093f1e65d4759662465f4b29170c69aa5955f2425c8718c11724fc8d959159182c59530598eb4fc9b875aa6baa323842e4598c122e5d49f91b50c61a7a2be3e43e4c582cc6d354b2859a8616622ad246c1e61d4b31c69f8812422923e4908732364183a83f8c90c66aa66a6955))))
(br 87
(br 79
(br 145
(k 7 16 0x8b98f23255435cbda922aa9986bcc58c12aa1bc78aba30c3257f11961c598ae9192aac7a760ae9726aa6e046c8f9aa3dc8c9172e55d1865545548911722c1ee22c8b9722259509b88b2e4aaa66a388c85b4988d74cc8b91928e6597b0799693bc464d70f3106bd843cef1d4b29552254d)
(k 8 22 0x56cb98df1762d627e584cb0b34ec678bb0b083da76779774cc8fa1e30457451d752ca112618418c322c51c9d8de37cc391725e1752ba8c90f3063cc5ba7e50d3d0b71c63bc13f28e6b8da31d1921e2223e5331922d2574978b58e31e65753f2661c63a4ae93d19e8787c8df28638c798ea19230c718831be22e38c6f95d1943a8ef286b2912a681be1ec65837aba4848da8e1be38cc78c70c798716eb591728e1ec6f192998b98cb1c63849992f22c1c2719870e319630cf1192ad8618c91e23045ba760e122e37cc916e485430c916e3c433c718cb2363283d8b72765a4751f2418a3835a30ccb385330cb56c7c8b7276878979e616e3cc6190f1c274912aa85349ea8e45c1172254d27a3d82ee619332b2654ef27a1fc8c9431662e4719172ec2664f4598b922e5db1613d51c9790622c4f42254d1c623261ab62ba9d83a4648f116e22c8955537))
(br 95
(k 3 5 0x471a63cc918d5)
(br 170
(k 6 20 0x30c6f88c9c63bc13b1646383289e9630ca654d3266748b323248cc31c6051cd126e31cc59866b46f91931e1e43d9235d404929a699a238c63ab645c459c20b73c4699333cc89)
(k 8 20 0x19f2f63a96926e47c7987d0734b58f67787d23e878bb1a63c9723842429185d9472364bd750f3594618df1a61d21f46f83a48c98637c7caea4485b865112594708810451fc368918ef4843d8919191aa618df22c0924846396e34c3a4908d51a6618df61c1663bcb48df1c25d46a9869b81ec5d93b1aa778f943c18e0e92257530c229111aa2e41a65c98d18e19478965112b489d8618c71f2ad85d4698d530cc48f921ccd98f4dc799191c2ae8384bda463a5174f4384bd8f32d60d25747f0921c21247990e0f32043c8da4cc8792f043c3c9de37c6991f1e65a4c31d416e34cb59e216e8b8f30ef2b64dc8b9630f21e23cc458792dd2309e96e3848f84dc656443e99d5a5650f322e1f230d191172661144f4b49de9186186187d1147c8e143c306a48811e29b8d12c54d))))
(br 69
(br 50
(br 112
(k 2 2 0xb4891)
(br 161
(k 3 5 0xb91c62ec99891)
(br 95
(k 8 18 0x2664885a49fada5e4f71f23a4b09490f70b23048d84bc9d95f23656cd50f12e6c7869224408f90eb3a555091875ad246d5b09124630cf713b3a49fa7a0913a5370a48f71f246cb295506123eb68eb0aa9e24dc9195f56c915342da224f1172584608e923e3ad2115f27a4bc1cf1ee9d9211214cc4849195f236ac973245550186b693b2b65655524444a9218730c2aa5855d4ed3707493d4ec31e48491554be861a922b25f4c39334dd57030c915549ba6219e584b685d2622dca4921534ef)
(k 8 19 0xe31de63c27a3a8690b6184184378430ea55451ca991b2d2898f31864f4cb2dc1330dec78ae9652daa68b298f29a46d550d55242b654cb5a9a5249faea3ac5343f8659863cd3d08ba9a3a49ea425b85b2244cc779820bb1821d6c785d8ef534368e30f11b62d8df22411b32c9d96e2ec778e32451914d0be21c7987f0a68732425b9de0c1242778e956428e77a6213322457c4496e3a4aba769183bca69791f23dc798df2324885b85849e8e92ca4eca393130c799de37c891b638d3718b0e94f4b906a9192be48c9b96e2e44f47d102112778799312324dc7792353483))))
(br 95
(k 8 19 0x5a45a54d23e5b8f90b091f0723dc918e90ce61aaa3a8268b90488c10d61612b65e53b29236aba2daa69de2dc2924dcc39e248c3c81ad3b2924484ccad9491ae4485b2dc5d13727656c2d92129224657c789493dc4dcab9de2322424643c4909de44a9a0f10b26bcb69231de464b08f75745741024498645c8897d55c2dd3f0b89193548bad21e24dc8d8ef3163ad214f47c8ea09a2dc748664a48d618431a5ccb093730eae9212921bc6d16e4882046baba5d4b484ed5d2ea23263de53c411cf923e1d23e4ab8b205b242449d61ee3e4918484b49e247c7b97f31e3a4b718c755549f)
(br 79
(br 155
(k 6 14 0x6a9432ec1be0c30be1a4891629e8f33bcc106f2864c49d8e927e4843f850d872423a49f91e36cb70db2e416ea685b8e94f46f9061d237c6d9430aa38d55)
(br 145
(k 7 14 0x1491d26a86a9751823a5592620fa2c54714d2b24653303045894729a478534c30be449de3a47907791223c229211d21d25b9570c311e1ad8b0be378244589de15d16e2c4d51d244a7628e0fe7b9571e64f4438e92e43bcaa8cb1d205c987574589aa4ccaa8e94ec83)
(k 8 19 0x2c20b71b61785d1be30c2d8b247c354b102d91230caea9a1af0bc6a85d0fe5340d50da9e8ea4ecc11c60db3ac6a93b266588de1626047099f16e534534d52660eb16e38c89554554bca76154830ef1962d25b8e30fa48829ab58812424488b8f31d633c38d3d2c41d43f8551d64cc535212aa5b84cc0de61caa95327a4ed5d63cd522e13354c9f96d24246c45caf9212aa5d55b0d5242a3a9a6b861cb708a2c4a681629d94d236778d727e38c678c59d65d55f04855f2665b8cf1c65d54704f46a912c38bb08a2c4ba8b686d122594aa97553467ab616c8f1491de4f45b8278e916e2aa999491e63a8b108a608162449aa1143e85520cf1)))
(k 7 16 0xe31231e63849b8751865943545b8e12ca3c47f1193ac790751d6379210d509e4183845d9aa3ac61aae044d6548444c7f2c67883a8f70c32626cc8d98b3bd230e34cc3cc8c8833ac48c6a9951023e49096555c246ab83ac7b2ae77a6e1b630c919a2a683849192f2ca16e0e929270aaa3e4d31d4182444d31e23621054d1721f43129099111345c6f8e1079a4245c709332f238c47a9a6a9192c491))))
(br 79
(br 95
(br 153
(k 7 16 0x5b1de0bfb162cc879732b632c9b9de4486b8b311e20c6482d88719677a9a2ec8c86a95d1923dc1d632c418f71e4b71021492425743dcef30c6085322e2ec6b8eb0c248aaa0a495726e0ba1e62d254c431e54d176778b71190da75912ba8b9)
(k 8 23 0x664c3937061a6e37856c0b25845b4ec61c9b9570caa48a49572e6584c3856618cb2248d88308f9371943bccb14921e4dc9d9123dc4196e07b91f1d2329862b632c8d8531d61849f8a49eeb291900b6989612ee57cac891ad61bc6b236778b70c356c4183bc1591b30c7c8f323e4fc8b9962ec8908aa68276ab96921e7792316e22e1193bc5b9691d4789663cc418cb18e2ec23c3a8e924232c2ae5a490986779221aa30e5347b98646c1961d6608f75749091b15b4fcb75941e23dc778b70778b730d5b10609a1945b9962ec54caf9190da3cceb225750d517632c9091b23222a7a13b2620ce43d5d1a155cc392f26e564909863040ac6591b03aa363a4759212443a4798cb45c3044491b08d88930c798eb4ec3ac3dd3b0eb4f55f26e56c65aba20cb702ba758f923655cc31ee3a88b9228caaa1aa32445d3d1de18645c7b96e2ba3083dc3c86d30d3b0e91ae4ec75a7e318b9))
(br 65
(k 8 19 0xcb18e4fc6f8b90bb8cb27eb691326e1ee3243d91b2424dcb71f41fc30a763840ca1d4778e118e4482ccdc98d18e55c7ca325941b656c1d4328d71f256d7518e8c9126f82c8c72c21e4d79372462dc798e90795741961847f2426a9651f53d0b31c20ba43cdf5341aa368750d52caa49211f239a38c3d8c72be1b4919692622ae4fc639232366a9651f24853d2c443c598cb1c62dc9b85b86b1664fc35cc107f182329121be5cc878e30f64dc7d1c20fe1cc6b8f71e63ac3a8f90779431e62dc7087b1e4918f72426a8c385b1ee50c3245ed2326e56ca1aea44a9a4653301fcd50ea3841e62dc3f9af1ee6b8eb1c21e6534788e12ba5b4791c6998654ac8658e15b48d8eb0f68c82ea4cca39775245acc92b632c6da324dc679826f8c722555)
(br 145
(br 153
(k 7 17 0x6587b3bcc38f70d730e654a69220aa1ee3e45b87b1e43797727661c489661661862cc44aaa6081cc3e9772765b8d53cc26e2cc3f9de35c658c71221f430e59a9a464f117630e3bc7b8778bb1eeba96219f26e304ef1e63dcb9)
(br 55
(k 7 15 0x77a363dc7483dd5d23631cc3861c618f72443f8c75349b93b21e484891572423cc2286d9571ee478778e92ae1a49086d8d52aa55c908635748b8f3224c1022ea393729a5a4b58f20fe17426a921b435cb48f316e3a9125981ae8b9e23dc7797727636cb1)
(k 8 21 0x7d2423243d91b1ee5b8bb0648bb23644966af9570c12920f23c4478891925ecad96e2dab083eaee1ac2e4d597b236584b351c3bc5b98f30e1bb2c256ccf90f1ee779869d804ecad8911acc12243e986778db1760f613cab8bb2cd370658db57c798ef0bb32a36c3a96e464354638f30589691f22e47b975354639a51e65945b8f23a490ad60244f10450cab495b574ef1f23a4908609212c22047487d0e92dd650749124c57506532cc30798452366b8e945d3d01f4cb1e60ae986489de0552d23cc89169244b31e41d236c89325550f32aa2cc7b8e90f72f63f9190cb2322aa18b3bc3f9aa22e3a9661830c7574b48610f63c8c921e4843f85db0e5b9120f71de5fc43cbd8ef5d4b2a924c411b2cc5d98b3c5172c54d)))
(br 155
(k 8 18 0xa993f2ea3dcc90599922448781ec358b33242d98f12243c525875dcef05985b30c9f87f18e5b87786396eac8e11b61e24641664499215328645cc88b72babaaee2ea3dcc38910c8aea61c8b9311e2604899623581928b9c63bc998b71ee3a4798778912326197613316e5dc488b122e3ccbb62c3cc2dd5d22e37c5644895730d5b1b6a682444ecb31e62ec6d9823dc9f85991129255c2dc488e956477b0e18f2b6778b12223e46d8e30304b730c589e22e56505c8b3464788b7186ba8ba8b72d21b4328b11b631c718913848ba7a1923848789090f1665b9431e637c6d87b8e31662766ac6f9990ce878db2441de488db30555)
(br 170
(br 153
(k 7 15 0xa68f3067d0f0ea708d71e6ba92132c7b845c3e8c3386658730f661c7b9220c393b3c42d8f91be3847905d121186648f1276654550b49591e4ca8ea0792ea8c8b743c584912cc1923c42dcd518f1d48796632c7983e46f21e484913045d4788911821c63c4609922dc778c31f23ccbb)
(br 96
(k 6 14 0xc91be4ec679171aa2da2daaf9952b206d354ae8c951c9e93b2cc46c6d8bb2dc1926f8b719e2ec6d8f350c9090f0db0c245c1c9960ba66436c3ac6d98f32c778de08f3bc7c889166186464df43c91)
(k 8 20 0x22e5dca4ad613d316ab96927663cf11f2079aae4ed6b1fc1e4b49c219e4ec5849091b3323c49d855c8d9695ac9d8ba1ecc90e12c23e47931e3cc551691d42d246cc92423c4598f3196035a31c4750c8c97b226484c938c7c8f345c6197605d9e20f62ec709923dd692425b830e3dd9538a1ecaf9921e49d870b1e03256d3c471a924f4c593b1c26a851c6b8e31bc750c31928d82795318e45cc38f70aa30c8d8eb0751d68c8639922e667cc391b56c9d96e16e4648b8e91865daba0e3354d594d1d61d431660c978e32cc3ac9796e535750ce1c6c38f91d23850f13b03a90f2bebb8ba9575849d9991132768d8879830c355c1b4ae9472363a8de8c9be31e4eccc9872363dcb487583aad23dd1921e4842dc8b8c32862322dc7585330e3dca188f1de30c748ca5d86190f31e598ac8812be50cbf93d37c91)))
(br 178
(k 8 18 0x15d2ae5b4618b31c219c5ac5249796e292709122c42ccdf0c354c7782dd5b0b72fa36d3d4ec524b481e4cb9932e656c748731665b95f5749da7e0650ba4fc3bd1b2423dcb71660b3236778750ef21e4fc8f95b15d27ea99211171862cc9fa361869d96e27ec79122da5dc898e32c4f10aca926d4a9843c908a187f292484c390f37c7d05515d23ea492f2864fc5a48787b0fe36cdf2254d08a6483286d3165a4ab9531ae5cc8f93f1220c319e3cc589e245d3d286608b9)
(br 186
(br 96
(k 5 14 0x15f3bc6b8b901d63c90f464779be0a3aba43cb89cd16e36c750d25a43698645d3d)
(br 97
(k 6 14 0x21e61cb493318e28e3c47592f1191c24f45b88c9692b22a84d13321e3a8eb1e4b31763a43ac5d8e11b451c4ccb73161662ec16865534c9)
(k 8 20 0x1f25754d0b10b88ef2ba258d71763ac890eb2dc63a7a0fa3ac6d8ac97737c308328ef27a58a921d61d63f8f72363bc4f41685d27e2ae4fc752cc6385ac6d87f37c32d1711723635ca19530d757d3d2c46f06586b1b65845b4df2be47c378f23840ad8f2aea8e9e86445993d37c2baa393d2254d17923e4649e82ed4d16644a924bc0f623c8ca7a1be4f4c59623a427aae85b2dd530384cb1c63ac5caba9fa1e1d6534af8811c666431c5d8e345c0c75ac408751f407935cb71768b8eb08c9172ec870b60b98fe3e87797b17451c8f9733164fd0f2cc893c41b63f83d8db2bea385b85cc7f4fc1deb9a9228eaf91231c464a4846432a926a8574ad8a4a86464b48fa18416816271a2e3bc5b87b1b643c2ed5d07b1b66f85b19489534c916b0c5ada2dcb995b27e0a39a32ee694b95b45b8e12245da1e2b62cc2ec5b8ef32256c890d5030ada1762dc6b85b1c23291264a9a46533)))
(br 166
(k 8 17 0xa19172e6bd8648e15740f15247ca323bc7baae1ee9987bad21e20f11de31c7d22e32cb9af60d892f1e27b8dab4837c239cf22ea4aae16e3cc6f8e11ee9986fa4258846c7b96e4890f089186244286588c348411717659a920ef17636d492c48789155c4847cad21215acad87316e2ec489431c29995d61c232634b4ad64cc489430f121e4cc8b96237cae8878392cc43c788e90999e26b96e0fe36c5646d8df224c90de0da5745b8ae9663846f8f906d2c45b49162d3f)
(br 158
(k 7 14 0xb90c766d810bb08a3e4aea1e3c85b8c71221762447b8b12363e9e248457cae98d1be9f80b6afaba30c9088c83bc393c49794327e5988c8db21e244c10c724237cb11bc31cc08b915f2da8792109108a484c36441b62ec891722c46389fa1e13f2ccf10788db1c69d99f176c792161c3e49095d02d9991823e4638a3a1e3c9be1820b2304b3196484c305b8ef1c261c9793f2cc0d751c6d96b30e4fcdf2c4609431bd690e10b11823795b1c62e517)
(k 8 19 0x8727665ca99990d191f39636d6b29254c79ae6332cd8598b63dc3c4b490f27e3785c8f12a621e2ec4898b2a631c6db321b69f8788e32a64446d8b932c36c2d91f3dc524d59732f643cc593f1bd5f01e48d96656c8907b9531664cc2d972166194c12b60c1225612366489121e61cb982ccc3912245493bc091192af8bc8db43d4730e5cc32c6091b0e62ec8f8c921e36d3f1730b98b91ae32474ada9f98756c0f2598c330e56c638bb08d91357cb993327e2249107791264a920f70b330c2d9330879deb4ada0b64cd492c256d3b2dc5e4749a50a216ce1))))))))))
(br 72
(k 8 22 0x1212ba5a4c31f21be7086109b91b1ee45c3096ea68d10fa1331f263c8c88922e31e6b44388f286699c235c718eb0da11b30c7c8d348422445ce116e1fc30c7c98f22e438e30339232c223c8d91f30cbf0b09c2698d7575551d41b145c5c8c334c9187d2225242221bc6f87f45c6d8cf1de2e46190f0bb1de36c5c8cb48c651063c4226698ef1be43c418b71e2384d508886d292484b791f0e363c6fa2e33c6d90f2464dc788c3106242302d889bb2a22e1e2618b3624b69230b71f47510f1c616e8b8df11721e37c7191e20c0919965b9872863849ba9238c90a666aa9a464b1)
(br 166
(k 8 21 0x618c722e62d8703e8c323654d871cc35c779912f23caea29219c06618c3791b2ae30d170eb186b5b0e66c1aeb28d51172f25f44096555c790fe292999e222236c5b8791e23e42ce56cef1b638c650ef2d24fc7892f5946aa1e21e3bc3f83f877a1eb297d4841e22ed172b636c7590f1be38c22e12c759e243cb30e130c3c46a93f2360b698640aea77abe0f6354b295f2422047c83d90f2ea38c75a664185d87f0c316e1ec8b87f1d4d10811691e68b84f4b496d2b6618d9aca354c587f3bc11b3bc7b8f35ac709661533bc5b8b31763dc524909aa998d148c1315d4c31e63542ca40ab61533823cc8162c5d45d8eb0c355cb31a220d37)
(k 7 16 0x18718e45c66c6b84b30e31c5bb322ec38450ceb18eba8ab8b71c23bc338db0b31b658cc70eb18e30d751bc4ec638778bb2221663e4c58bb5d46d986878355692c618646cb18e11e42ea77a1e4852303c9490c611c91921354758f30eb2ca2cc90986788af877a46246484f132a43c7f11118e2ca6192322e3cccc8f91c22ca1eca38d51651c2354ef22e36c6f0c31945d4b18733c53712318e4845d8db0f638c46419549262ba9651c23e483)))))))))))
(br 112
(br 170
(k 7 22 0x11327a4dc174d3276056c258b744c3398e3e9861de1ac0ae5e4659672be3bc9e9231e42198e38c06327a658de54c9b8a103c8d344caf8ef27a638df27622c5d1a2558558b71ce06f1d41e42e9562dd3d26c24645c4dc9e96731c9d89e99931261942b183e93b16328e4ed3d25c21e1844596e1d44b8cf18637c8709b8971ae0508f25251331c7d10e4f8998d31172c62b622cd31365b93b1ae7484d8a12d658c7194732a35caf)
(br 87
(k 7 19 0xe927e26c79016e50b16605231be58c634b49b52ca624a3a8204d4c31aca11c69b8e91962461c432a674c796948ca098928408a50a6e26e38da11d21e827835cc71e61146f87993b18e1962dc278c76d42d284751569e8504b4b3a1b54d19d07b1164fc8d98d1969e8750e71a62ee4fc79a823a46d21c02d26a918ab4f433c2c9e11361d56d06d27a4397305515620c7188f2f21b5371a23a5590779732d64cca489b1d2ac8d127e505a5)
(br 54
(k 4 9 0x6888786f2b259c919331a6638e3)
(br 79
(k 6 18 0x26a9b8b71964fc0d65ecd28510de9b8d723617333e55cb29612924f4b6a2661c878e90ab074ab654cbd84f61d3715957c8d98e3e8e7)
(br 77
(k 6 11 0x14714723c3186f0b194737cc18fa3a42be504c19230d66393f1d21371a6504c71d22e95605045d1261d4792369e89ba263a4b7)
(k 8 19 0x1d20f42ce6593307956c4491b1866393b1a20ba6349f84dcb9a6a1d51713d2260cf11e1bc2e8d31968995f2cea090f10f2ce998e91634dcc716718e48c0ea31d232fe9e8b39a530e56d4d292226b981d4a697334c6386397759c9dabe0632d228eda9630b45b8c48ea5344f4b18fa2c646d995047481261bca398b0b26fa7a3a47789d8c58ea47a6e141236604b49374f48730ca11370d604b27a16e24c418ef61d3719650461c49b3e59c226a096719c44d1b2466393f09f82c996378e9142133196a98878ce46c698b38b3abe655411a2638bb98d37c458ba5589e94d21e4dc698072114b48aa1d4439a50c72364ed5f2e64dc3d30c3bc358508cb2be48c4dc919992ca3c91b31c9f84dca108333259c7923634c4dcdf1162e9560c71be2e83d0ee18643c9993713c718d71d20c6358d125d59))))))
(br 157
(br 80
(br 87
(k 8 15 0x4fc19e4bcbba923e49a8870a49695649a9e2aa94116218616e61cca89b5c42294904656b1862dd691cd2aab198132a43cc12824d53d12328237aaa90f2b61225c46093324643cc09594d444c5dc798e90e926c898cf5257b074af656c649592c65dd370751221ec558e31061fc21c3d8f32cc6494159c18c3b93526626c0ac5587b09b9d21e53513663467875244b71892b26647886356b18b30ec999917c1fcc798330e304674913323c8b595565c2f63c94932e1e222c3d0fa2cc2296326c31a5a47b986504b74f55d)
(br 75
(k 8 19 0x6f90f2663bc30c489332ae4d861a5e2dc57c3f9192927885e4bd8f74cc9f8f14d4a0821e465a32aab19430afb1a15f31224cf930d691712d256ca38e72466f4cc90f604286c69a3654232c6943352655571e62dc9a82925c49ab1a26a2d25c45b98161c4d30cf12829e83dc7d1be3022449ba6a3bc4d84c88b13530e3e4798db0c226c34863174bf16918243c5c436c488610aec69551362e261c608df12226cada6a3e9861de36c308e30f6bd83b8bf1371a556c499825c87787f59c0ee59c7d0c63bc4f8bf32459c9e8df0d61722e8bf17b15f2c6694c19792925ed591491365ec5d2ce3bcf12cc13f0db10e5a43985f10624d5f1f4618bf13e608f12dd5d)
(br 174
(br 91
(k 7 16 0x2c657d7b17e46cc683b86332a6343d2d22462e84f95526e23c4880dc418913bc3bc3dc719924d4898bcaaaaf8e709b36c3dc9aa7e1c134e39ced9a91de279874dc7d1692aa2445993f1de27e3ea6615f2aa3dc64a9256c1b658cbc97713cc3a6e44c67b4a60941)
(br 189
(k 7 15 0x1370e32ce5c87999534a184719821370b623c779227886d8479590c227cc11e25587f1330f388f0c21cc2d0c61fc1e2488c11d42ea7a5f86187b1c620c3f80f69e91330c5c9590fe2fd351de1be3bc3fa921de58d6733c26e4d9920890ea20c3e86119238c7796706f9694f559304b3)
(br 92
(k 6 11 0x23661c61c8d9cf2c69e95b1de35638cac9634dcb383a9690f63bda506305d26c778438db1267184dc6305d26c779224cc26a489331de5a55b34a59cc1)
(br 89
(k 6 13 0x10f34e33c9187f13d1864cc74a6a3bc5a49b13d27e32a554bf1c62aab4827cd4abe3e4738c09954f55713527ec18ef2ce1c626c55c89a6a3bca48af862c9b30e5e465cd4b1aaba6e2924fda55645543e9674ccc1)
(br 100
(k 4 7 0x2b226e1dcc30695590db174558faaf935)
(br 63
(k 4 9 0x224559be48c3387523658c91)
(br 85
(k 7 14 0x36c218e36349f85924459d691b50b2c090f2ee1be4fcaa8a495504722c358612fc748bb8610f15a4488e921e619de2b239c11619c5d0ef13d664c127e4882263a47b93e18c3b8ef1f4c326e9a82c8c31b64fc7183488f17e4dc9189b93e608489e227a1262242645fb32608e64cc9b)
(k 8 21 0x54c9a89b95f26aac87930e43c8985a55f4f47480d43093e13c4d5592ce43c899690ef0ef4dcdf08f24626a26d5f09b26a4dc57d691126fa7a4882e8b585d4d413c174d2ab26a426e3e93d55cb489b967135675811492f2e685e58d55448abe0ca5a41691e16b0ba4cd352aa7989aa7e26e26e4d9592b659cc19de09f174df01747737c2b8631de7189e8ef39cc10c69372aa6f8308b59896f4b49163cc39cde9411e23dca49552661227793615537c3089b99715326e389490c2c0abe1161e43084cc308f1744913024dd350c69490d673c8b26e3ccbb9550f11493bc9b6544d4af848ad23823cd67564048aaa48d6b4d46349a8489a959c4d9711373ce63d6957d3d2fc21e5a53d2b60c09895acb4a7a3cc7792227a15f4f5231ce44cc115f0d721e5a4778ba5f8764bc9e238c6f80aa10e3e8df30c5fa7a9a8af9de316705695642446f96901224988708e1ecc31f4ef59ccf))))))))
(k 8 20 0xa993f2ae4dc565430acaae78813c389232f63dcc312660c1acb308b33c778438b189337c978ef0f74cc9b0aca5e5fcb18cf1b646cb70c79871beaca6a33e36c9188719e3dcca8b38cf1b63dcca9f23bc9aaae19e13c4d8b70c61f2978b49de48824c6316633c7789b0b392f35e26d3322c25e998cf2ae58c912d21fcf1554a082d26058730ca18605695aca487f32a4d45242293518d37a5a56b24430cb89872aa1196f4b88b75a437a8c8b72aab18910c681f4af9f261ad20bf68cc195558c9b016d8d332a490f6040c3122a497116e554a1b1aca82e434891634a19a932aab81321ac5ec43c3d26e61ab2554c4b1a9a9825053d))))
(br 87
(br 174
(br 91
(k 7 19 0xb089b5553318f1c621c648e71de34aacad24dc43c8887719e21e07622cac8fe1ec1c8750ee33da52aa59c1ce26d135042acacad21775a43a89e25c919220e92f6554419de2f6564ab31a0fa30c971ae48c35c498b912212e718753042c64789b1ae63cb398d2d25ec30c2d3c53d)
(br 189
(k 8 18 0xc689f0e22443dda50618b348c418608e919e3e9e20e31d2aa9231591e24d9560d29590f63e86d63cb392e1364d4aa9a52262ceac9ce3aa2450f0831661ce48cac87526d8702642ec7b9231823e9e2349d503047493e9a9771c6c38778e30e91f58f10644d3706d0f31760c25644d8da20c912fc1223dc3dcf13bc899a22262fc418b68ab2465644186f91e1594d4b69231f4912e43a4c082ceac9110c21d47b8fa2fcc117264826eb09771a2488b90f127a34489b1e3cc304b58632221fc7897e06192279ab232569)
(br 77
(k 7 18 0xb1a7a5dc2ee4fc9ba6a39cbb244a38554d2913244c08f13041871e29e922ca8aa9a51be3a45fa221822fc6f91328e50473ada17e4f489b1a4cc1ac156c793f1be49805f9131e2c7ada3bc932224fd5b11351c48d77245691635641411ceb69131d47193d1d2304b90e90ea444c9)
(br 180
(k 6 16 0x1611c6444ac8fa56cc98f32442462e4479472b215441ace674aa824c8705b4bc9ad69c9f96524cb597e0c7ace51cc9ada4dd591b44dc7d04f9226347998226e324f1048cb597e4887d5dcef)
(k 8 18 0x689222b24fc879411ee1e26948794163c9bb1a0a08e34f47393713e489a5584798559d227a3049b9411d25983a47d5dc2f248d5b12321eb584dc911863dc878b35dc5dcad99f1eec38c399734a19438dc317163c1a436ab6c1863ca39371829eb022d6aca6a2663c43a4d38b597707d48cf10c10fed286b91361c1f46093e38c2263eaaa1c63cc738871de63d4115930e554919a248ada18909e20c605351811de2aa48c7f3123cca087530e168ca2d620cb29a52da2aa1d4bc8e9184ac9351b41e4b58f709e1e2304598ea352184ac8c13023688786d0fe9a9325f83b9a52aa1671ae67c7d304c91a52ce5b4998a088f106282634c4a7a2464f5592263a439c9193d61c2da624ea9deb382fc8995927a605354dc1e922324b9)))))
(k 8 18 0x2860f763c9793659cbb8da794798b38b292307b8c95a4c791b50c5a4bb9de60c4883dc8c90f15639cd11ae38cc796e1924cc5b9363eb1a2e25253d058ad65dc7b8589871ee15913e2c487ad65dd8d5b4ada6a31a584ada7e2921f2184798c32c2b487c80d230cb38da44ccc8fa134f28f35b40614cc5b8f91323e93d635551492fe2aa5fcc09475b53517706d0b726e7b8bf6344c9a2bd826444c4daf6c68286ad95528e5648c8c15a4a488c9710cab322a94958cb68b485b98614958d876345256b03f9495ac5b89b5ed3d26a4fcf1))
(br 75
(br 77
(k 8 18 0x27a324269410b12ec0ae4fc2925e5590ae7787709ea364d45ec57d37192ae8b493516926e3dcc1abaac93f28e6f9821b4ab012c4f27e3245d9820631741e87d504b704f2da55c7989f9690aeac857458ada1a4df04384393f564b4982504f10ea1b4b30c12e416e0df1b63e8b9162b486f8ef09a48d573048b03e8df0be23c3cd571b6608bf0da27a1ee9a81f4bb5548894717e2dc6d9222921b52f30c3044884597f2dc174ab0aa9231352ba48cc384d22416e2e97e608752cc3685f8c109a5c83dc7cb1a3c52f0f12f2604648df2c533)
(k 8 20 0x1354653d0c1a6a5fcb38df1624f459c7d03e9794d4b89721be50cbc87d09f2c6aa92217236cbc8aa3258d0ef07d1b65c53d0aab481ee9a92f635a51a210e564b38b1132504a18555633024fcb4abe09927e5a4369664581ee554890f29988b27a2643e93e3441b43b827e61c9f4d4d294127a264bf156344913c40c235c7b8e34d427e46c4d4bb2fc608df0244ac9829a8750f21fc3e9ae4f8d11351352463cc778798ef2fc1c639c479a51ae3c879ad2ac967244649721a526a7780fa21c689de4d4c116707910e59d592e491192558218154c14d43f82d97259aba0794d43289a9612ce4bc7b8fa4f46884d09989f1552ce6249b97b11e57cd29762fd5d0225333bcf109989f3045f8f1172b48ae8ef25e689225b85f81ae68c799829e8bf4643684f83c8c12e4116788b92fc2e4318ab23c26a6a0fa3cc9782196717e1b403e95d664aaaae4cc990873053508f1328c9e2598608f12dcc3))
(br 77
(br 69
(k 8 23 0xac93d0afaba5fcaa8af9a50eaac89f98726e6c49ea6a12c4f4f7244f10634b4ada3bc798ba30c269190c31b46d8df0890960f16343c8254f4aa9320d6488619331e21b6ac95748cc10aa1f44d4418f314126a4cc369e2588c79352b25e4524a18c7aaa4d49f9222c64c85f8918915549f93526620cab9823023024cc9f95710e1a4bf1ee20c7387ba4604f49b94132a488ba5a44397e20c918f31eec791107393e4d49e8c10c11324dc7babeac8ac85d222b1aba5d84c82d93f2661e23c8df17e609660b49711825253d2f24d49f9e20ae3625a42d0cfa7a4dcbc9132b22fcb48ba27e26eaf97651c3c4c38db3047baba15f2da604c797f169174979e23046d8b117eb1844c9784d0fa4485a4f11821f4911623dd332dc1fc5b92310609a2fc41865304b9)
(br 93
(br 153
(k 6 13 0xb09572b230c3e982b685dc5b2460f1222488992fc0fa798e31d22dc4cb1e28248cb91925ed5d16d123574ac8488e91e21f4acb1e4bd550608b71925ed5d2aa4bc83)
(k 8 21 0x5543e446c9a9713c53d0911715a4ab863d632e2aa93f50418213e21c07a9e97934a5f8832659f061d3d0da4ca462da08f2653524c6a43c47d28239c2443f89f1ce3babe0fa39d6916d1412be5b4bf26a9f820c930f24d4bd89109f1069189a9410e69994d434635cf12aa20d23312312504af97e9e9952645045363c8883dc8f2465ec0f31e47487126e4f9220ab8de8b258cf14f436979265591131825b8304748fa2fcc91411925caba2be0f4244a485b2e22a84f88f1f42ba488da27a57d632d20b496322648abeb685549a93ebf85ec2391e07d6655f02d8c127d7f5649780ee4bc3184f85a524552364896e37a264b88b49820bda6e58cac8991829e817b2c69e9790da1a4f12444c8b92d2554bba46ae8788f908f1d203893e23cb1a7a789221825cada4bc790b7324c3))
(br 153
(k 8 19 0x5a4b685d3c42265646d192244244418df192aa820caa81e4aa97e48b9a0ef2a614c218672245d1beae9821f4604cc9a51921f538267cdf0fe4fca08e91c618264aba31e4fc9a9190ac9824bc6187f33eaa8a992f1922fd876340f1246134649a52fc3f92f1c63a56d5fc0d68da608c90b2b685f8cc91328e27c7197b30464959575692ac2465fc8c98725e3e89f17e246554608f72825a4ae87d34a4896e0336b6ab244c718df5742266f4618790fabf9472b261c97aaa15d13e21c888c92324d4788992fc91aae12318d25e44ada269825982fc5a4c11d2ae8c909a5c855c604648e31beb6982694b1)
(br 97
(k 8 21 0x7504f0b65b86d0fa0af97b2cc1e8b73c4c11be1be6487887892308213427a44cca9552467895909a46489122608609723243e81f4889470a2134ac9130da48c6f98259aae13d2ae11257c6fada6082a6368b70fa788c11be48a3602fcc09230b4f11824884bcc12cc182ae9720910fa324b70da2ba5c86f8bf5fc97adab186f8650f11be46489011b1b4933c4bf0fa07d574b71be4886f9920bf1ee3255d2e569026eac8df192ae911064889aba4f47d17230e4dcaf85733a5fcccab2b49821d22fc3dc5fd8325e65d592224880ceb485f11e2444f86d30474a8e0c90d615c3389f122608df4d4ab)
(k 8 20 0xb1a7a2643e8244abada4dc58cab8554f407c9561772fe61cab1f46d332b68c90704f2ad2558c926a524b1b1aaa84bc438db554604604789350c693e36caaaaec3a7a4c98213526409635c918772aa368411922d26f9821fc3e807f3ea3384987f46c5ecafab24fcdf24437a5b477aaa091554d2b325ec4f42eaca1471b663ccf9871f44c8584d88fa10e6f91271830e71aaa695370bd8fa7884dcf737654cc19772b2147332444f72ca438910489872247189323c9f8358f719928e1c651c9155451d372b26fad260810e4fc38c9bab22247d304c92ac51cac94102fc558f25045d1fc2ac3d96530617e9f96330e448e3182324749720ef27e2fc5d01e48f2ac6493f3045c96e07997716e60c9f8fa37c898bf0da1be4dc7193d5ec19c4f87195922637c7d172b489f88f1de27a5e4b098308a1b48992317e4c8df55c2fc65455caf8ab2263eb3238cbd8c9554c12cd5d)))))
(br 85
(br 97
(k 8 16 0x34a1e21225f8b94d47491b2be05d8430f24c977192304449e23dc7481f4f118208e2e4648e92cd355741223049e9551ee22430e488c10c12cd3557430448a3605f8f71d22e55d09a9aadabd86f8cbaa62b2a38e93063dc5542b2bc8da4f464b3e0df166324df98243ca383dc87b262cd97292b58c599f21eb08172609ee3a487aee05b0e63e8488b91922c891aee1823256128eb3837da30c1634b087b8b934a246b687d1d2bb848a6e43d7b3bc2da489131ee2245f8c90f11ee2c25dc7b8f1091182325672aa182244bb98d21e3e9deae823c5c9bb3bc5f8e097b30eac8b89875ac304b31595b41ee164b09de465474f569)
(br 153
(k 7 19 0x711e20f24fc3f8624719591721f42e47bb023c53530468ada0b922251c918e324417b2ee788df22244cbf17248c7b8e34d464aba1be598344912322c5690bb9231e248839c9122638d35060922345552ec244748bb13f2260bf9e23047387f34a48ada5f8b91ee458224918731ee4bcc10688612463dc5746090f1a24bcbf8c61e4a09222ba5c8ae8bb5a4598ba13405e4b49e25faba1f4d29222e4bf94722cb7)
(br 159
(k 6 13 0x37c634878fa3025755917e9a815cd19de1be2e8b91c60feb08430595a310662d5f2ec2be2ecbf1ce1fcb3b1a3462ec218e31b6584748b08c132e3bc7d2dc1e236c609c331a6456d4d491)
(br 154
(k 6 21 0x2642f2b295524674cc096b22c1fc5c9be1b10ba5c55f2a66f49e891ad65dc3bc6fb06166c385c8b31c644c9903c8db2aa38d9f30e449810ef1be32ec68e35b4695591555ecc114709eb3ab59653021b44c87d3c47b8c9)
(br 174
(k 8 20 0x18f24651cf10bb22433e789a526e62ccbab221ec197b19f22638d872441942ccbc8da1de2e43f9220b90c49995b42fc91abe4dccb9471fc5e45d9891c4bd83bd6719e65ca394146cc39222cb4609e83f923164bf0cf0aab32594ef3047192232444cac8c11925c86648d87793d30478abe5643bd8f03f9225645cb2e32553065cc59ff2442e4c157c87ad613d17e46c91192bd82aa688e3245870ef2ca44c788bb1662e4033c8b3bc3395f2f65949197e38c5c98724459192b3b1a0e928e48c9113708d8cc96530478ace3a48792277878abe325770d58930d6246166194b9304ef192b080b25f8ef1743c8aa8f10931131ee33d771f4479820238390ae2c8430cf2ce38868a8e1fc634aa9062d26345245923c5d0d28932d23c58d3047b91608f11127a5b46086138c688f1244bb039cb68c92464dc7d1166090f584b7)
(k 5 9 0x1de37c16d3058d27abd8b90c68431ee3e489ada28e5645896b4f42dac693d3c569))))))
(br 89
(k 8 17 0x15d27a07e4d4b28ae97f2be31ab193327e2fc9935c44caa858cbf84d1548da7a2c48b1332f24fca48b08a38b94fcabada2f638c7782e2788f31be23cc30e2b1830c5b8795c5692ae0f11542e8df1ce2fd354f41bec69231e62dc2261ac9791b21e1b58d34a1f49e91218d1be1b479ada6949f1323bd550f12f2584d29131231721744188717e7783bc4c9e217e74c89965246ab83e9a55ecb3abe0f2604bb96524627c2fcef5a40c33c45ca7a0f155d592d22fd370ef1ceaa81c479877ace6185d32409e2e8e313e3bcb7574c1)
(br 91
(k 7 19 0x18d1e21344d4244b4a829e8d10302489e236c738f757417e788c11ae3a45d9861ae15d0f2788c124426e5e424c613c5410a493527ec68112654478dab4617e4dcc0a6a0b66b8224bf1dec684dc77b1a555693c4915742aac6969026a54cf12fcac92248c7baba998162789222a9161c6304b49762e89e89a0f222c8791b27e1c4aa9231f49f)
(br 174
(br 79
(k 8 22 0x1131765542a87f0459c524cb59772ae33212c399330ba26e338b59ad22c16b376c39164cc33ab627a6c5554d43629a8c304f04f5871c4779164996b226af8898ef46c5249b819cceb0e6949ba6a29246ccc8f39a73a62e97957d59057d6d3629a9494fc30c43cb917e0369792fd350c61fc990788b93a64dc9186b4cd97e67d552f29a836dad0714f4a49590630fe5958b2aa302e9937226af8e722c2fc3f8b946c2da585352821721dcd59493a6afa7e2da60c9e87f2262a8b685d10e554c497b26e5dce32ec1fc878ef37c9100ba1b4c0ada264ac9ae788899591e2d289e8df0ba21c55cbb97e23c419de16d10e264bc9e2734244ac8b91de264bf0bb9dea487790639d5f0f11be2fc4183691e9b8675351be1b422c5d8c31b637c9132aaa98233e0ca60c4d4d72aa174c10fe2e4c9)
(k 7 14 0x3287d0fe5043bcc119210f27e7892306127a5f887aee091922789a52f2c78604bda4662cbc97733c4f44dcbf1ee35c8985faf61a93c4bcab648d870e92e464860aaa0bf4f45643093d0feb39550e926a1f45953d0bf0cf6957b14126e48cb903f9773c5672aa38c73922192554c157cbb))
(k 8 17 0xaf8d717e2e2754087ae2524d72ec552c41762a93e0778891542689f2643ea6a34a1572aa5048d9691b4bf27a1546ac3b8bf2f633c9e9792825a4d2962b682927795708a6ecc78554d797f4cd350ef0e22da5ac5d4f4bf0912920a997e99a6a594b103d0b190f2661fc8d9792865d8fa134b2932c689a8b117e648d10bb2921e257c97aaa3241ae2fc631729e8358f126e524cf8ef11612317e6b87911e22c778915b42ae37c3c9ae22c488ef2d29e96201eec694735d332247790f2f237c286c69221e422c8c8b112239cc08f117e1ae3243c8ef2b21810f2dc9221de588b94cc32478a7e36815935d332d246c6fb1a1b4d28c3077a6630cb48df21e48aaa28617e35c8d96d0f2b894905d0e26c4489554d53d27cc1)))))))))
(br 177
(br 77
(br 92
(k 6 14 0x1d22645098d34c5d9860c324626448959302509190ba2243c9825044dcc38174c08b71ce2aa7a30eb689f9371be1712eaaf97b0d326e48c908c10f42ea7a5083296d1b63a44dcc16943169e865312584b6a823255d)
(br 97
(br 93
(k 7 18 0x6a4ab9e24841f416a6e0f71f444899306324749410770da45c8d9ab1323248ca9a5a42fe61c17c7caf691a7a07d1f21b4479223255517f0e94f4aa93707d29a8d9755642ba4899f18e55cba94d04f46c649175b55f07d091abe46d3d13d1a626464a9a24631ca6836a42325550ae8451f25052322eb6ade2423565fc6d47c14d0da564bc9e2484b4abe27a1b57b2825b52f)
(br 54
(k 4 9 0xa69e23cc8f96d25e51c6f897)
(br 182
(k 6 14 0x3c45bc479823245f82de9e92225c63a3645c8f92f0c151c4f56929a0a397b2ca37c37c892ae9e9551924bcc117e59875)
(k 8 21 0x15f3dc789591e622cba9370a3a423044846d9232fcb787545f9972de5658d36a664c39552eaaf863857d493057f25e9e941017cad8aa45caa8bf31a47cac9a632a68c9791734278a9a0a3a925c4b4a7a6f82fc63a7a6948f8a49412a62ea75460a7a53452463afe30e5d48f9ab242aaabe6243c41ec649753125355f08f48c2a69e95b34a5357f13d5557b5744849b8c907a4bca082444b9e23dc4643e98e51c48cd38bf1ee1f56f25e0913044bca3b4661cac969282afa7a2a64dc748c92822a623c3e98328e11e31c7498328ebd824c2f67887d4dca3b52182244eaab255474abe9eaba07a6944b95d1832fe0b6b792f09a47cc705fa425048f9eea6823c2782babe4bd3d1824596e1f20b79823788f4f43c54d03794711e47c798faae82461f59929a504f12ae4592f17e3a4464ac9be1d4b3))))
(br 174
(k 8 22 0x48c91116604a687f2422aa47d5f0bf9221b657ce08d34f4a6a260fa1ee37c650df694bd88f8c734a5d4aa98935cc1091922484bd8d326e11f2ee5fd2326eac8ac9ce51c6487191730429a39d591f2304719371f4af0992420ba4444994157c89857c79932ac87888312e3a4a688727e5048b8e7222554458e32263e97b1925d86386d2c25fca693f1230c13aa0ead4abe9e89f94718244c7d07d0ea5fc369135eca0889aaa5982b89334a1263c471982141244bb0788e33045daaa1173c41bc2cabe624d28db2246481c62e8751768b8f70fa39c378c744c4b82feaca464dc7489baaa504af06313f26ea994724636c609165b85d89f87d1ce2fcb714934a554c12223247b8db03489e93f654c79111b64889f8c93059f0f717e1b43a8db31ca99471472fe54c51cc144d6d)
(k 8 16 0xd71f218e2ec5f89795f2de1b4bf9e21765fc5f8484a484d2da5b8c918e1b4919e26ba2e1e20b70da2ecf15345256d1752da1b62ecb69112d263d4335c3cc738d71f236c2bcc68f930ea693222236ca182dc6da9a5b4a983056d5e5132b21b648c9922d55054ceaa42182c08bb17e57d1305992f1ee2445d95f44dcb0d717e44d9f2369e857c9b97b1375c4a116628e55c489ae2bc4f48b8b315eaa9be0fa64cca9750b722e54cd489e916a497113d2ea5e41e9244b7524b886d44d41))))
(br 174
(br 92
(k 7 14 0xfa43c45b2e23e3ccb092e0f30da9096615b23e51c910fe16e48c7d69430e30e54cb765c18248d3d23e5cd5f1952f25d44f5f52b69b8918f323623ea397305f88f36c3fa6ebd848b1216e32c7bb4a508488eab4ab68498b71425ec284afa8e64836869aca62c4f43e96734a508f32c25b541)
(br 182
(k 6 14 0x7489e92322632c15535c898d119638c4b8fa5b95e17469457c9e86d2264fca397b1a659831c7d2bcc105d9662bc699920749a51f48997b2bc7f)
(br 189
(k 7 19 0x1a50da2fc718cb2e647c48c8798727a5b811e5f8af95319e39c9b8e31ee1fc54c8d8cb0f63e96e34c8b94223645caf29a89812e9e942694648c111204dc3d9af2844b9e232d3d29a51cb707d07b2361b665839b161963c43baf226eb986b2855f06799b29a304878db34a1e87894d05a1f4b7050a7a1f55f23c1225b8579611a63044c8a14f5550da6185b8bf27a0579d26187f17e9b91723e5d86986f98316e618ac95e1fcb3)
(br 89
(k 6 19 0x22621c3d9423e81422ecd0b6a44cb29e23e4e6a4237c6081f4b28df1d261a7a50431c9190f5543045088f12e5b84dd2110f26e2dc8b8bf19e508df18e698369552bc34c7f)
(br 93
(k 6 13 0x89827e5048998927a4895e5b84f4329411e244c69932af81f55f22e2b245cc495e9b82dcd75546486b91f1923120fa5047892e35cb711f34cc3)
(k 8 25 0xe909b94723e608c91d256c4788b28243c7d1963c434651c378630ee5348d89baea5547b9e234e634df0910f7226484653040f112221e21e122448f765caf85a61a7a174d3045c37b6aaf805a9e90f30cd30fa159302af93727e47c4786f30431a14d5f11e43c8f92e5b89090f1be64825cf10a694727e34c9112e36cb732c3f8318db18213d30cd30699211825fd8d34646c47cbaad61ac6595557c5342e89e8d386b19e34c5d246af9165f8699530fa0f10d6af8ad96b2369e94d30c6b8cb8f30faa08c131c26e3043f851c2585b18e3dc8d9825b8fad29420cb2461d238c4b9551ce48c7d244788488aa91632c7191b0c14fc44d4118e3dc304c39551ce4dd3d65c24632c911210ca5644fcc693718ecba7a6995e15f0b72fe605cd19415f194aa8699473366f5951965042dcd70aa508bac48489411c63246d))))))
(br 92
(k 7 16 0xa134c8d825c7b8cf1e6634878154a15a4d31766185f8162ba8aa634d315e2be265430fab58ab9232362fc7f14711650c9b9230fa684634c18f32f6b88bdb0256418cc68318550fab5823cd330cb6ad22d63c8b895926463479850ad65944ca3260941)
(br 182
(k 6 14 0x63a9a4f4b5a86464134b707d22c34459c5b99517135a664caa7a588c944c15e489862be1ae5b8891220b7192244738db35c69a861ae33634cc395f5ac91855c4b966618af03e90f16278ae23e4489694f4c1)
(br 97
(br 89
(k 6 16 0xc12aa47ca68bf05f92f4f44788b0fa1d4b70f10242a494130662cbf8fa789691f2a684dca38993c40aa5c4ba9e260a7aaf826e48ca4a7a594aa9e247c3a95e17b2d646d3d37c2aa224b29e237c6d)
(br 175
(k 7 19 0x5ccb48bf23632c7884d18222e68c9b9732f256414768d3d2e6608a391f2fe52451da3332b58534a49211be3d8478d65e4b98ea9871be31c6086b6a57b05358d352a494146c2b29e91b26e644c48eab325e4664b5ae25058b0a09873229e8789d55346a5750b59a33da694aa9912ea5e4b99e2ac8df22c1752aab59793c4a09961a31be5045ac6f9b9382755592ea9ead25082465942a9a53c47c9d5292484992ec1172fe5ade539a755491f2c086d)
(k 8 20 0x36ca116e60937196184979411e224643cb495515b23e1e8f707bb6a5543e8bf2dc292344b71a61422fd210a111634c8c87a1a23e9e2a6821ec09410c5a42a685bc6fb02ad8b794732eb59550788f7322444b59411557115721eac8698af18e51c1b65fca395b2d6a490f3051928410f62c3c49196f2fead94235cb708c87d3c47b9961a613234d8d0a11162bc26a425f8346878a389718eab8a4b1a21e3e8a38c09b334669a4237c1b331665cdb6544656b3462d6ab88cab660941285750a69a72e26cc9796b1be50466cb58b59226cda316b28234d752841a46d8f91be244bf0f11ee4bccb5a45244645944c8aa0c728497ae2de82bc6792f21e32b1a25c33225d955d443c3596b28e3e851cba8971b63cca121e1bc0f632cad9425ba4206b2b6a49712422b2b48b59595544647caea60af69e834c9b87a1ae3449912e1f4a48c12425d86d)))
(br 87
(k 7 18 0x1bc648e70f63cc8ba8648c344979172dc2dca11962b245d7b31e60c1ac688c92de2dc71ad65042ec3cc7387b3247188b2d61c639cac9a62dc12e8b90f28202cb1a5b9811a61d42a87d21e6949104d21e4c83e8b12322648b08c8d345c8796b16e509e2a6891873a864bc4645b9490b7286244c12422fc69ad616e0b2114a48c721e48cd750433cc189137d3d)
(k 8 18 0x3c46d87927a1fc33c09a1f4b745ca09420e92c49904dcb5863ae246ca14f4df1163442321fc6884645b9e29e9626583c54928237c1be6344887f2c45b9414f4bf08b1a22fc6d0c10c91173c467890a7a4c97618243c3f857cbf21e1fc978e328e154a187d22c3c45f94745c19e54d3d35a6f85baf2505750c713d28231c9328e34c43c24d3d0fa31c991471172f643d4d31a2dca10c491651ce710f1ce2eca09d23e446c7391737cb31192ce24c878cb073a86908df0b598250446c609211bea1a7a21e0e22fd2123622c30458ad65e48b9411be508a18cb24645cb594111b2828c843c43c5092e2c46396b3c54d0909e239c1493056b18e505194f44648791737cb30992aa3041593c474a9a4f416d6b50c2863c54d16b2429e8a69731a225cbca7eaf8244d4a8648d412ec1ee62ca1a9a4f47f1490ee45cd28d1036d3d22e3447395b2363e982242282a68d12ec3f88b2dcd7)))))))
(br 187
(br 182
(br 166
(k 5 9 0x1691ae43c09243c4d8fa524910af1225883246d37a5d4bd94959c5244387f1ae2bcb7)
(br 88
(k 4 7 0xd75d4b98791e21e2ab8b9)
(br 180
(k 7 15 0x488bf0c31ae3823457932a113564a38e31ae3e468a866083262dcf11f238c6f8a3ab207d30cbf94159c5d85ec8d88d97b1b5592bc504ab97e4881ac798e326c16e6acf71e63bc788c922639c2e4d32f6a398211313e488618d70ab16624cb70ab2bc4f9821ee6757b5555d)
(br 153
(k 7 15 0xab85647d17e6484d9131862bc5c90f111312c39231eeba8911bd2b254c37a368bf30cf10524bc9e237c7196724621e35c4d8898b72ce48c749593c4d2b322821b4af07495e174b9244ba81925796748c6f9132e60b71762ce61a465cc718df2245c8913055d)
(br 92
(k 5 9 0x694a09670532b62cc4189b12317e2f22fcc6aa651d3530497943)
(br 171
(k 7 20 0x34c4d47b95b2360c9a46134c32264d8ef2861ce6349115522634c4d9231ce464788898ba1341131be248e326c7d2ccc101932ea4f85f48caf8d310e4d8cf1f235c8798645c0c348c898d322e4d82fe8f9130be33c7d1c639cc1192a49431a25d86184d17637c4d91706898245c61845c618f727c91524bf)
(k 8 21 0x14717e608d725e344a0a1e0e91b45f8d723e51c3aa788d31761a643d4726a33c34ce717e5246f854cb726a1f451ca093637c879ae282524b391b10f1a2a38ac9671d246cd29471be3e98628e61cb995534a5041aeaa9a52823695e48838d4717e57cb387895b2ce694af9131f40df44c57aaa694b38aa9a522657d9f2440bf44c9195954c48c89a9246d8d02e84548cd291b31cc157426a44c890aa9221471222bcc323e39c8998261c5541de4d44d98644cc130e0a39de4d4c39551d22ec6f90f17e44992368a98ba03ca46554c121e1fc48b4aae83c4698e9246619192ea8d92f286bd8ae95529251c6b9130af12316e46c3eaaa226d294101d246c898f728e3e8bf30cab15e50c5b9e24882dc6baa617b12266c688831665555d23231278a8e0bdaaaa38bb524979433056f)))))))
(br 178
(k 7 19 0x15d02ac4d96e4d55d1a661cc0a6e4bcba85d8c92ea48cc096713556cd71872d61752fe7053723eae95b56434a2455d2824bcb90554c3a6e59d591725ac48c34a6a4c69723c5372b6ae98246c3054315d1de464589750fa2aa2b639cac90f5748ba6a50d5704847c8df1a29b96b25e2baac8d72ae50c9115d2be55cc1162059ab25ed372e569)
(br 174
(br 172
(k 8 17 0x1352a646cafa261de27c6f8b723e2f644ccf2223241f4c3b8219b57c30c4891f5ec778d330439a3c52326665cc395ea49690918cf1dea49350f10f22ad1f17218ea98af5cc17237c3051315e66d352923bcb4afe15e35c8989119b1de32c8783bce1b265357b1691e26659739ea38a397b4cc35c89864ca6b6a704e7a8e4cdd559c05d2445d9a62422846f9692a6705871db2667047185c95f1a6558719a50f31e2ce8bf2ec5998206d0ba698558798b92fe3c49b1661762ac9996e27cc10931e22ec799a50fac382e4499a66f8bf8c92ea74b160bb66c0ca5d9975cc998309692fe1be4ccb91d265d8b2bd37)
(br 107
(k 8 24 0x3c4504504509876545d8ba1b4b4851dcd2d23295514739c15b2ae3c4c11c643d5510f66c554e7153166c384cc879266c4ad8f148c66cd89711e243c3c4608df56cb098e1ee6c4cc8e93241f44cc6f88992111331c6f8fa32c3d9421422ec9107b9821fc7890f325d107898e37c5db5217347cb08bb6041be1fca11925c85f91f2aa07d1ceaaa8e4cc3e52321e2e4af4d461c9093517e3a4b393334a0e71f4c117605d874b4a46d212ce3e9412bcb705055b174369cb3563a232cc98f15542ea61ca087f1762e96ea48684b08f9554998b9b526045c90f0e921e5044ccb49752365048787f174b70cb3161955555b2363dccd936cb80e31ce90a8e44ca08fa3c423632caf21e2822eb2e3c82824c8b72ec17e324a494147c919361492464d4f12ea3245c99666c44ca499d28232cba83d8bb1964899b5555f)
(k 8 21 0xe88fa6046786d2ac8786a4ab24473830ca11066989083c4cc9411a65591b31c2845045d0fa2ec8d8418e3332999225b82361ec9b8d3284b71cebd8c091b06b12666c8d8cf1ee508e3222af8d114715f0a499d266488ba1f4f126a6585d8c32f634c889470fa4d49b86f1c61e234ca38bb32c66c9a91157c30e1f4719225b8379ce4d83e94137c0b25e4e095f0d313315524ca49222e8698da1a61b44cad67883c9ce0d307a489be5f89a84dcb59be3e86995f0fa789470738fa65451cf1264b31352ae09951cd316e24c5d857d411261f4889352660831b54716e489720ba15554c699472664dc5da6a17e34c9b96e1ce3dc5b93e29255c3687d2cc4cca48b728e28e554488e31b43e9360e30d69b837c71a6eaa9672924ccabaf61812d254c5ca6e55cd491b57cc1)))
(br 166
(br 120
(k 8 17 0x65452423243c7d1de4f8b70d72262dc8d8d324cb119d40a0d333cbfab237a3498917f15726643cd71a6c699504dcd318e1f487a2635c9a8678ab166a1b0221e23621e6797f564af26421e6b85da861766ac8b90f0d761d5f1a622630c699963442868993326a558a18cb1a627d1b0d72923a49a8c321e2fc658d32bc25e689210d11d22fc750aa0d7345d531a4d46196e488688d322e324ac8c332a5d417e5ac8991732a48af6265671690af30c28655b0e21e2a8cb2f214328e90ad615e45cb5a921a661d5726615e5a4c38ab1131f49112146ca10b48a9932a18b7282524ab8618c916e46ca086d08b8da4858f44c30d590f716935cac87b9132b2638bb4cc9b)
(br 77
(k 7 17 0x1ab1422dd550df1c635c578b71dc2bd7f0d354c2ac2bcaa97523655ca395335c5bb221ae44c5f8c922e4bd6902a9323dcc70e71925d87b8d711316238c6d0fa2ec5b9221ae2dd950f732a2dc649591531eeaf96917661933)
(k 8 21 0x550f2ac8bf1a6579131610d35cc879871611aeaf8ef2ccc49950a192f2ce43caf6342cc6bb221ae57c5587d1ce588738d70878ab564ca95e1492aa51cb334c35c578fa0f42bc6b97e5085aca18f246c778ab18732a4cc3e85f962578d324c2fca191b1a61dc2a8d107b10f1a6ac91b1622ac6d0fa4887b8bf21e34c34c7b9690aa56cb990f44c2645f90f35c35d1b31c3245d5332d63dc6887c8ab1d2af9762aa21c648a108db023dcaa8554c197f2ce578d7176b495f0af61c878fa34cb707187b122ac85589137c638f71761ae11f5648795e1d235c4890f31c5d8bf1ee9a86b91b1562ed5f1473bc4ccc38d72dc9f15929231c878bf0acaaa5ccada6a2b246d5f1353dc35cbb035cc71ee2fd351764f843c5f8f71769a9691a6498b71bf3364bcef0a11222fc6990f2bcc3)))
(k 8 22 0xbb674c085c8ab0aca6e5acb995f1ae4cc9198e509a514322e47cb99232662b226c919372e65ecc093354c45c5c8931863bd751232e650c8cad6608f11332467b8af29203f1865cca49ae19b26c50c5c97f564b5982ab850ca4af2266484524f11ceac91316f2be5ecd59814dc910bf91131e3dc9a97b21e47c9196725e265db0a993576cc301362ec7b8df16e90bb65bd432ce48cd717b21e2ac618f925e57c8c93516e3dd131133565ec3265fd594d58317f3562bcee9c11dea487c96b1de1a243cf1132ab82dcac9ae2ac89a3650555)))))
(br 180
(br 182
(br 166
(k 5 15 0x1430fe34c5b80fa27c8b12231c698d71de369625d444cb39753aa2dc5899226c578588ef11e26c55)
(br 88
(k 0 0 0x0)
(br 92
(k 6 14 0xad98d30c4d9430971472824f43e8f316e6183e8b71ae1941331645d05a1f49198f34a3c8698ce8e723c9b5640da1f5592bc68c9e89189b1940fa2dc4b8b32ce4f449a466188d8db1161e4d73055d)
(br 100
(k 5 7 0x18634c5b8bb13628e50c4daaa06d16e3e84d8db09b1c426c6d826d4730c89574c1)
(br 96
(k 8 19 0xa99231f430c5f84d332174ef16e2ae5ecb795350c5d42ea8e3cc3e4798f71b62fc618ef4bc1b4718b70f350c2444cc8932aa385f88b0ba3e52f26c30c09735cb3a4638c698739665ec44cab15b1b62ac9309b65da30899561f444c698ab2dc59ac23cc1e2aa9532b23ccc78e30b78fa194b71de9987b8df1e239c79a7e13639c6ecad9671e239c9f9550ab31c7d2bd5d0c30388bf1e24d8c71be3bc1363e95e2ccc484d8930c41ae26d472461c4599571834fc3c43c891565b5091226eaaba5d53d)
(k 8 22 0x26c89859caa91b0e23445f933226266504898fa6195626639ca38e31ae5b855c9995538c739591e65d82dc4b9769f8c689993618336a694ca95518e26ca38fa37c7986d35c778c314734444ccb0b3a823cc37cdaa7a444bf0bf4fc27a34c6f93631c21cf319606d4fc9997eac95e1332fc4b82a651c659161bcb733231c31c69956898a39232b24cc6b8da2263bc7d05d2ec2be21c9f4fc28e50cab13eaa8a38d72ce30ca0a7a2aa1547b846cadaba9e9430c796f33e2e8c327aa093f26c1434f4aa94727e3e9d52bcf1))))))
(br 92
(k 8 18 0x6d8f91c656c36c3c9be0d3154269570fa6189315b2ae2ac5d54723630c55cbf0fab58af9375ed130ad8e31ee39c6c43c88934c1662acc099b2be69a861e5126508ab16655c55d8d2b66c5190910ca1263e49788f734449b11664da26564c12820fa2bcaf86d09e97326e59c15ea395b2aeb098d34c39c7b88797f26e34a3dcc4ac2a396e54c2a64dc4589b95e46c7b96e499330718cb0ba39d4726e2bebd99b1474cc2fc998e756ca99360cb156698b70df31a5784796126cd2a82898f313727e24c242c59473066b4c789e9ad382c38e19875fd5f1cd3824dcb99332d6cb82dc69a6ed297b1370fe1212d646c5524c5ad9718b694a993363425c9e8af0ba7982e93302a9232453d26d59055b1632e2cd3d0c1236705671672d646ca998b5ec27e46cc598d59d7f2e63164f49b0e48ab3b21262bc7d62da53bd5d)
(br 202
(k 8 18 0x2863e4cc9732ce54cc11e255c4dca187887246476cc998336a62ca12a6664b3ab212321e3c45f8a18aa8d11ae68cb38c333a37c878f11f5591a604888b1f41e8db50c1f4b704d322674b38df1864bcc39755ec554f29b533a59c6192f2ae778d3285215344dc4b90f2ca5046d44b99d18e2e8899475ec58417513624d283047d554624a68788df28251c0931b663d3728e1f45d305132b24d86196b2f66942e9de22e5eca38df28269aba16722612237c878f11f45ec4590f134778d3484b1)
(br 172
(br 174
(k 8 25 0x51c9093718e30ca693f192059b4626cc78cb55c17e64c688b316e6358b4dcb389e94d35c3169b94d0509c513e3e8bb0da224488df30e535a316e34c0f409130469b169b936618c723631a6d46f9674fd5f02dcc69a12cac58c713651cdd8c69c533a34c5b9869b93f1aed287051331659454cd18c58d316e61a6e5cc9993f0d322631d6765c5cc32e1e6369823c457cdf0f313669b1615f122918d317e43c9ba7a266b3848c699651e6c5947694ef08d98b27e5fcb58931f46989b94769431c798cb13f5945bda52e65ad972bc6b465c69a8e2bc8981223ca8e2fca691b11b31c799331a613d31caf226b397334a54d7b)
(k 8 18 0x1ee9988dad666469899860a862ec4ccb598f25e598b713645850d6b266d183c54d5d4b289eb0e5cca3846c912f6464ba8893441a2464b5a9a4f4286af8c12a66f8a198329a675752ca6b834a6b4b725e9987b8e350cbf89998f26e60d8723259c2de999431361b51815cccea66286b596e091554ea92361cb3807a59cc89a550cd13c469a9a31a63c5984598234c3ca7a067a865fd4d2ca2324dc9e98234cdf2bc31ab88c11232a627cc38d125e4dc9e8790b392f2ae90a9a7788d98726e7048c85c5872d63046f8794f55f13723236c2c81f49109aa693d2dc6989b93d2ae1712ae34cd68c14f43c890a9a508c3851d5527a6f89ba5e54c17b535554ccad9224d89eaca224c3))
(br 137
(br 77
(k 8 18 0x39ca38af2b657c07a2c5bd2be6f8b795537a55cc19530c795f45d7b17b2bebf8a39572be46da35343dc8d85bb3e26ec09bd2a6324b2b1a0ab95b09137d3d6f4649330dac38c095f0750aa34c36922324c32f227a2ec4cc9e953604a0834c8da9a3629e9412446042dd4d0fa459e22866f42323295b1e255c0aa635bd1f2489811b157d3d304554bf9473465e46f9972b655c6088c94731ab886d0b2ba836c788c7182508b72ae5044dc998cd93328e6c4c187898e585890e31333c4c499d33654d7b0a10df5e4cd8bc87d3c5970b733634ce72440fa4ccbd94d2a657c5515b2a657cf115b2a629a4cc4f97e2acaf94715e2ec4ccaf9472dc9113728e56ccd845c5d6743e97b2a657cc16055d)
(br 174
(k 7 15 0x6388f2a633cc12822d631cb08b3860ac25549b95339c306b09a32d659ca9af64889b9a313731ca68719171ce6955734c31c4dca38ba5cc558bb09e937284b30b2a7a5ad8f18931eb395b1650da5794d1472e65ecb395b2a628e4ccc695b2a6714a116131a65c999822666396e57d81)
(k 8 21 0xc089134c35c688f7192a193309121e39c648a1091286324af90f1ce3e8d32dc32468850cc5baa1f411c4586d1ee46ca38284650aa5bb7a34c910488ab50c5b85b98e2bc69b027886f87894162ca39190df1e250c558cb2d66d59708f5ec2848c8ad95730cb5941154504a1845c2e941754550718bf2868b8699be2ae554b0b0e30cd69b10550b245c6f8ab1626c43c54368c3e856c5887d26e909471473c4285a365c56cd88b10a6a6e46c9796e5aca1af6505bd2441a6b58c31471a62bc5b8912d6788ad8c73046fb029e83248d88b50c1a22847d1210da46d8137a0b733a489816248c8d33c439ca69572822423c4a0abe9e85094d16e59c97953286286187484a119206758726e6bca6a424bc36a8648b7aaab1a1bd2f668cb59570552c53d0da344a98c90b119248450cd68b12e29e9e2b28c68a387b96e30d210a19a32ae4653d304634c90b234575)))
(k 7 15 0x908bb1be31c24c6d8ada4639d3d0c12462c4c98e31f2b089f9e2022c931749eaba5941b6594c10fa31a5849f9174f458b2e5b8a695b2caaf82665bcc38a10fa4f4f12d637d4d1f2305430b9a424ccb78df2d63e42c45bac2d2919))))))
(br 174
(br 172
(br 87
(k 8 18 0x508f31ee3e834c991b41c44c8c116e2853d26621e5b421e47c739a52f29a96703c47934a3a479b0e32d6d10f2ce5f827a788e72f29a9671a650997244609334fc34c3bc90a4643c3dccb03687d2362ac659c166d7b2ce16e6746f8e91a6264648a12ce3046f23e2de5fcc99671167989e84f0d63042fec19db1221b52123e4da8e1de2922e53323eb98b297927a0b727a3dd8b1cb336c9a4663cdd8918d331e28437816f67d9b39c5bd8f1c69a89198eb98cda8e06f59b39c66d8f4d4dd9475fd37)
(br 92
(br 100
(k 4 11 0x4cb162844989716e57c598ce9369b967)
(br 77
(k 6 10 0x5d0590be3685d8e31260ba60491242af8e723e26e39c9191f02dabe48c57c919229e94239a1ec9f8e72663265e47491f195a5)
(k 8 19 0xef27e2ec5bb0e5ac4f48fabe39c9981fc45a6a4cc1570ca6a45b116698e723648c79813e7d4df1d2af8f324648a7a28e5aca993f47ca114715f26a8fb4a0ba3a487913266b989187f21e34c9f91f0c322648416e9ebea2aace23647cb99331790b226ad091f2443040c135291b4643c8f8f351da55b422c878e31de0d31be305352ac1c637c778fa34c4794725c1fc698699825981ec9a98b1f46993d2ea0babf8488e90f624637c498614d42453d7d4a10a128e21c244a38e92ac4987b1bd13f1ce64c9121e14269c91965126608df4d4156488891321763bca387b2663dc6f84797928e4b8b30df36c558750608f71be51c738ab675931e46d69409a86107a3e9332ac618d31166096e09f33a3dcc122637c3d86f8f72466d8489211712de60455b9a1ce24c558a105a34da50f75fd8b07398139e3dc61874c918fa3dcbc9d5186d28f25d82421758b2858d57d37)))
(br 77
(br 72
(k 7 20 0x46c8f93308f9e23048d93e694bf19617b1a69e9371be38c1426f9824cca38e71d28987793733a3a46d8df17e2f6c586f8748df1de6943a9a70f454cab5bc48c06d27d3554c8d8d324c2a69b96f65c1564f99734e34d6d3062a6444c197b4cc8f94718b29a0da6988b0a1304cc85fd4946c4f43bada47cd2abe6184993323e4dc36c8f8e9236638c11c639cb704787f0be47c999e238c57c9a97b23e4cc9f17e16e5e46b93323e9193f1ce3ccbb)
(k 8 19 0x9b91f29a16e0fa618aa16f27e55d352663bcd291f26e7889b8d31de57c2269b97926646c5e46b91354c9f91f3c49908fabe3369191b26654c3bc9e95328e077a6e9193330e54d6f30647c3063e8c1a7a47d5f30c2224f55f28e1be36d6f15f31e9a9332a6899820a98f73265d4b7a6e57cc323e1e2264638a398254c4cca9ade898cd9bf0d316e8993f2be47d8765c1473522ec77222654cb8222bca464cc8db6a37c748fa4f427a6a4c691b5249a89e98f26ac399b2668991f5ec1c1246608df4f49093303eaa657c304b295313e69c9191b4f48f986c586088b18e2ec738df07198237c638bb1e266d5f16e18e18e5081bc3e8df16e9b91b30626ea391f14726e324a491f57cc130c4dc7889b8f126457c5b9572f66094744d7f0af9e24fca38df17636ca986516e08f1923bd2328e47ca98b7266619131c6b682849aa4654c26e36c5b91f2f64f4d2abe22c1e46d30c3364cd3744c89))
(br 91
(k 7 17 0x15327a4dc61c99942788d30fa488284bd9ce4cc7b8d31e2608508c123634cc70c71ee33da502fe5cc9992330e46c9f174d29220a1266738c69e23248d8a3923694c11766b828e509ee2ec7498626e31c918f708d90f4f4a69792ce5cc9b9864cc3d8ca9473821d251cbda7a43c7b9a61e82662e9a530e46c9e87d2446098d18e266b396b0c70cf65c7b90f2daa99561d23c497)
(br 119
(k 7 17 0x1965ecc596708b51c5f9371d21a2328a39a61371e4328d32443cc879472d64389b8b9ada21d5314712328e5d55f3065ac51c879cf182b395323c66c9b9cd14708b26651c8794d30e3cd673160f322c3d8c74dc246694a3a9243c1dc3da6e3cc9126a54c7d284264398610ca4dc7b822c79a6e508c91370c3922b68e90fa3693e06b2da61caf88f3046f9370c69571be51c799352848b0609351be4c84588726a4dc891b4b3)
(br 89
(k 7 17 0x7f1be4f43c53f07d2f66191326618226e31cc69a527e52422ca686d1324fc0c23e986da8524f89b530d3d3c44f4e91c626e44c9f8c923e9a844c5591b2f67887b1c63a47f57c1aeaf97b2664fc718df34a44c73ada19230c154719231869a91203518e5ec9a8da1d4878738a38ba1d4a10e7224d3)
(br 93
(k 6 15 0x6d9a505f8e91827890f1c64f8ab26aaf8cf2660991569b91f2662246890f0f26189f9a50919212f2534899e26955f1ce6b8c9)
(br 100
(k 6 14 0x26a264908f10ba1fc3e84d42e91b304a10509821941bf1f4c112e32c748df0df0f63a5371e29a8d32da224c3)
(br 210
(k 6 15 0xfa32c34c6b9132d62ae48d7b23e6791157c2f635c8999e4446987f51c9993f26a0888ab23638c748f157c99a924d48fae60369823b8f112265537)
(br 182
(k 5 10 0x18213d27e4d454ca39330da34c4d4699864fcab244f1)
(br 189
(k 5 8 0x18e43c9987d09197334ca498618231cba8509a64cc48d3507f44cf1)
(br 203
(k 7 17 0x13e22ccd94726639c02b9ce184718f72de33ca12d69a82fe64cc596f4d4b58d319e50b1a4cd1315f1b643c8f88f93e4cc37c909730da5ac878284788db55d5f1a64cd132fc1545bc678fa1e22a6508c127c2a69b9564ccb591f2e61bb21e5086d34c1ccd396b17519e43c4dd351f48f87895628e47c6093727d5f30c37e43cdb0f621e3c49995626e43c449135cc284d32be638a993318e4d49087898635ccb)
(br 99
(k 7 17 0x8f9863e85d31e44c5cd574d4a482fc9ead65e4cd846c7d3361acc3196af81e235d532ae32c89a6a5248dafe226b383a5352267048da9a5089e97f2261231e24f4c357c9f266054caf9734d4b783d30c3a424469986559423c537)
(br 101
(k 4 8 0x1a64f55f26a4cc2ae7897e135266789861353c4d7)
(k 8 18 0x22c6d94262c4884f4999429a834c1743e8f74dc8d96b19e13e4dd5328e4cca11e28981b65ac9992119e1222ae6a4878df342674554f421c498cf22647c6f8609131be33c8b13721e60cb991f25c4dc54cf11823cc8f9231b63a4912663e94218225c6d8df02396f22c558db2449983047887b55c878db09ba426f8b9937246489330f4794d418d22cf121e5346f93723e48436c68448a6e44c8f90f1be9a8a38db11e25c8f8e921e37c1be3c5572429b8b59473363a46d8df23e304912361e837c6088f8df4d451c8991b26e47c748df0f4a11a21b4ab09e9b50de1847b8df2424dca123e1b46084dc7b92130e5091f0da3053527d5f30c13727c9f9e21e21166b8c324236ca111211b3c49913727a36c9705d1862acdf23e0f722c6f9132461b644c3c9a318643c918ca0f70da61a6e47c0ba50af2266b9a6a0ea70448d3d0ba6997e37a1cc6f9230910459e234c6523648d3d1561b47f)))))))))))))))
(br 182
(br 92
(k 6 14 0x9f28e504d28db1231ce5b86d26a28214731225d412662acb38da1f45b8de9a14d4c307b8d710e34c5fb4a608c9)
(br 100
(k 6 13 0x1661ec4d85d90f1de26c4d4ad9411de54ca38d321e368bf30c5b8af91f27e48c578f71b60b73c4918e71be3dc6d9120ef23e35cad8bb1b63c8a38b316e56c5d8af13636c7d30cc1)
(br 96
(k 8 19 0xc79bd1f43c8711a62aa57cbf1a20478fa51cef26661808b4f42a8c31ee21caaa6a6b8df13d3bc3bc0e74d43c9ae37c77aaa4893e07386f2aa4f49118e3dc778ba18e558972dc2ae7895528e44c44caaa6a1ce25c5596e4fc7782a93523623644d5f23e26648d57044c6d30c8fa8e4fc3e87897527a1543c88996e5ece71be38c698ef224b31232264cc0d73c53d1c64cd7f0df2f68f864cf10f254cc783e88732a54c6d98644c9eaae03691331e999495546985993348d6f091b125c48998f27ac38aa844c999e237c8911317e3ccbb1551e25b8d356c1bc55ca4a3e38c458df226036b161225d8b348c6988f891226559862262fd1b57c57d3f0e31a61222acc18d330c6b855af6a39360b71de26d551e24f415659c9311e1bcb998e4fc2262fd5527e4f4912bc58405a6a55f15613634c38d9f2f65854727e3c82ac57a8e4fc9105588996e2cd5f15e1362263bc911e255c2cc78af6a393f1f5a5)
(br 87
(k 7 15 0x3c4bd8f91be899351d217b51cd39952667389991f2223a4caa1e222918688d710f28e74967113504918da1ae34c3c4798e362c8788f1d237c3c4a098f16e2b643d1318637c7d4f434e27c6d21c5045fc6d1e25f87386597317e789a528e5053f)
(k 8 22 0xcf854c8b4d4c193d23615f23660c6d342618cca2623644cc71532f25cc8d96f2be16b2923f99626a524a09672fe117554879536649e86d30e46cc719e34c504c495f21e46c69a8e38c4d43bc3a56b51ca991326631c6f91b1531de57c9196722646c698da6193f2ac60473c8d9872b64cc65851c479331531c4bf9792be5548b15f46d1317436c8d8c331c54cb995f19634c34caf9d239c54ca39a215f1fd1b1c61f4c395625c33e05b22c3895f3065f91b27a32c5d4fcb70a98ba1b4618bc94927a8986d92331c13d54c999e238c739870df0da6195630263c898e91872824f49189e93344c5d1231e244c418ab2366396e51c17f27a5b87d19678a7e34c9b0f12b631eab93526645c7186657f2be558d309e9d2618d713d23e1e648d5712317e3a4899ab236af8e71172be47d411114cc9b0b71ce25d3f2ec26651cbf8df1ce8985b9133a49f8cf0524bc9e22ec9f1a62665591124636c9f9471b5a5)))))
(br 137
(br 77
(br 92
(k 5 15 0x1ce38d3d0ca1b4749c10cd8f70305bd1559d2be9b8e72f61be57c7387a1be2e94228ed295b1474cc28541)
(br 202
(k 6 12 0x5544dcd287d55c1b60962ec6db1e9b99b5ec3c4a38a38d31e260836d3765cd287d5bc16e51c69aaaad86998f0fa2dc0deab99b0f156c73af6c3831c73af62dc284aa83faf62dd3728ea9941)
(br 169
(k 7 15 0x6f95f2f609337c4388f3043fa6e1352b6c089eb525f86399604888b0fe9b8cb3c4748e327c3a4719565042444484594127a789ce0f11d2219470a09e249831c91116534a08ea39c7196e1212c26c4c78e72443c4489795ed55)
(k 8 21 0x1811ce2be7882a8c71e25094114715e584738c0a7a48b066a4166224d315f122c1b364dc302c199b26ec78af9571762be55c6d8ab18e5086f8af2f239c911e21372f2488c72dcaab266ac28411232c789862ac578bb1ce48ade1e269417e5086d36c1e236d3d63c07b18636c912be9b96e30231e57c5d9226a5355ec998244d494d2825086d1761f49a8af30239ca3865cf1141284cf9470fa39cb756c694bd8d89796f4c695f2668884884888d8912aa3b91157c39e5547895f3520b713e508bb1e23ba6e4cd7b0638bb15e2fcf722e37c4dca3891224a49331e2b784dc719424443526053d63c3e8f11264cca3aae1550fa78ab6608de80861ac2b9bf1166d8e312651c579421c6558f70f763d371e20aaaf6348dd9572cce719d1937bc4dd812365555f1bf1351662ec55a2e24caf8f161c63ca395f35231c694eb9472be60d4d04887d5555b2dd7f))))
(br 92
(k 8 18 0xd0857a8e56cb982dca38d31569b97368c61cb59332b65cd6107389b9a61fc26e35c6595e3e47b8faa3b4a17b19e5ad3d19b2d659cdf02c91b51cbd9672d65798d2660c78b6336a3a6e46cab967266608684c0a6e27a5bcbf8e723635d470d355cb58634d496b4f499af62aed29672444d55b2e650838c6f8e94d437c22c4f8e30e319e61cdf0c29a83e9cd27a1bec5995352c695707187b4dc73af61bd3525ecc3a6a87942a9833a9e8b39562ce674a134c284c69372ca6c4b734a1f42ca9e86d2bd41)
(br 202
(k 7 21 0x13718ed297b05d0fa694bd9120c10faaa90f28e61c5cd3734a534ad81b69b98e51ca6aa6509410b582dc553c4a12aa08896b28e66cad8b719e1fc578cb21e2a9552843d15602a8bf22c8b8c72ce5cca12b62e83367895b2854d34a504d3)
(br 80
(br 192
(k 8 15 0x5fcc595357c4f4a68b23043365fd5f35618232c7baa662c9996b4d426aa996b2ce34c2dc999533c4c70ab97f2d64ccb3a1e524c3b460d35249a9535cc54ca399331e4f45cccd93d65cc495f0c726666caf9573040aa6b47d19731257c911331a655caf982fa8f11a362d370d32364f48789e8cf29260cb396b2bc27a6b5352ce34ca491b3465ac999573042dc6986bcb72d69e94d0fa78af62924d49e8bda6e15f3c4e696b2cec789b96b2be34d9b09b93d306609ab1b53524f4e6b1e55c8d90f54d8d)
(br 91
(k 7 15 0xba2ac6d81e4af2923dc7d01f47ba664f48daaa57d8b18e28e31cb395b18210e684d297b23643cb3987245bd037abe56c8db5210f2661d473b521f54d0609971ce5e49129a1e23dc6098d1ce0f4a69736a55310f15e31d410c70916f4d4868cc7b7a1bc551a93c537)
(k 8 22 0x6f53528e0d26985ccaf8d336d3707d352558d49662fc0d2699e20485bd2e656d351f41e266c639372a646cad8aad493330426e3e9792b60cd95b6f4679731f4c10f10d26995e023c8788b4f49bb462ac2e88798e5e4b99a60d32e67393d1be0d3554ad8e715b624156ce9a332ed0b7a6a5351873565fcab93313507ad4b1a0afa7a4d48787d37c6a4a498231ccf0fe13339e2e86f8a98e24dc3287893734cbcb7a2be5e4ad9732fe2ac4f86f6a4bf0c31c66586589e93715609e5ac9f1969a95e488182488e2037b8a38b5254c3c47fc6256f15e32c55922699350f737a535330d596719e56cd334a54c658ab15ea086a427c999ce608df0de3dc1a93055f24c3f8d49661a65783f8b31a654cf14dd8b0d292226a26a26e4cd7931248b16242684ad8d29891ce2249995b2aa4887896b336554738cf34dbd1e16a57b)))
(br 89
(k 5 9 0x3020fa27a2fc5795526e699333c46043c4738ab0ba554d30990fa4d4c08d487d5ecaaabe2dcc1)
(br 87
(k 7 12 0x554a091b26e5944d4cb11b19e30c34cb093532d4708797f26e5b91126a37a0cb5056126a4dd4765c27a6b9890da2ac9b8e327c43c43c910d260432c679a64c8488bf1332fe4dc6b8916f4b998105598118e3e96e3c4c10688cb1c639c679221964f8aa9a91e24796b15b6057b)
(k 8 20 0xc79370651ae1f55f112122b08c71814d4678f10cb1861b41b41d5333c45bcaf871a662fc789762e659d4119e4f44d4688bf28217e9b98e0de624bc87d2aa1d22dc6898e38d5301743e996788e91765fc9e8cf17e31caaa360f71c61b4d4a6a2c231c3693560457c998652fc34c7193328e4584d4de8f717e9b9331123c4bb2644cc5f9a51a25242be9a8d151c2fc638f74dcc082aa3e8693029a8f123c4dcd3304ab07b9814d42a89b95b28e54c6f8e707f0bf1e25d94715546c9a8df57c1552924f43099631c9b8ba0e96650f0458ba56cbf1c61167396e488c08b72ae3c406d39c912fcc127c1821bcab8c7013322cad937174b73c46d8c72ae5f8e90fa38c9103926e2a643ca381d4f11825b82924f4bf3c49a8db1d2af8cf1c6489561223a487860abe4c8df0a4abe4cc245370990fa43d572ec93)))))))
(k 8 24 0x550f707abfa464fc23e56c9f86d5fc56c998ca788a99790a985d1763053f2460f122c6d8244b5957182788db1ee32c5c8af1be9f9171871722fc6098f48ca14f44fd6126651d350c393627a4d49f9331744d49e8c91e261cc10918fa304af056ca985d2d659c9161c8b09a93d244bb2dc1223045d1b607b3c47c89715e2ec36c90ac29aae60c32a6788c91ce3049996129251c7906d84c8db2ec658b30bf1366083c49117622cb71ab0fe2dcbf86d3242ec5fad6a48c58c11b60a12d6608bb2423c58d59c1ec5d83f8bb0911e28f99b1dc47d7f17e638bf83e9ee534174f94d55f))))
(br 182
(br 96
(br 210
(k 5 11 0x4886355f2b624cb592328e12225c6daae0db5d489a1e3e92f)
(br 104
(k 5 10 0x1431ae2325fc7798f4cc87835c618f34cc6d8f75d410e3dc6d92f1f4488da17459d57)
(br 92
(k 7 14 0x9988b1be46457c34d571b651cc30e718611269c4f8931c636c6f84d8c323e37d5746426c6e48c8ab28699847cdeb9a26c6d0df15634e57c871b63e8dc9190971f43689b15644973055ca1b7248cef2e62f2cead616f43c8c891aae61aeaac82ae619591f28c9ad1225c53d)
(br 77
(k 7 14 0xd71e215908b28ebf9112a661aae44c464a98d31b62ac57ca38d31472ae61cb8a36618914f4634ca9232f651c4448992332a36ca3aaeaa8ac9531c616245838cd718663ca38da07d3c47b8f31be51c5d0b71be38cc92260de35cac9532f648c7b8b71de32a578918f31ee44c979711591b438ccc98d1163c4918f716e3e81f54931eca9122a638c9155533)
(br 186
(k 7 23 0x5ac6f8a194721e5fd330b70bb24637cb59791b64fd190b324627c87897324d7056caca664fc7d2bc35cf14d42bc1c4978872cc7786b96e26637c1f45b95f25e624a396638c21e37ca39262d660ca995f22248cc79d13426b4ad8db2b251c6386d27c5b9ae44aaa2ae51ca48ab07b88b156778db1e634caa8da09eabe54cbc8d716e2ec578df2f69a9551b64bc3bc3bd354ccab8fa618f9)
(k 8 16 0x39a61cb889160451c4d46d8e7192554a19ae2fc1ce5ac9e8df186c69222d64d4bc96227a27cc08f10b58f94f51318d22623c7783cd3d2b259c7791261966ab8618b71ae051c9196743c9798650cab1ae598af5bc4f47884589713e3dc5f8df2e6244738649196047893d35d3f07d12643c5d88b12256c4647556117e635132b23063dc87aa615763416644d8d1226046d30c6f44d4b58930ac9532264599335c3e8739230da5641c4918fa4bcb30e722630cbb1c63bc25c4597f10e184488bf2bc38c778f70fa17635d492dd8d55533))))))
(k 8 21 0x44ca195317e27c6b95b12e2ecb3a661130ba4faae28e29a1744faae505751a64fc50cb79572ea12e31d6716e16f11e2cc8b2ce2dc69a2607d4ccba8492de4fc5ba6a58830236afe55caf8a694134a5889981f58152434d5544c26a26a564ab91b2fca389991b2ac6d1a6154c31133325ec2e9a20aa5b8589d50af9162c45ba9a3453f2440d71962ec9f15455c489bd2e231c8988b282664b14f409327e5ecb788f1f47f0619952822a8694688aa3e9d52446395e2a60923dcb11922dc352ab8b711650c87ad645c1d2368b717e34c54c2ed5716e489862bc59ca193316e1ae5ac44c2fc6d0fa2ecc7a6655ca08af2455507f2ae28250cb59224d487a7a1572662dc2e92268b1a19231c899412b203ea7a57ca69ad3aa1b4a0846c8b83f11e4f4bb55c9130c18644c5b98f3065644b2a632630c8998f18717e60d6f2a6bf93f4cc44c9e93513f2662bebf89f82e96e1fc5887d54c9122c9b))
(br 197
(br 166
(k 8 17 0x9195328657c50ca11be0af604ea86907a2acca8550739535ecab8d12664889a9431962ac648af2aa1f4a10eaaae2bcb393315f2aa1f4b3933284b311b2c417699ae6898779430c08da1f4af236186698c69a134a7057b2ae5d419e50cd29c12bcab95f23634ca11351a61621a6134af1de37ccf61c31a5d5355fc22635c598ab2eaa18d32aecaab22be54c6f839cab896ac93612234c8c89094322e4bc55ade4cc5b9750e731e4cc9791716e2ec6483eb2a54d7b09784d2ea35ca18af23655ccf1211361422442a9671f469b2a27ebf93d56450c9e8afb0e5e44fcab9872665e4afbfa5cc50c9e8a1ade5fc5b9332d619eb98a1af2488abb5e2ae5fc9e96b19b4cc5ba262ae1b430e9e9732be5edd52ea2fef29a52f24cd59604f1)
(br 158
(k 8 19 0x22e55c2dc7898756c4856118f2de3044896550c1e29f91b246b58ab93f2864848b9616346f84dc87aea4bc4847896b55c1a636c73aae43c5b93556c634bf96b57ca0821e39d351e236a6047896133e57c48a864dc34cba90f1e2ad82fdbd1e22e4afad6908908f114217645cb30f131a588afad6abb0e2862dc50d872828d8655551371ce2c256c4895e2cc5cb221422bc598b161c1a6508b3176ba848b1a57c0fa4d4ad9555d4c097118d16e27d613045d49798f3c57b15f2862645c4b094325e336ad82c58d312af8b33047889094326a2ad6b5bd131cd07392321e9a8df2aac691b04584d03d6844d4879192e25ed8130c11b23259d571162dcb892f68cb58b3848ade5acb8b0e1572364bcc35ed8d3c559)
(k 7 18 0x60c7bade3a439c9996550c3c45887897330e2c4af9652d62e521266a9811643d8728639c998a997b2864ccf1564b99b122e5ad570bf95f1eeaca7e15e266718c31332ae3c450ca992f2f657c9a99566450c9aaf233c3f94232c30c8c87f2365988d96e50457c5bccca6a50cca9a50cf22226ebf96713354cba9193045d45d5990ca9432be5fc67942489673c45bcb395f5ec2de54cbf9de6948c9672bec191b56555)))
(br 72
(br 170
(br 172
(k 8 18 0x1a244c6b8e71be32c2d665cb392f2be47cc31ae50c2be619be39ca11c63bc22c654bf96725e38c612bc26646d6f03b96728e5fc6346d2bd7b19516e60c6f98634c34c59cbf9be39c718979332864db0ea68a98b595361c2de7798f4cc8d890a8629250d791132862bd930af2beb38bf89b0d315e5fc9aade4ccca8ca9912dd4d27a3224d49e89993d13344c57b1a15327a4d4d29862bc9b5ecf10b797b2d647ca1a6a1c4979530a12ce498b71de2bc998a18af1ae3bd1b1c64f4c1)
(k 8 17 0xb299127a1432661b47195639d8d13d2a62deaf97e2de57ca195326c15e2fca1967634b71a60e315e558e702843d31a685352ae50d3d61c2aea68d35ccbc89e8999652ce1d157cd28d35bc28557292c6855d8f2922dc998afafe54c9b157624f116116f26655c8d87b8e35ac484ab9b13129eb1a6083c8b28a102d07a1f53d1bc59450ca998f72d8d2f215e19976d3d11b19e54c5db1a39db333e5cc4f43a9490ba2a64f58f0a1b1a52436ad67880fae89bd6344f86d3057b))
(br 54
(k 7 14 0xf1091a421865ecf15644851327e1c648cac8f71a250c73850d130d1564af0578e74d4a193e2b238c6995617e08a3dc830fa588b29132b24d89a88988993e2f8d30ea30206aac9791d50fa6d42ed3527c58916162b38319a21a66049a9562b2694a197b2ca34a5948b15317cda89194306f17c588ca1f49b3c54d)
(br 166
(br 120
(k 8 26 0x2b663c57b3a50ca393727e6d4cfa6a594d697f32259cbc8d132a3024d5891953221a22bc8d99144d7b0daaf6594ac8d7181624484c88ce8879864cd593129a979155bd0ac96530226650979117266a48d115e1e9950af1a230e5e48d8d117c58850d131ae2bc54c9b2f2458ac96b24661cb7957162b389095726650c63857b0e509951f58d1bd27e4d4b98362ce92157cb298f346186ad8a98cf236b993d6045e48baae0699ab68cbc986c194115b1435cc49957246524bc9652be17930c5e4991435cc8dab2c397b1892f61659517b16e5ccab95932a688bc8d10d122ea4833ca0a865797332ac6baa1132b24ccbf8b795b7ac56467b3a735811a20af17c2b290916c6815930ce694319e2ab02684558898af19ec6942655a5)
(k 8 22 0x9195f21e46c2dc4cc579ce43c9e9431f4117194ce90f18637c15650c5d8c319668581264688ab95f1f4b2b4a18130632baa2ae59dbd26689850da50df2d64cc5f86b8ca1eab224621e56491b4a4f57b1a528625c618e70b70f415e59c698caacb0e2e6654c083e91330e2ac5f8d30af2462461e8d3195a56346f499832cad9a639c9987d27a6f42dcd76045fcb79231ce4ccc0ab20638cb18648d812ce3e95e16e246acb2a30237a605595ec5ac9794326639c1f4df30ec694218107bb0255cde98d1a20c6986508aa1e8e744d91))
(k 8 23 0x153564b59730246bf8b92a633ca197b1ce4cca12d6ac8b155c50cb79650609b515e6f4a12caac861c9bab25ccc08af39c9196b48403526e5acc315eac9733c49f80d72be684ccb9a50cbd96b1e5130898ac8749af2ce56d81246eaade5ec32a66c8d96721e484bb55ca4860490b7a684af9955ac0fa8d95f0ab15eb795729215e5bc779670b28456644fc59cbd94322635cbb16254dbd2be2a8ab96f2465ec8d921156ea932121362de9a15ac5259561c524168b59352ae2b2588fa1758d3c4484a196b3043aa4858115f1572264856b3c46043c4af90f1beac9175ec3aa4858101e9495644856b3c587159286ca86b88d98612356489a6a3e457cb391b2865ad2109091b30e4bcca9671f4b59e2c694208b91e35c6186f97e284b594344c26e5ec1a8c685aac9dd32a24235c2d667535242594229950f4550ba78b225053d))))
(br 92
(k 7 17 0x19d15f1d26bcb9a8622635d53060d3728639cbdab227eb29330308931db5ac99942a98acaae6085b88b1be2f62b65091b2865ac2ccbd8a11a155cb59a62b65783e4b59422bcb0b1a2ed131592262eab79892a656c44d6b0d75947c9b1159037d532de4fd3528e68cada1e46c05d2d6c6ab25d47caae508790b31ce35c50c698b728e1d456c9a9f52f6b8942909829e941)
(br 87
(br 172
(k 8 25 0x5ac1e25fc3b9331831852121e1e2b3aaa18d2ce5d41b44b96f116b990f1e21e226a3c49791f286df8e32b628638c7d18d12e2fc7393523e50c6d21e59c990ca9431843d8cf2ce5fc26648ca18611e2ca8df2fe2465fd6b2ce1bead8fa508a192f15648cbf9351360c24ccb385596b34acab06c38d34854d27a050a42a693d1822b66356b46c464ba9a52f22d6694ba97943c6889e9829f81c4c11e24d4888cf2fe4bc2b60c2154cd86d1a22fc648b128656cb08f163c878a1ace2aa48cc1b0e34cbf84da5e90a9a4f463463d432d68d84d9551331be508d11732fe59cb121e34c21e4c8f31627893d51d7b)
(k 8 20 0x27e43ca18c12661b448c38c4c8fa43c60919584534b09470a18991eea6ae6b789f90f59c3048789190f28624243cf15355b13d26a50c8caca0c31ee694a6975554a09191172822eaa6a8e0e79751a25545545898913299a424dd4d5cc4cd2f09b1623051b15529a29a9992f13329a4d91b5ec116324c08a394d1e24da4246c978a392f5ad6f0c125e25ea6981282b38aa832a66c458ab1d234d555ac9b8aa8aaa7a525874848d81ce5ac648fa604d483a44daaa4dd954848daf61e25056750c55443c7d09b16e2e65045f96f1368d97f21e344f10788c118e35c4d8bf46ca08e721e9eab61e2554d287d1925049a90f1214dc979432eab28aa96507d1563445f90f1362c54d1b513))
(br 77
(br 54
(k 6 10 0x618971ce2b27888b27e09e25e37d131f2265552823022fe4cd591592ec3e848d810f11a6ac8650fa2665da426a40ea788df0df5647187d23214126645ca98933c5132c54d)
(br 96
(k 7 19 0x48c9989188b2665ec46468d5935d570a197b22eab9e208f98650d5922657d5327e24657c4bc9991b2fe6182ae4ccbd9426f88f1564bd1355456cce96f32a2ccd79171ae594b894702259d382754329866c4ba94722e08b9be898d728e2c244d370698bf1168999f3366c44c9171aeaf99509326a66cf1524aaaae2ae5d48ba7e32a5243e84f95f2aefa9550990ba2c4d30f713e558bf4853d)
(k 8 21 0x509572ca56ca385087a0fabaa2648c44c1a62695f0bb0fa1e93215f246c09553062de48caa95963c302674ba87d44d7b26614335d8728418e2dc5d8f7162564a3a26bfa9a29a5945344587f03f9372f651cb119630cad82c4ac97b132afa9a6985098e2dd130df31a1662c5231162dc739ae2a85f8a696f2845349eaae17427a534990ba5d86492e17657c619412de1a6ba8a995714926e4bca9986504bf97911b37a6543787f142b7a9a1172aa1f489142c6a2607539a19d5725e23665cad8f724225e3e92e26e6985fcaa9534d4a191b06543ab42ab87f4f424256c8d9865e54d1872f22465e4b29a531a3dd571349f932ac89a9713022c41ee8986758727eac953535330d715346caf93f03d159134bca9a14d2aa32c5f9134ccd591b0ba4f49795f27e50c2fc2eaa61352b24ccc30baad9422dc504b122cf1)))
(br 80
(br 166
(br 120
(k 8 17 0xde85ac458d3286c68bcb1e64430c0f4d334ac1845826a4235d8708b2921fcbc9575fc9f869af64cd590d726a39a1f49e943196ba86bb0e18f22e5cca495f44cd305f9ae26e6195312f26e46d8d21e1a6c386bafe3bc2d65d52131a43d5f0a1a4243c998ef56c8b009a2abaa5d5495e58110f2664840fe3e93315b1964f457cbc93f27a50c7d236c09ae45c970b798d44c6b91927e0d344c6b9190b2292bd87a1f4d28970e931a55cad97b0c20f4d69193bd95)
(k 8 20 0x9a93328646c43cdf16e2ce3062861fd812ae62445cab8cb34d5f06198117e69ae60a197f695815ec56cb3b7a5546f40c2794d30f49e88b8619a61a619419eaf98f2fe59ca98c7154df5d457c34af61a631d576446f4999a92aa0c737cb98c32662ab1a8982fcdf28e24668cab8552e6302634ba97b2ce554d3236618d72fe4cd5904d4ac94331cd761c3225cd132ea1f4c3859c39d752de89923143564778d292330e1f57b155950aca6a3bca185542fd7331e56cac98d44cd322c37c5b84d0cb2362366f95935c97))
(br 158
(br 172
(k 6 15 0x699352de22c639952d608d94318e4d5a155cb795b1566f430d0f0c31ae45b0e4fc1be9a831cc31be5fca396b2e28d82a8bd89b8db1a66189932ac696b054cbdb1a619432d69aaae31a3c48796b4fcc1)
(k 8 21 0x14711b25c6386d9532d66086f9174d437cb5a86182ad8b70609354848c81fcaa9432b6909192d646cdf037cdb2d667c65abed18349a726a51c6595b45ca08a0b2a1215d4de8909be1e25549a98626e5551732ab78352ba9823c4484c732aab81e251c2d1961e23a89968c588b715f4d4322ab99b2924649bb2a504d305588b0a18b736c5587d5d48d9552b65aca495748455ca18b73c410f1be68cc319eba97134c1b656cb59b926aba8ba8b11e23045557d8703c4c71161fc8b8b594337d5316b0c79a650cf10db1ce51cc155c2d627ca399521e788e7182adb022b6554af9431620aa698464aa889292ba89913522e56d812e26082c463ad61bc5b87f3c455c5b860a8652456d192aacaaf62de37c16e5ada932a07d57caaa6e9091b28634cc081f48c89316b3e48d982ab94163513))
(k 8 19 0x2b25bd53266087286ac96b55c44d7b10f19e2b25ad571de4589b97b26650c2d6a19792668997319d6042b26a4c0aa62c45997128632cb59332465cc8b48409bb0e32c5bd332d661ab2788bc9594fc25c8d88db061192be6d87716e3bc59836c7bb06638971960caa6648ca997f6648c91619754cb397f2bebd8909232a68d9861562dc286464af8cf25eb588c94336c5b8998e6186bd91b3042ac3b92f1ce5ec5ec4f98e32cf10c31331ce4bcb313e3dc3f8cb22c28660995292aba26aa941)))
(br 202
(k 7 12 0x50c5894d0f118e5d4998608d122c1e250cb118255c9f0f12ae0894f4c11a64781129e93330450c6f9191825884497655c3f926898999372a64bca19991492ae9e83bcf11a225c698ea9994f4b11552ae449755644cc6898134a4fc4f4c693727e4ccf10176438c34f51327e6986b8c6981305430608fa0f45f8d33bc99)
(br 172
(br 68
(k 5 12 0xb31762a9ad4641925aca19ae2ac8990f1ce166778c194313366468aaa2260d737c798ef524aa9714f58d)
(k 8 18 0x15723219446cb588b3c428e46ca18bb48438c6f93316b266694f12c54d02e8ab2f6324b309ead661cbc9572863a46986526658b1a1e22dc309a20aaba826637d4d27a1e23f9472c423237d4d0ca0df0f26087f4f45349f93d23232d5f0e22e646c659661430f74854d0dead639c91a7a2421b56514d27aaa9764c846cb32a611b2cc1e48d9331e258a9a2ae56c918df21e1fd3d25c5344b87f232594aa90f2664fc6093d09e9323446f93328e1bea686f8c71a2af8972c48f09095721e4fcb58e716b4f49984854d266599324589e83e8cb18e22c286a69652f2908df2646093e13d1e25896e6b8a98d7266524ab84395f02b2cc5b8ef55411b634798b72cc77a7a23252499860919554242c391953435c658bf18d26a2fc1e93755d3d11946c43c6083d16f23625c7b9332ae194749195348b0f127a6984bcf11824cccc96508991b3c4999ae3cc2a89b9132364cce90f234cbb264c3))
(br 137
(br 79
(k 6 11 0x1be39c50d3d0551be39c9e8fa0d72366f83e9761c637c8b37a39cb12ea13d266c09a92ea7884c8265572e250c9ab02554c1)
(k 8 19 0x7d2fe33c9990f0d32860fa39c5fb4a5881355f0fa39c6f48b21e51cb30bf0d21f4748d706390f6043e9332cc6f4bb3c4d483045512128257c789761470a23c4609612d657ca08aa59a7a0d32c46889e9532865248d8bf1a26083e85f8e721e28657cf299d3225fcbc93321e78b026a430250c8d8f16f53d26417e2dc9a9a9134da8651434f4aa8a995f1a2584504b11d23dc7d22cab1212663c4116c08f10fa0c11553d1765983c43c45da429e9412661eea685f8b317638ca6aae0bf3c41f434982459621472a650d2114d4ccab23c06518e4cca49431f4698bf1a260aea04cc692fc718d12ac4f4a094712123257d6b0fe22c8d9661ce43cdf16b286ab8c09532ce4f41166f8c74846084c90f0f1236598bf30238ca094d55cb1087abe59c61c9997556c2422fd3d1622cd572ec93))
(k 7 15 0x2e63c4879824848c88b117116464618918b088b8fa5d81547d2cc990c72b650c9f0c32fc7389715343c55c879be09190f2321e932c889193f2d622e39c91a6a2dcad855c63919166584991be5ac5ba86c3a7a1762cc878648da1be2a86f8658bb57c5b96229257c2c48b8b350c5b8879af0da2cc21e5989f1548b3c54d))))))))))))))))))))))))))))))))))))
(vacT 131)))
(vacT 129))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, false), (90, false), (156, false), (84, true)] (rootF 4) :=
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
(up (br 102
(br 186
(br 155
(br 187
(k 7 18 0xe117b45c3cd8718f6ac758ef0328a775c1d4648e151cdf07d344324418618b4a2ebd8649d756c758c89231e6a98d115b15e5bc3f9ab2dc31c378c317e5eac60c78bf5ecc48b72fea995b15b1d42fa51c651a331a63cdd995322648be98f45c88868ce328e2dc5f8d31d63bcdd97a30c45c999e660cd597f0c30aa889306ea9be2dc798ef1a217a5ecc78a73ad8b5a54d)
(br 197
(k 8 21 0x31e48c5ba6617b2661bcd19862bc5b85b8d315e1fca711e183754df1a2b496f05f8af2fe3248b8b725eb4a2631e36c5e8b714e23ceb0978d11e630c5b8b317e29ceb1d49885ec2dce11e6918bf95363c5bd831432f663cc199218929a5fcdb2462e26486655322e65cdfb1e60d691cf1af54cc199b1a237c60cc958c5ec799633065fd7d5544bc8b92331e5549f81fcbd91954c5e97d58d3d0753063444386185bcbc95530632887284db1552662fc7793d63c1b6a69e61531461fcc1a9a114c9032af20699b62fcc78ca9eb2a5f55712322e24645c7517a54c6b46b45e8db33654d892e260c6f8699832aebeaaa1be1be60d5722ea681a8891e628c478b727d5b)
(br 170
(k 8 20 0x18637c6d8998df17e3245b89b60c9795f0df17e3acbfb361ad5ecf794330e7d460ca1aae66dbd0c68f34cc5ec6d8ea0c94cc79b360e1322a697109b1122465f8ea618718df2d236c48c6d8df55c36c2e8c351c9f0d698d0c2bd98330ec482a9af306634edafa17b156708bf16e312778eb070a6661cc31b65e92f4c40df0ee1a4c499f10e5fd7d25e36d170bf1be22c758a11366188b86d89b30ccdabe1b63ac718bf1e6a98698bf2f430c978810aa34d7915330665c30c758bd57ccd9922b636cb70bd8db5f430cbf34563)
(k 8 21 0x708ab1691b658cca88130c33636c40ac65a466d572f62c654c7797a0ab65458d7d17a4bc409d61de5bb5e30258cc4858cc19bd2265987d1de2ac2ccbf30c2c65bc6995b46455b2a2462dc778e1194750ca8db28e66cc317e38c37630cd1ad257cab13328e45cbd16e0c8aa666c97af6464af9923362927555735a98837cc925e3cc508bf06d8b728e57d79262558c317a758162b49a376ca492f1562d28999b262a1836c68c778eb30d5719154cbc95f2866ad810fe9d535a4f4a1b02ad8ab8bd8ca0a19922fd7916629d8136a4f454cc499b25e28c1a88b13e2ac888b71864f45f8b344c55d311120c344cd11d54d))))
(br 175
(k 8 23 0x34c648cf0fea38ab91b50c55c33a2c85593673cb0a8e27a45c6d8b919e5ad4367c2d691837c3baae54c194714c49be22e2d23aaae9e8ab837c9191719647c6b8cab4887112a69a624655ca9a322ae3bc758df2fc1beb48453256d16b07d1be68d3d1552ae31ccd88b8cf1ee11e6f9a6325430bd35a625792a6b182fd634bc1b667d5728e4bc6bc5aca9aae1235348d95751c97ada1233469e8eb23e4bc5f97958cc3055c7585b5d5534df16ea1911246bb86d8aba8e2fc9781943a8db0b123e5554734c8c8bf222a69a21d6694408e10eb2f451cfe9b517a6943e8ea0d734c5f9471925ac5a46587f1d6324755345b43e4a98a1192c898917e286624c18ea0eb37d3d2f2b1a7e28e4fc7594307f5575b4f28889532e6758c3324ad97f13f2a645c4fc6d8ab3a61f469cc95e4be9231d581)
(br 159
(br 166
(k 8 22 0xa491f3165cc688d70d787e5cc7f0da33635ca998b28cb48b78a71461fc71a2e588a4854cb13ac9f0eb2c60759b6538d722e3443f2363bcb70b49b61bc5b8719d6558588db16d0921b45797a0da32c4d9562dcd31172a637a2f4a1ad215e29ca11111021d64d8830eb1fc508b69ae32a3854927c3cc558eb28cc918327a1ae2045b88b62ca18c6ae6c4835c538ab14228d734cc1d637c778c90f31d632579222b497e14934673cdc992c08a489e8650bc9b641879112588b48589d64f9a11112c645c7796e2d23acab1490d22ac5a4bd16e0da224688bd2926d845d690db13636ac66987991b15637cb18ef1333ac8897e1113ac7b9691de1b637c831563e85cd6d1172a6286b49362da59ca491b3365cca3316648438d360475)
(k 6 14 0x634ab91716b60cb88f92a632ab18b731e1f25586d9532ae3e45198b22e604cf87796e2ac7508c9b62dcb193125e2aca38811623ac2f4e118916e4bcb18eb1623843e9311d569))
(br 100
(br 34
(k 0 0 0x0)
(br 166
(br 77
(k 8 21 0x62c65784d28d732222e46c6d9230f637cc59950db316b688b8f32461eccaaf65e5571230650cd9af554918af1ecbba661b1306aa8d33226540c235c2aaaa4f9be2468b84fa055e54716916d654bc9b12364647949197d2626c48c8ea588aa98722e68c58898a4662c554e12f24656f0aa9231ec2da4649898b1fc759912c4d1ac62361a6a39232662f258ab618f05f4a12da2f4c5ad235c6d8ca4f8b4962a182a8ef2f21232aab69812ee24670a6650c8d99154c28e58c98877146328550fa16928e58cdf11c1886f93e28e31cad8a32de6bc379872a66d9193220c726299a462aa5a4a3923384c30b6a660ce54c778db186286758e15a52f)
(k 8 25 0xdf22e28443aaa464b69691564cc0aa4191b24633c3f8a48598b71462ac698af1a32ce46cad9be3ac798ea438538a323648c1a8d315e508f60f72323ccb48af1a637c55917246439620ca94220c5f8ef1d6328551796046f8438c38650eab4a860ea284518833025dc6ba66a9814615c168ca50816d5bcad9de36c698df1d48730c5ec798ab17e3ac0ef2cc5f8c334645c7514e43855440931186329429786847d2f23acea96d26252422e37d130be1cc37ca70df28428e45cb68a71de68d69262604ab871af22481be5dc378f71eca992330e3bc558861e42a8b74cc578998b485538c3c9d60df25e45c16867284538af1fc1d64c4ca87f0fa508a32041fca98c79570d654c2d9d628c918db35c29c518eb30c3acbf0398af1ae654bba6656c2c4b98b59ae29d4724614929c998d714637d53075a664c4d1a5e2361af38c6ba8e36c9195355c831949f))
(br 151
(k 6 14 0xb59772e23cc7b9ad1b626c759472ce4c45a42a8598bf14ec58a30ca2841cc898c315e2e22a93e153226758124378ca708578b88aa4f9365f5330bc8eb50d63)
(br 153
(k 8 16 0x136618a30b69135fcb78a3195ad2ce0bcadad68e15ec44c798d71d66c435a98b9ab884c5712ce5256b05e88127c518750b5ada438a38a32626ac1d5492e24d85e86fa8ebdb060eb18e28cbd01a8b719451b5a1c22dc6f96b17f1821e4eb1463425c45527d8f1af2e665cd08a3b3628c1549f0353b628cc3322be8b88a32fa5b4b58b71710d47582e8c316e3acd68c118f2e21a8551464fb163ea634b797f2922d2f885eb220fad083e9911c25b4b388703e9be73d8f62d53)
(k 8 19 0x4f96f1a62bc5f8551473163a8b496317ead82d8af31e67c698f328e58c988bf5ec5584fa3636c56c5a4bd96d1574c45b4a351c19e51cbbaae1d620c6d85599b51cb698f1954318d3227948998b2da0843d9c523658d5337c3aca98ef13e28c2cc6da2e37c5f82a8a38ea4d9c530c5c475828c6b855bae3bc75aee63c652fa36a75ce29b3342674708750a346d5311b2faa493161c2ee54cc690e26255cc693e714a18bb9a131a51c98ad22926183f8af1863ea464cb9c531a50cb693e328b495331e50c759711d56b07b9cf1d6a38b4b1e0f71d6a3b065acb68d6b162f665cab94358c3ac899ad2c651cbd16b71579)))))
(br 95
(k 8 27 0x894cc1de999772622f4b702e8c34cca4ad62a65245e8c3204be9232c61021fc55a2e37c1312ae1e4eb2f64f82d8a330c8991b13348c59819c5191330c8b15626646cc797715668813e999231a6798bd16d1d627cef236438a4ac60d99a10fe32c4d881186b6a6646c89af21a228cab8d345c2045193137c751f201e49f2a6799772e622c8d8d335c051a6646c810ba0a34cc8d97f1d5552f201e62dc458a362c654cca48b32ce9184ccb58cf079a6646c81195552f2b69773bc34c6597b1568b84cd5506a114d1028dd51d41a9be26634cbb9810f31beb1afa2aa5e4f90c33ac1d63bc7546445cb597f2ae5ec6f8ef17a2ae6187988713e2dc6b8bd1d6bbad2a687788baae17a2ac54c558ca1863e46faaab385ac889be3bd5b2c63ad3d0b585d0798ab1026589f2e65ac2dc4096b1956d226998cf1332c614d2fa4f4b5b0e58c3bdb715e6191722233c98ad23e52f)
(br 166
(br 104
(k 7 14 0x55c7988c8eb50c9994711b2c48f02dd6934c758ab2ae4cc8b0a316e2bcde8cb2ee978698ab2664bc750d31ae2288c8558ea3ac3e9860c322e18636c7986f34c1a61fc5782a464b991f2ac998ea4385b8a1ad223c578aa8b71b1286b48ea64489)
(br 105
(k 8 18 0x23c2e8db17a2ac709231861b645c478a4ad651c799230d193629cc358c16223c678ca0f36c4918ea11722c4d97a13d19e589b613635cc58f32eec384c49191f26c1d45094e3bcc308c96d302a48df54c31620c6b8ca2cc47b2aab838c4188f2d61be29c478af23e20c6d1945ac4c49195306919648c2e88986e458b114e2244189eb2a23c6555d8d0650ea54c918f31b62dc5e8c31de0df15655c651e64787791b28e0f63cc6da8618b2866f92356ca988f26c11e29c23c6f957654308db0c32f4558ca50af60cf1c60db58cdf15522e2dc6d94e1be1e5bf2d6a38a38f30df11668dab23e5ac59cb5ae617a755bf30e1bf45cc396b62d430ef23ea9821c559be5ac28e655d516e5ad435dc22660d552d65ccca9671de2ce3bd3d30d690a18ca1d45a49b0a4aae54c3846ad432aeb4ada2d6c59193024c579)
(br 85
(k 7 17 0x5ac26cd69b750c35abbaa64bc63451cc494245838475a8e54cc30c69cf10c708a315e1c223c8b86f1ee3e4619363725e4309421a52de6245bca9b1644ce11ee658b70a11530ecc685d11e28cdf4cc8d830c518bd0f6758f91ee1d51f250c2e8db26c1a8b31466f8998a311632c6d8f715e37ce31d41332d6508579162dc478ca36d231131d61d645d5318648d19)
(k 8 20 0xc220c3e88b19107d62ca106f15e4d85088323e2dd81083292284c49471fc478ca08b2b6518791812923845bca12b6bf8c898154c8d8f2ad259c181322709311312853362cef06456d19462cb796d2d27789f3cc195630418a7142328a9854c610f6998c32d25bcef5ac2dcb6a2e06da926c4478ca59cb48b309e9693844f942ca8555332d247cc796728e2843c9ae1ae5cc2ae3296923e54caa94e7b83e4679872ce45cb49911945a4d08ea17f1426d8ef1d66185b5d522244c6b8691f245c3e8eb2dc0db2366f8ca1d4be92315761c47ca9aee1de46c898eb1b658cc1ad60225572c6329be54c759231de6187596e11b24645db16554917330e7144d863c8f88713e61cdb22e538898f6284718eb50d19))))
(br 158
(k 8 24 0x2a8db27cc19b330221c8d8ea2c4be8eb1de3791118f33646d630c7a8645cb708d8b75ac8b8eb1dea9846cb38de3bc7598618645c2a623c4c56915358c3e9c235c791061063bc6b8f75ac5ac6d8d72f52304d88916922c408ca232554cd8492223e49195b0ad9432ae524c09625c435db11de4488b0af2dc750918db11b1c236ca1ada62cc495516e3a90e2ae51c438328db19e38d172f40cf3e48b15537d63077aae0af1b42db0662c2da62c77936bd96b1575bcb196730c2de316c78ca1d4778df30e6055334c28cb08c58bd9475ac6f8c325eb186b88f55c75863c7797d5ec6f8c707f07f1be3ac831a631c97ac61aeab8eaca8708a30c32d63ac5545ea860b15b4c5ace1f23dcb38bd4bd692ac624438c31d654cb18df25e0658cf3844f8d748c698ab25e222654b188914661848ca395b5a4b1861aae5e88c9d62fa55c81194a1)
(br 177
(k 6 13 0x5acd59a62d6624db1192dc1a6464758ea37cc319e0e11ee38c3cc7b1f236c678df34d430d31be3acbdaa616f2ae63c7c8cf2ee36c6f9a6be92f)
(br 145
(k 7 19 0x1c26cccdad227ca480d4638af10e708bd16e5ec55a660e13565a5335ac2f440875035156439863a2524a98ab8ab21c1e6b48a319e2ad8f03363a90631ce11473cc1c2724b48af35e6aca98c71d5890c71ae5e8ab4cc2a62ad3319e55c7cad61b616b2a63a8ab21cc35b41c227d4928ebb81f254c21ca13846b8ab4cd8b16b15e5dcc58d72da33c3845a4d307962c6b8ab1d4b3)
(br 190
(k 6 15 0x2bddb36628c5b8f91be1e63a8b34cc3e4d09b11a62f61bc5e8d7092344ab8a317b0f621c5b8d150c77a364c497aee0eb30e5fc979194cd8b)
(br 105
(k 8 18 0xcf9573424c59732637237cd111b2de55ce78ab9913b66cccbadabc8d69315ec2dc899730a4adaab98d15731ab386b4a19795b55b2f6c48a18b72f628e98ae20cb1b626cbd87096635e0af5a4e78ef5b5791692926fa8ec182f21e11d4e10d72e62247b8d16b56d5a58f0f329250cc6ad616b19e2d247ada22622cb5a864c4bd19b35a2d25bcab98f3e58b0b48cb37cb597b16e3cc688e117a0f31d46f8bd23e3bc6798f50ca4aee2ee36c77826c659be3843be6f8bd10e5ad7716d1be6ecd09c550d692de52553)
(k 8 18 0x998db0a18db2921b65a4c31d46786531ab586793363c4cc7b91b1de18b2e258489a6646c8f98f22e5dc752dc344408758b6b8a2e8bb8c31d6284bd0c31d64d84d8408898eb175ad08f14226c5797aa186f96b34a9887998f15e05b15e3ac6197a3cc9f0b71965188f18d2d69886f05b2f226244dcd31a5aca11ad37c16c6f9690ee54cd287b8af1be3e58f0bd204309369986fa361172661dc579c63e4618f31d637a47c3f8af2666888b0cb14638cdf0998f721c7196613e19c6f8f71d63cc6d85b54730c9b1d4ab))))))))))))
(br 177
(br 121
(k 8 19 0x4bc91936648b70f6234bd9572b6a684d8db25e2bcc10d30652ae2dc3d97b2b6a696119617d1926993b26cc3046b1a4846784ec9887f2cc638af324a98358d31c236d170bf19e32c69986b584787d0872fa50c97942bc84787b1b618647cb787f1d46545527650c979a20fe36c4d8cb0ee1ec26c9d95e33c4784d8d119e30c5506199f15e9d8b319626ca68d31d4a18c18814bd890bf1a623c508b48552cc2a6609611a660c6d96e18645c6d89b0f6204284698aa35a36c5989b1a64bc75625370d114245c6d89b24232c5796f19e11e63cb79a64bc34c2d9570fe9b8468db3ac8b)
(br 100
(k 7 16 0xdf18657c30ec6a9a0df29c618eb0fe2dc650eaa4837a6e5841ec7b96b1d6978c68db117236ca8eb0b730e30cb4a620df11a60a6e5843847b8b71d697bee22e30ca692f17a29c90826c2b9be3dc5b92f0e620c538ca5f81d61ecbd6c4b497d3221062bc5b8eb0d29915ac4d9991ed431831c62846786094e2c2b5a761c22bc5f8b71ee2d62bc5f8b74ec286b08f63ad2f63c08737c2e8b710638cc129a5dd5b)
(br 176
(k 8 23 0x15326e204458df1234ec14e54c6393b48c8792f06990f31247ca99d535a174bc99650c758d11be4ec656341964bc75242634478d310e6d88f9531191b667cb794323ec69211a65e4c392f2f43e4bf1530fe47c9790f27621e54c9b93b5a41f246cb994e43c6592f06592f384908ea6d8d711a2fc464d692f17a22c468bf3acb70e11ee37c22c25ef49a51c62f4a72f237c5533c1231a236d0f1befb89d91b1963ac9192f2fc8c8d30df1c23dc918db4dc4ece693d29a36c37c5f91f194c69210aa4d824633c9123e4bd692423ac8c88f93731a34da522cc3)
(br 196
(k 8 17 0x2865ec9b9cd27632ccc8618cb0fe1a6539b619e66c22ce13222a650d7b0db32d6b0979961fcad8659793e47586da6e21e23c3f9a25b84dd5b1162d665465ad2534c68f917e918bf90f2ae1c230c9d8db26cd89b92463e48f86587f2463ac45c6797ec6afa14e32c688bf22e34c918be9f273447c67d8d322a1b1e11a48c6986f9cd1b69893b25e0979531be344e11f230c9da1e1865a49791f3ac3d087a9250cb494d56c5acd58d134a7349191719f32269b1e14d2462d8eb22c5a436d8d10f56c2dc619912463e46f91608b38e694cb97f3566d97d5e537154204328d324619656c459c21025e8688c322e22c979b62765345e8f939a2fc8b8d363cb5829c5988b196708eb11a45c5f8d72dc75)
(k 8 19 0xeb24614e34c8b8eb1962bc33c718eb1be4648b17e22e6845ecafaa65dc4848b8eb6446558f1547cb1a24650ca9ad24bc2a628647ca99a656c5f91b33c43c7c9b617e97847c8d25e45cea9491b63e5a561c3ac878bb8aa1d49791b10f25ec388d17e23e2a64587d37243c8d923292b59172dc23e45c97bee2fc7c9692420750ca1dc708a14bcab96b23e7588f890bee2fc9b0b724245c6d91b2d217a978b59691369191656cc318d1c20db5cd432364bcd153419648c7b8a71d65e815c458a13ac26c37d5b36c919862b634c918bd1c6bb8619172860ba48ccd91711e2346655b0db63c550eabe8478e322e2cc578cb14e63c5f8f94bc19629c7597a0bd1bc62c658db1be878d330c918bf5ac11e1bcd31ee48c618bf33c35c30c478bf3ac688f72dcc1)))))
(br 198
(br 42
(br 69
(k 6 11 0xb68eb1bc6d86d98f2fa5acb08b094d31eb492106188f55c90a26698618f91b61742344f97a31654c9d93314e5ba6e0d34c44ec69ac22662bc7b8418a14ed892da48523)
(br 196
(k 6 11 0x1965ac8793716b2f245c3d0d31ee4dc9196b63c798c30e11865b4ca8304579e63852326e38c75a6608d384719231e62663dc718f326e3adcd5a44cc36c5b9234ec4cd372fa1d638c6f8d321cd1)
(br 121
(k 7 15 0x2ae0d355c68a9219227d4314230c27cbd99b1361ec7c835cc118e3dc5787b324cea661b61ed2f05ed332d633c2dcbb95713e33d233053b0bbaae4cc68430d9922e648d32622624cc3ac988d322ed0a9abe89997b29a14220cd313e23d7913b29a1ae234c91a6b087b88926645c6d8d12c227d37)
(br 176
(k 6 14 0x28633ca98b59572be3445e887919266378b762c3ac2e9431191a5950cdb1665454c654a9b869999219f3a26497d1f29b83d85987b3249b89b24232d2f2460c10fa38533069654654beaf23453b)
(br 153
(k 7 15 0x22e44cc5a9a38c5ac469823dc5ac8b89b106c38608af1ee1ec87a5e4ec6756716b24632a35cceb0e3dc3d8cb10f4ed5314d2760c353447917182b589b98319235c7b8cb2dc182384578f72761ecc94bdf70989955ac45c9b1963ac43c7b8ef32a978a699d54c1ec7b8cb2dc3425a4c933a5f53b63c4c4f9)
(k 8 17 0x1b64dc5b826cc921e2352f0c11d636c36d694ec52427d370891b62f52f2761b65349b30c33c0ba9093154c55d5f1911a655d430ab9929b93b37c0ab8ae3e88d3242340aea688d55cdf1f22dc38c26c6da9a2244697b63c918e145c1829e92125e43c4c569098a9a325911e766464470d6950c63c2e9f51825a53b5ac0f935666c97ba25e8a99773163acd5943336336b5a9abc83048d3440a9b2645cd0a924f52119b36648cc788998f246ec8cf55cb496b0cf1be5bcf69772ae242c78f6ad6a185dcb3ad25253b13722e3e52f19b29259ca98f925e0cb232b4aee34a55cfc9673b2242d0b165ec4dc36d492d650d790a73064bcab9d6a6b2a28662c32cbd96725e765770cdb1e5ad3b2623e4187484c79792ae5ad7714325e759315357d))))))
(br 196
(k 8 16 0x1167349885f88d186688d30699b6a188b8df4dc36cbd0bd18232c9b8690d321e2b93b0709a632c8b11711a32ca6b1eab89b9172ce1161c28bb1e9985e9792625344f468b1e31e6546fa66bd816c6fa62344ca9431a632c3842e9171561c25ba661be5e4c7aaeb589b98f04d9869d8d89332d6174bc8e155c699775f411727a6556916cbd8af2666aca684dd6929a77a461a229a246534a996e0eb15e468e129ac7a6609f48c6d87b19eab8998ab9993065dc4f9171a646a6e5e4618bbafa1a66642ac4ec558d37f48d2fa5e44cd8f5ac33c3f8a699531e59d335ecf3)
(br 176
(k 7 14 0x89a861ee9987591f3cc2a615e3dc8996e9991f30c3bc619572269b89ea460df4cc5a4af9575e4b58ab8998d237d950c11c23dcc3070ad24dc6f95e9d8778f30f317ac79211ee97836c4d8bf09a35c5e8f725e8987b97b2fe55cb4a761f4184619d6654c9)
(br 100
(k 7 15 0x30e15e29c8d0fe1ec534608af2da15ed285b05791ac38eb4cc07ba9a3049f63c798bf07b30c75aae0ba3043d9a60e30d64683723bc7d1ae2fcca9ee0f65783d9a63ad4d5a416c718d31d60bd96b2fc57a6634c7198237c1cc6b8db15e2464dcaf92f2a64ec7b8ab1b66093e418758df0f61fca30a724644c759532da0f637c0f65391763c79aae28626e55d4d276b4860a661e63843d98631e5bc758f31861d63cc559061ec3f8af4bc9b)
(br 190
(k 6 12 0x2464cc9e8eb23e2ee9b89988b31e0e12f2a699936279a8607b8a71d637c718db6c41be6199b4ccc14ec1b132267ceaa9a37c9b98f4cd310619d64eccc8f72e64c52f)
(k 8 20 0x44cb69564f45e8d3484b493154c1863043485d34d570e31a63b245cdfad255d4305d131534d8a6e4ec07e5593114e6c487a5e26226245d370ef2ae385432760e145c7b8eb27627d33055ae632c578f717e3bd2f63c10f38477a661193ac89a865b43bcb4aee0e11c63bca98879c16c4bd0ba5a46f9994c42d24ccc14ec1de3dc99982978538691a643c36c7588b332ec8a988b2ce57c8f8eb0d321e27cdb534c35ac3046787b13e4ec1ee22c5795634c9b833cc126e9db1e2da4c413e558cf2daa193b5ac619e61c235c5f88d1d608789f3854d1823ac468bf1aeb98908e126e7787596d27629a4ed9f1435cc77875a6e79843c9ba665a5310d114e08d1461a4488a76ccb58db1d6a69865b83dc998ef2de2ae4cc5b31e6b43dd532d2988a4aee2ee9b8304f34845a4cc9315b436252436c61aae5a4c14ed23))))))
(br 176
(br 180
(br 94
(k 6 14 0xa996b31e31e978659566241362a9d6055986a397b2862bc6c4c103d25e63d8717e48c9b8d35dc4cc6496b26e63c6b477af20ea4bc7597e6253b)
(br 100
(k 7 19 0x36c7086f91a28c2f2e288d2ee834d09952a62a8650538f72ae194c115c7986f96b35c14e37c2a9824d8798c31ee34a5ec3c8f711a3297e32e51c37c9db56c7863d3b10e27c558c59431ae3cc9d9365786f9432ae5bcb98b58ab1532f648ca1936bb98b1ae69844cbb9951e6a19372662f663cab8ef26d87)
(br 195
(k 6 11 0x1e65ec4dd131f215634c9b9c221e44c5599e3aa4f4a68a71131d4699b612f44c759a117b6243846990f33aa98ef26e5b8558e19f233c7999d14d37a674caa6e55c979a15dc195312645b333e5eccea6e4f58f)
(br 105
(k 7 12 0x7c96b0d10f929c5acdf0f90ab1e63a8550ba4d870cef8a733eca96b65d7727a2a61a25bc678df2acbd8db11f2de6b444cbb94e5ba861c2654cb8b5a263426b447cb728e36ccda86bc86d88d1566acc48df0708e31de63d7b5dd37)
(k 8 17 0x4cc9d88f9672f65aca994d30c5e4d28752dc5fc8f8998aa1949094d48c38c4d8d11e613b37a6889b194ab13d25e3445ac6b4a68f7344bc87ba5ed5b1e0695ad2a6559163dc6552308b1eec79774dc3e4dc9a109d95337c77b1e878266b39432d6708b399f25e2f6e186f9165ad3b0bd9862046b8ab1c626cb586b8e315626c658d12d6e1aee1ae0ab1be23445b5670b1e27635cbb8c33cc3cc718df1566781f4798ab5dc8993b1f22346b96e5782eeb58348f70ea3e54730c65c50c9e947194ab9b631e4647b8ab0ea5b8878c31be2accf1e62a65ecc785396e14e5ed774dc1b6c195714e1f25ace6aee919822d63e46b8f325e65c6f55712229c3ac2d6468f734437c978f32467c84bd6b2463acc317726e1e4a987b8891021d4c31f25b8cf194bf)))))
(k 8 18 0x1832f65fcaf8b71bd33a5bd6b17e28666cd58d71c651c9bb1e54c11a33d7b26655db10cf12f28e55c8d9862f460c918d2aae54d950648f35ec97ad6bb86f8cb13d154538538c35eceb0db0aa1732feab95344c9197d22c1573045791b5dc999a21de1d62ae34cc32a6ca83ccc11f254c91a6626636cd10f918636cdf0999ab44c919532fa34cde9775ad930d68bf1566945e9822bc8d9bd16f50c6987c9335ed7919725e3bc43c550db1924cccd87c8d35ac6f8c30df1ae2f4718c333c6455f44c63c648ce9797a4694a98a730655d9503d46cb58d5ae2bb84bccaaee4cd7d61c4cc7597725e3bc50c8d8998ab1c6898ea1e630c550c31d65f50f0b318655c5dcab8751864d97b14322636ca71a646cde99248d8b))
(br 121
(br 189
(k 7 17 0x9b0649de34cc88998bf22e34d6953432c6d8d31692fcc10609872ce67cc198f2d6b497d29a988618bf3ac2464c4b8899b1eb48db2423ad8b11717e5a5771230fe27c5f861ad29d8a38e10d21fc478f70ba4ec7581d630cc10ceb48770bf23e4487b0fe3a8550b71de30c5f9a629a3ac478ab1b648c69b161de1ec2fd690febb9a21a52ce1d48f9af1a667c8b99d29a2864ec91b1622e48cb5aee06145cb58c59a234d8f5a589)
(br 195
(k 8 15 0xaa22c9b97104bdbd2ac698c92f2644b8ada33626cce8ce98f54c699370c916e63cb98a1ab636d6d11f25e6740cad698f654b69713ad691311925b4324618aacc8b896729a11a714349951f2c78618c710226c4485719e27c5b4988810ba5ace28cacc8678db1a622c4d99113e90aae33a1922fceb1b332e674b6ad21c5304ce96d6646655762c26c4f8648af13e3a82e8d745c68833c5789f50d6b17323e55ca99d73422dcb583844f9362ad170b7345695dc4dc6884f9890ba26c4088b1942fc5b4d98c311a5e4648e14cc458979432da384d15a53b)
(br 196
(k 7 17 0x1a2468a11c233c699371022da36c168e126e5f427d8f10232832e6c44593b2665fc8d1d44cc650f916632c478c7316c794d0af29a4bc338f91862044bc7b88115e3a97e19f22cab850b1e36acc8cf8671ee27c6188122e534bf4dc28e50ca6977344998c31022bc19679c59933304638af1d47b95626234ac58a3a9a4dc54cab92326ebb88bb1e698a98550ca33e50c7b8b330431c7099f0aace93b5ad69)
(br 171
(k 7 18 0xca65cca9826c5713165b4a68a6ace07593b1a64697e33c4f8ef11717e34477b7ac788b8d113e13b1f233d6b0b694326e7347591a3e57d2f226c4f9173040a30ee34c8b8cb2346d8cf13e1d6458c19172d6c58f91795b4c1195990c12f2674a18618c94cd2118b2d621c6789189f17e6088b94d5a577)
(k 8 17 0x6386094d14315e45cd59492f26456d0d716d3057713332a2849b9171124bc5796b60c5b4305430ba26ecbb16b79bd1a638a64cc589994322ea68658ab1b629a674d2b160d1535790ab0d7342ea8db60c54d6b3dc384cb87793719e2fd771432cec593134c30c9985b86f13e5ac989532667584dc4188734451ccb1d61de27c919365ad7717750c13627cef1ee50c99a7626630ca38c90d164c9894313b186324c789f136bf8612f22623259d5b4c105596b22e0aa1d4e0a66a68c113656c9786b8e1266a1860a76578438752422ac54c54c62c579912fe54ce15b423c8f9d659d4d09f1ae4cc5789193315e3298218b2623447b96d37a32a5e1829d86094d4dc8b5a42f22d6468f92da3248b9821c23acb693b1a27144bc6189f1f245cc115599)))))
(br 196
(br 180
(br 104
(k 7 15 0xea8e13322ce1a5ad28636a305370ef11238c6f83acab17e2e85b9231c234c3510f16e48c708f715e2fc699371d5b90eb31c34c34db90c31d63a9875348f8dc93b28667421ce18b30f74ecc322e1c230cda8eb4dc51c5b8af0ea45c7ba9a1561ac5b461a765acce88361d77)
(br 166
(k 6 18 0x28e5fcab1c25b4cf94323e15623c679471b647c539a62ee47d8712f2fc34c7796e1472a6754d2b62c7877a461f2384918ef2ae998ca88b31e2ee62c33c8bb1e48db12bc37245cbb9472463e59533a684d88ea1c265455)
(br 187
(k 6 11 0x17e1543bc2fcdf14e48c8b98210e19448cc117e5786f91763c2f4608eb14e9b837ce198f51cab8e698b36a2dc53a6e17aa19a61565ec5b8eb27635a6acce9a1276a98d5a6e27645c978b763d87)
(br 143
(k 5 8 0xdf186e68b58aa6ac3dc63c6bbb6a99871870cc8f73066f9877356d)
(br 99
(k 5 12 0x5798717e15e1bc4f8e31b6538c322e2ac758df0f70a11865791730e3ac55)
(k 8 19 0x3629d94322e6083e4c128645caf16724654cd31a50aa5ad3116735a7b8d68a1246d5887a5e26645c6f8db4dc4f42fc578751a66f870860b9a15475a661962ac5f8553dc8bb1e0eb1be1d47bbe21844cc7b9990421a62f44cdcd3dad8982dc88787c97e1b645cd31331de918998af1d61b61948b8d31d4ab0a39a60ea2f49993b1946085530c9b0f70df33226de53723c20928b9331822dc6d9231472a64bc2a9ee28e4c44cc608f726d8f7356d1e522e22e6085d1b933c51cb71b92861bcdb18b48c38469aa628e1556716735667d3b059cb9923195b913667db10b39ad5b4758591f20eb6b42a9712ae4db2e06f1de3e44d8d2b32384f08af356328554bc186249173724cc4593b13b35656d472462dc7581166f90f6d4db4dd950d2b620bf2666ac6999f26ed8b5a5b46c4b6b1e5ac1ae2fcc10ce38c708d31d4184b69370d31d4590d421eda863336366998bf1f22ac9789d93163d87))))))
(k 7 15 0x9d8e32262462a8618ef17a5f95b16b04a1ae38d0f1d64dc408e118f1025ad172465f433e60d311865b45ad8b0db45c91b9a23e31c6d9a20cb7944f93d39230c678f918e48c70b2a18626c29ccf02e8bd51c6d8a39f2698bf26e204918186699be2f4919c217a384b38cf2dabe88b8cf1be3bc7596b1a22047089d99f136be86d93d13d38a3097d3e58f19557))
(br 153
(k 8 18 0x1913241bc6582a63e8c33249b3043042a91722c1921eceb28491838c8b18e5ecab15328e11a1d4659866f8bd8648bf156619470c9182778bd1ae38caf1f21c22cc4088716e2ac4588d17e0bf5b4a992f3622fec583a8553cac787097f2e644c7c8a31ae2462fc7f22d4d09226e32c9d86f97e153534c913b2f43bcb716d276a392f0a68e16e41a8c72ac196a68a6b7231d8f05ed6d32aa393b32e55cc18ce8f932a62d8f25e4d9ee0e3064ada44c5b8c319438c7789b2da51c555349d95e2765ec7c9132da2f448c7c97b1d431660cd996b2e25ecc322e1831425adab32430cc18b72d67b8778ab0ea978f93723787596d1924bc3e4979862f26540ba4bd6d1ae38c75bca3e45526cc10a693171425e5ec8ba9a67445d8f1f22ac6187c8e33049b61d69)
(br 195
(br 187
(k 8 16 0x3426c463864891112684cf33a19233c779432b6a4856c5f8ef325370c322e33c7ca5e22e08110629cc91126f8d71de33c75b1e14325e3e44bc619de186b6b2a0891023e4758aac8ad606196629c5f9d633c578d11a62ac8d8d71f25b8418a11c63e419e3258f53453467a922dc978c314914e20c5b94d3ac56c8d8cf1867786c4cd982655375f41c22f47c96f1ee37c778cf017a32a9a304d09561e99d50c2d68b8ef4c45ac1758f2da2f62f4539929d8194d89d553433a1299214e3e44f8ef63d370649d64ec7b8d31ae2ac6886b8ef286224678f70e14ec252dd69)
(k 8 17 0x759372de43c7c98222630c3044598322e44c6b8f955cb78aa11a2246185d1649786f9491de2dcc19131d630c9b875a5e0758ef186469921d6c78b70c32ac9797d1652108917d1b654c44b325a45b4409192924dc5d0c89195b48d931534684a69b11d60ba50cb69b11432ae384ad8bf27a4c5c55a47531c57c708678db169324558f950c9793147c1ae33c7c83e4c11942c8e355c5ba762da6c4608e11b60c90ae609862da674989f22b63e4758c18c32aeb4a9a1c63bc4f8eb1f2534186989923855304dcc927a34c7c96921e6d870a2e55d8f0b69822da2da44ca9b3a2a8e11b11de3ac2da6c46087537cc918690abe2864dc8d8f90e31b68b8c30d8ad23ac752ac38c22c5f8251ee30d571c23e41be1e42e8f93041c22fc3c8c9674750aa845694ec63c29a1bc908ef324a718622c5f8eb4bc9b))
(br 96
(br 77
(k 7 12 0x15cab87c92322e4f8919311d645c524e2a42be9b111710615cc90f71f23ac77a5e1f222c3c8890f91161e444ad26180baab93e5bc2f4449232ae27c6da2e0e33248b94e22e654b78db4bc1e4449861c615c3ac6f94e4bc7b8b492125e5088921c55)
(br 187
(k 7 15 0x17a29dd324617137c75846afa20c5e8f91c6344344538bf1f28b8dd99733a50c5f8bea926956b5ec11a20cef1f237c524be8d1286deaae1863bcb58718d71f22ac30c7c84f8a710e3246b96b1d4df1a2a381ea861f22f43e4ab4dc38c648d717a2f630c53ad632a3e42eaf23453b04194337c4ec9b89b9cd7dcc33ad69)
(k 8 18 0x7635c5b5475a42fd7b16d28eb988917a0bd1ae2246989f2462f648c4489f4ec9b8bf5a47509b8a72862f2654e28bd14ec5af61531a22244f9e52d657c97a86b6851ca1aae54c28c30c7597919e4f41a220c5eb36be8f955d3b09d8c355c63c91afe11b22c1caf250c5e8c925eb6855c51a763ac9b9430758c355c9f25e1461f2ab87ca1e4bdcf1559906f8c90c30c23a8308aa654b68b59993ea55c9799b1debc84bc7b98668a7645c5bd4307587517a3e9b54dc18623425e2b9121e89b8723e4308508f71de34c2f65fcbc9ad6c53b22e48c735371f215636c508bf2e632d2f195b95a437cd69172a64bc36c978aa02a9de5ed992da694d69175a5311bc17b306b4a8e1f236cb5a864bce28d898f22e17b54d694c51f)))
(br 189
(br 104
(k 5 11 0xe31d613717e1c23bc5f85f34c57a9a1c626e4ec5f88d3dc48caf1d56933204911e47cd323236c55)
(br 188
(k 5 10 0x54c7c8b71b60d260c5b9a650c8447b99b1a638666ccfa86b68eb03dd5322e9b9c562d4d)
(br 181
(k 7 14 0x5a54d3722d24c45f923362638a69d63722da638558ef2fc5347bb1e29a75aa61691d64c463a9a4ecc30751694c4d8a3e05391a6488317a2dc61861a361a62acaf17e3e475821e6ad4d31e578a699d3dc5f82b93131e2fcd35a577)
(k 8 19 0x16d147316b493117119b2ce63ca39210ea4c54d2fa665b115316e1be50d6d28e19d0e11c636d134dc675475a475999654362cea761be48c778c30779862cc418a731e16629c41afa2fc918ab34c37c71837d8f17ea69232bc5b8bd1f23ac1ee28e50c6ac3c89f1ee648af17e63cdf0a33222f4538af1421d67853730d4d14714726e618e117a38c3564d8a33245b92319d29a5f8eb0e11f22f45b826c5715e63d372862fc919a63a8ce93b2462aad2bb8719571f239e1559d1913361e457b621710ea5f59d29a9883e4d68db1c24c4ccb1e56c5f850d692ae48cad8bf5356d0a99362be5c4c92462dcc797d1b66e58b16d37251c53451ca18bf34d69332ca82acd30fe27c224519be15e9b831e698bf15e9b967286b49235dd17))))
(br 201
(k 7 14 0x16b1be63c708698a396b2eecb92f31e27c6484a4848d8909991a28145c5a517140a5e8aa2a64bc4f8698b713e2ac688c709b13e3e4255a4484b48d12762f4284698d136c978ca93723637c9093e22c37c978bd26c551759d)
(br 188
(k 7 14 0x26e5dc97917186464b68a394316e32455cdb0aa4dc5f9ee17e4bcb68eb19b2d6618bd06d8e31d4ab1c24582fd6d1de5ccd59432ae1ee9b91962c5b47096b25e2dea198b18b22e30ca38b74dc7795e0e123e23c45be61831be3e58f76cb58cd97334247cc898b11f22d4306db5662d3734d4d)
(br 104
(k 6 13 0x37c329912ae0bb91f0d32ee47c693848b8778ab1b65ac759862bd4d0bba8e4dc5dc5591911aa18eb2763aad2664186384752fa464cc8708ba36c55)
(br 202
(k 7 14 0x16d3721de51c5591b246bb86d9373ac5c4b99472861a648c7cada28629248cb598311b28648c5fb92698f95dd570e11732d6a69830e10aa29a328b5b4a3ad77091a9a29a3a85532e56cc193631632426cbb9a61d622d7308b0ca55a8618643c5f843c758bf1dea68ca1552f0a196f18f1dec5a9a2861559d15360c4595b1d69b830cdc8ef362cea76b4999)
(k 8 19 0x1b12da2d67586f88d1862f4a391b362cc8699b11bd2363e4f28c7362c88bf943246b68b58df1cf0df2e64ecb591f27cbe8ba6c59955c5acdc8df2b64f49b8b5a9a6c45b4a69b1644674a693d07197f1be6659b2e655c9b95b45c4c56b63c0922bcd58c30aacea7660c1ee4ec9785d28655c2a8b5b722359d14318f4dc978d316b0aa7784bc75246dc845d5324655c61936a683625ada52da48d4d3321ab16b483bca38b717a3e46b94d19e2acaf2462861862f47c8d71de20c5f8a193629c51cd2ad669aae3ac26e6c4c79172da5ad4d19d29a1be5ad1914d5b4cb8d898f25ed29232867b81ec419be35c4f8b71964bc4d8cb95638c2a9172863065aca1a9a578644d598331ea39231473062dc91a6e50cd35a577)))))))))))))))
(br 154
(br 112
(k 8 25 0xca4445c97f24607392363cf28d735e724e89b3644bb97f3421ceb7a9a12331e27d6d54cce8584c38b7324658eb0c94cc458d313745d3f04d99235c458cb33a1ce8b8738f71d62469991761c6993755c324a382bd3348c47d732264dc69ab604794355ce6a2e54c89abe22656c9194717d2b638c658db1625cc4faae1629f84456d11e48c558cb2262c55f172b58b69531ce27c0b123e4b8e71944faae6184dcafa2e5ac758ab26226e186c096d2be35cb593155c91a7a3024f49b9172be07d56c328f74cc988989171924dc91aae29a17cc399d44ca1)
(br 92
(k 6 18 0x758db1a6694bc85d0da2143ac8d14230c22655cbe8bf29c8f8cf19635cb58d3186186999232621331ae73942ba919)
(br 157
(k 7 16 0xfa33c4583dc350ca284b69860aaae2ab93f2f254c554f297f3463ac7193f57c3dca1ad656c5f5610f724623260d8d1e239d6d0718e75548795b44c26c5097126e5f4539191922da5847391960471b7a1e23ac538e34f4c1)
(br 159
(k 7 20 0x19628c5593721e38c7d27a0f11d632c718d726eba9534c44cc659371c635c4cd5310f5ac29ace98d36ab99190b58a12324cd5331ab78ba9372323c5712bec081c675b02b08af96f26260c9b9192b63c414e75931146c393326c1e2c882fe32aea3c5872be13139c7897e22e6988d2320612beba8f10612fc539921b654caf8744c8873a62625cd0c2bab1ab682be584d28cb36c4f8b1604196a995f1c62a65fc509ae4c5755e44886b9312bc5d4f7)
(br 186
(k 8 21 0xaf8d73125cd432467395709f1462fc57822ca196f1766b9571d616f5b55339c918f74cc28623cb694d2ae7389f23e3dc578cf24607d2da5345785b1762da648a339c7b99d4cc4cc5d8a1a2655d1761c4cc19e57c9f2ee3e953246b58738f72661234cc7b96b2a61cea393d35ca10a1ad6788ad91f1423c44dcd19172469e8758f10eab69610e70678a71e29191f5b475847cd733a3ac7897e246658a13161ce22c8f8cb1b68b93755c9998612323e38ca1ada113286284ad8adade28c578c339c918f72fe99af21e224634c4591127a36d6b19126c6b8eb0cf2fe26c658a31ce3ac6d91f30c39c7597e4dc50c8b89b26ec389b92317e34c6d8e718726c6b8eb32531)
(br 188
(k 6 15 0xaa9613022aab685796130c58587073b025ecc38458715b55f15519d5b4d32b65f4509471231d67940ba27c7b97f1863ad132ee2c443c58b02999212b660931)
(br 181
(k 7 22 0x2e656ca395f0a73ac789310cb242ab9a50eb2de55cd28cf22c44c7595f11a2c4919192fa3c59930e34c3c469987332bb8898608f13ac5849893d1a648c8caa6c08911312bc4c4789420db15e7597e3dc2daa39870cb18e2bc559d63dc4c5231a62848993330c5c4a191327a1573062c489ada584a193d604d7)
(k 8 21 0x1b61fc519770f62ac698cf1765cc4f53724655d212b63c457c584e696d54c5085b55322e4dc75aee47c2c254c9e8f1605471872a6b995b09e8f7304c58484bb5dcad8c595b0d631627ca99362fc2c91f09e9ae484788fa1856d0c19e2988eb0d712e48ca68bf2421d6535a322e36ccb55c22eb693123e0a9b1a9e98332244c7b9422a63dca395b35c14235d571b157cb095360416d28c588f7242789963ac3dc758af1e25fade618b882fceb19233c91957484788898eb1e2c086b9132465f49e9714c434c32ceb2263dc346909ae619172643ac2da48c4d92155c3ac73aa650c45d472c26083d8ce22c1d69095e11f61c8b92328e55cdb1ee5386995f38c0e36ac4697f2bc458cb1ee48c3dd472ae1ee246b683aca397f6049187d2aab09572b6608739e21ae43c739861d61ce3dcbf9862c2c397b0ccada5356f071a425855b54d33))))))))
(br 186
(br 66
(k 7 14 0x48c44c57a2e58cb5819b21c9799eb59133ca3acf101ce3bca711244ccf4c4226738f718e33cb950459c2e4518db33c778c72fc38c7599603e48f26c5f88b95e1bc658ef50445c589530de329a619e3ac638bf25e58c2fc778919125ecd30eb32d55)
(br 177
(br 97
(k 7 16 0x34635ccb8d314726e34d7b1d606f5bc752aa38454c971b12d259c9b8a99c233cbe8708c72fa3a8a9aaa32c78a5e0f62ec8d8eb26e578378d71a35b45c8f157c57c3a9551c25ecd18d7a5e2bd6b0d31ae1d6b683ad3116d34648c8b0f71f2b59671ae2e4650e71d660cb592f554bf)
(br 181
(k 6 14 0x1311570fe3dcd714e2ec236708cf31c758f10f12de57d231311e248ccb9a331665854ca392f2ae7c4ee9fd384f28b9131554db06b96f2261eca98de2c457c45883196284d1955262a09a61972f6554eb1ee3c4bf)
(br 204
(k 4 6 0x1e517d2ce645b30c19a739c78b2e11b65d55)
(k 8 23 0x51c9198b12f1261ec8d8b71421b335c539ab48ce126226265c8d8ea1c22c29191336235e44db90cb855385556344bca39233a66d4a18f12261b473b3e64419e36d971961a50c58a136c738ca4787538557032db9362154e13ca0a132e35ccb23624c7531c4c44bd690f11a66395e0cb35c508f128639caab420bea5e55c9b89794e2dc5b4e7022c4985e709422fcdb19e32c384be9a11ce2fc7568c31a3e4c992331e1d4d73161555bcc58c588b2be26c6b8e71b35548f38553029c9718d2847b9372d255cdb06d8810de67c3a8c71e2b686d8e720c8db1e2be4dcb7aa60e13ca4c58f33e918508972465b8cf04bc89953384be92e33c789230d7584cb3423e8cf8e32d21d4698eb5c41d62f8af25e08b35c698f72fc284418bf32c32c25c719711f4498a717e3ac652e43847194312e1ae2bc3aad267cd095718e2465f87d1721c26d4d08cf0fa2e4698bf32d67))))
(br 192
(k 7 14 0x2fa51cb59230a995b39cb59ae1d334ec392f2b651d13113136788eb1171de51c699612b69b835c658db2b654c3f93745cb583fa467083c4c49372225acbe96755cc317d29a48ca186c4a18bf694ab8cb45c6196b26215329a3e86128e1c230c5394739c9196b28448ca19e22264dc908898b917e508f134c75)
(br 97
(k 7 17 0x12f1b648ca096b15e708cf1a61476ecc3a6257c0ea19ca39671471a6988de27c3ac7b8db32c678738eb2fc77aae0972fe67c558d328e54c579c28d834c4396755ca392f3c490855c48c699993c4504978eb32c3895f2ce28e738ca4856d06d8f70de30473b765346995f34a48413e664d28ca4856d1212fcd7)
(br 181
(k 7 18 0x2aa8993f032ce144ca38cf017c6586f44ce134cb68bf1de3c55713107b97e1f4b38d328e54d5718d4fcd71132824fcaf034d572ce5c4d8a825f428248c698ba3297218d21c579b332e17e3c5572465eca3943346b4855c9f94338c50c56cd31564bca993f38434c559722fcb68a095348c78b1648455cb69532422fc9785527e3c4eb)
(br 117
(k 5 12 0x17d1372fad78ca5544989f2864c46649b84999f2623bc4f9532fa51cccaaea08f1)
(br 107
(k 7 17 0xa19bb194c49671a531eaa95316918e2fcb793f1f298857cb099b0c2114b38b4a9a6989f97e39cad9535b450cad87397e5bcb395348429a56d9144c0c591e70aae2ae61c3f95315e44c918332724c4b1eab9690fe48d310bf0fe5c8ca3162623859b196534752be06e4d0b06a39b75a56d0aba622dc8b95f2a65b56f0a38cf17e57cb08ca0caab95359d41)
(k 8 23 0x43851d5f0fea08e733e46c9b8b09552fa54c59c5b836c4faae508752aa54d410a6ad256c5395348c28223c8b94e2d24bcc494234d371672ac2de38c9b28273b1607d0d31ce5ece117b0d317e3bd8326c22e5ec7898926c34c7397b3845555c2ae46cbf97b36c4f8f11de2fc678d3194504738db2f62fc788ea06986786d97ea088aab8ef0e12823a90e1831960a13626d8d317e33c65a82ab9875bc9192f05a46545ca38f14fc55c9f91b2863bc38c73832d5718ea094d385674c459cc59a50fa48c989a117e0d338471a360fe59c7b91b11b32c2be54ce148c6449f8c139c788bf0f148467857ca19bb34a708cf17e698cab6846c652462da44c558bf1de4c42ce658bf1ce32a825c85053126e2e49091b0e11411e23a95550c3c53f2ce56caf))))))))
(k 8 18 0xeb5acdf885049875282154c33c48b85acb39bb1172d65ecc33622fe60cc4a8eb4816b7fce9917226c49a12f6c6aae31a18639c7c9a665c779875bc31aab98723654c2aa9a1e248c3c4d30eab62155972221a6a6ac62c66b434c26de917b2763c477b5a3ad690e71a660cc792f2d2c6846ccf53439cb1b425c48519d5053119d0d32464dc4db162767a4e098d5ac31ec68c738a4dcb0b0e2d6a6830c97ad6b189196f1231564bd6b28e45db13843ac3aca11e235d21)))))
(vacT 84)))))))))))))))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

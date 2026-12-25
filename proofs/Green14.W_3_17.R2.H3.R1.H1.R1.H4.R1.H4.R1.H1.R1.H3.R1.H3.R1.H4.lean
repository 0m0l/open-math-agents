import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3.R1.H4`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4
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


private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e0 : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e0
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560 * l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560 * l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560 * j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k, hk, hfr, hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560 * k + x < 560 * l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560 * k + x < 560 * l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560 * j' + x + off = 560 * j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560 * j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560 * j' + x + off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k, hk, hfr, hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count + k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560 * l.count ≤ 560 * (l.count + k) + x)).mp h
        exact hfr x hx (by
          change Bit r.red (560 * (l.count + k) + x - 560 * l.count) at hc
          rwa [show 560 * (l.count + k) + x - 560 * l.count = 560 * k + x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560 * l.count ≤ 560 * (l.count + k) + x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560 * (l.count + k) + x - 560 * l.count) at hc
          rwa [show 560 * (l.count + k) + x - 560 * l.count = 560 * k + x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n - 1) (by omega)).mp (Nat.lt_succ_self (n - 1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n - 1).log2 + 1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560 * j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private lemma stateOk_land_fst {g j c s} (hs : StateOk 279 g j c s) :
    Nat.land s.1 (tiles g (low 279)) = s.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (s.1 &&& tiles g (low 279)).testBit i = s.1.testBit i
  rw [Nat.testBit_and]
  cases h : s.1.testBit i with
  | false => simp
  | true =>
    have hi : i < 560 * 2 ^ g := bit_lt_bound hs.2.2.2.2.1 h
    have hq : i / 560 < 2 ^ g := Nat.div_lt_of_lt_mul (by omega)
    have hr : i % 560 < 560 := Nat.mod_lt _ (by decide)
    have heq : 560 * (i / 560) + i % 560 = i := by omega
    have hlt279 : i % 560 < 279 := by
      by_contra! hge
      exact hs.2.2.1 (i / 560) (i % 560) hq hge hr (by simpa [AtBit, Bit, heq] using h)
    have hM : Bit (tiles g (low 279)) i := by
      rw [← heq]
      exact (tile_bit g (low_lt_512 (by decide)) hq hr).mpr (bit_low.mpr hlt279)
    simp [Bit] at hM
    simp [hM]

private lemma stateOk_land_snd {g j c s} (hs : StateOk 279 g j c s) :
    Nat.land s.2 (tiles g (low 279)) = s.2 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (s.2 &&& tiles g (low 279)).testBit i = s.2.testBit i
  rw [Nat.testBit_and]
  cases h : s.2.testBit i with
  | false => simp
  | true =>
    have hi : i < 560 * 2 ^ g := bit_lt_bound hs.2.2.2.2.2 h
    have hq : i / 560 < 2 ^ g := Nat.div_lt_of_lt_mul (by omega)
    have hr : i % 560 < 560 := Nat.mod_lt _ (by decide)
    have heq : 560 * (i / 560) + i % 560 = i := by omega
    have hlt279 : i % 560 < 279 := by
      by_contra! hge
      exact hs.2.2.2.1 (i / 560) (i % 560) hq hge hr (by simpa [AtBit, Bit, heq] using h)
    have hM : Bit (tiles g (low 279)) i := by
      rw [← heq]
      exact (tile_bit g (low_lt_512 (by decide)) hq hr).mpr (bit_low.mpr hlt279)
    simp [Bit] at hM
    simp [hM]

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advanceFast (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let M := tiles g (low 279)
    have hadv_eq : advanceFast M fuel s = advance M fuel s :=
      advanceFast_eq M fuel s (stateOk_land_fst hs)
    let t := advanceFast M fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := by
      dsimp only [t]; rw [hadv_eq]
      exact advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    have hsplit_eq : splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue) =
        splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue) :=
      splitLanesFast_eq g' (tiles g' (low 279)) (clipped g' z.red z.blue) (stateOk_land_snd hclip)
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    dsimp only at h
    change trail rounds (g' + 1) (u.lor (u.shiftLeft (Nat.shiftLeft 560 g')))
      (splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue)) = true at h
    rw [hsplit_eq] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectCompact (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectCompact_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectCompact g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h + 1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private def readCell (table : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, bits => (0, bits)
  | fuel + 1, node, bits =>
    let entry := (table >>> (21 * node)) &&& 2097151
    if entry.testBit 20 then
      (entry &&& 511, bits)
    else
      let child := (entry >>> (if bits.testBit 0 then 10 else 0)) &&& 1023
      readCell table fuel child (bits >>> 1)

private def unpack (table : Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, bits => (0, 0, bits)
  | height + 1, bits =>
    if bits.testBit 0 then
      let (cell, next) := readCell table 24 0 (bits >>> 1)
      let (left, leftLen, afterLeft) := unpack table height next
      let (right, rightLen, rest) := unpack table height afterLeft
      (1 ||| (cell <<< 1) ||| (left <<< 10) ||| (right <<< (10 + leftLen)),
        10 + leftLen + rightLen, rest)
    else
      (0, 1, bits >>> 1)

private def cellTable : Nat := 0x1000bc800281e478e00156789e1800374002ea001cd000fe800159dc76e00039001063b2ec1da75e001d7000e3800824000120021e749d1800739d073ce9b9d000ff39ae61d472ceab94759c93bae41de71cefb8c781c580047c002d4e1b85000c380021c003b2001606f9bd8001d1bc6ecdfb75000c9372dc1c06dce0b6c711b58004ec0015600097000d9362d81b26bcd9b5d0005b8001540007a001df00002352d41aa69cd5b4d000d134ad21ac68e000ef00038800221a067cd0b3c6899d35ace40037a0013e669998002c4000f8cbb2c661958001dc00388c9b2500087322c8400268c7b1d0004d8006998c62e0017a6298931ac419461ccdb0c6d18580039c0033a000da60981306c04001820005c5f97d8006097c5ee001325e979800349785dcbfaed000b780029c0036e001f1001038007d9705be0003b000172dab616e5ae0022d000082d2b440044a00000599652ceb216a58e000430010e2c2b0400028afabc5895d2e2ae17256cb9ab5000642b2ac17455e000e85595580047400342000ad000b42a2a815253ca9a9d00088800624002c8a5a945314929aa415451cbaa8c611458003ac0019600053000cd282a04000f09fa7d000c227a9e1424eca1a75000d48003c9384de000b9000228000a4000a099a6500033262981344be000630001625a9640012095a544b9298001ec003a093a4d0004524a9212848c9aa444d9212729040026e001404791d80057c00146001950001a8006411845c8ca2c469152368a11c44e0011b000628007540022487a1c4410d2228611242c8fa150007b800294000e6000250010120a8240042881a05000f7800801003fc809fc418fd8001a0fc3ec839f5000a31f27c1083de000bf0004e8006b0f43cc7a9e5000611e2780f63be0018d000981da76400372000983a8e91d6744001da000ae398e51ce724002c6000f90002c8007a8e037e001ec378dd8001f8dc36c709b5000701b26c0e235c719ac3b8d52126a14434e000f5000d51a2684002920016c338cd19e664002fe000ce328c9800204003906398d0005918a620c830c65985000bb800678c02fe000cc2f8bd800814000820020f0000d1725c40042c5b96d000198000f8b42cc5a9642e8b1176584003c45795d000a515a564003a6001da2a8a9800780a829c5594d000ad14a524002cc519442f0a11825040028a00093000328001809c26c4e9350006c1324c09e25e001970004612a4a40036049925000368002389023e001702388d1224609622e0004f000fd112444000184390d0001b8001188420c42905000f38001a8801fc408fd000418000c07c1ec3e8f5000268007cc000943b8ec1e0758007d0741cc3c8e50007d0e238400214378dd0005d8006386c1ac368d5000c58007a4000de00019000e50ca3206618c338c5000680c23006817e0015c1785d0d22e08a16c4f8b5000a18006d40025c2b8ac160558004840035e002110002d0a22805213e0014e1384d0a6264002a600122128490962405411e0014d000e008a224001ca001dd000e1082204000901f87c1083d8003f83c0ec21875000638004e4001e01b86c0e0350721a0460ce000b5000540621840034a00119000f205a1602e0ac17855000c080027c0037e00221001138008a02408c128450010c042104000420001c0781d03e0e4003f00d8350002f0320c02605c1382c0a01580045c0010a001ba048110260801403c1481d000b98002f4001280581403009800664001bc0380c0200501a0203200c2c80434801

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(vacF 130)
(pb 3
(brp 135
(vacF 135)
(brp 126
(brp 180
(vacF 180)
(brp 200
(vacF 200)
(brp 190
(up (br 198
(br 178
(pk 7 20 0xa17d2af4a21135f14531c8f2fe343eb7c6a18af1da53047cb75d6aa309ab3f2eb3f86c10ef1a83f437f1cc1c5bcbcb0ed82b58e55b086f969fde81432862586f5bff5eb8d59a6cd51ac895cf0cfeb7864bffb43e4fd5f8a66ba7f7a39063a102a19afe23ffeafd7bde0acd1fb676ec9e2bf14db323e2403171b50f3ac406197e15a5b6896b0d7e53f3faf5b2bf51f)
(br 176
(br 186
(pk 6 13 0x1f546917ff2eb1e56685438f935a8c53020fc31c4d6558ac6ba1064d629e2832ee03b2bd)
(br 202
(pk 7 19 0xf3dcfe897335aa6799b036c8550df27b3e5d6893fb98146cd9acb8dc68bfbbd0b24ec9ae9e21bcb6465d6052ba8dd6377f0656fef5a749a2006423185b6546326bd99e5cf758aa1512796cdde8941f96f795886f18c2cd7e277bb8b9ade22a7b6e8f3edd66b01b4fb89414b4f2fe13545bbde2166bb67c85777c3131a4e03d980ba3fe205d1bf)
(br 210
(pk 6 12 0x712a93dcafcfe0674bc5e453736ce6ceb5a3e807cd363590abd6fbcaad7eb7bc052b9d25f031fcbfde6b1227f2e196ccd70c6278b7949de6ff14bf5e9de036d00f995455d9d1)
(pk 7 16 0x7f13e657f7ffade4d6798635808dc7f0339dbd7bde0693be49db37e7595de57eef449ff4403d29b1bef2fe6b8a6e63f80b5eee034a2b47d366b858eb717ae0a2a9adeb82d0c34487f51e8f9f5cc018515e6b50c2d7a89ef0d70c16fc3acb57fde944295cfe89d1f1))))
(br 186
(pk 7 17 0xe46eee35907dce6e2e63dd80b9ec5456d60cda3824d6ab25f142aa838e35596c8d2fdcf491ebd091776ebcdef6a8e15456c54363bf8ed0de6de9ab05a93aace55e904b9c55bfa3cf2eb0d55c13a6e4531b387b2244ae5af3dae7bddb)
(br 184
(pk 7 17 0x1282112b0dc9e412ff939557315b58291e7f34584da3fbfe17aa7795cdf0536c323f142e2f9b3610c9cf3bd3c2b369fd7f4b1a6391efd3f58eb5cef400ac5fa37276f5e5defed11a37b2d8a8756d9)
(br 160
(pk 7 15 0x19cfbdd64f15a3f5e8caeb76bbc0363f327f10a639050a66d1c87c040a120225d87d7e097110b6cff81d98a1d98d283928a1d9bb8a7ff0858e34bffb3016e443ac95e50829a76ec40363bfeb92e484416942c1d0493e17fcffdd9ffb38ac0f28e442f3726d7d4566b38716189161f1769ff87ce00ac57ebb86c2e95f)
(br 157
(pk 7 20 0x27c693509b35a371cf41a323c1aab6eb1437cfa2b7f610f62bd1faaac5477d28e71f34fa0e23e0812df014bc57bad85a4b9733980deb9baff6c5ab1733c6fcb137ea8ee191a5a21731b9e37f158520e6155f8de86d0de6df1af3e75c118adadf23c8c2ac980dcfc40b0af83caa301b93490f36a0e0d07d03f2a903cdb853e2bdd6ab86fd)
(br 171
(br 118
(pk 7 13 0x63a1b444344866ef6691c420ca195c0cd14310ee5ff0563d8a71a37205449c7ac7fe8fc159825d6d1bd5a050853843190490ad418ac713fd7ac74102912eb41d8eefb68fde57a426e4305448d)
(br 202
(pk 6 14 0x74dc86ebca7735ff686912449d6c214848f34e2ed9b6d186c71c447ed98747f41ba8ed1f71f8e63754cb5121ae3ff)
(br 188
(pk 7 16 0x1fa0cbca24b422e61a7973c74317bfa892cc53ee562892719512b17e912710893ad18ffac575a193bca24dc1944bb4bef1e6379da04fe84f8eed1a6ee5775ac5b5cdc4137a1a899f0b7f60bd716bd80deb85)
(br 212
(br 196
(pk 4 8 0x86e7ba897541bd0cdd84478d)
(pk 7 21 0xaabbdb93d9ce6d8e69d10f353f560428fb96f286227d225f2b93a4362d981b1f144a862b97903b93e923de242b9790363b669c2fcc3a53af5da372de50cbca256f697a896891e18c7e00cb49d4490bada2695e8f6ed056890dcdf85ad1610d218675b0b9822755ba9f3700e28b49d5f808d00d7ee77bfa3b5dfdbf4350c242dfd5fa182c1))
(pk 7 16 0x12b6b9f893bacca3777bd2f411fcd2c2ba5a53634b1c6e882bb9de81907e32b6b98d14ee65779c208b76e7b42e79a23cd2d9ba745daa3b1f150c75434a386fc56913ec73776b9defe834b0dcb796f5dac543156e6eab0de91eb9d113e6ee7fa89b1)))))
(br 175
(br 141
(pk 6 13 0x6acc1450ddb7fc7ef381ed1bd20fc2869bf71ef7c4157458efffea8de20a7ebc947a3627fde714b958bffdafadd)
(pk 7 16 0x3447fdb6dd76f8857d4123c37da2efed4a8313e45c91e37015fb4553f6ede906d216886d41fc6f429d2bdd92e748040c5cdee391205479e7df6cf80f63b47f4107e39f1ed64846bb4473fad909404d9a6bb65550742c550b73d30cc776b448968f943e7))
(br 177
(pk 7 16 0xee348322559b4a01ad5180828d0b5624d4f41db20a41db2b11082df869fd6cf7dd3649c42f20a37c4a396cee95c07b95e01afca3b4465159a2688cecc0e7b86566b4407f7140bcbe318334aad1c522b1a41c95b2425c77a15f8bf5cb49c6a334503b3050936cd21a5a30bfd0fd39698ac128af0d34ed825a3b250a16d91562b04dc9734658a8ed138c2e1e9)
(pk 7 15 0x1dceee3689cc11edf10da71b9a45ba0afdbb6d1eb5e90f48508f7ea7dcc1dbcf0b7d3e42140adf9661ff9b609d9e95f04e9b018a138a6c9dc62abb62b41c842a246fa3cb9894b0ba9405dbdf14a8fe915ecf48d))))))))))
(br 202
(br 176
(br 194
(pk 6 17 0x21128deabd20fb54bac8b19bbd7606935baeb8696e6e2d96a96f8521ab80a576cb41b673e3d0cd1e89)
(br 182
(pk 6 10 0xa833f96fec9aca335c48b1b6afd2ce77d152d9d0ac585ff719f64d149a6cb5e16db58c156cf3f1)
(br 110
(br 179
(pk 6 13 0xb4e2e7b1452932bec9e454047790bc42c316895de0afe9f015c40c232e71f0c9de667f0523cf103d1)
(pk 7 15 0xe2b13cbadba0cd74b64fe9de60fc0311bc9fc4abb1d20add6c9fc9f76d8653da2dd69814f20ab16d030f24f64e20a8b22ccafebb5a792747f6886aae6715ba2c6e08f58885e2e2fe730ad15bb6f7866436ceea7c3325768ae0a370deb1ee4f9e55d2db25535dbfb04247add2cccd99f26b75de6eb6619a206d71c45bb20a6cd880cd7c5))
(br 184
(pk 6 17 0x6b050338dc4e9407b93f01459718e215caab582c323c6638f78d6ef736cd8819f24d052b8cd6866dd269fd6fec30f79ae2d6e051b3437c30d19c5ac56eaad96d)
(br 188
(pk 5 10 0xd68fdb20efe5c5aa779573e236a3cd9b1033e4f69b2d35c3616c78b)
(br 112
(pk 7 12 0xf177759ac2123d548591e0523cffda3fba5a26b19a58c799e46b79896f8be057d4b4fac744f247887e23f4555b47f1c4670ff1307e6be61fd2c7974512d99adb6dc8921a2766966b756668a166b44852ab5c5caaadcfe06e6b85efae619216b7610ca5f93fe8b66e78d)
(br 157
(pk 7 17 0x116140b9e5a056b8d991e7f33f31fda2250537073ed35c297dba335bb7c85bfb418fe2535cbedd2ab446f13b66d8bc8b90a47e16d308640af21ae2fb954021bc425cb75bfdfc61916a36882bf8d)
(br 154
(pk 5 12 0x23f5b93b5e0a213bb664c5bbafb44a9f79616d44b98dcd7)
(br 90
(pk 7 15 0xaad521ba276885af26c676f2ac6bbeee603b221a3fde51382f0ce9e430b33a9a3149d8e28daa6e744c78590ae2ccc290b276b005470c15ecd92d0cbd9b7c9ae6b8913f029adb30fb92b10937a6e7ec03b32d1adb32dbb71)
(br 117
(pk 7 15 0x1fd37dc67067710a45e359fd621bfb867173fadd46ee660cf0ba9b689b0e88c6b39b26892ea32d2253908eb013599d9d10a8f66e62d6cdccd68b366056b9febc0519db335cfc05b11fc6f35bcb691643dba3302bcb6e16c9b8d60ac289790ded9b6442d7)
(br 102
(pk 6 11 0x1fdb25c671d237518cbad8ef20209a7e8b4ea78ce376c978625ee632577488b0cd132f26572eebed)
(pk 7 19 0x2708fa8d16fe966b0046f164e9b0a0dcc85abd1788f973542896664d35de4379acce128d65726cfc8b4fdb411c586f44b5c8b749fde5a23438ba59d8b6c8132e43374f5d8fe458cf36d905c32c74d90b4c6716ad94fca7f93549a76cc1bdb20a375ac9a7f79266e18fdd36ce91215d627ee3a716d9813cb5482d1c3))))))))))))
(br 182
(br 204
(br 157
(pk 5 9 0x3fa190c94773704ee9c6df1c89a4fb74378644afd7f1a7333)
(br 152
(pk 1 1 0x5f)
(br 173
(pk 1 1 0x7f)
(br 194
(pk 0 0 0x0)
(br 122
(pk 6 14 0x37b80633869eddc6f9d54c630dcb7a0c178df20c4a1561368df7e639943341f76ca33ef1e0d5fbb5ccb4b8e72cd4fd28e428a4f81388556273044721f30a7c5d6c3)
(pk 7 15 0x43dce394fbfeee017744b1cd90337e97a2fc8cd8e3086fa7a7c2bedb433afc44e762cbf45fb639b9b369bfe449b819b35f9abc9d73e682585be6676a24d3630cc650ca8c6669f10bd683a192d7fde3cdfc25122110cb9dff6db66a3a2dfc6e895da5f57336f8d))))))
(br 156
(pk 4 11 0xd9b01fadd16fee90fee971b193a78ed8766b)
(br 177
(pk 6 11 0xd71dda716bf37733bafce5c4710482af3472655a1aed2859c049419a50bd98395fa8334a162d128a9e22e12f70ff9d9)
(br 183
(pk 4 7 0xd69d4f8967d4fa75c41954dcd2f643b)
(br 195
(pk 6 14 0x36404b35dda28d9ecf49418249a74b5808b6ec43ca9697b66c74ea515c8aac6718d9b9ac45563ef)
(pk 7 17 0xdb0cd0d690cd1e551c32e651db41904a6fa76418b1585be1a5ff5ff8b6696e64b37518110df9a58badf213bb60942fa6c4748caec121f9ab454d2e9b18b065bbde3f9ae39365166cbe9b25c1db658fcd2cd3470aa16718d25a85876151c95d35de0f0fae63777065e2914597377bdfcd61f))))))
(br 188
(br 144
(pk 0 0 0x0)
(br 210
(pk 4 14 0xe47e5189b61a58549c4f123338dd48f2d)
(br 177
(br 161
(pk 5 9 0x3012a982890d6fd6397c0704b9bfdc0267)
(br 184
(pk 5 7 0x8b1a5fea30910b393a47349c7b81baa4d2e76b)
(br 133
(pk 6 16 0xeb043b062910d0fe6b21fa3ee7a16fd821d8d6457a55e5a91e1622f8b5f2862859d5e25ad9b8b7dc6e08123b7eea96d066bc78da44d69c44b75adae39)
(pk 7 17 0x53eac8693433a2f611ff7941d8eaf3443f48e1895dd66bd1f6db9eff7ec11121db7fb86e5aeb26ab39c8fe393687c66c2cc739e120764d2393f719a611c9fbc6d23985cf71276b693b436b8dc1049c7a8e5d66b03bc2093d934e46e8e5043b8b3710b8b789fc6f738dfeea9))))
(pk 7 16 0x4122d6e4e1374f69abf71f4d2334246d06e92b360a58cd09f3adc8f2fd40bfeab8fae733b4ace72e961f50b821141ff5758cd347119bd2168b845ce570fa24370da1a4f17041203ee603825cace66adc1951bc4e70b2d1d7c86f831244ba8628be97f))))
(br 194
(br 177
(br 184
(pk 6 12 0x45938be550916a04b89dc5c049383ed6766df81205cfacc1aeb8da08bbc6e6fb9c6e1f21673ae965fbb73)
(br 157
(pk 6 16 0xe5124e2353c89f7d4141f5df714af15daadf9ba44cf855eaf1bf0222517dc260b7e6eeb17de267)
(br 155
(pk 0 0 0x0)
(br 189
(pk 6 12 0x44a7c25843cd76b09ca59377cc2b96c95505b47497faa8c9b763a504aada4d027e6aed84310d57084b3559c32c501fd)
(br 151
(pk 5 11 0xe79348b9df889f651cfac3c352246bfee31ded87f73706fdd7ee7d24d)
(br 142
(pk 4 6 0x7355272f8da1bdcff)
(pk 7 17 0x2a82b67a5d40df1f2ff4babcd0dfe96e8d2b912d727d37b261364c2d0610b646eabd2da257eb286d7386b297c049bf76fd6517eca2535c0fa40ca37a55504ae9a6c99c897e9bd3c0245887a42efa88554eb12d92528e366a8e912b8deaa255f88b55e96d3a67c2736f50f912e922442eb84b92558f7469fd78f73a51274b69d233f31bec225eab97395d55b2fded)))))))
(br 156
(pk 5 11 0x753b40f39fabbdf5cc06067bdced99f417885)
(br 174
(pk 7 14 0xed00ff7162513281ee71ae620b2b68dfa84e13bf7304a8fa97ea3f6c719f7c35c34dbed6a904233556d83dd57d3480f95dfeed207e7d33820d9fee171bb98ffbf5182496754db1c51f563cac68de2eecee33a8c07e2735d8dc3595507df6fceb735f810641f9fef)
(br 144
(pk 0 0 0x0)
(br 204
(pk 6 10 0x42d465502e043e5f044dc59a556e93a8c06c2156169f0461bdc44ec603bf1ddbf4a27274080cb8d)
(br 141
(pk 5 12 0x37dd51aace714f97fa835d5be0f3a8bb683ee7)
(br 153
(pk 6 15 0x46717d4f8e7aaa7d6e0927c9f7010988d769b39c0f13bcf025dcd47d5d27700b9c9a8d34d7)
(pk 7 16 0x9a06f1ae77d39c9a0d0229b3e012f6e762bb49dfbe9249d2fcdc3ec2aa1cfeee75f97c7d6f8123a37b08db189a1a0900f4d73beedb98551ba8e9a6d27c1201e37bb5b34b36514acdacb989408da0dbe9f1bc6cd19beb9a7e8eda6cde7366b9d636d81e73be80cbf8469713ee784837a7d5585cc17736eb6a74676dd73ab2e715))))))))
(br 156
(br 206
(pk 5 12 0x6142cc2280fd3ae654da2862e66e9fa3b44e273b6822d9)
(br 197
(pk 5 12 0x758345db0ca4e8e5dd69c9f37736cbf80a3135c3cae91c82dca3f866b)
(br 203
(pk 4 7 0x27335cdb277b65cd7215ce6cf9)
(br 183
(pk 4 5 0x3cb45b27f21b6487e46bdddb)
(pk 7 14 0x5ae6d9459b221009ac94252bcdb0c9442697bdec8e5e48f16374a7128e62cd73bc579227f0a1fcdd0da25dcc7f430312dc8d65beb1bca8db472d16c8ab2b1a8e78a8dd56b45b305fe3f26c6be36eaf14594723dd466b45cdb2ff0bc23fa1b64d73b50da2ba414ae9f8b05782030df9bfbbcd6310280da2bbc8fb9022e6c2d91acb6dcf15f4758db2b90df0e3fdd)))))
(br 112
(br 160
(pk 7 12 0x369c66bb6f0aec286b822fd6936a87edb68fc3218cc9afde706748e7faec28d991bbaec4ab77109d71059f1fe4e89576fde71a0542c4d219b70bfc9530b8ce7e438b66ea91da4fadb051c5fb846c1)
(br 122
(pk 4 8 0x4e9544b2142d84d3a202db)
(br 90
(pk 4 7 0xeadc973dcdb09f6e09b435fce3)
(br 174
(pk 6 12 0x2e5c5564d24eafc1a7a93447f091e435cf7551239d711f2dea30f591f73a211e352c57ba49a3117c6afbf6975c107f822d49d2111fdb)
(br 166
(pk 5 8 0x13a7f3eb08e2b135c9fb8029f479a76c10b57dfaa90c4d32baa85b09a63fd1)
(pk 7 14 0x19a1a4d0fad153585541a654a2e89042fa77089d03f24766d5e9a20f41b3a2d12b7e7c6b487f845ced341fb7e3f0cd3986b4c3314ab375434823a2b1db834a723c6ee726345be2508994095d342d82675a619cece939d7329aa5a273b49d1e5b23865d1166b44080328994ced23cf6e34b8714153d7e341a0fb44d1a3dba3f23f87dce3))))))
(br 144
(pk 7 16 0x3fed825721a4fcaa069a0efc67db2ed6373c341dfbced8136bd418976d0b2a90ad36736d11b620dda3951efd72d30c5ab96cd3f56704b5edd3666ec5f60cd8e42f137d03f3fb74613f90f4bafb4dd86259fa5a2c74dbade372690afd)
(br 174
(br 218
(br 192
(pk 5 12 0x35c0273bf4f9fc4a24c5c32663fb9a3cae45c31a39bfa7d2faa2bce3)
(br 248
(pk 7 19 0x8671a5a7c9fdb0d7ba43734b3681ef16a92b8cc69850c342161ebf73f1ef5501e556ea7cd70c4554f99db6daa4699a19a19afa6d4ff541539d1afc43169025368f18a550def31dde1b848f2fd1671be8dafee2151ae5715464c76e86bf65498e47b882ce9d)
(pk 7 15 0x5ccce310c9a8de68249f7b731ba1f7881f974f9bb0fb8e33a4e30d8b35dd80bba53b99ae87be979adace29b677175fbbe2c8f0ef5586479ae2f4ac51afa4b23c0f11edf77b68aa9671edb3a4669ae2cae478d3add3ccef4d9a42a479acef6ffb4e9af847bee77864dcbb03c32c57786937f)))
(br 110
(br 212
(pk 7 16 0xff6af71b354552422fe1266749d84ca2d4179aa21d78c618498afdd739b84cae9f357b87f26e6d78dddfd83319de25775ad73ed09d944e18e2de22126338fa6eed00f1a377beeeb86458c6f119c4302a8a7de2211fc67231ae637ef)
(pk 7 13 0x3ae8bc49d16bc798856d5e8beaf1769e3be33cb39dbe0d1b99ae65cc24eb57a2dccee6bfb39f68965768f51b04ea6abc4388e24f0afaad274674e223fdeeb173e38dad6af06eb49c63758b78c3))
(br 212
(pk 7 17 0x8b795d39d5193af118c3e5788c64e90fc9f77a198f2482579b866194377a48ef3e5025fea363f68d37caa71e4e80f339fc598e479fce318e66eb359c6e9275f4e65f3c44f172af10905cd0f59ef1882b8b99cfc9f939b8d6719fc666fb59ef027aa4b1c68ee549398cb31cc84d54585aa2c6cd847c1b8a9166095bd46ff11f78c581242eb3a824e92bbb62f0ad)
(br 224
(pk 7 14 0x662e1911f19c8f3586b0261591e2fd5e29c310829dcfabf9d619d46e23fde26d0412ce9ffd569ba5777bad3e827f123a090487e4b3a47166550893b9d788c69c3f9773a5a1a7cdcce9fe77c14b6173a1a7dae42cfee93abbcef9f432d629fdd3be2181fdc96869c19c8da65fb45b243374cd8d8b)
(pk 6 11 0x4ed785bfce18ba4089d2aa8226d0f22fa4d7a3e18b44680f2b862d173f68dd36e16f862be7b22e7c42e637ef)))))
(br 177
(br 218
(pk 5 12 0x712709528a71c515e048ab5891e2ce29f77938557cd1080d8b389ae5ad3d2aad1)
(br 212
(br 184
(pk 5 10 0x739fe9676297e55128252d1f9d79d6204e16b)
(br 186
(pk 3 4 0xee027f567)
(br 204
(pk 7 16 0x687f9f2c58247202f02090c9bad77306233864dd6239054bfc137ffa1ba476617e093e58bbe6873dfac45c9bbdcc19589b909ba08864e73f2b08e78d8b405de1c8cd7305e8bc9ec5564772f931b9d761e8b5196ac49c246fcd64c6b6e9bbb9f28235896dfaac8b4aea7a3f3e5217ff5)
(pk 6 13 0x5fca2a95d2d653d465a116b499d739cdddeffa8ff0e584ff16ed7ed88e98b4e19b1f9fae71882dfd55152197521))))
(br 224
(br 90
(pk 6 14 0x251a3919d3e538bfc39b11ae255573c30b98e608b558e742a3b9dd7fd0631a2ffd553890fc0226396aa4727)
(br 184
(pk 5 11 0x30822128d6286cd83f2501045aca7c027f469379d62d6d1)
(br 192
(pk 3 4 0x258b4d61)
(br 216
(pk 7 11 0x1cb3a1c9fa362ce63745a6c8b3552384f53082ce2c114b3a169bd24fbad16e96b959d3e57129ae7eb0b8bce2923817c1699af7109584d9bda29e3745df8cee3d2b410fd23ba0cb32fd23923c1ea6ba7)
(br 120
(pk 5 9 0x7173c0d73f3bd40e7bc9a44fd1cf703f84ea188cd58b8b584f8e46fec1)
(pk 7 16 0x7519c16e75a7d44d0b4b610d3a78354f4bbfead691c317eb89ccc22559a04f3a4e717fac759c39613707c2cd1a5cc3c1ceaf4583e75d87dfa8c8b47e91d3f73bc3759a118e5ac87c1c9ae9ffde7171dfba4d020d7ef61dd1cf73743584dde6f239256b8235ba939d487e2d270d6d73352f746bc51cb090447efc8bfdb107ff56af11f0c6fc677eac4b5))))))
(pk 7 19 0x51c2a95676fa59d3f129fc9e0b9eb1ee947366b7dce5777b74ff049f0907ac1f4ae2ed6df82d15dc1cbac1c2c5f2135cfa38de309caacb9a7e08808258ae720b47cd061bdac545673669cb993608253f68a1303faf209b972082466b4504547095ba6e6dee2b3b6b98e49a156bd52611c8053e2571d1))))
(br 183
(pk 7 17 0x1f4d27e6b4523cd26edb087c2c57a3f6dcffa85c1782b760a83dcf6882ad2e6048cec4a6df6fd7682afdb720b4a3c3175bf9d4ae19daf230f2c2fa9faedb6e78ceda53fd58e19523d4aec77f26756d1a960d61bddc59397639234df563a8c3296e3)
(br 141
(pk 7 20 0xdd03cda08b4562153f95368ac4b8342a90a097ed4887f1af66b9b65a4271e938c36b76fcc569934bb7d7c98e912f57e8fee92e719b84e4deb8ea3155e6afeb57ac4097b347b5c4ce6b)
(br 179
(br 171
(pk 7 25 0x253f0a8fa559b9a7c122ee124eaedcc6f2516f97f0bcf519c314d80f04fea3da2ed81b7f5a3e2ab762a3ee4e9e7804c5efd368f79db277ad8d0b1668a399df3d3e9d04ab39d4cd690b9b45f78b4b0add3f399cd3e214a36fd4afa27701e0953ad1f209eaf71b2eacf7e138b6104d2eeeff2f80a88422ceff1bdcde53ac2acfb704694161c7)
(br 153
(pk 7 19 0x249f80457ba8dc6478ed91db30c29d6e9348976e62377b7012acf3e153e8bf076cebdfa6c36c9ade2aa7f6352bb4ca29e46a9a7e159b5bf7024ee75dcfb1bb536152e1c5b32f9ad9e8db82a8209dbbf0834acd9e9e10e209a79232bbb8b27f47d44fc116f2897dbaed3b92a8fa855341332df8c24daf2eed51ad)
(pk 7 15 0xee9b63e23009a8cf9288e48bee478841e926d08f773683cd6019f1bc996e76c58dfc88268cf80f2aa0ed8bb4a2d107a7c6f263441e251f46eee25b7f201fe4d6db7e1b6fce374a7ebb7751b7f0b981d38cca11ca2df079be553b919ac3748ee36d16ed1239f0049e2e6c0076ddb041e139f368dd6b997)))
(br 152
(pk 3 6 0x1162b9b4ba8c6e19)
(br 160
(pk 4 6 0x4fac5a44ebf73c03766e57)
(br 218
(pk 4 9 0x1a29f4e824dadd73c69e97f)
(br 184
(pk 6 13 0x7549ac2f63bcddcf6c4d2748ec2d20930e8adcda9f8e7d5139a44fdd7fba73349b70f57f)
(br 185
(pk 6 13 0x9f83376b75465f2bf535c729a34b7cab3788644596847eb3a776df788640f9fb98bf49bb27e32691773371d3a282b76d7f)
(br 187
(pk 5 12 0x4d9303c68939f4d62bc8e7d4e78add26865d2fe26ab84deaf304e903c13b6eb)
(br 142
(pk 4 8 0x6fa7e820aa2d212631a6bca097)
(br 157
(pk 4 9 0x27c4eaab450538dd35e40f)
(br 181
(pk 6 13 0x1a2fe07a7e134995dcd22d65e4dadd1c87f32a6b7522a368848fe3449a55e97a69b5e4bf5)
(pk 7 16 0x4139e079dcbf96298aeb04a1683edfa7483e0f2cfc9cca2d7f4f9049c6e33b01e945bedd11b9eaa5fc3f954223768cfdf8047f1bdd938bb274e8dfbb73e7e08aa96cd4f96e0fee519bab79f9680546979b87c9b1993fcea5e07cb53e6e21e3453a7eb7078af1f56ed13fb3b754987f27373197ea1d53efdef3f574d))))))))))))))))))))))
(br 178
(br 192
(br 176
(pk 4 9 0x310d14c23c3148bf9366c8995912fa3ecb)
(br 173
(pk 7 19 0x4173cfa1937e185f82a173d0f6c3e86f1e84a5c1fea86ef3acbc691ed0ad0ef697f3bd5603ec1f3abea19b8177f3ea7fa8d13e0a7686f781ed2eb6d94cd74fc910d172fa5f2db239)
(br 197
(pk 7 15 0x4acc4a912e861a75aa2259b26c9dcd3f012cd0c97fcbbc370514d2b028d23dcd3fea4fb9e863fa18e5d53e5ab64eb778e4d73bc143235b2247cc39bee793bd2b0ca1bc9ac894dc869cef2980df335c057f7373d3e1e5966b864531ad37e0523eace60fbd8af014fa5b642eab86eb7d)
(br 155
(pk 3 6 0x69057f4acfa89)
(br 174
(pk 4 9 0xfadb4b55ae45c320cb6e093ed7)
(br 157
(pk 5 8 0x15e1a02ab2f835565f7f75069ae6fb9aa28f1b8a6abbf)
(br 175
(pk 3 6 0x37886fa7f2832af9)
(br 110
(pk 6 14 0xf4881bca2ace96d660af8d0690e0b991e11ee65786caceab9c12c88d737df22f8415f77489312f50f8a30468627a86f218de53bf9ae3a0c8f2bcaa53)
(pk 7 14 0x693cd3f97d17d473b7caf00a84066f9e9fe45cc913f9b8915a4e37b7882111ea7ebfe4912a9d57c8f41c1be7c68f2ed1ea249dfd0c6403c286e6452387223270dec04d726dffc8379ae1fc1e6bc8a7e55155f46f8de6bcfb646f7)))))))))
(br 196
(pk 7 20 0x2f9dd634955994b9ff274b056d8377b23ed9bc5dfd7bd00bdd56023d72aa25ba4efd2b611a01f3294114ad2f02a55ed9f9809baf473de014481da6f78ffbff35d962efb91cc33da6d22ef30de8727f4d3d4fcbd0d1eac5dea3e029553ef5c6b99120a6e51f5ea3c2bc1f17cef2639ffc8f2f9722644696cc33643efe39c5)
(br 186
(pk 7 22 0x41f23926829dc97aafc9ffb48f3580bdfad9f1b16a00207c14f9ac8f07deb807e23c9d9ae566a97d5e971545a9f57bddbb6fd4d9053f93473ae41554a3e7f3ad8db2fa129ae37758e5b32b02b1db3bbec4bcaa1941f8e5ba7f23dd7da73bbf50ffe5da5e91fd5f76c4582bc6e91ab4ac45d3cbbb8a7e4160ac6eb35c1f8628f82b666c298097dd60a47947cd6d9c5)
(br 176
(pk 7 16 0x488b939f62473d63ff488691eef7f399aeef3bdfc9ac76c87c09afc1fdaab63cb057ae41f6ff3ca0d623d4bbd01edc876b758ec80ef45b9e93b980e248f0d9f1cfb4e60f3eaacd70b4bbc405ec06910d5f89ff17b47bcb9bbdff149f6b)
(br 194
(pk 6 13 0x39e755561bdcf82ff828821407da37cfb04f46385db0e41f27dd60433905abe473fd16157ebeaf21c59f76c3eed9af362ae083ec52a8185ef27e248f)
(br 112
(br 174
(pk 7 16 0x6b8f14ed7e7fa476b693f96f3f81a375bdfe4e5a35bbc9fc4d52adfed825ca2c8eaa4efa98a5538f0d03ea56349d6f957937668af18ef2af491d7eed1aa2761009dececd6189fca991da45ff8b57ed8d70e96dd97e78b49ae3608752d91f2bff)
(br 204
(pk 7 15 0x12db70dce6923585ac315e9ceace9f75589ac6b73f686bb70fcb06b6afa796aac498618b5b35fbacd9e548f5eed9e48f2fd0de76dfc3f2b09352c77aac6a56299350f3a2d73bd3d08f17ea86962dd2397788ceeb5a41f8224d35c3e224d633e556e96ab7ecf9cc2eeeebcabf8d98cfe3cef953d1aaef7bff)
(br 177
(pk 6 12 0x14d9d02e74487a1f0d66ffb5bcaaca6ce8d67fe69a10a6f3b78a754f93448eaab9299281bc669549a9f1fe33a4816b03d56d7)
(br 183
(pk 5 15 0x11a7c4aaab71e83e34ee913846b39f6f9559fc6b589576d8ebd)
(pk 7 15 0xbec25f8a6eec359cdd1284cd6f35acaf522fa00bc52312e7baac5564d1d57ef41e488f3227586eab3625aa15fdb0cdffbf834be7f2d1fe245b7a1343554d67f44af4b80d55697fcfeab5e8de012b491e5d35126bea579ae7519d567f973e44bbc550c466b99fd1eab26b3a8f584a66b85aaa9a0cd89078d72d7a1f)))))
(br 110
(br 174
(pk 7 14 0x69de8b3f875422c37a3eaab9f56916b9c269fcdc1fe4c46357b22efd47d73ef1fdd4ef5677533563d5db1d4aceb12d7899a19f9a5937ae4ed1afbb78a2aae5b70c2684587bd9dcc61be18b5945b48093611a377306d9361f1ed27d4ac1ac2e6bd3fdaa373ab986f6a1a256c1)
(br 177
(pk 7 17 0xb585e479825480254e280db66f17e86eb3422de49b6712bc555d67f5a133b9fdd633bcb173a042bd879e9e35904a905344bb8ce373ec135d3cf427cd7550c5b31eac67f6914ee482c2416b559352dde6bcb46b339d66b2f9b95214c9a023d3f84e896b01252f8d6d70d7d453c5a7ae76c755ae6129bbbcd7bb)
(br 197
(pk 5 15 0x4480c67d6135edac7d5d666bcb4a16298669ae587f5f14fd7)
(br 171
(pk 7 17 0x1289353fa8cf05d6ef44865ea917b77a70b559c379956e7d14abe417391f22b7db449305c1ba7923dc17d224c03e60865127aef1a416d97dedde6ee60d2895b83fd432eb76c19f)
(br 183
(pk 6 17 0x79268901489ac48ac7eb811895e56ee69f1add61695533ac2d60727952cee6c3950c57bb689ea24f944a457bdaab)
(br 201
(pk 5 8 0x727d168dc7363ea09b057bd52edd72023d52cfa4d3d)
(pk 7 21 0x122ee0f73359dc112720d1c9a4ff5a4e01d3825e96305cf545449193610049cac24af9320c8897d7035dad326a7923af1a64d22be5c1e6e99dbaaf2c2ee3c8af26c883df46e30bebcf3ea15152b2646251a775be1369895beab5e8ce0f96295d50d134346e5c26911b9eba95cfbcaf099943d23c5c6bbc6f0b834378af77933be9e0d77f77303d512ab9f)))))))
(br 98
(br 96
(pk 6 12 0x1515cee763e53753c76854153fb8c62d3be5433e40a97843ee176cbfdeeb1de19758445ac71a06bef97f)
(br 174
(pk 7 15 0xb91539d557a84826378e8f9d5de92b90892bd27d8995747c6d99a557fd04a62e454e7555ea118d39b848e6e4e3186e5c14e193f7ea2778eebd335c1d4981d9a6b98eef4f9577d25da348918d952c6dd7366bc89b7987a48ffd1f372ab6c4108b3b2aff16fceac6c9da6faad)
(br 171
(pk 7 13 0x17c674def1f1e7d48a7e0a844a2917516ac7fee70b93934cead13f8bfe3666ef119cc7e3c3bf577b4bec11de042e193beac4be3c1975bbc637d6e99a110dc018241a5ee29f05363187983f19cfa657782693d6297508d)
(br 183
(pk 5 13 0x34ac4baaca24897519fc93edb1ea2505e45c3207d070c31545ff22a68486975661eb)
(br 177
(pk 7 20 0x3591282d353dff22505ac829bdd2576fd09d1282d6d711282d3496b20f577372d0946bcfb4c65924e3a94c9a2273a9ce37a6375adafdc087b0126ee37ea6b0a64a5c20862d65ad2ffa27acee21e9c6e5a021b96a240497c89dd6ef162556b0f5e49a6ddf1342416ccb46e39ab)
(pk 7 17 0x347a4efbe609cf03c822bc0f2abe96a2420873dc5cb5f7d81f95741f50df12a9e5faaae5a841b9aeef35c48e453208e52c7afff52f855559ea9a1f07689b484416809769412bc7a0fbbc725f0dc9ffe16809362856726aa5a378d0378d89eaab9f))))))
(br 96
(br 182
(pk 5 14 0x3c52c1f0cb981e978b107d0cb867fe5ff255de8ff869332f52f47fff8afee73aadffd9)
(br 171
(pk 6 15 0x31d6e0aa10f356ef5ba769b9fb3bdd72f1ce4fabb942d9bacf2eb0509bac97784431f3373c9ba32922d2ea11ad939e8f)
(pk 7 15 0x17eb539a15db89c4dce470d1aa0dbbee5e9e304e6ea9b62d6a753ab9ad4dc8eb90a03dcde41a4e27d659b6eb7789a5082ffdd75a86ccb467e36f10582a10b837caf950ffdd7238252778bbd08a7730c0a91d6e63bdf684d0d7be48f2444cff3546379610deaebe709a7c1f738c6f12e428677fc9de2651377edd9)))
(br 182
(br 92
(pk 4 7 0x1956cda290dd76dde14c29baedc48052fd9)
(br 100
(pk 5 12 0xab7fc4a334be037feef4fc1737f73db2739cec306f49a2fac41f6b)
(pk 7 16 0x142ea6693eeee735de9b27f3661e4fef18926fd6cd3d7b42ea06f4f2ebd5bff3ab9c789777014faae25ff430b789a17fb1886669fc4ee9e58af4b1359cf636f189a175156b14b19a87e4724d5ebaaddb3fef27f77b98e4775dbf8e52dd5b2934f39e32bc6dfbd52b36fc9357a0bcd145de23244935de53ca7b0974bfc7d5b4d6c1)))
(br 206
(br 197
(pk 4 5 0x14cd69f0076cd712d9)
(br 171
(pk 6 12 0x1d476837ac15f6c82fa45dfabb60ca203eef0cbb60cf8ea5a339a5db05b633542d9b1866b6543ff)
(pk 7 18 0x4d7520b1cd95eb5ef6b5faa12ee60f02c4ba0a6f544aacaf3b42d0135bb8dd3473d512abd9a6bcf8d9bbf57eb64897507a440489a109ad9bd5b26caf4ebb37b67df435f56c8efd58f4f50b6617d7bd512b4321f31c3111f338df03db2252e6b55cb0f2c2fd6daaf50cbad7ad9e7)))
(br 212
(br 204
(pk 6 13 0x86ea755a2723fb40a5e8f2ad71b23dd49df58e16bfebd18cff35f56cc17755a023c81d98d71cf1b86479e2ef7591e5f73754ef1affbf98e96b78feebe36bde7fd)
(br 197
(pk 6 11 0x39b9e2e7eae40489b1055677f0f3414cd963cd6b273ca6ea284cd69058635ae5d5fa05334040de39335de47a5bab4be972f25afd19c57886b90a7d0258a84fed20f)
(pk 7 15 0x73cef5cc487d77aac6bb4533f4041eb13346b449c97a3975c71e25bfab92e6c414e7938a677fd5e9120ae6fe5e8de55078c77e95572dd768d3bc6efd75e6fa3f453eac75ef387e8d61079fc6be796cec86e763af5ae7385bfa4fd5720081eaceb1335fc19a5300bb865427f69868925)))
(br 204
(br 102
(pk 7 14 0x1da1bd56ffa7c9a172ac5c07feef0cc37581adf4f866b505d5657bfe4d48f7a14e36263726bda472acd3efd7ff641bf5bc837f5239d7ff7f2471769bac162425e2391cff5ee7491dfabe0357b23874ffcebfe6e2aa45ffd795ab795238ff1bcaedea7f5)
(br 82
(pk 5 11 0x3c934632252bffc3779b8ff99c6b3fbfe47af472d9fdf67fce7de8175)
(pk 7 15 0xd9bd791c8fed9ad5e2ee3ff78293823f1e7d4ac694a2b9fdfa86e022d6ee026acd766b8d6391b93407ff0c4abfeedd93cf78e63748f975b649a47bf9764a2f74b39d7ebfa63bd9352cff7793ba87f8c61b80b648fa7fe8d60a673effc4b6caf7f41cc36ca5acd1ff2cd77ea3fa1bfebdfd19db204219fc369eeb5efe8d667ace3c4ceead5e15ced231)))
(br 220
(pk 5 12 0x21eeaab335d6d90cd07437b9effecba821f3e4f87d4ae7d9edbd77954b107d3eeafe89)
(br 216
(pk 7 19 0x3094d2af1cc333b35c61676966bbb79c6b9f7585a2dcef51a430791e1cee7d5e46b964d676861e5e2913594d59d42e66bc33abb79c8f03c94fd1365a8b9693b4bc3777276acee716add35e57a942339686867bc8f9f91db2779aee7b75566b43128a14b44f96e829aed90fa7ee477ea890550b648f7e90ee5d7ff)
(pk 7 17 0xa4fbad72fd2e05c20dc37a6b099a48efd5289dec2f6bbdce559ea63baf72594227f179eea6682b59ccea1a3975aacd60a89364d68975ed62cf8c3d53ef3ec3656939719cd72c75894f8287c0aa17eb64d905eb365d66cab3ac4caa17e97c57f08599af35aca24372701957ba82b646b0544ae5fa29b64697f9f16272dd3fa25b20aea1f0fde786202d6d787ff))))))))))))))))
(br 186
(br 176
(br 102
(pk 6 12 0x9466b7055e814ae87d61910d2febed4b008dc1fdbfeccc995d7a19328f2655e932bf6973c53ec7076cfc2c2a19f2337fab)
(br 164
(pk 5 8 0x1d6669f129853e25959aeee1acfefadd77ed)
(br 154
(pk 4 9 0x52ed9aadd7dac50ced162cd9d72b)
(br 197
(pk 7 13 0x6f8950c15ba6b1ed0cd6b7ee639af09ba86b763bf99c16a866b5b9379b4146626faddee04f235a56c2c73fbcfb39e7f6e90f26d11df9edb689fd8efa6e19031f26b054315d2f76828949bb1098dfc9afd97)
(br 97
(pk 7 17 0xd72baac7ff20a28af4f82be9e466c207ab3867277ae5a8c3d6e6b108bf91ac14cca318bd77d14772ad43136621339bc71e4feb14db6b46186b0ccbb6a55e570cf7c332b3669b73db6154b559fcafba688fa35bcf73c9acbaafdf68d176fb014d)
(br 92
(pk 6 11 0x7f3b9a6dd6bfdaed2f5721b1db3d9c29b64eeca04276399a1850ce55bafb42119d6342f1c0d2bf986195bc334df1)
(pk 7 17 0x1bb4c670dc913599d47b3259fc676cd3cab0dfba33a0ae6a3b910f8946055b86aad466686f3eb9853e4d6f894d71feac0f0de6cf93ac1618eed7559b25702788514251bc5fce890c2bb6508efaa562a36f99aac9a7fed004cec76f8ddaf9582985415b7160178a76feefb)))))))
(br 191
(br 154
(pk 4 8 0x4091d07fb8af61ea57)
(br 199
(pk 5 20 0x428abf2b47c62576b2d64edf82b91f5721919946ae9635b2417f75aadd2b19da57bd)
(br 201
(pk 5 11 0x15dc6c7826d628eae30d521904b8dadbeeb82b1c33ba9ec7434d)
(br 197
(pk 5 10 0x2aa83266eab758dd2437eadd63b10de757f)
(br 162
(pk 6 10 0x2432ba8c9c6b9c2ae905434c3c7f1bd849a9e2bca7c3091fdd26b4f8ed4fbf8e8ff84e790f41860a61a87875d23fc35e8cc0f7)
(pk 7 16 0x1c64d5eba5ddb27f2f5b3fa055eba41aab71810cdb6bd7486aac9a7f3712dc63902e3ad082171c0c5c6e96bf6eb069d2e351ab832e6d92b8fe96392b8ccd7ec75b64ffec33dfb447efa1fe67fd14a32e60cdd9b905476b2fd48bac08141cbed294f1c9180853b947fdcb1a8ed92e429afa4d97f26c3))))))
(br 92
(br 174
(pk 7 15 0x2ac8b545e3dc670669a0f9ffb7d85468909ce024edf3b8662d35876d72748d0b487ec758a0e76b7c32eb3b432fac3b6153be8e291e084d157ee5597c359d270126e309a26c5aeda603dc1a67611dbbe41c69355c3)
(br 144
(pk 4 7 0x21276cce2e64f95c212ba6fb01)
(br 184
(pk 5 13 0xd1f2fbf51fb2b1c2b88fdb51f54347fdc670caac8fdfc0d87724d)
(pk 7 19 0x12e19758004a657dbefd472c74d095da76897a4dff25f09b7d16f1518d15c9354716bb7104c07a934a626d0946e939ee5099c32eb86753ab08bfacde24d423b50b3b54f5774b8de2a36da848f4f9d4ae9bdc670c8d2165a6df975d58ea025f47bd74590dd584e3cf69677691e87073f76e3f083b8c2c9db97f0b86466478e3438fdb6ebe7))))
(br 162
(br 115
(pk 7 14 0x16e33274ae341f15d342a4321a7eb393a57db00f6fa7c4a340af49f433faf5fae92696a11e6b2095da2311a793fbaa2d5771f846f5d766563bf4fe71db90d466e1b6191e7fc215d3e55b74d1b5ec0f3fa18ea8d7915024ae8fdb7d)
(br 212
(pk 6 11 0x14f05ebd5a32b4f8b12f27569b46b303c9a446efa73cad3b3c7b9f3584334d74a197dfe1fe7ded466d4311e5a82a5af5db323f8b10a8d7b2b09a8c6647a9e39437d09)
(br 95
(pk 6 11 0x35972b8078b51bcaf6e357a5f0251fc316e4d4f32a184cae5f1b974d04e97a5607977b26c70d6da935767f5ebe9be1)
(br 185
(pk 5 9 0x1b93ae92b812e9269fd7b4635afb1c544dc5e97d6848e9435ea1e0797cb92f35dd93)
(br 105
(pk 7 18 0x16f2b78f268e726cad7b6f650a7f923c9aeac7e6b11f97eddac8af0af275472a86ba4be87aa4e37d535a1e433f97d2f01268349ab748af486912bcd6fbacc9796683c98aa6b2fa0e389a1a34517fabd959fa7f9fd7a2bd22fa6b3a57ab70d2537087ced663f35b7dfbaf)
(pk 7 14 0x866ed1f8b1ae927518235d9394f49b7518d9bce9b78feb7069fc2aa35ea48b50ca349aa3430aaf65604856368e45aa199d2c6d1bd2c60f7d2f656152603e9e2132ad1ce7f0d431997c9838c8f9d745a4aa32b65bb09))))))
(br 160
(pk 7 14 0xc21477de74f8558ae30a07c81fa16255551c3717778220bea56095c6b9276995e7e9ce72b975a464e1087895f5622e51fbe80495ff2871979429a0f2ba78622564a0ae995f8b0ce97eb1d0d7c096182cac35486f76baa3382312abe9070907e7d1f4dbac9042c9218287d86e62fda3ec96120e250652521ec51541d2b034fb95b8d)
(br 81
(br 177
(pk 6 13 0x5090c9947eb6b7c9aecd915ea305370dad13ca65128ca0f02c583534b8df0a07a42aeb)
(pk 7 18 0x12f518652cae09c6ecbcee3185516bc2b9c96a3ed38c73ec16f691e71855b8e71981e769c6dfdb15f7a067da14ae9a3b4fe52b9c7d25c3238caf84981623719f669707cd733f6576138f146f8e5342ae709f69beebc5d97e8bb68bac2e3bc85de4ae308519b8c2e4dfd0c91ed9638d))
(br 213
(br 196
(pk 6 11 0x75ba47feab08af43173d247e29fa9ac7050f1fdbd01207b9bc7d850cc17e39c6478e92afb8bdb)
(br 154
(pk 4 7 0x15d35a2ebed628aa4ee3)
(br 166
(pk 7 16 0x95c798aabb193a689b563bd2f5c6025b351607c32e472d92e5fa392bccef08578943ca650b8a10dda43a36d2164a9f195db8b72d91a33b4d55344311cd1c0cea318ae404998a28c9d4f19c63a24efd97ad92b946339342f6818ae42af5c643071a18a28223138f688571b8b2acfe88671aaf449d8087fe8b642c7e15cced3fda9d0da67785d6c5268690c67fd55db)
(pk 7 16 0x4c01e1bc984ec8bdbf4bf68dccafe3aa19ed638af1db723f86d03f66b46f4620683d9b7bdac31fa2f6c1707cd7098c854cf14131bb0edb8c286162933097f30c170a395b9fc680c81eea80ed83e667386f0af0de135bdb7a397ea1a698a719dcb414680bedfa71894ee37b4128bf9864d57))))
(br 48
(pk 7 17 0x61ee781ae7c3858ae218fdb20bd23f5b3da0b7ac5639e466b7718ea998965c9ddc05ccae3371828adf6382ab39dc72c72bdb4057f3667dcceb4b2afaada51abf68d9df15eb18e92ed64ae39ed75e280ad9e935c9aeb87b64375c1c7182b1c548f)
(pk 7 18 0x86ab053f8cd8e199fc170874f919e1b64ae0a57adc5702b6467e919ed9357a15e71adcfe38ef58e63e16d0e4574fb0f36f48cd6ebd26f721f591e0ae5c39f6c7338091b41ee7bc4baa2396faac8f2f48f7913457bc972ba1fb260dbb06b297ab717c6b1d38c738c2a1bc86f7ed39e4d108e5b31b44adf1caadd6575ac7a3)))))))))
(br 196
(br 176
(br 182
(pk 4 7 0x23f359b2bd5f8d717721d9a6e6d9f1)
(br 194
(pk 6 14 0x6d6cfaed9bc4275d6e6195f8573fbc8f2bba42f5cc2a8db378b8818c72eeb5fbc418c5864ae6636b640f43274ae1f)
(br 90
(pk 6 16 0xfba2717fdb32710b03de55f9a2bf67485b25e9ad2d0c83f354538586b66e44e8f1fc14478def1cfbe6c86d97fcd78e6af63b3a711ff0a967f2b8d8b)
(pk 7 17 0x686310a299adb6d95e8d9ab7595cfee668af40d0c219ac62bf6d276893ad95ed8ecc175f93732856e2995d4f735fe8a3c7f398113ae5cd6e431d370def0064e334536dbd70a7a26b18addb22bbbcd7b30aefae7b9bbd1f8a519af1c358f5ce2171ca7bbd2bd11c453e787f26b8dbfe9ce2579b8592cae7f748d8b))))
(br 182
(br 118
(pk 6 11 0x8925671eda21629bd78b5e9b86b86ab26af4667244ba4897f34618d1ac667f3a5b37b094ea08ae863b)
(br 194
(pk 5 14 0x2f499941f4bdeddd5d564d778361ba48b89)
(br 90
(pk 6 15 0x10b698012e5fbd5fa1ec8a6958d686bfe6390d12fa0bb55cccfed91a06bf8e466bdef365047f334327d0536f6038938c72ef0dab10c68e4358d68f78ccfed94d)
(br 226
(pk 6 11 0x718a619331c6d1e793a2fff76485827bc274362dde038913a9f1cbbd1271d584ea58a639739acaf16d94d)
(br 120
(pk 6 14 0x7b7f33a83fad922f4c33749defe1fc995c893fa0aa9225061817ae7eb64bb4c7e9ac462e4e48716b16affdd9134278f6e8fefffeb67b8d)
(pk 7 15 0x1bb9a9e194d8b7b44af0b5e819360438ef9b236fc15e664d7389d18dc6cd1b942dfcef866b13e8634fee97338ab87229de806bd5f95e0bfed9fd0318140fdff17edbee160321a8901379f2ff788fcffa23fbd7823fffcccd62e5ac538619a16e71c9acae9a4313b7257e98b))))))
(br 118
(pk 7 15 0x15ff73ce3225b3049371671ba4a101edadec436f1c06b17fc295d121fc05620635fb7af8a71b8f16271e96896b0582368e49ef4e935af4ae449ad2c6bd71acfe35b7d367f1a3593955a2d229c3b912ce37d02c12581b9e10b6db327863b)
(br 188
(pk 7 16 0x163562e34848eea104fe8ddcdfc39906090ddcc6f7aefe4d38c3e5c85ce292a104fe8b1710338e7c864d5ea59c7b9c575c9c52d955e8b50900e7677cd7ec3275ec2c53b16b02e19fd274586bff495401ecdcf3c56e06c5bc685fd56e96c8a61dc49128f1d6e64ed97f1fdd285fb6faf423e0647a185)
(br 174
(br 112
(pk 6 12 0x23fd12144b3a690664dd10d35a25df7ec76d82acdbc76ec436dea1bbc7dc5275fbb86bc5763b)
(br 92
(pk 5 9 0x4fec0ecbbbb1dde4206877561913f773f13d9a263675d21b163c58e3b06c5c3)
(pk 7 17 0x4f959d3e6d6b2eb75435c79cc6e028f7884e62a3c47a8db4fb027d1f7aed209da7d70d71f178e737b63b47cd1779133f165f80246125fa7135de0248685e3ed1fb663b57b65cef44d0daeeedbd11bbfd705784405df167aebf629cfbc189c7bbf1c013374a262de3b63b314ab26ba5b209638f295dd63b44c322c3bb1)))
(br 112
(pk 7 16 0x5b9fe7184fe32c2fb0bb7c5faff7a78a0c48da1c762fd9689ab15dd63376bbd4f1bbf434fe9a1055af3ae4e2890a7627eae5950285942285a5b6b9fd1ad6ab862b92cc2c5864d2749c7ec31ad64189d99123b30af46cd85bb0c9a1a7f7113a55023f95db6269fd0ff7448607a55e4ea3f892583555fa023be9)
(br 166
(br 179
(pk 6 14 0x12a17fa8b1ddcd7e1c9b8d6e20ec24368969e061aa9da9d147866d3fcf91e1b3db1db9f12d9)
(pk 7 15 0x3646eb6bf8e7b4d6c5068ecbea5ecc3b3fa2eac4ee111756c24dee30aaf44d66e2adfc9a39fd38c1bafce4fd6cc794ae038a6fa6872d117e727f41f9fa11c56e935a5b22a9c57ed9272ac127195f66112c207bb556726d2657278b06f277326810e74a379341239fd1dc3))
(br 156
(pk 5 9 0x73db662a1b99ecdc86347546bdb0edb65fc3b)
(br 160
(pk 7 17 0x1355cbb2695d4f0c4393ba8e0920fda473bb9baed7e488118ee872094d1a51fb09344d0105e96785aafe8e24edbb118fba85ac6e5cf2c5722ab49c71618669f04ae731cdda57e554b383cd26d2917736c4a75d16ee5c5fa4d29b8253bc2da5b607f409375cf51c4aaadb14ee618d)
(pk 7 15 0xfd6d731386eef62393be391efd4d3f542bf04af8d92b824fefd4d0763695495ec79f6c7e9ff4709fa47afce615d76d17e93774df7da718d1494e638e4dbfaf6ed366cf9c600e3bf53edb6f95f56ef))))))))))
(br 112
(br 194
(br 174
(br 115
(pk 6 13 0xe919868f175a248d570c69af513e20482ef44ba87c02ab0795617be28936c13bd3a9c367ced28fb0aff5783321f6431debdf642d7)
(pk 7 16 0x1fe197593aef0ed2edde977baf0af44e865c458debbd130441bd77d58195509d41edbd15504ff33b730c9afde0ce03de3513e205568d8774fb5270f53c5a6d145aba5b6710ff210d3bad64dacecd75c9d5e2370846abef19efca144af4b1b5f9d6ef62a1a27c547c7f8b9c562d3bb))
(br 177
(br 155
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 175
(pk 4 9 0x1ddb602d1f1aedf4b3a84054f2cd5527)
(pk 7 14 0x4a5f2ed98cefd01e9410360fd8f889614d81efd27da0d910058ad65127d55252f82573b2b5e5f4887fa9ec5cb14f9238a4d128129e1faaa046939afd2138115e9100aaee87a1f06a444efa63f470984c8d85ef4c1a69d1d4f9f1385c0615ffe24b126a8ff71fe829129ebb1d49bbb67d251f890d9d55bbd79c1f389da3d28f994d75fbf))))
(pk 7 20 0x26659f5fa5b99ac895cc58e7cda052cb8376e9348a8ce2ee194cec6e252ef60534b14144ac6a33d1c6f4714f89f025d7fa84fbaa44d777b596fbc6246ac57a5f08938a08b551f535c671a5f75af4097a8951f17a82a3ea6ba68bd28fd893d583c248dd22a35df535d34a3e890f8e3035ff4d5e837550d5eecd098099b670357aa7a7c9b67bf38f530c4aac32ebe7)))
(br 192
(br 174
(br 204
(pk 5 10 0x458766869a56363680bb9c7ab6c694797adb0d3484665698ca37a8d28fbf)
(br 92
(pk 5 11 0x6da3d0b2174a8ceec24dea693c49c17dc98f8428f19de3238179fe2116a71a1)
(pk 7 16 0x135788f9878a7d071fbfcd2085178765164700f2a9082f6f29cf57926516fc1bdc1239fe316910ae45376f30e27f8155be804ff03547cd2c3e3da648e7fcac8c3fdc9fe91dd251f9f0fb23f507d18bfc6714f6d1e08fa1fba0c5a8fa732acfeb93cae3c8f2158d928a7d349c6158668bc275f46693517a7dc78176990e29de51f1a71945bff1)))
(br 118
(pk 5 13 0x24cdbf9346650ac5a6945b3768f4a3f56bd1c4ce28f9a467e975)
(br 92
(pk 7 14 0x3aaf91e8907ae62116bd5e2349aab005e3cc3da7a44693c79b9ed991fa63aa9e5cca7ebc79ee635fc3fa2453f10368d35d5c627fd151fa8f8d7064d7795f558a6eb7682123c5af5558d0351f93f5749aeeb2ba697247b4551f9f27dd64d589d0621ea47f39723d14cd72e46c3)
(br 216
(pk 7 16 0x36cb9f17d1245d5a898faeeae3347ac52d47c0367161698a6ee54ccada4efbd50c12b51c1794edfaa84e3d3423eee38ca2838e548fbf11f00bbbbe5146b48bf1714cef6e351ffe984a3e2fbab69b64d28fa19b9688647b490b8fca3ed7e9)
(br 81
(pk 7 13 0xaef202c21701449e247dcac547c0cc08b548f51fe02d9bf55de29a1715c0522c3d5b3275faf175f38109761ea339e547c792e199104aef48f59f3a811a2f577a68d3a5fa51f0d5cc3)
(br 90
(pk 7 19 0xdf3d5e9bebf3fd23ad0c442fe299381eaf585693bfd58cc5a1775bb5b6eab083379e67afe29b493e2e215c91ef6fa3fb6c879f512ef23c685738f14cd7bd77bf4fa9a4483a1ad336d7312faa3e1ea7c664d275e89ec5fa47b984d27435cc8f7f693ef387ef97d34c3)
(br 210
(pk 7 14 0x3b48955a190cead2891450e2864233aa64cab4895e5ae42223cab73ac6fd3491e86fa896b9be4a9389e7db47d3adb1b269d5fa47b48e9759606c04ae89437d0888f74ac674a1bea25ae15ef5d4a614c3d2d5b745)
(br 218
(pk 4 6 0xab4315d0dfa898fcbd69)
(br 213
(pk 6 14 0x75d1469d5350cb73fc7a8fc9a758ce2ee7fa754785a5aa0af74d0c2319dcc5d47d5c754d4491e51f432bc0ea9e316ccff48ebd739d2bdfd02559d5346968a348951f019f)
(pk 7 18 0x5052d0c2d5051eea6e21a595d8eea2ebe1b5de4e867672bcf80f31c57a2eb49c530376d658bb9a9ed5f7eee1c436fdde7ce62f2afda6eee97f92ce2e7b30085c16afe86e908b99b8a61a4b436bfe91e3f86a163d754b195922ea119dd717aeabf9347aea961a31272f4e24d14ddcc514c33fb1fca282d48f118a6e62fd50d1fd8cfd0bbb8f43161e9a6ba1c169))))))))))
(br 174
(br 90
(br 110
(pk 6 12 0x10bfbb8fe897f9ad7a2def087ede542cff47e333bf6c2d0b54ed3db7f28fe29de1ad076d0b71eb91a3bd0bb926c3)
(br 86
(pk 5 11 0x1058a8935bfe86ef58d8b5cd7ad3348ba6dff35b8c18c2b)
(br 154
(pk 4 7 0xf567de4d448b1b38db631224fedb21)
(br 74
(pk 6 12 0xbd274794e2891364eeacf5661dfb66b5ed59b18566daf5c65eac6cef47ec705335d5da29fddf6304a113a891e50acdb6312516d9b41e86d522e55435f68a6ef36d59b151f)
(pk 7 14 0xef5e9636ff8f29aa89388e3366742af154d65bcb6aca8cf953b34da03f45e2d536a38581962bbce2eea15e83377a762d76dffb143de50bdb93fd6368566288ff9069b14704ef51d8a3f42cabbca314477dccf9179cfbd85dedee3)))))
(br 110
(pk 7 18 0xed6dbad7aea420859d8a923e47134460cddccb04d6894e30f2782a3a24ddcc3293deb69ba1349e16bddd7a3da4b672134ad6af733588ff684695846b5af5df7882a3f55588fc37f9ece2ef3ab5788f91f84ea91cd65c44aa2237fae48f7528fbfe2984ee7f19e2bbc1f293b49d5e47a470b55a71ea34db2711f4fa473fd04e267)
(br 86
(pk 6 13 0x967c2ef348bb3fc12a8fed2bd2e0785c4669aec9c5fb587f71df8a4d612459c67729673f8e375553486219ffc71bbc9a697fcefc27f828f)
(br 74
(br 118
(pk 4 5 0x3e9fee44ec5aed9dea151f)
(br 142
(pk 0 0 0x0)
(br 92
(pk 6 11 0x8942cef1fddf1372719d5cdc4ef42d3a38d62eb77aa8623a4e9d3274ededde1f417b0e29849b0ddf63b6613fa858aef065dda65543778e289c5b151f)
(br 84
(pk 6 10 0x551addfcc9f6d3150c316b8e377a3dd43eb69ae3eb9db5e11b5c9f711e8fdd461d32d5eb69ae1b04b78648f7537)
(br 191
(pk 5 9 0x93b671bfc50ad0ffd6ff359c6bdb1751a64ed791f7)
(pk 7 13 0x8fc71b9d885dd6ee8f5e806c991e2f426ce335ebac3282eab4c271af47faf7a9051e758648f7f25149d8b5efa678f4a2172f5fed9d6f0cb69d74c3fc8f237bee69a51368ff47babfa549250a3cb95ebbdaddea243752f50709fc7f5eedf385c7d0efb606df4e319a5c537fa0886ede95c9c6eebd21c9315de860da58656276d472aa0fbb1ab))))))
(pk 6 15 0x3fe713585e0b57a6ce3c5b1fef28005e31ab292559be9c69def2bfd725c81b11934317fdd5c40be7c71675b1b1cc2bbbbeb0e2bbce3eacc5593fb15de0bf6dff38c63bcb428f)))))
(br 188
(br 176
(pk 6 13 0xd69b68af30c1ae1c2d63f163b88a60da4de2c480f919ba51e086255e9f5bbf9adb5c49f6647c2c53b1)
(br 204
(br 182
(pk 5 10 0x8bdd06892d53d567558f713b77ca9faa786ecc8919)
(pk 7 21 0x156c71124ed46ff07cbb3fdcf71225cc1f34daf11a15ad3b41f07caff45efe4dbd2e1aae289276a9b1f5e93f7ea0d5368d35a48dcbe2ee691fab9d7a4d559d49da9e577f2f49aea1ffd0b71a4d07f089453cd53ae04bbb81adf699c6556a9b748eb72a3b95d35b689559c68f1fcb77eb98ccd6c2efd4aedb76a255671925acdce377538c3b1))
(br 210
(pk 7 17 0x1d6bd51dd43370b997a8975ba9b9d53b2d2739a7dd6ea755e83e9f335a4088eed6b1969dcf5c5fa35a2684fd6b8a70c86ea3fa760f6f50ca2ceeae2be4795444af5fc665e91373e2fd14c8fab06219a583e5a57433a8ccb5c4aa5d91ffa1135c534d)
(br 216
(pk 6 17 0x377338f5019d932ba3fa9d624ea860559cb4b8ce009ba8f34f519f71ae95582472e71ea8f35d3453)
(pk 7 18 0xb45a7ca4ecf27f5ea5b889595d459ce3012760658e35238cc6ee633af50dc52ff41a5fe12adcda46c2e20d0afa6331b4576bcda237d431afd39f1abd71ee2fd47f436153c5bbb931f9523b0f550c489cb4a9d093b06b9a47432853ea348ed696bd7144f88a627c05cf56128cf9f576344fba624bf507cbe8f)))))
(br 176
(br 90
(pk 7 13 0x172bd0d75aac9ac77783cf2ef1af777d44ab8b107956587c2bb9f90c9ad623d629358f3e38a84a3155cf42c53d1ff22a9c6c49b0ca161519723362b6d46ef4e80af45ea711e212bd3cf2ceaf4e37e2c5369d50972195c5d844ef7f4db4efe642d8ac7778d7f)
(pk 7 14 0xbbdfced37798fea37d4b0f912ed9f22406d2e8c1e1ade4fed1f7124a8c3d51b8bcb2acec4c3399fd1fbbc15dabf4576b99b5deff122ba44fa2fe2bbc3e1b6248919d360f9b1b5bbfba7167c7f028f1357a7f1552d7a1f2f67c4fb9afd42a3e977934538651c48e29f5e8334385b6c9d7bb36bb1))
(br 182
(br 90
(pk 7 15 0x274e34158afd5dbe38b9c04256f5deb938f5a136dd3d8a6287547a6fe4b412fdceef6d9c7a85635cbf8d30b3aa158b6d06240accda82fee738cc538f4c894138e9e508dab15d347944b9e09c600d8b9dacf26bdb0d769416fa6c3)
(br 142
(pk 3 5 0x7720c347e966b)
(br 118
(pk 4 8 0xae86961b742d6ab546c5d467)
(br 230
(pk 6 15 0x7f47d369a28bbbd1d635ef50be6d5bddfaae4aebd0f8945d2abbd9f1c49a3355af79cfddb1c5ddbad98eb0dceab26fec12f56371e89)
(br 102
(pk 5 13 0xa7a0912835a8b8324ea24df3fb14ca82ab1af843274c3b153c8941ebb3)
(br 82
(pk 7 15 0x358d0ddcd057a95c9112b173c950a08c8ae27632bd5a51244edb5866de6da266cbd411c4eada96abd488e7b15ca7512db6b21a45040f738c9249da0ece5e81d30097af2ae172fd696b51e1a099c92965f1e6c37b01ab)
(pk 7 14 0x19a02ee893b935955fd3d7a5ec8e820d5fa56e20d44b996a388cd14d239239c68e8958d057a73ad6de06b37d6eb5a756323e35c8e44ac6bd7151d074d365e94f4d812f43ea10d69de73889d38a857b4741fd)))))))
(br 166
(br 102
(pk 5 9 0x274db51af6c42bb6713bfea09de8a4e972aa38e8ebdb17521)
(br 111
(pk 5 9 0x757eb666fafaad7a759aeae4d2b57eb6632d8c3)
(pk 7 18 0xe3358435ce8a4247ba9a4d66696227cafa2a8cd68fd7f8a21b3a47afee51fbad1e244bea57219a48f2acbf1f90dd68e8ee2bd1cc1175b1509a4d9d469756eb1997c559c6a16d35f0bc9d53407a58d5503595efd1fb49b5c5129d2164793e5751a19ae24e21a21ade5f6b1ff67e6bd30868379aaf684d559fdd41e1da25aceab0c866ba9eea1a379ffd)))
(br 92
(pk 6 12 0x3f5cec2aa4d3f8e7551a139531a715551c0d7154442577bd33ff73c45323db31733ef6e7433c5b37321ae74ce78aa790c6bfeda3f7589)
(br 156
(br 210
(pk 5 11 0x3145341057db79aeb3b46550bb4ae87b78a4373c256ad8d91f477f75)
(pk 7 14 0x1bcf8cedde79b8a23f0a0bdb9c7961dbed1bfe4b1bf8d553cad56364658cd771675b351e18050584768955dcd2435c13891e1bbbd22ab7e03cfe0283dc7d0173a38b357e6766b2acf93ea381edf3f93edf03cfee76acc5535be971bd4db37dde270dfba3ca07edf6dc2c5eb1f8277d02371096a846ce033f8aed49738859c5dd9df18638f3b50e45289720a29e54a2ed9f7fab))
(br 177
(br 162
(pk 7 15 0x3f4ae0227e9bc7e9a1b9a469709afd08895acb993edf1351c6a3f36df82ac89738c2f994b9c7f4fe25c51fa29b4ac4e30f35dad26dbfdd39c73970de4b58553591b9c9b7d47846e90f251c453bb3f9b5519ce7f6e9b498df0e98fe6d3749a26b3abb38c8e36fe81588aa82bb0ff7)
(pk 7 14 0xcd0af6283ec28fd7e71aa86947ef3ce024f9351fece09ce3348542349e4d3845783e030b035c45797c1f7e86977509668d70f80f8b2aaadbb914236f5921270ef2150e8a35da5b773ba00885ff28afc5b1))
(br 175
(pk 4 8 0x152bb3f4e34f83c2d73b7507b46efd7f)
(br 173
(br 189
(pk 3 6 0x4e95c5b474151f5)
(br 195
(pk 6 14 0xd7cef60dc222986c9170df2e4d24083414e0a9e550d6f975a12b025cd623d306913efb6693020ff7ea7e85fab6c32fe2d573aa582e83d56865fa71ed)
(pk 7 19 0xd3ce7b710d04e4d68d7ec3447ebd2a6df11a457afa4f9c3597d3b86fce762fbff2a4876bf36dd8554bebde73593036252eefd469771741518c37eee0b8cd414edf5f51debf9ce58b9d7c4aee2d1a7d4b46ac7b4feae15d25ce48bd95fb86af3a09fcbf5021bf7e0cc0971ce5d76a349b7b0bbf53abc65925767ffd2b9ae1f)))
(br 179
(pk 7 17 0x3885db8abb9ce723731053f6e91dfae7108335bd77a6e34f1c64846bbed0af76920af0ad556811932b90f6155755cf9d6351c92c7cae2515f9c57713997ce79f2d4d76f7e118fd552767f8d2ea9c7acdff9498aa6b3a0c8fa7a567f8104daf0ea9eb78043a91d4f235daaad2e05a8367f931b71f32a3e523e9e5b88f4cdf10633dd00de9aa625118ae040f3fb8f7eab9)
(pk 7 14 0x2fc0271b4cb562ae16a7119abb3b58fad15dce0f509cb576e7d505e296fd07bac36ad3a941b2a7f96ac5079dcc27e3fea042d54209b5fd56963e3a65c0925c756edf5f7761c7271cc1f6db09c5dda69d4105b2226657738a75b3b97ef68bed99fef27119aeec22e7380a7cbedd6c6ce2ef474151f57f))))))))))))))
(br 176
(br 194
(pk 6 14 0x1dc6febb66a325aec34ccd98bf7d776ef6a5aac63ac42b6667ec7775a748b75b9e3f7857808eb8b0c42c3448152c0ad987d25fa2cabbd63bbc66893d)
(br 188
(pk 7 18 0x1cf7b519e618e66b6cfb1b2fe57759ac6b87721fd6dbd884a30b6ebb42a0ada299cf1e5a2b885542dd3582dcac4020abf829366c377921ed142a0a299afee18eb7f5dad8b00373b30d927e4149b360cddd560ada299afec7105732714db21554fa16ca1a2563b945adf10fed9f3cd6557882e38896d733f35cd3f8a8f)
(br 90
(br 98
(pk 7 16 0x33a8d1251b1560a4cb193b4db44a64ebf5a19a24191eb1d4afae7a7d2ce78aa1815ac3d4b0de9b55bac0f791ad5d130b6b8c72d58d7ee21514da21ac893d10b44b5b4574377a252442d78593d3c2b8b85016ea587adb6b44885be93855ff4c688c40a573f85305873615086533fe398a9177bf31cb40938b5de899b858d)
(br 142
(pk 6 12 0x18415d66b0980976884d46778135dd70c61fe576ebd9017bd768aa3e576eb69887b89686dd3587c4a7f731d216b1b65563368b98d)
(br 92
(pk 7 14 0x13b986855fdb2759727b2eeb33bb850256f8093f7f20c856ccae772f865cec6187ae9373e4149aeb91344426baeddcae44e99ebf7b6436f90534ec49b0c99b344b4ded0dde5ae63677dde6c9c4327ae5701eee7e4d133b93d)
(br 102
(pk 7 13 0x39808a6a3108be3173c7b33865462f76e7cbdd90ce0f9464ad97fed3cbac1618e24e8953c75ac667109c49d12a7caf443fb66ac5dcc327a11aeefc6c8f41466326ce6701128bfb447f9f77d5802ce9375b9864b89db3abbbfb1)
(pk 7 16 0x142133b90a2f5edc80afc3f94fb9ef1dc5f8544dcac4ffde2a7a6bf2753dcfda8de88fe33b99cc9c9f51b4da28973caee697724ad1e79bff601275fb3ad90aa8d630f660cafc7f4335bbd134f732195d126bd3031277ca2764bd44a85a25fecda6a30ccfee68979f6efb13d)))))
(br 98
(br 184
(pk 7 18 0x3d77a853aa30fe33ef0a572a89f0af2e79fd430c014d69df753ce2d9beaac7f0553cb90cd60b3e3bc29550d3e43575a3d1ff9e06786aaef9b859c6cd6ef0d67f6d864e55b12ad62572d0cafdec5fef0f4cfd7)
(br 174
(br 92
(pk 6 12 0xf5c675bfbcef508cefe337496f175a7121ba40f7ae85a7c9ad76a93bcb41dc719da26d8b810d17afdc67ef858d)
(pk 7 14 0x26ef0ddb4c79f0cbda14e1804e25bde33b36d47dee9078e218ea97d1c5ebcac519a0daa7bc779f5b57681f8d7513bc1f8f2cea11c46719a336a93fe8b74c27f6fbbc7d4adb4df3fad0ef2ccef75aa2fa95bd75a0f6a91dfebe88eb0c9ad7f2b78f3096ae43168954d635c5430b37950b7489d8dae20c8dcfeeb012be7487edbb1))
(br 171
(pk 5 10 0x1b5229b109367d7e698e33388f5a6067c7bad373e024daddcf098bad69abc7f0b)
(br 153
(pk 6 11 0xa13b8a70c36b7446fbece914c66eb6bd46b44fa6cb4f5ba8638d9ac9bda1a25d70b6b87a7b334d9369e43198d)
(pk 7 18 0x1acd510997ccd46e928585bea3749341e6b005220fc2d627b62bb438c2d627a2e9f6db5c49b351a85eba2425eebf2e562d642d3454c07cbaf45d2359358e6ce26955450d6f2533881371da5373d420d078e3d6b6fa7e16e9a78e90138b449b1f4ce951bac32b4155af4568badde2983d4acaa29b5a6e16d711202e78aae7cb3a8563d14530b554d6c577c2c6c3)))))
(br 142
(pk 5 11 0xdc5581bd036d9c663e86a8dde867fd11de657f19f3c9d365a29b6103d0fc8676b)
(br 182
(pk 7 19 0xce35a26ddbe12a254619eddbe3595d0dbe04b500af4f3ec5ff9616fa19319bbe560c894caab1de2507cd49388cdd37eab02a300ef8670ab46dcdf18beb74338666c135bcdd36f6449ad07e376eb9e98d60474b70a83233ec6c6d44b9a842a2d77bdb9a6fcb7cf2df025aa8cd63595d0c46d35bc053619518e84e9df7e615ffb012d5466bc5b1)
(br 197
(pk 7 14 0xcd5c9da62bb5d123fa566ee63f956db3e132ff78770a33977780b459c76d5bbc326bd98265751957edde4242edd68d7cf08cef5b96a17b377bf2dd7e0c76647a24feefd10d1792e191897fb335c3b1)
(br 92
(pk 6 11 0x36610bd7224ba7c9a8c02eb366eb57054484e9f776d737f47fa2509f5537aed9887bc27509773064ca02ebd9c31a2a1a332ad)
(br 102
(pk 7 19 0x66e9613fb7c9994194b3fa751817bcd350bac32373ac53791882bb70c6d3e86258d8a65751e88197f1fc0f7d19a23732f8e9bf6cb6362d5d6ef5ebd9392e8cd97f3643e28d7fb73fda3a6fd85d70ca358dde867f44e8895b6a8c2d4be97a8c9fb5de0cbad7e158763b3)
(pk 7 13 0x1ba4d4603cfee6a119fbcdb142d6bf790af3cd78dfd815bf610c9386225dc537d0ab75bba71bb9bf8671b8849d7e14bfde8f28c9dde1b4557e4e0cd51dae170c2fcb527b3620144a44aea30980a8dde86fa010f14437015f86be8cd0a5f3f85d85dde3cbf0a8917e670c5de26ffed1e225deda4e86778a7cc864795c6d14d47132b3e9b3d9b1d1))))))))))
(br 194
(br 182
(br 156
(pk 6 12 0x12ceb1922fac537952ce3cd21eab20945d8c6769528ed9de6c690c577d0277bec6e2db30f96ff6fa5b2f1)
(br 177
(pk 6 14 0x39efd01cf7eb4758d8ee202ba7d54f35c245f9f4be2e0f937aa7dcf0404a1283ba965f17eae9db077a34fee95d2c1f172ff5f5c71049af56d9)
(br 157
(pk 4 8 0x11a1bdcc5783ec2bd)
(pk 7 19 0x531cb9d1c12bd1b200fc73d296df3aa683c2a2f9367c0dcbed3d4ab3d2d95eed9b63976b657a9f6d1c60926c12f58a690fb9c75e7a5ba4e77480de08b153a2ba837d73ac7d68e0c877dd7deae9db0afd61615dd29453a24528f574ed865b443d288ae43d46fa5f150bedb39f63eb3e2574a7115fb8b9289b4efba05460bbbabb7ccc3305b234738621ac526a6d8efdd9ab))))
(br 156
(br 183
(pk 5 9 0x1cb093bf03c5d363419f5d54fb9850cb762548c3)
(br 222
(pk 7 13 0x2ac9ba460ab4f38b68e66cffa706ed534f3e95d237e7fc6ee65cee29fabd0adb4532709ecc240ae2b3bf26091f409d8de8a21b6c996aff858cfac51bce28b00528f75db419355099b8aa36c2c4cfb360942ae748fb84e91d37dc98dcb8d)
(br 82
(pk 6 16 0xef26371bebb410177931bd1d5658412e7d41da79bb77e02092628e4d223b49ec6c7f98c5a84c276351c27abff0d36eb)
(br 187
(pk 7 15 0x3dbba4b54c37591fb6095178d4f8474f06828993e169947dd7b0286fc32b91b4c4a35ccba4f502f782bb0f13048bf77bea04eda5ee776059b749f4bc48f0ae69b54a4c337c293218264635ec9fbf5bf)
(br 197
(pk 5 11 0xfcd9f308dc9fef2bbe934db9f51a2fc13d5427507c3)
(br 177
(br 90
(pk 1 1 0xdb)
(br 117
(pk 5 11 0x7d260a57dd1dcda579d4095dff05db0bcdbacea3725)
(br 212
(pk 7 18 0x5c3136b4c7216361fd5d2a123073d41ea79bee92e6bc58598265d27abbd3b982e4cdc276b194f6e9f48c0f1bc58ce82a444c6fd4b817585532e749c421ca2dffa784809b548dd5e0da48c602817bc9909227e6933bebd4f3ae0a36599377a56638b049396a9699358f50537bf)
(pk 7 18 0x87a414f51d638b5f918d31cb68a6b1a0a8e7d05c3c5fb8917706836d3bf03958e2fb80ddf8c404954b4db453c3ca59b0697261dec21a4e0fca0d362fc5c9bea706f8dfdc6a7dcc7258a7ff8a56faed3657ee65170bbfe9da6251394d22e7af2fc4eee2f879bf5))))
(pk 7 23 0x1dc1e191ba0b0b9ed9de1a6d56ef709cae7154c7d6e8a78c6ffdb8bee4ac15fb8e41246dd6fbebbcdf16e0d95fbbbe7efc1195fbb7c73a62be118fdfbbda609bb49269b0bfdf04935da6c3e8748dbfdc4a5c297bcf8bb09bb98deaeb)))))))
(br 174
(br 110
(pk 7 17 0x104bb17f08517688b697e681f8a3abbe312610d54bd8207b0934e1a0c9d512a28b1a07aec991647a64303caed31541f6e918869f0fee2ab17db98aa21ebbd3733dd44ab2318698562aabddd37032429f7b066b126f613b2e10349cca5526fa2a83709b83484860795cf787bf50e3da4e958995f7157a3bfbed27c87b9f78cef1db)
(br 90
(pk 6 15 0x3bb9bdf795dd6096c8da272fb8f58bfedb0ab11934ac0bd9ae195df7b9b8c9f7fe6c0cfb618f7e28b94e6b86c3)
(br 144
(pk 4 7 0x5e955cd2f1de6fd9de197)
(br 212
(br 100
(pk 3 4 0x10dde74a6dfec7)
(br 92
(pk 4 9 0x7bee197d4f9ddec049dd61b9bac21ef)
(br 123
(pk 3 4 0x6e192721)
(pk 7 17 0x5f3d73350ba44e1be4d225d47d4df331be4c0b1c01e9fdf8b7ae74f680f6123ee3421a7716f64ea7c9cfcd276b12718c3fc9f7d261588465c277f5fabac31eee2d4266da1050f3ef775f782e2b81eab263762c8fba4827be92ef02c7d5e10de8192145b1dd62fb9dd6194377e1e087d713a75867752df5de313bd05ecaaf5d8e77999de77e2a1b1c85d4af37))))
(br 92
(pk 6 13 0x3ad3ec25f2771c1a43dccbee33aa2cd70d733a80aec344ee6a10d2e33865d6ef7d0646750bae4aa84f835f4b1c3ddcfabac67ff)
(br 157
(pk 5 10 0xe310f430cade5f75c18b06f4a237b10f48e713540f527cbe8267)
(br 155
(pk 3 7 0x2e1d4ac1f436173)
(br 117
(pk 5 8 0x1c686ebdc6ad58ee426f88d76ef165c3738af68467)
(br 87
(pk 5 13 0x9198ea079319a5f165c320c8a8a5efaceb762fb842bda119d7635461fdd77163381)
(br 177
(pk 5 9 0x2ac593848f76cdd6607b9826c71ae637bb2ff5)
(pk 7 15 0x15e96e62f9ce5dcdc703fc7c8b6138c7703c627197d87a89203d468e90d719dfa8ccdcd7261057a5feae938c772ee94ea77335f0f03576a3ea71a2dd20d03ce7c3be5c95dd2399995d0556aa578777d73414ff5c3db4037a8cdd29dcd2f5097518ce28c6b9dd907e5761ec71f41e9fefda37ddaab61a393a7350a7ddda4ee5750b08732e37eaa103d55ff7dc5)))))))))))
(br 177
(br 155
(pk 0 0 0x0)
(br 175
(pk 6 10 0x59a9f8b389541caab6471b6e8e6a86b8e68edbdd2622eefd817216cd29c49c066c6b271b15476d35c72212cdfd)
(br 144
(pk 3 6 0xd997d63167b609)
(br 188
(pk 6 10 0xf8229103e088497c721cbb4b1ac473acceb8dadf4f87fb85c1275dcf8424b9c35b5552cbe37bb73)
(br 204
(pk 6 13 0xdda2b9e51a7d23ba39195632f8e522e66eacd17c72e2b1bf17244353e692f97e5f69ee810111cb0aff66935761f)
(br 96
(pk 6 14 0xede7a9ed66571181e098d04c681f2fd3f668725f07df8ff2f9749730a5269feee7171297d46c2e66e0695d4fee2bdde0d265f731bddf5)
(br 212
(pk 6 13 0x116024d14f458b522c85ce94d666d345fd7302369be2d6946d02341a7f590344a053492a37dea1503451473ceaa77194d06dda7a45b33fc0a286f5515e91d661b69edd046ec0f2f9b3a309)
(br 120
(pk 7 14 0x368e49b66a30d2ed551cb77b9239fed9a7076beaa8af61265f48a8c6d6e97d6303acc5f078df0c237b68946b4d541f2fdd8eebf18cd5ead9a8432c2276297ba4bd8b80fe8fa02c3d44aaa38c9c321b63059a340b7562d3bbe9)
(br 220
(pk 6 14 0x713144ae79f448ea78dd23ce0d128dd4702a52e0d588dcb121359a773bf554b19472be2c576aa1f1d5c45a82bdbf0b47eb12cd3e895544ee6041a31e9)
(br 110
(pk 6 14 0x2683e02e718a3507e4593b419fcaaa2c5c4341bb9a58a0feb358aa802368fb340f7334cae7f8a563e23554b2cd1a372fb9dd832bbf571314ed2361e1bddb98425db981f4a3901fd55e9)
(pk 7 16 0x3f44aaa6e4fd26b37b26865e27ba385473d553ee948bbc8cea552b83cdf7b06f49a6efa3856ec153ae0655547a537177d43e36a7c9a35fa40f788aa3f5afd24f47359ac54762a7c4a2a271b9343e07b85df7fd3380f9cf7e89576e65f488df9cceaabcd57e9cf7eca2b9815284ed4b16a1732969e33f4aa97)))))))))))
(br 166
(pk 7 19 0x2637518d0eb8d172690f2776cf808e4aee7d47327ea5ef683554ea04720f00f156b38ddccb3407a97caeb1c50496f93a3b6d2c05cc097fc053e5c68300a7dcc6f55eada0151a595fd9fac576d593e02c257d9)
(br 157
(pk 5 9 0x5f2b080428abb0aa9f022326c234131abd27dbabe37374311bfb7361bf)
(br 144
(pk 4 9 0x39e6707bfe9f10bf4c72faadbbda6d)
(br 155
(pk 0 0 0x0)
(br 175
(pk 2 3 0x39dba15)
(br 189
(pk 7 20 0x848cdb4a9bdcffa4dcdbf7e6f8a52332b7dcffa5c43f08d368fb9d5cbefd244bb7eec1949a45bf7e0991b7dfa5c0b1cbba31acc4e94467e996fd764158dd551d6e0402df1b49debb7edcbf713a5edf6114c48f3dba59dc666513a04b83e9a2b8024c5dcd2cd72835fbd)
(br 201
(pk 5 10 0x754b3ab07e2fc63490151861e5c0a457ea337ea574d)
(br 181
(pk 6 10 0xea577319c4bea5735d41b1c0983f12c5c6ec283d4ae9a29e056338a5b98049d4b732e346cd4df3ce62f6e4d40fc1c83a3904aa90dfd4af7a199f)
(br 173
(pk 7 17 0x32932e7704a45bf7692170204b4c43dce9f2673c91f46f0ca4c378109cb39c4a025c6811b9fb4984f5e37da6236e93bf1849c977046e74db285fb8151a716ebb55195249f021197768d065d9a2be7dec26e7d95dc0a73ff8f4f06f7704f9da673a9e4e044a5cffa8f0aecdfa8e421e4d59d2d22026615)
(br 162
(br 142
(pk 1 1 0x9f)
(br 105
(pk 7 17 0xd7aba4594630ed555bb6b7fb8dc34c47afc1454f6169addf425b45b954be887e11bf3a58fae74896e43c6e9b73a5eb32bd293295bf04c53aee73e29e265ba6c6f33b1579e82da9f2566ec57309f381)
(pk 7 17 0x981076be93a332dd84ff47ea6dda47a1602ae10663e9b13bb5677d4f8ae4f8123ee36862db2cd4a22ab74dd1bd8ab18a8ab3b4ddc984f66237d570ca67639012ae396fd4499d70df3e0df24556eb9c95cf81bf28c7fedc87ab8e7089f52936196e610f27c22ae67683f3eb093fba37559da6d99dc8d5d25ccb79f19db740dfc1)))
(pk 0 0 0x0)))))))))))))))
(br 188
(br 174
(br 144
(pk 2 2 0xc743)
(br 90
(pk 5 14 0x1637565d60c4cec1fbded12c5dcce2a17733c52e76deb8b9369af56c2e738f7191e8943)
(br 164
(pk 5 12 0x3095c359a736c8e18aecd52ed04da4eb4b89c246d27b173)
(br 171
(pk 6 12 0x34ca4e0e86b0bb7b84e5bb3512eee62d372e048cd1b5ceb5b10faab63ac5e3db418fabadd2897b4e50c90c7360e24e4ccbda923775ad3a8d8b)
(br 101
(pk 5 11 0x6ade65ea748c91e50b5e5c38f8bab19c6623f48fd40136bb7ab1c898634026e6bf7)
(pk 7 14 0x55bac35849a6126c9ddaf609732b51b904da5591f097ea3b49ae92b9d7d9d66d8e32a48dd6e18b195ed42df23c6712385121911e35ecb812048cdf612db91b41f27558243296661bb16df7591e338cdb400a6f523d38015718f836230e97eac70667c34569eb0c698ed73abac61ea9ac7199bf7))))))
(br 154
(pk 6 20 0x44dcae26de24e05ebaedda34275d95d341127d21e9f91d3bd7731bbf7a8d0da570d73aedcdfbd57d8a7eb8cb9d2c533865d6ab)
(br 166
(pk 7 16 0xd6ee079e89735085768aa16d156191bc9a4a3ab882513d512c5db49dcf141b8ee349da79e0944c5bf90b09bedcfaa8455b6867774a26d0c92912ea6973ed3f5d4d21bdcf14715594495662faafe34b99aef2c24d57147d5fa0996fa06a3f2ff555134fe89069352d560d1b95dcdfcb5c47f0eba6fa95cb556e30b9f1fce3ce3bd)
(br 156
(br 90
(pk 5 7 0xee7a77f650bbc3056671e8b2d2187a86e372fe616b)
(br 102
(pk 5 9 0x22c8b6ca8425d43fc9df538f14d42d92e43eb)
(pk 7 18 0x136a7f7710487fbabadfc46df3da8eecd94e2753cdc09a1d989c388c59e16a129e927fb15b30c962194975b69b82acfac11669b4e139320fb14f4df04bcaddd37f09f27dc32d98fa3ad36d38582572b17f796d285369c7515ef2db8619ae1b61672285f5b361375ce6bddae5ac3e9db9561256d9b0a8ddae228412f22efac2db5cc3559fc98eaab3ff75093cd8d8b)))
(br 118
(br 177
(pk 7 17 0xc2d61a4e5a7f0d66ebb2dea027a82be3b1b03114c9c2a4d35887bc5baed36fbee73de5fc3dab0c9633faaeec38b14da83d42abb3fae557862c58beb0976e749049c4b7aaaf591be7a05664e43fbf51f5ac216d7d06abbb0261eb)
(pk 6 14 0xd61ac7ad661bc1f0889fee6b4b497686f1a5f01234b6ec4dc3d42d411b9f5bb62309b608546d5d84f5758d5610496de8325a9b71e1e6a2b0827a8ce191afe7593854b409b1b9))
(br 102
(br 155
(pk 2 2 0x1da57)
(br 185
(pk 5 13 0xd4b00aa083637ea349a5d5617105fadb7aa11bb9bf8ed2637d91ec6fd49b0c67)
(br 171
(pk 7 14 0x588edbd329cd62cec7359b2aefa973f476936ce5f36748d446675fa9daf67a32dd848da19fb46950f3ca117049e997c426911d75d971b82cc9b66199b9e9c62cbd209c577d4ea578bd3)
(pk 7 14 0x3a8e739d0f04f578a5b64bae41dae64e378215ea5db2338d17adf7b0aecdfa1ebf466796cd0a8ccbf2d37cf56508392691328dc04a7c59e86edf2fbb5220bfe84b2a71eb0c37131189e0aece27519d56c706fd5b2a1788ce751bdbc04bde8e42a334d))))
(br 98
(br 155
(pk 1 1 0x57)
(br 171
(pk 7 14 0x346e1f617056236a6cccee48ecc41369245539dc3158cbe09491a71d6614f690aa720a9eb1a942a347d6d3d727105b49e9e4173a94697e79843a271309a89dd8e32894be91638d26f7ae2cd4f0a9bdd8fa3b5a40aa7368e2a51bdf9ea8e9f5)
(br 177
(pk 7 17 0xa8af6f10db3ed661679b0402120546973886426bebf42a58a1704a7ac675d367d2a2c2c6d61e4e42c1fa7c10e27282a393a7da40d4fd3c547165647ea10b0ad288c34e505dbe7b8fd6b0a9395c1b9ef3cab4227685ac4ee00f7328d3b9bf5bb012acee75cac5a6dac52686b769c93522e70fe120a9e5527ab)
(pk 7 16 0x4126fd572ab1dda04604e34f76a493882e254c08e34aed0af70e37aeae06275db3710a81490904c47dc6e978458c0a4b9d2eec154f94f58d3e048215a57382a23bb2fd457416384d951286f0d6e220b5fde9e92ed32a23772e34c2ee9fa8e4088699a842a9aab))))
(br 90
(pk 7 19 0x25b640273bd808560a84668e50b007f5a6b173b741f3f4e5f49c85b753e39eec21e8b97c04ca01ee4fe61802e6aec74b27bd0033e58c34b3d27043e7c5f6437bb4d7771c939c77a3375d589c5c0d9c7b1d2c0d1cfea5c938af4669a1b3260542eef5c50a9e5f9e8233804634db66f5ec5edcc097375504ccb11da75d4231fe824b1b6cdebecb98cf7aeb277f)
(br 218
(pk 7 15 0xfe866e395d83d04bb5cf7fbd1ece2d6684dac727616b1ccceae0258e7a6b434d8138c51eac1bbb8ce7a588727d00a7e9ec2318493b14dae18da0acceba9ed6bd0f8cc731b9719ca38482ab1049986d737699c137afffa55)
(br 210
(pk 7 20 0x6c95c5c7ae3d7e9c537d45335c72eb2bb64669a38eacd95b864e31ae576c865367c338f46cd3f57e9faa10c8cdb24e75366eab358542193addb69b9b375e6fe366f5d421937142c26e193fbaf35d9395cd30d6f5c9a7f75d14981b037fd753f95850f73272b86e4e5cfd193aaaeede69cc9c09d75975c3)
(br 162
(br 116
(pk 7 14 0x346d4f656474d9acb794fd66e632af41f23ea997c1b35eb78e81a86d66337354647013238aaf45b93d9a08109d98e4ee09564711f7ae6557af5c2bdcd6d99b80abfd239549b1c1f358caaf6475b84c9)
(pk 7 16 0x6ea1a0855be73c557b89ac3350c269e434fa9e1511cd871f72fc1021ce87be2a827ea0812e30b7d76f5dfaca9b6bddac7922466d4f6d543f1986bd140812187a8e1323bf52f2e0ce9ed37afdc546d7b85fd78217bd6d7b1cb994a75d763fddd84bed691c26a8a0fa44e76766509b1f54548f7f5db337))
(pk 7 15 0xcc1c9c62e33ab2b86934d7ce0ce7a09d9aa675d865dc5e080b58e7a79fe0e4250b73d0805ce090cbb8b89add1cbb8678dc118c3073dd7730187e57a6fb59016c87d6e4d38f9f39e095ba08ce1a36f9ee6b771e330dc124971e73c637afe55))))))))))))
(br 182
(br 156
(br 90
(pk 6 15 0x50a168b00bbb6d63294b6e67cbf7b2e825fd887132b3b72b1865f90bd92fc6a8419a32ec5ddd7fa66eb4fd976bfef0a10d85b15f53ed15badb415a7b73e89b6f64eb3b36fe6b)
(br 204
(pk 7 14 0x376e83ec2f37ea31defc6e1d51c31b4636e9a6faa306edafcd18d462f0c4a21ba454195d46fe8604436a18109aba8dfde5f6167793b6316738c6a33f34336512bbe86fe465617b77b9b64bff209b109b0bca1f5d9891ea650c82546e7958fe95baaab77895b9eb73476dd56edf87c51e377ecea2ddcba8fa8d)
(pk 7 16 0x1e5b3750ddcefc2d4ae3f71b16a22ddef274f57d4ac773b766eafb55f470b711dd569f1ba18b8462fee2cb68486e91192b8b737515acda565f3467450ebac62d4f2da1d135946d1563b617358247d6d9ae194c2fc9d89697e19328dcb5e412b1dbd9)))
(br 90
(br 177
(pk 7 23 0x689c8a9c5cc34dbe46d731c8cd07c09b16b14c1cfb173c7f76eac74239ed17ae2ae629ed84a04a34da01f941bbcfe0fa162ab1b6c10f48febbf98279b136f4c3386799bfa2fa7e8be0433a48084a858c6c5ae34504362db668ef83516d6574d162d261b3280498bf9e71a250a8d4f146d9beb9d42fd267eedad4df9699af561b7dc668ae79ad372e7d9)
(br 175
(pk 7 19 0x3f45dde7c5782633a95f4ee5c0ec82e022bdf69e336e86519c4f9319d6f02efe44ece3ddf7ef5ecd963b74d1330dd30f346bf19a2d8a347cb15b5fc27b20179953b62bf811954f2eb4021ff7ddafd25ac7e4668b68bef3876cf8cd73ecbd8ce6c725eb8c7d0c87576edef)
(br 173
(pk 4 9 0x7f6f86b44d6ef35c72d9)
(br 179
(pk 6 12 0x13fd509dc113e929ae7557d8add4131f6285659245c6d344ae46e726495a5fb9cdaf1edb49823ea0ac6d16dc5b1cfd0acd86e93066943b3e5fef7f)
(pk 7 15 0x37c9a452dba37c98cee6719ac08b9bb460cbcb14ee171d6f93f7e284577d5ff7187f726057bb7d25866c6d128cf9d90ceed1286615bf7b62976bd5fbdb1422d906608b64999408024d4217c9debd8ccca5d697ca19ef731b46fb69c59cd266c573d37f)))))
(br 118
(br 177
(pk 7 17 0x4a6cb4efb1b1d472b58fb314af5c5e5039a5dd61e2f29b87121e7f28dee9582764d846348fdc71e910f1bb5a57a6134914cd632779b3b9b36f8dbb8b14a31c5976e735b7dd3a61badfa3b9fa887c58c791db3bb4d8d34eac34dad5716d72d02065dc12f76f9ff4e2db3638e41e69868a628e1543d76d667)
(br 183
(pk 4 10 0x1d499fdda0d4d036edac670c8fb56bd)
(br 189
(pk 5 11 0x3579fd532b9ae6fa49befe255a45aa6a1bb0ff161f62f4fb8644ecce39)
(br 195
(pk 5 10 0x3a9e59d5e97fa435f51a14c340bd5d2d35567755bc82f73c677f24bca6c82e98b19)
(pk 7 17 0x4b5e89aeee92d5e8e25a3914c2abd7afec0697c9bcb695d7a052fa98576190fadd8b7537054194eaf5d5cf19d68b5baef7719c0c7bbbcaed9beb44688b5b2dfc15fd5b34968bd70c9d49a33ad35c72961f0fa4d78f0e9a5be7186f51c88b7f09558ce3bec5be6d0d194b5ec1)))))
(br 160
(br 183
(pk 6 11 0x45b0962088e48619491a04868cebf2744eac73a53fd218cc368486e793a10f77a95c68cc431bf56cd6f19d423b76bd)
(br 201
(pk 5 15 0x22c1213b6cff4e2090abab769e5cb9ea3ba824af308645e4809eb7f0caebd)
(br 177
(pk 7 16 0xa0ddd0b21ee629bea7d8a0db16bf71a385402495a54728eb91c86cda424b3494a3d6779bcf1b304bb99c06ed2151921ee2092a2fb8b117dc6ef34690adda48125ec41352fe9349fb1750377797ee766b175150a60d495fb8d1c085350869d9834da15eab109db)
(pk 7 16 0x2f5ccd3fa8b0ddc542ce2a38d612fb6ce6fd14d160910bbf0de2c6eba50b577b090bb0d2a746da38346ef6e20d73db7d12897c29a2d35a5d33e52aedcc5c15c2498bb9dfa48a89a6d1cd8f5))))
(br 102
(br 98
(pk 7 19 0x156e9066cad3db3f64cca3a453027d060de8d3c97b309b089bc57aad8499992bf3042adfe3f68aea2a77ba75ef5ce37e2fc9b5fa615f3aa7a0bd738dbc797f7ae966e4895cfe01e43c98dfcba536651fd76ea6915cfebbf1e1bcad36658fcb81b937d349e67d365f748c80967587aed24bfd9865faca19767013723e69d4b8879fead8432e938932ff5e613969c3)
(br 244
(br 175
(pk 5 13 0x17e5521d69b7432fe86436caf40b46c45bc32f73e334f70cf32c652e03fae7)
(pk 7 17 0x69f2f5d2dbe0cfe4df6e9d5e5a65791deb9315de69e2a9371946e916e87dfc7f752588db3e7a434b45fc2b8a0cd7d3e1c7aae4673fab8fe39118cfcbbdd26b8d1d2373bf74669b7f738c8bd79036d991d2b74826fe1ae905fda6502ace8dae7e3dfd3648ed17ae247f1e9be3634ed0bccecadd3d4b833bd49ba572e753cbc3))
(br 152
(pk 4 8 0x2e71b7ae096cc9a846e19)
(br 162
(pk 7 17 0x2445522553c0d95dedcfcb7c37736bcaef73e3281216d134609515eef8462d52b036e9f2f5c98e2db51df9a432dd56547fcd8216a2a34d16cec3c8604e2f63773c5035a4bb16a2a79bd13e7d055b453272f2f9576bd14fd848db51d6f4d8a8fb04911b9eb8e83260f5da47c7b9fc5114f6fa1ee65e938fc17970045d945fa5fb3011711f3893d3)
(br 122
(pk 7 16 0xe955a3f17e4b37417f9102a82bd7f6cbcaf8197f364324d2a21bc75671fa0a75fc99d2bed9c16a657f0d26ba41e399f105d2d95e9317022ae7c07bc798fc5a82f1c5b2bdbf2edcd2f0994260bcca5d5c48bf8af4f97b56488dc09379cdb5ca8e7b3c7aac9808bf902407bc73f926d8c3)
(br 210
(pk 7 13 0xbd048bd2ff3aad46304e3c6d1ca85b2caed804122a1b4be03eddbe39bd13ae797d2e0a1ec6cd9123be1b89f97362dfbd826ed1cdf84fd9e57e657484bbe7c7fe72fcca19049e6c33db1576ae21efb14e21561b2fd775604b5)
(pk 6 12 0x9d6da8e16bd2d1185fd2dbf7a68f78192453ad17f331dab1a8efed15eab874df824b51a1b6bd5dac6fe5f4e8cd68d585a8a3b463f16adb34f917ec285f955f7c3)))))))
(br 98
(br 177
(br 76
(pk 6 15 0x3a4095d4ff1e7f0ef02a53fbc9b8699da63eb599be3953fc7ba0faa563d933a7bb1cb9d562d174962d13f935d20f676fc32508bbd79b)
(pk 7 16 0xe3dd7e72ab528245cabd36e87233b4c9bce1d4e4fe2335ceba71f812ea1cb4fba1e3fba8241e0fe503c988d36c72e199102ebf95a6d6368f91d7750d38d23ce21eef4d0c9ae58db7d33e5faec32fd1b4bae4126ba6d7c749bb4ce94f8d34c37a825f2abe729eef74a69d21555b5c09ce39e078df25f26ba4d757))
(br 183
(pk 5 10 0x3ab08e41a6bab8af4f8f3046e079cf18cfa9f171b8d55810febb48b09b82437d34d)
(br 179
(pk 7 15 0xf5d9dd7fe4326b8266bbcb76fd7c11f93fb4c11b8d9318cff7eae7e825a29ae96ab20bf412ef7938c1e750dff35a3cf0cba67c827d21ebb2512b83dbe7974ba84841eaf2e926efbf01e6b935d33e2bafcdf1fd3edf1551d257e8590b83f9a33f3d5604fd09809c657f29b748df96573fa8432a53197)
(pk 7 20 0x10b19ddbc82a823389676e8ceee65831ff3c630c86685a866dfce374805fa898de33797f558658f2209d8bc7e2a64eede5fc09e466bf19dbabe17d766d8fdc6c63790c87c2e915f85c6719bbd7e197f55a6843ddd7fd4629a5e63f7f19cf26d1974cf9b9be68a8fd2ef558ddae25b5c6e256f62e31f5638dcd74d558ae0aee8dd8fc32c73703dff4c9f39))))
(br 120
(br 179
(pk 7 19 0x58e4754cfd74bbc82c7d2b53cc618d23e880f296a2fecaaa77e4c16b2399431f52e17f5cdfa119c32f519d43a6132f894487b7d955176f5749c724ef74ba8cf761e3d6f528980a9e635dfef7)
(pk 7 18 0xaef2bb0c906197cfdab748558c73e5773bb5ed0ce2ee2faae8491d4327c93401157fada88d2bbf1fdd38a4ccaa1d9ec831c8e856695e9c4eb956865b92adf7f748bf27b271ecf4c5773c4d6cb7c1e0f92d573ee7430be4dfaab269cf7b5773a1bbd2f66d7))
(br 184
(br 144
(pk 5 11 0x38a9eee098c73e2bd0df52b2866c01e864efc674ad36c750adfb3)
(br 177
(pk 6 13 0x721a0a679a7950bfd38cae5061c9cee4ae7d3f97fa60e9f4e33cd37b11f43e195de35cc6ed319c09ae4d)
(pk 7 17 0x2ddbf7ea119c9f2b8337799f9bb8bc519f4a2b748a4afdba6d2fd7c3a6e009363ba95f4dfc0cec5a24e874bd6d6fbf8e6ac255fc72574d0ea333babbbcff4f14efc55f992125b44adfea5c197a85f5299dd9f50e7c93779e67efd567563bf35bfdc13bf7e974e8572fa7c7ddb73efd36e6a0c037c168b99de7ccb7e9bea1a7d5fa4f66ab4919c08d)))
(br 110
(br 197
(pk 6 11 0x1c9cfd910c05c4aed9dd364df1cc3958e286d91a75366566fa29837958b5773a7640dc99c46e5453d1)
(br 179
(pk 7 21 0x3a57285b647e906eedd2dbaf2958bf515d9563eace2476cfc795dd2d9794ac5ad2853c1e5737d8f9b7c7821f4f18e086fdd4ac5af5748a6d93f5d507c878f82eacfab6572e99f021f53fd50b6ca0f3930b1c142fa8aee72e5d2049c313ad971e3f847d50c251bf29f413944135f7f7731b45eb04412613e3675ce22d72a74194db3a234572859c67c53ef)
(br 204
(pk 7 12 0x50e9ee639ea1f467178fd2b42b17dcfaac5a2f92c5b239c1fb7ce6377d0dda5bad97f2692dfb576e1ca6f013abf46efa756cdcc72398e7aeff8f098dd7b2b1ce96755b7eddfa87ba63)
(br 212
(pk 6 18 0xbd14db22f5cfa9c7b45b2674178ce159b65a233a0bf67565179d473ba930ca45dfb319c33bfb474512bbdfcdb12f4c6caae453df)
(br 220
(pk 6 13 0x10da2299aee67ed3cd353e59b30e4d76951c86d1959cdf453f20cd1c4462e96e6f5fadeaad7223efdb7)
(br 192
(pk 6 10 0x364b119bbdd57bbe6cb98ddeb8cae66765a9de19fe8a6ebbe1fc9a9d6c8a76ed218d9b4654375f275b7959fab773751b9b255feae50d6ed73697a537d)
(pk 7 13 0x1e7f5bb9c99cce6bedfeaef0dc4a5f74fe8f2df699a65ab6498e4e2ef05d2d7d2b69b7dcfa8e6fe95ba7f53a73a44e21a766716eaf9d57a6ea46c687e31962f6fd19bbdd5cc0833a18bbaa76f5c86379592b328ceb17748babef91e472e7d5b36f47)))))))
(br 111
(pk 5 10 0xea91e0b45b2775bc9f11a18bb9f56cb6736047fc7f962bbc357667)
(pk 7 14 0xfe6c8c8e99f19d3cbe2b9dea186a50af732fe1339d25f77adc2bf71b769b295379fc78f9f5dd3d3633ade6ca18ca5d59ed2f92295a64dfa3a67c6655bbcced37f4b01d62bbeacced33cd8607f4ebf67eafdecca7a44fd0ea5e911bddf50dc57135578ce2bbb8c6e737e49a3457b3e57e91989bab11af92d25da31b7c68ad5dc9de54eef6e736fd5e9de47a97)))))))))))
(br 156
(br 192
(pk 7 18 0x105ec5cb6ad0dceea1f5626bd5db9b23935dd7096fd65895e958fe3942cd76cf49ceea8fced77b9df52bea8f123dde5ad9a2c320a70d16fa95f975dc87df60796228c6e65b945f98675bfbae290c1f52b77a7c98dc131bb9a3d076fa9deff7e122ed23edfaa1ae4b87d11a6fa9ffb9dc78be814176d58d)
(br 197
(br 177
(pk 6 12 0x184fe4fecee45f9e69314c02ca6bf20f2994726b0518b9e17016f984d6157fb629d8842d4629f9b90535ac537e2518a6391fcca397545ac5420bb60f)
(br 179
(pk 6 15 0x2fc42d7a8c1bcdc722514c1fc158f822037e4c6ee61900d5f7bb434523c98ddcc26c237129fcbf555db823c9a8d361432e66bb9)
(pk 7 16 0x1e2bf53c6e1def50b7d53768791bed867be7cf65eac13a4d4233b32d8baa57db7b2d1e2b5b348a7c5eac3749a45469dcdb3da3d9775cdbf8ef0a137b4d3b649bfbd8329318c0522a16cbf97797483c7f4896a5e9b3aba572751ca46fdf4358b53ae96c9348970feeaa554df52b3777b9e1)))
(br 187
(pk 7 19 0x6fdf931478629f71ad3ee995d23289bd89ddef6e614ff84bb749c5e68dcfd4c2eb9b7882bb56620f084cca1c93abf3fe151f55a398574b9fd51ef0b9b74ef7935b64434ee6d99bb12ddb09ddef2a3b9b65fcd76e17e09574927094bf56db9a18d)
(br 155
(pk 2 2 0x7f05)
(br 203
(pk 6 12 0xb1ba70bca44e736a0fc53db5bb98e4b18fe1702a7f7108946b2fb0472298091f7b8e49a49dcb9062c83f0df472db71a2ff6c7f03c360a56a9b9e23358bf33b7f9f73ef)
(br 206
(pk 7 16 0x47ae67c1bc2851eb1db5f8f1f16b7cd59ad84066dfbbcd6579f0d16fcd7b60e824515f5cc02488dcfadd68fdfc11398fdfebc233fb5e3f9b94f252ed6454ce2bf35408514fa6e8b91f70a9df908ae9f01478a64f8742426bf21e8bee4f80b8d1c6f5)
(br 102
(pk 7 11 0x3fd057e3f82437ee85310853251c6c437f076c32c36d8feef06ed537e1bfaee8172639860254f51f538fdb1b160d14268ebf86027aedecc42de453b941052e40f0d3fac6ddeff120fc7228c730b05b92fcae251ca8c552fc2894aea3dbea43147871fb9f7e1)
(br 82
(pk 6 21 0xe78af359b2329ac620af65b1c34db08ea71f040036fe02a558e45de9595c4ac3d46aad1f7eb96c8366195687de4efc0d61eaa3359d609b908559351baa1811fc65e25cb5f9db)
(br 92
(pk 6 11 0x1430dced923c33b6084ab0ca78e7aee90c8f2efa80a0f897ab9b64be11fdd2ef057891e087aa858546191be9215431602f743f155ed8d)
(br 87
(pk 7 17 0x293025d20ae6d51945dddf4fe1dfaac5e2a18673895cc7215d630542d98605efc3b6015e498d7bb84ddc9c26eeff47ac6d146a8860dff55090fc4129dea2d78e7abbc2fd63ea2cc9f8f50c5ed8d1b7d5de1d708c7b6f37ef72b08205df10d04176c6dfa5e43750227c3799df54e4d420a70c1420f558bc6182edb9e09886ea37bea51db35c6f7dd)
(br 179
(pk 7 20 0xa79aa4e18ddccec9cd553dfeb1a3da2a2c22cddfcd64229995063cadf8293a59e09b349f4122d040d29ae5f8bf6d4f8535884ee71f05f7bc0a4b382b4510ac66541459ac77e7973a72fc2453eb0d46a11fea143f1db)
(pk 7 15 0x2ffaae5dde2b155820c5c3eab95884ea1268f78ed9e2b104a04e2d4704abaa437c31ff9c2082be8153c324443cfb7d43eaffabc563de16647d5ee8e912a746d271c8096d864ca37788f6d277335db20fa15cfd48b49588577fac60a8ef150b6618e7ea5c9ede1))))))))))))
(br 174
(br 98
(br 110
(br 192
(pk 5 9 0x168dda64e11a9412713fdf4f12d1667fba48f89bc05e24c26edd79efb98c67)
(br 187
(pk 6 11 0x1255217578a447482436c848d35de4c19bbc9ebd69eddce97f1d5b453c3a6063d57216908c7b63467)
(pk 7 18 0x19eea5633bacd61b6690d7fb4c98cb6f6bc262ec26e3aa07eda71b3b59aa20d235fed9c9dfc3f8d4bbb0dbbe5fc24dec9f4b173700584983e57ee13bfbbe1f9d1ecdc9c958d31f50ff7518de3be3ab686e11d29cbb1a6bebc3a9af09361ef66e298ce35ac47b43ccbd7bbae184d7586862b935956370cedbe82f28af7d78f0be4cb469af3e07cbf0c5b2bef)))
(br 102
(pk 7 19 0xc998b9c6650214deca917b260954419064999ef804a8a5e02df3ab0498556f2ff784cca330be33265c33ab4de88ca012ca0797c9875ed2f2e43efc25d99461e4cbab83bd35bbda04e12b8693497f0e376a5d450c27ab75010d77d34864af1c7878df3f9fed12eabed6e930cadf2e96a34fdbfa5af194ffd6779fc32921add3bcfe9a0c99ba8ff763fbae137)
(br 193
(pk 6 12 0x1b5ce95998d61ab1718d67d61f67b7af8a1a0df4dde92b8620d3bad657b142c9ad186434f89a1f2ff7819232b98ac277aa97d09bddde57869f9b)
(br 179
(br 92
(pk 5 10 0x3fcaed10ca18463887409d49a33344664cfe5cef9fdf0db0c86e2ce61f935d2dbed49)
(pk 7 17 0xaed2db0e37fbac131fd7099709e88ae132bbaa0495972343026c777f7a573a59fc660e9df0c0824466dba805df8fa56430c8488eec39cda739b759f5430c9fde24cbef88643dd226ef11b1dbbdc1adc6ef63e3eee23bb0abeec2df0c9dcd64dc619e897219ad85debb3bd0e85a2c7dbed49))
(br 109
(pk 7 17 0xef4ec0bd930c8fe5d0c55865defa73f8f6e9de9f75b76a295e3bd8e4c1f19c419baf67f9bdd6f5c323bc0c31b5c4ee719fcbe1e17613faac32eb92064194d75467bb6177bae564319bacab38dde86fa4395bc78bb02d3494dd1)
(br 95
(pk 7 14 0x6696434e0b8677c25e4cba8ddcab759ac09795f474188dec2fbea1330ccac174fda2ac6619a7c2bc0865f7bee896ddea85843f40fd42dfb11ac6350bd9a2a1db78a74d18afadd78bacc76d7f0aeda4e7f3c48c6b7499d24e92b9ad2b084ea879c6f1ed0988e84be1)
(br 191
(pk 5 10 0x2386a8f710d57dc08ceeb78942663ac03f7f)
(br 59
(pk 5 10 0x21ba9fdd2749dedaea5786b11bc4b9fd514bed0bfb49)
(br 81
(pk 5 10 0xef01e0921b9daddec5ed48842a1359986304f48f6a133b5e65eb)
(pk 7 15 0x3a4aa19cb3445deba5baa087ca1013d5a2e926fee730b16190c17edeaef1343e76bbdfc66eb30e8866866b38d56eb7786236aacaf0bf6e284ec67db04a8ed118fa4ea91daf38cc7c4ea2f1856fa00bad3b09bd4671fface374971dd6f48bc4ba84eaef1d2305eabde2cae88a3ba4e30aa76d19f3a5d70c78f751fae3add38a87563afb453779d30cef4378efe19b))))))))))
(br 90
(br 110
(pk 5 12 0x3db4db2965a4d22b79b3dd0c86f63faf56e7406d25dd228663)
(br 160
(pk 5 9 0x71885cc6bb9b1584bb3fd271c5f4c7d4939a1bb526e468c2bd2ea12f64a470aa7)
(br 157
(pk 6 10 0xbd39ec3acecd8dabd6f8d53f88d3b98a885709357bed68fe86f5c46e7762d1be55c15526b8d3addc353b9a198a236da18e81)
(br 177
(pk 0 0 0x0)
(br 152
(pk 5 9 0xb132976b932ac6addcab7702162634e6d50bb9773)
(pk 7 15 0x67758cc9c212e1730fe5b9ac4bd199feb119c4babbb128a11fafb2d30dee5e8742a276b1829f1186577f1ed30e9702e78e2ac6775b5eb5ccd72e562e7b649558ceda13e0f93de956e7b40ab0f2e7b4df275ebbb8c44ee6fe678a3bdea49fc7f2d690636fb9e28d7bd613fdce8fb0c7012e2331c6776ac42afae6673639e2934e6fe8f))))))
(br 144
(pk 3 5 0xcceb5bdbb6bd)
(br 210
(br 142
(pk 3 5 0x7557ac52e6b)
(br 92
(pk 5 9 0x5ae63a49a4d39dfd674f721348e642df5c91e3bc854247cb39a4737f2fb7dde4799a31)
(br 212
(pk 7 16 0xfb8addeaed7f4338cebbeef5ca84bf329c6a3354670be2fd50d69ac0649bda1bbc8f76909d5db7f3e06ee738ef7abb5decec086fc8f0d5bf23e59fa9c6b950e2844bf5e87388cb57a437e23ea3ea47a7433b359b8cfcc1acdc67e63aecd73ae5d66b77c31c6377aaf4e3f5c9d9f6d)
(pk 7 16 0xea6d27482a374954e277f5cbd6ee135c77fafa2cee350813777f8e70aa73fcc662b74ff6ab982665772105e711b82d5de37774e63355ccdb7bd6fc5ea0fcaa7d6e8556bd7b91dee37593a4d36b15da866b13a0fbbb47cda13329c6f5c6e3183718cd5bd73bf3d7eea3826beab937951e31))))
(br 154
(br 92
(pk 6 11 0x51d38a6d10d3d9af76277b923384d2e33cf82e2b8bf775a446791c089cff1a6f65c84d5db)
(br 212
(pk 7 13 0x3a197f045f5045f15f3e09a9f4aefd761d1a04bf772fddc8d4221090427f936150a70ddcc34a15bf9cd55a29fc50486ed7a853fb375d210aacb44689d93a5646c3c6ee630a566a8845f3683c00971adf61d664c6e63ea13f48dc12e3)
(pk 7 15 0x37cbf4921ed3731bee8fa9f768242a5573c50ddd31bc1c228e6e09712fc3114d24127f86293bf0c49c69dec2ee7f9b808a8e29faf3e335cc2a2bb2611275ce0b48334ab347e4edd550abd70ddeb80b881ac25d4777c8e82e3053753735c43c312f9fcd23418da7cddcc34ffd515cbe332bc1b8ce3bd3a29cfb49ec6777ae4e377244718b98cdc1f7dc5d1)))
(br 110
(br 115
(pk 5 12 0x7a189f436903d84695c6ed301e461fe9c6f8789d69fb)
(br 109
(pk 6 12 0x4d3e0af07df53ee6c287ce18deb86aef4c045ed8796e3ec2e90af07dd26b614e1a87bac5)
(br 91
(pk 6 12 0x5c564efc50cae743269c51d3e1443119609bb8a108cebd70b57ae233e526ff688c7b6344e26319aa210dd373)
(br 97
(br 95
(pk 4 5 0x6b32f41e4ebb1f5b503c4351)
(br 189
(pk 5 10 0x4faf4dae9139693ad14302024c695a95b3baa46c26b21aa39ac9b76f147d01e7)
(pk 7 15 0xb7b2a516ceef123050dde045a4d1ab2891bb5ce13de93434d3a28e7eaa5a94026f80bfd4a8707e1a77dde86f5d4a34bd0d6d26f2181739bac21adbacc7cad9d0f08caa43c5798799584af046d7c59d87995edf44e7d276bd0099554b7457cf93ef657369eba47dab6735437ab51008c61a0d6d688f94ed5bf598daf56a32b061fb48dbb)))
(pk 3 5 0x4e170369f77ad)))))
(br 92
(pk 5 9 0x3aa48ef7accd503c07bfb09304edaa544e391c6a3f3d80e9897a1e0790f7)
(br 84
(pk 5 12 0xcc00bd74923e7af0ac02e391d5a8d109eba560f8af6149372d)
(br 160
(pk 5 10 0x5258789dbbc04c761e02ff69294052d245c46de53fd389dd509)
(br 115
(pk 6 13 0xae86219fdda57c7c6e2f7637da4341e2354409836054a2376e9904cecca865713887b7d7)
(pk 7 17 0x1aa71af523a7c48e7fa8cd55a3543a1b764cca1361e23022103ee93b48c78f17d841b2686568a1f2b4391c13408850f355ec579be7f5ee1e68b09fd7c3de74669bdab421199be0917c665789fb4d591f4c6103da292864971c8e211a4c63b3ad191deb82f3fc637b19a475e30fd660bc61fa6a8a2a2b0f32de86f3a5feb968da5a5f17ef4af09b1cb709b97)))))))))))
(br 166
(br 192
(pk 7 20 0x258257ffab1bd75bdba9b784bd61458963f15e1fbcd85d6023fa9d5f6913e7549d14503d8a4d4f7d4ac75b986457b0afaae6c6942d7a967549f170cbf94f968fc22136b84aae394d1fc1351f550af538959a659fd7ab4ae2fbdf31cf68085b35764c05cf4fa6fbd9156dfc54f8af769348593401f59caa44ad6556fb8a72e64f8087285bf715ae34e16cc3)
(br 177
(br 144
(pk 2 2 0x4f9cfdb)
(br 216
(br 197
(pk 7 13 0x3c85a16700afc670e656168e5d6b380cdb692b6f8b5ee6cd211009a4ddcc217734f51c6fb4df895631a7ea16b10caadae6b26d2e6ac81a43ff5d44ae6b34349e504966a55e858135973217d)
(pk 7 14 0xb195e1a4d159ff5d51f9361605c6e03fa8b03d625780ce8a85a7ca18bb96d8d6d1a0cdb55fe9b562d73c9c62b39c71f96ac5730bc269135d410f03fcdcb6b989ae6340d23368d3b60db9731a50b02fa34869c6d725))
(br 212
(pk 6 9 0x168948b69b12e4794d2ea3f68442b42d4ee0f956a2e87450d76553b5fa85a6c4253ae2b2a04cd)
(br 220
(pk 6 15 0x1202d56a2c84cd147161362e7813421c6166917cd15949f3975b119457868e79e0dbd5cf7e8ddc4669c6096e8af610def47)
(pk 7 13 0x146d9ee86e11dd8b922fd02bf0af06a1ebb3dba8e6c62c94c27d012a96b247ec3f9e50d88afc530b7c73f143961dd091246b04817eb2922a319f5e7eb09fcdc02c26986bcd328e4ea6e755a4c19d7e72c25f8d35c15e69dd37eee226dc4b46fae5c49a3341e6afee7149b0bb1211beeffad99ac6f9fe33ecc43634347)))))
(br 187
(pk 7 14 0x1ccae719b40d271cb995d636947efa26a3c1b5acaa8d6cac49a6caf6ac8f750788f7e9fad9f3dcdb2fe2f45f73d3ab48b57732e7676c756d4b1ff98e5b26c9b35639f7afe4d45baad9f)
(br 144
(pk 2 2 0xdbb9)
(br 173
(pk 6 11 0x39e4dfc0f2a8d358fa7f371f5393e19a55024ae94319a47d4eb454e5fad0b89c367c257d37db28e0fa9d697f2aa7e3f)
(br 179
(pk 7 15 0x73c9d1c6e79cf2f9c6c20f4b3586e23d4f14a4e4d81479af6db491079716f3ea0d59a74e2ee1bc1bc27aae45f0113b274b88b91eec212efc6e3386f26c2192f86af2cd6d0de8f03fbb6a37f116d1f1b304a7dbf554da3f6fa871bab6d519450b9628efe9d9f)
(pk 6 11 0x62ba976c236b14c34775af5fc3fb6ff5bebd1fd3b3e51c6edf9576cd762beab1fd8a369ae5f550fd755aa7b9f55d6ae0f)))))))
(br 144
(pk 7 20 0x9f558095cab79c70bbb8af5f85cc613ebee703d422fb9faa2ddb27c72e7c3c57b089f83f37f2eeda4d63fe8eeb10e99deb885cc2c6c17972ae4761e5a24e8968e9a27d2d4ab9c6cf3a8206da2ef7e4dfdf11ac93e078749c9f7ae97e3f1c21f3e4f8af02fb57720255648e07b0f10f4a9363970d2ab41f934aefc51d7f9d38ad025fd2e7e89ddda24e7d57724ded)
(br 177
(br 155
(pk 6 11 0x34e12686f778c2d28592bfadb13ec26eb0ed86bb4c592bfb04ee925cb6c9c695cbe9b9fa9b627ef3c34aa819afa81fb48fa57d89fbb61ce1c5)
(br 171
(pk 7 14 0x1ba0445c9af3042a02a07b146c8938c7a3cf8dda39944a7d37736901b23acc37aecbf270628b7962a8e4d02ca79a33a4ad644fb173ac24d6e9f53803041215341ac576dbdc2ea3854fa6e057bd1ed9476b2e66d5f)
(br 175
(pk 4 7 0x146b404a501ee3729e5d0b)
(br 173
(br 162
(br 201
(pk 5 11 0x341b54b0811738a794fceaabd7049c6476141694b)
(br 212
(pk 6 15 0x10b4c6760fc5368a210bfdd6ff7939f0b353ed3dd0dc77a1e7e51dda62ebfa7930a293815896c1614b0b4050f6e853c219d691a8228a739e6ac5ba5a37428a6681374b25)
(pk 7 12 0x1ceb141fab398774e748e4d88dddce348b4e34181551ba929ce2370af68ad9ab121eeeaa1b3e0ee373eb4d7e34b5c7768e0637ba3111b6651a7d38aaa35a77a442623ee1182173bdaa437a7dce6e51dacdb3504ab28794e3f)))
(pk 6 13 0x31c7220c5b9e1aa43437c118edfe8e206e392769c5ecc6222f7457bb5ce9f2728442fd33428a9655dbb1))
(br 197
(br 192
(pk 2 2 0x3917)
(br 189
(pk 5 8 0x29e57044f36fc7fa45e4f34112e0a80b7c4a21edf3e8976cf37bf5)
(br 111
(pk 6 11 0x4890f07dbbdc48f71bbf4b97c069b54615d526ed8f76b7900fc8bb90f3f5ddcc6f472ff53bb5cf8caa36f86cd43dbbd5e7b82af5ee33971fa8b6b753725)
(br 210
(pk 6 10 0x12aa90ba33b82747c43cf340938d1caad21f53ed64aee6d3b65c8bca6cc9d8ea34f99c9583e196b33717095ac93e6ab3a7cda5540fcaf6b)
(br 234
(pk 5 9 0xa5156b38255a912e022d2a3df854eec22e6d519e6b590ff5)
(br 215
(pk 6 13 0x32e8baa4d2e7d41cb75aee4159f9e55368aced773edcce4f283f2a92865f4256b93e6ef557)
(pk 7 15 0xf341aefd8b3953c57afd8f723f4e48783fcf122fdbf1b9ad845c910ab4a233cd51c12725592b3a45f7744f9a79a43c3fdc2aab390f7d7325ea0fada08869c4f36e41bcf1fa12e1bf1729443cfae7956b3f716858d47717afdc5cb62f450a9843936f70f9dc3ef72d0e272d2128ac584add21ef3427aea93db9a7c61eada28cea6b8b09256ff9)))))))
(br 185
(br 192
(pk 0 0 0x0)
(br 218
(pk 4 10 0x16683e06e721f1e55670ca942bfadb)
(br 210
(pk 3 5 0x72490973d1f5)
(br 98
(pk 7 13 0x1a79ca6a15286e2eee0f86f8238c7253ded761f3f4948fcd20fc18584a6d1c9be7d2b9bba6bba52d0d74a5c6534898482992b779ce71c88d047720d05bf461fea1bfd42451f55a6f894da1f15)
(pk 7 11 0x739ba39d643cd6b3ce348d5d643f0b1ce250e76370b0a90ac2a0a8e617acaa825ac2eef06b7c9de4737e739c5466e15d0f5194a3751826ec0fee6b207847b34ae2ed36f904552ba1ebb0a6df73edb69313bbb1c6d14c9cdcbb2da30ff5)))))
(br 191
(br 162
(pk 6 12 0x5edcc9da65d93e5ad326a7938480d10d456993bf095fa9f7793eefbf3710f5f8fda51a545372475de997661ef6fd1b987d19be4e94bf2339ebb129b59510ed8df8b69c8bef7)
(br 199
(pk 5 11 0xe58f7282210de037210c745b93e8e772d2bb01b10aeb94bb1a3)
(pk 7 16 0xd2390dbf778d26e7b8b38c053e0e436fce3458418e4dc046277809c6370c8337eaa03e6bb4dc8d653e4ed33380817b98719c4d3aca7dcd42ff0cb4cdec4bf015c833623dbbcf280ac60963465886e9dd8fa6b8e41f2953e04009066b824f28e4621f6941f01551c40f9aefd6386b4dc871718d71ce9884026e00b5f6c1aee3134fb4b6c0fa7ee70f768fa57d8f7)))
(br 179
(br 218
(pk 5 8 0xd65e26d055f4ce85443d3e12392517e878dbe2e21f5b4d7349fa77bb5b6bf0925556b)
(br 90
(pk 5 13 0x77791376a8caa4e9215718a601893a7a440a489f1cc1129ce25dbbffd6b)
(br 98
(pk 7 13 0x8bca6db68e42a811192a7cdb3bda3e559f1a5acbc90f6cc9424fd119da2326a78dca56f98cb87d21ea5638e447dc5f4c6db3a31b4df8e743caa739ac9f47de769a1ed23f40b4dcfb66db6905ae77cf8fa68fb4b6c95ac17eafd2bbb8ca4fb4dac67171c6db4dbcf7778168f9fa1968c9347cda85df8aa08a09b4e3df15)
(br 122
(pk 7 17 0x285ada219054273e1996720a4b44aa6aac67754514f82d6d10c8c759031d28e4bf7f9ce3552b63d28e4175fa7dd5df9d1cbfdae08543921e1cbfc2ad768843f4b0a2b593acf9c62a90f5d8e7b8ae76b597250cb48d62e374881267209b47f8c43912a8e6d48f5bf0464a3951c5085754b6b47b83724df8b82ab537d67ce719db)
(pk 7 12 0x348e462932393892266d2d91c4212354d210fbb7908cbb03c47053ed323b6c43dc6d4f8ef239365a55db1b929afbb1a443be5c42d6335e8f803beeeb1c13c86eb43111bb928964aa39b44212bbcd67d7f93f63dbbf)))))
(br 212
(pk 7 13 0xdc755a3948994e753d223937fd1add45df436cf8bef829f4a7202df9f76f703ed29c88d362fdcb475ee6d6cc2aa348968105f9cb48b172d77bf5ceb90a813725105622eee37fd3f572a1d983716304aba3ffacab664a6713fddce25d1)
(pk 6 15 0x49c809cc6e73a0afdacc12a5338b9d40fe832c94adce72917d771954fdf073ec367e3d16d6ea6e2e2a812b9ce028b6d58c9439d1))))))))))
(br 179
(br 175
(pk 0 0 0x0)
(br 171
(br 153
(pk 0 0 0x0)
(br 162
(br 118
(pk 1 1 0x41)
(br 105
(pk 6 11 0x1b61bd6e04e36fd18cdc464d91efcd3480322d1f254c636a0b15e4d3a2adc4feb2e70c3f25584c72883cf5f9e4cfd3f522f5f8d8c618d84ceb4cdf7)
(br 185
(pk 2 3 0x1a623bf)
(br 95
(pk 5 9 0x3b92884722375db9c31ef84673d229f4d3ef7008493)
(pk 7 14 0x7349119221a609f56b9c68a46657395303c08cb7678f3ed46f94154815f276e7a8a68ac52cd31f68a5a68c110edadc6f378f5cb76c2a82d11668df3e4c911b6b77ea3dbaf5ca3a450b2d3668ca2d5380d45bb3e0cb516b3bf497d26bb09136044a230ddcf33b09d11a08dc0823224888547419f5d9314a2301917548b9f328ef7)))))
(pk 5 10 0x1f5a23c9e5a526654d84d7c9f36697d37a24d824bedd1365f0ca75a3b6c2dbfab7)))
(br 189
(br 105
(pk 6 14 0x15badefd650136e4e36b9c07f491045fec24de411fe99487a45bfda9f0696d9e3f59368091a6da64969bfc9a457cfd6f8c6e7af1fa21db3f6dde448b4adc8cc50de6d6fcff7)
(br 152
(pk 3 6 0x146fae788d3efd)
(br 115
(pk 6 10 0xdad3359bf44e9446098e7f584cb7e36a514d8f3b7cf2dde446ef63bf608caef0df3e04d361005faaf6edfbb)
(pk 7 16 0x123a2c98dfdbe781276f5cfa5a77bf5479f09996ec2a979912fb140476a1696d65ce4d22025fd173107e9d2cd0b349d83f3e8acda295c14f8ae9f62aacb9a5b9e7109b08cab09331c130bc84f954898da2b17445ab4823cd297faef08f34febbdf45f11f28bbccba21fffa32e8c15d931fa676b7b594fb4d764c6f09e1dbbf))))
(br 157
(pk 5 13 0x17eaa4378095fbb93328943a1bdf49a154bc99504d64d6e1bcdf0de6b7726cf817361)
(br 195
(pk 7 20 0x6ffa2309c951813d112812d7e8495c046fa02b19d599688d3780aa6a5a8fe9315dcc1f4ceff49edb69e47f93995fa4f45a3e1cb75515bef84657131befc91732f9be2f286ef291b768f9c6da231952296f25f265c35c586f0e9be545a295dfadcd6052c22ea37eaee6328ddcc4626d797c515c57012de7d33bf23763d445c4fbf5)
(br 204
(br 192
(pk 6 13 0x6512df82668a5e57dee15efddd8e0c5bfb618cb58e37694ae445773027331d2237318e5a6be01a3eae7)
(br 187
(pk 5 11 0x195a611f7492704d66975182623eea34b7109a8d6b9f5)
(pk 7 22 0x550b58d5cf27186f027774f0fd52d449ab3b4c09dbddeccee477e0c7ce24d4a5da95b3bfa988dbb4f4acefa6329281366d1959c464e808d37f6357731669fa9d251b70112f9333b7576e58df266d810dec2e6b42537c46e6631ac26b35bf4a2579d0e92b6d730236b99f45f5da9eb342552b2cd012605ef5daaa78dd55697ea37d464cdd51ab877b742e9e2551814d)))
(br 207
(br 218
(pk 0 0 0x0)
(br 162
(br 206
(pk 7 14 0x2565524ddd841784fd749021f7e4d5d246efa10f29866d1f3350b216ee334299ad0b50647b540bc6efa118023e5265a47a1f2b2e21e92372a910f2f9761964b0a65eec7d7ae97ba358b8096f3)
(pk 7 16 0xa79389c24372e30e8f91e613591e23dbec3a3e23c6287b77b88b02a30c3accae43c12f24d227e8111e6e5c1747bd72ab77b85cca6765f58cc2252f809941baa97cb8576cd7ebe8dd85ce6f6e8a9fad9b7c5f3fc87970bed1614ac9bb91b742692a56ebeb9a3efc2fb753a5068b68ad62f9e4bbb9ad7fd5db))
(pk 0 0 0x0)))
(br 183
(pk 7 18 0x36efd46d379263aa4c8c370b4984834ecd2dd549379bf0464eec2532e9be826376761c6df616dbaaa3b449a1ef26d88c9402913edb9705c4c4722a3f5dccb704aa358faf3da2aec74b)
(pk 7 16 0x4c65118aceb49abb9df96e9108cff7eab9adccba8c256289846e2acfdc12a51a88b8836984f742457087b4d764ab705ddc8c878655576b141121e71928b7ee11aeeff592ee8df41b9348823263712b7efd472c2f91812ff9f5d1)))))))))
(br 175
(pk 7 17 0x4fedbf4bed117db404569385ca72d33862eb78bbd89c78cbda47963fa3768de8927188412375f82f2412b1afd8ffa0dec418b7f46e44efb1c6db6898f3e0f0b4676efb6f97d22bf27f1bd45cb)
(br 152
(pk 5 11 0x96688ae655189c0aefaa5848dc008d29c9f54b36a85fa372e0226d2e8f)
(br 183
(br 187
(pk 7 19 0x15569fd7bd4d64e390a34ef20fa8e2d14c1f9f73ea6b2b8e5a433b4f939e684655d32651bf83e651c864666b7d0e4fa79a0fbcb995faa0d069f10f6b303d76532749a8d227e6b4d5fa864d63995bac7f9b4b)
(br 171
(pk 6 14 0x3e9751f57587deada0124d47d5ec32914e17deb824fbd4af4f3f41f05e78f3ea6bc8fd2ef6f2277edd611237f76eb0c9b8d9a4c3ac2570ce99d6338eb375f0cf3)
(pk 7 19 0x13e232b8b82546e6c7ea9627dbad11bf52b89fea6bb474c724c1e3c988e7dcfaa5b1dd6b431f5e9739e9f10f03da2bb2bcf358499acfcd27c5d3aed7c3cd2361253ea47a8e2bdfd7b22d464e13e4ea2b4efc318993ed25e8c678f272b0aadb68feaf457be9710f15ea3c2125f62da7766e394d)))
(br 187
(pk 7 19 0x54cca0f27c25845da6dd26c748a8dcce6a35713e770d1692a8444a4bcaf9f09b4dbaa3929c01f28995ba03efc980f2eb584212d57ea394d0da08b1498db3e911f5a2616d275aa3733ab1d841b4fa676650e937751f53abc86ff6f148a7737e946f109d689351cf8ce82bf39e12847881e5f27faea5d6debf8df4f9fd221348976135a8facb)
(br 171
(br 109
(pk 7 15 0xfd17fd58fbaf21936c4a6d37516ef79bf77374667c1fab791ef4da5c09e43381ea9d68c0bd7ed66a31375820822fd2d0297f8feac72e0049c5a8eec329a2944d75812ebf16ad35f04c17a454601f88fbb0cb9e1)
(br 95
(pk 6 12 0x1df6cef8e77d12b8ccb76da8d8e575f0f77e757b4e4c32574d3abd874ae19dd75836d1b9f57b2ba47082d0126a35fc5)
(br 123
(pk 3 4 0x677a6775)
(br 185
(pk 5 9 0x26a303fabda4451f528cc7bd0cad53dd6577b6d)
(br 102
(pk 6 13 0x17dd78e4d1eda49c9d63ae7441348cf85f2448dba656f9a2b14de2302369941126f33b07cf932f7cdf85f26a44912f83c99751f5)
(pk 7 15 0x2aeb792b8a30b8ca273ea30884c5d3bd4eabd2f4c6f105db6eaa75045e827aca277b767c0a8d222a1ac82e97dbbaad24d47d4014bd47d58edf4d75af9478a31da409ac526c75f4b0a8029a359629349b1d7c22d27aeeed9cda8fae8a7))))))
(br 173
(br 157
(pk 5 11 0x1dc9b6e81021f3edd260fa940cad8413f69f75497f75f9b8651bdfa0ad)
(br 154
(pk 6 13 0x9b6e9de7c65274422dc9d3e9a6fc5e087fa6c097f6c1713025f7b5518d25397ed33d994be91139f37)
(br 195
(pk 7 17 0x48b84caf0201e07d7f8788fb84d03f7726c8d94bd5f4e022298252b32cd03c9bd88c4ab7a87b17ea9617b9e197893ba27b049474168954a6bdfd0987e54bc5c4c2202568b4baa57a49777299b9aeeb)
(pk 7 20 0x4b0277e5044cd2f4951995dd3a440a608ee8b92a97be8af1ac3e5f489b86e91ea8d79c7da5a8d224a0cdd52651a49878af370f811c52f037045fad7ed2cbfbadf01f05ea5049c7da59282e1f034f1baea92a4d8edf12a5e0f8dded460a79aa3382bd256f975f2a4546f6d302b7a85f8bf57b0aad75ab8f62643d28a582bc0a8d3916df275e8245d46b7a8e5d60f))))
(br 157
(pk 4 12 0x58bf41e7202dd26d15d89f2612c2c7)
(pk 7 19 0x1ba14a4d23d5fb2caebb3acb83fc9c57bc8b8ddb5cfa810756fda28297b4c9a8fa8ce96df1763bac1e012722fd4aefd0f80fe51b9307caf4a1bb88089cb802234e57176984a8fa9d472374b6efecf8f2913752d8f936bcc7dd54e020049b1e7cb83a92c7c5c2547d45293488bf04934bdcd4291570b8efe8bf0efef8ad)))))))))))))))))))))))))
(vacT 190))))
(vacT 126)))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(vacF 131)
(brp 156
(vacF 156)
(brp 154
(vacF 154)
(brp 152
(vacF 152)
(brp 162
(vacF 162)
(brp 158
(vacF 158)
(brp 160
(brp 120
(vacF 120)
(brp 84
(up (br 82
(br 101
(br 114
(pk 7 15 0x2cbfe38f439631dbff329b0954ca6cf5535fc1c1da739942597b19aac21ef64f50aa6bf2e5312bafdce18ba566644bcf543373f0767b1599fa0f043d73b9601dcfd0fdda6ef0365d9926cf4be26e7e34e697987aec34ba5)
(br 94
(pk 6 15 0xd88eef9910dceb56f4dbbcc7bbcbc9c0aa5f3f43af95e25bec35f3fee877b0628b5ef73f27a446378c93dcb5f8616793dcba06d2c9decf64e34991bb3f9249874b11d31a5)
(br 90
(pk 6 12 0xc63b71c635f0ef9bd9ed0eb41ef34b1a7322c96e571affa6209dcca1a1b6765e22ad279f87a7b13d3fbe507b324be4ab845ab654e6f61d93b0d5ecf66d8ece90eb447)
(br 92
(pk 6 13 0x274fd1139d9ba23a7e4fc06e657c18f13354e9fb9a5f0c1bc3b4f8474fc354fd7cf697c92c89c4501a95ecaea3808e9d3f02b1552a235363f943f8cf608b3eb7a633f22c473d)
(br 112
(pk 5 12 0x56a274442b8d59575c06dcee23535f9539223968c621592d7eebb2a23968c63b)
(br 180
(br 194
(pk 7 14 0x5aa665774fc45e57b743a0e9f96a277b02ddc1b2e5cee761aaff99cedec6a3a4e6639c63dce0dae5396afc96e77246b5625e9fd6a821d54c0b773bd598f264b7b6e895b6ae3cd54bc6a8396a43938364bd6f54ddc998f27e96357b92591ed2f051275fbab3f0172d25cd)
(br 202
(pk 5 11 0x7fc826d165c3f7ffc96a1c14d4c27ffe7e438a52cf4ff8556e45)
(br 188
(pk 6 11 0x993d54d8eb789914f8dccd4a9b1e49688bd689f6a45a5c9f67b1664fcb147c63d444d53e553dce945a2d22a224f2f)
(br 85
(pk 5 8 0xf1a0f43f1bea9a2c9dc9ee2bcb7e3d4b1aa0fcc3d4fd8ee72f)
(pk 7 15 0x1e8c7a98223df18cedbd1c9f8f50e979398f0d57e5aa50579a5fe32e4bf3d41a3c33d854344f47ab111271d54c5ab72cd2f0a9986a4ec73dcfc15e65f168f4bf1ecfcb220a7c7487274befcab7f243a7ee65f79a59909cb2ab2fdccf79c1adba7e1573b4a2ca9ce9658165bb3f4390cf49df727ec70e8f7d887872f1ac9)))))
(br 102
(pk 6 14 0x4145e9f8e64a83ad78b206dced169da4cfc132bcfc7be7d8f639d855319f97d3b18dcc93f792c8b74929872f39dbd9a835e49587)
(pk 7 14 0x5f13c635fbd896e79939aab41dec76870f3cccaef99265cd1642ff3273281663e18e64e65157b2ae76a531e6343bda4f8c3d0c51f64bdccba0d92f23e1a9884ac36bd2f12f3de696451ddec86f7ced53937e068a55302f6abf4e222c2cee64ef77e278b0374b3f))))))))
(br 91
(br 163
(pk 5 13 0x13fbf6fb0a0bb93b949d90e236f828ae8e623994d4a37b28d430e359203)
(br 180
(pk 6 16 0x3ba94ba63edc5f949ea7ee69b0b7f1afd53354fd3a487a6b8d5ff96033da840631cd401f8e6d3f4f5620e9ff337d75ec7296bdd0bba49643d2ea85ecb5244587)
(br 167
(pk 5 9 0xcd7c969dcee9b7307bc64ef61152d225f933f)
(pk 7 17 0xd497ca0be7e395cd2b1322884ee357789974749fcd9df1c266aa842968a6aa87fea9b52d339406bf09cfd3852dfb52ff92684473f9626d424f3f8727ea1439cd7eef394063ad35a19ebf0edecd4bf7b9f80cf692a3036a169a961c5f88a1552cfe58352bf8c3a034b02cc7af94a1493a1c75744e9622f88a19f9a622c3adab))))
(br 76
(pk 7 16 0x1aafda68b31e839a99f9da27b1d7e13d8e3a4fce54be2ded421a80e9463ded42c727e49fa6297bdb521ad089e826a6a70e78c52a1fc67b9fc5b52a111b4d273a7b133dcde92e6279fcacd4a8446a51301fbf920e7867f7e8701b5306587592be3a16380d9d49f1)
(br 81
(br 167
(pk 5 8 0x926a87045872779a325a1d8e8ade31aad3981b1ed7659698fa1)
(br 165
(pk 7 13 0x4392bed4a728995d1d01b60c9a5e4a2874bc7a0191f07e489d8f142c7352ea5e9f88be23da5f3f439ed161d115835fa5f1793f1dad2fd247aa30186ae528c7a0b4bcc792d3f4398f3952f5a2582cc7d0c3)
(br 90
(pk 5 11 0x30f4db4c9c0661e7b4fd0e3a9b2713e985dda93b273221d46d35d2701c318f4b4fd0e45)
(br 163
(pk 5 14 0xdab4d0ef64ed249e7e2de1d114878b6558e8880c9c6aba43e990ea111f07cb4072447)
(br 177
(pk 6 15 0x77899492a650eb981f5d3525e4f3f0d61cbf51a1c060fc931e77a1c0697ad25e928718f2d4b7325f95da1)
(pk 7 14 0x238d47546b7efff302c0650fb27e35135bc357b018e80635a51c78f58f09ade1d31ef6b7c86b0e1150ea360dec5aef60deefe2f0e663d2ff1a7d3f7bf21d8bf4143a2b4da85ee7e35970736a0a24ecca9780c0d98f4e3dc38a54961b272773fdf12f5ae6a50193ed44fdf4f))))))
(br 204
(pk 7 15 0x1ff351abcd519dfb4e22229a908a28ac7363f60efd471101e5a92464acfc0750775cd4461aa54762d18a1a4362564a581613fd9ed250ac86c15d194622db84a81f16f622b52b67e7b4bddc24a57da6d1618db52c21d1aaebbd59ec6ae3e1d331d8b52f0d13e2b87)
(br 71
(pk 7 14 0x7704751a7ea12db7b4d2430f92b40da5eeed48d7d82a68b11da963c5d45837dcb5a6353b5f63a1363a6aa8bc53f4bdeda96980ef8e1b52f6ba034e730a5be4ed3736d490740dfb118638a4931f343ec19abd81b1140623cb)
(br 66
(br 142
(pk 3 5 0x5f8d16fd3a6d53)
(br 92
(pk 5 13 0x21587b8773354fd2f6a4f55309c418b31eb9a1d2f5d795bddda9a1)
(pk 7 15 0x1a65d7b5087cb184778bd9ee84f7a67b5fa45bea192c188e7e5f9ec527b5d9fa712d6f3d277b4bd46a13aa4ecf1dbd74a3508d64c3823e5d187875e206da623ebb3f11658a108be34c4f5469f987b4c279fd186b6f5d8751b01acbbf35474f1395256e4a223f2f4cbf518c1cfe587b0f87e7405325cdec0db06a5977e43f8c0753)))
(br 136
(br 180
(pk 6 14 0xb9674295ca64d7b822f7354a9939aa6be34b4fc675727a97c90f575ec9231e9920d3eb7d0899eef631e9f5be84d51d84cba2969b0dad)
(br 198
(pk 7 14 0x2dea3a6c2283ef28b3dc97799272c6997b175dd952d1d9a8d4a7ea1492db19a2d5bcaf87745a852f42e7f6327860f4d53f2d7b4914ab762bd939144d6acb1a5e4f0c158d31143ba945e13e3e85cfe0e14bbbd93a0e9d)
(pk 7 15 0x9946a981f11f788770dc927ee34de3469113da9149dcc6c9d7461b6a54a31b13a3279783a23e279a697d1c1d4bda763125689a5f86c9fd84fed228b4bc6374218d88b36146dfee2efb3da71487c3d61b271b07)))
(br 141
(pk 7 16 0x7b3fe528d3bc5754f529ca7345a0f816910ea6e49ef988a69a492452e6cabc5695a9146d2703d777c3dc5e06d74bf2ed280b39586e493790d25bfa6b684925d7327231ca3d07d8373035e672e1bbf45e1e835118ea64290fdf8172452a4538f5cd74450d40c61b355ffb3d89a49768447)
(pk 7 15 0x122997907c9907d7c5908cbaa1149d672d28290fffe1898f19319eba1d22c469914adea6509752f69916a173b4d2f148ed8f09975e7d9e339e86bedd31d3286a0c9931b21f9a511d3f2a6108831744cb2a11d9421653fd69b54e7fa90d5f1a7e27b4d36a301f8854c41d08a4d5109ab52bf0e777e27a9770acfc08adde2e78ee2b))))))))))
(br 86
(br 98
(br 118
(pk 5 11 0x25ae81b4deee076f6ba9bdff7977114f49c4f)
(br 180
(br 142
(pk 5 10 0x39d325f5b12c4b775b5473b6fe201f2fad8ed052ea63d27)
(pk 7 14 0x174294de3145e223e06d53ee5a08ca9935a92a8a845f2760d60d9e821511ae85d654b30aaa65d6c2765d434df2f31e78c07e70baa59783a2952bc7bcc84cbaa10362fecf1d4fc85df6229ec454381b3d11b966d5e2a501692961327e27c575352fb4de0b9ea5d089263fdb9c5d2b1d3ba5ebb764fde3165e2a13aa3327a7))
(br 186
(pk 7 14 0x30fdaae8c626a122b1ea64b4290f5833311ae8678b2eb2557659243dca914257bb0a84daae99e98975b27059174b88a1d3fe7ab64ebe12f264aa56d9d42a5f67711cde2292c5c9c745f16cb93a59dd43ed77c89793544ed1664b14a6476a10361a77ff9e89e9882b3ecee3a5d1324a73a099a58a4ba7962bbb)
(pk 6 14 0x1e4ffe54e7626978ba1c7606dbac620f1c7b654077fc454c9ff2c93282ffb9ab616ffe2c80fe41d874c44ccbf07e3))))
(br 94
(br 140
(pk 3 7 0x2599e8ad8301de5ff)
(br 180
(pk 7 16 0x16d9e997703396870d2db3ddd32baff8944ccba5fafa189496254315439705d758f10f3296ef4a17cc7a1d74989f97d4a152e17d4a3d2e5d5ff3a5dd8b6232733d8fa58461447b2d9997d0e1f0d31e4b18f5d80e96bea8a871ec316cbabb7b174bd7c9)
(br 186
(br 101
(pk 5 12 0x171d5330d6bcbf25ce2e8773633bdf527b979226535fff2e97db5a54b)
(br 161
(pk 5 11 0x1dcb77e4aa6c6a665be912d92a9b4b5d03e1536a5606d950d35e1a4daeafe0effbd97)
(br 105
(pk 6 13 0x65628665f76afd2b7b0ab2a1f1ed24b2abd78f61f4bffe01ce6a65077fc680575e5939a99b1cb)
(pk 7 16 0x2db3d32efec462d9077fca90517b013d9e9d7e574de41bfc7b4e97af115b1dacd38d924b13a2f63e97a8e48c1cb41ccf777fc9fd8c193fbda8bf63e61e95bfe4af9a91a183964feccad492da9daebd743fda72cb6eb16d9eee2d80e5f18f6341dfe33d0d2f5e0165fb1a0e3648a8ba17c564a7da9557a8c5d6a65d29eddcb6094e6aebfcf6340d93))))
(pk 6 11 0x73ec6bf60cf6915d8bcb21aacb073643a8d075fcc9e87aa30d41d83328ec9c4a8bf3639effaffc93a5f9960dd64fe3))))
(br 180
(br 78
(br 136
(pk 3 5 0x26556797dad)
(br 102
(pk 6 9 0x992b80bc2ef2ef6a252edaf7b456c7033c89505e990ce6f5b2e1c5128de758316a2ccd7cb3a2fbf)
(pk 7 21 0x259c17b9e2cb9d369d115fadd2f5e2cc26fd78a88595da82c8cd3bc9ecb62c8aa23513c62e1d63a585c2af7e4f77f766d57e2e5f8a7b85c4f63bda7e9687afa560c5fa71669b60ddf4c7b1cd4c8ed8e064caaf31ec7ced31d3b73b7b31dbe41a6ea20cdbf6ec74b38b29bd783b4fc59df89c9)))
(br 74
(pk 6 11 0x6116657e0761f1311f18e065b1175f2c114e3fc6c79b2e115e308af188debe492ce55fbb9dc9f5ec1d28256064fe7c68701d258f)
(br 104
(pk 7 14 0x1b51dfb576f16d5e4d55b018b67298f497381c740a61ce512aec675105d6ddf6a494d85c47d6f5e6aa5cde03e01ddd0e9b4b1eadc9019ddaf63d4a97ae86bdb38740652b4bb546480ea5bf)
(br 110
(pk 7 17 0x5ad37702f87dbf2cbbbae808d8fadbd87463686f1e6794816b45a5f5e228b1c2af50fd2b655512d816f6964b2ee764de6a8832e8edd8058bbdebc72b7f065f77a50878e9c61ed6cf2cb4c7d512dd7c9)
(br 91
(pk 7 14 0xb499eeecb77fd7441bb8072760c062b80c9c1d5d29003db876065b1ecb13a2203b7e492ce4f3660fbd5806bb01c03cb139702bdd850f24b47b0c2d0360da619ef3ec5d8faebb9389d2e49984aeedf13a1dec2bce96279259)
(br 99
(pk 6 12 0x3af1e97b7d7686230378a71d366387cc789f8778fef84d5131e4673c3532878417c521f31f37e343a7)
(br 101
(pk 5 10 0x26f6d41591345e1d4efd9b52e0589fb9d856a33637e5868ba97e42f94975dc74f3ff03)
(br 95
(pk 4 12 0x1de111b703b1c05b06ba2e231396872d77)
(br 97
(pk 6 13 0x1385f03d661ee2f12a1d69485e6cc1bdb2aa50e57b03276f96f1f43a2f0372c4e970c795a031198f776b31d)
(br 93
(pk 5 12 0xcfda818c181cbec70b7034563b4fd8ec29c5f6101d835ba7e963df2791aba87)
(pk 7 15 0x26c3a7b73b25bfec79b0e818f62eb6174c85c0b4c9eccf8d887f6c3d2bc7dff12d4414db80e8adff035a61e0300cc2879699f6ee23309cf3ff6e06df0544b32872e095ff0ea18bed4978b8577c6d40dbe5b1696ca40eee87f11393a23006914bcb32e1508d0e07e71dfdb1c152e78c0e3d2d2dcd9ce9977438763d4d9eedd8f5d)))))))))))
(br 110
(br 101
(pk 7 16 0x14ebd6b520377494b20e9f92c524b5a07f200eca8b331b5ed496917a62888b377656a64fd0d1120c066a97474df35f3f01d2807bdcfc5f018e75a03aaf8214c1c7b6be7f254a3416b3f1665a2ec1d04d56bc064bc71680d040eff)
(br 196
(pk 4 9 0x1ecff148dfc7920ba3af652d66d7aa64fa9)
(br 194
(pk 6 14 0x1ce8ace6a642306cab729af3fd3e03963ad8baf397c63aa522e05bd9af17ce68b299e76729532e05bdadbb899b1a59d6e9e7e2e8c64eefa9)
(br 116
(pk 4 8 0xb18b945118d6320f1d55ea3)
(br 181
(pk 6 13 0x3bae9ca3196861518c73f27ec78298949caa59608f9dad8d518dded4972595ddceb4b54dde575b2a6965d2407af)
(pk 7 15 0x5216a5655a670f29175d0196c10bb949ca2625272ad7b17694d497f2018832db52e74905cc6927fb065a12bb85b29078ba4ae9eea33f333c96e8c6f8f5ed312dbb9ff3f08c3d96f65b3c602b791196dd70497635a9881ca9bacae9234a9bb898ad63cb8627e03ad63a496407af))))))
(br 104
(br 54
(pk 5 16 0x1b57fc67a5e9bfc6033e4ad88de43ea531b6a979d6b44cba168eb7dd72c9bcba3d1b3f)
(br 26
(pk 7 15 0x4da4a565d8d11f6bc46d15cfd7467a1c5b3945d252f11bb9a92d8ccba97ddcfc5dea40e3b99e5d4b9fc57378bbd4a1c46c2489ad5b6a4d4f924bc6582b3be2377445074c48d8b6e50b52d565cf5b8ac3f288f979f8456e7ad97e480adff5dea40e031d)
(pk 7 14 0x38b8ea5e7ff5232aec4c80e3df2eb39abb1d33c58cbe874c504756f8c07dff5d0e86b28adb43e2ef522e5a965b1d991ca6a525752f33e18ba678d3b83e5d33c0f3f0ba5b51a5aed0f320bba92df296a343c328c685be54687352a3356090ed4dd81e6f09725a96bc352f5d177c659)))
(br 102
(br 161
(pk 7 16 0x1ca9fb158316ec71e948d4b7542e8bcfc952a913f259f6d5d5159d7caaa45beaa7fe343cc8d4bdcfd3e6a62b754cc26d79a91e376e1ffa6d836bd0ebb0cdf5da1cb2029e7815adfff3f68a7fc18da1aa97542e9fcbb7829b1e8d7b2a0ac5d62a7eeadbf8c0e4da624bf064ad8796c5d36ba1d5f)
(br 91
(pk 7 16 0x1d43fb3fe8220d6dbe6f81a48bb12bbfdb52c180c0177667bbcdabbfffed83018cf60d7d31b71ce96d4aabc5ce79f1dc3882c1ad906ec0656a10647d15c381eac5dbbd0fda930cf18bbf188d6d0e59)
(br 114
(pk 5 12 0x1a3672bfe0319b3ada85d763a9bccf0b3275312ac8f6ff96698cfc070ee5ae8bb83)
(br 112
(pk 4 9 0x1d71db6e039c78158ab7c2314d57cb)
(br 79
(pk 7 17 0x6d50f2dce990872b29d807154c478b672b23fd8a0ff278695eecb7c6c164a8825b2b2e36079f9ff0362e9f98a0b2ee649fa1d3e2ee68b3e325a7e250ab3c2d82f13960d16603c38b7e3ddf8f84f2550f53f636ab72f)
(pk 7 15 0x17758a576f61d5b039a4b552529dbbdb5f67b02fb50e04feed2e650e9d94b4c74993f73a6536655178a8ff0168760dff12d59cd1641061582c18529b0ab9a2c81cd9c4f7fc158267ec2cc2cdfeda8b32f11ae85d6d664276072a9559990ee682cc67efaeb6a2ccbf1f))))))
(br 114
(br 101
(pk 6 16 0x1af9fa1c074b1288aca5fff71b8561d8684f6bc0696dabfc36a2f9669884e1586d4883e1a5fe7e76652e7eab11876ba2bca978767faa7dc96bb379534b1e98f771d)
(br 103
(br 194
(pk 4 9 0x3ae8c422cc19fb561e2746f6c1cb27)
(pk 7 17 0x2652c9cf673dee7e827b5284198f1df24eff0f7cf60f0b7d0437e7fff4127f070f41d11b9fc2b60fc9389c862210d3252f6236df792fb073f5593ed42767e074a7c91803e794a1d0988de0cc3c3f3fee258b23339bcf55c398aff885834c4c198f4b1181bcf291d5e7fffc80ae1c39a23e78e681675581af9a236c1bc69f8ff80f9ec1f98220a7efff3d834b43a62be07))
(pk 6 15 0x73cf4871d9634c5e5deffbb81c1dcfd2ff64caa61da58e83b4b519b5f697cde4de1d10a701ea53cece2326d17aa7dc968754c4f8ffb2a67293a5883da1d948ea5e4c131ecb27d3)))
(br 101
(pk 0 0 0x0)
(br 124
(pk 5 9 0x274d8b3c2ee270d39be40566f9ef181c2d81de49cffd7fb)
(br 116
(pk 7 16 0x9bab39a63f0c6ff3d8e34b731b5e33cb63339a2ca640b61e6bf7c366f3bb598831d7b2c6b77b03a978e9921b4dbdb418be6d6187c4dbdf3c6867c9a32e2f8762d8cd469b0eb1fbb08be2977df31d3663a6c3ef19731db54dfb1ecd078f4a05e27a6c930c59d78ffdbb7ca3078d5d0990ded617b2e4308ddc8341c2cbbaace7e3b4855762b)
(pk 7 17 0x3d5b4de0a2f27921bc23ffcf0387fbaf9edaa6d563d1ce9215e788da6c0edf0e6bfe7af6a50f43e3d88dbfd563b0a90e0a6cf139a2362adfe0fa1e16fed473fdbc40787c0e559be5943d7cb0b92aea97d4a6fa6c57cae8ffcb3226332d79714f7)))))))))))
(br 94
(br 180
(br 92
(br 101
(pk 5 9 0x3ca0e56a27a2c7b3f2709be5e5c9cb5ef9c869fa5e274be6f7b2fc94b)
(pk 7 15 0x328551112f4de5dec97ccbfe273f41c5456d5ced37b131066a9c2e357b3feb64f2b195074fc1e8501dff43f2028aa70aa0a24eaa4cf2f8b6152e735bcec7f5e0f79ec701d110955363e5c9e598fbba5e13e3e866505151665b5d10c14544dec199946f2fbfeb61669bcba2ec7dee592d0e566f8d5dc5ccaffa1b1fd7c9))
(br 99
(br 101
(pk 5 11 0x6bfb96cb42b3f4bdec8ac7a5b4cb9ffe9636c9e63d158f497b6a8732cc96a5c3)
(pk 7 17 0x154ce1b1064fc9c7a45b67c54cad89c418b8b6cf870cf2ea65532d5b328b8b46659a5411ad899941f5bc598579c5b5fb1f54c6a70ffda1cb25e8696b78b35f9397e54b2d8acac8706f969f8698fa531ca988333d7e0a87b60f81f13171acb13c3994c796c13d32da89a75f8b994b6270fa5ae96af8597b0b64620cc7d9e31f0d534faf))
(br 78
(pk 7 13 0x2d9952263d4af6e61af712daf2d63a1cd76717dcd0fa6258ec1063b7fe2b5ca713bd8c7a58bb9d2995ef767b3c97d722a20c7b2cc9cd9ddc9cc78a0d17bd8b30b15db8c7c9d8a1560ede7e878b)
(br 184
(pk 6 10 0x9c15ce66738d4b57c4a61b16b29749dec4ef6e7cf760d45d7672bd96f3ebc33c4d77ecb63505962596aedafb76dc3)
(br 141
(pk 7 18 0x45e337b2945b20f5e13a95b50bc599ef6725574332ea6f2e16cb98fd285cb7af5f2dbc2f93ae8ba4556b7e1e2f9392ba6277b26296fc9c08b6ac3ed0f1622fe6f77635fc6c95529a8912e67adea50bebc4fc9f76732ea2c9561e873527265561659fec9479eaa4475e94be52ebc839a873a8b4a35271372c3)
(br 101
(pk 6 13 0x21c179768d97433bf0f4158789f7277b12f9fb1c4d7e5af69449c944bc9e8397ed34bcb8985d6af8aafe62f4a7331e5a264ef6a5e7)
(br 91
(pk 4 10 0x1a639ada94b5a6051f6255745ce5e7)
(br 183
(pk 7 13 0x164149d3e68d99bfe45a5e2665e35b79389d2f9f8708333dff78c3d6762ab5c07dd2fc334aa1dd50f85507e1c94394d5cc97b9a2d8e5cf2875a39e7957e957a7c0ebe7b1a8e6355f1ead894b305c5b69a5f6f4c93b1c3ca3b089944b07)
(pk 6 14 0x21d7dde45effad98f2ebf48994e52d698355f7ffb9d512f9fbdad9cf2d1abdc386f12bb90e16d0e9fdbd9d97b1cb70ed0eb45bb7c6ab6ba6df75f175e29fa799)))))))))
(br 92
(br 186
(br 184
(pk 7 15 0x5f19b0d8cf75bd80a1bcf75bdc1d3c97360c1d983458776341cbe60fca5973d930b8f69259d7bc9b5173310e4bc9e7dd4520e145be6ba2e6228567b772fc1c9cdd2f82c92edd9628b74165ba0b2f99e3b2b579c1ad)
(br 119
(pk 6 15 0x43a488313459fef65d51b9b5239a2ca64ffd5782ad12b51cbb9b52f65d27f21697525d6b68393b52e6603f2d7585e875f0b7b4be5d7bbb)
(br 188
(pk 6 9 0x1a93dadf769201641a8cb574925a2ed4e3e1289f06f6557ab56af7418b5166ba2ebd8b33aeb7dda1b)
(pk 7 18 0x7ddd163b8ecca877b3b89faf9206e8c01c3e06c6f1ee8c7a2cc6b520686f4c8eda95a25bc8de4f8304ab0f2ea375a2d6ccf43dbc01cb968f64a8ed83176a5dccb63279f0b419f47253b95e4cae62e28c3fdf1f0bac1a0fec54dddd7ec5dfb3baec920d6f3bd185493ea42d5a633fdb9b52bb5aff))))
(br 178
(pk 5 10 0x6782854ff458d46d855b307e467af9a8b1aaf8b66a4355fe75cb0711)
(br 188
(pk 4 10 0x9f0a9efc8765f6a5464c89cf2c1d832d)
(br 184
(pk 6 12 0x73cb23d39b0707d323b556f6e5134e7b2e97fca622fad3adba0bc27a2c7aa9fb3147a351720ef18f4f282f2d45b3c67cc42a29d2fade5163d21b17d2e1ae85)
(br 66
(pk 5 10 0x43b52f697b1f17ddc6a1a96ddda92713828c967859a5e4e20d53f625ebb63e41ae85)
(br 174
(pk 7 15 0x43b5ea32d1aa58839e9a99598d4a36a46bd5773baabd469ceb6282d163ebbaa6436ef18f73777f90f8f9075db6b2f758ee6f138d5a92d138bbbdcda92d1acde0a2988c3f6b3545315196c382f6787febc63c1a2d45bfc83166a3058e775a58ed1641d0e3527c513bfc7acf2a6ebee97fb20e4e1eb6ead1621b2596b9c3758d4832acb46a23988b35d)
(pk 6 13 0x7386a6576230ffad56f4c459c7ea33caed0cf455ac62f0e988b27590f6e89cb2b1a6499228e29cd356a576792ad8fa197d318737ce5629ab527be3)))))))
(br 186
(br 184
(pk 7 18 0x4bd164acc0b22b63fb172cf42b4590da2beedf5b8be3b4f25833d92f5b16cbea396d36bcb9eddcb65f264b73995e52f1777732c62cc3b79773162b332d9245d2f0d5c8b35f2c65ba31fe155240727b1fd8ba8f5eba58d072f9cf9c979389e54d07f65f92964c97d76ec4a9ca6780ee65b0b60bbb141af9af5193d5a8f25bf697ab5c1ad)
(br 188
(pk 7 18 0x352a3f61d9ef1d2b13ebc95adef65b69b5e5cc1816f635e95f2b4a396c9d7c7fa5e058e7b516631cb6a62f25ce97fbbb06bdb520cd16b721b39ab903aac345abeeb30bb9f6656ca37b164b64fe47556de4665fe71469dd06aaf6cef3af0997c4f166867be7bb5d)
(br 196
(br 78
(pk 4 7 0x1d84c9272f7f60bc4ecf31c1797)
(br 179
(pk 5 9 0xbf699e6649c952e8f7cec7bb219caa35d994b7248ac4a87eb)
(br 91
(pk 6 9 0x3b75ab54962922f28727c7ca3759419945bc01f9ed6a1416dec8351a7cdab25bac2cb08f557248767bb4a362aec3)
(pk 7 16 0x79eab090ecadd8b30ec4edae388d80f11b2ea1cf192c9f9e87c7c72bd85d51bdf3fcaecb62b306c4ace6584872da4aede4f58e62ac61eccb1d7cf23d09ee50f8fb16187c875f8f62b295dc39a7a5f05432596ca36d4419e93a2b993996f9d744c6a5b52f9eb1c59dd84bf6f151b70fd15f58ee4f0cd2eb1672492eed485fbfbbb78252cca0cbb43dbcbb055bcf2a8c76ff))))
(br 124
(pk 7 17 0xbb55e20c0b05544416ba268b397d8e545ed44aa2cf65a661b6feabdb5789736a5b6f36aa99fe979944b54ccd6fc54cad9320b89cb2dbbf556f6d4336d4459731b5296951ce9931d2f928e1999e01efcb72c7352b3529d5bf7bf25fc3958e56fb992af2ee5b3fc1065b2d775e0bcb4ac7355a64e51984c5f532ddcb67a0b7332f6a5687a5baf5f27)
(br 116
(pk 6 12 0x771992a5ba5b3c26335d2fafc93ec974a0cfd96c2efb2da74f68beb22d2a5f940fae57c3423d7aa2c9279ec4a06c5b58c66f61f3d8d3d88f5f55e1ca5d4bc59348cce686c9a3)
(br 101
(pk 6 15 0x12869966f2eaaa1b9d25f9a3dade86f16a5fe92d7f702f2e8f525ce265abe964cade960b04aceb6a871fee7ee640732b5e4973c318f324aa48da5)
(br 181
(pk 6 16 0x1a916da92cc342fce5164ced4605cb777f8696cf41e946d4f6e75b3ab50b32f5a16adebce7a8fe44b86990db9)
(pk 7 19 0x962fd6dfe2d07c37142da1c14434ba2d2a0b32d0e86cf0e68b2b667816016b6347625f16ad572c703e518d9598964b56a1a3d43fb495fbfc735338a0b007165bf2dd6868723fe767808995d6b6870161a591dae8cfd490d1692134902c5e586d285b4398becb2866a50f4baf022eb4cf705d337ef65bd332b18ddc2e9528c5b4be5664c92f88d2bbaef9))))))))
(br 102
(br 101
(pk 5 11 0x8721d2b321fabdb37bd8165f02f7b58da94c50e5fe7493dcb)
(br 91
(pk 5 12 0x5d1f9435be9612b395be870a35962ebdf975ece925b)
(br 81
(pk 6 12 0x6780fda6a8ba6797e1d0c5d1abdf90ca98f8bd31a31a8eba1cff56b3786a87678a8b4e5b9dd635f6979efc85)
(br 161
(pk 4 9 0x10e9885bea90e96d4a54beba1afb7fd83)
(pk 7 16 0x3b1eb7583265ff60c927352f4cb0717db9179d6135bdfe0cf0f7146dc28d4a319d4915346b78ecea816437145d716ce50bf544973de3178a9679460b137d18cc3968c67b38a969b8a36e137b96de62e67b699edd7d48d659ec69ae927b7c613da698b52146daafc60a988ec6782863c4fa35dd9e1cbf2995564c9fe6adb80e0a732d8d65a1c02ab55b8bc0a35875d5f)))))
(br 80
(br 114
(pk 5 10 0x2ad9ee698a1cf7e4598529743b83cb78efcee96c3c96e64f2c68396643cc56fbb27)
(br 110
(pk 6 11 0xa33d8b35da8d2d24a34b51b83866d7a718f92ede2f24aedaf11b7b8393a8e5148adabc545519eb578b3456bb51be83)
(pk 7 19 0x10752bc45985546df01e589d8f3bc308380b61ed9f8d98793ed65b5fecc7bc9ee1cf663f3b28a1b5f6a59663cca8697bbf41846c4d4acaa2c59cc45b6bd2f9ae83336c558e9dd06989ca2f82a1da7395dcef0732b3c6753a5a630c4e87a9c921c41fd93a63ceb78c3cbe87a9c904e8382fdcbbb)))
(br 90
(pk 7 13 0x43939ed4660fc92c0733d835f17d8331a1c9c7b6af877593f8f522da5bd897dadb436ce84f21b63a623d79439a89bfb5a97b262fbca1cf626332ff39ee5dd8f613c3b67a75d931439732867a76bd76963d87244b51b2ac7d331f63a0fb390e2796d2f5f25e8697e4f62698ddae85)
(br 136
(pk 7 17 0x4b4902fda6233dabdcf13da92d90d538395305e6a5bd2d31267b927b4c6ec9c98955e178f65e5e7bbb278ac28f6b1e1e58e5e4bc0aab41dd787ac6314581becf40ab1c56db1d9ecbb27095bb1797aa62713d8782fc7c289cd66f04ea383a18512f17544b6f635270a8b922d8d4356a44f05145eea8161e75279c490a914bda92479d2aeb5d)
(br 101
(pk 7 15 0x2dbc96e4e27d1c96f25b4c76a177b7773999ee0e4b25d292a157702f5e739cc5d4ac3c0bbf63af805bcfb61ea5434c44c59827ebc67ce9939d7cc7ae8be4e93a0e277685297d898333d7fcbe4f323aba36a597a9)
(br 91
(pk 7 20 0x2f6d4652daa7ddecb7a95ede3c9dd6d487a279e40b63f6f6af04f78f397d8d7ac28758d59d4c49e143b638f57efc7b356a74cc7deccf0be9869fb0f78bacbc7b4dbef2aae67297d4a877e4a8596170e55f8832dbda8c2a79202a585e7b11b02f4c145245b4a8d493c14427b529da6236be0288d8f828dff95d1ee5bc641c282dbd98fe7f2966a3532de57767)
(br 81
(pk 7 19 0x2f9cd10f1d396f62f90835bcc7a5e4b27923981b9635ce8b643a8a0a25f93a3e6828ed81b7798f5f05feaf1676e0389d7e54828996498fa30a393b6ef31e359bc20d3e4b6ea0f47eceb987a2ccef54e54917e5a1971745c6ad9cb6f64c54a46f6a7b2dded8f9ed7e1132ed81b0513325e4ef67b1773ad678f8aca186a955bfc85)
(br 181
(pk 7 17 0x7fc2ac188d8f556b74cbbc550391606a1b6f08995b3baefc282a75bbcb6bf0d69899ca36fb898681697b1cb724298f6a5834e1b38446327bf60fc987b671d60da48685352738ebe78a93d3ae84c5cba5f89954a8c9c0b2d8b85b2a45e48563cb)
(br 163
(pk 6 12 0xd9cab01d765938b68fc3b0f6dc4eb763ed316dcd321113d4ce7e76c73a65385136d7e554c5c1b3285)
(br 161
(pk 6 14 0x19d6d44fa93bbd94aad5dd75b50a1a9a54b73992daa61a935bdced9f46c0a6a65a542a928149dff2fc834c73ac1b6a63)
(br 141
(pk 7 14 0xc5a3a64ab2eb9e8fc7a3968c766f9ce9f1a9640e8639a8d4b7e0f6bfb7db036d367483107f62a49da9a35d001d550d9d74468d4728d9df65ca383da3b74ce90d8c42b32a2b9b6e5fe105663181c7296ca9920a9036d9d74e5732af52529317da85)
(pk 7 14 0x27470aff8171c0a27b524198e0a0f8a8c7a0ea9d1956cebbc7358e3d2741e8e9902a59e23db01b6ce2a7dafc4cd18cf06c37971cf47e6353ac9d07ef02f3797493ef14176fd1c1c27a3dd1a4de3ac46c3c95b75dda855b)))))))))))))))
(br 118
(br 110
(pk 7 13 0xdf7b52b67770bae8ff2eb7e5642d07545b3bcbdbbc45a63bdbeb78f4b907a527d7803cadaf41cc7d840772bd8efacc5cef87a580d3c90f6a9ebcb85dde9459b4c8394aff14b7ddcb67a4b6996c87af4368207c5daf7b922e454c2cff4f3f)
(br 75
(br 91
(pk 7 17 0x39d8b914424a99e1dbc4f133c590ee58564c3f54ce77ec1982ad849e76c7d6fb48a63da910c387ad4852453976a2d8b9ec2a1b53de73b6a7b85f4cff0cf6f876870433615b592f131e9c4e10bc5a92d3f2b4c02d0d8fa48866c9da634f69518f17df0950596f198f436a5fe05e23e229aa4fb55d)
(br 81
(br 157
(pk 0 0 0x0)
(br 73
(pk 5 12 0x875a21fc56f4bd251663c9d745b16d9e4e5c457b)
(pk 7 14 0x1958f83e5d0c7d6cb273e531e05174b6f6113da5e7ca13862713cb4454925f368bc7e1c4eff994cf1643955114bd9ff5f2adad31e0722d2f2787f1e4bc294c92a65922298f0b6b5252f31f0ef1e2dd32b22e9366576e59178ba0b4be1c43adf1e63decb300b96c7c7b968b675e221d6ef8422781cc7ae93bfcf1876dd04596654bd0ef73f25)))
(br 116
(pk 5 9 0x770d2a73725e22ea2ddc08516df85b3b24c7cd85)
(br 103
(br 115
(pk 3 7 0x92f64a81b3fc15a9)
(br 73
(pk 6 10 0x92f65b3f6f84adf1145deda98bc2cbac430d16416f697b5c05bdbaeae1c078d9c5207734d9d8affa2f6f8a526ac455b)
(br 71
(pk 6 13 0x1178baceb3ac8be365645982c5c1a2c895d602cb6758d6d90ff2ad4a5e174bd25a9870e186d959631bf116632be24efda2c78ad8b345836216a443a0fc6da68bda92de1eff)
(pk 7 14 0xb78af07c6361741d6cc792f6f93139a03baedc2ca1b0fc9b4945f56ca8263d61e2e0b31f164b459be8b738b286c05a5f0cc6c0a05827daeb4335c3b55c11b0e131328bd56b6b50731ed487a8b1650c13d6a2c42f19b059434be7e63faceb1ef8c1e82d56caa2d0cc7e75a9873d99e31b45e1e8768560a21028a5369ff8ada198f09e214d936a40eff12e2f25))))
(br 141
(pk 6 15 0x2d072aa93b45859eabd8ec4efb4f68714ea40b114986796c4f3940edf25445920b7256b536f37c37d0e158f91b6a5ee2f18d92a7bda97)
(pk 7 15 0x4c9502cff458d9f9d85bb381786da64afb4bce74c8c6cb7a54b40b2e08a9b92a8898264505e4a885ec68265d37b3806c7a2299e142961e97ad4def8c3d2f5a262ffcfc2d8214bbd81c929b4bc7adf26c76d9def6a01c0b7f9ecb7bcc3d2ff15b))))))
(br 103
(br 204
(br 196
(pk 4 11 0x10f05e869b7580c2bc6154fc4f)
(br 91
(pk 6 12 0x1c6da90076ce9dad11f78cab27c382143858896e769ff5643616db80e15119f843cdb4d6a945c9b2d0170e15a91a6d5252b029682c1705c3c3)
(br 66
(pk 4 7 0x5875bbc642b01a1e4b4d3f)
(br 186
(pk 7 16 0xbe0f815868761302d6f4375814ad0aff8cd3203dff616a5261b7e5e1b0297c6dab759321313d3655ed446d0fd60519e3e11f6d7ff8475c58b6ddff5c81c676abdf39db3a6524bad9aa4c500e871affc5807b918affad8fc0682d456db8cac2b0565c85e0159aeeb5a19d9aeb4350d8875bbeee3b4a8ea932112f8cf3ff1f30815a64be4a2f80fff3fe97c35b2b)
(pk 6 16 0x1fedf00e63e23e9b0ff25587b2a1410fe6d8fa48c6eac11f9b69b67eb5ad48ec9b6a63f5c849c7d0d3614842546375631e5bb9a3303a1c59562ddcfc22831a5bf140ad475a4f87)))))
(br 98
(pk 7 20 0x2d862ce6764ea630e21c9c75bd9fef12d2ca6541a3f45100e1a994364e9476549ca3a3f4abbadc1a03f5616150345916e8f633d1142c86bb8257743cda5731271d9d5432f80e6744362501de66dfe2289e3d77ffcfc9b37d327f83b1c6c0f1d8f6de589d88be45982e7f8765072c59e762f2726fb85)
(br 186
(br 178
(pk 5 10 0x936e4f08a24f47f362364db5f632d0b62293d36f10456a5e4d20793e3f2acd6fff)
(br 115
(pk 4 8 0x37d369275a4a5426dd6a54c93e4a779)
(br 161
(pk 5 8 0x9b5bce7754ba95a91cd1140f059647eb95292bec0d6fd8c2788bffb7)
(br 91
(pk 6 12 0x1e81a0b4ad0f0d8b5270b5253c586da9175bd277c4ecb791f059c37b388a4fb534d631e561b889c6c71b236ff93a1b4da22ff)
(br 81
(pk 6 13 0x249632496ece22cb00b164f446cb563c7c0a333c4b2df088e694a2ef183929078608a2c9e8550d0d9ec6cfcf2fe16f88a6f88a3d5b43ff94a7fa7)
(br 116
(pk 4 7 0xc2df276a88ffae616153fd364f)
(br 188
(pk 5 11 0x39a05bd9ede2d9c452fa1aac5f439bc255ef83b13dd5445b55589b47eb45c4c45df5b)
(br 196
(pk 5 8 0x39a861f0d26d2fdb0b7c9b0f40b177b6fcb25)
(br 66
(pk 3 4 0x59a9965b3d)
(br 199
(pk 5 13 0xcabd8bb7d2f4339a3dd8d3139b8a131739a86132949511f655e23d05bdbfc456109efcb)
(pk 7 13 0xb796313dd6876e2c6b41f1650f140b2b4b62f3158cb1c34a89347755ce345b25f630ac8552f499b0595b61e938fef90e22886f7c4da5fe261e61f0edf5a0aa1a643f8a2c6b6344e836c68697936b1efa576a4ca19e227c5e3d88d8f662b1ad8ce93d9523f5b8f7d9d7e2788cc67fb75476a56a52f8712f13d6b53be016b54ad4a5e5bfb1e96f6a77d2aff)))))))))))
(br 116
(pk 4 8 0x5ea366a90a15a6c1d9fe0687)
(br 91
(pk 6 13 0x5b164acec519a8e056838767b167c7a916c2361d884b6621150cb78bef8b69b7fa22c3f0a02554b2cb646c06ff69852d00e5b36b9ab)
(br 81
(pk 6 14 0xb78596781b0f5637fe198ada80eca83d187e07a66de5bc97f6d0e8384cb0fd95965f187e5b65662839590932cb76e989aca944d2587e37d2b95c7c258a587f6e3d41e185)
(br 66
(pk 5 9 0x1ce03a59be3c5270b7edc3d5b0e79ec3b7e0e15ff)
(br 71
(pk 7 13 0x17ab43275634c61c2af9dbeeb4b0ee1c53a905bdf8bcdf1ff0e43ad35487cabc90e0390cc416eac76f23d9b0a4b170450c7adf07a1dc38a5e36fea60e1d68756f30e43ea42da2fab7920f9521c933603210bb577)
(pk 7 18 0x25bae1c30f8bc7540b3d24a6c770eb7c661b45e45e3c52459a1e2fc2039e22a77e5822b0fc565556b65b805edf97178c6d54d2352c3fc36ca8840ac8dbc8f2c53c40b177bb70cabffc44292daadc5eefb616eae6c28dac5e71e5580ef1917852761c03ac69b12fc449178bf6d36156dff26cb4b7e57cf1218866c9bab654a0dbeee4b78f5307)))))))))
(br 194
(br 91
(pk 7 18 0x5bed6f41ddc4ced4c517a7e8716b5305534d80c427fcb2726ce5925b1fe0ed12cda2ff6b61c2da62ff9cab44dbe7fcb272e5a91499e01e59e92dbaf19697c0c21fdcd9cb26ac154b817b4ff770bc69e2bc7bfe7280cff77f6c363bfb6fc9330b4efee7e59)
(br 81
(pk 6 16 0x969b02cd553c4fd98f5452f5bda6254e509d817b3aa2d3f622de25b2f21ea2d3679727018da8537cb232ab4060732c9)
(br 116
(pk 3 7 0xee86d8415539203)
(br 141
(pk 7 14 0xb1b08076d5878545ed48dabc7bfedfd9cb80d6f016037b26a50f6b467e16f941eda6c67cfd0f1636743a0e214d80c4c452b796ce56fad41e7ecf923ae83a1cc2059d60bb7d0f167fdbb3c17d9dbe72a48a5ffed5a1ec8a2ab6f9cd679fe0bc4ddab67ed4c1)
(pk 7 20 0x11b6da2d365a059b3b4c45e2cc46f2ad4b1f69bba6d4a950b446e4a95dedc4caac4a08a544aa1e4c87f148bc4ac7f0f264cf146f676d5fe27ec4363d675e35bd0758db6179edde874589b1d736f70e13b82b181d9f256f3671e81b4fd87b46c9d96924e721e0bdc58859e19e8b8716ade0bc0eefed2eb603)))))
(br 201
(pk 7 17 0x45ac6ab2858f64b0bedc0bc2afe7c13d9680c45d48114cfd7aded35aee2d9ca03b7ccaeef72413ccf69a1588ab9e790b5cd8cb9ef5239a3305e85a71cd431de6407f60bcd4dc842d0ccf4cad4376f067e45bc621b3cefee7e2a24859867974d9bf249fcf9fc1c039a6ff6d5deefff2199e4ebfe98883bfed298cfc2a94dfb776988ba93d)
(br 204
(br 114
(pk 3 4 0x27f2d0705)
(br 186
(pk 7 16 0xef25ec4bc9b4c22b674b04f5bad9cadf32c94bc17b4d9e015a3f5596548568a30e252dcd2ff81c6782cafd8878b7fe8e2496edd1fa8faf5a0500711b3cb6e8fc0501c9602bc673436159e5b77fd1fa8eb446fd8d35aee17a1b)
(pk 7 16 0x4922245a22b683a1cbbbbd84d4f1142f018be37d0ef190f86c856e7fb05e8bb70a7b4933daf45ade10f61b5b39eb7f663e1ce7b6cf66f9ff56e7b14f6c370ebe51536e5bb14162d479616d0ecf51d7c0eb5ff)))
(br 178
(pk 7 14 0x8b6eb99fbb80d11072db854476d0e9898f047eb9436ebcfd17a225505dba7fcfe586ea22039615a9db67822fca1c0bdb00ff2ab51f52aa9882839e67cb2ded8558edc9b45827b9f0ad1175d8e7fec2d96f3d6fff)
(br 117
(br 157
(pk 3 3 0x26c28b7ff)
(br 199
(pk 5 11 0x1cfb3cfe1db54b1cf0e43a5787975293f78d4aee2e4c068b)
(pk 7 17 0x52d7891796e4aa626a53fc39d25535a95d45a9095abc7c4f4c6a4f5532acb6ddc7f0f0aa4f44f54e6cd4a59a60b41c9bab16c682fb3a489b4c060bedc5a6c290e174450e144389eced3d49e82832aa7e2e05ad5bf190fe54a2d698a47371f01bff2bc24936a5cffee028f5ce055aa5131661c0643aac061a0b367f87a5a27a7af)))
(br 159
(pk 7 14 0x1dec25538f6ea5a621ff2c9f6eed96c920bdde05a7b728e9893a6e2c2d915a6ee6a57298972709eab5b8cce69311a2285b310b2424bba2893a2e436d222c5cfc2c9cd0578c0609edd161573844a056f9ffaf1362767f27b8a8069fe4fe788dcfc14058a446c452da5dbc1c5bce6a6c52d7e13fd86c1781661b5b3d)
(pk 5 10 0x13932590debc354f2e1ef884ec39a42a2198841d313d06a1b272f3f3bc9fa620a7a27ad))))))))))
(br 114
(br 101
(br 89
(pk 7 15 0x1944c662794463cba03329cf9ede0ec39debe7eb4f19cd1198f17de6510a2d3d9b25450ffb4669b6d4b44afb967332ade5d4b2737d7c0318de49d0e2ef728cc8278f57fdcba874ba51ced7eee17f9bbdbcba96652788dedb513b54b406ff)
(br 103
(pk 6 12 0x4c828739a0a097cf0a4f86260507d04d55fd1d32c3f25a65b5132fd589cff028977e820be4613d5fcc90532f103d2e18993e7e18f32dbc063d23)
(pk 7 16 0xf2147a4d8ff790a3d9925b46c5905794acddc953cd2ebc20dbe98aa6297996bdcb196deee2dfdda7323988a65b7bd8d39bbb6711a5f3b09e9c7735ece93852593a0cfcee0727841d1120edf87b670bf6f232d7fdf92b31157e4a953047cbf20d53ce8cca9ed4cb33dc083af2b9a5f3f4b4392b6f9bc63dda168f5537fd3b68db6bec9815e303)))
(br 116
(pk 7 17 0x6af2e35067a479da8e2fc9f532e21758be6df835bf61b7be7758a6975ed3095176d43a6b364de9b266fa1ca513119e52c4db6418d52127ae8bf2ecca581abbdd7d789cd9324b1aa1c2c563b0baa98b88f8ba20e2b7893c86d36d30c64e7e10a227f883822c1c355a662b06a21d78c6a7946ea7ff)
(br 186
(br 181
(pk 7 17 0x2fc4c0760c7a9b0ba51d83c2b1894075a75c5d7e46c266fdfaa64c91b6d34dcc525d01c732d7f80e22899283c278bf88c509947ee3a7a33c3a82b61c3d00fe7b062e5b7e1eafc5c7461295df20bdfb0663)
(br 78
(pk 5 9 0x963fd6f33dd55a3debc952e61d2c3b2e43bbe990e27ae43a1d93)
(br 161
(pk 6 17 0x31407198b20baf4cf74b734bc0527afcb89dbb5831152f2673174d89b07d50b7a5ebefc3a4b0a26f74a6f80e53d4b7ef608af16f93c46f5eba1144ce5172762b24abd9b5d7ad)
(br 141
(pk 7 13 0x7fafce5732ff4d3633c074a5b51eae8b89f548d98f9fe4edff5cafc63ec53ff5e066b767da8a4ba2cb3fd97ea521eac596d4b78b2df60dfe19ee7afc59c7d8a7fa9495b402b1fe7a4f5cf881cb562cb3d69a6254391419828eb6af6ba57949b983fe52875d48c3198b27289b17aa0f)
(pk 6 15 0x691322289b5e4fe788d947133d75bc67b5a30db596285fd83eb9993d99e343d16bbbc5e35d876312251b28370fc28f64f056f1a3f5cc107f9d7f6b4760f49e1dbc707)))))
(br 196
(br 188
(pk 3 4 0x594d8f463)
(br 194
(pk 5 10 0xad4291ac562cc356a851287fa2f6f8c6d7df8f44b2d53)
(br 182
(pk 7 15 0x16f5d7b175d54351b01d73dbd732af4faa93eb7b542abd9ff7caace9f62cb274166b0d9a5ce9bc283e2c8165dbde32768e117b7d4f18d565896fc4eafd8aa3816a31a8e91279072c18f17557895c9ef188ddbcf2e3737af)
(pk 6 14 0x23f02b42b0623ca2de07bd93e3f052df2557532f60af9ea380ad1f84c5c379e08fca0d0495876fa679ef64f5df211b3fd288baa5133945dcccfdf96148e793f5e34c1ea511b172ecbbf))))
(br 194
(pk 7 15 0x5ded59d8bb67b82030a5befc6a36ab7bc4b89a9553318137b5a2e18efd562f169878683576769ad1a9d7774a9ffec4cd35bc5c4c2545493b5a7f8842a623508da2b14f71d09895f6254bbb9fe97cde4c49891f6af5d87)
(br 188
(pk 1 1 0x1e3)
(br 76
(pk 7 16 0x17ea9827df87b2f2c06f214bf39445007f6e67288b2c527943dbcf44bbf78ccf5fd785bd53bf43828b0df960c8c33d32f615e3355d6290f4157e990294f905dcd54140a532c795fa59701d4c75e21e9abd2c2aa74a4c5b656a28e1a0570e031eb6d31790a4f0f41505aaa993)
(br 181
(pk 6 11 0x289948ea5e03ce78f5310abaa98ba26b473c29b3b4d6aad8f0cf60d7e39ae8bbb5138bc6aaa0587179639ef1df9179e8eba2f0a71e00a3ada898bc5e355597af)
(br 56
(pk 5 13 0x5f8294bb9c787a0b0e0df1d5d78b4c5cdf4c54f27f5e7a00e7a0b4713456daaacb)
(br 71
(pk 7 12 0x1ed4ab782eb57427885e32de7aa505dbe4f5d1d1742ec3f5f29ae051280e35c50aa14d560c6b4a7bc7c357faa72c5a21444df18f8775bc85d876b827885e61e7c354b61fb4f2db1add0a0baabd756f258e8d588b067baf)
(br 91
(pk 7 16 0x259b3a62ce9fe0e831ed74188aa1fc5619e0ad4703d6b578b4d5236218700564f6af870bf91140e88ad9c9ebb1122b54d0acb5e7748ad2efc02c56db279aaa501a6c05aceeb969e54a2ddf6d46b2c4147e0564f20ad5cbc70e07262d33fcba3fe6f187f6f0d531771d02a62ce96f58db69bf297113d)
(pk 7 16 0xbf1a81c064c50622052bab780adec99ec4eb501580f0ac76af949e39d3218a5b5ccec1585bef944ea582b27c5620b9c524f18dbc91f3c9647f8a1a057470a131a8b5748737835325bdee62351d2641d87b63545bd552e6214f4262f5301d3d01ccf1b3875744cff754cf01f0dad354a3d4d73e387))))))))))))
(br 110
(br 80
(br 74
(pk 5 10 0x1d938464e63e2a5531ca91962ce48baef4a398172cb64faf4585)
(br 178
(pk 7 16 0x5b059bae968bd83f22de5bf20549bb4faf871b7b50fca372cb6437b6f22225292ebf18231a93c7e53dc44eb96c27afe554556889d745dd976ace95a2275d8a8bf30583b7294e573d83306ba27a222f907aa72ad8e6ba9f60e5616b49550c544beb51182e7ddcfc96f21182a45ac145eb19d760edd1fa7e60e2b0182a517dbed93c7baf)
(br 194
(pk 7 15 0x2ebdbaaa5c36ab82a996f3bf8dd7264419aa35528a35228854e3ae4ea5411982bb875ede0a5d772701afdd84acb6bb1a93af85838f615dd83278bc728a4d5ec1aebd8b5d5395075b0d9f3aeb96a0ea9a0dd93cfcc71e8d5b788354c07af)
(br 52
(pk 6 14 0x5af61ec8a31785db0a60e52adc5b41d6eba22f01db94a93070b2c14baa05aa65b3f050a76cce9ceb1cfd8e4fd6afa94119957c0724337b1480e5dd94b83)
(br 101
(pk 7 13 0x6ae8a9450eba2fd156a0e4b09e5abe2a2b793cd5888ba4518bd0712c5fb78d5251127ebc07b08834b4e14eee6825fca39bdc75d9d41e76f2decea0a6fc3611aa6b6f65a493af51050743f638f60e82a9ebe7e2599adef25f2d03)
(br 91
(pk 6 13 0x9f99eb784e83aa68ac418f56f0a6a5bd2c7b4fd66554c5d4f8acbac9c0dabc72d5835964f0c4ebe1b4a1e9ed6f3942b1c6a6746746f16a9171b54553106230a75d3c9)
(br 81
(pk 5 9 0x60c52e65b1cae65bb7cfc1d52a2d24287354a0abbe43303)
(pk 7 16 0x58f455a83b062da228b2a6f2395240b55bdcb25ada2c0ea48834e8bd1141ced1cd5ec7c06494ccb779946a5b4589d072d01924ab034cdb9cd2d9d2d00b4f25ce41adeba4593a9407e44f3ebe13a2f928b330a28e5f8283b0619a0e29ea9ca1628b062c80f5f39bcd75ee59392d5177a52dea502dec17fbbde74ceaa241a7933f))))))))
(br 101
(br 93
(pk 5 10 0x3c8d52ce732bbaee743d01a452d25de276524bbc3d7823e62a7de4932ba355f)
(br 186
(pk 7 15 0x294392e69902c86639988c4a2fd539d323d129c3f12c30f811c29bf940beaad398b81feaa185324ba4516b3a038b8949c2381699115ed246905ce58c59a0ad1079968d1945cb6480ebe274cadee74b6f88a0b20b6fd4ceef63a3d8161f2d03e3d2d4ac74a7b3a0590dd4c5ace8dca82ef6634de95d0fc92ca19568992992eebe3aa5f6bfba64ae652d875e5)
(br 178
(pk 7 16 0x1488b11c14a8fd502c630b2ddc292d906517b4b086c6a410586524125eabb8d9ab1f55dc238dfe42e3522f0504745c32936d2af01847e733ad7bb8d64a7d7c3cd45afbc8d4045dc472622c698f92df8c4448e0a5628fdadd0ec477b3c71fa2e512939968b80c35445ec5c0b0188e3cd02d170658af294995dc036be5c9b7)
(br 194
(br 181
(pk 6 14 0x18c9e65562ad680e081ddb41c6aca8db4c475162e83cca080c9c28ab3166032d11c45eb507018b8b62dcc9f9c2932bbc9)
(pk 7 13 0x1b38c64e149332e089dce41c69af0d738e91599d99774292c6a7b278b01b4c8f47482341678c1493976589f75070a41cf4590deabb943f73b02c998202c8ac0b4e1f1cfaa05a2c73ea8163a7540b270192b5f2c96295589774d7816251ec1ddc47))
(br 196
(pk 7 12 0x6bb80c2aac6fa6556238447705deabbf37be1f851d12c28c64ac632576f028f469abb9cf2618019149ddc0b0a2dd59e337428f4cb0c228bbd8d52c0b195de18b35e5d782395504942c86aa78b167292cc5b948bed80c2881fbbca36ad5d56f85559e807322194995dc4a2146b532a6ee65d7c95f)
(br 174
(br 181
(pk 7 17 0x222033b9548d4dd77c30abc88e54a4dd4440633e703a86571663ddb1a80cc64e2e0b34595f98d4065ab70efb799da7ca5562e6569b7ce76faebbca2879855301bf19ccb415a1a7c5e6401e3543a38476e94b9c2917739680c55e3779c7bcef5e075a6994aca4caee7701968a619dcca29d7c9)
(pk 7 16 0xa46ca2115dc9f86ea823bbd6f277383c2707a7d05ce228abc2a88e05698a09380cb72be45a6aa9e5bd4f11467cc5dec0b16e52335d965bd25ddce3bc564e676ea871e632a99daac9cb72a521bc7d6fb9c87857828b6dce22968abc4e5538f2dcaeb2417392c525b562382943ea88aefda08a52377408be4b7476e92eac879bab7a4f71cfbb9c454902d2cb455e27e77af))
(pk 7 13 0x11114734750c02c4575492bef328ad12c5bea95c663aaee8711dd374696932559afdbb2a087e9d162c8e68a4558b2bf25cfba1cd2b99da8e99b727456caf9f18d143459a3a111745d4f7b02daf96077b88a87e4f447)))))))
(br 91
(br 181
(br 161
(pk 6 13 0x1ea561d639aa7e63ade5c0611b15dd3f5bc0623852b7aea9445e15ce5b88e1d72ddb8bb9ab560dce8bc0e0b2b6e6239fad05dbeee5b0b8e8516473c2a7eef0ce6ef4b53)
(br 167
(pk 5 8 0x4b271e8d40712d6a48d4e64a4fd8a1a072377)
(br 177
(pk 5 9 0x78f731e852eb02d4ac52304fb73508e7785dde350ac1a7)
(pk 7 15 0x13bb86aeb551940b01c5517e6d3db2fca089e9cee6e536d537585d3bb8f69471b53e2f4fc9888e58d5683a78f29119ae2e058231754c0fdb4f24e70ba777819ce351685dcc46153f00c479667538158e9f811dcb2cba6592660763d5b02c352b973c7bad3f4b5aa50745c6a30a7ee5018d65c9ab0d4354c5b60581eaa7280f2bd58d54fd38d))))
(br 161
(pk 7 14 0x14a5a1b1c294b1ceb7be14f788d69ca2d9315a3562884e72c8aee0543077b9ca9fd4c44553ee3f2874728d5a36b52ede4dea8a235bc1d4ad6f22ae803b7a1973bc9c1072c5e7e0bb94bae623b7c6aeef6445dc4473aa785111b7cef778753a5)
(br 167
(pk 6 10 0x2293f96032a69d24277388a239a82d4fd558a355b038b696df73114e523773c6dd25b3c9c0b491171f)
(br 177
(pk 6 9 0xc706a93536e85122cec99f8158e9fd293fc18071e829ca11a563508e4500e23359e69235a527e039ae0305cb)
(br 179
(pk 6 14 0x346dd60597401f96f0cfdd2df07356af2eb9aa9ca2293f5a0145c476e01f9d683aa9ca9f98af73110d58c74fc0623925ec6a8ace71062149a50a9c1f)
(br 178
(pk 6 14 0x5ba7e15482296b34fface5b76e8bb9eac6601f6ee79be7297cd492562e6aadb70a758b71f6f9cb3f0d34fc288c178a352ad3f1988e492dd3f730a35a5963d)
(br 182
(pk 5 7 0x3b8d4ab4360e50aabdd1d2442d4cfdf083493948c728162e934a199acb)
(br 175
(pk 7 14 0x528a414ad90d9a823972402f0a0eef772d8d7acb75a771a8462eb7ba16ad9d061d963948c4aef1bab7bea516d27b8e71ab7c2c1c763dbb8d42ae5e30d5b603394c7f6df7752968ec29dd19e97244714a1d1792f63940b1708ef72ceeb73f)
(pk 7 17 0x1cec74b154e501671aab52dade629531745ce51156f9c15c1c6784f73df0c6c8d4b2c6792d8695dd0f0e5237b02ddce365b56a6a85b3948d05df57c563b16e83cb77030cf7b03cb63577dbad0b707019696f2cae23eb0d4465a2decf62968162975aa9caee2299d08c5c678ec97b1aa7dd222778ac86cb40795c9c31c9239f85)))))))))
(br 81
(br 157
(pk 5 11 0x8b5b96a94064e01dd7cec11c842969c34c56f)
(br 161
(pk 4 7 0x1ab98ac9ca2e8a622f66faa2f6353956fa5)
(br 178
(pk 6 13 0x78f6f852df33d4ba627ebe2f99e523392058b93f28d954c26aefae82ef65d52cfe9e4440c63222351cc77aa728b8676f5b)
(pk 7 15 0x16f75c279aa9c142e88e3d78c14b7075442773bf1828a960d2cc616c9cbb985a5d962e3a33f4c4c9cb6f272ed280b2ccf5445ccb24e689945ade5dcda69259df124144ba063236d5fb78428d472b7c239ea7e2eb4c1b0a40d8300b676943ad5e395ec0cf7a69c7339a3314b7c42bab711))))
(br 76
(pk 7 18 0x5b3513dde9fa9e13cdd1653f276fdfca236966cee6cf02cbe20a585a797045351b39acb0ba70450d2905117545f202c5203a98e81a88a3abe5e62e0593e99a62e20c6a69a77739a581b17f219ad918d3f192da6a8b67793ca5970a79279ffb18e4c97c3e1b3f056d80c6137ccf11cfc6a52058bbd80e5c9)
(br 181
(br 161
(pk 5 10 0x1dd6f1496f1a854b9d046a6aad2e919ce8b638f56f1498f8c6c465d5a45d4c740363a7)
(br 116
(pk 6 13 0x15de3db4ba780c355d2ed331c5d2e94a988309e359ed85c7c54e940b1703081fedf714868bb083b13d1116584476f8d57648655d1496ddd9d63b073f)
(br 121
(pk 7 11 0x1b3aa2bb8d419f31d0b782ef99e3aef1aad0eb9aaef01d6a22520a46623bc63545c221aab51635a9877d3cb8a4a98b2334b5b8f8748c0eb9c97be2eef1783a2f110bc1c5a11c7a73baddfab3f5d)
(pk 7 16 0x6f9b6728af92a53088e11ad1a82380c7aeb9245a924658c4f2d03b1e7e07d8532350d58e1d1ea7fcc0b0b2e583986c5207d8e351ea7e0eaa6c7ca40b6981b0a9734fc0dd2b062f6f052e6143547e01b547a073073f6faec4469dbce508a5d118e99511b3947280e239fad27e0588b08075f2b09493f2d4cae817245e2f))))
(br 161
(pk 7 15 0x3dad938bd3c6a54d6f2de2debb628f55dc5d2291a221184cc470a9e03e62ef62d77839abaa7f55df9d771d51aadb7846e37537b5b0bbba71d0157f2bb8d49d2fab167301837e1b3ba7a5)
(br 116
(br 186
(pk 5 9 0x60cdfa8acea2278caf55e11b7d5192445be54494939da51cece50ff77b)
(pk 7 16 0xc2ef77357b3a2970fcd352c2edce7628b214ee9ba0393e33dbb96d9d1499d922b99ef692a5005aebbccaf65ba3eaf77db05c52175bb71abb9de0f1580c14b7c5dee5998660a21adf00c6605f71aee8500b33e58a555e11aabca5eeef1bc23491ab9c845bb1c3e83b7494728a584b667453de61b73bee4bdf1a852482bd9569935f180fb740b4c977b52a58a5a73e3b))
(br 121
(br 186
(pk 6 12 0x228995a0a56a2e9e4c88aa8b9976ce5ddf0cc5d53f46c2ecf02c8c29199cf4562381c2ee746622f73bfb)
(pk 7 14 0x169abae1527540b5be3054949e808ab54f06f19972eed819adc1eb5cd312377c5e14291e38bedc0e19ef635552de96291142d6a9c7b671d1ee2c450a532b52c2d6291bbaec5f6e0a4d9edfaa4cf722f5d02c71e450f866a38a4df5b8cfaaee14d3cee45dd11c2a28b3114d5537b1d5be220eb98b21aade52f707))
(br 66
(pk 7 12 0x9222a94028a6a2b3b842e05b060178a3311c0e03d24a57303cfc22efae83531d3fd1b33c0b5d698eaa1948bc91b63a0fa1b9486e63502c5e96de0a5514238b99ea502d7405b4c5d4adf60c0ddbc2ec7758b788f830378f852d523)
(pk 7 14 0xbaf605baa02c06eb94f086ba92523302c8e7e04987d52329395eda605c1c14c97368def8675bf474cf31aa4d28bac1a9ee6d333c5cb7a9ed661d0b816926637c0b5d3943ad3491481ba8a2eaded32d49c7c8c0523acf92d3170bb7d74e6678a69e0581e2f)))))))))))
(br 186
(br 116
(br 202
(pk 7 16 0x57fd1fadd0acbbb82e857b2796f5378d1fa1e482cabca97a6423c97398f2eec92f64c047a8d4d838b0b74cae93d5339cba585c99530768e11d0f251fbc68ba50165d2dc87862c80b1a2558e1d76916ba056f1d1c7fc2b2dc47922493ded1fbc68ba520c348949e88a3f45b06b70688e2af1)
(br 206
(pk 6 13 0x2a9a73a2a50b58dff1cd0573a0477b920d49bb05e75547146c43f19f69f574a3847ffe38293de28b21b)
(pk 7 14 0x1ff1d62faaee43e5fff792f60479bd2decbe0bcbb760bbddee488c97762f4a26f61e6782a3adf26f0ebdddc90540ea7dec770b7fcb8059cb9be679caf7269420d874ea61075065286a4d3c636988e382e0790753d9d276482f8577ec056c7dd6f67b13557a7c419751466c9e0baef4741cc50de1f93f1cee83a6c7600ad0ef6a7aef9e4ff14585)))
(br 101
(br 98
(pk 7 13 0x28f4991df72d047c0df71d052a794f6552a05ad16a2b255178c75309e5a26f6a31a9e95456140361a5b63274b74df0fc14ee5a3b3d52fb07a1e83623fdc2fa6f5b2f2dcb9151ea5ea5f623896e6b7bfc34238b313d36875d)
(br 102
(br 119
(pk 6 12 0x6d4dafb488cc3ae337ba8f689866da948a78992a6f2297c58c3e6bcadd04f6c3682a8a54994de45754f229754999bed00eb72da6d7cffa65da872447)
(pk 7 16 0x1eadcb74c869cd0f84a8e8179590a794af9474178cc57b4995b88e15de37688a11d3337973fd86c6541792b4f00b4b251590a9ffd444de106d1b254179312b844ac89db6a4a82f1cd43b9d859f674de4a6d46d73d630ee15ffea2ff054c17c158c2395d3233a8db8cad454f8fc78fa88cc1286d44163b1510f1640bd530515443a1a0b2ac1a57058a5f9a95d79e42503a1ce684ae72b5577fe649fb))
(pk 6 11 0x25e7af19dcb623ecaf34b63956788578c7a14a6de261679226b6a51d02bbbc49514a94ef954b5d1cd33da5d0bada5e4bf19bc6bcb696a54bcf447)))
(br 91
(br 103
(pk 4 10 0x31c8ac184da5605a9ef1a4c396d6fb)
(br 99
(pk 5 10 0x10ef1e05bad84cf02cf3b8701c4f4b9b39412b0ec713cab05638ead914ff)
(pk 7 21 0x63a6f08e1d3b423bc678dbdcfbb0642c07438542ac7746d5101c4eac7c6cd1b07ffe628a40711c2a4516ce5199daf1005cde2b22e3ad9d5178d59636295dce34238b30e2d94708f0e2dc47db55b56af1f8f03bcfb5a00bb3f158fc3bc92a72fb6fad3fea6a53c696c1bbe9887175ac188de2f6dabb8452ca193)))
(br 81
(pk 7 15 0x12ace973076f16a9ee66fafa2222ae9834ed4a8713e20c2ab50e13614594cad78b741d33d2f21f0b9a02bfeb40ee64502f6ce9b16aa24aa5f0e8881b174592b205e5d652238316e5f055a92f181c7353227b1c5901c7bff2eb62d1e2b44f137f984176a17306da81c9dad94be511187f889b4d361d8763fb)
(br 76
(pk 6 11 0x43f70f869ea08b624ada08ec440ebdbb88aff9e90e2295affc149f16195eeb7b9d2c465f060b6ab05ee878aea6c7)
(br 161
(pk 7 18 0x12ab5837f8ba223068889e0ac754cb84cb6a7a27bc60a5dbec3622c598345dbc0516583df3fded68047df5aee45133ddb58b0d39a7f8e811dce1d5ae646106ddce9b56ac1823c5a3f39e8fdeffeb47bb747fe3038efed2f44446df08cb827bc7169b17dec5c46b71f05ded6ffd8e1d01b5bbc6455d5b)
(br 104
(br 141
(pk 5 11 0x617fc06c28e68b202dbe09634ebfeb417db582ffad08e58c7a0affd796dc0f8b211f158e15)
(br 121
(pk 7 15 0x2d13c4e1c0899bad8e1b5e32d2e1787a387e2eb58f045a1780381eb66f007175b161e8cd378cac92d737c40d2f0767807c1738df03de382b1a6407317fe52254ab41daa6c5489e41c353133c2a141670fe301fc2870d3d63c91d249beed4ca1c075bad11c6d4f5e36389ae8b5e31dcf4b4514255beeb1d172eed4ee0e99ea880f5d0a737aa78dff08e070af3)
(pk 4 9 0x7af10f485a6f0366780ff68473d78fb972d)))
(br 103
(pk 7 15 0x12fcab9d36293d2d1833d092da906e76151656a632f1319908f9c2ab7492eb632ac3d36157fd6cb1167a1feb481fb67773d16dbe10522a5ff51db55a070070ab9da62b4611980eb76b2c3e9aee709520c05dbc1ab06b9a4e9637386b14b25b81c23c3a23ec30db9d8fcc4c7c1a4193a35ede0a2f3ac87e10830a81fd82a4ecbca393a4da621d8cd0ad6d17c5a0e146d446b633c7)
(br 181
(pk 6 13 0x3a11d95ee3fe26eb5ad9c77c1bb48b2d6388e60edc73ad45919e305039749098cdaae2c756d1116cb)
(br 97
(pk 5 11 0xe7342a52a8a5eb40b10eb69b16faada90fdc0b2ea515363f0e97c9)
(br 95
(pk 4 8 0x54c2a6ae06d2ab433cf14a8a56cb4454f)
(br 105
(pk 7 19 0x68308e9b4bcf4b4b74c899ee5ab73d168b6087adfe7496798326536875bda60cc55a23801e6d515590f73a5e992556cdeb61b57fea2235b2c11699ee7a5ab68bd0fec13a98822d9fdad897c14dadeb517a0e145badbde382da2f058bee306f64de87c5495b3065b2f6a2ddbd4fa980b8f9830682b7e6e0a65cfcd11)
(pk 7 18 0x30611c4f03b42e6d158526d33e304ebfe11dd792e6993d0239fe7b0f1624bac52cf09d58c7b2423c3a6f61e0a9494de18a950d51b4178eced1b61f0f4f36a63e2cd6e20d530b353de2956d61c6cef187935160c39e8756a9b5b53cc1c5ed420c9509f26a2070cf4dfb52a22c8cf544a93ab62891cbd6f5aa5)))))))))))))
(br 102
(br 56
(br 141
(pk 5 11 0x3fc25649afb50ec3ea8ee7bbdb133d9fe1143ae7b6aa9bc7bd9ff6e235b)
(br 101
(pk 6 13 0x872f9ecca88e873fca5531ef3a95ab561e790bc7b9788a874a9eea74f0474ced41d14895558a40bf7af0574c979bd86c536f37414529788c27a1ea6b7a1c9)
(pk 7 16 0xe0b0e5b829245488e3a166df0f50ae1c4f5bcde0bc5d33c5be6f2282f264bb87973fcc5149e378a620a35ecf1e81b1704753ea62764c745d4913d316f0f87098ba267341452a9c3bfc7933fc64c85eff608d249971eb75f17427eb538fa7adcba23949e3638b39d3ae19e464df25d62c8bed65e174cf6d524978dac95bd9e06c8af65bcbad85c45255837b5bfc822adb6760de75f2b)))
(br 180
(br 91
(pk 7 15 0x2ad55e5773aa60ec912a229ca05e0f8450a59d54c28cd0f6e3d1d0763d07e6d6c3ae071e86a190e15e705d835bb7a6cd9d836fa6c45c5f2014a942bb703003876866ab1b6c352ad76c761b33c031a85ed317822a55360eddd75f)
(br 136
(pk 6 14 0x463a99b7170ec2dc748a2e08b0ae6f822a47ace9755aaa61e93b738823b78c7b0ad5aa640ea544d764aa9fb)
(br 46
(pk 7 14 0xa5063b56a3d13b1d0a4591751db51980e1f0f5d556a45a8e57bb1ed2aea80e57e4e601c156c03f2be3db1f0558f8e949322e22dbd476d4b78ba6714e1f8b82f12a22c15061cae6c1bdc595c2f8aa3f9157059d09852c51d5b30d96f171df20ef06be4bc0a228a0d9eb724577b45b98e3d16f18457166af62ab753b7)
(pk 5 12 0xa5ba57944f2bb1c5c0b4bf081bfe6289a8e575bc7b294cddf973))))
(br 119
(pk 6 12 0x137bd828baffb0da6f115ee56c1f94975904959b07e4758b292b60361b055daf84a03a56c18982fb20bfe9bc14295b492f99ec1baeddd7)
(br 105
(br 161
(pk 5 10 0x7b875bed905b61d018536c0adabae2a98b06ff96ec196fec0607)
(pk 7 16 0x199af136d42bae0ae33d78e936950763d6ea679c55a565599e95f6b6a330a99c50ff2854c8d26dcd0bab7822cc0f0e1be5955f8c4a851966f15163eaaf2ec139fc678d8fcdf0e256f705ffb74c8f61db082f60de35bbae2a4b438a9a9916231d74d8cff1e5ba54c7f0f9bd83b7ad9b51beebc1031d700777aedd7438289b875d5b5f))
(br 104
(pk 7 15 0x1e4150d9ce093273fc97c01c0314a5f3fb6084121b62f3c7e55b01886e8e9885778e86fbbc14756d9e34c4c0d3787283e063a6795219e6d96ee7c1054d81c7a3a16f1d27ab50958ec102b33c28f5e39bc24c1054ac6363d036d78e88563dcaaf94af37e3eeb87)
(br 161
(br 181
(pk 5 10 0x16f75c463a5d3b4bbccc79cac18157fc16dd8303)
(pk 7 15 0x2edaf28f0e552a2034c54f6bd2becf687276e6ba434c8c54fa1c3585ce6bfb21d7428734ebdbab52de1d16054158516aa7d80c0e0501c7b2e8563aa947e038ac3ae8b03bda650ac07ff820eade7298e01edd3105f615fda630e0316cd7977cd3e030509dca2d7a8e03a636e54e1fd8870ee6ba0549e80f6e870faa91daa9bfeb67280edd976dc0fabe3))
(br 181
(pk 7 13 0x5bc39ddbc7452306ab01c59f1829321480fe31fef10b6eb6eb8f15bc7553873944fcc8a466183b7868b348760731ffe01dca15960ed5304692076f87635417bfda61515f05762ec74cf60dd703)
(br 112
(pk 6 11 0xbb7540b119d73aa1d8167540bc07e75e87e4eedc1d8e76143b7d35dbe8602c0e02faa557adec18143b07756ffb076eebc1)
(br 117
(br 101
(pk 6 13 0x4c5ce9fa39f56e3339a3b05466e71cf87737340eff8596e80b03ee6a66dce74c8f407036a9c3f8c0ac89ea986d454f24ebc1601196a9d45af53d2a39c4e5b9ee85)
(br 91
(pk 7 17 0x30fc0b2ba5c3b08b602cef169c3b3c55dd2dc61fc398b2c0e5bf78966a2a6147b0e041d45e30fb39ca1e320a6297363b13c7b0e351591d0161d4bd31d716f052e1c6a2dd2e0bfec1cf8b616f28b4e0bc62563f0ecf0393639f9db1f87efab16e5b3944b1ebae2a14cc59)
(br 81
(pk 5 10 0x75d6678ba63d87a6da61dd1b0547a758539a0a2679cada8b295)
(br 191
(pk 5 9 0x149aa559d733c0b92b6611ab6736a0580b4ac39ff5ba88ae1d01d87d3c4b68d8955493)
(br 136
(pk 7 14 0xf35d6e9f19d5a65ce2489c134da36c7c78f1b496781133c1bc3631fa88a54f2b98f822d335e089f03638f47e27c12b3369520a623a351b3e1b30f4aa2b2dc4e0d4c28407e7390f03d5483a0b3095c0db9e6439e86c4a1d1acc9cd3d05f185be1b26d2ae72493b0de49b713e770433eace68e6b153bf1905a73e07)
(pk 6 14 0x7198950ec1130522082b3c0714c94de77a65567fb544d5161f6e4c43501d314f9af6e99198dab3c6aaa207130b2dd7))))))
(br 141
(pk 6 12 0x255d5e60a8038ec2a9882fe629264d1b5581c2a0af540bb775c2ac74ba074cc3803aad8e54ffce5)
(pk 7 17 0x18a99491d3153a3ac7537b0699f18cf26f558513ce781c95628cf15967454d5820bc929589ade1d7f81db7928b1495be6b063942f09ade1d7fd4c3af9dcde5d1eb0f0164a89f7675c58ba7889e5d75b3d163d118e81ab7e76c5a9c3876dbbfe5bb9a728a903a643b306ffa6553f18b21f156eba1cffaaccf167c6333accf259dceb71d0a5441f438b353dd5b)))))))))))
(br 90
(br 180
(br 92
(pk 7 13 0x293d0f4431131ddc3b83808b6f5b60decf6588b60ded8e7a039592c9e2f8a43ad3445380e074d4038f62c83cb107c7c3b2b248b8cf4de117b13b354753852ac175b733d6389e1e9748a219ec59380e0d43b45a5938e85bb)
(br 98
(pk 7 16 0x3a678f79d3d3d85b73357b3d969782f8ebe0d52f7b3df213d8fdc4512c3a9bdeedc0eb9a19abb90eecf407553b80db6d953378c5d09ec714dda5e762f27259eddedcdf01e2f0a87)
(br 104
(pk 6 11 0x83a22b6bb1a80c075877446daf5b35e354b2da833d439252cb62d9ea9e16d2edc424b3d3284f8751b0a14a4aed565bbc70e07)
(br 182
(pk 5 9 0x2592dd725bfe83894732ecb4ac7587b4cf631b4373bb35)
(pk 7 18 0x1b617c66061a867e2baf6e27a1c2b1c13eda0e870a2715c661163e276563bc76ea0c00cba4f00b4b7b45e1d45724e69692ef03b70affb1ca93dbb9edd770fc2af05e8ac144fce8df031adc96e4ed31ae0c1ab2eddaf78cb778c067301cb3560c0e7780edf25aac0c525d43aec6a2743aec6be31380e872ecba54ade215578d59d0a3b)))))
(br 174
(br 104
(pk 7 14 0x18f1701888add0721b5b4c406cf1d56d56d7601dbe879263d74889115dae99fccf21783dcabc8eb99f6e143fca93c87211e8ef5b05e2943a8dbcc1c86fb80cc524feaadbca1d8e6a36cd536d9e5d8380e41d311501adbe79ab0778ce3c83cde423d9b)
(br 98
(pk 6 13 0x5d31d5e351ead8d5e2eb6979d0525f4b5b25dda6f9b270674ba5eefabf6d3127ca88d89ec7)
(br 182
(pk 4 8 0x16de42dafbd8ba2e3199b9c750ccf)
(br 64
(pk 6 15 0x6299eb671e95aecae735d7730297597559edf9e4f4442d8ede345629431d64fb7446625b9d77b21c53158553ac7)
(br 92
(pk 7 18 0x13a0e8701c1389d7ded550e316a942c1580ac07792dade1ed38a80e875bf1475fb5bef979e0fbcf8390d8d501ae89cedc26a97407db21139a67b2ecf041a736773350d498b95c4add8e8af37833c6631b2f845cdd66a1d6d80d2cba27bb6a8ec02b2a45a88433dd71dcc426e688885dc2f)
(pk 7 15 0x21b755ce4440e838ee83aef90caade4aec9ef187609e1dddb57b4daa1876f2a42029c2df43c969b3c21f9e4f3af9d85577ec157a51417820d0ea0d55e3b1d19e03176d4d51305e42a369c1493bacf63560ebe693aca82b3ad7cd2a26ae2b2aa3613a8d82f0a541c564f0ec86c06c7350d52790db1c296787731))))))
(pk 7 15 0xba9f0857cdd31d7eacf61ec443b2c8ffd58cf2cc1c10f628baab06eb9ff88a0e99734252f8a4132ebfddeb6d783a254c40e63bbc3657c9cc738a6ac5939a995b1757c9b61f0eec1e533c3b60d95639e9aa210198c139b4e87)))
(br 104
(br 180
(br 182
(pk 6 12 0x152355c932c54fc442944488953e7bab521c3a33c5e22927545dcd27756c5b2596e0f361955b41c4f7988b94315e58f4de5d14c396c87932f2e5abd2b4b6544f058b)
(pk 7 15 0x2e80c3a35195db11b4da0eb6963b8ea6f2ea58d4b7af0ca30f949044cbdc6a97a2f27dd81751d846a99ee4f870a05c6b073aeb60840c3111bb72ef6c0d4cb06dc28b603038115dcb438cac3887f182dd89b0bd37adcbc889746a96caa5e9bcab3ffb542782dbaea368bb778c88875e406d57fc5bf943dd96f2e2b))
(br 174
(br 75
(pk 6 16 0x52d793b45e4d86b9ccf0ea661de4ba2762f25cc6be0eb712f27c38c7f9214582eeb1590eadbc974c7b54e616fb4c623e9783ad5bb24cb)
(br 103
(pk 7 17 0xee3156c526a92962309e4a81a03b3c9dad80c35bb4bca92f1c83d2a2f4bced03d2b78c6a9617fbb4d2e0fcc3531eb780d2499494b559520a5af2a556965b39a4c4463c6b0f048296774bdcd2c8f85206a0c476e8b0d52f01b6d2dbe63c4bbb794be22d5)
(br 161
(pk 4 8 0x4d8badeb714a598f0d56f52a598fd1b)
(br 101
(pk 6 12 0x961324f4bb7868bcee5b68d907990a80d2d2b1af5b4da5c44d53989a9e889aa822fadd4ba3697471d)
(pk 7 13 0x3080f25cd1673395253e734939a735be8dd1c496f80fb606d9e3a10fbc1c2e06c27cbc0b24adb3c4d8a49e14a4b46cc7d1cb6679aa3b0e0daa8e3aeb92df175b9633d24e66fa1c6aef1d5b0a9736d56edf0372c072b03af1675461d8e6a849279aa1d64f926af68a9cab7af)))))
(pk 6 13 0x16eb6ffe3a1d11654456c71cc87ec5395070acde67975aa08dae9ca2da1c1d75c6316daa7283a29679ec4443e3)))
(br 98
(br 78
(br 136
(pk 3 4 0x59f727db)
(br 76
(pk 6 12 0xbe963bc751d835b89e3d9d76af17db1a89defc97d2c7b7317295cddf74271d5f4bdb1ed6e6235411d85)
(br 204
(pk 2 2 0x2a215)
(br 101
(pk 6 12 0x5456e2de231313c744fec27c71662deb6eea5131d4c476ca8539a2f139d79202bc62ac74b9bc262313c748bc9fd88bedc2ac72cd9511ce76ee1d2769bd519b)
(pk 7 15 0x133dc53b624b1c26f6ca9711e2f248b803c5911c5595011c1454776ac7c118bee81b9bfb82dc475b92a500a2bbb37b2b512df069c01b60edc760b2c7763e9c73a58b2e6ca972dd8f2452b9898e85db31f9b5f1392c2b0613c56154d8efb6350a9623f9)))))
(br 76
(pk 7 13 0xaaf3d85287f20b267bbd563bc7f189e7b33c075bc3525adbbadf9d413c93867bade56fda6f00e823d96eb9dd9d2f938d5044cbac523539dd629dd4b1dfdc6ac74b1d5b2dd386a8bc9d7dd71d85)
(br 174
(br 101
(pk 6 13 0x4751c4f410badd17823b2a9f745d08e7b73175ba2f27528ef93dbb9fe2deebdb974efe4f69ccc8bc0380da1e9973906dc52264e8bc74babe7b52b9cb)
(pk 7 16 0xdbca9ddb3b9fb06f11c52f270fc7abe02dec4f6ce265fcbdc0d8e8efdb1e9cc3aaa27823a6223e27a09fe6a255325edc67846df5baec5e6dbc639c698f1d829eaf2a7c779d1d56a5d08ebe30bc6a3b1def6fc84f1483af627b762b1adb8ba08a2fcaa736a0f717ad9723e06cff73960b97d2f0e9df17ad936b74e1aa18741dc7f32b))
(br 180
(br 182
(pk 7 13 0xa5244cbbc521119e29491d7fdd706aeb8e57345f9596137f72db0df8cee5b4b16cb8ee97ed955abde358c77958705ddf9da6d3e1650dedc3ff198a73b1547fcd78d2c2e95a58d70795f2295250e8bd37bae172661de72a97767756a9b21f2a4f)
(pk 6 12 0x5299f1a1645e5453ee8355072c58d0b2176ea0ce714a6486e74c8a4469fc61f186fc6be4bcbe353c64aa94bfb516fbe5616c5283e3bbc7))
(pk 5 13 0x2e7d31e7f99e43aeccf86ef60c1d60ffeeb873b1dab54ee6f65b147f65f797fbbf1d044f)))))
(br 78
(br 88
(pk 7 14 0xaab57fc2fbdb74b8a524769c076e43bbb109324cc96988ad72914df25a7dc4a22206c0d8f769fc68730f32a4df8e6549e63c8405108352b9dd6bec3b760e986dec3b847b7727ddb1c67aef7d0f25a620e43d0b4ca2b2ed30c785b9e37c91fe531e4908ec4f8834eb786bc8a29c598c63377f6678749e270e89908185)
(br 99
(br 180
(br 117
(pk 3 7 0x3305c2874ec777)
(br 92
(pk 6 10 0x26fda984158edf033740ba8a581db9d8832fe1b4df7641cbb54447c863a67a6f4e0597af22230a22ee0aeb88fa75b)
(br 194
(pk 7 17 0x22b084060f8a926443f07cd00d8f33dcf7418cedc4c9ae2cafb9e5b6ef8d38334cb15ffb76cec32c329cad9cc7dbb1ddd2a2d863edd8e3a0eb94662cebc3531e0ea6f4e83b67bb18e216af4e14c3e2f)
(pk 7 15 0x84b707e2a645901d4cdbf8ceec2140c0fa1dba20ea29cb734b74068763cb001f8d15dbb9c529d0faf006db0a6eb0b87e6509d3207e3b7bb0c3158d44fe3b763ad84ebbb763ffc212da2f0d4ddd7a718fc3f83a1eb501f1d1568381a72d8065b1675e27368b3ba457b687b9))))
(br 174
(br 117
(pk 5 11 0x6334380b33f5e02d2c76a8b6a01aecce906ff12a157b08aa777)
(br 75
(pk 5 10 0x13687d79fe4d899fe356ca8ac72edbacae74da9490e7fe3e1d61e31f1dcda7)
(pk 7 15 0x2a275c632a2319ddbe14595db16c0b39469fe9c060355ba897d2c0601ed70dcd85cca292debc13cc618c8c0570702a9173b61fb53b8d4ff2b1d1131a72deda98e9c335045ddc9d4713c8bfb57eec0c69113ca40b033fce56fcb0ff41c6a5b4e0d71d818a58e155f4444d2f5e30815f3e1c2ec4220c2bb54e8880563b2f8214e5f6fc1d114bd784663c9d8a4cf6bc4d31879b1d)))
(pk 6 13 0x41d6e3b0aa1c9b67467add320f8b2b633ab7b1c744d7c1d98c5b1645b558b3076ea8ebb8ac2ac76869d0771b0762ce3a2bd780d0fe3)))
(br 97
(pk 6 14 0x3c67fa2b5b21ebcbb75cf1a0db8be6339db2ac711d2c18fbb60d4a2e96be7910876c74b75ebc0d1792c1d88e3c96d51452158e10876eba59acd9ddb57b87)
(br 95
(pk 6 11 0x1dfc60ab7106051093c3a5867a94be8888d834e20e3b9b109718e4aa1a6fd7aa215d2235152f8c69d6f77bb)
(br 93
(pk 7 13 0x11133c3a2f8ef141de73baa3329d2c12af35133a75c5442daa70c18ec4227b9d8e9db3a5ebd0e239367be7613d5a87454152dd55fba5f79034b16ebef6290a99631edaa65ce546584f8542f3a1ebd3a1c4773bb)
(br 101
(br 202
(pk 6 15 0x1470edbafcd754063343bb47b0ebb80c55e5bab5152920e33799902ae77ee593273bc21a3da7c77fc63a0e574e031db9d72238c70ebb40e0841c066a79e1fa3f43d6be3)
(br 75
(pk 5 14 0x2dc7b73cdb1d32961405b1dd440be76912566c635bc3193d6e09ec702d6dcdec959935)
(br 180
(pk 7 18 0x14b9c0c0b09edcd5cc27057aac0d41a1c9ec7730bc274bb76fb996c74058ccaec7255dfd8505f14938524e99157aaedc0d8fe331ffe5591b62ad793dff9b1e454a2f27bc6877ff2a13b2a15791640c11a1eb53500c2f0d50e63c9c75cc0373d0fedb77273854afb7403b700cc74e2a60e02d6e83b9cb45e3b)
(pk 7 16 0x435b8ebd8b23b42ab70f9ff33e313c31ee74e96871387611ad8a4b7f34b1d0e70aa67ca0edd296750e962640c6a0b0550ead4ff63a5429efecee0bca88965f83819393c2f8e805637c1d311dcd85))))
(br 105
(pk 7 16 0xb68704f657b09f37b067b1847623ae46a2832785e9c1fe54de153908b68733d3126f0ec63dede35c85e9c4227c1f3ade965b8eecea7415bd0e278563884c7069cc47f287d7b0677842e70a053186ad7b28ec35e06f6c19388f2c749683a6466823b8ec422d85901b9c15994e8388fe304fc6d3111f1089c77af0057af01a76ab6a96148588fb1f879b)
(br 91
(pk 7 19 0x3b0dafb2da75ba1fc6033b41d5b6cef29b21b26e1c4fdd6e737b5bc78fc9399ec25737d22e6b71d02d6f00fcca1442bfb18c4e3b4456fb5018531cb7a62b70510dd2f8ed315bada23b50a031a0ede35b80c0a2275ba23b501852dd2ccd0e238f65b41c6345603f1a1cb20e9fe9b5456398e4f734b32c3)
(pk 6 13 0xe9e3052166f05e820760ade3731d6cf0736a6a87f82af942a23ec7ee3af69d2c3bd1c755105ef6d9d5a9ab0e03)))))))))
(br 74
(br 88
(pk 4 9 0x2896938e31e498f439aa144f5ca7)
(br 136
(pk 6 15 0xcf65438dd293d7413d288db6702da6cf1aad39bc2389b13793d3ade196d7411b13d9531b33c95491a36cf77a656c9c74a51314a19389f1585bcaa6f05e9b2e87515919a85)
(br 180
(pk 7 17 0x2552b0089aab61572ff89e31fc616c76144f60c072f360513a6f60cb98f63930d586c4d2b60e95a62731c4f31d6e6cdf1280e9513dbadeba3ae00a86f18540780fd46eddff0ed3219f3ae53c9115919beb70a056a9a672b9823e5dcc8dbe0603b063596173ce9c0e8560c9fc8ff2b072c96275b5d6984ec1972609ee75ca793af)
(br 174
(br 91
(pk 5 10 0xbb9dccd701d0711bc8c2236f93b1fecf018ebb76de48ba7)
(br 103
(pk 7 17 0x107047d6c756ae74e43682b7a2f03aad622df0b69c6a46c74bca483827d0fc6780dabdbe4363cd51a8ba8dab54e6545c73118b356a2fcf355b5f31c96039484e0f7301c060d5380ed55f9b12c5d95354c78d5396c434e35958b623b745fb500d2c4ec71d13d28294e355bc8c0309d11236d415a6337e40b8d53a580c7486d8fa2f33)
(pk 7 15 0x926d536cf137aaa4b2a231313c74630984d80f1f18dbe7fc91a9aacf19e2eef1d72a4c78d40bbaec324d57798f1acd8e86a08bad5a8a5bab79bd386308c0700ec2da9703739623f5b9af9)))
(pk 5 14 0x10b2d802f158385f5d149d7134f3633e2b5b80c6360fc6d5)))))
(br 88
(pk 7 18 0x88a5605c0eed3a1c46cf196342dff78c3b4f8e038df77e389608ea1fbdcce742375bb94a37dde59f3a2a21eb520c65c3cf6df774aae9ec9502291967b99148ba991787764b56af6bb2631fbf2bad0b43772ec927813dabeb585a1daa1d83dddbbe220392de4971141e093c3b030a3d)
(br 180
(br 92
(pk 7 16 0x6baf3bd03f0ab0a7076ed2c794b55022046169f6c352eb6cd5ad415056df8c3501bc2a9dcce3d073501f3cc2ef00ede9f0a17480fc5482a1f6ef8c7641cb61a9c3f10fc2b5a8ba709d11862cebc0f8eee4616fa7c18034b278760701d7fd6c0f99ea59604193d6f357ca5ebcea92aa5bb353d)
(br 182
(pk 6 12 0x1ef5e23395a6ee5b04f445a76fff12983798677492e9a2a1a7ce534a56f65b24b0da1d2d23af888e8110514302c87ea92aa5bb)
(br 194
(pk 7 17 0x63eff9944e02bc6062cd7c0363a5e5b7b73292dee72d0f761be4fa6d9c46e6065b1d18ecedba1c1538e8ad76294faf16e17654dbb1e5ab5034be940356ab785dedb3aec3b2c3529264b0bb1c6a5cb3a4b23154eba07411960ab1d38145655aae4d44b070076f83)
(br 198
(pk 6 12 0x3bdb60af28709c0c67454a169c9916c9cf2a166b8e8576ec1ae426452f372f6dbbb0b2654331c1780edcd4bb4ca1c462e5bab543fb1aa760c0360cb6457567fed5)
(br 124
(pk 0 0 0x0)
(br 218
(pk 4 6 0x215c444f7310ae220687)
(br 188
(pk 3 5 0x4444fc742d95)
(br 178
(pk 5 11 0x16d76d3730e28f3c857110339e14db849731d4bd8f896f305aa4b6bd771132db8185)
(br 174
(pk 7 18 0x170441061163e6e8836177935137ddd5103de5761ac214b0c3ae8467293b33cbf29d749c7c7f9423af131dd764f6755a96e992eb4ddc23110c2ba995ddbb1d5ab5477b70ae33b7088184f3cdb9a85f17665393376ca794b2162cd2f6d0e6af0abc4cba9239995249eb79a976f27342919bcaa2bbc46d503b71d)
(pk 6 13 0x13ce1f87d38157b4501f3c4e034300ebb9ab49aa9f3a0d46603690af3e221aa994b4ed9cbe152bb25a2b152d7cabdd06d9e224f1ba992643e9e164b2162788f97cd42c4f889ac1b7))))))))))
(br 174
(br 194
(pk 7 18 0x6bd4a2e5647a43add15b1c7fadcac994875bb1c9bcbb0895932e8a45119e7faa2ade0eb65f3945b5b8c7cc678c6e7d61abc5dcdeedc6341e58d40c994b5ba1d3e056d326d3eb74c959328875ba597c7c7380cb8c65b13698ea7041c672d2b032d85f0367515a0e9edd74b7439365d7b2f9ca565d731)
(br 182
(pk 7 15 0x5d799b1caf3ce9902f51cba86c43dce1aef0c2da1cc64ca4931daa3cda1a4ebc9b4cadd25740a96742e86eb89ed7c38c7dd767296c5d3dcc92ae76bf9c4474945ba33e688da6dde6bf9c7486c52cf)
(br 103
(br 70
(pk 6 11 0x5456d42b077926dd675f35f4c4354abc46dab1c958b75bca55160e17b2a0633d15b1de475b45e7a2b638a9a2db883a5b3d7606fd823b76550acb86adf172ede5be46c7a7)
(br 66
(br 206
(pk 6 11 0xb380d56be457471380cdb1a80c6756a0c79036bc9263dedaf1aa643b565482f81e5a5ed9d76eb2ed566b0414d0fc6602ca923)
(pk 7 14 0xeac7fcf01b1e0e6a8ac9e09ead43a8683bae5984278b3cabaabe13c5f866945e1df213d1580c7597c664f4e0ac7597cbb2fcaeb35d78cc9f362a4b10e36faa831f93f081d6d93c683a14b3a9fc90e33d3b980cee63cf2854a38d6acbb2d9182a5050e2f8c49ead72a0ac43aedaf7b75938078f8749f364184b41c9e076f))
(br 56
(pk 4 6 0x6daed8f471e505555f9d)
(br 92
(pk 6 12 0x4a97f9e6b073ca3f2dbad2c17e1baf9e9c5487255af198c21b56c73ca271539a5e035f793b91906b783a8331)
(br 64
(pk 6 13 0x10e6542a1e415adf9d854c79a83131585d551c34e3cc791e8a39f6e6f95662aca8e3d9551e87fb6434b0aa1e2b1b68ac62559a28a7)
(pk 7 14 0x8c53074385f18d88e0e871d5b4acf28714ebcf7763ae0fcc957e39e4be2df76a8aef07030f2956619a1d418a0ca90cdaf031056be872ec0c01c7e5060cf6c311e501b9e0ce87e468751bb7e7601b5e3332a355f3bb6dbe794b2fbac6665e375a8a8062ee96592c53d631e31ea8f1b232545b61e86a5139241a7))))))
(br 92
(pk 7 16 0x194ab788f9aad7b98467756b4ad7e1b05e0d5af27828a1e4b4c01a582f5bcb64f2ecf1049e13c2f13a3fa38b6262032721de5475068893cbb4d76965645b01a4f58e75aa1bf615920fd686f219e18a3f4c56de5aa758c575ebc35b6cf7b015b6c9f33db7476aa79bc20c39c7855471dadf5dbc97493b5be0aa0eb6cf433b92a67f3d787298d9319ee71139e33e0e064f1d)
(br 89
(pk 7 16 0x5b85b5456f9c7a620515da1a575e7283190f73b1c46b724654c7322687083b775e31b3d3ee627d64f02f1a8bb7b33c9322ce549418eb99e31c141e5bc9cd16e0572de4b70bc63655aa063b80663d476af6adba7)
(br 75
(pk 6 17 0x5459fd6c3db38c6eef62317135d96ec3d950ef2017767299ed36a90d3e2341d2c35f60a5dd8fb7e4a5b3c8bc6a652e13d7632976af6aa7)
(br 117
(pk 7 15 0x4f63bca0e09e177a7772ac9c0701b4db3a5800f5edab3f0a0f244cd7f752f584f13b1c06d9fad2cb7d352887d7a95cde6b506bd64c03015cbbb0882b2eb354365dbbd0e2ed78c66550ad6e2ecec45a626ad62f)
(pk 7 17 0x6b9d4e0305f41d2cba7db4104c965d380ba751b4bc07f0704d46d3a836ead42943a582794a090da2fc2411b7698813c634eb79aa6a034b15102ce3518ca8a5587a70188fb6719d1069c66979958fade037f86a7fcac13c5cb6c36be50175118d380ccb11920eb73ba0d25bf4a059945c064f4e965bd7807a6cf))))))))
(br 198
(br 66
(pk 7 14 0x1cc631943a31e6cf576922e990ca2ac71eb06592645960ffe147733d1d7fd837356c3d0d59b2679d4a29f60b2d7ffd750c86734f9de18c67a3be451c1f68aca9aa7a67c38bab7674d56542e861dffa7)
(br 202
(pk 5 7 0x594c82a3d01c1594aa97d8e3d77c80bdec535aa7)
(pk 7 17 0xbb216069bccf0ece560c3d07d760f7b7c97ccf60c26a53060352bfce526f7b1feab99bb69dbbae4a2c53c8b6bb2b3ed0e1ced1a37378110bce795f27fceb17fb4a95b3ad56b967a1c5b6afa3c1cf6e6a5166d35d8d32370ad8331817b2a14932eae8a4512fbd8ec86b92fffc2ad32c2564ca5d228bfe152f8ec5d7be7805995222e26bb0c72aa282a3957c76cf2ad63739cda3cda7)))
(pk 6 14 0xeb9eceb96d0e67cb7591118c0c46c5299e5dd5e035d8ec8382f7fc6af6985b136a8757623eeb8e7fe6a1627c442f034b7110abfff6e3196e71ecab4d36550bee799e78c63bc7)))))))))))))))))))
(vacT 84)))
(vacT 160))))))))
(vacT 130)))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

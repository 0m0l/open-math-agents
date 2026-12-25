import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H4`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4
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

private def cellTable : Nat := 0x400382001d9001088007e1a468cd2b450002c800209a067cd0b3c6999d80028400390cdb34671998003499865e000d50007980065c00126001a664991326c819463ccab1c6598d80032c0035e0009c62989316c440025cc3b0d000ad8005618460cc2b04631818002dc00158bfafd000642fabe4002aa0006f001168000d9785de000205d97580012c000d0b9ae45d1718007dc00408b7add000168007e96c5acb6ad45c1692f2b44000f600030599658007f16458e001cf000352c2b016257cb3abd000c98002295c56caeab45e9592f6ac4001be000c25595580067c00342001bd000f480015c003e4a7a9d0000c8000714c52ca6a94541498007914851ca8a8c549452a6a24002c4a1a84551412aea01804fe0013b0003c8006713c4ee001884e93927a9c40016a000610004426a9a40017499a644d93126e9840019a001b5001068007712c4ae001eb000ef2529412a49e000510002624a9212648e000710003f2429012247e001a84791d25a8e12e46e001404691925e8c4001b6000f6459158005211444e000ef000be22288400146001d44390d21e8640027c85a144490922e8413e41e00091000df8000d4000e481a044110120a804003447f9fd000b21fa7e4001a20009b000531f27c0fa3dc7d9ed000b68006540018200087000ed800718f03be0007c3b8ed1e2760f23ac799d43d0e91ea744001f2001b0398e5800548e438e0017f000638005d8e037c709bd000a31ba6e0e236c739b5000468007b4003fe0002900019800820d434e000430001f1a2680d233c6a99c358cd1ae6640013065994360c9800668c831e00172318c5800598c430e000ed00098182600c22fe0016b0007e17a5e40010a000af000361725c0ba2de001a42d8b5800578b42cc5d9642f8b11b2581062be00199000ba15a5640027a001162a8a9156544002ae001830002a800780a428e00075000e9142500a227e001aa2789d14a4e0a626e0018f000621324c40014a001b3000478007289424c4a9250003b8001209023c4891c2588d12e4609a22c539150008c8003388821e00142218858002f4003220009420881106404002f03f8fd000e18007407c1ee001f41e879800190781de0009f000dd80016c000ce001e21c871800078701be000470000a0da3606e1ac398d41d0698007586819c3a8cc1d8658006106418e000b1000890c23006217c3e8bc2105d1122e4002de001c50002f8006005815e00044158550b22a05a14e000b8148518002f85013e000e10006b8003884c12c26894138498005c400316000b30002e8002584410c228841184108e20400152001b9000e6800104000a41d8750001c8000f0380dc1c86d000278007b8340ce0020300012062180320bc1a85d000f38008a02c0ae001f00a82905a1440041e00200098258006dc00428118440902104e1003c07c1e83c0f81d8005801c06c1f834120198003ac002340b82d000c38005e81404e000e60481102a08400156000800380d8006b00c02e0014c0280980047c001e80380c0200501e0201800c2d8042b801

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, false)] (rootF 4) :=
(pb 1
(pb 2
(vacF 130)
(pb 3
(brp 162
(vacF 162)
(brp 142
(brp 180
(vacF 180)
(brp 144
(vacF 144)
(brp 174
(vacF 174)
(up (br 198
(br 178
(br 190
(pk 7 19 0x19603cca09f2fb6e0c1332a29186faffae1f6515befaffce7da626f32a356e1d7563cde6206ce360237ac8cae5ba140a354f74e2dd8d55f0573113165fa11ed71fc44de2383e3607898129215c27a91bd)
(br 200
(br 140
(pk 3 7 0x23b7fafec9f29255)
(pk 7 19 0x15acd96821233dbcfe723fbbe6f4cb44bb9159e5b2298ab5995693587466b93dee6be7a7c88c21a0f31550427f20fb0f0de94db994bb988eaa82cb097a5b9f40d5abb0763e6bbf0b78cb41978999dae8bc0dfc3eedda36c540e55bc0d8826eb7f607024a49d715460eaa5f39e70f7319ad8f58696cf2d27a4f94920edc0d6f48d6edc7550f908791))
(br 192
(pk 6 13 0x48f07b19186519dbb491aa0be0fb72366814cd5066130a6fb72322e78cd3c8432eb83)
(br 115
(pk 7 14 0x2dcf314ac8e423c3e72acadc0c85a768f7b6047f2b487c8a7ba7590f1197b979948dc3157bde105e0efdeddce01db951cc76cf6f2187cad072ae734475989ed138997dce1f39cbe1f23721f1b00dab7cd474d87d91b4f50f00c11f6e714390bd)
(br 185
(pk 7 15 0x6ecd99711e97f0d0eb90188d6c8a238d9ae8df8517e31e8f8aa4fd5b01239b1395b5f44036356edbc2a56990df314ef919e90cf363f3443216ba2fc6e71ef1d8f9a36e7035db7bf824849c558cae98a73b1c5e3183ab09096ab78c7ab5fde1390106c4b2bb0171039566bf89c0caaec9ede1ae3b5db782946f9c3ae7312fb9029e87846ccaaf5)
(br 175
(br 199
(pk 4 10 0x2b649231ead816f11d67bff7dc799aad1)
(br 186
(pk 4 9 0xfb6f15cbb8eaa42eacb)
(br 90
(pk 7 13 0x6a19679e407dbea9334cb6a0958db5cf7096a99825148297cad7ba5255f933198c32b9ed15d876f0be62675487d9887665636235bb299345520fc407de2b05ead1bd5a0a4ce1c398533cf13d4b67b6b1ebbe23a8495b6ab4e6151c3f)
(pk 7 17 0x19c0a42139951a46123df1e35c8d3ba84beb6d69aeb646a8f70e565598173c2333f72fa7aedbccf016d176deeb1d1d71b232b990e078e98fbc46354ca0a72ffe5c867414e6baa057f))))
(pk 6 15 0x10a31b8a64df6ee5232495bcf8d9c48dca0f6ed3211e46e26f4936e7f59540a422aad0f908e53865afaffd2933e0a718ccab7052a81f73abca56b2cce778d81491ea4bd0f)))))))
(br 196
(br 186
(br 177
(pk 7 17 0xe5721a8fdf44bab92838df2300efb6eaf9b9d541257597ed8e48c546f9183bebcc31494990998264a2bf4b8579d049e289d1289cfc0d9afe02a6dc9bfe4ab7d5cc26ea6611baa37571373158fc2e942eeddf946d57525331372baed910fb2367f398b935dbaaac7)
(pk 7 18 0x3a91999945cd61cbec955c041fe37c0c5e64e3f10b3eae472eeb0ca13e70bc3f6698efe0ba36aab4a2172573222103b41fe6b64b1e258df232e0c0f747d9ccf8a025d11fddc79f144b3307f4bb332e99a098be832f95c611f91976ff8099edd20be323713ac945c8d88ea557eccc06ea4775db8540abb6f1b0bb55d6bb6eea448c4f6db))
(br 160
(pk 5 10 0x237ea6610861ec6b612fc97fcdacf389d6c1e12f705acdc2423c0f39d5c12b73643ad)
(br 190
(pk 7 17 0x3bf92568945383236465d27317dd735da8c59dd619dcdc84fd39cc94be4944baccf6e0246fe2e9c97486c7bdd3e48cf725676e4454d4c5ee731aebb44c27c80bdce5d65fb70f)
(br 185
(br 177
(pk 6 12 0x2d96fa84f32dfe420cfde9cea7f54c5b4554ccbe766addf8314be431b57118118504ce052fba81b690a189c54bf8691b3911232f848bfe36477fce2883d3019b)
(pk 7 17 0x1df9ac9f2c94680ae41b0e62432f927ca9bde6772ea0c739ab8fb40dfd3806c61c25b5503b6db2f9ce4ad2b6c64c7173b253899096ec8a7c474372ae7da44530654b0d8699b113412fa889f214eb7695072f99b31495390c040701b7b68d0a9991cbb90c056a796584df8468424bf37f9))
(br 122
(pk 4 7 0x3688d62f72fa35b5d)
(br 82
(pk 7 14 0x23647b4be2491949f357219187335084f94e42feeff1093b1fe44e824227bfc3c2f914bdf321ca6a999f5a5b518aaae665f1c518857072df47ec9ffd24d5cbe314725f46ef9196b497d7ca1a717ed7272187ba3dca97dd62a7fdb4f9b7)
(br 210
(pk 5 8 0x2f96d51e43f51e1e9c4c5f20dd54780c8f49d40ff255cbba1bf)
(br 141
(pk 5 9 0x635346da6ff01ecf4e5b3325275472a6328e51956b8713e9b7)
(br 177
(pk 7 15 0x1d1fadb2c2494cc0a3ed7cd72f80ed99aa260759e837ff0b5e6cb061b6ab51b02d30619a3f7f66ad732adcffd86babdef773d5d97a2153c8ff66e4f972bdda7a8909de60299c18435d5048f46d97f81c251a1bf1ef6ebfc8c8435986aff30db72ff5b8f9dfc6c9f29d8d6c8c1975d0f59b)
(br 171
(pk 7 15 0x10af92b5ae0c465d8a466b6052387e2ebcd6ce5fae462ef2f51a3c795dc7d47ba78888c9cf9b4b180c969dfe7b814d2c7aee68ad5df71d87ec66bb1ecb5d252753062e93a9d5d7ce88c6ba236c069c388c980c09695343f33abc6c0eba72febaea8ba24c6a3ed89938ac3f7fb729aebdca2e723219b)
(pk 6 10 0x5ff38e919adfdf53dd9e4a4239d47fb9521fbcc87ab32b45bba662533f70fba699335dadb7061572faf95db7b64a32e3)))))))))))
(br 190
(br 183
(pk 7 18 0xcdba1f3cce6f432a9b5c723aad754925cf43e8c46d75d35a6c3e9f2271190c51271d3ccc6edbbab487d1b1bda0881f9363cc4944b594e6821e4fda282da511dc6005b722d27a72ebb43e82cc11ba0ea72ac7b413e51b256bef9a7627903ec4a2d418a819cd5a6f5f)
(br 192
(pk 7 22 0x99d3aa4025919ca928e7db809add6244b637f2c5230df158d8eb12737fb7219100e9da260029fb9c7f891d69cd1312c46edc896e9b6f55043c55cc2ba432313692202be218961bd9a9bff69da4fee6d8d7519e3280a7008ad21c979fcc4d4ce9f697c1e0c27398d1f)
(br 189
(br 115
(pk 5 13 0x2f92782998ebdc8c7d75dd7a9b1ee90f88d0c265e7dbd7b8b77b823e37743e430f)
(pk 7 20 0x71446e26687aaf49c1399dee631b23da0f11c101594d1663a7a5f01282ffcd6ae62f7014e7a0f2fb7ba830654d76ea2618832a5f754ee6009cea9011209a0db80a6c12f44b0f5400e7a86b379c4b4fc9ee39ae0927b21bbadc74fca912e14ce1f1527e713b1016bb58c4e627307a0837f))
(br 164
(pk 6 15 0x629d99d931b591ccc4fe54866f00d0a87e0aef8a85e9d9fcc6366484beeb8bdb8abf3b8e345f6b4c517831bcbc684ac4a8ff330f81)
(br 172
(pk 4 7 0x10c29d5ccbae7d07c6cbb8d5d)
(br 152
(pk 5 13 0x2362e1f6a9227f12ccf66f4868d04b7ad121eb809cd5)
(br 175
(pk 6 10 0x8c471d691a9e5eeeb569a27345ec7e9da5f0d76ed7032f60db1957af7218be0477f35f4076dd)
(br 151
(pk 4 8 0xa61d0ca738da9ae91237d)
(br 179
(pk 5 10 0x177dce6ea4d9cdd5a2c1b2df6988091b6b8b78db5c3d1a0263755)
(br 177
(pk 7 17 0x4718625a5747fe699a61c7be896a84d9f6b0c2d39e69ceb225abb8f05ac7b18ee7863d3f32a9895d6aa896cbc91eacafa9b750072402cb47953013289465d0d432a823c3f8898aaf7136e4346c6c0caab9bd4d9f9ad113f7fb730879b18946eeaa4346eb83b9a86d656937c1)
(pk 7 17 0x119ac7fd1152b7de98b189b7512ba4a6b2e25ffc23f17baf536a480fd11b32d23adc042df35aa25f55acb0b7c4aacb9b63d23de928057512cb257beb894979a124dba98946c074ed)))))))))))
(br 185
(br 177
(br 203
(pk 6 12 0x46bcdb463c315393c19e861ab80ef37a5c1175173d7e54cdef39b05cf56c1b4806c79eb06da2ad5c547a6b2f36838689c960b7c5d844aa0e26b6d26605cd)
(br 96
(pk 7 15 0xa8513133df8c474adb81c27b7a656d8313952dcc244b770dff489cbe8a5b931c56f98afdca2f88db9fd6c8626ae6854fb18951d4e6706271a2ada3d97aaeb79a248a26f43554744cc48a4b)
(br 192
(pk 6 11 0x530999a99f7a424d7420493a1694f36a52df331bd490923425f9b15211d3110e1a9faae4b)
(br 201
(pk 6 14 0x4c124a270a328b93c9c3f2cd351baa0eefb69393c779c9b3081825dfcddd6308fca8f524773550297d040f24239844c24e7111d4151ea4e69151bd0c24f151d25a70969d7)
(br 102
(pk 7 17 0x35ffeb2807eafcce5ef37896059b4681a75b89812f56e6b1989d3f3c9eaa0e5f9b1302486f689d27aeccd1eafafce5ac0eb78ad30627ea8e92cffd7f36d2311d2ad69c9fa097cf5b44d5c2acb452461d0292da536129c4e49)
(br 186
(br 216
(pk 6 11 0x153af386eefb885dd42f7585c4c2e615dfbdd76e2f81a0adf6694536126585e8c055d97dd62639cc4be6546a319)
(pk 7 19 0x41b0c506c7d5d47bf3f424fb1d075b2e7d6ff9280cd8989b3caa4ffab7fc4f345b39ddf7965872127882664a1eec42513a1206e453f5db35cee2027954072e6f5fecba60e97c94cd2fe65edaa83aff337590cde485f197537b88845c888a4bce1721279553b7c3a554461120a2aa0b52f9e5960f9a3a8917256d2f90cda3))
(pk 7 13 0x3de8d38b793c37aa42264f255f0bad84b917f93dced0398a70e93c77efcc25cef97f488424c25f9b0c26a4731cd0cf3879aa820e2df139a5f136639ccc05a24f174217b64ad2411365)))))))
(br 194
(pk 7 20 0x10898b2a083d597aaa71bf256d65f59424ed20ea9ab117527b68c05e7f0ed776c45d4d64f1b18f3d42ccb64e9f2135b109bf862cab033c89994414cb8ab03e55301c6972d83b7f0763e6ad6f51c3383a78d998bb1)
(br 183
(br 151
(pk 4 8 0x1bd1b5cbba15b132b)
(br 96
(pk 5 7 0x62053d41070398b9c9b3d2afeac1d314e544e542699e83)
(br 192
(pk 5 9 0x2a5b02bf89d9c1edc3a628c4e5dd6cd41d4e4202ad96137e9b)
(br 175
(pk 6 11 0x25566a2df25016221a352a3771b7158febf5938e6c2905ca3138a8124bb89c1e49d7004df6e46d779)
(pk 7 15 0xf351e1d868e825a66b21c4d04aa309c395d72ee1507024873a527769546b65c2e9f8e9884e2e47679c2333a7ed72ee843d68a6f5c7662b0d63dce23057d72ee1ccf34662db1956501eff5b71cd49e3d4db946188ea0838ba492ee05c349266c230e4f6c4dbc5dc4c23e728898fd8f7b16d990ea7bfab)))))
(br 189
(pk 6 13 0x4e54f5c7138ea1416f159390b8efe2266110613ab669558666a91b552b2702bf8bb0520d83625f)
(br 192
(br 96
(pk 7 16 0x3256ad77dce2584b18bf90dd66c51fb5f64f04b5df23abd34e07412abf31b613d4d398cd666da56df48629c63da76db81ccee73284950c5389b38fcef8cefc654daf96ea4aff3115739f64f31db6f8d)
(pk 7 17 0x8341ba936218cabb93a11314c0435d3185294d1790d5caf570679db833ba93efc85369c9b33891301beb4e5afc5df0e670dd3db9180ea977c75bc4603ce13c6ffb41d82f6309531300486214a32a71346c402f7b9d1aa627a413b7acc9230dd4c70a2b51ead3934bfb72b11f8d4efcfb038997e130a57698f271fd897d1db))
(br 200
(pk 6 15 0x19a09223beadaa265b195d61e4aed89692bac180830994050855248b4f2cdcc6ac5dffdb46157bb257a5dd1a433aff7ae07ccca8c05996c9b487)
(br 96
(br 151
(pk 4 9 0x2719c7d93952de7256d831133)
(br 186
(pk 5 11 0x54a64de068fc4cb153f1bd52434aa3f130655fb789759366702d257fed)
(pk 7 16 0x2b576a6e747e56afdf41db03222756d76a672674e05756a3537571366234de0cca298624d5c866229a65d60d3f8d195cad3fba86f7e46afc96e19044ca98f31aaf1493f852b6e3cc4b2ae72be78efed89ca874c5040a46eb2afe2623a47d42db09b86fe23362b66c6f33df81a34ca014c6dd7e544ed)))
(br 202
(pk 7 17 0x37ab4e559a4944c0465212cb4a3fc7886b7683287d702fb44d969add66dc9231ad85f44a6d250ae0ae3d97867e8570e2f6dbc15c46c97584908bed057d1104395cd7f5609d77a3248495761c4c2b210ecd6b8141baafe70fa84e32f81f35d87134212fa072a8fc8ba97d989257ee3b865f839cb8e37f0dff6a7)
(br 186
(br 204
(pk 6 13 0x7f41531166ba9478659adea499a41b8d501cc4548edfab98682f54adf3a8730d6366adf750746bb8d40a7c52b192e758575b0126d733)
(br 216
(pk 5 9 0x836c348dd6b71304d6e1caca8ac497ecbed0fb41b33aecdff6102e0492ef86ab038375b1)
(pk 7 22 0x728a3ed929bc78608efc1b32175ba97f56185c5ca942b21a617115c1baca966260a9b7c24badab2aefb09a12d8705c4827370ac0cfb12dff21c92a46f568902f28982ee5d5a0243934791c0901034cc3314ca8d51e4a25a0e5cbf6de422166eaef808526ae5d6ca99db8172443af7612908570e13d7b42e2eebfe4aeb09bac5c0d04ad89b6b378fd96b1)))
(pk 7 15 0x6485c7066f5f1389caedb9158993f385f4e5627b6263fb438c57a6b4117542d226cc37cfe222e3fdf86e5b692113c74f37f6e46a8fd655f32bce39138f13b1898495b30cd3875ce82566626b76886bf129bc186dfd5edc8417c6aec45e56af4cabb34e26d20ae2638e3286fcc53319dbefed19aeae1acfeeabfeae23bfbbf70d39d44f484edd7))))))))))
(br 200
(br 192
(pk 6 16 0x437e18fbe4477283b703efb1d5b53232bfeffcc24a124622b7abbac0323b6ab89ae90a187855ee437ec426f731451555c37db8f9878d01)
(br 183
(pk 7 14 0x1521a0563cc7ef414fc743c8a2b5d0908eb65b5f23289ab093090da51a09707c2afb6dd4048a6b41465f262a6252e82d2ba3cd7c9ab19acf2456946d77a120c27879e666115a58f2787c3c251ae91)
(br 189
(pk 5 13 0x67a7ea80af70619e3a85eeb64f461f2235346df7f412b31)
(br 186
(br 115
(pk 5 13 0x19aa1770d06d218aa7f4d6a3cbacb44b0184b2ffd22909ad7fb4a30f)
(pk 7 19 0x395d42e65696be6ebb176d25dd59089e3ad75dadd8d6c1b104b1f60dd504d2be26ebb70f11a0b5cbf4c125d2e91d0425d76e12f2a32e99843aeb61c8fab2d005c358cc6561d4c18cf065be1ec64a0e825c05962b0798dd04b86a9b1db5f2ef4999d40320c4b0f54bb4a36b89fd0fb7d2eeb018b872eaedae09849775461e456b))
(br 102
(pk 6 14 0xad0fbedfadda46f0b4fa8d4a37bdd9aeb4975a5f7aadc18febfda42393c877596f7251fe0adc66e1f2784b3cd6fb7eb77b92b4f50f)
(br 177
(pk 7 16 0x56d87c1fe9844439edff65b337517fa61238b632b90ff6614318d0bdcac1c4d1a4a21844788e61fedf6ae55d6f49f59622172398dd51a2e171226fb573286626856cadeea63189a15b2b7ba9a8922bfad2128a1d5151a6f5fa1114492b59ef5be82cb250f81)
(pk 7 18 0x72be861a1ffabe48a0d478458539562e12f287c8acf036cea75108b4ea6bc47f847f82ea907f48a54fbbff2b13c60187c8d0123915ffdbad09994261f3fba4c7965b72bded304ea22cf66e3e6328e7311f2555c8745a4c6cf45468098d7cdbb3)))))))
(br 192
(br 175
(br 183
(pk 6 10 0xf9e61da4829ca2622f8994e557fc6dae0f3da07e5f4e56dda558cf6202a9b3d52fb5)
(br 90
(br 176
(pk 4 8 0x63dd61587ec7c6dae147dd059cfead)
(br 182
(pk 7 13 0x2c876d30fff7b9198f1556996baa361d39ee3313c6c391e23dd6d229b1df91a6f46f6919fe63c7ba88f63cae7b18e9fc8cf727339291ab43c276f67acb9433a447baf1c6c636933b3cce0dbf2b22f335495d68785)
(pk 7 16 0x14d1ac36ae2380fd1788e4361623d5a03f898fefab4f3da08aa0f0be6ae926fcf337a50316ae07f9e19b5eaf4caba498d95730b58f353328719c61ae36f9998f335439187cc948d5a1e04cf3353d202ab4cdeed25f51)))
(br 122
(pk 3 5 0x2c8ca03dbd55fe5f)
(br 210
(pk 7 14 0x288e9e6358eb11897deef7b52b57c9845a9c357fe9dca16985503e9f48626a15d3a28ce5f2b0401b27351d258538b6c6d411d4e5fcb09c845acb13b50f81ab1c783f5a5f4e6bb3d53691db6f8d)
(pk 7 17 0xf8dd34eb609d895bdc645f29d6dee479e9971cce5f6f11b253caecb0f91aff4eb615b7ba81bb7aff318d8cf1d25ab21256abdd6da7683e4a611283f359656c8d57bb496c3e470f2f9082730b7e7b1958de75a425834255383539095eb87bf104acc54d7fa7299ff95df8ca3a1da4247b87baa345)))))
(br 74
(pk 6 11 0x1e0903c1df9ad228961f3a0f8743d3cbafc5c6165388eeb39c122cbfdc7cc764f3cd490f239b)
(br 90
(pk 6 17 0x55757e43cd7fead27da0434f7495d7ee3a12670281def5a1e259b42718dacd09b7df8acc9b5d039381c744bc86b1ff91d67990d3b6b199e9)
(pk 7 13 0x19e4a37dc7111f1d5b04b4ef77feba0f8491ce399b948f4ed2df124eb876362abab7c4bc86876aebfc4e1f728522734ebb9c8c3e9e1e3dd741d8c433e287ec3e367cc2772c6da4c64ad74fc9e823a1ea265aea6c8a1f09ca91f683b8ff9))))
(br 115
(br 186
(br 177
(pk 7 13 0xd68574ca0f93679549e8cba9b5b098d81d6d748cea5d548c1d5a64dbe212db41d6cd4e5746e5256fa3f168ad497128e886d7551d3502bcdc59667886b88b4a20c79350b48acb215d5f)
(pk 7 22 0x66b23ecf32a4a3e569c4cba9568fe88b80faeaaf312b91b8835b974cd12e362fd94925bff344b47ea92e09902b0d5b84acb891d76ae682aee3aa0e4725bfc2bbedd64da3330eb575748750e890d886b88141965cea971c8c1c46eef50240ae7bae391e8b2c0dc74f3bacb075a07c1f23aeda5c74ff453666b9eea8ed))
(br 96
(br 183
(pk 5 9 0x45061f2dc65096893c3d8f037bf3f335069bda0f93)
(br 189
(pk 6 12 0x9c1214b4aa1f09d75510d2787d0c8a19e7ddfa6d5ea060f9d0377b8edf83a1b93816fcf737b4dbe88a6f7051d0639f48cacb548ecded)
(br 171
(pk 7 17 0x6eba17789a83662a8f3ceded80a3ab76603ccdce9eb406ea264b28f75f73dd4d76ba39596ad1d076e24f75b15ae5472b6fa419461bff72df9f99fedc4c5baffbf13d3c32b49c4b549f7dcaba4902e99b)
(pk 7 14 0x22f56956915b6e0bce3e10dc7db47dc5fea752f739d20c65157f646ccbd8f55d7463d178fbdd140656dc03b7d264a2f9b6635b3ce71957f97f998f87029527866548a22aedf88cadbab7dc3e09aa1f22e901b85226a916d8a971544e881ca9741d5a051d712a9cbfb6d2154e5d2af7532197f4db830f))))
(br 177
(pk 6 12 0xdcc783b9333087c676e3305f1e54cefc3e652d90af9ee0642612f9517edc3e1ef7f57132f87ccba25b349bc9eb25c32985a4e744bf36097a8710d2fb44ea9e7b9345)
(pk 7 13 0x39c651963e2eb62752f71145c9c656589d697e26b6c9d29b349c85a6117196dcea7e56e4533ecab7449536cc1bd5213dda2790766e717bf5b8b7330ee4bf32c3bdc4ce72f5a13048bbff7d7bb4e8cded))))
(br 105
(br 175
(br 90
(pk 7 17 0x3ec12eae32b5c8def43f3dec4a29c2cfbf5c464e5c052964e5322f04620f11808bb7b34bb0fd8e3f5485c946ffa2b3cddb248c9c194a53227310e7237bde5dc74aebb2ede48e36ebb6013d33a095171570121953d25170e4f316dc63d7bc67316dc70fcbac78090dae4a6775a0e6e919abe551abf33cfe5d68d944990095938bb799ea946ccf0ff689)
(pk 7 17 0x6789d65190a432524a82deb2b9148140fd6553499eadb6595c434f34e670eba2aba0546c7cc82b246e3a7dff7e04b576de8daaba27dfef4d72abb3d03e9e46cf9dfe33b5c9ebb1be9971c84f565bc2403a709192302a0fe66515a137e56a197155b093d27a0811aee5eeb267de2ff7985b0fc2b7f8ee33863284b3dbde90cb6056793d0425757f81c9))
(br 160
(br 186
(pk 7 17 0x1a41967dbaac6411297645b6ac4c3974a9284815028ebe289e4aee2eea3c25f6094fe3f2386354b9dc7c93292b946fdd9ac13b7d3b437bed1f936c7524a5d64ab1be45fa011d7fa92ad5caec99c1ccacf1527435cd51ef7896cf634fd5072b25023c4eddb9a518940ef7865f68fc6ffd0f)
(pk 6 15 0x5fe72276e57f61272ea0e4eb77eb3ce61048ad6ff912cca211ce9d36d213b44ddb5484abad))
(br 183
(pk 6 14 0xe703b687c877407a1099b351a49c3e43ba454c4910b492ad84cd9a8b64e1f21916ea6248230e84266cb6549fc26a25e43412d8d7552a58f6e3dc7)
(br 181
(pk 6 16 0x17eda421cbf6946d6ea9b54432adc0f87235ba7edbcb40a0707da6a71ee393d6de654919159ae39770ca451ffc5136d2b67adab2b70e2a1e5b6d4645d109)
(pk 7 14 0xf96f76617d541f4a4501ef0a7f748eb46baff0e9f88c2d5d4502b6954e33552eb8e4e4f0eb3485a92ed5107539293f1bc3e87e9fa72192ed71c9627410fbee93693b489b0f5a0512ed9aef78f4cf59e74fd5145be66a5957689)))))
(br 183
(br 175
(br 95
(pk 6 12 0x13b112d2e98fbc0a47e25a0556da821738ab3c98eea782ec5a97c6ac6a6f7a097c4eba5f4fb7)
(br 187
(pk 5 12 0x1589c3102b7ad8dd4b6aea165ab5dc7548be105d57533a0fbc3e5f)
(br 90
(pk 7 13 0x2ef48d9e12e1aa95be430f6d3535cd4a231aa4e9ab35e121a25e530733c6f6786ea6a8083bd35c9d1b10bb67b16af796dae4e47e12fe3c3dd7231d3789d88d74ee2a9635d0f2fa7932e2baf7a994cf7a654cff5d855883aea64572efd54db1e6baf4ba6224437d3dd31b)
(pk 7 17 0x8d74ce63c8a790fbc26af7b8fd43ced87c84c2328493944be446856c5ce262d77aadf98c48d14453d2fa36d4f2de35d1b7a4317e9c945fd7531764b79d505745d16ff048f4373ca1519a81))))
(br 160
(pk 7 17 0xaaedfe4121f08eba8261cab6b788a07722b7fbc3ca1d5d047b6ac2504c64a5662576db8c58f075685559a8491c0adbe530b4be8caadd44c24a92b5b07a2f7bdabd1b423d24ada8e8639c23cc2427a39d3994272be79256ef91cefc568bc2aba8389b4adcda3)
(pk 7 14 0xe9cdd51df8a63f0965cfa2bf2ea19a9ae664a54b192a08e87adcd8e454ab49c3a7fa26a5407ecd0f93fe29649fc203f9eb26887fc1fce1d3f6d2a07b6954fedf35e5a4343cc9c0a576e3cc7c7)))
(br 175
(br 189
(pk 7 20 0x4535c66e21913d4b67865efbf229199e03d7fa792dfeb9ef92678647cdae461f43014ede6d013a8c5ae8646660211b1be53ae831abdbecb2ff5c8ccc0692d36e3a535b83cd4ce09e97c46cad20da346501b74e7be1)
(br 186
(br 96
(pk 6 12 0x16d742baff3e2856a76dbce2ba8fcccf3b73eb2c8a56ba1e1571eab737a0b2f69d6d603d9f6fa4ef9cba89)
(br 177
(pk 7 24 0x1d4d8cb7cb71d07753fcb847f4d6ba55cbbf4d64f6ffa0dbbed9631eeae1808ea0db91e913c740d54b6797abbab8b1aadff1d07b71546cb418fc8a08367c5fb6e03fbc526dc64ba507f928a92c7e5c86ff03fe3f3e2d5c43f197bd28df057f45c618c91b24fbef45f6c8a42cb6f0f84f65f531db92eb80e8fc8b7596a67d5d03ca6da0b9)
(br 151
(pk 4 8 0xc92290863faebb6d36e6bb933)
(br 95
(pk 6 10 0x35ccc0f7fab0b4fb119881f5eb40e6f1d6b989185b8c315b05678e9c6e8fb47e661c07ba626616e3b741)
(br 90
(pk 7 16 0x23adaff2507cfd1ac308e8ca989255b0167beaa2b2caa02cb0ae01bad71e6125def9778988f35b8fd490ae4705c4a3f25659a8c776d8c6ce477fcbb4310c95ae8628bfd1f62e4a5d1725f0862f2a3f333087252cf05a05195f59aa96c314f23299876b97e99658c405ab3dafb6ec61a25aadff330719dd01d233eb)
(pk 7 13 0x7285e23a98ca0e13ddf535b620e8dc308b9209532563e11ae47577171c9e1d59351ff052ad06e3eeb9197cd93ca67196c8eb5c43f5003cacf0de1b15852285618a6b7ed962aad2b66e1d17e494d9eda0efbaede07f97414610a575b2c2e1f26ff))))))
(br 160
(pk 5 10 0x16e07149e5ad35b661189a8e875535a617239328495)
(br 85
(pk 7 17 0x5f864ce7270d3b186e2de7f6ebdf5ddb2fd1a09fff0b6db95bd9887a46799b7a151b2fd372fd1a27adef97e5f71b1432b28caf9bbeb231339be375c65215df174be7daedc58f18c659e678553b71b3118f09798a5d704b8dee638f54b30196791db3354d6c6be7440aec666a9b75a3598def4a5df5db8a9c6cd1255df2e9b7)
(br 184
(br 122
(pk 4 10 0x9caa492fdb98bf3090faff)
(pk 7 20 0xf9f41e6b7bf5efc8d91915f4bfea2346d937fb90a9359f6b7ee8e9895c6dae4ecf1efef417513a7f1531ca4e5baf997efeb3c6767c931b6ba98729bdcaed0918fb64e30e789c956d059cb64e6330e791b670e2364eceea576a9dfdb81d7e670f97ce2bf4e821aafd3eb8bec6828c17d8c38ff2b1b0476dd7ef0ff67919861fa7b743))
(br 80
(pk 7 14 0x4e468d8464e1d924a8a6d0ce3e4cbdd3d8e365f97defaede35ffb01aeb4cb8ec90109c1f7e4617a363ae367cdc9b4d71947c0797e0fb4654ec972034c390328dbf4cb8badef5f31b6b8b7d5a46efc3cbf3535fbfb69a7b7)
(br 90
(br 176
(pk 5 12 0x33d7667bada2adcd532b5bcac6c94baad27d701)
(br 122
(pk 4 7 0x1897cf76619b25ca72efc2db)
(br 158
(pk 4 7 0x3332c1ccc0ebf7d057e5b71b59)
(br 182
(pk 7 14 0x4285bf55275699294a642bab49ce4f21db47f8be796633d519c0a07e553886314e4657683e4eb63424b948ceb5377d9e9cc62a2d7fe56396fb98a7bf218570e16fab5d66767a12539d7b467f5afd933ef13b787630395bddb487e62bf15f96140538870b4f37b98df31b)
(pk 6 14 0x18505ee6763c33b1e3b578fc15c6f99f6b447f630d4d64df7ee1964dec9308e2b92fa301b4a1496b61a1e7dd6af911b442bab598673978a3dc23d24a18ca3133edcb)))))
(br 122
(pk 5 11 0x7bb1ca4f23cb8a642565b2f981e0d1f4281e42835a12667d4cb3c4cb7b3d399a084b9)
(br 210
(pk 7 14 0x45ef733908e31b252138eb99dee1e13db63729ac84d2f5db2494398c1683c8ed8f74e43964abbbf1392ad83a28f3082bf8dd722bac3cbe324bf33bad9e631bb61c65a7f7075c346d6e36eb9)
(br 95
(pk 7 13 0xfa629dee3ea73cae83e9bbfb3ac6c8efc63c25e54ab744fb311c4ad9f52ad31476c4538e12fea5b6bb7e3194cf378df4c4732cc381ceb434de94a094c9437bbe9c3ebaeb7fae3be07e629cbe5697eda30f)
(br 100
(pk 7 18 0x38e1f31d54cef708f3c9ed115a9636599d0495761e33c74fb688c5df7be5a7549501b92d96efa77bed072ef19a2f766272f83dae9455fe8acce271fec787f6830f3c3b1c6d776c4626fc19e08653bdc944a66cf3c9589c3e62c71b0e8a27232156b8ef735d6d9f2f70f3394c4e4a421d76714654509c9)
(pk 7 15 0x18c773dc70e0f2efde67b8f0fcd7410c6bb1b5d91e7bbea5d5c9ee3f2f0b6321686e12a591c6ddf0a44ee38487fec9ee79714c8c63efa6b278dbff31b3c25bee051d2325214171590f45))))))))))))
(br 160
(br 186
(br 177
(pk 7 20 0x2c3b20e65755370c534a786350732b6b796485c4dee19e4d7942a3a14aec686fa9929c41f95d6ff06a3afac7aaeafb2b0703d49289fed078fd6ca67d95be839941d02aa56b6e20fca154a4484a32e3cab7761e63a9faa0e4ac36e55c06d6ddf691cabfabadc29a7a8956f9e6b6de09130ef507328261cadfe8c29a35bb885ebfc130e621205f7b9)
(br 181
(pk 5 12 0x5675211bf76e54ad2755d69a947e31b65b133ca295)
(br 187
(pk 4 7 0x344cecf212ff7554ed47e45)
(br 193
(pk 5 10 0x495a089aa5c716d157f90b68717faa768389db9926d1226bfc85196d74262f)
(br 197
(pk 6 12 0x8ce504bbdb5612fd53212dcd5c73947e4237eecfad14a48fdc772eb72b8a8992dffb49b5ff3f)
(pk 7 16 0x395e6b7d575390e2adfb6f14da5caaa0ba92dfe71e3814b6b4438ba0e67afd99d23c1f355ba84715278ea7efb0ae6a512dffb6dc30beab0486f5725f497690ba8389ad8996881f8e83ab21098ffdbca136a8eed750713d28c2786af35b9196fb466d502ed5b8fc992ddba9b0d6799c41b61e2f))))))
(pk 7 19 0x27752a25638fd9a5bd169049fe632d8ff8c921270edae57fbc25bd12ffd22b6d37909ff1a0e4c7572193a512c299327abe9dab600fd8dd56e1caa512c855fe92df31b62ff739cd5f443cbf138f0a9387b08e1e3c24c2fa1f3d3366d0712c9cca30d1c34df9bce6d8ca42c6094690d522642d20ec7b4b7c7407e8bcc4f339b655c256f45521e5b9bad))
(br 74
(br 172
(pk 5 10 0x4fc54f2cb54b1aeed71c03f0eb140a514523646e70c98446e279b1b443fe8f32d71c3bd)
(pk 7 18 0x1f407e0d6baf5a3ce824f4fc3db40fcb0776b35cea28411a0a7e9db5527abad10f03909159816b47bc5171da669c960ad1e116a447478461c57d135dcabb595ffe2a17dc62eaae722ddef1f35fcd914fbc79ce149653f394f0ff70e8e71919b8d869fa0aa4146b2278a9f6670299cd8adbeb9e87bcfd648efcf7689))
(br 189
(pk 7 17 0x1ae676f1d695d2ee6b19778a7eb2397ab6dc14a144ae826335949e576e39cbd8df6ca7f7e2ee6b19bc3e82a4bd13bdc8d8a93f2d717b99eae4f71c85e6331bd3f73a733d9a9f87c5be139bcea8240fc1504cd410f9d0f)
(br 177
(br 186
(pk 6 12 0x856d74165f5e6af397fef27eb8c60507ba3a8212bb75db9495bad84c6cabb25a4abea3)
(br 194
(pk 5 7 0x7e509c3e3f691f7e0392e3c4285090fa0dfa3)
(br 202
(pk 6 11 0x3becf37a7147a7b6ba29625ada709bf648e18e92d5a5f93c7505089c8449297efa4fd3ae70df5a56d18795d922ad69cc9d24a2a8225c5)
(pk 7 19 0x1ee0f9e79b1bde3a4f0f727ced43414a6e233e6bfeae0f9095692781ca8fdbbe470bad357574455eed24ab686051993e095a25af71e53f68f33787c51e9c97e8c35d9be279efa23a4b6465ab53ad8e82d65895d9f88c1c7427f57258e88c33f71dccbc5fd1ee53fad4e11cf8a27bf124a2ae4f6483beebe9b7))))
(pk 7 16 0x31e3ed24e8d3634e371c9cb7cc78fbe93ab5eed2cc1f6bbff35be99a2fcb3eb4a533c4a6791c6c7c76dacdf8455f91e335d47996b48fbd196c7fbdb8848df5749dab53b8e7b8e84ab58d767e277d5ff647d7123f7096b95344cd39296dee43252597718cfa6dc4fd6eb23af3715d7d548149e258ba798702e31d776b5eed)))))))))))))))
(br 192
(br 190
(br 115
(br 177
(br 178
(pk 5 12 0x596dc8c3efb0fcaafb3283ff5a20defbb7261f33d46dce4630ce8fb67a36e7eb159f)
(pk 7 18 0x7f048299b3d1b04b88b3342517ed11b574818160b8d8d53fe6f39463bdb118f8d55224b66b06ec9356d121faba68fcbf91a366f714f9575da64f0f8a902b4b582d357de78328db9d3e169d7a11b8aa9f6d35830d0cb589d2baff46d65f6e93edabb6c8edc772eacb6a991bd0fa191b01facaf4049326c89f0b5d5923816fb668dbee16b3c936f5899b))
(br 178
(pk 5 10 0x134cafaa9d7b83d4f934e995ac33d9aa53fee7a47a233eb13d597a1f9bdd64d05)
(pk 7 19 0xf705c6da84ca75ba3adf7bb375480516f7ab934a396eae4d54d47d7b89f46d84b319ab7491b5fb3335a9952f7d1bb6e015eead1ffb44c364a9beadddb7430661366e85812da612168ddd1a2664f46cb7a7743e166523be82fada5e809b1523f349d9e7d276afc82575fc9f4fccd9a326dfde3f71cba6b2eea21dedf309398a2cd577ff6f64eb4d198e9ea3699b)))
(br 175
(br 151
(pk 3 6 0x46fcdb9e9ed5)
(br 177
(pk 5 11 0x1bad8b4c5c58eca0ee476cf4596fdc7a7b689ada8d6d21fa9)
(br 171
(br 103
(pk 5 10 0x275baa4a272f7a6bf645e7a82a9d1349449ddfcf)
(pk 7 18 0x56c10288bd5a514e7309176e7a540fa3620058f1db746a72a7ad27b0aa73db34e6a9050f90a20a7b73d2a2ca363068c5117df2ab87347e3a0415c86aba2f47f7cd68ff5b3d9ada7ff0674f6e7f194f633c1a19cfe32829f48616623b5a3fc4d1f75ad9efff8d89c7aa67f09049ec1a31454864dffc0571ddffd5d3b35f4f6dc4e4d3dd267bdeb8f65169f7))
(pk 6 17 0x21eb80b25ffa36295d395064efd76499dc723013d8d7b8a6a9384b5269ec28ade79cd3e4e0267e89ec51274f637f0d53b9))))
(br 185
(pk 7 19 0x66743e4e9b739fdf9558c09b2e7010c4feea9fa7c631ed11e6a9f00bfb8e9cbb91cd9e8047cd60f89c8f5cc51b5ba7b44cfca08f3410c9d20bf27f7573a78ce6c26b74c259ae663b4d36a8780500bfa8fb5c94c3e0c8b5f)
(br 105
(br 173
(pk 6 15 0xda5d0f0a85809e9cbec32d1029a217b6dc5d6db713fd10b27c6cf99b7f226a3646275d5fbb70e5771cc7446d5db741cd7e4f4bf6cdd3363126aa4ae3)
(br 172
(pk 5 8 0xa9342c8c9c37c2574049f3c1226ed3d07a789c046a8fd35f9d1)
(br 178
(pk 6 16 0x46cc5f41d32beeb8099a25a7ef7898eeeb096053acf174d4eed2331075dbb9ca2fb548ee461edafbae09b9ed44b4fdce7afcc6d8d5)
(br 177
(pk 7 21 0xba4edffbbec6431dedc8ca207a61e6b1a6d9ed128a377427679a6ec9bde99e0aba8d81ba7ec76fae510613d1bdb9181120eb18913230fb67dbb06d8c8df5e96e51239bb2923ca2864d545114416c47f2fc249e2ed0058c2d689a2c7748c4d5a90c2df3144148d651348c59740a3a4dda43b72e93f4d8ddb00374f4036c827b52ae9)
(pk 7 19 0x3b273347496a9288089a7cc02c69b12b93458915a512b6e437fec68238f8c35b7cf68a6d8fb7cbb81dd3db8bb95d72dc871b27fffdd22f5d2dd398495115a515d02e1273448c69f8544cdb444b4ecd990553b9c4b45f5f9492515fb7ff1f8ad7acd68bad8d32ffca3522301d231ba5e778758dbc674137c3f346143a829e0b289c99dadb936ded13)))))
(pk 7 13 0xc62ec6e491b6bfd0acccfda5d65d0fbac5847a23a9c7a5574d7e38ebacce9f994467b890fb4a69742dee4327b23f2268b0f9ca7f9c7b394f858ea0a791b9fbbe090f9cb59f1b6b9e8ca676f0591bde6f67bac64eb4fbddffbed90f)))))
(br 200
(br 185
(pk 7 15 0x2b632b42c82fa7a9fe3bf3bc7afb68b8db105c4e4ad0eb9ac39d65bd5092f12d502a7d09a2a6243faec45f04956b909181bd55c3e21269cba85f41531f214fa301075ba18739945a7c7128b2ce48cbe6575a125079b228a90cf5c40b3a612f83832368db0f)
(br 141
(pk 5 10 0x1cafc7b1ecca258480efffde3c42f7511cbd29d2c1d05ea6a809ca3)
(br 177
(br 122
(pk 3 7 0x7a8bc8ed915961f)
(br 202
(pk 6 14 0x2dc7bb889075d6b919948a02972d12779ec2869873557bcf8393c328b255f8eb27a8699aff23bd13d573bd191)
(br 194
(pk 3 6 0x3dc75044cfe1f)
(br 195
(pk 6 12 0x155bdd0f91886a4b584ad8f79f2f8aaae26b73919425187c883262ab525bf763065d134655b913dd6c1f1)
(br 210
(pk 7 14 0xa85b2c1daeba6b759d6f49f0fafc4c460b4a29f91e69847a2c467b3e258a9448efedc88aa0adf25759acc27b8c5288abb3551ef6d0789445a0fa0ad90ffe2a16f728b56583)
(br 175
(pk 6 17 0xb2f81fa980b588f7d55ef6ee24610d3a1eed6e2faabaad91e78d61493dec070b712bb76b84b6e37fac8423352bb677f28caf5962a5eecd1161a61a479eab2eae1f)
(pk 7 17 0x3ddeca2e2bf230fb5c0b67b1d5dac9a123ad5094fb5c8de826f39cbd898ca12f2a9bea7de8f6fccf5313ab87c396918ea6e1d18926f53b691e5253f0930b941d83757250ba6a16b8aa179a07e2584d1bd02956a9bf2779e896f79f0385a69178be2591a5669d79e3a668ecfbddb91)))))))
(pk 7 16 0x56e25dc3e07cbb90baa506565d4e865e20c0e52bdad9ea2f9f333ebf2e5631ecf8c2255666e571b7d468e3cacc20b2398d5af74f9850dca1698c4768b0d45e56f423b1ebe42575ffe16b1e7b25eef710b30a5fab93524b5c21a79ac99472b11e94654c854f9a6bff9f3449662c497bc6527dd66b19692ef5b7b06333593b7))))
(br 175
(br 183
(br 103
(pk 6 17 0xddffb2890c4ae86f3d7f8f991b8e6f39530f59ac78b2b2a311baa768c56e1686e5602d4a961e5f)
(br 96
(pk 5 14 0x1e9923115307bf2286142c936e1dcbed105b7ec9e176cf612da071f)
(br 90
(pk 6 15 0x15a5f6be3399453e02bdf23b871684f63fde7bdbd9a160b7c5bcec88a653ea93a0b4bf8d3785e78a85a174c0e542d53d1b67b09)
(pk 7 14 0x5feb95065d72ade22ea0e2db6a964f6f3903bfb49ed5831fe17bdbd50741169aebe1f32c947770f75c8dbc1c45d402515693f6de6707398b459c4622f8b5cac84ee29e6735cf60e834ce371395cf6f1291aa592fe150b169383896448254be734b0f))))
(br 196
(pk 7 18 0x17e3bd446b1df99c1c9a3454b12efeff5dc840416be4e4ccbe4f99ccd7ce88171b5f2c926eeb19c6e780edb575faf9a6022aead39a7fff0b4ce7fec230878ff0ff7bed92f17ccf4b3dca89b706a16dbbadb697a5bb5c8dcf31067ef19df292fb75b668718fb9190bd818a9f12d52c1f6e55c1cbe611681ed4bb8088ccd7284f49f7b139097f2c259143)
(br 177
(br 203
(pk 5 16 0x2a4e25aa4c4d6a5b5297b41fffc233d6affd141fcb015583a4af5eca63a6b0ef7)
(br 102
(pk 6 19 0x5aad30a180bedce4de633cafb51a51492288f85a38aabadd1934057b4a1ec7b6f5bab52077a277be58843a3267109dede0772b77375)
(br 184
(pk 5 12 0xf9caff29646219343e453d91bf89c8c6dd47b54950f14be8dd5cffb73d)
(br 201
(pk 6 18 0xb67b6f0e2a6a8399c0a3be0566d5c9a027b85b66bb715462dd1a02469eb57f82c9c7c0e56c616e27b7a2a2a7bb7233d2b0b0f8ad49cdfc9d9ec8a8d8587cf44b7b91)
(br 197
(pk 4 9 0x21db2365914acf6426b)
(br 96
(pk 6 18 0x1188b8c5f4f08b6f95cf01f95a5fc6d16d2a150b53ffcd4ac14052b9f6e77d6eeb4db61f1d658795d5a86d60ae322b68395db65bd157b07c2d3be82c47db03f73)
(br 172
(pk 4 7 0xe5965f2a417f1175)
(br 199
(pk 4 12 0xadee9269909515c6d11d2b7ffb6cb)
(pk 7 18 0x7152cabadb35843491ec95bd7f85f212b22db3da0aff7a72314eea8ca5a0918ad96168becf394617e0bbc4a82b37e3d27a5db1eadbd85be4a1d2adb0a7256f6d8ca7b2fc35176d8cacf60a3fcbef3b706352ed9ecbf6fa096fa0bcce66b65dbb384e4a2dff9ec631e2b19853b69eedc84194686fb5a7b950f310d234a0294efc8d5a11bc55fb6567bb7d1)))))))))
(br 189
(pk 6 15 0xa611a9c3f9ea63abe4275c3191ec495fb4e12a71b3d84f71d9e029c75fc41d7209a87d4e367f11750102242464fbf4680a77516f72b56fa96836e7bda5f)
(br 90
(br 159
(br 178
(pk 6 13 0xcd9f7bc575b08acad93ed71ec2b7bac7d21affd88f5b7bfbc6b3dcd4a7fe8bd6f459e38aaf75698f9f8fc3dd167b3)
(br 182
(br 96
(pk 6 15 0x5a49689255b41fd32324d75b3e153b5695b9a7a0b5ce88f698ef937c2fa75b359e3caf5ffab878a9dcb7c9ee3)
(pk 7 14 0xb24d29ab31b39cbd4972985993b72b927c9f56c6f43a2f88edbcbc55c1fb6b96929d9c9e94cce9ff6892daaefc13f85ef6f5249a37bde7f26e4b94ad64eb4f88e1bbbe66ab337a391a37ce3cf7064cf3b06eb24fef9bdc2d993dd8c83666573ddf834daaefe145f11d5a7ada2fcecb2bf37a9952db9e67b69ebaf4692ef))
(pk 7 14 0x1c99c2c22e2023acf390f363fff0c50b5864bc3e62cccbc201efbacff0697eeb595f1cc8cbc971e8fd9c6f3be9f25234df3279c1a2cf155c72b8b6b407e169504b8f56c1a16c97b0c2871abc28ad69abcee364281632da67679338e0dd7)))
(pk 7 21 0x2aa9630508371e73659e8b2b05e8928fe1437156a2b827d7588fb89cf3549587ffba098deb3805414e7ae6d873356595fa3539014a9bc56a0e32a79c1a6b0a0dd64f33523d765a77ba1802fb957fec786e2a6142deed4e6de68f4053fa6614371e8ca77eb8ce1f35f28d91fdf756bd8ae9))
(br 115
(pk 4 8 0x15216f713e58e64eb7ffa77b42d)
(br 105
(pk 7 18 0x1f313d971c32723eb78cad256424e3d435ffb49d879b19abbe9cac24aed337525b4ac388c2484ef7a5927b19940eeb4d1521524de4f7bd72fcc7bacce1c3e6efb12698ca9b461eee6fcf0dea9599dec63da1952c8dec6c10ed7afec86924ef2687cc3ee389c0487b518bfddf1d63da631b37cb2e387cc383cdc537aff7a433527daa58a838110ffbc9)
(br 96
(pk 7 16 0x33c6767a98f8c6d88c1c67ba92d33ed7f6232aea07cf0b1f090cfb48d4cc6ddf89c2c8d4c27e2c787451ac67951d536fda72f4cf5b2353368f864ad388f99d6cf48e3422d65e6db61f352f9eb9431b7775fe5f0fbaa68595d4d0ed87c4ecb26bdf69ee91999cbe0ce35bdd79e3aea754f7b)
(br 78
(pk 6 10 0xb6124567824ca8d397511b0d9de4d429c8088d7b935bc6539da8c42127a5f7b996168387cf4844eef6f75d7)
(br 80
(pk 6 13 0x1b7451a0bc741d3f605e311da5a144b5dc8d92450c41c77244f2fe88f98be0ee509ca197163278ea98f4e5d4ca4d1f)
(br 210
(pk 6 15 0xd506fc1dd645011f342b2539e97cbff71a988533d67b57bed4620dbf649a9b53e6ae51f2fd0eb87407defb54c860dbfffcb7963d21077b6f)
(pk 7 17 0x2f9b4cdc494b6ad90aa4fa2f330e5f6f7510db250a4281391c53dd96f10d857324ac840d45ede329cbdf6a32ae420c8acec7d7cbdc242ae42de9dc824ce7a13958e90a9df9f4ac85eaf96f1e6c642e5efb45fb3fa8bb929cbd21085eb8b78f614388d33b790ae21fc27d3107214d039e9097db59a1de61a764dcda9ee56f7bd7))))))))))))
(br 141
(pk 7 13 0xc8eaca9eb88a8ca8e7544602454e0513563ed4942a981d8caaa9aff5c7cda668fc4c967388d3a9c6c236b9e62594d351b5448557f887af6532261939cf0f1c239b1d0c80a8a363b1537a36c93e69f7f)
(br 185
(br 177
(br 95
(pk 5 9 0xe73d02a7c3e27211092d350dd3e07e4446da8fccce3ae4d5b6f)
(br 105
(pk 7 15 0x39c4432c212d56d92f1d0c24a17ae6b0e0e858175ec3411ce1cd40ace2346ca24502a08e8f826829f091605ee73a7d908dab7dce3a2d3d36f41e93f9cce2c54ee054f83861161ba7c1e6c3ff9)
(br 187
(pk 4 9 0x820645a086ede3a4154cbe25f)
(br 100
(pk 7 15 0x29b8908be39d61a09ea1bfd17bde660dd7ee30a8c091d4f5b5339c32e2a63f1b0e77116f484ef0f504590a7eb819235301ef8f67c8359badf117c611699862bff277e53edc6d0e6a9f1ab6a0a7c48f65e77eb9ea19b)
(pk 7 14 0x3d07331e8b4315ffb2cd28a5869fb2c0a41127b36135a6ddceea0583afb316ae05b68281bdfb2f9d0c2fc6c1c8e6ccca64a4d4f8f86b160b075b698da7e8a219142cbfe6d650949534d885f60b129f87c0fde91)))))
(br 159
(br 105
(br 96
(pk 6 12 0x5b270ddce67369395130ce9cac4e7e311e9c3148a7afbc62ddae5fe9f90f6a77e4ae6c4b41cdbdb9f0329f2bb726f7c05e736e450aa72bbf4fe9)
(pk 7 14 0x13dab620d8501394fd9b8ca18a3382fff0c554edb727ee754842daaffc1a9f89c85f78df9d70cdedcbbb4917ff0c59f19b8e58d1fab6dedb44d626d2ac05e88f7995b98a21219e12a273f0652658f1df5d390bef195bf25b89a4bd04af481df5ce58f11b79f9b))
(br 95
(pk 5 10 0x3249ae3909c4cfae3304d35ef334cdb9e8969091)
(br 184
(pk 4 10 0xbeeb7ee526bbe266d4fc6d0ad7)
(br 115
(pk 5 10 0x237367acc509e3d3f39e7cbe11bb737b9d385b321)
(pk 7 18 0x4cd5c9f9b22bec2b7ae72730b1e16ad68a7ed929b484d6b21d3589ccb8ee2a61b44e8ef08cb5a6715aa76d597c33ed4f8cb8c56a7497bf29f2b5266c4edaa497d993edaad2b064be263299de8192b6efcb6571f9ef0ca6dac9b0a56c1b71de5dc844e3b16f7e1d4337ae6d18d3eaffa4bd92da566cc68a9d4907627c65df4cdb914a77f6cbf53831b6f)))))
(br 115
(pk 6 13 0xa85a18ffd96054d1d1f194c93f964a28d9fcadba7e431178b63c74cca89699b07c75a272b28466427dbd)
(br 95
(pk 4 5 0xc9264d71c1d4ee77f)
(br 105
(pk 6 14 0x39c1fa90dd3e513389c4c9abf0163cf4e716670099c747da87a9eb7569653f3a8254261337f91290ed8ddf169ff1c9b0b05)
(pk 7 18 0xe533919347df5a40b0125f69f82cce3e8633158fb746db3d3eaae5dc4304f7eab87c5a7a98eeb8982edc24139975cce9f237d139b0c60ac7a2f2b6e436cd70f8743e65212d8eaa2621133ed8f95e8855256cb71c0ba253091319d6e9c556ebf239b0af1a2fb71b6f))))))
(br 140
(br 202
(br 177
(br 195
(pk 6 16 0x2099cadee7b5d32a479c492ef2d21afc412b65adf2a669c56e9ec56b34f725e25a7fef6e3dfde3dc654ebbc53e4f2ddfda9704669f65aae775c8c5be8fd3f33baedc8a7b2691e9)
(pk 7 19 0x2a562dd64ded7328657b999e2b06d4478a8dcf57e25f46b3dba3d0e275d52c415fb3dae91e169cf59ad6095d35a967a09cd2384e0e25e2a14815049e4de24611bedeedf0829def5a677384b7bb93d7e49f5be7d871c43bf375e65d72d48f269ec8d14271f3012505d76f9ec9a47a41dedc7cd7e464d43))
(pk 5 10 0x325f4cd4f9f7f9336919e30bfd72fd9f6ee38ccc7211bbb6e867999bed25e9da7))
(br 194
(pk 6 10 0x9daf199b1e5fdb27d8d7ef6362b524bf5da59049ef73df109f6fa093459ee1f3dd99c8cdee653da303bd05b2cac0a823a7ba3510f)
(br 184
(pk 7 20 0xfaff30959ebdc468ea775bdce292f630e177f29f2b7b83f388ccebff7bac9e1faeb633efdd6436318f5d6dee8a7682aeaa7cac1efeebac6dcf72e267330f2ae4361124a1fe4b7ccdf8ad17b6e3f865ec1f6b9ae1f2b0f0283b1f288c1d7e02b9dd6f6c94d)
(br 178
(pk 7 14 0x2b66634ebb723075987d531dd3dd5aba67b246dff951d0f91a69751f8869deb256eb33b8fca2a1e97746c84f3afe346cb8c5e67b7328cf46db935fd919be093f6cf26e91e30dff9fdc4cd63bae57599c149f250fbfc87d6185d8dbbc3eb24d5be792aa820519f1b26adc2d029d0f)
(br 183
(pk 7 18 0x18c5b8a7f74956c64beddcd379e87c3795db03ec6cb4efaad433dbf19455c57e5d3ae3c68f49ccf48f7d0f8aa19edf8f71aee46c634ff135bad65eafcc67a3d10dfefd9e676e1cb65b1d256351e1f7a11c558c4b4fdcb486b2d0c432b0b458f4ee1e4d)
(br 177
(br 98
(pk 0 0 0x0)
(br 186
(pk 5 9 0x64b888a36c6b7cc6f7adc9e2a560e477dba12cf3121f)
(br 74
(pk 4 8 0x710cdbbed7e4f524f72acdd1)
(br 176
(pk 3 4 0x7bb9c0b57)
(br 82
(pk 6 10 0x5d21976362b5d2a160fce2c36582943250cedc8d3b1d52ed83eb64fa23246d6c3e4fdae81c96b47ccba3e3ba1f1)
(pk 7 17 0x2d662b2d6424947ff8fae88ed89dcabab29fd2c00da76592b950d495b512cad918e777d653d2c06c463aa24bf467396587357492cbd711b594fc9fdfa72ffe82df53d92065f6a59ca926ba1f2dd04ead4111c877e568142e376f8eaa47737cc75991db07765eb83948747afedf33f702dd13b2c774fdb196f7ababd125b7))))))
(br 159
(br 84
(pk 6 12 0x1bc6f7d96d8f44759e6deb72867b88ade9df6dbdcaebb7330f4c21656de37d572eee54a4d)
(pk 7 16 0x82561f2350c9abe456facf4f87d8dd6f4ccbf452779357cc923ffbfdbbbfb26a5077e0c6aff199a76cf33df56c32beadb3c76c64f95f5bd26c6c1687d9fc2bd5ca5faecb01b390eb3d3e5489d3e3e6ffd1b432a7b8ee9843bafd7c89941c6a4a2f7bed4f8f7dae29f72576c56b64e5bc7a25d633d66332b72a5b7))
(br 186
(pk 5 9 0x5fc6daeb23ec6daeb2751ac61939a47678a92bcd3344b6f123b87df55)
(br 182
(pk 7 16 0xba0b6700a16ce8bcf7be416f7238a23c7faa5ee0b7bdf223f2fb7ceb716785275b93cc3b88e144f3b26f4ec92e9af2badfc5d2ee69bcf3f7276341d12ea1db89eb1416bad4fadee505bddd65de31a32cd4ad3bddcb7f1b)
(pk 7 18 0x751abf4319ed74123bf2a3a3e5dc0faeecc55c4f87e0d434e5f8ce1775f8a0151b069c51b753e41a8dfaa9437d8bab26764a79fbdccf191a91e8bc3e434fbdd6e4b251525bafedfc6a4b459665269fd9bc3e46e50518db5d3df89))))))))))
(br 187
(pk 5 8 0x71c0aabdcf606e4c253ef4844e54f6421f0f)
(br 177
(pk 7 20 0x1bd493d85d33cb0bc3256dc8fdc32d498fcf6adda5b2792b49ed1f38ad49b4e47bb57d8dcf733550287be71951cec26d5228e8ee467bcd65bde7c5419486ddd39eedd9b3f15568a9dc8a242efbb35a5376e46e73d8480a9c8a5d0524fa7994129fade21a59b6f6cd69b064ef3546ee89a9be2be3d93dc48c7c5f2a12daad0fa1)
(br 171
(br 119
(pk 3 6 0x30d070ec9e9d82f)
(br 186
(pk 6 15 0x1fd435524f13e769fdb9184908a8d4841dce6fb95c0ddce79ade69091d7ef247387eff5b96e32815bc2794a966548744d5092102f58ae9)
(pk 7 17 0x15cb9af737802db91e68ee4f7e02a693ebe4def723b2436c61aa93bdc55c77b7ba1f2eecc4e9fcd87bb9c9cff56c978268646fb19cfc3fa427feedba7e4d230faf932821b575f25b9199cd934480ef3b9fad3361a028f307cdba5b72fb9ef1b23217b)))
(pk 6 12 0xb144e66f72519b1e8bc876edcf43bad9399d6cf8773d5d1eaefbc4d257f133ef064de7f3e63b1b7b0acfcfb1f21))))))))))
(br 76
(br 74
(pk 7 17 0x11a012680edab14a37e4d013fd92844d6e0727cc4bed65307bf3067a8c6ff4e268a0cedd4df76914852e7926b1c85219b0820654381956879450ad684c7b298cbb9898e423a87fcc04fcc07067345594cb44d01532763fd1f)
(br 80
(pk 7 14 0xa63f9bd44265dc0c3ddd0d28824339a12ee27651c97d473fadcee0bfd25dd4ff66e273627139fd3e827f8bfe8a1c15d25fa7186427f89d7e43bb94dc70dd4bcdf6842bf2293eee2feca4e691864fbba1878fe234c73172a397d6e9dcb1b)
(br 96
(pk 7 18 0x52d05935c54b47d36b72ddec193d8451939379fc3efb26f2f42a768229a19ec08f3de589dc8f60eb7271dda54d9a6d0bb426bda989d147bd2b714d397dc8e5fc665f3ba6c3cc445266908af9053ee4d2cd0a0cb10723e8685da11713fa14e24d724dadc643dcc395b9edee85da697b9ec619142d921ec7)
(br 189
(pk 7 17 0x2107988183e484e1659587fbe93523d1a422b456f369bc45d445210f18e9bf1338b9432fc89e6acf6f1f505cc0dfccf534a4a69ac70e911312f1f17e1ee2fc8451f7f7856e31d6e4e147310a6c3df9137bd940f9ec1a9a15ee42999774d8ea7cf6f7da0f9ed04c4743cac1dd362cad089d681f25594c706ecdee45044c040d7d47)
(br 88
(pk 7 19 0x17e1f7bc04349080dbe97bf7bc4c2eea4d71e5006efdfdb88f9ec3d888fb734afde44f90df81252fcce5c5ef0f2e3865ef7fe13dadcacbd0da7dfc1873a8bbf308b7e63bab777e632e22fdfdc7943c85e1972baa08322903020437f73fe5cf79ee2bf14afca336e1ec91a8189e276a89e7bf802cf69212e7331c29751ec7be52175fed9213b2e7b755fe7db85dd78ed)
(br 81
(pk 6 19 0x170c9ea736f530ec1dd86e38661f6f53948ea4d6fb2bc214dbdcdc89c08434a225c6f7854c46dc3dbde6645d5fd935e43208a356e024d3db7f287)
(br 67
(br 190
(pk 5 9 0x5307ce43ce5e82568ba6cf6e47b531f3ced150b5f)
(br 105
(pk 6 13 0x9f0e2631df8a958e908593ed0797ff9ea31b3c9e1bdfa297283010193d9eea3af7b9)
(pk 7 15 0x18d7efcca54d9eb0def668212b4aa2a0c77915f4f2a6cc3cc40979f67be1f87fcc6cc6622bf9489f13cd01a7ffdea617884f6c99da08719ecd8cd54c0cbf1772b885e53f787b901b18eb3c457f6f27288819e5c91b4ccf027b00cf2a6de4f3508df89ebf13721e623e67baadcf6a6469d41908f8052b715ccc38cc3c754341334d9be17030bc4cc5ced)))
(br 193
(br 177
(pk 6 15 0x31720f81f3a2216f74d9e50fa8ea2672661cc505ef651ecc505efa22993cac8e4a42266282d65f17c18662da5eea598a09ecbec7)
(br 151
(pk 4 9 0x17e0b396301530cb36913)
(br 216
(pk 5 11 0x319ec5a537513fcd36cb019fe7cf2561cc7)
(pk 7 14 0xc64a7b11089fd8cae7c11787f33c95830ff32c8be89419ec7cfcc4532cb390facaf7411f69941d16621996267331c4b12f2109c8f3d83e423b8fa944b91eb71e5960b87135df49ecc70050d572b4ee4822656620e7b17f2927fbb3da2b71d4cc49e3d81911389b2dd484acf23e1cf84373167f91899662fcbf3132b252b0c4b18cecac4bc7e2f))))
(br 200
(br 183
(pk 5 10 0x67a6d8cd6a89b31725c4cbe47943013d8f84c5d58ff)
(pk 7 19 0x9a614d8980a7c0fa47bea567a6c8acb1392f27c8a3fce67989bec3ce7df44e768213f069e50fa803eabf21b92fa13e9f52909726c7f847e832f6254c9c97d3725e064bbfd1fefb416619a4432a5bdafd4c1c4905e6a1bb95354d1a793aa3fbf1f01f7b5fa6d541750e023cbef46afdc87cde843a1f219f2b7b89484c7399589989710a6d3fee522b485feb30f))
(br 46
(pk 7 18 0xff385f7771a822cf772f9cb1c453d88ae6424a4a598dbf47bc8537c532cf0521c625dc89d83ce68afcb69530909a2c72509cc717fae44bc27227335535f6f10863916349adea792392697c31f777f601350c9c97febd8444c5cbf376e79)
(br 95
(br 177
(pk 6 14 0x152d31d4c173799a9872f98e620fc4e63ba97dec254e799ccc5361d3141c797c4dd4ccc7b72fc262ff537)
(pk 7 14 0x68e915cf908f2560c4e82731ccf20c4c22114e824de7c9f417bc789b819e4f6563e31109bec54118a9db962cd8829d8e4dcf600e8ba89934a91339aee42639ec7f69d5b4446a4f63d041f9ec567bb7098ba6ff9044ebe1047df6e730e26112e5b8459e5d4cf67598c6cd3b71135f))
(br 172
(br 204
(pk 6 11 0x4dcbe7b7e41e6ee5f2288a660fc4e44fe0c0b2ef1a4510c998c754c0c2de11112f05afb99f9859146a31169ac7)
(pk 7 15 0x7bc38dbd4c791e384c43e57e595c8523d7e1f2de3f63131ec50188bf36595a29ec7b8d0580917aa44c2d0c694d63909ec26b4a359bf553030e6ee3fd1a1ef774d5fb97f225e5f1521cc24e728089afafccf18e456f6f9afc4d6afcf771ef71378c3532746aff7791e1e1c306959aafd1aa62349bca11bf533989797ffb))
(pk 7 15 0x17e8bdf994ac37bc3299410853404de4163ed311087a981e2662195369268c775004398e6219faf76e27537bcf2e57e6123d2a733536f045ed366172a9afedc3226045c4c718e95ffbdaa660b2602bf530f5f)))))))))))))
(br 96
(br 74
(br 98
(pk 5 8 0x3a8ff761d9c56e56daf7311b4c7317e6491fc47e8fa3)
(br 78
(br 141
(pk 0 0 0x0)
(br 80
(pk 5 12 0x52b8ee9bda0f01b5b89854ce5f130b3bd7a9213c8b88fbd)
(pk 7 14 0xd9d5d93de84f7bc4ce2ec1eacfc2ec3cbe0ee0d0a9fa95dd6e89bd27b7145ce3958ae7da12d396dcc7744c5d3b9d5ad7e7d0b2a662665704f97b9c2f5f6bdaf1761d5d97c88999c17cef4e7d7229efe20753d62a15ce725b945ceb1489f47de939ce9b47b58e03afdc4e2e732c52f1215c3e2c1c4f6bd6f)))
(br 80
(pk 6 13 0x1b5a357228774d806d6e9f89870589ac538b5c760bcc951e1682569e036b728f33ac55bf2ed0ef490e626c6a98c0dc438b14e80db1ed27858fbd)
(br 82
(pk 6 11 0x15e461f157a1d5d7b389c41fa2958a670e7bed0757466fc6697eb0c3dceacfceb5d876e4670ec67712789bd6f)
(br 100
(pk 6 14 0x3b1d40d5e165626112b031dda03750f6e6703ba8f6aadc748b8c1b8382c899c7619d8dce030f4ec5a7bd)
(br 90
(pk 7 17 0x89883d36264366a7bdfc2cf7a1b7111359ad7959366b63ba0b4f1d4e606e2223b9ad52b7b09f7f03224667712e8c32e8f261c528cbc3e66769f5657436b15329f9ef66b1bd870fe4654899cd4980c4c442dd6bb1f6038c8885832bf199c3c262bf8a76c6677591fcae87fb794194fcf667024c7398cb88781c2d75c7689c2bd)
(br 95
(pk 5 9 0x2726c1c4d5ef4c576232e83bd33e3098391b8aedae3b)
(br 141
(pk 1 1 0x23)
(br 75
(pk 6 16 0xd6c1b130b4dae8bb1d234c5038e7c97286eb14f244bbeb3eb358e57a64f8a94995cefda58a0eeb472e97c4c9f4b394323b1ee4e441c3b0ca3)
(br 70
(pk 4 6 0x3f87c0ee2194db6a3)
(br 190
(pk 7 14 0x18487d5e3a04b5a6c5ae82f1bd0e8445a3075eafbdc08bd04b5ea311fe5507c8a26bae22cbe3b13faf3d805b50322a25d0f9ed8fe80522cc07d5bf6c1b019442cea6c065158a7bd133e6bd2708b885bea6d1ed)
(br 105
(pk 7 11 0x13c74469c50d3539c3bd1f39cf41ded1208b6a961955ec3d5d511cd05a2063f6671e9381626baf544cfb43a1d99c380eabd5ebdeee2a565d877b46312d544c1654740bda87caef6bdaf)
(pk 7 16 0x595db4ce16eb5f93874823a0e1f0f4db6a30649e823a07c3fe321db4ce0e8793f9de9c5cf3f04771241f0fcee5355f825aa8ecfccff901d15b53663c0c8d761d038e89ae93c2f62487872f1daf7387d3f0907bb2789ed252d10327ac57bf945457882f028e8983c1c321b8ede91)))))))))))))
(br 186
(br 169
(pk 7 20 0x3b748cce82b619dce461fcc51be0a57e5d192ae0a5365babe7766bcd318761f228eb79de1c5bad8733410f8e8783aabd849756c2e9f14574f9cb321cbe0f66db9c8ab348a82b6fe5dd2bfc27c3a936cd64f688e83dbc241825ee753717e40c82428573ae6d760df4287677dbb777f035328f525bed875fee60f8488d4bcfe8231915bd043aff167551e7faf)
(br 104
(br 178
(pk 5 10 0x3611779c68e7f0fb9dcad718361f08f0f00cfeaba0db87)
(pk 7 20 0xd76e12220a4226bfa6b5e1f33dc54c44d4767111052e735e53f8be47ea92f8b5069a9dd6cb657b5a98eb98b6d205b712d0677824029131c0edc59aea66abf088fd86e579d47e4786a44fee5513bc9fb8c6ad9370150fd3e3b6e71738495f920657bfbbe38c36a3db8b39da19b6f50e6ddfc5bb9a7e7e0638b3ddfea229f8f87))
(br 178
(pk 7 19 0x5bf5132d537b49b0ea826d6eef55ef22097f6ba0f5b49a51f88ecb39babacfe0e9f1c55da8203299b7230eda741d35117137bc2a84b2ccf3da27d694f06262aba66e2a1e6ada220c22fe63076fe5)
(br 94
(pk 7 13 0x1472327c2da44edc3b39c033a161ddfe4613eff05eefbf9d6223388e893c2c76dc542c9ee6365ee771073385b7ed044e839f63f88815cf5ecb5d0cb4f16eb48e8593cde0c3c0f06b0e5166b48ef6e0ef6ed2f0d7dd07f75ab5e26e716e3)
(br 184
(pk 5 10 0xa855cef5768e2510fb6a7eab1c893e38b1ef1454f151f9143ee848328ee728f6e7faf)
(br 194
(pk 6 12 0x358316cfe3ae62dd5043a46ba8763abfc4d1877c185dde26f29b472c73234e6743ba387)
(br 159
(pk 7 18 0x20dd8a0f4fa65ce9beb7d2df34da7733193b59a617db61f16dce26735ba657fb475ad9f0b3a8f9118d9230dcc4c3e09e4e8b7873b9b4769a23e758e8b2dc3ebac99f7f19f6e1dccf07b1ed5bdd0f98408edeabf5bb5b8918a7d675afd4dc364db0f91bc83)
(br 177
(br 185
(pk 5 8 0x3e8881ad992b79b0ea0bf9ce223536890fadd316e6f64db759b54fb)
(pk 7 15 0x1be9fafc243e7d0f99e148ee77910fac62d41a6b5e77db87d9ac273d8d360c88db9defe0764b41d83b637bec32f9aa88c75f6e77b7898a27f60ddb19ea95e70c5f7799e6fe48afe1fd5f915b8c7757233554faddfee8236b4d89337d0f9bc4d1a2c64beb8b1baebcfb3ac4f67955bfdba16cb18dc59e948b2aafb618d3735af0b3b83))
(br 204
(pk 6 14 0x5372f51d3229a354552299f7cb51a9b1dc17256e1acc74dd6b195b96579fd47896a2262de4b9c8c476eeb133fb98af51222c9fac501abc6b1b9eb74d89aa31db2a72eb7e131f)
(pk 7 21 0x24ef0a9ac0acde9695fc35ff7435cf27a98b3866f9b26c8ed95e54995e2616779c9dc6b39758d1742d36453f09a786b1dd6c4e96bbc3975a5bae70dbc8c54753f1bce68f1de354bc151dc23977cdd3205ba1f2b7d4e6160b2a0d7f98361278a73e1abc52d70c3f6a98e0605a68d0146fa34fe9b721fd4d9e793bd577edc06754c828a24f16b741cbeb))))))))))
(br 126
(br 183
(pk 7 17 0xa8387c9e07c1f0f4cb1e77889ecace8d4fe163b5b5bf52d914e77b209513ad9ec9fce9f0dc3c825537b425cca6c41df89fc74444f151b8eb187cac3db4ea548a850916620c08b9d54f9143c4e3ac69bda7b08819ec3ebec7)
(br 190
(pk 7 15 0x14ce6b6f7132dc9b5b8b74d8bfa3b84a7ed83fdba355d20629888b1f0f2982272ebf58dffa6854867f4c98a77b85b8a16dc22722b6e628dd23937cded114c4c630d5277b)
(br 175
(pk 7 14 0x3fcbdc89aa78c7433169590a876e1d2fd6f979dc92f1d27d24c8ebd8e5b70f8e910a77ee24d1f139dc3f83bf31fd2127b31c2ed15bdc2c4f688ebd9ac9dae317b8597cee18fb64e32a67f116b9ce914d3add687f11154d43751f0f03e7b0f3f95b68335a22665f51)
(br 141
(pk 2 2 0xda6f)
(br 185
(pk 7 18 0x17ceaa4b455a0811b63a82873e6666b9c22997f076de82f610bff9a9fdd4454c9b6c23a4852b6ead4d8ee134863e49c7f1175395bdb6913999dd37f427689a1926fa64fb63bb4a1a6c244d450e72275a26f27bdaff08a15a49ccedc4f9bc3a097dc844e70e724f417f0f)
(pk 7 13 0x2dded7e543e3d9ac2672543fcbdf6d23347727b6517b8e4f77d83e90927c2475ef68aadd3639e3f56a7ed9ec24e43c4b0764d03b5be3331914b51a0370a4de73266c4474f7092684e1f3a4f5b23b41f07672820e2709c68ab74d90a416d2b4dfdb61e2c3659ca087bdf5))))))
(br 190
(pk 6 13 0x6f01a0b7b8860ff3286bf351dcb4327fcdd36a2725794d3fa62b48bb135d77ebc3e1f2d217c43c6f1fd3b4fc37cc95534ed3f8daf1ca689a065748de3fb45d72f09bcbe7e6a3a77b)
(br 178
(pk 6 10 0x13f6975a699ee74fd749dfc713951d3b789be103a7ee25f150771390f731c59ee4327f36945c73433cf72b783)
(br 172
(pk 6 16 0xdec6a2a6722a5f135d0f0a2e2d20bc9ec6a6bb39af1fd771449a73f97314d45b4bb87cb94fe2772355d39fc93418ba32baed454726f845dbf269987)
(br 100
(pk 6 14 0x65cea6a20e53e7b95ce46cc9934f68a8674ee5549887ed4caed139374170dca55440697c3c8d29edbf)
(br 175
(pk 6 13 0x2efd4867593dc4d57e028e950f393befe19f69fd4dc4e7f23dc06bfb51f0d795fa4e1bfb7107954d)
(br 184
(pk 4 8 0x4ec069fd47513913770c9fbfedaf)
(br 170
(pk 7 16 0x33dc4cef73fa7e4fd7e9b1326a0b92a4e7865fbbe673863baa5c9fc5dccbd1acd09bb5d5fdafdc9feb43fb8d70cd57ee72c3c3a35da5682f341daec17937fb7f13ae814bee7f22645da9fb8eaebab913dacc6753312a565f0b7309ae4c68e3527afdc4634dfb81475043cf78e95b19b42dcc73312bfcbfa88fcc06bfb5d72a8e735fa76a3e1)
(pk 4 7 0x89237f68871afcd367f)))))))))))
(br 74
(br 90
(br 98
(pk 5 13 0x36babf2054c8985988380344f7fdd658bb4c4b203fdecd75833fbdf0d4d3f64da3)
(br 94
(br 126
(pk 6 13 0xe6d102caff93751f575958c4dd652b06f0aa2b1d0b784cb47fb30afd071fec25c4dc6b6b87b689)
(br 186
(br 171
(pk 7 18 0x10fd3d3fff2baffb21759ba8f295fe1da9699b26b5e725d5495a32f0939abcd5fc6b7603b3b798c316f9b5f7fd223ec98c2408c7f53775976bfc073770c18ac992b658327f12ea8ebb65b7cd197859cbce4d53cd117a1a6f059bc5c1c191)
(br 177
(pk 7 15 0x56a598454ac1c649f412a1717cae3758cd79c90a0cfd01acdc553e674113af1f64f07737f18f592b2e7b15af26f765df101b8cb989b88ac4ebc0344c1dfdbc62732df3502aa825f070385f59e2b2c3858f7fee9373decd3781596732785a0aed5e5d7dc7c418f799bddb0d35545ccb0e019aaa0ede0b9bd76d6bfc591)
(pk 7 17 0x19c675912c6276b0c4dc5b18c95d78d16bac333592b758d5fcf6a99dcc01b3f8c9ce7c3a04a59a964580a12398c9372e1a8142c9bb7a535e0cbd831303795b9aaf605d1c5ff65b34fae8a998e15fe851374c8ef9b8d979c2d6fb745c187)))
(pk 5 10 0x125e273fea5937da0478798d76eb034e5e616d3118e3e19d61f6732ac7bfe4ddd7c37b)))
(br 78
(br 126
(pk 6 14 0xb2f7a649951cef01d4fed94c2ea04496ff9de617fe9bb2a61edac72e02f642d4d85e94454392785b0bd7b87b6891f6c8098a7)
(br 170
(pk 6 16 0x544c28f134f6f9b1a967f752bf57fedb22a22489817fb473365ed316f0dea93f6f9aced31bb5d)
(br 104
(pk 5 7 0x3e989df651a5e70b96b372c9c21862cad9bd2b89)
(br 100
(pk 5 16 0x19aa4f21dcfd87ceee8a6c9ecbf9699cdde99de14bc1e2eea2584d2f7d)
(br 115
(pk 5 17 0x1490ae2ecdc31df69b66e2e1e0e077424c20beb377fb64373953)
(br 118
(pk 3 5 0x8ebfd9bbe97)
(br 117
(pk 4 8 0x4f0b30bed9073913)
(br 175
(pk 5 9 0x62412abffdefe05ef0988c4a224ef04b08053267f6c816e5a0350afe725feb)
(pk 7 18 0x3981acdc5dc2796eefe850fe4f56384c714951f3f615dd43e54afbbb37da66e331d75412fa787d91744de127b6b777f099216cbf2b9de5ecfd308ceb0db7ac184161edb64b842aac7172b06ea928a7cac3cb28575ed7f1fee8913e1256dacddbbbfa147534bc4b3718b199b6a0971ef6ff97560f966e8a6ed9a581ddfd0aeb52c0b9)))))))))
(br 80
(br 186
(br 170
(pk 7 17 0x51e6117549e26ba13e8f2ea65e08f156175d3155d17c635c4732db2d1137163335d2c957d10b5d3b93f5da48b91f998b85b373373b80d75d3da0ca96675d17134cb11896186e9f9ca993cbe27d765)
(pk 7 15 0x1dd365ce22e453e55c1b87640dcfb64bf85c2f93648c0619714fdd75c0dcac0a724f2ed7a6179b1c86e990bbf9bb91a9912ae0dd465a771a3bbb371315f69922b3cd9364329913285b256194fbf856dffab80d06c46ee05aea65d51e03e364391c37764989c529d1e469fb6ff8795aa6aec264b370591eb))
(pk 0 0 0x0))
(br 159
(br 178
(pk 7 19 0x13950777db45d6735d0659758e879bf21d112b3cdf5cd43556d1e6110ae949d069f7f0f79ad868ae03793350d66d95572af06ec5622452bb0732415d13d10cc1b913f544f1811bb634daa31e3d999c223ec196fa6ecab21156eee2b8c573697c9b7bd)
(pk 7 20 0x1360b3691c0f7f19b6898c67926da197f4fd4cdb3219faab2e0e17bde17f33b8d9ba9f1cc05b8d92cfbc8efa7da7741833da0f15170b3345e9923be930300d32474feea7d4c88d7f7b244d0aa622e43c2a9ab98b983d840b636d7feb3685a2f5941e0628ee13c9de30d9ddbd))
(br 171
(br 104
(pk 7 19 0xb2336bc791865c73292a3c0682f59af0d979e2d9112e113fa09a8b06e7f0f93788b8c3f38c280e4807ff97a1f98b53fd927c5c893ec6721bc36110dc2cc4045e650ae34342dfb29fa8f1865d581755054b630b28d97165abc16af99112640445c4ad97f2b831d692ef1f922cd4fc3a7df538837b6bbd)
(br 88
(pk 5 9 0x2eea6f713880d3c58638ce64b9ed77ebac64d901a6f7f1f5fdb24244eca3)
(br 126
(pk 5 7 0xa8cfe8a6abd750477a24221173325ded726016ba98737cb5fea7)
(br 186
(br 169
(pk 6 14 0xc93381aa4415491df4f6eb4f188bb1a774b1f5479ca96065c2bb5c25d74c724f3785f10b9c81cc8593c50624e6034fe647356bacf667a97f)
(br 100
(pk 7 19 0x2a168fca2af3c85fe91756b8629f51ed157859bfe134da86e39691ca380d0fdd1ed1659101c90255ea85a520c067d2881848b4f025f361b9e4229f09786ed479012572520dfc542cc922b26b3226c4ca2cb1607c4cd753ecccfe310916ce7b)
(br 102
(pk 6 13 0x27ca24f2f3c57d3999bb1f5386cd4365574ba179270d7d902cad926e70b2788d6642a4f5d7d4ed924752698c58d3b70cef386134c27dde27b38e699ccdd3b637f4c83)
(br 107
(pk 5 9 0xaa29310b6485d52c69b0bbec17110ff81b5cd26d8ee8c59d9)
(br 105
(pk 7 22 0x162f8493a5e09906c4b316a70b37568769da7d8c2a5e6c35d5ab35449e5e1d797b53840de29c331a7c59a9be630f96c361aa8687a1b1ae69055e0e1fd915f92679f9744d3b013cbad3c318bfa05efb2ca7e4f51730595549453e4a40a1fb3c85f591)
(pk 7 16 0xb7c11e7957929689c83e5042cbe48afcd0623f2eba510339fa0beb09054b3e5d5e7cbc2f4f8d1170bd3f92670ee8fda2c409fd1d11cb817b1a775e11df58bad3c9d8144c5d8d3e634b14d8bada205e5bea2629e3128d2cbaa5e307642891c2c5c2e0dd50b05cf851fd2fc904bd3f435440da911049e054eecf1))))))
(pk 6 13 0x9fae9fda6d9ad16314c8eeb03467006b37af5d7f73f677a7e9c4fdd7b1cee7fed10a29dd99b1bc8fc30198e997b)))))
(br 177
(br 92
(pk 7 22 0xea13f50d3be9865a85811b77171bac3542daa7645ae7217c2ec88a76697b7bacb0df92294de6b19d6c62dfd0475abd41e6779bce154e61ccf67f5734a24730babad041879aa166139cf839b5d947f378445890897bb3a80cb9fd042d5bd)
(br 126
(pk 7 20 0x56a99cb5dd4a6a3c37112ca158dfd4b0499824fee62d04be9f0eaa55b5c0dd5e82c42aa240d6c2fb654da858fa7aa9596cc282eb4542d98a96a12a63235a597391ef648825ffcf81b1c137af71d312fa6dd40d3e127727)
(br 186
(br 169
(pk 5 11 0x63abb31af33548a2725317067f75ba82167b)
(br 100
(pk 7 19 0x9fb060280d8fb30986d50693720da3c23d9554d8016b0c35171546afc97e52a90c4372897c45c555491c4b2c38e69440cac9726ec1b6128ffac6ab2ebc1cdc4444aa00dab5e0b85aad4dd8594257637542cc55ecc06b2e213d43fab3e0b98d90fe6aa8591715793011b2bed37f46bbb137b)
(br 104
(pk 7 19 0x52ebd8dd4615314148c82f4c5396bcc2e14cfc2e9fb253716575b52bd6572d6bacbab267ee6e2a9922c0bdc58d7c2e44042be7e1912cf7d24050ac622a85bf9c444d402010b169a88976583159f01a92cdc22e24dcc7b89a85b53657b)
(br 102
(pk 6 16 0x2f8239c29dbdee19d5de52d8c77645784b1bad91971011e47a639932ca7e4db9bdaa04d9162bdad8c6aa6a8583)
(br 95
(pk 1 1 0x17)
(br 105
(pk 7 15 0x1d79a1e60bc75aac38bd4c519a25d911c90bb09223435f9095d61bf2e639a3f27a1b2cbac74b0dac586d6f39d9458c58f65112d367d82408599e080bd6550b0450aaa0abe76511d6ae3063ecc2af9f)
(br 115
(pk 4 9 0xb8b1d0a6778dd50b02fa5ea260dcf81b5)
(br 117
(pk 4 11 0xaf27e1dab650fc9e269f41010b)
(pk 7 17 0xbbcc3fe179453e30939afcac3354fa774b543a7db19cd3f8258647ec7d2d8874d49ebe355d56985f43cc373984df344353f7e585ab197a63a5e017aa77766e9f8964deae134da8175811cc951e2617bcdaa76c62cb7dd55e821f955749e7d946c8aaed30bae97c3728baebd05a8b36fb193b3529d94c23ccc4d63f5431ab64cf5eea5382cba583)))))))))
(pk 6 12 0x26ca33f338654cb2a5acaeeb3467ea73f75e77594b22672ffd3f3ff753de6cf7c7bffc309dee385e6c47eff80dd6f73937bbce2bb0c9de777b))))
(br 183
(pk 5 9 0x3d92c9c4efa2ccc4eac7abb3eaf09cf6a9139594d953175783)
(br 189
(pk 6 13 0x7b63c053ea85bd277d6314cee2ac7ac30769f6a298a8bd96de4dd29193389bdaf0a67bf48cff7ec6184aa419f552463d56669f0373)
(br 152
(pk 2 2 0x4b7f)
(br 170
(pk 6 12 0xaa7c0cada87c5a6eb7bc6532354cbe8324a5a99d9666560dbc2a0633760cae94b4ec2e2599a7c2c65324733c7e3774ff80d0bd257465fcfabbc3)
(pk 7 20 0xcd2b6a74bc654c04365ea57052475da32f30bde308c39a32a6669854c599c0c252f6a4cd2d561b64ceacb9eccd3e4db44f30b1abdb1a7c58675a2e631def0b3de16325c02adfce4d1436948e83b9a94b4464d130810525dd2d4c020c9e2b5a999c5809595bc0563f34cdbb544f3784b6b292e6680bd83))))))))))))
(br 84
(br 82
(pk 7 15 0x756b6aebd274263bea95fa846bb1e809347508fd82646eaf53733b90735f76464d8a4160e052474d32793397071dc50b9eecce262b3ab8e853c74bf625a6735fd0d78ea3b9cbbd6f)
(br 86
(pk 7 18 0xd751e0a4c46380e23b5adbce4073946026f4eea39c4aec7b68382952c0e0523720c3dafeea7387ec0fc44665dcc3bb0198a968a12ba962a674728f7ddadef49cb83feb88ac8b9bb83d331296149ae262e6772f49ee9c775a7e2cbcea03f2f765d8ef64e404097b5ba8fe757619a9212f73754f031713cfed7631d94b7a1)
(br 102
(pk 7 16 0x18ca61e7f784eb4ed4b5debdd4e397d760b19d6406b9ce3a7e9fb471d7f81a52477397aff51ea4b9a1517f09fc5c7ea13da2e73b2f7f7509edaeafe7206a989165fcce720eebe17a071eb6b8e249d19e13381e54be7bc59aa9bc20ef49a0c19c3b2bb77fc38ee2f7a8e9ec63ad69b1e2b7fd65b54785a925fa627817cdc98aa6a383b034531daa241cc657ebd276f)
(br 126
(pk 7 18 0x5c3ce66c7fb6807e07b083be9b41e13bfc1ec970a74b110dd3212665c185d08acd615d5e9b432d7d03d86c970339751e8b89cd9ee9ac702cd40de1070597d320e45bfef49b4d533c849dc63b453e0621eaf7075331452701)
(br 100
(br 159
(pk 5 8 0x1b42ead966d2ec4f8c1a336d670e953aa763b38dda9d1ceb497d)
(br 151
(pk 4 7 0xa26381be8487553a5e1b9454b2bc1b5)
(br 177
(pk 6 16 0x3fbac1a3a629f2b52c4ff21cc4d5ec4374f8373faced15773579fd6474a6370b13510765dd798e73e733b50aeae8fc6aea56d6fa4506111372cb)
(br 171
(pk 7 13 0x56422631c84178f03136266a94f8d4bf62cfb2113170c55a38855c52712138ab4caa42162c69f71bf651ea4dfe51d969b09bcd122f14a8f63825721e7314fb3b215f1c0d960eca3a5364454da83aa3d8ea66625f54457814ccb863d93fb9dc7288b67)
(pk 6 17 0x1ef0fd8914b1225721540fc0778f123a7f4cb9c845abc42050b4f9140d4416ce0cf94c99c9e05c34af2597a582d455a6cafcb042fc9144ae5ec8e6a22b3e034713)))))
(br 88
(pk 6 16 0x4d9c5120e422622932149c52170de126495cb85930c85e12297750feb25dd47fceae38c7de16148fe99723a9763b889e715d5c4a299592cbf98e0cb278a45fb765d81)
(br 140
(pk 4 8 0x13f43f52d08a7ee3c52208707e51bb09)
(br 95
(pk 6 13 0x36aebacac4cbe0e02062b41132f84438fe99785ef75a960e292080ce2808bdd09132107e104b838eee3a974c2bcd76970706bb55ea5978fc2fc7bb36bde07ea5834dceb67)
(br 122
(pk 4 5 0xa494ae0344d8e5db183)
(br 175
(pk 6 14 0xc6ecce99086c916ff05daaec4f530dcd45f69121b2970fcd49ef785c1795f77149efe18c48a4f05ebb42278e9113e65c77f2c966965175a9f847f175d87)
(br 105
(pk 7 14 0x4f078385c21e97a78f144c846237ce8760bc72970f69b46193c54c50a8d9037453069e4594f5786fb442f78845a8dd9b49fa881a37fcad50c3452e1aff4ced4f85cc24dd7e5b53e56821e4f131140faf424fd32e381e45412f774b)
(br 75
(pk 6 13 0xad5f75a7c745c16e7da62f085f7853c62170ff78b0d56d28e5de163dd805f765de15feba8a5e48a5cf3238e9f93de1412f4b)
(pk 7 15 0x6d94b9c6f83c8aaf087f4b30e291155fc30da0ec6baccff579150947a8edb4c0dc17b513c5c74ad908a134c9ef22a2a9faf14461b1c5eec5486e0dc2de43aa2d10eda8153251c6f9add91f9cbc582c7544f2e3a7ed265767389970e779da9fd10e44a6ad7599dce095793d8d4b0bbab29d7875f90b1279a399cb8cc3771632b0fe1)))))))))))))
(br 126
(br 95
(pk 7 14 0x13a0e8bee30f8e60c2e170fe89384b5654dfd6668904c448ee01a4d416390a6c026393588f1355d37f7683c4909437e0217a68201b14f03aca4dc77f93187c4ccb53413ca6f68184a7ca6332eade89a1d06be2149ad71fb01793a98fd9a5ef784a297e77a9935ae5f3ccd98e071727fa4dcddc5cd54d960e790bab4d84bd0f)
(br 171
(br 190
(pk 5 15 0x66e85623d249e51aa61f03752688a6c7787c13aeea797a06e8d112ed73365a0ba93fd)
(pk 7 17 0x9b8049a62257f8121fea3c629a97752caff3bcf2442ba987c15c795337773975feb39bd2413332b3faff352e6978e72ebfd966a790b23ca3a8feead506a9970ffd7a59167460d42959d5a82bf2a12fc9a02cb0ff0ae65aea1333078353e6a797a125dc94a3539dc66d109b94565f54923bd099b))
(br 204
(pk 7 17 0xe2936981f2f83d25f9acaca7a610f2a059598a795071ccf71bfba8fe730adc75dc18983bf22abf548e50bab9131072b0f0fe61a0c35221ea8089d940e6bd54cb8fecbbb5cc2ea9c0b0375312ef4ee9b0b81682f5364d2294c89897dee1eeac7)
(br 189
(pk 5 10 0xbeafcc440427eab297c4d1402f7638bf36634d9361f09225606eaf44f13151db1)
(br 186
(br 194
(pk 3 5 0x1f73117553)
(br 94
(pk 6 11 0x173fa0a7c3e26131d3ce30ec35aca1901afc932195912bfc4cbb10257fadf7f1a858393c757f910f)
(pk 7 16 0x2b033317133ca986a354a6fc3700cacb876fea99b14f84299a36ae2a6b42acd9407e1695f52e41134faca56ea9e10f59b530f177131f214852e1379ad70bbecadfc4a5ef0defc8879e4483aaa7d362614b06fc90a26c90858997077de855f876a6796b870376a0bdc46fb9d7e05d0a792b12d6ab80d0f94dbfaff030f0bf561)))
(br 228
(pk 5 11 0x5d4c0401ac9d0ed4d14d1112a7fb2866228b362e213b87)
(pk 7 17 0xb201157177fe6173010f654216563df9eab2e64e9f53131c7aab5f9a7cbe264f910c9d5a224a69c3cc51417124518df9412bd5f9888b871652b569fda1ea1530893bcb9d46ba8f11757e6a858905a297dcc3e6c0b8e89a443ca4fe40e9f6b93a0f5420df6bba9350cd9dc3c9fc44229340fc5d68087788d9532e1ec7)))))))
(br 186
(br 100
(pk 7 17 0x57ba873578b2bb2d636d9594c45ff01a615c493de2c3e134c5782698e8b01a9afa7b18af216b1ffca396d79ece6578b133f2596acb2b0f1c76b537d1c756bcb26afe67da2cd7a17529871d8e6ea3a27b88e81aa6617d9b)
(br 80
(pk 6 12 0x13ce3b151750c709b0a897532f2107cc3d77734bc16eaf08677fe5cdd4c265fbba9abc85c8cdfa9d584d2f9b)
(br 95
(pk 6 11 0x29b8fb4ad775e33f538a7e26af5da9878ea3aa62cbf69e58e5f0e94c3a0aecbe4a55eea4f1d4133879883)
(br 85
(pk 5 8 0x53542c0d7e2ca8abd7efe6719bacb77421f3399b8587dbbbf87)
(br 105
(br 171
(pk 7 16 0x57b946fbe9a9755e279b8257353bbb9d43b355112d3d9d59d363ae6e75ddce12beedc74f077a89e6b5fa20b070f8c774d5775e0cba3bdcb4e61f510d776c69bfa790a366523c9aa6da39ac7)
(pk 7 13 0x2d64ac1658661baf1e739d6d4ac32a20b414f15b1e0b03511878c42ea5d399ed44f3364fcb2bbd87c24e759af0c81364325117765d86e59ddcf22ec3b739e49e94986a6281b8ea2c454a7dcec6fb6503d3e1fea5d836ee66e6187))
(pk 7 16 0x328d7390985d63370e3b7d369b4c3710bc9e11cc2d17c4903c3bd79b9a5efa758193ac63b7d03b885fbb9657d4dc9fcbcf78ff8d61ff076d3dedb5e4fbb3e8a2e20e27dd31ae8ff879e66c5f871f3689))))))
(br 172
(pk 5 9 0x55c31bc3cda7d9ec1ec6e66397ee189dcbc27f06bb)
(br 190
(pk 6 12 0xcd61a61af15d75e7b5d93ed0fef0a99d7775e7854c7b786ec0d5d3b8fe6f272fbddde6d5d9b)
(br 178
(pk 6 11 0xde5f1a278acdf6a08fe771d8b20bce476f09bf8609b549dbde1391d93dcc0cf0aca77bf3bb)
(pk 7 19 0xbf017b8a6efec3facd97717eda2cd7e61ff9fb09ba7df82b574dcfdafd743df92fc626633634fd3b72f387df680bc3b53f7028987aed044cb3bab8a72fb91c74fd6576d66d07954ff18cdefdd670aee6cfc98bdec7a227ed7654eebf510b2fce7ecee3b7f02cfe5769445f0b3a97c2d3efdbcdaf7977312caeeb7282f39cd5cbb4c4e4766fe18a6eb70d76a3e1af))))))))
(br 80
(br 186
(br 84
(br 100
(br 159
(pk 5 10 0x18dcc36d1cad28a3b371e1970849170dfe18081a542e5a2b66ec787602a63fc8d1549)
(br 177
(pk 6 14 0x2ec79184c70cbabf1e46947f82c0a4f2f80b2cad37c4a2a48579756028359ba6c8e252b0b0306a67594ae2971588b2c4cd4762bcb951303c7ca132145)
(pk 7 15 0x7e43aa651af014fb730ad5ea6e3aba2638af199a7c28a96947f831315e171be42e24695c50128f23a920b2a7f2979a844a5e3b0301b2b6307cb9680a47e6e158144d47714472fca3bc048549578a39d52fe1ed)))
(br 94
(br 177
(pk 7 18 0xaf1520f648c4f0363d6ea589a8f337bed3759b9e4d4b85b82f73b4d0d07ba4f1d410b85ab3c9abf82e2bc7c404fe673575b91ce6a350b034f25c86c19cee488044cd4f2cb73)
(br 115
(pk 6 9 0x4aea1a79e73539d640b47162a8e79a5ab786c793572333c99679714176e39f699dd034f87)
(br 105
(pk 6 11 0x7e4c4ac959ba09a96532cdcce4ad20cda0ff562cbdce169e6c9713cc41f8e71dae670b4af566a7973)
(pk 7 20 0x1a4c651331d265b2f6952b9a899ef635e4611ab5babc0c10d7fc4cbb8ee564b645606ce18626a3c52f714862c5bd9a39e769472b3c873510dab51dce820fc4310b6ae20fc72e1598f3b8e4f52d57b5fc200ae71d75dd47fb5c7412b2f92847b4ac0fc72e7177dc70b83b8fb4d4c41b9))))
(br 102
(pk 7 15 0xa6992559095aa96e21e62533177cce99176eeb5e72752c8798dd01a9872dc985d0357d94cdb95e99da10a7f8f10838c33389a97a509e77dbb9f96b4b8e396b8ab73171db4f0b9cd5c773517f)
(br 166
(pk 5 7 0xb95ee1bbe6f8087705e3de3b2782f37dfcda5112889ff8602ef)
(br 159
(pk 6 12 0x3c91baf386d30914bd975cc8194d3237011d606456901baea2efe079daa391f39fecbad6fdf)
(br 177
(pk 7 23 0x2575863a5c8aeb1654edc4b5e7bcdaef0b0d520bd50b79d3112ee76a531b8b22d0431d5e312fd34fdd76e71505aa7bbe177901b914d8585791e989976a4f77dccba5d08e1b8b2f338897416a414f77c1808062e6375c89b2cbad06dda79681f82cfb4db986fac352d70cef30977f7509b2e54f24503b2a6028c57aa4cdd48c74b8cc5ab)
(br 171
(br 163
(pk 5 12 0x18aed95377caf13512b03209cdc74cbf8232e9bb2eb1d3bc04fea62895b5cd)
(pk 7 15 0xef0df219dc6a7f84f355e1ac1665b91c32b97752d70da49699190698ea3947cd2319977239d08de4590365de6c1db223290dd473bc0402af7f5328e797395f0d986ccb554df3186452cd51ea5e5244492524f39a3dd74c5254788d970cdf1fdd44c5dde0213d3251f9b6e9b3bcfe065b9fc087564ffd677ba1e5a4b92ab))
(pk 6 16 0x11a6523c475575a48a2dd8f586e752d01a6e3a96efd782ee4a0a4527a96efb8eaf2e0d3e57acbadc77f3913))))))))
(br 102
(pk 7 14 0x396aca9b1095a8ea69b5d65a0ae068d21234b2d1e5ab2d787ce7771bb8f9535795e940fb7095c570d6e9b5370b08b7033985b90dd061c4aaf3987885bc0b1d1dd5e5fb7073fc0de50bfeaf030e93dcee3bf8feaff089ba7601b457f759c8edf370bfea6638dac6a97ebc8c2ffabfabc27531d5ee44c18e32bf73a7f744d5e428ec9e135d07d14dbfe9)
(br 90
(br 94
(br 115
(pk 5 9 0x65a262e01a46bf2eabd47a5f375859ffb44f38586974bfef1ab90b0f)
(pk 7 16 0x1b55ff46afc5f8e80cffbaebcb257ed71012e0aeb288eda0f1847751c95b6bc239e29187fafa3c690ae6185d5f3fe47b43c55955ea3d7e02e25ce2611d1634ddc61e03416d3335dff1f6af5f3fc0d0afc60364f174dc46a95c1cc81c8c3511cbed2543c1d7e99061773190c61b33810043fe199fb158babc1f4aebf237f19faf37))
(br 48
(pk 6 19 0x3f8d4feda222c2252d52fa52ae02af2601896fcb199d7a7c8cce26cd0aa7c4cff0f4104ca3aa7fa6c2bed758258576282daacbe2cb7eeb531d6e8997fc3e9)
(br 159
(pk 5 13 0x2062ff99693e9fa15fc37393bd4cea77a98b89e934b0baf77)
(br 171
(pk 6 11 0x164ff0ae51e15c2cef5332dddc1197a9d7d1e15f773bfac5789aa15c1dd1f9febccc532e4c9ad7845334754ffd2694daa49559d53fe26147d7fc4d14d932d3bcafa7bbdd)
(pk 7 18 0x2a67308696a66034961b93d4977d3ba6035e694f8ac0d7f03267592e0c13de67267bba97d6260763843b4dd93c898afeb308b9e5069cc0406bf88531cb8fb30a2f03534d92f5b55faa308e6222e4c583fb091ba97566eeea593fddfba5d0add2fa0a7c4c3a5f13227fe90f)))))
(pk 7 19 0x2e6f4d9de054b54c0a89abfe5c842b83d9533ceee133fc436ee0366979969c552d5370afd8432d6581bca0b951d4fb195877e5965f09422844cdf0b93c2904afce19010be1b0844c3a7e8f9b80ae4b7eb2113fd0a9a29b415acaa83aa44cff17fdd4be9))))
(br 189
(pk 5 12 0x31252a5f16e6f71f5d47739cc6f3311739ff6806ead2e7430f22a73693)
(br 177
(pk 7 15 0x739fcc92e65a3fbe5385ff85d9202774200e95950a4263cd93914c9185bbb24c5ca14225f9735f240f4839a3596fcf97fb4dbff4217411304d08be4ba9dc0375649652f89acc9297cd0a28b2c92ed763825b1aa30d3e3b89b2d0e71908d6dfac86b9855a2d7e6cbfecee07eefce55ab7d259c90a59cddfbfe74537a743)
(br 183
(pk 7 19 0x1d5084d0c13971343d201a71339a29a47f90d3e739b071e7d0cacbd94254d93b5e7c8a82261627663ad4aca110b98847f833b872e7132a42c97e6a3a1859590a72a60c9a024509b1c426389b9b110cbbb48cb425dc2dce771f9b24b9358e1739cded)
(br 171
(pk 7 16 0xc9273249a22bf274220d65a73ca15ca860e2229c9a028226f7c7802a6e52e7364f387e6c92e7f9d777269e6b50f489c8621138ba1d68ff10f480285ae1d3fda4e6ccee348b70aeab9ff7e852e736bcd8d230dd4ff648a7ae6629ebb9cdf1a9c9ac7)
(pk 7 18 0x4f3ec659346ddce8d147d932efd1b8f37a4786163d5a16ffd928367c0d0a5c4d0c377649779f1a21d0363ddefd929d044d0f483a06b2a66f48f114e568266264281b9a288bda2852e4231ed1d27f90d8ce7360943fd8f459b2c8a82844ce6177436ee4d977d33f650c7e91ae869c9b3e451313b3399086bb24c2d22e9d651fe42860c179f41133317c5c1c5e77))))))
(br 90
(br 183
(br 92
(br 126
(pk 6 15 0x7b6849ccbea3913faa162f9e859a21db72427cc4be79bdb6639c830ff135633095b696d7b1af5)
(br 171
(pk 5 12 0xc61acca8e7303540a29ac9739b10c733592e054f0881547eb1758b1ab318b)
(pk 7 18 0xaca8f656d6c7816696a72bf278799a0975652533692aac9fdd970d666036a859e69f27c06cf6f09e6161c88025f553e26161ad85765c4431b23fd9b782e173b634fb1cb616692b036412db082cc4f341cd692b0f1e69f5fb691dda22e34dd39928bb587062ed5028b2add61cd7a8542ce6ad3e4f8313fc52097d3eeb4b)))
(br 94
(br 178
(pk 6 16 0x5bef532b61d5205413109921abb3fb5df611a9d837d9cd248798b1aa12355ddaea5daf2091ad8990ee6af75563993)
(br 171
(pk 6 16 0x2869bc4dd2f23995fbac443b7ad4398886e67391d05a7817b57aeb470e6d77528ab477231dfa7d84e58f558af2a8d2b158b1aafc16df3991e6473456178debadd)
(br 158
(pk 6 12 0x1a45b56c62b5e669f3dee26abf0cc5952868357876c9b21e63717bd3e1b9cbc23ec06521c160ed3b7bce41d868143c8bd)
(pk 7 18 0x35014887a8ea96cf4389491aa01339cb12d877e6316a0c4163caa8ed7430903c1d8decf802f56c5d7e5b6702ef099edbd136b8701ec875fc3c0e5336de8702f10045ebc4c8f4ab04c97e266222cafccc04ce5c458cacd43c07d962f5d43ec76d8881524ba8ee4ad77e68603d326a05077afcdae0c7abb75d78b))))
(br 98
(pk 7 15 0x5662cf51ebf86778ee0e1de3b9fda532cf54183bbdabd8e07f53862c17d0a7f6b87bc2a8cc245ba80ea1b0a5f1fec909061107699f2b2d89ed0d43de1310ebded16938bc20c3bda3)
(br 159
(br 175
(pk 7 18 0x2fa0d43358a974c4a8dc3ceeb592b1bf148cb66b0aebbc4ba6b47e4b3ef43d30fd23d70c47fdb61bedae8d62e47f576f5aeebb2bf30fb741e2ef47a8c7a4f3b3b8cf117101537a2e4a4fa47f1edd8ff9e05a47ef37dbe1aecd70d937ca447322fdb7b)
(br 115
(pk 5 14 0x673e7f19b93d815173933b7367987b2d3e0bbad12ebdbd)
(br 95
(pk 4 8 0xf49cb83d569f7e646fee65f)
(br 195
(pk 4 7 0x4d3e4ebab6662b7b)
(pk 7 19 0x4a4ab1a7dbc4cf6d704deb4b5c9cf60bc75aba5f1e882ea26f4ccbe78636f7a02ce591e97076b47d42f9a0ab4f99bd6b99dcc1c565cc3feaccd3ef6166417e2671b8fa17b6d2f5ae7dbaa77e2657f6cce7e37ceb42c5b33b4bd6bab63016f6d93c2a7cb3744ead7b7f26cd6cb05df1ea2f6da559993f9f0b9d5599a7da51b5d748bccef765)))))
(br 178
(pk 7 20 0x369abc2a8e9188c36cfde118b3daa158d5276384b44e656fe3c275c6e1a1d2893b1c2ed57a9923f78acc524aee68300c6bb5c4cf0f55bc3d2e91878ee73549c88c4e6da4c7a0de23c4d5529fbece69b6354ad7c1c3b4c4d65f5f3c3af)
(br 171
(br 115
(pk 6 13 0x6ee1b9c80a730cf4cd1d7553965f11c5539568dd3e7d798a3b2f97b3d324f5d2daebcc9b3cf345bd)
(br 179
(pk 6 17 0x9f7a464ed59e74ad32621527c3fe372b7bf8a578bdbe1ed7a798e2a56de31720742f0dca95bd73)
(br 126
(pk 5 9 0x3a95a6cc70ff13d7165c47637afdd5ae7f9dc2865a76e2a1a7159a898bb9)
(br 186
(br 100
(pk 6 13 0x19e2d928ffae06730aff459f606e02a85a7da847095798eea079a0b12976bab15e2ff4fb2b034f)
(br 169
(pk 4 10 0xd54d50b5d0bbcc064fe2eb6369)
(br 199
(pk 5 11 0x2a4eb1817757f5e63ba9c8180962af757986e1ff393f81b5)
(pk 7 17 0x64dd5dd92ea9a3456be7eeb018f5e4a3bad9586eca9fd162efd06d2175d1d3133d8cce02e299170a12ad9cd4c5a0927db4950baec25a66d96578b8193f1d21b76fc311d8d5d0c5525e9818a3aa3a0eb14fdd0aec7057adb112c0febcc5b503bbcce4e6c938442b27e9c2fe5c59251dd6c7f7371fa2c79ab505740ae2c67d83005e6c67feb31e94f))))
(pk 6 18 0x6b5f9c24f63315d8cf5333dfbf364a6ee5a990c78747af31cef1dda43ff0c98e1afd3f4caece6bcef73)))))
(br 177
(br 185
(pk 6 17 0xcd868869195e7140fc9cefd735e1551d2a5c4445db5623a0cd71d90ad72605411e82d5d8dd7c08932513dafc5e918b39)
(br 115
(pk 6 16 0xcd3e3a4e720b0df290ed96ba73c45f17c0d1181b029e6e272af9d89fab521b861afb542c1606cf335928303f4f8ebd)
(br 175
(pk 7 14 0x272f9526ee5b5e639de3bb48bad256be2e2fd5312b1c55313978a07fef15f742d254f411d0d6cdb298984958c745929358ba569808dc7217abdabd0ab3dc404ac2d0b6dae4e720b63a3)
(br 190
(pk 5 10 0x6a16a999e6720d45dbed13953463d6681f91b3c7a464ab62c7505fc412f8ebdaf)
(br 100
(pk 6 13 0x1042f978e2f4babcc7de397974f2bda85dd5c44f8c4d58cc03666ad3e82265f798f467233bcb808ac9f5efe0ccb9546265fd1)
(pk 7 18 0x2661271ab33edd45abc470574c4be0bbd334fdaeeae26a1e99976ba7a3f565d78a17661b3f357a07e46a93c0a1771563e984d5e99ba8bb7caf1dda4625504acbe8f447a4e469f863163a56f4b97e4faf7f04f04c56c869faf172fb9))))))
(br 175
(pk 7 13 0x18e9cef0fea7e14a4371debb0dd4cbbd00a339139180bacaa9fbc233bc250bae02252779cbd2e9e579de0babc2b848b5e91805b7c946794a78b00a677ad714f5cf45d6e5202dd9cb5)
(pk 7 15 0xb2db2dacaa68cd6f49c6b05e8d151581b0945bcd1f81626baeb79bfbdaf1188d5e308d4c16cf535454f31daf7a4ec624af1e8ad4cd6bc9d531f4412ebc8c5c47a24f3e3d134fb303b015d90a264ed7993ac05fd589e7dcc461aebcf48d5b9)))))))))
(br 178
(br 100
(br 152
(pk 3 5 0x72a2f32d256d)
(br 186
(pk 7 15 0x4ab2aae66293feb203ef0f018898fb40f6dd70098e31c03f424d667b6ec4700c0673fae103b70917bde6b67865d6ec3c4a0603b5de39945ae6bed31e533c45b4036f9d960d2b51c5717a6c2fa545e71062376436a3b5f9443f2b1135ddcf80d8c8db598ac0c229fb291c6623e887)
(pk 7 15 0x166f92735801b5e85e19de561e09c1bbc3877aa0fb410e7cd72f95b99ae4f95852d9cc459830e2cafab5ae17d55b1f2428aa7def0fcac3b6bb849c3c57a904be0d68a5f489fdae9cd742832b0fa231ead3311fbb41177d327f39a8ed70e6b87b6f2a3)))
(br 170
(pk 6 16 0x1ac1bffc345231f13ffbcd7348a4778d31ebb9faa68fbbbe31ba561e4689f929e6d2ae68d6c727e738f691a6b70d75df5f)
(br 115
(pk 7 18 0x145a54aee155ffa6acb949e31c994361c75ca5f6672b9271f59ab514a7672e5a38b28997c3ef34bebb63b0d5d30de50f0feef55d74ba63e8ed07db3dc2e2d1255de1a7d6d5d63802bedace63ae2bb38aeda386b2d8f25cd21fb3063883d5f78bad2e554487f28e73efbe41edaba63cfbd)
(br 190
(pk 7 22 0x9bae0ebcd577a7d27687e4b5be821ae057985a514fb5a493ef343bd3f7a0219f7879f46afcf5c0bb43d230f6d85369aff53f749c317107aa0573bd57b92a375c8571468207b9ad86d0aed6924955cd01bb8fd55f6663376e887b75443bffe1dcda265f9a660ddf6f553d65f4f9383)
(br 95
(pk 6 13 0x41311d70ad700f2ac513e994eddf5d81f7872c513b77c3fbc9e83c477ee93af9ef3107334cfb8308c3b35cce7a3de51d75830e5f1373)
(br 175
(br 199
(pk 6 14 0x368141d1290d45e19620b4f2c35333b2646ee2f43992a359455dac9462d4ac75e81614ccb268d95d6e815c74fb21934ebf7eb8f6147d35b3dedd35e7c576c3a49)
(br 91
(pk 6 12 0xf64fe331770addd55d0c553bc9ebb07b21de6707c3f05e82fef40f2881de91ae81d375c56f72313c94ade9ae39a7cafbe02190fc42cc2a1b21b2b08f6eef5eed799)
(pk 7 13 0xd767b97a64149c59e9e52c4677f97f293d7de1043d75d33f85ee0a5d6252257190171338294cf287077947aefb52962882f77dae1aeb13be5274280aef88467ab149e83c5d7b46b87175f97a76e1833dfe575871afa24a7975b109ef9759ae9e0298aedae7c6826876d5697e149c3ed9350dcfea84761a1c3f83e1a4dd1a6bca67b897eedec3f)))
(pk 7 16 0x6fffdd70ef4c864e81f89622f23d73dcd27eeb010c91a15338d5091ecf8990e512756262149ed1ddcfe797102ba143acf714fcfb25fb76460dcf2cfeb06e52d9ef325524feef5d7a72839d942867351a1e6ed4b9f90a0571f7bd3395ae8793f5)))))))
(br 189
(br 171
(br 179
(pk 5 11 0x31ab564ce9f8339dd7fee623a7b5e31c8c0a4eaf227341)
(br 106
(pk 7 17 0xb646857b92fd09186d2bb594fcc6ef92a92413558a9dca26fa57472fd7525ca30c9de97abbaf1a2bb5e4ad2346ea9a0ac8c312cac475db4bd230906688c3695d919104ed3f75d6d0a0573)
(br 121
(pk 4 8 0xba779cccb668bb3febba91b0a22abd)
(br 105
(pk 6 12 0x56e7b7b95747a85035d668bbf5a46189e79d1eaea96790ed0a35d744bf3c04ced45d1d2bc589e7a960b2b688f118335dad0d0dd3ce5399191)
(br 115
(pk 5 11 0x6492858c938597753da46fe50dc163a0503bb0593cb2b16eb523)
(br 185
(pk 5 13 0x544cc57edaa0baa140a7d690d49e275e12eae2f40a57ae0667)
(pk 7 18 0xb6f4234e777bb4928e2f448ddd7cf0c6587b4aedc54ceee5a6234899c28d7586e1d16c7aebb29f7c63e3ca33596264afab14cfd7338b6f0ebe9e6ad316582380e7a7c5a79d4c56d041dbbfcbc2b9e671ff3352b4576d5ed781610cee9cef692309d73899de8ef3890d2932d9a0dce9adbef6e83)))))))
(br 177
(br 115
(pk 6 13 0xc711ccc243b9ca39cde6a3f12cb2ae8962d3e72a7f48be0d5e1a98e7312af4fb3cebd27)
(br 175
(pk 5 15 0x5fc682b8daf254e5f0b5d3098ed2eb3cae0a6e2b36fb2d7c2eebd23)
(br 185
(pk 6 12 0x2db54fc3b9ed78599c0bd74e0531208582e14ce4e428599f340afe9f334ced725095f)
(pk 7 17 0x1a4664f6cab8a3093d3484aea7cac74f53c635dab3f1f9b8ff67099d9e6f7baca7e4e1844f355f331662b1ea933659dd0446a7fc31dd492353b943bb9736fc259ca61d760d8e56b3e2beb2ccd3f74944ded78a9ac35d77092c1b55e8354db1bd236780aa3d5b219f62c7472f74bd8dd602f7b06deb441416bb3efec7))))
(br 185
(pk 4 7 0xa9124e3d5666069f)
(br 175
(pk 5 13 0xddd3772d72bac43658b18dc335aecabe8d798e4ab29cef13a30836ab92e3d86bd)
(pk 7 21 0x96279f7d630ee2670d4bc602ff149c9aa59ddef5fb32a1efef8b2a6f324586753729d1c57dfae0b2b77da83a6f55aecfbb01625a6f7ecce6b8fc945b5d8645e58148087fd8f9f1c3015d8655d11768e676b8153b56f284b13b75eb928b4f95bf9749b8fa9b92f0d4972aeefc47e2f1867d9596fa2d989bdaf)))))
(br 171
(br 86
(br 158
(pk 6 13 0x1d2f311fcd7248e13d4b1df24e177d6d6698d5d75c149c9b26a0b3875de6efb18327ecf3388dfbd)
(br 102
(pk 4 8 0x66f0c77f5f8ef366b1375)
(br 186
(pk 7 16 0xfe72eb77c077e9f80c893e43666d53f67afd4b3faa166ae6ff8e14ab204c7fa5cc93788922384717d175932c54fc444c709fc0ce6eaa84cd444674cbbaf867d3e98dbcce7f1175a7dcc35b60e0d9a638b1d5659e1c2c5fb12bbecfe97563aafcb85765a7f4845d67f0281b45d40154aecf11c9a49769bb)
(pk 5 10 0x2e1fb3c80a0b1d4b005e45dfe5e82c786dd42bb62e314163b9))))
(br 88
(br 164
(pk 1 1 0xc7)
(br 158
(pk 6 12 0x11ed70126e3aa5770f244ce29f94340c0affe89e72ef9aafcfe4c99a16ad0debfefaefafd8c1f2bd)
(br 190
(pk 5 12 0x26c0564e62ef70be908ec1b69cd56804decc7306bcd3355d53ac5897a2af7d7)
(br 105
(pk 5 11 0x16c66a73754dbd0286f0b7a244c0ed92bb43f4fdbd4d97)
(pk 7 17 0x15a04b9373d7eb22b15e696592595fa3f690bd4b4a39af28e2875fa177ed2dd88e5db94166a83537f5cc27e371379aa59e9977d8c1d9971f4068ae66545d80b37111dd4b89b7bd6b823b4b3cc4e101669bc01379769546f6b8b1aa3f23e575bd122fd65cad2e20f6d5a678495a75b1e8ef990fc5734deac8216d596f40af76b83)))))
(br 92
(br 186
(br 184
(pk 5 9 0x26460770f2404d62b4727ecc406ce2cc8ff0bab)
(pk 7 17 0x10b41344feeae1dd1705d4e7e2e8dd3e44b2469e2a77766eefab14daf7404220602639753f01c35539a5d1dc0598016224f32cb354ab7523c9239ae17d61657e1c4b9a560cde43f147d9c915eb1fefe198dd3b070b4f91b61cd740a16445cb6de4ca39bc562c11037351ccce5d6d8d444b87d95986d6d7bb))
(pk 2 3 0x3b933))
(br 94
(br 158
(pk 7 15 0xb28fd52593977f7cc619aafcbf625739357f156499d998c994f33355fb8d79c54786e1627f978583a05e5e1661d7872e1d15b2266b0d3926e675fa3444d7393385e15e1a16fbc40b2b2e7d838ef7ce2544474046e008bbedc37157a654b2bebff8c1bd)
(br 176
(pk 6 18 0x8858a966aa4f0eddf233fab5b07687ed4168fd6d9c0a0ee1a46e26a87ee5ae1aaab74765bd)
(pk 7 15 0x19b2d4770cd57e2c5bf7e6c9751fecb88b2fd538dd9c3eb19a3171fd7e672781da7766c52bc1c1aec447363250b0ab98ab32fdb355ad154a52eac398b233968959f4941e580b67995fbace5e7245a858acd16560fc4af4f81cd551f459a8983bac7fdb649ca76468ef42b7ad7152b31e0f89fd7eeb13ef48ade9)))
(br 98
(pk 5 8 0x1d6a6bb2c53ff51c8e069dc714fd5632cbac5f0ebc727b839c9bdd59a3)
(br 100
(br 152
(pk 4 6 0x2bc5c0206932efb36b95e7f4d95f92b647)
(br 104
(pk 6 10 0x1503010b658c712b273e406819cbc2bab21fb586c623567aa2a9f77cc4583952af68badba3854bad83b3)
(br 101
(pk 5 11 0x1962d4707338ac565d3c03af0964a8ec700a9b503b300d3596cfe0637c4bfb0dbd)
(br 77
(pk 6 9 0x4a254ec9affbae26e9ff3aeba641d0d906b3d0db5d966babc97a578c76bb88b796cf01c97b47)
(pk 7 14 0x255e231ffb175cc654fa66cd9b658b6d703b149eac1de8d7fac9270fdaa53ed43ef1314f93e630d83bd0a42a160eb6079f7b470bffac9d73194781823cffb275d5332bd527333032e0ef47b6c6b895c0dea09ac08eb6d59606f505af924e2433015b076be49872908fdc11a7cfc6a59886e010dcc5fc01e1b1bbd223b)))))
(br 102
(br 175
(pk 7 20 0xc58cee7f66b7e16f72aba5db44d659bfcb0c5395a59c567875e35a53dca9c370aed937cb49651848b2e258a6a9921a5407d7adf4c95bbf44cb8ace4ac5cd1dfbaad764cb8aef49643bd079aa5eed170ebf2c4b38695a49ff5913d1b92d20ef6761fcc53951ffa35d69fb3b91fd3898b198f07e695fa5e89eec47eec7)
(br 190
(pk 6 12 0xd35aed653b0b5d2a07b99dc0bb26eec95455c8fa4ba27f76cf558fe84f4680d77e7fd2f9cec345742daaec8ec71fbd2e9acb29f93d7686de8c6e5f64763d27231eb8b3b7f)
(br 185
(pk 6 14 0x192ea164e9ad25e9f953b9df3935e1965fda35d6febc0ce41b77dc7e8b33af7a1fcd53f311fcd4595af233d9b691e89)
(br 170
(pk 7 18 0x24bd3b4fc55d9d657efe571249af491c2df05c66a9fa3f6598a70b2a770ae9276558dd54d653df9eecd13138e89e59ae9238ad270965d7ff93751f86649c2a774bf28f644c633a625da6406fbaee4b3152e9dce4ad0b078bf69f9dd525324ff8fe8e10772a758cd5d79b99c79b88b0144c6f9a41aa385dd8cd633acc6b688c9cd1dd1f93f1dd15d91c70baf0f4bd)
(pk 3 6 0x17eb25d4eeb0925)))))
(br 126
(pk 7 13 0x3502a4b24692ff2b82698a9e28967083db750b8983b2c0392170d5040fe84dfa6e01fecb6ea264eacc5c85475658ea5a98c73d0dc74638ea7a9c36ef9c838aa6d3e4ef75b1cb1c8bab3)
(br 184
(pk 7 23 0xc58c0476bc0175beb567b889a6554d83857754f82ecf114caaad0ae0e9f75a3b2c649757bab3339c8016a7f52d512311137cc0bcc68ea83dd867bbaec4704770d98a630daa0f7e4d8576583ab)
(br 104
(pk 7 16 0x556f3c0d9641a20d07678ec037920a6c936e28359e452a1acf7f87e67df9364455d2f0dddf43f16de62d3ed4ef9c664efb50b21fbfab86c114d9765b919e5d6c2b356f98c3112eb70d9c964d40abd98627546b3d575a7ed42ad61b0e8395e6b6d3e4454442a0eb647708293187e2ca7e5dd6accf710179cec97164a83f14f911747)
(br 106
(pk 7 12 0x14c595ed8bb1d933ca856df074dcfc4fc2f01acf9d8073286d3b52b99b388a6e15754dd65c52e9550d15ef39d8bb3bcb237be4a70c0d27e670bc0639a6ed91c3a0525595d2a62ef83b39ff)
(br 176
(pk 6 15 0x16dd4ab2d3605c8eebd165986d4a6d58ea2e51e048eeb7d8c34c45ecb1c08f32eb0ed4b4ec239771b2170265d8a18f5b5cd00725df7598b33be56e1d3)
(br 140
(pk 5 6 0x1755ea9128b98c75c6dfd33c1cace5dfeb)
(br 105
(pk 7 15 0xb2eb1dabce53b4c93c31c0ec8670738b6724326ee699ebc2b8715cd5e4ceb0772f3192eb2bc3ce6565d130717a90bceb1b95f3e09a092a7d5f667725e66816f3250dd8c182c1c885686f246fb9db14af64d6ae5b172df58093c02ebaf00b50bab00f9d98b1d9111635bbf5df)
(br 175
(pk 7 17 0x262b860215a6b2e206e798ea09cd6e980e491cb60b9298e7cdfb0956e9950bc2baf920e331fe8f368977beac015becf83574a88b2c62d6bc0bcc702f659acc8c676e25be22cf3c5a62ce2621677c94aacd311264e5df016b9a237be1159b62e1c671cd8c04a9583db39eb)
(br 115
(pk 5 10 0x4f0b35175529f6b65d60e5472372a40a9f99)
(br 170
(pk 7 15 0x5d31a7ec949b6541613e0d0b51ecbbeb6eb2a5b65bbecf5486e47eb6c53f6a278d4aaa596a3d99904f77e9a7e775b2ab2a5a6677f4173a55d6164fe640dd56785bbed73420aa58c2f4fa96054cd975adb3)
(pk 7 14 0x16405e1bb552c7552c99270d5ce5df730afda908217aea9764e4a86e1554d953416aefb3035bf66764e1fa3ba50d2f11ec95263fd9d82caac5634fc59297f4bc4c7354fd390177daa6e3f))))))))))))))))))
(br 195
(br 177
(pk 7 19 0x1929ac4520cdf8ee9cbee53897e3be325549d9afb8b0ceebf0ee23b873b9fd7b48473fb94c4be2969b387875e4f7435d7aea92c726cc206411331722d92aa38864bbde7c3c517395951f8eb2def6dd418a4aa9f3fb1d0614a1a4a064d134111ad045e618eb6a93fbaa4553e4a4f23cc505982279b69b39af8255a3)
(br 159
(pk 7 19 0x4f9585fdb259f2b2a5e9707b6e7df4a9397dae26de1c89ab5b15a7f3ebafe393d224f9cd9867d5c05324a0c5170b70b65648ee4ead2fb18b5f990a99d269d73ca1a31fc32cf31db31e94bac358da55f317662d918ecf9e6226f6367cc89532258a59eebcd19ed3778bd1ca7f5b31252c5111d72ccbd9d83)
(pk 7 19 0x3cc04d2695de68477da9970ebde0c9bd76990970dab1f5e1debaa9764ab2d9533380b73cfe9920d9c36aad7ab56b2c2baf9f0bb9aace4ce31ea3aa2e67afe5106d4d764a35308e2eb80614196901029af2872b9e54ed85cae0ad75944a2fcd541b1805556fb3042ab5b57bac32d553fab596c672669f7313)))
(br 86
(br 158
(pk 6 16 0x31c697d4edefa60eea058795d907f23aa725f31170775c9149c91e2b185b35922e54d6d34cc7ae566494bda5ae1c184364f0bfa2e629bacdfbd)
(br 190
(pk 4 12 0x23809cde8592bdc5d495b0f27)
(br 184
(pk 4 8 0x2fdb0f04d04b88e9f7ad727)
(br 196
(pk 7 19 0x5835d2404b88b1805ed6bb63d7ea6225cc788c36d754be22f12d50b06eaf435750386cbe8c4f3ef705f133f99c7972f49dae1e2925d652aea26a3271cebb31d6d93cf8b2a6bb75beb18e4bbd3593b5c187)
(br 186
(br 173
(pk 4 11 0x2d5a8fc4abb75b243a083079e67375)
(br 175
(pk 7 16 0x4a3b0d814fa1e12d24c799a6a4bf43c58a5e56795dbac38cd1680ac4fa1cbf64a2c0f77652d984e6752b5da52b61e16d8b577ce129783afd767d594973c04461b0381504c5c9997)
(pk 7 18 0xe61c21f26b1c3f4a5735928639eef8b077d297e48cf7da4a97765c592caa47f4a5eb7d43c54ba87311491fe6603f8a6b03ccfe94bd765d596cadd4ea07864050d97133a8b89b87e9d45eedd7650250f3998999713fabb75e30bb91ef630b5f864b9cce504ced70b85b5caab7f03f8dd50b2caeb9d8791)))
(pk 5 14 0x70c336692a0d06733fba96529b933750fb691ed71fe6b))))))
(br 186
(br 94
(br 115
(pk 5 12 0x1898a858be16b0c31676e29f076590d8fe6afb27dd0bb90f)
(br 100
(pk 7 18 0x32a39c52e46c93380abd96659a99d5b1998e73e26052fa3d490aeb2beabb6cb134f8735c958dc4b0c6ace86dc4b61cb8fee2e6261e436671ccb998e29f33db0e3be67010c8b5960535074c6bc95597c1dae1e1d015d99b5c483)
(br 175
(br 176
(pk 4 7 0x2b2abb0155e94b5c74642577f)
(br 184
(pk 4 12 0x2ca066df54ce0f74ac3d04c55eeb)
(br 104
(pk 5 12 0xe59be3cd40a0a417015916832d46a25abc199ffc79adc43d960e7135ab)
(br 88
(pk 6 12 0x209992838ac5c6ac92b0f2f83db659df4f9f6e20ddc4a87dd296e245e199d9c80c3f5f22a35b241e67757ce3)
(pk 7 15 0x129672a0535392e024fbac04cd4b4f630fbba4a82350c801a59abeedf5455c46afb1d0520905f62bf7196fac63d7e194dd92b2eb66985ae6a2c2db7fc554b2b79ceec86eefbac33a973b3977f258dfc3c5926e77d3efb27fdc31969ad66bff8c9959e24c9c5cbbe35be99dff26e82f64e2625576df56318e99bbe67ba564a2fe17587)))))
(br 185
(pk 6 10 0x30acb6c95599ac783b106402b22d8f3907710f03dc44c2ebc436169bec90f0aeed9ac3ab357f)
(br 170
(pk 7 16 0x13a2e6725ae962d482eb5962b665d147bbc79a9cb2e7c3f86458b959cbaf18996d86988194a43701169fcd47f3501eb71544d742e8d4f25082a5b245a05544c54aeee30f)
(pk 7 17 0xad549df4ecefbe80986df3370135ca495c466dd12d0d918b0d0fc644b01857154e41c3c190171119ccc92aa464f7cc464e6f154aca1c3fe6aaac5d01712b541f48160fef312788557fed8c42d1a962595578c77c05521b9c8387b315c1))))))
(br 152
(pk 6 17 0x730bb6464d96ae21b9e479160e0164b7970f3917cc6bdd6058e807e9e592ba0b54aeb1c16851be92f3edcd055e1efe0a85b527839c847ba7164b787abc882ffb8aad757e9)
(br 100
(br 159
(pk 7 14 0x23d520f1125c311c117e2b1ee623b3075cc5f0b22ea11a9b3fc2215c29ffefb18472a99e23e80f1bb563e90d3caecad5656f10628f46a2f3e2ab2a0638bde8bd581b094bf24544552ccc90313615cfb23d9464a2f9b9cfdb)
(br 177
(br 169
(pk 4 8 0x74c42c973c6782a2f1d065b54aeda97)
(br 173
(pk 2 3 0x116acb)
(br 175
(pk 6 15 0x38a3416148b6a98b2d4b9dbbff4fa2ad69db09ef6ba54a494e49179c4472e94abeecfb1ad6494d4b68bdc584fb5f)
(pk 7 17 0x94619ad8475f48d665cb646e2e62df67876949e4e263711d70bdf0d9980614b82dcd52f8351bb8aa169d9108fd41178b7351fb18960ddaab5e38844bee2c708fbc3266a804578b1998b1cd8863fd01a12e25f017535c2dd93b0e6aaf891e8d23bee6e18d531cf9b0a6f308c3f46b86cf542ddf6acbc9))))
(pk 7 14 0xa60230b3de11d08e5c964a4e19c52ecb162ec059b92df435535d92c5b2ebc70c8d4d50911c45ebb7d0156bc2ee6cb5615d7e32bcc23859ec9048bef9926786550b52d973b185e4d7179480a678e858645c4abeec73065545e1d254a56f89cd065339abd984a0c194ecfebb29ab5e739f)))
(br 159
(br 102
(pk 5 10 0xf0b88c36499d9eb259565d4b2a683631d94fb3e2e690c772caad4c99d24a4e483)
(br 115
(pk 5 11 0x7121b392e161e9f65db34dd2cbcc3c85cfbebc25fb4aca5690f36e8bb883)
(br 124
(pk 5 10 0x2a169f3384717fd3ec9ea2158ccefeef99830ac19cd47b2b773ab9)
(br 95
(pk 5 10 0x1e4bf5dab4fbea9db695d19ee27199ba79398967d2933d983)
(br 179
(pk 5 7 0xfa0b0f54baa7cbf2fd76f2525f6e8b830183d3f73)
(br 175
(pk 7 14 0x2dfd5d0c33e2dc1b8cbbc6645b715df7894c37ea611f896dda729ef8a7f50a1d708dc01fa30c9f56ba2efe7bcba9485e66ca9e48b6e26b57764f85b1a9afd76f233c054eee9)
(pk 7 15 0x129c4cdc3536826754f5732307859c97e2dd88eb2afc997138ddbbec933f51d777215c267047b254b9fd2937675c97f1776f9df6ee675f971cca3eed92fe1e28f6364f59fb62b51ec602ab485764cee2cf64dd)))))))
(br 177
(br 169
(pk 6 12 0x310142d45e0c3a1689666e4a3ccd523ad455ccb48ec66b3ad498e6965d577c43157aca477d14c0ae36f83693f967add41192fad57ebb3f8b)
(br 102
(pk 6 15 0x3a22488d265f8f5320927723b862586b63648b4e79a70d434736b256b5e29b3d8ebda5d6e8957ebafa2c5f722cbde6b355323b862349b9c285fa3e9376cbf258da6e83)
(br 163
(br 115
(pk 4 8 0x2e877c479a6c30eeed646e33b252bb669f)
(pk 7 16 0x29a523ebbf6f823cfa95a96df564753c591d010cbebcd51cc3e496fc0201c799fc6ec33ae847a0a14cf1f2615db897e75b06cc22d0c55d41ef97ef2215547e8233c32a9f54cf294db6267ae99d93df6a5be7341252db0a78300a097e08f255be4f41758c202eb0666a52822d9db1907be734fbf872b87da619b0cb79e5869e6ac9efb3))
(br 143
(pk 5 12 0xc65beb2929ceed7e6a12b1cfd06b3c0ddcc95aafe1baf1a86ee20da4bb7f)
(br 173
(pk 2 2 0x455)
(br 124
(pk 5 14 0x33d1f8658d4c96bd6ce62252c450db3cfecd0294d65b60c0edfc440da957016b00e9)
(br 140
(pk 5 9 0x2bd3bfaa59f6c9190aa581432e37643f47ea5aef3cbb3ca961bb883)
(br 105
(pk 6 11 0x33d8c05ef1a8b0cd797e699b1f9778f86ce5ec6d374c66397efb740a226af783237062dddae91afd3b8501b24198573)
(br 185
(pk 5 13 0x66d24750a27e8d0ec3266d56190d99abd895e635222350100dd8ddc55)
(br 175
(pk 7 16 0x2e8b8bf7bce1af1f66b31ce33fe0170dd5917ee2026a4a4340c92b1dfac8f93855fa578a6b66398670aac23c92bdeef91966e8a663b3cf2d5c5ef1157240cb1bde6105b4b5596746a8bcc7b19847dba613cd2c92f63cfb35b3daab9a579c4373526e3ab67d9c61b16c971e6b7185029e5565dd84280d5c78a63beacae37576ae9)
(pk 7 20 0x10f25f46680a7e25b1e74311dc0a25876a90655313158f7987fda99a9fbc8b0d8f6a02cc191b8b2cf6a192a67e33ed92e4b8ddb18660a6df2763fe6bef1845f5d4ec4b1db20b5069377bc2fcfe1bbb06576fd9e1539a25973592b5af1194c8f48c330abcd576e2455)))))))))))
(br 185
(pk 6 15 0x1324a63c1499d7e725795dd88e4372931f9a0c0330a86c071e0a41a0921d117e3c19fcad0495879a0320d9a824898fd53ed96669f)
(br 95
(pk 3 5 0xacbf5d2e46eb)
(br 175
(br 184
(pk 4 8 0x8fd6faca0917c342baa6733)
(br 199
(pk 6 10 0x358d5293c97658a5aa9481f90d32e2f153c929accd976f95a2af218acb9d861b9ea5929733ab)
(br 179
(pk 5 9 0x31e8bcce194a460dadf255fb79f7caf0963daeef9e57e9e5309686edafd8155)
(pk 7 16 0xce4a3cacaea575dd245bc90cafd4af3b11f98e8bc4a9ad99ebf86d50f286e9918d6ecb81f95eb27f5f9aa53bb883677edf2ab65b8fc2b96cbb5b56ca0b54b33a52daef2fe96fb3d1799ef79fd4b5558bf2bcf4a54354c05df3a3398470f3cad4d52989d72d98463c4b2b3554011fb4b76129ae920223cec03df16cac0559f16e2f2b2ecadad0d85))))
(br 179
(pk 5 7 0x1c3665e2597ed92cf3b8243163f6587754b495dd)
(br 191
(pk 2 2 0x2d8b)
(br 199
(pk 6 12 0x6aa92d755223532ed0dae984ce46a62cb894c2c933d4b43f7be76a66aef895dfbf14b4cf4bd9b99d7ef204fe2ddab)
(pk 7 18 0x308b106ccf5333c5ead33c06ccea645f7ec96ac089282495dbe41b161a547d5d8f5401a79ac335558f3ac5b1d94964a16faaac567f20db192e2f0c28bda8ed4867ceceb015d5fbf958bad1fddf0533f5e0c1baf3ed36aa0924325b1beab4173ed2c71846166f5e12c9d849842d12cd6bc58b0cd6be7e3f))))))))))))
(br 126
(br 228
(pk 0 0 0x0)
(br 177
(br 190
(pk 6 14 0x6904b2dab5f459705b9c2819532ecce4be668649b55d92cd6fdc1abdd0ed93c16cce488bef75955a720c710cb85a592d739339f)
(br 202
(pk 6 15 0x91e0c99ad8d317b344b3fad9f4cb592b6cd652e2a0e4f0b7385075575b26ec92e6282e4594f739116b1251ef759446dbed697c73d7)
(pk 7 17 0x389359eb2ac8575765af8abb2e149d0db8f5134896409fc16e63be560c9cc4be267372393f8897c16d68ad1697cd6a5920b27ea834f2cb1ca8f11133240ee4b9391bae943a62f726a080e5c0cc5cb5c4ca8897c062efcc4c5f2365d22a9f6b85869ab98524a54e2f89b97300d2913754e1289b25f9b2da43934f262e4be774309)))
(pk 7 18 0x432f85ffa6b562197ea7a43993414ac82dfe14eae6d8e4deea9daf3e27692db92248f4fb493b32a444de34aa4fb5245acc3f8cbbe3fa6c28678d1f9897dc96556ac52b5280da52992a4ed72f96c627356b92ad7272fcfd8326f2680cd96d97e144baf0689ff33ca1830d75906d22cb8b3e9c4d36664d00dca6d473997ed96e7677)))
(pk 7 19 0xa60d366603309987d97cab314e69fe33acdaeb2d149dd3898861f64713f7d66cee6b1ac26fc38270c770879606a6e435b868fc86eb979a798e6b4cfdc7089aa55863963b9cc6cbc9bb97defc31e07c31dea504bf35b8a538b99c3286a5361afd3b9fab5e2b67fdcac9ba3dea68dbf13d21cddf33524eec70f)))))))))
(br 84
(br 102
(br 100
(pk 7 12 0x488f48f5dce52cd366e2510c9768b2f8988c1daaa3898e242473b0f28e37c9b35da5f52f0d64a0ff89b999c7607ca2a9b130e2292fefffd715e95e10d8e48f428c03cc676739e26027986d11d6b23d7b95091bd8d)
(br 85
(pk 6 14 0x133b9ad76bd4439a885113e5e7372d79ca8ef48c0efb8af5ca947f90fa9fcbb8f6e899387)
(br 175
(pk 7 13 0x15ebabb9de47f4548d1a6727aedc4543ceb5d91bdee21dc77a229af0f93bc3a9f7a31464d175e9348d7c2b46537a4d0ee472d5d977359345629af0ecbc12565676621d42f7d8cd2c7da578ac76ea8bd7f)
(br 126
(pk 5 9 0x16da9ae380fb5f94d9ac7154911de84a10ea7)
(br 186
(br 190
(pk 6 11 0x3add4e4ea9ed4683cc63a8d6d4c9b4d4a5a7158ee9ce25bde9f890f9137f54be28a7c6b6312d77b41e27894d87c898b)
(pk 7 15 0xe97c8da774ac335f9e739ce9cd52799c15e5f9ebb71da26db59bd2d42a3472f46b89c57667f7b8a77a8f421dc7ea279abde452e727bdf4b5c71ab9d1499c72b1b9c249f74e5396ad2bbda0948796d0d5d72b06d46bc0e15eecbc2f436ea5769d54c551737f18f12d4b0ff89d787f69af09e8a73ccee3b8b1f55276bf25f0a4a5ea3bb48987d1))
(pk 6 12 0x26d764e675d33735b96aec9a3ffdb36bafe6ff89945d64dd77af0db1b5e31384e54d3475a98a216ff5e778a4ef))))))
(br 186
(br 94
(br 100
(br 181
(pk 4 10 0x5f3385a1991ad971d2f950739ab)
(pk 7 18 0x1df3fb9ce41ef798a66bc1d179327db8612725939566a7f11733be7299663fa96ef91a340532720c39ab7e424b20c8ccdc383bce2aaead5eef9a8d73e44efded296f7a2f23168d48cce720b01b45e0fc43c70d5e673967cdfb1145ef7d1c720ee3a655e19f9c370e9af7f6b30e59c0fd62b8ee31a5c623107a39ef73e595ee7566a3b))
(br 115
(pk 7 14 0x39cb945a20774ad0313cb51c513f93ce4d4e9ce26eb1564b876a39aaa289c93b4dcfe6ab15678657818b93c59ce067f593690a8e72065c38793cdc565abd740fcda517f17c5c2d3c2e86d5ed41d073981ff3b90f)
(br 105
(pk 7 13 0x938e9e591677bbe3bb4b0c1c3cb2e5e563a5d0bf861df71c9fb4c6e9a95d7932cf905b0dbf68bdef0150da64e886d0fec85e0781f98b8e9e6d3152c0831cee3a86d7a895e0cae779775abf695ea243351a9580abc2f73)
(br 95
(pk 6 15 0x39cd5c5c72f89ec63a6742563683cd5d775c771412b2f8f9250c5f49ea5814ceac7504f207a3b8e468e99abdc302a0b8ed4b98c9e8203f57cc9a8e83)
(pk 7 21 0xe9434ce18f07b22b0b5474642665977b8bceb0cdaa399dce9e19b1e25745eaf31ecfceb0c3d1af7863f9d3b3cbdf66961b4582b9c1c38a661d19e4ce58a0541a39ce050fef9df1593f6b9c3b586a3a0f171c036a1a26550fdceaf52d1c34699d473cb8f38187f09a97)))))
(br 100
(br 82
(pk 7 15 0xe74c9cf3e4c70bbcf014cd78154723169f38e94bf29f21264a2e3e7c99aa267d5d85cae79c72a5795cf2ed9fa23a4728f47ee3b19628eaa19c3fd7712cd48fe9f4ae6976397602e3989567b49d99c77c8c4d3b392a5c0f3c0b07fc4542c4d966a138a48d8e1e6789846e3c97b97b869d84f3ce3b3c4e2fcf919f470341adae3b2d987)
(br 159
(pk 7 14 0x1ff32b80d822e777a9f0c0418a56fa45069f1305b422bb5dea7c3012d862ba99d320d3e279f211809f4943c0c53e2aed9572d29d1d3e27ef1193ec792db138bc2e6d83402daa6164736cb05e99c52301a3b3)
(br 177
(pk 7 15 0x6a544ca6ac03362b4dd48e22e2dd42e0d3e1de46a92e0216eaac5112bb8aa0bb5658893f789451e26e278aa91970bf06b2cd5cdd40d3e2a55e5d5c5e129beda3fdf416ef95b6bef0c3aa75e5bec7b6a99a82c84091b98aa7cacce47d5994c018354d9b9aaa38a2c557cef1a88eaf26c7)
(br 171
(pk 7 14 0x1be42a3808a3aa7790f0d523999a6ad62e4c6581929cbe81108b8980dabc3e4df0097777a9845ce9d9c8bbbec6a7c3276a39cc0c444b2bcace65ccb352653233bd50d4cf62a1b51ca962cef879f37ec1966f80b1d7fd28e30d23d979a51ea277b1c02b19728e02aa982eef01355363e185c8d6c055b3)
(pk 7 18 0xb8a2cb35af51c0df5147e25b5ea8022a8bc96cb21af564677856bcc723fc8ef11c6fabf8602a8e46533bc8c05c77e55d10a6e73ae3bf21d35cd70d573631c755f59855c31bee3d79ce7cfa3318abb1dea64652d53328ab1debb6791b50491e58313)))))
(br 88
(pk 6 15 0x77fc29484f7154b7f01b683a768c659abdee4510a4c74fc2e2367e5f7842d9f068b666da452e3598b6b9ab08a5c49c721facb35583052f7144b1d966fdd874c75d81)
(br 104
(br 86
(pk 5 10 0x145b40a29ed1152cb97c053b406ba8c316d50b05039893e8e5f31dc5)
(br 159
(pk 5 10 0x296970375389cdef034fe34048a401b86cbe16e7a5a44717226efb1b4c51d9e9)
(pk 7 15 0x3698ac378414a3d78887154bdd55e6d5636ab08a0af20cdf36b3d4dce25ad8c4a6cf0a5e105751d8d14d1ae2e54767b9d64ff0473d915fb4a2a5bfbaa340402b8a94adabcb0d5e94879100a1f4de103f6e702acf85b445d68ea8052222865713e92e28e2bbe4fe74366f95e2cbc09df67c68afc7a8e4f12d64fe0503f08b2bcaf0331c3b4a4df395f)))
(br 140
(pk 4 9 0x1505ea1b74cf37d1a07464f17)
(br 105
(pk 7 15 0x841c053210aea780517579d4fc07be56e19aed13cc728693d61bbeba4167fc4937cef510ce826fd2ce182f31e7fc22d25c30152cef1441d75b486e28163c5ba6f9de26dac7369de6de19779)
(br 95
(pk 6 13 0x2bc56465c2b2e1cbe2f8ac8c2d52cb87974041e5f4f0bb994b064f9583df92fb531c0638a8d21dd1331c8286c45e152d1a5dc329817921)
(br 122
(pk 2 2 0x2ae7)
(br 75
(pk 7 16 0xeb6a790fdceb14a5b4b586f783826f9eb176a083f7cbbc238a4dd8866fce0703f7ce2d2d2e8cddc824a73c44bbc219b9f683ccf0791786bd1a1899b9cbd2c1e988a50fc6193cbbc28d790398a64efed265df464c8246197785e51a4366797d0dced1a79a633786960c087691a0a96a8fdfb2a622ef)
(pk 7 14 0xbaa2c7b1dc3171c5531757b50b247bb965d6e2e77145a7c753ca646371e48c741b9e4ef236a990290fd96fc8194ce294424f22c4c8c2674853f69321cb2e777cf227b9ddf561a9ad0dd32306234271d293573d794c4437030fe1))))))))))
(br 202
(pk 7 19 0xb6de12d2a5a147915bd9e26a4790cd68786a5ad2199c9deded21a6479a30a24e5354b43fa803cacc216dff6da968ee4ad22612e607d6d0bb673498a6ad239c287a8e725f31134d638ad3b1121465711c33fa42942523cb6ef6f692e2102c490b081)
(br 160
(pk 6 13 0x6926e2987b1c66e5422ee0f31cee21855b072e1b7a96f0a9f3ba8a61c06e8e835f9929295d8ef78543)
(br 194
(pk 7 15 0xe4cd0ac79e4669a8d25ea3dd3ed2314ccf20c04ef85996cdf9ce44acc9c422f90d86720ee1939134938308d9010f31005646f469369843423b0e53452b2efba87b98731666a6f72b03251309273151)
(br 115
(pk 6 14 0x39b2d08843deda19ac1c0c87774521e09a131dd53ee424261d0b2fa1661321108db4ae78936dd53e862169754f84a4c5e7)
(pk 7 14 0x3587097e41e43021247f877b93f9c8bdeefa426dabb79e6d8036869e34214d0393b8ea63edb09679ac29f59b7801790e825f13bbe1e62e418b7cee39e404c555dce840eadb66612de032f89b919819aa98240dcac87b98cc9cbe27092fb98f74d27ea357e53e8291e5f5372c7)))))))
(br 102
(br 100
(br 190
(pk 7 12 0x57bd2bff239c695eb243231615ec2f4f73e0b5308c5a886fa77f906578590ca84b37dc4c10d1bde34ef3584a6c57857429dff46184bd0fff3d57bda19ea73b3bc3b7a637b7b8580f949277abf42e3470930f)
(br 83
(pk 7 16 0x394612553544debdc1d12d563137300fbaa1a38d359de42129b0d6ea4ac75ef45971d5ef4cfcbb4427a0c24aa6ab2caded791aa69b578949d092533f2b98784e1f8d4d8718f1ebbd61a490e1392aa820e1eaf7b)
(br 177
(pk 7 15 0x136fa7a33c9f3b58627fb99ea8cf7527a772c6833d4e76e1186e53554aded783e66a9b3ce6bcef232105330b3d5af9da34af59e53bdd5e8d5ec673bd65c48c84f53c1832a6234f73)
(br 186
(pk 7 16 0x53091854b235306036798461b8ea623d79e1534a547186e74c99c3265919e418b133eac854cd9b8313cf530e72d3d87c91894b86c799ea86e9939af332b073dbafdda3fb9d641c94ed39e5)
(pk 7 16 0x73b6946c54ece77167c6849ed361c5778d33b373e2984bf7312951c1952d5701ae57e4aced445f9c255eee1ca4cf3ff59ad0ac6fe4ffd474b3b0e9567e6a644ae19c2c648f5371d3b972edaf0c78593d7a8904ce992aa965af9139772ae7b4cf5f98438f8a2da4f3ddc5b55e625136abcbefca78339bdfd)))))
(br 190
(br 85
(pk 5 11 0xa39dda575bb935449dbd14379c5d7b649afe72f7)
(br 175
(pk 6 12 0x8495d9ac771beb35ff4992abb7a3d0f85918784531b5e03fdc9decef2697c9f7a46e45d6926bbc52d090fbd37c9c51308eefa4f5e27ac8da69a5ad6af72d0f97b3b7f)
(br 185
(pk 6 11 0xbaf233d176f48616fa1e0eaa7e44b0df0edcefce686b4d945e8b0f2bc9aeb23091c71daa7793ed7f39)
(br 95
(pk 5 9 0x2298daf1de4ef6229355307d7a683a62e38b2fda792fbd23)
(br 105
(pk 7 19 0x77f3896c63a1dee116073b8bff9350a1e4efcb6aaf6151f1b44d3f6bb81e77af3bc8508c3db41f2eb5d8ec771c2ef549defe8a27b4f8f6ef0f8243e6f8d6a3cbaf158360f6bacd1d236b4daedc5b2aa4e726dc5125d7d28898b4f8747c3c77837d3b5166877a14d42f35449e5e78afa9910aa8fb4ed2ebed7bd)
(pk 6 11 0x1f2695e1f4cb88996b57a36ebd077711acdfaf2ed650af48a7f3233bcddd1ae237c06a6fd03e7e5ef1d7aabdc2c3bbdd742fe823aefdd10f))))))
(br 85
(br 159
(pk 7 16 0x56fcbfb421f55c7ac3132b7b693eb4bf2429c1f1dda49cfee349a9b7d1963ebaeb7d7bd4bf713be67716791aeb4bebd7f6275f91a8cba1f3999deb91df59fa0ee3debf934bb67986b3dfdec19cee2cf7d595d8b285421f7b47)
(pk 7 16 0x1f51c9a729344d5db775dcd6530b729dca7fdafd447f28e37dcaa974feade8a2eb52d4c32efdb97a8b94ef9c2bb4e4d2aeb13a3f3d029575bffd23393ff72fb8315157a7f593973))
(br 175
(br 95
(pk 7 17 0x189377e43ab154df9959e439de6b1899cd40aba56d2199cc9634ac38bf0e5d0535fc9343a58aeb1d6787369afe5efe8743a790ea9d8a25534eddf315dfbce6661dea09c407e4a7bfa7aeb5f1294e5f3bd4c38ab35531d4e27ddfa07070b4c69e698df33b3c9f74ef7a1e152395d1fb3d784acb5953b2fe523bd7aeb487838bb0772c69a977ef7bf7)
(br 105
(pk 7 13 0x9a709ec275d0f937be4f0fffd10576eb59faf7ca7fb04aeb175e7b0f694a64ea1bcd2795e7b4e1f33c555fb455755e1e71d7e1ba783bd9d8cf09fbfebbb6bdd60af6946ca640ece0b5753cba54f39ef49a6f8f49407cd7bd24a92f64924fa49a525b44742ef)
(pk 7 20 0xb28776b26b48bb8c69e2b45953a55f3ce565dd98c6e0c9533bdd759e1f5e31e67af5de908d7bcce1ecfaf6966e88163a0bcf05ddd7b483d44252a586e6bb6bc1ff2715907a68f14fef95765d1ff38e5d94eee56f901f57b29c375aec1e94c3f42ef8d5e568d4cbe9c5507763d6525eb36a15a3a576fa1c190efbdb4ad743cd8d5cf2787a0bd)))
(br 185
(br 95
(pk 5 11 0x3da71304ddef48c3b05ff1d88e83d39e9353f5e5f)
(br 105
(br 177
(pk 7 17 0x3be70b544c9c324abf1ec9abf43077aa1f7b0c7a7f9a1f56bc2c1dca2a3c7bcd541c8db4ce4a050b699bfa04ae37eecc2eaef106d903f39a8ec77899f6bb6d0ffd0a9bf5e3bdf66de8261dbd4f)
(pk 7 15 0x849f21277e5ed36bf359c308f1e677b2b130df18dd6e733d78ec1da4ef129af26a14ef699bda5789a5dca8ee4a569bda0ff92bcaceaaf02ed51fa165512b23547b0edf5618df4f9195870df3abbdf44f68626fd7bd))
(pk 6 16 0x3b91b573bde8fb1a9d3ed227165d6e255a235a5153abf71d535ff484423a121f7bb41d8e7251d8d26a1a6c2bd39dc4b59495a7e9ce4a121f7a0b4f0f)))
(br 170
(br 186
(pk 6 12 0x132f3591a6aaaec8473896798cfb21946b9ceaa1e09e0c93c0d70cec0f132e92b89edddbe7b467aa57f4e5596dbb37dfc709a4e3b854ee92aedc97c1d319d99e4f0ed76626f8b)
(br 105
(pk 7 15 0x2a677f95d8eec627b19ecd47672867e6e62b1ea93a53974ed10567fb5f8ee5fae95da7f61f26e3c3d619658f5d8ee2bfec5d47e175acd54952ca7e4f72a5da6f8e5ee55f8eec787b180fba54e5d2c7b561e89cee3bdeb0c278ed291cabf452be6479bfb4ccbc3855cd4fdcabf75878fed5271be82167751)
(br 95
(pk 7 17 0xd6525c54b417599c27f149ae357e72fe5377b14bb63c70ce9b3d92a7ea7ee3a4efee76678ea7fc327ea64f58a9bb41bf7ee24d2fc87ef0fed3bbf354fce13db8c15da340a621ed6249abde675f84b737dcee1e5f)
(pk 7 14 0x1dd2c76faee6963338cd9ebbb7c35b1fb8eae950bfccee1ad4b27b2e3a34e3f2f0c7be35d85bf2377e1a51ff19eb26f89bf286e72f8dbf2c535386cf4efdca9288d0ddc7df3577442df3cd8daf8667b9c321bf61a36fca5b68e9563412797fefd11ef82052a20e30bd1acb3b86bf72b5d2fe6cc6bbd16d411dcd0f))))
(br 186
(pk 7 14 0x1f9e71d16546bbc6fdd9573bdbb8ebcddbb98529d6bbcb11b6b30e63c5659387629593f1a3768a83b693c3c1f955ac9e1fa427a37699e564f0f0e83c1d9fd03db4b14acfe4f7bdce4df18dad6697d9437455f2d3e63ccb557215a58551f0cde70f3089)
(pk 7 16 0x428ee4a26fca097be927049287a4877735832e3832e70f8ea7fee34430935a684b7efec9d840e3fc85ca4efed1a1350db41e3b35fe536177368447823c4730aae77aec92006945f143e6d373bedaba662a1f1a278ee92692fd))))))))
(br 202
(br 190
(pk 5 10 0xb86f392ffd1a5ac4965a4b9e8784d1cc445bdf9ccce43bf0ab204b84ed)
(br 185
(br 171
(pk 5 10 0x6f7afedff85bbf7a4a8bc2eccb67728fd69)
(pk 7 17 0x1f9173588effd8dc20e771d8dbed9297fe8fe32ac22d110a14ac8e7a63cbe57f5ec3f3d5f9a10836afea98992a28d67b2facba4cddf48ad2a6cc9ff693dba8b9167c115eda5ac5df4cc1770bebd05dc22e573357f48bf928b11fc75641de6f1dbde4745e4f13def312a6f854842cde9bc435546fce10985a45cf4cdf43b93f35944d5f9acf64bcfb5f0f))
(br 141
(pk 4 5 0x4ada96afc197380de9)
(br 177
(pk 7 16 0x1e9e50a42a3c5ff7fe0256f86de5c7397c56d9ed945c8b84c79ebdc7b6c198de21a1637d667fd0bc34a708ee5fe8a9583804e12eb2e90b64a2c1ca4aca87aa29f5a48a691517fb1496c848ac2177fe6122996d94ac5484bf7d2f0a7d72825fd1)
(pk 7 17 0x13ecb2a0dee12f178b2790126b850ed8e17a134ab848a00b85ea0e8870dbd4d64f24d0ff35acac2e122fe5f4b6032f3bcba092cfbf3532a4dd221c6695b262ca2cbf945ee13fc70bd0c27fa14f54941d10bfd2de9136627c8ad3657d217b16dbcb6d2e4248400d9bcef70d28eff47d85d209a1528ef64bed)))))
(br 190
(br 171
(br 184
(pk 5 11 0x1abfa69e85ddefcd1a72ea1a5e9a8d39017927)
(pk 7 18 0x23405206148d790efe73787c20b2d1bede70bac6a72290f80d0fe4e7204ffffc0fc92543e54d3477a9bd0738d3d8580cd42d4ce5347dee778b80b58a72220bdef6d354c54949aa6ef3df38a216ea82a64d3dd6ac854e5354d64049c5d9847014be64a727b7bba872ebbbc68fff98043ee39cba9fcdf5905dbc039e17e70f89afee18505dcb8570fb7aca9b2defd))
(br 177
(pk 7 15 0x8d268b80aa40f9ec022e8dcddc2cb437ac973ff46bddec2a9a8d7bba8b80c297ce5ac0fa8f7ba29c27b16dc2cb438556b174300b37009bcf62d469e5d4429bdc2c2f4129d50d351aa8b9144d6bd215b6156f3902a600aa16f437a379d65330dce5340c8a1c28dcf0ec7565f997c4d22f626a348d0167924e8aa723e26a987f4fd)
(pk 6 13 0x1de74fb42b1a98b89c127b27636f5139059e934a9eccc5419cfe45139c3ea3fe49a67a226f7)))
(br 185
(br 194
(br 177
(pk 7 12 0x884245642cff61965d4e4df2703e2c9c4de77517e37c2f07c9c76444ee40efbcdf4699b7a504432be4e62fba209dbd64f26f8f26f1d967f346bfba60186ebe3bd1afccf21dbbeea2c9c738b9f4f)
(pk 7 16 0x54b1ed227116301592503433f282b6b2f422e7253dfd2a58f3d0b8bc3ab6d24e01a7cf69488b21971e1532fe3d12d0ea7c5a82e45f2927b4afb17754a6504048e1780d5ff112528d11d653bfb13a659693dbe9598c08f299113edf504e74fa65fc2f53d11ec427b7dcb0d685f68e7a791d83b28efc82f0ed3a989b1))
(br 196
(pk 7 14 0xb8155c076517c9dec391cbecba0a92170391ecaf442ea5f1329792939e89cf44d844fa50c333db1a08707a43715f9913f8bba8785f44a207593d1317497a0fe47a5dc2c9d6f6fd)
(br 177
(br 95
(pk 6 12 0xb9088a49f412f8b5966fdf8e20cdf1a2d8703f4d0943be87c9dec0feee6b7d0df5866f3ff284bd33)
(pk 7 19 0x88b9e80a52195977cde4a4ef3cbbe00cbe2c85df4a44d05d5eafd3c154a4179175434d0137ca61d097af8983baa141907c8bf377c2f3be6f1d9384508aa7cbfa20b131bd7d3c5ec3088d34d0a0bd517132729b11b8422f0a37c37ce73a86134442c9c3e745fe8169e4df7a42864f24d1d8ae89ce794f7f0e72202ea1777cefa7a9d862fa98ddeb3))
(br 189
(pk 6 12 0x71da83be7549edbcad5274f819a44f0b3ff4ad2a63e72ba9089bd026fb69688ae4a8bdd7e99ed)
(br 183
(pk 7 15 0xde175b26ec2f4947a43e507552e72768db1317fa3971c44fe4d1d9ec549d0eeca1728ec24328ed6cdc2e176b21f285ffb0b95fa3d5b722a3b624f388fee2e7428ec9e721bed)
(br 201
(pk 6 13 0x3ccb7f34cc0d54f8984ed33ea6fa7a2eeccc7831fcdef67da90e07fbe25ab20fdb0744dc8ba9fc7cc6227fe743da149226f7b5313176b)
(br 171
(pk 7 14 0x1d4293571269fc08937d154a18743a822bb19fc47e89781b8843e1206b79fd4b4479ce50c372bfb3d6ee86d226ec5f33887c042ffa0dc3a14d8ab30a209a86ef5996f934f4fcd1a77c4b514a978f6df3326fd00d3171d3222e705e82264dea61f89df4c98b8ee237f38522701a37b1407272517fa13fdb9)
(br 159
(br 195
(pk 6 13 0x1f6db49592842f486ffdf49e922a4bb89ab7d6985411395bd9f55a82cc7f75272b11179f186bd99b34befb)
(br 200
(pk 7 13 0xd1fdb3945de90cf6411edef41012b3a7297136b0b8d7ff999847d2ead3d8e837d87780bd2ee6169209bdef0cb4bd9990c4d28d295d4745e7c191161ae235b777f66142263b)
(pk 7 18 0x28f413a97e856f3ca994dc2c29ff0b85c3b6fe5137a15a0cbdca853d7ff8d4d3f6cd620daca5134314ccd3d067ddb1327138574a5b53272513016f5597c0ebe625b1a67f418acd0ae1172a34f202758ce2de1131e7c846c361ae23b7b3be0bdbb9ec946ee847677e9baa693e250333fa13a7f777d433de9)))
(pk 5 13 0x3941b19f6fa3d8d442b7bc207628cb4ccd64b4e1612c30ed33ca37a928fccfeaa269f)))))))))
(br 195
(br 177
(pk 7 20 0x16d64450cd683596573b045d4df52fde17e76726b618f743790b90849e465cecf36dbcf70cb8855eca19433bcfedcb6cb9e54e342d87d149aaa42da1aaaf75122569a06e6a4fc2fb989c90a087cbef6172143e2209ada1909aa6aa567b0ec17f2d96dbc5be73355ee044f9399fb8bef7228a1ee4aa90b78ef227f2b27009717cc5c83)
(br 183
(pk 7 18 0x73b18197c2be2c37def09c48a44265b51d4c8eaf9906c422d0eea4e71105771c4d9f256e5178af84be17f784def2a3b9d80cac56075a21819ee2f229c73bc4ea6922a7a27b95ca387cf34f8e8ae8bccdef27c7f998e87ea5f63eca3ba8995d6aa45ca9c7f45b4f90d71c665ca9ef06778e721accbc3b71d8cbf52270a82739bcfe129f393bc4a4f5912caaa54c1b1)
(br 196
(pk 6 15 0x79754a5fb8934eb477b9fdf73e73a141633e98d5bfd9e9e4f652474f5ee3d93486479f68b613ce19535951d88a61c9a7a79634106115f)
(br 171
(br 186
(pk 5 10 0x753c8e76a727917eccce47f975639ce5bcf24742f28244c5d9b8acd51f90ca27fe9)
(pk 7 14 0x67cbaa9c684de47902378441cac8534e5bf13c149fc0897884921b490b184996cdc8f384a2b25b199626864362a290c43b9c4ed8069d1a262e129bb93d96d1a7b1ede47b1327468b80bbd989cf6124226414f909ec246f4ee4d222f7e70df39cf71b852ceb4cf2ae571c1f2b569edee0c59432e2a242ae3f5177173e90e9ab9c9a7b7f132185))
(br 159
(br 143
(pk 3 5 0x17e4e453d71)
(br 199
(pk 7 13 0xa3a138aaf7b656065efa2e2645c60f958bab48a62c626f5a4251f51c5cb73b07fbadb7bbecb6252e6b859f094df3e42f60f85a193ec39e2f78512bde92228adef0a7d9ec997bb3ed8aa64945aa4d94c6e2f44ccf896d683)
(br 105
(pk 7 14 0x449425e02e7172c37273ab2fa93d84d5b05e9f227879ce4f73b2d9ecf4320331172b13ada49ef3dee5f67395a7c27d3ff7e94b81899ff8f4b818e7df530a0f48bdf14ac9ec9ce5ce3b)
(br 186
(pk 6 11 0x17fd8cd68a7083ef3d4239ec8a54b2c5d5a7b22d248879adab6920c30b7afce5ca569ede4222e665f3dd1c9f4565bec85133de9)
(br 209
(pk 6 16 0xae4e8bd6c1697c4b4321d89916a4c5ee7b972479ac593fedbde7c8fc2d13f7ca5b296517fc169e5ff93bdcff10c84d6fa4e96b4ad2fbdd98669fad037b)
(br 88
(pk 6 15 0xbbef50f77941a0df4adb00c86de300ed95d231f50ed141db197e3216a93967380c86a561ab4bef7662fd8cb8198c0c9a6f0fb9229d44ac686251d450cbe7c6f7b13)
(br 220
(pk 6 13 0x1693ab48bded9145c6f10917bcbef76602562722bebdc7f6622e6b434a2287df59ab4183ee190ac9e5ca7b832b7b)
(pk 7 13 0x695b33dc5ce3e06394f3d5f99bd98ef71c32791701a397c336f3bd7e379dee55f9e561f50178dfbf678372633333ce5c4a8641f8463c7df4213fdf547b65366f72fdf5ef5a262e443367ac9bc8bd82527223e02564515a4b6e7c9f212737bdd9ef73b))))))))
(pk 5 13 0x6904a146fa3b4aa06724ac6265c8a2751))))))
(br 200
(br 183
(pk 7 21 0x38e783330ec01f5a63290e99094f824f5a6a405ad21cc50cf52be9985b690e86c25d044f84971cf17998783b0ea97c3c225aa4565998ea0e793d8c25ec7a11548a4c33de5ca6f01437d32c89c7bf3d8f8a998eae5533fc0ff4c245b62af65f0f89ab)
(br 189
(pk 4 13 0x65ee1987d57bdee9f228256067f1331)
(br 186
(pk 7 23 0x26ff56c12d4bd8c9bbeb8a5c0408e8bc0dd5f4e57d19561da3fb66b3d88a0b2c1706cc4a6b759f0e46b945405ce6282562cb88656d5169ab2c2a0e5d9fd0afe9acc5053e7b09725f0f670fd2dfe51f4bb3093967c88786fa14f28d3926414f89889bc6223e10781e4a26664683a14188a97937423585b067f889adf43a98489a283bd883973d89e9)
(br 177
(br 175
(pk 6 13 0x3587ccf27a987c7b43359290b794c3e6b752218c9b0a22aab505fc7537df809702d353c98db65a0b9)
(pk 7 15 0x35a10bbadbe57d1ac484927911ddd0d5772e92aec21ceaa19adf4ac25ee0be1dce3e723b90848a89bdda5f6d914d0763a55ee3fb37f2afda427f54cbc68f73dd0d52b2113c74f26f0770e941ffa159f6b22f61fda1909ac3bdcadf409ce66b6c7b4bdcf61f3dc1d0e0fa7dee875ff04b5a9be9145))
(br 83
(pk 4 8 0x1ca5dd23c44c7a1013d95)
(br 175
(pk 7 16 0x659e8fd2485a86fa5602d4366efa576ea4492ea2ff53e5b112a7f1772e9250f49a4be77047309e6d9edf6b4249c63bbcbf33590b1efa8a632dfd6617f942cae8d0bc059f6c5fe9ac8415db752ffdd21f2d8bb34a13e759e19b6fcc2d10a1fb6668acdd249ac432e0b550cc7fc9797c2e3a030ba62f)
(pk 7 17 0x41131fda0d0b4c2ffcbb4cf9ffb491ae53973c925b6ee5f188ad62ee2218d47fecf3caffda67cd6959616c3fca95ee17c63a0fe58be557113fc4766017cf8ea19997755f487f98e7cd63af70245c7be81d9f65a1be99bd85d9e1f3dab15a2ef79f17c970ee3b3e54ff7d10cd6fa947d2e224ba4eb965b0f9f6cc1f032f2f99f2e838c4acb35915f4cdee2f)))))))
(br 196
(br 177
(pk 6 14 0x3a8b8713310b0321d9de451a10a69e9375fa37af3842b6cb3d8731130ba0a700d7d3d351f45acb7f7d4cb069b9e5c80ca5b5bf9872f5fda3405f9ad97e4d22f5665f)
(br 189
(pk 0 0 0x0)
(br 183
(pk 5 13 0x10a7c9d8c382711df7fb3d59bf2fe34ef012e3fb27536d3572823a5f3c8f508583)
(pk 7 17 0x17eb22284a7093753592e864d9f212b2f3bdf9914f24d065f13fe7fa09142e754ff9c31ad3f49acc3c8eb3dc99bd9ce42721cff6b37e398d1f59bb8e8dbf3c8ff385fdf5269ec4e4a4225a3fd041cf27b07b4b617c6267b54a7c0626669f6241aea797d3ab53912f3ed7a1ec3859887b0c5170e1626f4b6b2627a27ebce72ac9e49a7ba397e2f))))
(br 183
(br 92
(pk 5 9 0x5959de7b19acac5f67b199e1c51728251458313)
(br 178
(pk 4 6 0x6354adca3a2f93cf4a83)
(br 175
(pk 6 12 0x1c59e227f35072348d5fb7b94f49a3e4683e6f9dea1a2680f8445fce14cf27bc2784ff0aac22be1883848b4ad049c3f5a31350ef0e834c2e5f4f15e7b9)
(br 140
(pk 6 11 0xfafedbba179dc7351cb8e8d0b9fd9e0f8b07f968707c1f1694999cb1e1f7e108707a681cabe8df5b213082e61bf46b7bd31a2f335498f6592b18761e9f2b45)
(pk 7 16 0x6f2d928960725533bc4b09729c1995a92a3cffb66b48f0139a2ccdb41cade8f528ade13939ce6fd1bfd96d37e519aa93fc9491e421e6b0aca85999fea3c162495eb098ca9840f23768ccaa57bf455b4acc2a6bf1b4993a1e9)))))
(br 189
(pk 7 14 0x10d6c22e3bf8fbe84ff48599f495c5e8b62c0b7fe4a863e0b4f9586597cef702f3c9d043e3a4b5a32c779fe9f5e884f5987a8e1fde1117512a0a9a71f2b7b9ee4ea5b32f83)
(br 201
(br 171
(pk 6 13 0x6793ddfbf631d269ec2d87658583dbc3a8a5fc25d418475b030380e93898c2c19ec4c7c2ee94f6061221809ef4d6c298c9ee3817839707b31295ad3f47f98cefe943e7)
(br 186
(pk 7 18 0xe5309772153ffdf51e4a19e851f4517384f2c61d17fbd4cc2cb6546f113fcf83693d898c6de0307631deac1ff341d5b1f38e5b28d5fc2b4beaa494b89b13e984b0f94bf7285a0e443bd6d52b2500fd07137f1bd1ad2d46f5f96fe917a866862fd5354ac2da48a1f65830f)
(br 177
(pk 6 18 0xac28ebfbf311430ffcf616a512c7ba92765a184816798f939ac164e83df07c9e293da2ad85cf7f41fe14f64e1f451ad23d24a18badd681df49c5d9f52dbea08863e0c1f5f)
(br 178
(pk 2 2 0x5f33)
(br 152
(pk 0 0 0x0)
(br 184
(pk 5 14 0x27457d633596cb8194c9722628fb2ca81ac5274307ccc9c5c88bf248ad272f3b41)
(pk 7 16 0xa3efd64049a0fa993bff0b50c7ff7e4d158105a2effd4d47437dcd0be560d14c795a925dc5c56bff3955afffacfa1be9ad284a8a1bdffbedb22e6ab4be838c16fab2e7f81f957d19ea65dc860cac7c078f114ffc8afa076d0718ac3e94f0bf14468e5fa96582e94eafa03f75ad6592db129d41a2b3)))))))
(br 177
(br 92
(pk 6 10 0x34aa125607c48bddc455bfedee6b1eda4823e256f7b8898cdeea62257569cdde8ab59c83)
(br 175
(pk 7 15 0x4a2539f7ee50f9df4a4d54b104ef269befcdd7de7177d291bb3dbc949a85f0bc6e2ffbdee1922153df2a4d0fa0c2a523793505defe7d0f92b2eb46f7f6228d754e0e86e6247086db2d049c4eef0bc1befccef0e3a827f31f7b9)
(br 140
(pk 7 14 0x42120b87dff9bd0d2ad9964e7b1eda5ee4e2f8ffa072b41469edc8e48425341f3d9084928df6eb411ed93598cf3ec94adeecdcde249cad2104939cdbed607f77269bc163aad37bdc968d61f0c92f7d23d0c65db253d99fd45032be922c285d574dc448412973dfd22b7bd)
(pk 7 19 0x8acbf9c55f937e55304afdbc6f1ca1d83bf7889bd092194a3d13cd690762211f7864df53ce3780b305a6f3dc33ce66575a1bc424bfbd778b64a6b58f73df8ccfedf0afcc5b66f7718d12a52a97d215b3d18f432133e354d7e779e871e86ecf97bd8b9))))
(br 152
(pk 6 14 0x42b185614729769993908165dcd6a385a6d51e9baca1794daef05a6fbd1c2d2739ab8e19e58d53)
(br 186
(br 151
(pk 2 3 0xbf5911)
(br 115
(pk 5 13 0x22addf9befad2709de2e793d8186ab2720679e515fa0bcb1caa8ee94fed)
(br 95
(pk 5 10 0x14b8e1d5b457d46a96b495a34eee6b79060acd40d35f2ba8c74be9997)
(br 105
(pk 6 10 0x790ebdee73bc39b41c02dbdf738a90ad8493b2c8ca0d2761916d2d850990e16db37c72c2babbcb837e1b1d0f93c041f631598db4f8b8706f9286e94c367799e0be158f683)
(br 85
(pk 6 12 0x55f4853573ab58e3f51cb8efaa58d58a8ad0aa3b79e43b97d4bf3bee2cf42b78b830bb3413d87)
(br 75
(pk 7 14 0x4f26b5352d590b94dc21c52ec584332cb9c4aaddaa92df0371d0a1ccd591fab42552e7168b39bd1cbf28a9072fa40ecb2b35848f3d5146f152ad310756338342d2e7b690ffd)
(pk 7 11 0x13b8571c9f66ecb1d2b0ee71a719aa09593de40ae1c708b63fe3856c0dbf65c86c1cef1de1b81a0c030e128a3a8f2560c3fbc06e62b0d477bdc54697e511a5ca951caa7d4c394c3752d8b36f)))))))
(br 171
(br 109
(pk 5 10 0x1c2ffd1a4ed219ab0ae6a2b59e9fa3fd523513e94321)
(pk 7 13 0x1d54ac94c71fb2c2a259aa19590d48fef62de690896c64e270b65fd060195b67fe91e7281d480bdcb0bf52875542dee2ff49613a5d2052723a1fcb31bdc84f663062e7fe945bea2ef7fa173dbdc274e6e3c1fe5c477fefa2478965be92e3da44ad2fccf2cb43213d824f7ef5a038e93c8f215b63197ee54749fe928841ccdd237c7f84aa4bb3))
(br 178
(pk 4 7 0xf3437d1d67998ad66436f)
(br 184
(pk 7 13 0x39052b0c2acb17fc4767f54d7e6779ce10c0cacb877caa622e1086b63e566b7d2d87fa195971c998fa6b1877e190a5c418e7586e2fcd472b2e1df284b0695935cafcdfe140a8f83f625b60f774366e6b7941)
(br 194
(pk 6 13 0xa3c2d5241f8ff0ed960fe301fa0d637fe95f412d68fa7f1e661caca742beba9298d98635b1f43753335bc9583)
(br 191
(pk 3 5 0x2bbf33b61f)
(br 199
(pk 6 15 0x7c04530ae0c1c286b53e6151e2d00dffd47437d2b1e4ad34b679a7c5d23c3e9491e1f2da196c3ff41f3ff17214307febfe3)
(br 197
(pk 6 14 0x530b41a7c05ff9477506116970ef943a7570b943b5351c8effd0df4ac05c3fcbfdb777d432135a5129ac4a91e6bffdf5f996d5e318edbea4790b3)
(pk 7 15 0x5c06bff0aeddcc24e6b0be5b308b4185df198b30bab3cc9bf4062e571f9081f21bf01269597a0934e55259e61270627cb80dac934468ea67900dffd0cb60f8889c5a797fe6b437d4a2ae4d01b66b48f1389dcb597a7cf2824ca0adf3fac9340dca85f9a1bee333ad)))))))))))))))))))))))))))))))))
(vacT 142)))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

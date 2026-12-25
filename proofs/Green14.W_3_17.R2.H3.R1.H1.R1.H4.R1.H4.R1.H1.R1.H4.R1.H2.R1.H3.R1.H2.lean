import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1.H2.R1.H3.R1.H2`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2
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

private def cellTable : Nat := 0x40027e00130749d180037c000ae00034739cd39ee640033600048729c9396e44002a4e3b8c741c580030400264e1b850003880025c000ee001f86f9bd37ede1c06ee000b86e9b98004bc0037a000826d9b5800161b46ccdbb646e1b1382d81c46be0016b000bd35ad640032e000686a9a98004e1a869e0010e699a5356d24001c20015d000b0342d0400190cfb3c6899d346ce1ae66e000d3000168001999865e000090002532aca4000a4c9b2500106322c819663e00179000318007f40001e0001e6298980089400024c3b0c621858007cc003bcc1b0461181316c018c5fe000405f97d31abe18e5ee001345e979800184003460019c5d9752eeba1785ccccae50009b8002fc00120b7adc5c16d2e2b6400236001830002a2d2b4400108b3acc5a96580045c00278b1ac45916180048400174afabd0003980078400406001f6569598007b95855e00005000fd2aaaa15654e00033001142a2a84003fe0002a5394d29ea615252cada94571498001f94851e000a0519452baa240015e0018f000408007d4003a09fa7c5013d2829e1424eca1a74581392d69c19a4de00123000d0800661344ce001584c93126a98400186000db000da8003292c4ae001844a9298001b12849c96a4c4b92525e924001360018a489218005192047e0019f000068000a11c46e001da46919800854000bc8ba2c4611523a8a4003a889a250001c8006ac00386001f04390d21e8611042c88a1500067212844002fa00172419058006190440c83a0447901246804001560014d000e280064c001247d9f43f0f91fa7c0fe3de0018d000d4800278f43cc7a9e43d8f18006240011e001c9000261da760ee3ac779d5000781d2740f039e0022d001021ca72400420719c50000a8006c8e037c709bd000681ba6e4000b86d9b500037800764000786b9ad000e61aa6a0d834c6c9a5000ad800398d033c6899d0006b8006940013200190328c9800298c831c6598c330c519a620e630c7f9844d8c18005a40032a000c62f8bd17e5e4001d2000b3000b21725c0ba2dc5d96d0009d8005c40009e001ca2c8b18002a0b02bc5995d0005815a5640008a001e5000e980078c000445394d000f314a524003d600218288a11465040002e0001a2789d8007189c26c4f9342a0991524c0aa25c5592d0008812a4a0b424e00163000751224809223c5a91d000898001e4000a2001cf00021800884004384390d0001f10a4208820c44904228818005f8801fc458fc2307d80046400116001421e8790f63c07c1de001ad0005a0ea3a4001f0398e50006a8001ec000b60006a1b86d0de360701ac388d50005b8003c86819c348cc1d86511a3240030200156188618005d06017e000ef000b38006bc003d200047000120b22c40006e001d7000050aa2a05614c2b8a4168510b6284001442789c1704d0ba2605e12e00177000a0092244002902388d0007180022400380218850003e082200440fc2287c1283d8005bc00062001dd000108008040005c1b86c0e0350721a03a0cc1d865000438005b0300bc1885d0005e05a1640023e001b9000dd8006982809c1484d0003204a1202a08e0015e08821056104001ee001540781d8001d400032001ed000df80007400076001b70011502a0a40004e00006048110260801603c0b81c0600d0320601a02c0d815000d8012044001180380c0700503e0203c00c3180430001

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, true)] (rootF 4) :=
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
(up (br 84
(br 102
(br 92
(pk 5 11 0x12dc70ffdd0d2eca4d96bd8e4254e7288f0d169caa7f3)
(br 144
(br 90
(pk 3 5 0x23c716ea8627)
(br 158
(pk 4 11 0x3ef5912aef35be423cd1b6ded4e8665)
(br 166
(pk 6 14 0x12ea70792fb91f7b3ba5c1e094375decd1069cfbfc878c551f7b6b0a00695ee0b17892bcd056a3e5f0f920033c7dd5a3f6426879af59d2e95798d)
(pk 7 16 0x328496f7b0f624378371a92f66503be2f49700c08d4306f8387c94781e9501a1551a5c5ee75747c3702f7d364f65ebdd9b5e4bbaa4868ea1a1e658ad0ac342e240a52a779a4ba86995bc02a1dceeede87d2eb178223c37ef91e537a95af6493defada3f340dc8f2069a03eb854adbc6965b7d5decbed78b))))
(br 80
(br 158
(pk 7 12 0x1683f9e922d4db5e25678bdcf6dbe14ae6b19dfd9ecfe5b3c344d617380e6e4a4d8875bf69b024b6784f4bef0d53ada6daf2a6dfb1dc486922d021ccf4d8b4e795032562d0db6a7f3)
(br 166
(br 202
(br 119
(pk 4 7 0x32a34a873466f4afc9534941e348777e9)
(pk 7 20 0x3e5dc869e922567a1c38575973d4e4bb1a1a485bda6c1e24d72b62fbfd15335cf11f92bddb03455ec7fdea7158fd1f03d374e1ff7c99a7b5b4b828f6ead305d97f2a72b3ad7793cd15a9e9b056039e1fcd798687ff98c87a9754de6168743490789e1e56869717ffaf82a0b43a682a99ff255ff5cb43cd727a1fb03dffdd5407f75b4b82abef6ae81b9))
(pk 7 21 0x56ae7f1a33d642434779eb2f60f0d7277013a3af101934e13c37f92ab5101e1bfc848b455094dce77f07b916c9cdf406129ba10b0a9a5a6ca47a51d0602435f84b09e91fad86a1a6e148bd2c4b53aa6aca9a9ee243aa62f7ff9a6c3d3f9215c19cbdadd914e0445bef48fa7284fceed1b617bc92a9c090f2a7714dc04a6ee52ab543db0950a84c9553f35f))
(pk 7 14 0x81e98736652d78e54e73c066da78240ca780c9f4e4b18b25e998b6bd3ecb565b7993cb3026fc1255c5e66fc978b4e73dcfb2198b7d9f6316de6e57a12ef58b025cb5f362da9c0b16bd3167d9ef62fc292ef1612e43c5962fc289f8a41ba1f4897eef4b31bc1900ede2c2f86e2e3e4abb8690e4cf84a4b7bb60d0781286fd5f495381df)))
(br 166
(br 104
(br 177
(pk 5 12 0x136923826124b7c642abf4062a1d27b80b7aaaa77df66197)
(pk 7 18 0xaff86bd6fb9318880bd8b4126dc8b5bf3ae873fc6b82d64380ad1618a57dfa50c9eae150d3cca3a1d1f4bdef51e5fe4f59612fbfe283f0d75019ea774aaadf7bd9ddee6ecc5761599755494f2aab94a1f713e642a8697ea43688b53c69a8bcd2b506aa79596e7420d2dcf2df85525a28f926abefff30f2e7e94313daf1a81b5b9))
(br 153
(pk 7 16 0x28e996ff112a55ff3a2f8a0a4ba5400d5d1f8a1602a5ef7fc6984518567fc81e340f1782ff89758c9501b678ad7641a8a0ab23f23eebf459dfe8f8b3b0c505210914bede807bf9ae7fb0bf0ff92cf9df34bb912b142a65860fdd21a42ea1e2d17a9e49d62f5181eb2657279a5e54f3ff0c8ae15852564cb53)
(br 69
(pk 6 12 0x4b29fdabaa8eab8868080d650e28365c1a7592a73fb9d2fe628ea700e1c2d06a7bbc527bcc32e74ddb)
(br 181
(br 97
(pk 5 14 0x7c7d8bc064b7724ac258e75de2a8c15e73cd11a0d5a336777b17a282d9)
(pk 7 17 0x3fdf43d7b39dfef689294d8921e3d73b0bdac8680d4e798bdec9e2d44a194806a70d4dd4c16bf17135e2d614b51ac68950d4e4921f0d17a9dde4a1ebba5c294e2f73bb8682f99645e86770d0182c5e93e8bcfee72901b8aaa85e7b17d9a2445a9bd26bd90be5c9f90c120185f36f35565))
(br 97
(pk 7 17 0x23e20fc45e1ed5cf33c3e6dce6555259841bf68f7557055d1f9b8a0b55ddded33e1e5ac73cb88b42f587d8fabbd80b092e4ae775bce752e0069766dd33eb885e2a4a342bbbc94343961ee48f9fbadefe98b2b0d058bde6c89ef6f22bde997ebe4e532dce19)
(pk 7 19 0x9b3cfac9b4579b5ba4292c7059b75c5dc3d36f39213584555c3d54ac9becca2f05e871ecf3284a7b610b53825cd6ec3c4d7fae21eb19fb4d1f329342cfea79b06fc1e8f82d4f36976b09b92b36e05a6e487b0a1cca9777595c7ac6530995eef52e166f54e1eb57755a6bcca9773ce2f5553603147a971a03))))))
(br 158
(br 90
(pk 7 15 0x93faf11478945e252e533fd67b2580c58e4a61446436dfae20d77097257783a556fc075312de6b619317167a189e2d58f4c08147afe4ad31ed49b7cc77a8a3f08d5b3d0c7b59832c195e2533d2e8a2d43028f1df3c5fc9)
(br 83
(pk 6 14 0xe48a3564b6c36a4b4906bedfa2931acdb2597bb9dd94e08fd715b9e57087eab291f82d9edf9a2ff69708f9e920a28f4f1a651681)
(pk 7 20 0x1553c4b79fb47c1fa6fb8433ccbe62d1965dee54b545144191f56590d8ded85dc9eeec22bb2e4ee9fa62891fc132934b43d9b1de786a6c9d2dab6d8ca435bee2d4dbcd2eab4e395399564197dab86a4a1a5dcda85facc5a510b74daf369ee79fc77a64828f42051b2ef6cef4e929e35e5265614353b4fdd99652ebb1681)))
(br 96
(br 190
(pk 6 13 0xb61416f3b526a1048f79054a7a45e9277a28db32d80600d4e5215b339219cafb9c3cca15c2869941a655da481392d816b8687cd0beb34129cbe0902fe74a697cffc1)
(br 186
(pk 5 12 0x48796d3641882479be9b73f8c121e53b12956132cb81ea73c6569bae32a6fb8be7ff7c1)
(br 58
(pk 5 13 0x14536b885328243c75cbe31837219d786ef205932da8a734136718cf20dc68064df749)
(br 67
(pk 6 12 0x4ab9c09f535edde6526ccb842f78ecb03c064507806655f048cbb8bf44a1435240bc89777345e42a9d249789)
(pk 7 15 0xe90f73a6de96d3725a9d24ca0400c3d3736e26ed80678c07ed759957f08b36cf196cf19ffca69976093c632de8069cca7054beb21ae90f329e3f2fd1e42f6104a4b078961292a7026503cf1a49957ecdbc2fada750e1496a749c482b2fab94e5f521496b6053604a9c035b4d87fb)))))
(br 176
(br 186
(pk 5 8 0x17c2a0bea3671fa0d7dac2fba7cac5d70be72b5bc618bf2db0acd)
(br 198
(pk 6 13 0x6db7797c14f65faa2f8c37bf4a259144960a86ee1e3dbec495642aa64b7775b1a48117aef9b432fb28e58370f1e502650bce57b07de95fb4de532e2db39897d797bcf)
(pk 7 14 0x1b3ded72c9043d348f99506d377aac1cdaea03ec6970192e5778c1e159a0100cf734519520d86d458e78292d161c2b78fb8141e1a298041e0dad4e5853728ac957735f7a5f612c6871cb6a29f8922c283494e682fc4aca1d63db1419b7e51dcf1ccb5a3a0e574cb43b0bcddc2f43b0bcc659720fdfbcbb1805c1265c18069ce29dc5f3677bb986d82c3c37)))
(br 190
(pk 7 15 0x264fe6bcca9e24ad3706c881948d32a18b2820ca6e72a1994bf035018a2d9dadcaf4f963bcf4ad1441e5b5725b5b913f4d76bd7927a1a4b769b5507955360fef279caf18d7a586fb607a3e8ab67f05a7ae379ca654d816b1bda6cf1d700ac6eb6a2208bf35e929b4fb3dba7346526d64ca527f73ce2f)
(br 186
(br 198
(pk 1 1 0x51)
(br 100
(pk 6 12 0x1345173f953989ef6e9147ca9ccfae74e67f4e3ef94a4319030fca5ce9ced9d28f8328a030b778091ff957ce5)
(pk 7 19 0x375f18ac3565365b454ba18269c6fef4f063f62dbc8fd65bb833630e5a3e7f186e9ce6e4d0d2aa9decdfca877a6dc5f8c6092286e97018fe8faba785985550dedd54e929ebe5394aba68b2ebaa97dad3de3e0853a03d36fc10be7a6b015060a1fd0650c17b28f95af11e2319fce565)))
(br 196
(br 26
(pk 7 11 0x4d3c60dcbd4dd3632a79e7844a8132ab4d8ad3d360dcffdca74d230568f7a5f3ffbf2fd1e57dbd3f8c8609e33f985dc03495662813292aee9b59178814d9fccb0c101f329fd31fbb330bbab90fbd947104fe0478c2e9280698c1a654f574dbb86fc1)
(pk 6 12 0x29837bd028c275efe5101df6f6cef8daf3a4e521a4acd997601859c6acdb020579ada6c395364c735ce79bd2f9e359f630a4f99a29bee970a2870106e861b140a9bf7c1))
(pk 6 14 0xf01b6ef3c603f82ee6551931a5d640c94e65e968a46507f43cc94379a9ccb662fad9e3bd0d)))))))))))
(br 104
(pk 0 0 0x0)
(br 158
(br 112
(br 81
(pk 6 15 0x8301b654caf47dceff7bd9cdaa7494ad84fee75b27d0ce3791082db4063f8e36c5a3ce4fe71fd691f7e28f80d7)
(br 156
(pk 7 14 0x26babcd6ae70887fdeb8cffb8797771c3001b8d27cabd21af5f2f349c5b5a2a654d4735d7b8108ad468ac6b5e6b8a77d816929ca11079573a8c8fbdb9ce6f668928169b9cacd6e2c9a8f914b1d50a65ddec46d88f11f4398c8d9c84342b323798df272af1e26b41adfa46e3c496b2f1679a251ad4951ba3e099aae1fa3e877171adc5)
(br 198
(pk 6 14 0xc58a888fca4feea8f98b80e46dc8841a639c78be51e62dcfd0123496e523f96e5171b97c8d238fe85ca429be51ef223c05a6bd3f8bd0171c3ff)
(br 176
(pk 7 16 0x1aa3eab41b38c69290e594e63bd724d3e60ce438f8d9ca58d26b472e31ac0f7278b4de542011cb145f2e387f49af92a671f71bd465b9adb480ff52d0d7a213bb9605e4f91cb7cfd0e6551cde47333f1089f447babff8357f887e0c6b5c6dcb0a634af5cf39f25baf45bc78aad35a036c982f9795fee7027e8e471fd1adb8c3039a4a349ad37f701891914cf95bc5)
(br 91
(pk 6 13 0x2d1481f4dc5138cfe09236e40907b1cc6b58b72e3fa1ad58fb888b7fc2cf8fcd6b8c12e79cb7)
(br 180
(pk 6 12 0xf4bb7106e3642d46a7ec44bca28f513b9bf0d46c53ea2847af971e9822e318b7b9a7f11cf462cfe6b578b8d01d2c779a58b1eb8e1b95b)
(pk 7 16 0x18b15236a3278a5501d569ada56c71b17de046dda06f6e334de8d23fe72e23d1c6c5a58d6993fb5ab6860edd8b5771de87a4f88444469686b74dbbc871deb16a4c58497add9fc456e29431688ff86b416da96b6ae2d8fd5dcf72a6718e303681967c2d6c8c3d5b6daef243ff12ce56cd6fbf9)))))))
(pk 6 12 0x163393030480ca85bb8ef11077a09ff163147e462cb70134b9f03397f1fc822e349047d01793492572fe0185ee2963d))
(pk 7 20 0x613dbfc44490d79111fffc3c1a4dc885fe7906d5e4f99405f21e447358be524f123de5299e5fca0c8dcf13047cf77bda1b9611300db9478db2573e1e71bc8bce7c5a26bd6b49f2109011d3bb1e436eeaf0be6b5b3a3c797f8cd6e938d461b216571cff8b))))
(br 102
(br 80
(br 144
(br 90
(pk 3 4 0x62275b05)
(br 175
(pk 7 18 0x73bbae83cad9aacabbeb7c7e4d5973dcc34c7ae640c9b4e848618aba5c8694672631eef0ad290d90d9539c346b4d0a92ddd658f103a71da113c5934bb6fbba9c9c0d42f60d0cc7a12adf82721954b590b)
(br 158
(pk 5 9 0x98682834550c4b1343ee3bd6d0c03ee00c54157d2633cd)
(br 105
(pk 7 13 0x79814c76f92de6840af6860f5d4979c4a8e62163cc40a4b378bded48852f5c6f4b92d5c54564ec425768b1654d0dd9a37f5b62b3da8c7e92ae975d9aea62d6c768656ea844b43492ed4d66e72a012cbdde81e85be2603)
(br 196
(pk 4 7 0x24deaeac97ab2e3683b98558b)
(br 190
(pk 6 13 0x39c3cf6b2058662b7a5937bcd4e6228e73d9055646dcc5f0500a6f0f3b74d9290bb290f15df431301b40ca5d6ea1)
(br 166
(pk 6 12 0x219a1496ea44b247647c699b725a49354663bcdce00d24638f51f3100e6b9e250f152dba42a3dba3e2f92e5c5ef616e7b2754b868168f8292dce1b642b53)
(pk 7 15 0xfa37e482948ec4d0efb7a1db9d463db204c37150edce1b645f5774869664e87898062a0665f9d064b2034bb7bce250ec81868818a814962963f9cbb6f8e6050d12c36c8550382a1be7533a8ed35ce3a77c0a975d874ad9b66f8e71e97eb36f9e6318ab1ec4521a9823b2f80b778f6be31accedd2c7d9066262fa9dbc818a831a9d8f9bd7a1))))))))
(br 166
(br 174
(br 94
(pk 6 14 0x111dbecca0dfe5f27d19fefa7f91224de3e6781f37b9ae7fa6695224e52fa61bc16faffaea373d92cf70ec3bfa1dda382fe56a666b7dd31460f8bd51376f7f)
(br 152
(pk 6 19 0x1db764b59434d8bf26c76b36a5aa6f70b807e780d532dd9ac5bf61aabb7a0ddc9768e7e39e8657b2536a5b2fd377cb9)
(br 153
(pk 5 12 0x3a8af6af9721a05ff4a86757879e3fdac1ba1ec9ecc743a5c1f465921dfec59ccfd3)
(br 72
(pk 7 12 0x2d8f4565a2f15a0df5fe29ab7a1e6a63d17d29ed323f7502935f7b3d4fff55cfe6972a8ba9d9e51ffc3fd6e0e79afb54ad7014ddbdb4ba6d24c70154ba9ac8b7f95317bfebf9f7)
(br 155
(br 60
(pk 6 10 0x275dd0382a552531c7b528ecf40bdd57cc0b7d3dadfa6f4a723fb62dbba4a1eb99ea59b)
(pk 7 19 0x1f2de1b3a00e1c9731ddc2a9c0b0d05397b40e032f6895f6780a1cc7019ede52a0d47ec652b251afee1141ddb61eddf5fe875d9e0a7fa1ce7e54e55ee3db83233be8fe4f98b2e7cd8b2ab4d45f88b358effcdeeefa5e2ba17f337c94b90f0b2ad4ef70eff7707a547b0dc89079c83e9b08bf359175a9ed6929b3ba5))
(br 159
(pk 6 12 0xa6aac85eb475a94ae7993e8d4ec26d5311198fd4f55322d53355dda3e6d653a6d2e0a11290f9a08a9f9)
(br 163
(pk 7 19 0xba0a0599594dd4d7114a99779e1a0b2a4ce88f6aa9928e0ab2defaee7b0d5332a2f0d68ce872959e0226676ebddcfe63939ea8bdf4321ca55cec595319fb867f69b0786a9018357565dd4b460bf597b09476e71ceab327b17a7d1da38096782acaab9ed46f31746d1f9147ed5fb16ef688d5f419c039e920b2a5d24bd90fbacc86ad105f387)
(pk 6 13 0x6f7383dec79a4f473783ded37dc0bedf82508cea4a1de63c80d4a0faecf09d07b9d4af29a4ad77a8c6bedd469b16f2a325687f711f9))))))))
(br 153
(br 196
(pk 5 10 0x6f02b165687aef7372b86fae52ac160165273f2b39feef5fe97)
(br 189
(pk 7 15 0x2a212ce1602fd5a86259d6a129baf6c9e6628f8a82fca3988a6d42537a5720afc8fe2d86612cf0abce1c04b20a5952cdd3ce9753f8e4133e5325c17e42f663a3bab915fccc7877cc9)
(pk 7 15 0x670645242fa627b3f909f1a9a8e5acee49251e542e571682ff855be7e516a556c161c5291332c16ab443d7f90ce5db84da87c9fdf4257be54dc9352b31c19625b0d778fe7e8f85946952b0250ccc783c3bfec94e9e0a00cc4c7188cc01a4aba560b7a47e8c8782174825f2a25923d24aff078f4060a2498e1a01fd44a0421198079b7f314f5dd1ea62d15)))
(br 69
(br 83
(pk 5 11 0x4b5d47c499f0e1a63a5d4e9b02ddd36f65622ffcfee7f300cfdb2c5af69bb1)
(pk 7 16 0xabba6de64ddc4966202aa1517b7c935ceff43be424f9bd26e0a5979aa6874bd2d193d86a5d48b4f6e4973bd55d7b68b12a62d4b9ff796417754d5d12d714bbc83474d8a377bdd992847c5ecce43b027ab57b3c5d370d75fa5e9ed66df82531d375d774d86bc83753012d92c965c80bc8644b0bf3db))
(br 83
(br 119
(pk 5 9 0x23e0b42419cbf8e4ff6a777bf9092ae2e9fae75d0f3115)
(br 109
(pk 6 11 0x92a3836b5738fb549f5cb5f69bd4c72090d3cbfd4e92e70c9242a2591f75f34d9e6777)
(br 105
(pk 5 9 0x13c5ead5c97179d9a6e03744b112cff668b9d5ae35316be667)
(br 161
(pk 5 14 0x1cf9a74194390e7a3cae4b3a1e48929e1f35fe05f39258e4925b13bc7eff2b4d1a2d)
(br 192
(pk 5 11 0x77a935903138a51f13cd43bcc57bdff0bc7eff0d3ffbc4e161e5254d13defb)
(pk 7 15 0x1ce0f5982de61a3fd6ed42747d5433955de2709727782c679a8706bbd07fff40b77bfd662f3c0d9a8773aaa79549eaa16877ffd0225b7627295e29ba795578aea79ed7403ea47eff5d07cf94ecc378b42ce554ad069a8f872e7fffd1fe569b3d6c9affb317bd21cf6a75d4dd88fb25743d4726e835e8ea9a1bf5585eb7bce7fbd3))))))
(br 202
(br 72
(pk 5 13 0x3e5f4133eda9c2a63a5e69f2974da9d27bbfca74f5b2d)
(pk 7 16 0x134169e2f79481bbcaabc56417a99e3cd385e00e09538b5370aaaf7ca61d877e5396863fc66e8f243921d375bf21d8e51494f35c9f1f4d13dd6ba5d37ded86f46e3f7715effa27beacaabb8deeaaa3bae06859741669ca9b766179ca1cb25d874db67fa6aed3815f5d427d447603cc70aba31d25e5374e87dc206271fdb29d7455dca377d90bf9))
(br 192
(pk 7 12 0x3fc92a731f87a5ef73c4494a7339313f8a8ff4d92974d9fe135f4260ce43c569c738485e9615a589fbed8f74a624b2943d361790e7d570b4a6246ebb3c1e9bb7dc153f88ddca1edd90f8c28a0c1e9cc06f3983c26d95c5407a6edf714a8c2aee447f28edd90b)
(br 97
(pk 7 12 0x155ce054f0bb9c2c094ddca9c4d2b4cb9e9b808b7f5d1f0d27850b53fd2ad4f14a6337554f72159bc1e9e17ea0d37dc9b822d8e9ba8eba3ee47d1783b096a6f8d752a8c63c7c2ec9f434146f4d310d75567f3927a9ef)
(pk 7 13 0xf2e77f85e7973c4a7f2251f889341a9144a874493507297fd8fd27964da95e6f6fc6e45a4f4dd49256a9b03d5c546f18cdfb8de94c135407bdb466ba4eed686748ecd675316f2061d85a6bfdddd1e4fda7))))))))
(br 190
(br 170
(br 153
(pk 6 17 0x35e3fa5c1941c0b7131f5ecbcd0d244d4e69a4bcc4c15bc2a1bc1a08c876dd9fdcb1e87be1e0dc92cf)
(br 202
(pk 6 13 0xc7881cdd3c4c0d25b778f4d0a8bb29ba982a72d80637ba85576ccee526fc7aa8bb63d7668789ef837)
(br 96
(pk 7 15 0x1351f3cd99c80cddd743ecce4063fba4da52290a277902aafd768f9fce44f37bd4e3d92cfe37534c1eddabe935a686f0f7b5b055d3db4dbbb3b4aa2f69cc310782a73067686babbaed6b5cff8f13)
(pk 7 19 0x1b44cfeb236e984ee47366ba26f22eaec40d8c8f415f1378a89e684cfe6d358bb9ef20aa789cd1371d9cabb394a627742cd31af25a183d37dc4565aa955368f107c92b94dd4fa71a6795d2ece894c31e9872bb3aaa283829dbaaab07a7f4a7335a68020a629b1326e26962ec079fa7b44f5dbc53726f9a968e1b13576fc63aba4df83689ae3afaeff8f))))
(pk 7 16 0x723d4c8733d0c4c5fd19fc7653b6a371ca0c8876ef9a31dfd34c723b018573d360adbde0eee5720de78bf4d828ee9c3ecf6105265f4bb8f1736de4ee7789a9c0b35df37cbb052d02a222d0ad1f6fef720b6f8e58b554dfef6c398dde15a0b6fa3e03019a396fa3e02037026bc29f99e2d79bd))
(br 90
(br 170
(pk 7 15 0x15e69e43586d71fb6e3cfe0732496c7acd7a67b2fe966fa319a95171b4dafedd9123fa4bf71e08b83bdd8d03f96d67829b1a071b55dbbc79cce73c54c7a175d8e598d65aea6ea3aa8bf62446ed39b4d77caef2b2cb5d2b4e677e9de82483365cf3389b4c5fc0e0fd252fa735ddd958be04a8f89e6f7a072a97ec45412533d977140e05fb15ec9649ee197a9cc2aef7)
(pk 7 18 0x15e7de988cc86265ebda0717e0fdbf539ddd1c36e231044df8bd03c94ba18986d8c06b9dc8b412ad67db1def67f40efa5d89b917e03eaa9e2d63c344c07d551f7e30f626e41f55dd93dfc4183eaa9ff5883daae3cdf8b6789de8478b940e2d5acfb7250b57d726eef678544c2837e2d9e1524acb0d17e81c56f61572262d621912c5a67))
(br 170
(br 100
(br 174
(pk 7 16 0x5f6ebd1e504aec0b4f77fa3f338a45f3686f5e1e5844fdae7f7bb22f7e803b795ca5e54e64401f7df0de3afdae97d3fd97755df62003ebc7bbb2dfb9d4e5652bc488a4bbee6f4fba11772ed54a53dc8ef5c44a428ebb7dda37cda5)
(br 83
(pk 6 12 0xb31ea6ddc7f729cc18ee971df137f4069c41db4a5be62318c5369e021216055d5553c63032baa33e5015f26a5315ab94855dd076ddf4b837bd)
(br 153
(pk 6 10 0xebf69574622918cfe3725e92e093d823287667231c19625d0cce5bf7c615955b30637240cb36f1cb0903834f0b)
(pk 7 18 0xde9e9aa360ad58c1467738c4676f93c1668a9fc3382b9c31ab290a3094c70d5d9bcacfe536cdf4f054127f27d190639bf69cfa9e05151f8ce523cc33093e8c6536c9f4e0494b90b2a854ac1b95db4da56f2f28c75d9a0ded8adbe9f4e2cde54deaf1))))
(br 64
(pk 7 13 0xc5f539889ca7808023bc06cfd2fcb2e5369f6c9b01615d055b2d8bdf7b97a026252a79f8f125360a5f9af4f091cb4d75b44d7a150163d3d7c9e4bbbae8984ef69c4ffa7226be67)
(br 94
(br 153
(pk 6 10 0x1a66a20d43b3df09e129bd98581f2c60dc4f7d09b313c2617b528553dc8dfb2dec956f9852bb6c607ce4ff8f1756775613d)
(br 83
(pk 6 10 0x4f39271552f634d8ef688f15d9f5cae9bbcc4c54badf139d53e9c25a7f49bfb5a38f564f5d2ef79fdbe274daafb)
(br 69
(pk 5 11 0x55185372062dbbcff7df664dc9b8dfb5eeedec6d11ed3ec6d13faae3dbe0aaf14f6fdd)
(br 139
(pk 6 11 0x9e3b6f9fc9c4c26aa137973b1ead744f1eb7c4fe98f9b5d1f1d2a335fd3caea1ba881cd15)
(pk 7 16 0x551e61a86f6f716f955bef73a7b31c7a7f9a528ed36a9ac9deb936aa5c53a563f9fd90d4fefb66eda6a6a3d7b34e7be9be3bdd24575aebd34a59e9bda394f7f107f4619e4b37d860e066255c53a30cf6fedb181aeac3069db658d6d3b3768ab0d337f3dec52adbee9ab3e9fcf4ef375f1e5b7b4f0add)))))
(br 70
(br 174
(pk 7 15 0x1e40fa0cf3494f227d4f6f1f537f7dc5db776694ef7b06aca79ee540358f680a5f8ef5d8369bde2a41a9ebe4f7d2fd7d31f4fbb4beaf4a0062ff6abad1c9ebfa7072c637e2fc17e19f339db5d61c0309619688342ceab1d2dad1b2c96115b5559f62da953435bbb2ca6c6055b7384567686baabdf158bdbb15ab976a5ee59f9a7dd)
(br 139
(pk 5 9 0x1af9e976fd28dfa525c9248639a09cac2ada7f743)
(br 83
(pk 4 8 0x7706ae9657173474c6974fb64b)
(pk 7 15 0x1e6563f13a5feaf1739e69574b2bbbe275beb1d2b4434153c244c82437f63138df273f5d29ef176271bff43189c1bdeaeb9d5974a55d9b92d3cecb37d593f89d3cba0caa92d645e9f7becb35d052b2fcc25259465a55dceded8f6cf335e4adb18353c285f83e434947d3e1c1602a0e257994b71296755c0a1a7f79c1caaa53b4fb35f))))
(br 152
(pk 3 5 0x2d4a467519fb7)
(br 96
(pk 6 10 0xcd6cef1fab82ec8876f610cc55dca75958d2a09b883b7942aaa26335c5635f16bd2eeeb8f)
(br 202
(br 196
(pk 7 12 0x2cc5db354f797d2ca7be92fb71e0a96dbc81a7becd3caa706e9e2550f3cde05c2ef8f29ab515382a78694af9e558da616dc79e4a7a45dba5750db5aca529554f9becee0aa501f9e3b97ec79b)
(pk 7 16 0x7d0bb378fcdaab6d4e6d79566a70ae63fb4aba4f35eae52ed47c9e8f82a9c962b341535e5b19ddf66f209a2df455456d2a79032ce1658cac4dedb7081df96946ec8929a54fb3875f1af5d9cc4e278ee879e67b2dddb923207c3729a92a9a2e44965fd1393c52fdae6df76413d38fca559f6564f9beeab8f))
(br 48
(pk 6 13 0x5d1ded9e6b72ae716fe9e6e20acd26898449ddc2a8f95cef787628caec3d9afa9c56e49ada5f3d9cb8da73ae578f)
(br 153
(pk 6 13 0x1b671e5b5d4940ccecf0481bacde5392b8553bd50c4eadb082feed00bfbb5f2d0652459c9af4c72fa83224ec359b568ff4a5a617399f8fa5)
(br 174
(br 155
(pk 6 10 0x7d7949fa61a7f4a679d24ae9d9f636d28c4d69679f74e0e75294d69a72d3f7dc9ea59b0d692b68fb63067cbf6ebb)
(pk 7 17 0xbd3a6ad3daf02ef302fd2ac4f3ce94dee4d2b1fa0e274df5e6f16377e91ffd0b379cf49174d898a22fcac4fa64f69bafb34a2b1ea6e73278d39e9b4da56b05eb55d297cc9b0e1e6942ebb3b3c1782c38998e973af4f9db24732789e9a694b7ed))
(br 62
(pk 6 12 0x96067f4f2e74d5c6d9de15539dea7dd6b6787003b766d139b42b07054e4a5bc17bc392913aa51e9cdaa7563ce7aca9cafdce9f4b62e02db794394795a5)
(pk 7 12 0x5f1ae94edd976136b6574ff4bbf2d28aa9ae8e6143d8d364efb3c87e6db8a7453344f6e940ad29c82ab8a761ceae9ee1cd2bcb9c5292d362a8fcda709559a25ef0bdce5279b1a6c1e8be789a6d866d2939a9536ef41c4ee4b3742c63))))))))))))
(br 158
(br 83
(pk 7 13 0xb4c7de8344faf290da33cd5eca43963d84a6f5af1309b1c64fa4498f7d3e434d69b722dae1ce3d66fbecc786fdf5ecfee45aaa199e17e9717bd89aa8b408e404c4676f8b420adb193151c9edc05be33f7)
(br 97
(br 105
(pk 6 10 0x4f3fb7c619e2bcf3b3da580fdc461e362f9a9ba500a762e9a7917de8f99e9b27c4a0da0717b9)
(pk 7 17 0x7adde3d532251eb8dcd4381680e874dbd0f52506cc5c83226ba38336fc17067355a8362dae1ca5835bba98320ddf05b3d88f225ad6df825a5aa18faa35ed3c08365cc281c5a1416fd2b8f51958c36a87af3d9b74b819c6e871ed54dd2872cf2ab3cbb73f4df00d54b978058ecfa59f1b9b3d374a4f294c66b7dc91))
(br 69
(pk 7 17 0xb536a70cedf3915552a8982aa68687e8e1685ae42d0ca1e7828e179ec2969b391373c4ef402efb4a962d4dcfd331c6709d39fae74d06d2cc7ef5385a174d85f61b70aa86e3cfea79702a6d714d2b9d8252b1894a9b3127c15ef1e317f31e4a4f6f93fd81294c7cf313f33566dd2edf04aeaf333f7)
(br 202
(pk 6 13 0x2c78f69a9c347b26daf01101cb539b7c04244f1ea7aa157705a393f1834190bacf356eec6ef8f0e457c7a9fafc85c5b3a63d78c3cf)
(br 70
(pk 5 9 0x3082a7d8f1e2fc124f53b9631e0a7fa7169be07c5b634f83)
(br 139
(pk 6 13 0x1e4c6abb8a5aaeede63df6789272f69b4ea1e7a190fbfc9dc3347c7ed37ca5dfcb57713a12b9c2e43bdbaa69b9e86570ad64f3b)
(pk 7 14 0x13648986939b9156b9188193173ec0a66fc928696fc5c19f30f512ced7295561e78aa9eae3d4319ae2218b64a4989415b43674a5972a99c1927c3a8e1f67339aa39c2e96863d0539f62a82b919c2616afb63319d21f3e53339af3e9416d519e4a294c419f62d5566dd66d789f2782b9065be7f8f09)))))))
(br 100
(pk 6 12 0x28cb7d78f49725c0ad87b64f34dd722ee4c88b44357994bba9cb2be595d4d29ae2fa6536f34baded6f)
(br 189
(pk 7 14 0x4f3a50e9f5f889845eeff44ce9a368ab3084d2e053dbe0ba25eea4b6ba9275e02eeaca428fa559e4a67baa6eb93dbeee7b4ca8d58fc56a34dd79a20ff44d3627cea6cc8053d4ed)
(br 196
(pk 7 16 0x3aba5fe0b3af4fda5e93ffcf6da6dff130dd339909abd2ee7b09cfb3b80af4e5af17e3e5f728b7d48a57cb25a3a739e351dd48fdffa2598e96fac6cd454559f1794dbbeb47f635a0e02df1a86e6fa91327fd2cd6593e26894dd7)
(br 164
(pk 6 14 0x1bb7955c53644a17f76c24f70cc5fccbe871e9471bb795b6f84e1a48297e7473f79724ad9f8c7adf774dd7)
(br 155
(pk 7 15 0x12b32f6876b1b5b0a661fe44e6ab51e9fe44bd8fd07fbe643d1939a0e831da6ed9e1d8ad4fe6a3ee1327a8db7ea6604da955c56377df0ad2586549efa3df307cfd7486fed07134195ed229b)
(pk 7 16 0x11ebcef73cf278b90765ee7590e7a6b3c051b917d08f5e1b87cf7bda6cbc066611262d86617bec3aecfa32ca8cf2d128c98d4b20a89da7a68afbccb47fc3fd6d0f473dd57c25a4bec4d0d1dd792e26024451c966b9e44a449e444fd2ccb89ce675f7a75e2f0bcc5267d1ed))))))))))))
(br 90
(br 170
(br 104
(pk 7 15 0x6d0d63d3044ffadd91554bf06d89413514dc1b0b3994298e258f5559626172298995552434bfd33cabd0e9e4be3ca18ce5996793cbede2bee6d0df30636d4d3962fcc50c678bf5c762c3398b138f47881e9ccac4a18698f69b9c8f4a64113195d28fabcd1941b6bc5b9)
(br 176
(br 174
(pk 7 16 0x624b1cb25a0731ebd4d5840502f64b40ede2d50385752598f720717ecd42e1ba6aa1d7b8362756794d6d922c66b9cd6c054657a62c4e03bb1d26b0d5f14d2fc1a730826fdbbc58bcb15d16c7e5339176a4d77315ea545d03cf27b16e7555e97c35340fb267e125c1f68c4beaa9ae40259cc5ddb534675ed70f)
(pk 7 13 0x6566a17056f44e5ecd748ddb67ef2bb69fb8e77b4d064f624e57f29a6aa6985d3c6755f2856f7e9e50555ccadb073129e62658a05d8917ebac4cbdef6315bf057957a1d0fb303da6654f5e8e5a07328ca0d81e3e2caa616d0d31f28ef834eabb160f03ef6cdc75f0bede569941c991fa0e7c631616abd22cd8b16f28c5af89e7aab5a6b9))
(br 196
(br 72
(pk 6 15 0x17735776ebc678bff293d8959609458cbb7b307c353732834bf626d0abba794acb17f7a5989c744cfa2257949b5392868a261a9b94e5fb1c79de07)
(br 64
(pk 5 10 0x67f8da65d534fe651302989de49956cbf4f)
(br 120
(pk 0 0 0x0)
(br 36
(pk 4 11 0x7d868a1a8f8563d4e626549)
(br 40
(pk 6 15 0x18f4de798f390e8fe31eae561969cce58758901afd777431f259e651958f7d596c4cdcdf8c588bcb7459becf923fc6fb3f1e87320163e53)
(br 180
(pk 4 7 0x490d167315e9bf0671265)
(br 174
(pk 5 12 0x8aae5f13892a75b95aac358e241436ce6824480ad1c4e52c586282b471f94dd2fcf)
(pk 7 15 0x312f6b2d373f9946577af66b9cafd076ec315ee25e40c808cb37c5bcb7436f797d858ad8328a1a0a9b9943129bc51881f59665ef7b9a3d949fd7694de45e2c529af81565854a5ed0e77bc97dce06ed98eaef0a6dc9d7431a0a537945137328aabcd031b09966ebec46526b31a3c4fe655a3cf2fe2c5ff2b9))))))))
(br 140
(pk 5 11 0x189f7a4becc61a524f0b80396fd3d04cc607ac724cac6cc4e2632b901)
(br 186
(br 124
(pk 5 10 0x9a9e5f40ecd4bb892ec5603f3d3589fc5d4d4dcbb299f8b)
(br 100
(pk 6 13 0x27a0cafca1cb57e92b4f627f081b5be5ad4fe7971659ca57c176b78b2fbecf003c1949fde45615749ff9c7969d065d98bef299a18b1682dd89fbb297f13d8baed61faec839b8f)
(pk 7 17 0x1fad896275d2fadfa3eb64925adbd9fc67f121a26067d35d7cab659c770a89c9cc33e33a5c94ba2a19fd890c96938b81c0c6376e59ae863bc412825f2e8dfcdd8b353516ec6f2f2ecf275aedb01557419a5fafc37d77b2b16d5a6abb1e9c58bb6633fa91fcce0edc565f6ecce335b15cd67f9cdd200e3f2f89d37621fc7f5db359cf16538f0e9417e37d268a97fca377e503f03cf)))
(br 66
(br 158
(pk 4 7 0x132f4a713053fa26070d)
(br 174
(pk 7 18 0xb540e795038b183c87c8b44aebb540e339cc2e02bf1b76529a5f7d4aa1ef40b8cd25633c199043598c4acf01a5e29f47f1fd2ab5419e0d4e714a39f925749edda286ce6376f60f25ed576244567f15989fd399ff7)
(pk 7 15 0x103cf5d06903cfbd13a8a1e81c986f15098252289c0e1640e175713625b451a48669515cc77a4595fd1784d4e8bce6d5e916756630b13615f30a284306f4747efaae527feee71cef69761eb26abf7455961ac45394af668be4d4121dfc3a7959ab318757abb17db4fe1d797d838cd5d68b3761795f6e09429e72b3c9e0e98dd65b3)))
(br 174
(pk 7 15 0xdebd8a1b5d785c539ccde52b30fc65652bb2f906f6787f0f4dcb315caebf5b1faec3f59cde79bd88bb57296ef163776ae3af441572ecfe53d7a796a5e98b16b5416f0200bc80fe375cddbcaea5dab159ff709f4d67303d3c7eddacd8b1627a9022d409b58ca91)
(br 190
(pk 6 11 0xb605669febf15cc8ff6617e7f38ed44e3a91763a7f1958cdc3694994ff5f8a4ae65773c0b7b0eda8113)
(br 144
(pk 4 5 0x3b890b83c51902bd0ecd)
(pk 7 14 0x99518bf310fd5ecc4c054a4819ff08f280eec819fc2c9ba5387b35f254fe03577a1c4632ecdbf9cb645a64bd57290f14fb3511e81f0715fa3e2af601ebc28c6014f7796d4ee777dbf3dab8550e4f8fbbc293d8901951141e2af66583d98bd8326779ed5d2a0f7f06fb3134af78ab19a0a5ec0910a994ee144cb7e0ce0e5b01319503dec3541c330aefb379))))))))))
(br 66
(pk 5 13 0x2a5735ce268ac2f6a762411921fa9c17ba29fe070d26ad5150393e15552d)
(br 81
(pk 6 17 0x17a728a6fc19ada2acb49405fe4143d72dfb0e9c6c7b557f1b91685a3a879b93d2e86922f0ac0e79a7c0b8913)
(br 176
(pk 7 18 0x4947f6a81c72c5c9d40f5e795c1f60f1f6b3dc7024f57eb327da6e38b37d41e7a1b4c9f40ee3c19f2e51fc58146bb6054f198fcb619f4f59d192913ead16e3c695c2a1f96c7e81e7a1f70d17de9d45f829ad85372918b16bfe7bd8bd46589f90171c741d05b1eeb0d1bb37ecc6b7ea331963cd6ddaad14515c8767b108855dc39235303a3f751c91a9a5c9)
(br 121
(pk 6 12 0x275ed0ddc6335d3215433dab855ccd1d73c698bfc7866e3fb3db8f8b6b31eae1d25ed0d05c9f40e317347b9d9ee5f3f48aab4a393)
(br 120
(pk 4 7 0x46e2ac78f48b352e07)
(br 117
(pk 6 14 0x974942d64ab681e6ae3149f00d513eaab90395c75898ac598b90a6bff7a02b61f195d762f4c721dfa493190a96ad9d4dbe73a861571e4fb165ad64475aaa071ec554cbf)
(br 113
(pk 6 11 0xfa5ecf62dc6c5f8c7be4a5c6d375ecf2072fea64f88fbabe4ea6fceb6b3c155e8669f038ea81e7f993e25874f32bfa3f2191f27f7b1f35e6445e3777a3faa771140f37a9b9)
(br 112
(pk 7 18 0x17a773128ee4b2dbad03e14b97721fb18b6b89bf16bccdcee577b535c79633f96da8f9bd7d0e988baccb67a81c395aacb66afa2d0b8f4db5de47504b351ea66e4882ea4188dfb96d3f83e3f9ee3cb2e0759c941fc13378a1473faa856d492854ff14b7aca99256107d3775af8cb04ff8f311566eae5a31efa8a92fb37e06fcfee4153f876d64a7a14a6aadebe8543a2e03)
(pk 3 3 0x259dea6eb))))))))))
(br 104
(br 166
(br 87
(pk 6 15 0xe79eb2e3a4f703d9bad9896ee33d254f54b63d51aca49a215ee5f4ba3ea7424fae3ecf430efb153064be0f58f73bb97c2568f48e9688f7eacb3b459e2fdc775f3)
(br 85
(br 174
(pk 6 13 0x6b1dba404347bbdab058ee1a952ba9a5ebb9c7e0123c36e2dffbd1d26b4cb46a8af3c3488de834da4f77209ed753aef6ff1d)
(pk 7 16 0x28a822ec132cfaef697113a4d665754b8f4149eaaae0a9745935721a3f1e975279149055a353ee0de397c0185c1647d535b26c5a35ac970e9cf571cbf2a16a5c4506dfb88ab8333daffc0f5a355537b41cfe70fb3e548a9fdcafdd1d1fff73842dd8b4197f5c86bfebfdc7929b3b))
(br 186
(pk 7 18 0xcad30322d74b82b33735e5766b6cae15539e8b3150f93761329253e2eaa7050ea7a0acda23f1539b6882a1867c77fec7a8e4ca0dd55c44055c6d5e6f3dc1aa28e651de2a573492bbfa486c503344769a87e80acd1dadd4c569922de7056d531d937347eadcf495901f7014cb46e700cc73a4caea1997)
(br 174
(pk 7 16 0x9f534bb4584ff1dfd430a9bde320dc050da2ad641fcf22c87d2e3b01ffbd0153d48e84f59016ba9d73d9a22b49bdaa1ff536bae193449a3b6886876a655ae97018a55d5482021d2b332d123e286a0eea6e9ae537b8b)
(br 83
(pk 7 18 0x6bcdeef9e03f5cf15c74b93663dbee53ad8356cafed529c61b1bb8b7eb8e128c56cbc40be96c8ab7f7bb8f532da29156fbaa9366545b34bd70f2ff32805635bfbddc74b8e95c3b4dfae3fb)
(br 81
(pk 5 10 0xfae381554dbda79c74bf38173b430d1542feb8e972db9faca93d144fbd0efdff)
(pk 7 19 0x738fdec152e03340c74da4a8bef34555caebe418228b77cd1f80a5d5c77fe4aa4a4dc7eb73607f3476633687cff575b3e22256d1e92daa9169ed10547e653bcd6838fffef4d14334929dbaf71867a6fb014b92e9b7b87f468f4857ddee6a578e0bcb289db0b9dff6422e689e9b45935a69511fa81c551f3aa56b9f5de97ff7b1d)))))))
(br 85
(pk 7 16 0x12a2fc72c7a3e0160ec586b9ae395b050c4197324344d5b8ee7e927ba50e1882becf1edc6b96b2f872eef8f4a54f8b593e1cbee3b9c5481c4cc5836de3359ee8e8337e762bf77b9dc70de91d81a87eb97cca0d6b0d63f47fe8078e9b43b9c540b99ad82c7cf928f153459b4f43a489ed)
(br 87
(pk 6 14 0x2da9cca7b9ee709adaba4cd27b594e562a5f2d9953d244f68eeb2df729735e922676054a49a1a49942f9e3a2f8ec86c2654bed490aa3c271f)
(br 176
(pk 7 18 0x2f4c4a79d994db5c570a6287c7369e5056f99566159ab2952b85b08140f1572beff4aef6eec23bfd5e2b047a033d24c4b6ca2b9b018639bd375c656d0aef9ee55ce193da6c5e27acb7d85ded9ed658a6c067d17edf6245e36fd9e0bf6b58be33f171e1899401b9c0ed30af835172e452c994d60331c19f1db0854ca7058b01f74bb9)
(br 186
(pk 7 14 0x453c8fd4e704038b692ee5e0189ab3b89828a8ad4f0729c17ab4bdb62eb85eae158f8c4f04ca13ae1355048a8ae3de085e8f86b8b314b8980e6815f529b191323e3f59ba5ce2a5f2c6ee9b328544c060c9548a0ca9c4eb97dbdac8a00d6c1955779ee8e2ef1694c53c4a838afea6bbc0a835f6f3b)
(br 83
(pk 6 13 0x1634bdbb2a7494f03d9e5ec2954b8699cb2ae93dceeb6ca7d1efea2e256599408acef14989ad11df79b)
(br 81
(pk 6 17 0xa6bc315b45d32d8286a1994cd4cb5c2a434953bfd206e249940855577f6863a6c2a6543df06e5f1244f7f6b5a796d4e8692269b0bb120acd4ec6718855553c4e54b265e7)
(br 66
(pk 6 12 0x1f5ce26e39894f6f99668eeaa2a5f6b2cd55af37e60a7326c5e0a971355da6faa899d8c4aab7fa5366fcd3129bdb8f)
(pk 7 16 0x3d8bd0d8e0542aca3e57de31ef88532d1b9cfae39302995544d5cf34721f32aa8aa3e7759af4bb130126c46b8ca02aa2a8f9bf218bdc738fc10b804c7ae6204aa8aefcd12e43e14c5362f3ed513da0517e6f31dce869b55178984c14c5ba58fd3ae137d34e6aa8a8144d7dac0a629b133b14b68a3f72fcf)))))))))
(br 92
(br 158
(br 144
(pk 4 6 0x7577b1e0be481590d)
(br 198
(pk 5 10 0x162e0d7a52ac848a54dc969b9cca7fa720d7aaadf2a834eca78a071e5504b9)
(pk 7 15 0x835962df27221f7982fb1946561757ff73b80a5d85643629561c3ffd73f98281537dca9555dec3b8eef80b4d4a1da1c932fd73d380953b4c28d724bbac98a9c88be0c6998c959aa26c8f0595311a311056b4a52a3c0543a541a9f4c5ad2a9c13beabf4a72650c12a72223d075c3447ad4bd546eda6934a47baa18254e0a3d8ebf86fd038f)))
(br 180
(pk 7 16 0x132114cbe6d768997b4317abed8a34c5fb7bc25e65bfc5f650e8cda7e2fabf54936bfc5eef366d4353a654604a19f8780dc0769e492da8a229bae7626586e04a3d0c02d307cc9d6020f538521bad1ab)
(pk 7 14 0x45591db448f4aa9c3b4aed0f30171d4e1f3244d11bdee8cbc119ab28b2c812a7f604cd854589311455892df02288142574ec8a0917a9fe4b29b79a280a9c761f5d370ec834bb09163b438a4ca8dd47645b79752415674cae929d5deb5f)))
(br 144
(br 96
(br 116
(pk 7 14 0x1760191e1eee078cc1ae910fbbc52b8ad3a4d63a0aca7a4c504e935af6cdbdecbd0e948c49518d0e06683a5048fe0b350c76c0ad96ef4e538b0de62830f20ddc1b6ec8f66a52071e2f)
(br 190
(pk 7 18 0xa97772d8a2088d491d9a6543590756080b049bc3a1ee097eb2c178100d5d1f0af4811290a878cc3a0543d2ede2f1aa707618977bb2962fadb13290d8f03c07dc3ba5b78be4a1)
(br 174
(pk 7 14 0xf256fa493f0adddbd14ddbdabb9eca189724c50ba880eddbaf11689486faed1bd35a1751a054907bb8378d7b6ed08754b15a622108cb7bba0edda17b6988f5cd0f76526b83cec59493b753aa15f)
(pk 7 16 0x10e19d901f67adeddccaa7491bc35254849eeaf4e2a3a3a5eb93bddee540f17ac86994065ebda9c037781a9201a9ef5bd5857053b43751982a6b1661e0dd2e0a76eb15a6f0acb301ebeca1fb5f08a2fae3f1aeeea0def06ac99406a727))))
(br 174
(br 153
(pk 4 6 0x14b15ed64b9a5d89495987)
(br 172
(pk 5 9 0x21a28886a9069a2aef420c5c1e4c1705596ac7e0780acb419135c56e71fc9a5)
(br 177
(pk 7 17 0x356d334b810e364e95735d14a4d76552fdc139362c1e4251d2e095b0d5d6f158525d248398eb1a8d27bc38260f62549089c421d2bbbc86e9115c3a4d730562f4c562f1f89c14855faf086ea5dbcae75eada6ea36295cac4e26d325c680c9252adf7430d451103c9b4c937339ee94aba22c5abeb)
(br 87
(pk 6 11 0x2a5dec4dcfd23d806b60aac2b29ba924bebdd0dd65b13798afa8c717e2bba0b0dd714560182d9)
(pk 7 16 0x5d2b1588bdaba5e745db714b60be601946bd116ed8b778469ded24eeb28a379125283435c2c42c591eb9f38ef57452b0ce94eef30ced92fa94a92bab25194dd6c319c6d73e93762f7b7d755cc4f7a1d62fb81b07b76289deb89d7311590bf916c16b866626b1789d733dbba8d1769573492de25d1c8ab6c4988d0a526c5fc86c395)))))
(br 83
(pk 7 20 0x3e9bcf23f47c3ad1292f514edceea1e592085d5686f56d13ca28fef43bdd2ef624bcc4c2a8a9759e7012a3eea96975b39ec8584dd654bab70e056ca48b2f6eba1fdd089c1f878bd743a625d19c0bae3bc1c5492e8e4b8fa11396fedcd0ac2bdd942ce99810bae6f34bac8d)
(br 69
(pk 7 16 0x117bbcc7697033f4a188113750650ef3ba3b20c762e844e5d5910a0c543a5d5932f709aea5d643629743a40defcc595d270fde22a17b43b16be770d7518bae5f2910e05af41aca1167bbcc5ed833a492d08ec4e0a25dd476b21af7149787ef3d9957c4c662655db789)
(br 153
(pk 6 10 0x6a0ca3e5df6c5aad0193787de914d6ea0c9bc1dc5595beb4ea112e14054a926579ae8c49da4a187)
(br 190
(pk 7 14 0xd996e8ee8a87ba4392d94875d7392fcd2e8f89d1577799363f26e6d3138a574341ee702cd6293b7573a69346de99445064a4adce1e651041643dedd425927b64cb05816093bab689e6f5ce7723cbbf13cb9c4485a10e827a732adf505ef697b98992575087668565d87ae8744e47caed8def)
(br 97
(pk 7 15 0xfab2562f738018a87bb34766514a7bbaa564ee875190f675cca56e70168f95d9739d803744487ae8fcd422716fd0f509c6227ae25c041f1668d2942e4d1da92b00aeec70b8bc7a979a3bb989dd4cae7eb)
(br 139
(br 120
(pk 5 12 0x14a02bd2163b7dee8af8852f5f4855cede75a68ec6316083d89331aa77a89b32b)
(pk 7 17 0x214b82a2203392860a9d151142f697e90e715450f4b89fe42c272ecea5c15240a27754ea4aef597515a22705f3ee1e92dec4e869710d2c38c74b8c4658a93d64b995de74770abb0e4ea1d2e6f02a1a5e28c743a74a507f5a490d75260fdd0cd0deee77258660c98ef3b9c93b))
(pk 5 12 0x3cc3c5cdce1ef37b0ece9eec9ce7389c66f3638b34a930e7b13bcc5e658a7b0edd)))))))))
(br 174
(br 176
(br 96
(pk 7 18 0x2da74032fdaaad2d82af4978bdb650d360a7a4b521fda9b4a629beb2748b0fca48b6f30c536868125f6f2ca18be362a6a10f09c15edf2a57496434c58b496f00e9a6cf903c6ac152a6e2d73fd64be952ca5403270d029c107a1bad2a01a97689dd3755f189a50d07d7432e4ea556d36019d601d9ee7524baa555a6a6ea86fae418798dd)
(br 190
(pk 7 17 0x5f575d73a8da25d27a6d0d2eab6bd4d657e628af6aad30d4cb9a1ae7a0c5f05fd5a38d61b65753727fcde9f2c4adb259f697dbb0b3da5729b764117cb3b76cd56a298beddb10f00c0ebaee15b7636baaf491937e82fc73c37e71b0d8ae7b76bdebc4f3c939f94836a9b96ab35ead1f350d7ad4086eb85fbc59aaea7e9a1)
(br 186
(pk 7 16 0x3cbfc8b83b53cc35fb79daa17c8ae9a5f358fd089c2113dabe41587d81a6b4252ff138ffce28ae4e2f937dbccf7d284a5bc1a2797041d2b82f2df1a120ca4572a018fc7917dbb54dc75422f57296f7cf72bf473312ce9eae6b4d2297dfe534af90f3a43f3798ee735a11386d955)
(br 94
(pk 7 19 0x1ac87c05dde6f63ce792e4a1a6c5f8a230b9fa5eec85f85c68c355ee682ffd9f503cbbcddc2e4e012ca1a6c03246be7be71217a527b089ed673ab4da6d5016870bcf2785e48682f2be64f757cb73883adacf4abee40e6bcdb640554365c0d4de2515653cee2f5d09bb7cdd3d9fff4aaae5f27a28bf75e9705bbfd42f90f)
(br 100
(pk 7 15 0x1bd545ea36882dddce2b74cd3587e092fad8412edea9f8d74be5fbedebe4f2a0cb384f6e22dbee17ab9076b343ec1dabfd8451d5d35745eff19e2ed7cd2964c29b075b16e2bce32cb3ce973af02a7956c67d3caaa7a9419b7d21aacda861abe05af585dd36ba13d8372b2924aeaca7be94de95c832bce6f2af4821ba5cbe85f203)
(br 170
(br 155
(pk 7 17 0x37a6daa55d6c25a82d3408bc9569a7c398eee7b2b770180ab217f61a81e5c265b0fd9e1796b7f3db52e0a1ad359f5bbf99d26d576c8382d0e1a9515bd8fc17b897c4cd8a36b0a6f5bb935b5a6039b)
(br 116
(pk 5 9 0x17c8a83b9cac2f37e3e256da033da7bbf30038382f7)
(br 153
(pk 5 10 0x1e74c45be217bd06a7900c162517985b50c5f7109fedd5e72b3a6175970d)
(br 83
(pk 5 11 0x6bda79f9e41067a5d866bcdce93b4e7756d0d563b95cf490d4d559b)
(pk 7 16 0x43aced689e4aceb05269e4adcf3a0c93cda56161c7a26897b4ae78c74e906db35ce87eb430908cb9d17dbfb7ec170d10fb4ac0bf5d8e48ae77ccea15f8ffa60eb20aad6fb90e8ab69d27f4d5017b3b434da81c36daacb852e980ad54d768fcacf656d11ff7158ae77cc1a032e4ed595)))))
(br 140
(pk 6 14 0x20fd2a982b83cf16a686bfe74d6d105ac23f51f4b45367d6b4d0d6d1c4a6fdcb88eddd5ecd6d79326bb2358dbd)
(br 105
(pk 7 13 0x4373a6c2584ae77b05873d8ae0eb2979d3da1a4ae8f73d2576747e2f4df58f67ca34756ff1ff98299fecad0dd49e0a52dd1f80c53d98fd60a6ebe72a2bdd15d975db0b36afa05c14d89e92bba628acde8b7064e03)
(br 95
(pk 5 14 0x1d3b4a5fe7968c1a6e6bd5d0c5f7d570a1bc060c0183271a05e7fcea6697686d9)
(br 85
(pk 7 12 0x50d0efff05c91ff07735b10e0adb632b4dd72df82525fb1b416ff2b97cad85eee706039e0c6023febce841dce79bdce03618a378ff83b9ad45a9f8f5148b2500dc2dff06031448a06b82f43cf74fbeb)
(br 155
(pk 6 11 0x3a4da9b7c5d3f4510373a60ed4a526d3b63144a541a1c51fab52f34c9969ab2d3837d5d3eae62731fd815b5d4360e0d5d7d54cff4d6d9d00e281)
(pk 7 17 0x21acc54f0d15d8a3d4ee6a5b4f033413c1bebaf590b0aee8a2dab24b5b1077301c396db4125f01b5036da8d739af49d4a79837c8bec20b3cfd0b57d2717c186301cf21c154a5a85d8e043851eadc1daaf678be77ad0c528289e0c74b692da2288289e0d0f8bda686031418c3f6b00383a6769631e8ffa6cfb))))))))))))
(br 170
(br 190
(br 196
(pk 7 17 0xa33cd1f68e9df4ca075d6d3b71e595aea2582ab12fbeba264bdb3a30bd82ab37d03aebcd4602efa0797db713d8b2d2a4b00d362663beba81f6c1c13df40ebaf320b5844df34c23b757e2c60b4502f69b77df40f5c09ef85755b1e44c6af85f748325d879a083eeecd4d7cdcdf805ecfe340eb47ddcf)
(br 224
(pk 6 11 0x1fc774913e90d3f83e568b3794356deec9bc9cc82476965bb294ad555f1bd6622490d5d94acd7)
(pk 7 15 0x3d5576413ca3f87fae566fd0535d33c7f11dd97a4107baf291fc6b529dd9fc79123283b43fad5bbebc820ff375aa0b796b646252440dd0096ce8ec24b5b053ba03bf8345fde814e6825915cf297550385761bc0aaa6fd954e931189cb0502ae8259c7f5dbaf176a72aa091198da76e2253bbdf)))
(br 96
(br 116
(pk 5 11 0x2cbbeecde41bd3f94bca1e5397cfe526986af89661a3b09bcc6bbb81)
(br 72
(pk 3 7 0x26cc487d6a97777b)
(br 70
(pk 7 20 0x20e276d4397e97ad3ab64b3ac8ab5864b0a7f1776437b0bdd94311291f806ec60931b24b431d7650c476ab538416ed6b650d7c3ca525a2320c8b2eb37ed755f4a9d27fa7973d83ea86f61064961f2463ad82a2a747f2d9fdbdf174bdd9368fd4f26b87f628a619dee02988cc0f053113b12e8edd8155c5689a0b0f4baab78d)
(br 202
(pk 7 17 0x597b2ec32790ebc66c4b44121eaa340f13898376f0821eeaa57b107689837fa26e2acada974c52ed36d9559704f6958bb7d06e338defa41561eabd607832c1bbab8275fbb7d2ce3cba86adaae9af9647b07d92cf609f6cb11451a50d07cb9775c924b134d85137806aa9b2daa8d8a0d0cd6c22529b7d2b4fad494aeb574e89d57e94388cf7)
(br 105
(pk 4 6 0xb1a5cc68e87141b2da492c06759d)
(br 175
(pk 6 11 0x1395dbb24d925844d898e1a5f1cbf59847bdb6456d3296f25a1a6cda36296d4ae913bdac9ec1fb4ae74b20f2924ac9efa694a7620d5dd7)
(br 77
(pk 6 11 0x1d1d854a135519800c661e0b6453b120a63d2cb8a74db166a450507d285f6da5976f14a636536aa4dcd43255674fd8498955cb38794e9baa3121ea54943e977b3f0c6c82db)
(br 42
(pk 4 11 0x6f6ab649686332a9f9bc4dd5d35b)
(pk 7 14 0x27e832b69b0d1864868bf6d37545b57da7f7954a567044157da895531906e56ae6d570076ed12abd364aa0789a3a0d54ac1bf95398c69495a3fbab6889a5f2fd296f29c96b69b14b86293a5bc36459ef07a9515ac2da9b199d2ac56dafaa54e6dfd78f610fd298c5daaa06c34c55e6bab44a52dab1562a92afb16ecd7e9d3)))))))))
(br 100
(br 186
(pk 6 13 0x5282ddb82623a4de62e7414a606776fe0d2739eef41aab5882dda0e94bb382a56ee68350c6f29c15298eed3ca4b3ab)
(br 140
(pk 3 7 0x94c122fcbf7a878a73)
(br 94
(pk 6 12 0xb2ba2620896f351a799c3f064c4a5d466701b187e6394706496fa9701ed05ffdae73bb8065da9c3558b7e974a6675f)
(br 70
(pk 6 10 0x1edc356d4e2ec457a6f7f1a0c77456156ae1841437b609da22de33483fb4a5b2bb965f01bc1a56dadd)
(pk 7 16 0x1f4a47f0b1ff9c34bb346d2edf6d4c70af082cbbba4b2c609057b86575d9a33934acbe3629744ba67e957668696d2e7054b07da2ec33e59d86b95912940ddcea512d6e5c143d17ea55a817632fc1e74ddbe9765e82dce678a5eadb9cbec70165ddd2b01d91ed34967f52ae455d569d00fb9e60c8ae2f9fa6a097abb2b6d29bae0cf)))))
(br 116
(br 85
(pk 7 18 0x30b4c930eae6130f48286ab3cbb4a4fe1f8b73740e3f4169b76c47f2902af5b436c62f8286ca806a78a0bd06d3e9359ffb82f4c5de7a9c14355a07838ae75062252ed451edd634540f71eb1375aa0b4dbb2ec6f5968a034a81)
(br 70
(pk 6 9 0x13ca4598ff375aa0935775c9e0a7f3131456aeb66ee658fc03b5ee15b128a28a569cb3141d3)
(pk 7 14 0x3774a622ed84c4018cfaf115bb2ba540e6259c897a83316f177641779af957c6bd0fd88bedd98e572b8705a6b69774a525e572b452bb76564ea1e7de9fc2b3fc5759ff70419b8a2a730858a6d2b2205ca694c5bc296d4a85cad0e9a97c5fc2614a97e65af5917a01ab1f8ac8700ef8ebf7d3)))
(br 196
(br 186
(pk 6 15 0x258addf5453222d3557136b2dbb888a4534ab60aa76edee9a84c15254e2332b2abd25510cfa6441a0867d54a7a409d5f1282cd433e5db5cf05db5ba67898d3d9dc4ebcd)
(br 64
(pk 3 4 0x125e69b5b)
(br 112
(pk 6 11 0x3cd54d6ae0201800dedcbf0705c22baedf4ae2e164e82cd14d5d307295182f70525f57024aa1f9d3bc50ccee7d02cd47b0e26f9a832ca4c436e17f760be6a029b83e258f5aff3a5)
(br 70
(pk 4 6 0x2298e1bf2fc3295b496ddc90d)
(br 117
(pk 4 9 0x1b4be562fd5de69b0513)
(br 177
(pk 5 14 0x1ee2585de4e2bbb7675ada4ed574d936b7545db6fb05)
(pk 7 18 0x52a4e137a6c137b22acada6d2665f6ccb222934d41495bd613053bd0705976f79ed295ec8add85ded496d59ecafb829b42f6453add357b05afd207ac24aed74938a9236aa93494b09a4ab8ad5d87a7bbda6c14748bd9bd0274a95aaa278aef297a55cafdded363bd2b55d6def6d9056b30bd82bac137bb1f4babbc3)))))))
(br 186
(br 208
(pk 5 11 0xd9d46f675946c65074cb3cc8226a3a6bd2ac59cfc265ece62ef7f1fafbaf4d)
(pk 7 15 0xcfc0f845a8889aa86f04660d2b8fc4cad57cade53a49de6f12773089e2492b535e5f748cfa6d29d7bca6ce567f00e02bad8935f4adea44dfb726d2acaaaec9281d3704e565de260d644cb3b12038ef9cd01d7c779580d4a8727352df1aa97bcc8945e3f794fe2b748fcff7c6abdc7f0fd6cffdc80e7ff3625f1a955576521f95af8d4b9acf))
(br 140
(pk 5 10 0x2ec2f5f67af95a0a68c731861bd41e927a9)
(br 94
(pk 6 13 0x3b92e33c0e14a4e0c5c33ad868bf1de4904fe890954dc335b97a5490d28e243f774e615343f74517b6c1d6fc58ea604dc50e04f5ada77cceb43d1d2cf06ac96ceb924ddf67d281)
(br 112
(pk 7 13 0x17c97d8669b2f4a5340bb7db5f2af45e1bfb778a8715cbeafc153981be6a537be62d60dd6ae526d0597bb85f7d06abb5641fbddd2a0cd717b1ea282bbf5f995c5e43e2b2fb6a5649e6c8c95c1feb2910fa55af871f4de791bc0af7d835ff47b6a952ff981b9af4e6f343e58d0ebd4aa6abf7299da5)
(br 70
(pk 5 10 0xb6571397cde17dadf486afd27dda9b0631c6d5bf9d9389a50d)
(br 202
(pk 6 12 0x26d03a489868294a30d2a6d35bc528ce9bda9bd794a2e1b143cb447eae564d360a920b89b81ef8ccfdc0bd286d9)
(br 42
(pk 3 6 0x40e8306e7f624bb)
(br 64
(pk 4 6 0x924b81537e54dcbe67)
(br 68
(pk 6 16 0x450d13274b531d3713b697dce5e32b1452fade5626b9e2915363d4464bb731d2bd687852694a50d6bc1389a4d5decae7585d74a9b3ff7)
(pk 7 15 0x6f8aee525630db495389bca22c1a6d659bb6b1bb71b007448a27d29ae06ebc55f4882cd4860a9960bfbb53694dd9b5d517e8aded365974913bb6bcce6d4336934d82a49b517ad64ad776a1bddcdb652536f74a1e6e96d92534a1a33d962b97cad248ab1958bddcbf64f39b36fba50d8317)))))))))))))))
(br 96
(br 116
(pk 0 0 0x0)
(br 106
(br 87
(pk 5 10 0xb65f6f45521660dbcbeac4e263ae5d25144fe92e595bc2265c585144fea4d7)
(br 89
(pk 7 13 0x76138107bab459aa4965256c152e19ed3bbd82acb5957750d9d2115292eeae5713a494e9311917f7a13b682acab757901eae050609d5d3516c64c264585496f165eceeb3cb4cc4b2d302be25c4cedf2ee1660b676a180ccba48b36bbba526bbafd)
(pk 7 17 0x220ec3513a9a9ac1553b697b2863107abac6090bf1298ca912f730f38bf153f76c09596274b8b92ac78a9b16ec8982a6d6317cf20917c1384161826ee63c4ab8a6807db199885f199883c080fb531c4ddc0f02d61a986c75c02cc6cdb434dbbd18c7078a209521286f19a6d142eeeff1f95e8f58973952eafa992d49)))
(br 186
(pk 4 8 0x1540d598b2e45ee27c10986b1)
(br 178
(pk 7 15 0x685cb60af7656a31201933da6d68e275dbcaeef4df5e01d304c0e6a53ad82a6d14f73a01f736a486a6c89b44d6a3ffad1b88aba8fbbdfd19c5a1dd5f822d0a4b6252a019dcc757a71397)
(pk 7 15 0x3125a6d4e15abb6d9050db63ad85deda5d244c2fc197d774b0524d3812aa49696c7b0dc5a05fc9743777b037abdccca74c0d050cf822606a9eabd94f2eee264cae29a960dc089b1a86f6dba62a975a3aea89a1b4ca204673fbd)))))
(br 186
(br 190
(pk 7 17 0x4a6413f81967fcd437ac8511b5551329991a3c60a5355133b5550962d4a76aab1834dba03816f1b77b566b0615faf2c544791dbc188daaa98cad6ec5623f2533c7ccf08a0c5a5e2d57b3d07dee895a94e66aa41396256a0e66413fb11fcb5bb2915889fca7e43caa41d3)
(br 100
(pk 7 19 0x14686991115dce5f4c93282b04a67914a483d657ee0d6cbf85f3cdaaf5545b5f17a80f3ebaab9d05ac2f519586baa8662ba7f1199948d132f6ac53fe7f119a3f92caa33096bd5ada3b58ae45ace99b31aa8d455bc56b6ca4ec41bba65fc7ea3dd93d39889167f29f906f9aa45a0fc5cca6bda3b7baf1bb06b68fc6e78a0c4536cba5)
(br 140
(pk 7 15 0x2a62d129a66a6745a3ccdac4dbbb5a8d05333c1f916c6ff21f9e4bb22097a419d6bc52342f4833762441b050f3e48d785b6baef6533f4cff114cded34069bcf33aa99357af93d06e79f389c64775b2756d156af377eb9e4f79a6c7f2479a4bac7f3d3635acd335abf4d992713)
(br 166
(pk 6 13 0x575b4baf6c111416984578b0bbe6a431e7b9bc5ab2236a3aab95dad2b4afdd21d1aa8ed4a679a69cd071d8bddee882523faf7bb4dec0cf3d67bb82536a2663bb5663cd4872f89)
(br 106
(br 28
(pk 5 11 0x224927e6aba8a3bae5f7fa5c4eda8bc5168aebfcbe97c481f)
(pk 7 16 0x9dc4b4575d7882ddb7bad643df592ceecdb94792b2ba1b6ec13491456c76a429495b9d518a262d1561789ff9ec5ebf89830acd627ae5da039163b3128a27ff5184cf86b5cbb56ff1dc1b773c41be4ba31ab1e93de47e5ab76f95f20ffc5da34cbfc4e3d5de6a148f4be357ef9aeff0de3d112b45c4a6f4e952627d3))
(pk 7 17 0x3d8bc447fb29b2698b780ef7066c3156e0cee2febda66f114bac83e26cf73e0c83137b2209c54febccd44dbc79125b59e9b315b1784cc4dff727d927bde9c6e592dad52e17e81d896b3c9b0df32d4c4bb4359ef0627d63dc0e6bc839ed33db7aca5ddc5a141ffd8639e86922582933d0454f03b1267))))))
(br 202
(br 190
(pk 6 11 0x5f297d3e4a5f4be1e6325f0e7aaf6b0656a97cbecf18c8d41e6f22d4629a9bd66996e3683416bae1cbae6f17e836ec078856d7296ee5314fcdd)
(br 196
(pk 7 14 0x4f4d09d29ad1d734cd9a9ada3063e2f73aa32377b77b5a6499359321aacab29b9d52aae62acf0d6d058a3cc6af89f1c652b55973a9837173f69b20d4b39b5d71dd2e02f6c4874374cb44cd5fea3436d75a5faba20e8c31f12f25f0de16afc41ff1cd1d72bb47eff7d2736d3a7dd722bbbcd755ce0ff8d0e4e82a1ccd65593)
(br 136
(pk 6 13 0x1e6a6aff7551a950627293eb0a5c997502e8ee60b93c515320e6b22dff3b3c990d42f254646e348dc87c7a4077fb31868f45c9cbf5407a966aa37505e9d4be6a0d663aa4ea57deb)
(br 180
(pk 7 14 0x30a739eeaee996970dae990f61b9aeba64178d830a0cf26f8d8edac9e0cb53ff95d51170636b582df24580b43bbcc985ddadbc8674b31b5f5e9e1da6d46997fba8be61aea3756d43b786e83a5)
(br 140
(pk 7 15 0x1048951a653a3f9e31952458fd462ca9a9bd5ccb47a43ba0cf4dbfdac5e23d20cf0fe6e69fe3f35904410f1a0ff183e338066eb39ec4de22fcd117e34ec1d887e752b4416b9ee09a279a5da2b6416b1a2f7313)
(br 105
(pk 7 13 0x1062cbb9b1202528789d49153607be4f9a506e8bff1460f52ff1bc2e277fcd1f9311607dcee841b7a94c8b35f94ae601a0fa5d46fd175ea356144a44e022b260f03c1754c5e020f3cdcc4f6cb99368b2e7f17cca841d2f26aeb4d8ce28aa77301d7)
(br 119
(pk 6 12 0x4d3c670825ce665d89e0ce9263fe751445869bd84d641b99761f5c6d179fe2f43d7e45d288b7bb980f4fa55cc2e647b74ae61a2f4f07c54b98e054f87a3)
(br 203
(pk 6 12 0x26ff1d8fd16560fd255d275d36132b187135dbd3c869b6d4e899b41ebeb65e18905d2a07268327)
(br 70
(pk 6 16 0x62578dcc4e1254e98712875e5a6e6bc0a262fd9c9d79a540e17c3d4e01bcd894dc4e4934693704eb8be96eb781e35e99415283b7bb9b12279bcf)
(pk 7 16 0x797dd23b615d6d09b35ae9b14bd8bc1d1a7fa6d4ac4d7b989c2613978be8b4658974dd2d74384eb990ea34dd70b6f017aeeaf6c4ccdbb0bd3af74a3e4de41aea333551848d61d379040639dfe8937a8c8376ed89521e279e07b0ae98576e62705ca45e275d29499a21ee70eadb4ab9b761ba2b4d641d185107e8ae8bc2dbcba14837f919d6090546e70f13cfeb))))))))))
(br 140
(pk 6 16 0x5916b829e037e0d86307d897d779e99b5e981e59b0ac86beb197568a2dd268b1235518afc0fe2d661a3c2b7eff83dac4cbe3695a14b8da56bacf68b35b31714a8caecc6d7a773)
(br 100
(br 106
(br 157
(pk 5 10 0x12e525f5190c4d862bccb6b29d4b97c15bc02595d30a8eb319cc7138af399)
(pk 7 17 0x93fc53753692c244265abf22ef51baf2f80bec0aefa258ddea34cd6c2dbd48fc26920297773e89a5ddc2c16b9deca0cb2fa3e8172d06a32d6babe93cc3524dab1217ed106b63ff1f8d60b77ae06aae0559157cec2977059d2db094ebac27b14d10d4ac7ede05437fcb89d451e83628f6fd2e44138a97ebc31d2fc6dbebcd))
(br 178
(pk 7 15 0x1fd74d8ae1a826b2bfc9d3f5bc33ccf882a35a948d67f208fec56a9e333da6b45fe533a1facbfc1a7f6b68a8fe4d199f345fef93febbec50918e05459d5d0bc3faed1f94b83277fb6c05bad15debbbd32e7132d85dd2436bb44fdedffe61ff5ca6793cde8392e28eb4dd773bdbfda253dd652e03)
(pk 6 13 0x13db3ba5dc996be8afe451d88a786a90162f7f1a86f71b7fa2c7f08a9b374b161acd005d27906ec5bfb58a4be6ba37d)))
(br 70
(br 242
(pk 6 16 0x124153cfeff3dbffeae96a6240e9ea41bed503906b8bc94d68e2ffd86eb369be9334529e0ef6bad67d35e895dde8c92ba9efb8983)
(br 136
(pk 6 14 0x4f6a5dbe8bf0ea95d33a5b0185ac1cf4351f5934350d141b0713c768cbc61b9a1c43222f37dacb8a3a541dd)
(br 196
(pk 7 15 0xd40e166c74a8a1a81c88ef4ced0ea075cca59a6894f4fb106ac3aff138ff1074aae74b981feb00e7a07eec58c5bebdcff32e6a509c3a81d732efd831b6a66625d281d734ce0c52ae6d63a4fa9c1c0658c65cc76efa5cd0401cbb8356c5d715e96e8adb46d2fbcfdae9b487a368c1dbb19f1582df53735bfdb577318a47eff6d1d3aab97d15a263c193)
(br 116
(pk 6 12 0xbd6595ac62bae17ab9dc3876ef4f770bca55d5ce8c493eb0a4d6dab76a87759dc77b583a317d5dddd72b142f6d57f30c58d111ddb17ded568e2f1dc18de3b73)
(br 68
(br 166
(pk 6 13 0xfaae5f5b494199e0cd149efaef6cff5f15bd8edbb7db5b25961454393df419b630bdd2afa6ea7eb2dfac94b4451018a331ecbacba18b1d280617efa969e9bc9)
(pk 7 16 0x4d2d4e21c9487ddcc718e334f148bda2b241ab7f9cf0d5cff2b4fa72d6da5e747f8bcd6da3b9d43920673a6226ea8a04a9e8941b7731da36cee6263a5d169fac9d614b98e494a398f14c2895bc1dd713457b43eb5fa5))
(br 52
(pk 6 15 0x1660e96b650cff77962b4b4f014124d6d3d2ede599e5128bfb876b5b33a31c3ab58a79441e3609c42b676793c76b3138efd146958b)
(br 64
(pk 5 14 0x9a5a9c0fee9779db59e862da7976b34b53b17e1a574f927d12e0e8af63b73)
(br 60
(br 166
(pk 7 14 0x9954da2791d306fbd60a3b2a601b8eebc1876745e75829478701b830ef9cf15abb0a5c9eb477d17f595c8b01f70496b88bee221b9d3f60ec8fa145f0c0b0eca5b3a25bb5a3be95c5f9e358edcb2943e378b)
(pk 7 15 0x228ea9cb470989c37570c60d8f23b40701ba8d5eedb44ee5876459dee935bfdb4f30cd08c94a1e2d13b0d83b52a3749af7635ba5b5770639c3bb1b7a4904839e4835db47eff1d07e1d0dcfc615b96eab2c4fbb2ecb2db173500cb9e2f2a2d722dfe3b1763b054f0ed26b916ff27d1a28efda5))
(pk 5 8 0x5da951ab8741d4079b8415b1135aef7069bb1773)))))))))
(br 190
(pk 6 14 0x1fc51290f964b3cf74d8559b515fba532c967492dacbc46aa32d96dacf698ef5c5e94ee86baff4ae267e79cb7045b6a2f7d41)
(br 180
(br 152
(pk 3 4 0x741a62675b)
(br 94
(pk 6 12 0x1a6131d4f7c876171309b6a6d86b956a1d18a304cdd899e13147a69438df5a0c5c51b9841dae91d85ea39f320dd1)
(br 106
(br 173
(pk 5 13 0x31f6a19647709553b535eaf3c17a5c4d250f2ecba84faceb3d4c91bc34dc5)
(br 179
(pk 6 12 0x6f2fb69d2862635baba7b8be74b226eef317c384e7a25675731161798bdded965dde72e6393a3d4387968626ff5cd077716a863b74b5ae61e5cbc5)
(br 191
(pk 6 14 0x5e0141bf9d717fc80b5c5aef3cbfdd45ed73c37fb7f846b9d95d87a41793c304f8935eff1dac93)
(br 203
(pk 5 10 0x270957982b59da6c6f1381536d707ae13931d73c764d9beba1ab)
(pk 7 14 0xb229e748a7896a26eeaa2de6d754ee98ac119df73c6b59b68ec8dcff7b1dd34f1378de09270734cde2c85be2b3167f24507419d5b74c83968f6fddd2ede77132fac2adfa5fa4373cd2a7c4c74f8a3c8bdf159ee593787ff2b30b27c3967fcef8477b2c2e92c8583a6daeb88a26613cbfe0d65366fae8b)))))
(pk 6 12 0xe0a78ada78c35da2ff185a6ffaed16bb98b4a7051af33a785eee0a05a1ddc87f98a5a3ba4414e6de0b83bdbfee62d1d13))))
(br 166
(br 95
(pk 5 11 0x4df6ae15e945a876b848a34b65e12e950396c6911ed5e97123fb354e8fee925dad9)
(pk 7 17 0xd46edbe75fe4a8752a8e79843d43b76a39e638669beb430295d4b3a8714ddd921ac8a2144ed354687cb6c4acd756476269edc5c17058322d43e28e6a5e575184ea2b5da8a2523cb794639d4abb7ccfacd1227a9566d4c52ce93f18feaedeb3997dc019feea2e2e8061a876bda9480b1bdd667c775c1afb2bb59a7a3d63f8bc9e01bfd0f5e29662f0b88b4b3ff7f3))
(br 106
(br 136
(pk 3 4 0x19a8362ea7a983)
(br 40
(pk 7 16 0x2733cd3c374073abc906bad11320f7699563e44eb8fcf2be4e6836631306ffe17d3993da6edf23964c9c22bbe27e5ed74ddb96834fb313512511166d26338a251bfc173ca5f68f60d764ea65b5a215b6d768ce6347d82b6d0de65863ae7fa78d60c4fa6255ec9b4c273dbbc15664f68ef4f199deee9f3af21a315e6da4cfc59cdff1d)
(br 112
(pk 5 8 0x3cd3a4cf8fd89ae57458f3ae352dd195dbb3c91677423276ff1e5fe3583)
(br 77
(br 105
(pk 5 11 0xfcd69b1389a860930de99f3cda8a21752a3b1971952b9ad463f13db)
(pk 7 19 0x16a28852351f89f4fdacb2b4d82e3d26bad3824b2f6c2bf140edbbb50d42fec090d47e8a3b13936f20c01f173798e3d26c2d104c5596569b492217c689fcbb089cc533e87269b0516bed33e3465c148b34c50e4d36de9215f4d9b184d6a2775e22093d888256ba2ae87c9268a7412a4daf99bb451ddd))
(br 87
(pk 4 8 0x572cbb930df147a5f6d595783)
(br 89
(br 60
(pk 6 16 0x3b8bd2e77396dd88dc7b1565ddbb9cc0dbfc7fdf1d3a547498ce07a45a9e2889b52ef8d12914a3dd491fe564d246a74e8932ecc1acb05)
(pk 7 17 0x115489dffdc1debceaae5f04b78a5e6e7755d1b6ce54122fd4e7b79577f9104e8ad79769b837115af06c1ba6ee58ff53e256476956d1d8608d79b5d474e77f9de73368ecc9fe5235591dd5939fbafa67492a9bdc7cce61debcae5f04b78c55dfea704a54ffef220f914beb22fdf18bf83))
(pk 7 15 0x28e5d76c8beff5c45f28e8965413bfd4d1c762e2fc5f3443e5f6d15303e2e51d12cacb8c7048276a7a2953ab98fdc5f290e9d4a7bca9076ee92a9298eee54c8b4cb45fe5f97c241b0b9c9957da4c9d932ae091dcad94dc50bc37a9ed537920bf749bb826ee28c4adeae1d7b4dc5f3)))))))
(pk 6 18 0xb3a2d538273524bbacda914969b572ba4e6ab5057b077bac8bb127bb637739a78cf31281cf34b8d7df35d3311383)))))))))))))
(br 83
(br 136
(br 166
(br 72
(pk 5 10 0x1ede53daf59ac50aa5e0caa5531d36ae6b8a1513d2b85241615f34bfd)
(pk 7 15 0x16a0f9e1505f3ead05f3d36790d413ffe934f29989c12527c879033d83dd48189cf8df405cf078d9d85241ea48189e76a9e5837212a40e6e3ffcd2a1a27f903c5e57aa83fb3c63bda5584d69779c5137799e67cd87c87cf55eb2b8c2ff0f4afd15bd1f678fe72c897794855143c3fc5f5cfe72c894dca67857cc1502977b1d))
(pk 6 12 0xf252448ec2af3aa02077f2297354178d8a15014bbdda9ed2e2f492a83a19bde6abb171c131747aa977b61df))
(br 96
(br 158
(pk 5 15 0x21aaf8d8cacaa7365dd854e1b5ecbc760b73bbec98ec2921aa76265)
(br 117
(pk 3 5 0x3e875d2d131)
(pk 7 20 0x77db68bea483bd598edb6d070febeeefada7f652472137d20f7a7e49b7f6368a5c706256d759853517171f248f3074b8e87859b187fde0c97c3ca9a3e1da75b4dc5ec422c7d6fda2970f5b03fd9d2c203c5ef7f52fb52a07f5b9ecdc4154501ec5c14b81d3141ae2b50f705377f1ca0e97739d841de47e1ef6fbd364661fa3e19874c56d2a9677596d365)))
(br 99
(br 158
(pk 6 14 0x738347f7319ea89a3ea777d8c5acd590cc4c97ec5cdf169cf19d899b24a3389bd8bdcfe697)
(br 170
(br 145
(pk 5 12 0x26c53de5f0fd87ce787e9b572ed0ee7614deb2e8669751c41df15fb214cf5559e9)
(br 109
(pk 5 11 0x124064fef39eaac3f49ef23923f3c495a62b56683cb550d51caa79614deb)
(pk 7 16 0x1e55c2a4f12d745585642511f1f92cbfbc345baaba26337387d83326dc2b3fcca3a5c44a6f73d8cef31dd1c7633097251762bf72bb37bde6494095e62d411992b9fb3c5f74855d1dcf647b70f2332fb45bca71f8aacf58ef2f8be31825ca8e494a4bb2facd51253159dce261924bbdd6e91db9c72ab351e970f)))
(pk 7 18 0x33a69e40aa6b9ef565af5398d8c75747758cd6492e4dbba3d8dc111f15269473bcf33d647e8b5573c9405cf0c8f20acdba4f05aa93c2afaaae6b93ce49e748aa6acfd5d3cb9c743c066deaab61e24b3ec647c12a59a3deb25e4dba3bbd650e39c3fad544da99becef05f06be20eb91ed1fa57f61edd74be7b3f8edcb0cf0deb30d5068a9866dcfe697)))
(br 87
(pk 7 14 0x11f13bba9d7325802aab227b61444e33dc524ee9676972e97ddee775a3e17adb0a5d776d8c51c192fb0a7496da019575802da62eb5f73d90e89fb29c17a598a9c9ce7255744fbd5c5e4f5d13bd2fa13ba4a55cf712ba66ba2fd54196d73db17c4e956d7589fb16cc4254a80baecab)
(br 103
(br 178
(pk 7 16 0xa9ecc45e02931cd3c1af271536f64a9489fba5d088f9fca5ce1e2f4bbd84d598aa3f7a0be3e5292f6e7328582f299ff1f2dcc0ffb939e69d133cee66285eea6b60e43dde2a8fbdb6d90fe97fac592e85ec4f4c2f5cc0b428f)
(br 190
(pk 7 14 0x13ddcf6928321547d1e2fc0cdb32a6da60bc190bde472448aa6cf53855066838a9e4a51f1b70f92496ddcc924d79cf125928f878829e65b3136783d76268477a78a9de9556f68fb6d9)
(br 119
(pk 5 10 0x1adecac4e4a9ce9d4f07def4724b715b03c0f4272277b3d89d6c2d63094975eaded)
(br 97
(pk 4 8 0x1f84ab7e9ada7949419)
(br 71
(pk 6 16 0x13ea80af5ec4c79de995af13fcd15549a7279067ddcc0ea8fcf23e77735e809d55b6fdf312a33816478ce2e9b3dce03145d9ca69e7d89a131)
(br 201
(pk 6 9 0x2cb00c5314917b6a6cfadae7f3032f34e89988169bb9189e6266ff4cdaf2958da27bd31b33947a1)
(br 170
(pk 7 15 0x1d81ee70c85cf2ae665e8e0a9cf50985e68f217010085324362f130b8dbf78aa1906c4e7f2909d3c5e8f9fca4df82a2f4d3cb44e74d4ac9b99ce4d8ab2f4c0952a928f27b352ce973136b9d353b14ce05f73f306555b405940ec67688f2dd44e83b6fd3ca698cd858ca32f946bc978f83cafe8fae7f34eb122697338fb733ca5c4f4c56da197cb668fbd)
(pk 7 11 0xca9e79310bc4d2e63568d6ef0ab6c1c0334fa2f5513453139269e45e170ade8db8ee02aac485e492ef62789a3d192919412e7317236fde39739dde4206e51ffa4f0bfca979b7a47cfa830fcd7e53c86de79fc8f9e524cbd27b0083ef52e2f9a1773))))))))
(br 81
(pk 7 20 0x1e270bc4ee4b1bda6c2d4e14de8249e592f3ca6cb3ecd7937890b06d9ebaebb68fa4aca6c2ded4e845d9c938da5da7679ef12b29baa294dc1262b259490b2783d073942beb393d372a491bc2b752eb3ce116c73d2e654d83c58e7995362f27ff)
(br 109
(br 145
(pk 5 11 0x1e6e7148e4ac7e9a07bc9479e7fb99f4f207976fb347684fab328e27a7)
(br 170
(pk 7 19 0x56cac2da6d3905576621736b9e19f689e4d1d66c20948faed30fc6ba858ca8ab60ad8de656c3544f1d85b0b6959fcc3250f539073e283f51f9fd4e56d11df705d8ce2fe61af3462adcf61ee176f6e1f7bf451c8b315b3176a194a3c557ea7571ff71472c651e4a1e0fdcadfc7e68478ea4ad1279edc1fdc6779)
(br 166
(pk 7 17 0x5e8bb9c197e86b076ad10336e1352b9f533fb2b45c1ee346a956a6928376c255a3de780dda89c81b9419a38406de8fa1a175dde797a72aaca55c2a7ff05f9fccea5e8b866c73134432b8314f6fdf122b30816e4fd1f13fbd1f5b2f7764f554d3f9fc943cea22d5d7ac4bfc7d456256ef47513adfdef9ee0f7310547ed177617788b9287a9cf94d0b0d1d)
(pk 5 11 0x2a8ec8ffae7f303bf5ce2695ba9fd95c18a6382ec4dbee0e949583baad7b126267))))
(br 72
(br 139
(pk 4 9 0xf37f89fbaa98e92972e93)
(br 145
(pk 5 12 0x5f705730d3fab3bd2fb8223c8b68948bed63b3be6dccfa4f3c4f429573d913)
(br 163
(pk 5 11 0x4f3297ad55c1aff4979845abcfbdfaba5b5e939765b195765f73a113)
(br 52
(pk 7 16 0xa4775b0d17a567ae93d749f6a971d25d35ce0bedb867ac8bd6aeff5097319ca4ca4f141fe2ad1ee146a62f9e92ba1f67adf9ad4752e2ccb8555de65f267ea9e6b645654977fa8404b3c5e974923da63393d8cb1acb7d3b13)
(br 172
(pk 5 12 0x2cae84797bbae8befbe692b22abcddee61d3bcb5cfeddc13edddfec524bbd96772133cf)
(br 199
(pk 6 14 0x1dd3a638662ec2ada0aa6abc5596ee1785f0586abaabbfd1785eabffe6459db9857b9b293cf)
(pk 7 18 0x4f139949e674b85f0d1df36eb88bfcdd6770d5bf47e54ee40ceff6bcf2ef04179dd31adf8459765eef352b3dc1420faae135ee1ab6ab3c9d2eb2271414bcbffbab8bc4c4d5d73db79b0803042a97f095e6cf7050809aadcf1793a5c4d64f373f78a2b8bddc1359ef6e1319565a63027da8fcf1332a4dbfa993ccf63)))))))
(br 158
(br 120
(pk 0 0 0x0)
(br 124
(pk 5 11 0x3ffbbdbcc40d06eb2aadb517595b96996a028f14e87dfd26eb04b773b3)
(pk 7 16 0x2aa2acb23d8405dd4e451fbbc8ab6b50a8fee631a3adc54ef7310479c8eed7ef98a38ab6bf40cf1cec3c131772d45bb1dcddc067a9f125b0253dbacbadce93dc7d9f5c9a340e5da86a2fd9ea7f317ab36ad4455bb3109c96c168f69fd9fec27534bd2f1405654e0bd4d2b45b9d8cc406a8df91e10aaacc8ffbe6394d59f73c019e97590ae25af)))
(br 170
(br 95
(pk 5 13 0x17a1e2f8fe37e8fdb7b73a5628cf65a26d1a65)
(br 66
(pk 7 19 0x1858994a4178d612d66c1c066b50d7c45efbe6e5557c39054be8b3a9ede4b0f9aa8585db0f9decf3ce9c7f6d2b2e756c879cf6bc79ae33d4f3705e573cef8b07ee263cdde7ae9954e15f731d4f075bff606b4585ddee7803c7ea6cf53bbc5311395)
(br 71
(pk 7 21 0xb8201555932a9ed5789882eccba8acda3de328bb7967fd312c6dd958afbcbe7e5b3bfeae9735991e627e16a77202ecd7b6db44a095252f0149b59ea706d9f6d26d6abd888ccf6516cc5cb9ecdbf09a79310177b1805dc796d0bb59e2f9898fed4f0702d41e2e0c57bfa799ea7319513)
(br 120
(pk 6 15 0x6bca3c50cc538a82c355bf3f9597d7aee2f948fe9cd7a1b8758b59c33e1e6b95a0c2a5f839dd7a890f)
(br 119
(pk 7 16 0x7d2f8de8a563f7249599770716d71725d9b6ed7e3acdbd1e4a8a7b7b18765d959e5d28b739b5ceb995d51c8568ae679780dc5dc1d6fcacbe1e9517de8be749e5313cb9c350edd27ee4e90ac1c3d542c794c5cb692a9d22c5f6d6173a55add29fde7dbdf60af7)
(br 105
(pk 5 10 0xf35389589628a38f2e5196bd4add1e73d6cbd2458e7b08be0e454aabfd1)
(br 117
(pk 6 9 0xba2972699fe6936f49d799894af8958a7d4d3caabdb80858b50192863979597e29f11258a5d97bcc2f72de58cb58ab9b46adb)
(br 180
(pk 6 14 0xeb4a973394a8de9541da68f9d098d6fec6b2dec3947acb35fd1d16d8daef9e1cadface0aa2d070f2b1785f77bcc8b2ec1daf855c87aaa9cbd539886fd4706ec6562f92c9)
(pk 7 17 0x2d84c7845f74aa0d51f5bf0f17bce482a9e2f0668fbcdedd142c2f3c97c3697cc70f5541c2654583882932a79a2b4c37866794db59e2eaf83f08351fbce485f4d5cca67d5125b5492f725a93de6037492c218d3466ddcef8a2dd391c8c6c5aaea26db317e5bd1ef08387bcc5f740f7b70b03af29a51cb604caf3452abcf4c5f7abb)))))))))
(br 178
(pk 7 20 0xb73cde523ffccf30abfd3b63eea703fcf1a5e5ead82f40e7f701a51d3affaed10a9dfdd2b3fe80a9d8566284ab0acc53ef788b5d1f3f91e830b019ea7839665c22c55fe5245772cbdb9fe2f45f35dbd47c3f8257405dd466d5642f3cbeb9ddfa38376c57f91f241f298cf495923ca42c3c5b770117bfacfb)
(br 68
(pk 7 13 0xb64d4acf5903d5dc199f17d37eb9c1787aabb88b5b17e048fabb442a9bf4ca826881ef2989039d3f9488ab75481beab9658a5caad13f94fb9bb916e0c67144d15e27f9258e6f73fc879a2bc53728e2fea89d31d743d56b93d6c1e052e4d17534bff33d67d8332b7b35bba2883f7bad2b3d4eb64ae8fdbd)
(br 117
(pk 5 8 0x1e48a57fe9a1060c9b57bcbe452a9f93a62f3ef010b24a3901b55d4bdb)
(br 113
(pk 6 12 0xae39d35743e9c5e1782dceff30cf53f7bb83aa9dbcd6ef721e953f09a1e9edeaaff771fe1fde9573ab0550ab96bcbe0598e0dbb87fd11199ea706ffc9d5d2ff3)
(br 119
(pk 5 8 0x3c9ddcbf88faf958e91d87aea6f7a8f18e74a7ba3fd7715)
(br 95
(pk 0 0 0x0)
(br 112
(br 89
(pk 6 12 0x6b23ede30c956a02be37976e7b75aa6eaa02eef27b2fa28aae584a9f47b6163eae8fe60f015c412f7fa47c337751c01ee5f95)
(pk 7 13 0x5821491e15ee79dbbd3cc20a6ef36f0fd5481dadb05455f34553ddc8de2f437ae1a91e5bf39a98eedfb8afd1dfce543badf996fad2b129476b3d86b752b74f980bd912ba394704a0fb8a57b81f83ccae56afa57d1edf79067224b6d2a51ebf17c8b7ade4516fe9cc4a51dacb61508bf307adf701ef3b69b9af53de2682edbb9dd2557e79dbbd26e40dcfbf9))
(pk 6 15 0x1ef357a336ae086f05b0bcdff1556b4d5c6bf202313504bced937653107f15d61ee402f67b9a7931640ca5c8be3783ff37a7b35e02832f))))))))))))))))))
(br 69
(br 153
(br 166
(pk 7 16 0x45b513ca380ce90f854ddea3b76a43eb8c50531c028a630e0502ec8047ed663a8faca331cd7a7ec0a82a5b2894de9ca157010871d85e0efaf28fe7abc92da4b0abbdbfd539df305c62878997)
(br 190
(pk 5 11 0x2a88f26332aed63e31da5c7bdfb31316a8f8eccae5bf07)
(br 94
(pk 6 16 0x14519c87e7a19fc34457b6daaba43e861a7f57b33921d15d4fe1adbe69711709327a1ce5bef697133b)
(br 186
(pk 5 10 0xef41c7e3f87e77ec4f3b757b54d8515c1f32db7d4ef397)
(br 96
(pk 5 9 0x7c50f54152e26eb116956f1216565aa8132d9fb)
(pk 7 19 0x2954e4c055426b30d0501838ab86253dd72bbdaadc62955b434b20b619e6d615df67f2a85c8f3b9d02ce65dfb70bd8ed3a79a50650d4e1b2e01639711d88b1f7c6f4043cb54c8a4c9f24c2a9be2b8ce8c34b2fe663279cf23ca50fe3bf3bafb670e03b2b921b3d6a27e69d31dd697194f3541a0a65494c2a70526b38a67))))))
(br 171
(pk 7 17 0x9649b88960b393cf1dd56b7398e0a29577b8298e13d8f70531ee29beb0652e39db4db1194b6895bad8419184a5aa0a1aaf3a0c810191b2e056af63aa979db254c352ec20ab2577b4225a5c4ccf59a9dced5dcc7b619ca3896c204d115b6a5b23251ec643e1a02ed5eae6c3ed2e1d093714b92e9c9a13916427fdd90fa1ab7bee2135ae63b4b82bbd9ef)
(br 97
(br 119
(pk 5 11 0x2b916250bd2827f67f47d5d085754058ca4b7304fedc8749d1d9ca1d7309daf019777)
(pk 7 16 0x1fd3fb8b86a1dce05cc54ff534a439fa17aa45551ac20a22aa6622bab3c355c1576e615a3e7f02f6cf5d2ecd06c1434035d0ce813fd7b8a3192ec3ab98276bc5bf6280bcc6bbcb88b2e19116689b77b19f15da9fea3e611a2b5aaae0a0315741bb99dc8a179ae71cf15bf5508043297eb))
(br 181
(br 85
(pk 6 16 0x75563b7b6d1fe0ea72944c17fdce0eda2f6ea8fb089d076dfa8422e965d747392e78ed2e9b5d3fdcca985d752e3483a9c5cd5f51f8110b95dce786ffc9)
(br 95
(pk 6 13 0x777fae6c2133f99413507fb368937b612942b9c543859c5772598e17439d9fc61a55dd90d)
(br 145
(pk 5 9 0x53b9d3243e4e7dda527752898b9fd4c85cbbb26dbb1451c1b22d987)
(br 105
(pk 6 11 0x14732a18a76b05ca3cd4b3a90fa188dc8bfa1719cfa7217dd90fdcc85582e26a994b3a12d3d545456f8a1b36ea31fa0ff509750c1d54d4b34c2382c49461fdb9c5)
(pk 7 16 0x87c04a38018dfe8b1cf61b30d7cf4d06d85ce84754dfa01b3b9a250b90f86cea6c35fd1dbe5464acbbb2294e512947fa0d914685ceae70baf47e736612d12fd61490506c34ce06c35a23128e265569574c435862914a3c3d98d7958fd32d128e4b52a1c28a3a2b1d093)))))
(br 120
(pk 5 14 0x1541de622505c506d8b4394abcd1f4d78e9d90dfcbac4dda0e0d8ecfec5a062bffac5ab)
(br 141
(pk 1 1 0x97)
(br 198
(pk 6 14 0x62df2125c9328feff7d08a1a12589cc74d8ca3359e7f32d7e63a1aece8bb71054df5f779a5c5d44bbe9e5d51c32effd1bff4764e4db981)
(pk 7 19 0x45eb19c767fb56f89757776ff53fa15cc9d5cd0d5d2f891d50e94969b79a4a779e1bfa5d056ff4967a182fd5cd7674c73bb14b8c5761c09fe826a633a5bfeb43a5f12a3841217ca5d473ad5351a2a182a6d2e49f3fb128454dcd053ff7577b7989ceb27ce8fec779a5fe8b9555cca0a86f34b92ffe19))))))))
(br 153
(br 170
(br 96
(br 190
(pk 6 14 0xa75b07b193102ece75e11332d99d4198d32b9062c65047766bd136f03d7161925b135382854b7d60d02657b79)
(br 186
(pk 5 13 0x12574a2c56acd4ca4dccb6585554f7a62cbe0988246967)
(br 172
(pk 6 10 0xaa1537f5b51055eb6736a6419d955133f147b670a8337bef055de47a640b5a3af40f0467af6fb3)
(br 176
(pk 5 9 0x2f0d07baab8f7e535837578cb03d5c2a5c2f77a755dec796a9670fb3)
(pk 7 18 0xebd300fb293b4fe62654301e8cb51a4a5eca186df2d97fb1883a751fb297328cb0d244c1e2499697a801b7644c1effd61307a29bcfed9c2844f957a6533fd369e42af6ebc0ca2b09643cf70775e450780acb1e6463baa1fc48b2c82ba9adb5bcb665613dc39646632bdb0ce97aea0232c4cadfdf6605cc62bac3cfd2da2c663c96dd1fe245c568d)))))
(br 87
(br 172
(pk 6 15 0x175894352a481bcf0ce528692a5b525c4e6e5b3ea222d958d252ef33d431796d9d7141a0e17e815e513719f5c55d062f01ba9d4ba1932f2ac6daa9c92ea5eca53b3)
(pk 7 16 0x29c150483cde658829937933071a92435ea0d42da09e7a640ee6c5cdd2e097f0bd25655667cbaeaf34ba48642b615c51f05a77680ad539ac3cc1514679ed601526569797e535b082f69d54b7b07016ea73075c47b6a3b5d437992074f19dffe805370bdfc9b80bac77a0beb58639e5d01054b98e9389177aa5ef430ac7075b4ecfdb6645750ac3))
(br 186
(br 117
(pk 5 11 0x332bf3e85477e50f2da3f2eaa3f0ce4c651c7e99f23e3f41fe83b3ff96d4b394cf2d503)
(br 172
(pk 6 13 0x2e944674e6a50630ebe8c63f2a1967fa0ccaa52ba2f43058af399f0649e9b82418c12536a59cfc28fef94a57537048fc199226e5107a7831c18feb3b1)
(pk 7 19 0x5b4b832638f37798e6f17dd4b9f18a704f94ef1df6b14c415852e0cbcc791f1f5db1e4f2fcb3bdf2de62f9e523313fcd6cc52fa6657f017acf5bbed5710528f14b7e60c8eb8ab89d6efb20cce9f4fa6326a1bec8cda6657f27f51d663d997054defa104cf0713fcddf323fc2d620e3ff353aea754aef06431798cd531f18c7798f8fac7a0cf5923fc3)))
(br 195
(pk 7 18 0x79a742ab2ebc25ebe2eb37bcab50a90329f4e0c2ce767f2f584ff3981eb29761310549eb9869fc9a38f62833d675ae69d4bac84ccab399c1db79fda62686154f064f29ad7a59da6510666bc647fd9c99790a75ed337baa651ff403c5ec78a338af6d5373472786614d35d54e0e3f87e0aeb3fa5d0dd5acf34b89a1baf6e1b32d44ceb23e946707d5)
(pk 7 13 0x82017ad6628d73a6d5cdd4347a7f83a8ce09fc6702d2a1ae6eb2ff58b2296d3cc5b677782adaec5da0668fd9a2aaa5fccb7e22e0e0a59054ecb955a683f96de7953a45ab80152d9be87cc88b833c8f3594e82fd7cb839d41b8281499b6cdbdac3586a1bf6915ae0e7ffac594f5e1)))))
(br 95
(pk 6 14 0xd7faf45e91e45a8ced86c845acd2af5bc7fa1cc7b2c33a7f0818d28ec9bdcaa605a9e1859c4b90d02f5e0cc2a57b59bdd3)
(br 85
(br 77
(pk 6 15 0x8a6f358a4ca2c60f17cfb5e97502c3887c17847374fe571a5718cb923d4aba533da67f3f24a7f828699c0b144faf4a875d3b308668730b5fb)
(pk 7 17 0x1f172c28fa6eff26f0e0640abd1e9cb8263accde87ae3fa9477ee29fe38316b8a89bb97c8b543eeb14bc0405f9a8a20c8cd740efa6bc3812ae2f5d0b85ebb0f719e59b0811f47f3d4fa7243e9cbe2f67a19da80b0aa68f8bd24ae2fff9d))
(br 198
(pk 7 15 0x5e29c8194a955c3c9e5e3bf2aa61bd5d4a1eebc21cb32de877fec23e9cb23cc43dacfe163099cfac53c5febd39659ca43b7d77965677f97b918b07b90b8b39d87f0f6b10fa2fcfb2e8de5e57b182562dec63be85405d676ef87)
(br 70
(pk 5 10 0x6123c5e613131e9445c22fbd116b98eef877f9febd4f311af6573b)
(br 145
(pk 6 13 0xe4fefac292c51255db6149fedae2c3de77a2b5ce8e414326385198d90951414c78734e1869b97d59c158404cf293fa6f6a638fe9d3583f068e6b0b618a865a8fe3387eb)
(br 100
(pk 7 17 0x4ea182ae845fdc2a6a2f3e8ce8f8fd84fa35b7976e3f72de51bd49e529b62bb162f596ebb50eddec27949674c5f41aba832905639f2b384b902b0acd29e5297d20619d170de85e1523cf294a18f2b67438ac664d41931610678a625d2941b1cbab384b902a4b0ac8ee94296394fd1cba86150cde858c724a8f8fdca9444be9d9acfac49294ea59d31ca50a82a9bdff)
(pk 6 13 0x2cae2eafa86655b2c8cc3fd931e74b2191df6574598ac78721cde3f5a91433734618825647b3d6c536a6543eb))))))))
(br 97
(br 77
(br 141
(pk 5 9 0x112e7ede6d11710d7d9ec041e0cdcc3aef3c3f878b89ff9b6bbdd)
(br 177
(pk 7 16 0x2298c4a17a54dbb93e3e2f05f369e14537375d048b59e0aa55d172e22f9d3177b99be9b27b7d4aba2e0517ce9885eb8b0bb83677a77268d1a100ccf9dcaed12253abfc4c31f6386888dd4f13aba3e9b17da989e8141b7797)
(br 171
(br 89
(pk 6 10 0x1d5b45a97aa2f36b082cdb7aea158bf75a595d0b37d852f7adea727a9426102b79ad4b73)
(pk 7 21 0x2a8dfb1b12c82bbb1cfe0a3be5e2aa78bd8403eced7552a7eeda312ab8c3b53cfe16bd1858e622f772bac8580f7b17bbb1ef5bc5d570519a6d3d48153e9d08ba0ab204d5a333ea763dcc30b1ee62eb1cd6625d94bb50a6d3ee24cf8645db559310644e7a2c9a384c41f4a7f2edc1997))
(br 180
(br 105
(pk 4 5 0xc779b443f7c44efe97)
(br 186
(pk 6 11 0x29dbcbb167a6e622057547da27e75a30b59e0a844ec2a756bd02cbb46ebd0e9d809ae1d7f)
(pk 7 16 0x7b3d2eb20f6747b9f5c9cc7a562c20cf15c45eda33d647e17730de851b8842d8b4797332cd8b447c8fd2b47ccbb72e6576d2256051422af54a506c165f08141e2be105a3e3f050e80b5e86edef76536378fd4ed17c555ecacca9b75a32df9784eed47c88ecac9b32fb51a9c149f7c17342e90b5e91f6567)))
(pk 5 8 0x167776f844aeca5cb9abf1395c4e7e228f914b3be0caf55b9)))))
(br 95
(pk 7 24 0x529e6c64bb50bb0b9dd1e742d7f3a3ccbcc0d59fa77e10146a8de6e4e8f35cf73015e40a23eb1c51a57a3166948fdaf309ea997e835a0cf2aeaa2ebb5a27f25828cd3af3c25aba3cd3a3963055906d532dab0bcdcb9d0bb94aeee717c38707e2bc4162995ddcf71173176845ced41b9a2aaad5bf68dab91a4b7732d4c19)
(br 89
(br 141
(pk 5 14 0x12cade6f6da9a9943d5012252b43872c4a4bec2f6a0f24a63e603730ecf5d)
(br 171
(pk 7 19 0x14a9ea993584972506acf78286f92ae8de1ab50b7d03c556f7c4ca9bbbd7412536ac2e461e8e17bd1493c2c0694b181a46e2a992c5f36e60afbcd73c04147fb235d715978ac045e6f29551a8408d71a92bbdec740a2c6f754150ed)
(br 177
(pk 6 14 0x52be8127ae9ed4aba1f7329c36dab467a9575d79bc3c6f02849eba4272a70e576e6faa50f0349c09107a172b8d228761aa08b12ae5681c9d54c4aab9688252f)
(br 180
(pk 7 18 0xea7f02c8f83cadde9968dc07e1bd9e7b47d5dd6950f730ef43ab538bdefa4fe61ea3cc0515bc16ba1016a768a3e5945b9bdaaf4827559fd4478b7d150bfbbdc805aea717b45eee6ef1d00a86bbbc575cfe21989de6ada2215cdd1cbd5468850fb455b7e722f592df9cdcc8816df17829ec5ef355014f422d5cd0e2b95a111550eb93b)
(pk 5 10 0xdf5a83c25358b507c562412aab4468b8ba38731f68d4c6bcfe265)))))
(br 85
(pk 0 0 0x0)
(br 119
(br 81
(pk 5 11 0xb9842a31dd7138c5063f93efa1c09c9128acc735acef6872f1583bae2f0ddf79)
(br 171
(pk 5 10 0x5982aed09732e6726b3b0bd0eed5da7ae78bae6f9f89bb16bd138fd1befab)
(br 180
(pk 7 17 0x2df9c8094d662bd01df23ea9b1c1a8b4231b99be13b9011d2a816868c144798694e46d7b0f55179b6b814ed7103d635e82d8555ee2b407ed0698e6faed62acdc1e6382cae8cc28b4231222c2aa2f7b0b0c747dcb7b723f2bb982fdf012b7fbec2f6a51679ba10735d8f730b8ec5076272636f10bb89d8e16a8cb4298f6829dceeb8a1a387)
(pk 5 14 0x15d12821df566b31779fd5c66871172509d8e08bb592b7d713598ff16d))))
(pk 6 12 0x176e6b51fb22c63c7c4404a787313c8876f15f737c021931ddde4519ca7d79a2f4de0b54eba9d0ea36d47e2a1))))))
(br 139
(br 120
(br 190
(pk 4 6 0xe903f9c767f104141f3452e720dd)
(br 163
(pk 3 5 0x7f37863fa79)
(br 171
(pk 4 6 0x25c0e0a7d0f03d7a0dcbdb3527f)
(pk 7 15 0x3a39030496334d55bb18d3741399a02de66261dbe7240c54fe163869d15578a43a4a4507a658e1c8af98963f4ba0fdfdca3252e24c47757e9060073f94a890cfa0824e555a6bd02a3b87af5a683859cfd0ddbc20ce66d73faafc4971141be20251541c8a453d14a82de899a720cedf153f8ffdce7e82af8d51e5290eabcd7383bde7fd3b3))))
(br 171
(pk 7 14 0x1f2fa1f2536f60a03c0f629a56df92f6053598ea9aeb9c02f646750924ca4e1d1f15517f84e572525f7b9cb9a4dc4c7ee125a3dd8832ba0a3598e933a9b248cc067be844eaa1acffde78d6e70516b44c7499d4ddc45287a6cf7aca597)
(br 159
(pk 6 14 0x26ddc5a3bf5a75ac3bc1a6e4a79da186716f9a5cca7f116ab4354b89ca56a77b9cec18a2a6e6ebdee2061e52970d48b9a431510ed35e72536d773)
(br 198
(br 180
(pk 6 12 0xef43278298fd69bee5e9fc4e4ecf02f31dd0cfe165c112cdd36f2af5085df0fd1f570663f47d5c19b1a6de7245e8633fa10f)
(pk 7 16 0x6f390f016f89c553cfe65054eedf7431d369e175df6e7105ce721e3ac2916e7971c9a2094c5be63a4a7497dcba22621e1bda287ee6f879165debe0e2a18a77ba6c8a9b5d0f4ba1eb852e78a7e0b99492baf6c40f057392cc732a6d5628d147c7b7a62935750b9955674632e02aee25535587b9cd))
(br 141
(pk 5 10 0x492747a0cdcde6655d274193ba113a7bccca103152b3fdd7297)
(br 177
(pk 7 16 0x10c2e5d7b3f99536aac4497ba18298e651940a6d5628563d9265555d9d0ee53d6a30abb0e319708ff5a2a6d0c28671fa079e47d4683c905674fe0283e1a6d547a1477d44a3fee8aaa5bf47d8e0d81e7bd613facd798e65ee3d55870823d3785971d67ae640d29bd9499675ca1)
(br 95
(pk 3 6 0x4351bbc7e151f)
(br 77
(pk 7 16 0x1730482c05c90d5d5a29b2793c2c51958fe4a1a95ca6d087863a6ed4cb548a05494f0b021581a3a0792b8a28f4cbe63968a0e9b0579f727573294b9a1a796383abeeae15a151d515a97ce1c0a8a9b5532876eaaa9b7700bfa1df)
(pk 7 15 0xee9b07953358754a435c4d6e4550b03c32c70ed543a03e609cad2dd7bb7e489e4476562487a2994e91df77b05eabadcc27b90d5f168bda3eb7e0a83f7865157b5563a1042e51f571dc9f39d)))))))))
(br 116
(pk 5 10 0x149ac724414ff87b1666ab572b32f3db160a1a0334f287)
(br 87
(pk 5 10 0x258f4a3931ce4c5579a5a11782b7392868a2e28b4a6382d9)
(br 119
(pk 7 15 0x4f5c4341ac29e0a840b52b9d56e6054aee626df6d47c171652a3e27723fee6da3a5c5f5d2f8fb2e643ee713a945e21f4b11f83adf9e5cf3a054e7b9a4ac21e2f056389e7e35cc3a1ee4667c8378786eb35cc4e44a92fb09f7fe8ac5e7f0e9196a315f893c4ffe158bdceff47c7e9e1e1d7b13b98a10f86907059d01f4b143a2fda4e869c82ab47c7a7382b1c72262abb)
(br 91
(pk 6 13 0x3d86672561471a2f31deee62739d55fe1a0eb696aab3d0dec9eda5229f6ab35ce8439ea83ca395cf437b3d857fdccb883ca3e19d)
(br 96
(pk 4 6 0x6c6f605b89ed84f6a5b88682a1)
(br 93
(pk 6 14 0x5cc4e0bd5379fe458a8980554a398417d84d54e4348955852487ee663471e92d851290f9848a186bd82a19d1548466a98bd1f40e15f3)
(br 89
(pk 7 13 0x2949afa2a723922528b506721b54399e06692cf45872335bf2202a5052f5a2150d184e7f30552e79941f664f52b9ab73092c3f7a39f5cf71430d21868984435851f8cbb7e2abcc4f6ae6d109aa8ac1c10c34553c3de6c41579a186a9722edb39fcf2f3130a843e949fc7f7334d6b8ba4797ddb3c51c9865a54961fb)
(pk 6 15 0x3db874bb73917eb2c36e1e274dc4c5513fa03cce3d7973a110898ba1815bdb83633ae2838089fea10541d0d61b3d03a27fc07cf7373f3)))))))))))))))))))
(br 90
(br 104
(pk 0 0 0x0)
(br 158
(br 92
(br 96
(pk 7 18 0x8ca9a65d67f43046f67feeebc7846eb0aa3caa0a29de8c293dc236995ee38ae2c236d75aaa48e96f81868aa960ca5ddd3a7f225738a9b42377a373e06eb718b67188cfee761eeaaebb88258464bc8cb8ee3606b775aa8cc9a935758e5a3cb7236e3815d526aebfa578239adb8f3f8463499f0737716ee3a5bae481)
(br 81
(pk 5 9 0xae690f35ea6d67f7c51f4c80aeadb250b7a36d795b7b24af671b4c3)
(br 156
(pk 7 12 0x56045625ad958281c5931823d4d1f21fba48f6b9fe86151bea646eb323d4e5820dbe8eb8d8b5ac881ffc8881cd37ee4dd6ff6723ea60a870f52fd8fbdd5ce42cfba5aba4a6f5697a3f63d1b0091e724423a1bcca2e3)
(br 174
(pk 6 11 0x4c612c7a8dbfcf8acbf67b0b218f4896bb80b5769fc9c6c051b34beb8c01a9bbcbd0e641be4e57becb70057ab2fd969c68f)
(pk 7 16 0x1e6ab47ae3435b40ef7374956a2d0d67f79755b872cd25bb8d1b10c962a96ebcb0543797f96bb90c9656c5bb83641828f14311acde5fe8f08d6fc2dea91ec5ab95d0ecfc944bb8933e6e32191e0b3977fb11e87a7f21fc961a868d86947c45c6b680e55a8d875c812f92631cb2194556b8cab503a1809ee3c4e5c18d2b5728f1464e5a3c8d9c815ec47db47c41699a7f0e9efd)))))
(br 76
(br 152
(pk 6 15 0x618b72375996f71a99bd2c1a669e6a68948d1cc237153796e4f0a9c232d06b48dd7be5bb9ed83c8fd152dd64c5a189311bbef9bf1e3d)
(br 202
(pk 6 14 0x23ae2e389bec164b71dce2dc22f86ea43ba3aabbc902aeef90945a895148c21e63da3d7cba93)
(pk 7 14 0x2ddde8df6ba9a7161d2061a55f91b2df161d5d88dc7a966fd3ad9568508bbb4c8f2308ded75771542956c798c236ebbfa631478109adbbaaadf1e39f9a6b6131e46c35b0d2447377ecc5b9aaf3d9d7245a2df725b4cc4d515668f232e215557590f8d3792bc758dddf3477bc854a447c6f1611aaa492708e816c31d236e33a8bd6fbe63c06ac591b5b88e18f5d66093f9)))
(br 152
(br 68
(pk 5 10 0x118b4d6ef80321f58676fbad17a8728ded9a55bcd88c4d68c57a895d62d231a133d)
(br 99
(pk 6 20 0x3acb759cf450d69f3e3381d9ec20d8415ea3e40d8b11f6378cf13098ab96993e2868ce0f8bf1688a3a5b85baf8c3642e503a608b429aadb56f9ad)
(br 96
(pk 5 10 0x13869350b72891b719ad75a9c2dd148c68d6ad896626b42f0ddd86c127962d0db5)
(br 60
(pk 6 11 0x31646c743af6ede4d7513968a773de2d332dc124b236e4027b7d0e9a6d9cff711c2d019b4e619dce4128bd78f)
(pk 7 19 0x3149a931f3e14dde58dfa0705363d661c9c676f03c31c65b9632dcedcb68a9e54c07cfa589b98f7fa1c973a018ff43f3fd614e7f70b8e7e785dad19c3bb4bd90ace78993c2429b3527b5a2dd2986ceb20e425b8ac0962ab4b70ea53733d2e0b930de7cd30e6785c4d893ce453598366b40434df8c53cd6a9c349fa6e3087627193773383e16e8a7180a597e2d)))))
(br 88
(br 72
(pk 7 18 0x17aaf0ab5cfec3a220eb496f60cf15e14c0fb116b7cc7088d0c61aabbcb88a92824c42bd60c371aacf0d2190e796ebd34be455c713eb03d7181f559e260315e5d91b29179a555f55c07f8e0cf15549c9)
(br 68
(pk 4 8 0xbd8657826e775914696f0c03df)
(br 36
(pk 6 15 0x24f4703eb8854471316bac078aad31495351cc23a9888b4eea70a698608c4b7917efb9c4df45bb4118b5e451494c52468270c345a4b3d)
(br 96
(pk 6 9 0xc4121a00ebd117a86978c33680dd600612927acb7ce1323df25b057909f3ed248d59ec1)
(br 136
(pk 0 0 0x0)
(br 192
(pk 7 16 0x54ac4631657349aeef2635c8e6eb43ff089ae8d826a368362c5abcb769fb05315e98cd31c9bf2373c55693c8d8bc46d37d622364d6710caf2be6b3df4c4247225bfcaf1eab8a9e6a0315825747eb5b054aca723862bfdcf0e6782588af2b9ee8cae7a362642a98c0ea0f9f9e2ab4299c646c230d2a725889fd1f678aba3ec1)
(br 117
(pk 4 6 0x237d0f53d6ec15508c9)
(br 202
(pk 4 9 0x10dd42b0a847aeaf119a55578cf)
(br 157
(pk 4 6 0x189671bf2da198d833d33)
(pk 7 14 0x3ad82faaa34d6091ff5331f1154c816f89cf585791c8923d60db1f4afb0407c890188e9647c1cdde239250737b224067a3911ece69535b5e25193128d1b11bd3209d1dfe4b5bb055e0dff3ebc55305a2914e31125add83f425a8cabc1d794b7b051ed73c4c5513da2b16739ccd57bacf7d71c72228883e4566a9aaf751e520d511c79afd9e38c248715f34280faf12dd1f60c3))))))))))
(br 72
(br 96
(pk 6 12 0x18618e3be91217710fa28f5dd2a8753bac915ef917a48d6205068e83aec6e8f65c30d12ee36fc04a9d25ba3a2c319a3eeee3)
(br 46
(pk 7 20 0x14e1e5313592c7af9fabdb040f807ce76b75557cca8f4b3bff1f3c12c87cbf4e7432596f8f075f2fac51e338985eb76dea3439e35a489a593df79d4e4f0e9d4bf59c149e27fe35be57a02a86789be4161caabc0968ffc9491e4d7f8f43d2dc8f053fc7d973cb4872e022af9b3c4c69ecf95e94ebd577b115792578a3c7f88abc8f6633f38db1e42bd23da67f7)
(br 136
(pk 6 13 0x748daa9cb3cbfce7c4708e1214dfe2146d6a22af2550e79525438ffd8887421dda5371b2088875f36aaa02dff7a1d1146f1e0668754c7b6581097ef9c7c94b8a070cd167b0c325b1)
(br 66
(pk 4 12 0xda15929753bad85ed8b35050d)
(br 40
(pk 6 12 0x3e5f64908a69821d03b8fd32da6e23a67cae8a4b1192976e5eb1e120748ab8877becaeac5310d3314b396a0b11d8f0911e29a12b97becad1b57cf)
(br 64
(pk 6 14 0x38ea7610d004b6d1e9bb155a1d1336eda6455c574cc75e562260f94257a5e958fda7ec1d04816f2b114798ef50abc8323d568120e90b155aafc7cf13)
(br 94
(br 117
(pk 3 5 0x8711c42225b9ecf)
(br 176
(pk 7 14 0xea7cc3771f29d35a19bf66307e793cb70e8bff624be447aa58a98756fc29a4b3cb725db0699ec2fab2c5fc189f8f71d85f5082b835bf0a607d259f6e68c36c93f269738e743cf2dc5fe3f68d389)
(br 156
(pk 6 11 0x11f2b7b376cc60f915eec13e9edf71e0fde7ee640d50fed5d168d1b15e2ada74743d26eed14b7ec9a8af6fb8f4263c1ff717a364d454279a8c7c6c78ec913)
(pk 7 16 0x1530cd0e43fc90ff5dcee3d45eb3e5d635a6f72b07ca37533b866d78fea7cbeed9208d4ca38668712addbaf8dcf3a4d2e39f55a14db566eb1ed827d1bf794796792db6494ef28bf4bc32dfe41ad1b0ea0d1b8f5f20fac14dc9d4a699b768a3d3cd6fc7b06236843bcf816423595a66db3c1146db4852c236efeada3a7df9925be3dc7d3))))
(pk 7 13 0x1a6f355a575dec8d8c8c88fcfa18df87951e46ead0e8a609fa2baf5660f9081d6edec47b2c51f297c6e7026ae739da77becac532daf429b762384abcb70741210ef8d147773d5a0f8a6860bbb7d33e8245edf1c52f7d95abc7b752b7d0e88abc0f2d33e928a7a6960532171b43ab477bda292322993195f7a8f08f7ceed6f8f))))))))
(br 144
(pk 6 13 0x6fc373ec5891310c8f756246c06684323b1f921be56ef43181dbebd7c9bf65b13711d77c4d89eb18898066af5f30e3913756fb9f0077c88eb509)
(br 80
(br 156
(pk 7 16 0xc6482be43d26ad988ffb83d3f4958bf67d62ed45b0d189ed7268c58b46fd83e12ddc0fcaa8c348f86271eef1e0b9a445bdd8d66fb310d636bd4414d31bdd4ddb519ac41f5a86a19e7d1e5b619b9c1119dae2ce58f12d0c845fb16f84862b3931ddc63b91bc791f0592cde1abba116dde6a550e1afb5988de2ce414ce347d8b0ddba1fd90e855d6f3507e7898bfbd)
(br 202
(pk 5 9 0x992364f6fb927968718277d678f0dda3e691bf71cf07c6708db8c29aa8f907c8dcfd3)
(br 44
(pk 6 17 0x16dcf96629f938c843494cd63cd635868b3a1e9aa6556a89541aff4d53d706306f1e0378ff7f22dcd2c791bb51496ef698dccf17efa81c6713)
(br 196
(pk 5 10 0x73372dc865faab1017e2891a4d96aac417e473e0d8b4a60ce484faa6a0a8dcf)
(pk 7 20 0x21b106c1355b0d0ff20ab078f24b916b1087ce58fcd96b516e2246c57eeeb73c578bea0385b6b624c6ea167e60bcbfcdda678f3190a8edcf7e6cb1ad35f4d2be314451a4aeb1e2b763c8ddab99e3907a4b0afca6efa0c8b4861a2d2fd5589079a8c45b0393c5ac5a10abbe2aeffca66c53d6e267c8b4fa2db2dc616ee5f6d42467)))))
(br 192
(br 68
(pk 0 0 0x0)
(br 120
(pk 4 6 0x96ea1a21aa92f7dc612d0dd77d67)
(br 46
(pk 7 17 0x2f267c8c92230bc47608e91b1bddec246dd7d492231691b55da0fc8f5bb8dbe9c83455b554f6aadb608db60b9f55258e848a34d5e9181b3f69811a1ffa8d030c623e7e372f2af51ed39e208c1f4dfcc9ba1989686a2c59f8ef73571b57be807f7623d372bfe85ab7ab447c465b83efa2d31288c7bfecb3fcc7f70659896ee40d4fd5efa8dcf)
(br 44
(br 112
(br 145
(pk 5 11 0x5788f43db1cb9f23cfc46d31bbbd14c1b0729aaf63d8af51b2ddf1)
(pk 7 17 0x7af30d93b5d7aab47fa039fe8d96e09624c60d956b92ad031b155a5bb9afcf8da49c64c6ba3c06c3bcf89d3d2df7ae7f960a3d8f230a6162b7f8c8d87b5d545bae20755de3a7f8ead5e85337e03a14cfff355a6fe03b762aabe3c3635b691f0653a614e5707eeae31a3aa6b6aee6a884683abaa8cd79e2cb656494eaadaeaf))
(pk 0 0 0x0))
(br 94
(pk 7 15 0x165ac10a3a55e76359a1c54ec69359d2ad798a3d61fb4d6ceb98218dc87eb68fee16f551f5775bd9e8f23f7786bcc2a030b55c12fa1bf2bec13082451168e3701df4b72362d982b3583cf8333716e1a1d7107321f08c1cc96b8b08196478756e6f228a84663c3ab737856c15509df)
(br 112
(br 107
(pk 5 12 0xb6870a61d55a5ba183609d67f91b63dc959e562df424b7dc2995e797daadb5)
(br 105
(pk 7 16 0x20d9a874cd5a6ddd83cf87782dab9f1e716e5ede5075cfbcba631ee5cfad8e5a6b78b796788c59c8ebcad3f32d56e1b0a62b63d6c9af656c7ad8a662dfef2f3e7d11adb1fe68f316aeab5371ed75abd2b698a6b6af)
(pk 7 13 0x1596e7c5e4b50930ac13672edd25b50b4af9b83379ae169cd52d5148a330f2c28c7c1e5fc7ac26339c5aad06cb75822dc4abcd8f0b4d09b5274f2faf2aad0fcf2fa3cb1ea34a85f3f5429a593415fa53bad46f226e3db3be23f5187ef35cf443a4af8ce8a273e0e6f30245ad3018a29663d463f3d31692b675eccfb)))
(pk 3 5 0x8decb3c361)))))))
(br 202
(br 68
(pk 4 9 0x4c46a75b770254bdf022d)
(br 156
(pk 7 17 0x4b21cb3bfcffee20fdc5a5b03e9b83a8da1b58689647b1f2a858b0e5bacfd0d47ee78352497be1ed0e848d85303e027ff762c1d41c3543a3ec59ecf130867e224dea34342c5cf05134b0858b4de78f55cb4437b779f6e68bf)
(pk 7 14 0x437519c825b2dc79b965218e6e0df83eb04b73972985a776e4a6028db352ad718b74ce42f107d01c12b2c04dfa3f1f3c3d490861a2346c51c789f53b898f524b697341d02fe1a488c0e3f6825bbd8c4b0948fb2c469b8a6124a43a792df1e718b426aa019e52cbf3aec109df0bc61a497e12ddcbf5962359c1a9bacb11e12338a2e31608a41f7247cfb3)))
(br 96
(pk 7 15 0xa75b39f23ea43130d11cd10dd524461b66d326baa490dd56bdf1e0d775786256fe1a4c18751e4b022d268ef1d4c97646f1e1a63a11a378f3bc3a8f622dda53a3ec78756cb191868c7da89883c7a9c4e4aa9cfa5810bf6eb73521bbdbb7185a92451685a341ab6e7d63b05556b34068997eaab659976b503062ddb3309)
(br 68
(pk 0 0 0x0)
(br 60
(br 107
(br 81
(pk 5 8 0x23ce4faf89cb495e6d06c0f82ece6d349095ef2eb)
(pk 7 15 0x3d8155e2d01f73906fa428fc7a252d9c8b4b692ee0155a8fc789692af097cfd1c5782c4a34bbbacad8c03c7a3ad8b415128e45ab657f5199ec4622690e96feed0df9ceaf1683cb25e3d26073bcaf3dbfc3a2dc78b68f03e929506c29f503562d07fbb4c79a4c791bda1d9911b7b73251e50557bacb619912baf67349c84c5))
(br 156
(pk 6 13 0x18b1108b9c34f40acccd6ebdc3d3cc7bb3976e0c87b99b7b9dd54f2502dfef24948f118f9becad03bccddb8143f79d2d832094501335569ef59ed0e0575a1fb812bd89a3a7a121a03)
(br 174
(br 176
(pk 6 14 0x156cf1795ce728f17d73e5b95336b4a4a6d794ce746d43be810180502ab4b7753ca4a99c1833ebb61f60e56ef3ca919025bf716e0906de57d3d)
(pk 7 14 0x7590ec2961f50f636bee778e896407ee11b72c877756807ca8a06d6e40710fb4b71175eed14030e9681b34908ae3a80e9e2696b6ed56b9008e53041f104e63700a60853ee0a54db39a525b61ca0ada2f586ce828e6eeffdda609a533f2cd00d9ca0a608eaad16834aba08b47556cd3d))
(pk 7 13 0x2c60a4256059aeb2c69679473ada1ec643b76e07b9c6c097cb71b4b276d8e98b4d55a7a25adc50041b1a7ca5b20c510db97c6cd65b3cadad4578bbc2981421078b55a4334f51e3190a9f18b48dd6d339a6a299b587c65b4ccd15d07796bc59f2d3323dfeb733523dfe12ab48db9))))
(br 197
(br 105
(br 112
(br 176
(pk 5 9 0xf287e1d20c85bb63c0abc8379906f17d1cb9c3aff99)
(pk 7 17 0x1f836b6023acd218d882aad555b01fa0362db193522b771bbac16c13dbcc1cdbb490aac501d372aca671867d1b418769a94eaee7c29fe79577b6ee37c7e981b317fb1eab48d96e3961d1c66299f88e5875f13183a1c23ff082c5298365ba37372bf1a66462b669b2d543bf5c80ac6e0ab6ab4fa81e0e3a2bbd83eeb053f11b40ecd5c62bf3ce2d351cd2a119902af))
(pk 1 1 0x5b))
(br 95
(pk 0 0 0x0)
(br 107
(pk 7 14 0x1851459c04824c193fc57ada4d18f67959fb60979cab768062508c29ca87e72ef63c399bb480b8cda0665bcdedbacdaa3a562914c5989c7658b7153a0a479c60303fd10f3701fd9c6901055b790ccf)
(br 103
(pk 7 16 0xf2aad6edcb738c5a07d038da2bdefa3f3fbad3ca1d0131e0fb48e58460bc796c051cd8503fd36912bde41a6f111c788e62203cffd3eb1e51f388cd2bc95116d317cef32442690e95ec79e5ec09503cd6d01cf0513)
(pk 7 15 0x73ab846a9b083eaa49a91ff51f20703e5bfc560f3e08fb2feac13cc5a74779be28445866e073317c6a78c98fd9cae0aa76d73bc9ceb7e9b83a094f8fb5bfe7c14738b690b74d2bd2a7d8a4423c8866578d5ce0c8b7e28f3e2df8a3ef3eb)))))
(br 117
(pk 6 13 0x37e2d23df481d545db989b41f55099a1f5c90e57c7855661147d0ee57898b7791f570e915bfb3679ea5c4c1695eb3c3)
(br 107
(pk 7 15 0x3a5d8b4af15f35b567167756d262f138f1ee74dcab6073e2ef538542379838b4af003fcf53691190889de95fa579f1a6654c45ce114e307dcb480e9c68b46af5985852e7bcf681c11c94cd371091f3295a99c61111874e346c47bca71c5c7816c7a0cb6688f11fb3846f4c5b299c619f10471989e563ecb0ec0ff76cf)
(br 97
(pk 7 15 0x18b614afd137b2e667382d0e2d2550e0bf7687214c8fb2c1692c8fc78423d23f9f39fa26f8f07d542560cd0e43a42ae5799a3f35e6af0bc5f6df825751479f3dabc7a4a90acfa2895e7caf77222104befc6c61f18b5b4af1e59b63e73e4eed19f5cf)
(br 87
(pk 6 15 0x47c46fa8a1f55533e7e789a398cec22ddaea2c6a982a2a8dd73c4cf52e39f2bc05167f7)
(br 77
(pk 6 11 0x119c7377200f3ff4af2b8725791057c454b1ae33b3419b9de6eec24537bda3e51e69eb6cf)
(br 120
(pk 0 0 0x0)
(br 112
(br 157
(pk 5 11 0x12446c3a71cd058b4920b18b1db849675980cd0e935ceab03fd61)
(br 177
(pk 7 13 0xac7b5fe322b997397894a6e2647365f3ff5a42323d1f12db388a3eaf598583a22690a91eaa7d10a36aa092594855cf78ff2bd5dcf8c8d3327504a1c79f4af7759f5c40e91b39fab301ef108a5cacc4b11b23f17f532de0108d5abbff1e1a52d579c95633a0735c462c8d9cbbfd598083aab8fef1f56657a5a2812e3dbcef6203)
(pk 6 15 0x39cc6421ee3d0ee99c6738f03ad4719237d3599cfd23caf047d4feab95e73a59f1834f19e7ce48fc795f3312bf4af239a58620c853b2e673a47c2a89457ee8be604ade79b14952a03)))
(pk 0 0 0x0)))))))))))))))))))))
(br 70
(br 144
(pk 4 8 0xee47e3caf2f107de8756715e9f)
(br 92
(pk 5 13 0x1d50c5ab35b1b3a5c141b16e3d7566d4486924b23c777c1e65)
(br 214
(pk 4 7 0x1b5d40fbd4cc0f3289949adb32e9941f8b)
(br 174
(pk 7 17 0x4c46ea5d86663bf6916a76884f677b25338e5dd495af6267ec2fe1fd8ad4878414df974b106c584ff6125ccc3648a3eac20e88b21b56f98bff70746b6d0758b06ed416ef331a30c5b4edd43772116bf8fe86b3e123cc5ece1e18b20cddf6e578241f75a60d31189cad208261a5f7c919bc405fa13f8261a5f7c29b030cbbd)
(pk 7 16 0xfe2e86a3992c469517bf8d445efe59dd2537a3fba4447f1ddac5bc97c22c5ed320b0bfff8fe0bdfdb6cc37d4e237f62de5fe3a4c59c3750d0532af40d1790af414bddf138612af)))))
(br 94
(br 80
(pk 7 13 0xea748ebde5f3f3a910240f89b1746f9725c4addcaf0a33f2beac2d186577ccfc79de9cdd22d0b72aeec7abe7a102285473d25be26f93d90b4c74a8d5e00e9989eedbef9c7ed01600f66e38985a18d331f88d552ee389e3c5c237c89b037f)
(br 76
(pk 6 12 0x1357b0ae9771e29e48c7878d5b7737d3320610faa89efb772b48dadacff20d5d62c078d4bad8f4978f777f3ba1)
(br 88
(pk 7 15 0x3448dba95d6615331b7c8dd193cdf3f11ba36b7cb90341a122267bcbfc8d8af38cdeeaff71e8c5791b6f95eccfc744f7cb206c5abc5faa98b46dbef971d1e71c8615b323c5d890ebc8d74753d8b7f)
(br 176
(pk 7 16 0x38e4181adb061f8f2bacb0fc1916e3c33eaa46d7407c1d3aae9c8d716395dc7832af07cf041b2c718bf04e3d87edd892369ff21d2e5b39de0f59cbf71d3cdae3cc10a604cdc0c657c0e19fddbe5758999836aba6e3fea46d9c5bfd9e7b8f8f6117)
(br 144
(pk 5 11 0x2e8241edf7cb126f8b9330242ed361c7960e2c63c1ec4ccc3a4217e97cc313)
(br 174
(br 72
(pk 5 12 0x7198e7f43bb87f6261badde55be4b109fd252c19fb3aa898963d7797)
(br 192
(pk 5 10 0x350f9f7f4dd54c2abbe0f496ee6b7f614955c483f7f832e7968b)
(br 152
(pk 7 15 0x1760b61dbe6f77ed68895473b36d6ce97772b8bdb5d32b43af24ad6edc9de95059acf96c4bcccc08c96bb0eefa6643954bbb9f85a950787a260f724311ef81e7389b3e3122d5daeb7c1e4113ff)
(pk 6 13 0x7398c3c316bb3907e2df8b16841f8322d6b0b7a5161f8322da3ddcf147d5edfeaa19c33f3e27bb99933755d05b0ec241e2cdfbb407da06b0d242fd57a8ea5f9041ee77d89))))
(br 159
(pk 5 12 0xaea33c8a3698c6458322d1a7f2b117c841df05481fcb68631d)
(br 183
(pk 5 10 0x1fbe4acf93a474844c015a5e399505eda39bbbe5fde49ef95f)
(br 153
(pk 3 6 0x35a8d087ee5f217)
(br 181
(pk 5 9 0x22c842e37d0d9b169ef91777ce496f9774f7f79)
(pk 7 14 0xfc9989ae8e5b48ba82373c4c2d0958d69713206da42eb463b88bb39e267eaf13ddd0ecc0af4acd3dc831aa90336869035d429e998d6e5f2163bf59478b4ad38349697069ea54db0df2ee0d67bfbc93c1236753cfb325c110d5d43663a0edd98f6bde2df2566f89eaf6fcabbbc82baf2c35fdf2f2578fe3f562bdd68dc8870db)))))))))))
(br 88
(br 190
(pk 7 17 0x26579958188ee7c29df5b328b7e4bc423ca79f7f8fe4795788db8e79fc395d4573e5d9e23438b6189ee5b5d49f84c32a874b2ea795e26873d255850eca39f0f16994869247af11688ef77c5f5d11ed132bca8dc72bc73e1b32b7d7a4b576c262d053168796ec11a7f09)
(pk 6 14 0x8c3a349686da9ef917a1d1ada31836796f216c6b09fd3db5f229d9de4aa2be7e5795cfe998fe9ee4afff))
(br 80
(br 198
(pk 7 15 0x1c6520e6b64f9fc7f14cf72f915f6a254aae88554fef99f8f37cca3b74cd3cfef969e2cd10a8dd9133c6517e0a120da11fe35e9126f84836848dbe42a7e7218f6ced6f9399eda455e024513fc3451ea481f555d2677218a9bf93c7a4ae99703)
(br 174
(br 152
(pk 5 12 0x16a09b0a5de4267e9654d4e231693e9e5388d3c53860d93d9aa07998c7573d77)
(br 157
(pk 5 11 0x13a132f42fdec59d33e1a5cb54b09685337b4b98b23a3013bb4e6f9ae12d0abc9)
(pk 7 18 0xe32bc5a033232bd81a2b8c5bbe3add25908e47a51f75784b5d8038b45cae1d4e58b2266618c5b47d251be22d0a651a59d7bb58c3658d6ea2992c22dadd3dc7a877615e2bf17330dcf13c46977b01b9eff6fa482c4b46777fb0c94dd96fab036fca98ed1867b29aa131c2d0b9141bdfeba65539f38d567fc8ba12177c93)))
(pk 6 17 0xf93e53cb5799b3194cf7971ce372267557b6909fc9e3cb8f333f93dbebaa4ca422d099b76771df27243496deaaf09)))
(br 198
(br 76
(pk 6 11 0x3e40b1a29da299e5863213f97a21c8b0c8696ee298ce1afe25d5c1ae34487fc33355f93baebcd24960f2bd3f8f)
(br 174
(pk 7 16 0xfe4fb4c8c7a0a213faa875a7be263aa399ddcf93e4b7f8dadfd542bd370b9c64114c6743975d7ba110bdaae10167e796d43bfd5587af254676ce1fcfcf2f7850eff1acf1fd4eee5d97666088293f76b8be4fc2d9cfc412ec570d41f2ec5f93e6773edf0eff8fe9e0d6faed08676ceafb43c1b3bab8d3e7344a66d3f9)
(br 62
(br 156
(pk 5 8 0x4f391368995d4925f0d6ce26844585425a122c2cbe3acfb6f93f)
(pk 7 21 0xfe5e87533e0d119672925bf93e86da1e557b2ce529bcf32be40a92652598b6fab994976cafb7081a873ccaf99579005905fd5431b9617cb16f3de01e23869e72656d79223f8164f8e436d87a7b6995f222d5db76717a4113f6d0da26b72f92bece5e5d5515f3f06579538cabe8789077d3d094edf0537cfc44f93e69b70c63a65ff))
(pk 5 12 0x40c578a949c60f5d136f81e18d3e0a5ccf6f95eca7f21))))
(br 174
(br 92
(br 96
(pk 4 11 0x8c96267dc60e6b6c0d6775aabb981c95d)
(pk 7 19 0xa61fc17b8f5c62d26644478d73769b95f46aa05b6ab043995e8f1d68c0f1557c953036b6d653b673906dd5255b078aabe451e751fdc54c8f773f7c9548f7911e45ce9e9b56a33a4a3a4d67e56a37296771747eff14ce489b5065bf9460630db7657a3d371c7de3fd1e81f69fe1cf022e57b7466ac4a1836e7e4e97c883ba99b67479feb05b38361919ed4bc5f3b5c71cb037f0f))
(br 46
(br 152
(pk 6 13 0x31f9b5a23f7fa28c0c534e7bb0e835539161711fcc31f2792187be30beddbe962d971be840ba2dd40e72c0f761d62df3dc1b)
(pk 7 14 0x3e618c0c968b0c4bea75ee0b397eb2fa9f2348f7cdf7760774ea3a8fc1f73ed640e33f4be42eee91ef9754947e3a5d5f27e7a5190b0a5e6a7c8ce1b9e6ec1b30a585a5d09df0b74c2ff9574bed3b8ff3387b3992e7899749e1def9a81184a47c300ddc0a97be3aad1f7dc7f95517))
(br 64
(pk 4 8 0x133867fbc4c23d4508977bb553fcf39f0f)
(br 34
(pk 7 20 0x1119ba2d7c91e20395f97c26a5db8dbbb66b25ba0663d3cdd35e4646d92875337cce9dc96af12d5cb06d908f555f353b505db5d4c2efa64a258658744b339fe3bd7caa83e0b4af7ce6b379ecc6c483d067d4cd6dfa6e4b9e2e26c0c2312cbb0ea6ea323ba56e83f3c39bc56a1d2be2c3c208ce8f10f99867b3ef91316c5a7757afca3dd1325babac37037f)
(br 76
(pk 6 12 0xf921a492f6847dd551ab387f86dd0f2dc37725bfa5dc70f51442daffd45d837c9fde50264b0544a67f33cb068a28f0c6421b)
(br 144
(pk 2 2 0x3e48f)
(br 120
(pk 5 11 0xb3e34fe468ee4531f6efef2b45850c29837f226672fe18c18c363a7c824842229ed)
(br 100
(br 107
(pk 5 13 0x3fe2c4484094f5d84ad06d8914d3dcbb9fd8666478c28f3445e23617ff91fc12a31d)
(br 157
(pk 5 13 0x1775c848f1fc8fc5b7d7a08fc5be6b90a2adae2ff25e10bdedffb38b56f8cc96ffa3)
(pk 7 16 0x6c0367e57e63ca56b7baeb8cd41bb50240fac106fe423778fcf2d68f24aeb2c106ce4f7b3b5d185f11aec5a44bfc6842669e8f51b9216fb442aa8d5cb3958b5cb7c0b426cea368ff84de85a51916ae7e007df0bda2164511072125f8af33f11ffb581795a3d5e743f779e5ac2b47ecff23453ccdf21a451c8748c1deec3fe0df1986bfebb46eb673f05316a17f)))
(br 112
(br 152
(pk 6 13 0x13a935610fe3c4843f614b1e93a3d5d03e4c7f6e0357c5713f36bcdd0f23fbbdc2baec82c5dd0f243745b6a2f7b3d258da437618a662c3a1b)
(br 105
(pk 5 13 0xdd87effa3bac218caf2e87eb8b5a751e754597a57ed6e942aaf92a9adf2ea1b)
(br 107
(pk 5 9 0x3f46478daff4dc36dd978884786caf0a7ecba87026bcfa1)
(pk 7 16 0x566f0cc357c4a32261c6d0b8a68f21c8b0d5f1232b911695d65ae2843a319067461b0a6aa3676b5d4790f586b44af4356d265af5b51e578b49ba2d54168a6e7d0ce8ef4cb6d23d3a0b00d476a557b31900cfcad46e4eac5e14b0757bcd45316a12a62f555e8120df4bd9fbe4e7c1ab092e74896cea988f22d46ba6143d2bd793d))))
(pk 1 1 0x9))))))))))
(br 54
(br 170
(pk 0 0 0x0)
(br 152
(pk 0 0 0x0)
(br 120
(pk 2 3 0xf971caf)
(pk 7 15 0x59de5a2b656415d0ef68b5194de48f20b584b27c445ae43cbbdcb67224833cbf914b0b8e151188a8d77a8533c2d2fc824cd81f1c7929088b7fc6290a9ac3c3bf203fe54677e9570c3d0a94ba804f49aca6d42d2fc3cb47ba35a087f8d25cbc854be27ca45f9e584f94b960617b44a67976a1ff23404147bf8e797f2e3ef93dbe562599455d55e4f0a82c299e5fcb0ed))))
(br 152
(pk 1 1 0x21)
(br 120
(pk 5 10 0x1f205b7c4635b4d16d2bc88baa42a0a0a8d6def0692cbee3b6d1908af87)
(br 96
(pk 5 11 0xde92bdc743b69b3b09b3b6b0878b7e42325a7c71c8be2a32116f5037e5c75db665)
(br 92
(pk 6 14 0x639038d797c5de57752b2203dc7792fd1831b8dc87412d6b3d0dcb6854b4075ccf32b8f2a871ed3340e5d23c31bde6a1d6639eaf)
(pk 7 17 0x7cbcb9b73dc708f2913ae7c5a5f1a056186bae46187c7cd43c02b7a341585d4a53c3c0f7b11ddcc636bd8bc84cc672576e7abc1790cf080e8fcd479cc61f24752f8a97a1abe4f9e3bc908ea15399eaf3d1e459d5e81d9427a1578953588d03a6eb551bc8d7ec16bc87b90510bde14b))))))))))))))
(br 106
(br 76
(br 166
(pk 7 14 0xdda6836b30545f17c1a6e238c72f8796a2f6996e2383e196a9bb096e86b36c3ede0ce5da8bd64f48681fc98fbd05444b7338f34ba561ddcebd678c4399d0e48d6a5d8fb21582d66c7f72fa3e79b63d3b)
(br 174
(br 172
(br 104
(pk 4 8 0x46077cc7078f40d8f61c67)
(br 66
(pk 3 4 0x88f40fdf5d)
(br 94
(pk 6 12 0x7aee5b9feaf0e75567b09046eeb2b6f221c0bb88eb6836f116aebe3ddf34533c707b0e0975dd)
(br 189
(pk 6 11 0x16e26590789bacb7df1d57548996ec72c899eb44265f3dc19165bc38872b9d21d35ced6019927)
(pk 7 13 0x136fb12198264eb70ae3bdcb708dd627a823bbef98ebb6c26df4dbbba9d6e9e8270177dfb209f1c4e576d4c9c7051e89d126d8322ec892badb5c92ba8b2fb456e2b9371cf3b2efd7c38ef5cbe5bacb35e08c0a0c0228d70aeca4bd91df4dd3e014321ca43609f7977146ba1ba8f23d7b27df2f5e6eaee871e9f2ea87495dcd75d7498b7d1eb)))))
(br 177
(pk 7 16 0x7737da83fe4041b7bd06dd0e9ddf4d84dbe03bc76ffcf726dbc0bd5f7bdea3af260f1173fb43d71dbf0c569b89c23cad68ede2b57eef9df4f8ce31c029f4351cdaea3dfcaf74d0e6f158ada70f8e3390da66f24836f2e9b6143dbbe4df75b37df2ba9feb)
(br 66
(pk 4 5 0x2dcee5bef9a40493fd65bed)
(br 202
(pk 6 10 0x4fedc9f759a4572111ef898104965d6837515e983c27e0c4c1e137bb2597fa1c87d2e04a5d67df5efed43)
(br 157
(pk 7 13 0x113793a8fadd4eb2c88ef331f9950bd746f0bd46832ee6b33097cc3908f26256b25b8f687b3f23d814b8a22384766336e99022886d3e7b215f2ba6dd4b7293a930790b783793931f83c36e3a576478b3ec4c4e9b07ccc2731f92dc249febdf)
(pk 7 11 0x16e37d493e69222dcf422c09274923d6e2903c5127ca43644ffb531f93e4c73ac11fe7b90c38f4870ad5fbfc824c71e9dc5f110487334f5930088cae5b96c36e4ffcf73ba5d3a4ff5eff5))))))
(br 66
(pk 6 13 0x9a664f93f51093e5b81240c3a999a4b727b4558727c3bcb265f555d87751b554b70b0fd7d74f1a127d8826efb305273b38e4fa661b)
(br 60
(pk 3 6 0x126fa6ad86ddc727)
(br 48
(pk 6 12 0xeeab8e6913076e84b7311885310d0a9a38111d54ecaad32dc8f4f85ba197cec984fcd1f8c87024f9df1ecc1b)
(br 158
(pk 7 16 0x55f92ece7c05f24cd23c846b0512ab9d8e73b04cd27c4fa3c095894aa1dd1c598945e9b288ca23a1b62da6c1484ec8f71c874b91e63341ddb27d3425f28643f7de10de5f1739bc7a873b5921b8fde6926a7b3)
(pk 7 13 0x2dac887437473c6b6a68fbeba76218545b03b564865931de527af7c6f0cc984d986d5bb3df348da3f47d5dd6015f5bb302adf47d5e1cbe832676c41498d993e43be2643998b24fef8bf0e63bfc1317d0ecf7d889f774390cb30e4c87ba25b8f2409be0a869b5db676b7)))))))
(br 174
(br 112
(br 104
(pk 5 9 0x993482487ccf359f3edc963b0d90a6e06c8477659af87)
(br 172
(pk 6 13 0xff63f4b68a472df5ae8f3f62f572d5dfacaf737395ddd497cf43d2584759f58d2a8626fb57fb72722ceb4c9bee67d11d7b062fad91b437711aea91bd7341916aea9b187)
(br 87
(br 166
(pk 5 13 0x637df29a556a55374c9f4d7a6e83620dad9248e4b)
(pk 7 20 0x2722d0c464317bb84b24f72706d7ae92fb6bfe0eab57157fa582e08364b3dbcc0b576b4d2728de60948f3edc7a4e0deceb6d27714e0f8cee0af8d8836b75321a4ae29a5b431a64cc9b4959ab6a72ba6de9593a100fb82b0524d2a36306705247db6923d77095ceda69be82a672a4cd2983769beb48d2faee5bda94e95799a45bda88bbb3483e98c8e1edd))
(br 99
(pk 6 16 0x49416ea04a473db82dd893dbbbd72fdcca48409409b577238afd367cc79a4a8a120d988ccb545eb10ca7e57ae9e72b953738d2b9b145238a3bbf5cd)
(pk 7 17 0x3a55dc5d55c467520e4cfd27265c6b510725b4ac6a995a18a950a735f1576e094967b3145b6e718f9924a3caad48eba11d6d373a93188e6bc7eb6c6e658d37138a36b4d2c72571ad98d9f0d6d29541ba84ee96ceb3efa856fac1b)))))
(br 104
(br 87
(pk 6 12 0xae4abcca36dfa4246c22f15da2991d6465eda46f71dcef6ff2154da24c66aa32633b7df44bb670489a67c5c1cd095ef4faae57e922c7a76b9d9)
(br 85
(pk 4 9 0x22b6b210773e49acabfc991e2fb49f)
(br 91
(br 172
(pk 6 19 0xff73bdb7c7e565f01262310c998e92afd44cab93da9b1b4deff22d5c9b7feac83c23574aa6d3e3d5b)
(pk 7 19 0xd272df2623111c6234da4874123d610997e67a8469913254469b4908a6d24a3ab1f847fd7309b4c327d6e689917b7cbe4df41e294db0baabc9a840738d357a2e44babe8093079be0909b7ef56d85084dd6b86fbd53663674b97f7ca3b9d846392d481e4231ca383f056ccf481775e0937efa3cdf6133ed))
(pk 3 7 0xda234911021759))))
(br 172
(br 100
(pk 5 11 0x4ea5cb72f84714b99be14c768a1a6d76d822b6ae5b0599dfda339dc4768a64be9f)
(br 166
(pk 6 10 0xee43eb232dd64b6860a5bac91da22f9bd6cb7055d18adf72eb9df4f46f2dc6f4cbb918f923dd490369262338717)
(br 66
(pk 6 11 0x153ae521e6b94dab44be37589c8a4589c0953b5c5eef2417e8da0952a46e7c1404ade1c7aee475d)
(br 153
(pk 6 11 0x3aeb8f895d76d871ebbc4cf32922dc72e89b8e723a6b94c983594cc516d48fdb5bcb7)
(br 97
(pk 6 15 0xbb85c2e3e6eb6b2b3b9e53a04f595ef8f6b9f4955679993af23699da1d35d32238bb8ed9c1ccac8b870b5ae3b86e9a5299176fb443611c242a1847ba9b)
(br 87
(br 105
(pk 4 7 0x4584ee7495d6f224b7)
(pk 7 15 0x491eac69513ae52bad136a648b0f5c744bfd062648ba6aff112b38395b26fb6bd80eaefc5fed6eadb5c9579a2da2b715c4dd5a2562e0ea0ca76b8e5728efadf0a223b23259be8bdfe0a5b8e8b8b7747eae395caf5e119be63a4b69ad3b5da2522dcad35f6c66d4d165ad3a935ca657ac8a0a9a527dda7494bac04350541ab688134ca9f675aeb44155d8cb76f))
(br 99
(pk 4 6 0x5219ac64c145bbbf5)
(br 77
(pk 6 15 0x21a28633ab1d9f02ff9f5aaece98ca9ce0a27412d97f86697da9b7549df04ea38de1357176fbff6ba8bbb5d52415ee558e229305d125fb82eba9f)
(br 75
(pk 5 12 0x98175bc327c9b5d13ae9921a2a905688b7054b80bbe620daea7e556377)
(br 93
(pk 6 11 0x3a9245ed44c5bdd1c71323f45a93498654f7c20cb786aee391aec53a975d5b475897b05071b12461bb93e920b3a4188dce1893bae3c595)
(br 89
(pk 7 12 0xadce5b8a44eff4a95b8ee7df24aafcade622b43b2a0937935dea1dd165447be9f39c45fe6f21bb84c4675f66b1efac829391679d7fa4cae94baacab86f0211c505590448d2e0ab20dcaefed)
(pk 7 17 0xa8f3e832dd66565c042593574911a6c2623590502e4eaeb79537ac7be315abaf73a8080517755d4f89ac7dfcc86df28e4f8cce71fab845752619336465d4ef6d112dc8b73a0e1acbd80737d8646e3acefbb93e2cd5c04c4b72776540ba0dd53771c1cc8c6d4973ee08bbab8f5c23757fab98a6cf766e960ad58fe84c5))))))))))))
(br 157
(br 87
(br 189
(pk 6 12 0x234198a0c15d29aaf976d9ed0608511cb22f96e8416cc11d7616ce0491b225a60559599137a8475ae0a2321fa97df05ba0e66df29b32b7cbe9b3de93)
(br 77
(pk 6 13 0x13094b97c62df55129ab5074eab8e9092f92e69138392f5c0b97d744613168c5d11d1ff915d4b716ae91f2a11baae93e4aefab1745ca3cd)
(br 91
(pk 6 17 0x23bdab90cdc1d924b4320d5c8dd404c91985a9bdd04e2e31957c930461263be4c83997a4f9a55fa4698b825fe836147879848b99fe964f62399755d615f2caedb)
(pk 7 12 0x850f9af624f86605798df425893255d1c1b052541b2f91e422d415a7b3df7ba55d0fef9c10cd5ca6a56e9273a21a3fb25c62d78b839db04e0e478bcac11ab8b9472097c8fa36ce3678311dbe26c3d2184260e56e942b7))))
(br 66
(pk 5 13 0x1ce0aba5f2dc8a43ede01ce2506c2e627527e74252e25ef56a5baf9658665247026660fdf)
(br 75
(pk 7 16 0x3322b5310969af459b323c2649ab1e2859df31c24856e0a2e07f97e0d947c3bad6ce4e88d2487c2ec20bc551d90928c1706e52857fac75831e73eb0926d79d624d53711ded714331c2f1297f7d3e114bf06c13d69913e97df9502ddd712912f82efdb)
(br 202
(pk 7 20 0x34c51392c232df4995721b3d3598a0a34e5d653bd67ca65de426959272cbcc088f2a0907930b6ae3cb10f5e47139719d08412b2f60fb32cc6e5bae69acfe8044e0947c52293e0559459debdf2192d6c2d09fd1380adf5b1ca33fdbe0f11d86283c84a5447a7f7c0c1825c54e89bac1e3dd94d82db2f9d60dcbf0713e1797df6f)
(br 96
(br 89
(pk 5 12 0x1d52a6ce4f9e6ca184791abbad4c337f81189fd8a6f59994b8dd69e665b3db3fc334b85)
(pk 7 15 0xf60f14af9084f91948092f91d4cb8a0ee94d88e64952fc316e5f92594d96537534b82eb822b2121e261776647812622e862965fe478f6af8525641f33019b1d1499656c1e9bf7f2174b93fd6184460f9ccc30714fa994d29518121e0a04e4fe10519ae28aa9d70250833459bb6754d88c17979516e42be47))
(br 120
(pk 7 16 0x2fa28125fea31cc56463a4a5f5ac511c7fd931d2e5f45f3170465c045b89d74c4439903e02c5e4e42aeb797071a8e5f1709c861d984e12c5c4b6bcb7975d61b880c5085332eba0480f5f32e95a28296e4208fc827ace8278aba23d9950c2ba27226f7fa8c241198bcc245c12e5f71a03c54e98fc883f6540de221643ec75907849af4aa1eb)
(pk 6 17 0x12e51dec465d7c93247a232d32fa6e95217d23577b8a11ef923215b974beb6de25c8d27ac1985)))))))
(br 177
(br 189
(pk 7 14 0x5eaebe563aea37382f2741a7c21224b439ed5c878e57ba2f05b60a49f2122971782db0f3adcc015bd4233fa70883c234e9b9bea9a1c962f4d85c16dab0c78a2351bbca5ce8393)
(br 196
(pk 7 14 0x8d98eeb2106cc41d314d88d73eab6312244c8ff91f6e6bc4c8e71ce58108ebb065b11da666134911bab8eb656ff5705da4aea334ad931be5730bf72747ae3ba9c7752b02b9f5de823b4bd8884723647d713b5dec47be9f)
(br 92
(pk 6 13 0x4511758bff8836fa6d87bbd8288d58877c55bfdd20bb8e278a457b2b037364418d0617ebae089391e75b0d73f0789b31fba6463a1d33241d0aeb69)
(br 77
(pk 6 11 0xee971061d048b8f629ce3d9d1a2c73e5a33a7b421be45064c9563a1e2c302212aeeef90c5f245a3c74be10b82db)
(br 89
(pk 5 12 0xff2b26924cc5e040ef1c5fd4a3ad823436bc2771dd77ca38ceb3e3d5b8a2bee87)
(br 87
(pk 5 10 0x86b9b45fe3ac2e77b2d84eff118eb0f5e519df6dedd7f7)
(pk 7 14 0x1ad3662ba92022f28e3d1ce4d87a85c424d780e1b637dd1e2b52ec23489d84c4d780dbee38e7793610498edf220bc18137a4a89cd223b082417ab1f89c476134def5e6884ddef62ee387b58c8c5d744e0c13dfebc92979ed470469b5d31c5ca3b8e112f94cc049f5e8317cac3345ce975ccd256076d42f750edc5)))))))
(br 137
(br 202
(pk 7 16 0x6bc9caa1e2b40b34e1098e93e2fae70633835e4e54a39861c671ef5e212b94bbc875669262b13f2ab6c3bea319fb8575dd371d06841b93e22936fcef59be230eae8487d43075b6eca536afcdf5d13295f518b1a6eb97c9feb738a55c5a9b7916f7cfd736f)
(br 92
(pk 6 12 0xb50466fb36277c2f5dce119be17626b846e934c47e5d7f45e17ba3bbb0c3ab1534bf7010cd3aeb2fbc8235775ef9f8e8ec4f743932795188e870cda646eb69)
(br 96
(pk 6 17 0x6f26eb4511e2311eb92e3bcae9d56824096f13934da488cae56ebee2b8497d6ff23ba1c8dd6198b84d3616ff2eb0bf4724e26540943a1db)
(br 66
(pk 5 9 0x2b8bc462388a6615a670e539de1df4f6f25ce3d5d17)
(br 72
(pk 7 19 0x5d4db9d6fbb36e4b1196e973b9316e7a2baa6ba97ee138ebcfcbeef79a8e5d75dd6a4c77134bd71f97dbc216b4c958432e4d37ce7c899ec518ecdb947431e9edcb711a48cc5d0077478ad2dc46198c52e22a5ebf75b6f49239ceae2d2dcba269263b9dbc332b871744663337cbea5cb1a5d1574a498de7951959a56d2a0d4b72b16f4a1eb)
(pk 7 16 0x3e402263f9494b9f2618a864bae8bc39b1cbaf97724aec52660445ae0953a42a35deb8725c845e867b6a010f4252409fedc12225bfc803da91c579d0c743ce81313bcc727237572b53ba50e3debcbeeb15a1c7a3f571495a1e9c56520d86247fb795138a40da4d42913d9a1d1bfdbcaba7af15af87e2706fd7f2437988c2506210447f63272f9f2a43f2ff7b793))))))
(br 187
(pk 7 14 0x5c34b1dcedf09135b230524ef27cfcc75cc2e872b37d842e856e03763315cd6c620d9a53e0229349ca1d735b156b8d6d73ebbd099ed375b8a5bccc06cb755a4df7e74c5b8a5b908ffaf14ef6c714ef7d64f8ff7d5f91146c247be45eb7293db091053d)
(pk 7 15 0xbad1fcab7dc64d24464783c17317fae39187eff68b7c9aee98ac7e1313612474517ae68b1ef7c2e6edbeb1bd95932723d6e3d8b8f23f262549adc272dda25f7f9d7839a4b7c13f41f17ac0913b51482ee3958ff44523fb330dcc99f28e7a36753d622cad735b9891))))))))
(br 166
(br 172
(pk 6 15 0x4e8996f78c8c9223adc6f0cc5ef69577c501871e888ad1499518bf6773856c9241e3deb77146f32b4bf743a3e791083c5bb7866eb47c2a1db)
(br 66
(pk 4 9 0x1e238bc2dc54ad14f1a55d6463d)
(br 202
(pk 4 6 0x2732833e7702090dbf5057a6270ac317)
(br 72
(pk 7 15 0x8a11ae82a2c388e3d3c64196ee9210aaf884ba231117bb915aa32093131c5f2a2870ecac1823dde6fa3f2296e99af9ddcfde23d98234c6e5846f1f5047b8bdeda67b7d328bc0ea63519048bfa9e3058321bad061b016ef69cd3bf52decc1e32fe173f54317f4db)
(pk 7 17 0x1841bf94ba1c44845e266be994d073452b759180e910db917f3dc29de68a1d59f7b5e2331cbe7ca662f87953c629dad43acfbac78e54639940547a63b0fcc19cb35ebf6b0c874511c145eea17a660a121a891329eddd165bda88e434196e81829efe8bc832dc1b0ff901243d414ef35acf921179f3dd0c860a7a17c3f4acdb)))))
(br 70
(br 234
(pk 4 10 0x153ee3a662ca182efd989fa735e9e6913)
(br 158
(pk 5 11 0x13e0ab2862f2f51f3b3e8ecca71cf24fa5ddecf7846b74fbe21824b73b2669)
(br 154
(pk 6 13 0x1310f1c31ecc797fca80254855649fb3df3ac9f9537ecf8a49f0c50f1d761d7cec2b85f9b92faf9354cf9db094ba82857b33b05e3db)
(pk 7 17 0x39cb20b6d5c2aa70a5deeedc98de5b62f2d88fdab1afac9d555b48f5902b35f45db78bf75a5923de426f48649593aa1f5af9658bf2cb0784a4bb67604adbc7660d876bd2da9c36e1da6b9e1cc73c629d6c14f1de85e23052d8784a9a39977ecc78c37c74f))))
(br 54
(pk 6 11 0x5f27d4e45ef89ab83b5f52309357175b16e78dbeb672e3a3e1977d1e53b488775adaceceb2c875b6f8b9da1)
(br 144
(br 172
(pk 6 11 0x21cde2305592cdb047674960c1177cfc4d0e855c355b846ef13054de227b45378fc87244d7c1543b9fbd0adb1)
(br 97
(pk 6 16 0x16e8a37ccab74531fa41de00e271704a10afb8422e9badc1cd148e13fd5a83f08a880fc2ba62330724e0fc2ba623bd4623bcde4759f31d2ee74382a185a91c20af8f593aecd)
(br 104
(pk 3 4 0x625fb339)
(br 177
(pk 4 5 0x1252a2b4f8494309b3a7)
(pk 7 19 0x2749a48135699be474e390b753807422147b104e93d66397ce5322ffcb1f8260fa71f845dfbc49096a27189df5f221478fca45c2516fa617d0a2dcf6610acca47a0931d0e274e3a7725df2efde170be1d262884e6bc8ec4212922cbf4eef738542df0a9dbe7f663b8549ef4c25b97d3f2a05422b7f907b175ed9a14bf483c4c10add8afc3)))))
(br 120
(br 62
(pk 7 18 0x2722fbd4eb72111dce4ecaacf8676628e1998ec2aa1cfcfaace88e04ae73b36ded99f4163b18e3b22aa4fd4f18c41e96fbad31ef5d266d22dec8b722c5bbfecae9d8c26fb378e1c08eb3ea75b90d993a865527ea349e33ae18721c67711f4d286bd7c938ea3d6263a18b787422e1bee7ea870732dd35b52a7d62846cfd5b5f49c75b33beb)
(pk 6 16 0x3b1a4be1fb9c674186a5f20e57ac472b1de2f73ccb0d403b69e3166339b5bc81c397dd41d206ef2dcbe732aeb3b421d9473eb9d66cc5b8b859af66a191b7c5f45c896927))
(br 104
(pk 5 9 0x7796171d965561cf2430075c412aa339c8090ad99cb0c3b1)
(br 153
(pk 6 13 0x6d79750b8f2172dd0818d6676c21702a577bb211c9377543f0abeb908d54ce449d995850b1)
(br 69
(pk 7 15 0x118464dbcf5052e2ea8a6b50e1743ef2256d0b8b304fd3ca75dce6cbaa6d0ed8eb6d6349435394e14b199c464721d0c5e625998db53baadc4375b30f3677a755b3b1247686b29711d98ba1)
(br 181
(pk 7 14 0x1248b73a68284fa6c14424758ecce422eccbc0bd6f0c272df69493fec5bac878487922ddd55d47b4d91d541565ce4e3ebe4765b8291f6a3e7471162f5b98e1f66012475aaa8293908ed65cdb)
(pk 7 19 0x59fd7c48b3974b9c11939167232bc96fd4866334a72dcc2455505186251e85fac245ebb91c5e26db48e86eb05551dbcb9c9c1393e0bb476b719486ea8f8283ca47684b726cbfe21d9f20a3b2127fa47c11c1ef3b6cd99645e051db9f61227e8cafae7c89b372c0db9542b093417e93908ed65cdb))))))))))))
(br 104
(pk 0 0 0x0)
(br 154
(br 72
(br 80
(pk 7 15 0x128129e81f26cc7232bcbee38982676d9ec8579664a3dc7a6e4fa713ee25d0ddf1e27fe4f27b8e16ff4327f77b73abe55c7f6d1fdb7de3c4d3caf951d226e3a14df085f53ac886b23d4dd9a11389523c797e5c4b1976f5331c3317e58dc66d3ff0566cbdf)
(br 96
(pk 5 12 0x7ac29b3bc5f2bc3401eccb38e370425545f41538e39195e9b0d2ca6355c7a1)
(pk 7 14 0x38e1b6dde33a9d3c77b63ba5edd98cea70beb6ee3391b0a56f1dde25a9c4647b4c9edabb2da5c7b0e2dcf4dac9fd2fdf1e06ac9dc5fa5eceda9dc710f3f1e0d07566af1adc76dc7ca9b3a9cfe34ad7f4c6846ceb63f1d89d67ba5d36774f8f4871daca5d505eff0fc95a07fb9af1ee3da6fe074b079f6995e2fcb34687c7ed2f8693)))
(br 112
(pk 4 8 0x73e3f4aa63145733aafa1)
(br 66
(br 92
(pk 4 7 0x312721e872cd5e2755)
(pk 7 15 0x3d36eaaa491695e9997c71d60b7c3c460987ccfa45d07efae657f50904b4d95fbeef713b88fad8f5538e59b1e7e0c88d36578d0f581bbded2e51a5bbb1e4977a986c39d83536eac7aab5e077be99e3c4d8d43f793609554cc064b03d7cd7ed0e4688c963ade52bdc5386bbde4f4254077143bad7463da88eecc8d9c8b46975ed651496ee2f3ddf7f))
(br 92
(pk 6 11 0xee7b98c6fc1aef67c7251d243215e3bcc6510bbde0d07e3c15b3cc6043d225439223239777611974a21b37)
(br 152
(br 96
(pk 7 17 0x7c808c8f1b8d6ae976544e458587aee9b06b8cde27ef239a569de4a700c4eef22ffecc42b6ae9b4309ed2189c95ee9b2c8990d37d6f7119791044c6896434d88c3fe47706eda87a896eede06879767192dd4324d88c1975432381a6f065d4969bdb8b3a9ede4435d8b11cf71e771192c4eff3bdec8263ddea716b82f21e1183c12ea86264762c7052af2c58a95b9)
(pk 6 11 0x8f128a38bc0363acf8972a8731e3c98bc782fbb83d618f53b83d767d8183374720cacf8d3adde0d43bde3c962f3d))
(br 52
(pk 6 10 0xf67ada1a4900f5612558f863d0d5b17527a924463f1c31d9bf112c31d976e6b38991f8e9b)
(br 186
(pk 7 15 0x8e40c514387a092fa6e2387bf225571612383c27f9ea2cf8325f0f1a28a1d673aa9dd60188f0d20e3cea47438c5af985efbc2703c1237edd304479d48ec5e3fe77c1f38f3f0642a1e4c0d63c3c96ee9b8beef2e97fa8191a116ae3183f1fbe261bdde2ac7ab819aa631b8e479ad28c39d8b390c3b7759c8e1a11ac86825c18c65d239bc8f3b2b87618cbf591384efdb)
(br 172
(br 88
(pk 6 13 0x43acf8692575b434982657912e3c18ff2bcbee3834709c35263750a9375567fafb3181aeb126f7fc18afd7d9981abc4e04eeb61a9b0e7be1375430d5b71c473d)
(br 174
(pk 6 15 0xd0786a4595f8ec4aa9edfe0def753a910688cf3f10d6efd27903ddfe21dae755938d0c1e26353a86a750e868b04c16d695adfbe0334180d7ea2775732bc2687d1)
(pk 7 14 0x164df1e91b625731a9b057be2ff8687df12c9d389692eabada1ea6c69e50fbcba26f6434b4d869d44c8e545d0ddf3cbfc4c4b4901876d018daa75d777b68abbcba86f0159f62f0d578455c378f6c0aa9ecc833aa39856cc3caf055070d6c0350d9ef899eae6be0372f95e3db6eb2497c1bc3a18ea47361a0d439371d73f9)))
(br 192
(pk 7 15 0x137bef1064ee3a185566a738f6d55d4740375f14ef2eb07be9ba3c4789d66239844567d5374c10db99beb2c2b6ee9b0d3775771b28efa660688f7c3d1e25869390cf6288c3d6b83f7d644c8e5723c1e1a75df1345844acbe19b0d5c7847ace7dbbd8245fbeaf)
(pk 7 17 0x2598f118d00d4e06aedcc319fc63ae1acb015d0687b76e7c5d57ea4713c795c4e23bbecf8e16c461aed7495475e54eff04e416ef6ba81fd2753a9d2eb2b506bb0791c8307a3cb32ed86ae3c47acf843b3037479761d0f109e44e3a43c0f038f29ded6c3b6636fbeb2cd6a6e23f1c2583c35c7c79331e261ab6af0b6378f3309))))))))))
(br 144
(pk 7 16 0x8335b737d59d890876159f86b38ce9f288122cf06044c34ee53bbd349f63d67130d5b01ab66559e67be03795f8f55b658689f59996d850c4c37e41a2e4f9cfbbc2e0927d960c8e0e377f50d5b1eef9674dcd78988e29e189868ba1)
(br 66
(pk 7 16 0xa700e4ac868eb473c0de6951ce174bef05c870aca9ece32ce75e0695ee3d7f1a4178a22b3b5d43498b21a51213bac9fdf554d2a71711e3c31e57a109776d2ce28887118bdde49d86835fcb192c341a7ab3e031e5f5dc7a6d55b29b0def4cceb7793df)
(br 112
(br 174
(pk 7 17 0xeea953b611c1ba1bdbe9e8687e15ee0db495391df53aeb08e738fcecf6af35d4f426bfc8f631a8d9dc5a57869ddacae419afa1fb4d1eda8446eeb1ea67a63a0e9de42997c48f0eb5a683a9a7adad22da60d8c12a4bd9a7549b693db8d2f895e348eacf3953952cd061aebff0c8ef54d255b3e75bba4f9874af87)
(pk 5 10 0xcb0659baa1738778dc8d9060d323dd9a1b646e04c195c210b7723612b836c8e1d))
(br 96
(br 186
(pk 6 14 0xae4323329644718bb21a23bf824cb6c1a3d018b3654d3fccc2a229d0712f64dca223827e898feb69b590d32f79d4b2c8e47bad0c5108d156509654eff11c3aff8f)
(br 181
(pk 6 11 0x4921f83f924e3c6f61595b32d98793b7d6b4624770d36b27fee17e4cc2650ea3cee26874332fb)
(br 83
(pk 5 9 0x43bad8f5388e55455958c4c922687c7a586896eb0d3d)
(br 174
(br 176
(pk 4 9 0x1ed4e09118461a369186ccd640be8a2f9)
(br 99
(pk 5 11 0x1343adac84c695d0eee26f6ea99439a420d7f)
(pk 7 15 0x11846273326c56de8676131a21c8d364b7bda16c46761aa67665dcd0ac39baf37fd12587a89868470c6fda25ad88eb8a183f9227d61a77434d868988cb689fa768d86fda1add9bb9a8420b126f3f8ecc27d6592039fb6a36fe368ee4a18661a2e24d50d130988e1a289185faafdf921a496d0c46764328be44d0e43ab9c7553434263d82df625eefe171d)))
(br 178
(pk 5 10 0xff4e5d9f4ca17b62629fe44cfe57cc115567e48404590df9217d036373bb6a71383)
(br 69
(pk 5 9 0x2384629d5efb248f48c86899249354a74946eb6511942e92470d13b3)
(pk 7 16 0x1ceea57887596f3b699efe487f88eb7944a7b743cd3a8a28f21a361311ac8b48f75a12cdddf2fe5520cfe84864791b210d9a0d1bd8b617b429cc8dfc5ce46e1aaf26fe45983069d9fca27cbbacc84461a6508c34aac0d1b32c6e470ab66760eecd551b26d848d906b88a2e085ecb624ff1b9dd04cbf6d95c219c7f4ecf2ea466511b7fa7)))))))
(br 72
(pk 7 16 0x106421b6c73e0dc2fdf4b3b4a595e4cb67f210f5e64fb6a1a1c3b2bc87bc934d0efab6344caa2f1f888ed35b4ef6458ddcb182673e7c5f95e4c8a955527dd54eb72e49757753a556ce7c7a2d7f42869b4bc78433b75921a266915e2eb419b7a690cd2aad346c4d8aaa6f432423643cfa18f487156c684fbe3cca47)
(pk 6 12 0x18e96ef81bcd2a0f5bde6aeff2bc788fb0373b1e0dd2de7de08eb3ef331cc0e57b869ee971e87b81c384d39f7dfadfc63c36e69210e98f0a82a2321b334cec3ed074168737f50d)))))))))))))
(vacT 74)))))))))))
(vacT 131)))
(vacT 129))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, false), (126, false), (122, false), (118, false), (98, false), (86, false), (82, false), (78, false), (74, false), (194, true)] (rootF 4) :=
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
(up (br 192
(br 166
(br 106
(br 112
(pk 0 0 0x0)
(br 174
(pk 6 10 0x75571d988a55c6135d7292671ca6d910c2be6256ae4dbc23912636431d4ba8ff170d98c3)
(br 120
(br 182
(pk 4 10 0xbe4bba8743672622f1ad1fb9606c3c63)
(pk 7 14 0x2dcefd4762729d0edb974de22eea759ef01b5b84b79b9617bfc36445397fab78e3a1d318be72c376675777fc18b80b22b25b89ceab6f313f045f21d196eae278c109c5fea86e5acf032db97ce72fa2bb9cf5623fdc7c0c29e72dd1f17abdb2f88a29c323932ddcf8abc18bee3931836b2eee585f6617b973f4839239dcde1a82e85688a3e2fb68775218e43d14cc62d3cd))
(pk 7 17 0x139350ed57a436b46326b51ae9121aa190d77d9dd164323c0c86689117bf8e0c144b777275dedbaa6a1a4e061e116ac9d0360ee3060c1ea51f222e97c4645f51d83703ed107a1c52dd918cd11d525a21b263568f89c9b662ce9a98247c3627173940c2f2e1c228b0c4e098ee82db439a47))))
(pk 6 13 0xaf4f08e131a14564162bc51ee38f043b6c1d9fc5672b39a1aea4dffde1672781a9c412f881a0d5ec0c72ff606a72f9309a797caf23add8f))
(br 174
(br 106
(br 180
(br 120
(pk 5 9 0xeb15db433b3942b756f4f12250c9c99572ba645d0ec471)
(br 90
(pk 7 15 0x3ff0a28bd46e6557d447af5deeb3d3275fc71322a2adde1d1fb8e1b075d41d8e64fef27263129e12bf46e3d77acd5c9d32c45647a53da2b778755d7a23d320bb40d7084fd5333dbcae4e61d2253294ecdc71e91)
(pk 7 16 0xa7189cc4562b990d44fd7856afd78ffa8c50e27860c6644e2eb36122447da2b2f9df8990bbfb4ae3f13f56f2b95db55fa39bbdce4fadb8fcea94dd78bb8f663d223a95f5aca64da992b3af7ee31391bbe58beda1b13ca62b22621965c46434f83cc77ce2264761183ab267fd0e3f1e877b457ebcaede38938994388f6dd497dfcf)))
(br 120
(pk 7 16 0x9cac2bc0fabfc0b7db86369d5deac4ea9aff265a8eb9342fbf5e39d35d4e56fa92b1f8ad324b62ff221397ca4278709d463fea2b11572b8d66b787ee9779bc448b4c97c7a52722b9395c3d909c56a9a9dec7e6b2f95335b11707b7c6b2fda80dab2f94932ba2e06ed7a8be5651dbf0c23fe71)
(br 158
(pk 5 10 0x38e77ebc007f73c77598b7af7b1351cc35afc5448cb382c0c8d749a167e151daef62e5)
(br 100
(pk 7 14 0xe09c7430cd67c14a648c337f3ee537d0c8e1df7029519e7d6093f0db5ca712b93e0e56f8ee1a9573a5c14f9102b29e7cbb6093f0db473f2de6e538877dc630e3acfa7c46684fd76894b7cec0eb6b7e68edbc4c94866e39c93ee56fc3099705e6a3839bbb94e21b)
(br 230
(br 182
(pk 7 16 0x5d4931b68a19793d165194f233e5a7c2b2f8fcbc8b110d8b8222f9e17a3723d0ca4bfd52e0a3aa943328caac2e7cbff288e4ca0f8d6d1197d8be8b08847fccadf2fb1c2376565f7183377a304acbe2788d2ee4376a174f844ac9f3e5baa532fc1c23bb08a5341c563f4f8ac441645f3e1b2188b1ba598888c8f7bdae5)
(br 119
(pk 4 8 0x2b8a2449dae8ccbb3c47)
(br 203
(pk 7 17 0xd1390eb764486ae5771693e29748f566d14b87436623f7f80ef7616fa7a7d374a97db41d114f0d96dc3520e3f79abf9961fd5151b68da4facc1439a2b5b96b8579e2e8a5f6d3fd75ca0591c4457a25e30f8745397d3e89ae9e520feb82c44d65f3a94ed7288e774f75a323)
(pk 7 15 0x257cc875d0db35313fc83ba499673f8c9afa81fae0b2ba91af09162b1f88fedca2dbf3e1f86b398375d1693d3e7491671dbf5ca4364d6d358fc5b7726bae522cf6abf13f9f4b578e6ef3dab8d43f57edd8b5de3d45b9477b94396cdd2966f8d47ae391c4b06cad6c7fa244df0ed34c6b8f963b06f5d0da2239107ec26bae23aebfd473cbeda89))))
(pk 7 16 0x1ddbeae724fa7ae9cf88e39113f15bbc8fff2eed02f5d11e7c475673e1173fe0bf9f4a7b67bedcaeff77c0c994311bdab8829e2dda35ab9f8bb9436e15dedc70d6bf1cb7d35299156114a611bbb41caef591771d6bab7b3f3b93fdb0311e92644f910455bffbb9f057bef08bd88fff2fb6932220bebcb4363b))))))
(br 94
(br 92
(pk 0 0 0x0)
(br 180
(pk 5 10 0x23874170d6d3fb95464e7cda562a283aab7dca822d8b86eb3)
(br 186
(pk 4 12 0x278a533f1a568a89047eef3fb945b389359)
(br 80
(pk 5 9 0x99fecb35fbe9e5d37d76186fc0dfdb4342e9ee5)
(pk 7 18 0x51df3fcaa75f711fb75144824f030b46fc36e431fad9069a9632bf0ce4acadf5a370e96c9f0492ae26231e974821a2de7c8aae21b9faa26b6af304ea565aba236d3fe061fc47818b5c11c7b8da3f006923d4c876aabaef3f3c9ebac0ddf3709a496d5b687f19614e57564adbafc0c1a9c6c8219add52d2bef868e22ee5)))))
(br 180
(pk 5 8 0x80e75e3aab3c98c1b3f9141b1ebb88c2341d5529a796e3df)
(pk 7 14 0x3198addbbcac1d4cc82bd390151b8a60d874ea0fc53bd0ee07bf5574c0dc15e9fd66379de56ebbeba7f0da243b8577e1d2f43b81d55d17857eaea82c5eff5727d78141671156d8f43a1f80cddf0f82994f1aa1d2d38238d8f5dc896de08747180e1b5d9e08cb0bc335bb912389fcf15e90cde8cb01618cc3a1bbee3))))
(br 158
(br 202
(pk 7 25 0x8cb179ad7507d7893fb70a6e385ee385dd7822884dc7167550dd3c45a98da8955c729dbe76ee593dbe4f3f2196e1bde7f0c0d55deb69916975bdc514fa29ad3baa9db83f4ff94de0bbcaee2aa7ca4bb14c8e1033b7076eacb421e1a649f11ea9035714e78afcc6ddfdce088e53577e684147da886cd13ddfdcbb3f9f9df47f171ca53796e1a7f6f931ee7bafba2b8767b7c819bd5ee5)
(br 200
(br 215
(pk 5 11 0xaf2d8ab4aa32d44986f7bca8384111c4cc3fe50bd295ff4b7)
(br 106
(pk 7 14 0x471df9ffc43a224168dddf3472ef0e954adf17785e191bcd05c8938ff84757eef21a3757f423a19351bbbd5f1c173030b9ca2390cfc2d1b856ea86890b8e3de4c27f7311c5ca2677cd9d02d66ef3b)
(pk 6 11 0x16e136d8065b9d6b92bd4efa2abe3de83bcaefdf42390d5ffc576d0b7790cff4ec4752ef0317933f10cb4e453c35511ffdf4410b88e1fbbdcbeb10e24e8c1a3f168b3c1d5ee5)))
(br 106
(br 180
(pk 7 18 0x92234fa73baad6fb8f6c5b26aa4f851df38e196797194c6efc9ef5a4f37bd6a2d9f755b6d778e26141cff7763223cf5198ccd2686bd4ab5e66fa71674f22a630a8b0a188ec6d92584de9f1cc8e62a33c417774f0e22a2ae29f7e8f98c9d4c6639f7134309d7fdeadca06a83bffbdd7bbfb3)
(br 186
(pk 6 10 0x5185958b71c555beeb4e4658f7bce395ab98ccdefc1fb95c751949c75191c77e7fbe5a9ca8dc712af7cdb66a2aa38d56694cf)
(br 198
(pk 6 12 0x3fcec9a8cb632afdde1dd5239054e1de2f9aff465ababf539fb94577ad26c6f6c0d5077c7dbaa3fde4dc7)
(br 220
(pk 5 12 0x38eb6a71de8283a3eafc5eefca6a16058bffc636ef7ffc4da8389b67ddeb6e39db8e346e5)
(br 120
(pk 6 13 0xc653183b57f35edd5f11c49a3a57f471bdb1d56d3aaee38e9c71eccbe2519c44c17283ff63b75ee1f1abfebc719a163fdcaf68cb1d9ce8fbfebf38ee70bef)
(pk 7 14 0xf4b7c0d4eb3bfc3190b46f3caec67bf1c4c646a2bf56f63fef3bc294c96f3d0d32d59df5fff9197f131957eef7b0ae51866bfc2e57e2f577794652632afc358dc7e18eafd48e2a30b15f7e319aa3def9a1597bffe2e57387772ab597796efb7e3c07))))))
(br 90
(br 164
(pk 6 11 0x8d6d89aef90c1b45ba1789893be298b9ff3cae434914d3cedc131c4df14c5d3deb7ca6fb8cb7)
(br 180
(pk 7 13 0x14e0a0dbd6b135df2bd3c9e5793e9cdf1315edf06f95eb5054f6d893dbf3c441d89aa78eff7e18ddb47cd69dcd682efa78f781d2bbbadabddf3c2b0dbd6a2ef8d60eabdde2bd0e48f6b6568dd5edf231337c6b1a3)
(br 144
(pk 4 10 0x1df3406c3320f0338c3893f62f5775a3)
(br 183
(pk 6 12 0x835751bd685735feaaf71b8ad5d3d57bf15515ed073f0b539fe56a3ef04c2cefcbded6e3bd070b1d)
(br 179
(pk 5 12 0xbcc2b42d182a779b698dbbc1f8bce42d182ff77a9e8c5577e82a777ab3bf19)
(br 181
(pk 4 9 0xf6efd1f23eac41b1920ab77eb30d13ff)
(pk 7 15 0x6a20a00e4bebf768e6f5a797bf18ca08e26f47320c4ebaa93ebf2be371345fa8a32deb4ebdfe6fa72bbdbd6aa95585253cda968fcd39369fc3b070b04b5d9a5bbfc2cde4c711fe9a14db42c2f75e5b8e3a8f7e7e4d0d577b6d1feea09b7578385d6d9f3f6d390b03b5d1b95904f7a8a0c1a826dd1b95bd6abcdb6571f82c5b11eef6bd687457bfc161d83f7ea7a3)))))))
(pk 7 13 0xd4c9bd4628874b69b8b62f54d68a21dadcc0c777c2ce28ef8372dd748214673aedc6d671d2ddfe164c6fa1a8c474e1517ad099348e37539cfb7d54ec3b2bf8dd4e417ada3b62d967a31dfab32375395ed453d063bdb262b53806834d2896ee453f77b1c61b16aa827468f80384cba3bb74660c0f401c833077da8ae8eacc1ae4b7ef)))))
(br 144
(pk 0 0 0x0)
(br 94
(pk 7 18 0x10d25ca2640ce23b3f7ad22c0ee183287396dbbd689ab87e71103459fffc3bd07129a658a8ea2d67106eb6e239f8ec4cfee4309cdb71c4fdeb7e21dabc133f1d95e6f0713ff88e95c7b3ad35a7106e173a86aff1c6a9d5ec75aaf6715711728aded5fe28f)
(pk 7 17 0x3f7b6d0fdde6b5ddbffe2b578e5487e235f072ef0c033f93e7e7fbe244ea7f5277be28dc8f5395eeada1d158fc321ada3fed69d54cf2e22354dd6927f087c3ca25b4f82ef8986cb52793eb575d441725d67df2ffd030fdffb4a4492cfcf93e0727e232ec24fb956aeba8ef85e7c4be6b4fc3a1f9ad6d4b93ffe1ad7fb6beddca4f85f7c564c77e32ea17521ba5))))))
(br 202
(br 106
(br 180
(pk 7 17 0x38e76eaee9e75aba65d47a08a1cf6bab94ebdf388efe65d6d9d86c9a64233a64148eeee38ec753af5829c775ab61a38f5bcf96994db7ceedf77fd4ae76572b218ac223871b3d787e3393e37e2385c773c6fb965d984c2efc2eb21ccdfb4dfea176e59e1c47e3eb0e21438a7c6f29898878e6f916e3ab8373b038f)
(br 38
(pk 5 9 0xb9909732119fa89702ea59ced64e527cb9c3)
(br 204
(pk 7 18 0x476a335d4711bc840bdd38bab946703b21296f22554719a9d2dba9fbfc2cd24e3482e5d214d022705cc2044fd6eeeba64077b216f9136409ed912db64ec1381d832c01c5dbe4c1ea4676d178138c5a7130f8fc893bcb4c17b691c5fe1a5fee5023b9f8f0ad0dd4899bc7)
(br 182
(pk 6 12 0x276ec1493c35b688cfa6469a534ddbe0b23c08da274cd322ed2e5253294cb7c5a1e1440cf9afbabc4196521b700709dd4f1cccafc8b296882cec093)
(br 174
(br 166
(pk 5 10 0x31909964de17b67657f0c670efa9a4c648b026a5bcec3bea6943591a6781)
(br 120
(pk 7 13 0x75e3b10b7a1ac9db88e2ea5fb835eb032d87cedd50d67edc4b68ba4a39a413b4ab9342ca5dfaf175ddd7d5ecf96eb579ba62b1fa8d5c35179163c6baef2ff56f07eaf98c75ccd1bb448b752fadfa32dbcec52875722ec81)
(br 100
(pk 5 10 0x13e8642692038fc0a4580eba436dfe2537293fb49968b7c5b2ff1e03ae9da181)
(br 80
(pk 6 12 0x3484eba045c75e99de5cf71fa4ebd3c2957d36ec09a6b69eba274299cd1a4465909a74c674cc898a21b26fda0afc714e634a6ddd3546ed14f022d3b)
(br 160
(pk 5 11 0x276060220ef69907dc127d60a60bedd0469a0fb5dd3c6d4f8a4c9053e0e56ddf5e459b17)
(pk 7 12 0xba0b31b037b2240b816efefd7872e5313e98ebdda60b2922ee8d38a47ed09c5e0b22c270bd77f91e533c09beba2dba811c76bc5a4e29af341afea174302eaee81e90fca55d6322c89338d313c33784782bad7c13a0b4c15bc89dfda34cf1c35b7722dca0ea4e0f9e3411584e5652045e7a1))))))
(pk 7 12 0xb98855dbc423a2d931a3ee58ce176d93fdc6716d0b793cd05ef882c67b99c7d219c3963381b9874ec59d0dd49f72877f8938677771ee6139ca0f6ec8ff7b78843bffdeb45e4f87cece397d0c87a415fadc3e2d8ed570ff71670ed322fc3e338d62febd784c62ce72af111f0fdb06aef47c3a76de05ee3f533dce693))))))
(br 180
(pk 0 0 0x0)
(br 158
(br 156
(pk 7 17 0x30307de512dbca38e24335a2b7b378ff1fc307c5c08d377108b8e24fe3f7c42c784233dc7b5c7c6d44c791f83a10020fa2429d7f349ae77f8d4eeb63d3ad053016f1c4a31c5a89c60a602842cafc71c5cf05644d19c4345ec590a3e0eb1626dd91f2b1c41f0771ee3cd0e256c5a7c6703a38b9caf5162dc72249f71dd)
(br 112
(pk 6 12 0x5d023aea9c6ba2e389feae6f0ebbcae94c5a19f119a7a868e3a61a4535d2381e86adaf2d0cd22e23a1)
(br 38
(pk 5 10 0x115266869e6b61a0adda110918e21ebbd713ecc617698e3c7)
(pk 7 14 0x1becc63883f97fc5fe7ad2ecbaaa338bcd05e9375fe710210abba9bdd7975beae2e62d3e419a38f1c7f104896063762e23423588f01c4cffbe34d548e69aa8b9fc9f5d71814462e83e5d215577e2f6caa3392d3e6f92c6720f5229bc1727f7f689f37a4bbf552edb1a432eb793e7b7ff77f0219da655df27c94dcb38c98ce38f))))
(pk 5 14 0x26a3291dea30dba13c75a44b4c8f207a893e14caa207c8f206339677b27c2981a357b8e71))))
(br 190
(br 174
(pk 0 0 0x0)
(br 154
(pk 5 10 0x1abe830e29e45a661d4193eaf09dd2478e39c4995eda9e2097684fee5)
(br 90
(br 112
(pk 7 16 0x9579b5ccab880ec64efe3757f355d58893f9d66f46082f1b17eb3e4d0587c73a44d26b483a4d19b5246b5268c62d201b5844ac3d926b6647746ec4e36ef4cea20e2dac4668e2b38b6ea346cc66122488c445dc7c67f23874eb1151a7f4cd454e1d6c3c48dd5fcd7557fd)
(pk 7 15 0x134d6d3137033a9ec2c04d2bb0d71c98b4af6d0ad76e3b4caf2d5be26774cabec13885b57e231c5deae6b9dfca371b3581a917385b8e57b4cd2a758237c1aafd3532ddf918e36fb0f756fff4569a3880487dc3d75911a6d9c0bbd1fd2bc43f620cd2bee8b4d29f))
(pk 7 13 0x26ef27c1d934a8eb55ea704cec453cfe4f9a4745b34877e89f4f578ff4ee58fe382fafe1a99ba8e24c5108e388ac579e3db6e595c74855e1d8e2414cc84afdf0d85111c9f1c5be5cdbb20b7d5e2bcd24c2656faa73f1b7c893b83))))
(br 166
(br 106
(br 112
(pk 5 10 0xc514471160d6b8a6a835d03bb4cd6dced3269)
(br 182
(pk 6 11 0x3b29cd2c5d66735a86b67fbe20d9bc7a435f17d34df6c0a640c76d68cf6a17d347b0cd6007397745c1d8785c672f83)
(br 177
(br 97
(pk 7 19 0x25fad81a1cee95ab34cddf91cbaeb130d8b82984d75df810d4f66f774b3b391031d98f418884ddfb0aea19e375888117081a0c8b111777ede1377e5e0da744b438edc822eeaa4d8ab04c8bfbb31efb9ce2fc708b9149f9386208a0d0656a9c8371d1b8633b271f)
(pk 7 14 0x38e5644947d5df98f77e26023fc5cd689b1cc4022f53bfda259e749d77eee73d4890631d0e62ef4e2cfbb8b886c6cd69b3c6778f1ad63d0d0f2a4309ff89cafbe286278c1357e636a4848bbf109819ad6157d45f4c560b7789d468f98f71de377e29d326b581bbc99de76efce58feade43aa1306d33e02ea626f774cc4dbaa662e7b57e778f3d83f176322755868f85bbfeb))
(br 197
(pk 6 12 0x71e8cb74c8f1d747c7e5f17393451f4373823c2fda3ee763d2c89139d820e658bb0b8f8f23ec7ab97c7e16721db78ae2e5f227e2e7e9)
(br 187
(pk 7 18 0x439ce1dcad5c445e0c1f332b86a44bbcbee73b2663b7711b63bb9c5c896239d3317d359c78a763e8d1f574cb2f8fdce164c90b9c17bbf55206552076d5a3e5f3b6f15691dd40584c2e70bd662211998ac03c317f886b52cc78d45b239e3079ad260be18ce234c949037599b9)
(br 172
(br 174
(pk 6 13 0x15add7ee706a56130788e61022b1a98c3116ae571adb2214ff9cbaabc184352d122994b224f641815076c5eadde5f6f)
(pk 7 17 0xea065aebb82dd66217db2383cd68f5cb030448dd5bbd33ce5ba3ede7facddebe271dfbaddeea25db2fb92d8bdce86229947cbe1617c08bf25059c8354c82d796ee05f7eea20ce415dd1bab05a3e99b643baa676711f02ab456220b3082ede07d6dfc7))
(pk 6 11 0x7c4e58f3bc110077cb27f10c6fb8ae2fe328ad115d8399e3cc2b34cd6e2f9ce01dc717c5f2643b0b9d3653adc03fcb6f17)))))))
(br 174
(pk 0 0 0x0)
(br 154
(pk 7 19 0x3f8e221d87e580a8a0f18276e9a353b44350b2b7f82f85bb86d1ba8fc01cf5395b78265b0bfc1631fcb4ccdf304e2af02fc340da675aba9b8ce6f2c4c689d69af5d6a26f2d371317db6ec6b4beb6e769e433a4773c8e05a75a711d87a6605bdbfb9)
(br 139
(pk 4 7 0xde389ca1a1c1d91db5d)
(pk 7 15 0x24aca1a660d4429920f043a39c2d1b95cd266ced9ed67c855dfe1352dbd65fc246504b388201c8315ee7e09cb26c6e767f08ab91f14506cc71b61c5a498353c4d73899a4eb44d739a4eb44c8f6d33722bdce56ff2785e729eaae78dc8aaa3896d5e1a9e173457bfcd23a031ecfe5638cd6a2ff348762dfb2288e4296ba92439e86cd757f93ef)))))
(br 174
(br 106
(br 176
(br 94
(pk 7 19 0x36d91ebb82bee8769ca6e7c231c53c09a4eb1c52e36e3dea3a9a431ae22e651e73d2ff44f3c633e14d7fed13df70bba482dd55c8415cff6970bbaab90b7961bf4973f81ca6e506dcd78e2c3be369a4615a9ab6f87c5c1b79e0bb7d8537fe641bfcd81bac8d866c10be5ab7f9a4719efb76f9af724ba6d65f44baca6653874f8469bdd)
(br 112
(br 90
(br 179
(pk 4 7 0xd33cfa53559bc0294cded3da4dff)
(pk 7 14 0x1cbb50e272c9f0e5da9c9ad05a4b6f5ca47e36d2d1253c687535b735fb10bd81b05348731a5d485efcc690e22daff6818dcb19c67c19f71b4302ca6e8b87ec2daae7329b8c53b6b588c56da845e5d729067a32496d432f02d06da46422d368bc87c5ca6e8115d0c9fc2ba34aea085c06cf8041b573bd47dd2a0b3bf35bfc6b01e36a78d0ce372f0fd))
(pk 5 9 0xdaae9e30e359bfcf18f665dff98ba7a33a54f1c5))
(br 182
(br 96
(pk 4 8 0x7bb90d3ae30175fa52d1)
(pk 7 16 0x1464382bba6b6ac9534301f04a04de53dfece4d24a186e6c3fea15ba82d34ddc197dd3d8bd77440ffac9fb56d1dee978869f079e3f617bb81ed1f6e325319c1e5204ff436d1707eff77a2c305ef606d9dfbaf107c2650bfbfd9f6cb8d653d4ea94c2c0b297b001ed5a41e2d5b6e9e35e20b2936fb024615343d9ddfb96369c687b3be5bfe5c6736f5fae5))
(br 157
(pk 7 14 0x9b755d1700391352f90ef936c367cc3e19b6713ebc4f1bdb6709fc8c810ce1ce309f9757611183f7ec84faee9b08ba92b3ed9d3233c39a6ae83df1760dca06289a2e1516fb09db8234daeacb4c5f0ff5e151456abf00b08a8c183c2856a48bb0baa3c70fa105e9fb36f)
(pk 7 14 0x1d7b4d5fa1f56ae30334e0c156aff2cd6525d1a5a69f0072104f9e3f357923591ae842ad5cd200ee503145186aebd755be2b30845f0ff5800eae3f35e84a5bcff6faba2987c160febc7b57afc0362e5eaf06997a6426f0366f69a99a0ba2e34b940c50855a2b4c394d29febc570cdfd43953e78d3a636d37b9a2124995dff5ae34a9e9)))))
(br 172
(br 112
(pk 7 17 0xaa237ec56a07d060df994808277991e55743589d65ad5748f6cb6b6ebbd63e9384704a62dd688d5bfd715d05ef6712911d744f2a13bbae98db24d73c70e1769917e475b7431e38738fbf2b949e33d)
(br 186
(pk 5 11 0x4f94ba81338307adbda8cf5d3e1b1c74f83c873ad6dd33b573e0f0d831b1df13)
(br 180
(br 185
(pk 3 5 0x27317a0e1ad7)
(br 155
(pk 5 10 0x44231829ccebcad87db432c9cd12e38ac451968dc165441796477c119cd0e2f6b55141c171cc35)
(br 144
(pk 0 0 0x0)
(br 169
(pk 3 5 0x56daff3af41dac89)
(pk 7 18 0x3dbacacdf0e3d49434d9deee56f6146b1fedaebea8cc9bc8cff83264474325cf1c386cfb65cbe2fb63d167323695bf197dfe7141a7fbf0ae6407113ed4391bbca8442294cde276b2b06e2a8be5d98f4ae67bf5b0e2bf0f1df2a8b0b9cef4cff97c99564c75eef277f8adfe711a8efdc6c23be4e5f4c84e832fb7d3fd427fbb9f0781e23f593278cbe3886a147a89)))))
(br 100
(pk 7 18 0x4d3aba22df7704cc737acaebbfb668a19c6cde92efd06bad5d9aff30377eeb6fa18de2f71edab116be3f1dd3b6eb810bfbee3132d17fbbf575d02ee6700dacfa77bd74e6834f8863891572fed)
(br 46
(pk 6 15 0xefda2f62f490045eb88d740fdada235b4408bbdae9c4df77e5f1b45ebf5e57ee5717bdd91d7cd85650de331119697ae38bfcbe4590d7406fc76fd722c088e9f)
(br 210
(pk 7 16 0x262238ecc65f6db6e86ba38e28a5e0633915aef5d71c1b8152111df9137b0fae8bf69580a8b5912ef23b4af7c564ce21182c22488bd744ce262b6ffe053c6c2ba269581317fc377e17bddbd122c06e99f223af6b7561f7746e2a25fe94733b8a898965bec22261ee629f45a6d7)
(br 66
(pk 3 6 0xb97d3eda11235d)
(br 80
(br 144
(pk 5 10 0x3522dde9a8a5f378be0dd5da2576cafd3e99)
(pk 7 21 0xae296f95c8b29262f8c60458ddf8635d18dbdae938b988c6d15be4c574c95815d610c6d34ac9d6dc8b5777ba5ce4da218c68ae8ba9b62b939e9101991df6137c7eda2351927158bd6c7ec3ea322902625f261318da240713a686b5faf098f426df16a630545dfbbebed418d1202d3a00e991130fb0fdac9c8b2f94adb932561394ae94717b45196048b876f))
(br 120
(br 189
(pk 6 14 0x31d1664d6ba009894d9f1ecea5c8b0ba99ceadbba559170eea3f689d47143adbb47ac3f5f)
(pk 7 18 0x264d60e8cde62b877389ac6d3a3d296131c2771d8619779c1ab9d5b7da22752531c4e1adbae0d75dcf6d741a9ae1adbb47ac9977ff913ad335f194ae9fe561b3c65f06663acf8bfd635a67a8b8a545e1c084e7f8660b811ec397d88636eb615aa750dce3f272b29b67115adbaabf3764d0e89daeb87eea57f5c2faf))
(pk 7 16 0xeb591985ac3ed106f788744371f9fc0c458e994c3a448892a21ad72750ce29f2180dd3e5235db43f7ef61c55c44359c43a5443523456ac89f5b11bad10e2d1773a53435226b8ea17ae389197f7cd154cd60ddde5fe38be1146eb35c7ed14581))))))))))
(br 112
(br 90
(br 178
(pk 5 10 0x94d42282ebcffef452ed39b48410127fa01f73fd5fe9902a7c5a1b)
(br 180
(pk 7 16 0x7ed605632d377e3f6d369b7d88c33596aee6b43ff389092990cf18cee3011fb4c35d19838d6da0950e8c8b15906db909c6ebf514648923a19d54652988e6b9d08e44abfd30e241c6fdcb022296375c9a99de46eae748494c896991ce369bac66fc7ac472d29b0fb4c829f270d64727c38ffded0709d3c46716ed2175b32bf1adb439b4d6dcd383850f1fb3d99)
(br 170
(br 179
(pk 5 7 0x7b1175274f3e905562082acc9d34416982ed)
(pk 7 17 0x8943562ed6dc5b87c2f6985ddd6dcd2b329e90e576d69a3485d37ae69ed1073f117b70453557e9bf3ee095f9c6fb7e9562eda6e090769b4ac8eae4d4aa18bb102eaff76c3ed320938d22bf967b3d97eafc759e333b4cc45aeeafa4afe69f137883344498f49e3ae4d525d8c4670ce8e6635c5a5db59a7b4095da6d9d74a4bb09f684e5db673934ae22f5d53abb5d9f))
(br 164
(pk 7 19 0x1ed8299f0d496239e30bb8294ce0ae207c8c00723aa607d299e3f6ae36ba49ce65aed7471697193aba78cc65d5535d16c070afdb5de2d2223babb3481643e2e5d36a5334b76ef2236acfe1f65d13919e3860416b6b4cd3760c5ddb73a9b5717586ba2ea03f3e7278d39de21b)
(br 158
(pk 6 11 0x722a26d3da6e2d1bf6d4c122821fb695abf57d307ed6da9a2bb19341c5588eec4a7788b49fd3f61af76f8b4c35ae0b022658888fc0566eada4cd5f9b428f4da2223d9f79de7169)
(br 155
(pk 6 11 0x36cd5b73fc7e6278dacfb72387ae3348ee5b9d6d2d6dbab358354d315b71ca693f53358732538a007224d2ddb8fa84f989e34da988e7579a4b3a359042f6dd4771)
(br 159
(pk 6 10 0x1de9cdbb5190b9c9885e0b22d761c4561c5a4161711c8b38eed1856458b68cb686711ce5b42ec41b139bbdacac716999)
(br 179
(pk 6 19 0x8d3517ba5460a1ce4447e9059ec28444767b419cd6c2e95d8e9410d841ddeebd46ba00e878f4a0b4ce32ec27fdb581111d299ab7b62388d377e3888f482ed69)
(pk 7 17 0x1de6fa980d6e811cb718043577a0ce58910f1a1d4cdfec3beeb0bdaeceabb336cfb43675512a29cd5bbdeda477b481cdad0c2b74be2389dd2a19832c09ce955356223b48c5b5bb0b59f34dc774e5ee8c57e4146e4462718475fed255b5064105d1bddb703f11864fbcfa8e2f68b)))))))))
(br 179
(pk 6 14 0xd3114d271e87e359939e32cdadd7e80bec717480a4e630e749ebab4820977ed674d4671c6bbd23d1066baa12e8ce0bb435acb6ba50ed9e31ef7e34937baebbfff)
(pk 7 15 0x2d718b1836eb565295575bf314ab9ebbf0b35343ef7c47102b6967f9ffa5b799c68a624723986b3453a2bcc148eb3eb63eb8c04c6d6d67fac1c5a5d60a05da9aff870a723bced9c7df9df9f14d3791c16bb59d47d8777fd636a0d98f5bb2a8800e80e87ed5d066a12703d8ae306c2f830111dd)))
(br 182
(br 157
(br 94
(pk 6 12 0x92234c839a69f431c3865974c9245647298d2fa564ee53e8ad3647be4a70637cd785b3b4d33d24911a7cef4cda6691a5339bdd)
(br 116
(pk 5 11 0x5aa1da6088bd7694c7e9964f89cea5f5189da5a6e5)
(br 224
(pk 3 5 0x11d99bc4e5f)
(br 179
(pk 5 14 0x1298279ccbb16aa8a53b3fae934a66d31cadf11ac85133df0f)
(br 197
(pk 6 12 0x6cee705abf20c4f074732730cb09d54653fa2f8d9d67cbad13ce71b8bc2fe957e0c6e90ba659aa8a5307845f436e044ebb)
(pk 7 12 0x7d3ea7375ee537dd60b16d510728bad40ff5a28bc9c07d5f88dedd2df047f4231707b7fad17674d85f7d6fd51168de9a89b76fd4c75e0b11692ec89a8d3f49c86234559139d6ebc69a99f529bbe5c4ed372b7f670a3f7e92df0537e183e6c7788b94ef17846cc23d22743c31588d4c47d719))))))
(br 92
(pk 7 18 0x4c85d58acb5be1b77fa5326a537183cd7a662e8b804e5b974c4e3941b225be8dcb8b0a5c1e141f8659cb35f6fe82241f0ba66d35d028a0089ed42e8a9b4dedb484e71a6d88e339314cc4e67)
(br 66
(pk 5 11 0x266695822934aa634af9ac5dbe4075d8d27e272a6991f97c696f8fc4e4608f38fcbfdffd)
(br 177
(pk 7 15 0x1594875b955dd35a641798dab9d1de9997651fd8048759f7290ea76f87a90990e117b13d9f77b95586edcad359b461d3a2f8a1183ca51cc353095a6c1fed460b05cc49c95538364fac72959fc334486efc144d7409cefb72751822f627729edbc5e636ac08ab68a5dec0ce9ec6102eead88455fa8c13b9472fb079bd582fac80eebc2f567f6cdd8c6c891622e0ed3ff)
(br 97
(br 94
(pk 7 16 0x66275531798d9316be8118d8bb826507ea326611ffb174085ccaefdefa78d36d25d35e78dbe175f0e76fa56743cb26c263678c2eeb265a2ef39ddf3a8322eeac26359a45d76c834bdf5a1dbfcfb9)
(br 100
(pk 5 11 0x2530dbb7d64f18a6ea5c1b7396df990e5b95dd2edf3f1681)
(br 104
(pk 3 4 0x4bb08139)
(br 153
(pk 5 12 0x1a9cae8985c5ab2df0fa19672d74a5eed44dcf85a3f295d176f81)
(br 169
(pk 5 9 0xf33cd2e0d9a498f42709e659160737b1744d5bd86dcb72b7cdf7d4d806dcb6fb943992fbf)
(br 173
(pk 6 9 0x1cb1cf0e3482b593ae8defaacef345740bd8afeea537b56722e8bbd93b94560b22cd6d1df)
(pk 7 15 0x7b130baca6c3974566f6f96ea77b4575a54e04359ca2e9d27099cb0b82994012530dc3f964e978eb72994144dbff4032ed5534e8289beddca2d35e891f6e04529b939dc5ee872ef17dc42e9b6fe8ab18dbaa9dceefd752e2b015df359f0baa702aca324ee50455ef8b469d199)))))))
(br 137
(br 169
(pk 5 9 0x158cc088bdcad37422a77c5be5634856d2238c912dfeba9899672d2df6b)
(pk 7 20 0x3961756473021a55ba416f8ccb1686a7788c8afaac4e2201538365f5a8eb56462911efccb3a023eb17b7c4d368df671177aba99a60e5e7da66bd6a172eca49be20b22e658b435bb8c85a9cb7789b945a62333c62b0e6225a88c5fefe74262d4737782c46a608b7654c5e22eb74ab728b4d7dd448e51cddee712df4889dbed6535111cb4d631cf48f5a5f566df99))
(br 91
(pk 6 14 0x1a5f4beff15a4dd027259938653ec1c9c2d2939f637536330d16f89c098c39e30e69d1252eb5c1491f4057172cc49cbaa5ca656f898398c472bdc060995bec7eb)
(br 77
(pk 7 20 0x34bebd898e3311705c098e0d60e2d061fb7888dc6139581a9173bfcbf84460f877e2371b9f4cfb941b31b1ea6c5cc7822ecc22257eba7f6a0a13a5c7e56efd362e272a1744d840888ff9f999ecc574173d93bfe0e2d4dc731a42701159111da974c73117924ba6d747eca39f013972a1d2e1e13394d9884c1e51df)
(br 75
(pk 6 14 0x28e0f0af9f4cf8f4e7c363af17079e30200ca98d910084c3678c1ea5ca066f60bcf80ce8e56383c76302bac462d784c16f3e2889ddf8b96787)
(br 87
(pk 6 12 0x2ab29348c4662709c5c4ce92d5cf89e114426df0bbbf271df83ee968d18693964ea8e860b95cf9af0bdd02f75beb5ff2d423176f82cb81)
(pk 7 17 0x2f9cf81111cfd82270b8986596aba1712e56f62e0445cb3677cb3900bbc9d48cdca290f022fa0f0b8cdcbdf85222e50734e9e8177282f83c5a330bf7833a37381df04a627ba2319b94230b839ef8f5893ac707a26f69b2cc1546046753)))))))))))
(br 157
(br 189
(pk 6 17 0x2bf9ac5660b00e2e3bf6ce97b3eb6eeaa325f4c829cec2efd6dc8919f2dab843d68dd320ab6e2f87fe974c461fea9b5d058bc18b38a8a92ebaa6ddf33264a4677593e830072161f0f)
(br 212
(pk 6 14 0xd26f85db9c5cc49f5d57695b722591108db720f34a4a327d65bfdf0659976625f4482e5d83d308b4c151bacce527)
(br 203
(pk 6 14 0x265744f14b896508be1ceb4f1df57329a66202569b23052cc18bb08e539dfe44e9ae574488c5e755b75d178ae92bab6eafc897dca33e9f)
(br 210
(pk 6 11 0x165df4a685bb38eb4bae29b8a5190bbecaeadbe1f09b5c8ae8b56422a39077795bda1b7ce526d702629f)
(br 224
(pk 4 5 0x5a57640d8d3fae34a69f)
(br 196
(pk 6 11 0xc24367cfa9a5f44d45f13813fd4d26f5d9f2fadba7e3704446f62e3977ca55c87a4ff2b358fd35d2215d83b0a6c23b7d76c85)
(pk 7 13 0x625d949ecd242349f65d6a0a232d417dcc8ad07179394ae8b8ea94d36a55c4e16a5c4e94ecfabf2dbcc9de690eadb96dcd2471769cc9cfbf3288d6ddca18ecc9a5d9321b8a89a7a4e739fbf7f875b6efb5fb95be3b70273663df3b7fa9a4f67cb6e691fe82b6eef3b7994f91)))))))
(br 187
(pk 7 17 0x38f47ed071688df1210874e28a5ec8baf27c0b93ed27e348879cde2957e458bcdebe00727c8885d79ff5105a669db439bc6f3953b4e66eb3417616f82f637dcdf61eb116656ddd7d78842349438d7ef89c5862bf41babbd15d7350d3e210bfb975dc5f16d906deb2ac4531dde6590aa8abf0fdac498a4fb79beca494dfdf899c5772b27c720a6577f6e6d7)
(br 177
(br 92
(pk 6 13 0x778d7ab1ff70b5efac9930a8d7532ac7e04ee220e544d3546fa6ddb8d330677588abab1f878a311c63079bf8e3fe534d9c6c419f3bd664727)
(br 159
(pk 4 9 0x229b09a6d66efdde4e9961f17)
(br 155
(pk 6 11 0xf898e6ee66446ee669d61f563773361f32a6c3ac426c3eebcfc02424db1d31495f9bc3a97a98568399ce901dac847e4d81e2cdb8858e9f5)
(br 169
(pk 4 12 0x5d93837bba6591d2eeb753ae193b441f33)
(pk 7 16 0x1d5a2f96b6e38d17bd9dd60da6719ec5a1b264e306d584c209321f64e3762904a04852e0d9341a6cca13f538dbc18d93214dfb62519763d98d9065d2f41ddf15d66f175787c77913b89a75d76dd407db750234c4dca5d20f4dde0472b1179bc996f64c9bce55d262e51aeb194c82b44ded7ab3bc3a25b1b077ac5dc308912ba87436320aadce4f33)))))
(br 189
(pk 5 10 0x522773888528399b0f876b95ffd2753e5709e666bc9f3f3eb9c63a747e78c9fae5f6b)
(br 203
(pk 6 12 0xb6e566374d41f46e3d14d47ad3320bd0ec6d2e27eeeb5d0d6575d756dc3ee1f1156b399099ee2fa6a5f75d18178a227e9f)
(br 77
(pk 7 14 0x27a6830d4ae3497d535b75dd3c3e2e3b8888d3aac57ed37c5075ddd465f2926699995c4cc88446aac998990ae9f95d7c9730f95a66698311d1c5074897d7c456e365f32ceae9a67198db72667e9f)
(br 198
(pk 5 11 0x20c30d705b9c8a0d3e08b69779141ccc8321f96525f)
(br 99
(pk 3 4 0x273c69d77)
(br 209
(pk 5 10 0x4f9f10d5deba69998c2446b8e645abfae34f39f15b7c3e5f)
(br 231
(pk 7 14 0x3e2ac844e57538b4995b70c69f05c418464bb13a64e72b2927330d28e69f4ca6d3300fe1aff2c88a32ac088d5f15639526b88532c5addaf8b9bb314f9a60c94c206089c3a01d87cd22e6bc211a58cabf0c68313e1f07329171a4a38d2ba72c44f3304621274a6ba2ee3987c3abad073290363d3)
(pk 6 11 0x5ce5842310669c2ef029f7385b7e3642afdf4c6d58469d5fb9c72fab9a478c8c92e54ec5)))))))))))))))
(br 90
(br 180
(br 94
(pk 6 13 0x124f64ebacff7b8dd5d67dc2279f0bb4ce27f9e7f8d33adae7d18827fef1bfd62881f3f1ab861c4ac6703e46249bd0d5ab8d256967d3283bbf4d66cc6339fc2ece27f75efed)
(pk 7 14 0x12c1c4822eaf4c166311c099fd0c0a58570db45586ee2e140a1a260cd4e2e7fb62ce8ca0e41dfc8c3a0398175aa846efd550c35d60a38ab0ea7cea7f6defdf1299ad5dcb11c718f489382ab5b48e38e985b1ef3e578aaeeded49610adee5521f0d4ce995e4f813b74134cfeda57a28ecf))
(br 112
(br 178
(pk 5 9 0x34d0c5305aa8825a6d556982fbca3575569c1caf)
(br 170
(pk 6 12 0x15e6abc4435accb7bc3f00773bb348af15ed69b912dba629ac608888cd23f1d644d405ae8ce411fb9a473560b8dfaded41)
(br 94
(br 72
(pk 7 15 0x1bcbd37cb775196ceb3f6b07e83419a38819808fdac716d0add50669116c6fdcfa0fb31957e22f9656e30fc715780945fb75a71f5a4d7133456959d56c7bcfa08e271b48eb58d9195c515dea62fd2457cd6d38cd247)
(br 99
(pk 5 12 0x107d9a41f1defe38aaa8c45ec553f01f3e2387e71abc22ea9bd7)
(br 80
(pk 4 10 0x1f4c15dd34cd545f8ff41e686abcfe69)
(br 36
(pk 5 8 0x116dd305bd9254d4107c578aa2353106ebd95e0f81)
(pk 7 14 0x5e27c4e7c3322870dd6ba83e83539d10575b49292aaaa9ab044357c507df3e2aa09fd3714c9b96f58aa75a54ac879a2541b704ffd760a085b37e7c21f24b796348e2afa7cf8b40f703324a06f15d0531bf9bc30a74c83ef3870d49ab61ad7112160e3dc5da6a8dda604b189db7ed143403495d05f3f06af01f379683555e22d17423bb411695e7b55348fd371695fdf9fb3)))))
(br 103
(pk 6 10 0x71f6af2373d8e329901c87c16af02aa722d38cd36d39622b3551fd35b48758e493554064073498c888fdadb74caf3b741)
(br 99
(pk 5 10 0xdeef79a69edf11fc2cfc2dc35514ca57447a31122a6d7)
(br 97
(pk 7 19 0x5d414a673b089d4311994ad35b1879aa7379d4cfc6e7b73aa6ba2db30db6a128526e52eedd7433fa62039a505745aabd602cebacbb371727c5d4a8b675d1c2d4f85c2d55eb0e60420adfc071040f04142b5183ed5c1fe0b902d5caeba0b02af)
(br 107
(pk 7 17 0xbc4a4e35d3960f810a6465aa86a23168531988e2239d5a2a8c579c9ac353fa688fb1f1e757e239fd34eaef4763a6a09a2988e7203e14fd82f8301cd2ba71871ca619f1ad06a8550ccb55f9a5178234b8d745c564d1c7d88c167b6d2271934d238d51c6d36d1c5745c86082d5e07acafcd21fb5bfc69da20eaffd8fe6850822d27c235781b3)
(pk 7 16 0x43be222ba0b5515ebb06719a456e72abe2ae6f77b9d4753ea69abf2bd54d2ae3960d8b61e2278f585c0308ab8fcde99778115e07899a3a2b414030e68b4e059a5466eebe464839c100e2c905aa3f6ff5557876b083fb11afd5459f582933aa7e722bba71cd0d2f67eff7f))))))))
(br 92
(pk 6 13 0xe2145a050e356038ce598ce29c97dfa4a191045b4fe6723053b9aeb810e9c60adb48d6d0cd2043a0a71dd)
(br 178
(pk 6 15 0x15ec5c460892d5415df8b8b576d9d7bf9a5d42675e697f269fc2f0cc36c53c9615d69f7b10fe5a695577baab8d045338a6f69ed)
(br 152
(pk 6 9 0x6d7b34826ff17dd6f9c45d7c4fd06da42de3fcfdefb9df9dfa58b446ee1353315df0f6bffaf)
(br 157
(pk 6 16 0x166973a1c23beaebb25d60a1a975b1de9962ba59f2ece27b0bc4737ac14226f8bcd22d6271d9c30b44c8138f7fbf15fb4c03aea1)
(br 117
(pk 6 8 0x34bfd5c7a6fbbf2315bbf11ae8f6d81484c5d5ffde1bd156c8668c6c5e1117bbf3f6b552d)
(br 97
(pk 7 15 0x21e0672b51bf73eefc57bbf25bb8b4c45c4dda4162311699d4149b8a7be2b5f1abdc173e5d4321ab21f788deddd898d84caf7b704c45ce20edf03390532bc962e3887108abc0705c08b77c13577411395d6ec73ebaac5ef67159cafcaf1716b11eecd1b8afbf1e82f7cd)
(pk 7 14 0x2c10bd4ce3214e9818de1a8662e0d23d0cea66362e963ad6703e9b91b16113168df41909a5ed4eff0aea451c403be962d0eddc137d609c62671231be23704c0cd29b9819a53737e23ccd67154d2579c4470e29aef11d2c5d8c3)))))))))
(br 186
(pk 4 10 0x1bfa6dda6e2891c84fe2669)
(br 120
(pk 6 14 0x5e0a3531320bc0dfdc11edfcb388e1f8895ab95c74ecae5795a5e6db1c7b981b82239091ae8eb818e242ba23c92743300cfe51c3b7c510b6fe7e84712b4b)
(br 160
(pk 6 13 0xfa9e6d36ccbe284499e28eb1badd7b963871ef04fe339ec5e0ddb53ec8e2213e332c16338d)
(br 80
(pk 7 13 0x7f9257b4c9b2b6d3facc7ab6345cd353b6becf1344d9e7f2d69b68adb4229f2ab63d3f8d17ab4fa5126c46922cb4d9e921a2a9d995b4fe494d8b437ac322e7715d550c5cff6335fbe07cae3f3dbf96e693469e807c1)
(br 180
(pk 7 17 0x382433d64eb2ce43dc7a8718d8d0e2e0b6a1caf03f0cff7f13c764f4da48321b7eb1ef044142339fe9c77439ed08740dcee7b690e86713f86ace542adeb31b4ecf594d8c6c6db170c6fcc6f2ccbdc7fb3e0ed50ce1a7f6d7f9c434d1b9c7823b19c848f7ce08a20d06e83592099c950d5b5932aa9c62e9f)
(br 178
(pk 4 6 0x13d65f8c929abb6993467df)
(br 48
(pk 6 12 0x1bcfc460d0ffdd0e4835356d0cca0d73e01cfeb2c6c1fe9b674e6af1709db895b6b75ae0a0cf)
(br 92
(pk 5 8 0x43b82b21a86275d50e4acd55b03574ce9e288e2af)
(br 72
(pk 7 17 0x1a62edd5b555bed30cc039fc6f8f46dc6fd3bc103e0d342de87dc10cc636050c4b8714687ea86579ffb87e7f7f979feda7ff3134deda84769d36c3d7921121d0c022fc0287e7fad1b819b3f547a771ed24af69baf7439a75dadb41620e225b41f6eaaf350cf16eab6a746727a1181a5bbadbfd924a7ad8ce5b3775cfe562ecb3ed19d08d)
(pk 5 12 0x3824216731b77b1a19af18dbbae846ae5106fcd64dd4d3bd6a9af339fc2337a1df4f))))))))))))
(br 182
(br 154
(br 144
(pk 4 7 0x990ce36f995d426a727a3)
(br 183
(pk 6 15 0x7e9bacc5c6735a27438a326f59afbff7c5f05ebeff1dfc368ae9f9ac8b7b1388823fea6dcd6d1606089e8dc8ad4e5f3f85d86b0cfc9b945188a9ffc5e3f9359881bdaa9fb1)
(br 189
(pk 6 13 0x14b190fc5b72958ecc4d6bea313b928cad5e11ea3728c58cabcfe818f6d1a31f8a31dd295e636235f3f93)
(br 120
(pk 7 17 0x20606aef0d728067f1fc351fa95889c1f94967861a33b7dcf8f96a3728cf4a2d9f8ecd6a9a758afaec13ff8969963def53b93bdfea52f846dc7302f3be186a0ebed13f9f8889ecc0d52e1ae506bfee9599c86bff221d0e5ffa30b28cac0d68330c0989d2576e8dcaaf)
(br 84
(pk 6 11 0x1df9ac0648f866bff3f8d63f7784fdc1f3cca08f05cf6990377f465f27d5e1103577b94031f84645afb90be0b41da26ba357b1)
(br 156
(pk 7 15 0x3b3a86e1f112d37f95ac8686dbeb3615d2cf510211e2e2890d8c8353eba048c153aeb452b5ad40cd17f8ac74ae240e1aa68395bbf18cada32313e861591f74ca04ff63dc05d5141cbbf6e5)
(br 186
(br 96
(pk 7 15 0x7e6507e460daf89c3f07959160a2705aa9fffc17751e09f9953e02d57fe8c3f7f91218ce3b05256e5e7c6735852c38ca8c766b0daf835ae58627ffa503c0c7cf857cf8ce1a0fb04fffb73fb94d6b1)
(pk 7 13 0x1118dbbf065595335889a2a527c1e9d3fab0d87e4e14d290335a6b01f0c11acf6c34525645aab5a219fa7cd6a394c523f27dc6be07e229d0af5186bb9e1a4f2706cfffe0ad765e6b42f0d5f0fc891e7fd1b1))
(pk 5 9 0x148fc8b1df82cec443bab48b2cfbe58036272873088ffafff))))))))
(br 144
(pk 4 13 0x520d8536c0fb11c0738c5e2775a6eadf)
(br 120
(pk 7 15 0x1ecac2755302a35acdce694e71cfd28eb47a63615aed295e2e23b6ff0d3fb942d9fdf14cb9629cc33988e719dcab57219c042ff694568e6d6b480e9a576d9ffdbfc2595e7ff6ff7289d7c7dbfe9408bd6db00cffee69469aff3f8ee0eea16074e433ee526d98f4349a22ff1e86bac7326bfe0cb35b1d9fc35d42c565b9a1aeade69ef)
(br 184
(pk 3 5 0x1cb1fb69129)
(br 178
(pk 3 4 0x1ed0772b19)
(br 204
(pk 7 18 0xe4723ed280b5156e51d68e475a2b29616d5b050d1b5f5ec8958faff2256f78cce9a6fea3729f457be3b35a651b48e323ad3ff7e41dd2cce5ae3715b9d6dd4fe750734511bd829ffed394e1037b53ab72abc0a8bd910ec39488ed89977c75bf4af290b)
(br 90
(br 156
(pk 5 11 0x1b39bc6fef3d1b93fbffa9a40c5e7d0be372060ba3)
(br 96
(pk 6 12 0x633b48b9c7e2a8289fa53fc07418b04882cfec5c863355de374300ad35bfce59e55b0b46091067dc6d06c3e0d87c656a36219651a24fe3f88c350d562fd)
(br 180
(br 92
(pk 6 11 0x1cb9e20eb7510a7a6e3186da7a18ce4f6130a4de23390c1f36919b4afbf2255a539a5710a5c48c8724ebefe8c43c4895cda5)
(br 173
(pk 7 14 0x10d33df9ca6aa8829d6177755017d6331e82e44a6556c929c2c1d148dd4fec699cb5a465b45492b7393c5cefc644870add3393b79e359c869d315b98669a39b9ce648ff2bd3397b4b9186b1)
(pk 7 18 0x3ab6c97b31ba51ad0e7ebd9da525182dac30c996146eda6f4b1b53b4a1434726328dd334aff432318b5149051b3b11134aead28dc7fb19d9d182e4dfdc863db51e7d0cd25e234b1a506a6f720aba7cff5b5b3c9e149ea5ee1a23b6699bc4ecf35a174943a5efd349a8f83571b5b6995ed159796c6c72342a23e347347d465ac4ca3735a9e94c6ce7d91)))
(pk 7 16 0xa371957fc864fa79bb40c01ca472f5108c01d3330f803ace4fad948a74a133cfc1ba2a8bf4e98d88f76526a21fd5719ad74fe33f6a38c5292235e24f8e0ad537d44e740c6771d2aeca670444d25294c02f5134cf129719d6823059d690777cd278b3f3c75a8df77ce7f15bdb5a0ad8c9d6c1df169218697b1))))
(pk 6 13 0x59a6ba7222aadf3e9ca0c2f836cd45a6df55ef03f88a655fd7c5c82d66d2704de8320619577daba71663b31fa0ceb35bfb37a5))))))))
(br 178
(br 94
(br 176
(pk 4 6 0x4ee1f3e5cc127bdb95feaf)
(br 184
(pk 3 4 0xd7be93eb3)
(br 124
(pk 2 3 0x61fa27)
(br 180
(pk 7 13 0x1d6aa7296dbe72a9d3eb8ae1a9b3b7f8aeff3ba70af46ea73b0d6a751b9da9d67b62733b7f86867112daaa76a3dfef3496c341342fee514ad321e2d67f2bc22118dd6e69b5c6dffdee59e7953c3534829f27)
(br 183
(pk 5 12 0x2dc1fdd4fc44eabb2761f2ddfe690f4f19a4693)
(pk 7 16 0x2dbb4c73bbc828f8886dcd7cd5917ed3491bbbc42a30345c89de17f5e0b6f0ffb91cdce00b950577343af3b4f421329e1d0d3c9f0b10a608853d67b60fc16431507167d323e38a83cf7b72abc9c6068546d444ca6dc03685a8d5110dc44e8c8dd169db6b6e2ccead9cfdde7bda66e52dadb9cba2a75b9dea37cb6d2bcc0c1e77b6aec818590e4fa7b695e035b739444a727ff))))))
(br 90
(br 158
(br 157
(pk 5 6 0xef37a29e510f7a2cf08bbd55177c233490fb)
(pk 7 18 0x519033aa916dd5041645545e6bfc415d7f2dc296dcd3fa66096827fb7ecb723fdede2f1a501f55a51aae1f9a217ffa228baeb7d5e0a6bb9e9441c2ddf378e550ba17edfe8f911f8b5de08d250fe8ffa9fd3e4937e293eef2dc5aea34b3ee365711112aa2d61a7fd32a9c6cd602e0eef9a864f81a54515da66b212d7d0a3ea6b430721c557cf))
(pk 4 8 0x8fcd7d754f0afdf13295b91e69))
(br 158
(pk 7 17 0x14b0fd773859e2b0328d1fef3eb8e97430b349326e05cd6fd179f53ade4cec21e1f264f82e3d17af17ad71ce3a3755fa4f840df78ee583fc3e3b615d20673c6eb3db0d6a1af12926e3aaf79de65efe695ddee73bd460b34931f9f4ec176fb87c76c0c2dde73f7f35ad3cb2eb07355112ab2ed)
(pk 6 15 0xef8e07631a6eb2c0cf183eb88a22faf18775fa65deaa26b8e7641520ee6be2faef5f7eccd29e146765dbe3c7379041df1dff66dab7))))
(br 158
(br 200
(br 144
(pk 6 13 0xe998450d3e41218b7611342e5072acf0f9af429981187d0e06219d224632ad46110b606412120e01c5644f7cda50d)
(br 120
(pk 7 16 0x72fe5b88a663e844ae69ec7b3ac6694b706b193fb963706fa3573b1fa0c1fbfa663b7ad8388859a3e22fb98c83bfa115e99b94794edeb4468f88975add88676c3ef5a056b5141e9668595f87d957f338adca6615e067299bffba486ba87f4b0d728296e7d7f8d7a1c2e73bba105c76430e69134a266179a448edadef)
(br 172
(pk 4 6 0x5924ac8b858c0cd693e161a67)
(br 157
(pk 5 9 0x2cbf99da6b634cdf67d5f94a62318627d2db27d5805d2b4e7976449e4d62ab46e5)
(pk 7 17 0x77cd3f90cf1014e369bfd473c5e501208e33b7fa5b87f1127a4869ec063f84732a54a36c3768ad41e379e7f21279ffbc677295f344d239ad00ee44127cb6b369b9c33ab7f9a60ce93dd5b9dcafe57fd6213e5e339de86412ee6908850c9f11a7837f9515570f82271b960b7790cf7ad15fc6ea3224850c16597deaac66fda5)))))
(br 112
(br 154
(pk 1 1 0x7f)
(br 106
(br 180
(pk 7 16 0x16aa27cbab462b7e9541c44d20b519dfa8987d85df88a8c840b348885c04c61f58c5252a99348ad5470f82c45ad0d2ef05bbf2366214ca8cd21768da45326928d6aff37e7b0b3966a223acd3c587ea88ee9346b3218ad60828e6e783858aedbbf18ca0a182d5f9126b37913bf7b45d9c424173f7cd)
(pk 6 14 0x3be5355b35a64269293fc3f1db889ad17f34d2ea4d94d37022ef17e23419aeaae429826b78223b1))
(br 90
(br 164
(pk 0 0 0x0)
(br 157
(pk 6 14 0x15156f6699d101de57b02968a3f90f3ac461f614c8dfdb77ed9cc67bcafcefc2845535ccb6cf4657693db677590ff39dfbbd1b91d3)
(br 177
(pk 7 14 0x221f888eb58abaa90b9087e0a6558d64517e92a99b30ac7a39e655ff5745a168fdcacfbf2bf37a0e2bf56f2a8cfff63720e1acde2d3f7b57b9d661600c76e213fbe836562226091fd45f488fc858b9ef)
(br 175
(pk 5 11 0x274e416f9606683cea2b4218c60ffe47f0b3477b0dd359b5fd)
(br 173
(pk 6 9 0x83f5f2d33112efdf2da4694f9f11fbfdde4ca122bbf3bbbf4f18396dcfdff477fa4fa5924668ef6e70dd3696b)
(pk 7 15 0x10a1a66ae0595a198f39a8b4c623e341ffcd2d67e7f0aa28a1aa7d9c2bf95a6b5dd1bb0e9a8cb79ce2bc34e4693980fb3f557f40efdfd0d574d5fd35fc462f6425b3cc27f5146effd33935a435b6209f03a8f50556f7f7bc379adf357e9536747d0b9c1672b4e868416efddef89a5ced6ff99))))))
(pk 7 16 0x1d85e247397467ea6e022b9db6711c1906df046b7f95ba80b20907e685ded8b8062bc7f1bf7056447065ca18b3ed8d85b0688b5a64fe7257c1fa3f5990b491b9ec2cd2030bf6d38cacfe42f69a41cfaff348fdadd43f2df747e6b9ef3ad))))
(br 196
(br 157
(pk 6 13 0x7f216f84177bd6994b3e1f4de946f456177e4c15291a3a1e3be3ad11bb177e697f11187ac0fa650c460aa33485450c895fa0e3e377a677d3ee5)
(pk 7 16 0x704b71fffc08c0b82aca31ebac153e2110c0b83d434145fe95e5221bbf291711f1ce096ee3dd133217210ee544dbbfdc126091ac8a777fd757c5326f41dcab738fdfc753f9a5c8ac72729fc85afebbc6b11ca2be1f393bf61f28d0d3e23729a893e8ad243f4fae7779490b782b11b95c7fa395cfc4df3fa5))
(br 156
(pk 7 19 0x4d046dec2d444c01acb829553c38468fa9c26830116741c6ea7e0db3b1c10b53ccc3b864d725380cb2b4dd67d36e733a55856d3567ea19cbaa7c3b591a1bdde668fa0e56994d1dfa9d589aad3ff4efd182a742e5)
(br 84
(pk 7 18 0x21606ebc12596e6b6d808ce3eab1faad606429825b9cbf86376c770d4ddb9a338b581ba8ace0837775b3948417f457eac1735cedaff260a7306eff3f7f07f33a1b4ad9d535c96e9f26bfc9b12b53e7f9a21114d39546ff1bf4a9a5cc6ceef6e7108fe6a586a4931fc35656f6f78e096f6c26ee7763623f7efb1)
(br 90
(br 180
(br 92
(pk 7 13 0x2349435577ea310fa8c1677887c0fa1c737cb0588d548ed15b09855492235595a4411560b77f7f3420bcb34d6eade1dfd292e6a19fc460ada1a492956d5d1f20cd119850c47b4ee161a4475ee6f55a3df)
(pk 7 14 0x1157f4a5547cee6fd1505deefed8f96e710b1b35b4a2be1b67cb59fa777fd4339adfeea34e3bda2adb0868984dc79e2d444d0d4171d3c5a8ab3486f49ea1adaab4787cf616d2c353c5dfb78044111a39b177fdd582644b1697f))
(br 157
(pk 4 12 0xd9dbb79587d4988b9fddef5a4fcd)
(br 117
(pk 5 9 0x7f0b8e4fffe0468f913fc6e7ad1113570b05d1f3f88ac6d55dfdbef9a1c611bae4d29f)
(br 92
(pk 6 15 0xfd46e3b9cac7196fbe0476ff7b62d0730a6aa2090fde2d4b38a2e081f80e29d296adf9e252b8e69fcef5982c5771c175f9ace395f79102d53f96feb4227f69)
(pk 7 13 0x5915abae72a886addab858870d7db9d5567df6c265d8447f665b8abde2d057bfcf846750d6bbb2ddcf5348ef210b77e2aa29371c16efc09c34b97675df81536ca5538b4299c6134d77c34ea49bb71d4e6ed87da8f78ddf1fbf43d4d22e3b8996e85fe7f913322cfbbd68fe69fe1f9588dde6f5e3db674c95a16f7f)))))
(br 94
(br 92
(pk 0 0 0x0)
(br 120
(br 181
(pk 6 13 0x3f2b518ec2173a0ed83956697773a5bdbffd3da3e566363d1cae912c6485bc7d39239ad55774e9591759a31b1aff)
(pk 7 16 0x59a64eed8424b598698d88ed8b6adcefe1d869a4036b16566e5946ae174bf42b7f35ae41fbaa651b9d95e062b0eec6cdeac7efe1bf17f9f5eb533391ce574a731b9f2dd5ce115511bbdb2aba80c3442fe750d1f2d56cdceea33d2b83337ad2946743aeca85cd))
(pk 7 17 0x3b20a17ad0aa217b2cd78688cec1ccca0d9bfa5b9c87e10eb7f66e766575a729cb77f9ad7ad26a66e43b55fa03067aa16e6bd04896ed0bd69155486c3dfe88ffd4cdcf790d6cb753a0c37ed47d5d4e85eb703)))
(br 157
(pk 6 11 0x11285d490af177cd0de3bbc4caaa72cf5ab21733956cc2f5905d96d8ca7390aa99567dfadf7fd)
(br 197
(pk 7 12 0xafcd7a1ae69393ed189f43e71f827e6fdf96d8185c5eefcdee7b33963b85d0cae47d1bb976fe8e755ab3b6de4cece39bd85ec4227ecce47b411cb7ad2cf1cc271f0b1ca8dcf1bdb23e454e9ee1cc2b498478eff73f78839319c9945ff4845f85d67dfcd)
(br 177
(br 111
(pk 5 13 0x3ad3eeae735e2fc7bd1c3b2ef09085c567215bbfe90b294b79548703)
(pk 7 15 0xaa37966056a0e0f9dbd69371c9f0262eaae3b0fbd6d99cb27ce44228fda3ee7178a4522e2f6f26e39dd545ee3fad0b1555ab95e751f39dcc6e08e7e3f68fbd688904e47391d5fa7637fb6ca99f4850f0fb8e636f61375f0e3d6a18f49b8e4fe061eecc8807ca49b8f14f6c6c52de37d539cac8fc3a749ffa3af1137aa91dcdbef))
(pk 7 13 0x2213724cce5d793ec3eeeaa2cc9b8fce13f97f1098a7778ba13927dbc10db73bbf34be5a8c26ae6f51bafc3e2e2766eab55cb6efd3ae3a1ef9a53e15b8d8b93ed6fd13387ce594707385bbddd672ad4375808bdb35bf426eab4845d3b6d0e0ad1f8ad2123a65dff5bcae5e044a2f1edb9bde3f415a3f37fab329606de2ccefe6f78b0329ef176b7df3b)))))))))))
(br 154
(br 94
(br 183
(pk 4 8 0x7235acc685c9f4f3f96ddd5fe7f3f)
(br 186
(pk 7 19 0xa70d7fd6dd4def61311d0c9f20b44b6e86436888e6b4bb6b9e1673edbb7c7627fe5b7579f8eb6c34e5126a94c4d4ed7ff46f5a05b444dffde7f91075a72ff88a3cac11e6fb7ecac7e1a2df130d6b435535753f19caf112f53f481affbdbf835d46708e0f22f7c239d68bce55f)
(br 176
(pk 5 10 0xd4ad471cdfe6f0fcf7d2ff0b15bffb86f0b9823a48cda56ff779ee5)
(br 189
(pk 4 9 0xe922c4cad461054e5f42b6e210dda256af)
(br 195
(pk 7 16 0x768b09f4cc1bbda0eff4590587cbe7e083758c11f9d53da2319d9f2dd48b772106e99aedb757b0fd18864b424fa663f1d8e5f613d1539d45eb6eb3556d5f577ade91748b590d07a17ad7f8a57adff617493ef11)
(pk 6 13 0x5383f3b7cbb6e1abd691608aa832761dbbcfc3522ffc425601a1cd57bc44effc9853cf1d8b6dff9746d1e97f89f0ecebf2d1ccb6e1ba6746b31fbfd162fa9f0f88b56af))))))
(pk 6 18 0x12e4b51a3c9f4cc577797c2cec2f9d9bdf171c9b6877888ffa8b837db3aef7afb443574a1573b7ad0ed48d9fbc35297adda556dffb31bb2942267f117ad7fb94af))
(br 70
(br 112
(pk 4 8 0x58ce47ed5c4d63c766b5)
(br 90
(pk 5 8 0x2bf007573aada1af8dfce3c6a437ed434ad17db6cda7f5c7)
(br 96
(pk 7 18 0xc6564c5dcd9dbecdc7041b3ef97b5bb11e2388dd5bb435f738bea4ef37a0ddfbaa1a56fd1594f1c619ae3baa1db1712446c278c2fe1f57294d456b0889bf67b31bc6f5f7d62832cc625b2fc8e4aad9445b79d9a0d0df5e31777154c5ce9a2f8bfb398b7bbd9e067607c6650f8c03bed9ed2b71c0befa3197e0f08e062fb7d98fabe832b6276bb)
(pk 6 12 0x6f452b00e458aca564f1863bbf77b698c9ba55d4ce761495f97c8b7394f560678d1f1739cae9ae787132be22572f85db01764dfde298f9e33bb3))))
(pk 7 19 0x6108a9cdf5cc211e9e387ceb3f0d76a1ba912aabe2ffc4b69bce17c473b5b721bc20d9378baae1f10c8e37a28bbbaa9d95d551f9bf49223775973e0617dce2e757797c5b7777fd75170afe9ca0c8ec0dce4b3b309be69a499cfab97c41e705feb4dea4ddcdad377fae51d2ad5d341ed9f02d32b33be3fb4afecf))))))))))))
(vacT 194))))))))))))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2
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

private def cellTable : Nat := 0x4002660014b0005436ada400334d9b646d9b18004dc00196001ce6b9ad35ed640015e0006b00033352d440038a00069001168008a9a468e001fd00005342d01a267cd2b3c6999d8001699c66cd3b3500051332cc1aa65cd5b2c6c195800504002fe0008a649918002499063e000be6398d326c64001fe00163000df8005598861cc4b0c62985316c219460e000c3000e9800789805fe001aa5f97d8005717c5ecc0af5000a28004fc00290bbaec5e1752f2ba40031a0008e5c971800341705be001585b96d80058400136001c9000de2d2b416a59e000d5000372cab216658cb5ac5000b72c2b016c57cb9abc6095d8005f40036200055001052b2ac4003e4abaad001068007b15454caaaa5000e68007d4000fca7a9c5414d2a2a6400394a5a94569498006a40009e000845194528ea214850cada850008e282a040018a001a70005027a9e40006e000724e939800129384de000b1000c9800271344cc9aa644d9312769813e4be001164b92d27e9640021e0014c4a9298006dc001c893a4d000538003240011891a4449121800294001808fa3c4811d24a8e4001e200174469192368c12845c95a2d000698004791444e0013d00029800814000b887a1d000f421a8611042e001d8429098001890841e00184419058002d90440c88a04449018004e400176000d83f8fd1fe7e4001c2001463e8f91f67c1003dc8a9ec570f580044c0015a00081000301e2784000f4779dc3c8ed800680ec3ae0009900019800750e839c749cd000e31ca720ea38e000cc388e11e67040019e00199000e11ba6e4003386d9b4378d91be6c4001d200087000d61aa6a0d634e001ef0002c80005c004106799d00013800018cc32c66994340c9800808c831e000430010718a620c630c689850004b182604002cc5f97d000d117a5e0d22ee00181000ca800690b82dc5c96c2e8b51ae5a4002f2001af000dc8007ec001205795d000f215a564000fa001d100032800858a829e001e10001d14a520a628e0005100000142504000e2000402789d13e4e0a226c549342a8991564c0b025e0018b0002f12a4a4003fc4992425891162480b223e00165000b88006788c22c46914238898005dc003be001b5000108000088420e0002e2088180004c000583f8fc2007d8007e4004343d8f50000f0f23c07c1dc428ec21875800278741cc438e5000c40e2384002d8378dd000d98002e4003b4358d5000e00d234400304338cc1b0650da3208818c598c50005980075c000ae000230001e0ba2e4004460006c168590b62c40042600088158550ae2a05e14e0018e148510be2806013e0015a1384d8002ac0017a000c70001f8001d04811e00078118458000ac0044c2188500100082200440fc2487c1283d0961e4002d01d8741303980050c0024200191000c38006ec0008e000760c831066180340bc1a85c0d82d06e160380ae000db000750521440022a000f50005a04a1202608c13845000768003dc002e40f83c0801d800374003ce001ea068190360c4001f00b82d000a980020c0012809825000cb80006c003b80781d0010301a064003ec05814040090220401401c0a80c070050420202a00c308043d001

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, false), (75, false), (77, false), (79, false), (201, false), (199, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(brp 181
(vacF 181)
(brp 175
(vacF 175)
(brp 189
(vacF 189)
(brp 197
(vacF 197)
(brp 75
(vacF 75)
(brp 77
(vacF 77)
(brp 79
(vacF 79)
(brp 201
(vacF 201)
(brp 199
(up (br 193
(br 203
(br 179
(pk 5 12 0x8f6bd611d50f5636738dfd4aa818fe36659d6ba64081cd)
(br 177
(pk 7 16 0x499cea1227799a047f49acf9ce66de81c0404ffab3b1b22427bd3a298935681b533bcb6c66130b928c2feeead450213ccdebdab0ea05470146dacf6185c5dd5a07013d2a96a36ed9f7140a09c8fe13eec272ed1b632d5b76abcba130f916a1436dbb67f7a4eb)
(pk 7 17 0x6ffd0c53ee2df559d977f09339defb530b46c42eaec1c65e7885f5d5aec19ec665e92e216b398a4b8ece7314f50c0819cc68ba2fabd4497038d4f3b39f6cc8cc6b6fdb32946fa5cce36e42e0618ab4ea04879dbbdacd05cdea681ba8ec9703417db599556f8ee90b)))
(br 182
(br 191
(pk 6 18 0x11e0bde92fb4a8d9d8d64151a077bed2a211d05d0a0bd575032b49d4d2e27bde76a26f6656ba8d99)
(br 179
(pk 6 14 0x32d6aac2a5fc2b08994d7f272126dad1b4c4f45ab53240cea06a5fd894c6de7074d47a4a99f)
(br 123
(pk 6 10 0x388deffb632ce574df1a3b1e06074352ac43677a4b1cfe9f6c062d0710958ecf934e50940f5)
(br 139
(pk 5 14 0x2e910f7a68f40f6ca7ec4258ef3a8c7af24e21553907031d75)
(br 185
(pk 6 13 0xde316f1d3313409d93cccbc56c727d33e2b3319ba3fab7d93d11f44cec9f7431defe5e2b63a9089beacf89e8ed946a2ba0b6f17)
(br 195
(pk 7 15 0x1afba47714b9276c3aea753339c2ef4341c65148f4b9cabf4626459ef781d2e39079edf6ed4c411db7f1437d84e91d8ac52c0ba45edba353c70c558ad9a790aeb2a0469297176f1d70a66394b9599a088f4ba0edbaa9d5)
(br 235
(pk 6 11 0x20cbab40bede711ee5855172aaa5d981317ef4968fb1c9777b613dfdbc3545e7971d5257d3e97138ca3d023d28eabd92e811ea0b5b0b)
(pk 7 16 0x2ce59cb7b951a9d3f873bd2e8fd64e80d1e17c2e8a5e132f555985e431798a7c715fa0a7b08c9d1789ef35a0649ded93425d5ff4686b782c0082a0e55772b479db79bc1dff593a1a02fdf783a052f167da5e8897dea277e7018419f0ab5a5d17bd4524ed02163a3b556b3785bec0672a333d427310b7f53494095a5e9))))))))
(br 179
(pk 7 17 0xb57d271947839489e8fc692fea6a455ea984c7bee6353460ee70c7de3d3c23cbfdd3cc7dae19004bc4efb13beab023dd569bf8381a928be84786262ba1299461a900ddedd7babea55a842f06630351fb3e103fd85d53a540cec27a71c524f8ea83206fa4e1aa55b1)
(br 191
(pk 7 14 0x2153ce56a63babef3adf4f9c65dfc04756ddb3ea1378472faf224df61ad6671e0b46ddb752ea1317715e5e5d779f753235b936443bd44edbe970309c4662a107d3e97c606762717d153e8fdf0c5a86dcef7da8a4885be97030ddb)
(br 123
(pk 7 17 0x1cee2df7f452bc0c5d38abdadf270dfd5f2ab7842475c166a2e098bdc99c36d9261a818f3785cac2b7f6dc79c8841f130303e5e816257c0251546011dc17f8f9356b1086b6ce751838980d74220e45efd916b1e0639e1abc567643756f8841db6d9debf9f)
(br 98
(br 177
(pk 5 11 0x7284bed6ac7453599cc62be67171c3b096156271921b1b5e3ef7f0f4936b81)
(br 160
(pk 6 11 0x1c865c12b8657d0d741d39d8738bd16af81c515b0bc395f0d888b074e566b46aea5dc9d8ecacc8685d4e56e0e3033b01d7c227d4bd59f)
(br 178
(pk 6 16 0x2b071b09632a52e110bae58e8bdc427761d7a190ca16054840a9ee4677109eaec680fc353d53e1cb1340b1d4a5d7634446f19dcee110d40c9)
(pk 7 14 0x492b3b2179ce52e9d3426ab1b675cbf81a94927ea18a5d3a7c0d3c1c33b0a70d3bc54d1b0b1d839c8a71a49df7030bcec0d880ca43cfa7872fb40cd52ac07bf8e3bab089260e72c651076b5d2153e044e83bf99cecad399))))
(br 169
(pk 7 14 0x3ba8eaed57b8f9881ce45a76cd0ae6f573c2476a6999278e72eb9a8edc7a2bd2f9e379df50b8c49d7504c3ce5e7379383a4cc98098a79da2fd9210af35f74f07d227622157de885c1c60bcd7f57c173b2b2f3d03e2bc1f4090eb8f97998adabee33cea9a32710ee7231cec2c9932bdad8a143be025ba3442ba160ed67784b669)
(br 84
(pk 7 19 0x2e6bd4ab5b9108cb0b7d2eac0c196234aab05c7a348f3267bcc6763aa25cb6b568d9aa6cebec32dfd6aed33530d0dcd675458d1afb319d85d271e0e76904cd8cacce7699b1f714fb4cf780f74e53e9e62e73ec93ea661a9)
(br 185
(pk 7 16 0x30109876bac32f45a8c56ab24ee782fb90b9583446adefa9c1d985b29d46562aaad74858c70cc82ea276dea546130f74975218e2b498e4e136f6ca8c3b18cbedd9f0e5155b5a856c39ca2a7c3af875d7a31836353c444dc58403c6a295efa26afa2f7b1)
(br 177
(br 112
(pk 7 21 0x14d45343d5157121b49b582e84a2456d6dae2daab60624e97a7a7cbeb545c6cebce44ac165a8926a2a068715ec644bcefb0d00984b58e93ce575ac2fda44926c61dd5c253ede0db518d4cbe17ed05cace5bcf3bed8f091d738ee49aa8bb3)
(pk 6 11 0x75dba120e99d55a8aa723afb5ae303a2eba4983bdb9cb0ab0a59096f7549d1aff4c89274a85c3a0b1976af3a994f0ef))
(br 173
(pk 7 14 0x4daa3709274a8be799a29adbd89dc8d6f233bf0718ccc862c70aba98f096fa2b35045dc460f86e305f7d583796b76a5cc50975320c9d8dc25e76f8774f56a7096023ac24651285451bfdc6c348dae6c3)
(br 180
(pk 6 14 0xfa62ee9f6a660e27638903d319a4c97047c1f13774f884f76231771119a6b7b2c5c6656c69ed6b8e0776bf99c4807da66c77749bac3)
(br 178
(pk 6 16 0x270bbc9d83a252e4bb7d122717d487424bc95a13e725d12369edd58f36186754cec1e9ee1c1a71a1b7c1df52a9b84a4d8629df77a1237a9975625d3a54ad350949890d)
(pk 7 17 0x18c8ccb48edf4de76b8601c35adbffcce3651152943ceb0caa72121dc258ccebcede9e92b036fe3803c72731fbc39a0abce705093b03c737d8dad12a228e1fedd43319c8ea2deeec69c31905f68576e4f3b76e3a17b044be3054a3de493adcb75385425c11c2f7572bb4cb3b4249f629fdbe3838ec4690b))))))))))))))
(br 191
(br 182
(br 159
(pk 5 8 0x3e88520db45e2d1fc7a776d626621904bfde197bc2397f1)
(br 98
(pk 5 14 0x4f441948ed950835e5d6459ac5f1e08d05426302bf14d68f795a9a5097ea305ff49)
(br 188
(pk 7 19 0x5bd70413039d1696f5d7eaa03c0c79604b7cef34593805c4d49a0b172bd8302f2a546d54b733a9bfd164e7e05e6a102aa9a7ea8efa07d70bd13b0829ee0554b7de3ed3d8b4ad412a8e9a8b48e0d44ec2e07a499)
(br 206
(pk 7 28 0x20418bbca2a38310d7e21b828abf51992ea7919ac1bc63d02f391e818b1c5054217bc1e83795bdac8247b32d6146881571777794065781de03d8f41bfbedacb481668d10f301e74036f8a2d774f47885e5360bb3afb654a8de658f0303ea8360c2d71774aaa8d8ba36891e0f69ed02f388f5fbe407f6816753d8b90555d95a7f4ac933a3276aaf3a4a7)
(pk 7 17 0x1eaaa042e79ff836fe0cc86e6832ef61d63d7d9d84b04eeb0bef1e9d94b1b558f23c0d34ed049a194ed36da7f05c8f023f8d83324e852b88d9d2703209fcc9fc47c0818b9b3bc9e189a655167586051e92bf01f3660788126a7d1e95a7fcd64e9f84ed244f1aad)))))
(br 179
(pk 7 18 0x6b448bd96e3f01a75221ea74a8c8802819b5c274d811b55c6761b03c6472f2b1bfeb0cf02aa36066207bd6979249de5637f9fe6394791f4d8e3f7d3ebf8d81e73cdb6c663aa1a30af29ca3df5025f09d3e9e378cfea11789d03353e9f4d8e95553b65)
(br 196
(br 159
(pk 3 4 0x1bc42776d)
(pk 7 16 0x271bf5524423a42bae36394dfd2a76aadf9a06d3e30ba6a558e779d1bcee671b7f2fb591ee7b9323cee5a8f78641adb6f4497f8e3c76229b7d40b0853545ba80546d6fa271d2da69240ff17e72ea4d95170784edf538a8f6302e0f47d185f8b91fbd8dd407d373bad90be7bfcf88fbad919ff2731cc546a65f92677bc33c417516731f5a1))
(br 123
(pk 7 15 0x3ffc95b1103d81ef3e5fdbc74b6ec998bbc2f10c40dc5931f2ba07c0b7dfe293ee262409f93a5f178c61f48bdebf8bcb407b7e01ea03da8be43e23ebbed4502af716731c2f4fa2c0d4677bcd7a3bdfd4cefe6fd91c7799ca30d3ed9020695127bd3e0307849ef7da8a4b19923cba2f47c3a6bf)
(br 87
(br 85
(pk 6 14 0x85b6fb744592522faaf0f3165f7cdb63d0601ef9b6c5e0ff87699dbf9a2d242ea60d7e4397)
(br 84
(pk 6 12 0x12afa2d53ee8f4b91e645d179957c7f8628eaf8ba98307d075c2e0b15fe2cb47dd8070c467cd7e9a5c21f32bc1a8d5f6da7f058ccef)
(pk 7 19 0x1da8f6f6b636f876b1d4c1e2b65bdc4263dee3e402045ddac756b1e07c699c07b1b7f5ba5d11f17cf3781e03fba7ed8a32a93ada2f45abdb7df9bfa5c0c81f5d554c9e88cf347a76a695e17491175948e237050c857690779fe34ce45b7ae9359d197f459ff5e66393b7ed90c9aed45917d79872e50fbe917bcc999d36e9683)))
(br 98
(pk 7 16 0x23c583cd75845e16ea721cb8a16862fa010eb8d3c47e772972d5ac5f1fbc46c090c937977a681a4a79d9be5f1c76afb5a5c1e21a2a6a5f19982324ec6fa3f19d81e9374391bc69236a5c97dea32f4faa1f62dc120a8f79244451d0df6a23947e303c47a7ef03d2e06769354c8e6274671b7a2d26e80c7714c70cbc3607446f8a2d17cba7a7)
(br 159
(pk 5 10 0x5ff215c9f79daa222728d1edb799540d4cbf18e4e5781f32ff782397f1)
(br 84
(br 180
(pk 6 12 0x2b977ca8f6323d8fec21ef2b1fae621749065d07d5f4f17be4a68f39ee434885cc444faf2f5763395ea3402397747a78a774ec65c30d58fef14d0e3c2e49eb)
(br 160
(pk 3 6 0x1124233c08592695)
(br 158
(pk 5 13 0x174e5adf5fd3d1e817cf948163fb23ce40ced2695)
(pk 7 17 0x1cc40c022d6fb9dd28cbc6b865bb90fc6d008583d6107912e668845799df58417c3372a8f135f62124ce5ac10b81c64f10083c7edec4203c2cba67434031a9ee040c73351e2e102e17adb574ba66c700a553d1f241028bf6df079cf51080f399a168bdf41f2bd16553d1e08145fb6f83fa82d07c1f2a214f478bbb))))
(br 105
(br 143
(pk 3 5 0xb494d16ee5b903)
(br 188
(pk 7 17 0x1eb5e5811901a70b7aefe170795f1781ae8bdb9116e20f816cafb6bbb10c2bcb02079396efadeabcb016db2f901ef9d6391249dc5dc16c52ca3579d83df2365e1b033eadaee52df3740b551b3b6393b7f2e280bc57f5798bebe46cee36fa06771bc6172b95fbee97ce5a0930a5b8b49d1901efb75ae01)
(br 89
(pk 5 8 0xdcb1fe075865c0880605f778ddd042a6c081db41f7d2f)
(br 206
(pk 7 15 0xfa2f0dbbbe818bcc50a012768bdc7c05b03682df1f2f57e2db407b581a81ee593c51dfde846e90d8cecbcceaf0b4d6217f17bb62d19cb03101d6235c81ddd900f67512ed79eb8841601bf9c99a6c69506b614c85d2ae417bc2d2b83ce443543472328103d16ed2040f518cbf7a03ce481dfda377601)
(pk 7 19 0x3648beefa0d81e8b0f85a35abdfd74848b62e07a2eda2f01ee585dae6837748b264cc471f6f05bfc0b8bca36066b5707aedb6285e8b0091bce62818dbf884c55e5f2e81ff2becdf2a771baa77e21a1016f1bbb00975c68c8171031b7737818dddd9ed)))))
(br 192
(pk 7 12 0xba9e66d6366102da8bcfd45e670b873d58d1e952baaa89d816cd35c72045a632f81a3ca315386dfdd58c5cf47c98ff71a6a62c9db5e83d97a787a05bead666463f903f2b5ae4e767f173183694f265d5196a29c2e807ab1)
(br 85
(pk 5 8 0xaafe06274ab1cc6df037ffbce9f672229ea76398c9ccbaaa7e70199)
(br 102
(pk 7 15 0xd6e45bd524c16bbb0bfc091f54e71a24c6faee2f0094f0af741ef3bfb19cabe2fb6be7a84ea2aa885febca847fcd703d8cee6702df5c72d4060f1e510d703c77ae5f33a3f3af3a7)
(br 156
(pk 7 15 0x1da35bca3ae2eee0bb6e88dc296daf974c5ac0f9197785154e6e9888ab6551939ea5d4f3134d40b6102f2e523e63f7444f391fc8e4fa3a19277df7ae09f5bc348f6ed6b2f82fc0b7c4223f92f)
(pk 6 12 0x6749333998ced753950677dbb0ebce05bafd463b10435ca6eb8e662210d532658c5d539bd44c446408e16b88c66a2640f57888edc12703e57457f8fe58ed57b8be869787b))))))))))))))
(br 185
(br 187
(br 103
(br 180
(pk 6 12 0x67636f08b0fc021b7ce5471b516c7d49cbe07779d8446d12666f4de0ae327d16d5dad645af99c3100bce5f4516916d4cc4cde11db8f)
(br 198
(pk 6 14 0x31a2d0dcbde878df1e6c2fb5ef99495022563ce5ad4855f6812523dbe67254097e340ae3254a99708806046cedf46d4af5)
(br 169
(pk 4 9 0x13b9a94024a39a9aededf500a8b5e3)
(br 231
(pk 6 12 0x13d7675be37cbf73aea4ec0fabe8b116c9d1c7857786d5474795f3a15c2201547616fae55c71a52c65563cef5)
(pk 7 16 0x56939144e4cb564ece8d08b08bf54772d4ef459f6558f149958edbba6a521dce85493de557da0124e3456abd4a5af0e313aa83bbc138550a4bbc25b6c9987d9c27c9a8ea1d7dcddae5494a01ea3b12b1e15dee2638359e348051e5b402691fe1ae15d7df)))))
(br 87
(pk 7 16 0x5f6d991e88b2674eed1164ceadfe3118d08756deef59a9947ff03aa423c6509ea3ffaabaa70c4a6b256db78cbfde261b29ff9da0136f93fcf02ff7b26635689b6df26f907c0cab0ce92ebb7a8a853eca3ffa7d7ca12bab5befe602aa37c4aaabfd359e065da154ee08ea9c60ab79aab7d43b28a2dae3f22e0a2e9a3)
(pk 7 15 0xd96f19661995b5c651e8489a7f11aedade32d2386765eca2cfa3033118dba7fe4999c22e227af99c5fd6daf81b607aad4ad47902ce1113abffcce9460444c95c435cb3f8aa01ae32848f94551846bc7b3a11b)))
(br 139
(br 173
(pk 5 11 0xbbec3a12a22f514ac8f0b9582e563d0fdd36560a129e8a5edf)
(br 95
(pk 5 10 0x715826f7685ee90d1ffc3b57ab5be0f4ac823276ce9d8c0261f296410d05d2a7d164b)
(br 172
(pk 7 14 0x734f71478ed55d6e9bcc9fcff9ab1c2add8f156ebfabe16328b2e4c0f6af86520b7a8a87b7dd466ea74638ba890f7ccd71872eabe12dd57f78df630eea52dfc832590f32817bcecde0d0b87670df0d8c3bf9da338343a2f32ea798c34ca8b0f2d)
(pk 7 18 0x196a20c1a3c28f63dbf755f7f732e86f5fe96d858ca010ea12943e4c088ec02f3c7b7eebfabee63fd242a01424648b1d4bbc0ed455e6f04ba8e890fb8856ebfc79295a1db7ddc74265419650a9290a1c5617256f83fd8cb5109607046a2f3abc1c17e31f74172b6bee61947cf895173daa379f6aae27a55e16ee3))))
(br 153
(pk 7 14 0x562b6fb698f9b619b395b616d89d19b66c846af07864093113a485c7b57b67529785626a40485a43317051e565797923b7b668de728e2dcf845c7ab4bb3a0ef38c4bf521613ef4b9927b0ba94aca0cb46d90b98ab528b7f651a2c1a118c55b2a995)
(br 203
(br 188
(pk 7 22 0x963de2e60713df4e5a7bee75ceb9e7c617a8e0b9b4ec4f7daf13754250b1811f49eadaead2a2053d74fa8a6179d7aa39667541c2c6337a57b48ea276921e0555be174ac6821996db76fdba670203ef9e07e24f46a2b3aa99)
(br 118
(pk 6 12 0x1daced50ca8b25ba47a1beabbb7ce5745e7425a368f91eb062516a42c278592c79c87de390ac17bd55c18fc6576381)
(br 202
(pk 7 22 0xd75c2ea514ed12522c117cc83dd3399c08296479c8c8771a0551da3ea51617073bba33074097fc40f13bc2332c5787554640e77c7795a161468b8f5273bc3302190e933c321d334b85d28642e67396f293919a8e56a4ca9027295fb)
(br 160
(br 109
(pk 6 11 0x7b79c32d7ea44716dd08dccfaa132ccd3e8ea91e95021196d334f43d2b51c9e97235382e6db09d473350d199094171ed93ce4b3d8c9d87)
(pk 7 20 0xaaced7ba11edb098fef24f78b95a3e65bb8cba9e57eeb402eae5258f1fde5bf7502e594b68fafc12c7b47d8eea862caa4a25a8e761c658cc4c5a8763c335cec56ccc4c6696ed18572f4e5fd4fdde615aab1a8e3cee91e757b7c1ced4b47c05972d16d1f9e161db5ccb3b4f8f08d5f3a2b95251dbc7b9a9073b45250b89))
(pk 6 12 0x25481768bb7db697631ca5c1c338aae1d16c79295db265abee2a2a10b6e93d4302645711a2d45177b169bdbb9567)))))
(br 179
(pk 7 18 0x716c9984c76af3d5aaebd5232a94f0a89c2a0aa909a7ab1b410b0d4855464132eba7a4f9cef5ef50c4268f08f8d0384d952d788186e6955198e4faf4d7b09cd474c682aa46cab98f8555a1a99e817d299f67)
(br 127
(br 76
(pk 6 14 0x3884bbcec8c25a4a5d162712a9de173ce1c1a8b4912226ece207e1abe4a132961ec33d709609a3c8d2e40a5d5a2c8b92bf36cc226ae098bd2d19465f92a99f)
(br 188
(pk 6 16 0x15caf3bbae34b6c0f16205554b1d475c1cef3a57616f51a2ccb7139f395d16121c8ae1ef3292172b8385c13a48b17c551a7d9c7640a90b4965)
(br 195
(pk 5 11 0x15e67089b35c720e174a0d9bcd19888f8bd5e0e0f68cc43e2bc1ff913)
(br 202
(pk 6 18 0x6486a57ea345808cda970fbd5d468b1e889468b15f02ce0d7d916a8e15952927d9c1d39b72448e95518f3999ef7a485d2902154be1)
(br 118
(pk 6 11 0x22c076545250b22f3a36e2ccb33f9d2e02d94968c0f6135a92a92fc5f8973acd2eed51d7)
(br 104
(pk 6 14 0x7ca8cbcc7d48864aa517cb65f85fef8f61955b79cd18cb1d88a8d8fa5d5e074b81d5f7045ee25752970723ea3dedef6417576f0722e5c0bc5a1d33e2d)
(pk 7 20 0x727697408397741c4def43e91caeaf45b458f7a8b57bbb25745a5cc7e4e3b613afabf2182dabd7c3f456c95f3e1785f25a4708d23aea2f856da7c13d957dc40eaead89d717695b7d4b81372c4ae4a2f65afd77a254fa5c1c4a8b76a187b046f5a1dda134baba021dc96fa975f8885d48f4b2c22af88d3ff263b22f6c2d6da509d1ef)))))))
(br 159
(pk 6 12 0xcb1d5509a3fa620e0f8cc1cce3307d7a4258979e731d518947e78a660e6519a8d2db4e3e0e0f9986656df5d8d226518b2d63d074a95b6e1)
(br 195
(pk 6 14 0xa15199dbeea761bd8f31730963d8c16321f78625e0e0955ef9312f7350efaa2bc219cbd432a66a42b6af03a2fd393150a981)
(br 118
(pk 7 16 0xd6347b3a52eb82203d97f5c93530df778868b7ddeacaff6950dafa5184b088f5ae3c1b5475df5bf3a29aec7e70342ca43d52a9c293a2f7a523d8e724e8b13e36b650634a3eb8bf7d095e765a8c399ef219299ab7d8c71e0b7d1387336b654a83dae12d8c252707eeb5b7db746518eb5d8cae1774cd5d5e2250781)
(br 202
(br 188
(pk 7 12 0x76aa4e150599c326ba3699e053e158a074ec6d810a8df8d8e4e1c368f5455cfb076fa8f9d31a57cf0c2763154083902c4ae0e5f4faad25d27df2ea449fdedf37bef1c9c4f4aa9493c9db)
(br 104
(pk 6 15 0x102cde7aedf0b90c2e94aedf0b85839032420a76385fed448f490983b7bb12a9459497e3de2a32a0baba9519f)
(pk 7 14 0x21b9996fb5c2e4adb535516331b41cc6489979c1d130c57feed9280f6da4172db4abe4a92a192e04f38be05b365eb52387334527c2a4ea2a8df79954167654731409d87331382e7e90445e2352e69f31a9730e8aa3db0c84665d1a51ca5465141d2042d2afcba9f47bec5ef)))
(br 188
(br 196
(pk 4 7 0x2ff53e62a405b79cec2cf3aae3)
(br 98
(pk 5 12 0xf3bef3a0b816f839bcad253a44ecd60e7691322719637d9f)
(br 231
(pk 6 13 0xbdaf2e8a84c79fe855c55718ba73f42a64c64e1d4201f5e95fc58863020e6f2b760789270af30111533d707a46fd76355197d9f)
(pk 7 14 0xce76912733814f854156b72c57b68bdcb2781378733a1407551e058e95552ae3ce844b8b5a86e8be04c8677d3b1b607ce630739368f862a156d1f3231c083ef6151e046555a3f5c1caf8c2b9d064e4c6d810748a54ec0fbdf9d0b0c0b6d711b05accf740b9d99d16116fbac62a0e40b12a39561a2d8c1e7e9))))
(br 104
(pk 7 13 0x15d1edf072b91a9983c095cacc866178f6f8cca9745e21866045e856b85dbe0e8d61e5d39409c5035dbe172d39a92842676674640bec588f7dbae266bf101396c9391aa0416761f7825b59bc3b7c1968c3a451868bdb9f)
(br 160
(br 87
(pk 5 11 0x3ce8b37ab57694b1da3c3895164f49492a85f50d5e25be2fc22c68b277d65)
(pk 7 18 0xedba664b5ccb05b9a93b41d6d9af73769cd6d32c32f64550b0d48e642b3a93552f7a1186acf0a17e844eca713118996e325886a16dc96cae65f8c129b2812bc77ea4b32b3b7440d766284ac74e5c2b64c59d6f57e33290668422c665b2ab8cb7d4b768c15ab2d7a7b0592c798bec58869447f9d54164ad9459b413a54790131e14933b92c8f3b09d187))
(pk 5 8 0x3332dcdf6573b5a8b865256dbb4ceda635750b181))))))))))))))
(br 179
(br 195
(br 178
(pk 7 18 0x838c7ad96bd33eea2627ad0d178d839c6d4f390ea26050a0d8606b889876a7b82e5bd8ffbb590d429e13ae32bebb1da784e99471dd5dc832a999b9c5e63dc6f98068dac2f717b7d313bc130db73476e8506a99c9a7be8e45ea637cdb6138d25)
(br 184
(pk 6 17 0x3b8f077460f1e2b8629c7a5ee77e617cca23dc317b1831e5ea1061ef46638750c78991e5ba854a74eec5f48f3b2b835dba1ab63995f6783b4d579983f7920bebff)
(br 142
(pk 6 12 0x18a8c1a4795834bc1c86a151bb4c426f706c32f5363fd8ae79348f4906ab7d4a14f7a68f0a3471e3f28e950ab7d65)
(br 158
(pk 6 14 0xad9d57197da98f148dab1510a819e4a06d7d7b2161a853e04966813a72ede054612cbf09cdee17a693a5f84e7a90afba7a565)
(br 166
(pk 7 13 0x1ef771318f5b25e71135084791a45cf4882a21bd20c796e3fc6921a249ddc546a12f6b338f6523c47a45cf491e3f526596e91d243408c51ccdad9af6e931ecb3d85bd2490d358bce54c7a4588c7dd2382a2fc2665c9659e28fbbe473a4691b24c79ca5)
(pk 6 15 0x12ba90a183db8fc9d7323e9aec71f6fe1d750bf6ce55b509c53c5e4d66a935147bed430dcc01fddced6f96c8658c3a07a68f3935cbb7615adfc9d3b7625f47c3ae79d9ae3a981))))))
(br 123
(pk 6 11 0x6c9884cae47a071d0f7f0ffe5ae57a05c4ad3b389d4f819fc7e4ea7d2f51c5ad34275c95548147a701b8d38d)
(br 173
(br 95
(pk 6 15 0x2783517fa99e042afe4f623616098fb99e97f5c369b4c2a07a544d068db5ea95cc4dba052516ac5653baa4b55c7dcc6652b8f)
(pk 7 14 0x3662b6a8d8f9dcc5ce66fe1310090dcefa9fdd5f3b763e15015ae5692c637dcc1099dc23bfabf79d90a6acb9ccfb831eeb683573c08fe81204b70d5ce0ec6323307fbea0abb70981beb381d4c0f8de60eb9a8c96e64db2f298c0bea8f9eb))
(br 171
(pk 7 16 0x1dd4a8c23a89da484d7d5783f7519474a3cc7591efa45839347e11ebbf9468ba61ea8d5b6fb88f8aea37f291f958af73bb13bfde6e709d4bb517ccae8b692a5169a152d22ad166154adc9cbcc7d183bf946739a4dac97e8b2ba7de7c5739bfaba6d338c795c31fcad2a370dccc59477547d5b9ed9cc5bf5077f4695e9a52f)
(br 177
(br 95
(pk 6 12 0x113dcc41dc5acace2660ea676561b0c36632b86134a9db1d943bff5183e349469ded8fe6de707495346a5)
(pk 7 18 0x13524fe3d33cfeb19a9a558546804fedb73a7c66db4e9d3bee28c9d7395839b063e15c05ce0fc44327ee5647b3bcf99a741c4c4a13582a436e6154e7e016b61284e8c9d029d330a83cf3f84c2bf3e2ff5847ded59da06d43eebe020e816b3ba4b8a8a05385f2506d31b8d))
(br 205
(br 104
(pk 6 16 0x7103e64ebbd73b4f1521e4945b1d16c3d410657bba79dabf3e06d2a7a1319996bf51ae5776e169e812f6b0eaa4f6ba707)
(br 118
(pk 5 15 0x1c530e130630ee7393ee624e81beb0aea9c15566615e664e9937d07eef2eb)
(br 186
(pk 5 10 0xc9f4ebca0e6ca5f4c2f52bb1aa985edd0240b28ae3676f383a2d27aa5)
(pk 7 18 0x2b53409954a01d69f070a8f2a1e2f039f04e99062a0e6c73274c938ac9363154095e9070c93f5de580445abccd3e2f07d627ebbca63156008d1f4f6158dadc0cf50487548c5024eb8d1ae8b27074a0cd0a4a8240cf4a68885c625328b0763e7431f335c02a55960c082b8e4e40a94a0fe732f5))))
(br 225
(br 203
(pk 5 10 0xe2fa9e776c8da7cfd719a7a9cd30a147ad73b1e4d4cc2a56b)
(pk 7 17 0x35614917101abd6f3ee9e7107a8b2749ffdd3d2817db4cf5b29fd8cad4cbf02a4cd4cc5f1f267606fee7a46d3c54138bf5fb92a481a971f4f9f0bd85e9fea6028f663e154ff7614f6b62fa2bb1912862a8552810fb03d5dd8a78fbaefe361a75529f7621481572903127687bad763a98875e566934466645ab7f534ab7))
(br 213
(br 95
(pk 7 16 0x15cc7baa9da7cac2a955306cc4ea3699e04dbd706eb9d93475d6b517cc6bc09b74f86850be8d0d05f46c0855b6130681ff135ad3e1532d4ffaa9da4a34ac6b3388d23a8c26658546cc6bbff53f98caa7a5)
(br 215
(pk 5 11 0xb240502033898e0360a91b63e3986e013caf3a986d7639e556a67c08cfcf6b)
(br 200
(pk 7 18 0x4d7dd60c4cf9beb1f73d76384aa75a7d26aa89f49419ccdce9f6beabca1f5c80881af85580b25402a6bbe926aa8b1c6bea9ec16c6afec56a5fe54ec6141cd82afa738399832bea347b4fcf)
(br 163
(pk 5 10 0xa40abb740993b75281fb7d67185360e208af7d0acfff)
(pk 7 17 0x1e52575316f68d4931d229aec6ad3e26a9b1eb3315d858f83b9c8f73cc68054c75ae4054f9986f2a226b1f3935415526d2a7618552c3d5254492ce0b631b57f613dab965495e5ae0e9aa6c636fe1a1e5e6e74f359cdceafa7d713ee75c202dcafbc7bd835169513e137de6cead4cae6cecc8d665494a7ab94ade50dc7)))))
(br 137
(pk 5 13 0x23500ad5850f0d6c5f5e7ba7a1f8cec94c55c0d85)
(br 229
(pk 6 16 0x2f22f035ab59e5038c1ee131fd8d1a0e16f3a01e6bc8958c163ce13777ad1be6bcff402060e1a01f98471b5e4e4dce2bbf8583b3a018927cc41f59aed69)
(br 169
(pk 7 17 0x643857b0504f308e4a65334f47b29a1e896b61d8576e5827f750e29a4860a4bd6db4399f757dc5e5d91b2fec28c292938954e69fec1ee5831af2eb01fb8cc1cc1033bc126dc913379765792f8194d4e6732b0a01b5a79da9b0a0ed9011e33b2b323dee5f14dfe695b2c3195fdcc53869e0049ee7496675f801357f08bae346819d95a7ed8ee62a6c2a7a52f)
(pk 6 15 0xc16b53ae9e0b0307fb5e56a0a8539aeb3cecd5ce135e53e76a2cbc2326bed7966bcc268b2511ccc1514724c1cda70300cc4ca7363036167dad4daff))))))))))))
(br 177
(br 203
(br 215
(br 194
(pk 5 13 0x5617337950221ab0b84ccde54088e43d6336b4979634816dff3011161)
(pk 7 19 0x45f771611dbdcbac7c179db7bc0b526dc5f996a41636f12a322d7ca77b22e17f567618536fbc641979d47be9a9e3e52957ca516ce33a906bb33a115729291953579c3423d83eafdd39d3df7457d50c594347bca686a455ed120b0d53771a535751b8abe0f5475d16a6ac0fc32a4f84d0ccec2fedb33579d1af2bb9a15efa29686a41f7f9f719e81))
(br 143
(pk 5 8 0x2905d246542196bcdd50abd6573faf2675b489a161569d)
(br 225
(br 127
(pk 4 7 0x40f2ca4e281778f6e717e86a67ca37713)
(br 184
(pk 6 15 0x32b3a37b32ef5098b0a35fcde6d7e47b6b6f50898e20d458f6ea8cc691da2c7aa235ed1a320b7d490d7b51a63a106e9357986130bfc7b738a9316bed)
(pk 7 17 0xd6c6778bedb675240f060b82fadcae241602d7bd8408b8ef8d491d05c65b60ea2b5a92eb5bcfc4d695b7bc2c631beec21d6d94d44aa702931f276e236c3dba28a633dbbb50e05b73402c6627b70e81e17520e95b03d8dda175228dda0785fbcfe020bb782d4a6eb65)))
(br 135
(br 109
(pk 5 11 0x19605b0583ab980a84cb2eb0150f0a5dae2d5f82ee15258b496c8d43fbc06bf286db6777)
(pk 7 17 0x175749191dd84740bf7f917e9f0996b6d4a855807d79618b118af86e155df6e9dba908c3898af74ee2609eda9f91dcca846d95d163b7542941ccabf1431632afdf67f78ded8543bc5f37bae6f68d6f5e45f314fd202c8e8035bdefbca4aba9a9820f5efb87d809682fc341d17bfb65457c5))
(pk 5 10 0xbf310c57fdb3e7c8f460862e21ab1f4f9f2ed31f4f9af25a37384c9fa1)))))
(br 143
(br 178
(pk 5 9 0x3b6ba89096b862bc32097a4f7219796b8d425dd22ed1113e1)
(br 184
(pk 5 9 0x77a5450d84ee671e5ee679aa29150b0ab)
(br 91
(pk 5 11 0xf7b95e65b5e7732dac3ea32b99e8575849e5286a2af1a2d0750b0a7)
(pk 7 19 0x14684b082ab56b515d51a70702f749c0bab9e935457e11ee2eab13a06b88ad7a935717af82eae0e84bcaa1f9861ac5eda91c162fb1c4f48f732c17fdd3e1b82107b86a4732caf2f27996affca8d424969e11eeab614a0bbcad62bdec17af2d64e2a05ebf4356812fa84b58492a5e55150c2594a1142ad024a84c9db))))
(br 123
(br 196
(pk 6 11 0x18cfeafadadedb62d81102e708fc574924ece059d916174f609f9d8ea6a08c26a6bb6193b257179d163a76ef3b6c3ac6adef)
(br 182
(pk 6 13 0x5745a05545ead8e7bd638c18d02e73a8ee956352a6717eaea37145a07785fa2ce6ea0558e8869f098bf7ed83adbfe02615de3681e76e708f09)
(pk 7 20 0x2f3e78a7cd6f9ba6f4485ce59dfc4fdab5be4df3e5359ca7c5ebac7b609b6caf104e49cbf6db398c1dc4534ae385c16a36314d46c684f952a0b1d76e5655f5d3383b1fc95e2679c2f73b60705afc711d5a8acde9ca55db82d541df22713bc765637b56a6a48e4108e4eaa63570baaefe3af443deaa37d36e51798e2d876adb3909b4ed4a6b131a0c8eff0d)))
(br 187
(br 196
(pk 5 11 0xc66240b8c973872e7133b84b58e43a32c6760ef382f794879dcfbe12d7da02f7dd)
(br 98
(pk 5 15 0xe4ac3a15538dc53cc46525cf096b0c77391b5a7d6aba5abce2231662c73d1ef)
(pk 7 15 0x27fb83e2d5b46cfe3ebd9b7bcb8e029fa3116c7dc7df29f54f3741c2947b7699df3096beeaf8a5bd3dad5f459fb51b71117e5ddf4f96116bea2b8b9677078eb472fa8a817157c1ddab5d7761865b78c86a2851b9e13481d17e4d6b6bea341f602ee8ae43097e3d0d071d45bab513)))
(br 89
(br 91
(pk 7 15 0x5e1bd8c2678d96a6384a96bb0424ca5a184b52603b945e85e239c0147b6164adf6ed7fc76a21adaf57ef1b1e8d6cb1eaae1ba04735e8b75febe197ac5e671e82391f0471e8d87f8836d5113c5dd8f7a901671eddadef7f154978ae8beb04703f9e484f1f5d33bf9787)
(br 196
(pk 7 14 0x13a811b36c9340a73b1dba246555268105e2f7fe6a8b78cbaedcdeaa8b82e8905a7b3fb011bd7f2f4bbc30b2297dd03bc9306a1c560ef3becbf6d89f46fe94c60b873ed7e4d5676c95fdce36fb7255180922d30919dbaedcabdb8b3a1c0e8b6bf06f7b93c5cf89325182aa0b76e42668beb)
(br 182
(pk 7 17 0x1fdc7dc42f54aea746146dd310dec375fe2cc5c47a52d346156772098d220a04757faca41dba1c3fd21d73c24bca90a5b1d4804c25768c6f17316bd208fe5d2356f7a12d3ebf1fe05552a43de11bf8a5996812bd0d153eaaac75026a5e10585c50917ef553bdb)
(br 98
(pk 5 13 0x272b7f2f5aaaa2e33b528b637becc5469f091e7de3d7d9d97846deaf1c5feb)
(pk 7 17 0x4514476a8c78948bffd81a7689caf1c3b4417713d9510973ada2f4f88ac36aedbaff345579e12369f044bcc7274d79e798ec100d2fc631e2c6b7b2b61ba9301ae737b889d125f2f0e6b4f8373e2f9dc9dc28447a6701edc2ef0b85bec1829cbf7dc6ebba4f99cc7cd6db9cffcee23ec41edd0ea33f83c269)))))
(br 91
(br 98
(pk 6 12 0x38bf989473c1e120f55978ca1d19633184b088f41cbdf6a6ab58ac0b0ea3de17b5a49bd441d4d1a5)
(br 80
(br 196
(pk 6 10 0xfeeeae48160eaa738c6319636e55978fb4faae30749b59dbb5a94259a81ce4930eca8b80b3b894f6f3a8c0d16bce9ed8e90eef)
(pk 7 18 0x12cf20e17f3e23a6721193d19494b358bc3e5e54d5ca44b513927d3e8e5403ffc5bdba93fa75721abca9cf0a296212d3ea3abdc0e3f96a8a261a95a811fb7498afec314f88d47dc9ddebd5d15f48eba732a29f75daafe2252af846755e540eb1c252aaf542091abf9c9c1d06ad427a70ab85ef3883e20a945b45abd60223e11d7407ddb86a2b8979b))
(br 196
(pk 6 11 0x624b095d28b2ce3f3ed6550d7b6b0591b49c5c37a0e7293550be331ef35b01274d7795d32cc42f7f8af5d6be153e9)
(br 71
(pk 6 11 0x65a5070cb0d257d8493ae21f7c5fc6caf8493b48c6d4fae248b8fad6af42fa7c1f01a31af51dd)
(pk 7 15 0x274754ac1452d54a2cf846af95e9bac5ee21ac3e1468d5c7fb7e2b6a7d80a7d2361c9f0701f00935e3aa514114d5796b5fd66b23e452fba15a4dbd2a624ac9a81caa91dbc652a8a4ef1f0d2f8fafb2b07c1e12ba075d3157f59ac1f8815ee5d77546629e00272849bc6b57b6e92c9d3145712fe3e00488c395e9f711b35dd2eb883aaf0a9f4a5)))))
(br 196
(br 116
(pk 5 8 0x29218bb581d092b2d6c220bdb43de058c8160591724dadf6bf)
(br 80
(pk 6 11 0x28d541cfb84d28626c25bdf67d8e9f64f138c92c239c637a0e0b1702c1db61ddebf21266a2ef3902172792df3d82b05e34a85cbd808e557edac871293)
(br 206
(pk 7 16 0x1fd3ad68498ea8174ac7bc2f5237a6d9785dad55e72d05edb39274f8b51b8b82c7bd86e895f6c712b1e2ca29344b1b7c086bdb431b0d9dafd581b62cc52a1ef0a5b5a1b92aa05bce509c6642f1b7157d4a494aab0a12e23694811b7170417671957d7ecb)
(pk 7 16 0xf387c2ff785dc1d7755447d8093f46fe620e9e28b18ed458f855e45bdd4709011bed56af5840feee281317393d8378d25264fe389ed4516fb56a6a5e3babd631fd8c8ad4d53894ad8ca32515e9905efdb))))
(br 98
(pk 7 16 0x40a2e303c917611b0bb6af429edc1f1f8a7a498b9e1231d59f5edadb1c9d3e1169f4e57dd543718e5032486c74540ae8cbb2f212a7586b23c70bc2cecac6f4e4caaef13554c5ce6f552f1ddc57fad9d4937bed44ecde5e20a1abed6bae4ca5)
(br 182
(pk 7 15 0xc3ef5c29de2ceece8dd774c07f988efbc381d3f464f7f08e6c4a95bff730b8d1c247733b7b095636e88bba633e0771fe203ddaf8fb20b5ac157c47ee93f464fa1a96767a74769e3d039cae83ebf02e32de6d274df25c317e62de777d15b7aab92bc1e1a7b712198fda2dce5e05cac64edbdce0127157ddd7e556f48eafc315d3091d)
(br 161
(pk 7 21 0x35a78d8bf7daab1a8d83dc28a707a7de70c9b895b5653ef387d3a0691686234faf24047ae0f71390555bc3e4e95d9c70b16aa3d570b2afdebba12b6dd6bca7ff16bdd88ce29603c5f07b2fc52c36afe27f9fa30adab215be5b11ddeefb009490e2bc6d274072bd6b2a1b4ec1fecfb2dee61254a5b89974709)
(br 71
(pk 7 17 0xbc8444784a3df711f4f01ec22eee25f452f08fcf82f2fd82310e155b23088f43d08e12636bb612951b4d1e99cbc620fde4be288f5af8bddc8891d6f3ba7b1e96a224a95ad422c2931973457f61a8a0e155b316551f45b07cbfbb5eedba075c5dbdc6feee23398a1238ab69f1ef72f9787)
(br 87
(pk 5 10 0x3f98b792636254af6bc82fb5d6bed09dbfb8d8bcde37755b3787)
(pk 7 16 0x3ed77471552f7d94e543662c2933594e55099351d0af2f009775ded1125e06a9b1fd82f231c99165f57e5d1b31a22fc44ae7b2a3fb5eb685f3dad5da39d603d2f6bd617f6b4f5681edddb1334088d88e63319b52585d5b4afefdbb7b1b76cd2f6b0d85cac730979e7a4d5b1bced8117b3b7bb8979da3b4be9b78687)))))))))))))
(br 171
(br 203
(br 103
(br 182
(pk 5 12 0x3ed623e7707f9a7c35851f468c133b8314e584747edb)
(pk 7 15 0x1786ed52fb05b8a848152fb50b8d72dad66b7304b44f6b6f7b36d9e6808e72afb95ed62abb42efb1ff7767dd7614d69adf26a55bea416af0fdbed6cfeb47150c515e8152a31855a8b45b8477d488fb5afdceb954db3b032d40b9cdea292aa940ad40fad7c21cbaaa3a4bb6b527d985228340d7112935ea9856a1708d38d))
(br 169
(pk 6 19 0x18a352460a8405d4d7e0eee92ae20bec8a86672543d55f67e30668cf3dd15fd24f79877b6f35ac090a6c9f3714e9c48f9fcafc0542e77d)
(br 123
(pk 0 0 0x0)
(br 178
(pk 6 16 0x5a52e611d45253efa0ea647b6da8d4952cf544953e0e2545925a538dee2bf7315181abe11f085a929f192dd481f56b)
(br 190
(pk 5 12 0x4b52912b7dc7ad31e6db715606274176f93a3f5306717539aae4a39e255f79f076b)
(pk 7 16 0x1751a474d57944eadf70b5d25ce0e2566a8d5c2dd26b025b6af02792fe4d5b664578f52811deb644cf2579cc32545b09891ed14e5af1d5da4892833ad45bdb739b7ad58ed4915c3d8f445af5d799af57d843fc507cc79abeaf063b8a331679ee6da1b3cb3b0ab0373be83b5f10cee6a36148a2a4a2cfe9a32754a2d9f6b19e49bdd6b9daf8ab65))))))
(br 195
(br 159
(pk 4 10 0x3e958547e76953393a0fa9)
(br 178
(pk 7 17 0x8276c72b1596f7a3409883d8f47d9a3d51978d80f6a2d7ae706bdb950a058e899a79515422f3a926a1719aadf42b68576a869c338503fc46cabdab943aad4c73a9a6a8c6cbd429451717d088f7b9dcaf452f50ef817f776754d194956d6a1db)
(br 95
(pk 7 15 0xb7eee273458dabdfc45f716bfc51cb990171621050cefbb89dcaf1d6da51ff9be82e7feac75316f5d430db70210542edfc04b374dfd0335b6df2b2182ce5f6b83beae0f76da53117ea3e3f67551bf942fe9b0c9afe8963b2816f316f14c7aa57d95)
(pk 7 17 0x408af011e1abdfc95b66dcd459168645a55624584c55a96793d0f2c0986db17c863d5676fd73dc245bea9647025dac2abd0ac5fa1e5bf9604b7df477b7c543462b9965fab3107b40848f7715617311062463db8e5e587351600b6afb9e867e2ae770961132e8c3bee7a7140cd45fd822faabeeff2a257bfde6e7))))
(br 169
(br 95
(br 98
(pk 4 9 0x20212c0ced25425607aac7)
(br 196
(pk 4 7 0x252d7d6f663cd3e8744b4425f549)
(pk 7 13 0x57032dc317399ddcc73ff55d9a8b1ec53b9cd7517a82ea6aea103739449306513d5fddb355e7d30a304d7bf892dac9dea75537f9b16da455a99d010385c173351477dad525d7eafe751156e191aa8fab99c6249512fd51f435733b9c74a11dd75435e2446c3674eddcd6faacc90d04fd9f6324ea2f99dceca1aec7a850f54daefe6276a625a5)))
(br 103
(pk 7 16 0x5a06a6bf4aa477a6d457292b8b48e417044d5fc31183d8641704462fddc42ff856117fdd5fac7508e1e83f943e8b45b2fc0fabf98c28bee92cc753e147a55538d1cc2e92bf1ea8d71111f)
(pk 7 16 0x82436790f9583b3b09cd892dbe904b6c86db29bca69e7987515e56a07425f35745527bdc18bf81f37d519a18f30f618bff35fabc316d862e7ffcc3cbeb4659afa1ce6002edceddcffc8f66da936d4a4a2faa9eb5157f709de629d64ebfaaf71debc48c18d123eb6bcc7571ea48f2872fc7a8b24e8af7f2997fcca323a2cfe7aa97dc46da33d087f5f)))
(br 103
(br 173
(pk 6 12 0x233270cca1f5187a19c230dc176a2e297f715ec2caf20630455e511bf632578470957940d554dcf0d466588f3)
(br 105
(pk 7 14 0x299daa517c7d790acf8ad4c2eae1f1785fa2ca2d3546af3d6bca2fdc151a2e98f7ae7705b6ac45bed39c6c7a2b5fd704f2abdb7b17ee15d1642f0d46658898e4e45d3218445c0b96a4cd0447773c332d35db5e345617d70b83dae73a4a2c738bf702f0d46926588f5)
(br 98
(pk 4 10 0x1251611eee257ef88fb5a9)
(br 196
(pk 6 12 0x27c1c2e0ba98c92667105f7d57e07a427c5e92e8c36fa7292fd16d623fe516a2a38c1a6670ba54b5861cd14855e52d610b7aa5)
(br 155
(pk 5 10 0x235155c9c49ad5d5db3402406a5af5a64dcfdcaf71)
(pk 7 17 0x4fadac22f8545e5e54c203441c2e9c4abb42ed7adaa61ebdea7299ce1f2f6b3b54ea83acad156dac6bd8402516cf411c5ec2611e8ca4d5af00935db57e11a88f3eafb82f338d944bf4fc5eeaf153c87ddcd79e507e7c898b274338ea9217b6a9c54fac2b480ba9d6151b179695e05a90b54b58ec69ac3b848a30fbd70a67d60bf33c345f72bcbfaa511f))))))
(br 187
(br 97
(pk 7 13 0xb6b9a7dc5224aae0fffbaa2d453e863f8db0a2dce202accfd36b11228e41e6d75d38083ce1e9f6ba3ae76b59cc954ab88d3047517208c924ea846aacf2a22ad1bfa8a5398fdae249308d165fd321a99d423bfbec9e4c5cab)
(pk 6 13 0x53750fb8b2e2a547ccfe71642ae59f95df51a60826d78943e6293fc20f619452625422fd444a86a1ae8a57d3cb3f11b7383f7fe6087dbfd468b07e66e7c5096a2beeb))
(br 123
(pk 3 4 0x7f168d61fe267)
(br 87
(br 155
(pk 5 9 0x2355d011e99dd45a20292fea256a8fed8ad255d4db60ebf)
(br 135
(pk 4 6 0x9dc154b28d165f8bdb6af)
(br 159
(pk 4 5 0x3f8ed72c448d00157f3)
(br 73
(pk 7 14 0xdb0e71795d9e19498a56df715c17147ea5fc95cb3ab10f603dd53f8d9d7b98c36d8b5eee71212e687399c866f9be94c82568b662dbee77393496fa7399c4f2bf0e0f33997edbedef461298ab495352111b278b)
(br 93
(pk 4 8 0x14aaf7017538e8b6e0f7e62f)
(br 53
(pk 4 6 0x274c9a9e66bc3b8a3d459b)
(br 23
(pk 5 9 0x8a2d17a095239ff3f274e63f3043e4f80245b26769eb694b6afccd79b)
(pk 7 15 0x255357cad22a22f26ad5b6fa48922adf45d2425a2920ea53bce45b704ada1bb69f709a96cc9f31355f6dbf9154f5089cfcc4539f9979eb53b6d7d061e7496ac9fb81255e1e4b6e5c57db6f3061d90b3cc60849e5fccf0cbfeec289dffe871ffb8036dc5e76d2bf6b26158d8bc2d0b855f43f76bc3f0eb460925abf763c01))))))))
(br 101
(pk 7 17 0x7f08efa1e88d16c37cc3657a8d443240156e252c45f707c0dcdc57e02f4546e315245f73652da03ab95fddaf05f88d35ef61a2fbb8a53896efe8b32d95cca3361af8afb19158127d1b713f8da695cb7eaaa0e775b5cb88f7b355e92e1ab65edb)
(br 95
(br 98
(pk 5 10 0x1ddcab38989d495c55b1d2eed2422770895ee24d92a34b8dd5)
(br 182
(pk 6 14 0x21ab257bff74599662e2711b388d97f9aa2d98fd9c4866595efe8b31710acf59cd78d9cfedce3a05f83d9e95ed6e35c8293124957459c95e13b5d473545bfb2a3e12ce524cf5)
(br 188
(pk 7 14 0xa8f6b85ceffc6caf49275afea30306c7aef5c2e0f76d3ba2d5f145b85c6dfc65f457a687a06951737f1dc5fe28be7db1ea95d45395d446446579dcf419eee3355c302f0dfd8e4e921d8bf33165)
(pk 7 14 0x13ae236672686c3514af51f68ed31eee2677391663f4a211052dc294ea3e8b7dc362228f71b4520abccee70ae2bda25f8f7bb8844eee21c1b2fd4fbb8fd82d7d6f8f49c6d4fb846aab70c15f71b1528e29dc6d150d38e6e2aa87db347376aa3e5fab292fbb1117dfe86dc40b845594995075318b8fdafd5b65))))
(br 71
(br 93
(pk 6 17 0xfb1ea2516237690539ef40244b940b6ad2a1129ab29220ab535491274599cad8e25caed45bc04eddf6131caa953b7bd532b1f5eb798a5e02dfee6fb3b0f13b9b)
(br 73
(pk 6 13 0x8cad8d99e192f71124bdc0df4c62c71e61eca68b7107b03016c466583da3da8c37d1b9a28f7df1bfddcc6f6c7131e6bf)
(pk 7 12 0xa92d988a42393bfc299d857b786fe1c5786e4275a1f2d289047a677263fbe24844764efa8b577d4edf7245c2be957a2205c5de851f139582daba09554eb253297f34f21d01ee16a97004b7e23bb881ea84f287c29dfde9dc4420bedc41aff5e8a5fdeb5ef5af55fbb3f3)))
(pk 7 15 0x389887c52aadb578d70c65e6fe4adb521fb80ea7b95f0b6e34c217e8b52cf20fac9dee07d4971fd4b5a4a543f7111acc9a90ed784d06a8097fcc3ac8ab252d165fb6f585fb6f5a9e3461d8aa4b1826140ce4239b)))))))))))
(br 195
(br 161
(pk 7 14 0x3a8dda35bc0efe663f413e5076776dd1f135f8f146f0ecf7bb9a2f1e546caede762a3b0bb78b077872dccc15f164161ee53513c98a241ee51c32c8cee250c79788d841e6d961ef46ad28912b0bb3cf37c9fcffcfbb107bdc6dc54cae923dd69714656d65a4e96e36318a97c713)
(br 169
(br 196
(pk 7 15 0x638e523a983864be3a879ed17e8c5c53ceaaa32636f19550b8731867d53396cafc5386ed7f2b0b98d1738c6a2632ef5448fb989b2e3b65f80938abf42536f51633931e63102c9142ab6f91455b1ed923cc4f62e4294ccb3139dad43db8429974f35866d9c9af1c8c61b6dddcf3ca6db05f6cd)
(br 55
(pk 6 11 0x1f317cf2d99c2bf757bfc52b9d8af2276dfe51ddbe1ea6f293a8d557a3937954fec62e3ea6773171f879e5fe2d8ae7)
(br 85
(pk 6 12 0x7d3d2bd140bb1d54acf517b807539139f2891f2c68075391769cf944320bb50bde6f31371b7b99cdc5d645276c3eb8b2c550756d5f3d865e43a1)
(br 105
(pk 7 14 0xc13a99db68beeaf7c9bd159e42d07fca2b27643d52c2e7afb42a2f70e4becd5eb5158e002a27bd10a177f29e668e3f15348562af3bbca636f3cae4c7e4ea15151a9dccb453bc885f63a2d5a6e7)
(br 112
(pk 7 17 0xaac76e52f852cc7c47dc07cbee2ca282babeffd49b4d8ed65f455e4fba85af0d794b08f59f525a1418b2676bfb997441ecea3b239aa1578cbe25e152c8cc6def287ee04156d57bb918dbcc7b872f2985fe4fae277712f29fcbca7708b9301fb9c7f8ef60bbed54a7f23a854512d99d1684ee9e23e712f2a8c83d9dc1ed4444bf42a2a84c55ee7)
(pk 4 9 0xfaaac7eed79bd55ce01277c6a1))))))
(br 178
(br 217
(pk 0 0 0x0)
(br 182
(pk 5 11 0x42875048b9352edb7213794ea9ac72b6f4f32a9892c7170e972d)
(br 196
(pk 6 13 0x51c5c0478c229732cc7ea88d947056a646622b6c6faa65eed33ee7716b6e7a5e6857354dda171db34e72bcbccf9b9)
(br 98
(pk 5 9 0x1bd3c1fb856369edee41d2e5a1e745b17a47be34bfd)
(br 209
(pk 6 13 0x18b9ccc451f317399f95c8d89bdd3c1d420bc5e84dcc9be5314f720e85860bdc83b1c0bdc83ab61f7d1bda140e3a9ea18603b88e8df33187772e71be7da3ba7b9661a97)
(pk 7 14 0x1460dae8d6373885632f1581f1e8463d192f8631319789cd4f73dc137707714b839fbb598a79d85dc8384d1907ae76bfbb5a798a5dcb7d0b0cf2a2408bb4f7ae4dada158ee47e1ce86439e89795c8e86fd))))))
(br 180
(pk 7 13 0x9e910b895d8fa8d572329a1e42afc7f74d5165a30bf504a53fbb73bfd636522c6098cbc27cf78ec2e92c641265639d9f2db639dd5f1332cf31de7d9272a1de51c7c5f8a756e5332dd2a9874af96e652d44ab)
(br 182
(pk 7 21 0x73af2d917b336e517a369e893293c9ec3a3699457c8eadf66226d706b797b12389add2ea6e4737384d5f0c45ef7833dec7eefb05e469136abdd71d55cd7219837ba7b1cc43a5d4cb49ec09801ea6550c527413ebb5bca460594bb9fa27b35eff0d4bc91d4cd0c8d42afca98e37bedca5d4cb49d457617)
(br 184
(pk 3 7 0x395ab93a8a97c7)
(br 190
(pk 6 13 0x1162edb7551fe107b731cb479e783e36e6bcac5ad22caac7792a6df76fae4173b0e75514d3b737d21b9bcacebe86d7)
(pk 7 17 0x1a931de380e7890d56652f60e24cefe83a4944ab570715836e55ca0e3ab5c70755f6e5334f63b290a5a8be501e88e190d255fdb53ee37db85ed8c1c2b8b763edab533b720e4296bea2f952f340da6720ab071d95f953c6dcb1c72f293afacb08d8ec64882ae78ced8eac3aca0a3bcefa36926763be67f65de1742a2f51e545c70b))))))))
(br 187
(br 123
(br 169
(pk 6 12 0x2da33864092192ab291310cb6fe5fedbac56779fc65b9fe55f3856d846eec95f11c71d92ec33b0cfe575feda62bf)
(pk 7 20 0x36403facd7bc4c1a9ce6232d15b291c7a62377a0f99cc4cdf226070c0d4e579db32ad538e715f350897e3d13034f8c62a50fd34bf31139e9bd5f640e54034955903dca805ac0d2540206d61a89ada660e3ec9cf9ce062f764c6296eb533fc6140c7e1303e72d6062703af98ff2dcb43fe231f78ce92de0d8d0087))
(br 169
(br 231
(pk 6 9 0x57e239e3eece9886081a012531d009b745d95e4c860959de5707f5b6419306bf7457e3dcf)
(br 85
(pk 7 15 0x80a9be41d009f287838c88c8b794ab2412acb78b7999b586bc6de1d179663fdcfae7c40ec212ccb6f15e44e583b3b5eb79cbfe31c8f2dbb4cbe60338e45dbcced12c0ec2867bdc6595bbbfab6e71144eb58543c2e531fe581ef76f32c330b7ed98e0152addd023b6ccc39f5cb612a012d3793a1e1a87bb5f)
(br 235
(pk 5 9 0x5b8059cf35ab9dfd6de59b6ed6f71337cbbeb)
(br 127
(pk 2 2 0x53cb)
(br 255
(pk 7 15 0x2b2de8040f987a402a55b11dd2e98cc7dcb71123c4e265db6b223e6e710114b1ca2b89f6deacb8875aaebeb9dfc0e6f7597f6f379b62708eaddd13aa592ffd76d2682dad4ad797dc072b62391ab975f0a7cc64166bc729ab988d63055fb6f34ab738f94c934281d7594fe9585f9)
(br 97
(pk 7 14 0xa6eaa49464537391a88e75d6f5153ac9229ade674e66101318603ecd9e504a2bfafd0f31b795b717daa5ed880f339b6cdfc5943d14cd26b2705cce68633195cd0da6a40428f87df223bbac0e7205ab5a9294e3873b5ff529d5ce66b196b267756d2d55bdfcb)
(pk 7 12 0x21a97170559e619887bd93d6e611865d6ad88dd063bc2d3442cb3bf89dc4ce32dd3cd6446661cba06aefea4c6d5ce1012015bbe4c6db1ebc221fcb4583889ad9ee8de8b5936dcc56ccd8c440e8a67af75db4d7fc675bcec12e9abf338f98c53f9121eddd69473b7b3fbae33fd365617e4305bdb6eabb5f)))))))
(br 117
(br 127
(pk 4 8 0xc6dca1ce3f25fe52e2ace70145)
(br 87
(pk 7 16 0x14527fb79fad50496e0c1ca449ea560753bc5adf13776bc70eea44daf1c66542be9effab0701e382fd5ff0763fda96b4a5144a1e5231959dea452d5ffeee2626fffb6b4295f52de0ff0a44b79924f54e3af36fa900e3aeaa79b5b7c4cdea292a7bd5)
(br 163
(pk 1 1 0x29)
(br 178
(pk 6 9 0xfae436efae45ae730873e9cc1d0a4ae5873f4725a1a2bbbb98bbcee1df8bef9b9e9)
(pk 7 16 0x1ce35ab070dbb268afacebbef13721c55b9d48381ebeb69d9beb38e1fc4d16569ad692e40f8eaf2a1f779952aa29276e54b8816aea559c74a3fb9dacc9f2fac254b11beb9be5cb5139838808cbe7ff76104d0c5ae35dced644abee20fd4eeaf9c816c6db32c9303d641fab6233bce89ef3faf34a7)))))
(br 101
(br 173
(pk 4 8 0x364cc0095b79bb898d6150fa8c26b6dd4f)
(br 178
(pk 5 11 0x16d9fe62dcb5f4536db1d458d009299b59687)
(pk 7 15 0x9bed13fdcb37858cb24d127d81c0d2a3a7d11a8904cd8924e19048fc0dbc0efff267cc89076522ccb53513b2b4a79c56976c0e8be826bb78675c3a8279b6c95e732f54e036f01c33fb583a55a807de8d06fff2076614b5b42276a25fed93e66b69341d160fa9910c347aa2339a22e7cccc82df45b8bd63752892969987c7)))
(br 127
(pk 7 16 0x3bae330b075ad2fb8e48b6c891470e4eee30589fd930a7db20fbb4fffd252fa232d78bfc30e4ccf4bea683b2a703946260728e6f2b7f86113f8381dc1488981dfe185624bf5aca8a47e4e1d5ced2475d92dd5bce72c7a169463e2f84c3fee5b8de63d932a72dc399035150487e8b8dcb05a7e1cb7aa0bf7384d791bc540ff5fd8f88fecb9)
(br 87
(br 178
(pk 7 13 0x6534061cb709b820decd28a16b820b07aa2c65a1c70764ae4b63f0da357df6d23a88c895d35c7e2f3297686f265a9f8022b34af2d68a76ef96e4b777b83f4553cd796b6ffc922294121cb4b745a3)
(br 180
(pk 7 14 0x1238ce3b0c91047244fcbfb23666a63e632dc3fdc86916da9a3512531110f7abf52555c71f2dd6d86e749a926b22ea26056ba983a48eb0f7a2f640896fccb5f9ba0c0daa29a3826de1b3f3068bc705b6283f309ff035d41218c3a281f377329680f0c82ba06676f45a51fcedeeba06bbd33c4a7)
(br 182
(pk 5 13 0xec8292de6b5188c28eb7209fd490655c1496f05ab0195dae1e398ea47a0b8b)
(br 176
(pk 6 14 0x10c26651f26677047a0bd95a83d2a37c8a41b18a5d93b1a98703a9af3c7c2f7460317ccab729b782d762f310c238f695189c5f32a90e5bf73183818f422658b)
(pk 7 16 0x7f03a413de6bdffe3e691c6cee0651b7b99cdfcb5cba5bfda0983aea09481f1c58ca39b7df613febb8d2633af3ff6f18dcb03a54cfe1c740e652b637f529a5a49c326a2c1c07a23d28cd87d4fea5eb5dc0a8388c6c27fdbe7fa4a62e8ce4caecea945b38417cb1bb45f4120fcd766c4a7)))))
(br 203
(pk 7 16 0x379d8c1736b630e318701fdfac35727317546e21f602e68bac1ea81836e4de1c0d6e1bdda1d723f0e3795b95ba4a681abca81cf8d5a49beca37e7675343f18dc8fc0fed5073183d22b554d01ad35d04ca97caece9da4a986ce40cfe2d0d560b4a4531f1b5b43fbe9f97d048b4cc18399)
(br 97
(br 178
(pk 7 13 0x6fb59994cc689a5241911c3de6f4a21a4a7df28b0fd0e1d585cfd6fa281e914ab83edbed22b5be619bed6af86e97c1396877d4539522603d25d1fb9b5b8c51b21c7ed666aebbbc6dd4abe5833aafbdf62de6e47eb7)
(br 180
(pk 5 11 0x33531f12905da8689334e076f3a64a665afe1f86995387)
(br 182
(pk 6 10 0x29a8a91453ff19b0a46ba48a3182e143fe5b3027cc8c5feb5637bfa45455ca3b1c22890b)
(br 184
(pk 6 11 0x19a1a906ad6536f0e19698ac67461cd0580b79c937509b7d229e494904a8c48b6b8521d5c3e86f94960752cd59c7)
(br 176
(pk 6 14 0x36bad60e13ab83d21332ad5bed7123e43b7c1f0996e72db6b866f098f44486ed074905844a39ad6cc27a4a20fb759)
(br 186
(pk 4 8 0x7f06abb4842ff4981a9683a7)
(br 172
(pk 7 18 0xeeb42387cdb98fa28ce23a37122ddd688d6a11d59ba66573fd19c999e24c6670555e2493751487daf546460714c89c88ff99dbdc6b266ed0630e63e49a9913973b5babb6da6cb857bdbbccaec61c9598e973919441cf4a5f41f2b7fe19f5ad14c7dff7c3d0826b8df6ce8390f855e5ce45bb50ccee8ae8ed9cd0ce1493e5b1ca45ce2f9f28badbe436116b9998713)
(pk 5 12 0x2455ca36f90dcec04239988d22ac7691ab273a35d332fd160fbc736fef4889b9))))))))
(br 153
(pk 6 17 0x1c872bcb661a4898e5b2354e3207425b9dadf272db7549523e480eb52ac0edb222d4e42f904cbfa70a6bf96da91ce0eda66134e04d399ac84124d38c9c2ab21b4d55dc1231b)
(br 209
(br 237
(pk 6 10 0x6b332181b7cc9dd329ac2a4b665a5ca0c83076b03e300dce0ece208470cec250eaf5779bd8c15aeabd45d1829cdf3)
(br 213
(pk 5 8 0x204b998e56153280d281cd7846dd6af11ceaf5be036f9287018a97b)
(pk 7 17 0x7361a63b719202d3ef3337d27d1cf352de8514c1a3f32637cdc46d4d397d193188d51d35f71cde323ee090ea153c30c81ac7547059def535292943e9254c1e44cdcfb24b601e450dbe5e5bf840e0607e6bcb7f5e81d49053d95bdee7e27d08ccbe6b6b590d16a4167601d472035df77dd1b15)))
(br 217
(pk 6 12 0x1fc8d82a31f72f64cc3374ba2bbcfb2bae77237cdc41eab2dfcb66f3339cce72cc2ada6739dcb7b2e3ee44cc61852dc5f39c4d779b08dd1866e71980492dd0372c5f5a8fe9)
(br 213
(pk 5 10 0x19ce4d356b8e49831b75158afaa354d84e2657331c2c677fd)
(br 173
(pk 4 9 0x5b5cb030e7de9ac20ee5dd0afd)
(pk 7 14 0x72cce6f2b6b6f8de0dbec3cb61fba076b09c38011d7960020d4cc2a09f7a8a9985630021f98db6e17b1f811c5ef98daba1ec6e709c17c5bc3f632095e45ec2eea8c0c541cdef5aa310fde36a8f986c7e631eb4382f78fdd46f9f2ea8d97cdd1eb447543b9603e01374fc352440c79c2b8f8ab8fc230aab23633b98541c3e738f66cfca8ee97e9))))))))))))))
(br 169
(br 203
(br 182
(br 158
(pk 3 7 0x62ca6bed55155d9d)
(br 106
(pk 5 9 0x28a2c7a86db730bbd4558264578cd7675e7ba5d07a1)
(pk 7 16 0x8b193feadb4f041ae179aa232de0e6d85d8b9d4231454f0749d705b6566f2bee8a79d367dd50fc983fea9ed12dee5974defe8ba1582647dbf9da4b5b32a773a20a1f9cfe331fc318334de1c2b6756086a9af3bfa34641d0e2d22de757dfcc0efe6f81248b7abeabcc0f6c72f999abe332f4afa451670447eee2fbb36d)))
(br 180
(br 98
(pk 4 8 0x925b63516d7718bf63de5abea7ab33)
(pk 7 19 0x2c12b5f9ff1a8923b645eb981ab90e076b9d9ef43afb79f193cec3857f53c1def40e9eeda739d81d8a2a857e5a8be660fccfa9eb056b1bd42b5fa2c1cee2415eab7d8389d8d0c7bbf839df1c31d41d124ef731f45e67db96dcc1d42cf347c8fd16e94d45ebb40eece6334ead6340ec43b4697c1e78e60e89c735264d7f65))
(pk 7 16 0xbca8d779d54fb7f469cb99bdbf8ba4b7870fbd950a7a89458cfeb93da343b793ab579fa85fb6c3b9605dd43875633f0e737517eb2846b99dfdb7a7877f498f3bf9cee74c6c8bd7d32f7314f6d8412ad27af2c1d435486a11fb6c72aeafb1aaf3fb0382d637699abf733f31feb9f78f65421dd5eb124ecd)))
(br 123
(pk 7 13 0x757f459040e4ea2567a630f43d4a5d8bd454b195d6f63fc88bfc30444fd4e4fedf149291045bdda5db1d9c8258f535fdc14adb5f8a30d5f379fe188b63d951db4e9aca1b6e177b3c98fadbace70dbe264cdb6ef552edbadffe55f17b1)
(br 71
(br 39
(pk 7 15 0xe76ae07c04667bdcc4be4331710258f7b9897d2833eede32fa5797c409ae12d4d297ad43049d5a8bce4c73a8c13f2f89fdcc6904b5b54ce5280e9d4ad5fd3d9282d3597961bcbdb7f4188d12ef3056afe0977982e54ce207a5f72c85907861050ae4c07e34fb9bcfe96da2b9c99c309e75e8013783e6318c432e57eefbc638432ae5b79)
(br 183
(br 196
(pk 6 10 0x251be99cd35fc9afeedf8548db58530fd3795b61621fa7b76e8933529a79ddb98a928fcb)
(pk 7 18 0xba24f4825f847d84808ada442e513305cf5bfb9026dbb202faf26223deee2b697c33f9bdc28f53a3453913b6f430eb8860f9d28d3c84b1da2e2341202ac9982e4992a9b8a343a76ea67226705eedb69db4ccfd6f7e60fcea2339868b78c0c94ed245b5592b6c7df7ed81f2479d217853c9c417eede8537a5e60b9296f4b1))
(br 117
(pk 6 15 0x33cbf80f84763f6d0c7fbaa5b94f38f9cff9c9bc22e2ee0b94c7ce22ff3257f2fc5c1108e6bdfcbf73710f62fd5b2f1bc22fed7a79fdef3025bdeb85396fba21df714f272feb6cde623fcb6af)
(br 95
(pk 7 15 0x288f432c7bcbb68eb5df40d4c930be17cc7dcfabef19ef4a3d4cf341ec4563f2c6cf2dbe97cf618eeb6c3769f514de1ab1fdb21ab8e6de670d58f8bebf022eb0dcc72c5f4f442d7f9a72d7eca15c32097e17c0dcb6f16bfa164de32dbd1affcbb695e9a5)
(br 89
(pk 6 11 0x11cbac054847ee3308ec05797d6bc1f1dd758fdb4cf261256d9cb6543ee91f0812e25f3f5abbcf37bfb3ca2bd6f3)
(br 231
(pk 6 11 0xfee28afa004c7de632bbebf92994c6933f1af7368fba994c8273292f7e66be89558ee14ebb2534a3a92aaa9f7e607d54ce08ccdb3dccf0cccde5b)
(br 219
(pk 7 13 0x5577527eb5390e5b6e6ffd58e7f5d63a532e74639cf515cf4ed4d452f9c51eeb684e910018aa79865db529dd5b31b2895c41efe94929dd8e4aa42e54fdb0b1127687dc4736d6147208eba9c4c30853f27446a2db1cc1753376f1314a2769206174f6fefb61534a2563b2cd)
(pk 7 11 0x3bb656a11ac55aa9e67145fa4553b60859047ed6bce292a9a23ff3392355f82e9ec6920b5abe95d8e4e92c6fa87127a256d9954a284d8775b620a45dbdc8d56d53b21855e73522a4536da46bcc35))))))))
(br 95
(br 182
(br 158
(pk 4 5 0x21b8b59359d4557535)
(br 98
(pk 4 7 0x2308ab208daf6564afb690e4755)
(br 89
(pk 6 14 0x87bc8beae61c62a09458b9895e5d4357defe5679db451ea676f1459612c7a52dcd172393523beea82e4ea89d817cb02f0dce478d)
(pk 7 17 0x3960e92d9d33b2396dac88d54b6a8bb87a1111c373660164cb0dddc5cc25a8892c1f867a23459890dc5258a584b11a2ed7b1ad5e621e94b730cb0c25a2f5e81e4bb68234f2bc65ef5b30dc4823d45c8fd44320b89888c0f67773c051487b36bdf501d9ab292df5cedabf))))
(br 98
(pk 6 13 0x37959331b53422649ed66f5e46d3399037db9147fb793446738c629e769a67a9349c65ea163ec1ceaca4332bee6e3aa05aa9d8cab3581944ce06de11326f490b63c7)
(br 196
(pk 6 11 0x55279d5bdc12f8737e744ee095993fc51d4ad4febfbec657ee602ff81c16f9671963cd)
(br 112
(br 194
(pk 6 10 0x1d40bb181b35eb3470a23c606de65846afb8266bf3208cccc85f73428703b58648d3372854511)
(pk 7 13 0x7d17e898ac76309c9dae46bde9db58da6406176bfa1957c6637f0fdcb9e764eae6731cf7cfd46c9ca37e99c9dccf3b78c9e73b4f0bf52f871f68ae54c07676bdea39451163c963596a342ef97f0ac6d27073f394493dbe8385ddf50be896b14d5afae38ac2e036bc7072767189af7f11856fbfe57fbafccb3390119dffe4ccd))
(pk 6 11 0x1540f605b459047bd4af339a671dcceae4b6e3e77cb61bf8ff2dace5bae4f6d3304de5b5db58fcc5)))))
(br 183
(br 127
(pk 5 7 0x29e7925b08fdd14f0a147f31c212d293da692897964124a1d69471965)
(br 103
(pk 7 15 0xee4e23716f067ab89af704ce56447bd4db6942ef5554c5ef749a4c24ea62753614a1e8440d5adb694ab4f7d930b194fb9af28b7a9a140b05f47c75171d05cedbe4749534a7e218f555293a6842a7efcc17a9dbda6895f70864f58fd4b9f565)
(pk 7 15 0x389963d704c43d536f517c9cb6422412271d7ca586773b71a4a666f96f071eff22edee0a5527cbf9af6cc96bf2abe8950d459ed82ec64ede05cdf59554a6f7555198d3694c51c933919551cb6dd5392cd3e4945ed7f98ed57c66693a4b31188cd38dbbdbd94fe9c4c54b9f565)))
(br 231
(br 103
(pk 7 16 0x7c9999533b94d551d0d4b9b3a4e12896a3eb196177d47ba28b32067e9af86a5cf1f518ccb28e0a8c33b2731b2a2c6695260e4af532747bee67866506412d176bdf5534a31b1c954df61b6f089d5d4f9cd1bc8afa9a9ce5cfa82c13feac2df5d28954d505bb5b8a35be19df5329299f394be433a9af2691c3d4d2fd854d29bdbdbab2b6c8fcf)
(pk 5 9 0x1f57c2bceddc7c4b338f6118120aa463d8f7dd0d5f308cbb50dc7e701))
(br 196
(pk 6 13 0x3ae363aa93c2d24d8c2e48e95f62c2dc9796fe66bf2ed10b2798f099df5bdb7e7409edb8cce93ad44c887cccd3d5f316163b7b245ddf453ef74c4b472c76d92b3cd)
(br 182
(br 192
(pk 6 12 0x86200a1a4d527857046b617737feaabf3ac32cee6786e7d586e828e57cb9e3f8ce8aa9da7ab03db53)
(br 198
(pk 5 13 0xb05ac017cb51b07ad75553639f816ae67de32189ad3db99476b6afef51538b)
(br 204
(pk 6 13 0x912c13d5102c3aaf947dec4d44f57cd7826b6d3edef55f48f745ced5422f5db54c1ed6082d47f8412a58f1466a3b2776d0cb59dc8e72a71a75672be1)
(pk 7 15 0xa4d1f3f1c758fee6dfad3d7e19f705f99edb54439b5f50bb5b5292bf3bb09ea7a8dd298bfb6949cbd6eec487d77a8f6bd8d62e459274cc5dea04a2d47b6a793d1edac51c9d22fa3ba7dd3173b682edb7391e2cb04ce8991cc7a66db7fd6af87a670f596c277750ea4b1eb9c5dd1127b3ceee28922f99476e470b))))
(br 98
(pk 6 15 0x4d6f37f3d6553b27196f73ba9e31b7886f971c6de6758aa738d8e6bc0d24edccfa9eea7c552636f24d758e669ea4397ddf6ea7a70b)
(br 84
(pk 6 15 0x3a9dcc5bcc811af745763ba335dfb4f0917d314fea89561cd74f6a3f6761d24ce62ebbdb5c75a7c5330ce5bd6a4b339d98a369)
(br 255
(pk 6 13 0xfdf6af50397dba9ea6bf563e7447b0012753ee8188b754f37d0b24c42a8993e53dac73859312791835fb25b59623baed4f8a3b7f98bbae99f9cd)
(br 105
(pk 6 10 0x773b98f53ce933f93926ee7a70ae59387b385777047a4ee58ff154c6858acff704c5dcf98b348aa47576e3d6e58edee110b1c16ca2f2e6dd)
(pk 7 14 0xd972fe4e278754574adbdd779fec9309f54fc9d364e5775cd35a7993b8c9ad85dcd7e31ac7a6bf18cfd98d2635e274024af119afd734ba3311063fdf59edb45deb14f8a3ed13549c6b3b4fba4f3372fb93cae769e8bdd6e6b621628b1fa8d774edc5cb2da64d767988582d2dfeeaf9e9)))))))))))))
(br 173
(br 135
(pk 7 14 0x57fa2d452b01f736c8541f7a4a9a515fe8b4de6bd5935be9c7bd4e7f62b9515fe9f7083b1a194d35e00117b0ff510c5edcd15852daa1264aaff52ac27d7308c69149aaff426fd2757861feaaf)
(br 203
(pk 7 14 0x1c2d4f07fb27af32a01fb96863e321aa5d4315fd3cc5ce571ce949e5d4b839bd5bd931fa39673b1a1a5c357f6fa8628ba8bbdf68d7f07e63a315e5b2ba4babb7c9b2a07fec0cc57e2efd573b81969608b634baaf7fe7da1bd8e2bf8edbf7db3dc0c55c633752e45cfdb)
(br 123
(pk 0 0 0x0)
(br 103
(br 105
(pk 6 13 0x3bb8551adaaa65865d8152dcc83572fe92ab8adf639c2a9c2382351b7a70e2b8baadb4b49a57157d8de850e454a93cc699d128b512fbaec6f3a68de065f37a2aaa164cf5)
(br 98
(pk 5 8 0x2bfbd25f4fa12e68dfb264df566f4d03c6bae3)
(pk 7 14 0x2d0705fee152bc37ec88d7e64fa8d0bc2bd5bf8cfadf05bdc2af39e82f2611cafeefa665e4734138ca55f4bfdd5f02e9f65be1c1572da995d8c23b257c586776f2bdf46467354c1c2b22abccc3a6f0e8b73b8f95c1c7dd7490d99070d7a97a53ea480461f72bf7bea499067230968b25ee2d7d619a37caf7aabae365)))
(br 71
(br 163
(pk 4 8 0xbf45ef4d64c252dabf45ef4d3045a67)
(br 105
(pk 7 13 0x4d1e85c2376a8dc28f4024632327db413328bdebed465e51adecc9357bd577d9df6817534e761c62ed3b6f37d57d33db404c7165185cdb6f8b1e9dd643fab0bab8470991886af342e0fabd592ba8b367)
(br 98
(pk 6 10 0xa5a1f719cdf3388aaa1ef510fe365e2af7df10fe5fdcd56970830dfc2b86fe5ed91ee3)
(br 84
(pk 3 5 0x2f3b3116cf)
(pk 7 16 0x412f6cb7d2e0e062117bd336bc429362beb4d47a5e61dfee013332fb5e360d57947b2f6f968aedea2a6c616beab2a9889a0e4d07625f3265a57eff70f815d7076bd8c23dccb0995fb30c288a597b65ef5361a2d84434597bbcf31065904bdc2d7274b9e82686ce946f03a2efb657947bee9e97135f5d7be306bdcb61d85468f7dd3d794b898ad2e62bc8da565)))))
(br 91
(pk 7 16 0xc4eae098fd3b8cb096af8f65f0a6d7b01ee1d140747b6db5eb696a5c36046d7b3cf74f5b5176ccc1d2e6082d71f9772d34cc23123cb6deccc4c61713ff76e07cc10fdf99cc19d763efcb2445b2f791db8b4fe913fa1834470f9af15b2f51f7df19a8c47d5f73d9)
(br 98
(pk 6 15 0x1dccefe5efb9a0bfee9e7f5793f65465fbc0c7d0ac746cd07efbe0663d8af518120e7047a56df9ad7b3ca4b31f5b71a5c0c37becac3dabddc7cbcc9a8ccdb3cd5f)
(br 196
(pk 7 14 0x9dbcce63dc6c3836ed2f6ccd15ed957c5556dd7be3064320efe939e56911b1bead8e69bc642e9217cd2b76bf032c1650daf329ec1cad4d29d59e4ea53632f835077d2fe697)
(br 182
(pk 7 12 0xd7bfac1070bfdf791828bdc0dcc0f7babfb211c32de231825e41139d9583c37305afa3046697417f4f7bd24de4156bf1d01c64bc06af3ef9ec0ccd518397a082f334d3bf2c062b5c9d24f472eb9583fdf5)
(pk 7 18 0x2477c4d33b7845da63dc6c57f1f15c57cdee9ead80b4af7f56e699fb87c63316ffff40763574d5b44d076bd8086a67eedf1b1af07b5781195edf6792ff70ff5032f03d19cd33f707032f4faf81ec1d5f02f076bfbb1819e81c452fb23b44298f51dbcb715f7b85e2fdf41d5948f7b6f3))))))))))
(br 123
(pk 4 7 0x1d4ed2230b0cdf19c9dd6ecf9bd8a01)
(br 180
(br 213
(pk 6 11 0xedc80e8fb7b4f20106ca8852563fb7d034854f7545324d0a3f449c47e4ba3e82418947625ee0053c1df3db7683c7)
(br 176
(pk 5 10 0x753b7de19fe9d9ce3bdb76ba8766ca1a5db75de5a65)
(br 172
(pk 6 12 0xcb0951d3f8da14b5be18416f7ca143a6694768258e240db7d386660e99ddc6dbd2899476c3bbfbea2ccb2da69733a4868827fa1e891b65)
(br 163
(pk 7 16 0xcefe367d256f33a68de828594b66142adbb882d33a9fd0b6fd2d1b7f44947051c1a3aa612dbd29fdd49669dbb7b4122a7e7d094ce9ed342bcdc4b46c7db72a8a5c267ffc3f1b7cbfd7c06fd251ba62da6bd0496ef49d9364a692de153f98b785434fd0487ed94f98b89cdfcce91cecc77a9a52f)
(pk 7 16 0xec3b3dbe8ec2aea01aed2355adbcb5ff98626dc2aeaed3df487b5a7b7a7b17a1503aed5434b5fc9ec2a0d49c30b5542d4f7517aec4d349ee2d66dc369ff7a91c7e751af691df304a503bdbbe8ed076af73333ba8da012d7f63fb)))))
(br 153
(pk 7 13 0x7e1d7db583ad6c34172358d0a0d18ccba6fb031d8605a88bea662df7702c3bd44c3f03436f06c480d846c27b0d7d8b8e82c188b8e84b4bb7b089a994f5a524bab5b6f8758f6cea17448bd998fb1d750fd298e260965)
(br 182
(br 95
(pk 6 13 0x2d6f3302606757d818eaa3edb07547984b532d4ba71258edb534b8182e97112d2dc25d5)
(pk 7 18 0xcaf3a6a881aa6ed2443de06ba9e174f82a1a9bf9a891679d454c86a8ed606a3c29122f6410ba4aa3a5a547096d6b71b493bc702a2ea206977d0cc35bced4425a5f9a9a7018554cd9de12c277d8e84fb3bc0cc425a99683de8b8899dade71d6da9fd075bde7434481f51577e13f))
(br 172
(pk 7 15 0x7363059dbd6a5c8b639ed123b770a65b28190bd4c6dec731e4b4d337dc26d8dfeefa1705b290a86fb49672242a671b756f05bec36de176d9dcc442edbe83606672379cc79a5d84741defb7f7330776df402db78d996bad907c5f9a5c2c29aa5c762434a6ea1744b798c46850a8346ef4cb20b35c63a5106fd8951ba6de9775f3c32d)
(pk 7 16 0x31c315b9edf6a26b69ed0c44b45ca5f60d0b69bb0bd2efb3d852465a7de70b8bc7fbc9efaa276931a0e6852d6b6fb4e69121696eed0d0b45e3f4a8a6ab6cabe77d9ee7895de923cfbc34290696fbcc19ea2faa71a0b5f6885ca34b7bb1daea0e6925e70a8bd4d65c7)))))))))))))))))
(vacT 199))))))))))
(vacT 141))
(vacT 131))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, false), (197, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(brp 181
(vacF 181)
(brp 175
(vacF 175)
(brp 189
(vacF 189)
(brp 197
(up (br 203
(br 163
(br 184
(pk 5 10 0x1567ccd04b7cdf789abf512474f376fa9fd8b77950d36d421fce7d3ccc2aad)
(br 188
(pk 7 15 0x2440f92769a51c9222866ed6cfa0fa4a16d4d510da59999c0d6fc46b865b303c7e9a5d92766ed6c21e23dfbec3c8fdadd7216dadc9198975455ae373b0be661de0583c99d7029d8540f1b80b5607b7b7e2bfb19daede2a3719666916b67bcc5607b7ede28eaad6f898a5)
(pk 7 14 0xfb70a42df9427b9f42df95bd3f8edc285ef13eed4ffb3b339a4dcea5c794acc4deb3bcc0afe9e06d04dbf33153491bcd5680f2826b95c2d3c93de21b5b42dd737e85b23490fd8a7cdaa0cdff9988552ebadeccf341e5330bf8acfe18e72fadaa8dc2a99efd04d78df7a5)))
(br 171
(pk 7 14 0x5b542b556aa0ed61da4abd5274aeac4245198d29c23bc35705a2b08ca977bba11916c2ce4361404ea8222b0f55096adf67950ef7c4572b55f3e0cb09d6d44712f36f82ee80b6792613120925d67c17fd2e37fab82c23faa2b615346bfb35122eaae7cc3ac30a354e6ae7e2028e85ae8b66a33d51a559b77ec79)
(br 195
(pk 7 16 0xe2360e5b999b87e7156839cdb7a6492665ed142b678fd2ab0dd0c26fea64f3f1b17b4507950217cef09bfb1bbcf8f03bea16c0785b7d736fd0f2ba6de8adf15b5dad1f542b66539edf6bfb)
(br 183
(pk 7 14 0x42db7ea4136fcdea94f29a96504f3f37a6a4c8794d49aa970fc339ee6762a39fa7c337528f17b02c790790791fbca9e809daa347bcb849f0b64f91c428592d5de2d54879a65573de1b97b4f494b8e663dbb0bea5c33bdfd24fd44ad95)
(br 160
(br 178
(br 201
(pk 5 10 0x7165accf8a288b0dae9479b717b39b7e8a6b5af5b)
(pk 7 15 0x528f336fcf2a594f47e1453e8da9e6522ea59868ad7bf4f47f118fea90cbca8bbf72d3e1e0353d905ae3dcdcb1e41337ca3d784cc3c9be1bb7fac3c99f10a3b96ced24a0a2088fe598f98c6f3edf8890c4143c7935240719bd4f6fc8c17dcb47b7e6f6ea799cb22902dd4fa30be9e66a43c86e950f2640bce9f53c8f883cab92bef321))
(br 184
(pk 7 19 0x231953674ca0b5f816d6886fe97211b4789e33b0dad9dad1fa8e057d4fcb2e642d6529766bf07494f2b33b67c44b73099d64dceed1cd644d53d87464ad1a0b1e63df40f31e974f2b4ae71610b996ea5c52e1b8f4585b)
(br 182
(pk 7 21 0x3335aef95ada7a3c13363bab82d84baa32bd238d84d3dc105932dc63dcccc7911fddcc47bfb2b35c265d652e331f811a7fbb8a598f3332d2edf86f0f58283703cdd6bd160b2df90871bb1e669711fc4140e9582d463c8df7795046fcda5d145ede57f85b)
(br 193
(pk 5 9 0xec424581b0ced58e0b7e16653b2b758f11fad0f52dfa5c713b971b5d213337)
(br 177
(pk 6 13 0xbc99d275be2fb728dd46db86ebcf1773627b1dc429d531d2b87435ac4f2135a0d536b567888a3e3b1a64eca34f9c5042c79)
(pk 7 14 0x22b58ba470d5922abca59a5df47d9732d3cdfb327cf8f2a5c793b6fc8d164b93c3cb1b2c9e97964460d8643a5586c43ceecffab2df92cfdf2a5d49be51b7dcdb708d43cdebd6efad6e9e59e7e9727b3cf57b565c119f351857c34ba799cb3c484c2d1f4f3b0b37))))))
(br 135
(pk 6 13 0xb566ebb95a054d478ced795328ef5d4c26e6a4530d63ca5bf4905372bbea494a19af68fbf47827b132576bcbad82dcccebf1ea2e8298dc4cc651f5de52b49547d3498d)
(br 184
(br 174
(pk 6 14 0x13da349d547214ddf4f042fa4eefc3d6aa4f2a7b30ebd8daed5e5c3f108911910bb09cb99a4bca8f05)
(pk 7 19 0x13e154b884058f251a8cfa7a5d849ea316ad5abaa4571e53cd6a91855bf9093e8b50845851b6b1e25d5cafb3215058babf8b520a3fa5da5ab759211f0e89de6a7b30def94c87446c211fab551d0b7e537c5d33aea293e72dca2df0b5323e68430b75492fb1f8428f5d0aa5eba5))
(br 190
(pk 7 16 0x9b5c790d8554d1b3e9e662790a44ca6fd3e56ad53e6934caccdc36df72cad79d3c3c99534194db0bedd7977e669354ae369e9276572b37bbe1b3310b774cf7edf2dc3cd5ea4f527953cefa867e54f674683f9f09a7ff1593cb3e9f0f0aad4d85aa7af33ea1332b559ad3b551e436a8e6fdd8299137f95a4f109b5520ba9da5)
(br 178
(br 188
(pk 6 14 0xdf949d7b6fa16d146feb9bf6fc522a9e27d523fc3e522b88dc25b08298461b5ec7932fa290dd02c6479372c7a7802c3c90b7e3777a6b9051eccdf8843ca7c9)
(pk 7 15 0x795b96e95a6fd9837b8ee99a490a7a3c5ddfa3c15487edf4789fa51e429edf89f8d9d058a657753e5904b10b7d2bd95eb2842a2ae8f1f25f4b2d2f7e15eebba8e968e6fc3a238637e212bbbcdbd0f26471df95b34d86e1e447efa93ca7e0be45af748421e78cecca6656a4c688f0dc14f2d2290f6ac90e34d0420f8009af05e37d2599bbf0fd9e1))
(br 182
(pk 6 10 0x13c42ba7710ff066e8833e9e6d8419569e375d0846e3ddf8659f941e4c64ad615636df9041456373b47f5)
(br 187
(pk 7 16 0x7710a84794f051d0fb901508846ea581f884799f4f13244b71083f54b573e6e773b1b1fab5bf0843a92158ae1be9dc5028ec6c46a1e2ac99ba07642ac8d97d6b777c739f08d15794f13f157948a7a155d24f2b54b3)
(br 166
(br 155
(pk 4 12 0x15d0fea9a7f75bf1b46c84ca0b)
(br 180
(pk 7 16 0x67251f776e506f3c809bd050dc0a155e53f88cddeb93ee89d317d4f330293dc784ef750b98fff9dc42137350a5d9c13a9edf7998ef62fcc50e3eb8ce23e21ba33a5f88f24bc5079ea3b7637352dbbb8469f37e8f10c8b28fc3b48efe2842e6ba3c9b)
(pk 7 18 0xe8ba9e8f051bc6f3895ec1b761ee763b6b6d4791b885bf084d9c5063e693c0a428795731e1450b075bf1b1dd6abc8f236df8dcdec7a282d85261bbfa7bb87e210aa79b058215d1be3c2b5456575)))
(pk 4 11 0x2e9349a2155ec939737776fa97549)))))))))))))
(br 199
(br 185
(br 187
(pk 4 8 0x1856f666e58ca1ea10a8e9ccb96ce8da7ff)
(br 139
(pk 6 12 0x297fde9521ee2157f15effc145b56706a846878cbf855388f72c640e9e77f374153be238c7abc70e5aac7b7c9c642aaf076bc15efe9c967d74ec4058c3f3)
(br 178
(pk 6 12 0x32d0c6dba9e29290bba9e33d5c4a55dbe09a3d4a8c829ef3a320e4bbc03abd1989c9e31af19177e748b657ce8595c167295a7e1)
(br 184
(pk 5 10 0x929e2b9e97edf2b52f9d28cc93d262c47b3babfd1)
(br 190
(pk 4 8 0xc28f51757f4f3fa7aba1eeaacc747bb)
(br 179
(pk 3 5 0x2b57c2117f)
(br 180
(pk 5 13 0x6605072149d1eae8bbc978d7515ff2192834ec1d51d1425cf)
(br 182
(pk 5 12 0x9f465fa3c1d5d17bcec978d00b5f93a2f7e16b)
(br 135
(pk 3 7 0x14a3eb926057f49)
(pk 7 19 0x2c5f0cce502d441a8dba634bfa7944ef3a612b6f7f8f09c2d0c93750e37f137835074ad5e258caf851aea11ba278441d5eecf8cd2e9e7281cec0b634e052b1311ece9dd746a5cc40a0e5102838e8ced7478381d1f1a972fa2a7c328a2d25158c51494fa42f6c1b8e5256572bdeea15efbaffcc2bde87845d4c785fd2e6fc765))))))))))
(br 179
(br 187
(pk 5 10 0x17b7d0be0d4affdac73b5b3c85ec6ffbe99f709e7cb7557d2b3313e63f)
(br 196
(pk 6 17 0x23835f66e999a74f6f621e6d4266ad24edd1eecfb2b4783e38c656891ff6f548782d9c8f9531e1)
(br 182
(pk 5 13 0x571b40f0649f9814a72a764ac78fcda35248f66a3f2703564d01736be1)
(br 105
(br 202
(pk 4 5 0x1a03fbae63aa9b74ad3)
(br 91
(pk 6 13 0x21e36950335b434acdae1bc6112dee7d228799d70d8186fd95d0f7da541d8f1d5466a21067cd9bbd67074e0da7f9a73c348d3)
(pk 7 16 0x26985491fa99f41903515728af87d77d6756674cb5136c67da26a85666e2671d24c1d300625ac7e4dfb4e0fe8291c1d715cda88fdc5381e3fa703a6019968b3666acc7572baa1a13ee3447a13e2f36e2233339e88f50a7d9ce1a10bf636aacdae3ec9c1cdb7b2bc60347efb3617cdbd52b0339e9c3)))
(pk 7 19 0x124ef35334e20266920b5603c703d1ac27f1f55e35301bb06f504c8fb273b4ecd63d700cc67299b5a0f84ae76071a26d6047ba8423d81e63e9f5509d718cf539593e76cfdd4206e25e0346c9deea1717d3f2aa3cec0f2b620fe8d4e5bd70703fbbe8175c3)))))
(br 187
(br 123
(pk 5 14 0x6b3a0b254e7e8ad1c169fb4706a35d7117515c40f51d7516707)
(br 143
(pk 5 9 0x4eae929e0b54a7ef0e8a28f74f0705ff030174bfab)
(br 127
(pk 3 4 0x39fd491f3f)
(br 117
(pk 7 14 0x37cadbbff03dac16ef2a9d8bdd2fa5125fe553bdf03c38c61dbefe56b705ef9bea90603ce76d4120fb58d1ff8e7fd5a9772fc4cf9732dd1a0f8b707c426ad1c4d4839f08afe0dc5aedbd78265bb88fdace5)
(br 183
(pk 7 14 0xa69d8edec65ac0f631381e0628ee2326df71776b137d299bf5a500feee30cb421d35105a7fe1d99d6501e770f1c43de897d3203c66aa8b19bcde943fef274dbd51c35442b3dc6d54754416df8ced449d84d7594ee06ea36676f25869f98dea6c755fc0f194369)
(br 180
(pk 6 11 0x9f1b1cd6b3e31f68e47dc63513f01656fbc6a2ed31c58fbc68933bb6b3dd38b7730af62d4622f9a8c51ff5dfba6d60f)
(br 186
(pk 6 12 0x789c947ac611eb4af713a54948bdedf064ab1d118697d0ff966171cc6b73ea2bb80dbcc296fcd796b6fd5)
(br 204
(pk 6 17 0x14dac1f8efe52078feba063d61ae771201fcd4bfc3514e650ae50ea72f96f2a6393a9bfb5a50b7030d5e5bc079fb5b7ea80781d7276fbfc92943dcb7d30a5b9cffe3)
(pk 7 15 0x33004753ff0d4bbcb11257fcbe63958b5c56adf7f775b80d517d51a3f39be8e5e252273f1b1389d4cbfeefaebc6f9ff19d15cb68e73169850e60c6f1caccbbdb9753cdd27c6d75c68ca6a2e5de5ac2b72d4d0d5799f6a7ad6e0f)))))))))
(br 123
(pk 7 17 0x4d51676182c1a14e68451a5bfc8b4160886e38a6a2daa4305837f81f7f07822aa05637f8f0573f064e1f7cbf8151e76921947c8c1ab237881f7f02c8f4af12fb02aa8b49cfe0f6b49ea948f63537f6507ee20d4c0ac6f94787)
(br 183
(br 143
(pk 4 8 0x9e944a9e932755de8f51)
(br 105
(pk 7 15 0x950c93533183da02761894d28371c1807bf8d869d80f3b514a3b6981e97651ddbccb0d8632e33190acea2d44963476160db1cfe5b4c168d37a9733928ea7289392e64cb2a635203cc7488691a6a21afa65296f32ee5404138f5451efb819686d363a13a8f7031b12c53891f8ccad5)
(br 161
(pk 4 9 0x46418fee62860510f7b1d549)
(br 182
(pk 6 15 0x2a3a3c47d67584d544efa8f1b550330aab897fac6106a747818bc4e9a89d8f44ee2de82719749)
(pk 7 16 0xcb1dbe469d3493513b1be6f46a74043a3b7eefb85f3552a054781f8eb7a8a74bb47dbd9441e518d24dac16b351d547516bc68513b6dbc6def3b0b37a4c4309be4d87782f51ba0d2efb8e37a746926a20532015440d3a3c3b918446699dc36d865e3efaa921a53564771e06b1c7f86db5157297b582d3a546c0761a5c473b6d82f7c0f5565)))))
(br 177
(br 196
(pk 6 14 0x1944b89adee3606a0ed44cb7aae54e8eb728ab129a8b95610db1d5574ee902f524687fc6156a5bd1db9b08b0a9ab8dac61ee1295b5e417dc5ec1640bd6256f53d9def)
(br 182
(pk 7 13 0x66a15e6aa8ea4f4dea6ae2f0bd3e052308cae12d51d74bf85137d94ca7bdf676051ddf7fd4c259d8144cc872ec1aaff9d0676a97d826f0552820662ec110464633e230527ff80b55f607a4eb04108e6b522c3dd5a7b3)
(br 91
(pk 7 16 0x11d6ac2aaaced8e02ef29896ae082af1b1cac8bd3c655779d822ff4c25ab99b5a1c108904c5adeea3715da429bf988f63d99979854cecdb20b1d586447bc6b6b8697c1043a91d5ab8afaa5d11f35bbc354cf9bd0c0f69b5471f326fa9f0d057f312559eb)
(br 112
(pk 7 15 0x9ffe72d1ecfb6aaabcdd1b11f0d81e2bc57ddd1c578b5fc17bfe2d25b01e57bff6e6dc350d78f55a55609135fe9d2f978200a756aa7b95ec40f7bd74f660f49d2f0756a17d79615a99ab0bfbc3414b50bdf20fb0ad4463d53742f5a82f10477438a73d2febeb)
(pk 6 12 0xba8084b2f5a8405871ab3b2e9567bde07b59c5446bbae28d1b55fb199762c7aab2a02dad4f9ce11dbcac6ff9dd897939c1ab891aa7e8e9)))))
(br 171
(br 178
(pk 7 17 0x1461a6db7c573bedeecd147058fc43a664a35d92523f2b54b3d399cfb71dbd78900f9a9fb191af3f269049a2f56c9a7a5a6c6504b6bd08f77a6f4abd9bd572b2c57acea493c48b763fd8cf515cacd90fab7e890cafccc4d6bbbe8ebccd6b7d23ae996489b76d185be3912fbea367aa22227531296ea4161adf198d29088cb675ddf6be1)
(br 180
(pk 6 16 0x49a195e93e33cf6a8d1670647b86c941fbae3f610d4527f8b48206e2fdadfb857afb1b2dee830a37dc5ab75de22dc6c82ce29a4f76f63676e2de8820597df556d697)
(br 190
(pk 7 20 0x2ba93b27014d50aa5746dd81d472730ae5d739ab458caa68f515837d47e935c57cd5c1a2769457e6db524e2b57614a1f54d75149cd7af126a2d5e984d09665d33692492720c680d0ddba8b38cbc216f4f5c7)
(pk 7 16 0x1445a9c30eb3b05a4bf8f50d453a5077ccc4d7b5a8b51095f44584f47692a2ebc16edd3e38941656a2ca1da8a72b15a549836fe4e0db665511f5deba48890682654a7333b0e38394369b5cd00b24e9395c4f16d47716a475628ea312ff0c0b0a395d7270f52625ff98ed2594af482de57b5144d4f482924e958e257bee91d24975f5))))
(br 180
(pk 4 6 0xec9e314052aac66c72ddbdf5e11)
(br 178
(pk 7 12 0xde3615e989ddf639577595a885a246f2292a1f5efb0d3a835613d289c116938da1a6f16ade7dcb0d6b97cc4fb7d0a7335fcb1beac3342b888dbef99bd85d545cb30a7edb6f8583)
(br 155
(pk 4 7 0x559d058ec3418be65)
(br 182
(pk 7 14 0x1af1e815d79d904353c1cb5fa84d451fa83420918823d9fc706a6b8395cc18dec5790ab5abeb61883029d888a38ec823b56a3121692186241a1e4d44f5f63ad74aa08306d854df6760f1dae6820b0d7275306d6ff9d)
(br 176
(pk 7 18 0x37b3ab57572dd78862daea21a0c937db6c2ac6a4de0a1ad45ef1ea89daeca8f5c1b5ae33b05036ea5bc507d78a47ac6fb4e0306baf62a3b6162b82c9f86394c43653896d98baf2d2ec215f3615b8868292c2a61a0c5f9a65)
(pk 6 16 0x3af4317c7e150ed8a72692600cd45f55225dcbc666317293a429802a5f6660c5ac7cc1ca67154948280fafdb0b2bbaf30bfbaf330bce9948d1b61330ceff2e63db0b69050d)))))))))))))
(br 179
(br 193
(br 182
(pk 5 12 0x6eec2f2dd2a9b4d2e3b9ba784dbda75ad1eaa92068cab)
(br 196
(pk 6 20 0x7f552e772bc534fa8a75ac425f794716b4094d3746a8a5c6b442267151db33cb27f074d6b10e133493b4ec7074938f1b6861319489b9c4469276916710b0ab)
(pk 7 13 0x1dd446d1a9d8c651eaa074ccde8c9bab35e10d959991a367e51bba74a7796110898139640c879981d085e235084c1797c272cf10f2ff4e1113d531ab4a94f0b1064dd8ea636ec2743fa6669cec2f17ccd5f725f5c3)))
(br 187
(pk 7 15 0x85fd42d6964cddc217f50b5a59333ff74294266063f777f4a0d75d9f8bf86b6e5ff4e57dcff2c8df3085cdfd8daf6c2b0dcc9a8c7e7fe75d9a59130c4841856dc64ffddcb9f4b2ebdf79c3c572dd46a6fbadcd0f04baffaa96fdcecac28cad93e626365f09ccb3adfbaf4f3feb3365)
(br 196
(pk 7 18 0x9a4b20f3c0f0be73096c60e1a89109b3394d4634e7fccc4f736b63f33716f473374d42ac73369ea121efe3bf62b21efe0f8f0944569ec7077336eec28d7f49950fc0f4f3b739b7e85b2308884d842fa4b844f1f9b81f1b549e0dd15627959ba85bda5f183f4b29e1d4efb2ba64f5333c227ab957f13)
(br 91
(br 182
(pk 5 8 0xc7e324a959b071b9843a9c5356371fcf)
(br 97
(pk 5 9 0x3f97cd697a4546270e6c16f0245eaf5183998aeacf)
(pk 7 16 0x278c8fccca13320bfa70adb73fec9e4e33fbc714d39dc68fec4cc18fe0d3c7e1cc64f85b0315fdaa0fcbc5f08e211b259e21f90a2fc261954ccaecd42243cd6ac172c2582fed4c7e0ca62193abc7f3e6c631b4a9f885fd090e2ba6831b01a0b1868579784771072f89743069b8ad5df6cd47e0d0637adf3)))
(br 97
(pk 7 13 0x193071381e5667ccc6fa0e1a3af51b5a73b2b3347a9eb67daaa5417eaa56123f3ed0f75e31fd83a56182f2f83855d7a7e60abef6cc61193a2f9a45581575ff6bf366b73c9ea306c66ba993ab70733257fa4a5)
(br 211
(pk 7 15 0xaf1e9ad75e1b3990f8643c2671b5087f4d38d667cd0c6ff9cd1b617daa2b89d0bcfec3397d854e5466372750a9a3d2f128e78dfaa92f36b85e11dd78fe49b70af2eebd5e5b8689d29983)
(br 231
(pk 5 8 0x87a349c2faa21e07a727c5e279aebeaa3438fabc96e7cd6caf3)
(br 182
(pk 6 13 0x1097f1bd8dbf83ae37a6f34762126c5ed124f2b7133e6a464fce8acfe848bdd73be14426ba08ccfe54a2950961d2b614e1fc9)
(br 210
(pk 7 14 0x575303c427e362bb1b6cff0bf8377f9237a3f7d8609e4720c93af2748f5c6d53e60c138d9fa471b6189c6f98d75d2507ec03424dd0dd863831bae929e0327a6771a4f01b7f0b6637ddb1d7b19b248dc9e379886a86e8486e420dfea3c369e80a1221db0189cdf3278ca25240d7e4b2db1b2ff0ab)
(pk 7 15 0xbccb69d6f16b35ea11fbf8d78fd4206fafec2ca009933827ce101c6a12fec49e211b9f4b22993afe0c17ef7b0cd8fc17bb4dbfd39515cdbaf6b08e301c695d3552dc2992aa8a99040c7e674b29c4d33468dc6d549eba9b5fd84e69a9883631b0da9b5e8aab1269a564e62fe1b98bf84b75ff61bb82dfdb64f3))))))))))
(br 195
(br 178
(br 182
(pk 6 11 0x1eb784c1c0e42076fd5cebc420783a6a84f264623c1f88dbed0447f1098d83a7e74363cb5c1edfa79d9bf03e4f5)
(pk 7 16 0x23f1aeccb72bc5eebc017e5aeccb71b2d7d76edf87d8f1f8850f2fb582b6fd6cbf3c4557b4707dc77eebc2bf72bdbf07a3d98cdef5f3430c2bd431e8a3f79417e3d430dcc4c114229b25c176b0a1cf1bdfb19be0d47a18db1ab0d2d46463747cf19631799baf13f7e32c68f21dfb606adfbca366fc628fde1a63b7e369e6f6187))
(br 190
(pk 6 13 0x3b17b0abaf3afae3f361b2dfcad60d8fde5ae47a9950eca454e575e9e8f3292d72203d2a8f1052cd27b1baf17a88f46f59248c7f2b5b104652a478a7b3)
(br 135
(pk 3 7 0x12998ddbe97528f)
(br 202
(pk 6 14 0x25d4e39185f2117910c78dd2a280e467e0719d1b0ed29efa21c7f2a443729734b9096e8a52965424f7a8a49d9492af2f29b93e3cc81dfd5d2ecc0f)
(br 187
(pk 6 14 0x3ed81e19bf99b81d29bcdb732556215752641bdde3b1b7750b1a7d643ab958871c3ba1079fd5c51ea3230a2f579e91fd1747d87ba7a855b3)
(br 184
(pk 6 11 0x75a558bd1eebd14372b21f499a28aea2cd59073bc73f31c65dd1ee6ebd49b216c851b9be98f67866ac6e2f75e8f13442ff0b6131ecf2c17f2b530a8be9aebcd86d49fa5)
(pk 7 16 0x75edf86ed2c5a0f83a218f17b7f4bcf021c719735736d6c369e6ede93c9717aa44a9ecc3b8e631b373f0de41edd421a66a40d9082f5b43d34a46fa8bd9b81e3f3a8e5108fe2837a426733b369e8f320ec57a13218a27b7a6c5eca426367e8fc703c9cd639e85f4ba2b1c647ea44c3613410545ba681fc4269fd52ab)))))))
(br 187
(br 201
(br 185
(pk 5 13 0x373e6517f9a7c3dbef925b14375cb4f218e5329296ee665bdff1317f)
(br 155
(pk 5 9 0xe86912dc0e9f3fa59572348879f1c5076b7b612cd32348c318b2a7)
(br 153
(pk 2 2 0x14637)
(br 183
(pk 6 12 0x1bcc52237b10d4ccdef168f86961a88c34de8531060317ceac6a37d33918b68463a4b6dbcf8cedf5929b1c8a70acb1f32dd4666e7508276ef43542c66525f90889956eeb)
(pk 7 16 0xd1c64ea96efb0fba51cf05568ec9cf96efb75425f4b216dbbf265be26dc28e37552af46e543e7dd5591ced2c8a96cb727ea5bedb771dfdd75e452b8deda2306d33a2a9cfb7fd78337867e231c27933a546e42d79f39dcb3885831967ccc62736f8fceb)))))
(br 185
(br 171
(pk 5 12 0x43563969ebb3218f4a17692cf936963956de2a33aa946f3ba367351eb1dc97f)
(br 99
(pk 7 16 0x3eeb4e56b54f01bdfc09b517c26df6b45db1ad39598ad5f255e8140fefdf6e8d8dfa847287f89fc92df45fba8a367de3bcdfb8cf862bb1836ea7dfd3c053f97f78d9ac6cfbbf32bf33a28df522ad1a658eca4a27eebfb5f3)
(br 105
(pk 5 10 0x27d0f17dcb21e21e4b73e0bed2f8ef0c93f521a7d5937bbbf7f6b)
(br 117
(pk 4 6 0x13e9e4ffefadf13eb)
(br 123
(pk 5 12 0xfb2bae92c687bcfd51a2ea8b1b4be3bf12da9337cff3b)
(br 153
(pk 0 0 0x0)
(br 143
(pk 3 4 0x4e4aabcb)
(br 231
(pk 7 13 0xa12b7be4d4e97c5be37bdf9bc94dc4fade7278e4ccedeeafa5347bf6b3252df452a3adebdd09f6b0fbe5f6e8ba9f3227d5f38e5a5be2a9395e90a498ddbed7b6074cb2c3c37d52dc4f0f7cdd13)
(pk 7 15 0x6b13e1a872ad40563327af88ded6a5ba2ab644d6b213c3dad96e8afbac879ebd80a0dc86dbb270f2dc3f3e43256da91dac7167fe6e8defc0430fa8e7c936fc3c5eb5b277432372dc87aaebe23f614de4e0d06d1b93bedd86652527d3cb)))))))))
(br 183
(br 117
(pk 7 15 0xa5be11ef00f2d7ad1b46f690377ea8dfcdbe92c0a7f1deb8ad4fee76b02b78982d7f03dced7dd38d2ced45d585381ff4496b51b44c9542d2c0a0c1bbf8337ea81e0dd2aa2405bd59137702ad53cf94cf)
(br 105
(pk 7 15 0x6e6f250f5221bc36344e8fbef101ede80f3b6356407b7a3ba96fb8e255106b7ede6fdbdbdaa11a45458cde6f552eabf8981a15e81f4c5587bc194dbd8e1d0da8b7edf549ec0f6f8927b7f107b8db782f18658de99fddddaba365f3b9967bdc6363a950e70dde4b0c771b8dd36f3f8ddbc178e8c9175769da89ee131b5d3b6533a7)
(br 97
(pk 6 15 0x10f7a8a48a3616f2089b6df525441baeefe319e1a704a05231945ef51491bb1e38bf1b07a9)
(br 153
(pk 0 0 0x0)
(br 89
(pk 5 9 0x1be2348a7c33292b7e2a9d7b08eba9f50efe9)
(br 91
(pk 6 18 0xdf08e18f40f8892dc46d51a46989f182386a3de9e05ed0d6aa2eac72bd6f6329e1a3b534ad651a7ef632d0fa9)
(pk 7 17 0x61aa28ea103c08b7816a88c0f866f1eb5a4a9a5235858e376b7d03d94df8bdd26f615d1d99e950996dd42fef803e932db7cb77399beda8df7c987df495a596803e97d7390c0f7dbf3286a07a950d6d23e14c8f97c1a81e1f3f6be21def7532db7d57a46a66d66f276fb5dda318cc9efc7ede2d713ed1cf1b)))))))
(br 99
(br 171
(pk 5 10 0x36dfb28a15d395bf07ca19f86db68e4f91a8ae6efadffdf3)
(br 117
(pk 3 5 0xebc744f22df71)
(br 178
(pk 6 10 0x3e9141f2badcc2dd8630a7d696f9375182f6c0a518e51b7168e0f9594ff3309843552c953dc5ac177ea1)
(br 176
(pk 0 0 0x0)
(br 180
(pk 6 15 0x77769cee08d95a798c9546a24f5646431fb9baf6b4991245469f5910d3ef96b48a78e58a3bd1fb8ab2a1184d5024ce0bbf)
(br 184
(pk 5 8 0x159573e4db83e25e605dfb7c3eefdfd593765)
(pk 7 13 0x1958ce753496b1dd45f58dbdad95cd26b26f89ee73da4559fd3dda6f5c15677cf81a2f59d08c2c50b1abb0ff4f131fce539d776cfaa17f674fbe706e1a8bd6fdbecec8c3014a137e9e71f573bd861f48e7f6fd43f23fae88ce787dddb3e75e1ce2f6442619fb84e7fff34e08d9d05a7514975eae36565083e0573dfa5)))))))
(br 171
(br 103
(pk 6 11 0x19da59a5e8e1d81b9d3ed1c6dbfa4002231b521b09e50c20d5432188a2cb93196763b430011682cdc22e70d8454d1f30394829ce6ad26ba88d8360044692e9f7)
(pk 7 15 0x7f6963307ecd4cec5f51b7f4bef11b00588eb896f4b664117d4d6bc406f5afaa323571b69df319316fcdf5bfd62250ca6933efa7322480b099c6f5d9a714d85b7ac0347bcc7e0baecd46a893510e786328ca49473962316c4a8ed55f7))
(br 117
(pk 6 15 0x291fb9b7ca5dc219284ffb97024fc326bca2baf5aff72d48e583e3e5bf33afdf9f0738ecf75edf5227ff814dbb9b7ed58e5f6b)
(br 123
(pk 6 15 0xc1311f6974be4c275779d9c65d46e14a7e04816e8e517dd79f87ca5bfd1d46d63a7907ccd2399f5ff019d9fd3a44ff591bf073e7f71d675ed68d1bd5f9)
(br 231
(br 213
(pk 6 17 0x1c57428cef6e9d8db9996d3c0b15f47d7006ea8c39dd4b623ee00b47518e5d2c77a051b6dc25b45fa9f1b32d83fbefeeec7)
(br 227
(pk 5 12 0x37f31caae1dd3a455f595baf6969ffcbbbe0e5e3bf)
(br 178
(pk 6 12 0x72623ed2c06abcbce73dde652e50145d6f050d27cea76e4f3b4996cbbf20c28db6e8a87dde7bf6f8e7bf79c08bce1adf8cb99b8e623cebcf0f02fd)
(br 122
(pk 6 14 0x1b029da9829f71bfe49b7e7cdbf9cc66dcce0d46d12dfe74fe051b7fe7cdb86fff36edfa72b388011d37294a39efdbf2a3b8dcf88f87e6ddc5460a71737706b0f099df599)
(pk 7 16 0x631c26ab5fe764a9d1a4aa1eaccb3af388b75a5bfad476e09925ae1906e390fdf015fc6f419d46e3483f0f324a3708f6a36dc7f7472fddf80d7f9b75209e1fbf11fbbccdff5e27fbb7e8243355768ef9effd3b1f59fdbf2b209fd37df1d)))))
(br 87
(br 91
(pk 6 13 0x219040524d7546df56aa11ac343d3c209269151b7fba7b0a4fe5a7294fd1ca4195d22e3ea37f5d2bbf830df5f3)
(br 105
(pk 6 10 0x3f9bf7f06dbf7effbbd6f43d48a4d4b22cccdfb8f9cf0c208dff53da10f3524d13fe4538a4fece1bb413d749ff22abf66fc5edeb4e5a2c3cb50fcdee83)
(pk 7 18 0x9e2ddaf933af61ff7519fcdfc93be30e0bb7ff75d6fc916370594dc63eea36b32c729abb61bafc92aed657fb20a513a88f42237efea88c66ded6f3a9b1a1e0c8dd44469d52ffb966b5bf786027ceb7b4587ad77e06e0bbf0fddd1c64c1aab95a93af6bae5a2b4b2dd46275d51ef83aea5baabb42ac5878fe9dffc9bf332192a79996be5483)))
(br 255
(pk 7 16 0x19d1b82eadd5abaf091dfb7feb4707d6eee6fd85331b953e2a975eb53316bbbf867a5bbbf9ff2ce3e1bd4fe9977f75dc21990584d396eaffccf589206de3766ebcde1375ffcdfa9099cf1ecebc6fdc9a91b5f2a3457d119bf2dfadd5b5dd8f8ac8e2c82dcb3344c8b9c66269f5f3)
(br 219
(pk 7 14 0x77fe02bbd222e56ff5b3996dd6dfbaf4f860edd3f830b5fe235775ebbe70758dd7e74f3abeb8937b5b2bb30b7ea4f22198fc1b7e3ac64f866e331ba453c4e147ce817129e7a09c196f74cd4a0bec05b0b8ef4957d62744d6528167305b7e0d46ee11f52f97751cf330458775cf7e670f2ebba3dfad75ed7547d23ee637337ad43d3d6a4f43e96bc7)
(pk 6 12 0x1543e8af9337d05fa1fd02b47df98533baee21b19adaba1bce4ac2a72dff833134e5bf3))))))))))))
(br 185
(br 211
(pk 7 17 0xbf7446b0f121edfbf66fe056e9b37efe13b507a7685b2f84cca5e0af424e9d6836eb797c7295ca53815bd98d9b85f52b58f1c6199bfb9a96349d61ad1e0dba8b2fa17c2c151d747ebe2051311aebc5bc0a0bdb069aa368c7e36d76f2bb0815bf7e92cc6ea85f86fbd9a3cee79cd1e0b4d15b7a6a8a4a359a5)
(br 127
(pk 7 16 0xeea951fa5c9703b7b1d0d294bb292e9455468de938a8ed63cb8393aa81cc99c38792a1d1b330a93926a49554fc610e0b3365de0aa1e3f923cfbf058fdfd1e4a7693791b715e9db1c324e9da4f9d4843dcb25dec2ad2aa56e15fbfb702c5)
(br 139
(pk 7 15 0x2eb88bd5e0f00b4e8f03c35fbf7ad2b016f23f03d0a479b44e6bf3b7412bed57aaf712bba2947dd17bfc0961650045413e2f03d0a0d27d2abc2f4b63f1563e63b479292791d8ddb7254e1fb78db540d25513b7c98287)
(br 193
(pk 7 17 0x657d4587a8c634edf90f08df7746fa1ccca5be272b6731ad7a974728558ea4af08df88aaa34969a1cac4c12d88d3e4f0cde9db7d461c1986cdf4016c46df86d2cec39be2afbc7789aa2de6e2fdb6d2d48ac4cc86e5e04dbfde9276965c43d477cdf4bf10cb7c9c4c087899bc3970be2a4bbdfe593f9495b82069802a44c94dd2425d0db7bd344c3b1)
(br 103
(pk 7 17 0x1ec76f9390c1a4aa4dc22de79dbdbe6f709be34ca732009af0ee1835bf7ccab5ea37a0d27c613efca83b572b45b50ab083dd50f4ab7d8fedac21b931b7966505d50cb8dd4cec7085866513e13bdea20787)
(pk 7 18 0x1984d8d6a10cafcea535452b2ea13725037c3d0a0d3732a95746cb99087b4bf39995cba871c15e8bbfce656fa950999cad6aa6b3b4b89f099c1e6349249de6aa2c7331958778cb2e0787))))))
(br 183
(br 201
(pk 6 12 0x38896c5f2f6fa84d781bbebfaa86a906c42d4d6ada8f73e46ae2db8bd9bc0dc706f4dbc76370e86a71894cec6ede1b541f36b)
(br 123
(pk 6 14 0xc5c6913a49db7ca7886e1162df8281789a481e0d2a075da7d2262864b558c63ba1317c14fca68df28f)
(br 171
(pk 6 12 0x1da1b7aaa812faa5fc2aa70d6fc954f981a46a6be34a6a34fbfbb9b0769467864317aa97c21ef92a76bef746c9a6737dbf2f86fbf109dc46c0e9bff33f)
(br 117
(br 178
(pk 6 12 0x31d1afa9c531a920c4599e00127520a11ef3e8eef90dac6375adb88fbe9fb7c0cdf4e130b981cd)
(pk 7 19 0xfd591bd4524341e3a3ca5ac14851bc4c7ad694a611ef650752264e6aca44910231d86f97d489c79d349513f3b0752e94a8fef308dd3e236fbfa7a4595dd386186a8f98eca9cecf38134f401a6e5b7fb8cadf8f9a3ba71383023a69dbe19bcd78e328fa43b234d6fa931f997cdedf6595))
(br 105
(br 184
(pk 5 11 0xcdbf4b8bc276fda5d36f42994f5aee6f37a00a14ca9b741bc3273627b6fe9b7832469)
(br 178
(pk 6 15 0x1bcec0c6ea966552711b03522ea7516fc8641099b033b532bda02328ee9c1bfd63f1a63684544edbf02cd895441a91d00fb522a44b)
(pk 7 18 0x4e19d9f89b4c7a763baca4419bc489ba6ba99dbf3b6f0dd0c856f0667c49f71565bcd8de6ccdffb9dc6ec6fe36cd4b07ced6631b9bad38834cb03405bc4c2f43bd33f3b1b51b7e3a3b9b759adf740667444bbb45a45c544efda6625a7)))
(br 182
(pk 7 18 0x10555bd3c3ee2f97f069793c856506ea7d454d3c7a6f08a48f5853c146bd3c7b1e35a36cb6a5f5f3bf37a4aa9bd244f55c6e9c4b755534d4884b0e89bfeb014bd94c4ea6a292ea3701a447ad6a2a7c53c12d3c4c3e51f97f0dfb8cf783732f8b7e13f)
(br 91
(br 196
(pk 6 15 0x3717c47336f051b7f4f04733c29c6f33379537998362fd3513b336f4e649f333782a3d4865da5f1c02a6a8d8e36669d4d5)
(pk 7 18 0x147e0f8aa321b8187c150af9025901614ededec6ef3846776a2f01fdfac7ef90d01d2047799c674e1b9a19a7429bcccdf558ea21a6b35b4f70536f4f969f8676f6105429bd85347aa20ee04b4b51dca1de97a7c18a6df0c7a0a1aa4e5b17e3c3ea31b7cdd0bdf26f0d4ba937d1cf))
(br 196
(pk 6 12 0x3ac29e35bbad638eb7e66c30c0b1f8df8169b824e46aca3f786ec7119da86407793bb23ca605496ed491e770d4524a276938f2a37ec3b611b586edfcf5137ac276a61d5)
(br 112
(pk 7 16 0x2a88dce91076e0bb41156ea88c3e52d7dd0676f4010f84e9a973b2326d52aa6a5dc654be66c2c9794c0287dfccf789d2223014229e07bd46a9d86808eef43f6bc115124b4f2fa9404cf767c6c47bf91a7d4a7b1b784617b8f535523f21b80eb0bf904146e6b799df538669f068dcfc6f1d4f7)
(pk 6 10 0x772ea89d888a384e9225a3480847bd86a8abc44f71aade0af9478377691118ca3cced5ae9))))))))))
(br 201
(br 211
(pk 7 15 0x6f9caa54d3c192a395bea53c97df9ba3dac4aa9068f2337e036f578bdfdcdd54adc39a1b0a983428be65019ba3e68a41a8b338a45253482d6fb271b47a5379278a889b3df54287836b47d5)
(br 177
(pk 4 9 0x2f25f522a6ff5e6d6aa133)
(br 207
(pk 6 12 0x25b71df8937d8337a99e50baf0b0ae85872a37e0d2e2fa544e0b52ea95234d1be7abb321ecb8e6fd28e2f5a6dc932692db89bd79e55f66dadd799)
(br 127
(pk 5 11 0x14cac3c6dabc47dc427535aa6bfb5ac5241863aaabdf5150c192bff5e3b18fc5432f)
(br 163
(br 178
(pk 5 10 0x2bba8f54537989fe69a5ea456798161aa598dfcd42db12417cc5e368b437af)
(pk 7 15 0x10f4333a1d0d39b6caedb432086e387344896a965b99b09ba9fd8dfb6a2769703a9d2237e673a4cc44e3a46b8586e1126dc77f8b340b431de3a9b7a4c76c2245b6edf68506a92458534ecdc4e9ade778fd4514ede972ba45d491c829d0aa4aeb5449386e2f1b523a2d9050aa4aea46e2bc5ebf7f395))
(pk 3 7 0x376d82ed45f57baf))))))
(br 171
(br 178
(pk 7 14 0x1d796a9372baf0bd87a379276fbea6e575e223375f1bccc74d611ba25f7f43afbc81978dbbb76e575fcd48e6e2dbefcdb7c8a1be6ee23585cea14a49b7c36c22bb6cdd15846fb750cd2e8d82f27db8dd3aa5b88dcd2f12483dc0c73c689f0b309c6524c236d2d420734b7af3f02d7275d25b64a9a4d46c329a878eb)
(br 190
(br 135
(pk 2 2 0x5d43)
(br 205
(pk 7 11 0xfe06031b3b17b214e2ba6f48c49c6efeca2b7f3fa14931bb083ac28b8e75f5e19fcc236feca411924d29fd249cac767f1b12d14aed44efea6dff5e48bbb3228dc946ebf3)
(pk 7 16 0x1fd894b7fc4cc46b0dadd3ab1c940aad4ad8fd5fd75044ebeb8b83238164eb8b4b665763a97f8b6a7cc532b89a9dd04fe5bb295c658e37273b715d17b03ebd1e299dab81978ab7e52df8c7ed32e99586e70504374fc8f5f99b)))
(br 202
(pk 6 13 0xf3a8a984aa1a6ae498ca4b7c1775fc05d75375e6c6bc06e382c94f44e4a0b498924caec744d7a83)
(br 196
(pk 5 11 0x14ceca2359964b4d44dd84ded5caa6412505b0abbafe15ba6eaa23aa45da3d4559b)
(br 105
(br 135
(pk 0 0 0x0)
(pk 7 15 0x451d4169cb74fd752feebc3d02d8e05d702c48b7b5d9c2292fe0ad8eec7a5e4a1ea4cff5412245ab7e9733216ba4b7b16c66ebc697d5fc6dbd91c1806c36b8dd4e395c9c2c9315ce7c7448351b9399a5063bf1128c9b1bab7f3f2bb1d1292571bf51da6a49f83775ae76894e3b15cd99a50d998dc2c8b43eaaee8377f32d386d5a924cebd15fcad1ad3))
(pk 7 13 0x17482ffddbf8676db28a50bdbf6dab1fc1bbb625e0c9b7bf54f12285e3786a6d47191d16c831221ad5bddf837e95bd0fa9ba0c276746e0ddfd3d23616249ba29d8ef0c82acee667656416be2fe3664c2528a620c6f1c0a99dd31771b3af6f6c237675fc6cf45666f3a0b5a53f))))))
(br 177
(br 196
(pk 7 18 0x6b75e663a9b7eddfc6faa8c8ec6c9d311949d1d0c1543d7b599a75256635e4cd25d79d81d4f9b33df9ff7c56fedf950afb8de8e5d3340152d62a4f1012f42609f3725ebd3d84dbe0a0cf5ede8eef)
(br 182
(pk 6 12 0xc98dc1791aaa082ef3b4f7dab95da3a9891573667bf6b1508d226f5357ebc1aa85af5b)
(pk 7 17 0xd81d4e76489ba34cdfd5c9fdfaaf5e5e560a54dbbb7df0df584e766dac6e9eebc0a8ebb71b08a7ef3af6b4f6fea95998bc8a29dbc55d79b1453aabaf298caa38f3a71d61de6f761b3b372b055099c3268986a9160efb5a597f4f0bdfd3dd7b7b5959d796adf508bc2fd1dac8d229b0c2f81546aefe261aa75b)))
(br 191
(br 182
(pk 6 21 0x14cb6f97d6b697de088bd6384aefc8ccc9de71bf0532ae1dde8248e41245433e16be48d2a7aa2489052f24edfd3c533bdffd8b74d616faaee457f7d9b)
(br 178
(pk 5 12 0x2ddf42dcb560f330b782db63709fe75d44edbc6e92a12d0d45)
(br 180
(pk 5 15 0x10f5829aabdba9e7e38a7b28cc37e29f0c145bad71f9737d00bde370597771b7f)
(br 153
(pk 4 8 0x152d59516f37c30283aceabba8683)
(br 184
(pk 6 13 0x1bc1b5b771b054d6e6bb8da70cc9d3418fc6e28370eabbe5cc05971b2fa281f906ba8a74f771b3b9b0c3b33374ba68db29cd4487bd2eee3606bf)
(pk 7 14 0x3f16b1cbaec5e6ee6fdf6f3f54f32867bdd5f6c63327ef3b4d13c15f6f97d5391014ce5d940fcefec971f868300d9eb657bbf300d2eef22a2285d93d3b5b9ac632fd80ccbbe19b86f0b3aa98451bcc1823334d06eefb6da78692e2346ea2de660c3453616f3346838afb3b864d337d93a5d971c11570a9b))))))
(br 207
(br 155
(pk 3 5 0x1b17ddcca97)
(br 180
(pk 7 17 0x2bcfc9d07c5b754629294a3e4b63fe6159bd7cabc7ea96fb27ba3953c5a6d2e5242994ac8ac9dbcd90d9e7b2092bf6ebc5ac5d86929121947b9a5bbf150d29e21fbd3c5a11971744b246869a7da59e29157996f7e3f77362f05)
(br 184
(pk 6 16 0xae3f4f27dfbf8dfcd4888ca7cc3a0b4297e276f4b8ba975182996df5f3bf0af7fae4ea6dfcdaddc3783e69fc47e6740f5b7e6057548a7be77e6d28a292fa766b4bbf65)
(br 186
(pk 5 8 0x4e36294f2e1f8ae4e7e944e1d3b775c76fe63b0d2d7083)
(br 182
(pk 7 16 0x1eb8995cdac56e2d6e67e68e1bfea2d7fae4e7aa41924dea7ac14fe3fa9ae4e7a053631c5adf5c9ceca45afa13e36bafa2d06462bd6fcc73274cc1b5be3bf248cf2e0a1da5d277fe7036e9f697cc9d16d70666929737b350475535d4d24ed8e6524a7fb)
(pk 7 15 0x1bf21b5b520c48a6efc5e6c1b03dff332876a23a3cfbc7a929ecdac0c79cd89c1cd2906934d948302997a83282934d81efd26134d9b6e60f7e77f63350ea6be77e2fc697c7))))))
(br 123
(pk 7 16 0x2a8dc10619d92693348a2d53519567549255cedbf0b09e445ad2fe2f950593fd4959a6e52468b54c3ea81682d2b5d4a4b395d5909aa88816a87a78bf20fd74953d41ba49da9ea522991da88e8e2718c93bdbc71d7e40a8d3472d5237565283037a40bbf09b3)
(br 211
(br 182
(pk 7 20 0xd7dd4ba7efdacac0a8b5237846d7bd9077f2a65754906b23dfa9de8d754e1bd459a9a4effce13c180cb4caad85dc5d4f73566b7ab5cd25c13231169ddeb215afc22ed447ad62bc292ae1628a981a71da4595d4ea7734dc9e0b94d6a3d9b)
(br 186
(pk 7 14 0x1a796163235d5bdfddc06df95b0b186ed89737b36fc1bbb5f32bbf9b0fbedc18d8cc0dbf0d370fd3c39c51b53f966b41b58d816a9bf03df1bd55741b5ca86eae53b4aa7b66a6627ed97e5de7bf1b65)
(pk 7 18 0x1164ed46e29e37bf7d19ab201f36fc932b18e5fad4551be84b32b1a4d5fb15f7e35a0dac6dbe863ce9e23df8196e93546fdfd9a7950d69e865bbcf552bbf7f49837616635a35b55152a0e680dc37966b5b6921b9f4ecfdbe6166bf9249d51c258ddbdfd609ade6a52a0cb76379fa98467736fd0a9e8a61f3a3453e20016f0537bf833797)))
(br 231
(pk 7 18 0xfb146eac9d2a274501d69666dea99914e1f2a7e4bc411a1ee59f9746cafe3be4d0899cacde8a2666d6fe410de929dbf5348a7f12b35cb21943e9d15a6a7b106e4fc5dc3c27e26b1df14f20c33293c8213000a95b9b73332dacab9609a7a505)
(br 117
(pk 7 17 0x115ad4a78fcc9bd2a4d32a78a526bc5db79bda865c237496fe584e269e94a41a4e8b622a78fc8aa53e242d341f892378d890b4d9f0152687e386e1bb1e6a444337059cbf6069141a0b638de6a47a89f4b8bcdc52ae2fc72766b9d4d6f81cb226ede2367437e6869b6b2a732696ec2df15494cfaa2711a44ae0dca3e3d4f0f5cc265ebed28377)
(br 193
(br 97
(pk 0 0 0x0)
(br 227
(pk 5 11 0x13a5491385823860b710dccd2cd675fdbf0665)
(br 235
(pk 5 10 0x9530b5bd6d513b1c165d7115ee2929ecc63a505e6a91e5bf83)
(pk 7 16 0xdc2dd4d9aa45344d3d2f11d5bd28b76f1f9bb3afe24e8fb7b9a4d4f972a3ec2160dbe37f7466bbd8ce68dc16954e3aaa5901b34cafb7f6379d2ea42bd66aa42cc633529e0032a0d14a7b3434d48833731959db599c8a76facd77845fcc8178f6a01f6bbb54251f001274dc3289c40515589cb2a427560a74fe20dc9f8bb332f0f))))
(br 163
(br 182
(pk 7 16 0x7313baaa8686e4e1b9b5562457be8dcfc372755332bba86a2728f86697ae7a11ab2de3693aaa286d579733410fdbf07c5ab691ab47336bd3ce6fa4efff617bfa5dbf13a79e8372bf966f4f9ad662608ccd2f5d4d3cef3a0ef9cb998da08330597f4b8f53b351196e5355ce98e16418919d54711a2d70a3aa99a7cd689905fd3e6becbd)
(br 178
(pk 6 14 0xb3f5d1d6e99a79a6a111193e7c2327c6f1e6a9864952de11db1cb4f9f84735adf13075f64f99a88bd72c934d0e95c51586a915dbd985f3)
(br 184
(pk 6 12 0x3315e33cea493bfb7b4d8a09b7efb2742f309f9a9e267416a429686de3358349b90dbd8dcb7c7b5)
(br 188
(pk 6 9 0x24959d925990ced2436b0959de38de6837520b2b665a834cc1657068da778e379bccae571b95c52dcb9f469df391)
(pk 7 12 0xaf13cd3c1d704ee188276db5d041575cee1b3b0882db4f43730d268661a6f1bbfa286a9c494e3d51573b7dc726b786c771ade660d538e1b9bcdecc3737b3e5bff6e9f9858cc9a6e2dc921b8e6f6a4ec91b533638aeccac2f9fd9f66f5a8db08769fbc6f1c6e1693)))))
(pk 6 12 0xde9661eb5321ca166f582c29656b2aaf21ee5900472e9621e43cd795be9e55e2d07c12fd8a4f46e21d9b95d33c22dd71f91361ed64b2235ab5c32fcba8a57f11b3fdf))))))))))))))))))))
(vacT 197)))))
(vacT 141))
(vacT 131))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, false), (130, true), (131, true), (141, true), (181, false), (175, false), (189, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(brp 181
(vacF 181)
(brp 175
(vacF 175)
(brp 189
(up (br 201
(br 178
(br 203
(pk 6 12 0xbca5f98853c2b79b08853cd6b26d63e54d71472515a1906d7e51f66e211b512f4d7342fb25218eb4fc2174b8d829b2176b02f5)
(br 192
(pk 6 17 0xf976ec9ba2ba830f25735bea6b71a9e7ed6c6971f58cff098d58cd83f06c763fb794ad)
(br 193
(pk 5 10 0x149c8d8658eea363ce33b01cadafb47527d634c2e97)
(br 187
(pk 5 12 0x66dcad1fb0a4832c71a92c9b5856a96c92b1e9a49495a93adbce6d13fd45)
(pk 7 17 0x5fd92f4dcc47e573681b2e7ce350634baec6a47e2540d258d4ddbd8c632f3d78d36a5cee78a66e9e972b7e80df47ed632122afccc45e0f4b8a1f8742719635069e2164df7a8c04d698831f80d4d8d51649e066d7d06d07152f84279f4f2b5d793e6dc7ec9b1a93c426d3607530ba93eb5ef529602e66d2e18e3279b5f5152f8479)))))
(br 143
(pk 5 11 0x9e057a9d4c8fb37175931f990be7b6e728b5c0a17)
(br 203
(pk 6 15 0x1b89aae0c10d79e0554c18d904bd32c63b3917ad6d0f4b8b95a0558d4c52e9e720db203fb02b745cad6dc06976fb58d829cc0dbfa1ebb5cc928ad5d3763d90dc15be0ed7e5)
(br 135
(pk 5 11 0x1fc91c2d2d1a46ae8dda588719ce975e751bbaf469ca28b95a97)
(br 187
(pk 7 17 0x2999cb51afe0fff73765cc64c6d79737d33c49290f16bfd2053b400549fb1aa7259310dec6f014b3b33e039ee6ad00e056716d25689a9d5f0e3b7c56b1ab7c0164ab83058e9fd3d8e56cd37)
(br 190
(br 176
(pk 4 7 0x375649ce53c5d31a5be171e55f)
(pk 7 19 0x1ccd9d1c7e629c2e2f4ab1a9c8f97f48a4c48b43a0b4ab1a9ca99edf0672f4c46d3d3be8054f74673b498d0e235dbf8da78773ad68ef3a7631e4084d81af26dc91c2f9aeca28fc0a6117a35239040ba38794b22a09348a7d4c2fb2a47f0f3e870cd53418399f65147e050445c549a4eaf9cbedd0db6c368ac6dec756a3c9901d39caba5))
(br 199
(pk 7 16 0x6b1884f396bfca56bd51a2129326068a57493b677368f742bc3dc8fd4ba887082a21369c5da4e52edf398bdbeaf9ca2814d94b7d8fa8a6aeea369f0e381fbea2dd7f4e9e729702aba51fd4cc4193928858e92c61703a7bb3193c680eb41bbea6429a89da29b29e17505a765)
(br 196
(pk 5 11 0x1b13c6d5a97228c8fe6884361c2e05d8de70f75380e97194f1bbb95)
(br 184
(pk 7 17 0xd6e8edf6c9886e0746ea69ff917993350ec4d7ce44b6d1d16d23a7c6e75088dd8d44f983719061b83f33b4b2216fa9635393601d2c6a6153a39c86e9a2139e60bb7fedd0fe0c435d2e7292527e8b3c0706a52e769e92df1b051d7a71ba50746d144272271b05574f5297c7)
(br 193
(pk 6 11 0x12f3c2a2939154f4b836f8a4d6a841a5d2cbb13d398bea5dbe761c079f277d179cb476fdd0541c65d58ec6569b)
(br 163
(br 105
(pk 6 14 0x15a57565d474abd3260f5f1b83764cad9a196dd6b8f85c6e3f38fb2e50da1cad4b8a69c6e56822e08d8debcfec8cb6d94b92e530f9f0dcadc6a2634b9f68e4d1074b4e0bb1a9b9c83dd)
(br 173
(pk 2 2 0xd931)
(br 180
(pk 7 14 0xd2f0135a9ea5887ccf6cd75153270b9b2ae9f34bc6cfe4968e76db368bc43ae4ece7c99322d8e5432bcf9dec8ad3734d99f5f0fc9d453e5d41d5cbc9f2b9dd7f644c9e4f4ffcdd)
(pk 7 14 0x17a44c5d7877a95ceaed4ceaa5ff0a71fd4a8a49d8be1ec93c10b9b861579111b1aa71d8b8744e569d8d9178fd853e6a170ef538256858686e217a8541c4e99d384e761dae0ea89b86e16dea9a5c6d13836d721bb371d79b95b444e36d39b1263531df19da5b65a3b0bfc5))))
(pk 6 13 0xe55a0739c6fea417a9e21d9526c360ea6170e612d87e9af4fa7a9873fba8a3b11b4797))))))))))))
(br 203
(br 191
(pk 7 14 0x37a1fcf01739578fee3f751e42d23d9acd01fd5b221c21ba98b5be1557c5d9f0a847e6620c9e64c1ba7dd7f4b81e627e10bfec85472372ea7d57fef2a030ef5b2ee3f957f8789d1f8dce52aaac621479b)
(br 193
(br 195
(pk 6 14 0x13c4b20f98abed2c5ecf09928deb1a3c6e3aac1cb4b751772c19726e394bab2b679b3ac2f4ad87d5331b)
(br 178
(pk 7 19 0x524ba91c91a87592fbed91f4ad6fa7d1f8d2a92a21f8cab0ba5ef2528d3b75512ec90ba5ea592e6b46b4fc6e783f9a528f6fa5c9eeeafb96966fa3eee3c239490bb7fec1735c6b0bab646d4988f936b67a5c7933)
(pk 7 18 0xdf6325191b8fd481948fcd68d6ee59e0c41a3dbeba9f79153aa3d488d4c84c7e6b40dde5490f8313c1a927af22e645306bca98947dd0a97c5df28fc2e4ec3c1fe9cfabe9e8953e56f85ed41b43d3e7ce40d5a319704f27423aedab0bb76dab1b8f3952976f8f2660327256f971a5645d52574fe4ad2c6ec2ea3a6325491bbacd11ea7ba8575b2ea3ceb)))
(br 187
(br 192
(pk 7 15 0x2e95a39aa8f6b13dddc9dc6d3e3d546cb96fa3cb558391bfeac1f98e7e8fc1fad55ab8c83ca864e4dbb58fc39ef5649f51eec19fe2d2b5355610657126a6b54795b7e7c0672fb5719bad643d5d85f6b54f3b516bed3337)
(br 200
(pk 6 13 0x2d53c5a5abb1b1fdbdab3b46a9320e4a4abe879721963ed3193db76b319cb592e6aa55a16b3)
(br 143
(pk 3 5 0xb456d5ae8f7f)
(br 184
(pk 7 17 0x1b37034581dba15070f2d6656a56f38edba9e4a370586c169eab22af856a64abf4f233015aadcba15254f5a8dcf447ff2947dd4f508f35c079df0373ba0f442d737d2f2b507a464d6adf1e5d85a15eed55345d2fed69e4a0e7e6fad5ddacaea79a7949fc9)
(br 180
(pk 7 17 0x5e6ad28f13ee17654a781ff3b2b47f6b56a7839b8bc835441c0e98d018b5fc63535107aa574e965715aad9c03504a47183d28f6b7d4913cad9f57c461e55f71cc7e52569f6b3e54bba1e41d1e6c068dd454cadfe92deced1a7f36db1683a52d4db9d8daab5e35)
(pk 7 15 0x1d49581d495f7039b03f303a3c791dfe8dec6eac7a9bab54f00f2bc86b4d5076b390e56bfd593e1e46c1f7c9f6b03ed8e55fb4ff3d496ec8168bd5e696fd57d1b95fd94a7da59bf74914ffe1e41cfc2d52fe0b6be749f3d87e1e5f69f8c8f6b07ee16bfa3d3d5c9))))))
(br 199
(br 85
(pk 5 15 0xdeea9580ddcaced36641283cf87d0493b340be0e170eb504af2d1cae9baaf9c9ad9ea1)
(br 127
(pk 6 14 0x1e739bcf71914f73f7d4b862a4e7bba88fab1cfd8097c145bb4e584720e3f62fed6abeba23f2a3263f1b21)
(br 123
(pk 3 4 0x7568ec6a3f)
(br 205
(pk 5 8 0x62eeba034ba9aa0e7d10a51be21533e6c0f)
(br 139
(pk 5 8 0x25193903ebc92dbbc79dcae4b6ee6494a5ddd3547d59f07)
(pk 7 18 0x8541232fa259f39129c9164b615b0f96b16a7bb5c795fc3752e25b5d6356f8319d8435aa584d3fbdbfc7beb7ce4ea97b823c0fba9f09ef6078d75eeec0c3aa345d45255fbb0b19501e36ffcc6a071a776277c3f635e5d7d0779c6407ef81c0f391c996fbec6befb818df4aabf71081e10edfbef887ad5))))))
(br 163
(pk 7 16 0x4efccf57ccdcc6c2755f9e6657ca58a5c4e7c334eaf2369725b6fe350a8ef46fb98ef5f21f412661b73d1d494823ff22d3f9e737caf29edfc6a15ba29ba46a0e5b0a8bd2e593aaf74d6cf17933baafe8efe971989454150de1a7d7ce0bb43708f3ba191ba995b173e13d9)
(br 139
(br 184
(pk 5 13 0x8f9e32b50ab7caae62125ff7732357cb74daea60159fdf427ba7e355107)
(pk 7 17 0x2aafad4552b6924dfe788410ab8f279753db7c6a7dc6838ad1f928d942678be319d8de93f23f7eaf513d8d54d228fa4ec42721dcf0d5107196913bb65173ca4ad63547898828ba963f560cb43ae773d8d42a560ff66448e4a916dced79193aad53e6d1fbee246350ab7dcdb76b63f0fdbe209d973f647b98fea83cd))
(br 127
(pk 7 18 0x15fab1a97756851d16377f6354d323eab5c8868a3e659888d1664ea51d5f3963536862eeadd6c64d096b66b47d3bd35e6197527e0fcace55a8faf83a97521c56839f32ea766a89f42523bb4adab4310e2ea4488855aac849c872ad87d5fb155ad929cbfcba3c9762afbb82e72fe97490f2a1fdd0fcad490747b3)
(pk 6 13 0x15bec0fb5c3c7defa96b1841ea4bdee613b0743c9f54d0b5b6eddcaf96177aafb5afd3307dd532c5fe87))))))))
(br 199
(br 191
(br 159
(pk 3 4 0x76cff361)
(br 85
(pk 5 13 0xbd42739f2358a0c429e109b07ec2320c429f5444c122f7fee55df11a83e9d)
(br 196
(pk 5 12 0x1cd30e465bfdc42368f4f0bd57f05cc7551976fa62c6a929e217f95)
(pk 7 19 0x2d6e8ca7a3c42478845d8d4c637539ee9e213301e2187e122a3d8c426c535706cbcc4c86c1edf398a0c37fbbe58d5f6e819c8dff907cafdc722ee6ce5320a26a76570d6fc69bf84df214f7f0fed6c54f372a4f1c81e950bbe5b6c6adecb7196ff76bd10915be21c236075473771b8a217d7f4f3f))))
(br 197
(br 143
(pk 3 5 0x345baa14f)
(br 177
(pk 5 9 0x68ea5f23774469d95f6ea4ab608bcb5ecf26c5e5ad15ab9789cae55afff7)
(br 171
(pk 6 18 0x155be562bdec5e55096c24eb56b53d51a0afb76bd9e4df70676bdda8b6b6faa97c5ba22832dcecc753ded1a573bedc273d4916f6ad7d79912cd5be1cc4274f87faa1)
(pk 7 19 0x104831080d7db08da5c1b6e9e6b338bee617d3d3fffb94c1a1c3edc999c1f7d4ffe0e366dd427368ea18a07e54e347774f5083887f9da5cc86125b73baf28d8c2ea37741fbd29745c70e546a7ae8ac5e8d07ee766dc4ed633d421c2c704145cf88f98bc426d28dfee067707109b15ddf7c67a9d5ac650f7dcd0c77dad4914853f0d5))))
(br 187
(br 123
(pk 4 8 0x74cc56aeb5a693fd74b5335d8f)
(br 117
(pk 4 9 0x14a2b7c4c0d1a8f7d4f)
(br 163
(pk 5 14 0x1392a9e73e0e24a93b9f6f6079c83894e6bebace52ff851adf)
(br 178
(pk 6 16 0x7d8e4e7d0481e2fb47bb4a3d0901da51efa725be3075731bb5091ba3dc39efaf53472375f24aba1232df8d15c8ad65be33683a6bee1)
(br 101
(pk 6 14 0xe4f9a6669c5332f935beab6db5a86cbba1272ff73729ebaac2527560ea299b94f5dae767d079096b338f)
(br 105
(pk 6 19 0x17445a881f741cb71936fe7f6381e0e4a77137d395d4e0488e92bb99274d9f1bfe07bce8796ec73909527fbcece84ab)
(pk 7 17 0x256bfea4e522a3e791872b73d03c3f5aa796a63f9526776c48a4f5453dad29ca71b23cbf37cf44e94ed9b3e270e36444b1f6539281e204f4d5b2660e07b3d28a15a9ab256c474be9c8381fddf26cbe4e5f4451e45b644f1e52f947d711e9f199e146dd)))))))
(br 123
(pk 6 16 0x9f3f6f83530e57c886af7b0161ece479daab6c573681e76a695393496677f1d338d3122d442e372bb7d1c19c81e022326bce56f836202aeb58a9542a0e43d509)
(br 171
(pk 7 16 0x1db90739315b7b6146cd27ee6102345c4f52ba1a54da3554bc07aadcd6d99e1b82ed458ec6dad1a4eaa6ba6394b04dd06dc99c8e3f3ece0192a24dbb974ea5fa39ad392ba9c699e6a5f9c5157b81d69b7776e1cf72f6b5a89d5d570a36ec78cf20e8beadb05ee4e54ffd)
(br 177
(br 103
(pk 7 15 0x17a11fa6a724e4281223ec981472a7473b7b88b4d564f76912178bee36c635b7db1ab55705db4f7b2a89d54cbd665c2394d522290bbab95129c4e36a32afb6b493cefb3902aabb1dd38d)
(pk 7 21 0x13d7c0530a4a70a856edff3e73dc36cad8ad8d849d1adb73dd4b5a9f7cabe23e2109d16dadff3c1bdc4877b88b89d7a2156cce4fb7b2b621db1285c6de98a5a7fe433f702b6d6a21083ddb6217cc6a72f3302f25ee24958e92be82884ce12029994becf10c6a698daccf0d502faea22b97bb5c817b9b))
(br 143
(pk 5 10 0x3227ff4b81a8895e71ce9030bea48e03eafe45cf8d2bf8539d50961514bd5)
(br 185
(pk 7 16 0x1fce41c2522d3ff07551b7d075a0ef97d07ebf3c1d9b7154fa5141dbe3e8b928ed3abb38ac6d3d16c627beab720f46cce774a8bea719070db57a9f6364f1458e1eabb2fa8a9e34fae5b7d8f0dd25d49cb1)
(br 183
(pk 7 19 0x125a5c0d8c2ecd462265376b1c346bceeadb4e1b4b99d1aea64ed44b6dd41753066f6ea07752e227be31be6273b75396d8143a9549bdb0b6dd58d2ea71ca51a064a4ec737c0f08dd5)
(br 103
(br 105
(pk 5 9 0x2a9d93a4e726393151d939295d4e6aa84418ebddc8d1fbfd)
(br 163
(pk 4 7 0x6fb47178fc051534731f8a6fe1)
(br 178
(pk 6 11 0x7d529a0e0e3d9a40a6f8c11f85fa4bd362b828e22c72bfbbe9ea7a8370dda7d658e46c229a1a331a528d6f9f68d1cabf5cdad67d3dea9b2c2587b296f9f6b9ea6e1)
(pk 7 17 0x154f8b4e723669178a62fb95727e92f514272b0ea276454dbe9e74f396f8d636e43adf56d5fc208d5845846d4ef605ec3c821535b6dca76f9dc68e5a2e7d258d5f12bddf5adc85c1fb5d24ead53f515cea1746a7a515f42ca613cfd124ef56146d29445b1f70bbeb599))))
(br 127
(pk 7 17 0x1791eb199c56778e5b9c16145a555310adfdaf15815fd1670aaa76edabd39402a49db6c1ef0516c2adc246356db660bb5596b4d1cbf76b1a2d27648b2fdda55e84dc123173e909eae3edb3b99dd53aa892ccfddf5d6546cbc57634965ef9315af22f0bcda9a0a8a012c4551851757a0a72852dc12f6c9b3b75f7297)
(br 87
(pk 7 13 0x3aa346dfcc4314594964e99c7705c700aad8e9405ab4a5c138cbb71fa745edfea11696f8f9933b49cbd521529aa0e98a5432aaeb144f9832929fe8b1220ebad749530fd387e36a9a503f541bbf3d9104f51795b6dbe40b5f)
(br 139
(pk 4 10 0x10ff8555b1ad45ab2232997adf0af77363)
(br 163
(pk 5 10 0x399ad03e2288e3f35bf2053f8c11fd7dbe7284508ff205ea03e05eb5f732f)
(br 97
(br 142
(pk 5 8 0x5f8cecb9414672b6db7572552474351726b77c4d35a8a12df5ca9ed)
(pk 7 20 0x15448bd214636f8f545162a63d43adb7d1341d6d88cf5ce1b828b31424bdc82dad49fc2f59cc46d224db905b61d7294640e4cf523a199ff9ca5e5f460b6c2361ed7508022f66a4b4699dd4bdca706d425f4a6c6191e4d16d4df60d512b707e97b91809be8f67284fe82f6fb96b531a4a0a08cc45f2bee62317afa5ee66d5))
(pk 3 6 0x2a8ad57ab08455f))))))))))))))))
(br 197
(br 187
(pk 7 15 0x9d5839185b83f7079de92bb31b06c344f8d240c6d7d34b5d09be8d2d38daa43b47ee2b40c6c63371b7764db7e6731184c1d7407a4b551b69eb3599a984803dfd3d236a9f735610fe3ed2f9a12675c77ae879d95bea2be41cd2c1ccf9a7036b6701fb819b7456bdf)
(br 163
(pk 7 19 0x87b8292d23b851ea18574725b24f28b3ccb65ea42744c56fb1284c4fe9f1496cc9a99f0bdfdbe260399b5b1dea7af2156dc6fbac51bf1735f9537436a6a25f6073317a56898552e4fae8390f5681c6cbd4bb262993dd1b2b4b94d2a43c82973348e9e262f3)
(pk 7 20 0x2fa96bbdca965765a2f988d76efe912b5adf736eebc1c2bb26d1c5eeddff98b5224ead54c3ca9e5dbbaf8a214e084b707b7c56c3cb542522df15fb11ed6d0f36ed2d220e5bf713f34510a9951d7f736e369ada1e07cd06de61ea887ab4a9da9331b35b4f95aa41fb81c426b49d336dd144258cbcf)))
(br 195
(br 187
(pk 7 19 0x148146e9157d5862afe3a864b1b465fc760df757d15593b2df1c369464541dd84cb1d5636e494564a6463393738e31b9379e19328728a6d4978d240fd6fa497329b7f6472be5dd1e15f21e6dc6c77d733c640faa00adf7cda8ca9be90b12aa374f67ca3d3df71cfe07f69280fa6541d6dbe524515640feea13fa7ad6be57fe4e56b6733)
(br 178
(pk 7 18 0x1998e4a761710b4734b632e2f57e292d8e2ca591ca131585ebe5ba1ee7b86d3269707f644985cfcfa7d3f255692e634bb95729989ed6671edf2bea616b331473b6fa5c748f04c1dc6e526343a89bed245d2a6676ee729491454788f1343dda1ae5d36381d8d332b27b599a9c79d9b94d8cac955a0a0adaf3c0adf53179d4b702a1e21369b)
(br 191
(pk 2 2 0x534f)
(br 184
(pk 6 16 0x1dc7a5cf976ab9915e5f1c6f3c9700136aea2e5bab1b526217d7c14057f771781ea6df523aff3b212f84276a63bc7cf1f86c14572e2ad666a1)
(br 185
(pk 5 15 0x17a3c296af92bb7329da29935e43a56988dcf6b)
(br 123
(pk 0 0 0x0)
(br 135
(pk 4 9 0x23434b22bd2dd22d97763)
(br 143
(pk 0 0 0x0)
(br 202
(pk 4 6 0x1d9ea54d2e0b95d4c3c0ffb)
(br 196
(pk 7 17 0x17ab5168fd154a5c1708d2c85d3d95a0fcf6fa5c14175353f6e6ec15b91952ed846c7f0af6965595b3d2e2a7f6d95a365e0b81eafbec15a1d561a88f8ad8d142bdd7e7c786e8f4bfd)
(br 207
(pk 6 13 0x2be33c98f975a9645bdd1e56cf15adf52ac85fec7220a56f8bcee3952ca3dfe78ce159198c96fb1934b9eec6c15f43f97)
(pk 7 18 0xee07ad4ec0ec6bdb852dc9d1b5cf74beb664d14394beb6f991e78fc1b48ab2175acffb1dcad7686fa4bee8a9e72daa5dd81312c8af5239dd7c47e7ab1b8f08f76fb17b3d4d484d884bab638de7bed4c6d284b2af8bcffa4f5a80493dd97c142f57c453ba2c8d79e14996381e6d14afec279cad2d2eec14ae97fb0f))))))))))))
(br 191
(br 184
(pk 7 20 0x66ed369ff82411b0cdda218a62fa0f018bb7cea2d7f2473fcf31aea236766e570ba79ce38bcaaf6cd41aa59da79880c07ccee28842efac237547c833b1b06d120c7eb5e61deb17f7da6097e418844a7efa9e511b208842efb0c0691c2e073f317de69c67611decb8aef9754e39554d2d25b7c1cda79cbff724eb)
(br 97
(pk 6 11 0x6968f195363363f31a9ab4f38dd4c38072d7cbaa79fa3ce45c05e136cad079e364f03dad4dbf1e1f8bd5)
(br 202
(br 139
(pk 4 6 0x1d79bf95a47d50cb151e4110a7)
(br 223
(pk 6 17 0xe42e3f95a5ee6620c4213e28dc0f060e624531e653fafe569f823e660d03c1be8853a0b4433c5ebebfe6a10a56830195a079f885db589a666e0e5683711d7634e655389)
(pk 7 12 0x540f52f545f17e48d47ccfabffcad218fc1f02a6961a2eaefe767a56f31fc5d5cc55f39018c15e47e210bd500df4fd128f4e56cf347178dce53d91a93d343717490fc0da5f561aa34b27bc223567737d3f01ea7129c9ed94a6df07d60bab81d3a0dd)))
(br 178
(pk 7 17 0x3e86e3610a1e3f2b6b85e793ea58af1e216fa9b9b7a06d4d371b54b3b499e0c6563b185e283689e7edf2d06c6278bda38231419cb1dd09a36c51b9883e65681e8f1b018bf523c1f10be8db9ecfc17842d97)
(br 163
(br 155
(pk 2 3 0x2bdd31)
(br 105
(pk 6 15 0x431d76992703b5d4e2628fc38f8546e2b2db472b4271968f146dfdad2473b1ee9668e238fcae92a64e0aab46709e58b227489d9e86e172b54e2e7f6468edb363727da38dfadd31)
(pk 7 16 0xfc6dafa8545250f675314e2465383f27eb97abe1c11b524fcbdadabe6e56854ae3f8aa3fc6bd6960e8fc5e3bd6c9b85ecec3f29d1b69e367e6611cd6867f81f8ef52596f3d42d1c0f0f97969608647f3c2a0784fb5b11d57ad968ec22f4efcdd)))
(pk 5 10 0x54c2d2c2e6705fa9f4b51f3c07e69e5696a56b35489922a3cca76a712213697))))))
(br 187
(br 105
(br 179
(pk 6 19 0x666709934ce7c4d33cff70302bdec8672699c6e57b30f25b1fb5aa96e0af79f0dd551a5fa8b313f0f25b51531f836dc55d9771fd222f64b71f952fb9b7d)
(br 97
(pk 6 15 0x6e6da48ed63b6e6cfb4b056929674ed67f03d74e5aca4d72273f6ac3ea7ed96452eda6a352c2621edcb743ae9a96efa5207a8938701c1f35adb67db6dcd5)
(br 104
(pk 5 11 0xd81e4a82c6e07a9660e1ba184c20d7492545cf839969c4a251bae8b4963ab6b)
(br 202
(pk 5 12 0x391da65a639ae09e37d2d36e4d0883c5763ab4bf85f7f071b549b)
(br 192
(pk 6 15 0x6da19cbb5f78d164fab034957330998cadfcba7d83fb512071d01fb66ced0e9ada4ccd8efb3fb937)
(pk 7 15 0x19d2079541ed447a0e573b45c703e336be94dadaf4a70ccb4593eac0c9f69606c98da0e6b27030713fe32bf95b1c6653572d5ab932a9db647eb5018fdfc3898323a6515d25932b72655fb748799bed8edb9b9b2ed2995abb4b6db263695c6f4ad52c9e91b6e839b))))))
(br 171
(pk 6 13 0x6c3f36e07752c99a3cd1e931456b14c914d5c477593391da3774e41e4b124895617f4f58feeb6da59ccd296d83b5b3f71ae9fd)
(br 117
(pk 7 12 0x4e9ea4470df7d0f0e53c0c3ef97d521d8094df28f7d13be5be0e6e11d613958fc14e5bed2c04dbc9b6cb50f6b4e1c2b53c7e0ad2dbe720e6fdc1b534e699d818e7baba7bea98d)
(br 99
(br 179
(pk 6 10 0x1f22d53c14e7b9bda9eb2349abf0999c6b5a804c339ee9fb2ae3019f6b33576f709a8ff)
(br 177
(pk 6 11 0x577636f8546c49e5dc3e05f0ff6b6df21bdaef856e8fe370b46e1a265feb06ebaae1f7cbb9dcf)
(br 172
(pk 5 11 0x2d42348ec293196278fe699fe6246b439bdadb25512ebfa846c6bd97ded6db9)
(br 176
(pk 5 8 0x184cb3e6bb58dd590bee3ed6fa7ded6da7b9)
(pk 7 18 0x7f182e47e1b996d2cce37be15ec8a95c5afa053bb56b1875926eeba9e30beaeb94faafb1b01a6ddbd617da78391d4889b0b7b564f36551fad46c14dc07df5fc2ae472930b3fbbc978c1529cd6d82c6148eb7d5d4fc6ed510158cacdf766eca0577c4f7f6b1b8ebe55abad6547f6b9afaa6573586a151d76b1c4929224a27c469351d08c27f2afb6d599)))))
(br 97
(br 178
(pk 6 17 0x28187793c7740af3a88bae0b4bc6029eb93a765f580a3c9fdf2992a1e5bb1d249f581d6b3552dca2fa1e0a72ad29b6d454a487)
(br 179
(pk 6 11 0x4888d0eb814e47f029ca1230f0aff9f6b4e5b8dcac287829cab15811ff8fdacb72b9f39a67f4f13)
(br 162
(pk 6 11 0x9aed2dce426274f7684bfce6444361768a8bf34b54faf9ca37d593905db3e107f8476fa1fa58466f8dc34f15e176dd)
(br 174
(pk 4 8 0x1c89161c6acce92254e3fb0053d9ca7cd)
(br 176
(pk 6 10 0x1ad5b7ce4d74c8cb539af96e2b1b5153611f2db236b4fc376cd1f6a692a5453a55bf59)
(br 180
(pk 5 10 0x4784f48059f8fa6272b02b4b0ab5c489c6db2afdd27a52987)
(pk 7 18 0x2e8927bb2addabcb93e5b6ed43072aeecb9075224d4fd8720e13524636c2ba86eda609a9356f391a4733c91261c9cafb0ddabaa559a29cb56b24cc05adc1169fd869ab5139636f8dc78acc272ed4e3fb5b0a7396f8da797a272b6b2bd2dc3a162eab159c9f2a2a6240edd397f6fc7d3135bdab48b7e4ca9753dac1cb739248ea5)))))))
(br 101
(br 162
(pk 5 13 0x6637251917ffbe7647eb5013509969c0dcbd956a3cf9479cdd)
(pk 7 16 0xdba1e1301cce895ac707515f256d301c369c0e995b1feca676f9639995b12533b332b4c8ad4f448c9c982ec84e6e087b9439416e87c2a0cad4f337ca29f84691cadf57554228dd6517c86f1e8a2d611b7fb53ec7eb5065a707fe9efaaa113edf49cdd5b0565fda8fce415f4cf27226d6ad0d9d60ebae439fefaad63ed91afec745f947e3))
(br 103
(br 177
(pk 6 13 0xac6aea6a4cc5a1b99f7cdf5aa2fc81d6b3bd326e9a81437cdbc9e66875d3502c9a99e8e5ab7c1d556fb1e8ea55c1f33c28d1c9b)
(pk 7 18 0x3278d3ad510715ecce382edf939f497b223116ed9f19aab097a23309425a0446e67dca0d60485549857906a6733d9062ad2b5308dd31b94e30e02b915c8ccb45a1aa80e6e431156db657431bed028bfbe1f06fbed1c460539fad68a2aab2c60fead2fa6687b7bc215d8e9ab1a2737f9))
(pk 6 12 0x5703244ed1e3d3686d7266b2b03fe0187c0a8f6b7f8d35a981ad41ccc0eb532ccc3e03d1ca6d6671e6e06f6b3e0e06a266ce0ab584d6a6609d28a8ff9))))))))
(br 103
(br 183
(br 97
(pk 6 14 0xe0a1995f6e6d6c17616f26638636db3af321b3a705ac74f76b822ea6366e1b6fb912538d83d489e2ea6c243636fcd1b54d5)
(pk 7 23 0x6ce92e91f8ed1b8da9a85c1696d9768621522f50f2731d5406219a92c6d8e783f20b1cec5aa69c0d49c8a87c614e76128cf0d3dda658845c9fa67e73f4196aa2ea67d9bbb587e83d4e92773c0fe410ccb0a9f8b81e36c69cfa369e4317aa4f075f06d390ba9150cb768b42eea9d52c2255fbfa2f7981ba78b82a2fa61b85f18bd0db4b7c3e17fd05))
(br 137
(pk 5 11 0x84fb37614fab2c1d6cddeb084c728bd16bba7d2b6a05)
(br 171
(pk 7 17 0xd480d9fda9987c08549f9987da38197b3e4fc514d4a244266b543e7da3865b82a74b06e2888ddda196ed4322cc51bb474ee4c38fa09b543e29b7036d87ad1cdccc5d695d24e629b78d1a3a485d562f59bcca653fb13ab92978ce76afa2a9269dc3d164a696a42376a2dccbcce9d259fb0847ee22bb9af57c42c29d0f58566de549c826511f8f)
(br 163
(br 105
(pk 6 12 0x1b44eaaf46fa39d4ec5f45aa91695b2459b93cf8642e4e8aea5d69259b2654b0fcbad3768e156e533035552a45b3bfb09c68cb432fc37d1facd)
(br 217
(pk 4 8 0x2b7b22f6bd3ed1c3fc2df)
(br 89
(pk 6 13 0x8e2f6c93a88ad45252ac2d1c9f564cd24dc769e25bea613a54946504959dcf11b5bea365259dcf4f82bdb472f69)
(pk 7 14 0x23d8475825f3c7508a784b23da79190cf44aa6df8b347ed2f99cf896d3cafec8a86d7905c2a92490beca2d8be7b471da2d8bc470da8b656762f0a9cb473d02a8125d6a79f8766eedd9339f6f828170d2cfd239d8445c5432765d6a49f262d1b768ab833ed1f641b9d8445da3916e0a19da9e1f04b64c6e7c36d52f69))))
(pk 7 16 0x573b2701dd9c792ceed9676b61adb7a426c8eb54cb7734a4f88ddd25b6e05052d1277a33ab3dc0ad1d4c78159cb4776360a5a8dc5f3f0f885f23b22e4b61ee06f6696e7e6e8ffb6bdf14cf5149450a62d5d9c8bd2d349f85445598a67a2a68db815426bdb221457cbbb58fc235773f23ddd8446aee7e5f6be5efd5)))))
(br 97
(br 171
(pk 4 7 0x534961f95c9e1e5ea56a27e687)
(br 135
(pk 5 10 0x1f5d5586eea9256fb551a11a9ff0658c9320a4d50edf)
(br 183
(pk 7 16 0x33a71f8ddbe09358636acd3493b36d0fe99d382a78c48656c14134d7d9f6377c9aa3ed93382a7731706f4c3fa7638745dbe0a9e932a02b9d21f8bd0db6e6634ab1d4524dadf1b29b1e6d5)
(pk 7 16 0x16a4e602d9c7731f64e5e058f29b4b3914516ac61562f728f1b0555df0879cbfce44b215d90996f3c7e13afeb535a3388d8d87354d4e8f09a9ceed6993ca49e7f1ce4fa754e8f0e96e4aac14db0da9afa9d69c9582b3c8bf54cf2a63922c46a969f566d2980586ed4f6da2dcd3cd3ec7f54729f7f45c96432fdcd3ece39925ead))))
(br 183
(br 105
(pk 6 12 0x751b46e9705d4d2edba91b77f16baa9272b67ccb60b44ea636b2d8aa5c9a3b677f279f26a2c47d92984e3699c18ab19b7d)
(pk 7 17 0x9d481be9f411b56b0501a97cd08296674d39639e9750836a4b9e1309cce92c6d9ea2a7b2620ef5258bfc832f2352e0b8dd8c5f3d42ca0180c15880a5ef97f7d9513d1a9503621b94d2b1a6d4d27be40f0bed51889a2f3c150553c3ea264cc42605cbadd90d48b660be4180af97d0b886ad7c862b69a89b))
(br 171
(pk 5 11 0x5a9d99314ddb149d87cff30e5514b242a51e5217f33a8be283)
(br 177
(pk 5 15 0x56a1af80089bf9d82854cd5a8adf12c81454e426569b6b)
(br 179
(pk 7 15 0xd6b17f6025d6a5db22f3315c5f4bf30fc0a6b49f4bf352c418d8395b29f3339afa5935e0615f87a7097ae42c7541dcb28b6187bb7315610996cc0fe4d90d828180cac273355ae42c7f25ea678afa9d91f8af3ea7cc36f0f7d396303533c0bf67f8ae873fcd3d49b15)
(br 207
(br 176
(pk 4 6 0x45d58ced49cc0a9eaf9b)
(br 155
(pk 0 0 0x0)
(br 182
(pk 6 16 0xc95ba80a8a2d7f50c96757cb39f2d9169ccd149f9b7b33e16b34b8cc722deaa65e199b4ec8ae0a1a99fe617884cc0a3b573f25d3cf6b1d5449db60506a52ca99b)
(br 184
(pk 6 12 0x1f3b2ea9ce47267a13109ebe620a0ba1ea6ea5672977fe6014e5fc192e91d6a3f10a73b9ed60ca25d419b)
(pk 7 20 0x2591c98885fe5d5f7da91fd263f815dba2d5a349333eaa4562d61751d7f998145b34c54d4a34346cc966705ddaa4147e9bf601ae8e662f8b668670ced9d4c480ae4054510f6724da5fca93110ad945a9293fea648d2b2761753abedb6a547f858220bb3ba8ce9a763bea9ce79836b1129aea0d48e74d12eaa442652c9b)))))
(br 139
(pk 6 11 0x9f861f456cb826132c0aff5f5206fdaa426ae2f2696e955717c587f3512d4420545df)
(br 135
(pk 4 12 0x1395ad5ad8b524e4cb6c65ccd5f)
(br 178
(pk 7 15 0x5276933c5ed9736f9252e76a1e13e6a4187aa2cdcb0ae6d3999aaf656fb399a0df40adf372b8232ee5944ae6d454b9446e7ee593d9286836f92e0a37cde6c680d5af46e1906a7b2624d3a34dec66dcaebd938b4d6d24edb3ce6934da0df5bfd430162fb2e66216fe1)
(br 184
(pk 7 12 0xa40e8ff5b5abb584c65c4fbe46de2a74a5ad3017faf9b3422994d38ddd4e61e972f219d46ec53e0c94d130f8ad6f679836f84bbf8bcf7d316f92edfb515a985c94d6c0e697c27cba9314f0f3b05)
(br 190
(pk 7 19 0x1cff45a99ea28a02be5fc19da512729d878fc0ac43b7646716b4b1b83e196f8f83e26ccbd31e67cbfd082253afe6e0b87494e4ad266a4b088167a84c491c2f5259cc3cc634f957db6a167732f06df)
(br 196
(pk 5 9 0x284c4a49ab5338be5dcb4eaf84e5608b0bf8858f2ccbcf)
(br 202
(br 172
(pk 7 17 0x92d2e5e9894e6a1702e0d2f3c0a2115ca4d1f9edd4e434d94ba2a6c4836b6213941db3f0f334bb982d4837d6b6179b734ce6dcb99beb1a99e2249493536b6a468fa75367bb4160f96213f149993f4b9732601fc9c8854b3bec8e41)
(pk 7 19 0x3317ad6f9b7c16174f01aa3a5ba844ce21e938b15f54b705cccf4b33cd12eaf88ccd45341aed8975ae649e17b99ce4a8ab9934e93d9d2393cc55d44da760fd3c9387ab95d8cf80b43a2f3cfccc6d395157449d90f579f6fcd37224e45f4bd3026a252665e8ce62766e92c5d4d283))
(br 193
(pk 6 17 0x169fa2db47193332da470fc5e45f17539fafa841ad52e124dc22a5867a5d6ac40b8ce262b6c21d6d92ab979642f2afb641cf7639df)
(br 155
(pk 0 0 0x0)
(br 163
(br 200
(pk 7 17 0xc66811bacf4b97a442362675d4c62a47e493152919e2f999b84bfcb152a14a4f508589ed1f9a617f50ab6ed0ae68cb233beaa4cd389e8affd42f4f7f4e0bd0f3f7cbfcdaf9c8c462e5fc163956a63266f4dca2fe3ac556a5390f190fe694c6e4e0ea933251b9f97a5d6ecf3)
(br 105
(pk 6 14 0x66ce64daf422331596c0fa3da5e7c1dc5b9a49b3a1385c95a3b36b656769f26991d89c6d3bce87534bd0d1da2ceaed4e37253fd9)
(pk 7 17 0x6f59d611decf1fa5d3a8a1ada77ab0b5a13e66799808a2f667b47332d7faf80b9db017ca4d4cbd317533b4d089e2e36926fe0179ea6afb01317c9f9bcd49628cf62d6707e3236a4b2b9e4f4f8ef5b24d334f8bf2ffd40b4c8f92733453f0fcc8bcf4a972f39)))
(pk 5 12 0x3641f3921072ff7cb0923bec3cecc5ad9b26b45deb3889fefb5d858cecc53cb8bd5f))))))))))))))))))))))))))
(vacT 189))))
(vacT 141))
(vacT 131))
(vacT 130)))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

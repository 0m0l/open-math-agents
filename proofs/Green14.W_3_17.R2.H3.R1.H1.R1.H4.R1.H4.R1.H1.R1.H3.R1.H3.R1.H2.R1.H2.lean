import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2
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

private def cellTable : Nat := 0x400242000f7000988007940010e0003b00000362d840005e000266b9ad35ed6400072000106a9a9356d440009e00228699a580015c0007cd1b44691a134ed040003a002146799d8001999c66e001ef000fb332cc19a65ccfb2c6c995366ca400100c9b246d19136ac81b663e000df000788006e18c62cc6b15000708004d18861cc4b0c6398580055c00236000af000da302c01825fcc1afd000a28005d97c5ee000b1000b82f2bc4002d4bbaec5e9752faba1845ce000bd000328001ac003e4b7add0010680079c0041e000225a9692d6b416c59cb6acd000b02cab217058e00075000d02c2b016257cb8abd000972baae400286000b7000772b2ac15a55cadaad0009180031c0014e00085000e780070c00408a7a9d000268002094c52ca6a94541492a2a415251ca9a8d000d228aa215450caaa85000d68001dc003a09fa7d0005527a9e400126001944e939800699384dc9da6c501358005fc0029899a644d13180060c001420005d0001e8008712c4ae001c64a9298001c92849c96a4d0004624a9212e48c97a450009d2429013047ca0a3c5c91d8001f4001308da35000c02328c4003248ba2d0009e22a8a400282001ab00045800774003d087a1d000e421a8611042c88a15000c72128411241c89a0d000c58004790440e001b3000368006d9003fe0004b0010c8008b0fc3ee00047000121f27c0fa3dc7e9ed000281ea7a400180799e43f8f1202784001e8779dc408ed8004fc001da001983a8e91d6740ec39c829cd000738005ec003c2001d6388e18006f0e037c719bc390dd8002a40012a0009a368d91b66c4003aa0004500004800148d434e001fe348d180078c000bc6799c340cd80010c003f46599500108192640cc31c6a98d000e218a620d630c6b98500075182600dc2fe001730005f8002b40012c5d975000591725c0bc2dc5e96d000af800618b42cc5a9642f8b11ca5811c2be000690002c15a564003be0004100105800084000f45394c2a0a58000a0a428c549442a8a1156504000f04f93d0005113a4e40022c4d9350006d1324c400272001a30008512a4a400188499242589112e4840023a000cb000e98007ac000a845914230898007b40037c4390c220858006788420c469042388180054c00266001781f87d0fe3e0801ec478f50006480027c003f20006f000240ea3a0761cc3b8e5000480e238400338378dc1e06d80030c00290358d41b0698005bc0026c338cd000d880065c003ea001d9000f880082400006002021785d80085c004402d8b4170590be2c06015e00034158550c22a06214c318a4190518003a05013c3289c1a04d0f2264002ea001af0003f8007f04811e00060118450922204a10e001661084180051c003801f87d0006607a1e0400ee00163000d480066c000e2000180d8358000cc00058198640d0318000c4003941785c0c02d8007302c0ac1b8540e0298003502809c1c84c0e8258002d4002d81184500069042104002b80f83d0006e8002940013a001880681980076c0011e002000581502e0a01804e00089000dd0220801203c0d81c0700d8002e400308058150005d012044002b40380c0300503a0202400c258042b801

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, true)] (rootF 4) :=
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
(vacF 190)
(brp 198
(vacF 198)
(brp 178
(up (br 196
(br 186
(br 117
(pk 6 14 0x2f7d9338a8529a1d6fd1c5f52e62f4fedc16f8acee011de6105922a2ba39cfc7ee94014a96770ce69a7aaa0b0f8ae3)
(pk 7 15 0x28ef47d62f16fed1db254875d62a565259c0dd6156f11237a923c4e560b5c1bf3ac58edfda4bcaac82df3bd23d06a67297d8eeb8fe270d158a9107cc0bc5f54de3b4161f158aa6e30df0d63733d1589e93ec2b0afc48fc93b860bbf8ac09fe47a1bb0f8ad5))
(br 176
(pk 7 14 0x7d534b579b7f80db55e50b1e0adf09fe0709ccc4703afd3e4cc5c9607173f9c53fbe1d87c144d7fbd5e83e2034b07577b03d5c3e969fca0f92a1ab8effabdf61cef5785cfb4fe1)
(br 192
(br 210
(pk 5 10 0x3b139926b0237ab89d92ec05762f57a9ce83e0feb)
(br 110
(pk 7 17 0x2eaff7808de76178587d298e3907021593389829c53e07c1d36a81dea7dcef525d08594188faf31ce414629fb574a4f74ceec574b9288e251c153e598429413a9f3d73bc4c88326d25d4d25c7e6271113c3)
(br 175
(pk 4 8 0x6f2eb7ab91f10d89cdebb47)
(br 115
(pk 6 13 0x4592310d853221ff117cfadf08d1de348c523488bd94d9d70df9d139c5d8213bb1cde272214d5e9c7fdf6f28a1db53e71725d389d8100b1c8a69dc4f483)
(pk 7 12 0x1485e1f3b7f01e1f75ac85e33015bba3bd4f81e9dde3b7f5e510468eb24e059c17dc45b4758f59b79fcef22ac9b4fafba97ff1027dd530f912ea963f8e48fe560ae8ef57e0a293ba38756d7)))))
(br 182
(pk 7 17 0x13efecec0083e6c6130340b7fdcc1f12a617d4960a1e11e2c73d80ae8ec0455746b84bb5c4e0c667f676631cd09bd8f561b07affc44b721d1c9d81151a9dd8d346feb0335874e535bf0f083d3b0cd8f02cacd9ec1c7ddf754afd36b8584beab6b7cac2aba6fef0eb1e316fd56d0d3508b2f9ff)
(br 202
(br 210
(pk 5 11 0xf077f1588e4876f10ea2ff5d8c1a4782ca74f83)
(br 110
(pk 6 10 0x660fc0e8987947330744aa99838f3b6463fea7d2cc13b15f881c4de2c8c79c5094ed100819cabef0b)
(br 195
(pk 6 10 0x4e1a6df37a0b2817ab1d965fdea50089d4838154bdae0128ac67223cb2ccea3dfab378382a935d71feb8be9a966a2c89c05ef3)
(pk 7 14 0x9f3105bf89d44a50542de2eb7c1d537fb327cc4e7bf48a6e955b785eac59a201410385879bf28ce98b3688609658f4fdd2091a4222fb04b216caf41e84ff23c162739de7b3c728de255a0aba7a7b010e11a765029ed95e20e5fa6b841b301d4b3de6cbbbb1c0a6b2e3))))
(br 197
(pk 7 17 0x3d136d03e6cce8aac361e7dc15fc346d7f5562af788bfae9dcfb661be7c56416d7f0f6389acc2d946fcda40ab57a99b845e9228a6478a4311522d4c470e6c4aa54841ced66af6f0b09ced354b3a36056c42adde5865983c3305a1bfa685fa4bcbdb2d733a119f5958ea448d49bc537f2909f1cdf941deb7cc7a10dc329ae57521e0d1763)
(br 158
(pk 6 11 0xd55b5c86cd9ec0cdf367e090c0dc19168e43093053e06dfc2610343f10193fc1611703d855448a5ae7535e2890d9d0b3d9ab72d3d8bef)
(br 154
(pk 4 8 0x12899ec44d5a8a477831c982c7b36315)
(br 157
(pk 7 20 0x72c4d63a2416f850ee0c2adfabf251dc0abf4d5d06df25d5abb794205ae4dd5b7c6091e470b91fb154b01a192a22e8ab78327d14b91444aade918ee820322fdc26f2f8869190445fadf4b94a58960c957f47df0958ebb9b2bbf44b1a95a76f177a3bb1c5f82163ab457793586e0aa6b9ec04aedea418a54b5bc4717110bf054e963de30f)
(br 177
(br 185
(pk 5 11 0x21a5bc42bcc4e65aa33a7d033df30c127034bc21b25773c499a589c2e147a77bf)
(br 210
(pk 6 13 0x435f81a9401036f0d1213142ad4263835282f863eef50e5b79dc4e140eb0b780818540421138562036df0a5574ee3ba54329c2ad47096115bde653d7)
(br 115
(pk 6 15 0xaad8482ae0d1157ccc5f3eb7d286d0c47809dd8443a3b09dc98c5bf54a3ed7a1f4ee950c8e3822416f950a150d80bd37cd6ae878e7726ea2d383)
(pk 7 15 0x467dbf34fa0fb741e6f4165223b8085d1de8de2a442ade9df2448accd117c827703f2cdc7d4fb1e121563bf2d050ee1308286115627c5058eec7ba479066edf2e8340d51a0916f91e22aa2acca47b17a1b860a82c8a661b31c1ed59bf3405bd2844aae845544c56542f08417e39df083019f41a055ff040351546caf416ad7))))
(br 90
(pk 5 11 0xca453eaf43055d19dcdee45fd855ab486ff9187486c6597e73bc5698e669f430b81)
(pk 7 17 0x1be86af208313e156542cc6f6150cd93947343febf39de57b79163f31a1b7b58d318ed5a532619ecd6c74718caa1943665f9cef0598decbf9984e1b648b364a9737a0b287a9b3f67d1ea7c3451de8eb7c8a518e592d0c88325a191a71fc2acee544e1bb30d408ac4cc2422764efe637b8d43b2c950c4396af0844e7343fe0742adf74af57e0d83f1b117))))))))))))
(br 194
(br 176
(pk 6 12 0x1527aeff3902f2fbaeccf6128980dd077d84b7af126aaaebb94864a4dd25d427b2193f501da0befb654baf0992a5839c50caf7dabe1)
(br 154
(pk 5 9 0x395f832ffac1c4c3ed8f51f3df068f60305e15981)
(br 110
(br 184
(pk 5 10 0x7b29656b15af20a1ee99aae5252962b4306aec78a290686fb)
(br 175
(pk 6 11 0x18b484d25c035214e6e7aeb3e8949c48ef862d27175bb15e50212509c1d5f4eca72fb)
(br 174
(pk 6 12 0x5632bb913fdc50581a6700ba3568fea6e4a0b470992e0085307d1cbac9eb26ee7c452f477a03eb3e27fa5578a92ed7efdba80dc9474970a73e646ea270afb)
(br 192
(pk 6 15 0x3f6a5dbe7d07172df27b283aa26570ebc8d6ca27738558fa29cd74d93808fd518744e03970086cf6f4941d7e03a752bdd455f8bc1865c1d5bcd20d9c8360525c76eb27af)
(br 183
(pk 4 9 0x63a4e22b02aa387691583630360eecd)
(br 141
(pk 4 7 0xb3082c515954d1383)
(br 201
(pk 5 9 0xece411f8e3744cc7a25c540690bce73e8ae357)
(pk 7 20 0x154fc4bb235685e2757128a93389e5829ddf1a6d50b20ba41c52a72783d515812a9398f0e83e283135fa599d0362a7c0327d502976657033ed2e2a83256300d8cef572e4f84d420ec6ffb37c6e8c654ee1aea8ac9cc6628113d2100e8ec78a6cef54f4940dd4112f064ce2702d8a3880a683253edd48ceb5d0fa1bba2605b1405531d938eee86d7f483df))))))))
(br 90
(br 175
(pk 6 12 0xc5a55e48b4b40e9aa58e76fe27c29bae6ee0c8aae881414c373e121c592a1ea9f0a61b26134b4de0e52965221bdf1450d91a566cafefb)
(br 174
(pk 6 13 0x18a894fb08effc1192c54b3e1563b2500faab574382ac0cb5262a0bf3670e2b8c94efa8e4ba2b8c966f3e1d83d29cbfbec5183d35e45)
(pk 7 16 0x4b578715715ac9c74dd3b6f9f67f0a60f7b1f6763ed2cef96928ed2c4d6438d74b720c2e9f63bcd3e961cea13074b4fe3d8fc97eeaf9143b833db2ab839be0e265f1cdbe26259f914ae4bd4ad4f9c10fc8f13eedf63b8397f2337d460573ae7707ab4abe685e645a5fc253e86e927b2e338889701bd529fc57ce94b38835795)))
(br 175
(pk 7 14 0x6482c56a8369031ffad2d02ca4c952d53a6a9c57f7040faa27553a6a45258be1dd6711151c1647d3be3b23d926f9f4e238a7dd97c45b4c50a6af55bec9315fcbfd4ae770ceeb388372d378394ea7582c36914a29dc492c90da452723480dabf05b41accc7fb285f48b5efb)
(br 250
(br 145
(pk 6 12 0x3ad45a592019d929f6902033ecd00856397a7fe60a0df629061cf60aeee518efb9ed2bf0dd1)
(br 155
(pk 7 18 0x3d8d2dfc9eda01c2c2ad4f8fdfc9ec677d51110420b3bb1bf8304e6934ed17f7d80d8c4f632a2bca1151a9e6b252c4cceeba03bd3115b9aea7d3406c7ef9dd4dd1ef2078ed91a58ab268efb8c4f64ba84773fac83118a2cdeb0ed229447f06442cfa7d81d4ef8fbc93f8ec4697ecfe96a77fa81)
(br 185
(pk 7 16 0x208301429932674fb823f98aa4775853673d705fb5544453f4b81d493b82f0f0a6a5ce5ed9427839ac064e99a59dcfe7765ab4805344e478a8d69a27ea6d15a929eb7e279e855d40a580d2c3ff84e96e5880e4ce881d4dbf9dc824d720c4cfe26a5d4d8533ebd9d4f6ba96d59d4f6ee3aa66d5bf8a8834e961496775da30eea34131137b4f3)
(pk 6 11 0x1f66b023b0e777f0093f9680e540273d45f7b6acdf139a3b9be773bea01536a3319b857f8c53bf54ddd61211049d51404e47ef69))))
(br 220
(br 141
(pk 3 5 0x5367d59a94d)
(pk 7 15 0x267388e7141a7d92c974e76711da093ca8a6c2355df06855989bf74919f66949749d34960f598380fab4ba77c1a81ef923150b0df3b9f699ab37d9bffc7dca94538fb6283a5fc9402848ac9983735fd2719a0f5c59b94b137f3ec9e0f153d838aaeb0706ae7d3dcda48c7d5130e949dd2ce7141ec9068fe967dcd9fc91a660aa72a073ecd05307bde3))
(pk 7 19 0x1480a25d3413d296d59ed37148f227d948688a78edfc0cb5422ad2cef489dab09f1d35fb3241d49fe8e353ff59fd8a3bbe7f521d75d2e2227294f911111c3b8a1a29206768bfbed2827268323c9693fa25f84a67d9ea9058707afd521275341a0c0d71493ac7574a7d91e77caaf))))))))
(br 202
(br 192
(br 110
(pk 7 15 0x8d2de6f0f4ea29c82c479c86c2fb71124624ba2c8e8e290225ede268d3ac85ea2a506cc54d5937af2024a2ba544d74e5364105a7c8b93168a27066f393ea924b941b653913d78109ec4508fd7965538787ab27b0bc17b96a3d4fab25e457b9c81138d8f68b9e2f7)
(br 184
(pk 4 5 0x1786ceecf0380949b70bd7)
(br 174
(pk 7 13 0x9369f078f54501a4a293c1ec59d03dbd4833b168ace865d40191526c01885eff61d5917903760845e00e9fd4c80f10bd78d7126d5c4f069f29dbc775c36c43d5eac948bf9b3ce75727)
(pk 7 14 0x3b0bd4517b975fc0b06be7a97d49035484e9e821ba16eaf902521b078ce86d349d767c8685e17bca39382ea4b56f96504babde2f713ff091ab7c5421b8ccc2f4f5264b72cf542c52161eb9cc4a523a791cb3e8453a85e8a7385d9360e4a0210785abc0af27205dd5d92d159eb226a55d13ab97b9d5ce1b1783))))
(br 186
(br 195
(pk 5 11 0x16c23cc6b7ab188fc9e46c997bb6b3c6a62f391)
(br 185
(pk 7 13 0x9cb38d725356c54eddfd359eb794b62d72459d6d154c5eefe8217b9922f8bdd53ea22cacf54e8e64ca442c5b57a94b0b7f0d0bdd53222b9dedc8b3c2ccf0d7f7b0bddfc0b3fe9dc1b6e2717)
(br 210
(pk 6 15 0x3793cf62ced59de228be279eb010b2de288a90113942f1704252e4b9c8f2d91e4f6f3b7f2f70942dfd5caef6c9190d6d)
(br 176
(pk 3 4 0x9e4b50db57)
(br 115
(pk 6 14 0x1eb243633f16d847248fae155b7dfd9582b230967894243b92162bff0d2a6cf1a835925f2bb3e925b7b)
(br 188
(pk 5 11 0xb64db59e12b2985bfa0b2464aecf296f6d0113b3d046690b7c09e4db29db7b)
(pk 7 14 0x224d76b73f89e9207efe116d9bd42ff696746ada8e4a529295b9c889ae2db0736d6d584525524d9d53eb194af3a1948aa402c74b6752b3f242c2bbfd0b08acf0b62a9c4ab6cf51cd5925f1493ddb7adc15e50ae8aeb0d9c8d6d8085b452f1478b689d1c97f1d80b68742d2b1)))))))
(br 195
(br 176
(pk 5 15 0xcb9ab9392a689499eff91eb6ca133996ba9f)
(br 184
(pk 6 16 0x1617abb78893d355d6d4bf9c58dec62abd4f6c88e5db79c504617671321c43762bd917fdf2c98afe2e6282ce4c5a2bf8379e0e7166aba975ace5)
(br 182
(pk 6 13 0x1ce005dad9dcf4643fbab2a9873109ed5c7b35e1164d6727b6130cb6302163c6ebaa5ff05d5327)
(br 204
(br 173
(pk 5 9 0x1ea5896ab86e1b291cc56f3593d936720d86e735cc70f59)
(br 179
(pk 6 16 0x2ae10e9acfa97910503c6baa4408555ac889edd846a86f9e79cf68883d5d8a1c44b896b19af3c1dcd6c6107a0bbbff59e245d56c1931a2dfcf5b6f65599f)
(pk 7 17 0x1dc9e58fcf54d2d33638158f0b87133639931c17d773d3315addfbf81e4cdce055d7b35a5b1c0f5b291cf6bca2fe2f1ecd64a8970b2bb49293ddc2c926d7eeeae6b24a6109ab5db3652fc10b7d661d5e0b264f7841d5c943c7b22bbbdfcfe45bc7b57760f2ccdeb)))
(br 174
(pk 6 12 0x3c68ced1142eae33f9ceb76c71d8f2af9980562cb8cafc374fcdc1d4f8c864153f977a6bba0f)
(br 234
(pk 4 13 0x3fabe8a9f073967bb0ee2ada93cb23)
(br 144
(pk 5 8 0x278566a179cc5f39d225de17590f5ce9c4db44e17c5)
(br 214
(br 64
(pk 7 16 0x593bc51bf541cf46494762f9dc944f3f74c55d091b7ce4f60f8aba32f53eeb2d94014d3564fc627c5af3a8f5d510db67833a6f305f09ac4e6f86cb5021ab4d59a76fb29ae8ac613f74bfd748f14f9e8cdd611b5)
(pk 6 12 0x1ecaaf3c65661aada6b3dd89f071902cf19e3a762b25e1a495906a3649b7557254bcb8a1deac327ed8fcccf1192d8cea81d2313eb276c7adbd33d6c6f744e0cdd611b5))
(pk 7 18 0x55254fafc5baa37191cec339e4fda3bd27c3ab6c6e081b0ae0cbf98a4e605d6ed91fc6e99e3b2ea5fd749896c999ebaaeea2f866b77eb31acccc6c33333a733c6e055e5d96aacba3c6ebaa909948c198a38564763ce08772308e325d639e0cbacbcec330dc0846a734e055ede824d28e2f98b94b2ead816fdf33cc739ae0f1c8da5e51db0b146492967996d17)))))))))
(br 176
(pk 6 14 0x11d6f9dfc0e7672198cbfcb579fc9778a70ffcfc7192834ec1f2d5dbcc6de8f173f8ca7d2c9473a3c6afe4db4c554dff1e5)
(br 184
(br 210
(pk 5 9 0x42cf0cdc131a5834c9926f5b235d8cb649b770b11634b5b15873e367e159c57f)
(br 183
(pk 5 10 0x22a4777a3b1b056b6b6a0b7672a76f5bd7)
(br 111
(pk 4 6 0x4b5148b14d5d38e5793b1b)
(br 201
(pk 7 17 0x326ced4adf144f12d0b4cc070f32c4b56e0b0ceb2d5255ea756395bde40ebbabd7e0a7672362cb49673d566cfc5508560d579c566442c727d075780a58b3c53538e11dce4052d7e36039c41b2cc44d5eeb527319c967d57a9c889b3eaf7390e348dbdc6fe5e54efe9a72b36f5bd7)
(pk 7 21 0x57a9ce71abb7825f5b75708ea3a6e30cd9e65fc538cd89686753a5835996b8311465ce97d4fa99abe33b09e19d5e94b539dde49676045a48c6a74b4ccee45c502fc676085bdd6163165bac974ef5fd1)))))
(br 185
(br 188
(pk 6 13 0xee569f73b330bb3cc7579c8c89a6a5b3e84678e82e08a6396eba64f61d679cc4512d66ae56a44c659f42ffa16fe27)
(br 204
(br 144
(pk 0 0 0x0)
(br 182
(pk 4 9 0x1ac967acaa496ee4b65bf5db74d)
(br 44
(pk 5 11 0x22af6ad6696ba9992d971c772b11da3b97996d5b9)
(br 179
(pk 5 12 0x33ebcaf65cd8cf6515cbdd66b7b59b5659b9bb8381cebab15cb)
(br 193
(pk 5 8 0x3280a59ddab175971fe9dc1363fd9605342f1b)
(pk 7 12 0x2786f3dab254ccba07895674594ccf1ec5eca7cf7e32a5e132f3e1b398c299ac86f2984bb8ee27e78ee36754b655745fa650e899ac8cf5b4cd1a32dccf6ac94292d9e884d23b085ec5e72681f9f7086ea3773252cd9294911bccb1ed7536a92ec261ca6171b0ef6e47285e65abc5b5dcf5b9671b4cc2ecab21ef092a6ba9117bd))))))
(br 182
(pk 3 6 0x1752b3266e77f)
(br 144
(pk 5 14 0x1548a6bc42eb21793c2226cd85d66d5847272517de2978a2b)
(br 234
(pk 5 10 0x199b14142f115740acd81c97e7b90173e11952dcaeb1c0462a66c765297a1591d651)
(br 220
(pk 4 5 0xd44eb65985ee98aae17e7)
(br 206
(pk 6 10 0x259a47ccc96514cf1ba5abe6f1512bd2d76cc4496441b678af0e296abaaf94a74b3925ada95e444c9ecfc5e77b)
(br 44
(pk 6 14 0x2219009450dd2122cfe70fdb1f85e214fedd5e24a3b49ab678ad8f9613add2ce55e46ccc731d1ba7391b633dd55f9c8a455d63e5)
(pk 7 15 0x1920c9ce6bdc15069099e96bb6633daf704d3e0e2b2ad24b3f9d8f8aba2e73db2e99f8ab33145c9e4173d7557e7cab265599658ac7fa3d8a52cd6af8ab3590209d4f6d57be7803f3c94b3852db3ccfa49e7c55999e0e4f4b5fbda661ed3d541d2c65077aaa09d33e6074b0793c81d67d49d13acf926507acb93c57e7aaf74c56566f1d1)))))))))
(br 110
(br 204
(pk 6 17 0x22af521eddadce4eedecf4f2916e7763d244109cdb254d6f67f581727816f655baf272af678d87765014b4a1e01796776f9f40bad2add9f6671)
(br 174
(pk 7 13 0x4b2f2a5474e72eb179c7675493e6393c0a67d465eb13077a4b6513f141301079b9f4f696753529998ef144e27b79ca9ea94afc1cd322109ced4938b2fae27cf6dab92c936ae1d9f492684d8e72eb66c9f6d5d54aeed4fb2f67f3)
(pk 6 13 0x551335242f2d5e3b5ba5abe9271465328aced6f8b486f90594ef142f4a504e778ab6b5dbca765cf0b73ba549578131d35b29dade957d24e2b279c3f)))
(br 210
(br 188
(pk 5 15 0x5b57788c84b5fd9c6e81299dd3efed5c979c64e259653056661638a5ff)
(br 145
(pk 6 12 0x22a4c95b07a70c82fac15b1050dc89949eb7eb06e45ce9eff44595fc4eb381da74bc5676710db2e05ef0297474162b0adaecc09bce26b53bacfede37ab)
(br 155
(pk 7 16 0x730dcef377f6f1dc374b7fa10791065ddd473707d2629e14bb02b62b2d89dabe709e042dff1cdf942b6f657f1b3f846c73b8aca58e77bcb560b4e1ff57bc0fa4ee6f27eb2d828c82dfdbcb60b07b7ae811d)
(pk 6 12 0x967a38b2547027d3b94b28af520416b74cce29e0767992494f2f5974593b0a2b296783a5b9ef27131d949e0fd74e53b3f563299ecaba0a761facaa60b1b))))
(br 145
(br 157
(pk 5 10 0x12a4051d093df3568a3ad89731bae9d4b3e6121bd537bd)
(br 182
(pk 4 7 0xe6dfe21b9bcecb74d2f967010b3aff)
(br 197
(pk 6 13 0x652211a707b9994cb9e41646ff690769b744f7fa4495ab1a93f365272cab727adbd89eb7b3)
(pk 7 15 0xc905ef0beb7b33db2ba8d5f317565d4ed348bd0694e1b65a280d25b866cd8358a521659cb76fca2f8652836a40a789404fa4eae87673cc24def6ca32bf3d75012ba48f5e20743f05d2136c6f7f4f0564b54d99fc4913d05f4f1b8de9eb6a72949106f2f106db2d3d5))))
(br 160
(br 199
(pk 6 17 0x328342b0eba866bc8f5d69ce2ca6793ccf18bad96aab33f2866b21f83b9ec0adc3d81b2d3b2557e39335e59e3b4f3929eb650b)
(br 204
(pk 6 17 0xccc3d7773d23d953a56e5bd0b3f298107564b4a47596a92055ece91266b7c709f3dbba669e3d93c4fbf5515b933c9ee50ee99abc929826777b95ab39eb)
(br 188
(pk 0 0 0x0)
(br 197
(pk 5 12 0x9d3bb1ce2cd86748a763d2b726af6ac4f738bef65baaf757bae5)
(br 183
(pk 3 5 0x2233a25a929d3bd)
(br 182
(pk 3 6 0x73a7d9b3daa64f)
(pk 7 16 0xee66e71d82b9d53a28c8f2ce43f546b25fb93b3ee2a215a17b1eb237d7592c7ac8e9450ceead59d5abb2d17c28f5e2eb79a462ba80e8af1f8acf050164d89d643f0bfd67e4acb4c79baf349939d4555d394e7714749ca25d7e8abc4bd7eaf12d2639c9dabcaf354cd10cfaa853c2622cf1167e5d9d04f2e0e76a7145fe714d3a585ea98bec95b9ce39534f7b)))))))
(br 204
(pk 6 14 0x88a19c883f33050c58e1b2783dbc8e66b20844fbfb0eb29afdd52dfdbf330d24533348bbc59c36ca1e09afcf73377eb31c1c052dbd973a27b1d66965f)
(pk 7 16 0x53b369614e0246e866eb998beff66ca5d0141e6e7dbfd7594762cd1f4893c08bf499d0b2b322ca1ba393b777844e08aecd945fa39b3bfa558883987f999232206cc3a915902299a974e4dc713482c7a5661e666364fc50179676762126ee788a8e4b289d64b2eff10ebdcef9985e6d17f7ff750d))))))))))))
(br 192
(br 162
(br 110
(pk 7 17 0x14e539e93f56ca44759e9165590f11e0f3d81fabbc86c8973d655e5450f8fd66c33836049ebca8ac4e61b0a719d64161e4f07d59beca6b0d87f3a6f27809c5ec2137c0f5e403c0588fc969af26d64ec9361ab4da6eaabcc4f68acd86c3b0b23dc47a88e5a0a2f38bd81ce21b7eb9)
(pk 6 11 0x29dbe402cbeda0b47720e4f35589c7701069d86e8f34f90f89b5335896f587acd86e8ee79685f7b))
(br 110
(br 174
(pk 7 12 0x72a752eb52405344e32433b9faca68a570729b19ce82d45bc84c1dbe3d9f4be9294a98b2a735d72cb43c72c75f9e8f934e58ebf3d14c1f3594f5a9c98eb1789e0fce14c4d538bc3e7c4e0c05357eb0e82842c73964c3)
(br 175
(pk 5 9 0xcffa016485aa662b2695799b4d2726b1d923e53ef)
(br 166
(pk 3 4 0xfa7152af)
(br 141
(pk 4 9 0x329fb079f53e53d1ce5d62f7)
(br 161
(pk 2 3 0xaade0f)
(br 176
(pk 4 9 0x1c83c9ec76557251f01)
(pk 7 15 0x37bea9078ec6b6f0fbac5d495e4df941f543787ef9236466f378eaf22f13aae75bd1f4a1583afcc4a2a9cae1b0bc3a95eeebe763d265c7b45538249bc83e4ea92160f2ca9fac1b0a13550a6c8e0f388c54f58420591e3569a0b07d53123cac310d8f82e7c1dcef2912b2f91975232ea913d4e5cfb549f9a521ca4360ef409455381ba57e9f0fb1c3a73744f283)))))))
(br 115
(br 195
(br 174
(pk 5 12 0xcebb0427b53be4e47d5c72a70114c1a3d6d0527)
(br 177
(pk 6 12 0x37a6aa9dcaa0d0383757d46bae577ddd4ae23c8c274351cdc77124b1d0c1a038ace2777620d383756aef4a702016669a171b)
(pk 7 22 0x3b12dde86c74dcee720e098bb06b23a387637e27b0ebe44fbce4e73935be4081f647796470ebe44fd4ee56da1998db10bab24b9a3bc4f7beeb34414bcae9aa6dbeaa0120e74f7bc38edbe4bcc5e23d9886ce0af229b904227df3e062cede4a6eabb07fe47686713df589f793)))
(br 174
(pk 5 9 0xdea57927d4e0713d2c78601e96fbcd713f352f4359b1cf6af49)
(br 205
(pk 5 12 0x5d0f83add8ef926ef0ab06efe94629783d709d6e157667b)
(br 111
(pk 5 14 0x6f2e83addd6eb9e7566f47acdfc4e59c0474a676a7a02a7a87cb3a5)
(pk 7 13 0x9cfaba437f03693d8990cae11e47bfc4864aa4fe3b11b2376afbf895a9783899e34a7e9ba38b70d3e90dc13bde9f522e290dea6f52ae7a6d25355855abaf3484edebc930d7f039289a9ce92f0ab17434fa76c548bbf60352839dadc2508dc1de0eb386524f4b9bc4eb72cee837539ac0974b77507139f696f07ece1d5)))))
(br 195
(br 174
(pk 5 12 0x197012639c1a3f3e0f349ea4a7042def9ceab81a915845863aa7c535727)
(br 141
(pk 4 7 0x6f77f6398e5eea283547)
(br 173
(pk 6 13 0x1ba5ec77c83dbcba0f6f25a3786ef4fbbe3c5bd8b3ac71b3236f06f5523582a9c0682d57dd977c8dc1c1bbdae1e9c4145ee9f27dd7c83c3)
(br 175
(pk 6 14 0x1fc9c3e6f9f1307dc150ef9dd94fee77c915eef9de2e0f85eca77ea05fe77f270bc1b480d17b82e050843e9fdf744fc46af79c967570e053508b745f0fbe5fc2f47)
(pk 7 15 0x9f0bef16f85f7a3c45e77d7fcd070789b36a4e9894efe085cb4c41a4b4275af77cf6ace86f7974a486c9d4fef1397bb28647470bcc49f3e83cc7c4eb1fa274ea3ea653df9b484e1f3b4d65194366b13d214fe371fd76685c64ed43752cb55e83d7)))))
(br 210
(br 141
(pk 3 5 0x6836c4f44ea7)
(br 173
(pk 6 10 0x65ea81de8ac3737ae81e26f53edf63a94a15f3775f30c4aa4a93586d0c864e25df07b1)
(pk 7 15 0xf78b7d3e4eef3f58e16e2707de76bafe143f6a835d57ef55b5cde0f9289fe4161567fcd9ceb7037ab1cb38df6e1f13fcefc30467eb1c0a7b5ccdc337837e48f218aba487a9fde6f3d1e86ecb56b96e7a73857cc31bcc8adab0361d24e70fa3d89ce59d0c86dec5f2271d8ab2f7)))
(br 205
(pk 7 17 0x35549d01750795b100850717976a744decbafc048bd26838364c1664545d4371317c9bbe357344d9d274055fc4441e1b93aae2af795cea2f8bdc55b1ecc5759a27d31f7f369444f923541cf922c90763931f48b57bcdec7b38626c31ed723c762af29ce1b6ac2f97b9abeb3887d0db1b7af)
(br 175
(br 199
(pk 5 10 0x7f57a90c7cdb7be42c3e72af09cb3bc405f733)
(br 176
(pk 3 7 0x1abab37f4d656f)
(br 197
(pk 6 15 0x5869f40d222738d20ace58839c4ca446e75263575ecadea67f8226b7abd2afa709917512d389dc0697c89387d6e1311b357d1ce41cc70713e4e6c3d62a6d491e23d1df)
(pk 7 15 0x7a9f11ef913b109c9d238836bd943ff07ee157bccdb2a9df1bc1ce7a83ec953e289bc777c91e4ca77d5f4e379bd4baa6736ebc87c341c0a26acc05bc34986fccc88685f3fe25babdbcbe59847cda29c41a59c0d03be5d54df2af6f22253bb7d157fabcd1c6aedc8f0f8391c90b))))
(br 155
(br 173
(pk 4 7 0x7d220f59b786c22b345)
(br 90
(pk 5 9 0x2bcf21560e26df0d8c40f373eaba2520eb30377898ac76b9e4b3ef8bdf33)
(pk 7 15 0xf275fd9ea7cfaba0353ebb919230dc4c4e1dabd5361e9fdf47034374d17b89fa863f0715bdcccccc1bd5fb1483a7c2ac5627bcfb4b895ee2f0dc3d527d7507eabcccea3fd15d60b7aed7789c623fbe01b876f537dee2adce1d2ce92e7fdeb29d4be49e1fa2e661dbe6455713c1d673acc4558b3b249c62ae573d6face3e73a622aef3d51)))
(pk 6 11 0x4e1f075b8559489c1f7995460ab5fd383bd3f9d83c5b89cfa64286e5b8287c37aa6f0e07443253541ab73786d956e55a7a38be7d7b79)))))))))
(br 92
(br 174
(br 184
(pk 6 11 0x2587c1f559aac3e2ef144548a1cec7c61d9e778a31875296da3f6f151db645156757385362ff)
(br 186
(pk 5 7 0x2e49920bb41a2be498c349691bc4f921feb13d22855aa8193)
(br 250
(pk 3 6 0xabc7524f6cfc5)
(br 90
(pk 6 13 0x14e4f520fa7e183d5c750f86a5839da21066d094fa91f6b8100919c57fea1f5788a885cd3eb39cc1a261317050f8ab)
(pk 7 14 0xabf0fabb9d9ec6fe075d0cc42da05536323a179d8ec55b3f14c551cde96a45c4accc3e63cbeaae1a13fab9808285cbf3b0763529402260eed15ecc3d245f82a661f5d3929aef62fdbee64a1c4e73bfdeb05f3c73890e8c8989ea48243867188e053b1715792757ddcc1cea72cba9e7cae14dcfffa259ce493dd60eb39fc29ab95c1cec5c3e2acfea41c3)))))
(br 184
(pk 7 13 0x378330da5d54a41cfe716f7cc3dfea6f03a8f0c3141fa86e2286664da12e988b8a1983b7d2d2ba5b7abc17babe2e37bf12dc48adbe2eb8794960e7e96f7ec6cf12e1b183afd5dfd2dd9e28e181b3c73a59e3a730faad5f144335b1b8ff33c7c5c67853c65b8cc350ab99e3e730e5b87d5c5748dec82ca33228ab)
(br 176
(pk 7 13 0x1929d83d5f4b98c0ccb3eaf542fbe95337bbafdf698e7b078716ec6ae0e9b75f21fc5d9206d1c3de3bafeb3a9f41e96ba75a9d8fbe2eff2189c1fd61d06e27f6d4b0fb99f4245dce83c38041c07758fef57b6bfd52eb783817bbd6db3e7f066157cec971f1)
(br 182
(pk 6 13 0x9c5fe752defe7767869ce03eab12fe1b9fc762e7b17cbadefe7b64baa0f3ae7382ea4ee9bfe180d431917c5cffd4b5fb93e7d5f8776783d65f7c973e3)
(br 186
(pk 6 14 0x5b81fb2528fe940dbd9fcc5ba584e9713b3c341f993e232f3bfd507e309ec917325040379e913df3243607961817c373c9e3e14b9fea874368eebf7)
(br 175
(pk 7 11 0x62e664a9678f387c4fea0373348acac5c906dd60600c374e2f3875dd4bfeb70d1d8bea381a97376487f1c2fb14c5da3ba5934664991733301bfd462e37aebe99750c89a7d97a5cfe0745d92cbddaacbf7)
(br 185
(pk 7 16 0x9c2e06aa8986574f65fe4b9c2ec73c0b89acb9c1d765b29952dd6bc6ad759e1a678bd25296eacaaf07992a49fee07ff1cc5c3e0f959ce628c9f4cf4b0d648b8e8963a0e1ff1165ce07177feac8c08ba4dccabc1bacd)
(br 115
(pk 6 13 0x2b753b3d46fe5185eb70166e7b6ac36a3cf7fc509c9555ab5256e6d13254f004192baa5ade93ff587ca387c142f9e1a09c1cee93d8559be7d1386e0d4acfc9)
(pk 7 13 0xab6e029e0f745f00588c83bac4e2e1cdd090f89c34c53e8073b0a1f8eb7dc2d51706a6d2098aced937497b2eed55f7b28010fc90692306f37963b0e07eeb4ba4a668dfa4ffbc049f91a5)))))))))
(br 96
(br 182
(br 181
(pk 5 10 0xa9d8bdcc83c2fe1b8af037fec4c896cfecef78c0bdc19de17dc638dfc3741)
(pk 7 15 0x3093a655c1dcc321babcbc4db4679886efec2919b4d9f2869a0bf667a58538bba9386ae1a0919d8bc30cd5c867b610973060d7ff13fababc541a7f599dc1d2321abc610b23c541ceb3101a41834c955876fbef1ebeeeb4bfa08a6181e5309cb28c9ea873c0d4beceb248f15cf7f4d63adf1d5))
(br 176
(pk 5 14 0x3f956f7cbeee6f123cb7069f5b45465feaf06aec64a9e37bbeb329ec947c19874b)
(br 185
(br 98
(pk 7 13 0x3ade2733993aad0de5e61227a0f4d3f7d79e3d0bef90682b6b0e7bad6e4cd5644fda59f56e33dab1717de2ae1afe4b48454b9dcfde7bf92a780c96060b0ce3f5ec0ac7399b83d13f607f887)
(br 94
(pk 6 14 0x548f029ecf750bc41ec2ec7440cd455bdc9e5e21cb7eb02d464d4385c3e8a78964d5591838f77b92f24669)
(br 186
(pk 6 14 0xfe060f96b702534be48a329ecd4542f2fb1cf2dc0488a92b3ca42c53ed984eb9a66d5d14ea62f6ae13192adbb6a5b3de8fa37499e1f030791257feb)
(br 181
(pk 6 11 0x1b4f5fd8e899e3eafd89933d6fd6aa32534448ead31c0e5870af0bd561f15310370e4a2a8addfd04ae67e10fbac3561570e67817b)
(br 99
(pk 5 11 0xbd53d1305cf6c5439efe09bbd27a24c45fead20f896b77aaf4e5077fef0a8523)
(br 179
(pk 5 13 0x18b0e78648c87ea30874be6eae1f4473cf0fadea9f41a4f7f)
(br 193
(pk 5 11 0x6e05ab961c453d5401508703e8a79fd049b25d675e5)
(br 151
(pk 5 12 0x1241518c8286e0d67b0942f4c21e85b3c0697faa7d)
(br 109
(pk 6 13 0x134b190567f3bfb6854261f4ba706cda8821180c1acf6779dfd8f0f9fe84b57eca5f40686a40ddd6bc833ea1a933f2f3bfd5)
(br 95
(pk 5 7 0x1286d3302e27cf9e19e479acdeb33d3c0dcdd5c233eafe9)
(br 154
(pk 3 4 0x4dce17cf)
(br 88
(pk 5 9 0x13dcf3d2d0c67f3871fdd4c8299ef6410206acd5e967d2463252ca96cfe7b7)
(br 81
(pk 5 10 0x32130719eae73eab86ec2222acf753a9d79d5c2bfd5)
(pk 7 16 0x27b0cdd2f0719ea7f73b0b3f99f4241add74d8d6239b8480bb467a825cd9e30996d4cc6d8815fd04520e559425356ecf12376a1359babc5106753ade93ff542ea824ddab753083addd696557e70a65ff54068c91fe4f4d0767d699e0be820275e73e857f11077feb1b85745952dfd9e377896e0e96cfed40a23bf))))))))))))))
(br 162
(pk 7 13 0x1faa4c48205cb8f416fc6a117aa35f994bc4c1276d594d93b3714f2f0a82a6f6acbb2879918f9e88904f48f4dc3e9a3572359da9cf40d533361521545f569a452325b1e443cb089bd897816ac0d4bd4676f9de314ddc8f446552606c054e33bac8a6f4a0f3)
(br 197
(pk 7 18 0xa15f84bb6d0941bc4370780c1eae7b1aa21c39037af7e7a1c7a0e753d09eef3b0cfbbf2457075240d35b5147834ee2fc1b83f7858f87d4f65b71dd783da36677dd2f0df793ca3536a17f3786830ec3fbdfc0e188be43e8f142fe47bb0da6f664df2abcee0fabedc989b83cc6ab98a3f3ba6ee754c2fefd83de9cd0c464d6f049e9f4cb6a5290b285ede9)
(br 97
(br 177
(pk 7 18 0x28591957ada22c50703bd03267f4157834118900a9c02f41e0dae150a39af24ac3570332a57c9a701c23bde329559106f953836680bd591b79dc1d5ad5abb084f8991a970cec213e8a2a06caed8806ae97a2013b16bbdd05bd3798bcb5745b7)
(pk 7 13 0xc9192cc8f53bc66e78d0b2c35bb79e816478ed4539b363b2444c948ca74102c10913b320160d4f5dc83f7870ec4e198454040cc21c1d8ae758f0c9a2af5b802ddc32601323ba70dc1bbc065a89f34f))
(br 157
(pk 7 17 0x369b68584005e9290c949afc2d841b14ad0e84b08ca79bd0c0db51e3a470d4558ea28bb6e291f6657395fb080dd0cd66aced753667bc9441a6fef24ed42047cd2d42243a6758ebfad61f139afce6328847989b0f89cf7ab437a5c1b835b7d9adefd5aa29ed8ea54f5c3d3bdf834b0f)
(br 145
(pk 4 5 0x27d76b730828f529f69)
(br 82
(pk 5 13 0x25bd3f6a5de27d1e82b1efbbab2855047b91d24f1e890dc75261b849ec3)
(br 177
(pk 7 16 0x111926c2e6da7d1dc2ef594a74b0cb68194de5bd73078ce9a8b2d141fb06bd4dd85cca9da6e3865872326a5e0d1931cec2432f66e750e8f49bb1eea1d3233c21076b9dfcef99b39dc182a9a08cfda8d971920b0eb0d1de855ccc7667ea1d3d611ee5e6e4d12971eb0cdc36640a150549368bd0dabc9b6e5028fda977ddbdc3a4db4ee830cf165b7)
(pk 7 17 0x4b4bc3e4d48b23a3822e66255bc5e7b8be17d35471d4a130558b1f25ab862226847fd9fb19310f52fd486770e848d0c239623bcf7cfc56e06bc425c919128658b7ba7b848da4fc66e0f61444409f50782b093a7d0344cbb6f09bb8ec547d5e6fb74f)))))))))))
(br 186
(br 197
(br 176
(pk 1 1 0x7f)
(br 184
(pk 4 9 0x7b5791655b5b6cf037f)
(br 212
(pk 4 8 0xaec6539d9125a5bc6baf0be0fcf)
(pk 7 22 0x148af7aafce19d13a20ceee715aba90badc20fdedabdfd9e1a7602b2f227936b6acaeea2db2291697f2daba7857b56eaf089aef1c834ee4f0784e78599e3e0ac3e0f5bb3d5e1a764d130fadd6d5edecf0b391ad240d33ccf073457adc99973caac5fa1dc36aefd139f48d257917f33ce77ddfcaef78f3eabc88bcaf3e9135cde3))))
(br 176
(pk 5 9 0xdf01ef0db2adc8f36928541b155eb67d4f4b)
(br 187
(br 195
(pk 2 2 0x2501)
(br 115
(pk 5 12 0x4a4bd668972ab6f25e7f5d933e99d311523c044ea9556cac222bb6f6cf)
(pk 7 17 0x942bf8f56d3e990a21b6a2deaf1b8fac78b7576f2507f889c54ac4a2b1bb15696f7e51cc6d95eb632f0cd6a32b994bc286e0f88c3de2deb83c3e2b955a221948fce9f5d89e187c556d8d5678f135635b6af088ad42a42af1911ed72e89765861dade75ddbdffa859b2b7e75ab762762adc4482cb6ea93)))
(br 154
(pk 2 2 0x5f18e3)
(br 212
(pk 7 17 0x1a32cac73d8ccdd5e2ca3ca793c54ecd98accde3493da20bea6478970d8de244f61d9dbdce1db9dc8e6cfd0b33a7d07b9c0ced59b393cb9f55910d48a6ad2d944cc4b13efead4ee7866aef24a4317078675d8361805298e9c67a284eae0f153ee392d5dee92a62ae7cf)
(br 117
(br 97
(pk 6 10 0x441b48c76769b6432de7b6befccca22cb0cc75176a9207e26d017dcfd29a7a321adb3c9b9962189ad4ecab79e44874e3)
(pk 7 18 0xdfd5c32223c0419c0d256fd9b2916391e021605f0c541b453298bd847c33b8dd2036965cf2a6448f2daa647e79d8a8333c5239335b43224a06d88a92d20ed1bd0346a2bd5da8cfcd8cfc515a74de78cc557bf91ea5c89294e238d6c1915f11fb4ba0b292d3f7))
(br 97
(br 145
(pk 3 4 0x1a0b6f4d)
(br 185
(pk 5 10 0x21adb3c5488d68745a42acf62290b3ab3cf221ddcc345694165)
(pk 7 16 0x4f49952f225a9fa4121b56a707ef99722af3f482dfea0692323d973ed90c6781bd756d53673be67baa963a9df74114e7da40e5fcc5bcf0907ace3b9109650a2869dacd8e9aa7d5c36d03f102d6cee0255645ffadacf3f49190f2d19350d6c7aea0f596d2436d67b2cdcdf65724307d9b12bc88774559a6a9c1b499)))
(br 217
(pk 7 12 0x99ab477569ef30f547c79b50377cc4cd872df515330d5391f9e4b14a6145769b9d538341e8b9dcdd45b74c33c59d15258ab3cc816c70d94abed8d6a715ce83d042f8c0d2d8348fcf060f61ba7516dd7)
(br 87
(pk 6 11 0x18dbd6e2b56b7c4a1b37ed9de904a9c1e4e86e0b9e67b7ceccf319584b7d3a678aa93b0f623936b3c346a76534e539dbc5b4c48cdf984795d7)
(br 82
(pk 6 11 0xfb8cd8c573e83d46f4478548f252b123d43df08f2a32e410b1512df17df7b74872df0786e6352242c8fcf)
(pk 7 16 0x31434d534a4790c9434cd548ec617c5707d15be7bcf27748a02d4515a513b6813c4cebb5747945059509c0522e3016ee3b27973d1d5c8f035aac55f72d44bc5cc06f3a8f411daff426b44f21d3b38751ec44783f7edd204b952523a9c8f17951695391eca698058d6d8a9583f182ac523d6f9b28319cf)))))))))))
(br 90
(br 98
(br 176
(pk 4 6 0xc9fdb6a83b0865b56d58afe8f)
(br 184
(pk 7 15 0x5b0356c2c3362818c584140ac5247159541d2cc8360eebbe28c641c2d04069c6d818774cd5f1bdd2076d4534b63296da9b9416f920d190aa32ba5b90bde21f34ddd4154ff)
(br 174
(pk 6 10 0xb616070354e625ad8582833694672af92066e1fae414956ffd475b7c149eba32af114340e62da7edd567)
(br 188
(pk 6 15 0x37a94de60aaa048e34c4e8e5a84c565acdf98ffcf1e3f92d4c45e6fd98fed4fe7f15b68cc450cea8fd3176bd5ff44b5d53cce75575260a3394c0fdf)
(br 212
(pk 6 14 0x13361022846cbb3c96eb38084b7231136159abd4e6c2cb2de6f1961cf259cdabab32db1d2de043f)
(br 24
(pk 6 15 0x5b863a432e32c94cf39b1cd2ab9cac9fa31d8d2abd96681f82873f8382ace3f41cb29a042c15ac81677310ef49c65b0abc3fb6259859b4d72a37f0b0c814e77a6ace53)
(pk 7 13 0x1758fc9ee496a59e7366f615334eb26e30527ff295d3957b28b3d592c1abef27ad8c74ad81590df2d77f82ad83b95d2198cb6b7ac8b8ea9616b6165fc5c160e7faada19f309d550b5bc232bfaba0b03262aa93f5ce0e16fe1341c3f51babf85c35bdf71)))))))
(br 176
(pk 7 15 0x2bce20e974901b3068e2af1ce3577f7b2ebf8b701ba47bfb88d9ff6855b4e226960c06fe3581bfb8b69fd1e9794df3ea7c4db494713b0f8991e0cda360e077b13d5c4c3778030b9dcf83b7d84b32774333fd78c4faaf048341efeb)
(br 94
(br 184
(pk 5 8 0x19097354c896c0d2cda17a40685e936e52bc52797f)
(br 182
(pk 7 13 0x16a5bb9ed8221cce96532df0c18b1f979f05dce0fc98c6aab6e84c2e48c62a3a45ae519bf9742ebf52fe9b5c1a6c7b1518c64b92312308c96e6b4c7036f3baaa0f33983865108b89)
(br 177
(pk 7 16 0xac253e18a0fcc8465a8bd5b7e155b27973d1886e654bceadd78e13ea1b6b232ee0a3ba8c16e93e0f7593f22b98c5bf27973eaf24c7e17b69ec320a9f2b464ae6e15d7069ab49b982a7d6fa81e67c564127db52b9abaa8c8cc5b52d57456ad260aff421a39a7e8cee0a0377b8c5fcaee47ec781a6bad31fac81)
(pk 7 14 0x64b796a133b910d0cb1f8c6f224cc61bf81195090835464593cc0c833ddd7f1eca89fc92cb9c0d5b17a2174af27295c157efe17ef4f086cf2a73b81e2adc5e4f2deba63f0bcbfad550929f7e4871102e7b13ba1985f6e0e9afe2ea6a52eb24161efeb))))
(br 154
(pk 7 15 0x9f17d4e47859d6e47d996e458ded8f922a23cbfc9150b20d4454c9de1506bb553d1b28de99859fabf9f01b0c940d06ca4cb300cef0a22a22a0353ef6557aa9e6139aab0ef5d073bf241a7b5f9341a0d94b6a7b773e06846064793eb)
(br 174
(br 181
(pk 6 12 0x266592d5fc19b408c7e140206a67db407be13c180e116db57eb3d69a165713db40e4812c25a80ea876d324160ec76d3183df9c98fac0e7d67)
(br 197
(pk 6 15 0x4fb6838ba4ddd67db5664527c6cebf73aeda02fba7b3b0a6167386cdc129d8462f2c9b3ada7c2c1affd4180c64ff76c1dfdb51e2098b9b6b7d540e2326846a6dda8367d67)
(br 117
(pk 6 10 0x1d5cd4d89198b9a484944b2f51cdc0cb41a16c5eac25b2f20d87376d47819a5b7a8bc9db08581edacdc4f21a0ca7db7aa782f6d3b5a83)
(pk 7 14 0x32fd58574fabf092b57e65fa84d216bcc320fcb5ad0493acce0a09056119ed41fcbcad11815850ddaa0870b619053bc2e73775a45981cbd0cc74111fbc384d56d0a5f33061723d92ad0eea93a4b977f014e5924787ed56f7c18c2a0c2c1a77d52ac08ac2255966c76d0162a9eda0c96a6d674cc2990c3834060d73379f))))
(br 86
(br 184
(pk 6 13 0x10d5c19abd2534b47586b6e6da2b16e96d2ffbe59bfabb9b69fc140bcdbf484e83cddcf0bd87ee97f05413a8284a60d7fde7f1855e9c505b6e5)
(br 188
(pk 6 11 0x2a959bee6329f2a197f3faa39fb0b0a85032fe956fea054fe88d55be176caf6f5d7f519dcde77abda8140adf5bab97)
(br 204
(br 160
(pk 4 7 0x13e2aa31ddfda7dfa4b7276af)
(pk 7 18 0xec094cd6f0a4aa687eeb3f67715b7aea5e17f3ad2c1c3e836795565755b9dd741d2e901f6e9ae24de6052c8ace2071999dfccbcdc14ec1758cf8ae6e76640a8201b1568d8c597ea5186f280c1dd665dc4042a5f3ad8f22ef9bd2dcd3e7edbebb8618558ec7e07520753450163ccd84c29f735d4f1be6839db29bff5a5))
(pk 4 9 0x2eb1cee569f61157f055645f7fdf))))
(br 184
(br 171
(pk 5 11 0x10c3eb9b0dbafc86a481b6afc1d3421390b7f)
(br 183
(pk 5 10 0xb6862a579d416a9d4370d8694b577f6d)
(br 201
(pk 6 14 0x710e0b5b8cb68e6624f0d924abce65b071535924abc711b074bf835e13b9c5330b865b41b2dff1a924bb357)
(pk 7 15 0x96fe19ab84d067d06a585866af487586da4c2696803f50905b6b76396598210ce63a286d8f4ab87f4c2db8a55660b309ac15cf0c1bf8b8071915b6e398ade58b75f87e7d00d460a2f97a421a9d6ee32d48def85b5865ba339dac6162db771d9ac081262e61ab3318dbaedc639de481747dfa5fc01c55b8741))))
(br 188
(br 99
(pk 7 16 0x6605f3e12ea327b1289d416f9eccb55e018bdce2497f57863d7babd35761cdc2b156f856a128537a385604b9fc15be2387555c02067fa115585c0d45d5817aabe3a4a42531884a8dbea4a826235684b7dfd46025e1abb8b247f62b0b51464f617817f8ae8749ed6f740513ece5d0138abac82736af06555bef4f)
(br 79
(pk 6 10 0x3326dd097f252ea5a5e0cc98970d6ebceb4d5725de154f0657ae905beff9e40511a6b7d74bb55cd67)
(br 182
(pk 6 12 0x965450ab5bdfe9b3364f89b7812e5557bfb7d188e18baa127c4bf8cd3625c373313d9c8663995a4e697bc460c3aadb15095d7)
(pk 7 18 0x293d83c8c828664a960cb380b15684afdbe0cc941727c2ae9dcffa2b2aff0ad044a25094fcdc560f325b73577ba69b06618ebfb75b393babdfc2c2f73928aa782b42a99550d4264c6e6f7488d923fe84bfacdbc3b8185862ca6160adfbafeb312b9adf785e23eb))))
(br 212
(br 173
(pk 6 11 0x522b059c42a0aa7d1cf6a7764b2cdbe7b126e9a3a484a39ace27b2bd397c72bcd6a72c81fd998def9cb36f1ec9eb30fd5ee44fa78385)
(br 171
(pk 5 8 0x712783dd239cb3c8b27233a0f5fab859ceac3f)
(br 175
(pk 6 13 0x36c75382b9e94b33adf65c56cd5e0172e897a4675dd9a58c7599d85efba5314ee738bad8e94bcf20ac2c1b5983cb57a9d671db3648d2d5ec602d2eeb155eb3e5)
(pk 7 15 0x1bec57385d743f0516c374a5db81cc5519285c6692a294b390509e162aed5f6ded666f811d39ad6e37c4c3f57631ba4312ab79652b705bae9b16e2b6ded66af74a63b35b2aeb9ce4b715a2855cebb4e5b637b1cedddab57d79e457053bbadf4b2db9b7d6696a5ced5c3f1beb60ead3f5849d3b73965567))))
(br 182
(br 175
(pk 6 13 0xfe5575bc6f3e8586edd6c15adf9c76de3989bb3ba9ce9fcef7ca6d46ed4185adf59cdbd6c6b06fe5086c0f7c4601a7d2cee19d5eb74d2785adb9)
(br 185
(pk 5 13 0x24c426129f06ca7d57add74040feb4d5b)
(br 115
(pk 6 12 0xb22a3b9d7545e93d96c16b73dd77f0058546feb205b9758301b613976aecda685adf7809fbab2eb070b53ef069a2b49)
(pk 7 15 0x12d467e953bb78162fb903feb13eb709090acbac131fd2a0fca595bf55645fe7b6019f41f6add4d520f1d830b075bc35c0467674fb7e9091759576fea39758b22fae80dbba52d7eba2f6cba1ae96f2b0905bc9087e5756bb17f))))
(br 210
(br 197
(pk 5 9 0x3edc0dfc946ce1992adc1fbc1c2f2df5926e2fa6d9530581584edbd64df17bfdd)
(br 157
(pk 6 13 0x99bb7c1547733581232dfbc9ac144663d6953a93ae6754128eb7aa1aca9dd68ae86247aa1cc1d5411dd6d3675733bbaf709635511d201c36f929450422f07ef5d)
(br 187
(pk 6 11 0x53a8a62129f05016c503fba3eabb155f66feb2047f174aef2ee199d1dd8d49575918b98bd676e01166eef)
(br 177
(br 89
(pk 5 7 0x1e57ea1912e61d86719075486ee5f92aea5e3)
(pk 7 14 0x33c93c8aca85e75eebf3db7d6e326b105beb7a5c32c75f929de15680c1ebf31d520ab4250b4332b7470fc6b0083fb30527c9ab4fecefcc356c94cef74541856190dbeb80cee1e218673b93a0d06a8a327915955b9dc2f57c74d93e122490bc1fabcb705ea13a7d2a18a53587eaf9b854ec2f3b8ee3be380a1783a7b7546b3ba9cfec2f190ab78655aec797))
(pk 5 10 0x940ff808cad3e550e59ccfdb71bfd4c53e19e50d60fdff7b996f)))))
(br 197
(pk 7 16 0x1581a6b7c4cc6039ab2b63589925c46a5c5efe7531734fb7d6e3b9dd1d4b9470f0ad3edf1951dec0db2bb9343cf784e76359adc1e1ba6cb73b2adb1dbd88e921d78764a0bee9ec184aed7eff9d07ef)
(br 157
(pk 6 12 0x598ca1d2d6f97ead11d9b3f4a94752e1aca9dd680d6d5ab307aa825069b0d60d9e5be7711d2218367406ceadc9e2fde158cabdd)
(br 117
(pk 6 15 0x4335a586db415566ecf74a6a5b694ae8bf3a2aeedf179359ed34c6360858e8651b1b1cf7cc32ef489778d72c182a4a760d8c3bba86d643bbaaf43cb8ab7a781)
(br 97
(pk 7 15 0x431955d0c18cce416fa183ce832cce6aef2ce904322f06ad2ab7a4e45b1957a5fc76b786655baee5c4909addabf967cea0abce5bd3c6f76771557ad8d6af4811fcb73b99a5b49182b4b6a0b2e3)
(br 142
(pk 5 10 0xbf3bde4232f2fec23a28567733a062f8656e3062a6c23fea32adeb72ddcf3)
(pk 7 17 0x1be9f12484eb1756f89d329f3587e667ebdd5e219ac19decd6e1ac1a8a3607eaf37d5e6b078e6744aaeb20aaf35812fc65ddc2546bf9f0aadd2cce31cabc32aedba4e55eb2178abf9d49d1fced6fd5749d62ad5f849903d6e77255b0ac4615255bbf55ebb3e0a905fc3f1dd9b53970227c65aafceef4f)))))))))))))))))
(br 94
(br 174
(br 184
(pk 5 13 0xbda9c445350ef50bb6b1dce329a1fc57f)
(br 197
(pk 6 11 0x5d35196f70eb1fb693dc3e4f8c899a94b685c14740e6228c9a967ccfa85f92fe13e0c94bf2cf9399b9c2e1f0d)
(br 98
(pk 6 10 0x5a8d3250714f9203e32502062786931b7a80b92fe1fb232d65e0693d5ea97faa37f638180534369)
(pk 7 17 0x398b83d4fafdb3964d58fd936c2d4656cb26b470e628bf412e65ceb9741c246457aff268e4f82db9b808ebf4cc64d4a80e410bab5b6fc371299050c86ab2fec43d3c13194f2bb1a7c64c90ce28e5aad3e3304ba79abfb6f529c0e556f7b888a270b80c557edfd4063eae9e1a21ad93707a7cf83723325ce02b258ee77fedb017cccab3cb9dfd6dffbbdc5ec8e9))))
(br 154
(pk 5 12 0x32fc627ec0a7a681bd60307a192ba8bdc9e7d3af58be47ef)
(br 80
(br 184
(pk 3 4 0xd465537f)
(br 72
(pk 6 15 0x2e868aabc39c4e637424ac3a29e714b1fb23ba7b246330d0ac5c0e6b6cc6b6c8d42afa6c320357410b8783226c8d7437f8034769196abdea841e06d73d29db17434554391d5)
(br 210
(pk 7 16 0x4a0c32ccdcd77250c0797f0f015d3ea575733241619a854d9c677b80ee1b2ba56504b8d6edb17592ea560a7505a1097ec39d434b2416e8129b695828d44d0413f9cad420a359f246326d7f39c65fcafac346f134b13ff1d)
(br 164
(pk 5 7 0x5232524173ccdceaf03352d192f9c47ea6cfdaa849aff)
(br 160
(pk 6 13 0x1059690366256c66471d067d66ac04eebca1b18682b212f49d6a4661d1a838301d54d429f63c9a404ad0e877b1493d55972b3238ee5baaf)
(pk 7 16 0x4e1d3e87deb35ba15aa868ad094fe6750ab94adc941286cf875ceeabdf41eb16f731365ee8badee6aeafeb0748c1aa975dd7f41aa3249c1dfc6ab73d87b7353648c34fbbe9706ec6ae6f5753929f0fccc0c6a9f5926a1dbb229bd6d53e0effd43558d435ce7d0748b75d5fb))))))
(br 106
(pk 7 11 0xe262a21259c5fb7f1731ab928ccfbd6eafeb074b11c7b4f85c66708d234bc3db16afe6f4f62e50470b97e1dfcf41a6aeffbdcc8ae3cabc6462af8dec51bbab82e0c8f7fca1fb554bd89ff996c1ebf550e29d8cee022efe95069)
(br 98
(br 72
(pk 6 15 0x1ccc45c9853e48379ab4c40c2f74561dcc694101d2f5698cb552089a463179d8f314b5d7b3141cbd73e6cfd6231adcaaf)
(pk 7 19 0x1c433073a8283b256c5c0517038ac31d4505c906f356ab9facb98d217b7746286d43f2da5bf60e75dec7a462dbad2301872d936d1dc6349cbf95ea5fcc40e37b16c4eebaabc7ec2b05b6fe1fb15e283bff52db11fb7f7ed23f7bd0473db4b6d3e9bdee86d5fc5babbfe2aebf6315ce175783ed86d5feae5))
(br 176
(pk 7 16 0xba1ac976f73f89d75bdd2ce25f7513e2385eaf23ce2eab6960cb35bb9cb6e771072df58b81dce0da9cfae2c7e0615a1ed988ccb57acd5c0ffeea4b7f579cc9d2ef673b150d8c2fdc44ed8471add0b957fa5e51b4955c1c4712837aef)
(br 100
(pk 7 15 0x1705c7902f99b8826e60a82c8e053237b388ac0a82c8e3c82f36b482b49707056da52c4b246af2b4976d72482b38a84790dab33177ec1963f39b890c643cb27c65cc5b07e7ed420ef5069a5cb615191d36f17281e591cfd82869cef1b384f8aa48f52ffc52636d8c7edb42f25caf5b412bb6e57f2b990f)
(br 184
(pk 5 9 0xab9d918d55e2dd91d3954b714329febc9239c64dafdeab01141645c57f17)
(br 210
(br 82
(pk 5 7 0x28cd74f9fcfdd1859e7d5a079a3079973fd0557db)
(br 160
(pk 7 15 0x1f838113f39ed9235017c9739a0afcfd7acbab4388379d889f2d79c835691ce1ac91a8c9629a479feaeb9e4b81a351586e19563c806ad0e97a472d5e06cec924955a56a4bc5ca1aaab285)
(pk 7 15 0x191373188c95cad75f40adcd6b374fa97570d27c9f3eb10f04abbfcadfb174143c9a93e773f657540d2be3b9dcd7eff5a07e05632629fc5a5bd75f4badec508e4dcf42ab869d71097e1babab4c43c21b9e298a0b755ede1fd51233f54634d25cdabf6ac518681620afdef7)))
(br 188
(pk 7 10 0x3fa7cbade96ae7f4b2f88e711ce4f75966eaa6276c2fab94503b628a06639bdbba18db08ec74105fdee7a645db69a3de611c7abf7f37836205e5f5d33d748238c7e662a5698d2094d53054fddb64b2dd38c2fbfd77b)
(br 50
(pk 4 11 0x2a8a57e9f568bf7aad2fdd1557a5db7f)
(br 160
(pk 7 13 0x29652f96462655ba97a4fcdc3b846b77593de8e90e67b898113acdd1c41d4e6396e36a705ba1eab46d04e7d675a921b0e3455254e18aa95f5dd13c378b972407629558b0ee8aabcd43af26eb14532d2f62297b9706ac5ce7ca40c984d7eae0472d6e91875694d78152b5d62e4e57b)
(pk 6 13 0xcaa80cfd81074dbaaf4b2eabdbc5564af4b156ce0f2e8c8ad25d2f246f4f75974fb925f)))))))))))))
(br 176
(br 197
(pk 6 13 0x16efe275786618466ef387c8f7fca4d7f7b6f0d55313adb69c48f0631575fabcfac67f5d0f6ed741d12109dec6ca0c1e0d5b17)
(br 171
(pk 5 12 0x357f6d5386cfe7dae4a7b0692cec7f0c848fea849f45c8f4f06b69c83)
(br 183
(pk 6 12 0x7c9e0f5715ec69f2ab7eac2b606553bafe06e22de18aad81f5e9f547f7123cdb37066feba1faa4c43fe765b4f1701cb)
(pk 7 17 0x16cc6360d03d5e7d06d98961d6e7d0d83ce49eaf39d66af3885f1abbf89bd9845f0bb196f497f53b1d5f54579554c8f075bed14b974d4941bfc8f155f89a4f014aaf23c4fb4febf5b3b6d23dc53e1293d55cc2b37f9337d0cee583))))
(br 98
(br 184
(br 144
(pk 3 4 0xd1731b8a9)
(br 171
(pk 5 10 0x7222b8b834316e06e63517612183818427226e1cf0b)
(br 183
(pk 4 7 0x149153a680afebaf3c759c86f3d4a583)
(br 174
(pk 6 13 0x4fb612fe6c8d33cf16cc5d5879d5c0f546473f6164de89a3f66f9f46c731f68154767834d4697aaa8efeb155f099)
(br 201
(pk 6 14 0x24924667a9e764d99e52d0b0d1a84ce76abcf7114a586ce41a339e1fab79ec72783a585b153418fada05b88d45b770d39c6b357)
(pk 7 16 0x33d8a63a5de69538b7037141d369398667a1a933db53696838316c1b0d8c0c878a4b3d5198f15660b5be780d19c19d8ada085cecf3da282f1b3b87eb3ce7b7c1c180cec57f4176f1e91700b714d0686628fb8c0e931a192e962a35732015467e8cb1c1e90b41))))))
(br 174
(br 188
(pk 6 11 0xc8660971a6da13cdc29928bacf093f6f4cf5d9b8b8049563d030551c9d349406352651eaf557)
(br 212
(pk 7 16 0x538eb13d396417ceda655984b7b4cfb3a18cf6dc6865e58c2e874d3852b82e0ac54b5dc21394e029610d1ce7cf3200e37582c2536f4b13aff59e02f59ec2982c21cd8c8e0eae2c9218ad547a4907b69eec3cef414fd9b7abf4e55b9c0850dce2cfd63557a72905b9d3c26dacf757eace8c0f7183fad66a7cf436d31f5572cdbd2c3b9)
(pk 7 15 0x563bf8028384bd07db6163cf7f6d591773d6d5fc278d9c2f8f3dd714d40dd2c1a9636d2533a6d679a64d27d636ba85e2e05f8c10e10a33d4f592b6b18cfe55a78daea4d2e6f4651c6ac263eafd04f593d31cdf3db5c8586fe7a58589ee05d9cfd2d59e33d84c7d9c3f0b1733d25ccda69855c1dbe4a4f13591115ee470ba399)))
(br 188
(br 100
(pk 5 9 0xb6272d5431e92faaf24f65511d22c89c97787ac8d349729ed)
(br 210
(pk 7 14 0x12affa95b73b3c5b0b59b99ec5d679fbdeea106ae6f27a94a9994b968cb6b3cb74bc70512c9d5755de13eea581fe292b258cc65ff9f362d9424c65b4082b4b25fe33bd9e1ea8ed928ceab59142cf5a8f4eea3197fd7f7e948b6e74b68125ef67d38b6562cb9dffac733d989586748625626e65ae4b6b3ca13347)
(br 80
(pk 7 14 0x19acdbdfc9e0181995b1fb90b17f3c0be7dc6c494c8162f8cb1ceefee702c658e7773bff5932cdce96315b17f3c626473db43279219e166233c2d9399dd18e589a5e7717dec7f253f6f486c5462573267eab504557aa151991e81619b9e3b9f7e926ed)
(pk 6 13 0x323bafe8518feb173739eaf2c92a6e91ca9b18e14d4b4adedff47394ca5aa163930b37d2f9cde4f59add5e272c8de4ffeb35b89cb3bdd9e39b65f))))
(br 212
(br 81
(pk 6 13 0x96af65b69185db78fc259de8c87aaa4f57b6c4123aa991fac1d496af5868e09ec3cb6df50fea8ea41dea8dd4eaa3a1df)
(br 213
(pk 7 14 0x3902ce2729e5b9ca9277b32a60b435993d5f2816596fad95f299e5954c117ac353957adc4eb310cf44c15b5855c2cb2a41171ca98ca96a565dc7b629f5b49ee4ca978f8cbc9231fd176557524c7c6df39195fd6471d425fd6357aa63ef9ceaba7)
(pk 7 18 0x430b87216e74f0c7eb38d22929155ebb6d55327b1d8a0bca010b9dc4e46fb386475d5ba0eb6ca598393d482f67aeb264d8aa2b7a49762851765067e66aaaf65170a6c51abfa72c8faaca41e97b156d94cadfaaeb8ca7bcfe743a71cab0b0289a9dec2a79ec505ace504e65b56efa599cea33d759de933d0c16b7cb544b13ac87e3)))
(br 216
(br 187
(pk 6 15 0x3cf59b2831e79ab687e2ea982c32f740b36af65c72bdc99b54e182fce33ded6632caa42ea9dbbf8b3590327)
(pk 7 17 0x2714e35fed5adc5c5f6539d359985c5561ceb9a6ac8fd12ffed6cd62b17dcec22a228d6ab90d4b2033b56f5349831dc48e1e739642fab8c615b59ca3f6ffd3187e39bd90755b7cc220b0e6d94a4273e31759a7cf14e53b0e78c89c03e7c605dab26398dfd35642e9))
(br 76
(pk 7 19 0x956ca62e2a8d7fb1fb23b0dd0d4e26533feb2bfaeac9759eb705256303d773896b7074ab44515f5245b6c796c56e7b384ac6b765159c6459a4d5b1fccb4d59e4aba38566fe7965015235751e6ceab627b9ece7f9a0affb3dbeb60fc6b47a100ac7e1fe79937498e9e0283fcf351ca85fd8bcb74b1edd1a6e3847aa305008d5e47ea3ae95525c94170937f85efd0b)
(br 210
(br 81
(pk 5 12 0x2dbfb2dc3bb3d232ce0b6c7f415fd2a8d8685b42bd2dbf6e8415cea3bff5)
(br 191
(pk 6 11 0x2549b61591426f8f54b829303f65d5f65a6792d014cbbd650fdfdcdc7a156daaebd0fd3dc268efeacdb)
(pk 7 14 0x7f4dd9e2b842fec7593fb0abadc158cde94ffce5533d9c7102105577f254cc5bc3017f67e6d26cfe3897d4b4ee2197c0f36192456cf591fcb21f9fd613f8ac4de494f72d41ff2affbba09138df59eb5099435cde3875767a10058fcc678ac9bd50b2e1facbb89bd08c70bcdd18eb63e6c63f365d949b83babd51aca2282f9c1abb3bd73cff40ebcf65e55bfb767590fc2db)))
(br 34
(pk 7 15 0x16dcd85fd050acb7e662a329c6522cef66686c6949ac9b6d008b4da8546e3bdc3226029a18fba9ae24f15466dc97fbdeaf4b1cee2b7a7080727e3fcda59b3abc026ceb36c2c4d2cdd13b7bff1fd949607864a4bed56fbe767a5c65ece9adf610f2bed85f5)
(br 160
(pk 7 13 0x9baab6f9cb29643366abba0a92efeb9d64f66b9e00a190e906ca2dc0de79ae365e71be1b7eb368696af650085eeba71ca6c06cf31c9e6affb4621832a83836967bc6cde78fd1a9ed9b43eb27b2b90b)
(br 204
(br 62
(pk 7 14 0x1eb2efe4bdbfcc73de959e2dfb381ec7639a3fadab226d7712ce1fd079fbdcfe5083f7fdf4970780ce202d56e7397f413fcbd5e52f2fa8e4738cece969ac6e233d745da6fe47ec737accf6f255ba78e7ece759c66b1e9c212bfa55c2fd)
(pk 6 12 0xae1ab29c66b3c4b5bb88ad43d4af4b75a39e4951ccdab9287f843f87e033557b29c66b3c0e07fbea152fd4097f49a0f50b892c3fc25d57a5d1c3fd))
(pk 4 6 0x33cc5647f5963cffb4761)))))))))))
(br 184
(br 210
(br 144
(pk 2 3 0xe62b09)
(br 102
(pk 6 12 0xabcb08a0b0bce275076d524466d9271eaa70da74a101d2da4f2233c328496af11a7a8e2c718964ec36f67823055367d238d47a329d0c37052adbd7)
(br 106
(pk 7 13 0x6988dfd0f2c2413098c3834d6f2f4d1ccf92e05879bf1c68c01a1a46c61d971fd25584a60d37afde797ec23d5f8af2e41a5dc3fa11c3cb0bf78a3582c3d5fcb651587abfeb4db14bbbac337b3e8c6151bfa0b63e3a1)
(br 82
(pk 6 14 0x4fc75f84c0bef2a35fd2af657f4a41c2b3ca4770385ad9b39f5b4294ef618a6daabd0ca703c87eead60bc20a0cc2ce8f4379e7d0371f182cbd5fbaef63b2d7)
(pk 7 18 0x25edf491f9f7fb4ff5d23a7bb9c62f58e67adddea89bb29a7bff6b70f39733c3cd185673e303092e0efda7bbfae759a381e5fb0deedffedfd0e5fa8f7abd9489cdce30bf6e228f977302f55262320ff6a3184fd7ed477b4889bede41221c11d47a42f56d)))))
(br 195
(br 183
(pk 5 13 0x19e33a1b3d8cd6cc26b3bb9d455e55e92f29edb8a75910b7f)
(br 201
(pk 7 22 0x358c1c16774f672ce9adefe47a8c8e76de47a96f2e82508a0e73c358a2aaf220f6c48c81081ae5fced881d356dfc8d733c34dc56c88a5cfa0ea5de2e11f5d41a4b630b7f6f2379035bd8e6adca68c21606e286e90dc8bfef86b576ae922cf7fe7)
(pk 7 16 0xcf0de2fc2b66ceea160efeda05834ff8a447f23d5856e9ccf43758adb4e7034e216c5a467df153628aa5a97ea67b5615e5a13b9367b34388bf7a9c23898a952e7d7fc613aa5f08d8342978619f5a5a3ac1a16fe887592e979115c251f1d18443d7322973e9899079a5a2d8c8385817b68cb2306e29d9c4069de28cf4b6922316939af09d0f85ef41)))
(br 185
(pk 7 16 0xc5a41aa381f75c3921424fed9fcec76d110721bad6e7d150dd2960d3211b3578447119c2c374a080ca2c9b059f70e4b232d952580b69a86487455e4b3d0dd22b7e016bf5224820a6714bc172e35b6b33ebb89e190576d2c1c2f24e22acfe7397b7f)
(br 145
(pk 6 12 0x154735fa90ea76f459456655e5bd49628887057b0054ede9a89f47d64759badb997f)
(br 175
(pk 7 13 0x3b071661f6f074bc97f26da038581eccfe56c5057d606bad086e96ddf12c1a1652d61c50a7cdb15da583510aabd2ca58a960d15691c31762a9786ccc87387dda7acc353beb7f156dca02c4db736af1d64eaccb319c2e90d89dde5986dbc5728a7aff41)
(br 183
(pk 5 10 0x7792cf33e8cb38ac298c7a59ea7bc85692eb)
(pk 7 19 0x7e7d1b50ba93aaac5a4e56e02eb538eb0727e1017fbea27a9d8e2511ccfd4bd7edfc554c166f89d24f13d4e8abce2678ad84fa1dd2532c8d9689f49623158f6fd264834149f9e679323973144f13227157f50d239d809885e3cfed68e2cf5257918f4be58ee33a92b2d2490d3455e25ec0adc9e82bdafd5e67a25c4f1db157bd8f4fa4eefd267a9d141)))))))
(br 182
(br 185
(pk 7 20 0x1ce7754d6e353d8a9756df40580b0d86eeee731731ce0b0ef4d417738c88ce6e75fb37d79e022733c2e54180d53018be382bd7f853865e2a33cd4556f9720baad82e1275b3ab74f3bfb1cc7739d6c7317aaefe7feb96a8162a3bb1e59fd8ab80581990182f2e632fa99e827f157b5b0f)
(br 195
(br 115
(pk 7 16 0x19e5552f598167f5976712d3963ef8770b6f4100bdf531eecec73b3dcf95cf60e2b31caad83402aec706839dc4f661ac3f55a45c7a6fb1eeceaeb2c702dd8eadf6397cf6e708fdb0ad8a8eecea5ec73dcb6f0cb694f8e56a243b39a65d2f83f67f3bf975642fbad53c39b2e8a7335d413acbac36de9beeb1a9edc9dbf937397fa3a7)
(br 145
(pk 6 10 0x6f077f073eabc3756cb796a8b2fe6476ba6f0db2bd0e464eb7a9bb1f770976fc2c76b637)
(br 201
(pk 5 11 0x269f0cc9e1a079ac24db334b3bf4a6767759a6278785ade17f)
(br 193
(pk 6 11 0x8450c8fd695917c2fc32187fdbaa56553c2056b6a5abfae796ca13b56caa4d6770c3fb3d0997998df599fa27ccdaf0957f)
(br 177
(pk 6 12 0x3335d3335de718f09a37553868de1afe770cbfc21beb30b73e106ad85a83f19c8eb39b96fa95327eb1f4df09a375071d82ceb35b1757f8623)
(pk 7 13 0x1675583f1505f2ba94637e8d6ea8556c5d4cd3c4c1676c61844342ea541f8cf4b759b86d54d85b9c4cdce14c88fc36d6b784ba0d09d5e0de754c7e8385bff58e75907eea2a6f075d5b4b8633c87d6961adbeaa1b90b5b15c3ab))))))
(br 142
(pk 4 5 0x13e2e7f6fd23ee56f)
(br 162
(pk 6 12 0x6aaf1cd3eab9f6106b842ea9b9cb550e48be1e94b29ed4f8f3f7cea10bf598f15868e41a66e92eb1a89)
(br 115
(pk 7 15 0x56d5fdea2e72023cd9d8bc31fc5c05bff509869fde199dbea33aeb5917c16ff8f3f86aad263ecc0bba522a4b5b86aeb36fc25d61071ab3e8d778361d245954d0c1f9d60d3d8d4eb5c66278342f23)
(br 105
(pk 7 15 0x9686a4abb7ae90c2c02dcfaacf62a277a6f73d42d45d74cbf8cabb3e5b05aee121ad8b96dbc16ae01676907bff516d4b0d7978617b6c98d97e37bec35b3d83d3c17c1a175b8603dcddbe716e19caf3cdfed2fe9a275781bbfac270684eba2e63d84fa127749b3)
(br 95
(pk 7 14 0x360db3aeba42b94ebdcbbbedeaf861ff7985d74b2c33215d0dbfd6fec708cf691ea6abb086f956643df54ea37b94a611bd02ea4aaeab66eaa52529aca11c976f56aa9ae193)
(br 100
(pk 6 13 0x1ce2eb6a06d5d954eeb5915a6dbf9fc167fcea90adb8614e7619d76ccebf86f675459c0b8605ef21abd2b30d)
(pk 7 16 0xb2721dc045d555e91a6629c21b849945673e10dc52cef38cc24be639daeaa6e75b170486d71920de712ca8356d745dbe18269babd9549ef586c7590d9534d405f549bc3c1b5c2c76ca05b9cbe2a29c1093f7afc1b5d6caf06bd865c3557e1bd9d24ca65c33d9e1ace7c7d5798e7b5d05a95a163dcec8e7c1faa8aedab866cd677f)))))))))
(br 188
(br 197
(br 100
(pk 5 10 0x1bf56a40c0bd92a39382cf6b396e19bb80623b61f)
(pk 7 17 0x20bf9fd0514abed8be7d149eb23b645cea9ee7c5babad8596eafe70fbf91121379deafca71dfc8ef99219bf8ac9f3586eaefe2396e276787cbe03d0c5d9fe757bd05b6c42722fec03d2b18ac2d6e27234767803e6a1bd59ff6797cc82adb634dcad460be843f3e7ecb631c2e9738933ebdfc896ecfde679917))
(br 210
(br 102
(pk 6 15 0x19286c60615753b866c91791142a353a8a3393ade1abc717b7a501633bd24f00aa2d2dfd4af31c76ecf)
(br 100
(pk 6 14 0x4b223da8ee754c6536abb6178a912dacd3e4418288cfedb45605ea9b25aadfda1cb87f4158dceda16a2dbd273914f0291575fef)
(br 187
(pk 5 14 0x7c1e2b738fa2fc2fb6cfcbabd5b433e077b7483d5e16e7250fbf911209b73fef)
(br 222
(pk 4 9 0x679675582857433e14db570b12e77f)
(pk 7 16 0x7b550fb6dec6189ed4e020b6d8e9083dfed5a090ab547433e03e8eae67adcdc4aa6178fede91028ae84fd88b9d3e4a255c18140a9baa6f68a2da664ada0f0495b9805cdeabe38afb6c6aef748cf2bc059f421f6f0562b68acf855bc956e5b63cf1209629fb54c179dff56291fd0f71c1e0ff5655322db3faac9fca61fc9)))))
(br 100
(br 171
(pk 4 7 0x17e03139655cccedc2139)
(pk 7 17 0x13c8d65eab1390e842a02af19b56033dafccd8193ab87d3c057aaedaab54d3721995143b93edbda68f605cf2a363952bb18325567e92a685bbb1de96d8d3eda4302f1990efd9cfd675044bbe0c6eec70bb69aaef7972ba24b02d9d157aa757023bb14f6326460427b178f619dbec8c563ba8dbe3353db4dcb94e6b0675b862cb56aec5bcacc460e9))
(br 177
(br 201
(pk 5 12 0x31d455e5e899eac2ed9fc552cf42fc6447fd1554e84310b0f57)
(br 195
(pk 7 13 0x584833b797ca328e9bdd6f99e24560b6c120a2f8f5373feae8e18667475b7a3febf919b817b3cbe6fbd3235b7cad88a9bd0ab232337e6ae028bf918ac121266d5ef8496d5ef23573e0b2bdc33223122decf3345)
(pk 7 15 0x1f6858c1eae296c3078fa9f4dd28ac9fe6af4703fed1d4da6ee7bb3e410ee8224ba124157275555ae61dfb3bdbcb7ed828956d759e427f334ab75bd5b3c6782dbaaaf19364f2a5a2fa66e7c67f09e6ae3d468a25279466fa50aa66e67aaf9996c550c2396f56af22af45c7)))
(br 212
(pk 6 12 0x2f8056e4042d5313aac551389508ce3cf0b6033e2b3dafc2c153c4aca62fef03ee50c955d1)
(br 102
(pk 5 10 0x1b71b17f63f8cc9e4456cfa38c7e353db7ff01547fe3337a78ad9e5f)
(br 187
(pk 6 14 0x3c3731cf0cbdd9f26af2bc4cc5cc65cc4e59373f77330b7f3f8ba4b3e0afe2f99e83970ef9e255e0dbc5b03cf57bfb79bebbd811e7c955d1)
(pk 7 16 0x1a7aba3897b90788ac92967713e78cc8d8f158660adc8562fcd8133efec5648c51bb3895d51d042661e34dec2aad44812d59ae3c2fd56ca6033045350bdbe7f6df08e0451342c8c2ed8299183f473d841514f7cf1ada858f2f8c782d0e7c4a2b13fabc6a1432fed))))))))
(br 212
(br 185
(br 193
(pk 4 6 0x5b076d4b02ab97b5ee2e1e4f)
(br 181
(pk 5 15 0x28acf0dabd2cee3ac4b67a21f65c29dc9e0ebf154cdec4fa70f61b05cb17)
(br 97
(pk 6 14 0x19b3d5982a7742e7d7773914f679cf45a43bd3d6227d722cce4c73d48e7b66b5bf5e5)
(br 179
(pk 6 15 0xae2cd982c9eaf33c9d15b4b0b611f3fadb4fb9444365ba66f6654b03ad9ec659e89f714004bcf8cf56d57459e7d3d0f8fac4eb277e89ea42138d59e7759f5b579b)
(br 209
(pk 5 9 0x110f86c6b0fb26d85ec4f0b03a94b6786cf77e053ebb8cf2d51e7)
(br 223
(pk 4 8 0x9c9699a9289dd9b19fcec56dca17)
(br 214
(pk 7 17 0x14553a9556b367a222b759b3d2cc8eb2557acd4b3ccfa745043b9ad790be92ce3557811f82acc6b014b1ad2e9459e2fbd87deb2ce51ed9e591454b7b2cbaa27d33cee3ea667e88acf5d21)
(pk 7 12 0x1494d384f3564d85eaad10584f44fb9b0f84b5385936889629b26ed896882ea6f603f07250b5154ecd8a9ec0ecf5267f594a7a37e5182b67b9685bd9d57414bf9796a8254f28a80b7586dce9157d77))))))))
(br 162
(pk 6 15 0x2e3d9542171ad3817ad475d04858591c65c235c7a8eba3fb43aac353975910b08d5d625154dce0b)
(br 197
(br 177
(pk 6 11 0x638ccee29c9255eaa53ae87eb221924ab86d8e7b0b0176c4eb77d02f6d0d66430fc179d077679b6deb7590f21af26faff3c85d1)
(pk 7 20 0x396aaa92264aa73eb7cae06a9e8b7c4c561aef62776ad6f6621ef5f915273ab66f72d6755d7ed58456e6ad5d9922ab9a4735eed5ad82139a72cddf36af01d9d57b7d558c59d0def0f14e8abdbdec099dc9d879b5fe389f136d45bd5e5bad9157056b67d0ae90aa89a4576c426a42aa914b70858f9b57c33be5))
(br 183
(pk 7 15 0xceafc0fc73b889de180b3da7d6c4d115b7955bc1f6e220f5b4a01e7b768ae86d5e8a078215f9eca9dd3c5ba6f6d45274fa7b57578ee36c72be9c27d14c777aa3b5154e7b57469)
(br 199
(pk 6 13 0x5bd0c5b573b15b0dd0bc1eaf4f0ec998082db43017b7ab01359f486169c004987e9f0bed975f47d43af08f1c1e04c975d1ea0a8dde9)
(br 201
(pk 5 17 0x1790739d745f011fb96829d9dc16034abf1d6e724f0a60f01e9cb78eb33907d76d)
(br 181
(pk 6 12 0x1c53abd14d677a52dbca416774b1bcd6a7355156ea6bd995dbe9216f5677a55d5f8e14e54048cb6f3127ed)
(br 193
(pk 6 12 0x16eaa0f66bf6f8f40b8d7a82b08796af18a0ebb2cfaafcd9742ab59430b008be5e4ee0b5dcb83f1705cee230502305b66b5e4a73bc357c51ddf69)
(br 179
(pk 4 11 0x454e0095d49515117ecd3d2db4b3af6f)
(br 191
(pk 5 9 0xdf5b2ceb81d6cd6ae4f01e5afc9eafa4e746af9c04d657435785e76442afe9)
(pk 7 18 0x52de12c7aeb09f4146175dcb8462b09b749f5dcdeb7572ab3e99d5b9f690a296f862a2bbb44fa65ce3a8aeda92badf7eaf115f86baa3b01442e4357327da55e77a28fa153e80c329ae152985d8abaff33071bc575df5beda195f9dd5f8ad5adcd40cfd42988f3afc3eae77a292d740ceba8b7b560d515bf3abd7e9edb49b3)))))))))))
(br 210
(br 216
(br 187
(pk 6 12 0xaf1ab3d3e01acb1dcebaff8cae4a538e8a22bab37f30b2537672ce03a2132eafe0d66b204cf13e8db5da7111aad427110357e3b3c3ebf2d83d39dccf0113b0f3bf89)
(br 217
(pk 6 12 0x14bfa59299eda32feba35d34e5235a923588aae2701b306aaf4eb37b2dd66351b01ae94f480c676e38cf5ba9688ea71ae3)
(br 177
(pk 7 17 0x27b8ad6f554b837462cb3c86b538c72b367bcacdbe92e544e0c22b33ec65b4451581ea06d4e056e2a7706f1b3d0c756b21b3c284ac6544e92ecf1195d2fbc833221aab1cdcf41eaeb52213a9f5ac238ef790064858546fd8ea7aa30673bb82b590bf1911189)
(pk 7 15 0x7fc63521a9c1eb36557b18313f5004144eca7603d957e7708fcd9dfb056fde3c2b79e01a88e76643e0f08dac6630287d659101a95eb2f1c31caf53aa1a2b7b35d0e5a96cc61163d561f13bfae77ec64c201a6eee9783dbebf9632440686523b9ecc1135359ed672f1c389))))
(br 160
(br 197
(pk 6 15 0xfecadeb560faa2ed53122353b121074dc08f253afa3cf80f65bc967075088d1c2f29f8845a542af0bea0d488580ef5fd4ff4484f650b7b)
(br 187
(pk 6 13 0x160081ac8d43dab0da2295e5f85aa69bab6840b22cf17f2f310adaac2f3f7977f53fd120a0fca488d404abdc4e33aa40c173e1b87829943f15acf5)
(br 183
(pk 5 9 0x12494ce7a2833de44f214a28db1c7f415792d69e9)
(br 181
(pk 5 10 0xa2d2cf1101678503b0abc836acef48cbbfb9f4e0182f17ded4f2c2f86dab3b82e9c7)
(br 199
(pk 4 6 0x1dc2b3b058353805ce0bcf)
(pk 7 15 0x21af2d5ab8b2225cb33eeb9d5140aee51416f23b89a404ac842e7cf2b42315867033bfbd53ee7056ac1ef50996440adc590eacbd080e7d64093eea1383a284e19c5677122fd38e0a9a47059676e70a806a288c15640359bc8775913489f52139dcfa701404ef4abd752c0253ea565ae9455e69c75bb3c1a95a7016a9ba8525d237f4a915fcb0aa9e967897b))))))
(br 145
(pk 6 11 0x1f70bf954edfb223b59add8d8eba079f595fc88f60edeb7326f5b894f01d1657feb1bc1ba913d83c2690b)
(br 185
(pk 7 18 0xc2273e80aa601acc36b2e6cd809f56e16ca1641950ab2e5952ebb2c1fb4b0bcf3dbaadc943c33a441e3db5efd46433ab15955d75ff184367cccb507e9755220c2b67e741b7d7f2bce0b3cebafe270a97c18eada4afe556e2757910fbf03c4dcc4bc2e68ae93d9b57bf92d5ea5acda9f56eb65c7)
(br 175
(pk 7 15 0xce9f5491011743b96854d6a2d2155dd583027a2d38e521f255bb1f28a5ab3e9905ae8d9796d1a83bf8ac52543edefe5fa713f421a8a419b39f5d83adc0925d9af7075b9de212dcee9d638effe74bab7a4217d6508d46cebc8ac4574d54507c5d62ed5e0fd60d73a0494a4ee32cb6e7d0b4f)
(br 155
(pk 7 15 0x36fea722c707038c59d0c67c4db4fda3d6c74b610b1474dcfb3e2bba159fc2d945f4f1dc0794e023383019f5754e17e3833f59ddeb98679bc879f59d5383b0664fda20337a4067074a5bf89)
(br 115
(pk 7 15 0x7f6771dc779b537c673d20e1029b564df3688efe8fe87f337f1d81410a7db77bf9dd2c770e11fed3e96042fa9fd9d83c95a7ba4b897d502d768f0bf65a99ea48b1dbdfccf4fb1d46a4c745fca89)
(br 197
(pk 5 14 0x787dab09084cc3eb28873a7bde35d2773f594554fa8f7a9ba6ce27)
(pk 7 17 0xba2a1f3d653b83208414fd8177c5676543cca03c1608564d9c9d0217af2079ed15887d35828986c9d593672582ddc2aba5fce94fab2e81ef42a760aa471f65ed589bd8e737cbeaa5967804f6d59abc7b6a5438ee0e1b036f6272a0d811647d076fb565f8673bcccad3859639b39db565574361546f23d598f6021785aea6e05de68b4852ce85814f)))))))))
(br 204
(br 174
(br 197
(br 110
(pk 6 12 0x1a6a3f0f60d8e5e12da480fb3ea53914f66559e7ccf1ed95d546b3996f8e706cfa44d553587d9f929b7c98decf591673b035362f12d7399ef779)
(pk 7 13 0xe79e3107ab8f5551147a65acf1659f22d1cc894f6af04bc5f99bb073263f646af1a9db6733a8603e673bc3fd56ccf31e69fa2565cd9cecb8c0e11cc8dfdbf4a35e5bf9b33a4f2d4157932d2d82287c5e39252fce4196c9f4909418501992bf196f2810adde5667c63352c8e6b6726a779e07679918cd5343d485e075b0fcf89))
(br 201
(pk 5 10 0x150bcec7aa5d4cb69c832fd49485e1f67f39ce3399cb1a921ba781d84e54d7)
(br 187
(pk 7 13 0x967c24320e72dabf358033e3286da4cbf050fb9cec7633b68300efea4331caae5e2de7926c0433d23bbf126c3f94875e5e42f6742a1bd183237518107370e61d85b38760e3732df5c6336a7c47bf052531830f)
(br 193
(pk 6 11 0x1ac726b6f8752755b2d798578343ea4c1437c06d874352e73e024df4b06c8db3b1f9cdb3561)
(pk 7 16 0x1db9d6c76ab6a335b79ce1731c83c37c7541f637397934d9cedd414966b4305256fb3a6438b625844f2eac2d9c1207bd613b0ce669290708e5b3d02b9e907a38484de4bd3d414ca42fc28607e33203e7535859ec62cde6fc4bf96b99f33dd4ed4923f6101557a3d9b992d42a634cc630e2987e7c98084e7aed)))))
(br 106
(br 197
(pk 6 14 0x20afc7b4845194d66dbe10418cb36b2763e864ec3e61077b07bcdeca765b3b5a8b6239bf37aaebc6f190fabc1aba1d996c0307db54c65cd5d8d6467535bc1eb3aae921ff)
(br 187
(pk 7 12 0xedcd9b1dafc1e97f1dd7efe6755efe7d763ebfabf363ebfaab411dadd5e5783c31a53cf322abde0abfabc6ab72b4f8c8ef456fca3f9d835b19f6e8a73570df3a0f39524266326ae766d4bfe37b)
(br 185
(pk 6 13 0xc75999b1ce23a69ce36aac2fa8e673c3bb9c556e823bafccd2148e2f1a8b7355299836c2aeb60f5f88e67e6ce5ec0377ca1f7f)
(pk 7 17 0x5b39268083dab555b39a422d87d23736faab011b9d5b3a82321cabcd4ec377b0637d54f69a3da1ef062ab013973c72ab1c821eae1dfcc56f809853554042aaa32af43a28306419f50ecc10466a8cb41abf3a030f5bd20cbfa1836541e5))))
(br 160
(br 197
(pk 7 17 0x18e62c70f367b2c8e4ee112eb288a35727711c4d9b1dcf5ef3ccdb1c137763acd20ee0c4dbf9e3b81b7d8e3bb1d6697e948969ce502b77084f6ec769b846b71dbd81feff502f3d9db5635a94cb5af)
(br 183
(pk 5 10 0x145760dacaf20d8e3bbd8185dea9f73aa2d2ba159f4f)
(br 199
(pk 6 11 0x1ca9133393ba5e39cb2775d92e3ba0d38cbf75579da793e413d14acef8784f815908c2fc7)
(br 201
(pk 6 13 0x2f720d4554bbafd6e39c5e4cd9b5d1a899e7de4e7186acdadce71c2ee5c8226ee2a9e27bb)
(br 187
(pk 5 12 0xc799707aacf86e7d15ae6a6ee39c9d8c597497bf578ee6107e0f317315aab4ff5)
(pk 7 14 0x84750b2318a8d546b844cf1e5e54501a41c722a7507246637e130dcc447556006ea1e10752d1dfaabc2b312fcc73c1c3711d04167563572e7071ed2bfdf091e78aa9292512d0dd2c1ee8a796ef99ee4159ce1077515417e90ceeec7eb7d9b1a806b5756e4100d64df3b43a2d2afc7))))))
(br 181
(br 145
(pk 3 4 0x4fdefeb7)
(br 205
(pk 6 12 0x15525dce783633181a782b8ded941c8363c9b6ac3eaf0694c9ec6bc867873c3eb2b765eb)
(pk 7 18 0x9f3d55042624dbc9569578dee6525d3eaf65a28ac05bc41148433aa7ddf3fb39258aaf326f9a9edc948525d2f313d8bc2f26403f0559276aef8eebf41cfeb0f6c4f5bf2c1b3a80d8f486cfe9e2b072a7f9a1de918a7c1bbd0db293a07bfac05299e6203cb5ba6bad9e14daf20d5e967afed573f0990ee9795586d7eaf29752162a3cf41099e78083bde3)))
(br 83
(br 97
(pk 6 15 0x82ba758d4559708641d6ed7726d6e659546c4316177973ac1dcd85230673faea750619d5856edf5cca32e2b1920b9e7b28a946fd757763bfe3)
(pk 7 16 0x25eef846718c7d46b1a93dd45784aab86b0ca5286a7bde6d67b1b08dacf32bac2cab2a4a796d143dba3d275cf79dd8d943dbb0beb2eaaf492886f439fbd630839d4f69e60332ef4a5b86c0d84275d54bbeb87be27abd8db4542b4928958eeb3df4eb01f88f0c4afa222e2a8e6351dce352a530dbc2ce7a1f5830aa8dd56efd9f))
(br 185
(pk 7 15 0x1d64f0720a9ea7563d8588172e05739c9dc1dd4cf075e406903baf596af4ba3bac8d4540535947aaf4deb7d00985d4983d0506279eea86af9700acd0c9e03727feb627d05e0ab701437f39dfd0c04ee669062bc83e2386e7e836773cfe05d405c262e7011543a4c7b7413af2d5)
(br 145
(pk 6 14 0x529e6f52fa021525937821527d25320579039f68a72439a0cbac7598320f54bade0d3f3a0ac0eea92fd4cd07eb)
(br 205
(pk 6 14 0x55bd6e6f9559ed8ebaad0eca010bd6e2a729e3b0bd484aacf672af5bb28ae116534f63b62a5e742f06cf5c83f6767a0355461b4d3d83b9e79e4d0701b2ef5795ee79eb7eb)
(br 97
(br 175
(pk 7 14 0x656e598701acd793bade901a8ac735adf08b7ce9c82b39626a27492151cb3b1ec4cabd3c30bb39075bdd156d018ad2af6f41032edb526c2987f29755e17839755e1f5bd210b7a3e7595be0e9deb)
(pk 7 14 0x28d2f3587cf40804d6775e42fa45d02af4f1bea39a4eabd664feb6507d4d275bf429b877d5a0882a37a35cf6572519ac9bbe1f33387c04e4f6eef0edff14a58e76a6dfc670f82b6f83a93d023d15b083a6ee6e83dd58ec093c1f3c034807aa0839c39efeea91803929807af73a9cb6d2d07d99c1c049ea6e8df0fba866ed077f3))
(br 209
(pk 7 16 0x1fb0e4b0115b79352dbd2f50659adcedccf6c70c8e976da290fc37085fc2b66c73dadf7cbe6aceceeba0217928fa770ca7f2357d9e113abc9ac4b026989a7f3c27599cd626bf3d4cceeca3fcd4a7f14af25626ec1d6e9b0c520d6fcc5ddf57e3f5856c797708edf45f4f)
(br 195
(br 175
(pk 5 7 0x75d616f9f5481f9aaf7f37cfa4f76071335eb)
(pk 7 15 0xc78cf51cbe144db4564973fb3b1dcbd8fdfea1df5053d0efa8af7cfa8227db4f5d77c4c82774637e6b1d9549f574042f874b14ef86c9d5dde209f5753c4fbaefa9b3ea96f0ff5a537cfa27588f44c5566fd1f4ee17bd8046ba285f4974fa17a792f3f5c94dafc34dbe97b114db1733d7b3f4de77255d2b2789b29bebc7a3b9ad33a7ac07ec562e6cba6cfe1))
(pk 5 9 0x7d0aa96ac1f1dd7bede2bfad493c62ead49bdfd4f583efc3))))))))))))
(br 197
(pk 7 12 0x26bfb79fe9733df459835743ce90dabdf1f53f425998eca4f15a537cfaa127a8c327aa137a59f37f3c19be26ace95529abd242baccf4c82bf833eadf1ac884b9ed5d5e27c1dbe0c4c738333c1dbe267ed1bab757acdb)
(br 187
(br 144
(pk 4 13 0x1586ad8e1b98f5092aba95cc5f6f63)
(br 171
(pk 3 4 0x14ebf3b59)
(br 183
(pk 4 8 0x949f2d68caa2b757954aabfdc5cf)
(br 201
(pk 5 11 0xae28becf578b65418e7a96c8b101f30ea4ea2c9b5be2e311b3)
(pk 7 15 0x16c99f45b31d1cd8ab741e2acfb3978209cde55d465568acefc5d617567d9ad86d899e5f062108379dc272d3101150ef8436aaf14036c550277038cc35b25ba0fb1cb64a4b4cf636b0dd133a252192b9faafc1e886612ddc56330a450cc255bc37566b21a535dcf2fb670618d9b3922e7cfc5433b5b8beb3af)))))
(br 142
(pk 5 9 0x3fb1c060660d97fa7d2a19d59e9f05f523b569a754dc065a53fe343c5)
(br 157
(br 171
(pk 4 7 0xf6a904246978cafccea08359)
(br 201
(pk 6 12 0x12f145ba7f148e3866cf01fc50cc48cba9106ae033b570f5981cb5fd5217aafce0fc50fe3)
(pk 7 19 0x1d4b537d7e666c5c6ce8558cc8398153b1c7cf50d6c677d3705632050d06e98a73ceb1d7659344aae65d4b697a90cfa219fce77ba44558e614d26bd1907baef85b596292e337e6abbadf86489331d8d8abb2db3832b8455c1dd754b1531528ae0e1d98442385cc973aeaae960c127276ae39064b8e15d9d2cd36ba8a5a859f679b)))
(br 164
(pk 6 10 0x5213d3ba6afc3d084ee9a193fb9db6a3f6129b955b2e289989a5e36029ddb38fa138adf7b308c3bf34eeb34b3df3)
(pk 7 13 0x1b3846897514967b3f48aab3bce0780ac8d9cf4a4709aab7c254e72b22f85f5b1ef2d0109dd94e7143f09a7d59aa34ca739396cbc6989e28fe126e7ed8f30948fc9dc5090fdb156796ad9ef9811ce4ecfd8c8d34beea20c441bc23f135216ac4d07915927708baf52f396ac1ec4ba4459847e267ad5f30ee2677564b78a22cb4e30acd9d50fe3))))))))))))))))))))))))
(vacT 178))))))
(vacT 126)))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, true)] (rootF 4) :=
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
(vacF 190)
(brp 198
(vacF 198)
(brp 178
(vacF 178)
(brp 96
(vacF 96)
(brp 176
(up (br 194
(br 110
(br 197
(pk 5 11 0x2b89a964b721f06d9e6860e1b3648a9286fb)
(pk 7 17 0x9452c2ae64aea0557cf8887434f1fd3e5575cc3357072581d5b423b481c0e27450c1b06e48d4b1ce35e60ec71d038969657fae13e721f274be60d339d426dfca53e09ff221e5d49d8f4d5d062ea68393031d01a7c3e1d072bbfdd4d3507c1c7a0e3a4faea9c18b40a1d13bfc3110fa181b97d80d0c0efb71))
(br 175
(pk 7 15 0x3e594fb37ccbb24a2a4c2f8495216529b52e8b150beea733eda6cd3bec4ccd7d6f127d789b89f37f9613650fb35a9ffb2a58e897fcf58ef965119b27de9b25cdd9499f5a6b88df393d1187)
(br 195
(pk 7 14 0x53d02527d84d9c5fc364e1f0abf8d4444e16bf933685a4f06cfaea94a962ea78f5f246cd1ae9d66fe4f264b13c5b3eda0d9664f168fb0e851be16a66a72aba47a6d252f93d6d22fe96f6294f9387d2dcf3)
(br 155
(pk 7 15 0x52e2487404ea0d4d44f92ee50b49baed984b5942d8d4f0a7169127936d11ae61bd913a5cbd33848a11898341d134ff4d1eaba312fc4d17ff1117ddc85429f350b89e53b2b98089c9e9bbe7ac6bec3d6fb6536fc39352c4f26e97c16d077dc5f1d038c852d9b234e232680bec7b0f73eca81a5f917c8f726726b7dec0e4f16a5de408c557ec841a0f27be45e9)
(pk 7 15 0x2cd34e70929acac70d89f5f8bbf9c953391b27a4d9655d712fce2aa06cfb49398e71ba1bcbc31dffc43ea2fa93d2713da6719b3d39739f2959b649d77acd97532e0502717f1c76517e27f6c8bbec39bf4f9e98e9791020dcf7645f0e071f)))))
(br 196
(br 188
(pk 5 9 0x9f44488e1d01244a3e2b652eb1709511f)
(br 202
(br 192
(pk 6 13 0xeed37f0f8e6cb930756874443ec5fd4b1f884d5d3ebc87cf1018ea27652c6e709fc0d10ed)
(br 210
(pk 6 12 0x29ca25a0f09a7b84d5ee8814d6aedecac75323cc6b6e08b6b527ce631f39cedbd8d4a5877f)
(pk 7 19 0x9738cc89feb819bc707395b51a8ead436a9f74d105b612a92b6e9adaa2ffe2220e7391d5aa29f63c16d8121dccdfd421987fc45f9285a7a721d0fa2c7bff4ea64b6f0ec8adbf934f83e96f622df4f33583111282d110ef37f4bdab064c1e439c41ec743fccec5725393b443f4c28ed345433f842738a6a5e3)))
(br 98
(pk 7 18 0x5e13b8ab9291a0bd1a4c4eda13c4fc73974c16a68db08b5ab8288b88adb1e71570c745829c91e8db2689dfc1b1b79282f2f982f93a592b6adbfb1a40e49e4a59d5c151a985f6c2e1c7f54c25c4882888285c4efbc223dfcfedae0d4c9eedf1305653705d361448b17f1)
(br 90
(pk 7 18 0x663b6fa296260fb50bb0917619f03eddef57bee962e4b0e3ec1c9c9081c887dfc28feeb4c46286fb2a6fb9f73e1222c74b0e231f62aaf4b7f07178035b0ae98bd2da738aad84917f7103bf8b557705bd11dbf890f9cf8d498fd0d6cedc5b7ac22961d4b6b9)
(br 110
(pk 6 13 0x888a975b2612111f094b050e1173b28f89c142f7d9da93889f07170fb182e7186b7d6090fb9)
(br 234
(pk 6 12 0x388c93539146b511d111e337f6d04c15be12238f8e5490977f1c416d8e5b447259a8bc264fb1f892b6095611ed39f05443e22961c055aa214fade481f7ebec13f38fb0f2157fc117)
(pk 7 15 0x7f08eb62a0988e3e6d38ad84ea5b471153b3ddb19bf8bc45bee0e3efee76d3889df63ee11c15c1255a2e71112a121b9ad9307cb6128a5870edbe7c3e7f74df72d335cf83ef77d80f44ed950cfb635717eb512a1258722c9f50e36f915b27d63ed8cc7fcec93829f74d5d7e897ee763115beb08c4a86917)))))))
(br 202
(br 195
(br 184
(pk 7 14 0xb61102bbe69ade6b46d21cb56ff3cd8cbc8b4d67f0b5bd2c3e364d764c5bda9a8d4b0f9d98c3e966b6d4597ac8d3b321db37ccc55b0b8db29adbcdf1a3b1f4f1fc2d175b223fdb85a456f09d99b12deb71)
(br 182
(br 110
(pk 5 9 0x2596e96456f1b782677fd3e367f223563d553fcc4cd9b667733b6feb)
(pk 7 16 0xeb0bf08ac8456feb8c24922eb35d7044273325c8aa1ea6a5b8d4be5d139da4d92cccd2f4fada86d936dbcec775c4e2f816db9ad2c89dad8bd4c22274b124be4378c7a9faec4f91daee38afe2ea7f269e22fc45f7576a9f4ab0a6dd2c8f574c5f5b095d4fc42273f89c764d4a7ccdf58bf3))
(br 187
(br 102
(pk 5 14 0x1b3a86c2e1d54c9d771abbe5345bcf848374aedbc22e9a365e13aef7e1)
(br 117
(pk 6 14 0x7bccea516ec4e9ac65b630fa34b73e8bc70dcdcfe9bb339dadac922216b7bfe3126c3dc3e16be58d5359f24d0fbe511366e6b7d9fd3e2e7b1ec4b71c3616f3)
(br 186
(pk 2 3 0x44c928b)
(br 154
(pk 5 7 0xdec96531424ae85d332ee382705c217092ba2d)
(br 97
(pk 6 11 0x5d5ebacaec1ee8b1695eca47c4258e3598cd6ba88be4bddb7845d35d6313cbc826b09d3763ce9)
(pk 7 20 0x51ba7cd976f08b2f2f57b7b98dee6fb2d436caba2f83f57f8a84267c46a8f9847992ed61fe46bf975ac7635b16f46d182eba5b62369987daecfb6ada2d8c51d225a8de66bc7022fb532ce2712dcb8fb07ec5625b310945b9ed08e3e08b4ea09f183f5724d84e8cf8324a22476b705a8d6f7db170df8c689f6cade37))))))
(br 197
(pk 6 13 0x1740f7622fe5bc6ca0fa47fc6b7b4db7e636ac6a63968d4d3b19b44f6d5a5a379b7b90c68bdeca8de9b15747df21be696ede97cfe4ff4e25a12da4b293)
(br 177
(br 179
(pk 6 12 0x6dfe8cdaaa2706d8e767dcdcc53b132f6f4d14675e0aaa5e820d9e93a41c7e6226dead68d)
(pk 7 18 0x1790bdf6611b25e8ad844169f98ea62dafb35b799708986c244bd464eb7359e276368de7fc22fe156d6e0f3b3f9d8db7aa69984e4aba76de9a647fc6dedab6539ecbca3cde9bc9ade36b735df985b51aba4a9ab61391358f66b4dc413d84d9693ad5de5928de78e2a64f38dcdfc0674718be17b6b7255d3b6f05efeb676ba362d))
(br 156
(pk 2 2 0x1ff1)
(br 179
(pk 5 9 0x76b716a5ee66107d51d4885aaaf1e627f9db57ed)
(br 102
(pk 5 11 0x2d3f86c988cfb2a352c25269f0def2dd95bc4adfb65e4b6b57)
(br 183
(pk 4 7 0x61315706ed8088bb4b)
(br 181
(pk 3 5 0x2dd3425275bed4b)
(pk 7 19 0x6ff97f5196d85feaa2dbe379ed370ceaf7cbfbecf9c6b6f425f99d8a6b4b7ff911096ef7df308af335cd6cd74e2de68dfd56d17f3b4092e68b13bed8a973e7f6f4cc27578feafc6f96fda13a924c633b0fbe40bfb7a5f3538b47f7dbe4aff108e5784b5cc5a1f269f266b696763639a692aded03bcc358d57b19304edd347c0413c6e6df15581441f6bc7)))))))))))
(br 192
(br 110
(pk 7 17 0x74d95bc3e355252d90fb7d7067fadd5ebca904b6f34e05bbccd85ade4cc47f18a727a920ff251d3a60af13aba627392f24ab6a0a664b874753b66d4a5263b131f4407bc58f4defd5aaae6c62622aaea50f4e5e534e0d5daf5df0e871e26cc97456e76ca13d7b79975367a320f916fc64c44f62712994f37c3d2439c9c283eae0e776e7f1d17)
(br 210
(pk 6 12 0x2500764f5164a4c13b7aed725a43e25630e09eaaeb792b198c4eaf16cf94bf89d4ac60e82da6c4de520f8c9416cfbff3)
(br 90
(pk 7 13 0x9f0763131281c366b9ab7a41f8d117d55c16cf9c9d82ef18e9fe73be43e9f3eef9d35d7f6ca344fef7f5dc6ae2563a798442141fc7d5466fae0eef8cd81168452ba9634598d2ae459f2b81d351adfa44ab442df0ecbf9a20dbf90445f2fea5b798ed765e4f8f81685fcc8ef39be46b443e5356b8dafe0ae0a7f651083c887f1b1)
(pk 7 18 0xccf641e8bf8d945db28ecc806929078706e3506a93688fa725c59c0f0b4d5f23e4d7f0506a3ef901440f4ba341bbc27d1050688ba6fa8b92e6f1f07d543d7148745b26dbd1a1f7f7c84f20dfed16e991da270938caefe4689d5dff9084d1afec1e5ef9129abfea980d2afa1235b5483916f32ab5b2de459126a5da83e31d))))
(br 188
(pk 6 15 0x3782f866dff1527f8f12db192809d4d9dcdc1197fe93a9f4cc76dfff21f27d36e9fc3e2e27)
(br 186
(br 102
(pk 6 12 0x1291eb6a2b928dc15e24ab6fcbdffa6b0efc5d34d0deb4a4ffd4bebab478a6baf391c647b1)
(br 97
(pk 7 14 0x19955b7c2d758d9c775867097de69134f53f30a6c759b6d57ec84a906e9e7fe967cb5a4d3b5b29cd6df4d7015139bf8482f892f07c056f283e8f537a09bd9d7f22711732b574e337c8ab8e6454f6eb4d6dec6631aabdbf6b9)
(br 145
(pk 3 7 0x28d4fcc5f0dbb6f)
(br 182
(pk 5 8 0x63dd475427ada1204c7424275bcc1270475fd8897fca16de982e7b734bfafae3)
(br 105
(pk 5 11 0x3abc4f10da91e4c02e2d4f4d0dd2f9b786d296c246a13124e08b8ca453498ee3)
(pk 7 15 0x26bdf36f50930d88ed0f87be6a5b426de1b6da9f8805e74abc12df57d68d4e99146a5b1ea307543d5b4f49db3584d63936dea1b29a4d4f5ad3d36890f6da90bc5bd049a354be65b6c8e7b31a1f012296f78c2d5427a2f819c75e20ab6959211757b9ff9f6496378c98b8258e912697f3036ca6b4de5a229a3394b6dfe3eb))))))
(br 184
(br 210
(pk 5 8 0x39dfc57feb6e7710f84f28a3414e2feb62d)
(pk 7 17 0x1ccf7143a35fcea125851ad97b115ba3504f125a2da643e0e76503f5b544e52c76924da243cbae29c436b6c5b55570510d94438287dbce436a717f7b65291d433de58d13899ae01f1e2abb7b3662bf8b429f15fd10cd1a96f600a9dbd157a352c3332df65a4816b7a6bfa2da722237c8ab5d5421d69e10e9cb6db2965cb76f6cff5f866735c3fd3))
(br 182
(br 110
(pk 6 12 0x13dbd96dff91011948b7a6ff4f9a9fd3ea164763c65e3d3225c4b436a4d90da9656ce1ee2ff59bc779476f6e9a903f5a7eb9e29ee121d4fdb)
(br 105
(pk 6 10 0xec471ae8ba3ac7afcec26dba9d46bfce6bf5b7f2eb9afdff19cefe107182296f108d96d8cb64dbee6bf7febf1)
(br 90
(pk 6 13 0x26d2dee42e9d73aa8d749afc1b116f3baeeb3e2fdceea769f456c493e13befe292ad70bff2b9c92887a62ef39dbf92ce49443d376a11d1f3)
(pk 7 14 0x894b1d2f15f1d4619d742d44745507915f88d89766d7ea44e9a07cb238fff53aada7dc139c75427053ea1a98bfb75735ff0fe4d2f57ea9f7047faeed433ae8ef30373daec6fe57e7d62e2db238c9d82eb6a1298f2889))))
(br 106
(br 185
(pk 7 14 0xfe65174b79bcc5968d09c65bcea1d2c5a193d1c9ebab0e663db6abf7fa45a6e084707bc43df14667d10642d5b50d4b2dc525bf30bd7f45ecfeb6296db68e504f8a3d192781d3e323583edaa22d7f17)
(pk 7 13 0x1fdedbe290e274f83572d9b64ea28d3785db28d4b13910893a692b783d75ba7111a9adbf281b45d2b707038d6df595dfc942e0d798386ecb86a0f6cbfd0135a2d4ecbd7315e24fdb7fbf441a9d61dcc0f4a9cd6896e35ec4436dab75b11ad35e53fef4f))
(br 205
(br 197
(pk 4 8 0x1ce3573656f29ac1f3b5b17076f)
(br 193
(pk 6 12 0x4689c1dfdb4bafe1bb9aa994f7b41cc6feba4c444e331b2f04cd5fd1a4a09a6a25d1c66b24b875dbf2d9edb2b7af)
(pk 7 17 0x7f7aea352d6cd6ae22d112d92afe77f37eac988b687c61790df3617c92ab07125fadf805cd8924332ab4cdb5fcef78c61d6e6b17dbc5a32e143a1bbf9ac0d516f266b1784719af96b3623b5ec270051ae4aaf45994f06a8a58780b55e9ea744334b722b5b53dbc4fabd16dfb719ac6b6f1da2cd666be5)))
(br 210
(br 197
(pk 5 11 0x5bb641c073da7b2db7f12c36b76cb2bff3b561fc607630f)
(br 181
(pk 3 5 0xd68d725e37f)
(br 187
(pk 7 13 0x3cba6fe32237e458287d7eff5c7d27528943e270ec958c4f6989567a98bf3e22de0ab70dc944c4ebfafc59d6e2d07d76ae3621797689ec519883a27b4ade049ccd8aa3c653af205c62d7fe66288a344e9981495b2ca2d7f3fabbb5be10295316afc74d8fea62fcfdb)
(pk 6 16 0x1b0296af46ae910f8883b5bf811c2283ab5ccd8a14270fbd258a7a52c9cc84f3e07518cab44e076af9681f0e277a7d2935988ce3ecf83e362d11fe03a37f8cd90d8374e5))))
(br 110
(br 157
(pk 5 12 0x4f5b82db2529b00ba8c64a7765a4c1f2563bf97b7dd6888ef4b)
(pk 7 15 0x227b655546b65bf1a9ceca708e5c61bc71544c55a306757a75213e93a5e36f078c60f65c51b2b554facaa70d88b9d725c7a41f7f2bbfa5f32450e625d79134d4b443f8dbfac0dabaab07d8a9f07c11cec3f2f13e9aa9fd82f894663263a88b69a89d86dedbcad6fca117f275670cd7fa521b5681319ab7994f))
(br 90
(br 160
(pk 6 14 0x568eb3b3acee22f393c82d288431348fc633797f339d6814984dbe1d10cc734428b284c3b5a00b2d2a7dfe993e92ead138d09cb1ceb89dd)
(pk 7 12 0xf95c6b1992dbd19f07c168169d94a9a7a5267f27c1dfc14eebd518dbd2d13b6dcb852887ebafeb4dfbe29eaad36475be8d4b135fd2f18268b628cab28d5ea69ec7014087dbeeacf259e5e8f308ab422ba1be69a953c443f8c233ea40da45b4c1f59dabc7d672575687b1))
(br 185
(br 98
(pk 6 14 0x9155bcee989d5e946a58155c4b7a63823f050235440b5d34dc09671ab1ee82745d207ee9aa82b330dab82fe8a587b23b779fd2f57b7b239157ca4b4bc3f5)
(pk 7 18 0x149ed2c63fd7462e6e9a21cc89eb33e2aecf83db2db1efe31512e9f45b54b288b2a2c6a221ee8b63930985a961d3e6d3332adbfa8fed3fd56fa61d46625c4d6d51a9ae8bb3e0f69c9719984917c9a7c7cae1fa1))
(br 193
(pk 7 17 0x2ff17a874721d4a22f88a97b655d0a9f5a51aba944f110efe11d5a4bd3e07ad7bae3aad30e8d9191ff55a61db2d44454bdaeb29295b5f3615d3f6c5f45ad37f5da55e366b3569f5a67b4693ead443302a9ba6ad3405751a94013ecbebf3)
(br 197
(pk 5 8 0x3e249483c9ecab7ea0e17c360eba25e0e8a7b2db)
(br 181
(pk 4 7 0x6d2c1d4853a2275b87fad7)
(br 199
(pk 5 9 0x4a96ba270f9acba1f7f2557b7a794ad94bfed0fe532bfb9)
(pk 7 19 0x29110fef0bf6ce4b6df5c391f73b156d2d7439ac04c3a9ee8b443eae1cd6dfd42cfd542761d08b33a575beb86f5a3b7f20b782ad86e27546f53d72e6f0532eae1b9674a2732390afd4f55b25a3032d4bd10ff55d12280a9e93daedb14e8a6809aebb7f30c8743e265b5702da5b2f2ae7b9786fccae1f73ad35b7b14f)))))))))))))))))
(br 192
(br 110
(br 210
(pk 6 14 0x506c3eae0e637e94e6edc1f2f2b70f83e309e024e19c9f0f06862d1541e85c45d6f1f3500f0f9383650d83b7b658d0c270f9d81adc1f37d6750719051d)
(br 98
(pk 4 8 0x1350c0c067f54dd6dc6a2f3ab1a7ba227)
(br 218
(pk 7 13 0x4f94e3e22156e6cb7828a79f27b95bb7decd96f1bc7f18b40f256f8d81e49ef1fea98fedbc4edc7c881f233ee4180dff4d094d5e85cee2115d37aea3499bc3cd08f9c4d49a35188fc3)
(pk 7 13 0xde076f1696e8dc73b00c336ca18383e7dc99b397f60ebab73f4ee5e37a6e3dd44de4297a35d79cecf175dee5a67743544e3fb07978cb44bcd7a6f144722495511075d4dc6139d8303c365111aefeb))))
(br 210
(br 195
(pk 6 14 0xf90dd1637dcff8abee8b1e2d9c2d17ceccbe5c4f146afc4e4c2652d3bdebaaf1b2dc36c6272543651f1cf7abcba76af17c71de2d9f13cabcd420f252769)
(br 115
(pk 6 13 0x5d73bf89d1a766f2a8b451b9f82a73643eb75dcd916f719e294ec9838ed9b4689c169db8cf8e7277c86e9)
(br 187
(pk 5 8 0x3e3b0ddfd4d706e94fb87c7d4a0f8d71b107c1c13c59f41a2d571ac3)
(br 79
(pk 6 14 0x2645b36a72ed5dee1aa2d5e270e87dbc9f0fc3ea0e3fb8d722d0dbebafeae0be2765d7f7ca5)
(pk 7 14 0x867a62b4cea7adf3fb1d711a9551a750da91d274ba3e71e75f95e1f315d6f070af2749c3e0fc15d862d234d9aafe2a1c13f54fb3d419e186c9a9f92ea95a6f90f83b65d8773eba1f0752944ff057edf46829dae8ef9d49f23e83e355d7414ed4d57ff1)))))
(br 90
(br 98
(pk 5 10 0x1b488fea7e488e2444d16e9f503c8b1c603d2adf29473b8c3)
(br 175
(pk 5 11 0x5a1adf7f4587fe4f97104fe4b707b29ad75c58bac647f90f83)
(br 105
(pk 6 11 0x7cb691388e26b5bae954d7cc1433f20cd7e3f5ce673b23856d2b8b3abfc87c358f08d289f0cededaffb25d9a4f220f87e3)
(br 195
(pk 6 13 0x292afcc8467df2da27d4a7a6b6e5c5dae9b545e1f519340fcdd286c99b5f3be7cb69c4b739198dbd43f91cba712238d2339fc3e8d5d9bf3)
(pk 7 16 0x1c9284fdfb37cec945a28d03efae846a691268beaa3520093521f65d2ab88bae65d16ae97f532190449a2faa8d4abe3aadff909b7dab65c4dcb83b99f2775b5d8cc62f9f20a0daeb7ce9f263b56945f168c6aece85a8b443cf9256d1b1786cf35fd76f9cd35b2119fd9dae2f71)))))
(br 100
(br 98
(pk 5 14 0x8d436fa2d5e57a1cd5bb7a9f9296d448b226cb6a853786a4f906e2430e27)
(br 175
(pk 4 8 0x38ed37a853dc67e525c0e3e27)
(br 195
(pk 7 15 0x14b83d49f51a0fa25f89d5f89cbd488c1f150791016f0a86ea79a0fa7e30ca7c447d4d7111363d951a93631ef72a89b1eca8d1f62271f3bd8ecaaf528d138693e46bee23bdd57e5b54f3)
(pk 7 19 0x378ff8dc46a8d57811fea5261bb9b7c5381c3d2df9344d55897e3d0e724d51b82728b9f1177bd1a3e390b4559d3dab826f6ae7ac74aa48151a27420de7b8376ad5d54aaf4c98fbe558b37bb1e704b3a7bb7e6b10d81b9f52a78c6aef67f3b46cdcaee4a58e4f9efcc6f444535953745e31ff9))))
(br 98
(pk 5 13 0x7aaaa9a6abdbd6e62a46403125fda2c936e2da27)
(pk 7 16 0xab3f5d1a4a33738f4e64aae63c14f704b368591d936e73252495ae7d3705fc7d46bfe3f6d739c7ee25311ff93e5492910b1736d3782834579bf2dab7ce9c4de2d37b69c61826cfe1f4a1c7561360f868b1b3a6fe22df7468fbfa8494980d5d1f9f52da71062f128e4c4e087945ef06ae8bc4ee792e092fee715cedb21faa4a8d3efcb9b689ed3))))))
(br 188
(br 197
(pk 7 17 0x1f016a7f1abd4d8fd115d4945779d6c64a22ff8bf866a5b419b5b4dc6dfd5be6f910353935ef996e92035b0eb126da6f77f61d52642fe3f57f90f9e0b378c1e86aea4cddb17)
(br 154
(pk 5 8 0x399d588f1455b975f9b3948d3173b657e2e365745ac765435f93)
(br 210
(pk 4 7 0xfee723c47b9c74253c7bf9)
(pk 7 19 0xb6a8ba8477f17c5eb6025d5bdb28bf8bd942fada867c222f26221286aeb69eea1aa04e4a8b45958fdbd0dfc48277f474ca784a07352e90956e43c7ee6198b716b9c33deffce7eab644e6ae27926abb293aaa16955b79fdc2faa6c7adb6b735b7b1a580d3f239a6afff9bfeeb639edbfb1abd223c0d8e6344bb1d49035d4f59895b2b316b251f1))))
(br 90
(br 98
(br 184
(pk 6 12 0x116da04544561443694d9254ddba5ff19459b29a6b31fd74659a91152d7fa4922e4b88bfb18660753c77110c9a95bf9)
(pk 7 17 0x1f489b65fcc621adba97cc8eeb533251153e6eb37263263f0cdc1648caa6228d5b4f0b5b6b7a6a95fffc811a2f9dd4e6eac606874eece7e8c6af5287cf34537ce8b65e6e4332fe2bcd9cab353ce8b008b6dd6de6b5d448b022f4ea9162662fe7d73327af05c457613273b8ba61cd959a4508db7f436cb240ea62fed))
(br 88
(pk 7 12 0x7fa696a58bcde3ee76d15a734bd5acbf50526012e34db54637ffb3b7deb6a849d6a55c699299f93e4fbba647baed826d75ff984dbe733fbb37dfb6e73f909a5c17edf09d746ad71)
(br 110
(pk 7 15 0x29107b1add2d74329d8f910f28842adc5f4f1109a4fec442848ca3c2865ee61355d34fb881f6ac36c5079f40f0631b9a2baa4c6b97e16a210f2fe2407766cd39beff9b862e0f9c5ce8feb39)
(br 184
(br 210
(pk 6 10 0x64aad90ca2c4c376ee21ed10fb78707c7f73b745b88887dbc3f0432e0fc8bf7f4f923d33e7169)
(pk 7 16 0x1152da71296de6bf29df0ec4da1936286d8973882a2388ad38e3fb89cd38334338d98e2366d48a6d50db1eeb8c876960dceb30dc3f901d17f7c9f349c4758e5951a9623b6c6ad0cd19ce1bfa0ec8b6837c9b61f336dfa2f8224220cc8933bc91f))
(br 182
(br 197
(pk 7 14 0x6f80e2e12ecfd07e88d340e33c17feab78c1194f34594bfd5ae3b46afdce124f84996fd198d5d944b69228dbeea325bfb96d9b45537f170673b696c7ea6b3cd1fdc735f9a6a3442032639f1f069b1ff983d349f5fd72fdbeb388d88de0e35993a746af1af292c2dfbbf8bc3)
(br 175
(pk 6 13 0x52d4f838c89859694a7cd8c641f823e5bcf9060f32fed60bb9d7451ffcb25ce6b5d1b63b2877172c327f6b06230abfabd752d958e157f4d6ba3)
(br 89
(pk 7 14 0x2b9054676656f3e59e5952edb1d69166381be58faa8c9afcba44ebce6f0d9ecd6062f3e117f43c893e4256ebfdf01baec69a3b59e7dbe26c4ae4b6fead4906cf612a4b19ae2cfb84832586d6751f3)
(pk 7 15 0xcbb826cd77f7cb99f2e75a25b829bce8cd94b734d622a6f8489a95793e13f74bcec1d7412ff5cb6a3f3e5ed8e9bcc3bcb8980fe7c4d881f7c0977cc039f45b7dfb4b8e9a7d938dfcfe7387eed5d309e7c1b7))))
(br 186
(br 197
(pk 6 14 0xda636f525ccece6a483262a69b9353557eae125732df3682a936cd555b6f96c0d94649b1)
(br 97
(pk 5 8 0x9b9b28d1563997f37dfdcc268b06b337a68bf4fb463b18b69)
(br 102
(pk 5 10 0x1d8552a7b194b689ab46cc6278e5fb686dbd5d8e6b7cc6056fcd626f6fa5c3)
(pk 7 19 0x1c1e63f97c956c8aa68bda0a1344ded6608f1f9b79be8b1ba44417b1fb7bada2f687c4a8cc614d8462ffe7fd07eb4f6995370526c453bd8f2e136f87b2645ed119c9ad5eb42096a48c5aa8cc93cc3111ba6cb8c6dc982fdcda8b0fd08c6035be612f3acfb41ba4faae139bcbc4a26fd55a625aa7b195))))
(br 144
(pk 0 0 0x0)
(br 197
(pk 6 14 0xa1f3b15f0d8ea9bd2c4b864f5746b1cff31cd11203c3df1660f6ca358e7d880e8db1da9dbec632b644761682da3fd1119c773706bf260d83c89f58e9)
(pk 7 16 0x45ad33b53913ef74c61e963782a2379ad10f8b55e27d7e3e1235a2ca4a8d05a762f9ad1154374190c8928385a6b5b8be0b42f5791192546adcb7262f83b339a2c4d3e1f0b547ee4f9dab41c0ed9359309237998c3f7f5331aa6fbf38bef63b6f5f8cb65955e369e570313c0c360fe6e03aa20ab55798a766cd6c69e48a6b0f07469)))))))))
(br 88
(br 110
(pk 7 12 0x1c24648f8bc65ce0367dbad927cfa0fbd3c1b43076c98c26f7f59d794d434a6a5aea13526fa6479ab2425ce2f7101e584b9c96e9d988f0917f78df47b9e901abb656d74ca6f24b23f4ea63a27)
(br 70
(pk 4 10 0x7375253151e4dc11f52da27)
(br 184
(pk 7 16 0x1b5f77302483a9196ca5ad89567d0cd5c0d6ea6e2c50ca95bf91d16dd96fe42f3689b1fd7112b4c3fa92e6f904645e35ea3f8d4eab62f09717cb6a4603a3571aadb4742071abe4c71acac51f)
(br 82
(pk 7 16 0x7dfc6d13f905ec6b619865b56c9e58c4d99cf4275bf227e986a3fd46f92892130ff52b6d93f69d181d7cf4d69bf8e9f5190f44faef09cbcd65b35ef84b8874fe525d2f09eab6afd61f1bd666a1d23)
(br 182
(pk 7 14 0x9b6ca355ab7d465b473d703436d138bbaac4e198920ddbe7393070baf597fbb7c27cfaac4f76ab4b1360e956da27b67f74c093fc336cad8bc6537f6df5be73656e7bfc9fc9fa8e88d3ea95255dfd1f2b5fb89)
(pk 7 17 0xca6c7e4a033e9ff67deafb9b4ec6401e956fb7ff5074b12b60956ffd2ad8a19ad8ead304b7bfb6ca95727b98c748924698ad953fcdf3dc3a7dea09b6755b568b3e7627afee6fb8b748ed510f9cfedd36ff57dd6c983dfbba64bd46e9d3b6d31bfd4956982bee3ff227))))))
(br 92
(br 184
(pk 7 14 0xf90f845fc330fbe449c487cedbcce6f90550b687e8c0fe374d0d5d42feda238c64cb763a43e07f1a1872dc8875fc1a6243a0effa9b8f507d6e1945a857e12e2228605aee61df25b81be6917)
(br 182
(pk 7 12 0x1ce907191d5fa853e11459356844755aa3e69f1ad6e1d497638cc70c8ea8d7ea145a7c9f3bae26e3aa33be60c4fadc376fd08b76d5775fe0e323a7c9cdbe2636c765259d83118760e1d17eb861f55d1749b222c3dcd30797ea345be537181f58751079fb89)
(br 186
(pk 7 12 0xe69786db2ad9b862956ef6432546990d9dffeaa6cbfa8b390a975539ffb04f20d8ad9fe444a87aed053cd01e6de9436b7634ba4dea35ba585aa4b6807cc8a2c644517d5b71aba9eb)
(br 210
(br 177
(pk 6 15 0x63538986d16bf273b26e630db13df3250750864c7ec9194474c6aee7094d54ae16b99f52c1d112250f)
(pk 7 16 0x1289d6e7613f53a9300b64ec366b251793583524367b0b4529b9f1cf8a39b9ecfecedc84490b1b4cd73e13cc060a7662a48c5c8473519ac1a936984cfd50ec3eba0d4f0c66c95d83d8c657e5f8ed12e09bf66ded14b0e3b037d4b30f9daeb7e193014ee18d91271cf83a7b1db9090c191afecfade28dfdc9b4c24f73fcc09bf6f6fa5ae87eb))
(pk 6 12 0x6d01b1c497f44e32c7e9145f155164a0535bff5539f31b1c38be115d7f62fcfab83f58923e0cc2f01d7f47f46625d93688c6eb034433a43e248e23fa9f5125d75a1)))))
(br 98
(br 81
(br 155
(pk 4 9 0x45661886e8aea34fa9e3e6db1d36907)
(br 195
(pk 6 11 0x6b196f85ba9e335ed0ca786709376d199784461aa627a2f0be32ead8dd21ebfb08c9ac670cd669ba593)
(pk 7 17 0x577dc4e8c45d302bb53d6da4a8df73fa5f5c74d424c1df24bea9b5f7e438c0e9791adb4951eff53651a4dc4cf6c96d32537af5d46db57070f646d9ccb1948c5b22f597575522eb5f2978cace3d5d55050d756b84c647ad959d5c6c450b8911429be35364ca497215a6a10e3aa35bf4227e98ce1)))
(br 186
(pk 7 14 0x4a039a256cd3891a8e2d4272d3d0518b9a90d85a956e4d5383637b3a9b34f925b751eabd233abfb8815d4fed1a5cdcb74d199df76f9aa764adc3359f594eece8d033d9a315f3dd6eb6f5fc6f53abe9b7f46cd2bd1a57ec88d48e6bfcddc43ace48f667cd8d2f31c2d4bd8d5eb6dade9aa571673d624a2551c599)
(br 184
(pk 7 16 0x9b3596606334b56c2bbfa26dfc6386c4945addb9af369aa71c48dc7598198566712661328819cdacd10cdb4d432492f8dfd74dfd5c575bcde3acc9ad94b6deb037545421ff5109b7f750136b65bcde4a68d5fda17dcb67674f76d4d17f4dc6a601f36a732fe0346b656cd619037dd6e96806861b4b7dc8ff37a5b9dfde8d736a77117)
(br 102
(pk 7 14 0x2a9ea2db51431386c1761060bd2d00ae9e1442f17c4e2aff67a8b187ad481a22e25f558e6c2780a978db2deeb35a20e2f4e05eda2f9acd285fd46138be8b04500cd62ec74e09d421fba7d9c2fa99a1ef3b171)
(br 157
(pk 5 11 0x6375accb53d6399b2d5c98e72b37585fb515394e9acd9125e357436f71)
(br 177
(pk 6 12 0x3adfc45bd6ea70cce23dc6d22f49e0d96de93f9dfca9ab40f1c980ce40a723381991a729c07922d04b36e5fc9c9e0f336078f5401a272199c55d747bcd)
(br 197
(pk 6 12 0x66b3262eae15cd43dc5f3181a348aef2aea67f6c915b3d54d4e2d8ced586cb619e9c98b8b64db516557f68b46f2acdb4e9f9b10ce246a68d5b5d13cd)
(br 182
(pk 7 12 0x37c1ffd46b6656487ba2d900c8f31cabe6a145b2ea7a3336a77a2da8f36a79b9322c43a33de55975bcd74e0d7fb1a9d8f664307bf89c17adadc4f9b538315e8d5d07eff8eb31384e0e6f542bcf54f6d146cd)
(pk 6 13 0x116e77f6cb1d354e035254e4e01b7b649eb31ae696c4d05b60dbdb25bc759d4d12bcfeaf6c97cfee77ddb201acfa692f5363f28525c272f55b3553ed)))))))))
(br 186
(br 197
(pk 7 18 0x65bd5beda71094b2aa58986a26738d56984bda7ba9b55fb8ec4cd29cbca5c8be6d391bb60be3573db4d39912dfdd17d41419d7e45a8d1bd49a5e1346a923549ac6759d5c60ceb303f72175da6352e76b4d6c98eaaa729789dba4158995666535d35cd92340d16ae452f19d99)
(br 102
(pk 6 11 0x14b1db21b0b92f0dd3cfb97f9b35b7a9ae11eaa55f18d96f0da53aa9c6c417c8b51acd4e9ed9de970c6b22edc5f3b521b8b717fa9358ab4ae37c6036fc371)
(br 97
(pk 7 17 0x3893cdbcb5f7092d9da35b4672342466e65bae01219c23712789d4d3756db2dc16189e2bfc4f76deab4df705e6755e55a3e8f7a71c2a6b736d05016db1d24357a6cc68d0f8ab9a2df7c92366e2dd28606e69c0b44d5e9eda8d52c61fb3)
(br 117
(pk 6 12 0xad22921054dcdf54f90f52da354da973135ab7eeb4d16255b7b829fd2b51a4af6c91bef5b2c9eaa6e84069ade0a8d1f)
(pk 7 15 0x2d338a2478957828e2af3a74662315e86e0b8c06a7e7f711ee98bf7ae6df74c17143dd1631af1b0afb4de9ff4c4e3ce15af5974348d46626a3794bb7d436eb625b218ad43c9474b7bbffddd34597c74c7173bd9cbfa97fbbfb093a6fe3ef6d5f649365fdcd0f5)))))
(br 184
(br 210
(pk 7 13 0x2b9eafc196cec935b65bd66892cd613075b7b2b83b7d162766aaa705ab6c68d22b353bee25c4b321adc8ad93284398afc458d160a86653c266b0fbff57a36dea84ad865fd3c181c4c0cbf5b8cb9dc69)
(pk 6 13 0xce9074b1fd6d7ecd9d836380cfaaf66756b711a88bdea14363399fa766c9df583a1931f14d56d0b7b59288bc447c136350fd08ecc9c4443e50adbadc7a89))
(br 82
(br 106
(pk 5 10 0x2352cd4a51a2a136073d1f176d01bad551a33064d65b5a89b3b717f)
(br 142
(pk 3 5 0x37bfb1a95b)
(br 97
(pk 7 18 0xea2fa2d6df7613a8aada2df761350f7713abeedf5b3ee6a6b13459dacd4e5baeacced4f840a0f7268b615d1dd9a9d3c3d713b6f3fe11679bc7d62e4dcec592537c2ea6b7dfac7cae66c2d5759b7d17bd6c383dd5c38b79ac196fad8c5e9)
(br 177
(pk 6 12 0x2dc5b39615bf4d66a75d3889c7b804b808ece227460e236ebb64fae278e26b6fa984ca83632517)
(br 197
(pk 5 11 0x2fc4cd44e0e6300ef6973eb7c7ee3ea3378d2f07c2ae2efdc2d139ddb17)
(br 157
(pk 4 8 0x12a9d164f57de5b274d72c0bdb0f)
(pk 7 14 0x3785956e42eb85aae3475324d2e031241f3e3e04e341ab4d6a70d9384ff9d47fea4c64ead62fb083ef4f09868c15e9c5abbeeea6a1ee36454d4d94309e5e9a9ad469b933b03c6a6b573ee266b2791506df458c36ec6a735c3325b6f4b5bbf8c8f486ae653e124195c4ecc9b96e7c65eea62ddf95cca2df77f133a62afe268dea231771)))))))
(br 182
(pk 7 14 0xedd6ae555fa6ead626f8620a95bf33acd646b7a99aa73ba32d8a77aa31fd0b53e34f9c5c33e42111701746ba1ad4c8aa9f7f7082a8d7216d095725d11b513b7210646d5ccfa8447e5a990b555b47907916a9f2aa23debb7f7)
(br 142
(pk 5 10 0x37f1427b644eeb638e44e076ed313363ba8bd11d41beed9650c857a866fbef5b35)
(br 197
(br 177
(pk 6 9 0xb6ac52706c7e8b3364fdb2d8332ae92f760abfae0f146bf19b4d1629e7d923296b688917)
(br 117
(pk 5 9 0x59e127458278b861da79561a2ccb49065528cc9c7c617e26d3c2d37d9b2831f5b)
(br 97
(pk 6 14 0x1d84e8b1205d0c182e071adf0d42e87661daed7435b46e51105db39b3f422bb6982f46c56686239719ac628b6f8622e274670b9836375de43af9f116fb787)
(br 87
(pk 6 12 0x24158432d93e9cebf762fe975b275365b9b87ee309fcd7e3f692ed418f96d7eca76de08ebf0475f8bb0ada2a712df9f18d15b6f6f87)
(pk 7 14 0x22cbf6f3b45892d9ccd6a73f45c8d5b3650d5e8d6517cd86b170fabb9b28d88d5fe6cd6c251b7f98307dd916df147cd84bfea0f784ccdf3589eafc170f82eba1f654b456d179b09c3efdc73e3367eb1a5b990513b5b6fb787)))))
(br 177
(pk 7 13 0x27d55a90865d80624adb080d85d516b62f44330283cd613aba2d6df71ee03faec2e6c67d1b02335cf84f169318d5c9cedbc7a5494c84ded8ccf89df8313c0d4e1927add85dbd8e757a71ac192a2d0608ee7f701a4846f9951b584688917)
(br 157
(pk 7 15 0xc73d8c6c7bf6fa2a72b8936e424f8b396f91de13f5d8ec67ea286ba22ba8b7dc44487b95c8b3a2e2ec3ab9bb306bb3026de94dd23b1d9b1c2e2fe7cb5e9bee3e63b7c637f53e765ad98e70b6cd8c5c4a2df2f4b)
(br 166
(pk 5 9 0x117f4f90d84fe251664198d6dcd9d35d38246cc2b66baf)
(br 97
(pk 7 14 0xc6e6b62ea3546c705c15f7155bbf47cde1765d8e24275d4d42e0afb9af2824c86488ea14fd519da6eca3e4c18ed0c25855a2a2fba824c90c9826fb8ff3b301ffb9ac5f09191317a7)
(pk 7 18 0x2ddc847f44829cd843fac2889721125f717ce65f95a97a8f29e1317dc6283ebf1249afef0a2de245f351bf2ead08dc84c5cefb828c4fbe5cae63bed3093ee0f5b378363bf0c77b58b9b26533bde3fb52eaebf46b185a8bdec56c8bf5578ed92e42229ade4a866391b927b0d9d928cdc18f931d9ad8c7f6175f86e8b44499)))))))))))))))))))))
(vacT 176))))))))
(vacT 126)))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, true)] (rootF 4) :=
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
(vacF 190)
(brp 198
(vacF 198)
(brp 178
(vacF 178)
(brp 96
(up (br 76
(br 82
(pk 6 15 0x28d4b8aa23c3ecf5a7660686e71247128baf8f591c4db42470ceda123a9771ea306cc5271eaec3f0d7e04db5828b3b2a1f4a2a89f11c4a351c3ef437ae05ebb824a26dacf1d)
(br 92
(pk 7 15 0x6e266ab4da9ddfce54631023466d4f16bb4c7122fe22b4c74c59e33ed37f72a3c7cc4fc3a0f712a3e61bbf88a97fbfae169bfd1c118d34dc3762887c4ca38ea501d3f0e85db51e10593cd1651dc8c68d1072c52f9f888a2c987c1fdac9fcd17e2e30c5a66b390dcfd13635597)
(br 98
(br 157
(pk 5 13 0x608ae47bd29708c9a9b4b459e25c3630dd5dc408c9b08d36de98f5fa3f504967e9069)
(pk 7 15 0x398a98cecf26731d3cf2248e33f988b2a945e319e7e4a6f713db2aeecee55a2631924c4cddba8c4fd92debb8877c79e7e8b8969a8d6f091d1afee24d123b69cbb3bfa248f9f881324703cf5704d12ef4e5105cda51fcfd35167906d3367fd1ccf116552decf7b843be7ab92b69acd3))
(br 90
(pk 7 14 0xc145db1f3f6d123fb6d1d8afc1f6d3a9fa89313f12825dcc235a83f8462bf1dd7ea36f71a6c24c0911d53fafc0c69ed7104ba8468b735a65fb9430244634d7e15c32c7634caa258569d207dd5851395a6c789aff787)
(br 74
(br 162
(pk 7 15 0x65c1e2615f0ede7de11543f3061fa415fcbc4cf4123acf098d56ce30993f57831ce5e2660e31b2ab6a8fc2bee9906cd10b238376734bd571e772aa5eaf9dd8fcb89d36633d51fabe2603766c8eda7a267d8363a38d30204b09a6733f44d10afe5eda73a3fa3)
(br 142
(pk 5 6 0x22cb474fc9b83ce997f4708e734dc1e8892c1)
(pk 7 17 0xc7a35f7261cc5de8410dd7e265e666af862e64f86ae4bc83d23837a6c97b993e8cd68a368fe7e11e08c3896111263da3ffece67a8d134bccb437d71523c49e80927513ec3ffd8cb53f57c3899a601c4c9210f83cd6c5cc6483a9b455e1f7f3f9eefcced92471fde131196a7f670dda83d0dd16c8c10f8558a5ee7cb491c1f4fecddae3038134776afbbd0ddcdfebd5)))
(br 162
(br 99
(pk 7 12 0x518935b79c4ca6fb4bca3648e4eea30f3589a2caac90d33b823a30f1345d26be333846244d1673b26d8f3113ab8caa4f713af92330923a2e9b1ca69c4fb3583dce58f323d244d175f05b8c2a83afb18781)
(pk 7 16 0x7669b9b113458facce25e793f5ea6e41458417a624cccec2272f1a47e59c91bdbf6d1ead41853b1fce5e26617a5a8f423a2d5f096104cbe8d4be331e2662e66673b9888d52ee4248cfbed70b9831e9fa6163dccf5ca9731c629b08efed8f51f0846a5cc491ea819c7ded532ad664eb1e145aaabfd3))
(br 142
(pk 5 12 0x3fa8b22e09722c1eaa62bf71147cd7e4a89908c145832d60a2d1a38479afd1e9f89)
(br 177
(pk 6 13 0x884b559c3635fabb1e7620a9708c0686afa3cb34fd821c0f0b8230ceece5aacce248e1e873bae52f8eabf89)
(br 157
(pk 7 12 0x6e1afa470df097536bf2d53f0a8535f8f50420cbd7ee4bf1f1217f2f717fe96a3b41434fd8231a196abf132c34c2754274d96a9f8161f106fcc2f43b0b3217dd5f7123c57dc71e23c16e44ef)
(br 77
(pk 5 9 0x15f209aaceefb889ad36b91e2b3f250f41acafb45a355f024135f7835b22b3f1f)
(pk 7 14 0xae643bdeabe1da595f72d63f782e9956247cb0c4876a3f5f999f7b64544cbc0f49fbd37654d4326a34342efb1f2646982468c53dd5c1347e27470ec4d2ee73f059dda9ee152e7746897111b5f4f71e898244f78a857ba9b7311d502447097ef7121f6f171824c2bbee59c5c6e11c2373aab5)))))))))))
(br 182
(br 176
(br 110
(pk 4 7 0x7413eb0ebff881d824699)
(br 90
(pk 6 13 0xae735f89b2fc11a673a3568ad3115767e89b1a8cdbfd7e233e476af4b48c9795fcfb8628fcb3bb56cb1fccdb3757071d)
(pk 7 19 0x4bee6b6f7f17e7a88725e6b1d6b7d93b7f321cb5402de9b49fc1db2ad0dc12554b6d4bc82cbafc46266d153da30834b89a2c6eadea03220ddb44b1c61db83d6b72b8672366f3ddb40eda1abfa8d13cc57dead0568d5dd4edd37ddf250990cb8b099f3166faa0c961eaf8604c360860ba62e2b8ba5a20f4695c1e1273960c6de61b8c9eb11d)))
(br 92
(pk 7 15 0xa3de773c5c882fee9d2024583a7e76125e29afeb703ba6478e547cdfcc779341c6424e9a2f9d278a9bfae5ba6e4eb2eaa1bbf882aa0eff2785d47cc78bff7989b1c6110fee7536ac102efea3c49cd5ce5fc75421cbf8eaaa86b4624cca7d8968ed4924dad733122c9a8d11fd48a1747bff895e26136207ad4f0a6f33bb58b3155cb823eb62c4ccc3)
(br 185
(br 94
(pk 5 10 0x8b3260bc5973ab6e46ad0eebf57fc46446553d1209d2ec8d160eaa37)
(br 100
(pk 7 15 0x51b2b7afc91c0de9745993fb978669468ee7a3de435412cbb2351a344d5b4231fcd97315f899feb7c422320f96fe32eae060f59d5133d8cdbfc90d1a9ad915608f15966c964ce1b64cdbe4fb0f3bcfd08fb722df488cdeb)
(br 93
(pk 6 13 0x617c85a2af7f0388a183f67a467be5ffb39dc081e4ea9dcdf22bbc6784b1f4edef97f8d03d2fef757d8fecec36e22ccb6898d677aa451a1df3d4872fcee62c29e3c95d6efd)
(br 102
(pk 6 11 0x8b27463eb9eb0d506e7a2463cd75f6186568486e9b93ac34663d558537130dd7e7aad625757d10910e798875849d4f)
(br 177
(pk 6 16 0x27eb7e6c7e6750999c9d63d6ebf120ac35f93b373d5721a7eee5b8091aa06716afcef9e8d0542595e29f80834694626e7160f774d37649ed1b4e365155d7eaf87)
(br 99
(pk 5 10 0x157f62d5f67afc37134bc61cf638a9dc377f3f83d936e11d5)
(br 101
(pk 6 14 0x8d76ae993076783bfc8da328e2c9d1b66d58f617a3d67a34c55f63c4661310f31cfd7f3f8dc2d1b2119aa7f667a3d0dd872d5)
(pk 7 18 0x37cd5eaee42da365164d99d5d5f46737711a4bc4d112fa357d8f4689e6237f3f4af7e18f3edd327cc240e930de8d16770488cfd5fabcdcdefe9d28cae225d9e0eae2e8cda83d858f7a29b63fc59e1204e10dd91bdaa14b8478f26bf27e11b3c2546bf619b86e7a52e598dc26ab1))))))))
(br 175
(br 102
(pk 6 13 0x15f2b71e1adf763e972abee235189146629f83c12060f7df1fbcb7a45f4bf903a585f9a3a7cb79d5f2449abcc5fc4d8b1d4f61)
(br 94
(pk 5 10 0xa17a773e45c24f950b1f5f27ba87a92c4cc4e4eec798f3b84a97ca4fce517ff1)
(br 110
(pk 5 11 0x64763c82e99eba8ffe2123ba69d982a5facf173b708cf70929d49f7d6b70f1a8c5cd5)
(br 97
(pk 7 14 0x3d1c9dcf448c44d9186ee7f23b0dc1dcd82f12b9bdc844abcc11cdd9c9dd5effe2233fabc4df957c44d6c791e2afeaff8ef0995e230df2838333b9d36af6557a3f5aa9774dd9cf69ad)
(br 177
(pk 7 17 0x4c2448e452c464e907989dcb8ed3f570993f1339d1fa858fa6dd9c23f1258ed681b54f9b11ccee2d5dd5e9d33a7466d4fcc11192d5dfc766e313b0c799350d7c1e54e77921823bf1119e33756ababe35b1eafa087)
(br 157
(pk 5 10 0x3a7bcc107691ef754b07bd390255f0eef359f6c79ca082377)
(br 184
(pk 5 12 0x6f22609b296a330542ae62122e09276368b40d2f98ee764fc55f1dab4c150f5)
(pk 7 15 0x1461366f98dbcd4209150eba746afbd5e6f1be8cf5162e17df6caf90963bcd427a4c34a73b509cf69eabe5087498305d16afb699b6c8494d1d0936950494b1560a251add5cc5f2de76da1e13509f2af4fcee2e13ca7d9bcc4ee767d95197311396c112f9b2e3b73276b4c4e5113fff8897ccc411b2fe2a11bdd17898208e6e1bbfa849f5))))))))
(br 110
(pk 7 16 0x649d4d3bae8d137305a4e8c89d1957a5d4ae07571934d2f7304cdc4dd510cbac68326eae18830751f8919e3269bd750f31e0791eeb2ce0cd61712f2cee420d4dabea3f3b135417dca8cec3bd5cb9541d1a1fd591fabf55cc4c3a8a5f6affe26784c9e1b1df31133df647872a89ba9506c1)
(br 105
(br 184
(pk 5 10 0x7507aae3df71571efb89967cd7e0d5c2e73f1)
(pk 7 16 0x1bdf7135989f89646fba252e8d0d09d7dc4967750f2be32760cd7c5f75f9ae11acf3226e6361f732ae775f5f9e8783b34c46b93b5f73134f06329beecf3226e66ccfc5db47216ff96792425aa9b35876ccf5e7bb3f2315c6e6b7fa5c571b9acd333c0ca5c37ae6bcb54af72146954364e898548f306c11f708dfc3697cdb7c412a3f28fc98d37f193d6d1d))
(br 95
(pk 7 18 0x63b3a8d0449cd35a5ecb83c46997365d3c0432a3f2772832ad6678b7526d084ef28465cabc50b7b99d92fcf12ea32260ebe2fcc9eb987a5fb9cd9fbaef7fae04dd990a9cb5e634dd542321ecd0b8cafc06bd263ed)
(br 90
(pk 7 18 0xed5c45bd5f9891307347fe4963d4d8aa63f7d3697d77fad00ebeae3e55dd48f1513a3f3b7fde57a44f1a6121d819fb5f7f2a8d1dcd4b09a921d1118c7ab53fafe5c557312f727e9dd7ad7f76acbe464598f07329982d94b2235a5877277e6fe3abf09aaed)
(br 98
(pk 7 14 0x45b98491bbd6e4fc1c6669976f468125ea11972104f5978b06eca127a4165d10887a41ab77fae1eb339faae8807ece97a9f99faaf481c0fcd5c095cf4fe7a26dbcc32260f67bc1864374bd4206fe7363c9d5b83bfd765ce64165d5c48e9b648fae96cf7a0926d72b834523)
(br 194
(pk 5 8 0x19d91accaf392bdec1e8d2341ea113b313d66550f075f)
(br 115
(pk 5 9 0x4bf799ec784d9a344bd6e3586fbdea84d709b698f7ddda86e5ab689323076d090dde83)
(br 145
(pk 6 11 0x97b2efeb71f7ea7f5bcca7e1dbd5bbfef7065c2c8f03a4716bfdeafd097ed93d03c59bd54d6059909e874d3b44483d121d369)
(pk 7 15 0x752649085a34d91d51230dc25d46704812a1aa26de6b327eb1e736632c5ba64ed6844c8495aed42dde0b5420d1a64c55de1b97c1e1127b1ea9672741f67f2069e78956adf2e0ca556e0f8e643543663d8ea1529f839c8c7d535990f16754883ccf0209cba79f70d3cba214e83)))))))))))))
(br 82
(br 162
(pk 6 11 0xa5c9e2970f21a0e69d563c9d5a6135dce6a891ad49371848f4603c1b47490a8dc8e4952f69b1f97)
(br 88
(pk 6 15 0x2632478298276121f31a5871d87d4bc30982ed0a5b7e50c3df9074aae5ee468f8255ddbfa0956f883eda0d304337f11cdf5f)
(br 86
(pk 5 12 0x5757c4f70dc1faa8d5a8b65c7ca7f973e4d37a543e5552e7d45bb)
(br 158
(pk 6 10 0x7092777a585eefead0d8a83c35732e1245bd11e03099b5cad093d1824784e5e1d2af)
(br 154
(pk 5 9 0xf4c7d55f1e838bdc18f486ae1c3c55134b95afefc4fa8d)
(br 145
(pk 4 11 0x24f5b20f9fa2d35492ef7f)
(pk 7 15 0x6f3bf53d459821f60a948fda12f5568064c824a65b58d3cda1c63aacbab47c9829555ed23647a9a4d2d4fc80ea41bd5161d0271aa5d17f2647d7a7072e94bdc65ceeffd12364375a624141ff33f32e6b19090984745bc424bdcaa9a57fe4cbbc76829ecfdd657c4d25f9defb0ab6ab4ad57f2e4a9e26d45ef8dbc38f42a89b6848ba2d941482af9f6c12b4c3)))))))
(br 176
(br 157
(pk 7 20 0xe4fba70b4378b1f1ce64f57e1911df7704c21a6c675169f5efdae17d96a35d6b823e1dad3190bcbdbc7b7e2510d688ec4d263092fed30ddb2de3b25a697073855a191ba2c0defd4a563443c3a84b9bdbac17096ca3c0aa44d909d516fb44bf56eff111da399e86e3d3ed29842f8de288e83c5c105ce8f9f6322f0c1ee0f75a932c1adf8f54e11d286c1)
(br 154
(pk 6 13 0x5bcce0b1f198df74a166dfd4f512fce0bc77876dfd5e28b2833e4fd185d7b563e8d8e7b8c6163466e177d954d6b70b47dacc8bfb65c27c96a169342e7ebedc1c7d627c3)
(br 194
(pk 6 13 0x116eb37075355eea6c88fb42d378866234d0106a5a52c8619baa96deb0f52b2abd0c2e03a5b5f6089e8ebc49e1)
(br 90
(pk 7 19 0x491e7f6b4fe4ad0e8368eda676eaade68b4dcce29b1da3f76a191db47798abee8b3b65dd4166e4c1d89f345846a6d9736910b9dda799c45b44722e8fdda88acfc1611dafc05beb9b52c91abdfe198491a35b4da4f11a5871a1abd5)
(br 98
(pk 5 11 0x3fa7d85cf5164cb72ddfd0ba5d2528f0958e927b848ba26ced09e1)
(br 74
(pk 6 13 0x11e88bef908e6d3d26c2094ec4b6df86e4e89b09e990edb44b238471b4ed3712d13eb909db1a79b2e1b89f043fb11dd94b828625b45bb66bb1a1b1e26fb96fb491fcd5)
(pk 7 16 0x37179174602888b821fdff35ebb47508e6427dc55bdc5e8b1fd25fa2d94be63c252fe2e3f91ea9ee12b1d25fbfb45b3a06b7052546a7a19901774f982a2e96de08ea8b68aa354d506594c33da98d1ea7aaa237ad4f3a193f9)))))))
(br 78
(br 98
(pk 4 7 0x7a07fa0d090bb088d279af9b0e3cf)
(br 188
(pk 7 17 0x4d578173bafc49e94e8d3df9570fcfce6a3f1a79e18f62eb8d5f57a1abd531a7e1f43eb07c959e86af4f17ea363cf41f3f1eb9e7ef2be9f89eea1ef8c55f98634c955e933d3f07d9f5a0fe5f8227ff)
(br 84
(pk 6 15 0x9f84caa3415a9fbd3f12c31ffaabf3498ecafc8afba2c9fef7a7e41eba933b4fc3ff2c139f042785b403ffdb6b23d1deb0da651d8f5684dcc23b1e1cf)
(br 162
(pk 7 12 0x2fddaa0a69230a9ac4c3ebf0f7ca7231e022d5f9d9cbec72269a7d827e47ba79985ce9a2d5c16d73b93b94b86e7a26e6c2613126d5e9fa653c7d5608f5cfe4ad05029ddbc5e2cc21bb689afd1623e3)
(br 177
(pk 7 16 0x4112260a75762e024f5561aba367e4b0d951a64ae0b6fc87dbff4b54fdb4a8961b07613ecafa795c6369ffa11d3425919f6db792a5975b8202941944923997c4177545bc6cca8da55f6154fd8f3eebe1fca9f6ea610ff1ad86c1)
(br 153
(pk 4 6 0x18df2608c17c92a79503df33f)
(br 154
(pk 6 12 0x2bff2258d9756afcf5160307d72a95ff16118b0847ffd116fbea0edf69f8312394a63ec6d467491e9b3d9f2824c27afc4c19287)
(pk 7 17 0x1fdf88a3d3b366b4d04dda611ccb8c4f43c3d12b4d6617af9f93d82760e0c3153d9fbad16032fe4b4df60d335b0b055f0e0efe5f6da06e57fbfc9f67a8b9f9f44fdb7e47c9dcfc4e973ea7866d4e060f6c9dcfdb7e58f31e77e2fe39255d86d3aae083ef))))))))
(br 186
(br 98
(br 144
(pk 0 0 0x0)
(br 177
(pk 5 8 0x39f04636e06edf19eab83294c6cb9ae5a2cf)
(pk 7 17 0x1cd37069ecbec0db654e642127bbc86e41e7e81e8cfc396fc67d3a60b14963e6628b72360fcf1e857e2c5fe6cbb1e628d192d4e99a79f3467b901229a0aeb1e2e405348899cc144d8b2f8c73274167e8b8632ae4bc13b5598398b0786516e626a5c1e0f3db217af8d96748cfe186cf39ff8aba3c3a7160123c183f3c880fcf9a868d2684a54f)))
(br 162
(br 185
(pk 7 14 0x62afb3a8d03f5f15516eba4a35cee5bf65480a012e37731c8cd6d7d7e536c49d9a3d0346849048b096670fa5e075f1344b69eb1a322cf5344d57f998b952e36208c9ed2d2f2beaaad5fb69eb10f)
(br 120
(br 195
(pk 7 12 0x3ec3df78981ee7def13479dc626ce31119d30d2766854730d276681269937a5b29ca971b2a9f4cce4ea8c370dcd18828c8152e9e32ea6c829f86e241464091f9f797196f310dea823f2e4f120b2f0f)
(pk 7 12 0x66b365d2f7309addd66c9f425cf79cc5812ca7d199a1a11791ba7da9885a6676753545a724852fcb54ce96756970249d4fd884e954d647975504cbc3c7d19314bc4c2a1a07d4dd6d532e62aa978781))
(pk 5 13 0x72de2ae993a46a5adc4c9e2a9a7bcb448c3cba6416f7ed4622633acc6473ec495981)))
(br 177
(br 185
(pk 4 9 0x1bb7553d5732a586ca9291398f7)
(pk 7 20 0x5685d8e0f09faaf30786e7ba2e1bb08b76fbc357de4b0c7d6b2eedb61b7845699820b86c7d51fddb6b7f5f113d2c7055f770dbdf717c366b1209e6086d94655aed66fb9f66b86de8f1dbb90d4ebf37a19e2a387bf04dead4345990c18677aaee684a77090b829cbb069adbc0a340f0d89989e81bf145b141eeedce69a5a9f67a4d095fb1c9af4c95))
(br 187
(br 175
(pk 5 7 0x3127f9733a171fdefe5bb986703fbfc4379abbad1fddd993)
(br 171
(pk 6 14 0x1176d939ab4c6a87c76a33116e1faa9b5f061048b3bcc372b85de2c55a8d5f82b2f3f0fac56eaa8b2aa2c4cfa9a0ce0a2d36b996d)
(pk 7 20 0x3998f545b2e941473531569f6a71ba2f64d622cabee97a5329f84c263460ed00df526da1b8c7987d2aa8bf1ba2ebcd025164a6b45b53f7f0f00562ca8a35286c8dd5a6a6bae2a04e41262ad73153a9293a59df73e8af555a6bca04ab4d5f71535d98ca4a5419908ba4ec966d973311903aa4c6c999b5f)))
(br 197
(pk 7 16 0x19d3fe632da0ffdc1a6dbb2fb35b189d730bd8db218990a3555b349191e35f0f3d9f876c854e4c327637bc8d037443e770da51f6d972daf8cce955fdec63edf763db346c87d8f9fa6b939d7)
(br 144
(pk 4 8 0x10f785ec60a9a60a5)
(br 153
(pk 4 7 0x4a6fc6aa021beb4c4360fc73f)
(br 183
(pk 6 12 0x254b304d63b3d025da2d91503489b5eb6778af893bb1ef156b821e638198a18ab18d9aeafab40aa3ab427c486d9c7bd6f5445ccfcc79908f50dc13b264adafb)
(br 97
(pk 7 13 0x57d0d9d631979ee122ac73f6d365b6680fd7dce7e0ddcf180f321afb6b9d987f591cfdd30b7b50cc3243366bf3f07b6d683edbd49f85a1349d684815dc313f86dbcdd413058602c3c6c4e7c4a29cb82e6a75bb66bef)
(br 92
(pk 6 12 0x73873f22d7e9bb6414ad35b183c143f3f3ec76a9ba8f985d2c9a6a26d046e9f376a169f39fa2c371232255f9f747e07c8fe6d905ae4eef)
(br 184
(pk 5 13 0x3dde966216e0f6ccfcfbde969a0468bb86399e83f7b66b854efa9b2df5f)
(br 171
(pk 7 17 0x10d9b53b646206151491f4b1544ae1a52e36d912525466234de8373d6d570f63c52f69ba60a320dcc4f68ff714e11a8fdda999c1fecbf98d30515a11a5fcc17eedabff19f887cdd9db4568fa6d54ed99f90c3dc543eecff7035b38f2dd9775ed48b6d7a01b6f36c8359763cf5167db211f6364cccebf221ba1b6cd)
(pk 7 12 0xbe2e605d820b39767ea9e7e1d9ad97864b65c69bb39d8790eb886e78a0b1f3998e8634c793f54ed9da75149d96d637da7e3b4b6386514c11cc0a1bed90933aa2dcd0c1f0df2edb351)))))))))))))
(br 162
(br 185
(br 179
(pk 7 14 0x18f0f8ee8bcb9b396a99e52eb46b458f645672091eaf93a0cef41b25f05b5555fade6193d2927a4f11e7b4bc92d9aa1dea811c5a609dd3a1e3d090fb29a864f46f084dcf77b969913da3b0f357c63f9b0d6b2e3a704641e7339f0584666e7a3672d50db1189848f66cfd8d22199b83225370f0f27a8b11fc16da3)
(br 95
(pk 7 16 0x76acce4e8298f57c3713621156a5e069e1b6ca68a46d2f378f8b48b0bcc9613366719d5f4b7b6416a2c3c65cc599cd6d92754fceaf9a8f08b65e79b50683c3c85af4a5efc11c644cf70823f9d2ca7a0f196177)
(br 110
(pk 6 17 0x76aa6d1ae67eab65e1ad1304558f0127b29dc4791f248ee608b849b2f40b4d52aafc98443f541e5943ecda742efb)
(pk 7 15 0x46910bb6abe2ce9ee2603f3dc6ecb544cd2d10cdd8864b19eeb3cb82fa0847163641d646649ce9ac9e4dd9e52d69846121bb132034b1abab4a694f377099970fd514b33acea85ac5fa079cc0a93b87c124651e3160b68377356d51318b2e1f0a3b83db21f7de3c26246021f6f9b563c0cecb543696c8e8858bd0374d12d93dbf))))
(br 195
(br 142
(pk 4 8 0x52b75511359ca3c5247d1c2eb31b27847)
(br 192
(pk 6 13 0x18f550c429b9e7bb1e33999c3e4caa6b8b08f319a76bbc16988a9da79da9eaaabe62e4079991d540f23c530f9111e2a3297b9aa867222d3b54bd55c94b89bbc2bf)
(br 115
(pk 7 14 0x8fe9abe4d2cc4960ea512d4a43393c05312093d47c157c34960ea4a5a1ee11f3357d1c8e0b41c3a5ba34b3cbc4cf4119ead49a8d4fed4a491eaf8af88cb39051a3ac2aa625211a598a341a0337034ee35058d94b7809893295bb7914fb3)
(br 110
(pk 7 17 0x17053d521e9a3d529a1c7aa52f131b1d86d4a6e566caad602951ea6d3aff7835d53ded591d7ee4a44d3414a5dd61d4d0e4d351ea5e2636050ee8e0a361f1ae52ab5954d616a5e35d981047a0b2abf551a1b72c104176aa30e892ce69a5e23c9e9a4ecdc4c2755e351ee0b153586753b28bcf6aca76af24e12e4e8793c7619d1e9a6535d3551)
(pk 7 19 0x5c9d76169c82e493c3c3e04ebb4f519f43e73bcd69a0e3dc4b120cc55882a2c4c3b275d36460bdad503e55dab2389a2f2e06987c3dce4f0d9dca899135aa6cd94f34672a8c87c146f13971676205c332a1b3122de1f668f0aa7719c1ba8fb52ab9120a55c783dc54052a1f662665e2d82091df338aa2d349a77391b116aa0de3c5a0a774f0d)))))
(br 194
(pk 6 10 0xd94d0503497aad6866047677478469b45b2e7d5572053643e8b728d4b1a62b661a69788b96d97b393b8292f31aa8d0f)
(br 192
(pk 6 13 0x9f8a87c6caceab987e9c3b3bcd6f0d87d1e3669c6a118212743e63d577a78298682d2acd277289ee8b5368daa627d1da758f13aaa1fcccee1e11797317359ce6adc7aa81)
(pk 7 14 0x654b3156bb2cc9ee4143c720f367051f3b514677d67b390b4053cbc896b361689e169edcd98f703816ab69d6ea2acf78e60ede6b05a79a074deb0d86591d5ae44e833126faa443d1e0b41454651246a455b345974d974b11b323dc8a32a72ad4580a572e3574c3c19ad52482810d)))))
(br 188
(br 102
(pk 5 9 0x952d5f4d2ce7a4ea6e1a6311a6bf25a48d6c92afd3c2989)
(pk 7 14 0xb17c2e459fa775ff891e72069b1c598897ccc66f4672bf32ec6f4afbc6ba273b1d7e3e2348b043ede3658d10c145fe6addbfac1f36454c15fa2af7f6f4f0bf0573f130516f0babdf6024bc79abe3f62dffa8b1e3a4c2fc4cfcc84fb112ece82b2f0e5a6aba34941d254698cd72f823ec1eea9a963f9523d92e0c325218f157d7f3f2a57e692890eb069))
(br 194
(br 154
(pk 1 1 0x8f)
(br 192
(pk 7 12 0x39b64049fbb55fcd25071f53f17f23b1e57ed2903b0a2d11d268a991c14c983bab6585130b1e02eac7498db394bf3b4be22bec254c2611d3641d37c42d4444541c035395e7253bd225e0c3)
(br 177
(br 175
(pk 7 14 0x3d63d5f1cc1e23abe7ac8e08c9a77470763d91c4f2d009458bca8e73f9b548b75260e220fc163fc4630703b238944740efbb19ad8e64251bfa96a9cecb52a1db3155d5fd123c478255ca1dad)
(pk 7 13 0x13ef29fbff4b56d2a27e546c27f3616b110cb53709e875f81c7bf73e83c12f14680ea6d145a35e29a19de4aa5194952c8f2b4a7bf4f2a7711569dd8f394fc389f85dfd4b4a8de3))
(br 187
(pk 7 16 0xfeda398492a2ca90d973b4dc1e05965926ce0e7ed90da23beec5845aa2fc499b2c23a1d9356b1a7fc1448f27e5ab82da706192b67295f0ea7eeadac28d36bfa34ad995ac7395fb087)
(br 197
(pk 5 12 0x10d35fc59876503a69db830d5f7301b931c990d37183af15a7851)
(br 144
(pk 4 9 0x63412f470173432189b9da6548f)
(br 153
(pk 4 5 0x7b1f8c44c55f13ad)
(br 189
(pk 5 10 0xed16da4fd5f0f0130b180d79b435b6c363751db6f31757cf15a7851)
(br 183
(pk 5 10 0x864375448f0f55a1baf05d5f21abe760f120791735371d03cefc5105d1f3f)
(pk 7 15 0xd8f22c029190ebeb4c4c9ff895393b31d84d62c9ac57e8cf67f4e03d1d84638b52fa3c66d4fefc736d51a4873a34f8201928929f8161ee1242e0e4b8c0e0a6b319ac1c490b8787248973afb0da618e5ed0703d1c969f81ef2f181c3c4c5c62e382d7d847496092bf162766ebfc631abe142534ec3c0a0f610fe202d51e7edaeb2281ea4b1ebec2e51))))))))))
(br 90
(br 177
(pk 7 17 0x3a98b087db829f8bd951efe23c633f3677041cfb4462b7da3ec0e72a3b1c1e9a47990897b0bb7d827828b7d7054fb456f8cc72b52c541efec1dd5b45c247f6c96d4b07442e22d1e0a3c157356b829a0e8a7ec8445f6223b5b8b9f796187d83d16132118b09f6768b17094a13fa989d9622ce55f9b33b087458f1d)
(br 192
(pk 7 16 0x45b9988c43ed957f7072b40f8d372502846fb9addaf50eb4f3404541c195aeb0c984d7e778510945154e88fbb63d461d91e1d8cc5c88a7bb085de3bca32eb4cc57e34c53da6c92a7e0a0e56c593a0f235b24b37365c8e8763eb4c148f6d17)
(br 174
(br 157
(pk 5 9 0xc85bd374b5f8da72237dfa969e131cd69632172c2bfad13a26ad611d)
(br 92
(pk 5 7 0xad1298aff6ab8b4db2dbcc14c3ed986ae8f)
(pk 7 17 0xe4c6de4fe64a62bf09e63cd7ec84e6bf4781e120269cf62993c0c2e541784bb0aafcee6eae524a6e3e2af76d5f848a617cd07554fd395a6cb98afe8e055fab9d8ed46c746f347cfce6d94d1cf1c1f9a47cfc173fb1d0fa78d9c953f033588f4bc6c3d60556ad406de2bcaa6b78a6179d78c17a687d3cdaeb94ea96a33b4788b760ac86193)))
(pk 5 10 0x4301e6bf314fc8d631f3b07003855f8babfbc7cbf7fda8f))))
(br 98
(br 174
(br 169
(pk 6 15 0x2d471bd8c15cce6fb14ebf3f6c9289fab79a35164c8d0bd1612afd26f51f69b51bc103726c7527e87)
(pk 7 14 0x49b3d6f6cacf988f09205f7b65474a25639fa0c43978f684aafb29e0f4949b6ecbec05d64951ce76bff34dc4a8b13c103db4eb51cc6862e34d1f3f31d24da8c84a2cb352646b3cab76739b915f3919ecf8c590cf673ed28579b57ac704b9a38720b92323993a1709c68f3ff4e497de139ab424e78257d849d7e87))
(pk 3 5 0x146e0c5f331))
(br 74
(br 142
(pk 4 8 0x1cd7f8ce6950d108f0a8a68b1fd1c5f)
(br 177
(pk 7 14 0x57ce66424785eafa7e57c2d94d85163f1541ab8c60e32d9d5c542676121b389f2dc709f38d35f966166e0c6a95072bdf9d8794761191563f648469f84a3234f36a712f42a5afdd117)
(br 187
(pk 7 17 0x3ba5c05e16c954c8f0b894ddf715455e8d0ae6ce5310d8ab8bc2e4a4ddb22b46022513ecc91a3b7f196a37093184655f7a353413b2308f9da3c05c98f82bec37bfe14dd35b24d1bcc56a8fb20b257e05d7f66e089099911e32221f63c9d09c2af83f787)
(br 192
(pk 5 11 0x63df723dc1131dd53e9cc079f9da7babee0d1cfedbc556cabc25d4d873bc2895f8d1f)
(br 157
(pk 6 14 0x255f61704172fc48f43d1726bfc60dcf434efc065e49c20eaafc374157c3c9fb91cd5f55121919693a1fc273572557c373d847bc4ecd113a0dd7ea5c4cb)
(pk 7 18 0xfec6423bee08ee0bee3e88ecafb187357c5f171c3e9aae2210d42e23b7b8a890479b9e823b1ea9fd0b0476f7478de72c696170b598e08913a2e8f03e47bb4ba483f8e9a02c5cad1d106523dd897dd2c54aee73744e7569715d5f440a8a611d4706e7a16891e243c62e71b3f))))))
(br 154
(br 153
(pk 4 6 0x63c5fef7580830ae3)
(br 174
(br 92
(pk 4 7 0x6ec84143dc4ca3cfcfb)
(br 87
(pk 6 11 0x17ec22fce49c21bbecb5569fa0a01c1e1647b189059f8a6eab9928aae6c2ed3fa28fb63a7fd602c65a93)
(br 77
(pk 6 13 0x7a47baacd5f20ab4d6c256bec76ad6f3ec02ef070b3ed5b5f9f9f745a7e4cde0e4a0ab5)
(br 192
(pk 6 13 0x15d0c06b343411cb1cf67f547f6a5a1681d7d842cfab0bb5fbee7a941ba8c9a86a3c7c64d66735beede7555a9f598e773f2602e7eb5)
(pk 7 13 0x3781b18f57e612fd49994d8fc86aea773077651faa82ba631a7fa8858888fc1f5a23823bfa1609b98288e8f01f96946260e8f39838493f145c3f57e161ccfd447e0f0b39ab479f8c6f43773076c4c7079bf1a09bcef285cfc0b4fc23931e823931eeb5)))))
(pk 7 15 0x14f57e761701e2c2d079557e9f988983250ecb24d7e55f6757dcfb6357ce46551f3a4fc192357c018b873ede826c3327e0f1e73544ccfb5f8053f1985e170f27e7d839cf051e39bed7e0323d3fc7a2cceabd1d2e7d)))
(br 177
(pk 6 14 0x2a2f43761842ca91e0e9abf1adf70761049614d073ba39fcf4ec470ccdbadf74a881db42eaf85ec84bf27e960e4a8e302c2efbb1d763f)
(br 187
(pk 7 17 0x1d95dbd26dced9c915f645c2f0d4ed355db20a9097c94d1785c7b9b2643b45fe48c85d22990871d990f042a91594c1c2e773f1dafca3356f729719293b22e168807328d6f15afb6b185619168d9fb08553f7361636d1793f5babdfc05b22e8f63f)
(br 208
(pk 4 6 0x11ec6256345a6b651)
(br 184
(pk 6 14 0xa47093616e08a6c91fd9d8a722847218ba27f62fc5ca88662445e7fb444ec3834ced7ee68f511c21beab9a35f)
(pk 7 15 0x1fd9953de8e2e8bda3143c73953b8663f32bf8ce75d347ac235ee062a29b18d6e6bf61b30ab857f92e438124775f15425dbdc2a3915fece6ae9657d46c9ca7255c66f70fa38a61701147ae6868b52f2d353f6ced1c98ce7b3b369a766d2fcf43c5c3858d943fec7a8672b30e68eec3abec851)))))))))))))))))))
(vacT 96)))))))
(vacT 126)))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube3 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, false), (196, true)] (rootF 4) :=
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
(vacF 190)
(brp 198
(vacF 198)
(brp 178
(vacF 178)
(brp 96
(vacF 96)
(brp 176
(vacF 176)
(brp 92
(vacF 92)
(brp 196
(up (br 188
(br 202
(pk 6 16 0x1d34fc15abd2d6fa64e6082be99cec1bafe035ad15b7d0f4dfc5f4fdc41380ada96d15fc6e53716dcc755f27edec7ab3b809289d1753e9bffc87c9faa6fe1f5d17)
(br 154
(pk 3 5 0x22ba4d5d3f)
(br 174
(pk 7 14 0x14c248a98211c0a6f91d0530464b6474f9307aebe11c988f4d5d1167a4c25281d201539826c9ef79ad92128123c47bd2ec587bd22925b6769ae2cb3f59bdb29e2e15312ba7ec0eaa2dc463f26147158b0a71176bfb09e49c7c457cd7489eb835789c4489cc19f)
(br 182
(br 90
(pk 6 14 0x119a9247a2dfc06ad1cff36cff0c57be0acfc51f9048f45d68ccdf07ccbf6d73b1e240cedbfa19ff1ec4b623f784bfd73f674c1217b1ec7ecb6d5dcf3e3eefeafd0dd)
(br 144
(pk 4 8 0x3dfeeaec7875f20ad5a14b)
(br 195
(pk 6 14 0xa9d9d4e33650f2ae0fba96ad42f63d99958ccaf468ac57e42997429a7e2cfb91e2a26d8a52c54664bf91cc66a143275f)
(br 220
(pk 6 11 0x1949d6afc56af5304e3ac8f9c0e9dc57a7bdc57a5d4d935f19b0ce977faeb39738b52b07fdc7eb512ae33)
(pk 7 15 0x18874137b8f63f04c744fd30ac1da40564287ee590a7534f22fce594fd212ff7647ce2915e9ada8e72a6e7fbb230bd8f5ab330a6563319b0f709218ab57f4a36a7f737d2c368d33aa47fce732d5ce555ff207542af491e5aabce6509a647848fe542b526da9fa7e2c2d5c842ffb859c3dd16b5f923c4854c2f50fdc17a5e3c55d3b650dd1ca59161cad5d3ad0cf0ca9d752593f35f)))))
(br 210
(br 156
(pk 4 5 0x2924b1d287c494f19f)
(br 181
(pk 5 13 0x29f5677654b52976be58cc7e15350515be51b6dd64f)
(pk 7 19 0x54c1dac97c9f35e4f16ddc057c93ceeafaa76f565b2dbbbd45855d306af495e2b46be5481995090a90aa5366d49ec16db249e045286772b8c860a6862bb68b296083ba2f362b480fc8c18d53b67285b121e9b14d9150560a3c1b3b4c55313864a35538b4337cff18fc87fc14aafd8c66dfc2434764fcef)))
(br 184
(pk 0 0 0x0)
(br 118
(pk 5 13 0x13827eb35d793c16adf738aabf6ce71526dbf348f9269f4fdb778c1355d)
(br 186
(br 213
(pk 6 17 0xb69a153152fdb4fcd5e12eafdfed2af03138074855f4d0929933b74c301d7af157edbb95f0207de7eeb274d25a9a9af84845f0a9e936d64ef7f)
(pk 7 19 0x4b064b2ce276f0355652b659d2cef5f01182aeaf8adb5fc0c05ecda2739011f7b686da609dc149406913f522aabf7de8d12debc7a6fe3c9b44bbe529bbc4158f318ad5eabfb114db151380bd7e843a9928ab2db9a138977f580c044e13bf46aedbae693))
(pk 7 16 0x121d15a7e2357ee9aba181b1e51cb22aafef2b0ac57c08cc49bebc17819abfbd65ce963a4b27eae335d75d993bc457d4b562f93cac4c15b42bf8c94482e28661dc06cc249389bf75242d0ea589c94fbb1862fdc4eb5158ea86bf74aa4e8493c4f13d4c325c50cc4aae12e29644952452eeaf98cdbbe2c1)))))))))
(br 182
(br 184
(br 110
(pk 6 14 0x1cc1508a81c497eaf154b095b224cefe6a3f5bc110ef4fbd3365f60cdddfc740bc4b54506a480dd9dce9db4357b652dc85255d111a6a9dc1d2c2b294b86c6a493eb)
(br 120
(pk 7 17 0xdefe967f4bdf09072ba92b6fe8d722d82cfb2daba5b1d9b17a69824cf8f7fa46cd5275fa8b08d724ce609fb097faac47feefa2dcce6a425bdc98ab68c965b1925fdb9de22b3f6638f518d975e3a8dfeaa2c99cfec13fd093)
(pk 7 16 0x12f0322aea54923a113da358f4fc4d866a49522456430ceb6aee9b648d5b4b9f8666080e3a2b7f08ca52dc9da8c63c74233b26bf118bad0561d236c96a4a536afd83f6749b8f8622df97df0ac169fbee1e48b7c63f7c3cbee413b221fa7bafdb47d9126c428522858795b7ec889f1)))
(br 202
(br 110
(pk 7 17 0x39db3b57074f899fc2707ae77bc03e3b7cc51962b17d8c3aeda22b17e915f97b7cd6136fe57dd6732cdeff8dec5b535cd6c62f8edfe9394deca06d475cebf78a7d5f4497fc44ee277f4b0ac4f3ee40e445f760cde441d9676062b0b)
(br 105
(pk 7 14 0x13fe67abaa490fc88ea7c24223a1213a7ec8c26b95dbdfc108f62d02dfc8b95da48ba9f8eb1e1219c1e0ebe15a215d4fc44256adae2bc429fb781ae910a7f2c4429fdb5240dcf326fff13fa9176935f608d97f19c7ea8eb53eba14cd95bbf079ee3)
(br 195
(pk 7 15 0xa1aa7b45ef01235f0781ced6c4e2445bc248bf3e4fa2c98b2724425e83aaf85345aba7e0091f1579f1eb56ae33f3017d66ddd7f22272eadb183d7ca5a0b2bd1417d5d071c240799ae9)
(br 144
(pk 4 8 0x4fbe09c77993a964d3bf16d3d)
(br 204
(pk 6 11 0x26b781c561276cbafd3e209edf33fae7cbacd6ae25a4fd1aba96af4d9ec1c4597528d4b720cebbbf5f)
(br 185
(pk 5 11 0x37013b9d6de26cd7f226db57f29bd64c137abef65b5f9532a7d7f26b3069)
(pk 7 14 0x23f26c9ad3f3d8b4e42747b13ae911d4fd68af93b753e5612148e91aada9f9ce5613f20a6775393dab394d521ed93f11122b0bbbfc67c09ad358ad7e0f4888384bdae22723d916c92f72126df390a5f10a7e27b657eb8770ea21d5a8cf427fc68eb9acb6afa2d1a4da9f917884cb110b68ad3fb64feb96d5c6713fcf3)))))))
(br 110
(br 194
(pk 6 13 0x53d2ae865df104ebb4be94b18795decbb940e73bea48aa1d3b122a890c4e19aea68255f4549eb)
(br 197
(pk 7 17 0x269db7d2e1976d9e22bde0aeaabcbca56c8a5abf30bad92b3ec4edf56be2e82dfc1e6b21ef95a5ec4b6bade271d12e1ab87294d2215b7d6cd6453ef1864c5757a915b7d366fed4f49616246f1f75ecb549aafad932182d6c4eaf2b0567754fa9f789e97416452f72c49f65120f4909c7d5fe6c13614c793f427a9a6bfe3)
(br 179
(br 106
(pk 5 8 0x39d0d94caaf14429f447686961615a853ea47a7754165b1783)
(br 195
(pk 7 15 0x2fcf4ecfd65cc457a92ee46567fe6a9913585605f6722df057ab77bc4f552cdf509d378a0a5910e1f6e995a8cece9782d534b0728f991f19f3f9f67ec2cdd14d530694d6779fa452d4871d)
(pk 6 14 0x3f74f3abe27ba5613b9c5e15f2ba52dec88ba6354742b329d350ddb60f7f2231eff7535b227071dae5d4b63910eaba683c310ea816fa0f5b225b22fe271d110f49)))
(pk 7 17 0x3a603dbeb7d335087cf75fc860bcd81d64fd4d3ecdfcad9579cecaaf07ecbb790416bf317f6b2b333896a58f0d8c0f998f2ebd73a922390b1f741fadbf6739107ecaa71ca986d7f9fddcafadcd13d505307e86d94d0f5d350d4c1fd245bc38e83304deab65315faa8851150f6467cf456761d0b123ba8db29ade44ba17bfaa7541d2ff1))))
(br 174
(br 106
(pk 6 13 0x3e41dcd8a814d7f10f88493041b95f6fa6eaf53459821d8ddfb1cffe9ed5219c93cec73e2af870ed3dc29bfbf19f)
(pk 7 15 0x1d6dee726462ab6fedbf5f0a3e6df459ed507b9307bd695c39e98a6c7e1c14ee946d97f09ee7b2de9abb547e89b1f873e5562ebe3a0926f3f4edcbacc47356b2efe63108a67f7cabe0fc77c45b0420fdff67c131d092866b46a5ae8a9497dc8d434b7f3be60e2be2dac1))
(br 90
(br 106
(pk 6 16 0xf2af8bf0b469ab42df70af357ca57f468b01ab85eee7e25e3f22e8df7368794d3bf91183cabe1a6a4bf62cea516b557609f2a4e7bfac027686d94b468197e9f657c93e26edb9)
(br 105
(pk 7 20 0x15c06b6594dd3f4fb1e1f80fdb21a6da3724296a3a6cfa29b67696d96feb29b568569f87e0574a7d476c1f5dfca42fb7b1f5c15bb63f983721483e659db446cb98f0e549585f6d461e7ee6f3b4d3f812ead9db65cd24da9fdf8d95db64c08f29f202f6ba4125a94debc63ed74edfc56159f69afe26e7d64fced04c94ff7cba969fa6abdcc3)
(br 99
(pk 6 10 0x6d0ec5afc564fc1f95ffb2b808a6608ae7c9f856b676ada145a8cafaaa7c561fbe0af7d5c76a37dcee9fa5adcfb9)
(br 111
(pk 7 15 0x36a0e6cb93e5d3022e8568be7722a119f5d33e4047e83c0695d3baa733ea5ead01a308bad55a42b028204dcfc76d876a308cf7bd6c0edb5f8aa8dce928c08336403f9fa21e6ad9ee0efec9176ab1c1d35cc3)
(br 123
(pk 1 1 0xad)
(br 112
(pk 6 12 0xeb4fd1b91b1e4fced5ddab99dcd3056ed3f0a6ae2316c058fa4b795b2af18fafbd0dc816af5d6088be9ae954deaeba74c0bee48a9fba70e7b8a6655d609d30a675c3a1a3)
(pk 7 15 0xbaf9de2eef6ca5b97f2e83b6618fa1582cb21fba6041b53a196e93bbfcd1ca1bfa6a957608e70fc4abc79fa524b86c17f356a301b0a7d321b67ee9b8f51f345916fd37bb9f8ae9e2ea5c5abadbb22dfafe23365bc9b5aada9686a32586c824ba33b575250f9b9ad)))))))
(br 144
(pk 6 13 0x134ac4e0eef8ba270f71d7c8ad51758d73ee1e158ab040113be456a84e262bcd2c1827df4e8274d468ad5a1)
(br 118
(br 194
(pk 4 7 0x4307ea35714e9b0cad3f71866af5f)
(pk 7 16 0x9b5d0e83a6f95396df914aea21fb8fbb9bd6ff4cf92b530269fd361b509e0faae4a5f21f8e9f20686b7435f2be6f138e864a21af933b6df903ab5056d87fd5ad6b2edf0779b23aa8842d69525bc1d0656e30b5e55c30f24db6a65f3a650ab5b4753f0a8bc74c261f8e97686be1845e9b232792cdb571bc747ed0d7cbe298ca6b5146b23f0bd542ebe7ed6c48a576d9f60b9f))
(br 194
(pk 6 12 0x2baebee6546a92ae25be575d9f37d752d1bccc6725765c12aeba2b55f4a49ad5f3a5296ae1e5ddf0ad954c33568602a11f2df124fdf3275f)
(br 106
(br 204
(pk 4 7 0x2b91ab3819cad43a3f65268fd8f296f0f5f)
(pk 7 17 0x6669fad44fc575f0cab6f706d456c795c2f15d7c4d85317c0dabad419ab8aebfcfaac37bd4cb21c93a6aabb611a2d52e75aa5e076abc798f03b4db256bf22d46ca5a9a308c79725b297964b65e919c19dfbaf88d3915866f9b6de06d5e9f55013d536cfb3448dbde6e16ab382daf8d767281d2c136f957a92cdb6f7b07af95fb9d21e51aa7b60e83f715fcd82335d53b1595))
(br 226
(pk 7 18 0x334429f4fc9fa1570ee7e8eb9c3e534e7a63a9fa98647eaa7ed6456d8a6c560f4b53a8c5a9a2a1785298754d9ed2fe49a0f8e7e819aa6ca67d5756967e992acc4ba1fbee5b5dc798f74df73f6627e9592d356fe5c81f8a91af915ab435f)
(br 120
(pk 7 13 0x6c89c29e67eb29b90935acb81b7e81b23621eca6db2b684b90d2dbea6013d89c271b5c7c79bd347dbb563ba62fa3268712c1a3594c1b15c1935ec9b944ddb03aab1e13b23efff6e474720fc162ac92b82b62dfd580d255af079965b0cc0d2cc9aa4fe402c38ea8cc8c1db29796c1d1abb8f6f518ad5a1)
(br 160
(br 98
(pk 7 14 0x975315ab92fa6294ba9a189c562a697d9d4ee45974d5365d2de82452bfbb96220b9096765d4a8e845954c3601b2d50748cc547be53b1ecdb1c2d3d92319b3f50ea627a309d893ba25f355579cdd34b578ce3f4f59e4b39f70dd47e7a97cc7d635a27fcee9d7f9)
(pk 7 16 0x297a31f8d7a61344f493d307fa885f7591d959f2353e8604636a73b8dfc79dcc5cd233309b392cdd468f71e43011385f3e63f7c181b0b4ee11d20f291779c093dcbd89f50dd2a6ba7de9739439733bd21367b2e84de5eb2b023284235556bd315f949587ac52dcb2e51a94be7f7f907b6575fdc2f2c86678f2d466ba631a7dc2f3b9f74f719d2f9152b27c3763e8723))
(pk 6 10 0xae6f9e8ae84c4a111abbcc248bc4685fc8bbd3a98e8323be79a7fa62487950fdc0eded97c9cc1fa7ea1fba7f23)))))))))))))
(br 174
(br 112
(br 194
(pk 7 15 0x2675347611b4ed492a730c4ce61ebae0e5192d4c32cebf306afb89d9beb3d8aa907399da920f0d5d162e3b5fa1b08531b32fae75d24d90773e216b476165c52bf07b6ac5ae7ddcd976f9cc328d34a339078616012cec3e21a8aa97597e4b9b36d38b89)
(br 106
(pk 7 15 0x1d6cdacc6a138a85d3c8d656d25edecbd732f99c01539aaf2590f7154f3ac299643c5a0dab36de0eb31a93d5c14e9caedfd77e761bd3d6d5aecaf7e2daad84df59aa671e2df5f8a8080f0b4d455495efe9c5cb24ce568d5d81c0cedb5be86cb8a78e1ab7b6a910cd53cdf788764b9)
(br 90
(pk 7 16 0x2a164c5f686de0ea984915d901d74492d3a383f21e5c5301fb655e1149e58ab66fc7eca66f3ed166c8fbae8bc7eca6b6b253b7838a8b82294553a8ce5d60e63f6536f0507974d91a92ca614dcc4a07bd6d65339477f6a98a8ec38be127bb78a83a2d6558d9f25f7)
(pk 7 15 0x6108e03e6b63b13bbcc32f128475d12adab09daed1eb8de95741986d8b6aa9bcbcc40f99ab2427b081ab977ee6aa40525f6d0c0d5d4a799227b32905a7e674d9299c74d87ad97186ab33a9c2327c333a4ce0d5f78a859d855ea8717))))
(br 177
(br 195
(pk 5 8 0x8f69b7bb08c21cd67da68e86ce054e0a051307c91726a9cd6ba03b9655d2553e4a67)
(br 157
(pk 5 11 0x171d3050c612ee50d7f5c1e25da631c2d1d0b92982ae05e87b5cd686248f)
(br 145
(pk 4 9 0x6103a055f23d169bcc35bf5ceb4fb)
(pk 7 15 0x1d9d0d342b40db43cd9acfb07ba1b6fc8cd955a5ea745abfccd67da670bf39b6f1a9be4f93e61933d5120112c599355b5825b129826ce048f245758f745917920f76b267173e454aaf9124ce5b398a934a39e48a982c30c13e5a0ada0163a1f32670b5c7e5dc92676d307362e73478999b5f24cf8e9a86c35a25157dbd07ad9d1697aff5f254fb4d0f))))
(br 192
(pk 7 15 0x4a86dbf2072d5b58fc4ec97c8492671d0f84ef96ca1818a87cf94a7dc284a125b2cce0f63f2671d0f87af9974687c1cda1d4a07c9498a832210ebe5349f0fc55c03deaeb4d666cb33899c3d371d12a1b7d055a7abf14e0c1faf81c4e2b0c9e1)
(br 194
(pk 6 14 0x2cf98a8b8fb83abf15dac91708e73c273f126278703b6b2586181de68645a1b2584d7d6a4949054cf5f1c86effd569e874b505d7)
(br 157
(br 179
(pk 6 12 0x3c96dc25f7c0b03085664ed51543eb27657078e0196a03c751fd57ddb4069d7e87b5db58eb69623)
(pk 7 15 0x173d3b1d81a671d87d5d6d4f57ede0792da6f131da198e5bab2fc2bf01afc4ab53c54f1575a6ad2fc7616e4abec72fd5aafbc4530b8906e5ab6aa82cdc3a56fdc3a799efc1696f40bdfa5b7cdf06afaab680deab533878550df33610bab5d854295dfa51df7bf21ed03b5d5f43ebb3))
(br 117
(br 195
(pk 5 13 0xcf55cc9455169e760f40e17ca6709ec74b4d1af9811d13fc447d1435a67a7)
(pk 7 15 0x117d67dc99d85cccbb0d9a6899c1592dafbd39169e940a5a93d16f986b664937288b7ca54f06a036f1c4beda3d5ab31f2948f6da2864a6853cdf5b6c313c16fed846b19d5a4585c95753385333aafb3a71d0ed858e63cc2b76516eb651539a8cc4553edd576a2b4f61f2ca6728ea9f5cd0a899e9dd64b6d45a59b96fee31df7eb7c83a9e159b82c3f1))
(pk 7 14 0x66c035b88a8b25a39d3255a2296a01397f25a3d4c4e2d4e415b60eada1a2c192d1ca3bff43cbfb0f7442298900dd66ba729e2287b8043cb369e435d387b9fa035bc91d17074142cc7799ad65338470e6b5bc940620a5e06ab46b4cdee4c798b2ac3a3f49622efaffc4f1f9)))))))
(br 184
(br 144
(pk 5 6 0x2676741e7c93dd70c53bec9e860cc215ab41618093)
(br 177
(pk 6 16 0x7319737d69a159ed11595c95f19b9f8ac1272abfbe7b1b02950eef6a3cedb431ac15f2ae19b046096dbf3ac62e4450bdf299c4cea283)
(br 171
(pk 7 13 0xd409b4fd9731131f0a2be9f955701faf3f15a2a1fc90c7dd7cc2afa1d384d80abd1b19b46a7ca7e35267639142adac62e09b05c286f4ae9f98beef96d63bf14e136198199f6a3f276a912e1988c3a7ef17c8fb6b9)
(pk 7 20 0x7ca69f29a60b64b62b3ec4cc3cfac61934c12676139a493f76c643396309d7d8499c18eecc6d7c83b1c3197788b982c6c7be4d6c2af878c765cd7b5f31643061afe4c17276036edb58e1adbe7acb67699e58544c2e0260abf1a1f))))
(br 186
(br 202
(br 177
(pk 4 7 0x2f8c5152f1b576c17c96d)
(pk 7 16 0x53dc6df57cd67d89c3d73c6064fde179e67acb8d45ae04acb58f3dde761e13ab92b282cec13d1ced423b0b18fa627014d2505d4ce778659ac7a216f03a385ff826d341627b65639bf9db7f5a7eca05024b0639b677b2d14b6016f7a8b12c9d6f99ec730facb4f77cff1931ce25d36460bb405a7e23e13bebf3f3b37ff6d39c042e1f27c9))
(br 117
(br 169
(pk 6 11 0x49ea4c10c1535428a5827d8ead846310ea2d5b791977a1abc3e17e322de2aa8d37c16d87d49fccf2335fb163eb)
(pk 7 14 0x28d2c3bbf7aed9cc36730dc5e3a452da7de36492b65fcecc14b8635b9a1a3494eca3c595f433b7345a5a3418568d45a9df296345b99da5f88c164a91d0f8108b86a4e6c8b768d253d0e559236fc69d90c9f9dcdf3019acf37cc958d0c1ef))
(br 154
(pk 5 9 0xc62ad905c63a3957bb1fe4ab9cf2d1e44f2c7f9b3b)
(br 213
(br 153
(pk 4 7 0x8ba4e62b01538c9f8aad830aa5)
(pk 7 18 0xdab3b85d8ad96d13f869b5e0cbc33dcfdeb5632cfc55ab3dd1410bacbf050768aeb914bfd4d305922afa3ea699545278a85ad5db431f52f2ab0eeaed5cfed8ae3aa3564ebaeda1ef97fadf3b8ee55616b7c9454faf43dc86771bce9922adf432b4176c5d257b2454ec082e9155f27a2c562a766f9d82c567e28a762b3f6d17c2a2e153b74db53c1ef))
(br 81
(pk 7 16 0x1355f524a0e549580b7d3a4fcb74856cd1ac754fa01dac4aa9bb1e2bff7b4c3a2aadd2af4b0114d59ac4a4977f2e6d8b1ca6ab83bdb014d6fb6928a82d1cb67d634a2cae656f9de957d57a57cc7ab9f588a4576dea2cae45e53fa8f19ac3746d5ad)
(br 142
(pk 6 12 0x79ecb606de86c9726fb042e02036c76d9985fee2d3b6de2974ed8bea651d3f60827fb82982c5c937ffa2c79)
(br 177
(pk 6 14 0x9435eacef5f12d2295433b929045c0496ade9b7cc62a02f6396b7d8f6d5c57eddfea19dc0ad1a1b19dedd5257f1e475db4325304ee2a759cadb29dc56acd)
(pk 7 15 0x3d90d45011528e73bd5eec152709ddbecaf4d5fa3446a0b283d5f0ad5623157e5c723aad4f09ce42f93cfb788abbc9758df27cd0b6d8970c962743d91bf6ca80f12aadf433dde172348d620600cab651ac7cd5f7a1a8a05e5aa89d8213cd7f73781a189ea660b91e4305d386aeb6af773f))))))))
(br 194
(br 166
(pk 7 18 0x7f6d578eb15a7e7db386634305d3c4f43ce8aee631b9dd430be1aa2b057d1feba6707bc6b7cba5561b574327e2b3b89089eba961b15aba1d1ebe57d3e27e8d4eaec60a2f1749fc7744b8bf4862e3a53385abca92af18c574a92dafadf434b13f64933a7e94b8b723bcd)
(pk 7 14 0x4fdb54f0d1a0bb259584568d0f4d39b7c393c1690f28ef2ebe36928785a9a0ee6f625abc1e0e57b2b1cbf0d1a1dd1b3f27d7c0f27b103dd170f990dfc56afc3664d738fac5b4cad2b7c4df57c4fd1d685c58f165d853e14ad7abf459cb57e0af14f8be3356969))
(br 202
(br 166
(br 179
(pk 7 16 0x326a7cc414bc6afa2d5cd62f866fe0bf4a5b08a9f358adce1f649da7e0c4fa5b684da7f8cfe2b7387c9f6d15ac9df329adb30b753590335a7e2d1653f075472bec263cccecac4d80ffb6ef)
(br 189
(pk 6 13 0xb206c21746b787c08e5b8d8e2f8c552dc619b3a2f0bd237d56d1be02af553f42b4c3e144a25bd615d4d3f)
(pk 7 14 0x8d1580c99ddcefeda6f37aebed89bd751b7e27f6983f2c847615b0bb9e7c9f57d168d1f58add780e580cfb31ef7f236680d3e4abaaf8b5b4f2db24144fe72dac83ef9dfebad8fb17a73f9cec2777d807cb5043ba9ea8aebe1cb79d92248b841fe770be6f1974fee7c6198bc11dd2385cad4f7afb082d3bb1a9c5b1d59a3f4c1731bd5fe945ae8b57fae9)))
(pk 6 13 0xe7134d08dbce43ed91cff27c5a619a867c093e4f07d298ef6c84ffd1ce64a264d01ea1724f06e7bf080207bd75b2ae2eaf))
(br 154
(pk 6 13 0x7958c98e69f828ad7e7a0d8f78df8d7e0c5645a4f72b31bc05cf8d664c16afce4336fcfc9c1c3927bec14544c094f5983f37613898083a5)
(br 120
(br 87
(pk 6 10 0x13dbdfc5414b204a6c2f48592b074255edf3f1b2569f8b463cc4ac2587acc2fb84d0819b9e959a7b9)
(br 187
(pk 6 13 0x562405e8e90351c9451e5d5e621be30c46ea73ba8c9eadb2158482b0988564dbd4236569fa778b31bfb9)
(pk 7 14 0x50bb6751c46b78bcfc129ff58aca33b828591505a50ecb44b5fe9c27e7717c60e8adfe97d93f46a592c0d0d5c142f2368f4e38fb4fc56ba158117fa068bb2d05c48445abd5638ad8f13483affbecc6af786fb19df14ac0db1e2b9c5e0376c0cac5f1996df7a1a4c7b08b4018be2f45adb1a8696f4be98295dc50cd65bcac1d9ff5bfb9)))
(br 210
(br 192
(pk 7 15 0x3c7ee3573a7fa253d0a51c53892c99f28fa69f80c96849c130715ef7f7678a7c14d673bfbb18acd1acdb79dbf93f357458a173d1db2eb01c3c9e508573835721975bcecb3af20cfafe00f561eed952e4355d32753f424e35c221b0b78926ab63f2bc497fe71d)
(br 166
(br 187
(pk 5 10 0x27f8d6c940487cefe09a7f092a356e84fee9b7ae8e85fef5203698c74a1f3bf89)
(pk 7 16 0xb3efb816847a257e4fc24179e919d033ea2e94b1513f4b6f384db7e3192ae0aa74585406a5339f7e918b6981b9e7e39958dc714b69de192b181378c06a6e702e13bb31b691cd8d8b4cfc746f81c3010fd74c1b7d923aa1fe315ceaeb64de9e925b1d1afedf8caadf46b568bb3eb))
(pk 6 16 0x38023503ca00ff3f57f6601c609356b6a33b98b1a1de463fd588c6a6b0f025e286e9cfc230135d21efddbe253d02c6b4ecd893560287481b1d082ed)))
(br 90
(pk 5 8 0xbd5e96120e508ff94d91f9cded9599283c5efb5b)
(br 106
(pk 7 14 0x93e0eec63e92529436cb092a379dbc55fc019fde8ec226dbe2bbceb6d6f46d998e5bfa465a68d15442762ba8cdaecf10a9e9b6fec227f4b7e3cfd8deb550aa9fb7f11c6f09b4695a7efeda8bb34127)
(br 98
(pk 7 13 0x11ab5e72c8634b9ed8093bd66af13618e9279032789374136c7eb6bab5245310cc95f747066a3f4c1369f8e9d36c7fa7098aa5a2b09b0cdb53fb3294d59b78669e063d6715cf4a5db7f61722f27)
(br 122
(br 86
(pk 0 0 0x0)
(br 206
(pk 2 3 0xc7f8f31)
(br 166
(pk 7 14 0xf5d6635e776f7d8bf7d98eba0cef8cb69abf31ef46ab4075e6f0162869e059fec6617ef72011be0774fadee51b6674c97e16f9e9fa3d1f6a11f5bfd373e1154116f0b980d68e5556f2e10d05d37aad3efee2bbecc2d5682fb80e183f7eea17ac23db4ed96a30893d331e74d0eaef8e49f615a76f2f471befb5f9be4172c69)
(pk 5 12 0x612e808fa0fae009fbbad5bfb1e29c0449628cc628bee49e2f1506fb5b))))
(pk 6 14 0x21b184906b30cc95740cc56dd20a3b73e0b4a7f5dfc9cfb13fd37f05572ebbadfa49e1364e0b1ae1))))))))))))))))
(vacT 196))))))))))
(vacT 126)))
(vacT 131))))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

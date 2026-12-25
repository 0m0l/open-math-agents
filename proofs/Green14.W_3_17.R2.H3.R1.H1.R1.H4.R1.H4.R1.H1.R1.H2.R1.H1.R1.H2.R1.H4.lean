import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4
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

private def cellTable : Nat := 0x1000ea8006f1e077e001c30001980078c003f0edbb50002d3b2ec1dc75ceebac779d5800581d474e000f2749d180032400278e7b9c741cd80033c003da001cc729c98006f9c871e00053000ed38ae21c670ce5b85000a4382e0400140dfb7d0006237ade1cc6ee00095000a0372dc400224dbb6d000d1800629b46ce0004f00031362d840039cd7b5d00034800161ac6acd6b546c9a98004f9a869e000f4699a536ad21ba68e001110004d342d040035e0005c6799d33ece40022ccdb35000d98006319865e000a6659958002b19464e0017a64991332c84002aa0018e6398d8003518c62e0011d000398006818861e0006d000b98001218460cc2b0461981312c018a5fcc7afd000cc80038c001acbdaf45f179800589785de000da5d9758002bc000d6002050001d2e2b8400418b7add0005d2dab64000c0b5ad45c9692e6b44002dcb3acd000c18005616458cb2ac45d1612fab01a257e0011f00037800224000ecadab4571598005695855caeaad000c38006c15454e0017f000a12a2a815253e000de5394d2aaa64000be001b4529498006114851e000c7000e028aa214650e001745094180067c000ea00055000dc8008a40005c9da750010a8008b1384dc9ca6d00006800021344ce000070010b262981324bc9aa5c4f12d27a964003c20003e4a9292569413e49c9fa4d0007624a9214048e000dd0007e8003d92047e0017c4791d2428e12246ca5a350007c8002a11845e00131000418001f11444c8aa25000a62228811643e001810005221a8640023085a15000492128440025e000ea419058002e10440c83a04439018002d400312001c83f8fd80009c000207d9f50010f800818f83dc7c9ed000ef800058f43ce0000f001151e2780f23bc7a9dd0000c800870ec3ae001ff000f51d2740ea39c769cd000fe800740e438e0002d001011c2700e237c729bd00010800078dc36e001f4368d9800134003dc6b9ac360d51ba6a0fc34e00136348d11fe684001fe0016c338cd19e664000fe001bb000181926440013c6398d000d418a620ca30e00168308c180027400322001222f8bd800658bc2ec5f974300b91965c1002dc8c96c578b580042c002b859965000b21625840026a000ee2b8ad15e564001a200097000e9800670a829e00170298a515252400334519442a8a1800578a027c5593d000b38002609c26e001c7000251324c4003884b92d000c912a4a4001660016a248911264809a23e001470006911a4608e22c4e915000bb8000a40004a002202188510e4240042041905000f28007e8801fc408fd000f98001187c1ee000381e8790fa3c4003543b8ec220758003a0741ce0008d000430e2380721be00145000478002d86c1ac368d5000610d23406e19e00085000550ca324001e0318c5000608005486017c308bc1985d1122e40017a000430001a0b22c40006c2b8ad000d60aa2a400328298a5000480a22805a13e0011b0005f09a2604e12e00179000d3800144000342388d0003208a2204810e00067000ec082204000f41f87c1083d0921e4002701d875000730721c04a0de000e1000ab06a1a400116000570003806218400046000120b82d8007a400400158540b02980083c004101384d000ee04a1202808e001f70001e042104003e00f83c0881d80079c000880d835000eb8007281805c0c82c0701505e0a03204e001a50003c022084001440781c0480d06606400162000cb000400120400a01e000cc018050160203600c2d8042d001

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(vacF 130)
(pb 3
(brp 135
(vacF 135)
(brp 126
(vacF 126)
(brp 144
(vacF 144)
(brp 123
(vacF 123)
(brp 153
(vacF 153)
(brp 117
(vacF 117)
(brp 105
(brp 75
(up (br 99
(br 141
(pk 6 14 0x3f4a47c9d2ce9b4271ccab740e75aa3c6401ceafb82d85e4e9e8573ab09d531395453772f)
(br 156
(pk 7 14 0x2f5dc95fd191542ae8f9bd38aadd1e05edffd1ec23e3d130cd33c09506effeb3bb4bdbc78f7c83d72eab6a9ecf274785faadaaea267899cc4fe442dd832a190db8ed38f6a8284da23c87a50ec1957dc2ac5c7ae5299de11dd7f)
(pk 7 18 0xe4a11bb36e555d84b71f3fa3aaa3d7b1e5bb29bb9fcbc15ddcf3bb5551cab11aaae3f4f0ae54dbb762bb45e53c2ac43e5731278cad11507e91e2b9edccee903b75e4783c75299b739b0bc950ea54b7778fb085b13a2b8843c0575a5b97a5b54f225afa29cde4e8eb552ac49efb8ae0cdddf73f8ae54bd03)))
(br 101
(br 87
(pk 7 15 0x7678c8f3488cb6812b97f647f1b5f95d642acb24b6d14bfade216e8d894ee3d3ad3fdf9a8771b798f95d652210b757e6a5fafdd9fd1dc6de64d4f4320c947cbcaeb29baa393547a397e9fc17f68173b9278ec6a3952ca0f2b8f30472dd525515c0b74134b462096e3ea503)
(br 91
(pk 5 9 0xda3cae6f3f43a1211cd44cb4bfeb468823f191ab397a9)
(br 93
(pk 6 10 0x1e325ebf0145f70212818ef643f5926d4897bc8c81523fa10b45b5ba40d29dcfd64f3b8ca935)
(br 89
(pk 7 14 0xed174da68eafde61db2313b995aab2f5a5931f65e597f4c4eeed2f3a17b28da3809953f17078331e770552241e243be9e0bdfd4bbb124f689dd889e05bad45c3386a56754d4473db546a5e0a054b863dbad05364f67)
(br 83
(pk 6 16 0x65023e470bc92b91d29dc3bf9d90733e8a95baf3593b95ded88492ac9e6d5b2a786c736ea7836419095dba941129a7b17bbf25bf85ef3089f7b3d8253524b815f)
(br 81
(pk 6 13 0x1954b549e9ab2f7ba17ff5352e19a06de591abb804b7fea6829493cd92c6c4b52366ad58bdf20a9a940784c154f9676d00a1ec5fd4a8a13bf)
(br 145
(pk 6 14 0x178aedd3a6bbd810c4bc0e6f1f8f7b17879f01cbccc3d2b41e2589daff062f191fadc7f253f4bc3c103c7e33e44bdb3a9)
(br 156
(pk 7 17 0x4a37edc12dc65e4487405dc2b47b781cbfb41ffdb8d633c35c7a3a73f6fbafe96e3c641dc1477dbb297820f192ff3d23f89f5a1c88efdcad1bb4505de6f2e1af06af64bccee5e0bda1792363d0f07027c2f196f02961a9b05e4bcc14f8c8fd2dedb4741e5ef207a59c21418ccb70f4bc97ca59e696da533f815f)
(br 171
(pk 6 11 0x1346a1e6ea57f4731cd7cb736d13171644cb296975f35128c94d9c6063a4bcd657b6873793f52b74a6b2592b879a9defcdd7f)
(br 177
(pk 5 9 0xf3fe8fd0f35cfb814ae18344f9a9782bd923d95c96ea5d5)
(br 72
(pk 6 17 0x114b7398febf71d59047a249514b7653612e6a5e325bea9cc7ede04ce68b8b9786d14d5b424bd640bda28c9ccb77925dd0d425fbac9b0fbb40ebd2f02944a0afbbf4577f)
(br 189
(pk 5 12 0x3f3b87ddfd361db29e5e0f1dbfd3ee9a0978c84814ab24d2568bfaae7fd5)
(br 198
(pk 5 9 0x6de64f594713dece964febe02c25295cfeb3aa4fed0efaad985)
(br 174
(pk 5 9 0x1d17a26976acd97a94473b82964ebee6a8fefea55904feacaf)
(br 104
(pk 5 11 0x4af545398c96e1e63d2c09b59ed7b3fea805aab3da0f129ff55ed64b7e943)
(pk 7 20 0x7f2e6cddc9287978257efea5cee4da787f5e7edcdac802130f27a6b29b2bac97f68246534dac9d8043c947e6d1cfe2f238d427bb1ccbc160bea804b29a97ea8c908f786036266a974b2f19122b7122bfaa6a92c678625f306178ceab98fdbcb22f0d9f8c92c3cd52e7fd56d))))))))))))))))
(br 77
(br 81
(br 159
(pk 5 14 0x1599b7434d5546a3eddb694e96319e52c6dcfd1a827f09a959)
(br 141
(pk 5 8 0x4a3d791dce9470f2a0f4ea4a1454d479150f47bf7b)
(br 95
(pk 5 11 0x17a2a7f4b35cde6dc627b157736e18dfd2d48da69e503)
(br 143
(pk 6 11 0x4a8182bf73fa5c9a3e133ab761e1dc16ed49507a5cfd054df26a9848514b70f77a5af29b6abf)
(br 162
(pk 7 15 0x9d3fe0853a59fdf4df0a539bd2ef34b4d4efaf8a667e132ad7a97778fb766a23cdba6a679503654df0f72825b807a182754f2d1ca0cb8ee7d0169c7b94aaafbccf83cd71e92f7d560a81556e51f378f52ebe99e1e6a61b5)
(pk 7 16 0x1b73ba1441ed75541def52c7e8e7f35f765ea58d9ae1edd9a809e80a36e36f37d25a3c15058c66c7a6609fb8d9ccd70f96e51151c7bde39414b79da96e2fb94bdfdc5562a9d6a3c19eef1eeb572bf7073e11c5b339bb1ea71a8f052aa7d7982939dcaf903c57c9d46cfe3a9ff089a9))))))
(br 93
(pk 7 20 0x81b6e58ea4267d54a889213b84a1e76c833887b3de4e8903d2ce89431c92c0bcf1277625ea4a8ae3c8f95c725441567449dca87881b6e9683a56c89ff20625dc3a24a84f0c5e961ede6dd4ea207ebd76795da274ee54b254533dd4e39215963d7e8573095c99ff5915d50a879e43ecb449624ee772e19a27535c4b86c46549c315d5350db94bf71f9fa979ff4f)
(br 141
(br 67
(pk 7 12 0x15256cc0e87e5aa026f2f339e550dc31e01d7e3bf94d0f43e53db874e78c9e40b950cd2c28145b278ec57557c3ba38060f42e2db5137b55ae4f76e72b082c70c14cc7e6ba50fa73ce8f27b1)
(br 83
(pk 6 11 0x7928581c422f027b2a5703b2874e78b61562e3bb83cdf3403b7d344700d8bd85042731e3d3b82df804ea69b)
(br 97
(pk 7 13 0xc64018173b91c9d7679dc32044b1b3a6f6f98bc86ee0d0cc5aa3e69063e573987864ae1e7399ef23aeef5103735bb07ea242013be4f296aa078fcd052395caaf9f611bd91d2e5e4a4b9d1ee68fc78373a0a0e31bf3b)
(pk 7 12 0xd9d4082cd25d1db301317661ccf15c3f5fd45c7c21fb6633254d4bf26cc6c58e7a8145d696387e8e9a16fc0a770ee1ed7dd9f723b7b21058e1bbbd8380b0297e5fa5e0ec723a430f572f799a1b8da5c264de3812f0fbf65))))
(br 83
(br 156
(pk 7 17 0x3eb8efddec9708aad4799766c35c5d8678b69cee4af6ef6504651381071504c8610d382b503d3ad60c14f6ca2baa3953903103122f62126e70c65ef54f73560c5eca2ab50abbc1ccc25ec55fa7c354167ba0c945458e48ada979fbd0e4268a7e8f5de7318472733e13451edeadc1b273e2da678628e3237aa73dcae387cb)
(br 120
(pk 7 16 0x1dcb70fc6dd26ec5c3e3319d997810f8fc787ce61eef1f83ec5f0adc3f3788658130893fdaea8eb4b74ffa782a2360e33d52f0f650f8105eb81b173033feec42bd2581aef54285d84273190cf1f6224a8bf2dc7d8b546424a9797e2a0873c77e82454ee0ec204bc5b013335d03)
(pk 6 12 0x425b33f19879559f4e02f62594135fbf4651462c25692dc75ac25bda8295c3e3237f08252e0a43379f21005dae32acbb4cf556721860b61217d5769c61129c4219e3d7b65d5)))
(br 87
(pk 7 17 0x6f338c6eb46a85736039bcff3f472a594bddd1c03278eefe296a8d9d96af2bf0ae6ca4eacbec072f1d9f84bde7aa617976797a912bf8a490d9d8c47e65612f0f79893fa07bb1ccd7328c8ca32e10cb86d4ae968ceacd)
(br 174
(br 156
(pk 7 16 0x6a8d4749ef6189035e9c556a5a93aab2f8033dc1cd57b652d4ca4a753f71dbdad4ca1d752577998f4104ea9d472051426fdc1fd51184d15fbdeadc431e929f84ed1077ee237f17846bd4a3d07a0323bdaf41fc8c4b77ee7309ca9fc0afbccb)
(br 120
(pk 7 13 0x8a2a3999454fa5857c85457ce6b51227f97b21354c4143f8eaf80dc37912f60e0ad1b62ae33022b7e1f791e51ca8ec07d518ef4677b0e6544afc97e57ac42c238c6aed5d198ecbd03)
(pk 7 15 0x10c7e24b709ab8322ba5945bc9684c72863790d7cf8b918bda69996ee67b8a1983af47d7b04150cdcd14f875452a096eb501650b00a2af8bb2b9ce587676ed53d6affa19e78edec9091157c3e05cd39a9e788e3b0b19cf7b654f)))
(br 160
(br 84
(pk 5 14 0x27a586b052f924e2a525ef32dd2f552e3f)
(br 72
(pk 6 12 0x478754063a7525e3c1036694efa9f32d099e4aebe2065f5b84ea42b93949196faa17a96acccbe7c24cf2e3f)
(br 162
(pk 7 19 0x1e67f77bd8d1253e93e1150f72ad5de13573a96af32b8492894cd356a85c9eca1da696511dc1537d894a4bbc27b1b6893e0c64f8108967053eef148795c4c2bbbda83c053ea60d365a1df84913dc26f67d17938f0752f4b0b9f5ba58c26b574b08454f842334b2df943e75612dd2d4af88ee5126797)
(pk 5 10 0x9d3be3b329282676e099781d27ef1ab5978f1f65a1a9))))
(br 55
(br 89
(pk 7 16 0xee194ae4a4dd1369e5e86de6651e790f6889a915c1b02bbe11a994358cc7f855c3d28ee21522173e57aacb1cbd85e68a9b6aef0909f632b0a77e68f33ea60c0bb7b9ff767978fcae1fa2aac614a8b6a9a655b8f665799bf067397d5)
(br 156
(pk 7 19 0xef01c268a1e354864ad6245de75250f3dd6a5ef315333cc2625450f099ee2ab5039183c268b067b653e1f0278555de8bd77655b8fc5efdc7c5d87cb1de352a777b58ee189d7f9)
(pk 7 16 0x261e3e8a0f09a5afdccf6ca099d45413842610de9d60ce62779ad45486f714246184cb709ddb2f21a6bd921ee610bdc1a28733dcfa5d9f084b739978bb0f97aa39995157e0cddc3fc8571639f2dfdbb866cf6433de060a077732848f9a8b7efc22a1551e54ee3e3b91f557a5)))
(br 89
(br 162
(pk 7 19 0x7fd84a770cd89c15dc3d926da89dc1c85c0e0a332ba0dde5bde8e19b049f43ac6f33eee0a1f3dc1b860b2e423b9381cf2b51dedae777987d47577b713854312e7d4e2424bef6030b10f866eab06de65e32ef6a0fbd5f4df47056b8ddc31e6f66fa382bbb283c260a3a4dc8e4e8632770eec48e370b9a35)
(pk 7 17 0x5e216106647d999c0ec2246cbddc3abbbbdfbb45e41e6eed13d40374bd9d413312bd021a67893d53995ec051c0b69cef99b1e0d923bea2e18d4ca26a41556d29d1dec484e8632b9a2cd369e556318864ad4471d6597))
(br 156
(br 85
(pk 6 16 0x8e0ef606676e073a3decd820bdaa82ac6ce9fceed9467fca8070f156bd67fc4c7b77057b71d8aea9facfdcee18fc36a8f4d49e355dc76bcad)
(br 143
(pk 6 14 0xe798eabf72061f02660cdddff0864940e40cea3e5bbf70f1b136af21ff5ea32ecf1b016109a2af755e4495)
(br 203
(pk 6 13 0x2979d9f798fc903e763f0525b48db1f82b552ddb5546d1ced88ed1399b35ea863935eb550792f679d2a6a83c901f26e405ab8197f487bc3)
(br 97
(pk 7 16 0x1b60a40dad25e770cf7848a5bb6fa0397de92c3de4646e794376c8c0b8087a6783e58ee1e5dea9e5551b39470c66240d7a0cdaa8a32cd20bc8098af5aa32f30696be753349d4819f554ed92038fa861f197a605de3f3e9c9d3b)
(br 188
(pk 6 11 0x311392b94239ca212d67c5ee15aadf543f7c208335e7c8cd57f0c53896716e04fe3c0a77271ef9)
(pk 7 14 0xc4645f4516f543cf09cd1c641139f0c633728c9e8911dc35b87e335ee057be4fdde49ce8b71f3f8987c65c31065b9ea13a3ea87ade9aa3abd074267c93b08a2f33b9cd39fa5e1138784f844a0c4e2429f2117de61e3217b16a90c3a14fa59a84da9b))))))
(br 120
(br 159
(pk 3 5 0x1fc46331d17e49b)
(br 162
(pk 7 17 0x840533989ee5b95c571f96fedf0b661ec57d44f71236bdc20140e7baf708c9f3ad450efc2733dc16b7770573df0984843fa47b0f95fa46ca88cddd940477454b2ddde7fc36a5e95cc0c91dc4af9cc47653500abe2f2ed1c031d8d8648795)
(pk 7 15 0x1ee6495c0f1f028e018c8fc06aa015b68fe41e40c75cc3e1e7f20647193b2a193a81c2305b512aee0bc0f9398d95caf4819770c20af4bddf861e2a7a8753cd54e8db863d0180d80c7953b84640dd27d7a163b33)))
(br 159
(pk 7 16 0x11d34760a282ba28fb5f55b30ed88d53b23bebf70e6973ad5b8f430833ee509eaafc3b7b7324470125cfafcae1ed70d9abafbf70f39a5de67ef8668aef30f07a73a0f6109926a219ce58752e631ec5b7ee861b3fdcdf6105062476746f891eadc3b2c6365)
(br 173
(pk 7 16 0x3b73fe5d87a67b5d34b908e452bbe87b5d0c3eb86d139e10987c8495a81b9d4f921f432b953942fa71512aec211ca8550c13a89c86573e6a11c55db197b430a96093ab561e9c4213557b15097365)
(br 110
(pk 5 8 0x2fac770ddc5f05cd0650c29cc2a7758e730f4d65)
(br 85
(pk 6 9 0x15db08f341e5445b7d11dec281e9c423d074307bb639a38043cdc8f3406d5142c0f47090af69ab7)
(br 67
(pk 5 12 0x614b803aae95a2da38573bbcc5466be14ce862404487f0cc2243d6a7d219f)
(br 190
(pk 7 12 0x473865de115042a1583972dc613dd8bb690a9b91c5b9d4268afa109ce5cf8477b04be243c2a5b89ceeb1dccfd56267a2a72ab07823f3aa284d33ca9ec496f866906c2243cb7b5)
(pk 7 14 0xb6d75e8283c571509c1b94e78182c7733e99e04729c70c0a8e9c473bcdc227098e639f210640a2a712122edecee8b841c6126d424145b3391c670523839ec0312fa54e57b0f0064df656bb43))))))))))))))))))
(br 81
(br 91
(pk 7 18 0x5eda9f440c54cf74782dbe82c7e320a773dbcdc3333f49e0801dff4b2997c7eea079728e16dec0573ba7e9dc1c6e97ce62afe8f0d77b21bfa3cfd3bb94ea08cea8ef1f811e77153a89819ef6dd3681398ff25e2f85658cbc84f35d38f7b2f3bd9)
(br 159
(pk 7 15 0xc0ca43b91e1b31d442c6da4317b0b1b69188145b4a9fe86e699429cb94bc8bf329b18d05d34ea089e59aba36474b9bdfd5f94c7b5cc2975f82179a59b4307bfa0d8c10f1db5d0c636d23c8fb5db4a585cbcc723b5db482a53b384e274d3e961e6d05c36bf139f09b78a774ca319a9fdab)
(br 95
(pk 7 19 0x14bdac8fd2e2f9a8bfa8b19be3f85aab210d64336f33a9fd6668fe4a0faa0cc7ea565f44a527d4bad5e6753eef4b7ee54f34cf099fc95b406e476252545ffd4a3d207e4f312bcfc96e7f12bdbfa532c963d9753)
(br 89
(pk 7 15 0x1dd6a5e0af4da9590e79b3a92acb5c26970672f7f4f2da8e36a56478970f6e84ab23cbdfd1f099d52fbb473500bbb5551cee70d35e60f6edb48674bb5dbb6d29a62e7a736b24baa0f6a828dfb)
(br 141
(pk 6 15 0x4d2d47d5174afc623dec3f42c66214cdef2372bd5e6549e69aeda4417369bdaeda4f5cf0d73b9ebf58d53d7eb4b021e3be79451f73d3be07af84caa683f766a1faf)
(br 162
(br 142
(pk 6 15 0x15138abb6da47bc2d717ab223eb507ec4fd27730b1cb940eee1b382a6e115047c3382131f7d433036f)
(br 86
(pk 6 17 0x13ebbceebd3aa294c17d55abb1766fa73ba69b29375797a5fb3c23bc12f0f37b7594773a94c3c4d6a7f)
(br 74
(pk 4 9 0x3fbd950f098d73bb2978267a32a5)
(br 70
(pk 5 10 0x1ba08f87af3aa8fedb9e72c7336e651eb75e61e6c2a3e531eaf528ffb3)
(br 110
(pk 6 14 0x3fd82ecbe3ef33282e50f367b520172879b352f1ae5e354d374e62f8bb2ff357aa382a8ef65e02e51f6e9b7d)
(br 160
(pk 5 7 0x1fd3b84f1635209b09ee3a8e54e0b36fa08c6a7bf99f)
(br 180
(pk 6 14 0xef84d8a929b7f6f31e938399b0d90951bbf857c6515238d71a9799c0fcaaac3d7983b6e4eb1ae7e8b1a97d138a9fc7baab1e03c2a397d1a9b4edd1e82a0f99f)
(br 200
(pk 6 13 0x6bbd9fcca75375b71e854d7271e855bb84e66dd48ce23398d7feb75346a06aaed0bb09695f176aaca84c2aca6c04267f3e8f)
(pk 7 16 0xe606e8ed59572b13694cca6f879ae7f0a6543c0985ae7fed872882a6cfe4b842bd6678f7353d97c615f17654261fbcc7a231a8ea7f2f5525a43d3ad567f594309509994d9fc8b55be985558db7cc2139deab2f1a9b4d9d47a6e80922a5f407ccf8026d2a654e4a133f8f0b078f8083dfaca67f6dc55ed4c17)))))))))
(br 156
(br 92
(pk 6 14 0xc45b1e7f41dcf015e673a8d9e47ab73d8cca8aec79d40b87de0dbe478d8a81078d9dcbc54cdde753e1b2dc7a753f)
(br 67
(pk 6 15 0x1e0e60f794efe953baffeb387bb07bcee82d24a7d2cd8f43efd6533fb5c771557608416966c2a3ef23d7eaf821dd1c6eb3)
(br 119
(pk 4 8 0x70c7aa73b93f8f057eb)
(br 55
(pk 6 15 0x2a39b5458c7b9f1f8943e581e7c7e96e65ba28ce0ed7a622d9c81ce63c67154e960af677f2299942d92a59ccdaf65339fe4fed7)
(br 111
(pk 6 13 0x184db8b66505382ad46b997fa5e2fb0b75ed558f655bad66577054bccdbabd0ab6a5ad4f985bab7)
(pk 7 17 0xdd79a5939dc10966d6eea2fabd1f8cd6a1bdaee1b690a8767d1fa39b5c3677a7e46b9b594b704737b9e67ed1b76e8ab59f1e6e8fb94b74b7b1391c7e08e1f93f8aab5dec173c6eea27779555eca918f677198fd2cab8613ac63f2a7719825b83cfae4da3d9723cf66697ba1ddb482fd071b48f3aa5af))))))
(pk 6 15 0x7f4cf7f5d8f510db8236eb4bce7829e4eece531fd1e8abf6d03d2c7dbaddafcfe8e366a793cbfa6a772f47e96f4c73bb079b268fc08f3fd2f668feac6eaa545e3f4b5ee1))))))))
(br 91
(br 141
(pk 7 11 0x1ba6f369aa6f0e7aadadd151da4e2127eab87061904419cc0b94b55c32f379620b91cdf046a4ef9afd2e74bcf1d97ba18dc76e16ca4e68675b49a88dc766fa395138a855ecb709eab68f)
(br 86
(pk 5 8 0x689de07023c04eabd0783848ff544cbc398f1f813a872ee97c7)
(br 94
(pk 6 20 0x1ba10c6ed67ac67877aaa729d639cda3bb7689e1f474e5bda2e7bd31f872836d1e3035a81295637bb7bb3d6e968a18dc7d76ef63c773f231cfbd1dc1d2cbc1c9cc0891e97c7)
(br 115
(pk 2 2 0x5e2f13)
(br 74
(pk 7 14 0x3316d2fcd6a40c831ae72de6a90ca897ba02556a3f3984ce8f0d115d51982338a8e8ff634454720ba82a4f70e59fa5ebe2f0c76e8a83c071f97bfac205d0c47005e5bb9bdbb3f5bbaa40c73c7)
(br 78
(pk 6 10 0xba58fd0c13e18f3862a757e9a22a9666078acbbd1eb3a9fa2a1787cb4b4e6c2de0f21d5)
(br 70
(pk 6 15 0x4b05b206671d6e473c81ba4cfda2ad11f9a22aed1f9a81cbc792ef49ff52ac43378f4b2f3d952992c4b0f378d5aef6ee58473c7d5)
(pk 7 17 0xfc266e9da5a467ec0fef7552b5dbfa1374b86391e0b6d5dd1f90da273f3344eeea3bb778e089cea537997b8e6a8f7556be3cca8f1818ff8e5e4e0a1ebd73960cd2f75a26e8fda3e60b90c733dd218fcbe1b65b7bfa3c350ded1feb7479fa265e022fb08171cf1c23bde5))))))))
(br 141
(br 83
(br 73
(pk 5 8 0x28ae75eca8949de6722bf1c266a8f40e391f8f)
(br 169
(pk 4 8 0xe91d2daa1d23a57b1b195bb3d)
(br 55
(pk 5 8 0x26e39296e1532b877e3c3a4e73c541f35c75707bdcb)
(br 85
(pk 6 14 0x7a70d5d95dbe199be052cbc783cdf371be2a7274770f60b878aea2386746c9e156f65549e360ab4b279ae5)
(pk 7 16 0x613d251523b69777b2783c5ea6cc7a5563cfd4e0f4fa5f08fd256d3a0f2571deefc772fd6c5dc7038a9287ea7039d2ab36f9ab83d391bb544a574196ec43d5f87a4a33c3dc2be1e0ca7e53694f7bd4479e7e858dd632eb517ad2b50cde0f3f52e744a649e218e9758dd9fee68e652d5251f963b8ef63c07954b813ae380a7bd999aa060e5815c2ac09d6d2e7bdb83e69b)))))
(br 173
(pk 7 15 0x75de05021ee3bbcd4219be0b36f66f3b5db250a6e9f46e394b9d0ebd91daa430de109b741c3a9771cc5d4f6d56443dc719ef2a38e3a13022a6e35050f46c141eae8615637e0e87951a8fd3d35c150f1acde3f9074d73d0f03b54436ab8ef6546bb153)
(br 87
(br 185
(pk 3 4 0xc51c0e4b53)
(br 73
(pk 5 13 0x1e7aa26a182eea9dc5b078b6d70b15fdf68ea7e9e7aac47a3f53cfd6ca6f)
(br 67
(pk 6 15 0x10f5a2d95a6f9a4d1f87c2e8e018ad3bbdb9cf2937b5d0c7995cdf3498e2a2dea9e6653abc879c80e73cf4576726d4f12931cd9e75238475760b1b1777279b6682e9cf9a2d931cab1)
(br 55
(pk 5 11 0x5b1b8e5aa794b6abdb8ed39e6c0e753792cd1d4952d1ddc7b3ad76c5c75ef1b8d95)
(pk 7 16 0x61c0c96830f07929746b3f495cf00c1f39b77db086e59dabf545b1fa6e163daf73d92974bc5bed3b4dc2ba4b328e8621b792c176f71b62e73c6e472a259d5e42c95b4964a6f62eae4c712e102c090de49485dc1d68851ddc3f05a5d0b9fa06e75a3ca9dc6d8436ae8615f08ae3c770b2fd51ccd37b287c05c7a750f0fd28eec415d77329064b847a5e866fbf)))))
(br 93
(pk 7 14 0x1aecad5dd611ee431cae3f6d195e414e129c84ddc20cde6f948b6394e75eca8dd3b97cea9c3abb3ce9ddeca906da0db21fb716ce9dd95e4840f2a131dc1bf0de774e13328a83c4e774b9d454e47a754c2a31728eea675e43c9e25138f156d35)
(br 85
(br 67
(pk 6 14 0x4b5c34b0bdbcfd1fa969e4e9a2be404dbc069a2f3f50c6c9137f944d2a391eb863c17a38e810f1b4e06c06742c057ad4707278ded776e3943c069a2baa04cf4ea830f4b1f53)
(pk 7 18 0xa6f6043c7713072c2047c6f433b758e746e4f4d1b01176531b53478ee755f8d89fad7bc5c3d69eb6179a019b8286d2cf385c7ed7a8523de67705ed25431efb46eed9df545709bbd2ef272544b9d1b01f6773543defd6cb49a76e0f21776e76d0cfa3a8a929bce4eaf))
(br 73
(pk 7 15 0x1ddbab54b4579250ea5bda91ba3a57321dcc8f88a57323f2e6a2a357cd86587c18f2751d65ce44e3d6e27bdb66771e8552e0d14a4331fa512b543d25e93f41d7ebb77b070f3c8638a9d494155776e19e5bbd879caf86a2af62a26d2dd2c3d971ef0b9841e6afd62af672e66a948f3790a3a721d15109dc7eea6e8f13)
(br 143
(pk 5 11 0xbb4ea8a0a0f0db9bcf3782bb7aa76e20ca4e613215f9de75abf1ef28a86027539)
(br 67
(br 94
(pk 5 11 0x1edc94040e6b80a50a9a96255e252a3bb7639cb8136a70f)
(br 66
(pk 6 12 0x2709d2eae1f2d4b1d495bb2b80e153709e6c29692c50e18f93bbb10fbf0e4c27c3d2db41df0af8cc19e6e19faceb4652d0a37cd01bf0f13)
(br 171
(pk 6 13 0x4b9f425aae5cbf5e67d16d1c972b49b3c8ef3276b896748e4e10afc750264aaf8793c4a45255f268f156d)
(pk 7 13 0xae6f6ab861977c18367ddedd9b42a6d417134b4b47876a7366f05417228db68a916304d15dc9343e33c9fe792e1f2c97c307df92e835fe1430a867879c87e97611f3f49737cb475f0de071be7ac63f6d2150af5a8e20d382a5c0e749e0da36070abe1ed70cbbbb7))))
(br 203
(br 97
(pk 7 18 0xea057d84df9a365116cc3bb276276a77cde2da68aed7ee511dbb09cc5bc0ca48afa8625db343317722f9c9d18b6913bb3cc0d0cbcea39599cc052d2e215f98a6af85074edfb5d9e128233eaa3b71c83a3c8e866f1309f767ea5cbd840f25dda3a5f9)
(pk 7 16 0x1be769b3797ea905c14747e96f21e5737bb70e63cfa6f6ebca18d74d6a82b10be9a862df745f796f393761c8df33dc35c9599edcc56eeb431cf4cc4dc85451cf2f613eafd14dedd43e90ae9733cbe7317ce5e5fa0f6d))
(br 97
(pk 7 14 0xe47e85df4c535d28e26bbe5ccf7903d1de44c5691d3b83de613778fb10fb756a3fdbb85c3e32a8a28da1b543672e63b802e3f1e866125878cc2733ddf0b81eaa9388667813472beed2d887aeac18046e32f3e691c4af30f3b727623a896aa720f1fbca5de6135f8c436f3297943379f0f8d8ca519e25cbcdc1b1e9743316acb07e96d536751ad2e15f)
(br 109
(pk 7 18 0x22cb8fbc87807cd6bbb6325e163d278b60a6f417d50097bcdcf35479aa8ada1902dd879b4bfdbb1074ae62eeedd0d816bee78bdbf087bc9aadaedc0a6ba69bc41bcc7ee9fa77431140a9a6dbaf2866e86ea69ea660a0a29d3f4c0de5b4368f7973067af9baf25ef36f39)
(pk 6 9 0x9a4d1bf6e795ab54d59a086335e44c047c9aae6d011ef9391bde6bf2f988de1fabbcdd6b177947))))))))))))
(br 162
(br 93
(br 156
(pk 7 16 0x1eb8e4609bc4e1298789d8449a895e63f6d3fa5ee3b289dec3d552a386f63f24feb2884080e10fc6585baa67b6d2aa95b50f45e1312fd6c2353dc3d0647a7deb3aa988e3b0f64581de8493979d46a273a8243062f56af6545e32e3e1139a8554c79bbb2cb)
(pk 6 12 0x1dda88384211dc9eeaeed43cc2da0c9eebc247bb44da1e1eededd3515c49a2776ccbcda7b9c71ade9fd612faec6fabb1242ca2aae39087caeee24a984dadd1553))
(br 89
(br 87
(pk 6 12 0x1b71b1d6bfa972158e7f555ab8775712212f668af2eda0847abfa5eb1d2e48feb0336ec5d293d55bcd5c31725297cddd80ad55d84a935)
(br 67
(pk 6 11 0x105d84c41e6f3f55cddaf4da3eee2b87b7c5eabb866d0f5f18920ee8e9d84941fa3f05dd9dc0a3b2895297)
(br 85
(pk 6 15 0x379a0a48febb7dabdc0305f6274f13fad238941ae3f4d4ec5dfd471bbb625551e0f0209c2260294a795cf2f)
(br 159
(pk 6 11 0x30bd8eb717f6ec7fcc2ed73c263a974096bb691e15cbe39398f8f73cda71726829cc2da442d98e47796e3f1e4a5)
(br 95
(pk 4 10 0x62c5cdf2fa7799b252b81)
(br 106
(pk 6 15 0x13ac77b239f5b3053bb3a5c6f4bb0b67068a72b17456cc152e774d4313a6821b7dbb66ef7f40a5)
(br 76
(pk 5 11 0x20cdaaa9d6a0f3a9dd6e2b48727d4e77051da9cbdec0e0b3ba93e130bcc496197)
(br 70
(pk 5 12 0x9fb4885d58ebd339dd7bbc7e17d8f2e1dcd87723b1736bdb3798eb5e60a0cb74be1)
(pk 7 17 0xfd3ba38728a771c336e3d2e7716c15348e6ec39fbd5f50ca55af448597cd87c17d06c5d39b2503ad7c5f7d62e6f9b7f5ec2c7b3170b360e1b7b79cd04bd1f9cc7705ca0306f3d9843689b3a82c917981131890cdf2f841b75e6ded060bb09af1eef1f88e750082cfabb42e2cf21c1b1707eecbe2f6edccea6d38660b09133524a1b1dd2a683840b02317b839721)))))))))
(br 87
(br 83
(br 54
(pk 4 7 0x576b8b1cf8fd2e5b95c9)
(br 159
(pk 3 4 0x13496055da5)
(br 161
(pk 4 9 0x7f7774891b8fe5bd76c5c12d73f8aa91b)
(pk 7 17 0xfe83125b8d8367f6b89c26d0789189fdec8e77368aa51b30ee87a367f2b9b4bd41c7f19358ab098454bd05c6d1ef47289805c77125442adca3379a0cfa5c845762e1cf6bbda915c7d8b8b752c54c961e573596e3f1fcb779447219cf9fc63ec1f6b91fb3c7e1363a92fdd82e896256ba43cb502575693bcae210ccc44b619b8fef65bd763b96f8b8dcd))))
(br 161
(pk 6 11 0xc27f65f60182ac1f36548e1f6e9852cfe3fb68aa95306ddcfe2bbb1fc7f522a364735)
(br 85
(pk 7 16 0x3cc4eed8e544ae3d3a934ae244c317771363c1936582a79b99b5cb2c26757f6bb3fa573b0373a952ba77c7a77729bcf87ce657aa8ed35b0362e3d7737f7b746115975da5375e6477f454dd3b84c10f6e79446eefecd72b4030fe6beecfabd020bbbd1ff7605d1c6b9dcb19637b0a9d98ff82ac6a5eb1b1ff0558f40ba39f1ca9)
(br 119
(pk 4 7 0x532dddc239fddcde239aa91b)
(br 173
(pk 6 18 0xfe8bb4d0373a879b3fcd1a89090f8dcd3fb9bbd2ca896e63a890559087f9a0bf414d4b174d3e96de2ddb42184d849e364a5eea5c6f57)
(br 84
(pk 7 18 0x7ca9fd8432c6b517a95126c1e96b5099ac5ea5bde82ed5d9b79a68909bfa7f1512d4b173e1fd5a496e63e692dd2fbb16ac2086c1e04abcc4a173e1f6ec4af584ff0604cde5c845b87b7442976d259fc7eb50fd9a4fec5d49b4b753)
(br 104
(pk 6 13 0x596e96f3026c5495ab3ce5c1b32ef021b23a69ab093dd680aaaf6263b8a490f14bd950a92def34884efbb03ddaa4b75343)
(br 54
(pk 6 12 0x12d841d34b7268fb7bb6bd0589026431b82cc6689735fdddaf7cc4d0ee278413fa24133e9d691b173b9f2ab6a8321)
(br 64
(pk 7 15 0xaa8a89a6c94ea351145559fcea35cd2aa87c231a8d6f30b367fc208555289bec943f9a55504a9b42eca8bcc2782cdbcc13fbbf0998260172a2aa852e638d92f33e5302ba5d8cbccfe1b506dbb3a8376a543c49f2944e4529a1e6d3f06c6a54751b1764f3e6d61830abd8136bcc261a98a0f08c668ad3997)
(br 73
(pk 4 8 0x65cf967f62e1e7515)
(pk 7 19 0x25bbddc486dde4b841b3e5bb6612bffbb50d89507de6a7992b6811dd6bbcab0897707057040ec5d639b4bd840ddd69fd5d87bddc483c08de392a11d0c16d9e6e681e5b89fe8b54a1fddde62f5968e3f8db0fb185dc6e6a0b92de65bb6de854613581de62a7cfe5d815d84dcfb033794a53f8a8e52e1fde1f0fa962e4f835765b9e6353a9794bbcfe27bb)))))))))))
(br 83
(br 95
(pk 6 10 0x178ae26279712822a4f0ae54b709a5c9ea631258172a97b3fbe896047e95be7995c7a134b815f)
(br 97
(pk 5 13 0x42bd776ed555ab663e570f41747091fcc4ee0ff68e01a9)
(br 96
(pk 5 11 0x4808fc2a68b702a4fe1dc5ea0e9a94624732a69dcdabc578330cb02c86960a5797)
(br 156
(pk 6 15 0xbc4e528ad462473b82c66bc03979988c4cfd3e17829dcf9844d6eef1f85ead40e43328f099f830865f374e6f317d0dca9d05cee3dc24a1b7b16d94101e8ef6360cb)
(br 120
(pk 5 10 0x12d6a6c329b09dcf8ae3d3b8ca5ea3daaa47572f9a0b05ba7f)
(pk 7 21 0x3dbbeaf578211995cda7d857cc25f6b1fb030da4ed82edd697b137db487efae1a7c20af41cc6f9cd38385e6265c1edd6e1058ba0d6a6d3e6525cfa8e1615a4f15c0327ff59cca2e8b600a7ed8523866014b87fb77b79d9c24291c73cce477d6ba181cdaeda4bef3c2087cb07b92e72dd4b39e12f6f0e58b81098fde6317dc91c4ed86aec0b37b9ec5f0cd))))))
(br 85
(br 97
(pk 6 14 0x1fc48ed9116c6c1494023e7f5ec0a23d4828bb25471b896683f82a96cc6d1c6fbb3d8dbfadd91c5b0d813b05085baef9b5501e8e774b4adf)
(br 92
(pk 7 18 0x3bf68ec6e73fe82feb5543afeb5b95fd848f1fad55051414ae243df47b0f43e50ae48487be84a79a81ee54b9a9cceade0502bb47eb70ecadc5c6a23bdbfa7f4ea08296e3ee797a9)
(pk 7 16 0xfad752c5cf66faaa3e7e88ac2b7051f37dddba0f0572bd95dfd361afda4e0a568377f7f4dd277f478efcae7a90afec3c4e57554dcd0445573dbcc9c119beeedd5b9d4110c9479c83b9be5d4d475e1293c15760f6e9caa8949f016ed87bc1e9abcd47f49e2d829d5552bfb12e5093597)))
(br 84
(br 92
(pk 5 8 0x7cd47e452a325b8137621299da35153e5b8fc0a9)
(br 156
(pk 7 18 0x432385486a559bd2de7da7dde1b0debd5e96f33ebe0907f69f5aa581dd0257bcd8bc58ca511ee06aa3d024d9dc3d0fe93e33bb42c1b35cf8f5726f6eaf5ac1ebd825f14057a5e4e79af8f4c83cfc5302b7)
(pk 7 18 0x5e7c3eb52a7f4b14c493dec7ab577e12aa32121e7d855d85f124a6af67b87b3e1ed86c0c5d8f75555deec194cf57655ba350f03fee5ede6bf34b7178d536580a54bcb74b0fbd308bef62f9b8bb3e15123dd28bef5e60235961e421c8d45448796f6a79a597938b74b5691ee2f9737b69b)))
(br 86
(br 121
(pk 3 7 0x85cdfc2ef04dadd)
(br 104
(pk 5 9 0x228e4c2089c4a18bd86d413856a6d52965325)
(br 76
(pk 4 9 0x4b95c496a5e32753925095215d1e13)
(pk 7 21 0x9e1009eedd82a5cae2f0f30aab776893db12f14080af4df451242e24be4b810eb61737dae5dabb4f842c7a09c22f0987bd600e12bb76c5c0a8e61566c5caedd9da73bb8613ecc5cee5bb9b0b984ae5740a9a5f7b7ea187b70404727acdf777789c2941e327517a6c65de130385483c9d4c4a571f25c4e883cf5df6a2f2171e130927976f))))
(br 76
(pk 7 16 0xacb35c9fb609a0ab109be64be0e5858e4c0cf67541899392f0b78dd79938f7c21a898c4bc0af67fc2e596a42eca6d17b2ba50d4ae7d1f47ea4783e543ebc189529a585dca1e29452b89af82b06056f15c94b97)
(br 92
(br 156
(pk 6 12 0x154887a7f15352ff6e7d7781645c3d5da0c5f7ff375fc2111bbe1045eff449dcbc43ed1ec7b6a1583450b0c7b60b37842d63d23023d8d59cbcb52afd779f)
(pk 7 17 0x10a5c5e5a9b64257451f87b77b6f303dde7fd042c7d0db4733bdb81c377ce7b5c0e19afff5e69a083c4b761d623c2ae2a8a2b8d4543d36bb06d97f949198a9845745147a7d0cf36e8f8f35663ceefeaf47cd4ea45192a3dc90f0b666ea683060f4b95d9f4bde63286042fa7cbef61e9a327261836f))
(br 80
(br 160
(pk 4 9 0x2f728e4ea1e1860ca9d5ca32395297)
(br 174
(pk 6 16 0x152b8d4a676e45bd15fbc13406867c570404ea1611447c33d7a5484d82519554849c8a2ef4195138c4fa4a335e9224e255595298f4fa9085c050635212b9b3da97795279697)
(br 156
(pk 6 15 0x2bb25195549c848a2ef4195610fef9d068a153d6864a6de63d3e3cd8436f30a4e546b9a94e589011f92a58f)
(br 111
(pk 7 19 0x419a8a86ef9d65c875867bd9f4a8ca295c8a57419e85c8a22ec423a4aba75a6e10f78a323f0b0475a156cccc7b8c25d9726b1983335be5162f845415350c13e51e5451c87b85ea666a5715c4a2c19f3fa3537c7733057467fd1dfd3174fabd7a9af31b48d4845d8fa6237d1c04867adeccca8bb876ed86635430a334999513acd4579952bcb042090c492a58f)
(pk 6 15 0x41d7fad8b8433ac8534bd7b84482c72532f50bb0aab01554ae7cc2b915d5db0cb2a6ccaeffe084df15c2574d3095d043302750b45e90f)))))
(br 88
(br 152
(pk 5 10 0x1dcf95c4e0b4572af5f4c4df0730b8f7059283)
(br 142
(pk 5 12 0x375ec547c4e7f5aedda17419769a16014515df64ef32ba0c7a860d4f95d0bbcf94476f)
(br 106
(pk 0 0 0x0)
(br 159
(pk 2 3 0x1aa69b)
(br 72
(pk 5 14 0x129ae464e3d03db04939b1ea1827b431365d97813341717b79f566ef)
(br 158
(pk 4 10 0x11dfd4d45025316cbe589)
(br 74
(pk 4 9 0x5ef33f8d47c94df12e5)
(br 67
(pk 4 9 0x10bb44df2996dd06cee6f3ebde51253)
(pk 7 17 0x5d8f6e793a925217456f8aed14d94ca5e64e217451d9b27299765e82c6505c9d1c3735885a514a8922574246170d8cda8ae89179a0bad44a162589ed1cfb747f48e324e9ac48a7cdf5ee52bb566055a693abb566c479d762aacf746e8bb02c1535cac4d93bccf8c4f4e90fad77455ec1763d4313858e18ec8e9c0fca6df4059b3fb7c1)))))))))
(pk 5 13 0x87d8fc2d7a971f2b9387caede109514b8fa18213d6bd1f2a4e5ef35253))))))))))))
(br 174
(br 72
(pk 7 13 0x5697c1eeccb52a3b0d93a784d5c218a938399cbc03903571031976329bd1eeef2f4be4aacbc15332b5493c08cbd4de8ae4f7799f1c769035e8f5495c4c570cea49fe57cf843250a99de49cfe66a4fe8cc7cae9e15d28ab6e3d12ee8203a6810ba863a124e4371eab97)
(br 87
(pk 7 13 0x5767d3fbfa3b49e0e23123ea41da18c67d1dcbdb3576ec62e97a0b5f9fd340e319b89a3b5718c665e81a50ba57a9fcaa8c681881eecbcef7912232f524b9fd3c119cf4a979aee5885d37bfa255d9f617)
(br 89
(pk 5 13 0x4aaefdcce525ef2bf1499dc34e08ae40cbdfd70d7e249e12a4d41275522639e6797)
(br 93
(pk 6 12 0x2415ce8095eaa772a244f3562206321faf42aea4e131e8914cea4e24266a0e1781f2537b123d2333a9)
(br 180
(pk 6 15 0x1f1187acb72f0a811d963307118ef3e998f449f0636237055ca909cf9f534469ed982a0e230c814f57046a44cf67d97)
(br 198
(pk 6 11 0x2b8fcead980ed982c13bcd4bc04b70160e5eee52c791a895e234be1a917252ef6cd3c3657257ac074506f2cbd5e5ca97d)
(br 189
(pk 6 14 0x198f625d8cea0b82c6373d2c03979ff4c461f95c9a64633ade87c0448f7ca5994fe08ca881c28b862e8f2e79d3fb15297)
(pk 7 16 0x73cea58c601d581b3a8ca59f57657792a4b1fad4b519eccbde411adde85dc35ca2965c9035efa636e25da732dcbc8191896e62bbc9035f3c826ac529e49c018c6bc4720602cf80593af9b72a5f2c7ebd0f8113072f47e465e8cdde3f123d03e58a9))))))))
(br 93
(br 156
(br 110
(pk 6 16 0x790f01c9cee334a298bcb08bd4ea1bf72ab53d8cb86a60afeb70c9e5eca0215650ac19c32f6f351e6efc701cee1e1dcbd47bb2bf737)
(br 86
(pk 5 14 0x794e48811bfbcbc7b08fceabd121245177b0816e8fc4cf3c7)
(br 94
(pk 7 14 0x6a438370c721dca7798aaf4aed4dcf0a855dfece5613308e54fc1f8f7b61028ae57d670fd5da0c33451fb941151064ad11efe8aaf4df551f2301d6d3552ae18d47b08f449dc1cf35e1ddba95063d72891f9bc7277261555badbc7)
(pk 7 17 0xda6f79928f1297999f611f855fb8774e40dfd6892894a9edd4cc3c0f4e75613536e798a9dc94ead16e89c8594106b8e99c3e05d0c7e231e1e929d4153b9650a893b3d67ccd7b0617dc713c19dca8f70bc3d7a3f02e391eeca0f3aa0c7b9dc94d587bc5e12ed1a8f191f8f31e0b09551cbdb8e0f472a0f1f1eb0f781302dd311ebd04979f3383b5))))
(pk 7 14 0x3c94ce394c8c7e02027285dc332998da331fb74d41afb18e8c81f66962bb66bd3665e04e4571f353338e2f4ee33071fda884bdb76e9baaecdd177c71b66b021edd2b80485066ddbb553a1f972e92b8dd3b5571d1cc235198b6ee54b1c912064b442dd3bbcf1cc224e4543f7f5c71561b5054799cae606c270c65db9c9997a1edd151f9a97b6b1))
(br 156
(br 110
(br 189
(pk 6 12 0x1def2773c7771d1fc7bb66ede6f2ce0fa3f47193b911c77e78060e17c7ceb3951b57af20cc10f5ebf86ddddbb2a157b798ba1ef59188e2eaf)
(br 87
(pk 6 12 0x3f8f6475eb34bb950aeec7735ceb5639abc85379ac7776e9b71b36bc8c6ee43ffee251b071dcffbb1fcb71b32bcbb943)
(br 172
(pk 6 11 0x7c7a6472b7a0dba0ddc64af78fe361fbaf25e19177ef1b07bd60ff222be82c47ba861ba86470588cf5f9e363b8dbebb7)
(pk 7 16 0x298f644fa644fc8e0f7ac430c5f410b1dc3db48caf0a66f1f3fcc3218fc7f1e1d3b93c1079fdae1fbd61f412f0b73c2b7a0509c10be54caf23dca5efa0b5e83f2a1b5e750ee9c16fdc10f32af23cf5af703330748e365462bddbfa60e60b296ef26f0b72f07e5f84b7a55b172be85e862f7d3e139b72a8352ad81de83ceddeb23))))
(br 86
(pk 7 15 0x1de3d7a5e8c8177e1081de8c87c7da83cedc95b4a613bf7123cbd94733f1bb7b2b4da5f256f6881cbdba3ff2198a65e395d708382c3c0848f4ea1b3a8f71739e5eca6d791f898e66d6e94c7e0f74b741ede3f01c9f3c7)
(br 94
(br 154
(pk 6 12 0x337497b9e3c4812546588dc30319627d2a5eedcc0c9c17d2460f2ff4c7a238ddec9c483d12c47addb8dcbfcf07)
(br 182
(pk 7 16 0x1fd2793bcc3d253f189e78cf6edec4e3f039897d542f099ca0cf705e4fe7b17b6d25a05e7bd97f480e5e2f6d7f5eda22a6e3dbb5c9c04caf77d4ab3a0776e3c023d03da82c0cdd281a95603c17b5059b9db9bdf441a70397bd8f667ed09a0d9172826d6e38dc640e5e667c2f6f1507a181cee7b2393cdceddeb)
(br 172
(pk 5 7 0x8e24471bbbce8c8c40b4171b8eccf74f64777)
(pk 7 17 0xd64a32f3270caf1282376f60eb19e3eeeeaa5e3e9ee02f6e3b7b17bef4b39b48abfa2d89c3a543727b47a4de5e27278ddfd156b3310cc44305f5cf3fa139571eaa5eedc2f33999f5eb179f506da3c1e05176371c0235238f18a71254ee7e075c77ee77255c31c8f07d20c7ddcb13b72d252897db7d309e6f3136b9e3f3d))))
(br 189
(br 182
(pk 6 10 0x5e35dfd1f898fae38fe3d128dbfaf333c23db9e6e84f8eca2383df476996b2a080724ce5e0d92a44177a3fad6120e0b1dfb4cc2f1e3df311de624a9f)
(pk 7 15 0x36e653f9f978abbcef055720e7fdd0946ebf90325331ee11b771dfbb446c6e8db0b9ee383b28437d058070f59ed61e735838f339d2a08f35a8bde990cd6aba3c09e38ba40d784cf3041dbb4d878e9aca9d4ed650c7e98be3b768177b741ccc18bcf044b221ebd655d5e99859f))
(br 102
(br 85
(pk 6 14 0x3b6faf31b689b701cee4a83c2677176d11572bbc271efddb771cfcbc233b971cd72e5e9a0b8c60a0ec8ce5c31cf71dedfd4f2f33)
(br 182
(pk 7 16 0x38e3f0278e99c81bfa86d64af33ccf99e10f47e70d33cd723bfb2d078f9ddbae68a35b943db74e7b1fc782e8d42c607058731ec2f674ee86392a3ce16fa0a9d52ac9e5c81c2afa039fbb7)
(pk 7 17 0x3bdc33fcee0b49982cfa28337f4ef2d1f9092d72c65e386397d35f9c072139b44375fb82c3e759c0ef3363d2064a27bf99e11f44a667fb519ce6d11c72fb3903251ebcccc8a9ce39fed4d41f3f867bccc3e3f2f1b0b0d5d2eda144ee3a0b7d0f6663cee0a0b0ffec6c6ad6005fdbbbc79d037edcc465edc7331dbbcf86c7e3235238ebea18be03999c95)))
(br 98
(br 182
(pk 7 16 0x1782f73418858454cc650c2f3130c948672b51893cbc5e969e93783c151e863957abce77ed17a2578e782c8e652a4197bb8384516eba4d77982fb40e5a96a27b2bfa6687c71781c7416fa31058867ac726fed13)
(pk 7 19 0xe5e0397f1ed4bf7af4cd627798d4c4948679b999443329eeb504b118c6578a85caf837a6328ec24ee2a83ed3a9af8e36c6fed3584a1b444c77af5e9c173bd0c4339073312875da86e18c44ce6bd0b))
(pk 7 12 0x2d494193cb483e385e431c92762719b2857bc1541af3bcef1cdaa0fb4d6e6e1803daa44bc5e7dbdea1f9c8ded10394dba5a954305431b1831ba6d5a978fce794d4419cc77f7db8639f786038a9ccbdc772b287bad5c3ef13)))))))
(br 159
(br 120
(pk 7 13 0x157476fe87bb691b839de53ed16e36f229a0de5574e8101688d9a89b2d71ca6730adc0c7491071b75f824b1b6e89399a9186515857e25a6dc6c7997b61b15d852f8e395c83cd4ed9953413f3f8a6dd2aeba5fd0d9e5ba5bb8ebf0715c4afd2dc7ed0db757e6a3cfe6e8237416533)
(br 84
(pk 6 11 0x309fbbdd563e02f31e0fa77984e1390992e61278e3b5878f3402d6ca138f03ce83c4a5d0cca0f329c9beab3b735)
(br 192
(pk 5 11 0xf3b7328dce820663f23be87828a7ad0c4e351987a0cdabf3e02e387cb)
(br 198
(pk 6 12 0xfa39976cc3e9d0e799cea5d39ae2735043ce3bdbf725c0e8afa1e30ccf451c9230bf7fe91ccae392ed9be8789350ffd9c473571c3cfad743)
(pk 7 16 0xbf67274d03d3a6f9cea58209b0a58ec139df1e63fc2bf133c0f2e3a5f19bf70f8f4e9a086dc757ef67b3e83a6cba5c5432fc9cbf4b9e7fd2712e6b2be125bce6787893fa673b5f93c1a1813617ee5f6b1f4b1f448f93bf72fa58f5ba87141ede6a219c7040716c74fa6fcb8318fafdd0c13300fedca6f8fc39e099adc0506e3cb65)))))
(br 110
(pk 7 12 0x212e4e6ef1b07a7819571c1ef41b771de478f950b06f57f48e55dc6e8f2f42bba57073cb08ffa61f6104ccef2bbf83c0979c7768bd0f2bdb2f025ce06462f3b65cff405ca577715d5ea6899e2ba8a3f2af2570708e5584aefe0c95025ee391c1ed72337)
(br 166
(br 173
(pk 4 10 0x3caaa6d70dba2f079095dba6c64d7023d)
(br 89
(pk 5 12 0x1fd0bf5eb8e4bfa3c2cc2f2be7f57ec209b30f4ef9a97873dfd2f3a37c3)
(pk 7 15 0x395fd2b8f61377c96e2f70ddb0d63aac362a353a8a6e199612f35fb41acd9ae33da7c2a7f2dc3cea2f7c95cd4ce5ee56101ddabd7295d84faf83b62ada3d6ef936ebf1e06e77ca8f72f0ea06039dd7a1e6e7c2c32f22bbcbfabe3e612a6dcf3ba36edd1f9df5547a087cee40cfe9a5f021037697d5cbc1679728f4dbb74199fc7)))
(br 139
(pk 5 12 0x4b4fac6462ba118f73e07ae07b3038dde9b226d9bfe4ec623039be5776e0b)
(br 190
(pk 6 11 0x2ffb636fe8f078d950799cbcf81c3f76cfec209fd17e3d7b5d9fcbd012a6e017b1e8180e235ee06b900e5eedc7b814d7b606bfe9)
(br 76
(pk 5 11 0xbd01c9687e07bf488f717cd4783d6e01cfcb76eaf0fc545e9532c25e07f2e9)
(pk 7 16 0x1f85e6ed9abb233b56a6761577f41e6a0fcfe53615b8bf3f2f3fb08e6d45ff1db33fc19ed847a0b6e0f20e49e4d4796e7f03ba012f8f1f1d57202c26ddba73b50f8fc0a2c189a3f32dd12fe8e97b55375031f2f514dfc80ab9507b6673612f1abfa5a8db094db7153760720619370ea3f91e4818c63cffbaedc40cedcabafe86b16d35edda818db0323e9))))))))))))))))))
(vacT 75))
(vacT 105))))))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(vacF 130)
(pb 3
(brp 135
(vacF 135)
(brp 126
(vacF 126)
(brp 144
(vacF 144)
(brp 123
(vacF 123)
(brp 153
(vacF 153)
(brp 117
(brp 187
(vacF 187)
(brp 77
(up (br 83
(br 91
(br 155
(pk 4 7 0x56568dcfe1d471209534f)
(br 160
(pk 6 12 0x1b43c2625b6326391cff2812b54b3e74c27cbaa159bea14b16c7f8c4725ea8fad98ff1bf4298453d64e44393a7891c4293cce112fd583)
(br 180
(pk 6 14 0xc5d3c8e5e74145b6a829a849cce48ca791c089a9e4703aab9028cd3432114f0ca3acf485b12e322a986f516c1e8e4c7d559ed86506c8ba4114f76c6af6c6e66fd)
(pk 7 15 0xd652b90b7d2534f0b9593e9fa8e163cf68f19c667277e9d2473b19f5f18cec5dfaa564ecf072fd71a2bdba7aca9942b23d05325e743a8a0293c598fcb2fd514ec9ac9c790ae29ff1593826a892cf196c96192fd56703f6ce1ce7938453c3fb22705fbdb))))
(br 79
(br 93
(pk 3 7 0xb64f022ef172f87)
(br 90
(pk 6 16 0xd9d921928504fea312e2129bc4857b51ea86e68a31253876aa7a28c4ad123a050e9a4f1672c36e25206907bd142b6abb72cde24fe5b)
(br 70
(pk 4 7 0x3a639098bd2c159251b)
(br 160
(pk 5 8 0x2dcb1583c4d640f526b5909ba60929a79782aca6f9)
(pk 7 19 0x15e2ef24f592f3cbda8c9d0cfe0ade5c5854856e527bbd2ee3aa4865db0214853177b87299d0bca62b7b27d0927f51a507f6a94cd8dd8d7a2b1bee588ea1c6e9a123a9e0293892b588dc740a6a1c9ee78a6bacfe599db1276dfcb72cf68ad5166b24a3c81874f3ccb0d914fe1a5e4f2598fe5ac96eb3)))))
(br 119
(pk 5 8 0x4e149e439349c2a186853e4e986b78b325)
(br 93
(pk 5 9 0x7c6d59b3a858bcff98b99d59a844f56632c5c4267530e0453c6338d598f9da3)
(br 87
(br 99
(pk 1 1 0x5b)
(br 73
(pk 5 11 0x591a0ad73d65897a69f0fb8de44cada698c0d27c7e974b6726c5)
(pk 7 16 0x38c199f71bc923444f1bc83dc4fa59bc3666a42d90e3e5690d23632d1253c1f5e110d318645b016aac69439f0d673c8624f77927fb536833d6399c6327f128e5dfab21cde41b55bf5b453cff34a32f4373543840ba49fd4785cc13578d24d238b6fea32d50b83b89f04b8a84de7e0c843f9f10a29fac65459a5170f78e62ec428a136dd5)))
(br 162
(br 99
(pk 5 10 0x16c7e418ca5dc52c2cde2782814b0d28616e8ca353)
(br 74
(pk 7 17 0x1b3062492e65466d129b5fa161ccbc1506b525464a052fb67281e27c259ee1fe216edad4940f192c5b050239835732452c97192ad47f53713e268ce4f24135b7d3e3f2501e58132860949714ba8c2d818333e9743094b9be9c1910924e9751f6c4f6ed47e78949a0a4f3ea3530fc2254b51c5)
(br 64
(br 92
(pk 6 14 0x1ccfb88fd5ab08fcda359499cda16c0c90cc7ea17119f5a8adae8443ee6149fc2de1264d744a19d3)
(br 88
(pk 6 13 0xfa587dccf7157414230b951290b60a0f4ebd331f80b7b3e94d427e5c96598964aaba525446697b5285d3)
(br 82
(pk 2 3 0x29369f)
(pk 7 17 0xfe2b6882d3546e62433db37b320bb054e368bb05240d3682a845db9eece5358486af51f6c5e27127b8b3254308e626bb761eada77b51eba963e93c1ace2f05626405c2e964e6b198950ba9a5c9136839f076d0f94ff104a686af29b8a8c48b94488cf7107b512ded2e65c419313dd2c7ea582c4ec468cac6ce358385b3593c3de6a1920cbfda84d189f89f83))))
(br 109
(br 180
(pk 6 20 0x937b66527d2c293f84cee2970205edab3730ff9c7d6d987b03714b297ac0535b32ba14a5b89f7e8e67d0681c283577ae9069625349e670999)
(pk 7 16 0x73527d11c6c598cd9dc43f4bcd64b8a5f6c8307b66159b433369ec1472acfded834ce6d0b0691f8324e981130fcf6530694e5858789291bc23981546f69a4f252dc41f3dd0b93435ec9e4b8a0ce98989716685d2cf9d30fc2de091f0cfedb66f61f0b029f5ec31dbc2674caae0cc8245db94f8ca0c32de6174f5d))
(br 84
(pk 7 15 0x190206a597b66a3321e0adb33105979fa4a59f10c14535151712586d2c1649ee0f0f93c34945714bcd06b8524221a6f4087e8f09ed464f2f533ee56434962b19e068aa36d)
(pk 7 15 0x569a961a7f0290d466f3892aa3c683450e26dec6493f89125e302545468309da8361e047df59edb33786c93dc334651ebab20d1950a28d811eea39a606f69aed87dee10d5d3))))))
(br 174
(br 159
(pk 6 14 0x1fa58a60e1301fc8c920e974a625ecc46cc7ceb3a719c44186a6d1a30dee7bdcd07d423f099279acd6a1109e30fd2946fdc7e32518899d5993cb022a26f7b3dfeb5387)
(br 109
(pk 5 13 0xcc42393e731fb884c688e0ad605f21f4fbf774b39ec1)
(br 75
(pk 4 9 0x163bbc3492d54602b5a8fc99d4aeb594d)
(br 156
(pk 7 17 0x195d6a11f56a2cd75b8a844cb0adde1abad14332c7fc6166518b3590cf73dd251c57b5d7e4080a070cea21ab22d24a8a6a12e242053f825781c840bbed4261c0d052409d0241c665e6337849d6d0ce5e624ac847c9f06b733add8e277c8313ef2fd68a1af677bcfe45a32f53)
(pk 5 9 0xddc6f6fe0d243fa99de1a4bc816b0690528fc82587a305796d2986d9)))))
(br 177
(br 73
(pk 6 13 0x1c61f166749bc0ba5a959039520d2773ddd561d275485859a85281ff27bb6480ab24fb358e1d2797fac25652fecad)
(pk 7 17 0x3490da850e4e053cda4744a1c6f18c158cf0f4ea4252b9e0ac26a4f21a4a36496c247a6fddad49eb091e97e9056fce32488efffe4630de4bd343a848cac0d11a71e09023d0e9e3e82b521613c69056b3565e4f4e35829ab10fb0bb890c35a1c036892a173778152c0b6aea1dbfc9eb2785c9d61d56fcbb6c4cd2e7c1ab0a1c64354fb59))
(br 180
(br 178
(pk 6 14 0x9619e2179778fc258fc5d8b64a8d75a7ac863fea674482f9e309ef2d9a704e3358fdfcf2071f023f3fc5)
(br 166
(pk 6 13 0x1464e0b1ad06a37309276e4f89dc411f80984a6e27cd72e7ee27021a4a69e4a3d649a4d11311ad4c4a14b25bf2309cd75a78e604a7db59ef)
(pk 7 17 0x8aa14d0b51ac5c0e494ce35abf7520a77a54d0fdfc79758c40e7dc6c2530468d165d64244a31f6cde12115d6e37ee3c4e265d67c89416b2a10e64e62074f9713ca5640e6f3f3225b967eef20d438b69ca414941)))
(br 75
(pk 6 16 0x1426ec3490bcf8ac7f71bbed46546bad2c4b2543e4a174c1a189ee7f0a921c23646b9a044bfdc5db946b74c48796397f92f5e4de9633778152cacfa7)
(br 141
(pk 6 15 0x10f460a3c8ac26d458b9786987053aed837466f0d35981408ac716e8ce78c8694d97bb1e684a30ffab3530d)
(br 81
(pk 6 14 0x1fc3dbef57f51f6365583484128d4b7f1bb1c969c4ea32da90c62d8ca78473fcfa2da96f4d)
(br 159
(pk 7 15 0x5d62472504a97192a6a5dc5bc19848aeeaea2b9fd21cf62029fb6718975691f974dc6bf9e4b89cd92ef381bb604791204e86bb7c65b093bd75a281253a4d6f4b14648bbed8952c481272d9e5758da2b8c4f2c0d670e376961aef3a9a249c4b8725fd6079bcaac03f3ceb5755b3a4deedc384999865d341b145c8fdd2f29cc353)
(br 156
(br 96
(pk 5 8 0x519fdd31f5b4e31f39bbf0bc9de51f9dd81a74fea353)
(br 186
(pk 6 15 0xf6b1d1d7a0a0503f90202598fce787faf4168e053a7c3b5b0693892d8cc3f6171bca85467f37)
(br 51
(pk 5 8 0x2874fcea34e438290e77510dd47bb077bc08d20d53)
(pk 7 16 0xc95b08db16ade50e1bc4ab65d1d43fb0952cdefead8e8340f9e870573c7f3d9bcfbe70de92eb0239aeb02e3f3966027d18c166f013560e05f39bc77443a6f1234f89c5cba46aff86c9378acb635d5b01e8c5b03c94168e247f7b6b8102cfc69d2c0cec6167d37f9c63568c4fa318e85b1dd107dc66248d37))))
(pk 6 11 0x1f45021f0ad2d4c3fc26d73028903e412b5159f3a615bb697e47fc2423a435ac08347c0c18d8d5d3e3607b6660db7615c6acc347aeb)))))))))))))))
(br 91
(br 174
(br 93
(pk 6 15 0x6f18c4b8ea35d60fdf8905ccb1a8fe1d2ea625c7d5512759cde6d2eb4b29a5cd28bcf79128767e321c453cbc67d5)
(br 87
(pk 6 12 0x1f754494afc5e2f96bf08a188e1109d5ed88e4b592f871790e23344a8c7ede318bc16b23f76d9c3bcda0737a7ab70e13dcf18e69db6753)
(br 162
(pk 7 17 0x379aea8c689927166faf4d42073e715f098dd9aea8d422ce59237f115abb3762b195f3a81f25423d5e99b94ea266fc189a2ce5938ac10bc670b21ad5365c51b4be1fc94b2f328aa102dd63acd023f0fd467f4543e3)
(br 89
(pk 6 12 0x3511fd460a63125f0fe26fc76e1d2f6a5f4f2fec8194ff2d1594b96456d3d657f6399a182464df59833e8e5bc04b0c4b9d37a78c734bac2bbf53)
(br 99
(pk 6 15 0x54efb1705efde05639d4fd3d678cfdda214e1c751f3a9ed7566597814bdae98cbf1397cb13c14a5fbf1b450cb22f3f6f00e7527199be1c2c7533ace3189e07b25e522f719f5f)
(br 195
(pk 7 13 0x19359d409f46ae9d8f4f8ed2a396337f1e9b6911cb198667c6ff27190c16ce1cd99d38c7b8e33f1f19f7a5d4c33f97192efa6f83e97bf0f8af8c73c405b1c9e081f1162f0e5e3f38c42bf2ca31ee20c7b0e6bef3397a9d9)
(br 180
(pk 7 12 0xbe4230397d072c26439fc969777d9bf13ac81cbc2853c16b523c1cb3e17ee7b66713fdd8fd33f1f4b97f182396f23a5325f8c7c1ffcb794b82bebf71f478a13d06bf6bb2d2e0934439f3e8e78ef7814f33)
(br 160
(pk 6 12 0x13c9cf8ac8e1bfae864eaf2530c9fc447f4e9f0611cf86b9709a7aca84bce4962ba477d0bf359be7d11299d4bfc92d61f187d473f)
(br 75
(pk 5 9 0x47259d058c5ce82f8c48ec016897e2e6cf26cb37ced9)
(pk 7 18 0x11c470feb5da4df51a7a698c0115df98a217174ef8c65fa77d9cb20a9df07d1c15659c586d10658971f3681d3c72a65e743a1fcc72e6d059cb2c271d4d08a7915b4f8ad7c13c6ed123b1ff3397be97cdf794d053188e146e2a13f1a9ad2ea6d14f5962e5e7445534b5ff15d628829782d61f18a6a32ef8ef532758e9a749))))))))))
(br 76
(br 72
(pk 4 9 0x2857a318caeb52752745)
(pk 7 17 0x1e9cb18dd215859e4f33f2b8e664b5d60bbd2852c7a90ac1bfa2e3aebeda6cb08498e32115ab7bbc5f2638cba65181542972f08ad5bc4e3ebac3ede9a2b966889b8fca19cbfb69b17542c72f29f6cdf2c15cbdfd9032482d2cdfd5295e82da9f2049f1997de50a5bcbbcbb3cba96190e52b25e64cc7758a57a2b592c71f2317aceaa6c51d463bfe3))
(br 90
(br 79
(pk 7 15 0x2d8de526b0a9a291497e5aeb3b175a94d35bfc2a38ba6b94a628125b1446e71094b931c3496c9745534f2f3a1d8bad931fd8ed9fa64b4c7069041e1df633eb52278ef545d7aa970a45199a860dfc5e1c3483b87534dbf07476d355a877e62ef25e0d9)
(br 162
(pk 7 15 0x58ed44293dc751b2ad67b658e671db5d240a7d14633cea76de2594a455d8145714309714b028a0532bd08cd1465fdb21af4c98297b7dd66104c7edb5d597d149d59c7602872d6a729be64edc50bfb6d76ebef)
(br 74
(pk 7 12 0x64767516d7a0b14dc43f35b943ca63e56745693fa1c96974ef8c632b903c0bff6c76e58c6d98ca6889c726b9e25be9f0eecd4d3cbf02a8c44d74225e3e87844bff5b8f638ec0f431d9a1d5ee56b8ea76416d31cfe29bcf339fd37949)
(br 121
(pk 4 7 0xaf5c72c76a29a6f12a14f)
(br 180
(pk 7 15 0x19e3f2fc1d9ff0ea34d4b888f6e87593f35b265b508cb18c826cc5b2902c9850fc6ab296e2a153f217b26767f8c61f94ac9d0de7e5b05326969718ca5ae837589776c5bf216f45347e195097e32a1f2baec95d)
(pk 7 14 0x9618c4403956e38ad480d90a5939604b625b8a840d97a61435591c7532d42a60212e09acb66738a8d4ce9bd646f2c9d6baa44f2f31dd62f277d8ba8e7fc960c7aeaeb239bd485d1258533a31dd6d1591d54c5))))))
(br 96
(pk 4 12 0x5fd50bf57b632f2bd291d18cac864f)
(br 69
(pk 7 17 0x1e4a456c24a5d086b199bc564bb3c8e961c7278aec7252d42a40715a592dc5bc05278e8ac94b03a909f28d5252cea13831c9f25dd604093f91cf84c0aeb52631aa2972a0d652d122390daa96318214290a2204428de8ecf638c5cd7684299c9e02addb12291162e14cf6395a4ec4f378ae699)
(br 160
(br 72
(pk 6 17 0x3dc4667633eb22638ac438ed75a87c8d4498eb2e3f979cf58ceb2e39eb333faead5c58464f24c75a8b3715f38b0a9a9)
(pk 7 17 0x919970f4d4b12e55d4b7ac7ec8d63ad6a2cc561f59112e38f47daeca89afcbce1e0f7ac2621e552098222eca6a171c98ebac599f064f8852ee9ad425c75d6a15a8cb887c59af8639c5d31084f9475078fa7049f159d65ae39853be970c7a11d49eeb7183d5))
(pk 6 13 0x1916c8e375d674634884922f4c25ac4625f93308c9132ce79121619948bac28ae99fb60f84d3961931d42481d55904d356a97bf)))))))
(br 93
(br 73
(br 76
(pk 4 6 0x48a2d0afcc9b557a942792a35f9f)
(br 90
(pk 7 15 0x25cbdc4a861cce743f231f0d67fc4a50b0b26ecf554e8fafbf58ef3a7fa8d7a284e958633a555ec6763ea42fd427e757961125fa5ac33cf5549ef6fd66a5e7588f3cc32f9de7552625efd0ce4aaa62586bad7a973f5463bd5)
(pk 7 13 0x30c330f523f4b839b8e7c3d9c77aa4bcafc0967314b496bd1f81cc55a1d33a620cd9cc7b1bbc4616fd6a41a9cf2696aaabac7662a3d55f9589e358fc0e4988de229abbd75a93a848ad8979d0eabf039d2f96fd)))
(br 79
(pk 7 17 0x38cea8b2e1e38cbe1f7e752c12b1f1a2f6efd2ff5810ad4602efd60b2fa2b2605484a02e5f0202e30f2fa2b2676fca46e5b0e5697b54c400b977d93bf4b3a7c6042575a90d7c22b795f8e8164cded9e5b)
(br 171
(pk 6 12 0xbf3cafc2cbe9ff00f4a43bf1f07cdf1db3cb616c6ddb1adab6061ff6cc30b63519778f86b3690b5dd50b6d4548597e36be31b386c6a9b3f4560ead)
(br 67
(pk 7 14 0x2459a563932d154638633f4bdf9a13c82db3b565692d9ff24f83195821cc908833a5a731f872546de291f64d46976d008a5b9351aef8f878dc3f1814f28d2d56cad25e2d8674189ee6ef4b54249d30950b6b0b67ea80ded273c9ef3d9cad24a10ec902091f4b5df029f0efd)
(br 174
(pk 6 11 0x13eeb873678f8c7e4da0765c7f0f7e04256bd4b52d50de96ce968d9f8d56727bcf2b450a5a98707357bc1b3a233beb30dbcf674b6fc9)
(br 162
(pk 6 14 0x3087781d9cf87e6f8edcc5b0d8ccb1bc6c65433fe0647ec990bbc5997db3ed41672f0924fff183ba374c0ef39b3e4c760724faeb6d)
(pk 7 16 0x146560e846330f67084ec5b3e5f4b3cb992c23ca8546bacac6dd300e8a4a12d259d464a663195af4de1ebadb43cf1b873b3796af23262b6f1916d9c764f18de6d0de868a6d18c37a192c9cb897779f49963f0d90cd63f166fdce6bf37bbc7874ce96835dfb8dfeb872d9857c1ea97508f8ee1cff08d1f1814f)))))))
(br 87
(br 79
(pk 7 14 0x2b5868dfb97890f36796aaeb519fd7e2dacb78941ef2254aca5c7f0fd56d2fc48bca1d5095f0babad88be6d0796fd0a33fbf65b889ef2fc6cbd2cc43489ea6bad930534b4f7129872f31acc8726b2759946bf2f5912a67645293177b559376cb67fe3)
(br 75
(pk 6 10 0x34906bd8da84793b109f521dd92c77bc9839dfb6782ff33be3634cd0fe35463626b26e3290d2b1c93ea1d5)
(br 119
(pk 4 7 0x14c19872b4a61a31cd)
(br 162
(br 76
(pk 5 12 0x284ea12890f298def10a5a7307898325f2e2aeb)
(br 73
(pk 5 9 0x7f12e5e337884e238f7b0f1934ea1a3383bf4fa2aeb)
(br 88
(pk 6 14 0x4a84f833b678ba4f16c767d461a534d87d2e1e7f4d0ea7c8434963e33736f1fd378c6ee58689ef)
(pk 7 20 0x2f1f8e6d10fd1f17e8d896879dca6cfd291d9fdc33390af07ea182c7e9fd490869070db59f0d240933be51213f931c56a5df7b5191cf83e0d2c213b6f0fb88fd956c9b668a1a56563f18128639484d869519f4550a58712f8ffca733e1345437e848d193e2de0964f8b951434f1cd))))
(br 174
(pk 7 16 0x12c95598ed92a58faf52f0e5669737dff4718c761a44a3117e94eccd461da0cda730d2bf9607eef42ed1b537a5eec34f18dea3977f0fc652c1a78cde10e1c3497d90d18e68c434bbe01a8c9e7f33946760367f2d4b339fd3e1c10bb1a79b7bc56effa8cdf341f61c0e65c6ef33869ae5c91facdf0e1a04975497ac9d8fec4ce0f8de352d464b4b5de97e3b25e31cd53)
(br 76
(pk 6 14 0x32694227fbf50a6ac8d8a57e9ab24aa3965f87bc8c69b7a5e8dea5cc25939728c63251b5974c5)
(br 195
(pk 6 13 0x2fc6ddfc6e90d19922fc1e42fe1cf44ef1ea328cfe5a363f888b63e8dfe3379fdece33f844ee1c8a21ec73fbd9992df47ed9e64428c3f8702e61bf5b27c673534f)
(br 160
(pk 6 14 0x427ac16a4c99fc243422a47a6a8d645d77ee2c32e3ff1f717338975868f3e94f18941e4bc61f730fa959f21a363ac8cc3d4929fc5cac92b99665c5e1f365850a1cd3f)
(pk 7 21 0x5f8875eac71d9f4b9225c3d14c50e69ca1e528a4b2c279f52ea35577e321ae2c9acaeb778a3dd89c219d3d0ea31dacaeb64c437a7354cbad4835e542bad840ed0cd69e30cad05cbaf7a46f8c19c769a7c91fd3405bc923d2ea35ef48fe124b6a0f924bd3c6b3a27b7338ed46110d0d9aec9ba5e5491c2fb1c76c4c9a8dd2a69a63)))))))))
(br 79
(br 89
(br 160
(pk 4 7 0x2932bf256a87ed57971131b)
(pk 7 15 0x6aaf52e53c62453b9585e402f7e26a2df8e49c49b4049c722402654bf46c310af65312e8a3625df0e534f00958d89455202cb9d47ebd7ef181579d0c97e032e3f0bf873f9fbf46d1564a414f133abc6861cae31bb159438145ed66fbda1ce95b08b905455905c8519b12b07449f84f439def19bf4231e27b685685246f6fd462c75e9d43a8cda5))
(br 99
(br 180
(pk 6 14 0x259b689a346ef091961e598fa7ac3f6f0f07f4f90a77e52b2625e64c6e5814efc6ded3cdf0e5697cb90e533129591e0becdfbf70ad5e3)
(br 160
(pk 5 11 0x1d71bda8c9e1e4a3b1f43c265f71bca912cc9f4eae31db0a7e5efd0c97b264fd5)
(br 141
(pk 5 9 0x98697dc94ce674c3efc5f9d329cb8132db6629ef2be3)
(br 162
(pk 5 11 0x532b1b93d931db518b32b273689ce6fd0af8c558c94ccb2f)
(br 195
(pk 5 11 0xa600c087df855660be7d0facc5b0e93a8ec71c68a743fef70e28cbf87e327534f)
(pk 7 18 0x17428952c5b523895b27b8a987312b414bc9cd8a49fa20d694ac292f36e674cb311442a49e976d28c438692d895d2a6740b2503dfb9dec62d827bcc39d25b1d483aa9b51177cf688dac72efbdb12f0d9df94a50bc61e47a93a5a853cebdab6371d82cad310ac1d4e82fcf2b78d4cbc2fd8a50afd))))))
(br 101
(br 171
(pk 5 11 0x1a22f9af62559bcf1b26fdc9a88ba6b9d85e9d3a67f09892b615314ded357ead)
(br 162
(pk 6 10 0xa56b264f1b9ed358c6d35932f0b0e6952f030f52e734b64cbdbc5e37af8ca28102648f43)
(pk 7 14 0x3992d2e353604fe1581252b46f6a29ae1afb227fdcbf728ad45ecad0edfcbd48872f3a9a3b07ea4bcad4c9a430ed35b3ca66288dab6c98ea90a0b3279bcfbd6597cbd48df65b413c4f9294b3c9794a5f2bd60de7e1f969457282f913c598d82d637afd2c6c9715f57afd)))
(br 141
(pk 5 8 0x22b465c09b44d3a6d5e3c6a3074864b7e17dca662b39457c6081479b)
(br 174
(pk 7 15 0x12892b5f93cd1025fbacb3251b2acad85d524a1614afef49e7d3ae5075d55e9f6589e533bdb0fae596861d978a01456ec729667bc9abf022f1363aab355466af6d347f4f566d10ed344b9a429ad14cf18a57e029fe415bd37b0529979d2187edef2bf13)
(br 180
(pk 6 14 0x361e4b7ed529190941e90c89852d525371463e43f6a9482bcab32f3c8fdfb824a8a7ef2c43979d5182b66974d6a9b0fe3)
(br 160
(pk 5 10 0x7b54e64f2f8fc0a9a4f4b25a9355bb6b253225bf79)
(br 195
(pk 6 10 0x6a215ec48d8b304a1e24270e6d3c36a30ae5891cc4f54d525ad6c71ab63bb18525d2e1c1d8516c9e51c39be31fc4a1e9e4e0cab32b45b963613d56d)
(pk 7 17 0xbf126c15a5991205a45b1948b44ac4c192b4b7313d818f01195f0ec579521a88ed7e96f6c4ac292b0f362cd283d8dcbec995a5994a25959209e9dcc4f5416e8d7e4b2fb349289417157e56ef0f09bcb68968aa4df27bb18764f189ad15fdf7363b669a0567e6b5ea96cd3428ea05c5e789515fc9faa4bacc2b129893cec5fc3bf72fb1d341762ea85649be3)))))))))
(br 99
(br 73
(br 76
(pk 6 15 0x2f27b264e15a9068fa597b98d55fe4c9eaa97bc9d78cc99d65a12a5b3fe27a5cc62857f93e374c279f71afc4c964ffdce33cf9e4b176ad0983ff4607f553b8d466aa57eebf5f)
(br 162
(pk 5 9 0xde1f166e9a2cb0638b35f259d5c78c3b1e93cc6b30d)
(pk 7 14 0xa4e63e1a4a0fbf1f82f542ea339a94192cb0199f518b305cb525615843378fecaf496fc8a4a2b1f1575ce587e344e4f1f46384be52cb35f7e8e264e8ded3c37b26f674f6ce1aa55b06b293f0fd935eba89fdf4676318281d67e2059bd9a515d318c37b3f8c12bcf59ecf0d279d27fcbe4e142fc59babd81c9c34975f3b551eb1)))
(br 171
(pk 5 7 0xba0ad51eceb54ada887435fa0ce74154817aa3b6d)
(br 141
(pk 4 11 0x362b02dea2f759c39bcad1b85b96ab61d3b)
(br 162
(pk 6 15 0x14670644c3ce62dbd866b337c8555a713946f60adee9928567197e58a33ede0ffb682e82a5b68d)
(br 156
(br 105
(pk 4 7 0x3e33231e11ce9799c17c83b7af6336d)
(pk 7 18 0xbcc6052c07518c619098c6969c694b4319ec0e4f3512b68c9daea2877a207a5a73ab78f6b335d519296c3b5fe41bd1c1b3a436bace33e4c634e146f1b245fba8c1fa7519903c0e0b3f464bbeda4d8fd46be15a538e89086313b3a28c8db4425a36ba31f184f33a751b7831b7af4b5d306917d38c66f64cfa330fa48bd97d3b8da89f6d))
(pk 7 18 0x12d3b26f3ce88a043d3b27db3a6a1176f66d07fcc5169454637a5a707fdec7759864fee5c34e0ab67034f1b8679f0e254b0d243f1b86f75983feed96c9602c5ce9966329df16da26d0bab1c64372b30b61ff87a37be3d441fb2e2efa38e9743cda343a7c66d0558ccde4a3f2d))))))
(br 119
(pk 7 16 0x71165c50c6321ca565aa087929b0c61a0b1d711f7bdaa751394acb5459b4417e831929b74cd1bd1aa6da2c9f6c752905252183443d9f78c6199be4f3a90c9cfa31cbaf47d2f8cd2e43024e31967e40d118e41d3905f22cc16c2bf4b8f355d33f425f27ede251cd7eb2edbf71b611ea34b9d3456d)
(br 162
(br 89
(br 160
(pk 7 17 0x56c6c90af6c889a49391949f028d049f1586f10da49293e75717e9f4f61d4d67df52e8e14c90929be805a0d38acf8f671c4a63614e21af6fd059a98db38671b713a9f0d7de3024fb8868501623293ee2864d279d5fa3fbe9ae8da384b264717d3848d6713)
(br 180
(pk 7 21 0x9e7c9711cdf73934501323fcba8c12a692b19e518319949cc73c574e6336b2f25142bafae27cbe3f0f178981360160d64a613c973713e5f1f8109a292bf41f52e50d1ee9a04e93f535466a7153451be3)
(br 151
(pk 5 10 0x1c40ae851b8b6d75ecda5bb67ed9f016c17147b69a83279f7113)
(br 90
(pk 6 13 0x3e3ddcaf649281450fd338ac90512dea8d14d417995184c90d6d3a63f9ecced6a371530a66b25140cd)
(br 76
(pk 5 17 0xe505b77db6559b19481c93e2f734bb033a897084899d3)
(pk 7 15 0x2aa556c2b5362b398423377b8b09cfb6389220a7ce6d4462cd24f9ac264737794b949120ce6e5244fb889858f5b176b505242d493e8a04b57f299581ac840e48927c09d31fc0bda8cbe74d16d405e894c0e1e913c2ec14d8f4a3d9234188bb339205bea69f0212530a094f8c8cf5561a8ae36a124abe132efd))))))
(br 74
(pk 7 12 0x327146659d43c261983fe593223b39f1db24142251aca5b5d4d321232b2d98fed7514243cf70b25cd29a181e3389f4df299c6332ce33999c91b92f4b29a8c7e0cebcf923a93f1ed84814a27034eddb279239e660a86fd)
(br 84
(br 82
(pk 3 5 0x394a6a1966f)
(br 154
(pk 6 11 0x1db0592a14186b588ebc1304c35884e466b331de060f9ad14d9b7083249b4a6e225850d7151e1e3)
(br 88
(pk 7 15 0x7151801816a13b7b25460292965b7145258f8466813628c64da852e1a041aa887d2e5440b89ee35d247ba8d494f8c4712cf86dc4ff4214293ef6c0d4276544149b67c96704939f713304eed86859f71a9a0dbc33e4cbc144b845786f6d8184d1d92f6a3273e97256f6d)
(br 90
(pk 6 11 0x64d46641a111b054d5199351946c99fcac09f352984d0824a7db0af0351937261f0d51b036f6d)
(br 92
(pk 6 18 0xaacd633108d65e7c5f2b4ea13b60b508fdfa4d7b19a4467c986920357844f6f933ede1b1fb27ae8cb881)
(br 96
(pk 4 6 0x2510d3b261a15a992d461a0b6d)
(br 102
(pk 3 6 0xfd3286964e2b)
(br 78
(pk 6 13 0x1fa6ec362cdac84058290c917dec3b05c5dbc0b02a1933d7bf5383f5b34b0d4fbb50a99359111e4c05b2632734fd6f4b21d13ee21296372b)
(br 98
(br 73
(pk 5 9 0xfe4f6f3f5463b61efbb27b79b538695597c3416d656d931aaaa0b2b)
(br 76
(pk 4 6 0x25e4d6412bded936f079edc226f5e1bdb)
(br 174
(pk 4 8 0xffc697414ce33ed23b6491cfe62a15ea3)
(pk 7 15 0x2f0c76626d930c476bc2563f6fa2670a7f322f6288ecc4154869ca214b0ccbe5297430d8cd917b0916636f6ad6f0c890931190f670b37667051a9c378f62eed2af5e50563b240b621b159ad7d933dc5e4a6b64c344e67da46b7b3133b26964e0b19d46be433dc7f0d0ad7d936c33302c9c1456158b662fad930797c43aeaca935))))
(pk 5 13 0x3d921bc942845557be51ba177125cdf719664c64c95fa10f))))))))))
(br 81
(pk 7 14 0x8d1b4b64f449cda2aafec986d96369cf92dc4be046da2644b2b2186b09fce9835ed3c50dad11a261aaaa32c9829ff8c1a9fc5f7b0d1669cf891251087a5f0821234bb22da38a85467c64570635d25509f194bba60d64c14ffc60433e1e9c42bed754232e3136f)
(br 95
(br 127
(pk 2 2 0xc2e3)
(br 141
(pk 2 2 0x6885)
(br 177
(pk 5 11 0xc9891dbd8b1c15b3c269603063db8e4dd3610d213886876c4df0d9e7c357c966fa3a7)
(br 65
(pk 4 7 0xc982674cbdb34e68b093c352c2b4b8321)
(pk 7 16 0x6f1f020711af51cc4d4313e5ea6f1922b096d0df34143b71a68db2c95e378bf34c4682b24e24727b78fac6cbdaef6c7f2f84c15db457e8687eaf8638ace984db46120f767d2c31d0d38e24a5e1ba24f38939bd911b869b5221301745aea5c34ff852c9605c49ee986fcb3a9bc6f74c4af437852e00524d817ddb44e99f8321)))))
(br 90
(pk 6 12 0x36b084bd928ed9333858766712a591e066cc7cbcfd6f0c2fe8e4f1d99c150c5f7a2f1bb4de24d4f126aaa8d)
(br 92
(pk 7 19 0x1fbca0b2445672a846b489092394915b260349123557946cbe0b1bb368d14af8a5fae27c569cc98de8863b7a281187e6921a121afd4f060b61a9d4237847ca8315d1069ca5a2e2fd453e866bae99841)
(pk 7 23 0x1a2833da8c9c48afa5b78128d28268f80a0cea99e6fad485fd7add8d0f2fa8c6d2f449c2750a8c94fe7cd746a9685d6ae234e98365c1a36230f836f06a8c9db7086c94a31c351cb748da75f3a7149ad986be936c916ccde964252e2269bdb36558673eb27bdac75ea537a24e00ba294d923ae9b4f86b93dbcda349))))))))
(br 174
(br 89
(br 154
(pk 5 11 0x1af21233c6360c490d71273e731298f1817140b29a8c9fca9)
(br 166
(pk 7 18 0x48fe6434f9d4beb21a26f0d273eaac269e7515c186190da235ab568c2ee51b18c6167f06b3d5ad20bad95863a9357564b2722b178ad4b10165df2f17a198b44f97c2b83731394ac821865df6889fb6bf38868f82977d02b32130d4beb4afc3f836a1f4fad49ef02d7e13c905f214920ac4a3e194c0a5)
(br 156
(pk 6 11 0x4e2194d464e8be48aa3e325128693f787c9c186233edee204313fad50e7c2c7f3129a53c91dec3ac78c4aa3ef2b)
(pk 7 14 0x555b3c6cf7b350eb8ded4efc6c568d022729a8d7e24947d046ca3269fdde8a7fdfbf729f18d171813ace0c9d4f57b1065dad8adb46ffb9e01cd65d3a671e4cb8e1c4e08e545835f8171afcba78feed8e9cf2fcd6363fb8cfded283a16c8fe4f1f1fe2bda993b1))))
(br 75
(pk 7 14 0xa300ae766fcb2a30fea506b2bf96369a6415988ea1ded4ac75f81c7e48fe1d123ef6a565346848edec051b1a921efc8ad598c9a9d39a910632e3bf03b46ca6d081d670d3988c73e5551b03a7a998631d3ea5b3b349886b94f8112f2ac64086afa7)
(br 120
(pk 7 17 0x5e1be43f4b5f3dbcbbf8d5b338337f33a796a25c6047e1b57e1a4cad45eb8c7efe2b5665692aa9746d8877f91a2b1b192f5ea8ce88e3a671b07e96ec75597c0a7c390e110d364f203a5afb8c47039d4733e08f797e751be311c6631b5b1590a28c157eacfc9cc3f4b2f8d53)
(br 101
(br 180
(pk 6 12 0x378ca1c325c844e69e2f1a2dd9a97838ccb3662d27e4b1cafc1ff98a137d17ac87ef632e9f3c63f9f4348e948229039f4b933)
(pk 7 13 0x134f2e34b159909f0e52a3110697e2b292319fb191daca35fb89f97ad5a6a8ce34b2915829f8ced131590fc64687e15ac6735af4f27c1cf24b15bd990acfc29f907870566a08a6871b31238dcdf4d5e744395b461a884e68751a99c6111a9781d143ac40a90b))
(br 156
(br 190
(pk 5 10 0x3e221226031b6337999f5f0ea8f8cbd159e659bcc5cc1bbe8ac3ac6281)
(br 154
(pk 3 6 0x231b19806e905)
(br 102
(pk 4 5 0x2b00c6e273a1b79166e343)
(br 90
(pk 4 9 0xfeefe28a64342b36313e53)
(br 96
(pk 5 9 0xfa75a8da8de4344b4e32362b1f3a34459cb1b43)
(pk 7 14 0x3984b4435ca28f94be75961399121ae516628d574ea85cbe2ce5bef92e4562f832136f2b3a86b58356bde050896a1a2638cb5a86f9172e2071fc77910501dc65af85617d39ad15e446b121865c8aeb67acabbd8c2b236f3a4e7b56072983538e62396860293b394c3496d586b98619d5de263394c352d7ce9f))))))
(br 141
(pk 6 13 0xa5ea3737187371bbf88d8106cc434cd51cb8e3f23e7d3196519bde799cbc14ccf2bf1b2f6d32238d0eae32e963f7b53)
(br 102
(pk 5 11 0x138febe1ae338c7434bb631afc6c9e5c4e1b166be1a6619718dcb)
(br 90
(pk 5 12 0x38afc221a669fc1fd3468ca1bb6319f8266cb115553f5351849b)
(br 96
(pk 6 14 0x4e535aafc1f77a74d16636d1431d518d63aa3730d5956e5088cbbd7eb568a8ce72cef3f1bb670d06bcf51f0c5df9)
(br 92
(pk 4 8 0xbf3d67d1cbf73ab446f5aafc1a6d5f689f)
(br 84
(pk 6 11 0x1465df28d381a7dc5de2fcfe3b0ebbed1972ab689f8f29dfac6c7e1ad119961968868d8457e19151f219d3a77da21a7c4e327f7111971adc4fc111f86bccb5f)
(pk 7 15 0x1928c9c444ef2535f09c64d6112ff9778dcb8be7e75097bf4b3786a75184335ab37ee671feec3431c089b0c7216899090c715197689bc2797e52b6bf096aeb44fdac27114ef94c34121bbb72b44ccff9155f94b1f3ce88b3ef83))))))))))))
(br 177
(br 73
(pk 7 14 0x3d59af718d2f76a42aa7dcdca9674d59958b345116fca59327710a4e64a9eedacb78b24faa9d5930d4ea4f714b9f45e3969e409909cdbc6eceb26772fd62792ecfe3a12fcea1ccbe97c3a1095665f4e972592c56d2589cd63a9ed584aaa77a9e3149289e66daed8d)
(br 141
(pk 4 7 0x1fee51d2d0cd097e0ab1766dc3)
(br 89
(pk 7 15 0xf249ecc44664ac3ef264fa47868f64f184a1dc671f95a9d31387ce98c918485b895b79c608cd65f52e35fb78fd3c36bf1597e1a7e0b3517b19234a71378c9938c9ad2c99080d544ee2de4aa4acd40aae1739bcb79f1f88770dbdad2e2560435485f252bb666399b5934502e309d197)
(br 101
(pk 6 14 0x70c566e387028b863b25a2239fe1c6495fb3c812ac35f9aacad1e4424a18e3242c37814393c8c3414e9f0178cdebe00ade3b6b0595f48211d7b705bf71f9bc973521dbdb1)
(br 95
(pk 7 18 0x1b3e6d1f817183e56e374bd85c8d11db95b3d59b595b8c7e39cb04dede9f492085bcf5811fb8d7d4824eded8871566e30895811be580b7379317b172b508959f1bdecc7a5482b3e2d2e37b4a0a461237b44372dd23f71bbd140a97d1cd9336a281228171d66110d97)
(br 105
(pk 6 10 0x6f251d2e31fa9313d9d923cb09cc169608cfa5f4b1e31d4a776c4e4f08d6a964ae31e27bb666976d)
(br 173
(pk 7 14 0x1f1f89e27918069c910c160469c358d4b7bb6d706f3ee2c0c9e01a776d93870d6434e09c78cd4a0dc64a0c6a4ac4f19bdbb6c9c39f0908dbc864f1345ec6749bc4e07030964cd604953f69)
(pk 7 18 0x37a592856e1bd8337343884f39581c87688f54f313e48334bab3bf0f12218fbff8c36f4b3681192965633021231ab300b846ad7eb1ac2c18efade75f21f1b1f81c217f9566c2e98ff11aaa3f16c4c0b1acf23e66c296de3f02be8a378d4492b61452f81e91c33eaa8b6c239b0cb4525afb6a94e0d5a8b76e1870fcb084dbc63529ddb2511))))))))
(br 180
(br 195
(br 166
(pk 6 15 0x165ffcdb5d1aba7fee2de3f7a6965c87d066c3ca305b2e629a8c7ec9ac98a50634ed28b56f2c99282ef)
(pk 7 16 0x1d0d67fa8efd14646c2dc3a7acf18367476ec637988db9a2862350e1123b26a31be359970766f16c74a67d4f05591e1b3f869fe2d829894d930b6493cb09e7ad678cec66b07dad76335b9a2993518d94f8d665c13eacfaca69eb23c1e1b73cb25b1667ac1b314f3f2c8c273fb8d3c1))
(br 90
(br 94
(pk 6 12 0x531dac8253e5c14111e1ac0b6742f69684411e4c3e5d17a40a1a4a6f60f4f2964dbcb2110468c641e53d26f7d)
(pk 7 16 0x4b989484c127fa1098f25451fdc4f97e50a8cd61e358ff937b71b0d4f97290c49298137ea12ff6e3b366f64cfdcc4bb89ab268a3f1b9683492948fdc5934b824b8fd7e5fa5ec96ac0d2ec44ba78257424223297590904b10596b084462b32eb9ef285ae89e48a4c849f43c730f0385643492ae4520173539b78bb298dcb))
(br 188
(pk 7 14 0x1c4c25272a0d650f427d315df17ee6b5372f4c214abe41b2acde163fda2c9989a2c0d93358a17a77ec263660e5c61508cf1384c35cdfb8a6fdc9d492acafc78e27d0f1a318e8db26028eb263236424e1ea49410f8147993367cba8c25872993a5a198d3e89d4b7f9)
(br 160
(pk 7 14 0x2cb0b99acdc86b92b2e3a22e4dca0dc57c1659005d3a846584d628e852d61b3072e30a8467928665f5aa8548aeafc783ee64a52c21f970f9629418ad239b91f0f970590eb20a3b1a7616ba3ccd9300d9a339773250f07415ae8449479fea564a15767fe4a1f7ed7e415b23bd72fe4fcf2217d)
(pk 7 16 0x4513982c97ee019683c0f0e398cd9971f8e2aac31afcfa78296478fdeb0523d2e329dfba8d64132f7e4d624a3ed60fa95910a8df4043ca5657e2797ec2a33e5f8151948c6dc90933c25492f64358eb3e070b88783c9e9a63730488414f8fd2998a3c22f7287b98fa420f31257ee145dcb)))))
(br 75
(br 90
(pk 6 12 0xfed1590fcb094de3aa5653684f6c5cbc9212ad63bda6a8ddb28ec9b16a09bc4a3a06c812b37fbb7b4d55588fe646e5a2c9fe85de252d1b83)
(br 195
(pk 4 6 0x6ec71d9fc3437de52d9)
(br 69
(pk 6 14 0x7f04f937a58d1b1edab0397c1b21c249f64c084ad2f66addf9099fcfdc6dce8546a4a3b229595199)
(br 62
(pk 5 10 0x4ab3e684591204126aa152e66ca16f270a46d64ac48afcbedecd24f2d1cd2d2783)
(br 78
(pk 5 8 0x1912f29695868d9e9697e2b508c869a9354634d9)
(pk 7 18 0x282555088cea21237638edecac05d82ad522cd29692327c0864c696a302a5a3192890913984ce8c60a113ef225793fd0a586312a1285e5d306305e52fbc489acf8595815a9cd646f3ad466275f0586b399eb84f849ce843ea73a81734f94b6f521b25a74d84263f4bbca5948cd1837460534329a25310af2e66b641f477cad52c267f1e330525ec8d))))))
(br 101
(br 171
(pk 7 12 0x6c0e6a2f6471cd72d61eaf69a1a12acc140ad7d215884e64f767bda99d08e94093c6d34fef6252971856bf1c6367e4b59f57c7f4d13c785674ccc3a7ff1592f3b59f7a7030fe567336af46c7314c95e8ea9594d0b)
(br 183
(pk 6 11 0x23278b24f07c0c525df27b172c852f3a0fe8ca4fe3b0b0d0754a6afc0b1ebde92c80a564f6b4b059f47e736f)
(br 186
(pk 7 15 0x67637278361f38dfbab7d2a5661c35a20a5e74873e9fe9a3a02d6c9e87b20961d139817ca913cfa52be5194ab5bc6f1d6cc1b3a7630a7d0295af8020aa7cacb5634b89715909cfcebde9c0c3a6f06a90b)
(br 189
(pk 5 11 0x4a023d2e12a3177c6361100e68aff8687e96361e49de060d3a0b520cc3d9)
(br 198
(pk 6 9 0x56ac856a20adece9bc3a0abde9f217d4bd9bc95cc4f297b3d329d1399657bd26fc0ce90b)
(pk 7 16 0x10e1a1b3f3f95b6446ccc4a1ea5df398d9d3a4c21e96cfa612d59782aca8cfe089bc3abdcde2be33d35ef482f90ace915f92fb09d332acf8bde92f8ff2829089e3a01bcb44bc142b3fad81119e1a5ebd02cb332607059f2ec0fe93fce35e9d059bdcd490e4a1d058da959049a0a56c147e0752ad))))))
(br 171
(br 76
(pk 7 17 0x1debd689f0993c2b1b5ef9c2b02cfaf4c86825db1eef3a6c2113faf52c6c5ebf890886994a0d1b2fc7c3578370894c9d57a97e306c9190cbca74b9c89a0b7a972d52e2736e9073ec5066731d92a5c92987c569cbd258b55)
(br 195
(pk 6 20 0x35f1920193bd87e967f530196a2d62bae90cbd30b1ac8c661f7e6acbcf8ec97b29844086a506d9)
(br 90
(pk 7 11 0x13dd2f3d553526ac9d22b25f26cd34ffded1320c63be994af4d997a6992412d63b7b58e4f4d3674811d0d448684f97152b22fc9163eed557b191f354a372d13ceabd25cea7de515ec4f79eef7974bd8d53)
(pk 7 17 0x111ff4431f9c32cd2ec6d11216669020a8317a053d522606ec63e376b2fe0cc864452d297f64093e9632470506a480d481227d7f6392474a0658494a4783096b574f8c924f6b0a49279dbda69b010c97c4874fbc87868fe5e467d52b21f00828dcb4220ec93f8440992b4a290ac3d29f52e17d2254d17a734b7f08d4a5d3564ac6be929c5))))
(br 186
(br 160
(pk 6 19 0xbe662b2b4fa3c118adab3e95a0b249c1ebe7c2b239f4c9fea5652e1d1be7db37e271d01d1a891e735f192f4e755219b3e4976aebda693c0a464737cff13c66fa347d3f)
(br 190
(pk 5 10 0x1981146072409fe1d1223c3992b075465be31feb90ed9)
(br 200
(pk 7 13 0x44a5c7d16c466ae8b6ffe30e665e73a6f23d8ecbe48f65664d89c103195a702b9521e43ddb29df9db21d8e876ff23814d0ea9591a0d810f0d529ad983c564fe5ab1a5c05614b821abf3ef9cf23a75bde9)
(pk 7 16 0x32e1e1cce95597c0cb4222d9b07e973a37d34ec3cf24fc8cffe307bc8c89d169729a230c3a462718c0e4a563ce56333d6bde93ef2481d3e3f02fdc95466d7c4a4e231d3f805489292fdcade4250518cac6c1320d4646c1450ac9514be53613fc612bd0f71938d521581793c8794efc36c868899d28c9cfe767b7518dbfc099d0c8f8d92fab3db))))
(br 96
(pk 7 15 0x9633e9d182bc8694c0d15d5a81ce8ed3c791be31cda20b76d2ebf71bcacba6ef3f148fba4971b7ee16159741b3f024ab3db2328d956f2bf23b66b25971afcd81b974f6cc141fe3b2c7e9e0be98c7db02e97d0e95a1b0bbd)
(br 102
(pk 7 14 0xc665652e4e1a938788e3a0abf4d319b0ff4f15a68f3c56f4c9ec9a5a1a6a74978c3f8c6561a7d271b0d8aec8585f7b0f4ba764c9567b63f9b3dc6364e9a1a9db92d93261a7f1661ee325158948c7f11b8f03520be9)
(br 90
(pk 7 14 0x327eb22b1daf414ef0fcec574df1d0e98c941f925351a6f9046763a7c3aa34d1b961fdd8ca63b64dfba69fbffd307e5ef9c9eb21f5937515bf7132cc85e4848b93b3f850cf787e2edde7553591a5e9de344cbd0d968d80543becb64c561e3e97b26465ebfcfa9)
(br 156
(br 98
(pk 7 16 0x3b0bc8e5c8cdbdf57a029b0d3784b26fabd3a0e8ba4f2d63593ff1fcdc7fee5f4c141ee530c5ac6b2de66bde9259bc660715858fe0f4f590d11cad16c65392d1594d9356c362b4ff89869d0db095a336880ba51e72b5e8cd64342c4759058ba3631ac9ae40ecb40b4e5e2d92174162b5e990de923)
(pk 7 12 0x1ede2d8fd384a367396556f395bbcd5bcf7a5c87b737eef257d2641d0da5a463cef32b502d8db55a71e9e378de8ac816dd8c7e9c7af8982319a72f07cb05059818225eb513b3484497c8fe91f8d))
(pk 5 9 0x76f4ccc4746530f06d7e1a49bc378d17f854675968b94b32663f4f)))))))))))))))))))))
(vacT 77)))
(vacT 117)))))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, false), (174, true), (160, false), (159, false), (157, false)] (rootF 4) :=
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
(brp 160
(vacF 160)
(brp 159
(vacF 159)
(brp 157
(vacF 157)
(up (br 184
(pk 4 11 0x1f7482f2b190d7924dc656c503d7)
(br 196
(br 163
(br 192
(pk 7 15 0x11affbb57b9156569bbe741a1676b58d33ff1dbfde7bebc62f0ec3b0b175a63a231c5e66ef8eb13bbdfec5b4c75ad3e3fc3b6b4d66f87fe2efff699da6b3a483d5da37e356c66f6ae1f1d659e7b0eb1db88162cf973f1a5b7fc56effdeeb9)
(br 90
(br 98
(pk 7 16 0x2cf115bcde787feb579a2ac5a555885b0c73bb0e4268a1a69bee34c7391fea3fc6d9fe39eb8e821d0cbda373fcebc3921d498acd3ef228ca7d4ca4a27f849c56d630cf3fffff5c44710249f5c563a699f509ef0e71134e28d3390cf5f)
(br 115
(pk 7 15 0x457d4c416d7a8e8fbb59d9ee38d00b9ac31cdb79c5f22e85c2c7dce927c4ffc6ebc9ee506aacbfc46dcd196abbb50a8e72a873bee7f8f37122fd7377de7451acfbba56e16220d7d7ec30d67dd78ddae359c7ae3a5f831addb2d17ae7bc7f88c76ed67)
(br 190
(pk 6 13 0x46afce45cdb7ffe20b4aa716acfa955e75684a242fffcdf4531370e72e7151ce499172ab8af8ad15be799ce8ff1b922dab7d46fd7359739ae35ae7f7cec6873844d791)
(br 105
(pk 7 14 0x1721d919bbe7d48b38ef7f88d8b9c6e5759e36361863fd6170f521c8c6c66d9956bab7d5171f71b00e288b592f7174bffae37cfb97b56e979e17bcd6409747aacf3ce84ebab4e88ad35b87ddf53fee742ed691ac2d7d517ef)
(br 210
(pk 7 16 0x3144fbdbd4b3c16ae50ed5f5c21cbcbe45ae476d5f5c1747aac9c4efae3ab3cffeb656cd63a75c755a56c745b7b8a15ee392f722e2869a2928916e25ff24fcbffb2f5fea169f3c6183eedbeb82d2db711cf99ff8b3d17e9)
(br 202
(pk 6 13 0xf7cbbe2a916bddbec5914fffff97dbae27be7ddf5073955ba7dcd3ec34b5c46c2b42d23ff5d8edf51ab6e56a2debe737275c536dbe154d305456dcc50aeb4b8af9ffd7)
(br 186
(pk 7 18 0x8dde568c42d7136cdcbce6b95affe45c7622e3b7ff236ace270f7473a2a84bfeae4565fa8bddd86499eadd089e77d78bcd73f93ea388c745ffe1ceb9fc97fdf0f57d45ff3044936e8e776c522e1d5ee65f7cabd7)
(br 123
(pk 7 14 0x12d0558a32fd5f72f8dcf91f50d23abddb91176c66510eaf71bd5da7fbead721c2e9b9ae3fc5ba5168f5c0f55ebdc8b9745723fe628e9461ceb95c74eb8ba3bab79c5a67230f3b4dad5b914e274ad8aa04d77be376ac6bfd4e2bfd7ef)
(br 81
(pk 6 14 0x35d1ce7488dbb17a28e77dde78ffdfe5d073b4c151ce76498df89c4ad7d514f38721445ded3441b5154175f5adaaa366bbee22e76c57f9da6b8db57ae9f50215b8c397ac95acbd7)
(br 74
(pk 6 8 0xed43c502e2455bce49b89d159c42b871b8e2ffd585478e834524fea71dbae22cfd11ce4983d7)
(pk 7 16 0x3ce7ff5c237d4ffe239ceb9a613286d5ef9b0e77122bea457bed865f15a16dce39dc7ae0b5e795a673a166e771eb914ce7469b89ce75c5639dc5b19743b3ea7d7df151d9f5b9cff1cee3d72bfff1420ad16dea3af39891b56faf5dbae2935e71c156ff83b6b9b19978e2cfd1eb8d44d718764e95b0b4ffdf576f9cce087be365f698ad73b5ab7)))))))))))
(br 202
(br 170
(pk 7 14 0x1bb5766d9c91456dd5ff27370a97a4cef71110dc2c38a968ac393979206a4a296b762b4c3286e2c7146534cbe679f2ff8372eaf72514cf0db6c4d201b8973a85c5da3711650445812281623d66e37cab1b2272344e5e458444e5e48f715c468262b4c122b8a47fc225e7c4ee20efb89beca1aaec15f)
(pk 6 17 0x96bd9da45a1cbef70fb9febfed589c4628ce3756c66d8dc4ed3ee7faf73917c679b645122196977bc870dc536ce37b89dc4249ce4f59fe5d3e36d14758db2511ff384b8830c946b791))
(br 85
(br 96
(pk 6 16 0x15bb9d0636ef24e3eeddbc9c8449315a16bfc698eeacf7cae49fd43722c3722d5c932af5c62f76e58cff3df91a7dc9fe57245ff7b5a8ac8a249f5cae7ac8cb70224e563a57125e499f)
(br 102
(pk 7 14 0x212f926b2645e7b14430cff2bba55a6ac61a693ae3745c660ad73926adf5cd3fa9ff90e3a49934b161a5f159f1df08b711bf5c74e293f221f8bbc0d46eff9ae1cbce39ac33c72f3ab565a3d711)
(pk 7 17 0x5d438bb590c7eb9d7ed3163e0fb8f5e0c93359d7359066b75cddf70daba70ed2734c3fe7185ce2ae5f2b67a6ef38df71c3fae95f163349ab438ad73f1c35eff5c7b76bebe426be726eb56397d44a4fbcd59ff9156c58ff1c6eb8f5dac9c3bf8fd7388933e5563ed38362e1da2b2221558aafaf5c74dc221d08f7b565b84e18fd70d5f05a2c557c857c724cdd15ac88af)))
(br 118
(pk 5 9 0x6b37c9cdc3d2b9f71f8707dda6e1662ce8767dc93439ac75799135bff)
(br 75
(pk 7 17 0x6f8edecc49db675c63bce0dd428b69926247c3fc7da675cd34392f3926f7de76bce3e6b1ac75e7c895f162762c74bcb70686d39f0886e3a35cf7abebac99fbce439c7cae4e2cf2725ec9362c34f767dc224ef672be13b4d065b9ac27f3d72b858659e4916b22bbfdefbc39c1ae395dfe5ef6367c2abc8e706ce58b7b1afbc5)
(br 115
(pk 7 13 0xb3cff1bab3de7833ae8ab1d9ffb16f3888723fff2132b9fe56df73e7961a7034ce3a498ff13ff5e3fc74aeebb7624fea1fff69388c53b4370695b14bfae3ad600b97fae75de7ef7687a8ec933962cd58d5c1a2bbdda4fd7239e79d370931def0893ac33ff87)
(br 105
(br 96
(pk 6 11 0x3166b1def138e73e5718f5c698968b4ff2f628b03e2369ed27fe72a13bcae6b15d160d93bdbd7d737)
(pk 7 17 0x1916db7c466c6f61164e5edd7ac7da6779e45550a5a8b1b275a87abdf748dc1eb8ebbd6dd7983be39c162d913ae5bbdb16d61dbaec59eb2f3e160aeebf13fff2dd2dc7c0dd73f936e2abdfebb692dc7de636087dc5d72ba70d375f8827738f7bce40b473d77b016f5fd42bb7fcf1a647e7))
(br 210
(pk 6 10 0x71c45c52b338af82566871168abf07d762c6ed8b27bdcf816ba55b79dabebb1602871d97cf84e7d0e45f9e5d)
(br 98
(pk 5 10 0x75c16db6b197c7fe333d6089b3921dda77daf9c5e37158b27)
(br 194
(pk 6 12 0x114456ee71cf55c516902d1da878872268add389b7d7831063d79cbabdc75c30f4a5139ef07a36748a6c65d273722b8e3b8b)
(pk 7 14 0x5cf142777c51d877c722c3b6b8ff1b7acd7b8eeacacc2ac522fea084f15e768845851acc5de395dbccb4f907abdf1da85ba4f148c42e6db77c88b2ffc3854de5a1b6dcef38f915e385559b7628ab062e715277b8ae2d12281e387ae21ce544aa5ae38aa18e8b062e750c5f35f))))))))))))
(br 202
(pk 7 14 0xef1ebbfe5ff7a66dbdbb9d82b0d329a7146da28e434caae13bdab8373e7572f9b7061d85a621aed34e2bb8bdd899d788731f38f31ceb373141d98d565e2b6d83d71ad3b75b7be2e85a08d7b807d763c62b65ebdfae2f747ffb7910ddda1ebdf2779b133d9)
(br 190
(pk 6 14 0x168dc7af5c619f462df4c46b7ae31c75d64ec22ead8ec0376f5d9162312dc6965ab2f2cf61f7965b78a1ad62f61df3ff7d5913ef9c2f626e7d3)
(br 205
(pk 6 11 0x19102d30d1d77592cbbcbc62d5a6b196684c876b209ab33f68ed3f99ddd653f5cad8f56acc4630a25939c5ed59fcfa7593bb0cce2d)
(br 210
(pk 7 15 0x3b566799fcc9948ab36cb4b2ac1a652fabb7b904fac580b7b687593b1d7b7ab1e33d68cfc67df3819fb637f6e3591171eaeda1ef738c0989ad0e99db75beb9f628f65a43d5ef8ee59e7f7badf5c4ab827f6b2e236c3bbae3d78362deb)
(br 194
(pk 6 12 0x21446ac8b2733b17eda65709e0c591d99e0cbcf65eb21bdf1456c77c73abb8f5c3bd178a5bb8af89)
(br 178
(pk 4 8 0x115c6e2c59785543b56757b89)
(br 74
(pk 7 15 0xe8ca1add36c6dbbac8fe4e99e2115b7564ca5ce85c5645dee42b712fab82125e0b5ab3b917624e2a9b75909fd9dd646c538a29892634ccbedbab9d64e7ae1dd64e809dbef9c456ed3bb1590a9fc931315bbd7e3)
(br 90
(pk 7 17 0xc5b89758b405bac5bcdc4aa35a1d3bf5c930d35e8700de99dc596b464ae556aed9fc5a595305a56a2ec4593397bdf07dcac73bbac996afae76238ed6455298bdeac5171a0ecd1450d5ec49)
(br 170
(pk 7 12 0x139783b3dcdcd76f61a61a39c6c9fd8908b651231591d8e4c86d8e9922de77badab90e670b49f8c18ee0da177bec493055f63b2faacc9948705a763a0d1b8eeac1549fd91bea0abed649d9e0c22c75f77be2a994485dbdf1d6355e282a2a93fb2f38b13d9397c72211556474688b5965045dda018b588551697be573f8567f772f3b590553ea7a85ab57bfeceece641)
(pk 4 8 0x1efbb48b6b4bcea281)))))))))))
(br 94
(br 163
(br 90
(br 115
(pk 6 12 0x7d57b83b75a2a873d5ef81a7665b1c1d637bc6e7bebf72ad4da8a2f2a9fe2208d1779c6fda24c7dde9f79d)
(br 175
(pk 7 16 0x118c34b6b6175aef7c8fe70e77124c03f4c43f9c6e67046871bacff4d160e7f3b22bf4558051f395bd76b7b3d9acf3f5fbcad91c42e6e47ad77af9de66c7d7186d6677a608bff5b7be5cef3873df671b95b7be45bcd8b07a435c8c56f946ef3cc374bd37bed)
(br 170
(br 188
(pk 6 10 0x2a88dba35f11946e2a95cbe8b79889561b86916bdc11712eafdaf73819fca7b93955cbef30449b88139)
(pk 7 14 0x56c0310ef3018d1ab06f1ee73734c6b11cd6b2216683042d682d6026b8032b517ef6dbcc055aa2e720231f8856807f5713ac358f508ad5daf38700dc48c597dc231d61aae1742d050f50b5ab76c387de5ae5154d58d65e2f308bad8dceac7dc148cd59afc7b9defce359781729e75a9183b5efbb6ba652abd9fe0285dedde6e93))
(pk 7 20 0x73995d23b155088a46e27fba4286291b89fee9bddae8e3afee71550b2a2c2b716e75088973bff8ec75afde7ef05d79f15ecf4dffda5ce087fdcfef8b9dee50b8edf39b639e281dd3df02bdf458d6bcfde046805ad50bbf941f5afc739bbfe9b2239b9db42ff79f5b22e93fc478b))))
(br 85
(br 96
(pk 6 14 0x56cbf7380a724988c34b0d4245855111eb5a9a66fd762c79fae72dfbd88b699d2aae3844b0c9)
(br 115
(pk 6 9 0x667fb164e62dcad17ac68961af62ce82abdba0dd5dca73d70e5d75a97cb0fbcd13749e0d8b2c311)
(br 92
(pk 3 3 0xf58f87a459d)
(br 175
(pk 5 12 0x41ac9ace5351f5ce072fd260d5ff7834f4dd9618f5160e57b9e3d762ddabf5ceb534c1)
(pk 7 15 0x20c2f1a83dd9b768f28f8e22ebd7de1786bd63fc722c086be2458bd2624c2d43bcfab17f78dc3fcd7c4425f5fa848b113748b4e38f0c77f14987ff124c55111b82027ffb9ca89263d089380334cbe3d71d5d9618dfbc1a969dd6794e42ff12c31c5acdc8b27126e21a72386e51bf134c349c1e9138d57e04fff7d7)))))
(br 96
(pk 7 14 0x9c4e85f56459de22092e9b97b892c3c58e77ac3dd6c8e16f9c6b46517f8628ef5ad5bdf7b508d2e75765861122caa49849eb34cdcbf05ab20a49a87ce3723eb8ef6275c47739d7571a6723df69e2c43bd6f4c466b4989379e49d)
(br 102
(pk 6 14 0x159ba4ff6e863c487019a600cdd910e4fbf4bdf1a0aad63fc05ddfbb3764e7fb6f7e5feb8e5ebb16337b1dbbb62efcd33a2f8be7be7285cc471e942e6c66fd757)
(br 80
(pk 6 13 0xe7ade99f2a20a8c186916bddebef3696e85ced3db59e99f095717bdbb4e58b15d16377daf3defbce9f536f5c01750b632a23630b56405ce5ed17)
(br 75
(pk 7 17 0xd1cef3039f77b4c069a6bdda8777f122c17ae4e3ae495c9dede66e397ae7f81c9d2675c347c48db86917de4f7e0ebb6303bd645c46bc499a9176a1babb273bcd33b8b0bc22d375c5e11249c4e371d1d84f5fbceba4c71c95739)
(br 175
(pk 6 15 0x1781cb0c6f061ab31ebf16d23d1b887eb9c8d62dec0cf767736c1df9ca3eeb89038f4f4fbc6ef369839c7a7cd65775fb462bf77bae7dc2a1a6b5ff11e8dcae8b)
(br 170
(pk 7 20 0x1ae1686ba48bb2245939ad6a7488cd6c8c5591ff1c342edb0449c934d6a4222f5d83724ff34db1849b6db434fbc6b769173fc9d4222270ac693dd13490e48c4690e937bf38d6569fe710889fd62a9b44d27ff68f47ff79177e38ef3dcee241926e272889250b88d1a6a10d714e344930ca269d76586372487051b8def39)
(pk 7 16 0xd8de981cc8951039c9da4581caabb57b924e419349adf3f28091cea10de903af3fe0c2201d8b25c7d33161be717b8b161bc71b909b743423e67c7d6f4c66139cb16e3bb48b6acf4c07769cbce45975ebef)))))))))
(pk 5 11 0x3182e06ebdb6b224cbfe223e5450bfcedaf60cc119039386e2322ebded8b24e0b85))
(br 198
(br 164
(br 115
(pk 4 5 0x1c61c4e644ae5c9baf)
(br 90
(pk 7 22 0x82f7e258c16530aa53b2ed7b0f77ed695ddaed88d64a60b18fa70ed58165e2a965ed4d160aa715f85beb04e8592f7d6748bb38037e232c9dded4c08d151606cb56553a69e44b90b2f37b0b3da98aa74c82af7c7d7c473bccfe166994ce26b446871929afce2535fb122dec45f79d338d079cc3b2d59d7d)
(pk 7 17 0x5f979ab3720722cf62ca26f5b2c9b5a232bf0ddfbf749b18e6b6be748705699d8bbfadad5baf315bdf20bbd699d0ee9b25e75eb032e936c6b6fc872f3bb101fd9d5705e4408e0bb15c81eb8b16872f0db2d59d7d)))
(pk 5 13 0xb9ef3d61727dec33d66e50e4e1686ef65ce3403119dedcdf978582e0b))
(br 92
(br 163
(br 175
(pk 7 15 0x12881637be53b43dca44723fd2be67e3285ec68fadeefcd306788b6ae1de7845d6c5a67231b636c6feb4d71dbca6dbbde79a78b3226dbcf8a1272f580aa860cae07a578c48d14e911838e4f58ddedf7)
(br 190
(pk 7 13 0xf735f7aab2e4be38ed16ba350ec68f635dacfdf8b1a62b2fafcc8b5823b4ff34deb310689273df22c493bfdf53efdf14049c02d312c5afdb0cbc35aff3b50e673b62acdb5fe2cc88aa65158234d7d221fec422c58ae29f06b3b5f1b7b3b5d20ef166d455f3fc9e3)
(pk 7 14 0x4630c59a286188c72b708a6cab88f7331c2bb5cdfbcf94bfc6092f715c9f3160dd5b716c32e80716dd22c9dc667b8c716d934a2abbe51caff391c6118a18ebfde070dbe181cda8a393b7161cb167c070ed837f8eb03b165d11155939166180f91373566504c522c198b111c977bdeb)))
(pk 4 5 0xddf1f718e55cedbbf2f))
(br 178
(pk 7 13 0x3b0d0e075f85644bdda0b03b04da34d33d9224e071d2741ce77d837e020bdd105cec4986436cb567422c68fe642769a4fbe283a1685876ba6c9d2a874458d530e99cf6b255323df1690d1b74a1ce81102931bf77fc6df02c9c931)
(br 194
(br 175
(br 169
(pk 0 0 0x0)
(br 163
(pk 7 15 0x2b97cd65b9ee28f8d371126b7bef056bd64d6eb8bc2d35d6def873a2db633bdf1775615a670ba67d5f0dec0e87453ac7ad56c7599c1dd722c6fab630deb4cfe79adedda645d7068e58b56dbb59e21da60b7ff358aaebbee2b6d33382fcf2a25adf7b7699cd645fbe6e4391dab3380e25d723b5714d693)
(pk 6 11 0x5f8d81c7a45a295c64bf5d6eb99c648bf7c5d6c59920d8bbfad8932b43473bcc16b868b2b975814472c59263779d6deffb)))
(br 72
(br 185
(pk 3 5 0x75c68521d65beed)
(br 141
(pk 2 2 0x7bb3)
(br 210
(pk 5 10 0x7498b2bfb0f5455ce3a4fa70389fdf395ba3d5e7111d23be36d3915c47c47af35b3)
(pk 7 16 0xabdec5fb03978528f78f89374f43e3dc5b567162c4e5e1138bfde719cd9f356e3bce7f84c5139f6ef79766824b9f56f315927346ed981456d9b2ac7c48dcd34e6ac276db4c65124c7a6ad0efa80c6e0dcdb2699af6df6cfbc2bb7c7a5e643b1bf68272ebcdae9ba5f20cbe7dfbdca2b248a2ab28fcd6cc7a23d709fdb660bdb))))
(br 115
(pk 7 16 0x21c3757e0742fab8362c70d0f07d71c35eed038ffd38588ad31e876bf0edab4b473b761ccac5f162e221f6ea28766d95a7f87abce030b498db9949d2d2dc3b3e5707655118fc562d6199101cd288ee1ceba2975daad3aef3eb606ea23b36cccd66f35b3)
(br 185
(pk 4 11 0x1b6330d1b88c378a49b1615da43acb56df)
(br 166
(pk 5 10 0x271f37c671b799dc1edf9bbdef355636c340e7c3ec8b74db1d9bcd8305)
(br 195
(pk 4 5 0xd9f5ebbdf3564e76df)
(br 190
(pk 7 16 0x1b1845fae1b1469e2c018dd144e1b1ebbc54558362de621cbccfae9e65d3e0dc50a8c3836e9b82abf7f8f8f71bf16989c458f5ab79f0c07c586dd15c71b2df167ceb9b6c58edec6f8eded39b8d20c6dc479f89b4be36f757e1f1bbced136f17ae1f7162cebb56c5c51acb35b3)
(br 170
(br 96
(pk 6 10 0x75cd33b6600cfab7ddb75841b4c559ad98883f34df34d261dac86978bc4e4599434bc5afab6cff37)
(pk 7 18 0x2b43a171b685dab1a1b9720ef8c86973bb1cedf0544b46d42e3f0c68dba1c22ca5f24e69bfc4b22f7716b76893d743d34dc5947f922b534cda573ee5470dda45dee112a868552f9be6d6de6b6637c9367bf0d635bb5abbf356ae1b35b3f38c897dca5779cf39b61a6c647ce931e97e39cae5f34c346fdf34f9422b711b90e4edf05dd))
(pk 7 13 0x1b356764fec0ee25e0d8f71627798cfae9944e5e8b7b88b8b3ebab13fa67f974f8071d6e9799f419b64589d738f5ba45974dc1f74e3dc5a0c71c562a0c7cbbde375abe1885dfe5d17fca6bbffe478cd)))))))))
(br 192
(br 202
(br 190
(pk 6 14 0x377b19013fcec00c6bb46ef67b3be31da7fdce3d711f0dcdf4522b1013fdec77c63ec58ff37ded397b97ded8b1fd58d1fe311d9fe089ec38769dda486b7bc59b16d735b3)
(pk 7 13 0x1dbded58c3bc171b8f588fe6779bb4675ee6b4feed22fbfd9c4031e8dec8c581f3aefcbc2c1776ecc1f1ce6fbd86e0b7212bc5e1bab42d85105a3acbcadd5973890d1ebcf0e778f9ec032f56daf53737fc3d372adb5ddb7b8ff5ee1675b1d97bf78f8be16ae73575995bf52ecd))
(br 98
(br 163
(br 106
(pk 2 3 0x33457b)
(pk 7 18 0x21c142d317fba46180e877dcf67f8f50b5f59da11ffe2ef9885b7b879c18ebad9febdc0374bff974439781d8801bfdab1977c75b31c2c7169bb4bd7b8cced19eb234fd845adba5ad7ff7dc5ef634167407768e9e8e2278a6d6b5ffd8b1a6f6070d7ff00ce8d6b8c2c69bebda3164ed305bb4919af8bc0ee3450d62c9dec1a75ffc16ed068cd7c7a2f233fd9434c7447ffc0e33bf))
(pk 4 8 0x590a5e25da6782e0b))
(br 90
(br 175
(pk 7 18 0xfa926a11b85a0b50eee7ff56c6e0c561ab62d059ce7d40bbdef8dc64ac02bf8749bcfd82ebeed5bd8a10147ff9f58aa62b3c2d5e05b7bafc6216af231aeb617cb42339c56b56230deb643b5acf4589633dd6cd609ec2b182c66b8e71bb565fda4380c2b6f7d2d65438eb33b4408dcfad67bd8ce2a2d66b6846b49f4cd05)
(pk 7 13 0xd68d312531585676efcf7c688ddd899c258c5ada4553726b7db7cd656c2d1b8a897a84ab19b9bdc43877cddec7385a2b67f9f7e26d0c31df988c37207cfa4ba1750e16bddeed6cd0dc037b3d9d837f6fac1b0b5ad25a1698bfc76f61d9adda7f9335b30b))
(pk 7 14 0x2f62671dba40f5efb10f445bdf62fa9d1a068ebb92be41b1682e75a658c342ec48ec7aacab62377bf0dd5b06e5d8d19f65f81dd25f97c6eed1beed118d6fff19e2b446fbab6b3dee68282376bd8711ea2b17deff2f776923a173415acd3))))
(br 190
(br 152
(pk 0 0 0x0)
(br 163
(br 202
(br 115
(pk 6 18 0xc89ac6d9b59156cbe6be3453fc4997fcba0334d78dceb9fe9dda3fddaadbced58dfcf0031b8ab711e876db0ede7a2eed37c6ff9cbddae1c3b67)
(pk 7 16 0x717f8db8a453fc8b80c62cdadb37c7be4fde3e37146e9b6e2212cf1866b9be4a2c8f9da61ffc5910ff16bcf33830dbe6e8b0ff7d6f3d7beac8ab1b80c76c59e7bae5e3ae6c6e5ebdc8e3d62deeff8ec457fbced78716e8a363ec58eded38d228e77b22bfde76b))
(br 90
(br 104
(pk 6 16 0x1173fce237870eceb8eb373fc938e7f9f55ce5e3b35decffef02d175a2e91df135508d8d0f3e1dedabef1865ee93a71451d0e892a86191737ed06c931d2dcef08b2f115413a4ff67)
(br 115
(pk 6 14 0x37da26b96ead0dfbfef3cebb5e1c6db58fbbea1ad8b7ddf500cdfad9d2d77bef3cec59e117f9f579cb3de7a1cffed0ecff67)
(br 105
(pk 6 16 0x6462bcc6dc58b0202faadc6d91721cdf799ae45dee0181006d7d700333b17ffc5a4df0215162db7de4598bfc0ebb9dc5bebe5f8115684058b3fcdbe9287d859e3fefa84738c5ae877b3b)
(pk 7 14 0x3b40876b9cca3ac03331cd1328eb00fff9bfc4eef9f7716acec31ac0bb0fff8eb6d998e6e74af86e5ced5d6605a032cfbdc7697b577fd7beba1a9b70d2ca550facdb7b258d7b8f5871b86e61b5656c3acdb56dec5a37f3cad339d))))
(br 85
(pk 7 16 0x3fdf53593ee97c34dfe6b07aee2c5b220f4be488afae698b7270f61cffe27c0df89f12636a16e8dc9c7f9adef8dc1eb81db71bab502e3d762d911f1a375b493748acdf3fcb708b16487c07358dddb0e3fc6b12ac34c6bbb1d6076dd91356116fc5)
(br 98
(pk 7 16 0x1b60bad74dbcc6d9ce073bddaff69a2ac6d1b8f3af76adc073d644904b69515f96e74be5979c0e24564ce0771e1c2212699ad1255934bcfda1dbb517c5848adc4d2ff2762cbe0836249fa4ef277f80e7a43978bdc775db67634ed62d0e2b089261b0d03979262b7dcf7c48dc0eed08b16498ac8ff5045da2b24c1b8b7fc5)
(br 210
(pk 0 0 0x0)
(br 186
(pk 6 15 0x7141a297c6fd762c0d50bf5d7ef6080342eeef8c4030c71ebfdec6f065f07bc77b3b3163b8a0ed73a2938f58b7beff7cb71a07fb6180c3b3ff17c4c5ac33167a3a75cdc9)
(pk 7 11 0xeb3ff1204cb588dc69956655fff3619bf7e22ef3b566da5afaee97c18a45e6590b50e34b2169af7eff044588a243bcfde45df8ff243735a0dfcc783556ffc2777845a7ab1fe6d9171d7f51defb9fed5beaf7c6c5)))))))
(br 210
(pk 5 12 0x12bcfe458dd65c58b02f662c09d80316605af3d781f5ad59d)
(pk 7 16 0xe26d3bcb2b0c6e1d32458c7ea34de700c8beac3b7ff14569b1bbdab0d30d623b22fe63823ff0d23fbea2e8ecddc4f38dcbb5e6da439adc5830c916b56e2f598a0b7567401695b2faf6bd6a1dab3a3b0ebae0df83a1cedd79d157b124f3356b2477b2a7f1259f7c7700de7509b48c3b2f674877b0276378c5ef60dc03598a4535be71a79dddfe27f8f469810dcc43629fe76b9))))
(br 175
(br 169
(pk 0 0 0x0)
(br 163
(br 203
(pk 7 14 0xdb1861ea23338c337a8851e333fb0382dad9be3cf7b67028b5662adf480e232842d119acdea6e4bfe656ae85bede7c38ce87749d2619ffc72c59885a8737ad91d2ce6256bd8f77fcc4ad338d9bf0ef3dd7779d2f6eba1cb2c56a0bee3cfad85637be3d4ced7)
(br 199
(pk 6 15 0x76b0d3adbb5644608d2662b2bc07f667f39c639d8b313ae6e438dd26f3fa43a78cdb2fa85ab2b578dde78e77b33bb7df)
(br 201
(pk 4 6 0x21eb63d9f5f6b599dd7)
(br 207
(pk 6 11 0xbc49994b7e52ebcf08cf39ddfe96524daba0b0ddea33e90b44611b5af7a1870ae7d6df75dda6b37)
(br 211
(pk 5 9 0x768ceb209da8b35f487a9ad66b622cd65eece49bcf3cfadbd9a7e7)
(br 103
(pk 6 11 0x5e071781c6e35da4599fa4ed1bbae1bf4b58dd11916ed2ebcf310e302459b6bc73976b7e77b)
(br 209
(pk 5 11 0x470e125f5b2f848d6cc48b0d6c3fad0beb661f1bbc03d6c46470bbd27cce37)
(pk 7 18 0xbff5b0d3372bfe3acfacdff5b0e5df1b66289b6e51785a39eff9882cae7bffc66daf1ceb3eb63ce37d679f581d7bd6d6a6dc38c50e4989312ef3e0c3bfe6d99f8cf3c53ac41ab37ffe317b9f5d6cdb3919d2662fb9746d9d26d81cc50a30e0eb9ad5e07cee90ef8bcdb4b19be332e8df877bade4408e1c2d187ddf4737608dcbe7169f77b08ddb0e7a875cd6ed24fa4ce5d7b37))))))))
(br 74
(pk 5 9 0x1f57b2fec8d6b5619bac73ae745877a92c6faf195f89ab1b92f7d607edb69)
(br 90
(pk 7 12 0xeed5978eb5bd58b3b66186f5438ce7743d6c775cee25fdbf384611bb8c33b465effb2b1ad7be657eb4b5739f51bbdf6eacf687dfa41bf05f5ce7decbda2c6eae7b269f695b74e88ae24ca9856ba78806749d24630cbe8b0232ed1b8ceed1b8e7f655)
(pk 7 14 0x7204062eb567ad7b5971f388c8308bf6b3e78a3d6d92f1f75d637711ddefb17b1a5932243bd4e4dc8ef532893729119af87dc98ec58dfddf9f50b71ce8b5962ceb96e080c5bf05a7715bdf325f838ef55f135b57)))))
(br 195
(br 152
(pk 6 11 0x2d292adddf36bcec8917622b42d1dcdc97f9c29acb2e2c58930ddc46b16663ea59f7e1a7f03ba4299e0b89)
(br 202
(pk 6 13 0xad85a2ac7ddf269016a4cff0e1a24cfeced30c5d880667154345a188edc4eb2cf11fd4230d87770fa8d1bb8864941762675e3cc16c176364644618f5ddf63e7)
(pk 7 14 0xdaeb1cc51a3d7145c461c4bd14911774ab77e19555647af7c6b10dc2df6ae04ac85aeb86eb2f7c6b17b45c19cfefaab9348bbd713d3c60f5c4d31a70e028977c5d121d70e75c16f98e59e7ad3ff01a2e698ca2fad881fce3bbb0c8b0b945b1bb0d05ceb34d0a2c4d59d8c50a23d5781dbda2fab5911c381c6791)))
(br 185
(br 152
(pk 6 12 0xd6a2bce35bc47f7be471ac88dd8b0392d394fec88d12773226e62d7ee224f998c5135c06e2370dc2fc55c86ec59f117c634fa8eb1b877372db455c88c0f7ee90a67)
(pk 7 15 0x164463df1b14fe356019788ccb88f45dbdf56d5c871618a897bead9dcfeaf911e78717967917f503ae1df545cb37e2b078c3dcf3916b3c4773ebef8d1b8f5723bac8bcb95f2c85a73ba5ab32269868f5ab873b))
(br 170
(br 96
(br 176
(pk 5 9 0x6c9c48451630936f946db56ed018b93ff0ffd49d5da2e6b)
(br 186
(pk 6 13 0x4982bff988ed0ef3073893d5ddf7be65089e749829540efbbbe0af3f1988d1ffbea651ae5536511a019bcd)
(br 204
(pk 7 18 0x33967f61bb49a0a03194480af64e2cf7b311b7dc2d9ad36cc68affcd6ccc48c05118f59a4b4bcffc5a6cd1655116d7448c9880eb611802f19b56a5d7b6edaeafeb68708d1cdd921a01cd6b9cf)
(br 182
(pk 5 9 0xe36ac9305a5c9161124fea626b8b97d4adb72626715a43fd5171b9339d6df)
(pk 7 14 0x1b86fecee5e1c988d31a60fd46e1deb9f97b0c5699e1bbb1ad36a67888ec3d44bddae8b04a2e5ada3cd0673b1b67211734cebfe326bd9263936fded30726ddee69dd64aa0cebfe313f7b4d64024f34ce22eb65e6e439b6037dc6d8fac5d36df7622f7168f73565ef979b8f734bc2d19fa8d6f84715ae500fea3400dde00ddef63422d7be44031255fa97b9721a8eed9a73d17)))))
(br 72
(br 81
(pk 5 11 0x72934bea2f917728136c9a66b663e6eb66da02053eff)
(br 68
(pk 6 12 0x571513fcd31ae8703e715d98effee5e32f9c6d593a1cd6856ef27e27d4aa698dd9415263ae7710db2ab86e4551babbcf8c0cabb95ad26971f78551934de722ee20b7db3)
(br 42
(pk 5 7 0x6856b3cfb9dada6cf949ae55d7c45e77ae5d2ff)
(br 55
(pk 7 13 0x17bce1195b591e88d5c9a4db0e069549306d0bdf15f8e38cadc1f112f32a22ef7cfa9fe5c8bffe72e477f8c6fda1e90eed2af7c79cb9e23d1a37ef9ad986e4da7f865134c6fdee90badb02bbcb95a8efcd3e1efa846f8c54562a8f4b9c9cca2ab8b7d5c6696fa6ac99464b9c7a36f3272b935946f287a69bfc1)
(pk 7 14 0x2b35ce716fb5d24de6dd126b9c79cb93ffb5b3e3f18a15ce6dd551eb766b29738dc155c9176fb67de1c5559acad9a73ccc85e4e23748f66b66f634e23157779ff8aef338fc58b9b7151968877d78927de2b1381dd1a61a06866b66963)))))
(br 90
(br 176
(pk 6 11 0x1795a21aed145cdb3d40b5226c63bdda6b45c7afff0dcc395ab3caaec0672b4c6b4dca849359e9)
(br 80
(pk 7 14 0x8bf115b666f86381db5a1f585bc573e45226c659019e6e3d2d9b5845c344ba7cc3df72c62aa44b91d61b34dfe23fca0172447db36d0fb85a620b776911d62a82d239adc53fe3448758638061a15f2c62473b8f48bdcaa1ae2df57)
(br 188
(pk 7 14 0x2fc0a85f75bd5adf53df0b36b86d7efba5a698d73ee7b92abcc2fe2db8b2bc8b1a117bf79bdf154626d8638d24e84f338922bcf8553285a4afbb0ca7b9e2220895dbbbf1267c1e5039dab5736ded5a6e423059a4405d5e1c338eb571db8934fd42b8dc46b26d86cd2e8bf089ad9a21045945524cfef371e503578c8aadadf)
(br 66
(br 68
(pk 5 11 0x2fcb970cd37981695e69a66d79b67e72fc6be192625b345c5cf7e64ab2a205b324cdaf31255)
(br 81
(pk 6 14 0x1c768fbe2a91636cdf79dc722efc2ed086bbf022aa4dae87dc5944cd0dc461b995a245a8409273428371766d9)
(br 169
(pk 6 13 0x35c77c341163beffd72018232b566b61691cd6bfe3649f9c6b24de63ee26d8100d171c4bc32f6e639d6dd8dc47b3)
(pk 7 16 0x369e759bf15c62eeb2651df3ce1fc9362b23b870aa45dc447f5dd9739263ce6b0188c68b9f89be2a90e231a3ce1a6f88d23efeec75a843deadd8eb0105be724db6233e1b66f92233dbb16685d5c871ae6be4ab08cd6423ac36cd64248ad5ec77d1701a36fbf14b5423e49aa25ce96bb42ccb0cfbb5bbc5ce49bee968236e17bf1deedf3b6cd))))
(br 76
(pk 4 8 0x6e326d97bccaeb97ff)
(br 106
(pk 7 19 0x2b6372e4a119e155421a6b4917239ac759b6372e5166b4abb1d65c9abee12d48ae745cb91d7f57b00671f38dfb41f7e2370ef8aa911ce85d5d826c6dd0462cdf70b43adbb06fd462fba2ecc73ea6721cad5f99df721cce8abe23b1225cb88b971fa8d05a11fd48b9545c9b66edf)
(pk 7 15 0x1ecad76c390e8bac88d5103ff7b9e2dd42e35cffd0bfff6d8f71d60875959ed6b31c87769ff9b6dff39727688dec2300cdc823e29110eb3d98e244d8defffb585ff5358ad23fff37db68b81ee2e82a1178aab2233631d8dd98effed62f1be6e4a868226c17b619bfc51710e8b8ddad28b545f79a388ddac9a445cd31d623ffe5c85)))))))
(br 102
(br 176
(pk 5 9 0x45b66287045a2a13d592fc6da2ad72d30738d57622ee5bf3280c93)
(br 106
(pk 6 13 0xca0dc7b0e1b9dfeb7e0d1eb8af87defd0617c6f102b15477f8685f220aa623be85c0620efc418f45535f7677151df370dccbde39d5dcd)
(br 188
(pk 6 10 0x5f8aa4e2e97c7b86d7397e5f8a8d830157ec8b580b934af837dd8446dcdfe2ca35a455799349c59794fcd)
(pk 7 18 0x2e71b2c30899116983096300dee7be6835ed558d7e537ce79d86bdc3639ad66d9cf59e3acb20a3acdf5a80d170371b922c2dbf6d849844c4128b2b8edbb6c6897d9538656d934fbe06df560d41dbd5b7c4aaaec71d2d189bb6efe6f2ae417e3d37201b6c9a56669be16934bfe1a47193fb669a61cd717b9fca32200d9434db21c59e037b1575735ac358073465b3ed16794d6cfe7))))
(br 104
(pk 4 8 0x3bdb67145d91118aebacdafa9b632df05)
(br 98
(pk 7 14 0x8b8939792637118c42d118dab3cfb8dbfa9220924795ec34aebf3fd3802e36efcbad1154499427aca220f5223ad7c56c6c7a7f88891bf69e736cae5f3290e032690d34c6e1bbb4226d9ef7cd)
(br 80
(pk 5 8 0xd6e548b666f88700db1b666fdf80d488eb0c7e93eae956c6e0dce45b0d72e2df57)
(br 100
(pk 6 12 0x2a2ce5ef394df6cd6559b766511191b6116a159e389c6e7dd95de3fd65b79a05c3b590c736942ef34c7a379ad9f68112bcd0f5c5161ce247ad9f69b31167715b61923de3255)
(pk 7 12 0xdb4cf1ee488ba678f777b2bce1b7655af28bdab25ac4459dea6e366831e5f3b7c188d45c3d0892662db7f8347a25ab35a55d9ba1709158f4916bac436d0a5a3731e515016b1231d8f44897234aec909298adb41b68b76939bb56cadf57)))))))))
(br 186
(pk 0 0 0x0)
(br 163
(br 202
(br 204
(pk 5 9 0xdb7688c1f11bdfad029b6364a26fd6c50d6c7abb5ae79eed87)
(br 199
(pk 4 11 0x4388de7b8cad2f21c4645deeff1ffd6dda3b)
(pk 7 17 0x2ffb163b6e8f8d8223769163fc759b6f63fc759b6f7de3fab05f4e3d967f61f7afc27946e297e5eef0b78e45d6c25a3714c33d95b06ff9b80a2bb58b22c36bfebdcbdd7fd77eb6372f8db88d7baff987c6118f84661bea1f719167fe59f5bc88ff76b2236cff0c3f5b5b7ff4711ded7b8b9d39c66dba39cc89be372f9314aa88c7a3ffbfd1c684d2c88f4bf7fcd8de7bb4f51b68b87)))
(br 74
(pk 3 4 0x21c35ad0fac2dad9f)
(br 98
(pk 7 19 0xc32e890c31d6c585b91316217d60ba48684868e7f5a621ef98a44dcce62c661ce3fe6267360e2f71b6b4fae1c199cbcc6779f2a73ce7fe6227bdcd690d455b8a0dba3944db79e44face2be79989ce084f7fd7ba2ace3bcefadafd27f97b8ba4385a2ef9cffed7ff)
(pk 7 12 0x43bea372f71b844c30e75eeff7b1e68a61a1fb48c798d509156be6639ca6d377c6d1867fed6b1791316fafa47d66f8df338299135a568b516322e5ad80605569ae6723827179ba4b9de7421688b645961ddbe7))))
(pk 6 9 0x7b0e2ee7608d69fe151540b2224c35e6773b5cf18fe458f65f15a21a673bef0aaadb223db22530b5f5e363e7))))))))))))))))))))
(vacT 174))))
(vacT 142)))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

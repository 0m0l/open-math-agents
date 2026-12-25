import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3.R1.H3.R1.H2`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2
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

private def cellTable : Nat := 0x10006a8004dc003a0cbb2d000e632aca400350c9b25000b88007e4002f4c7b1c6418d322c619862e00079000bb8001c18861cc4b0d0008c80024c00214c1b046118130ac018a5fe0011b000732fabe4001d2001a70003a2f2bc4001ca001e7000162eaba400374b9ae45d9712eeb84000aa001d45b96d2deb640032a001b45a9692d6b417a59cbdacc5f9658002dc002ea00191000c72c2b0400118afabc5895d2c6ae40018a000e0569592b6ac40021e001425595580051c0012ca9aa5000e4800074000ae000145394d8000dc00430a5a945314929ea440041200210519458001694450ca3a8454141800449404fca8a7c5513d800574001e89da744f1392ae9c1644de001a10003026a9a40012099a650005c80028c0013497a5c4c12d26296400266001c5000e180011c0000893a4c4a1252529212a48e0016a489218002bc003088fa3c4811d2568e4001e60011f000248006311845c8ca2c469158006fc0029489a25000cb8001411043c88a1d000af8007010c42c86a15000b42128411441c8da0d000c48006bc0004e0000b0001d202804003f60022c3f8fd1fe7e1023ee000663e8f9800830f83dc819ed0002f1ea7a40022c799e4410f18003a8f03be000bf000bc8006b0ec3ac769d50004080059c00042001b7000ed800138e438e00001000121c2700e237e00213000f11ba6e0de36c729b4398d98007f0d835e0004c358d51ce6a0e834c749a43b8d18004fc002fc6799d0006519a664000de001d300014192640ca31e0007e318c5800190c430e0008f000f0800760c02fc6097c308bd8002c8bc2ec65974340b920a5c1362de00173000a916a5a400276000942c8b116658400416000322b8ad80077c00044559542b0a980007c003345394c2a0a58008040045051944290a18007fc003ac4f93d000d113a4e0a026e001cb0005a1324c09a25e0008a258958006ac000e600215000528008809023c4891c2488d8000640039c45914230891264440029c4390c250858003188420c579050006c8002ec000da000581f87d0fe3e40019a000981e8790f63c0801dc408ed0007f8005bc00330398e41d07180034c00338378dc1c06d8003ec0030e00063000760d234400080338cc1a86580064c0036600044188610c63006417c358bd000b00ba2e06c16c3a8b5000888003d85815e00158158558004740010e0003d000068008105013c2889d000f809a2605212e0007b000180922404a11e0018a118450a6224000d2000dc10841800308400fc2187c1503d8003e4001560007c0e8390761c4000a6001620d8358001ac000ec19865000ee0621840038e001ec0b82d05e164000b8158540d0298002202809c1b84d000fa80020c0007e00008088218000a82007c1183c0901d8006901c06e001bc068198002f01805e0009f000f480067c001620001b000080220801203c0981c0500d8006080c02c0a815000538002100801c0480c0580504a0203c00c2c8042d801

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, true)] (rootF 4) :=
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
(vacF 84)
(brp 78
(up (br 80
(br 86
(br 142
(pk 3 5 0x13e4fb32f074f)
(br 72
(pk 5 13 0x46ff092c79d570738b32a524db8774031d6fc6952ab925e6e3acb1e2e54ae3bc6d4d)
(pk 7 16 0x1ad94941096649bf991932c5630ccbbe7d838d86a920539aebfe49172232e21995a7dbe7daace35e74ab4a099dce671a328d491dc0e5649ef9f68d24a31ddbd9aa527924efc3ece7468d61a9b88751ae2c854dc44b61c9339b8b8cbcdc45cd456124cd191fa7b8ef43c5c6ec783bfcbcfeae98f4f09f159fff534c41ca9454a2a50adc72727a7cc6c78b9dd)))
(br 88
(pk 7 14 0x24d98571a3d694f8472ba07bb24bf8fe15cae86c238e1586ca96ed271a87ac79a9ac29ce41b4a4d99bd1da45c2e2b3a120bf1a3602fbc9d6a5668e938d2a546ffbe6f9dd10b4dfcc31d1e89363c774330c5fc7a4995d8eb1e54cf)
(br 90
(br 72
(pk 5 9 0x2f798c7f95e3952ac7963f4c6f5db3032ec0f5bf9d)
(br 48
(pk 6 13 0x1ac8596918a3ac7833757f5da1f1f8d8aa3152bfb8998928f11bf8d8f74c675cae4fc70758f37838d831073cc7f1da59b7c4fd3eff1ff19d)
(br 114
(pk 4 9 0x931fd6e2b5d952a7ef85cf4e327b331)
(br 92
(pk 4 9 0x7a28a785a0dd484c71769df2a5)
(br 60
(pk 6 13 0x37fc747aae2dd646f2febcfeae6775091c99dbdce0fc72e0e38d3f1cc4a94ffa44f9518952b483910569eb718952b4b3)
(pk 7 19 0x6173baff653c62555c1c6950a7e0f2b2a5278e4a952a7c5c1c2a3d072a5574f8b952026222a49e620eaece3889bdf96dbd90713fffa41510dff0fe55c66670d9145a53b1707063994d18cf1e99e389ee228bcdd12a3d3863fa5636bc2f333a9a3d2e87abb48aed))))))
(br 92
(br 124
(pk 0 0 0x0)
(br 89
(pk 7 17 0x362b08cab39d62f1f19c369e174f3a0e610c272dda5e2e8fb86e131cb4378d210a2014f0b8a20917b536cd398e427a171dccc5dbd199d3e3a3486c791ab1eaa5e61b9084ad7b)
(pk 7 16 0xdd58f4f17e9963c5de4422eb7baa3563c5c1f5cce9ac8e9e234cdba7c7cdd0dc8518b84886b82f1cf31a0bc7ee42217b093a47b5983d2c79d4fee54a8d0921054b1d63c867a35bc6c2d288ba755d1a54ab1ede43c658f5746952849ba42cc7c30932d4aa3c213a13ddc71d5df6a7)))
(br 94
(pk 7 13 0x696f7953ab8b557661966cd4fabfee4e8cf6327641ff8bcedcc1b646cc6553a9a667dcf4f9d0a9473397f641c660e9fa987f2ac911bd52bfb59860e225486fb76654af29f7b1accc2b958fed6548aa6fb8d13f248ee34f8a961bf8fe8d2a5648be9f1b7b046368dc95895293cce4e7b717dd8f)
(br 98
(pk 6 11 0x6f995a58b7f183a3db47b49fe249eedc6f8bc72faa64f8392407ff6a354e32171c851f37ad94fff94e2b24f179)
(br 118
(pk 5 13 0x75469db78b85c625e0ff74f11198f44ac5c62f0cc1f58f471a9fa649)
(br 114
(br 194
(pk 6 15 0x1d39b1032c74b8766ebb6bdceea0ccaa71db3ea6c0d6d65b9f891ce5d433758fc927fd19b353701daf3de7f249fdbc92c9f3256feb67f3ecbe8c3d75249c364cf)
(br 102
(pk 4 8 0x17a99e453b8d3f6e6199b249)
(br 188
(pk 4 7 0x64ac437170025dbf460bb31ea79d)
(br 186
(pk 5 9 0x278e8b1774f8ec302649278bcee693d3e33b2491915a3)
(pk 7 19 0x426677f79b8b7c029e7f17009ef370cb1b7b35e53c1f0cdcb44b1cc1f0165189ac917c3a667b7bc9ed245a64df32c7fc1f24a79683e49654fee1d3d9259bf933b78f29f5f33f38de629b648be2ee4193dfc6f07d951fee81668fdb8fb83e8f924198b254e33b78b804618b8c67cef68ca3eca3a7d86f3d9c7)))))
(br 124
(pk 5 10 0x1c9f8c60e6bfc92393d996b7c25b1e995a69f8bb9ce49df7fe28f7fee022b)
(br 110
(br 48
(pk 3 6 0x199921bcf0746c7)
(br 186
(pk 5 12 0x1479a849ec4dbba366bcd93998cceb2de33188a94aecf0f72b118d)
(br 198
(pk 6 16 0x6e122e231a6ebf8f47bf958f85ca1ef22697e6a7b7f0cd1afedd229e798969e1ba1e7bb4b4f6385f7f1b1784a76b5bc5d3c9fd492b5adfdc8e9fe63748d97f9d)
(pk 7 21 0xfe1fde4cca83f1e58dac4107eb547e2f0f7c26fccf2b02967dc1f6b3a95efe332a679dc1d641d1a9e02121b9dd1a129b8fed037d6cd097f055fd9cfe3ac606ee4bc5c756d182e2202fe3d2d3bdcb6d47a1e1bf9350371ccdd46589d44dd1e808be03f2de6f33cd3bff1fc360f9a8e6b4ea7f986719bf8cceb3424d595a4d3dfa7e4875fc45bd6bdc7))))
(br 75
(br 97
(pk 5 10 0x67009d9061dbb9fcedbac6eb52ad1354d66b335af)
(br 91
(pk 6 15 0x3ad4a1b718f40c441cd66aea3ee8b4c3b9e01237f1a5780e8fbdfc719c4f591d9d3cfe2b3fa7a3ec89ebce5a23983358638ee31a98ba8760ec5676d)
(pk 7 18 0xc8da6878d38dba99d20fbadce46ca0c75d5a62b03b076bccee71cc8cd60eb51b64674185e3991b9c1b7cd9cb4e38a5a26df5ba7e8e3a0ef459d63991b4c39cdc6aa9fe39c8dca9ffcd7d5a6cd8fba9)))
(br 117
(pk 7 20 0x43c620a99c293ae6df9e01070633c1c8c4d6f8ff7468efc95a7bb6b983a3e2e4f73b8defd6b4b322d57333a7c4dbc2af20173a06359a2fd30b9dd734f757397a30609cbda6dd204bdce468d7569bc9ba24de353d8245d271a5e0e74a59ba13b8c3a4ff96689b7)
(br 89
(br 116
(pk 5 10 0xe976987a498ca363a3b073475ecbaba3dfe46d8ec7dded)
(br 72
(pk 5 11 0x6f772f14b396b1b1aa399ed1bed0d8be0ed7e6b779)
(br 198
(pk 7 18 0x1268f8b8f50fb7fa76ee07a9f6528f69595dd0f6963b7faf3389bffce2f0f83604bffabc91a5ec97506836a343ffe1bcd91a0cb9b55daee5eea243526d1b6911363a70d1f77b4bd1eb1697bab8ca85117c6c7ad372b7)
(br 194
(pk 7 18 0x2e1d44d4b175bb4353e8d2edda3b1d7ba93b14783eb1b4b5631a759270cbc3b19ea071e3d06dda8d0fff86e23361d0d51c3b3fcdaaed752f53449ceb239fca5e54f8b9cdaebbc2a7f5b8bb29cb7b9e3f71fde769fcbb9ce45f5b97a3)
(br 159
(pk 6 10 0x11edd6d3176681731b4b5a6ffc75e723583a7ffba870f583eeb1f17d891fb91cb9d)
(pk 7 19 0xff3f32a684d9a57dbfc5a5146d9d07b6e9a761b9adf0da63984ef25e24010c7fbcb2f70c622bd1a5d9a2a0ffe7391e6ffade5ce5e2e8c653e4673bc2d5367502f32aba0f66c3bfe01146dd635a6d62d369359d73ff23795e01dff77008c4e1ebb4443867b5cfee384db5b22211078d4fffb7))))))
(pk 7 13 0x19073fac4fe09d62315cc2ad1ee0dd0f18ac5183dacd16ff8d0bac5fcb51aeaf3a612731ad784feb9a9a46d8762ea6d881f814f3a7207ae7f81cb9ba2812398801d6fe1d9ac1d1c5cbc3b5ccedbdd9a657766a342ad2b11eb909c1f79d3e3))))))))))))))
(br 118
(br 86
(pk 6 17 0x2f7388a7ebb0e7b7186de69e13ce952c8bd544941c9c01df1197bcca937d91a9ec32b57eb08ac368f953bd1be2fb7a34a0a9dc629c539ed971f9b1e49)
(br 90
(pk 7 14 0x173201d6f21bccaeed2aea7850dd59d1366074f86d6e37b29f498f6be9e5fd5220157db33d3e79bb073a6f37c758f09e3b7dbcdda353813ba8bcf5d83f18b72fc5d988a7963d3c451d1aec33e40be1d76cc2fcabb6e4fc71ea79d17763c4455828e3d13be3360b7dc6113d2dcf2cbce04ded69f1d826c08763d3a12bb7b)
(br 116
(pk 6 14 0x3fa62a52b75305bc74b8757e0db21717e2f93f19a62a48b7cdf17bb7385ef27554920491b157d9d5590d938465e757e1d79df03b5fcea7)
(br 194
(pk 7 13 0x8e35d55a36b17d2b4fc46d62fee6ab641531a49156b1f2b466a4a09085f01d2642cad395b34abb1b53b702fefd4ca59954c5604a6a32fda5649486116b3d9a9af7c5e395046453f543a92941227765e072e6526eab177e95355a31ad8ff3)
(br 110
(pk 6 13 0xbf70919c1c6a122e7bc149a50594127d827d30cbb63523dcf6941aa0a44726cacdbf343ccac5f7b174ec8ccbb9d)
(br 75
(pk 6 11 0x30c5493318d163ceaf3a84866cbbe4295c6ef05654edc933111d634d991ab1e852835489a862c7aad8d1305f79b0ea75f4aba27e226a9357c1f326f9957d541f5dd8f7998a3)
(br 68
(pk 5 12 0x2864263544d181d8a9233ecc8f5bc657e846b542a484466e83b8c853f2a0118a4cc38d)
(br 82
(pk 5 13 0x11faec0eec2cdd6a63503ecefaecc51a0e49908d4c9bebb17b1e2b)
(pk 7 17 0xa9909533254022a69f0e66dc4afcb245f021bd91b74de743375b9a88ccecdfcc84bfbb550e2a93178e5d992f31515d8acbb6fec78caec23bbb70788dddc261bb2bafd8536693edfd8f4fc1d271a620f4385619aef1a3d3509f9ac6b790ac781f6f765daaf9963d90291d66328fbd3f8d21811719d3e3)))))))))
(br 82
(br 102
(br 114
(pk 5 13 0x15332124ed849a3dc5f8b24cbcbec24bf6cdcc86edc4915ec9b23793506e65fdf)
(br 94
(pk 5 7 0x1582b771402f22311cecde9db2b39c5680bcb3)
(br 136
(pk 4 6 0x5a14d6b7cdfb766e7)
(br 64
(pk 6 12 0x9b55804026025bdf78013ef7ceb69ba228c0b68f0d6ee2233b08a6c6681a4a2985924532896490115b4b38e22932b3165f)
(pk 7 15 0x378c915adea649186b492c96405df4a0add1b84c926a0a2f910afbe7368be0fb2aad36277dcb7334f8358b35a65a24270cd68ad6f1f335a61337bccfc4012d71110b0cede45c42a5c4130117ca847d2827120fe82e46d661733bbe508d37dc92beb9147098be2b0b1b6907d160cdd571536f3f)))))
(br 114
(br 62
(pk 5 11 0x13c1576e7495fb3277eccc2aa73f7c794fc7e879a8354fdda4df6e31f62f8a94f49)
(br 204
(pk 7 14 0xf0c5379c7e0aca49e6b7713c8b9188ce1bcd7dc41e03405e52821b9d4b34c3e625b8a48e293a5158929f170370649682a1a7de68cc2367086fc4b490936addbee223095af225868ac370f)
(br 72
(pk 5 7 0x6f1b2489157bc642f8ad24e9e508923215ef77d3)
(br 110
(pk 5 11 0xcce18e81a3aedbecc93ce58baa58532196269e42848dc4bb4fb0569896cdf37522b)
(br 48
(pk 5 11 0x4fdda1e2e38b6a42fa558c7e388ba0b24461a05897cc0d1730859f1b)
(br 60
(pk 7 13 0x193b1f739cb5e4cf75d89004d056fdd938e197804be7433b2c9c5f4617d3e06b8854f8be0366aa61596794b2db2e82e108d9acb3c2a56e82644947729451f85c33be957a47530bd1b7e49925e8359353682e3622b1b)
(pk 7 13 0x1e3a2e14c8da90fce5be158b4a059ee244a2e99b2e820a0df329a7c43dc2a6aec52b8b2713f24cd945b71fbceec5ea632c010533e4373b6c46dbb9849be6231dd1b99437295346583c06837ee2b253c7d32b154d189b46efa08d8aed)))))))
(br 90
(br 99
(pk 4 8 0x176156933534390bc8b)
(br 95
(pk 4 7 0x1bc2f2d67e2d08353ebb)
(br 186
(pk 6 13 0x3745937250d93cdd1752642cc2707c660d6fa7af19e682a750bbe6e90cf07e7052aadbf3ce4beecfb)
(pk 7 15 0x747e9f3cdbdd42cf054faa6f32a322ac237d2ccaef41697943c14326af06bc9bc4830396539350cf793375391d879ee2ecdd6041a953b26cf1b0266779bb039a4e7e544fe7851069306a9a368c56053155e1bcf09390a330904f771390a2b69072e7bc85b5a41cbc059eab1b2f0769064f336ea4c153ccd0a32ecb8b))))
(br 180
(br 88
(pk 6 13 0x7249752cd744e706c1d6e496672dd1cf3ce428eacce46a1524c518333917fe1a4e980e6eb339d21216e8c3b49d)
(br 92
(pk 7 19 0x13731cf1d3954d1935c42828c33c1c6c1bcc2646cc357b45dc5a73c69383c5d9c032362e99e253191e04e7bcc9a8d5308c5ed715b808b62547eaee22e28ac0197cf1b3849e020eb7d21dd865e1849a9db7bb8dabb4806d698dd00b48e69ee7466f712f12328a6d2283804ea1)
(br 94
(pk 6 16 0x13cfa33978655eeed33f3ead5be78e1146404bd47fcda3e926cd3b4f19a7e6ad41c1f73a302da0fa6d4d669789379db4ed1bc839d)
(br 142
(pk 5 12 0x1c8d8665f6d76986f9e8f344624b41b574617b8e83983eca5f3de6620e33b7)
(br 194
(pk 7 15 0x518785fbe57e2ca49112e390e59a54c2515b8bed3136b525be138b9d052f30b68eadd9ef05055a92e70ddae612ba49be741d980f855aa654f4456fdf79889702fbe93374256cae2e2af46322e6e9cecc06ea4e79b3b69b4a4e7d6f399ba8c5a985c4529be88e6232f2e5cdd597bb4c2e5abb68da67459b2893bc619fe6cf)
(br 198
(br 188
(pk 5 12 0x4f7710f9e8ed0de5b79628ad76991addc864c3eb984547d9730d9968a8b9d)
(br 116
(pk 6 12 0x35b369d8cd36ea39e6dbce66ea308f9d9492666f9fe68309a28ccda5afd1579662ee2ca37f9f37b87365d3)
(br 91
(pk 6 12 0x7dce5a726e99a726e9f72603d1ff15e0aa4eb986cc159a7149ca24994ccd45a8c4b1764ce8176b92453d971c4b8c357b4bd6f3f)
(pk 7 15 0x73893495a1214d4d4fcdd1524a6eadd5fa84e7778c13be447e23e4ceca01e531a9349dabb7a4ed1766286016f9a8d48fa146a2fc9a9abc7ef45d48e70a0ceb5ccd11e3569a49ba2bc9a7e75982fe93972da69be1f05d99be398b9d5e24adc5f0beb2cb992604dd728cab336b968969f1))))
(pk 7 15 0x19a8fcccc9c89307cbce7346673a692279241aa66e982d37393f7e4d3f76c49729b1f4441c927214c9270a3f15bf3430f3979c83d351892a6891bebcc9d59a5e79648aa1e660f85f7b26a49d)))))))
(br 136
(pk 6 13 0x349c099866fcbc929e1a85e14d1ee2991d4c5ecc995cc3a6953069d2965b34453ea0a038fbba1)
(br 202
(pk 7 13 0xb8d4c82fe583ce10d484e132e2a71d13514d18a25802571738f443c37087594a45108a73ea603d922252c5d24aef539e019f80db146f5eebacfc14d4c83b12d3f204e91b0c93e62b)
(br 101
(br 76
(pk 5 8 0x74f26d4340831d1881f33052a9b3c6a36490d474708371f99196a93a9a2b93)
(br 64
(pk 6 17 0x1d9d44c170af6781ac43f4273332ab6a4e2b9eedba8d5a7b8e8381377c371588924747202ea0ed30231)
(pk 7 15 0x2687307c04c9e62a8fcc93b750334ba9cb6f0a0a54d2ef9ce782b49254d351b0e72a46cce269c8e74dcf1709a68179ce4922e173eca4e07fa266120c5dae6bd770532a5abeb524a07d1e70917a2b36f2baf7ae08066730d5cfabd66399c8f31706c12892403022b056f752480bbebb009715b49d)))
(br 76
(pk 6 12 0x2b95c6271e298d54d5ed4c1cae571103de0e773319bac9a9b3c6a362f4d95c937a5cdce33390629a240f88e8bd3b21331707c2e7239ac5d1738309751dee2b)
(br 198
(br 196
(pk 5 11 0x279bd625e120f1505e04bd3c1f7533ee33619bc5d4d3a49)
(br 161
(pk 5 9 0x179953cbf49cdeeab9af425ce7eb78e69d8677d9baa797f7)
(pk 7 17 0x20db20403254fcb99c752982cc1ba962a5b0401ea139d0cc7314271260a4a2d9ce527d16cd13eb9cca7e145cda57083d78a3d739b754ee780ce54b7513f60a4ce5c41e539861b811145dda974473759e0a2e8d4cbe1288c80ef8289865e5730f7da9402294f6bb14b839818e1a4a01395e0f8ae8a7b4415d107cef7)))
(pk 6 15 0x188ea4c844fde689984d106de31754da760fcf0701e722a5abcc74bda521ee6419d75bc3f4fdf08bdcb75349796c730ba5184acf1a9255a91b))))))))))
(br 88
(br 90
(pk 7 17 0x6b3b3c7a0e348b2fc7563dbe9f07170bc27793a1bfa2ef55432efe5575552fe62b79fc623e14a8d82433c24f6b1e0d6902c9a1cd3239c7faf33d63c1a75be9f2f4bb3010d1e2fc3ccc0f5bcf073ad212b1ea7)
(br 86
(br 114
(pk 6 13 0x12af8e62b61a9927243371924616f4f15e4aec5e56353d8bbc94f791a8681586ea60d007565eff6ee30d92c5fdf)
(br 180
(br 92
(pk 4 9 0xe8d23400b74753d984a669e91a66a769)
(br 99
(pk 5 10 0x5e624ed574cf64838ba158cd540fbeab464f1af9)
(pk 7 16 0x24c5d3f656fbb849ad1f790025c277918cf6f99246df35f1af358633c7bdda65ebca9ea8718c7f4bc936e6b718b854f6f838d8d40dc68ba7cfccaa98d4462eb077c24566eb3156d329ddeab7f78cc92fe176b0c67925bf542431a6cecfe4946bc83b7cbc18b4b9da73ca76fd53cb5745d3da612cc9324b4c0fbe6ea3cd)))
(pk 6 13 0x2576ecc5c33171586faec56d287b3473f00953f662f531b077f154ea775ebc92d977da45f672649)))
(br 114
(pk 7 17 0x2381cf0d80553212783437922e1961e43f372103c8db218e048ac42cea60d1700af49caa8fe6c219a48f5e63aa1c3e78b95393939ec43cb692fe2e6a8d02e122b4746f70680115bd4333435994e06f192b3d8da7dd8071a61bf66103c2fa9a6103c562e1b0d48041b2e6712ce18171553fddf76fe0ddf)
(br 102
(br 92
(pk 6 12 0x841c4ad9b9a97e171c0bb7210ae7e651b13f3521108cb158f60d7f48fb9f57b1cca9fa7c846c77bd26e158b0d4bf0b14f4e2b3)
(br 77
(pk 4 7 0x1fc4fff54c1b499183b3df21)
(br 71
(pk 5 9 0xc41bfb586fc2b30c25073ca7d7b1d99fc5f3248c51b21)
(br 198
(pk 6 11 0xcd0629490b766a48306ca63f0e74704c1bcef824c721f2010dbf9ed967c00bc90a7d98b832cc330b7e1b4753)
(pk 7 14 0x3307249a804aaa4952460d52452a787c8be01b317018e42330925321074fc5aaada714020ef31da45a7f24745953f66fe0e0330e3a4da77c45045dd60e121568c5d7db70cc5dfc1307df0be8f3e02fa366a7edd98b8d6a6153374241aad180d3fddfc51b)))))
(br 174
(br 94
(pk 6 12 0x9e06caded65d94e063d9ed503aec0ea701f055494ebb1674d34ec1d9848bde47a098669f86c7a2fb8c2e783b0c61992141c5a7c16ea53fbb0917bf86a3)
(br 70
(pk 6 13 0x1437766e76f9ca30fd1374a01799e2a5be9fd50160d1ac3d3e7b7949d302d3692f2249ec3)
(br 92
(pk 7 16 0x9e2e35718035e9b4edbcb838b1e40c3616ab9ea7004bd218d5e41d9b3705d3ce8299d3b0c33380438c4d59875bc623181f4ede15980e742d522d362f753a88e6df0b728c161b008343d9ef253d51facc73652f71aae98cc7adf0b127b)
(br 76
(pk 7 17 0x609e4d6abf8e7fe7f6f24aade6a892f3dc17895629f64805bdad56f2742418490706677ecff219fb0d8e9980e878330d5793f9887b979092e5ce2e3a0c033774ae889213c4c7599a81b2ed6720e073935df4fa33fa7c5c26861ed546a1abcc3d36929f69d34f)
(br 60
(pk 6 13 0x29c72de1c834603ff6b50d56de3f8bed6141aadbd19d090eed3976f559c8329c84eabc8b)
(br 112
(pk 7 14 0x124bde6bd0d8047a0e028d83a36f008f657478f07f271dd2b461e9d5245feb9c06261376dcebc008f459d2ab9c745345f163736332a8b1273711f750a2c6c16e73366f7bd9e9f1bd1f69ddc57f7b276010735)
(br 99
(pk 6 13 0x192f287b490f17e87bcd1ed27a17e15d4a6ebe1b23693390c08f0e3088f1b1eb78571ff793f43112c37566321e2b4bccf648b0f6bc5f9f)
(br 105
(pk 7 15 0x15afde7c601cede75f2bec209c2b6953b9c9f98d1f7eb317afdfe04c1f791fa5e623398d7e18b048c491e87b47b2c3da451fabdd5d23157478ac131bcc6e78bd4d9850f33b797d56f86d3bcde72458bf9f)
(pk 7 18 0x3c97b2b79ca762f0a9597b3fb84ff29f2fcbd99cbb9ef4c1fbcd0ed6232ddb0ed2d30ae5bde4cd69925ae7ff00ec92fc2a4aa91607182a198a56edcf1f5a70776c6a07b5790a2c4f074f9a42b086a184e5eedb4fbdd5cd1f6eb30c331925a6cc24bfb37f5e45a7f783767830cd9eef6a8f856cf9c39e7b5b48b4f83cda314d375989)))))))))
(br 92
(pk 6 13 0x279785c2a78d8662e0946cc35522b69019987ad5d538e75e13d3cc6cbd514fa61203db8e332d519ed62786cbfe8ada556741775979a75528c232dfeaada41cea1)
(br 94
(pk 6 10 0x11365729b6b37bca7639609997b4f26a8b70dbc83b746e825eda30932407db99236d20e466b71a7b35a41d99d)
(br 194
(br 106
(pk 5 11 0x17a269ece4719cd57537cee90bb5a8f134f6ca6bbd390fdb6e789ad27456e7)
(pk 7 18 0x2acccf66b2d8ee5b30bcca9295a887dea3eab2f14c516d8573971a9691794ce8d22e13b2979a69672cfb55ce691e9dcd3f57a3731997ba42b2f23f4e7b7c55d5c90727b9ce41c495e1d13f4924a9a7dbb75db6631b4972ab9c06756cd263121b4a639ec92e694c6bf1585d569e49f30e8257382fd2af46a5c5624ced6228cc4a3))
(br 106
(pk 5 14 0x4983a1e92df4fedc00f12e9a3c34ac031f9751e93135be2b1245)
(pk 7 20 0x294cc34fe7838c2258310a87a4992d26e80f931a83a7eedb34d8de7dfd4ec2e683e075885e74603c25a1e7b491ad5125a74c87890c53f2f7903c1cedb8790a23e1e32437653d94c4b5fa4b495a93a97b9c742481e5492e7974fc6a6f023d532ea3e789a8faf5dea84b4c17c0261a8f4fda679d3d18607be2b))))))))))
(br 86
(br 136
(pk 7 17 0xc233572f03c59ec441a494fa78eea9a27dddc6496452a3439d93e8913e65f72f5dd62fe54d9325063377539d78f7d3c0945446a4d456d8cb66e87924344906732d4d46cf8af763c9f37e355c145aecd44fd8f1aaefcc4b)
(br 110
(br 180
(pk 7 17 0xbf2b4623d5942201093f769c981adb92792228c47a69e12cc332632f51325aba0cd2d59569b119e0e366b4f55bb982ef62ff6f5404ac5dc6eaef2ac2e641873129ed3a69953c9e0776d27dda638f7f12367a3b82b2feb3db4f88b149d56991998496c9e0b91ca66e3dc935f9a0bd9009f73cf6c94699e11aabe8980f251839d)
(pk 7 15 0x2dcd87343cc2bd11711733b233493e20f6e0945c2e4e7da7cab1ccee1788967d86b2a5c4962e9f22256e20e25c99c78253ed3e2ece6a716b49af41d3ef627c9f46cac36353ee4c2fb758a4dbc36f69e193bf6f7119d6eeadee22b4fc91a86d8f))
(br 114
(br 66
(pk 5 8 0x33b303176cc0fb80ec5c6e20d5981a7b8cdf17719965899b799e22b)
(br 204
(pk 5 8 0x27c46713c3bb323da1e677c158518d056ce5d81a4d1bf8d459055b6f37f2e7dd)
(br 194
(pk 6 14 0x112a43588566e665e2f12dbc236f7f159ecd445c1a0d136438635760bdcfbe7db796d1b8e4d4c5b0afe7bf32436fcf)
(br 198
(pk 7 17 0x14d0666a9b8835219f61852ba9b8e48a50a9e4e7d97f34f1793c09beeec93327145c1771c90b538d1f6bb4ac0dc41ac938de9c69ee3360cefb06b3034ad18bf37640d0903e13c4fee37a5e54d9213ececdc6e37ac8144b32eec33bbb3558cc25ce32a9f7068f7c718268d5b80c8d676f6576f3378ed348f99f17f7b)
(pk 7 16 0x2f2c4bea918497677e65a9a0bc44999d92269b6f04b7d51d4fc9176c93da2df558bb5eab7d3520bd9d1354d9aac6553067da3611c5fc7b9fab0cf899328a969a1e0f8e6c97532ab7bfd2edf60a2ea5a7ca0fbaaed53df0eefecaef7cfb49a38d)))))
(br 198
(br 117
(pk 7 16 0x38dfaed99c5d49b246765d4aa9b8b01b2a527be2e11065cfd27be2e6a32fb0aa7bb9c938ddf17113bb04259a0c58ee81f9bb768ca5b342ce59f4774eebc0d5da33897a86cd534481abb50eac7cdf1732bb3a910cbdf7cfb397fa1beef26bbfd113a99152151ac92ee22c0443e4c0946d3ee20efbf5c7764c2e228d1b5db88bbd1c45cf)
(br 99
(pk 5 11 0x4b4fd760bc5ddf55921cf6487bd9cf92bb168d)
(br 116
(pk 4 5 0xbb044b85dc595d8b)
(br 180
(br 106
(pk 6 12 0x322e651ccc235b1ab99d94fca8ae366a42586c28261765de668f4248c0322936fb287b8f389588aa8762feb8d)
(pk 7 16 0x11a3396d76c900aad628f84e23f826eab848eeaef5d57514ebb6b375788d552ea5f9c5e7a8a86222929d3f1740d8ce2913785065c776ab4c5eaabb468189045c4be6f70fee94e095535719cb6138e6ea8d19d5754ab972f156399d451b6ae5d279a2a982bcbb9dac18eea3))
(pk 6 17 0x96f33748ff97aec3504a9faeca754c5884ba950c658a2229360f1753ecf61535fe4fc6ae3327220daa6178978d)))))
(br 202
(br 204
(pk 5 10 0xd2b70a012257c20e24cdf0900f453f6612cca7e6fc12d5b7698d)
(br 180
(br 218
(pk 4 9 0x4317c907714869e531a9)
(pk 7 19 0x89bebaa3489a7efa7ee2291a71747753ca6295c7a9ef3d27eabb4af429c46355ea992b6dc429702d71dd1711715e37886b51044dcabb6cc0d2b7aacc32621db6fe90ca8a62ee7699e0467a5614ab27cceeeadf0e361d7379c0e3d06c7ad33ce9c63455ac5ce5e0e361ea9ea88f97e48eea7b4b893c2855fb54c2de0e367126f3b6753))
(pk 5 9 0x112aa9b480d0e534fdc43db371aac675337ca60ecf6ca039f5a7facf89ad373f8d)))
(br 92
(pk 6 10 0x15424df97a7db8774fb06a0ade4636ce34252f788fd5eb4a791838d97154aa8987714f1b3d)
(br 116
(pk 7 17 0x7f2a584efc12835c453198e5b8d6e2229d7a2e0c936f8a75c0883571b66a8af9db290a298376a66af73fb9c17ee8fd50fabd4db55ab84ed2deea36e2c99e695444fec97e98cb9dbe0606d94fdbe6b7773d515e33c2e7c1195571f7ab2db0199b2afb7ff4e8b)
(br 117
(br 141
(pk 4 7 0x2342c278f89fa7e341a15cb8da4c7745a3)
(br 161
(pk 6 14 0x320ee45265304acd22616353eb7d9a1e34bc0a2ef764849906d73b9438d570684d5286174c88baf701b717)
(pk 7 17 0x37c1ae7469f89f95aee203053962e9f788c9dbf260483efb88dd4ce27b226fb3466a30bfa7b640278eb37d19c59003dc248db82413ac28d9ac68e732ee8fb593f4dced9371b690746499a71056bac6b69c41b714b576d8ff41b0b7a120937c1d1828e91f71d77c712abdd6d2cd70d3d6bb8853ba2c711b4697)))
(br 105
(br 75
(pk 3 4 0x2f11160d)
(br 68
(pk 6 11 0x353d9df81327c3ba93a6870ee84bb812cfa2d3b7f938dd6ca07c5c8d1cb230e2c774fe71febb91b437a8eb0583728774a63f8523558e62fcc03230ad629aac7745af1b)
(pk 7 15 0x6907648a823bb56cbccf30db7d62e07eeb4f562374ffa5ade8b798b869f7f587068d8ab0ac916bc0ce9f933dbf877779db8b81b2d97498d24614cebd1bbeee2c34ff4ac59ec5d9650683)))
(br 99
(pk 6 15 0x751601a377d5da53fac1aca0330b4aa629bcd2b4fc362b9c786b3da4cabb8dabb4ff185261b4fd185df39f245af)
(pk 7 15 0x3467509f78b1b338ee85486206d9397a94455041f9569009e2ea1faa09ef5a7c5588b055075a7da45cca2e17131fd1223664d634d6307591ba888db49832611851b6984b8f3b79acee8bfe7f14d5c55c40a83fe2e713f84abb25c46f345af)))))))))))
(br 114
(br 204
(br 194
(br 76
(pk 5 10 0x7bfe49172fc56f312415956399c8f0c2973779a315fed)
(br 196
(pk 3 5 0x1eccc93688f)
(pk 7 19 0xbccda027c446991594e2ed0f49c746b32d052f1f4b5a96c568d5e832ac5b5a83eab4688f234560d1354d0f16d946468b9eccff349d3e92292665567b3f94344d26a9a31c53fbf56493d9f741c78a28eec92fe47db8476e146ba5e2a49864a2c6350f16aae565cc857edb5ababf65f9ecc8ac53c7fe2ae7dfd6289a321e5bff4a0a9219413fe7f7706495b63)))
(br 202
(pk 7 17 0x4907b3730276a5741adf46f93cff8afa345c19863c86a484978f18adb386d468bb314bf066a4909b88dc7afe2ef229e467651d5f5f8ce18f2f7441796fc4b388f6a624bfabe61f315870c7d6a231493db7c6fc1a1592c29c20dfa486f992753b7)
(br 186
(pk 7 11 0x3869f668c2828bb64ad19f74031c068f60f710aca7d25fc3e103d1bf60dbb7f158fedf9dc25e5fcfefd988327dc4eefef69332a6d56ec15a6ec6be233d8218a6cdfd32322526e2cc93498d)
(br 198
(pk 7 18 0x2b3234ce2356dade2fd986f20d15bf05a912d3e8df2ee0b68ffce6e14f69f46a4fe12348f492d4ee8d5d99671344b05bf85c346a488fc3746a483558c97f5f4679172eebc92449e2283c2ffc6a29f02955f114cfdc927a47e335f0cec366f20a66b389a9261f32db068c2f2a6d7c7ae353)
(pk 7 15 0x8ce4f35db7e036ec53b63aea3d237c8623d79755565eee7391ce5f98a3af95604da67c85468cbda4828dfbf835691a92c657eed4e1784da5b6ca342ff1ef60d0ace2961216d44f8b5f0299fb948b5387cbf54b2085233e4659d8c5a427dc92f267cc0bdb93976e1869fb2fd4b17e8d49213d2b3)))))
(br 194
(br 116
(pk 7 16 0x493baeed6f8ea9b55a9dc6aa4934c74144e3eefbba88436d0d4ef893c5fcbf894bb2ee436fb2492b4f442b4069b16c28cc735cfb97bc4352b747df75bbd29d4845281f65c90b0f)
(br 101
(br 89
(pk 7 17 0x4c6a51f7c2f689a878a0569f65936e3eb7c3ae7553907cbc84a9b22dd9629f14c84928e87b7b25fd6ebb0d01f14ee6c83f2f5ebf4b75adeb172cb789c942eb7cc7ed13648fe6d297eb763205366948556b172bd0eeaf5b)
(pk 6 13 0x2345c8d2d7f11c492d969ddcb6a9aeb795f3967d4dcb725b3a18b5f0ac51a49322adda52fcb71337adc5a8d156e2b3cc5f4869f6fad46a9cb753))
(br 76
(pk 7 15 0x24874a758925953e43544fb329c745e3e40a5649122d17cbb8bccca1e4910dd9e68788f5b990ad8c187453b8c1ceaa6efd3942495a43d770215317d1f2e6492bb2fc567095509bf1c1ef168ac84e4df4add41ff)
(br 196
(pk 5 10 0x5da437f4f957bc17bb4f8be65fc0a426133696ae3329bef7084376ff6e49)
(br 181
(pk 7 15 0x191907dd55476345cbf17ade2bf6ec2d8fac45fb887344697a2eb4515adc1fe57391a1f195fc40e3f7cb89abd2b17dc4851aea1d5a149b962e555d778534746b7984bf7f0131cbfda5c5e8a42cf70649)
(br 106
(pk 7 16 0x82fd185ceca4699b70e5031ad317322b1ef12354e0b57a347555ce2b47df0bf6eea75de0c1db3df1331b6e09fdf0610788adefd1a08b6a5bbe8acdf43d6a9e4a11ce5bf76a7ddbd050f0568d1eadd3ecb18c89f159a8a56c6bf)
(br 141
(pk 6 11 0x8f9b53dc5c92469251dcba89baad1a70a382843336e84335a6aa67b92562436ffa0baa6530aa7bb29c9f4739b6e315926d)
(pk 7 19 0xcc75699451bb1eb4e3e38d7b762a664565117ce3d30bea7aa5bb5752433171ccbb5f3ebd8e469535ab8ca6077e5d9b89a513d9e1a56d3468ad6e2d14c568d3a11ed2ad0ac658ea8f4921997cfaf638305d36cbc41668ad6a5a8d4d87e5ba524833b656d06389))))))))
(br 188
(br 198
(pk 7 13 0x29a6f64e9fc49e70dc49f79468afd3bbada9bf6ecc79b0a9a5fb88be8786179b7fbdd9dcb83cb5be2ebb534b6d3d84615b9cb29a0f29a5e28ba7bf69bec95863396c01079927d4d30f907342eee2d2cf01e90c2d61b25fa1ebb5385faed86cfcebe710aea1715295b7d27dc3ab6793c534a7de9f5ff33d)
(pk 5 8 0x927bb43dc47129792b16fc67274264ebb3f667be3f671ecfca4e3414d2613dc1a9efb))
(br 196
(br 202
(pk 7 14 0xb4b53d932ba612fc613d01329dc68fc544653cbf309e9545f09858684c19f94f06badaab026d3ed9230b39b97e06a79f6285f2fc2b7bda48b484d957d1c65e53ddc9fd4b3524c22b0f692fe42c9326799b7)
(br 117
(pk 6 15 0x490efc91abe89a78929f64bd3376133765f82b79737bcbd82af5ae97ee114d33985099240f02efb61aec939a7e8ba87d4807aed91730da708ac07bc8be1890bd8a94fb7)
(br 186
(pk 5 7 0x190ac62fb1e5ec18bb797f8fccf18f69e6149)
(br 198
(pk 7 13 0x32715fa8fcc20b7e106975d8ab2e4a2d535bc1a28def2a5a783d97ec0afdc7e2f76328fc0f5f9878c03d3c143d8ace9fe5ba96467613ed9a9203dd53e8e6fd562587083ce59dfb5f)
(pk 7 14 0x7b051057995eb5d79055db7a79ede4b5fcf6f27a5f96a2098cbf6fc156a84c5d8356dd51307dbcbf35d6f07fb9de33c956a08e86fca4c664bf0a797b0677792fcca9ceed75bd3de4cfeebe3d9926c4d2f091a93a6dd474c437ee10d853cfb49)))))
(br 92
(br 74
(pk 5 9 0x4f1545117eede72095e29bccad33a7c7)
(br 72
(pk 5 9 0x71aaedc1a31384199445711c4cf70947de0990ad)
(pk 7 13 0x1a6f1499d1371abe1774ecdc339374f5583cdf9a54fb8bee43b70cf6a437ed6ee32d538df8636838e4f92b90d3cc8c311f996fb0bc267ed7ec563ed3c66e70843ee9f693ff71c01472e282adca1a26310c49fb700830a2d3a9d1807ad1414c552ccdb86204c659c78b96e51065ba9c30c0f5a2b18a391ceb7f1f7238a271e15cfdf)))
(br 112
(pk 6 12 0x7f06823c52ad05bdcbf7f8918260c5ae361bfc089f2fccee20f9cad06de7a28630bfdbc313097e65982b189844b43cbf335f06c7)
(br 102
(pk 7 16 0xaae8c59b986491466fe53e016452dfcfa496fcfe4b198e63fd5f133be3af950cceab38470b899ee42fef602fa1331a39272725fed26330fd67dd62f6490df927b9c2fdbff1499914ab64925fd279bdb83330c92b17b17edc2f8b668a97fa6643c4c97e71719dfb37fe0136f90d56a1bf82faf5cfc77cc3327b15262b)
(br 72
(pk 7 18 0x1620c15b88652da527812f5e10d3cba96faa45f491dd1d52403d1d6ee7653eb4b4ebea2cd7be5bc1892dcbcb982547d6258efd303464bf0fc5d04b9d54e1b4774b779d37c0f1e848e9fb196060371a7c2992d99e3b8dbdcb7425bff)
(br 198
(pk 7 14 0x294bf16b8b22fa1e0f471f6b4b74f2ff240acdd6e64ed453e1bb34185b668a75589786e139bb3b29208ed66a7b25f8be190a799bb78ce35a2f9967d7c3370ac8a54fda5fb33ecc9df618b57a9f07cbd91fdbd914036f65929ece24c929ecf73d)
(br 186
(pk 6 12 0xc81e2f12d928983c92ce3cc41bde793f889395b8a7b2920194fbe7db3749a56141a6fff8643af321b279e9306a1)
(br 117
(pk 6 17 0x973c1b9381afb0bcbf31333e030834c662921d8514ab98631fee21e67ef02318547d1902408f0a3eca26d279dd21)
(br 89
(pk 6 14 0x1084aacfa18da0b9cc4cff3fa33c96da0a7cc84877dc299c43c298b24fd8f594fef8be64cf2d04b64495f9bf0a9f310d)
(pk 7 17 0xfef22f39eeea424f1e9dd3cb864f6546d8a223e63fc84313ba7443cbc25548c3287bf64b0dc06d6f2fc280eed0de4dd678be025369eee4b148a50b0f154261e6237e1b8c6561a0c263ddf62fcccfa485fa48f568e15b6de4f6f71c3cbf3104b4f92653f5f)))))))))))))
(br 90
(br 112
(br 91
(pk 6 13 0x38d555266311365f438e05197c4360f6b46f8e393ce4e29eceb43886d7a8e577cf6b45175cb45bbe9fbd812387)
(br 81
(pk 6 13 0xdb5d41c3d5d8623d5d8ce0fb4cda3e2cfe9b5351f8e71b9c1fbd07aa27a3e72bb73d557751d460598fee7bd07cd1989)
(br 76
(pk 5 14 0x3ff15345667055df9e95856f3d8d93ebad33c76907)
(br 117
(pk 4 8 0x72aebb552fd17c9fb4ee28e60badecf2f)
(br 161
(pk 5 9 0x3a8e4245b336b493d5c25bdd4e638371)
(br 176
(pk 5 10 0x1fc58e5fc5dcf06c5ffe2c56d239551fd7bf57a20ad56c9f5de9d6c7)
(pk 7 16 0xaa2f40ff159d51f55b8ad391d4ad75d8271a560af47eaaadd479d575579f8fab55587cdeea3a9fe683e8a55654479368faac562fbbaa1fdd3a373c0bc73aadeea0ce4568118b4ff1cab8aa3a543ecf53f7981e2b9f0f16286df6938be06d7baad8313e3d0939579bdebb04eaae75e8741f5eaac7c165d9f6aa4dd73af5e8d80c7a4ac6d5d7a0fb9e6e7c7)))))))
(br 92
(br 99
(pk 6 11 0x23c1c9e2b697901c0ebf8c5eab795393de52b4fa7ece3814640af38e5138f9e478510e1c375271ebd1848b)
(br 97
(pk 5 9 0x5ef2aa37e08e6f23db5c4deab5b97918b69)
(br 76
(pk 5 9 0x54c2d52a93412a7955e48d2b15b48fb574f60c7)
(br 101
(pk 4 10 0xdd4dba9552a909fa3ef8c554d73907c1af)
(br 95
(pk 4 11 0x3307d3b1cc6c7af28ed3825ed5)
(pk 7 23 0x38a3c447d3ce3c0eabcaf6905d759ed39cb0ad2144cbcc06fad3c6de62228ade6d07ef13303aa0d8f55e7e2b23eeadec1b7692af993c0f63e5f8ada6aad14580d8c55d784f94556399d44ce663169f52839c357c1018f327855f047baccf36798106c44f23d8fc50f40a20e3e2ab86ee6d19819c786f5434e0ce1ab83bae0ba94f9db7c7))))))
(br 180
(br 176
(pk 7 11 0x448ccdfe3b88228490c2194dc44fd672a3c5611951e9fce8543708769ac8d69cd78e6b770eabb5bcaf7f7b8795c47a562243a45edeb406433cee895a716d4c6a5e6568f0181e7f2272df7b1b)
(br 188
(pk 6 12 0xf25e9e31b5a56e0737ac4e41b4d52d5512036430f6f8c67b4aa9d13ed2f056d27485551968a50718b48433c528c41da4eb3)
(br 194
(br 202
(pk 7 15 0x33d4fd2927b7cea662ba74b2da714ff0e33ccd6d77f14ef2a3eba8fa74eacc783fadbc53252d1addea8ead2f2a530ffacabd956156fbbadf2ad2510c63c22331056581eb50a9f666fd3b3c2bbc18f6f03d6bd4a58ba533df99dc8de6b6d6ba87)
(br 101
(pk 6 12 0x44a079c36f074ea2726f3995d3584e7de895fe144529c34fb49e2fb7cdf55335b2bb5c52cfadeb72a12668472fe9b752a9d6fb119954cd6a45d5687)
(pk 7 16 0x50d023de98c9ee6c13f5cdbf5926e7b39de0a7c444dadca1559c411667cd8e4b77a078543fe6318ddff57d50cd53dd70bea8911f4f5e9bc84c3a57453f2faacc006aa5f36ab2fcf1575aaf7c4f2ab1ea8164f60be3b6a4aba29fb33a745e60547612ea47f8e1ba8f67da37ceb8888b6290a4fa748f6b54eb687)))
(br 98
(pk 6 14 0x1bdc629aa9f8a5b4f0f3274d69e46d3b32a2dcea672af2c847bcafcf6258ac6b338756b2a3e78c4e40754321254bf6651e0478a55a55951e515e7b0d3efbb62f9443c769)
(br 99
(pk 6 16 0x7195275b798e2f856d215d62562682b9f9503ce3c535347a28832554d8eb714c4adbe381f0f7db7e787a29dac25783e6baa844769df0e09a078c6782b69df49b3)
(br 97
(pk 4 9 0x7f1cdd41969b75ba83699196aabab3)
(br 101
(pk 7 13 0x1d569393e91c22069e4f67d74e29bfceac9d4fba56f658c62eb48b131b2d6ef1bc72df6e56ac0ed65fabeab14a66d403cfceacca8f285be530787f2f6b555ba6cce7d2ac896d22b)
(br 95
(pk 5 13 0x647f33386c83eed8de5f6e15fea263fb8d55a527f792f7b2a3d69)
(br 93
(pk 5 13 0x791c5bed23b7219c958a33d794372811e8385e0ea59a253dc39dab7d533)
(br 117
(pk 5 9 0x175d143c56d260bbb4a9644ccea58bafae88a4bba15b4dad5)
(pk 7 17 0x6759cb489f36de810a81e1969caef06d3fc01a78ad0f2a04cfd79a962d4f2a2b697d27965b8d5643e5fc2b696b2903bc9fd3c9615da855ae73c842b69de3597a7b27b34130ff0785d06e65fded47f113f296ab4fdf4e20ed6f25255ef2a151589dbc8743ccb7a169b7aa1ca784e3b03aa9483b7fea39b51a7fef35b7dc4fe620f020738dab4b79ef7)))))))))))
(br 198
(br 212
(pk 5 9 0x13ce64347e5382b219ec1b47e7b7f5f5f7193d0f7fc9c574f88bd8579a7b3)
(br 72
(pk 5 11 0x3f9fd5c1b5e2207f1998cb590f32a3ea97f14fbccf8406abbbf1b66ef34fc7)
(br 202
(pk 5 10 0x1578bedbe3522584b4fd3ed471c5e69eae2a39e95ccbfa7ed20f)
(br 142
(pk 2 2 0x23d7)
(br 174
(pk 5 12 0x88135a7da3f1b4f83db73716d9c35fc9d3c0cbf7f699fcc1575f0bfa7cce43)
(br 108
(pk 7 15 0x450b88defe85c4e271bf740d49b8ff38b3770d84ce232dfdbf3638a4dd488a536a526e240bb7323f2d9d2cfe619e547f559bcbc355ebaf83f055ce44577e90c2cb7739b17893389737256d04659aca5a98eb77565947868a33c6c6ff10db41794fae095538d740a6c8ce477b09a6de6f2df571dd884ad93eb338af32a979cf3d)
(pk 6 10 0xa97dc53ef3fe4f571ff9d9aaebdad18360d8371b7ce9993c71af7db7c11e9effc48ff8c87599d5)))))))
(br 194
(br 202
(pk 6 14 0x1bdadbe327bb1694f32f8fc22927feae6bb40695ad576f116644aeaaed38e870a9c32437997ed294a79b5abd1edf9e51e7b1d2ae3e9369c5)
(br 212
(pk 5 10 0x32ea9e9f6f9ed1f9ac38fe23be9ebcde6f114f3321b3)
(pk 7 17 0x4f1aec53edce18f53e7996dbcbc9e2239e8da1f73d69e8b583fd13036b2d5f626631b869f2d6f4fd78e54ce74942b967f35a7f98249c96c632cdcc098fe9e1b6f3575b0de3952dc03d67f577706af8ee3be256221ab6de64779b8ea979099ba7e8e3e836d12bb7683532f0d76da8eba97f9a30e3bf1fc740d5dc594860e541d334fb4d0206c8bc3abc77b)))
(br 124
(pk 6 14 0x64e7b4f2ae703b6b4f572a396a58a9f4d38d1294fc559c387d87693a8f32842147ddd02ae175a7997f9baa39668bba789e55f428d6fa153d47d75e557f06d889fded4789)
(br 117
(br 99
(pk 5 11 0x641cdf2f4f069ede6536903a14fc18bec2f7b536b9088c3c7)
(br 73
(pk 6 14 0xef1cbd3b09fa72173bb71c0f69076fa308edd1dbcf60340fa91f9e4cddae1434fd27be1d9ed5edcc150dcee38f5446df0689)
(pk 7 16 0x5dd4f1afc9969ce3d7a50d78f33e42f34f0a080f6a65730fb9e12c70620e65a71433a888aa95cc3beed321e863da4fc07c9eee90f0e5ad5cdce1e3b48bcc4fb4603028285a56e244f5a66391d4d4fd3c370676f8eb70d4fc3793bbb5c232f3d8bca849969b7df)))
(br 75
(pk 7 16 0x27ab8380f189c83caedc6489858e596d3693e0a8509d3e10da63dbacb42769ab91cf73810bee3cf693a0e470a154f798b4a42998e0ba7b9b3724d3f2561639d5f5f2b80d3adf1c1d3e323139192f5ea7b49ca157307b83b4ede3)
(br 159
(pk 7 13 0xd29ecbcd3e0e3d8c5a4e327fdf06909ec77d3afaa196fab5c3375eca7bcce83a7e39dc84de69e9f0621b8769b2d8825596927d707ad6066b3169f33aad5957879556a1ed)
(br 89
(pk 7 22 0xcdab7015b51f852fcc98c72df4813feae0a42e915675e39618a7da55c655e260f1f59ffa91da4856ef038a95e3b79d11c856facdf3f42c754d7a323adc47b5750a9b462f676f7207b6abb2706b7e3cf193a5642f311068aecbcdbe29a7ebc0ede9f7faa2a6c9ca999f6f25)
(pk 6 12 0xaa21798e67b108c5bf1c078f68f47b28689c71ed5720841cabcd4d69b71eeb0abfc7b1c85ae78aab769188e63b69848389348655a5be0e329e0790dbf1d1af)))))))))))
(br 110
(br 186
(br 76
(pk 7 15 0xe364bc47a268780fddb4ecfb69a37f7520776d6a650233a6cd732c40d3b019ed1338faadf6583ed1bfab8d5a6e5e4f6ded134cef566c7943dec02cdc8c62f33cb2de3279cacfbee799f3a1d49b7cf)
(br 98
(pk 6 15 0x17f8a7c6492c5499bf614ca353f1c325bd21b2733c994dc452086e23a28d4771f788d4a9ed92f2c8f2e326353dc68ca78d8b)
(br 176
(pk 6 14 0x744dde64a89e48aa79262afdf1005e5ac368fd4783efbcdb5f13dc6a9a5ac7234469964c7a4c891bc9a9e67ce223cd71bc9ed9)
(br 194
(pk 7 14 0xde9f6b329b03b84d7875bcfb65ee03511ab14c99edc27ae3422e13089ec0c74391af19b2ffede2c19fe2fa7d1b1c2d9248622558b19e116899f6351363f137234c1e8a9a2cbefe0e55cfc9a34f)
(br 102
(pk 7 11 0x14d9bbd8d3da9f4de526f5a9c376e6c679df1162022a6b556703a6c8dac0244f6f26a19b89537e7b27c44cdc4a938847a937e7b353c83f9ac9d4226aaf866b5a3c977259af88b)
(br 174
(pk 7 14 0xc9d9bba93ff664e7da769bd387f18999e740ee9e084b30495665aded3ea80fda7fd3b2372dd38f2c5a6596d3aa68a7b7998673cf67400a7c6655971f266f344dffc296479acc1d3b6f07f269e1ad50c93e624504cd1e0e7dc99dee4fb5bcc1fba9fd3e9e4fb5a7d41aa2d5d705dc6aca9ecc934f3b13)
(pk 7 18 0xfe4b9346e2713ee6b4c6b0e6526071cd94d1fd79056f20eed93752cd117556d3bed50a65e12149d9599fa9e2e8460fcebdd567d9364f60e7452498a6151d17427277855c40efe8137125888b6e21518119b359c4dd8cab26a07d9329b8927fc74525f51f0f)))))))
(br 198
(br 200
(br 106
(pk 5 9 0x17aab6b069e4bc2755653ade3bf64ee4c9d3c7abf)
(br 194
(pk 5 13 0x15953c037e88367892817cbf85a886ebd46d6c8cb0b2da5ad646e138d)
(pk 7 18 0x330dd021211e56d03a8deb9396cb97e4f96cbf7ec54a342df14716e7ed3ec5309c54d470dd91a69b0d66a563a71b51af60f347a36d4ae97e26a7e4c5cf66b220d2d1128f4747e3511592fcf62e328d19ee6af91a688bb0b3fc2791263d153a2a6d1e1bda26b225a7c5edb2348f3502abe1ba7b20f)))
(br 196
(br 204
(pk 6 13 0x5b6b4a8b7cb5f741e3f977656ee6f2559381acd7feec6f7e1419c2f96ef1cb984f26455179b57dd17078960a3d71b7f0f)
(pk 7 14 0x2db59657ddcd545dd8defc02792ef3cf856958e14c947e3d15325aba9d5197812d3d7b5df2d8c2a29c657d7aca8fdc6fb0bef1cb803ddcf5e45d322cdf8a6c203429d4c96a5fb90d3d7e035c62eb422b7c8afc86bf8e79269bf2acce7b5a4b330f))
(br 76
(pk 7 16 0x1a6f25cdbcfb0b852fcd4c1234d977599a2de2e11eb0f8d66bdc73aa43c4b0b8ad309b911f86eca1e797a6fe2f2b2a90ff22ff782e0c50fb4ad1b7bc95c7b5edeabfdf0ad9d0bcb859e71137e591d5d25bfbac9c15f77e5b7ee4fcb535ac570d9dc0d9a6cf7e59aa3fc21bb211e29b8c6a9e19ae1b83757298a32dfb8c3ed)
(br 202
(br 224
(pk 4 11 0xbc31483fc9fcbbda2f8ce11efde4f3cbf6f)
(br 204
(pk 6 21 0x339bf468147b29c8b649fcb14bf6d1e1c99f632c517041b4522e012233fd1c65196468d26e933245e57e2f6b78f39577f17e2792fc7914c99efeeb277f6940f63)
(pk 7 18 0x14c6a5e426e9dbba8fb45cc9771f62fb24cb828d1797423dc81e2fc44dc415a5316388a62c5e7bc8a55bfa785b27ecca5af2fda9d218a67ed363a8ce45c59dfc713724cbd392f2ff1112324c5288b7cf17bc447fba993253ccc7198d15c5f2bf)))
(br 116
(pk 7 20 0x32af3603e5d47a4c4d7906d30b9971ee2ac5bc9f71c0b986f36d3c16b23f766d1f6174d9561383e3deef22dbf3406019765eed30b9bacb82cc645c277f1345f653ec2faa5e447267d8ba268b1f0d9b42e6411c575c623cd1e130a549cba4c5d1342eb0bc8b5bdc47efb7ec1e8a8282fb135e45f5219135e45a39958c2e09d)
(br 74
(pk 6 12 0x6474e45a7c16e6c5ad2d13bc9f5a475a240f5801b7a9ad26bd39559567f9b8eb6763ecca8f6b6f09b035eaaea97323a268bee05195baaeecd67)
(br 108
(br 66
(pk 5 13 0xb6d92b1150a9abf61b8933514498ba09444dcc588c37794703dd164640f12d844d3bf1)
(pk 7 17 0x3297b3b791c60c0b599f965ea696a5b2580309d54cd9474f8a7e5a9a0dce346a4b630bfcb537dfbf7c9a6ae1399c6740c68b17706a699d7304759788133aef0de3d3b02b829bd68ddcc5ecf774127dfa239a9a7b721383e1b849dd7b44759450f6280ad278ff0a8f0dc2cc207f923554ccbd9dbc79930dc4502688ef729))
(br 204
(pk 7 13 0x7900ff29f3ec4455229ffec62ac8a7cb91c453e32b6c2c362f1a4dbcd51d5b0f8447912a6fc7b9f002456dbc83d9c01bc9889537eabfc15630d8f61b959ba1e4ab199d6223dc5b24d26d26728de24699d3e1965c22e2bc771cc12b880489f73649a37928f79645)
(br 48
(pk 6 18 0x2e4b6b790a81ea684dd5575eaac2707cbcbb5a37891a444d161c4cc748d92ea5d1a2d3e36710da3f1417c549bbf)
(br 72
(pk 6 13 0x37bbe4ab750cea906e5ff24f9932b3cec0681574d82cfa57ae389f2a5ac168d3228d8f392676f03667cb2fe7e4c47534ceaecff0cc72682dad2613597ff1)
(br 180
(pk 7 17 0x327351f2de615b68d9353411e612a8d222db46c988f5f754d8fc4d18cfa5fb24ac26cbbb89a5526a3f7f111a67585fef09a643eebb6c372f951b0a68d1711e1b0bc7e7711aeeca5f9b5e97f10ba343644505f5733c4446422bc8dc823c8bce68e223548cbc6c573909e28f3617ce83195111b17c0f7126ff)
(pk 6 10 0x546c2abd2333b297e2bc86779642c73a9787bf7f2a55e4cdfb25f864bf8ee2f85e63727))))))))))))
(br 194
(br 116
(pk 7 14 0x1ac0d2b3ec44ddc37b5fd916b1b79f68fc2898f64f9c3c2942b41d2a8f02be6d29d5be3f7d9712ba547abd5f8fa51e0dfbc3c060b97d6889ad99b35aad4e76d56b533dea8b4cf721e645c1b308799eeb9aeebf97e9936558f4cf75e9822accbdbf3451ea9385cce7844d3cb76d98f4c78a62f7709b822e2f663ecb8e7527769b35db46b41cc272f2fad9b894e8b)
(br 101
(br 181
(pk 7 11 0x1fc1a7f06ddd335733351b65839848985ebb35ba26d566179a342da2a9a82aad361368ba771c8d550a0aaecd2ef35afe2c180344dfbd55427078e297d55427075a2c642d79d)
(pk 7 14 0xf31d18e261381a2e2afe0d9a7dc867501ab9d61e0eb50d09ed15ed798b8a1251514a13abb20e192b1c348d6ba2a5e9f17111403d51d630bfcb7ccd4edab85a9ba5f7f40c9eb3cc9309534beffbc93151114af68b))
(br 181
(br 76
(pk 5 11 0xaa12ae14b45c2b79ddc6d34d8bd502eeda6d83f2bfdbdfab4ec7)
(pk 7 15 0x2978382da65fc46ac41c247d092a5f0a5eb42a34ea5950b36b7785f4997838889a656f732af44d9518f17a6e0e4ac444d17395e81b2d51ef782afd641ceff16154e45ca889c6ea64c652da73231bad96545ff0a6a66bb82bf8337472c90703997eaf6aad167f0a6a1764839df3))
(br 196
(pk 6 13 0x4eb3799b584f51bcca7c1ad721f73abb8381c0c36d0a37ad5accfa82a2f8f48f70ab459dc19ee3d07b5fd5759685847c3d8cd419b5fd546ade163fec0e6537)
(br 76
(pk 6 13 0xee7b71071907555ab1a4a14af0fd61c84aa9511e0e1414dabd2d2f630a5a5e25fc8109aa039bd647e1b84abaa853efb8ab7b3ef7c7)
(br 81
(pk 6 14 0xe7f8399a34a89b17bc15d9a3b569bfe2f85fdf1c07fe2f937bc58bac6b4350b1942ca6d05de9916f77f4dc5)
(pk 7 15 0xaa2f551499bb848b05a4c440ff84699f456aa6bdf97c2a9539486352c81d9ad6ca6b075ad55e8e8b4fff630fba25adb0e4a869caadb65e223362f780e2097bf49baf42feb05d9b7eef17255a236d1c9831a120d029b05ef1a717fc5e5c2ab51051a29a6e5a2efe2d8d6551e2f1c9baf414b28d48ad1517dc2a8ac4564d5a90dd5ed645)))))))
(br 76
(br 99
(pk 7 19 0xd4f39bbcdfb2ad6a76fe9ef35412a0b196f09d964edfa2fc6025094ee6dc67b2cb76ff5bc4ecfa8dbeaddd3de4fb2bdab62305c1b188cc6d34f8b8a27833eac42be1f98fef869e0d62f2b69b1d419621b6290866ea6fb84af0e67b55d53bb8c3e5740848241823067dab8af267ba7b3)
(br 87
(pk 6 12 0xce127514ec53acb2add475b8d55efcbce433a3698497b7aa9bca896cf2dcce6794f8e5556defd3dbc55b52b6986efe1283)
(br 81
(pk 6 16 0x2d577526e8ba33318354d15a5cfb9ed0219bde9955bd56b448cdadd47733675eaade5d53dbc1fe89834d699d40fbad351bf83)
(br 95
(pk 6 15 0x278cc57e1397f27ae6c8ea0d4962fc3fcbf9c8e592b619c12f9edf774fb2d55149c1db09c27041fb196dbd57cbfbd93d54e4f6ded1)
(br 97
(pk 5 16 0x89ba9a23566e71f4d15650f20598b9db9998b8e66ed57f6f77)
(br 91
(pk 7 17 0x1199b9fb3325bb69f79843f85d4abb27d893609a9f62d5fb3ee4c1fbb6e4315fba670a03558533a7f44ab0310c5264e351960e7527841c7347fe6d27149c37b5730e63b68ced83726eb4460a7a32ede32ed8a5d49f6235e839708668d5)
(pk 7 15 0x5a138b8e60f979c9d4b9b04ce9f55173ab188bf26de0f0cbf35374fb176fae7b2266ea7dd4677a1ce0be1b38f35a8c8b95100b3306d46198cb4e93670b8354bd7c379996b7917ed66aa717cf6f1d456872eba4e4f934a53fdd330994b3953aadbe56fe0c0e72ea70d69f62e596e31c999184d664c5c73ae3903b4ef86f369ec1f753371b7bf8381)))))))
(br 98
(pk 7 17 0x552db799385d1f99dbe1efb7ecd3170c66771b7b310fc16b51f542e7ec3cecf19c1f8e934938d1608cbc1fdb68799e4c5d90cc751a2c5c752afdff7b065938a41fb1af4cf0fb464d4d38fd8b69cbf179e0a9ad3da7fb9319443d382ca93adda43d3dfcfb1962f8bf71a8a179f)
(br 116
(br 93
(pk 6 12 0x1dc93170e8c48fbb3654d982d33eef556de197b8b76c5c3e328ec622e177d85c5bbaf)
(br 95
(pk 5 14 0x2d05f26c1649deade0faa8bfa93a97cd93b236670c68b4a5ae1bff7)
(br 91
(pk 7 15 0x1a93ad5a70aed84e05299878330f3862698497261bae769bdd1718d56442e0c5cc9b1cf4b6a17f6a2e296a9b559e99aa0557dc755a20bbb6d3948533ca26c4ecab571aaff84d17aac5b2f09d1bcbecc862a3c5b799704af2145ad38651e09ccd1410fc8c1397c9de0c99d)
(pk 6 16 0x4ec5aba888db82de0ed94bc2732ae689ad3a0fec96da7794989a2d92b6a99ba9785d9bbf62f87bc85ce1ad5364dfc390c71af1716b4e83))))
(br 112
(pk 7 13 0x1c8e6ca1244018eada35fb37bc1ca68cf7bf866cd2f67643a06814de9c28dd324eb355444272f5b463340d9c2475bc72ff36146e8e81a369e76323a4f85029132edfa8950aa7ab9a05dcd9caa665e7e9785079f290287a148d33f512f91163fbb6453e4db3854415b8992b06330b5e9d45bcc16f1ecd96cbf2f7)
(br 72
(pk 7 19 0x78f4a4ee37eaf0b04e99c8d698bee8890e84af16e612cc6702332f27d563984e6675a60c66d5d11cd550f29f7517f04182f899b4acbc75125ecc55c181d665096b1cd36d33232aaca77f852fd4db2b375569bf88b351a67bcd6b17529b031d1d48935836999735fc79ea0fb2853b833b)
(br 176
(pk 7 17 0xe9a4e162b27688c884448fdb5274db907dac7597b844243a9b07d942203dcca229f9dbc9a4facd63446b50be2986e352322bf798668bf930869bee9d898ffe1569d365f230dc5e1b9a8bddf37926db44886991aa8e66792ee1bf9db0f)
(br 200
(br 204
(pk 7 14 0x31bf4413ad62da3390e5fcf93ed612d3f625e27fc8c2b7dc371dd8212d8fc8433cb04304fd18d3bfaae99626da22134323beb332f93136d6177314c20ac5a7083bdd653442ff86ee913ee65420886ce1521c91b367644dfff)
(br 172
(pk 5 10 0x31e796633ebc7ad43af2e1fe4961f69a878b667f2ceb133a8e9c7f7f321e37)
(br 212
(pk 0 0 0x0)
(br 106
(pk 2 2 0x1823d)
(br 196
(pk 6 10 0x3ac3c1c0314f901a3004fa292f31071d4d1f30f0e3d13f20e741d07693cac37008ea1bc3c9a23ded)
(br 108
(pk 7 16 0x38f8d18aab5e08396c0e8db11d513f22449819c78253bff23a5bee3ae484eaa19c68c47d0782031230aa84f659db0ec253b3a0c783b2613c689bdcbcd6d3b4c748d04a469864d7a71e2688d897847b8092c290535ac6f8f8fcee01393629b33f2011983fee5f823d0a56a0d9c1d29753c783f185df31e18fc9c3ee48380c3c8d43c9b43c11fe45208623d0f0a088c6931f8237)
(pk 4 9 0xce3cbc9071d29896d0405453261fce4e8d)))))))
(br 230
(pk 7 12 0x182ce3f6cc7e09825e1b948e8a7e460bc92c3708d825590104b2a351d094acfda56290861c373bf2684df969bdf82938ff362124b0df24f25ebdfb20e33b5cec5b5a9e5b1a301c52643bdcccb0dc12f7f3)
(br 212
(pk 6 12 0x2f7ea260a7241b97a327d97b835aa0b7363ac9fde057a36d84e5eda91eb5ff14d0588faa15695a66eac47aaab7fcfd14bbef1c99f991)
(br 106
(pk 7 14 0x5be10dc0c7a1e1b950753b0d6be87a561b882547ac9341c0dcd4d3bcb7872e8bad1e1b99fdbccfdbb64612eb658b07e7766b4c7709a3f29a7d47b3b1a6eeed8b07e1269bacec66838b3bf43f4a01c599cd09e88de2cfbb10edb19fb2a2a6b9352591)
(br 196
(pk 7 14 0x1bd3b070f225c3c2521e3707ee0b07eb5344c689a31a8e3d7a2a2f84c29f0868fc610180a57ac7bf149e626bdc91122624375b0743bdcccb1104a6b2785e4c86e094a843ee60821893c990706eece073bb4c37291d3e80dad9209134ea12bbf925c3ed)
(br 204
(br 181
(pk 5 12 0x82c9f69f1107195a7d88a8f28ff2959ddc6f33e1b9534af221969f69f1108898d)
(pk 7 15 0x2c4010059aa8e52bb140a309687e980b0864d4ff9689e691332879d468ca7d2b04b4f83ae610cd1f212dbdd34595559cd49e341677b81d3e1b8a53277196658d2b02a77ec6469df9499273bf8992d3e1b8c2753e1290c79a2542a219962683b1aee8989b0ff20a9a5d4b36c8d0944ecb2f26dbcb2f0a4ecb0f67b4d291aa3fe11dccb588091))
(br 140
(pk 6 11 0x52e88703c98e82546926c13e8c27437315129f369d54b2d46a562fd84defc1d17ccb9b0894e4e1d7bf1059)
(br 206
(br 240
(pk 4 8 0xde57a5e46de43c9a338df0f29318391)
(br 48
(pk 4 8 0x431ebca579212c3746a56441c5f)
(pk 7 12 0x6343e56791a25a923d4417bf198ffd1cb787e3797d825f6594b7ef4a6f631997b5b79bd9aaa664d293c909839f46112c5f09de2a99a361e0e5244580ef2dd123554a4626483c3cceb3b821bb68d9c38fa2f2da51df8c4cba2c7d4fa43d6d94f9b476d55d46198d6f5506797a633dd9a55337766948fa293287993bd6591234ca1e7d7bf14da37)))
(pk 6 11 0x2688f90b5f2fc8c9033eb3992ee23e443878fa17dfb336db78b0cee352c4157ce33bf8fcc7863ed3b8751498e0931ea68e997fbc9c8d075b6fb))))))))))))))))))
(br 102
(br 92
(br 105
(pk 7 15 0x42e8a7c6a6959264919ba85e53e1d5c6238d71588d3ede21288d8774236ae0dddc8758c4509be21a86d36164dfb82d0b7edc21ee6f8d4621bd62cfc155f48665386fb8882c02b70779420b070639c7)
(br 117
(br 184
(pk 5 8 0x54c35570b34e1edcb771008acb73ec0284010703db85c7)
(br 174
(pk 7 15 0x7eb9913bba14856cdfc787746d60e6a6486dcc90dd82ee2dc21e083f0ad9b90f94ec70cb7314f90aba32dc1c8436afa56301fc983dc8437576719212ff797eebf45244a7ead7c7883acfa0dc9f3c9deecb5f3373c79f441896f4d2858a2f284d2aba8f3cdbe9c5)
(pk 7 12 0xee9d91b5b046ae26518bc812ca3c429facbcbd9fa77710cfddc67c25350026bbf6e5bb35e5c263db84df65bef96ed2836d629f4c97bc4d4bdb6ce261808ac3bb4eebfa4dedc466704220b8c4a363157ee28b)))
(pk 6 15 0x27e2bc864f90a62618586e0c4510639986e4079484ca64d576bc70641aa6ae17ad02ca6542021c4a17ad031ca9994511164a8f15cfc3ba3e0f5a31b6907)))
(br 105
(br 121
(pk 6 13 0x60cd999c831e2c1b177231df7c1dac45998490a9c1658ba1b8876dd774ec2315ba33655e5188491)
(br 198
(br 98
(pk 0 0 0x0)
(br 123
(pk 6 10 0x55c4367d3fb387d71ff77b70350bff6f5f1c4175ffe66158c237e9fb76cc654df9933ff035b)
(pk 7 15 0x26151f33fd3b6fe27154c2d1f9f8296c12bfc72f0c6a5b33a7f5f2ae302dc7b9ce0fb7ad9df8c5b6f114fb28f8453eab6f3fad8565631b0caa1b88e17968fa7ea9ef3ca3e525442e28f9432f8dd2c7ec0a3e670579b5bd37908f2677c5d94cfdd7a135f0253f9b629beb3)))
(br 204
(pk 7 16 0x5740e24e010b8385c1c49c0245e43b809166077b7382e5b69a6c24ca2e2aabee46771c24dd49c83e442c39a71883a4da64985b4fdc259aa76e12c1d5cc6f21104a8e9fab9bfb769878fe7b7239b9d2b693357643d99c1f0e9b57e2296d3f14714a22653e113daac69d7a8dc598fefaafb4ee451ce729f230b0e23e8d9db88dddc6e74db7e88c0d5fbd5b1b)
(br 188
(pk 5 8 0x1bee22e28d87326699be44bbd6b4b3e84b3b7)
(br 68
(pk 6 14 0x667b218efe21008baf5d1093b7471733be96d6a8c2ed34d8483cec0e69e94b79f8cfa3dc59d12260616676fb3176406d30939dbfdd3b6f4df1)
(pk 7 16 0x38dd664219b4e5b770a553f063307cdce3393364abb2fd8ccdd7f1cd94e4c90db9fc28a466ca72ae0e1c83bc835749efc76916648930e95a7eca6967bea700d261d8700d035f698cd02e717ba76ae47d5f7a6f88b51605dedbe55ff79c4e2e372ca9f19394647f7db82d945d1d3e46deb605caabb2ad57aab16336451b))))))
(br 198
(br 123
(br 186
(pk 5 9 0x1199a72eeeb2814a86c4ac8c44bec82ba8b1aff57)
(br 176
(pk 7 14 0xd3572371186ae2d5c6bdeeccddd6773f45d1f1530d628165b56cb59a22ca4dc5cd6df478d93633ab86d1f66031533abdad6bd2d9043d950db5919fb5b62e7086c5ff204ceae409a2428fda66977f7d)
(br 181
(pk 6 12 0x377172a2fef38adb34c44cea1b28260b7e9f5db1b1f5bffe089514322df5bfd199ad340f182ade95a6dfdeffa26eeb)
(br 191
(pk 6 12 0x1a22efe8e1b5a8ba0aeca257ed9cabf9fc6fa9a63268b799ca999046699ef01df44aff19a337991baf8fe33037bf64fe2fa22eeb)
(pk 7 15 0x7e34789eca77ed1ccdefca857f99a8f5f0fd3442c8fa88df4abf83510d5b2b54fc03172ad119a548dfdf6bece3ba39511909ba23fc4d955777b75986473fbebdfad4fd1514f99bdf83f5abd8ba38d1ca9c6f5111fe1bf3d88af0bf6fe9b2b6eb1b)))))
(br 117
(br 186
(pk 6 17 0xd44678617be23dc25c40da4c25015ea2a1f4502cbbfdc844424cacee39a08de7bb0503bee242c911ea4717d5a9e485c4588bba7c5d290d4df6764e433f)
(br 161
(pk 6 13 0x37eb87629c9a7e64e29b04dd322c5dee115a9b6939d88d0229a105ceb0242edcdb14c185eef888aaf8a4df117dcd)
(br 191
(pk 7 16 0x2d08a7ef4bd12796b46ac9c5241694d7436f2d9aa9a302fc98e9f75ddb114ec841e115751d0ebafe833a8e8911ad1deb1add56b6813d2d6a8c9b9ad6feef1699616df54c356484c929614cdadf6ffc8a5882d6bd14895e56db7b7f0f)
(br 201
(pk 5 12 0x6b3cbf4575ae861dab2af8816f752e8a7f36c537d27e64584e72cd65d)
(br 136
(pk 4 8 0x1ea20666390bd86fe1fbe5a294845f93)
(br 66
(pk 5 8 0x6fad15acc3214fcd62f9dc5c8b35a67e88b35182f91ecd51e2e0995)
(pk 7 14 0xa183f0b3e8e82cfbe5ba9286525a16e27d9f84179614b3f3ea396b3bceed614b5e089f753def411ecdc27107bb5fe909ad7a428fcec3ec25112149a337d3f11879697747594364326089ab2b797ee29b854c30def8df71ee2c4261b15645a0613f76f608c1061deb53f098a65276d6d4a29ddac84e75a8350d18e3dc8414c1aba369fe8df4fa38ae37a5f)))))))
(br 133
(pk 5 9 0x61ab8a65010a50ed4fac16128c24a0c52eb7)
(br 121
(br 106
(pk 6 11 0x754dc9b7c0fd431d0b2f8a527eb412706dea56f8be750d56d7d3f05a76127d4a2f8d911368f96ca5f51b4ec6e1a8b78bb7363b2d1a941364225f08909260946c5a3)
(pk 7 16 0x1ea2eee2ca120bf214df256d4bd1653a2125282895226485166ef7e95b27a2ca222954e096547ae0ce89e66c0939621ff45954e2e8ec52d1c2cee0eb8443b30d5c59f8b50a8851b30830479534a295f984ce58b05227909ebe03128c19061d957701))
(pk 7 16 0x515b128fba85db13ab4cc31d9f8b68fba88fbaadb8d63a63bfccf943b668f3b49d184eaeca23954dbf84910586cf6226f33cac1623fcae6f88af4c65b4dad1b497284e0c221ffa20f799c079427738ca64184ee7115baf89de509f8c16def88f76f5abd14378a5455058c396c62e8d89b00f75eac51f1756f897)))))
(br 194
(br 204
(br 186
(pk 6 11 0x6e9be1c24df22655a70b3b8482595a370985447ad4501270b2a7b1d58eb7501f85955883b94fff)
(br 181
(pk 7 14 0x26d68e84ee707c031d57175839caeb6968137116390fc7427738124563aff85d2b7f6b02474ddd6720c1706e7afa32a608b8a7c821eeb8ff63bfff4811114b8a969580dadc601915b4b4f9f5c7f87)
(br 201
(pk 5 12 0x655a69da55ab8dce1383ed65aaac277383ed68cd615ca9ffe289f1fba6454dfff6b63)
(br 176
(pk 7 16 0xb598b8eaad95a66fa7c5eead5a76af42e44741831e0af5a6b5669b12192ab5e707c27047b8d29c35eac4760965335edd647c3760ac4272389204fa8fb937daea7c06ae2254b375ab300c619ddf112e8cd3654d83ed64fa332d5cec2e3a46816d49dda5a7d2825ac7d723971209558a7c2773ff)
(pk 6 18 0x11c2cfa49b7d911e8a76471053b69d98fa160b1d5a9b09a599054f2daedab18ee2fd0b105a72c5bf23daa7dfb0b82427105acf7582bda5822e7712ad2cb1ff)))))
(br 112
(pk 7 12 0x71572d4fe46c97114588cdf8a552c47bc28b5c9bc49d947506e3b1ee058a2336bd8e0551fa38ec201bf5fc1797b9fd95faab6fcd0283120357c2773a31fd57d427739d5b)
(br 176
(pk 7 15 0x7766a04477d1a3af4e223d7adf69c415a8b24c44529c78e91f1d7112094095263bc2638d6deb333911c0848b1c6d744347e6602538f60efb916ff6d38d744338f4ee4e38251f0ed5f28eeca0c75a6e2466fc9340a3f0dce3dbe23c27bed044f66fc4347e2ab74768226ed2b51045a7e0ec4e9f73ff)
(br 181
(pk 6 13 0x6f7103f23695bca26b0704a7613b9d96dc89a7c3a23add41844b41fb29f69cfacdcbfaf875d53e0739b78c4db3eeb5a85747ba2909dce3a027945ff)
(br 180
(pk 6 13 0x42fa5b9f41c2a52635aeb0ceb95d4b7d1498c1ed013073eb4eea08212ecb9b6c673badb80f6e44ea750f256503bd65231daff)
(pk 7 18 0x194131bf9232cd2e82fd99aefe1b9c29faa769fdd4cccad45d0aa7e3ef03b587d6f5aa37135aa6777160a063ffd1a4e8c4ef8253b73b292185f50c5445cb9dd594fffb705dfe35ef9bd3b1d1cc2773bab283a7ffdbc940775324b3843962e8869f5b9ff75a08f0c39d2b2e6eb18e64bffe19472fe4323dacd8c0bea1abb36eb4b46b5a5590883a397ff97e9f7b))))))
(br 124
(pk 6 14 0x1ea2ab33a042cf655db024e166e830958eb6573921852c9d2bee02656d6544b2234cabd83b7cc137c08767d35d2c2417340f5da7faa180e5f00a4c45fa8fabb4e76cc1f)
(br 184
(br 188
(pk 0 0 0x0)
(br 204
(pk 6 14 0x1099bffe155cb9fc39685b933820f751e34abdafd071059d9c703a8f6fa7c0cb4f8a28c885b3b7047ecddc6155cc4c30b8f688d3629b491d637f0f)
(pk 7 18 0xd756aeacdff7c7180710eb984384479841f41017f2bb8c1c371ee82d4e821b9c202fec9d8f58d74cd5f10ce115153e5515a9a2209cad9d4105a72a155d430710d93b3c7b4bf3a83e03e54b8292b9411fe2ee4295ab4acc11e70dafe0e61eb1f41da7750affb769126538b9cb8caadda6b8b)))
(br 94
(pk 6 14 0xb0ca676b79132d61ade42d92a35b2b4c443b05117095b41330c1d3f1c223ae734decdf9860395194899662d53b7)
(br 64
(br 142
(pk 0 0 0x0)
(br 186
(pk 5 12 0x12b02d3b063a2ac8b92a030e14a1bee30667efd1374191af714d53dfae60988388b3)
(br 68
(pk 5 12 0x38cd655eb8d6b94ec0c1ff8e8a9cd30365331ca6c532998cc5539519ccc3f76f)
(pk 7 16 0x2c84dadbe6b397f19af9ac8de43923061dbcf4473652586e01bbff793105bcb7ec06637733c3eb9a54d862cb5c5472e765084d5fa26204cd4ca3139166510c5b4d64adddac5f641d169ef7413ee8f86ecb68ef6988ed8c4cfddbebb319854733f98813067f026011d82bab11ceb87))))
(br 174
(br 68
(pk 6 12 0x770c36f8b98aac8db5583bfc08370495261d0c67a78217c24735bb2b7805fcdeab0a12c95b805fcc44ff569cc9c9699f70dca9067440c127157197173076612dd)
(br 75
(pk 7 16 0x35818b14a1dc1ac4251443b077f14a1b9ace432545b2b387532cc5622a08385b4bf830ef5821b3b195f0b71a863a294c30efc9e47906d30764e0b3304071f571dcc1f7bf4f85831deef20bc916d)
(br 117
(pk 6 13 0x6b5e165739e4f62f8b8569b2f70dca189036cc904bb6c92a098c4c32d6b3ec3e09d5dcc82cbf0723eae0f3ef6010edba0a350b3cbd839d)
(br 180
(pk 7 15 0xfe17396b54169c10ec1744d1bca86d6d21db2986741746eeca0e14706b9ba66bab4c6bfe5f8b9ac5c53a6ef18cefe14b6bc8e595adfc5571ec0a55728b84c02ca32ca8c6d2dfef21283)
(pk 7 18 0x35bfa86813ad379b4dd17390e8ac4744e1ad4cbd27d7680a4e132af8207e12758f73066f58e6e7b53e6f655a14bd7c0777d62bc3ac5ddde5a76a7dd78c02bdff6129c78bb2465dae47f3599dfca9b4383)))))
(pk 5 12 0x6fc542dfb1c302830efbb5ab99ff477e8a051efb3b7))))))))))
(br 198
(br 186
(br 142
(pk 5 12 0xe453bc28d5acbcfd1c83aa7f5517e6a3279d2799ab1372f148eb3)
(br 117
(pk 6 10 0x33dc2f42de3efea7bcd5204bb56a45fae9e39174bdba8c43e7e20ba2cd126f4f151ad3ddd0b09d4a7ecd46f22e9d)
(pk 7 17 0x9321ecbfc8487b7c45922bbbbca7b287b4a9fb26aaf2a6e2ae8177d6055e62fab95d03dc68e9b287ff1563501f5d943c2d57266850d9789bae8aad3fd69f55a77605de222efac488feb90a6c8799576b199f54752146abdd5cb78735de7fd195c6467067881c1d65727e0dd88576336ed0f4fd789fd721d6fe8c028e67d7f53f3af2e9d)))
(br 200
(br 108
(br 136
(pk 4 9 0xc8d7e17f7ec4b0a60f06a6164a9c6c3)
(br 188
(pk 5 9 0x2eda4c2321a0bac2a68c22e9f4b7f0d941b3c3396d901b8b44cc6434a5bea795)
(br 116
(pk 7 14 0x2a9981f33060ddfe6c8ea3c2991134554a6fb95464c7cc1336b64c2d20c33755cd1fd32ec3769bfcd9767f06539d2fba138ef7f86173136d7557128d9265449c7ee61b2c9c34c11d1ee5)
(br 206
(pk 7 16 0x65ce18e02a965e5b6b38436c3737f6b04d9e2258d632d90d44bdad9e23bf33b37730880f1966726e2d75f351346b33a8673a4ab61d6f209bdad8d9477ecf41eb412db8919f8b6170dd964e9f61)
(br 76
(pk 6 15 0x8e14ccf632cd44b71072ded74ef56ee6796fe81b6e251bdad7a5383b10e45c1a86668d912c17147e83715b1a5fc1a868cd5946cc3)
(br 66
(pk 5 10 0x1760d62618e8618f4530bf8bfc31c591863d338a611517f816569)
(br 176
(pk 7 15 0xfde0994379b40aa8c9c2745b12e20b9d3933710924ba62a896c6c45fb3377bc0baa8d8a4d130c889a93388e8aafcb4fc6cc328f7191e5b8eb17093eef0b8ab1b28987de7626d84a04196d9c37e1b0bd5831346b06250261a33b918a3c1a86676526657b37e26ff)
(pk 6 11 0xfaafef7ea966882e984fa366882356cad82e8a5954b347787ee8d152c535457ab7e3cca3d3dc70bee97691b06ea3ddcd9324ed25ec9d3f4b174d1630f45d4767))))))))
(pk 6 13 0x8f2783539009eaf78cde153c6c4f0a7952efd845f08cb4986a77e5fa8f4ac1a2e23c6c55fb3dff))
(br 136
(br 92
(pk 5 8 0x15330e941407b85c34fa101e61ab857999353ccca7bf67ec3579994f88a1361c7)
(br 117
(pk 6 14 0x3243d1aa9ec5840836c1a04c155370a138e3867030be59aa9ac8282412df0edbf04c4d7b43c06db8629547b0ed)
(br 89
(pk 6 15 0xa6a38577f9337edf06853547646103d5c8f0f9e420e14db23094a29b758d72642fe355f95d3e8e2a41fb528881301aa6a7c4426d66af757b)
(pk 7 13 0x8784a3213db41308ca8f9e57738be9ea6a3af19214726ddd555c3bd6775891e6da6bf8c27c72110eb2fca986447081654e1cf5715f4ff739d9a2247629b49578849f5ea893ae42d6216b30ed478793cbc5f7f1aafc2a61a9b92a7))))
(br 188
(br 180
(br 117
(pk 6 13 0x19c6321f5056a296bfa07bb4b31c4aa82af81b6f85e7c4abf30950b84bb9c487599d788942a1b69174652dfab5174e5cf14efbc6a4f6f156300a6e499cb5df5)
(br 206
(pk 6 15 0x2faaf11d75de11297fbe68ad15d5bfb9be8c52d5052197fbc8c6cb83d2eb5c5845b93ac556523770bf88ebedbe5d6cf)
(br 116
(pk 6 14 0xb45cabaa3f55754ab2f5ddbdc5fa673a1ebb21462ad587d81d575fd4990e69bc17570329d267a3791e01d2d52baed19094db453adea9b83d6510a9eac15bcc26881fe9d)
(pk 7 14 0x196a9cef32aacaaafbfdc7271ab763a33bb8d46787aeed05bf2d0f07ad690bf5c9b89b8db357804cbd52f9d5cb8365535ce5783626aed0a30a5bf6252ddaaa55695d90a31dd6572f5fa0f156c9146c39c51b57755da339ce5be5703e1ebb0b8cb0130b4da29c87aadfa6169b758575a5d76295d768c145fd6bedb))))
(br 206
(pk 7 13 0x4e478bdaf88a5b85e5b8bdf9f472b63619616c6d3fee6484e32d97897194f29dfa9f93f68b09c4e12d8309ac260696c65b8973083dd645cb6ead11c4bbabec9417def7e7d327580d2e9f55cecb47826808138d98678e8b23549b886b3)
(br 124
(pk 6 10 0xe6337d04e24b6d6499c29f81fdc4d16c786c93af4e58ae7d2dc7c5c02c96a3eeb177787db661)
(br 76
(pk 6 9 0x4246350b8e51a56b16946d5c12ca657573cf06c65f726c25ce8c1b30da50fd6a70cb572431a978a69eb6c6c32d4d61b3)
(br 117
(pk 6 14 0x1df8a65f8242931b6504e5e42cb251bdd1651bad480451afa242ca3eb2baba29bbf678c37c232ce1f3)
(br 75
(pk 6 10 0x1b43c569753e1bb96a8faaeabacf06cce745573d189eef5f0112557eedd7296a673967d5e8cad5563692eb)
(pk 7 17 0x659845e33acb7e6ae055b67d2db9698e84ee716f291978c27dd6af252a9091d551dfad54b17eec935d3bf4096ce8b2abd655cec12bb09c5d19933e36325b30a4c8c0f5710954f0d95d16b929251a5f75d07eafad54b2d87d5e469bbf46cd21daec84bfbcf)))))))
(br 184
(br 92
(pk 7 15 0x24af3338506dce6779a4b6d8253c128cce054f47ce9b8aff986c2a4a673799d5da3dc9e0133adb3cc297e8baa0db61eebf4bdd107b83cdeee362c0a6662adb33aba785f78e3cc0cb2ea8bf41e4f05148535475733743a2e73df8c2ebf4fa14dd1b73829f42e4ae2b6053ee3464bfa47e5b2923b3ab82de3d4b2d8b8df50537e1cb3ea966ffcc3d16d715735)
(br 202
(pk 6 9 0xc9c3d027e664e9b95d1ff5147ab8a6b68efe63ccbcf1a4e5faabbf8b2cb799c66692b8e4e13ba8d5bf)
(br 124
(pk 5 10 0xacdbf56c2b2515496bc39feee39c9ceeff2b008b6c9c364593697)
(br 112
(br 117
(pk 5 9 0x229e1692bcc72d1c293ca46a540bbbc5851b2f15fa93767)
(pk 7 14 0x26eae6716d831181aa8bf56c1e11e3513dbd6ca4ce54b4fd3aafd4aef36f339be9e23c440dfa0f1be9657b9953cb655948baae3f51d6c276f39efc6173ea3f54bde67eee7af85e13b7b2daae0f8a16d1f06af80647b88eb85239573e92c5c94237f145b7716f8f4157c2a28fc2a8c531044daad250609d1ef3796e78b1b))
(pk 6 11 0xa8e72e8a9f7cc2a7d73ada4ab6ed0b9999badf89eb69f1b05d71bf278df71567998fa731f5e6688b1ec94f30d99ab83c2e9)))))
(br 202
(br 230
(pk 5 11 0x717ec68f7363fe9e7099cdee2cd659c41c3dcd786674f67f66f7f90c1e1ff14b89abcc5)
(br 224
(pk 3 4 0xb6dfbaef3)
(br 112
(pk 6 11 0xb4fb648b76d1eb82ce30aa5c4be233c5afc2ffbadb26e0b79da8e6453d2d618160f47069c484d5c1171ee29b51c7711168e8cc8a476335)
(br 116
(pk 6 13 0x55ae426b54e0a75c9b974ae228c55d77e9fc9b8897455215bf5cca35f81e0b15d4e469b14160f060b26ef303ebe35d47b43045b53701fd7fd66154ba675ccf1)
(pk 7 17 0x928b03c165440981c228b7fb8ce53d5ae2cfda4303c3732980f5751ec93bf6d6efc426e2dc5fb148c93d77172f1e6b68478d417690a32d1bf5c0f1615ded479af1b8ff28f3510199904e3b53859143aabe64ffb486355fd70c9394ecdc67bae23686817ba6a458d46f5a2d4e16b24f1c6a2d199ae5a693507db61c68e167a84cfe2f57ccc7a75ff683cbff3)))))
(br 196
(br 206
(br 212
(pk 3 7 0x3d8b9986a7d3e43)
(pk 7 16 0x851cdd7bf3fa6cf84e111f5f7ecf7fc768af8d5fb26ffc1f647f8356b3969cfbf5e18cb42ebffdd4eb23ad682f7f3c637bf3cb1ada3acc2812b52bfe03de472f4092ba65bd36127bdc959db01b9d9c2c7464773bf429098973c2f455d73adcd504b625b787706edc74647738973c0b3d673baf7f6be0b3a8eb7a798d693dbc36e3b32e2d177ea78b61))
(br 74
(br 212
(pk 2 3 0x5e434f)
(br 187
(pk 5 10 0xfef2c8f349a6ae38b9984cf65a4abd7e8c9117c2ee642b2d7349423d7afd77160f)
(pk 7 14 0x9e5dad697a0f83aabbdfe3e07d90bb2af3cb14eabaa723bac5a6123dfb3c1e75192add41e1415ca7ff8435477596a3b2ba8b42d762acbf2cdd9fc619069e4f6fd3ffb112f18e1194e4b9559abc3bacaacd1a99e0f17dc26d9791e29b8c52d074bb597a7994e7f9dbee0f691725)))
(pk 7 17 0xd0484cc3534cc5312ed47551bc2f43e591dc36aab382f676f01e29b86d0197ee14d1c111664dfa3972be163a61a110ad2d61b346392bf6874bf078a634859842daabe5ba9d6473255be17ec33641874d7ed9698e25dadf97e32bb34aeed07cf118027b1520f4711978df99a7c4b00f16e315efc30c2e8d3b6907b1b58dfc7f2ed357f)))
(br 204
(br 101
(br 117
(pk 6 11 0x583f5a84dd6dab4993b987e295c2ed2d62d6fe9682d768eb5146c57d5c365dac699b629da1a5a858bbb7582d1c563)
(pk 7 16 0x14e59a2bbb457757f2e5ebb009d24c658a54ac2b914d02a6c2532cbb5b4aec88542758aac2a1f750edcd6d761f751b07dd571d751b0933b9d765db4ae73199c5af1deed36eae42ec6c010a2ed179d15d60c1b077b9af08b1098a8c6b53e8d81b90ef6a38d8a986bbd6a701af5fa5885c5b4b38fe9f5e5eb9d54bb18c3570b2bba97f67581b775f))
(br 76
(pk 7 13 0x307fbb851705d5ffeef55ce7c2222e15c95026670bc28dbf62ecc395764071dcee25773b88a7539575eb2b9dc56c7b4080eb9862ae3acd28e647960d4369ab91cb94e2f71826906cc00fcb11e44ad7d9ed)
(br 121
(pk 7 15 0x19ec47b2d29f5dd700c7ae27b095b1cb476301eae03d0951decdcccdd8a4732fe023fab9cb3e8d97853671fec95b4bb055b66100b49dd4d64a689b598cb499a767b0b2dbeab47fe5e1592d8905ee5a29bb2ec06a95c7532ee0157b4a86f834aca2b6bb23ad322a6c14b6ae2a1f9d)
(br 161
(pk 7 14 0xbdd44b0a805d5682e545aab7a6eb9c4dae122aad5e0ff8bb5e1794ffdc80403725f6b29fb3357b8b0bc255ca80ecb15c20f77eff035d9ded19657eddea8baf8c8a47eca20b9456e62804bbaa5a5dabd59db3)
(br 106
(br 123
(pk 6 12 0x17a2771cfaaf98f2130a9f7f4d1081ee5ec8c8967172c58222ca73045c7a5be38e08c7157133a6c616c54fa77315224ddc45bf653903c6645)
(br 99
(pk 6 13 0xbfae16aaa3ddf2eca0fc194e3baf65e32b8aebc4d6506e332d58faeab42752d97f56c268bdcec8a9f)
(pk 7 14 0x5c2f74b86c4126e2c5ae759622fd031e2d5f2a5c0c78b52457f1cd116af69717d16b9d7b8b206d1d1f4daaeaba873396ea3bfca1568825963b4da5ea56653603eee70f59a9f3ec73aabd8c089ec2ebea8b4f87dd64e64e44529eed7ec13f19ce5e8fc3757645)))
(pk 7 13 0xd6d4b5d9ec44ab4db344976986649387dddf2e26d701315055e3ccea80c4978e7ecae665fe582d93a5638f968e92738912e7977601e9f1b472fbb8226a4deed00d9a17571653af0580598e60fb29d))))))
(br 92
(br 76
(pk 4 9 0x1f72182a6d9a5b3267557b4f)
(br 124
(pk 6 11 0xe733134ca7756a4b8ac9178592eed2af3b9dc500b59cfe89bb2a132a3e737b55a66689)
(br 44
(br 75
(pk 6 12 0x34ad23d5716645eea3edd59556759a5acc28b26acf6f0425bddbc583d9c6e8ae2d69914024f0a6281b9e094cc26d07a3)
(pk 7 13 0x1bb52b0962ccb24373e1bba116aabbaf09059d393228e49f54ee74046e8bc500814022c1e8c2385a4b12b4bdd824f15c59dfb4127c7ee4f0fa2c1e8cc8a0102c1ececc6ff862f1d0666ea3ec0cd1096b692f7320e83336f2d17999d57ee645e3))
(br 34
(pk 6 15 0x1f71b571e93777e3524accc031f85dad33b9ad96d1705f8d6cd632c773f70611fbaf66746672a199d565e06d884cee1752e897abf71451836ae46675583756a5ec6a59)
(br 176
(br 172
(pk 5 7 0x38412af218d8a22e4f06d8e61d3456a5b70a1)
(br 91
(pk 6 12 0xf86667b11408ae9eb625691d5516ea442288b8bfa3c478bf38c36e89c6aba5fd93cbff1ebdd14ce899a7da520c7012bce9caa8b8bc5cfd0d9ecbeab9ce4c36995c48b3d)
(pk 7 16 0x9e0b6fb432ce816afaccedf553e35849e908fdaaf58bf19a0a7c02e7390e8da5fadbce4f4241684b45c8518304e11eae6eaf5cede2d23d7b563a9c7ec658b4f9f64f0874e4b53ff6859c7c27d099c7e06dc2ea4bc9e42127a2d37075bea9379953f59acef1a7cded6095e4746210b14437171a92fe7835b)))
(pk 7 20 0x16fd8964d87a2170ce86ea4aee745d9a7769aab345cab3ab9f181b8b231a69b7391a175648a4559dea4cb199dbd9a05b799e3d5538eed3b59a2e46aa02d6a9c5d54b18c97fae8ea2d6fe96ced7c0b24baddc4b05896cb1ed66918b9920b5a7a75541874b4cbf6672fe3b7d9cf))))))
(br 155
(pk 7 14 0x1bd95acbcf7fc9e7b332f4dbf4e8d75e7c1d6b8197b28ffc38d6c92b19c984ded13583e72e7209ac5e7206b67f6f396316c826f68fed92a1feb8c9cac08ffadbd5c1b2e21a571fc23d24e6fff6cb2cf15ff603ed7fbe30ea9d3cc9de5ba2cc4f06b5bfb52af1d3339065e9374f33b516d)
(br 121
(br 222
(pk 6 9 0x1b30cdfd1e6a2cbf43a7d095532a68543703c4b175a6d0c95691f57aee6cafd1b0a83ff8b)
(br 123
(pk 7 13 0xd535c4cc3d5598c76186a18765f5d57b80d2177197962daff023b8adaea5fe7675712382f72f1d96bfc0d89f0ddcbc2f2ff8d701bfdd6066c11f6454734a3bf6d4fb68319ab95d2b7f10916f8b2b99ed1a4faeaccbc1a3)
(br 99
(pk 7 15 0xeec8479957d0229c67bda338ed747f4f5e32e329edf1e513aa6ccba082d255a8e1752feb56305ad45e329d0267827f4081a6c4f8d8529d951ed0fc5d256df5afe217f554d8b26ccc1a319885fcc94f16bffd)
(br 105
(pk 7 13 0x2d6b499d7234f05b11c6b9195d629e712fc03025e33a7cdfc3fd82ef111695b1996a3b04cd0918854f1f205c65388b891908f7b82af1e67475b1658b2cb55cdb2df1ec611a397e92957eebe9f1aeaac6ca5bc78bac69eafef16df49f474fb514e6671b5159)
(br 117
(pk 6 12 0xb51e42e264e2333cd2658ed2d0b0ab547dc38ef84f5ccea182750d1c09dd437560cec149f6d752b95d7fa502d1c578f75e30cb8fbaeea3e7dde0c32d369d6ee89)
(pk 7 17 0x7d3899d7a5e83f8959395d8d6292b233c716aea367d6f49403ce17731b33b22cee6181332ae0b32c957e8a4acb3c7b13c6d5c18cea719195e896c6677e9eebee21a32023ab79fc03c5dc5b92b25470b8c0fcae708883cd7656462437ec2778f5ab85fd4ec858a0a8eea2783447b81e92e929))))))
(br 76
(br 108
(pk 7 15 0x12c5c19a7609b86fed205c9dfd3dfb8e25b7e494796296dd55f3e89f366627b7b3fd96c245e250bd8b2360bcc36fc455dfcab1fde3ddf85ec43f57c6c58abe37268ec89684c17534c31433b528a8efecbd992324f5d2b1445939ef885c57fe71852db91702b3b365c43af19cb2f33fda4a708d828cd08f2fb90a3fee795)
(pk 6 14 0x2be03fc626c0ff1ef9ec19d0365d5f7871974f9ec0653a7cf61578d95ccb0b94ee322fd8ce86a81bfe2e577f01bbd5df723386dbc28ab5c5dbc17bbdb3))
(br 116
(br 124
(pk 6 13 0x26ea954572e657957f42f56439a194babd52f0bd8357f484181a2549bad5fa0614bd521ee2fd333)
(br 194
(br 212
(pk 7 13 0x1998884e498d499a3f0dc47d7210b8b6dd1ccc62a8c5530f39d1e5b3c2e7aaca3f45d322bb12829e749953a8dc18f318bba5fe00d56b6fdef99990b7e58a59511a911e6a264e3555f128479eb4a2c738be352b71fc7)
(br 195
(pk 5 12 0x4bb5bf48151fa9bbedee700ca8b2e7385987a8c6118b6825cc2ccefc5b0bfb)
(pk 7 15 0x1a096c894894e1be15aef6d8510ba299e90c862c18f05a96c63ec94b64b3bf1a0bcb5b5a9cb0bfb1a89dc2a2faa8bb7fcff6db6078df68b51f55d507c60babf88da8ff09ec86796398441f6f33750ba7363495df8deea2e646dfd9540dc624aeee7933a7774598ac8c854e75f744b5b16c223f386632580c5047fc2669ddbf7ca8a5956626ee32f309785be4871ca92c597)))
(br 187
(pk 7 15 0x17be17eda6431d68fb56d74a4645217e656bb71fc787a04ee7555f1cb82d92a68e6b51b185b212f8e7d5aab6ba6726e689919577395d82d2aa2c77f6b1d9611e92bb8bf3ec7fd)
(br 117
(pk 5 9 0x4669b51cb4bf01e8d8e960b39dded2096afa534b82e4393b485c540f16b525fd)
(br 99
(pk 6 13 0x168cf509d94931e90ad65308ba2f7546775e1754edbc2765e31848c7db7fa975538aa454d12ffa2c4749416c664ad15782e7aaf36460b8b5bfa7ec2e1d9916b7b83)
(pk 7 15 0x23575ad2cadeaa175a9db283d0a258a65d6b4d5ee32d27f5397e9807971e908422ba616fa4c7adf54b4ab8dec85693f986aa9f340bd532750bd516439a17ad50c1fabdccba7c61f42fc3650b6676091c2d8d7bf4377707a8e2d2b76cbd50b991cebdfa2f34198f552517eaeb9d928cdfd42e5b1c0b3fad8e66ab35a64246b9815964f3abcd83))))))
(br 101
(br 89
(pk 7 13 0x60a6cc132275882d3e23953bd41664aab61f18c29bed5d0a7d0b9d73ba908b095e75217202716afa39514d475e972fc84c8cdd2be8a57cc83f0090b38e8b7ab8b5356fe82b1b3)
(pk 7 14 0x19275335ba138e65cee14fe15c8ceeb9abda450ff9686c283e5b374b9d5781b2e2f55b9cd052b90af3b5494b50cce2e854112e2690ad146c322da8b59c843f0ce2c456fe9bc2b1b319ce4846721036c99c0f50d3ffc88b59d9d7c674f9bcaea1b9ffb4b2459fc299daa7))
(br 91
(br 161
(pk 6 13 0x1129ccb973ff095a7faa37c5ebb30b50b22e25adbaf821b5545abf024f87373b48b97da12fe392d56ccea83)
(br 108
(br 83
(pk 6 14 0x1c40eab4c25d4ab0bb8b9756305593d8a406fd105c8361603153352c0f5598c734991136a8a32708a500b4ef)
(pk 7 16 0x1a672123aea5e2f09134f647ec93b270b37ce45d927dec18e3674c51a7f0dd42778733d84ba9c8f64721134f60da62853be86611432acc2de0f834dfc317895b0bdc7f8e562e2d33302a3bab933e884b23b1bdc80d7e9028baab0ed91701))
(pk 7 17 0x636f055dcd958d7ad2d13f4bf71145d33457d4355b7b34fb09dce67c6b8bd6624b8b6ce3025c84642a2b9558de5dfc1d50b9d1946c4dcbad37e80d9554e58caed300693df174f75d9aa8e8ee668b7eb877ce39331129c9a2af0c6c93e06125c1a2a3c57572bc09c9589a0fd6ce33448455e741beb77a65365ced9ed7d50a85d5484bf159c7)))
(br 115
(br 140
(pk 0 0 0x0)
(br 191
(pk 6 13 0x2c59a3a334ce65c84ee75517221a2677385ce6ca2c26888f45f576418d21e81e5c07b9344582cfb57645f8dd7c64a3cc833c7d7c36a701af525e3)
(pk 7 13 0x334552ae7221532328b698f5fb1be302e722e39a21b335f1be748fb4da76c8db75698b5ac8319a258bb28b05c5ad06ce15cbd2ee72ff7c844d5a2ce7645185a5a085cf672d233d517a504db91d06d2b2eb9c595cf76ad87d169b807beb4f71fb1)))
(br 117
(pk 5 9 0x4955683668b7055d1f1705cfb82ea0c745a8ff11d3745c4ef)
(br 161
(pk 5 12 0x237afd1eb9fe276e45ea9944b9dd45817b4b68fb9097f757383)
(br 106
(pk 7 15 0x1c59ae303aaae57ea3a2d3e17699909cca64485c1795d4752eaf1d8c657512063a1ec5f88189d6c0e60d43739757558125f28ad36847c5e687117aeca2c0b8e4b3afecbf174e2aee3fd5b0b68556108bcd23b88ba674d8c572e5f8cb7aaafdd26451a954347c5a56ab28653e9cdb9)
(pk 6 14 0x1aad1f66d5571d75305d5c806af371c021cb3cb1a3c58fa2fd06ca4744e166565534d570474245b47d129f42427718ed520e60cf62971cec2c50277565a45c06d))))))))))))))))))))
(br 202
(br 204
(br 172
(pk 3 7 0x18c6ce1b5e56e01)
(br 124
(pk 0 0 0x0)
(br 230
(pk 4 7 0x1acd11a3535b6fdb4e1b)
(br 194
(pk 5 10 0x175715beb4b46ba93026fe44d7af768a34ad2fdb41d8c44ad2b5d14bc7)
(pk 7 17 0x720d6b578ffc03313195f57f1e053475de65e1bd8d44c758ce89b4f943d0257f1d982ae460b0662e45523fdc255d3f3130d9da0340d1d739db14855769c5ff8ef2bf0098c6e35b9099103b58ccc367b40276f985aa26d6426636f98e4b00110c2ed5bbcd4cb6c7979909806d2d0e61c71ea7e16c219de65708dafd145b6ad3a36bb1cb9c663333eaa60f)))))
(br 194
(br 180
(br 196
(pk 7 17 0x32ab3dce2882b927e5b41cc1f47ea972d45598eefdaacd69af3b8199ad4493c2adb263c5316cf4edbd9630983e65408183face853278cb13425ac76dea47ea58b80f14079db299d6f0cbed965b76a6952c0f5af5460e655e89e47b2af56af19fd2a89a8b4ba8aaf428c783ff)
(br 106
(pk 6 17 0xff78f752576d36c52b2ca9bc2bacd3e539fd34e322e9f64abd7a1fb255ee9478c262f1acaafd1faf463cbc339231734ebd5ae91514b6d1f8faedacb2a14b0a6e26d8a4a87)
(br 101
(pk 6 11 0x10ad0ea6d534db33d40f5a96d95c9efa575854c19e2e07eaa2fd3aab39de69648ead1a5439e44acd9b5ce4134be4dd3cdf09aebca58a6d28fc21b4a8e5c5)
(br 116
(pk 7 15 0x9b12555239da2fdc84eabc0ed1ed55065526c0c877babb8557a899f5252918f19e7029bc3065aabdc5c51990e68299259fda0ec451d7e98753acaa4a9f9bd556b5baa9c1547fd6626e3e23db754bb837381d8199de18ba2e29d)
(pk 7 14 0xaeaa54b14a2504a25ea395522909752f8297e975bbca9ac14b5b3711755ea95d4b0a9ad3b77aeb099ac54a547de1921976d2a82a8e076abeb6f71726b558c14945deebccce8540865369ee8e5c5)))))
(br 112
(pk 5 10 0x13c0c0614cd1fdafd35dde5740a781cd838df47fbcc6b42a3)
(br 116
(pk 6 11 0x2d147955bfb66e036406226964efafd1f8fd91e0629d4742af85d47b6f987da13cccb498ed01a36da4c98d5eab348fceb3)
(pk 7 14 0x1e3c373275b1abbf63f8fb6aaeb1efd8cfaaa46dee591fd2b3d86afc731f9ddfc3757140e76c7d869eff81a0f1f94b3e8a5db3232fe8feb063dc9ad3bcaea6b115961c6486face5d51dbe611ef0a322885ae327ec5b4b4743b3))))
(br 124
(pk 4 9 0x7dfe5e153ca98626e1c559529)
(br 112
(pk 7 14 0x278371bf88a7e2c4b02e7b8d5c9e8f98ff40922e322657caab839b5a38c54d76bfdcb74e283828375525a0dce3981aeeaa4ed7c1d182882defd5a2d7b84b2b4eea46440d9c7fb51f97e65bf37035130500b3b7a7855db3bab97b740c0bdc240ebe8c16ed805026f0a8cbc1a759c7)
(br 159
(br 99
(pk 6 14 0x36b69ff575e2264b570555f5bc877dcae2da558827fd6cbe62f6579afc12d5d13d61e380e9f8a5bca8af8a10cbf35de1985bc1e38bad22caef20ef308ef685a45b3)
(br 117
(pk 5 11 0x501dac5abd5798f257c629f8ab500d77487c949d42ad4c3f305086c6cb1ed)
(br 93
(pk 4 8 0x8f5eb7c2c1fff1fcbc5d56f)
(br 87
(pk 5 11 0x3ab9bc2ab8bad22c3fbb86ed3cdc47ccb37d6f2ef8257eacb1ed)
(pk 7 19 0x35b48b06ff0704382575e7201877be1383853b7c184e1d83eba028a4c4183bf87624e09c1f68baf70e41bcbaced02652f3cb58ec2775b10bdfef23b64b484fa71ed6f1697c70b796f16a14a7320d8ed2afacae06de81b1286dfa61020eb509ed3dc7178a6dc1f6f6bee3599795cddd62d3571c839dd5)))))
(br 117
(br 99
(pk 5 10 0x1ec2a14bc659ed6f5de60e6f0a68fdc5f3f102551cc303da41d08b)
(br 184
(pk 5 9 0x9b82ed2fcdf81e0a81eb569175c1f443b485a56e1c0387d8f838e436adfcd53)
(br 105
(pk 6 14 0x84ea41cdf5e2514ba29e575ae8a7e916075a9faf344aa1b053d6b9eeeb29434f5773b263e5ab1c701ee88d3c4af35bddd6f8f6b5be5fa7d72ba767d84c7c8ec7a5)
(br 97
(pk 5 10 0x642da215e2fc7863adcb728ae420e3edf)
(pk 7 19 0x632d439957738e1b483b24580a429530c1ed2b979d42da1079d82a1c7e3969f617b9c27ae290750c95d524f7dc7cb77c5b2f70435302aee652e78956a4c7c7b42d21145f5f8e756f57c2adf4a337e2b882b576cd3bc878ec60c8eea5e110f52e8a39d88f6b2c08155cb5577516df479a1e42bcd5cc38f6adca99db6699b132f50eeea3d3)))))
(br 89
(br 105
(pk 7 16 0x1fc6223074f7d14a7ede076b551f3cc97adcee695fa295eab21071d0a5fa7d55b7b08b378393c2b690f97703d769ebe2157076f7b8e3f71c464fd6cf5b838bd23067835dc8728b594505695bdab9)
(br 99
(pk 7 12 0x4fca592b66e7bb7792fc6b65ffbc2368b7adc58e0a33c2b7ad169441fff34a7ab9fcbc3f03f591dada592b53d368c5864a573cf6f2153c78b6bccb4273fcdbcd1c7031feb63b48baf9691d8c633df987)
(pk 7 17 0xaf8555b4e390f3ff3f829e6630b5f0a99c2fed9b989aeb4aee6366ea705428c7f6d118f29fb4955352c2f483da4f0c61d858ecdc0bfc0bcea5bc98d4eedb4dabce7d3099b029fcf1e0f909964cf2be157aaf9e3b4b7a31ddfb0b1509616b98bc32930ad626157707cde3a4bac326b175da61361d8a7d8f6b9)))
(br 180
(br 106
(pk 7 14 0x155bd9dfa290ceb070c79cb796b79c91331ef35e9f5132266e61b99538fa9fe9e38675e94e70cf0aa5667d65e19677eb901fbb652898c793fd2f2bf08d7b2b59c88f211cda2e823c856951eb491085f6df11395aa7140f)
(br 101
(pk 6 13 0x2dc8d51d5529e5ba7b58ade54c303c8ed213cc4e84b9c848ed2fb5e720e37ccb257839cd535c22fd0dcfa4d8a70dce179f76b3915a6d)
(pk 7 13 0x15409860ed21785393e95691f5bc29e6381e076f53d54234daf2b76f2abc9cb7a9eb85e0e735dbd54e6879951eb4da4f3953e985eeb2f7769b5cecd122bcf01f2b1da44fb7a981f141c2f2a14b7495edd4340eb2d2e8a1cf34a390aa9a6d10aaad2ef76f076b539d)))
(pk 7 16 0x14b44d5369c4f3ca79c3a607ee1368fee4272f466f8f2fd86e547a0f697e6f81ed9d81deda7aa335621206b9fede059b03acb50d19ade639b9dd6c5a62112139a612bdcb699a5f8a472cd633a8483f76e6d796a261cd3c7a0ffb753b83e9c0fe45eb5ad92a3c1cdcce8855c63774dab8f5a7b444ca852fcb547b25e41cdcced553c7)))))))))
(br 194
(br 204
(br 101
(br 112
(pk 6 12 0x1d5b23b48ab114b8ea6a26fed244b547ddcc82a4272afd5ead56c141556b6c6ea0c8e5b693ab49783af8c157d381eb554ccb3)
(br 206
(pk 7 10 0x6b1d0dd3b73bcc5e722c5bef89a5b96dae5742eb8b669d65a86afaccc72eaa59986d85b4a58ea8f4b16d7de713333eeb226b54b54cfa1152c75533e952b64712d3eae6a277ea9db87)
(pk 7 16 0x75888998b157d6aa695c9620c7318cb61a44a1cc4a0e9f52ca9f333b408bfbb6615e85bcd6d7616d1fabd2d8b6caec2dbac15a454bf8eaf0194e3fa9dae9fff6dc5b29c076e1a2dbb6895658b7987049a7cf0c54d77c2236ed29a455ebcd9c7)))
(br 222
(pk 7 12 0xd2695ea49c0bfd69ddb1cbf57aca674c4a65558ab2e0f6b8aa9c82f9dc654e73971d283b61b935023d110e12547d32d3b284f9569936f9d136c866df35e8756c49cff5deb)
(br 206
(br 112
(pk 6 10 0xd2ab8b6f31673c700d4b8e16f31043dd5ea4aab71643dd104ead3a96e7104e826ad6c5aa58341abb894b162ff)
(br 176
(pk 4 8 0x16135744d252da9621372ce1)
(br 106
(br 196
(pk 4 8 0xa91ec1bacc63356bb913d83438cb)
(pk 7 17 0x1ac4422e27563b4e407efd1cb0dc8252d65882c67db4a58b0e69dadbe7b1f45afc0301b8adddfaf58c7eaf5cf706fc546dd62427359a6e66d9a5a9b3a01c75a47b73cb596b71831c2c7bb98f5eb1af647eb27d0b2fe4a1d1caada76d65aabe9dba582dace213aa85acbb425ac41063bdaf642f0ea9a8f6c415fb4eb65aaa538b2c5ad32bc7d5bf1e7))
(pk 6 12 0xf6ed81adf4fd50b045c7b8e825a70603334ec371031c47bac47daa1d29c7a22060fca438d04e4dcc45901ccd7097100d90dc0e2963b89e1824881fcc36d))))
(br 174
(br 38
(pk 4 7 0x2d65066aa0d5ed2eab)
(pk 7 15 0xc97eae694fac46406aeefc345e2db92ad6d9f0b19b99e5bcd7adf95cb16364d2aa8bf56aefd97f9545ae8b6976b7798219bf05aa9685dec4a7ea6db9f4a03570d16cb2f4ac6557773b7dd5ac75b536e2ad6c2cc65bf75ed8806ee4422f60df3fe1c0a0d02ebad2bf6d2eea848eeb6635d5eabda2f07695fad74fd5b1ae8821574dfbe1b5a517f97))
(pk 6 12 0x3196dfa23fde60eb703abaace8fd3223c5d7bfc5eff6b5d83f7aa660a5114ad6dbcc3489ad4c9ac175b9a76aa0c756c4fb18caf56e4a019bf31b96a5f98e7fed)))))
(br 112
(br 101
(pk 7 16 0x5396408395697f55830aaa937aa9032dad69ab1bd36cfaae54272f738a6e599855fda41f30b9d36195aa96b69ede0c1536dbccc6d2816674550611aa423bc6947ebda981eb5798256628b0c6a5d57399b5d2cb552667ba26cc6a5bcc1999d5aad00c2bafd5a9d115b1a0b37d3af5ae9e3d7bdc58e6969ce5997553465aebb9bf4eb406b6145bb58f5f)
(br 174
(pk 7 15 0x162bc58af7ead82c52be2a0b9eaab82a20d549d5efd9ede6697936daead4ffa7aa12e70bd3d2b44c1f06e33f41f5b0a766c063a0357d6c38898e60c1c455dce7212eaaf8740d5f11095b058b682ba2f754ac1ceabe682f35a3a656cbb03de660575bc2c820bd389f1544d5edd74519b5d69dd56a167f7)
(br 180
(br 122
(pk 4 6 0x2a8aba81e2a215715b)
(pk 7 14 0x5f1bc8f9e575a063a81fe4dad5ececb2da71eeaac5eab3b25278e5d5558eb19bc5007d2da55c54acfd5ecf2994b335567954669f5c14e9f74e34fbcb69e12b5cf658285faa0d752f7d4d02549b174bc417e9bcf74c8ea556b4d59dccb55ca6d28a9b4fa08df2f2d8a7a0d7584de6292a2853198cd56b465aef3c36db9cb555833bdc668f576d3942733751d57c9))
(pk 5 10 0x6ba0dc45d1eef1fe96898bba437ff06a760cccd39cb0fca9e94c95))))
(br 206
(br 222
(br 212
(pk 4 11 0x3e9a73234ed7559ae71d5b6ffea98b)
(br 116
(pk 5 11 0xa6d4adbedf1c3b736da76ffe2dac2623911e192d53799dfbc79bfb59)
(pk 7 15 0x7d4fdd45a7c0499163e852b3fed1362916ca12ef54ee06e479991e9c369db3ae083f148b3bac7d4733bc6b2cb0f75acaa743ff1600d56f337ee3ff1dbc71bab971495907bfdbdf6d48676d36b71f5e65bb9cdd3ed9febd6c0bfe3a16bcff90c76fdd41ba23d57786ea2d534fdb81de3c4ddcf36c69df5e3d53b737eb6de3ab7ff64cda3)))
(br 212
(pk 7 11 0x13cf67f0e3eb7dc8f6bc9ed617ebb390ced8a88d2a3397d27b89c9199ef11d254093df5613d3a126d98dd49b667cb37b896d54cc79c281073ba7fe37ba8fdb07e5205fc96f83d7a98b)
(br 116
(pk 6 10 0xd642679bacdb3e8cc31e57fcd5c377efc791354d252db785708e7753b67d5be9ff8cd33bc323ae7f12c4db6f2591b47966a2ebdb6ff326daddcf658b)
(br 101
(pk 7 15 0x73fdcede394aeb78371d6f7fae2ca19cb1d570fb1c18899cb9303720acc7f16ed8592da44c0d56e76b2de4d087f7e9cb4fd133ebaebb56e3ea6d8c6b7b2c9b6ee84587d175329689b5f987daf90ad87)
(br 141
(pk 4 8 0xd6aee2390b71fe1e5e9ce11a9798bb59)
(br 180
(pk 6 12 0x1dcd505d45e177337e94ba873ab4e0867d2dadce1b2c8e7a8ba87607e59cb69c894b6720fce598da75bd961ff85)
(pk 7 15 0xc8c973d6393bf54dae850fcb62a6159073196d3f92b4a0ea1c39af2586e3a872ff3b41103b4df2f1d73a6db2d2ad892739b7486ca156ba49c2895d3b58a6c3b2586f69fc649fce1d4ba08219989a7ed390609666d486a72b8a27ec1c84c836d486cc66009b8f04341f9cdbe7ac2c7)))))))
(br 116
(br 184
(pk 7 14 0x1df889b96a9ad45d57494b7a4c215623ceaa9985d5a8415a8db9eae8293e843b46e0dd559a3a675f48d2611856c9b9a7f4cafd3326fbf69ddfa7e94dc6a8fdd35c4dc85fa8cd229b4ed5d174fabeed6d8b)
(br 195
(pk 7 14 0x4955314d47ea754dbd5fd2612d8519850159e95da6d082e98d4b0e7bc37308fab7a42da3522cb5a64ec275cc69b484bc882ca5b1adcc2decd53861bb2d0b7eaf41faade186ef5ba830596a630b6cd8bd07ce1856ebab52fc2ce309cbfd3af59c7)
(br 74
(br 174
(pk 7 16 0x1841d84eaee75e0c8f9ad947ec2a9cbfffbaf850a76378771f73b2ba833a14a8f7398dbcd3b78a644ad47ddfc3360cbab7d7a6dfaab3bdc755a7536dffcded6d75be9b03d20bdf675632dbf429d6fcd3b83eb56695d6d3444fea3d924d84edf82bb770631a86d6bb776f53d5)
(pk 6 9 0x35a56df84d538896aea2e984a6f8414c85ce7ec4a74bd1d5dab8a7542dccc6bc1f2b8a7573568b))
(br 217
(br 180
(pk 6 13 0x140f3867d0a429c68eb6ce1d20784b2984115114fccd269c575c6aabea89ac2aa6ab7a0a67554bb6f14da8ffa76c5e062303bb3216d739a46629f47347fd35537)
(pk 7 16 0x198dec8a6309754b0fc64efd4b2260fd4bd2e59bc5b6f3a83c2b7692dbe0a6d210aeb7adff61423cbd1344790ad259fb30e825b62196955d2dadb6f8fc21984d4828266ec663fb185309f6dcdcc92f71af4cc3f75565a9cebc6bd1941fe30630b33b672cfa175db7ccedbf6bb5fc7))
(pk 5 10 0x177a459bf199ae98c2db1c5d996f8e2cb11ebc580777faab3bf2db5f9d)))))
(br 101
(br 115
(pk 5 8 0xcc4fa9dced299c867f5d85df2a6ab3faee38a67f5de92b81efe28b)
(br 180
(pk 7 12 0x2dd0b78555abad2dc8eb5268508e443b7d7a6686694fc4d21affcb5765569f30adecd738feb75dbb87559d75060bb4fdf5bd0abdba3889da996950fcd6843a4e103d6a8fd1da55a2b3)
(pk 7 19 0x75d758e58218dcce45bb309435596dbc1daa8ba89ab9c8e6eadffc096c6de21bcd532d86e934a1cc2dadf5d8bf4fbb9a261c694bf58b7ff82bf90eb16ed7fcd3da8701a42af56ed4e39ffb4a72d6e9f0f1ffd76b53ea7c2dab7487acb5c9ac2b862d4e1873955b9c26c5d4841827329f136c2752dceb5068dbb4fb2d3ee860a2fadebb359c7)))
(br 91
(br 180
(pk 7 14 0x1be26a266150dc8857b95c42b9ff85310ad7fde358f5fd0adb408a79439fedeab2ac0ec5771ce2feb45aa1db5b4956e5247384503c53755e0a8add2555155bf578bd5653d52255d8a20c21aa15bd99d)
(br 174
(pk 7 18 0x162ea0703b187265c7e6755ab186eb1cc5eb5dbb07c5b471d7798c63d5bff3fbcc55e1fd4e2239836d659b668bc1f9c0a65e639da9b66b2bf896f038fe157769fc533be30a447ed14fb6f66ca2876addbe3d6f5396b2bf83b783aa6b2f17aaea9fc281dfd96ab7a9c01625d75fbacb6617fb46a41cfedecb54195cfb4adbd99d)
(pk 6 9 0xdfa45d1983f694c9ec5191742e85b114e4fe968985b50547e4a052682b4833be61754b34b1a6c28674ef71070d)))
(br 106
(br 180
(br 212
(pk 5 9 0xb58e6a207b7822bce55c1074e55b08b7bd870ef88c9473adf1)
(br 218
(pk 3 6 0xd60ce51308876f)
(br 183
(pk 4 8 0x185a08f75a70d369eea8af7abf41537)
(pk 7 15 0xefd5e8ca4114ba9f5a70ba4612da4ade12ca428fd3a72174e5adf30902a771eded48b6636f1856db4b7f98b692b794926d44f614f40e061f4526a3a7b6353a516df0c929c25b5e5411fba70b7e093716cc64dfb60ba7b109b8c27d20bae91519f8209c2b6636f0a753eb78523cde03d2153718c2def96194c336dbc72ca6a88de259c3a53f4decb))))
(br 174
(pk 7 15 0x2bb9c43337630a6b408188b2031166b29cf98816578f0b6bcc1b99ac3990b6b2ba83da93f62d067b552f6428f63ee8cb4867d8be1ed31e47ccf47b652d06651ceb7e66424880da941d781c9b075e7b0db137c1dce2f88b3594e55c3185b76a4226fdf0a7a2561a22df73af6c54e682a5adb753c7e6e033db49ce21ad85d28720eeacadf90cf6bf)
(pk 5 7 0x44a72d2564d4472ccde963965bf317423ce59cb6a4aedf62ce9)))
(br 141
(pk 5 16 0x2eb164dc55140b371d091554e4cb492b6932cc45c4c20ae22ed)
(br 99
(pk 6 13 0x14c14c503958340a068a2f6bd2b37ce3c035c7f9a26ae9f0b69699abd5d7638d2bc5b34af5a6916a88b0582eaad2df3fd)
(br 97
(pk 6 13 0xc8575a5697bf0b7f0ed444fcc2b4a5b8e1660b0865a4596c7aa305fa5f1c2d98c88eb6b7b59b1c7f5)
(br 105
(pk 7 15 0xb72d85053ea7ca74083c7109c2642ed32838a98a5f76b740f98bb4094edf8e1a1f5767a9f5a9fcec95aad765da9681578e165b5b8ba520555a123e08356f6a0569af620be1452b458294ebb66eb78e0d9b)
(pk 6 11 0x6bb5b9ed36e2660a65e5ec70a45dd990ea2185ae31ac41c2c70d34b2a3e268f44dcaccb4dd8723b65068503b4f9c830b771c2fcc2e9771d86d))))))))))))
(br 124
(pk 6 17 0x1ece1fee5ce5590703b0e5ea989b1a3fa631aff13729649fdad5df4a8a6df5406aed314d98d5d31959e0184c47bf41ea98a604d5eadd9fc485)
(br 117
(br 94
(br 99
(pk 6 11 0x17e64aa3f27e61becaef2f6f3070542bc65e1516381e4f327d0a0ae127f5229b727b8d6a07b7cfcd20ec93de68b)
(br 97
(pk 5 14 0xb4f62faaaecc3d4ae132f8e01340986ae5f1d6e3c2cd653059b1f)
(br 73
(pk 5 10 0x17bc74ecbb321bfbb8eb5a55ea8e181f04e5ce1f62a07bb69307298b46cd)
(pk 7 15 0x4e7da017981e0e06bb6d35dd305a633ddd0a8abb0776cd352df4f2694c6f336c6736d5187209986ae0ab18a5e7f0c65a43413857c99e043c8861776f31516d17b7e5379f4c9b50aabb7bcc2aaece0eca520a8b5abb798a14b4a010779cfeac703bcceda06eeab9ec66a8651a76f29e7b575db7856907148bb7))))
(br 99
(pk 7 15 0x7dc4b1f69c3840953ec1feb6f4fae47e6f46352f2e1a91f40aed5cb8a177b1795cfdbb7d85cd4021f7762f87056f7bee1c34f9ed2b66e1fc95dd4aa8ba128160b4a7b7831fe8397c713fbb32d36e93462f235bb4a4c515c4d5d93d871da402077761fbbc8b)
(br 69
(pk 7 13 0xfb071dc38c6ab28ce4db99dfb9a32e329e67535fb6f65071ce8d76aa9db7a7c7c5eb84628bb7bcb589154ca7be181c73294b69ddb5569c7bb0154309dfb1d6e8c1d54d35f5c6f796b8ed35baec48b)
(br 89
(br 112
(pk 5 15 0x6f0e3c17c30dd5d1f15bf4e64d3af6769eea2d4410d42d9b9c3a71517bc7)
(br 97
(pk 5 10 0x143c27706c7e3b7d94b4ea64eb1f656f50e3a9a47699fd7)
(br 101
(pk 7 14 0x15f7d397821407c1bb750dc7550c3454ad0deb8026915e62a0a5ead4bc0ffa66ed73ef1c0505ef6a7c70dcbd6e3f40b269f7745f8eb7ae2dbe2fdd29d6eb396e76691d6e0edf3176c5aaee732fd754f8e1b1f)
(br 95
(pk 4 12 0x2f033775dcad7cb9b2853bd76f8eb7)
(pk 7 18 0x78e1b849837bd2cce9e72cc870cd4aa198839e53c1c2d5c12785348531150c4541c2920482b50ae9f581c761414bdfb4ad7585038ef7bab9f765038c152d7b766307690edd176fba7c7cd264620e0c41d6bad5f790bdc363da0627b47fbb2c701aca32f75eb1a3ff0cbbadf47f9dd45f3b99ce686bdbc8f5437aecd)))))
(br 64
(pk 7 17 0x14b32d311a3e0e14bdf838047635876b986e4667810a2ee97344fc85d3658e692386b78d22d48ce637bf1442b7d57547998edf38c3b5b85fac8dbc2b9e3c7d97b9ababc213aaadf4c673bb4b245e6d7)
(pk 7 18 0x18d2ce583da646f4f17858a8c313d81de464f60fad7347c475f170b8b6828c8e3dce69d3ddbafddd0a54b9b2e98153cc5020e070b4fd6968c45d3feda31db23b5bf4eec3c9c7973655e8523b74c1cb402ca8faf41fbcec6fc62ed81cbc625386f76d3cd2862a8985226147851f65056f2e240953ec38eb7))))))
(br 75
(br 89
(br 105
(pk 7 18 0x155babbb6ee1daec1615762beeda971e860bee6734e72cd17ed255b85b18c7c65daf0cad78c15882da6e3ef1c4e693965bd4d9bbb89b71c2d8c2d5b785a2cf76c1c3eca14d58855eb5192beee403686e305b1af17d8b783ecabb0b1fe625a1d3d97b9d)
(br 99
(pk 7 22 0x12f7fba860d6b8ebcfe0d07c03f13d6fe9e4f1d849bdfeb1cc277383e6215e44d1453fb9141d31ed278d218c3f8fdd435edef35c16abe9d4beea1afab16ff18eba860f38faedeec90e27eb6f3cad4fee7769120dbb0be472f5beb1e784c3b253c4fee0dbb2d0fa3)
(br 93
(pk 5 13 0x231aba87614fe5f5f69f3b7b8c08a4c7bfd76ae23b7e769b4b29c8b)
(br 141
(pk 0 0 0x0)
(br 123
(pk 5 12 0xa6bb71da6bb5846e37bf38f0547ccbdfc4c5730dd9976c1ad20fde3dad3)
(br 108
(br 174
(pk 7 17 0x1365e39b9c445cc768db13f361db497a123e70d62d69f4644dce44ce191b9f041d1fbb5713f133cb5af121785b3ab838504fc347cbbf37a05aadc7ac287da647c55929369c939eff94d385105567999c2852f2f30a3c26a07eee6c61d862edafba611515ffebb657b9c5d9907afb8c4e11f55af6bee6145b4c0fcc6165e68a3e24143e39f7)
(pk 4 8 0xbd6469e325e3983e429e020d))
(pk 4 8 0x15d76bc23e20ff5daf8ed309)))))))
(br 105
(br 99
(pk 7 13 0x1abbb183ea59a2fd8c6ab899e5576b1cbc2df46d96e532f732cf32e987a745928c25ddbd3eec58bc2c25942f4f77698e16d35a10b48e3ebb765bf913dfe3b4b7bcd72056b04c17c3b105bff70f5f)
(br 92
(pk 6 11 0xb55839083747c3d215fbcae61e99d3e26071e8c473eebd8e3bb78569026ae2edc2f087574f16dd)
(pk 7 15 0x1cd973425a60394562d39917f7eda6d9a62f48b7da5c81d62bcd3ded6ca2c46d30b024c4354fda5699f4525429135e8a42d7dc634f4e14310769c9a87de3da29a0e7d852f4297e89d7c325f9518de438b8e1784530ecad3026d22edd082dbcdd16b1329a9f069cad14cacedf1caf85dbd7)))
(br 99
(br 187
(pk 7 15 0x3b6b2d6b1c7f6f9084ebb812d12b1013a35884c723adc867f7d6278a55dce1dc75a1ad7f1cee61d8b182d27d3b9cd727785091cc79a122b90ad6b8f620723bfa366ac43b09eebc5da7bbb8f5ac4bc2416139bd405cf8e0adb976fea198c3b578e12bd6e5)
(pk 7 17 0x23e5d85cd43b7beb18c4e5a4107c635ba3e295e13c78d452415f1c2badb10908cc6667bce6a86bc1f1db42c1ca32c75b96978eccbd48483f76f032bd963b4cf34da0e076eebc5f951b6677ff88ec1634945b5c1fbb7f503babf9084a07595c28cf03eb758573869ebedc7a8fdc2bc75e1ada2b7dd8b))
(br 93
(pk 6 20 0xbc27d17bbbc9f44109f9c25c6de0e484fa8de57b7b4c2f562d4a209f489f66526811eabb4e391cd1693ea3ee5bff9ff2848b)
(br 141
(pk 2 2 0x9b8b)
(br 87
(pk 7 14 0x10eb2bd881cd1ff057bf0ceb69c4d7a11a87afbda76f9c7385b5d594aeedafb117bdfb9c4c706483950b1d96d1fde42c7e7056911d3da56dcccff1cb9c1eba32d23bb69804dcf1da448b0c1bb1108f75769c7e3)
(br 123
(pk 6 15 0x3d228fff03b8facfe15a5acdd6db99860e3b985b76930c8db93425b76012838b42b5775f46812b876d67f2d21931cd1876c8adfe5a2b5f7b10a6e3d3)
(pk 7 19 0x9344c0f58abf7074091b4ca9b58b3f81deb657512329346e70735cf2b90a780ecb625428b71842a191a4f5ab865a64c760e076a1ebe3359860e2dd40f620b6a5218f8e613dc5ea9647add41dcee3811941f718367e9c7))))))))
(br 89
(br 94
(br 101
(pk 4 7 0x57dad3cfe9f2b2ec5f4984b5a78b)
(br 97
(pk 4 8 0x14d57dbf5735c4e383ee7)
(br 135
(pk 5 11 0x3fbbaf07c9377176af6b340ef35bfc630d775baf8ed3)
(br 93
(pk 4 11 0xf099d78b06b29cbcd56f4f)
(pk 7 24 0xd60d54c0f00da0e1abaed99d7a047307d94f614e42fd613bfb49c8681b62880424e73761ceb69bfabcec81f22eeba3e2a7f64ed9cb47bda0ede0736a5d041aedaf33b28ce16cbdde5beac705e72145b2d5796f6bb7126bce4570ac18fad022a839cc70d050ef2b7cd95c2dbc1f1fb6fcc94d95d7bbdd984d61d952cb57344fa7f06eb663cf)))))
(br 92
(br 180
(pk 7 12 0x2b2a7c703c1717b5a7ad163adeb86a1cda0e4eeb9ceb67c75ba3090bdbc8eb703f5aac1c5eb45d1c7c5707d23d1445c14c2ae9ee36f8fdc3d127405658eb74f03fbd5)
(br 174
(br 105
(pk 5 15 0x7b05738620e3aeda7e9db9ebe07e338ef4e8a7d95efb86eae4f3d)
(br 101
(pk 6 9 0x1f4bace1b9ed4f16b586f3cb46a2836b87568bb79f0cf1bf2dae2e28e4bc5e9eb4efe81c5ce6275f)
(pk 7 16 0x3cebe3ccf1899c144f463ace752839c30e4f41c3b3860d74b672cf752eb07e38f8b862745a54fc0f3e28eb03b3a78d671e2e622f71ca6dadc64fc6a32ce6d17aede16979c7eb0ede4e18bf8dbc5e3e14b5e575a71e0e1b61f81ca22f0083bcd7cb4b4ba79edbe2884fc7dc1a740c4775b29ad96be2eaf6b789)))
(pk 2 3 0x27ed399)))
(br 116
(br 99
(pk 6 15 0x2daf1c8c0f5b81863b2d22c2fc7ab769935aaa4767c35b8aff0c73939b2d4d8f77ff8163deadf5a5aaeb7699b64c7c8e1a1909da55dbf1c8d6f704fc59517d928f836397)
(pk 7 15 0x4617b9d93abad62f1db05a71d944670adc0b1c4e23ff0dddb1d9cfdeaba95c73af5138e6957641b540ec2af73b2e991fa8290b1c47582d04c55ab7e0bab5a39b165ad4b60d0ad393bef1cb873efbf60fd571b78ea17aae78eb72aaddce4769222ec8bcd))
(br 105
(br 123
(pk 4 9 0x7d2f17235882ac5dbeee38eb7)
(br 125
(pk 4 10 0x16ed2e0155ff6f8eaeb7)
(br 186
(pk 5 8 0x19075714da438dfb65a4fdbcbb87351fb0e66bc7)
(br 174
(br 98
(pk 4 6 0xce23118b16c3c35f71af6f)
(pk 7 21 0x337148cdc75fa629f075dbfe2f4b5967f23a19fd7b36b6bc731c6a1af1cc0b7ed68e75051ad5e450bc5e89b8e86e88e7fcafac56a151b1873325b079d9432376c2dc7560f8d3ff40b5d296e32e38ff80f27e40bfeb10688d6d8c55e9daebf67b15783e39f702317b2da76945a7d7ad59cb56bae3de33850ce2a2629bfe37cc60d33aaff87e7))
(pk 4 7 0xa59d783ede0e6f798b)))))
(br 99
(br 101
(pk 7 13 0x32a583e0697853235db9badc6a6b2ff33fcdc7171fc630a5dbe3b499326b4b70f8fef38eb7409ba5fac5835bbefac7fb78d1297faed855e13c71fc1aaf1ed02c75bcf5f)
(br 112
(pk 5 13 0x1960d26c1c196eea1831071eef9ba0d5b0aedff5f1c1f)
(br 141
(pk 2 3 0x16bceb)
(br 91
(pk 6 15 0x16ffabbab9c2af7907006893eb4f857909c1fb4141a7b4f9478d94f265941c5efe1594eaedb2fe946bf1cd22a5b8f51d26cb14123adcf6df288b)
(br 81
(pk 4 7 0x27c6f870eca28db06ff)
(pk 7 18 0xf2c2dc34fabc749400a861dda0e051ae0f27ad784ad4d8eaecb48393f27e16cdf5aac73156a18eddb576b65071463da01f978f43ad65188b2bb22dcff743f78fd7be477997d3ffc0e1a7d5f5c7b4474fd3e2fadc5ed62f7ff968a6b2f3dbaadd8814bde4a1f3b4dab71216d90b614c61fb8d9bac4b4b757d3eea1f8a23fc5066f5bcc7650d))))))
(br 93
(pk 6 13 0x2bed4a675fce2f391737b35da62be1bff6f17469f0c8c66719d7c70bfdbc1f6917b965698b)
(br 135
(pk 6 15 0x72d5fb5e4f218ff57006adcc024b57df47cd1ee14191eb7ddb5b9ff2dae1dcd91af69c7)
(br 123
(pk 6 14 0x1c1a166947d620e3741aed82da9d8b8bf5c0d17024e5c718be2d3baeca2828c5d45c1ec458b8d5f6b7edb6bdda6df1c0db7)
(br 174
(br 101
(pk 5 10 0x3155a3e32c1562e1849c7d0a0d58c085b31da85ee093bcaf0859b02eb051ccb69b161f)
(br 122
(pk 4 8 0x1263d14b36810ec2d8a20d89a7eb91f14f7)
(br 91
(pk 6 14 0x18da52ac5107e54694c7b7366e33cfc5cd257e7c5d3f2958bdf831572e28b514a4de584c60a9f6918bd8761fb311270ec1fabb255bb9b8da4c66fbd8773b0513ac73)
(pk 7 15 0x50d7ab6671d8299c551d3882edadaf4b8aa4c631adccce2d99d561dae7e5af5907672cefcc85c50c6f66da47c36fcec24e15f60b0847b2bd3114b360666cc5a5561f8ef58670a624a4e2941a9f0a28c4eb85ac4d7af3ac3b0a6b2ad6ab6630b5f3597bc85162e17b2d22e1a242955993e9e5ff0aaebd6965d30e1fed5d1f4da765e1f))))
(pk 5 10 0x9f85a7c36a4c55d90bd67ed55d6f07c8c5ede3983e6f8f934a9c9b4c046fd5317070d))))))))))
(br 68
(br 105
(br 174
(br 92
(pk 4 8 0x2d02d08705f8b57d94bad073d)
(br 74
(pk 6 14 0x3f735a634fa91e15b1949f442e27f85cf6425e2d87ee179eccb350214245ffbbb3b78ca73fcce0ede9f3b33737)
(br 94
(pk 5 12 0xbce48cc86d9fc31bc8b71bba7ccf4305b7446fb0687)
(pk 7 16 0x13d786d3aac1cf3426cb193296da72e0977b6bee3335a6e47526750f0425367b49b8d6876bc9e72811724c73791f0cb67f8239cfee170ec485de42993b96de42adf3695360a89bf4e6be8cc40b69ddffad33a6d261c17af57369ff58bb868f769f184b740ee89db7381cd473ee12d31bae30eec40e7b3bf321486e54d3cdc2dbfb))))
(pk 6 15 0x17b2f24fda751ed61c35094f639c76d314c5239dba7d88df472ca4e373a7e0ed774a4fa1f41e294fda2c269ca61c09b7a1052de04d0dda785))
(br 93
(pk 7 19 0xe64213fc13a31eb4c1e666a083fc9dbe0dcd7f8baedc9767bde023dd5ddcb2cecf7ff8c3b6d2a7e7d5e9d46a7d1057f384e0f45605c83d1569723b109ce58e6569b71cadc513f2f0e396f652a6a20f1765b794984f1c85d45bff55aedcb79ce7d0ade29aec1e8c76d1da7fe9848b)
(br 87
(pk 6 15 0x7998838590da02dabb39463d698482f9213c8b93ce41cb68c1eda2486be77e36f8eb7)
(pk 7 17 0x49a7ef33107eebb699fd3d264262c8412bb0ae30566e84c2f1d4ce8d3b16e3ee7507dc67bd3653a892a6193c7bca845e12611704f933a79e87f2d936c5761e39ac420e3d7186976d7af5d1ca9d8381c5db11647b7b80718ac7f97aee39fedc2d45a15dd7d18321a9ec71eda45ff089a865638c369168cb77e9b9))))
(br 159
(br 99
(br 180
(pk 7 15 0x69d8c5d5e0fbaaadbc6b14dbd3d8d135961a9098394c72edfedcfdf31565e4f420f1de57e37c399113215b65bcd4b5732a797ede5237d714b1c72a4f177985ffb5596c5da7bb5b8a4f323254a58529956b2dfcba0f)
(br 174
(br 112
(pk 2 3 0x9c1c1f)
(br 115
(pk 6 14 0xbb4dab9ba57b135bf4d7aeaada72c5ad5c837845db5976e3fcb375a6ae5db197f1f03ed3aad3f545707d6aa28b3455f51386d3bf4413441f58b35735521df7)
(pk 7 15 0x102d3b5bcd668836ecb4b5dda7828db9d9ad786ef5c775523d386a6db1f236d9479a7ed6f7fc116bfeb77af36ab27616dda6cc365c1d6843feb40876abb4388fd92fd5c1d7627038a2c1654f19bb055f5b2a07f60d5e5e3cf1e516f66fad6365852ff4b7ad545e6d557540a95d6c2bcedd61f)))
(pk 0 0 0x0)))
(br 93
(pk 6 14 0x9e3fbcaf5960fb28b8bc1f65177b03a7e3d3f676e6a09562084e17a86decad3fc812eef54170bfda5caec15790a4d6f6964a7a1065cff796f5de98b)
(br 95
(pk 5 11 0x3254c31ea9a32de4278f6969a4c8a837fb9)
(br 91
(pk 7 12 0x20485a51350ff8b03b15228a045747f5a7681c13597aa90ed028481b18f6b79024096a1374819da4c152116179d9ec71fc2eb6793d6ddc75b84f8e7a2eb67616e2b95db783f02b9d5)
(pk 7 16 0x9e1bab9085c12baf178e0c6df1d6f822e847f5a7c7376ec1ec1cca9bfd760b79b503b3deb7f15be38c83d95fede145dba1aa3378e0375ad4956e26ce63d3406ad394d9e41c1b7b1c160db7421739bbab3b23b4b7bcaee045a2edf1c6b4daf4ec5de5bea9197596bfaf40a1b1)))))
(br 93
(pk 7 12 0x39696f408b772f21383f5c170779ae816493d5c07f1d6eb663775e0f9d0923b241f21391130a7d0c7d5db07d6bfb1cee42ae0f6ee73a8c570bcc2018eb79e9d839d6f09bb)
(br 99
(br 92
(pk 6 10 0x21070041c0ebf8e4fb72de76278bc75bad14b71e8b9be383f706b6e2e30de6d2721076b8e70c010b6a3)
(pk 7 15 0x5a2e6890983b5b7bcc5e1db58f29e55dc2da065c20f9e95074207776f094dd0c3196c2bcdb02326b35950b690a302a34ed3c2447dc7a0fb7978e0782a0ffedc5e5b345536f081648f7583e4217b1658997c75b9ba178507d95be3adc1fbd7))
(pk 7 18 0x577579739a41c4f8e89b7adeb8bcd83245ca98616d0cff1dbe750cbcd816d376bc75b9781bb7ed179e428c1083c7b47a814edbd6f765a171260e39858e13da725e428cb41d5ec40b687c58c75bcecb77b2f70739e90da6eb7c75b89))))))))))))))))))))))
(vacT 78))))
(vacT 160))))))))
(vacT 130)))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3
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

private def cellTable : Nat := 0x1000738005dc0034e001be6799d8007219c66ccfb34681998002ec0040a000150002b32aca40009cc9b250002d8008599063cc8b1c6598d8007398c62e0005300033312c44000dcc3b0d001008002798460cc2b050004e302c018a5fccbafd000da8006f17c5ecbeaf5000508002ac0010e0020c5d9752eeba4000f2000925c9712e6b81785be000e05b96d2f2b61985ae0013b0007b8004296859cb4acd0005c80068c000ea001d05896180080c00060afabd000242baae4003b4adab4581592c6ac16455cb2aad000988002a15454e0019f000582a2a840025ca7a9c5494d2aaa616a52e001390006e292a4400288a3a8d000b88007594450e000a2509418005b40030a000270003d8000293c4ec9ea75000fd2729c4003ce000184d93526e9a40006a0001c4c9312669813e4bc9fa5c5012d8006912c4ae000de4a92928a944002ce00198499258004812448e001e1000f1800104002ea0002f0010923a8e40008e0003a469192368c11e45c8fa2c481158001b11444c90a25000d42228840014887a1d0005e8003a10c42c86a144890924e8414a41e00157000ca8007d10440e001eb000e5202804003347f9fc408fd800320fc3ec829f5000cb800194000520006a3d8f51ee7a400420799e43e0f18002b0f03be001b03b8ed800308ec3ac7c9d5000788002440036c739cd000f68002c8e438c729c5000d51c2700e837e0019d0006a1ba6e4002806d9b4378d91d26c4002fa000ae358d58004d8d434e001c10005b800764001106799d0001e80081c000c4659950010a8008b0c831c6498d0010e8000e0c430e00209000f9182600c22fc6297c330bd19a5e400312000a62e8b91765c0d02dc6896c348b580053400196000ea2c8b1166580b42be00135000c315a56400266001d5000228001cc000645394d00002800888a428c5294500012800128a027c5093d001058001509c26e001ee2689913a4c0a825e000830011412a4a400374499250002c1224809623e000c62388d152460aa22c559142b8891ae4410621e00153000c710a424000c20009b00026102400821fe001fd0002f8000b4000843d8f41f079800708781de0008e1d8750fa3a07e1ce0017e1c8718004f8701bc418dd0008b800474002f4358d41b0698001fc003bc338cd000f20ca32400108318c5000d90c23040023c2f8bc1a05d0da2e400326001c7000288007f85815c2c8ad0002e0aa2a40012c298a5000d00a22805a13e001721384d80036c00278258941304980058c0038a0008b0003b8007c4002c0218841104108a200460fe000ef000c107a1e03e0ee001220e83908e1c0480dc2d86d00069800254003a6001dc0c831800200300bc1985c0d02d8005ac002dc158540b02980062c0017c1384d000a104a12400236001af000dc042104002f00f83c0881d0460e02806e000cd000d6800734003020008c0581502e0a01804c0c825000768005781003c0881d0007a80056c00132001e8028098002d00801c0580c0300501a0201a00c1a80421801

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, true)] (rootF 4) :=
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
(up (br 178
(br 196
(pk 7 16 0x36dd201298dc390efb08a87d7341852c0d15677a6731ea9aa9cd6445f32e254193ab54cbbbe8c649ae35049dce828ca4938afab1ad83af61f31fc7193bb25ba538273aef2dd7c1e82778353152cba403c6777f5d5c43d3368ba0c02af1b29c2fb289fbb0ad872595c5d0d3e910f4deceed190705f44c55f5d8e5c7)
(br 194
(br 192
(pk 7 17 0x456699b60142732cc14e6735891111c3e5987f3e6258e31244bb74c625b52f597779f4cc4e53363879ff6254ca9b36ac4c74bdddac8b8cf98e478779360e0531c6c6ca672af0f96c349e4867d551c8f36115559c904c3e9255ceee1b39ace43407d9b390d39c11159ef63)
(br 198
(pk 5 14 0x5d5923356591d2e135628bd096c5eaba653faf519129d5fbbc9dccef0c563)
(pk 7 20 0x398d81abe5cd5640e8aad9cc9e08545d3507d33999c4429df88b122ab6eecba6c0a77dbdf590559046abef981c756cbca251d73ad8ce27016d822d95a829d7516ca6eed3822b729713329c1115b39f7d186a4674358cc8734e3218a2c5593d235b7d71ddada4dcdd67ccfd0775b946719113afa2b2446594a355b3a4e2a0549fa0c563f5)))
(br 202
(br 184
(pk 2 2 0x3a0f)
(br 186
(pk 5 11 0x3eff3506280ab58bc0ecb21531dd62f65a5a7)
(br 192
(pk 5 8 0x133e0136ee52927f12d7dcc4ab25698dda4934a68fda737)
(br 234
(pk 6 12 0x104543be38c85a4918f35048c2994744787dc4a48d7775b3738b9a7f2fcd5bb69f129cc14aafd5a8c1e9cdb)
(br 144
(pk 7 13 0x166d40209152eadd39a103c6d6456398146f883dffeca320cacb9a9afd6b849a682aa9cc9708da9fff6036d70503d3398b8c8262e32c18ae6a6d596c67e84ba695f7fbda3)
(br 214
(br 64
(pk 7 13 0x1d078a8eea62abf296ad55a117298584574afe1353c7b5cae3b0284525d05f8a100b0bc556ddcfeef07aa9d570573b7fc2db80b39bd1cc2c550d52177715b204c705320d2515a6b5ce2fe2adce294750a995c3a9295ab3bd96e703bb996659bb19a99dcb8cada3)
(pk 6 12 0x11876e2375b030be335b2bd246495de5d23659d5c95b372a571c76c09c4e918737c890620700ca3a1b02f17b51d49235d6ddc95cd002eadb8e0c5f1d8bc66d7))
(pk 7 16 0x755e65855ab07d5ffde519c505628dff82918eefe0a3b008dcee0bc669254463b6b83e3b57807d9d308e2a6556e88deed756a142f57211cd713767101efc178b95d0a9ab405e9c8aeafb51e82859dc74aca05ca6e7765ab49ca303eee841f71493b8e9b950ee5995b)))))))
(br 198
(br 154
(pk 5 11 0x6d39acade1917f3084c596d8f81f8c52e3cbcbffae117affc733a3)
(br 184
(pk 5 11 0xe81aeff63b6bac55a1554ca0f491f788ca31192d54b9252ed0b6727)
(br 171
(pk 6 12 0xe2c08c948e9ab6d3f9dff33ab1be22aff77de43bc43f55875ab13f3200bc773e0638d365be63bcdb6a9a311d979cc1a323b6439f177d4caaa6b794fbfe3a387)
(br 204
(pk 7 14 0x3bac86432eeaac5be9cc191f42731554bab0f8e69a79bc781ca4e4ab5c23c4d596509dcb5cc8aa4789abe064e74590b3a4f9607bbc6524103626516739d460ea683cdb961de064e1d399c0eabe65d642e5c7)
(br 159
(pk 6 12 0x59cd57b8bab1a96b8b21b2c09b6514db4956b40cef4ab639ad777a57af8f0e4e2e03b3977b9c18aa6b358a3)
(pk 7 21 0x1b7f290b9432290b95dc52ad756b2fa36918c4b2167f0b533f8d9352f593caca90bddb7347f7952db03d6613f8e69a062d676b90bfa5eb3f65871cd4ecb0da596de22f2fd6583154dcc08f085c3ca732741acc25a9f4a519fa8cf985a0d966dadd422a92dffdd0b0cb40c837af8e36d0adca29b9acb36d0a7971c77156135f35c5654918fd87ef))))))
(br 192
(br 141
(pk 6 14 0x1b0d19415906769f093b21348ec891035ae2374847d2fa4fcb62ada4770f4c88c0b3bd8687a5aecf668cbafa11193d52a6b2ee5ae5b4e2e8c95)
(br 183
(pk 5 11 0x7959525d5450629cc53ed8cb7a5c76e4a2a0aad76eb106288a377)
(br 186
(pk 6 13 0x73942636257307a9d92bc248497ac9e549ce508d4c13094b89f4d8e6f9a0a989fb8725eb2270967633fb7)
(br 110
(br 214
(pk 3 6 0x8be9b2066729)
(br 86
(pk 6 13 0x3fcbca4b22e52ef375bfe97457d8ac826794c099c556259c91fef183d4d411ebbfe9eaba70bf13ef9cb756bbbd8c5bec51bd57da5e903a3)
(pk 7 15 0x1f32dade0b81fe974b6a68c6346b795855f3f51e768ec1564b78df0201af89f8040bc9ab26cfafe2e6f2f3c9bbe8762123f18abbf020700d7c3b23cce38e599770209f1dfd3ef79b5347ecb252978efb297e0452b64bd5f6d596753942d99d8c0e8c67117cc0bcaa17fada22a6ef3d47ed75)))
(br 190
(pk 6 12 0x513f1cec94f918cc4e043b03804e69fd9b3fb3bca47af7b504826c6d339c72e069e83d4cbe512bc829e6abfd9bdbc79526e73632b27)
(br 162
(pk 5 9 0x19f57dee96c7d8118c8ff23669af0387938e5b7ba3e516bc0edb)
(br 154
(pk 6 13 0x3e4bcfbfc45e685d546f2aa5e05ffc441534f22a873bc16de019a42e1f0ed0eda1f471134d53d4568a421f34add153634888682adf7e3d3e9eba589fea2888689a3)
(br 195
(pk 7 18 0x878a030629ed7dd2e60bf56bafdce155382339115ed8bfd1f7c806aa14a6fa6dff29a1c9a01c9e9be8536053d7fafca02964149be3ed5054fcafb1297bd73071c9e15787d4ff909ce8becc08819389f39252bac457d20704912cd890d112a85db11133c72e05115d4e94bd64dfbef)
(br 171
(pk 7 14 0x1897bad936bd53f00276aa0a5d65e1cf8aef5f92f7aa7eb2f340196ff9a339f37f8292b120ae6a68422b76d72b93849543e0a4a517e6ff9789fa517b29a09bbc7129f77aea4ea2bd529fc15ce4a12db2129bbd29749fb9c13fcdc1)
(pk 7 14 0x1a4f507eb9a9828aab14fae67a5d73975bc14adea2695f7b62ee60387c26aa2e03ac5083c5e99129856bffc23de2a84b6bc9f341e26d7ffa9054145db5767304c11cdfca4445c978260b6c3b79173cc02530a22177929da3cbdb77c5fc6bcbcaafe12b26e5))))))))))
(br 190
(br 144
(pk 0 0 0x0)
(br 186
(pk 7 15 0x6e291dbd80564e635739cd8dedab0594b12b3ea4a6ace6c6f52e196a7c8285a139b1bae2bb1bb9ac6730b272499ccbbd95b382dece6c70e05cbaaf5b6d6e73822b4dded9c6ed8a4055acef1dcd5785a1d5f83)
(br 183
(pk 7 18 0x523487b39b8e687c8103dfa0d6b8b2cc0e520d996b78582e1b324fc1adb732e4f919c128e6cd6dba482ef48ecfaaac859e6a4c701eceb1bf77167094b2c1eaf7131e1c038ad6f5bc62d8516d0e92cb27e44e63694bdd4c739b3fb)
(br 201
(pk 6 13 0xa57f62059ddfc137785f7c3d8917671fe557b8907c841672db6caecd4baee0796de4adb8c6bf0d0de125aef1d7e094fc09a2acbbd9fd8ce4594c39286acc9)
(br 171
(pk 6 15 0x1704b56f3e39664af6d8909135960f5d6746ba7e0905dbdbf27756e94b80c5315bb56aad64e6ef67)
(br 177
(pk 7 14 0xeeceb5c6dad711e937742dcc4ba066af279aac3548b5ceece442d8782db5e82d74e704770d1bae82b3f349e85547abe9a44e7c46d9f3610398e268db6b3ad733f068b6bac48e46738e78edaee24ceeb6674d5aedc36d6d5f6d15a9135e3ba506444d2dacc4bdb42f3f7a090d2cd747f1cc9c12e38c2521f87)
(pk 5 10 0x351e82f06ea2607177383ddc770fff6ac356e252f4355b635d6d2b)))))))
(br 186
(br 197
(pk 7 17 0x4c9a32c4d4ca65fec6fea7a8b89becba560ba127f68d5a31beb99db93f38a9f137dfc026ec6f09f15609f6bf730b0502916fa1ef66ece1a5e387b8c3938dde6812b2144ff5e5138ce78e098739a993cac60c56a3d190d0629b858ac9)
(br 212
(pk 6 15 0x4a924b6743a9b1871a728cbebbdafce62a6ec7b4a675d5ec6150556a93190bc02066a79c90ec60e6f2f20df5c0eff89a455f6736fd75394dd8cb8e276dea67578ab1d9)
(br 187
(pk 7 18 0x36ff2136f61b569bccd8c260594abd5aa7df317fb6327570e79f4cc674392c0e2cb66e648d24ad6d0991826f6ad37330675692f612d3394a5b59d8ca29ba4cbcb64e0b833beda320a0b5384d91b56e702a6e5e46a6da150a7337e20b6d63235927f5)
(br 154
(pk 4 6 0x1eaedf1191e49f57a5b17b6ff)
(br 184
(pk 5 13 0x15a13957e12904e7130cbc0eda1a0b6ead672723)
(br 94
(pk 6 15 0x1b038a5abfac9cdb4522797ac825346d59323f91ce6be9db0882be9cd07c49d393dd2722fb74b34c5bcb62ed3293d069edba9a23bab25878a40edb2739bdf7ca61a37065)
(br 234
(pk 6 14 0x2e82f62a3628d708d57b635c15eda0855542f3f3d73d12c552f6d0b6e05b73cd0983fdd456ff0b1505f567)
(br 204
(pk 7 16 0x1c0ce068e6e6eaad0f57d4d4107ca0238e2122f56816f68252adef8989aaa1341f200b3e6dff1794ec2deed8dc7477c0c9c6e8e013983875df429223ab2fa0a9a158329bf10a8ac5c4fe6f8a4543d05f4712248e0adf5a903cb714e68ab74b175568f355ada6fc407ca6a6fdf0262d5ae2d3ecb3208f57c3df65277b361291e25c3d7955afa4df5f75)
(pk 5 9 0xba088f4d6400e7d9607177afba8240977c6ded4e5)))))))))
(br 176
(pk 7 17 0x357d70b25fde2e85d656c9fd425ef52e976d2fc97fd72736afec921614cbdb42ed732ad070345e572dd341b2dec5538c85bebb18aa26fae1f3a8c7b23837aa981dbc687f6114eef5953570be9)
(br 184
(br 246
(pk 7 18 0x33938291db5d9c01891675282faef1505e236bf9aa9150b27ef96b82c7b6af911d3d0b52ce5e52d70476d8f6d722fe3a4d02f7b393fb19c9c5415efd40151db517ab4ae4f2993dbe858aa337)
(br 201
(pk 7 18 0xdd24658c74065d309b729da48dc64a525dc6e92962c73afdb8560ecbbbedb946ff7f86c0dce93040765dc56dfff60e9bb840eef56d159c9c15a1e2ed7eef1bb1d25eb9edb3f7382dc547552f6d6367276a1ab39385)
(br 183
(pk 5 14 0xae97b691a118d7b17167270510ac5960af6c6ce4f7e114ac64fd2ad37)
(br 111
(pk 7 15 0x19c9ffbbc221225e82e712f7aefa45eff6bb393fb2b4ba8c67161d7f0b1b42d545489e8243474119782477d91857588b157dcfd9e51b5f7d8a95454948dede92d8ff85b7)
(pk 7 17 0x16b84c36ab2a91d77b4f8cfdc5658493a0a5eef7d6ace0a8e9ab3f6259dde8c777b57ce2ad3a00f7b1858049dab54a14167e25658256b9dab40e46745bc6f3b18e0fecdc4fc6f2f31a31b9d771b9dc236ef79c8042bb5c6e3fb0ea81b3f952c4bda8284518d415d711f7f1672757)))))
(br 110
(br 171
(pk 7 13 0x3e69349f8b5c176f8e1f354dae6329624932fbf1d6705cba79b1aff6b73bec882470eade94179749f1b9e8f49fb1b2d6b82b8b66672c61f0091c9cad783570f48eb7b700b18e9962a926ec6ecc6681008ef104dc0b8b7252a370fa563e91d5ae302dd658d2f1d2eae31c21f1ce1b087ebe0b87f18e8aad76da0fab3a3)
(br 154
(pk 5 11 0xfa3c76ac82e7efbd45bc0e5bfa5d20fab9cb8ce5a3)
(br 183
(pk 6 16 0x11e01176d055911eb21e46937d11b6dae1e88faadab32f4855b41403bf670594b8a1039a0e2dc46b9766dc6e37cb58df98e3ccaad847293f6d2d9ba492f591db2d9ba957)
(br 195
(br 234
(pk 6 13 0x2b8dc6eaefa1f6725375b01a16ceddde5b5f8dfa56be7e2d8dd6ba0b3fa8255767356f50fb896db888e9cf6bc9)
(pk 7 16 0x65b3ebf491530267eee8ba1a2e73b3ec48ce72d6ebbe2beea38ba2f0482959f73bd1cb70554e0d88ae3d45b0257cb13f07a111cb9efd068babbef571038baae58ac110beb124fc5cf72f9cb115372be635c1567a40e1b28ae2e7a8dee7cb153a738823a2f966edd2e73a6ee912dc4456d7670ce460644a98ab701e51391b8d73a69ea40bbd894ab153bf5b))
(br 201
(pk 5 11 0x95062fe51d677ba2fe51d2eff0510625297487b39745b682acb5)
(pk 7 15 0x378d8cdbf6ad6b8bb6b8b706eceb5c5b68d5b4da2a52c4ad9bacf10a59cbab5c0f3cd2f0d0315b78e6d64422d64b6024c5dbdf1e9745b6d22ac97942d99c6e3798bb49791cf5b40655bc6a92743b1748973bd2d9570459fa4ad76d6778e5b298e8582a48ae94e38955ec57403b12cfe51b8edaef40b6252f945fa4268e8b4bd96f1db4b692452b))))))
(br 182
(br 185
(pk 6 12 0x7af53392834e94eaae9a311a0ed19117d3c847f90fb88e4896e537788bd52465f4af6f2f0ed8b)
(br 195
(pk 7 15 0xeb2fc715c02834e25ef671620f0122464a89d7ef6ef0e8b9ab4d01a755c8a15fda0824341ea64f286783ea15530e92acaa9caafefff14d0e2a964e532715aa1527fea2bd46428ceaf5885cf43657aa9b728a6da48b)
(br 145
(pk 4 8 0x4afaf515190dbbd6f527562d45)
(br 115
(pk 7 16 0x3d1144bc259cddce7425be8259c25e4fc55f59cb8178f45de3abd5ecfd92f0b2b8ce12134b83cdca57c3809f6953897b6bdbe8f47ac66296ecbb39d2515a42ad33aaae217c392bea9a72b3da629dea62a164e579b944792b49bb667aa4e22b9cafbe375fbe905b4c70b2b579df7b8727f5)
(pk 7 14 0x1df1778a8e83ed3e04d2b3f589d09571902609e2ef92c4bc2455b434a55c9c043af67d53096d4fccb3d26a095833cbd97ec3487bccaef360ea6b4f8c84e9ad3e02268c8eb4fb481d672773a68c9da08f23ad3e6973bebbd9f2cb9623a1c908720e4dc3e32527494b40d96afd58b)))))
(br 162
(br 95
(pk 6 14 0x154e3971031b2b8eadb6648e1704afcaf5f03ae7672ee5a581c6306ed1e307259709945af12c27d4557f7ff8ba95e47573faa91c2fbe0b327f363388e2068ca6f84b18d8ca5b571)
(br 85
(pk 7 14 0x3ab4b5791dc416390ae4b77d08b7f177174b3b1858bfc8e75cb8af82531d150b2fe4fa57aa33bc80ceac8f23b18756ba9c784552c269a95e87cf383cf2ef55820198c3748f578aa5f7c37c5188d7e062fa3784a66c62dba4ce83258b01c96fec61df27942c65d57b88336bea1ea664725a0c599)
(br 185
(pk 7 15 0x24c8f1c742ceef8720711c96931bd752167cceefafc553341d0e0562beb88ab8158ab7b8981cb4bf24257259ce5d5564c0eaf12c26af49f7ff85fb1fa8c8dfe40377d263d1e8de9984f131844b3b19e4ec0de91d6396960cccf81cb667cce3a1a039bd7fe65e01c8e4b570b6eacc7f2c6640583abdb60c48e794bef8a28e5546789b)
(br 115
(br 187
(pk 5 11 0x257befd79b61f7b03f2057be57576a2a58af26f5)
(br 197
(pk 4 7 0xf4acec61678eead8d741f7a8b85a3)
(pk 7 14 0xc6ce3e87d4ae2b9b0311c7efa4c2b07750aa83eeeb3acd2a59e396ebd4c1ea089bf5ce5fc882ef0b0bb62a169aaf2e6c3d2f2962a08315696d0abfd42ea2e71cef4ccf37aa8b962a96557a80c533422be5541f28f507d92c1b6f9b7a9e6af4d0c0c962addfcfdf46154569471c3e8f578b151a56d84a9a5fbe6c1f58b1c988c2deaa2bea54b5d)))
(pk 6 15 0x82efb9f2d625d46725a8a08f5fb9d9d2c738fe7f2dbb6af9c770303908ee8e45146cbae581d5f47023ea84ff906299a4c7c0edb)))))
(br 197
(br 201
(pk 5 13 0x46fe2b357d493dafd254989c65be4d050aec58291bc7357b495727)
(br 183
(pk 5 12 0xda1eb276c7986a1366a0587a5e46b20bb36702c559e4a1c9c87272ab9fb63)
(pk 7 14 0x56a178e3895dcf5fa62a3c73b0ed9c9cb7a5ac82066727efade75ea812048a94c2ecab856fa6edc4f34559d0605b1ae0ad7e69e3accce837d271cccfc438e1cb8a0df54cba3940fbf8de79a121cc255c9c79a36d45023302f5bcd5dfcbc13712ce7a96c813066325fde3981795d2c22526aba9b18fa3f62911b50b418ac9)))
(br 183
(pk 7 20 0xe917d08b1c05163a2a1f0996e8aa0cce0b56b9a6a93542e6d9b47d240e4922f342235398ae732da04ec77dd581c968716099025b2b87d6245e156e39b3baa297a426dd91a9b6150d22d21e15db1292f51ea3e45e559314768454d762257588e5d5881e7c0e2d19387a1f460ffb28165229670f1bdb4b60b6d829648cd81f17258c9efcf5591454997acab93fb)
(br 201
(pk 7 21 0x14f8b78ea2881268573387919d877c88327245e8c57cd5b38481cbaaec156095888a5762a23ce3872ce076d81588a5d84c70387ebe26288ace5d03b6c7b6465d6dc108bf7f9385766d8b0a0dbfe1ea651561cdaa5ce5d27ad490a2aa86f7c11740f4996f97435eb82cac64ed46a16f20a2a5d27bf1df7eaafa97a52eb6948249c5fc21f03b9df456639555c9fffb)
(br 212
(pk 6 16 0x3bdc49785b567151fd4a11986a9a081c09b395ffeda0a836ac6d220bc40f26a16a6d21d654db55c832e450756d4c0eba0bb1958c59eade3854a41b2f59672efb)
(br 171
(pk 7 14 0xe20a9a44848ce8753274682230fc188de825eb1507f971d110b15f7fa097738e889dd4852875359697aba3ef1962904d7c84dab9389ada23134178852097ae5d57a1c1cd2ae4e454c026bea28dab9380b8f0ffbf)
(br 187
(pk 7 15 0x2a0a013999a0b29d9934ce4e2a0b338eeb76c0efe298f9fcdab7c95f4b1deb747d5acd42ae0455c12266925933110392c06213b259b4984f081c2a166c86b7c82c34a6f4d2ad06c1ffdf14c54e68c144222d4d82565b78807899d876ead890b0f9b07c0e0308a58f33dfef2a65)
(br 195
(pk 7 17 0x1d0d0baaa9a109d5cb609915999cea6a0867532c4e68305d7d6ea986b12d58f938a9087c3426070496f038539a09b66bc41133e2caad634e12ddadef8daf6dcc590260d9f38e591c8b211522059cc34e3873054cbca1704f912b5df714108bd9f038b412e335c4b6572ac44365ef)
(br 177
(br 185
(pk 6 12 0x16c11096d52ef398e88698e8265e398ed4db4cd0f2be2ce333561697a9816aa530b0f77a5e44f33565d364fdf)
(br 199
(pk 5 8 0x3be2e2db5c4456416b20b150d715b17275d)
(pk 7 19 0xa4b6af924103cfabe9995f290b66e7ef6d5dc49ce3f42bb41335255c4d10976d255dc5f4241347c0eaae2aeef7b61afa82fe6db48a049f45788a766229024d38889ce115570ea75d004b34582abd91de2ce6f37c1d2df5b0d82da21b3150d09bde2af7d8adae906553a52125c422c1682b26c5db40d715b15275d10b3849652f0d53df)))
(pk 5 9 0x1ab597795a22d42c914d46ab240a9cbd3416b22e23deae09)))))))))))))))))))))
(br 198
(br 186
(br 176
(pk 6 13 0x10e5ba1d5289bd4b778ad7fa13a68fafea5961b6b911732c195a232eb9c74455bfc949c445526e72b0dcfcfb35c56ff117105fae1745deb28e652222608a9e27943174ff3)
(br 184
(pk 5 13 0x1963130b2c8ba4a5fc2e321f8b6786b9d8c15bface7fb)
(br 190
(pk 5 11 0xf2bf2bcbf2e8b65a6736320cce97d9645ada9786b1911fd440f28b27)
(br 160
(pk 7 13 0x3ab4493d9e4bd6bbe958baa6964d6464faf56a0664c3ae43a89e2afa2ffd266b2c1899b2c6c130e4bb74959f0d65a2cf6709795974ce2bdf17098c86e4c1307e335ab5e48e91)
(br 118
(pk 5 13 0x5557f4a86004178aac3a925a6b8866eb72d60c74757bfae659ae934ccec6ad)
(br 182
(pk 6 16 0x3d2a1fd67e3a7909bf8b80247af39c67e92934d427c0927b9ebc64e89ca911ce9311aeaf7922f71519b5c39c5bab8a6bf635c3a6bd76cea0ea0a4eb2a41ecf43bf)
(br 171
(pk 7 20 0x37b8a6ec26cf12ed432309b3c136ec3d34d09412cf57d38733d91650f3d96133388976831fc14bb2305cdaad9c633a24a6c67510d661c98ac95fa21ccec663a6a5679ace694cf64c6831393fa6b2d07098c4dce5df49ac27c75056310e67d6af15b20fcf24bd64f20c178a33cc3bf)
(br 154
(pk 1 1 0xbf)
(br 179
(pk 5 11 0x5bd35c9fc8b89f587413fc9445ac5c8c9c750495d343)
(pk 7 17 0x3ced43170ac7489cfcda4e867505da6332a1ab4e7f42b61d35c5c8963cd21a4ecfa694539428a72a4ebb2712a81c23e1d724fe4740ad684d7c7be2f292f1dc782471d61fc916c8c12c78989ada46978b87e4aad0ff8853e7ae2b5b6399f2985ff8899395965488949ce74c650ca4a7fd9649bfb68f5d649c369fdbf))))))))))
(br 184
(br 176
(pk 6 15 0x3e8772e1f97d450e45ead0383f56a3d5e7cd5a66a1c0494456bab66b8163a3266b2d1c02e24cd44ef7b226b5e47a5877658583596691d3ba7abc1149f523a029ae65a5dae0757)
(br 171
(pk 7 15 0x8d2f04bc9ddac7747b9d6f11c1de765f7c2238ee0bdeaf1d42b783bcc517678ea3d50deb5734877556050e6c74738bebf439b7fef076cd64fb0247af34a59ac966b932799e1128a1df9dd40abf0182e0c73c8edb3c92ddeaa679728b12076de3deb9088faeccd6577a958a39e848727a15fff2f9de3233453e2f8ff9eeff750e847e4fafc6176d55625de87f3)
(pk 7 22 0xbf28b6a48b9dc522afacee24e33dc5312b5f6b0745d4ab572ae56c26b9af28855aaf95f16425c29b5dad5d35e51c6d74d7153f94973a0d4324154fcb223a42da85d095621b5c2fc8ef4d70d22facf0b94ef058ab3cce9ae84365357d460e917d239364af89c8b3cb42483a8e83659184a94ab42cc9966b0c17f325491d1492ed7e763)))
(br 182
(br 176
(pk 6 14 0x57b8817bb666bdd058eaaf3b70e4e45e831262dde4eb39f9dc1122f7f870102fab190fded96fa4466af4b4d7)
(br 179
(pk 5 16 0x10a6b93f65c30d4afe0a0f779de1760b0fb7b874890efea4ef494a3a1d874d7114b)
(br 106
(pk 6 14 0x778eb2c12409482bda88cb4a0f4922fa32f6a2e6895cd07ac944c706ca6bde089de62acce814af033d83c2b1d779157bec38766b834a4e57d07f97d58b)
(br 194
(pk 4 11 0x1a3d4c964693f67e220f42effaf7)
(br 204
(pk 5 11 0xd261f055565815af81939f5d24eeead0d)
(br 175
(pk 7 14 0x1ee85e4f3ad548f34fb219524f71949167b0785bdc655e2a0b7ba8d2163b645e562a023da50d04a3c2e28b24fd7e955c65ee851a78528efa9c5792bd72ab67e525649bf956170e049a948550d521fe9e09b89dd0e59d)
(pk 6 13 0x5902f783eb2d658b0805fc55477f375774f09316d677477f1a47416f6030e865271fe1c2c1e58ae2ef156d1bc35fcd4155b0fd)))))))
(br 176
(br 190
(pk 5 11 0x3bc2c817739bdd5a4e22a6113d88bddde77a7c19de1f8701)
(pk 7 16 0x50f88858e8145e9ab50dee53054e4a8c5dd06205064b5aa20241b2ccd2393a312bc3eeac2c4a9a7ae17624f270da8a51bc3e168f4d5c73591a434466a831dd49f88a49fd45e52c455064eef3a322c9185ca6a7727577b4b045053bca7323122e70165399588d458f738b8f95a779209a348e54911fa3af71cc356f3b888e82f7cd7))
(br 160
(pk 6 13 0x3ea699d66b1224d6519094d58e87ed4b34baf95c2bb31c4cd9eae639145e5218e92da95bdd634c10fde6a9e1758f174f0158cbf3)
(br 142
(pk 7 14 0x2a88db45c845ceb283e07118681c13e47509188ef15643ae257159fc6a1165266b8249caf18ccc881e66babd9049d42210f93f97f8c4e72d1b7cbf9c5eed52a90a6cbc7595a80e2e0947135d0d973)
(br 190
(pk 7 15 0x675ffb90adef7738e736aa1f2a87d2f436d87924f4c1309fa1ac8b2eef234af5be3184852437c5f5bcfedbe6fe9823d9dfb9dc57b849545c576c4dc48b45e9c22a91f0bdf8877218c5c45e98f87fd257e8fb6782b16915f9af7815acee4e590d87c1f319c38bf96b3b8aa8123d67fc770f10fe5ac5cef81865)
(br 188
(pk 7 15 0x470ad62bd56f1343fab2cf08a3118c8accb3e784e37e358667829ac1562b9ce70e67dcee2056b71115f9aecc3c2207ec3fa05660f845f589d2de13e0a4491964eac58d2d269a5)
(br 166
(br 118
(pk 7 16 0x2c506f87f195caa2e1fe9463ec865763462fe2ffb8f6d6f746ff7e9ae11245eef857562ed6669ac0d727815fc7fc4815fcb52f40dcab807889a61c8e66d557b5a4cfe5c0a2e3f35e500377dfc0199b35e54b49)
(br 192
(br 171
(pk 6 10 0x1645dac63898b7d8a63b3e2a3e7143e476315389febd02797f43aae04408457f9f3bb1e10a9722a96c98c5a2ab37eb357)
(pk 7 13 0x212b93a6b8b914bdb50c6df22f87d6f27b21023badaca1a5e6d9e6b3ba387ff20f6b408295e979ff68ba197365bb840a67c15b7599cb5db12f6c88b15d0bac49167bf8dbe4dd638cfa05ad2f0f9ae14fa101534f6cbb3371172848afd6f6a5e86d651a43426ba7e47dc84faa935d0ed31f648b5c9))
(br 187
(pk 7 14 0x124d96a51b48e5d95f58d0da98f9ce263b1bfa4bc84f8264d7187ec26fb4a4769f2bbd71edf535d45f24e1e7da1c2e771274bace764a2ba5895891cc726bb59cfdd59e13bebddc669f83d8c575bec7b50f2446f597ae75d8c698deffccf0d2179e43e37bf9dc979f1dd65ad0bef131fda3)
(br 179
(pk 7 16 0x1ee8462ecfe3f360bfd8d4145c0f278eacfc5cf37682dd88ea2f0a6b88a8c1d45f465bd7286bb2f309745c3aca9ae3a2c8ac4535e14a8caa0d172cf987193bdf1e6784f2b1e228c956c1db354d72d8bcac6f7da7b1db2c725554905632c4774a924ef66d18b9ec9ec82ece6fb3e8ea20657d3d72cfe57bede9)
(br 181
(br 212
(pk 5 9 0xc61f98e5e7b0e7091e1f88b897fb21c16535570b63b2cd727)
(br 101
(pk 4 7 0x79cf1d3e6b4f9564a358c44a7)
(pk 7 17 0x27e926c3e0a8c5c359f974461b0dd51c3eee0701ade2e0b82913bacfd89ae341566cf8429274d7222fe41123875ca0eeaf9b28f6961f2c64b6f69f0f3d5b4fc28c8436488dd5a53a2e371ee48d5c9c5cab92d0ec6f20a845c7fa4e931eb16d8dcc9cbe7b11ca6a1aa54f17110584973cc6cf07eb384e967a1b527f24242cf947991f14927d78f)))
(br 193
(pk 4 6 0x35678d6862eb62c5aebe8e5)
(br 212
(pk 6 15 0x159a8ef489791c1489741e424d75b2251a18efb40f6d4325e8c17814ee6bc42df6a2b62474812ea19199f7757179433c365e7757dafb)
(br 177
(br 185
(pk 6 10 0x10c861f5721b818464e574df7789fde4440f2f15c05365244af95fdb1d5b03c998b56214b623df36a5e34a3216787eb)
(pk 7 14 0xa37b6a69b45d0cac0ffe0469a8bc1fee9028908db488e8b83e1035333fc25706d893a312c0a46018baaf11a666ffb57423b3cda196ccd33e25abd5c8676c869c46af5bef955fd5e774f21b6a24cfb3cb88bc8fac25a1cd8b8f90c445b1110d3cb60bfbe0ab67d37c97a18eb9fd62f0cd7))
(pk 6 13 0x217ba36d1edc4db68b90ec699bf8e8987c149cb5258f1388c3c87f195d18bb43cf3ef4fb3a489f76b5)))))))))
(pk 5 10 0x3e95f6d00bddeca51cdd4ce57e92f79ae7f0fe3))))))))))
(br 194
(br 186
(br 176
(pk 4 8 0x1cd250426360aad63)
(br 184
(pk 6 14 0x752f0d439ec6fa12c6cddbea4ce7a2dc478d0e87587473d10fd5add058c6f0d2f1bfdfe0a09a7)
(br 169
(pk 7 18 0x7aa2b121abf150aad70d0063b498b8de2ab97aeb944713e88deda67c8f2ea2eb94b1261a9beadc6a04fa59a9baab5b8af939c541d485ec4b9cf22e378ea258ba11d585e9badba3096365cba96b8987a5c2b1307a1982a5c27e35e5fe12dfc33e434dade7f09ade930d2e463eb8ca236da856f0a7308d7f89231515e35cbabd39c3)
(br 179
(pk 7 18 0xf5cebb6a097456464f36b3c8d649f59acba92d58ad5ae0bd7e3f0b607a6258ea6d91f6b72b59e743a8661186d316c8c9af7f8896bb3ec9736973adea6b8c6b0c021b1764ac67bacd4bf231d89ed6956524d91c16988d1)
(br 181
(pk 6 14 0x57e7912257a546ce6579a869af3cad57c91a9121ad696350d360bfbad602d8a25e7ebc36100bc88689b28e8b938aeaf4622ab6a2c7a6068b81e98ac14363)
(br 182
(pk 6 16 0x35087afcf537c8625cf430d3afed8eaa333a66b6791cfed74d7edc1312269be226674d072958dca94d063b046e47888058ef5)
(br 175
(pk 7 16 0x75352563cd51899f2e16eb519fcf73c3aabf4699cc2e3626a5557a45e54271d3567d31503f97a55139bd0d0e86a0939ce17ae2156b3cf5c5a326c8ce6678a90ca8c4b8ae32d67ae87354621a73a2dac708dad9e135133c6d8951afa724c48a96ce64e46cf495d63)
(pk 7 16 0x6d17433f9b41fac15edc3336a668675028ecddac86696db4446978ba1829449d24dc26f22e3435cfabcdd0e135683a318273a60a97402db9f31ce63d76b36a1b74627323133e999740edce62b07f82df8bf6d6e73151d2ec07b5a8a311735bc92c4f2e8a96c3792f5976f2bd))))))))
(br 176
(br 159
(pk 5 15 0x134f533432198f89f8b4b6c7a5ee81f7928b44d45feb24622b5c4b43316c9defdd918d)
(br 141
(pk 4 5 0x36a89dc16913bdcd3)
(pk 7 19 0x2381cfe0d1bc15e4f666ae113fc560a5a2fffa30281af9cbdd85df31f56ad8999eca4a2666c9d0ee58ffc6273057189cd0686646236ce40f0d8fe84b062b918f5b4bc1ff9e9cc17fe367bf7bc03853986c26effbee028dbbd0ce501bfe77fe6b72d356b1a1f38a645e2fca86faf72cdd23c62531f07df5eeefc4877ca6c3ea64fceee4622d49869119)))
(br 192
(br 175
(pk 6 18 0xd48e6dfc6f589e99ea2fe6b5efa1b3df6e52b43ecf511652a8aaad24e7751b943244eafc7899a8a48bb5dca5b4ce6ef63)
(br 179
(pk 7 16 0xbf4321955e4235d67e86f39f412df7658df8b7cbab1ea9f5f9e6f7f88c4692832dfeecf47a79a11baff35aaddc1719792efd079815123bd5feb1ed68593644bffd23052777a507bded7)
(br 181
(pk 6 16 0x9da886193eb398cfa667394a92dae2511b539d36388673a76f0afa96f39968f29f86ad76b4b24119ee73299f92255d639385d94a92daeee4132c6ef)
(br 182
(pk 6 13 0x6a185be45e6edda315aa7e237b62d4139ab3999559d758b1d9f8e28568eb0790ff9ea17e81a45f05f49f9f429dc834327e9759258ef42d4a7a460acfef)
(br 177
(br 166
(pk 7 16 0x3486f95109af27b0e4faa137dd57740dcf833511f2887d9a0079f79173c8bebb840fccd45aecf51c1f2381435df7f437923e151029e81f5d9b40adacd1b999d81a6caecd2d76210f8be7c2e6baed34f5dc27e79a83c473d0551350788ea2fe0a0f1b7f3fac0d3d46d72416fed33d741e9a3b83cbb7e7ac7)
(pk 5 14 0x3d3ddea7ae7d26cc2e0a32f767d25ea0f1a467588c5c9cae9dce7f589))
(pk 7 13 0xdbad45b83667517f18cdf90d5bdbb5fa145beb053983c4686a20a1f27569bb53dcdc354c35adb727157b82a31f5e8ec6d0c1403e6fc59bcb39a6513dff9cc16fc34b608a22ac0ebf67a32e868776bb32e9cd2fc686e81cf608cc9))))))
(br 175
(br 154
(pk 0 0 0x0)
(br 195
(pk 6 13 0x1fe79381feac5cc71e8f6ab6b5b2249538b474cf8698b2f2754c6524349ed73ebb39057de7)
(br 189
(pk 5 10 0x67292e70fc749c3503ca3bfc92cf7f5f86f7f964c92830d3)
(pk 7 19 0x2d767beb8cf63b3eef2e0712f779ae7b9d9c4d1651c5cdd92c354d078dbf9f369df3356477ab998681a599a6b2ea66e68a87e893147359e516d591b7fabb90b83d453c979a9cd67b1c137f6bb2c9a9eb6ccc668af1537df63854871df7c9f445dad6cf6d5e2a67b5c77278efb1cf55f6b0507c3f37d794678a98f6b9cdf33219f31c576b177cd6c9d89434df5ce6ef9475cf8f))))
(br 179
(br 144
(pk 4 11 0x2be60ee0398ed526fe6e51711d6d37d7)
(br 182
(br 195
(pk 6 10 0x37869beb815646f7bac4af5dda1935f5deaeffe776b2532c456a66985c7d7603fa66cf58f7d7776c777)
(br 110
(pk 7 15 0xf999adc754c37d60a53f736c86837d77bc98e815ee17ae383c6edb3de0c775dc243109b258ebacacf721b70fbd778022183e628eebb3cc3e7799fb77d5336eeff81f1ded43592cd020177689037c8ca48e9375eab20a955c70f5c9f99a1f591d1aefe8188662c30ef76c7)
(pk 7 16 0x7b953e8741531d85f4315a52e376793f5977696678ecebdf5886409ee86686a36c0cf307ca03db805de5a1bc310db804d8294cb71e432dff51d777fc95f333f7ab71d67368723b10db5bfcc0203ef56fb5f402cf1d433d619ff005ac00be973cc37f9b050ed907472b2fafddf9)))
(br 202
(br 159
(pk 4 10 0xf1646f46fe37d6c7a5a60141)
(br 141
(pk 5 8 0x5f8d58f0d955a0fb6ab8e63b76797ec78cf9)
(br 222
(pk 6 16 0xf258621f88ef9bb83ce4c356cba4b2388e0f7bac27a6df6791b5adc18ba7ab7c327d269751aecf3dcf86907862cf976bc2e1f576dacdb25a660e5dfcb705)
(br 153
(pk 6 12 0xd67934a88a9f0c64cf2f3f9aab06db40ec0bcc3963770b91279d88561371e2b3bf95bf3f2eb7)
(br 162
(br 105
(pk 6 11 0xfe3badabc3fb4d654f86faea6c2664b79ed58acf67e0347e5b6ba6cfd54374df7c2db59dc1be0c4d92c68c744aa80c4eeb6eadadf5e97)
(pk 7 13 0x235561f0c56c0d91e5d551a6df2ea9e1f98f351b232d2577cd46c3e4f7981be41be6b66d6f13de61f07fb47987eb8e2ea996d8eee0d4fe4b79ad91e50937d36daff295928adab15c79436b65d67f8f0acb7c36fe1e5d419683cddcd8bb6a89ebf99ec79a8da59751eb))
(pk 5 12 0x25a09a572fef21a23c7605ed7b42bbafb390d6b35644a30f8cda23bb58d90adbef997))))))
(br 118
(pk 7 16 0x18f2e2bc18970fd6c1e03c6f97f2f7c75637df175d7a8230c4daaa4fa7866f9ab3f6e83f5c2a7da7cbf2e9b932392a4fa5869369e01b7d6923b0d9295e5a5546dc6d944b00d0e1fa4a3d63b0fd32985)
(br 184
(pk 6 14 0x86234a0db3f2e1b42968693d64a2ea311b3f434a6c3294bbba48875f91b7f90bb9fea9ab1fab75941)
(br 196
(pk 5 14 0x16fa086069a22bdb1eabef6defb45d6e556802adc3ee922dc78ed3)
(br 142
(pk 3 5 0x237ab767ff)
(br 159
(pk 4 12 0x1be98bb7417ba56788a014359)
(br 141
(pk 5 8 0xbf2787cd48cef9a91f97a86ef2bfda0fd1acd3)
(br 153
(pk 7 14 0x7cc8d7eee6c2fddcdf95799f98ff21b1bd337731ef7693e6f2cfefccffe96fbd7f8b6cfc65ea5d056b615b5e7e26b1e773cfc977e6312c6b6cfcbb7f2633f19f981da8b12dffe12934b9dff9266f57ad856f2efadf9f975eb7)
(br 181
(pk 0 0 0x0)
(br 195
(pk 7 14 0xc82ffd5e6ab65d43f44aef18198ec79a935e8fe4b949a6ab7c8315fa8d5ee8fa0f37dbe57cd4ff5e5d1abe8ebc661aa314814d0c0c26d7ded56dc82f6c16a58ed545c0acd8b9eb77d774d5b15f0594ffee8cf4a2e9ab6c70f9b4751b958eea27ef71e1fd3)
(br 90
(pk 0 0 0x0)
(br 111
(pk 7 15 0x63c677906a0f1fb4b6fa63fd47abeeb4d05df97adc6b33be61f6ef9a3b07df37c823be7adbbe68ec7ab7f2b6f8f6df3417aaa3b5b26ca27fde31ef25b7d3efa8897abea69eb73e64d3d3e67a4d05e3d26beadca7cc9ff7bb894bacfc5a0def4f52ed1afadb99)
(br 139
(pk 7 15 0x5624de4d9d72d33be80af7aa071d835eda08c8f7f9ac4753defbb88afa7f16df193496f9b57f9947b60f96fdea16e50f7efca75c6b1a9357aaf97a89ba94c9e4ebbd6f8f3fbdd349d71f)
(pk 7 15 0x771a7f3cd04bbdf278ef878dfac42d76ee3799636e3cabc962586fbbaa9a485cdf9699ef9fbe82df03dab6273957c457b63501cafb7e3509a832bb6eeff9a089a6a3b05bf3beab9f86f338f))))))))))))))))
(br 181
(pk 6 17 0xa6fae324e10cb7081c9caf4df5f581a1d5711ad93d3772995358293ab4cf7d27b5c65f5de8ad0fc924e1acf474df5dea677d6a16b9be6c6ef)
(br 182
(br 169
(pk 5 10 0x1cddd60a656f4a418c93f15bbc3f2e27e946ffcef0cce288d079b6543190549f5)
(br 142
(pk 3 6 0x5304eaf4ffbe667)
(br 144
(pk 4 6 0x218a83b9b1a06eb589b369a1)
(br 184
(pk 4 7 0xda460f17f54906a1c1)
(br 202
(pk 5 8 0x22a7e639d078341e2b05de3fbbc347750c1f7)
(br 196
(pk 5 10 0x3aef253dc74965d45b468471df7a62acf)
(br 190
(pk 5 10 0x1b59a185ac7b3e9864cfc79eef65778f52993dddbbdc55bbcb84f6b23b749a201)
(br 120
(pk 6 17 0xcf33e9be4fd04491a2ad9e2a19e6af705a646932a0ebb33c653f41bd1147bc11588ae2a4b1dea0866adc276704c7bf)
(pk 7 16 0x7f49431d12bd7f9aa48d3dcaa1f424b119dfe21918fc14ecf75198ed258f4c863dd5e4f31e9940deaef945a5341940deb9e4320a57aef6a41bf6e7f431d3512c3e2e430fddd4765582bba729b4294d05abd33effc80f949509bbae920dfbbd45a329275d28ac04f7372fd1fb45c159b7f27a487e3a7794d5d9a524971e137abf33a377)))))))))
(br 184
(pk 7 22 0x96071ddb8e2df6a6c26ffacaaaf4f0a29693d66d23c9af9a4ddfd5246dd7e41742632934ada070dd611c0e1baddd44461fff6e6b0567bf97dde86374a5c58ac486a4957cb75690f3c17d7e8f5de1923d9c12763)
(br 187
(br 144
(pk 4 8 0x693d31dadf35b0f98ee9b0789ab60d3)
(br 141
(pk 5 8 0x2086bae0db79b8a85a6d0d1be273e077719)
(br 153
(pk 7 17 0xfe6a2b8cb5ad86696d6f09a11baf6b3fb5c3d339ca2983908c9b827ffa1f4f7fbca8ca6a7f7983260ae7b4e50f33705fc7a5d53fa417d197bb683bb84742d6a329892ba33b)
(br 169
(pk 5 10 0x1ee1f8462397580746fe1aaf834dbb9453d6ab7b7)
(br 183
(pk 5 8 0x6df351d63ddea177498a237adb485de0b7)
(br 177
(pk 7 17 0x13341bbeef3dd4cd43e5386094ebed653f6ca6c71147cd4f1eef15078756a01b132f2c4af9359cad8f43c59adf157fd61fc6dbe722a5701981e85ee6e6667b3963d3463dc1f1741eeedf3e1bf907fcc0331ce7b4020f80634807260a73a21ead83d49fb9deb7fc6ad4dddb83cb707e73ee0143f31ef4cdd3c7b663f390386aeeb119b7422f8aec6c89352da1f998fafbb)
(pk 5 11 0xd86a83c78b4b7db4cfc7b9cb6a5e42da349b1a1ba06e9b6d4bf58031b074600e8b7)))))))
(br 169
(pk 7 14 0x210ac4c87fe0acab03f6f82ef5b48ccf0d0f817abdeeada6f80be66b7287b9f154b834754cd745d69078b64f08cba0d33afbd12762faff03c9e4b1a4ab039185c1e85274df0d01e1a39158ea470bd13dcf82f9e577ebac0d0ba5b6a881e479b12ca24b0c64f5993bc96073dc0efe5303f9361aa209836ee4b46f3adab7)
(br 202
(br 152
(pk 0 0 0x0)
(br 183
(pk 5 10 0x1a8c563a59bb87b9c9f3b343f26d258daa93c2dbd757e459fcc752581f475cac4b7)
(br 177
(br 144
(pk 5 11 0xd5ee8ed66680cd0cd6314f6ab2d9ad2cf703a3)
(br 84
(pk 5 9 0x29727cd720f2ad6e980fcfaa80307eb3bb703759f3bb78301cbd07b591dde776e5f)
(br 190
(pk 6 14 0x112f745cbadc1b8f9cbd2e83dbae44707f705b2ea3dc666db707a8c5719d5611f3116b8cc6b12b36f9f1ba2406d0d7fe37a3d440e6db72feb0080f0c61)
(pk 7 13 0x4702c2fe0380f332bc0faefb7c12cab0f86277cec5c25b1c3eee3d05510df3beb5b1ee6f02f07c9636c49a94dde695983c2b77a0f121b79f4199a0fee23cdb0f9cdd7791e1f1bab7fc2e7a1f0b83bb8af8ea2bb7ac73fb68e9fc3c09ff7b83cc717dee720d33e226eeebbb30f73e6395c731e8e275b7))))
(pk 5 11 0x3700c5ce68341e5a177b8b4e7e45f3dc3daadb9390296a34929951d))))
(br 183
(pk 6 11 0x1c3d5a1f17516d3683cda40a196f59a6cc6d437721f98217516d433e6da6d25eb0785b4b7795eb7)
(br 177
(br 118
(pk 6 13 0x77c9e150b55ac6d552bedb6e1bd65c3e3becfa666399e9998ecfb5a6ef4b008ec2a4cdde82f4341ebe7fdb8622e96c98f4ff263b8673)
(br 196
(pk 6 12 0xf845b2b9358f7b72f2e9fc0e228dc32a9dcfe77840fb44d552395cb90ed63d4cdedb58ead93a5d3)
(br 199
(br 111
(pk 6 16 0x57694992c4362ab5064b16d8eb6f8a86f67cc72392f58b31bf71fe6dc63dee4f0e4dbfe1bd4fe7046926a0b68de2aee096dff8ecb62b542dd89dc8ead33d62ada68c4ddef)
(pk 7 18 0x77555b7b89611eaa6dabb0e479e3ffb73c9e7f307984c9d0f9348ed27fc453c9dcdecf862581a0782b692155b70fa661ead12f3cb12db6934681e072767ac58e31cb68789a68c3bb71d8de75de373facdd58332a01))
(br 193
(pk 3 4 0x5b1d3587d3)
(br 190
(pk 6 13 0x1897bae8ce51e935357f1e2d0c7b134d043e5e14cdc6df6b5d131372dd3c7abfb402863e69340fb40eadffb12691bc9aba012e73)
(pk 7 15 0x2bd8946312b126b1e6a1ef6c3b0c0d58962f70ffe33e1e21e7d3ddcce4ba073ffbaeb19e36dd0d124e8c9986989f7270a02a68cf46f6d89431d99ad8b814eadadeeb1fe7f6b25c3ab4ad7bb53ab178479018b9dcaf355683d8a34bc91ccf68ae31eb111e3455d56c495cdc71bc149cfbbee434e03dd58b9022a8c756c8963d3))))))
(pk 6 15 0x3687eead03e3c0d1bde8270dde43779b00e1bfe8b701e2b6e3acc4e13438386ed32d1ea3d468daeed66b66ba860feba56efb3f6c5a92f209a4bd6ff315))))))))))))))
(br 176
(br 186
(br 154
(pk 5 10 0xc67fc65f302f3eb5eec41d8a63a5ef9c6218ffc5dafdf3e93e9f4ed26a28b8cc3)
(br 184
(pk 6 12 0x168e4e0aff05af3f924014e1a1fa965d68449d727b56a5011304c2ce826ad65f762b5dda552863bc456c3bf8142de868e8b9fe164713e9)
(br 97
(pk 7 15 0x12a188ff30b258f30d1541057b434a4bd72d3ecbf9a711d5ee222a2050b51953c220a2a86169325a884df23b41512b89c4ffdf822faa22713e05d15e67763aa8ff5238a90b25a895623abdc496a251fe798285a312a7d7b58a99b89a85f485d446dae79555154401fe0a28ca2c1323a8aa207718641be86938750b221d5449d06fc3ab1ed787)
(br 102
(pk 6 9 0x7300a18fae60a23ae475a30e355100a1865c3fd2fe0b9a780aa55bf31d21c3454e6659d49515691)
(br 182
(pk 5 8 0x11d5acb15a9c9f5ec5ea24b1fc58744d5e57d14387)
(br 87
(pk 6 12 0xe61489ab5b7e6098b10e5d098b3a95a37b68284b05527309a727f763a05bff5a13056d5216921bce8abd)
(br 192
(pk 5 9 0x145303174935398eec8f008ba95141ad3d9385d4a18a90c87f321fdff1fd4d113)
(pk 7 16 0x7ce5ea20a002a4ba525658b89c5c354f7c871f82d2f00a0c5c9d448fd47911925552cb39869941ad289cc17517a28bdfe27fd2794fa2a01a4cadf98f9c193fa87746fc4cfe2aa2874cc1439a8df8986a9c36b4758e5696de38d4ae32fa0a737b1d4e511da7f76513e8c87e24ccdcef50fd962eb47405f91d8728aa8baf905faff170d13e9))))))))
(br 106
(br 154
(pk 5 7 0x6f3b889715c046cafa0d962357c5fab351f)
(br 184
(pk 5 11 0xaf2f846da3f0bb5d5acb3bd975f7760e8756548fd285b2d5c8f)
(pk 7 16 0x15a2a557f41511c6e5624f5f171ab2741ba45caca4acb779d09cafa8a673ad0fe170e448a8bbd6bf28ea312654c8d59dd4c74467739be8e972367139bea31d6ac5d386a7756ad93d8875261a2f99eec93e351c4edc3a8ca4e46ae3bebe388dca9c3fec3d53209d5741b2c71c756adf7416ad711b2b7d0fabe1ed7)))
(br 202
(br 196
(pk 5 12 0x3bbf85804be7f5731f784f4e5758ca2b8f8137d765fb8356ad7)
(br 184
(pk 6 12 0xcbf76b8be1363eab15029956846334aed3f52ae2ab19830e98cc931aacbe0176ba195b123a4fc654b39574f)
(br 182
(pk 7 13 0x53b0eff834151c7b0d1dfe023561db891c140be0c3518cc0e0ddcad43cb38abc0251470bf705a9acbd93afc531aa34eb10d82bdbbcac1664755202a887d9a471a5f9bb69f027d2a9468306ae258305fb94c2d064d5171778eaae6589fa72248141a3e9)
(br 110
(pk 7 15 0x798ea4d1c7b5276f96c4f19ec9d054c5282cb637a5d0bf99edf306ee0fe6b1979c4fdcecd1eb6bd8e9ecc951bb273cd17c8c658cc7efa4419e6b56822965b9e31257488c5a89ded3494629c638c7ac62ae9f63d6349bd99bf107e65d32cf9a081e31f63bde2511bd91ae77b519591eb1a9dfa91fc3e4fa6c6f6efe957)
(br 190
(pk 7 16 0x360aaa3b7f017a939a712a1bf936e58cc63bacb5c9ce1a7be48e0aa4e6ef498c40ac7fb858261f46257ce6b2c8127e71358c3e207bdab3187dde6337bdf61c55e0b723b1bb0102a3a918c5f462a487aefda093983)
(br 142
(pk 6 9 0xe61cdaba7882c4e020b66f7c5c79b90edce074e93188d45f4621a827332398722e7f9cd3a485a3)
(br 157
(pk 5 10 0xe70bf18ba57e93f6293ffb748295350b1d)
(br 197
(pk 5 10 0x229495e53fa4b2cabdd8c943a94affc2d198c65eecb6a357b93b9dc52fb)
(br 187
(pk 7 16 0x1f49a9b18e62a6ad8f49271b637b8c8998c86fae61aa623163a6f76be4a2b78afb07cb7c73831b962f1e9a4799b2ea095958f03e1327e8257dff07a55961a3292f63e071a9ab3996c671939ee8a632712ccdcc4c5327f2462f615571f21b189c552a0e317b15dab89bdffa3126cb53437ba78b)
(br 90
(pk 5 7 0x8c526f6520992914ba3bfc7376bd380d3d6a322289e3)
(br 102
(pk 5 11 0x131189e64f0624e14267328b36e479829495)
(br 82
(pk 5 12 0x398c9020a398be6a571dca837b9384c557b7b85099b0b)
(pk 7 13 0x66d306a76a3363f1fb4901c3e5dd4cd07c032919a5751a75f7328760c54572af4ccf301fafb93dbdf1ff2e4f7c6d42c4c0ed8f7fc7ed241f519aa93b17a88580c4ab5799aa33292a3b94fafe1d9ef8da8589a7873c64f15490d2f2a663dc873b90e5eeb78bd781c77298c75ee29b1c6232f77319a7f7d551d8de36a16268f)))))))))))))
(br 142
(pk 5 11 0x17a69c13ca8c48f1d87c5176df9472a4e602cb)
(br 182
(br 90
(pk 6 10 0x292707fc9de435bd48b0a93ff1061c9b3d6d770ee1be2a4361f2ad05de16779522193d21d628c4564bc64e9177ac933778be9)
(pk 7 16 0x3b6a64e432ea130b512ab150b0285d148c6eed5578ba91442858262ea287365584f439d86858f50e3b2ac883eaf34b888bc6f1b718727e902e743e2f2caac4314a4fde1c589fbbdbb83066bda93769ddc099da8aa8b90c2d29b57813eef8346299aee171a7b43513be5fd7))
(br 90
(br 192
(pk 6 14 0x9d62da58bd59510f33d1759f2771ddfdb4f7bef673f9809fcd630c641b7797cd573ec3bab943fa7f17c65edf5dc7f3657186bece6ae159ef191939141)
(br 197
(pk 6 11 0x2c47dc4fe5d5be5d5de4e7f0fbbc364c4ecfe63cbef9b6f97b826efecfeb1fa4332897cae3)
(pk 7 13 0x225ee8358beb939de51f5d9a20fd8fc9efc57c5f4334f2fca6c49d5cf57d3b9d73d4a8d477350d17fd96c7c5fa5e2d0bb9beb82b229339abfb5bfbf18c72dfed043e0fbd56fbf11c3ee244bdc17df5e58c53b92bdc58885f273bd293c3912f7f60d3d0fc0fd4bdddfec2df5e0ebff3)))
(br 192
(br 210
(pk 6 14 0x1632a8b184c9c44db2698549768b83e954d248f45e8b1a632f76336c3cfc94a49ec8874721e36d29ad8555f41b2e627f1da4d1bf3dade5b029559ef)
(pk 7 16 0x2b17595113fb0ab0a589469d96a254fa7b7b97553faaa33e93f2eb1ef66a3e25fec3fdeb22bb2ded3dc4f0fa1d8a2a8982bdd1d1191dc75e19ce47975c0c8165fb05f7f0df6860f8adeeee0986f9fa6cbf1765f8bb40b6a89e95369748e9e3))
(br 197
(pk 7 15 0x6dd715be9dbe2fa89afb1f056fb0d44fae2d1119462615bead8af0fff658895017d304d648d7e1d3cca89ceebf155ba8365a39eeaf541b2f197e2b2432bf3d0f844f50cc1ffe4e57d86d442fdce2988eee3624f150ecee8e4683944bfdade2e5b590b1def57)
(br 190
(pk 7 15 0x1382dc49d7e27870fc06bdcb0d7278c52fbc77b9de17c59de2e4e87ea3d4d4583f522d3988e3e0c11cf7578ad1eaab7fb4bc5a5cb6b20fa4cd5e505ee2da1bc87cdacb6dfa9e3)
(br 207
(pk 7 16 0xe2470b1557205f5d0623b2d06fae217bd4204bbec5a5b1f53c6531fd5c54817d741cab792a1b18a6ae4197cb63e8d2404d1c27de4d52b2d0d196d3d7efc7d75f9e6226ca5ee5d597a9a9cc5a4ab25d7d716951def)
(br 157
(pk 6 14 0x76156565c820a5d07cbae73eb9dc8e8665fb145d05114bd7e571be6caf2e9cde7ed6f590baae02f39a5e52775f977d951d)
(pk 7 15 0x234e4082ca9cd06717561f0b19a2d3bb8d893ca65d195931ca83ba666a19a0d1df5d5c2f89cab2dea238f586114d299a303d79d715191ab7a9745af6323f8c2bff85899dc16327341038d61b2dec87923eae0fc5f1565a0ca22758d357e223bdcc62a4e4725efbdc2bc518f7fe4496a483eef83ea21334a4dfcee57d813c644a186bdc2cc9bbf))))))))))))
(br 192
(br 186
(br 182
(pk 7 14 0xf615ac02f1f6f573fd3e82b599ec9aed4564a3acf6a7fc7df614c72ec1480b1e9ab2440f1105830095dd5ae98aa2f33804dd94e8e7e048ed95c9cb2a224661f94f95a6e5761bfd4a2bac8c521483228bdcef45ba83091e66a4f3afed9f525447e820f1ac337e29540156b3a1d0c0a94ce8719e1bd5905dc198ee7223a66209a689)
(br 118
(pk 6 17 0xbb657e3063439a4bb7cd73fd57d827c56926a3287f50492444cead5e4741a1ca7105039b88627fcc6e22b277e71377cd65ce0a6b4bdd2c4ca22cead)
(br 202
(pk 7 18 0x4d296ac13152ebcd05de36d9783bf2072786fff7e2e7fb6aa9346f7a4fec27430ac189fd20f890d9e52e3655a5315920edad3b889d06268be725256573812e741c11f363b90a9b6b971d65cb183772931727d7ff03b7)
(br 158
(pk 6 11 0x739524dc1413554e13e2f095ea7283c0cde0c35cc53967029d76834f27f61b1794cb8220f81b3ff19ffdf4cf46379cdb565eee3)
(br 213
(pk 7 21 0x3a4a412070d6504dba6e73dacf0dad4bb4c6504d5b9c12673719cde490e6e92e719fa6c32820933add978dc151b189a79af99cdf504b8ce0f010a6f7f96e9db18f7e9ce1826ad3cc32b4ba7)
(br 162
(pk 6 10 0x1ce319b033436aa662f56be6a6c7fc6304f38c66dae5c56c13f4bbac7cdadd72e8364ff9d7a9c1)
(pk 7 17 0x4918b94bdb40337f4c6bc136ec3d333814bb8c5987730bb4d066700b1898b2353ae5d7d39bdb1ccf6dd87a667638601e6ebc4312f433db76e47bedc383e99ce51f33beb7a1bdb27dbb4e481d7ad09b5da63bb6735739c92ab7db4e28aaa224f0e2e2b52c3838696eaa8b8693a789c448c5d6e86cc4b64384c1)))))))
(br 202
(br 188
(pk 5 12 0x2804a5ee9ec6e21ae1a66e33f1f96a10d74f82358b596df9dec5f4bfce6ad27)
(br 110
(br 76
(pk 7 15 0x359aaeebffd33e1b045bd728e79aa7dff9db9e437d6f2781c019e36afe4f5bdb8a836fedd08aaca30ed6f00f7fb1e3fb27ac8f74dadea66b00de5556fb927b7f9ac43db9279727f3d5255f39443724f0d93db8ac9)
(br 214
(pk 5 11 0x1719954a4a08d4baa486f895f4a519a8d2c49e85b927a6e763)
(br 162
(pk 7 11 0xf986f93cb7d6f3e86a3320dfed050cb3294143feef0f74ee9138c57f5a8da37c129b57794d0457fcb47d5bcd38cc78de924f5bc67e6197b1bc53f3b5fdf5edf8868c6de44739ba6c6f86d664f49a9f1e6fe795f94ed7a23cdd5ac3cd1bfa797e7)
(pk 7 14 0x1ea73c736c6cfa951fda087adc7281a733507393c736ccd5cb1e33891ebe9f4f58f491963460aa44e355be95046a82944fc5af6cd58f25bf79b1e722313e50da4cf6ff12590fb2a3bf99a134e3e63f7b64613c682340d3d1794fa4af6fd8d499f0df31983e9555fc8923c46bb6dc83d3))))
(br 162
(pk 7 14 0x7cd27ec866a8359be64f238220b4be6fa93bf00cc09f7b6bf0dfaf66d0da81fdcb2d6f7b633f30711acb36c081ee60f918d4519e536f8deb96a5cb1a8fb06f63323ae5fd460a9eb2bb6b957d967f32c0ee2b97f467f2bd61abf8db6c6dd7b58fed6facf86aa7cdadc5f7683eaacf03a8ccddc88180ec08baae5f9e7)
(br 142
(pk 3 5 0x85fdc56a73)
(br 173
(pk 6 14 0x7bcf8863eaaf60a93aec8694235f9b6d7b8d03a4d8dc92bdd3d660292a81fbac895fc14b20ae2f7cfb5a7d990bde5a4951ec5b7292f6d67f3)
(br 179
(pk 0 0 0x0)
(br 177
(pk 7 15 0x197f39940cf4fe67ddee3ac9ce65580af9aa265fce6497a6b0fb31deaf93ff590ed44ddeb5f8effe7ad6494f67ecaa0f1b522e95d867c7d540f724e0681d02b127465cd1361548fb91da89bfe4207d692138d2e83dad33cbd99f9e9a8f4ac4549a7f3)
(pk 7 17 0x13b5b3d6f04e4b7cf3fe7cdb43efe7be56f3eb5a1a305bff613b1acc42478cb3b740e4fed634dde32d442a28de2146f1ddfafd82948f467c9ed6c6528103b3d66988fc7a4501acf84b3151f71038ffd93d3b23eafc8fb92e4ac9))))))))
(br 110
(br 182
(pk 7 17 0x3d536e94d48e39be448ecb8891d86f91cd94c89461024f4c32f71e4b647af6f98084f236eb12bac88a5ef088f45d8cbea9b70ca5115705aae56a433b3f63db88ab22ab6eb3f46fde556ef2923961bb8a3f43193dac4de9a512ac49e99588965b5ea22950defef4827fbadd65ee58be67b948de846c3fc50102309bbe9491cde04b159efe7)
(br 212
(pk 6 13 0x6327cf81e99ed648ea633abb185f224c74d6233892a2527a62d357cc5633d2e7162f60fe32703d32233e94af786782a6c616cad55955bfbd2ef38cb7)
(br 210
(pk 6 15 0x26cfec48eb3377b276324bd05a11d8cb4dde5232c645175eca49a7a6a0a57c9c869a71928299bf08fd91782a09660aacfd8b5246f1f4b4ec98cf647631f5f9c6522cb)
(br 162
(br 179
(pk 7 13 0x6d2de93477f552dd4cc44e3239b217b2927bdd2d96692428652f72bda19137ea8567996ffbbfe6359499cdeef557d0acf3297dfe10bbc8e6f7f5ba79f149fa37a0df6d0dea9f493684f9bdbf)
(pk 7 13 0x1e4f52fb33ae2b0afdb430bbcb3ea081988df482d25d3686d46af9ade33e84b7c53d4165a3321ebe664363d378f533fecb825a3ccdac08cfccd41af6c632d67d7b6a6c2afbfc23b1b2fda098cf4ca9a3bf))
(pk 7 17 0x3348f9f3a45a325d7186cc6686f69887c217b026c3edaf73039f1cd437149ff4b8d88ebbe8fbedee359f2664cd62bdc6b3f314f2188948a59f605a8b4f7b1c64f4c75d28da359f21acbddc8b7fb159d7c64f4fe60d913aef6591145a2c82a3ac58d8f5256becb)))))
(br 190
(br 218
(pk 4 7 0xa2fe2f280b1928deda9893fb)
(br 173
(pk 6 10 0x7b40a5173d8da651556af24cad5449bbc032b17d619433fbd467aaa2970ca1adf9496e01)
(br 177
(pk 4 6 0x6d1735cbd6422ce445272ddd3)
(pk 7 16 0x16959e60067995eb14b2c6b421f865667266daaa6703e07c8af712250c331ed515b5bc37b32045fc2e2b1ef1ecbde98884422d49eb910b3ec081f9cd5bc927138080d3cd8699fce71bc1336bff25bdcecfc986fe253398fc32d72153634d3dddff35965c26b39b35bdea6b988178cb70b89ff381c6fe46ef76367210097c87276a8fb))))
(br 182
(br 175
(pk 6 12 0x537b89c775e3a5bb181af17f78404a907b3c520f67d7be8af520f5742238202413dc9cce7a1c54a69e80a167a4abbe958528c2b7b6821a0f577def)
(br 120
(pk 7 12 0x5511b9cd2bac49e98a5f48a08f71b123a8b7299b94e8b3f577a7def11c855ec909389e4ecb0d009bfd3d4ef4fc45197d2349b32137598245be47075592471516efa922f91deac88bcfc5)
(br 185
(pk 6 14 0x28b4dde26f8de1f0369c2fa21a6538683191149c1e95de767b2b94df614bfc4351a6fadc87277d00b6acf9)
(br 115
(pk 7 19 0x372938a09748b544a4bb31c578aa88be678be9f98e4e67f633955c201158210f5ea22aa6cff6828d292f2331c9f940cac6709d34c75143ac6bd314f7c79efa528af9debbca2431757aaa8eed89d0e3b8484561a0f010f5ed9c56f2263772fd3dc04cafeb70093b8a5723cfc2a417d437393c25245)
(pk 5 11 0x27515644df299bc3e417d596d3e8c9b39e4c3e3b0134fd9ed5e1)))))
(br 162
(br 173
(pk 7 13 0x2abe8c9b23431331f1eb6d44b1af0e77b0c8db556e49eef05545f29351bffe0acdb69c51c27a336e885347f91bdb526e24f13e886f477bac432fcdb3abd26d632433d172fc24bf67f265ac46487e4acbb)
(pk 7 16 0x10e0437a8a3226fb0bbaa12035375628346437da7e9ecbb3ddf9b431442bdb6878aa205e37bd531314d4fc2eda8269377cc6a2f6ffdff319e8034c0d08f7c8bf376a6e3e44f535ca311a4dfc5c5aa78d47d871368ec6a2d75884c9629741e1a2b43fed6268ad1cf2aa5be2b63ce2b12b163d9e8d26714991f5bd358f5aec59647bfe7))
(br 142
(pk 5 9 0x9cec5c79c08884502258723e622f8448fe2c273)
(br 206
(pk 6 11 0x10fe841b76677bac49e101f206c8bbf68e07c5da15146fb204c5d44ec8fd6512722d1bffe32e6495)
(br 210
(br 188
(pk 0 0 0x0)
(br 158
(pk 7 16 0xf9fc1e97b5acc29ff07ac73de806029ed99fc8f4c8a53cfe509f8dfec9dee8427e37fb1d93a153d6730503d4dee0b06fc73053dbd67e229933e97949724ea7ac016b43664bc9fa47383641da99ea88ceb0b547fe349)
(pk 7 18 0x553982b3c13a267e35899a0e26936141efe38869b3df328464bdd8cfe9c7a27715233554df7725dd174349929d9383ab8727d50df996e66208a5d59b59bb27b13b1a4ce68eb26687b66fca89d72e9cdfee41d7f372cf98df8b305ddb162157efe1d7159bf2116c9894a7a5d8772c60469f98ee26ee567ec4759289cd23f6238f06d448c91f)))
(br 218
(pk 6 17 0x1f41f2727a111eb23837567a8a328972dff3988cb708673f51a382ca10805afdd9d949166e92dfd29f71a5459e5131daeff195)
(br 230
(pk 7 16 0x8327598643306c59edd9ec71c7d414fcc716db524f68d0dbb6a1cdac816eefc7d23e490fe488760ad643abc55250fcd905c15652f4081512d633e1c2286b3d02ce45be22f48ba1abf2722e2eac868bebbb36ee508ce68bca9217232275692b9998ba7a22ce45dc5d767b8edace69f88c3b39b2b1d0c5b39b7e6b634e1)
(br 158
(pk 5 13 0x5301471c9cb62e8328cd891dec41b18303eb2cf192fe3)
(br 166
(br 122
(pk 7 16 0xc631b6df31d191c46097a5d227308c5dfb1101276f3250cb6d422b783d0cb41a79172a91eb904c9220f39b1a1d8966bf2f80486f9367f462e67dc5865ba40fb2c43e47902b943c9823efb1e74fa087d73258cf2d3e936f1d22ff5890d1bb5767a5d4667dac12c604fb492fd92188a273c46b4d224175d99cc131c873b35bf98e5f20816e47a5f597365)
(pk 5 13 0xdaa27d624c72e9aa35523d6f4319fecbeb1288beb1f7))
(pk 2 3 0x4367fd))))))))))))))
(br 186
(br 184
(br 144
(pk 4 6 0x262fc8829911c9e132ef5)
(br 196
(pk 5 10 0x882fb4315417d2b5085be83a16966df7685e05970502e1d0d53e8a8eff4f6b)
(br 202
(pk 7 19 0x1adc4d632f216db041b6c9698eb292301b524d6da624b1fff6ecf05659aca531e287d815fc2622f8ce7c35beb948429f1b4c7db2ca4340ac35b8aa11ffffa631db7386a1bec133dc50a5416b57)
(br 118
(pk 7 19 0x2b65057a1a5e5caef6511fe7d2b455b6ace264c6e20601f3a1d9657df31a823d258936b9892c8fffb13167edb6b25e33592a1ff65b9c4b1a8763e91c44417d859e98cddacf6c72f43930d33e1a961a553e93f264b27ffbf)
(br 120
(pk 7 14 0x7ccdd5c57d2392cf5bb1a08fa84393892fdd05dbd5ed9ea92fcba33d27b43c662df68347a3a8be2bb1b6f2a0b1870bd09b2598edfd97e7b265e65b1d9084acbae76eb2222a0eafedfea4a3)
(br 115
(pk 7 15 0x56863aaf2efb3db70ec7ba5df7dfbf74ab47b6ead3dab51ba57fce820dc75e6155038e4235a49fc5e3b3e66edaad0b1d8769ec5e3733a1569db94c5e93e49f57ca011da597007cf43ec4b12c7687278b95055c36fd27abc748d0db8358f05e24742b1d57bea5e5e56341f5)
(br 195
(pk 5 16 0x3766fd8685a1c573c0de7fbbf228415d2388baa91054f4337)
(br 145
(pk 4 8 0x21379e678a8422ea81d9ccf6d4f9545)
(br 95
(pk 6 15 0x946db57ec6ad7d128ec3a3b09b2cde4c9f9f08a5433d65c385c9ec481de6134864d5bebf117acbe71605f3d546c26bf56b6b1be911eb2c5bbe058ac8abf9)
(br 105
(pk 6 15 0x1cef5f50a581c76876582dc55a38a58ed0e37455524d5a5c26841c5ebb7687cf979ec340b858903bd949eacbe86b3b6ca440d291bab5eb3bd9c43f42b3ce2283f3)
(pk 7 14 0x6249ba57008bca6e1f9081c3f7a25aa3b430e10606be7d7238ece0aa5c659e57a874b026f45d0857f494dc852f9e4c87962100a5876e20e0873f28033a2dc6a856fa3242c495e51d131b4170a4e57b632e0b1525877542a5c25e7fb69f9791)))))))))))
(br 202
(br 190
(pk 6 16 0xb89e6dabc37d73fc3bacb36d5fe479be6eaf34ae4d507fa667b32aa26cf03f2dabca3fcb96d5171d6dc1447e79ce0c6b953928b)
(br 188
(pk 5 13 0x1da660effaaf38526e5c6f26aa3b3985c1a105162f6db2ff8cb7c63580a771)
(br 182
(pk 6 12 0xa5d232833b0fc6399fcee3ac7179a652a28568850553c3b00a7490029fc83d2a1fd13c394131c015229e72187e3d0d2ff43a2a52a6c5e0f5197f88eb7439164b)
(br 160
(pk 4 9 0x7e64420794dd9e53e4b31254f83)
(br 145
(pk 5 12 0x372a19a0877dad395d05b6551a652cf35aae3)
(br 115
(br 179
(pk 5 11 0x2a92dbb5805447b75ed61b6afcfb586fb6a8b7c633da553e42af36e4c76aa9e5ca7)
(br 152
(pk 5 10 0xafc6631ac038e0d4c3a872f2ec62f2aca50d72f4f37e4b)
(pk 7 18 0x52cb6245f1d42b31d5e5d8757ae31dd2cb1726cd58f2ec4f1a1135081d070cc5209e3148a5ba5e860de939ed4c432e1743935c92c86432325c1f96e270ed3c26fbe69741eba9cdd2bb2d939713fa37423a1a431d4396f60ba1a8e3078207e4bd0cea4fec36da4f7b428704f6c7bf569e38a96c26a1efa1a710c9ae4029e530e4b95e5)))
(pk 7 20 0xcf98e8f27b3c76a213c64fec4e3a0f946336daa204ca8a2dc778cc76eebbfa65823d264fcb5cb7c704cb0de9367d7e4f6d59bab967e327e771017c5e01fb8d7284db6d0f5e62a24b6e921bf883d9ee71d27833e89c4d7e0ed8f8651ed36356b980e4b56a51b86f51c6852528ea993dc7599e6b678af6e86cf5936daab8fc98d0a4b8ab529d93b5)))))))
(br 190
(br 144
(pk 3 4 0x6adac47431317)
(br 204
(pk 7 19 0x2d0b68b7c4ba6d51006131904c044d27276a22c568b376d520ad44f42b4d161ebd72bb67d9f9a42c9adcb82b6e5b2894ac89cd8c6d158bbfc8b8e6adfd945e46e449cc6f144f45bf82f1929958dee182ec8bf1588f43fdbc1)
(br 160
(pk 6 13 0x19c48366b5476fe9f2ac8f5c8e4f0dc33891dad876015cade937f51374f13fd45e583)
(br 173
(pk 5 10 0x3f8d431e4db6b582ffd3db9cc2e86aadb8c1a6e73433fa9bda8a1974037e26ad)
(pk 7 16 0x15ade86da21b6ff00ed6c647abd6fc9fe8c1b70379ea18f76fcb7c9aff9c68d30b6dc0f28b7fe3b0583942d0d3cbfc1b1898e34ae30c1755ef2db8dba14a5c025fa53743a3ecc6e60a55eb7e544d72974760a37f6733214b3dec369b1d91654435243f7b3da615abc5d2f8339b191)))))
(br 196
(br 182
(pk 7 14 0xaa42da42faaf4b05b58ebeabc9ffccf7dab0e3ab6bcf42f1d05f50ccf429f064e0b258731c4a2e0c9c1e3eff51866c16aa791f75d9b00ccf04d577dacc787075ad5ef6fb0f06156e94e0ba2265320c58230e3fad)
(br 117
(pk 7 18 0x1399e2a16869404fb0085be9f61a515fead7a8f6cf15367a649fc928c9f352910ca5fa0261c558e093c983963106169ec66d5a4e5cc6b9a205a57b048ec3849230fc761c5c1938aa8b1d5)
(br 154
(pk 5 11 0x1b0fc7515eb5bd45175513c3f1d5ce2b11bd721d9f6dff15)
(br 187
(pk 6 12 0x298684b08b836b27150582e1dace64e2a960b01907ec837b7d6b271520cf327154bfe035ec461e9be8f5278b831593)
(br 197
(pk 4 10 0xf6b23aaf3d9973be85dad3c0f4e83)
(pk 7 20 0x16e50b6f1e53ae1fa1d335d91d4dfd63a5d456b5b3c3aebd31157f382d81e51664d64ada2b578269fb3f86f587f04aa07f365675e1eaabc5e985a78d7eceb81efe6ec67ab50f7d6dea2e4f3ab17a22882f1749422112c53ead51322f295911683060396d2a1a71cd22f0791d0d09cd5ff427e7d9e9254f60b6989b4e2f4ce62ac7))))))
(br 182
(br 204
(pk 7 13 0x10c54dca59ebba51428172c7b0159374b08805f6b46f44431d3b09aa477590796292cb3cdd7f311d4b56a8b7639d49e8e9c4fadd28c874de5e4a6e22e25e623711a286b289)
(br 144
(pk 6 12 0x3784c7b68c120cc3b0487613578251dad09b430090a990604c9a122aa5c7d43114bcaded86ce786751e5eb0e117b62f420f1de284ff)
(br 94
(br 153
(pk 5 9 0xa6eacfa26cf11e33d5f269eefff28aa2136a17519f26c3637f1)
(br 169
(pk 6 15 0xf4657ef55dd16e22a8b6b13578650434da13528a8aaa0928bdd434d9444caf025d3466d604acb303b769fb06b9dd2289927ba45ca0f)
(br 177
(pk 6 13 0x753768341145067beda0fba1d409bcd00a7867a78b6b0eaa6a427bd45bd86949db4d35d128c12b12dfd46bc5542cf3d0a13008ede5ad05d7)
(pk 7 15 0x290d578716b98b62abce9e5fdf34e904d1994413acc70edfdacd64b7f3dcc0edd1d2a8dedaa4a6fe8319bff632c7e2b12dfec50ea48a4ad5f062bde3a963953e57a629d9988bc6f1d1b2914549523b314525609ac551afe244f6579d0085a0c679c3a0aeb86c097f6b3b6a2a480275cec1))))
(pk 7 19 0xda35b9cd8e910b051bb5362ffe1563605872011399a12153e27b7143ce761d9a427dfc1da51734bfd3679b9585d50fed7ec142d241ff42acf6b350529490b711dbd1965d8a203242c88512b45f28a3f42c17249342a32e7e7f3db582bfb761622f513bbf05da4a5526e51fe376ec0b7e0f0b448e295db3de8d82cbb5fb8c3834f))))
(br 118
(br 187
(pk 6 16 0x76736be2162786a1d2706c671370b7f0d3f858ca0be8ba2a464c4d5a3fca9232b2fa278ab8b582bd416583ce61ac67f63370559f61dc367)
(br 197
(pk 6 17 0x7b013c69bf40bb5fd22f1307829aa57a1743b71356b357f45c4cbb2507a1cc85acab42516837b15631db886bd1ba4ab4bb1959670db556e16e2a687e7)
(pk 7 17 0x33efe7f161b2a19fc371bff2e018edc48e1b2a792622f06466afd6ff33f0526c98fe1329f67d31157a2d66504f7adb259c0c96cfff6e638dcc7398ee1b38774db04f3f1d42790db7312ec4f7a4b07a5c96933bbaf184f6b3bb4ceac1dd6b57dffab16d387)))
(br 188
(br 144
(pk 0 0 0x0)
(br 154
(pk 5 14 0x3ab7a99ddf5331e366d8e3a62174c42ef5cb57bbe96076edb17ff6e0a7311)
(br 204
(pk 6 14 0x37aabf8aceba9370055a01bc8e38b1c538e1bee24707131272835995f423cee9279d929e928cfe565a48c8b2b5904464583fea08dd46682b3ec7a22c79d05a5117d5d4b)
(br 94
(pk 7 17 0x3df647a683000eb1122ff6af4b0b430ea1804f686d62bcf9d723d5fe453931b267e417f8cffbab9e1ab0ba6cf1941ad2c868edbfa0c4dbea337939b0b1791c3aab9df25b40caab7a78b41940ea2e543532b7ea099e95f7d8985257b24d19085369fb2b5f4b2f6fb2865289dba83e9)
(pk 5 11 0x39977f1ba991dc64d54e2af1313923808ec2ce27d00d0abdc5b9390b83)))))
(br 160
(br 179
(pk 7 15 0x7f16e51d4b128ea581c063cdfda42b65a1bf9b16f0cadf7b6ef9f4f651d4bf20127c186ad4df4759475964a22ad5be7563d26ad93d1e13e55680cfbd24b7e3be7d67eefad93c0ef594460e1c6eb786ff596b3541763ab309712c1927d5212f2bd03a765c964abff52dfdf278cc9847c30c7d944b1d97255d1dfe31e63c6651d4b1df91167)
(br 181
(pk 5 10 0x4a0f27ab5eab761c7af7c4cd9f63c8bd59c9f314293249356727fd15)
(br 175
(pk 7 13 0xdb7ba070ec02f308756a933d3242fe21cfac5670c95e1c575d2abcbf81e67df0c95c769e1919abe931d93d34b8ad552ea5671b2aafc26018d9df1bf30e25b2cec0f2498a4f099d)
(br 204
(pk 7 13 0x192382073367cf48e76134a83c15abe7e2dfdf7a3d0cdcba574dd2cef9bd527826abe963b7a3797217f13941b85e93269126a0b9ffa97ee9569b92809293596763d6d5f8ca594fd)
(pk 7 14 0x19f08d917a59d733f2b0085296cf8040fdf12c0fea11e1d55a86923f2d992725d4a7e8130ea4cc75efbd6a82b32feefa5840d1d265524c974664cc260f25f7da060295aa974577ba2b2abae5defadca431e81ba2ade7ab4303a1794990a4edfafd870ff2e791c74add1d53133b374f)))))
(br 90
(br 142
(pk 2 3 0x5d491)
(br 173
(pk 2 3 0x59630d)
(br 179
(pk 3 6 0x8bdaca911e3cf)
(br 169
(pk 5 8 0x5cb7f931792d7ffca446b9170b96dd328990c921e3)
(pk 7 17 0x2ee244bd590d352ca179356d0f5cd4de3098cfc62ada5dbf097e78aafc4c26306f4ba3f33d0fcd6d33c4b27df93a35cfff612de4270e4f3383d5e3584c0eb9f637bf92c137f87525d108ddc1a78a4dadd59c67473fa59500beb2391ef3e6fae40e6c467376bc8f5c81c965dfe039761f3db71a48fe6c4785391)))))
(br 230
(br 212
(pk 7 16 0xfd0cb982678bb270da1535fc762f2a09fc896e77e133d5e98c83aaf876333a0d919c744d2b1541857199799c05e5733d9176d9415e79392fce40f8f21f1910aa99cc1b136d41c639c3bf)
(br 116
(pk 6 17 0x318c7fd0f5db880bbd7fb5e323b771fa1bd0c6df4c8e3eec86dc533220da1e791d726737941b95beb3fc64331791dba1d1306da1c7da4a19b9f477fcdb6df88728ba7)
(br 204
(pk 6 11 0x6d47b1b3cdcfa6e6337978cfb74bb494dcc64e873e5d652cc67be95f82b374b1db7706214a6ecfc5dfd5facb3fd4e334a1336a4df9ec752e7ac9bf1)
(br 234
(pk 7 16 0x1c73ba96ddb71991cdb10e3bc5e47136788847a4cc7fd54d5ba5424a23be93dbb18dc4de86a35f6dd09764ac78ee7e2212ff9cc76220b7e8744856822a86e91ba5fa67b69102a56d6337430a9ec2896f5c77fefdbb)
(br 254
(br 197
(pk 6 11 0xbb58a95e6d7f35cfb885dadc4e6f57fec0ad60f43ca630d596d4a862ee3f42f86a7)
(pk 7 16 0x822247b59ab17a67f1a550994964a48fac1bd34266d2b3afdf578b86c9e525650b9d68f57b71494cf4beb902ecd9bab6e7c2b7db94b36ccfa18ca675f8c03534dfda4a508e7f2f0ead2cdbf66b4f2e31a1226a328c3dff0c67d5f0e4bcf4171d931ccf3c0a523b398690e1d05f4df88c613f651429cc4f052872f356dafbef3e999effbf))
(br 102
(pk 1 1 0x43)
(br 162
(pk 5 12 0x2bc3ddcf9dd5c8561779a6ad05eafbfccf2357bfb54b0a46949b3e7a5f3bab9c5e23d1cdb)
(pk 7 15 0x36da22b2d64309949d59b57ca1265f4c650cf4743a86b16ca679e67c84eacda1ca9c051a061fe5abd2cb20bac59979ab87089e6aca3127fc142eb34df7b8c13026874dfeada7c07d33d1d43cf1645d9ee7e30be2e4b3f954fd23ea763f5009eb1d93f3e86999cc37fe9bd47f36c5e13437ae3bf))))))))
(br 216
(br 154
(pk 5 14 0xd97e7b96b929bea4d2c2e9e0579646b92e52f59b6ddb0df24d3ffb75911)
(br 100
(pk 4 7 0x876ec2c5e57be9ce57d243275bb7e4b)
(br 204
(pk 5 9 0xdd05f4550b6c2afaad37e2216be29bb56a3c6ebf1bfd41271d594b)
(br 234
(pk 6 12 0x1b48f56b58fe548a0afce2a47f19716b6ff44cc5c27c155717a1272af4f12a1a98727)
(br 162
(pk 3 7 0x29ae75a3d5ee2bf)
(pk 7 18 0x1ad5a98aaf870527029b5acdad5341e27b92bc8f258bb5ff0dafdfde5542b654ca25b74baad1d152701c5cd66913b1508962ad684d70ec733d0abe9be11ebf4f2ea49271567f7e6616e8d8735ebabeaf9699761ce7c4882a44c83aed6afa64a5f8155f291d3191d4387b749f9c05177f1a2b044e2e6d7f17950cadbf148b898afd))))))
(br 48
(br 153
(pk 5 10 0x4a28a0bc0e1f8e9a281c3f3b70e298effcf372763)
(br 111
(pk 5 13 0x961c938ec3d2312db5adb8ef193ab7f89c4b03abcd2f38c89cd28e6e23b274f)
(br 83
(pk 7 17 0x2aca4e90d05eb90fded83f3af6ec38a8524e96aaf36413d32914d5954502aa964a52fef99ed6bafb3bffc56a76df225292ada642324d9b5cc27859e79af3a272bcfeafcf552aa7a0c9fd8c9fc67a980de6fc9d5a16c91d1ea4b2c9d078f228cdc0aa5974db5786d57f9b8efde3)
(br 97
(pk 7 14 0x455a1111beabc46990f9fecfb24a6831364c75df56eed9469795ba2a3d71347683d60acf979249d194ffdf9b89476924e2a526967d52c5fe6e9e31d064e4fe8cfedf186b4b84ae0f295694e1c1529220a9e7386aa93c671d9)
(pk 7 14 0xa2c2ad2ba58de071e497bcbe835e9dbe24e137d086f7e1d9e4f6325371457f09f4cd549edce7060378a1952407cab92acf6941fd27b1acd3c6509bea2a49e9255a57df2787ebf3af6ec3b1ed)))))
(br 20
(pk 7 16 0x376fe45d22ed05f42aa6c61aef98c4ca603bf31b7054dd9d0ea72938552a9a0bec933c3936d4d8cdcb96e88525f4761d8f598c7e67fd24e156383f056b71271391c26e244640e49fd8ca0beb19bbf9bbf464a7569612bcc2f6bcf2733b1d90de21d7eafcf53fe731db193c3)
(pk 7 19 0x6ee0d963282dc6f29543595318f8445edc750ad3b74b2c7138ce4fce8309add0d4c9c0f97ef49d2fab25994ecaf1cd78e45e86e935cb093c3b199683279fc565c8c8333bd5910edd873710e38e561c8ad363cf359ed4c9d185768af1da5855b54fc9b37431b90d9c9e3b2743a9ff63bf))))))))))))))
(br 184
(br 196
(pk 7 18 0x44eb9d8c43b02d2aab7fb057ad67a5a1637b0be8f42f0848eeea22e1367827c7723c563f2baafff63a229e4c5ce2373f7645e57d6fa869422aad3908349d0c2c747e276b3e8a85c25f0ef67abfd8fd2ed7)
(br 202
(br 173
(pk 6 15 0x1a9de0af37959e3f692fa2a06e3cd45464e9662a0f4367c0e5a0ebbd28ed95436339c260765acfdaab2f80943e2aa0f1a96887de3672ae1dad)
(br 179
(br 144
(pk 3 4 0x124ad8f23)
(br 182
(pk 3 6 0x426d9e4946c7fb)
(br 142
(pk 3 4 0xa466af8cb7)
(br 169
(pk 6 12 0xba4d7e6dc75b6d5f2c5435791ff2fd5f0d57f90ac8c1e2fdba1aa4cd92c6f0be2b1db19494f77)
(pk 7 13 0x2a8b8d789e6feeeaf0edd1318528e0aeeaf67a151712f81d378a5ea495874ba938f3e64b29f23cb702f785f1935158eacf84cf4642ef212f9df0ed3de67bbe4748fffb1f82b29f12c4b00d1c177f791ca893ce95107c18831bddfec0f7b6a06263c9bb98f17dd35f3619ff99bdb4366a093d03bbfd97496a3c5beb)))))
(br 181
(pk 5 8 0xfc3dd597f4a97cf6aead3bc8cae334be37e3)
(br 182
(pk 6 13 0x775bd547e052fc05384ffc6f3a3fbe60ab7a8a3f65f7852093b050b3b8cd3769e5157d07436eef20a3bc7f66cb04fb157de20ab0486b2fdeb)
(br 144
(pk 3 6 0x4afe932965fd)
(br 142
(pk 0 0 0x0)
(br 154
(pk 6 12 0x5bc021a6900366a21a37e041a6f5ecf0e400ae46ffe0ec1d55a828cd6da179064787e00c764795837b68684ddc77e4fe3b3491e8d968758cf47aaadecb4f)
(br 210
(pk 6 13 0x3ff1bb9097adfd25dc4d5fb507a1ecfc0ee21ce7ccd7f5107f6aa525ddad453e50b)
(br 177
(pk 7 14 0x48abe7c66b1376988d43a12026be6386f0722ff60f1b7310037b096f4d73fcf99aef5581e3664ef2fb701e6963dddac647755930ef775d23b91d56325c2ccfa67c55e3b8c8031b1957a9494251f6e25f4f)
(pk 7 14 0x10877eb7f67a3195bca5247f23f5f90ac6435dc76db84c5ab02af8962df3021cf957d0d736a3ac1b25b0266f91d2dff3357717c3a9355259addf57f95f9dff88e6ec7557c00ddd3d9e8dbfb))))))))))
(br 106
(br 144
(pk 4 7 0x32dd277044a5fd1acca3fa3bf)
(br 182
(br 92
(pk 4 6 0xfeae1d0e91351c7125a9bfba3f)
(br 204
(pk 7 13 0xeb59a9b9dfdb9c6e06bc90dd40d2f0d94e741048f612cf57aac9504a801e29294dc5504f520d3152822bb709148a8e971bd13da0b3d2454de5e5614b2c12cf2052c18a9bfd)
(br 100
(pk 5 7 0xa29dd77548685dc509d06fbd085f173a11cd2af2eb)
(pk 7 16 0x1e6926a356b2b2b81204bd4d608d489d2a95702b785db9c9f88bfb3cd4227a926acf979583a1abf376acff517fd82b7f35679e44737ce0f6e26e9acabfc57d41fb53b8f177475fc77ef67fb0b0476e697177fb1ba488f3eb15461a475d665bbbf98f1715825a0d2168eae1a8da8b8b72b90a38050fae5))))
(br 177
(br 152
(pk 5 13 0xcf909967ee243ea185ec0b891f09a572b11519f84f455f5511517ff7758f6ead)
(pk 7 17 0x13157c07bbc981851035cea13e0fcfb02ef239b1eda304a11eabac545a90e3f5b71487aab525b94abbe8a8b58898b742ee15d8f58b76a57cd5eac7ff6b11ced9caf866f8b3bb3bdd49f71578afeb553bbdd57835c40c33a8fa948ce5db013accf8f1b4957b724fd68c7b757ab56257fe5f))
(br 171
(pk 7 15 0x131cb23d812e8045f677ba57d4573aa9e6575bfbcd6af9a85f349b1decf978f0beefaf18eaf93e67804d293eb7df98f77dea1bcae4bee50a8a3ba1739bd618d1eab0abd27cd267a637277fe63c475feb550fd45ab7)
(pk 7 20 0x16509506ade923385b57f3bd6f0d2e42366ab7a4bb85f58aeeaf75c41895db358be160d704e7c374d3f26af05dc98f075461755840cbeeeade76e0ee7a5f58948170afc348feb7569f72cc8cb4d35492d03d5c3bd66c7e7c1275961d2b04325246512fe3)))))
(br 182
(br 142
(pk 4 10 0xb83045399c2c5a9527c4716a5af5157)
(br 102
(pk 7 19 0x11ccb0dd0daa9e85cf47a3787eafe280a967fb0515412c92a328a6c5fbcef41420bce14b3d5d09546f173a94bf678ee022ae942e74645f4f21baaa4f3b88f6b7969f52352377f48777d4aa508ab7493cdb3c437736eb2335bc9be76e0ea158805f4136e43f31646ff6fa2ff175852af57424424d62f8d602175157eb1ef435715006361cb71dd1)
(br 110
(pk 7 15 0xdc5c3b133cc8e1a7d83df768f6fadcd8886daa1a79b7008deef7f1d8ae066bba1694f81fa3845ef023b830b36a4676b0ec216fb9624c5db8d6752be9b8bb685c21d9d74cc02fef31f30b6ee29189f91bbca5650fd877df36cbe705dbbe888459c3f11858e9e6feef158e2b70bb318f6ed2cbe7e9)
(br 118
(pk 6 14 0x1ee4d55ea95245cef85cd8ad253d5e77949b9a47643d557059bf14f64f6b1da31a42cf4aa6957415fbe857fab749e77b052f893e4f6e0167)
(br 109
(pk 6 17 0x16ff786d6ff6949cb7a5876788d6f2c888b9d0e95c12f75df790511151795f49c2e14905b7)
(br 111
(pk 7 15 0x1fc3818e527d1e6ebac8e2b939d86f1d80c3b69067d601858ef9c349c94b46b95188d53e692749f3ccf9b178efffb36277cd09b87f5e371b708020bf9b179b1df915c5742eff6c7a500529065785191)
(br 82
(pk 5 11 0x75ec6c943d0df4572265825f34367273b37)
(pk 7 15 0x947412fada170a1abc3a1621bebd97c044c9cec47a661e7adb66762f15e1fa3594385c27f05c2020b058defe02cf375715edc02cf4385f7fc8799edc534abc9d0c4d453b023fd9aa16fad5fe50e0eddfed250d75148a85a193a8a6b372bf900fbe6c2a1667b8a8425fe3b3a120d227aa1fa175feefe701081fe0e59e096d9bab1785b793))))))))
(br 144
(pk 4 8 0x5923117f55389e8bd7dc5097ec247e9)
(br 210
(br 206
(pk 4 11 0x678be776b4742b7a1e3490b)
(br 181
(pk 4 12 0x1285559a15bd1d5fde1a37e34943)
(br 142
(pk 5 8 0xaf9480b8b3bdd1443fe20f0590e751d09100e92b31fc1)
(pk 7 20 0x3ca88b8cf778a3b8e3f93f5e476b1e4173da56f3bdb5dd099e472933eceafb037f1d66727bf8d4f5b50aabfe7e920f1aca7c3536aa8eee3b81d62d647552a970b0c8bd1f55786f05d51c12a2bf7936378ef5f9b075ceb7f279fc7703976fde5a56f1dc8ef2e35407795cd786dfce2d2aa5fbba5ed7db7))))
(br 222
(br 169
(pk 6 15 0xa170cafee285ca25d49930b85f5859b21f2170310b36ee2ea8b49ac8d1c93e1fd7b756b2d0c57a8afff8cfb)
(br 171
(pk 7 18 0xee4f76f86c0d76eda62f5421703f93f3100bbf788c77b32e8cabefc67420bcc4aadea8ddd45b8ce4f439e6d09bbd2f73a19192f1da8abd3cef432908f37c6f999fc815a7eaf6d0fc77559e307edd0cd8981accdcf750807c8250f1e3794b90a1c763bdcddc6cf1da89719a1fd5601ef9e527cce3b3b99e6e0e09b3c5d4fc5683546d8ebbe8ae7f5fe214f51cb)
(pk 7 15 0xd9a4ba4d0c6949806520fd67f5fa4f931e46ee160591806091622eac223bbfa8594716059dd4abcef4982a3955687f1bd7e554033f9e86f7f00c6e62ee3bb384f557f13da5dc0701abc3d2492cf0b1d24ddedb11a4c03791d5dc98991525ef2cf6d2bf56e0ee8f150798eabea923b7cdd9b66e4d56faac8b8650175919cfb6828595738255b0b1c1)))
(br 142
(pk 5 11 0x5926803177f1f47e1db0ffc83f5fff07578face1ff16e8222cb)
(br 206
(pk 5 17 0x77b3d546f2167864ac6f2e3bcdaabfcbcbabf2aed5143c62a163ae77d)
(br 214
(pk 7 16 0x24b5abecf1794743b04ac27cd9fa663a85a16d36afc34641e6c0f690bbe619a84eaf9b6ff80b2e0f67aa71190da25fbbd2684165d4ef0dd63293e8f0da1b6f1145199dafd24f90b8cc1c9d5f3d61657ca485e7d5ad27d1e7cf885f9b00cd5b6c0d1e757b7)
(br 190
(br 173
(pk 3 7 0x12e795c5c54943)
(br 175
(pk 3 4 0x19de7da5)
(br 171
(pk 7 19 0x164dace2df655e83ef0db5ca127e77338acde0a49a9418d4fbb82eddccff9e2b957a8a006c6af4c4c75ca1f215a577379b253d19d5e9f838e8f091592b5edfe5bfbc2eef15ca1f24f39ccdf4a52ef554459a5367a09f1de4d8d47f946ab4b743)
(pk 7 15 0x1641e4e412e726852ee5d5133f293217716721c935abd9e5292e284e294bb82e879f94b3909eb6bf8bf23bdbc1e03852cfe4554f338f435de3a97772898f2e67ece93ffc33f19525031e54935376622bb63d8e845a06940ce704a6ee7c5b67ac07ff0caab6bb83466ccfe4751d7eb2b7))))
(br 162
(br 179
(br 226
(pk 6 14 0xfa24f85d563215d9355faaf5ba518d56f1d7b5149231348eaaef516d49aac9253e165dc79fc1204f9490b7dede3c9b55fa8475f1abbd8ee963c1a9a1340e30374b1e53e5d67)
(pk 7 16 0x1b77a88bbd66711926b7ccffcf2aa36d26b7d2377358ed99dfd3f3123f0b806fe670f651b5ff906064d10253eaac79d71ddd48aa5504b1a8ff3fbb9453fc78d42bbd6126bda579f85651aad08b07e670f09a86430b617d56fa675d))
(br 185
(pk 6 13 0x16f7b3ba18fa94d98ff80347511d77d93d61c5aa999a5ac19be9457d4a692e9b4325a3c4aadacd66751988ce1f8c6a3068554dfbef877ea8786a897fedc5f5)
(br 105
(pk 7 17 0x1884f9dc54fb1ef53cfdf14ddeb0b578ee6f02b1cb0262f348310383778fbd6166da7c1733550a8d9bb2e41d9e3d8fc1ca4d66e8d8313cc57599db6855ffc055ed17d6070bbcd9e13479adfc2ea28ca8d70d67afc53e8f349b5557e3)
(br 95
(pk 6 11 0x775549b8a4859265c3d67a4c99aff837ff2e67988566707b8ab7a491fd2e89363714effc558fadafe2e9759dcdaafb)
(br 115
(pk 6 11 0xf64a5d01298be8bbf6fd9712befb687aca2aa516b2881e62e2fbefabc0259fed1e2a317b59bb47aacaa2af93)
(pk 7 15 0x93a20713d081e5006a28de070ef4679944f35d50f117210b935d207e2833c4afe8ef2ee219be53e0f51afca6c04fb1a0d09b51463d9b00cdd50a8abf2f7c779e6bf361a2df1d37c9eb093999bc3754c50b7d46c087f54239c5fa67c8f03fbd6161f9b1acd8473147806b7aae3772de39be32aaafadf0a486e9f))))))
(pk 7 16 0x1f4458c0da8adf6e8bb4c4cf77a62b7fba21c8e468662da86561bcd5ee93ebcdc7b30d566d68c5adb7fec55f4713cceed6fe177f5035194bafa3699e07553626f8317ae6d2b2e83fbfc686cf5f)))))))))))))
(br 182
(br 202
(br 106
(pk 4 8 0x1e3b5b3c0bc5541eef19)
(br 214
(pk 6 16 0x20b002aea647b88e7dc3f82abd3429c0e50b199dc57434f58228d03935274300ba4a657af6c1af15687d0d367adf43365f8ee72b5e3a9fd)
(br 156
(pk 5 15 0x24ff9b62975c1eaa6b514bc411fd83e0c77596a666a169f4ccf355392629014f0b)
(br 210
(br 177
(pk 5 11 0x7b05adc45207cecee15014209fe15609294953160be928a10f4f)
(pk 7 17 0x17757485a0f516d6a2a83dc5d29d1a4840a3bf056b01ecd05a3b6a1a735add318a8e270293d6666a8a384f31cd24ffc6f7a1a9fc149fe6adf514913a9f91d3e615befce2a986a1748f6cd185bfc71b5159e00eb4feff6162995e3759a21b355e0a1d09462a14f820b51ce263bbc741de26ff682093c828b54d9))
(br 144
(br 179
(pk 5 11 0x3526a6419b65bbabd0ab43a3b77cd236ad0bd3fe3e80a9f9)
(pk 7 15 0x24cb4364718a2aba51b5977535ad6688c5293b578a8a40597ec49ff2b466ac89f55a6a0cec1e1b77196b14a3943aaae9050d04a1b2e13dac50f6a50cca50d07c1a661b194ffe8f5266686f1dd0de3bb5583a6f830502b3447aa3db53748fd187797ec00dd252ee0ad649b580855066ccd950925e55508b8770fef1))
(br 84
(pk 7 15 0x66ff0b7c7639b3418ee02738233054178922acd2965d9a0c6a0b6fc78a5decf3d0541152b0a86d55458bc20bdb350b5433b3924096f80beede64007cdf511dcbfb351a62affeccb82055bdffbcb422f05e6ed066a4c50766868267d30ed4c58ca3040c55b3ca58ffee2a331ceef66a17b3bcd4867ed1b59058f67abc42f87fd99d)
(pk 7 15 0x29bbd969224c3f320be98ff63ef91de2d4140b23b3443377f6cf4c518ef7cdcffc33597e380187cdb841e01edf2d1b5fc17d8b71e65b89ea0b3d18f6cd127ec264fb3139a85e36c76e2a61d0a9b7fd25b5459a017d388a8e9923eb)))))))
(br 106
(br 94
(pk 7 15 0xf6ef83ad2524785fe27123d9e536759ad5e1fb535b2c29ad81158e353ee957aaab88d5ea7ec8be964455e7f554165fbef03ecff74e70fc3759e533d7a066a57d58b1ace833c7458fdaca4ad5e45ec1652cb416d7bfa0a643d6edbc82b8adee69addf048c1e0db9af5422cd6eac6a74d6a4016b29ef06ca5d276c5abd5e5)
(br 204
(br 169
(pk 6 13 0x20564891ab7102bbab347d9967a448aa483d050991374dd0527d43fbdddd5683e8b68247fa20f0d7b5973509bbbe5)
(br 173
(pk 6 13 0x1e86e87c3497bc7a58b7176ef2b28a57aa48247555804aad65472c5f9bf78ca51a9d15b77661a9d0f15)
(pk 7 14 0x67864dc5db456a54474b302b1e37a52ba30559ffc12dcd6ef7105a3ecf6a2253a77b9a841eaa7799f94b2ce812cbf6a3c6629c463322f78f9e77f4a13d83c6475fc8195220ddde4fc368fb2ec778ef7ae2a7a8aa7e094604b7190a9bd1f77e0eb3d6677350494a54998b644a2b28d9bd5f8e6d91d11e7)))
(br 214
(pk 7 17 0x4a1be79bbed6bf738b464dad41444d63b6a629433532fa243a8662a208c83dac8ab809e4aa3b49f169b972537f577c11650ec11baffe8ceb0549bba28a2201168c9db49ad15e0abfbbaa6756352c0d5e82d7810487deacaa46831747903578ff7755e6b816e14940e0dc5532f9c7)
(br 141
(pk 3 7 0x41b2fa6e36090b)
(br 177
(pk 3 5 0x2c8c5709359941)
(br 183
(pk 4 9 0xf47ed646dc76796786fa0fb3db505)
(pk 7 21 0x10b55fbdb8d314fbbd968373a19be964afea26a310cd966e374707e866f4aad3ec4198f6f81e77d14f1ef523169f8dcae3a6a0bf0ccae6e44a30ebd91f3958d6cd228d6855edc142cae1232d5fe4b209433353a1b1d43359f63bd0cfd8e959ec8bd0cfd4060674d5c186c760ab3ad1b8b045719b4dce4bcac451b95c241bd7043f2d)))))))
(br 142
(pk 7 15 0xfe9c8a0bbc2c5a0cc3acd249e1087cb59bf93869d13908241e69024d25675de4467a8f56b31d888ef0b0129ff28b49247211721fe742dde1d77abf803aa1a749e08a5e3ca8c222d148ecad4163b16abe9ab82b57293aee77d67)
(br 188
(br 210
(pk 7 21 0x51a6f95902658eacc57044fd44ea5283043e5a549b3f6e3acc586b583dfe08aca48a0ac750d7149886b8aec0eab0761c76e24393c9dc507919c210bc9d5d8a4d87575496794476f7fe270d7193011334ee35e297b8eb8f2223a8b701de28ecf5552aad0955c59fc51d7d8168c641ab110e8465455116d6eb88a0f2771823759fb089d6fc110b0d3a2d4357bdd9)
(br 204
(pk 4 9 0x1120562f99c5c0d083ffd815123b705)
(br 90
(pk 5 10 0x8bddf4eac59eefa3b0777ab1706f981d58ff0b2f91c32f7ac459fc5)
(br 162
(pk 6 13 0x388b8deb552bdeeabfc8e161f24d44348b83cd946a889556a2ccddf02d2b2df4a3b27d542e4ffb8836ecd6e9e9749eb4f)
(pk 7 16 0xe2af7983ee7bc3224c84385fbc1c7a4a99eeb34911273dc2f8a83460160b8fbaca4968f34458f7383c16224e86c7958690e1107fba18ee0df3940a7d43389b550ff91d9f3555323c7d6691fcfffd93301baeb8adea1bf0f549e4e337c27d3307aa91ffc4f1f3fa0859d9d)))))
(br 196
(br 122
(br 179
(pk 6 15 0x7f43bc84aa61cbb7c03604588c393c5ea9bb60895fa4c0387f723c5bd8efd663acd25ec05e393cbe41accef20d1b6beacfb4910f265ff927c31f87743bffba7)
(pk 7 14 0x3de52790ffb593b8a052a9e6be6ff0ab8a8fd81e0cc3150b07fd537148c1fbe6918bfb2ac53988eefe2eb7fbbebd8ca4938d3ebdb6acb1e1dd0fee0f77e042cef0d0de0aef43f68c31e2e1c1e472c554389c35df773e7e4543fec4315f7ea0b327d271dc3e5e9))
(pk 5 10 0x1eeef74abcf717d6fb747aeb157913d87ff477bddbab1821d0bb327))
(br 90
(br 169
(pk 6 13 0x7e2d0e558bb60f0cbd865bb70327a1c9c441fce0bfec2cd5a567ef507f4868fe0f77858df12637ac9e4bc9249c8ade6bc5)
(br 179
(pk 7 14 0x3dc741bf71d67279635e4e3d375f6f9858f9fb6b0cb5c1870742c163bdbe9a22bbd248865eeb33d678eac95fde13c77f743f7ae4eb37ba8abc2d1d59ff8208a41efa4ba51913683d0df377bafc5)
(br 175
(br 92
(pk 6 10 0xf176a5de073c4d2ae7177c258a89516f9c42658a48ef8eba8bbe96781ee293271baa88eff4f)
(br 197
(pk 6 13 0x1eb8abdb4bbcfe0667677970ac559e4fe47a2b1577f114524778bf8d25d75175770761f470b3bdf341bd841f88af29217c5)
(pk 7 19 0xef09bd75269015d17917e20f12bd7f7548e8f7c477bc522cab06d4bb89c342e4c62e3bc8b9dfd90bd62fe5416473d348686dfd443905d1d47b6fadf217875ed242e4f3c520b7bbf8e8b9567f2a1d278739eba877328214b3cba8ea309fa90b7be3c63d4858ae9fa0cc57afc53be1)))
(pk 7 19 0x6d8f4939a86ef3d6790eef2906669499d5bcbdcfeef07b9a019567af480f7ff717e116f99664d193e6a8fba12bce9290d7ae45e870551dfc52c74fc6486e90d86fc2aa336b510a9c52254a367bd1346f3a7f2dfc543dfec871e8b7f11d33797169579f3e29b67f3dc5675dddade5244082636ebabc1efe450c9767bdfbdbe636090834e90dd6f99afb416794d9))))
(br 190
(br 144
(pk 0 0 0x0)
(br 122
(pk 7 14 0x434bfc749190d996f7e3958fe0f4be3d88eec5ee27f8697b5b4f9acba78dc391adbd9827fb0dfd9588a7b33663777f4a0cc5625f0b1e4b32f97f6f43f60bf509edd0eef2d418d487edea09f8e5b9695816836e640da7247e3df03278eef217ece623be046ee7ef67)
(br 120
(pk 5 11 0x773cc433d0dfb779588927b032bfa88bf6636c89b1)
(br 105
(pk 6 12 0x550f51eb7aa977f0f87533ca0d2bcbc10c0ed430b360b1f06fd7f383cd265c3e436dd3e999bd7eaa5507247b6cdf153)
(pk 7 13 0x36c49a7bbd623e38ed2ccd8035503fb336a4b7e585f41ade97a4861bcb85907289f8f0be4fd6f44f39c0d2f4c4d46aeb94acc5981e8f97814ace7b3cc87261aef2ccce86da3cdde6af633314d84ff6a5e1aef2d2b772c56659b3a99e62698eb149f3381f514f3abde503fce5887decced23499e8946a95ff)))))
(br 118
(pk 7 15 0xa2abd3dd031cdf0b45c2d3c55a4b3418226fd8b4657569f21e19c5eface21f67248be1fbd926aed8eae4c03b1668ee836f5859700cfed66df7dd58470df2e019ab4f9a434da789e3e0bd893ebcb1e20e58149f27b3b7)
(br 120
(br 82
(pk 7 16 0x8359f3ba06bba1bac093cd837ce1a47bbe4f771d8e715727c9ec0a743813e27a6f74287779b0babb675ca6f71d17f749be1eef1f62cf8d377bdefd5c3b9a493eef3cc27cdd993caeda3db9d21a4e3a4283570448e581b327b73bc4f4df78b31)
(br 162
(pk 6 10 0xe43fc3c0c85628398840f028f04f9c4db2181999ac0d88e74f87de2a08e45f8ca62c08e440ec4fb066c774f)
(pk 7 15 0x8c65b5642e776d1a8659176f7275f9efb1eab1618172ae1e586fd1ec6beca1ed998e1a3744e44b12a168ea51574c1697c2ad4cf7d869ed62fd114bd23dc6c82f6fbfddf0e1dc7e7b91f6fd30ee1d7bacc5fedf1ca0c89b10e88a639ed4debbcf37da7d676444ef7f1b556b347c5e7)))
(br 110
(br 179
(pk 6 12 0x11d98885b81886f69e6ed0616811f618883deece437f205331d4e7f3e82e8d7e33314d98cc8f4cc9f811543f2637871cd9e63a45afbc553fe67104f6868ea6f51b7)
(br 197
(pk 7 13 0x1b875114fe5a40a793ac40b6ddc7168752e22ca428617e44a3b8a3f53461647f666ed467d85c6d2a2e7a1709b6444e2e467a22bbc1f8b338894ec4ac6727431abcbd5c5bfd)
(br 206
(pk 7 16 0xea3bdf85f6621418b465eeda868e9e59acdd23b178d0cfd09eae4478e1ea3470bef71b8d84e2ab9bbb3022e2a04dda7c18f564dd93c39c0fb2708dba17d591d1108bea9671ee0f6d4382faef0bb1)
(pk 7 14 0x4a32faef1c51c99db88158bdcdc77b4a63a1d85f6c832b26db4dadf022e53114536e4e27098dbbe8e39224bfc78752bbec94dde443af729c26e53bff653272b460786330999a9dee4f1a13e1d99c9e2b3aef377a5251b2d09fa51915b3f376a68df46ea36a7fdba9))))
(br 175
(pk 7 16 0x6930bc37cd8a2aebded3e2acaa6d6969f1f0ce4696a93a8a25c5f8f3b2ab3d459312a31d3bdb4a474765698a552bc44a2ae4dde5c797ff777beb6816b11563d41197b57870f9ef891e0f497dcb13bdc3af71d7bc9f82ef788476705c393da7e67d21d05d5e8e9b6955b1e2d25f79e1)
(br 195
(br 179
(pk 6 12 0x194cc391b1ed791d6f00d55c40faad377955bb7dc559205662c159149bfd066e1bc2cdce2816c489fef61)
(pk 7 17 0x1455529cc5812a86f7ab23b092a980f3aef4ab133ace13b14ca465252c3895670e6e47f9196cf371f691ee1f848e6c841f5143772c0621778f9704f1baa2c119556b2862add252a684ec584df5f8da8a16f73bc9505e9ee64bf11455a54ea28a9043ef640d374c2145ffb658690e0fa64bd21b14cce3ed20f152bd0bd8a936fd55bff))
(br 115
(br 162
(pk 7 15 0x5f9d5c74233659262e6ddf5dd40ae78721a7be79305472e2a984f83c8f0b360ba1a1ae66f8aabb66af458184fb481b078b4f33873331f1f4dda99a618392f5e3389e4782ec5c51f38a875edb)
(pk 7 15 0x6a98a86ebe938fa833b7d35e8ab0fbe690e4f9683ec0b4bc3c0f1af9b2865bd1763abd5de77cbd7fec2d28690dee9f482ddf0ebdd5074721be4bf6d931c0c9eaf47bbe1a5c6716a242a8e4b8cdd0793bdccdf5f8699cd895e5e8b57f8fe7))
(br 185
(pk 7 15 0xa287d64b29784c1386ef4a762cb685b2c2676534a6dcbaa3de58695596765d45ad3e6cf6b29597266d09a186f114fdb4fbef4a8b0827ee9691f2eadc1be1aab0216197d591d3eac9e655a5e1b0b6f9)
(pk 7 15 0x1d1e6923a0321fbe36156cb4116f879a1c721f84779e4c32deeb9ddf3ef48ab8787c8931cf04af0c3beaea0c2f0df19ab0e9313c75de6dda4b10727939cec3bdc879616d9d2f51920b2d269e43beba54e13b28a4116f704129f9f765c38ec593ac964b4ead647db4eff7085)))))))))))))))
(br 190
(br 202
(br 173
(br 189
(pk 6 10 0x2f96d252acc15e5a8a986cf55a1ff236a5279bcda1b7eee1349ba7a94d7db2c37fb7)
(br 216
(pk 6 11 0x6bd1160c3bc181c354ecc9c93477126ee6db5f90b65a139991960cbb87c0e2ef1865b4dd9eab60db90b2c59392b)
(pk 7 16 0xb3190bb02eb3f4ddf1d88cecc77518a839433e42bbb326a7816d5c96e6b06da17fb71993c2f3ea61cf08f2eedd45f6d78c37634f07b5c197c1ae7556503278f49e1b431ea7c19adb46ad7fc32d65d8f53f1bdb32d35b850367207c692329555824be374a0f658b2b)))
(br 181
(pk 4 8 0x5f6b2702a149bdca2d67d3)
(br 171
(br 188
(pk 4 7 0xcb32f5a4b700a127)
(br 187
(pk 6 13 0x63902b357cd585a4e55f53956f0dfc71b8dcd98cde8f07da56f711e69ab43292727a971fe46f24b7a4992be846f139fe27bb82a897c1ddacdf11db2d0a7)
(pk 7 14 0x2d20456c67f795997e11fdad963db65f8f666d6f0d9df159eb88b5dd49fcee378c2f6bda2ab2e5963f42f6b37e5b938ef2722d36532757d0ca49c8dcb49bfc13f9057f6bb93dc153cc4a1b9ca534de0ee6d246f6eaf939b39416819b709878e9f8ac0665da8b78325b3270b4570b51e45605a6ca5669f9bcf42ef6adedd2415099)))
(br 177
(br 157
(pk 5 9 0x895c8ee36cee7515a785f0be75cf8dcb639fbe2e071dc18b7ba1)
(br 161
(pk 6 11 0x64261f556a1dbcbd51078bfb96e1e63b4f78e1a27d993bb8aa1e7b973dc5818b8d9dc1e3b79ff)
(pk 7 16 0xe20ad708ffade38515b5ceb4c53c0f2d6e4e41b5fc2a20f3b80bc5f2d85f2d991d5b83222c26ad5f77c9c8b2246e17e100bc72253ecc01ddd6c79a4dceda6bb4dbe2dfea334f0ca127239a9e2e0c17ecc9ca1091bfb80f363b0dd501a69079b2d98cc9eeeb7abdfdee0d07bdc15fc1ee5388506b6f773)))
(pk 7 18 0x16617158bffc2d17c36dae2b979eb1722bf1ffdb60fbc70ca485f198eb96b310bdad4cb7c886c48bb526a4f490deda2ed543fe41aef352de8901787e448becffcb2d342f93d6f3210d1cd26caa1b869233b5d2639589ef6c5acc86f21bc5d4d2677d99b24c37685637ff0f96bbb727e7)))))
(br 162
(br 171
(br 118
(pk 3 5 0x69554f33ff)
(br 185
(pk 4 8 0x1b7e57e67137c9e6e3ff55)
(br 188
(pk 6 11 0xde2e55f21f7f6d86ea13f665215eb5571494f0dbdd08478dd994f10de36c7d515818977fb387902fb3279bc37fcf357db)
(br 139
(pk 7 16 0x1e633d037f7707cb972ba9b05d43e926d2bbf151554740c27ca52bb80c05acec66d55de4cd6e2770d4931b59e61a93cebf1bb94fe55b4abc36cb9cfbb8c5eb91cf112960613ebf695782f5ffc3b9b605fea9e38ff9)
(pk 7 16 0x31ef56b31c7526aa867feef67294f4d21af571558232b78750bb324d066cc1886bfabe0f91ebacdead6411e6bdb16902b358a6c3fe41bb149a378d58b40ec7b1cd26719c48cc5dbcbd60ff18f20ff0ff9348ab7a790fade33553f)))))
(br 173
(br 120
(pk 7 16 0x2e2e8c9a9b6d3bca2537e4fe7a077795893039b7f1ce1af579659dd1e6d9b5d70397798195987e2d1c9b3c7d3eb9e20b9b34b884797715cbcd1c3f93db766121a4034f7158d1)
(br 105
(pk 6 13 0x1bcb6f4346caa17c86a869977e6d0cc80eafef908485f8d55159a9b1f04a3916df9b37504aaf10586ac57b7ea3d3d4672c1a2d7b6f5b154512bd65bd5fea97)
(br 102
(pk 5 10 0x4d599b1a7a92693bc07bf79823da7c685bce0767d9dde7997)
(br 110
(pk 7 13 0x5d21368d323ddcf86b6826bba9f2636bd81a49b218ca486fcdef894c85d6aafddf36da031dffe1f49837df49df806daf31279c0e1a36551bd7569f069939c0e1a5ad227ac50f5b618b4340e75c6f7ab39deda23c0e63a1072264f5ddfe018f5a6513c737f395dd039d77997)
(pk 7 18 0x339b0657577da7c6a13ed354366932d0bccb81f19840779a880c70bd7ece1774d53d62ad510e73e617a0ece4c617a0c6753e70068307f6c289a6cd0c30392605e0def80d36e69a40ebba0dc71c93d774dabcd2ba7a868f2e3bf675652bd44baaa81c36931f2b1aa8a52d0bb686faff)))))
(br 120
(br 177
(pk 7 16 0xe17a88ac641b1ce7db71797e7a0f03d81174d16c2206368df9f224da1a799587798b022f96cca8bf8225b7310d9df025b5138e62fb103c0f4dd713d1bc865b6d3b9586cc86f6de984da857e0f797f3ad9ae43ae6900cba4c6d91e4229f409dd8118cceeb7669e1fdb604fb6c8f4f103b309)
(pk 6 14 0x3f9b65d26e20185d00f190cb4195b7997ca6ce475173aeaac75ca4c834cb408e17baeaaf1fe38bfe4193cd53ea66c37fc030da1869a4f7c81cac324f0913c0323b8d1e7))
(br 110
(br 183
(pk 6 13 0x1d755606bdfc94a18b4be211bc4dd635b7b9b172c0adb1b2deedbe42fbd292b5bc3686bf6d05cdeda9e52aa428649f362e210f83ca4deaaf4ef99bef3b6ce5)
(br 177
(pk 7 15 0xfe23cc514dcef3314cdfda4c586166e973937ff7d6f00c590c070d6ead221a900dc2f0db85ecf89126cfba53deaf7436d03c34f334a4ff853ef8d58d337cdaf398a6cb31ec36040f3cddee2866f1256436e39ee1a6d4fd763685a7d99d41b378cfecc361b38d7671eb4ff604fef3b469471d4b9b8ee330de9e158dece0da195834f45767ee8ef1736ff812d)
(pk 7 14 0x356920f0d7b8859ceba4aaf7d6f2ded22688f7ba56846b258d6f93059480c7987fc98f7ba4949eebbe4f0794bdc3769684f556f6e0c0d1bcdbbd264f552b2a8364b3806b78693cd7e53c793f0d7b94ed2de22e9d759bbc3aeda5dc62d598597c6d4d63ccb1bceb969759c3679a1f2b797)))
(br 105
(br 185
(pk 6 14 0x86097986ff0f8341add45b28c94ca612a2d50db0ff38945db85ee2b2cc732f737aa9a57ea29b)
(br 179
(pk 7 16 0xda408b8247deeb781d7e62f03f629b6f85b6d73fc3292a62db02a60917af84af192eaf79331e6d321b65d723e21ff5f81de619550b85e83553e798b75e87be1b66c2d191f43961b67c7a66e82e322d4a6f5bc0e85332167cd8d23c6581d0b384875c7d6f03dfaaf1)
(pk 6 14 0x23d4e62b931e4d5f9b24f8b8bf37c56f85544d6d5fff00342999bdfe4c0e4b85a101ffa9afcffb467ea684bbddc6a9c416f35bcac215bb32932268b54f1ef65)))
(br 115
(pk 7 13 0x156379e6d30c06226aeabf1e432d05f433cf1e532d692e1698f158fa88c70c5a37c6993f26aa0890de7048e69d5b4b83cda3605e2d18f26eed9cd135b62d19f976cc24752ed249f03e4f2e432b1df4f6784a3c19bf5e47a7ac545a64c4f1b6bbaf9a0e27c3565)
(pk 7 14 0x39d249689df4aa708d2ef6586e12e219a8cf3a9a169f0c89ed4dacb7984fb48f9cea61752a9d50fc2cb510182ef75bcba9a48ecf88187f9d4c36ccbe753cfa7c98f9a5d403175bddf9f83d4fdb)))))))
(br 171
(pk 7 16 0x10cf5b7dcdd89c3901063e7da98a1ac9e8e7c65f015fcddd9accb4e103e0d5d9c96384851d6f3190d2ff512397c9e986d4fdefc6a2ff1421db58c9e7359848ea25f1981b2c9ebec7ee239c5f70911d458c7c22bf1ff48afd1ef)
(br 173
(pk 5 14 0x1cb384d272b9671749a0f20d6c5f433e704a1e50da348194134e16327)
(br 175
(pk 5 11 0x632b0ac4f1e01bcafc64e24797dc57dad022ef70fc2d57e493d3)
(br 166
(pk 7 15 0x3d059e8ed86c3a3140f6b03c9e0a9a1627abeb2079bb6b5fcc42ecc206ab02f07b588a434e405e2e79a02fb90780f3bd9ae6b03afadc2f79408159add7ddbef79467b9e1b25a17c73a5bf6d514f4b6492a7)
(pk 7 17 0x1124724c439a4ee7aa2934f7b97cd4811ea8944f59f063bf89560663c1fea079df896ac7f67a7ab4badbdc05623b8ec37c0acf93e6a748164fb3ec479b5f2a9ddd2f3724cd7e5767a738799fb71cd57ee06da79a0fb3031268476ec9ac0aa939b9ef9c2f26bbcd59c853f8903cd4aee0fd473ade9a1f2ece0b76727c0f6739af755f2f8aaac0fbe0dd739e781c1934efbcb770f08b)))))))
(br 188
(br 144
(pk 0 0 0x0)
(br 202
(pk 7 17 0x3dc8103ac1899a6e83f3e3e3fb6cdd48ea2955fd653415562ccfd7b717e62f37aa87db87b954ac2ef2f36e860ff1d9cc1567198ec4923a0db659ab168ac1beafcf831f1ff8c83a94b8cf1d3ccdd7587ffaa9962fa0c58d2cfd7a7b758f3b881b7dc0e57b0b17456320a73c6b2aead)
(br 210
(pk 7 18 0x75c7aa16757d6657e1ccfc45281974e9195a4b2c838c25ff4225acd440e8608eadc7f239ab711631fcd5ba48dd8e4c6e85c4bb0e08dccdf832230e438e199669232c764b3039afb6b)
(br 196
(pk 6 16 0x1ee155ceaffb16fba496d0ce939aafd8c257d08d70e2065f4ba63b7cb613f739b3f185befdd3ef0601)
(br 154
(br 175
(pk 2 2 0xe92113)
(pk 7 17 0x26f4ba0baa84fe89fa0f3946174a7d457233177ea5ba19a8f71986c7f2d5ea60e3dd0a3bf12d086c35a5547b960dbcb7552dd37ae3c6e5a7a8b48c1765ddf433659bcd7e32c756e37a78f1c5f293e79e7f3ba477dea86bf6e13dbbdcd207552a89bd60be90465ce11a983a11c67ee3b664aa551b5ff38cf7deadc07421f7d7ab394f3fc8eda8a6e9870ab273))
(br 90
(pk 0 0 0x0)
(br 106
(pk 7 14 0xf62d23925ecdd9b4c897142c78fed670e40b2c1052c27ad589a2ec7a860a52e20b9e10ec9fa8c785d8fe77a4acfcf59cfd17673bcbd5f6fce28b56707f9c532f9d2bd837eb8b56ece26252842dc4f6c17996f682fae37e2ed9e0c412d4c55fb1)
(br 214
(pk 4 9 0x19ead57ce973b3d0d04b698ca5)
(br 206
(pk 6 13 0x2ef147c54f83ff806c084f88147eb1ceb7c5b8856beff1c56adabd57e0d61aef54d36d1c7c70367d5bfd7e470771676e87)
(br 162
(br 185
(pk 7 13 0x19f83d4c7d08534f1f432619fa9a78fa13627bd53142019976fa69aa432603038c0a156be85d51b2b5f5c0d9d33f203b33694f7a9ea99bdfc80e4faaa20e875e84fa7aaa8c9ff027d09b517f27eb1f5047d45c5ac1fa633abcee903)
(br 204
(pk 6 13 0x2abdddf79427155f159e7ce955a1e8fa19328a10f9eeefbcaaa881c2df155f7ba163f9deb3f17651bf1b63d7b427140e5f15a68b60ff)
(pk 7 18 0x79a4fa110bca6b693ef742af51fe1c5367a8e8427dfccfd1d63d0e2b6c3f052836dbaa841b42db0ff3abff85f911ea61324c59a5fad2bf39cdb63d05450e97ebba2adbac99119bd0ea538aa682947e66259313e0ffeaa38aa699aaf3afc322b82945b88d2363e9eb4aaff04ddf2577cef97fe018ba26b474f)))
(pk 5 14 0x1edcebf3dc37bb3c17fd875ee5a02fbacab4741ee97d1ee3b4df67bbfb3238481)))))))))))
(br 166
(br 196
(br 142
(pk 5 10 0x96b92794af8ea313df92f7605d7d620beef9c2f087536845e93475f2732d)
(br 112
(pk 6 11 0xb3980a86779525ee121158be82f6cf91fbb1ecef0a48ed98b60ebff9c44732d2e57)
(br 187
(pk 7 19 0x222f8f56ff3093bbb5120b5a8a599eeed5c7bb5c2eec0e4e2bbbb7700c9692c496257cf045838ccf7d6261a32133e639ab2dca225763c78eed44c7ff3c97dee4f2f39dd93933c6b4d00dfe139a21c7ddabe3f06d44979eb7ab883df2b93cbe4fecd6a27a731ea1273988f90385763cfba445ddce3dcd819a1a511239ec986c99bde11ea889ff2d)
(br 179
(pk 7 16 0x57f46424f2891ff2facfd85f3b847bfd557b5835ac2fcb6962ee1b7f552f086b86c40a8258bda3512fa5ca4a2ab1adc2178f014962d635b31d118fdd9e9f8a35f1d445160b27f8f1de9086c47757a8a78b88239d72b3c0b25a4c25f05b08fc13c8f57c23f74e31deec1dc0fdd96d729a3aa7)
(br 189
(pk 6 11 0x864b2b83f352395f3d8cf67f2595c2b998f348c1e22ebb959fdd81e770175dad92a4917b0fc5f630be0f0fe0c2512683c5fe9)
(br 207
(pk 3 5 0x3bbd76167727)
(br 154
(pk 4 7 0x237d3dd67dd8afd263967e3fb)
(pk 7 15 0x6b749dceecbf09d296076795efe437765fb3270564663b3c9e57b227b92c0f51f6f9bb9890cddd996eac4b32adad6e10395c4f376f6c9ca187e57cf0f795387e84f7b358b3c7b63a63cafacf5b13abf7608534691fe457271d4b0ebbf4b510ed6eec05aa9333eee0e3d8accbc2174ccc73bb0b51232f93a582b67ee69dc5f67abca45))))))))
(br 118
(br 84
(pk 7 14 0xf60b059fdaa4d7c290d3bb316e2eb8b9c5db168d259fd22f6b0b4c51c542a0a47351df7687940f8d5ce36af3baddc46e77c559a1bee3dd8359f06b85f0b4381ae988a9bb5a3f480ef199a8c37d24dce63e37e2ff7e21a4b1858c6d2175f1f7f15f8bbbb9)
(br 74
(pk 7 15 0xaa1f71399fc297efe4b3f9750ce60a8157f6f705bfabc7ff1c44ff7e19ba057a451a4f5fcb42d02102af353ae2aaeeed6def28aebf07d1bf85787c2d5d032a1bdc6f8047c7756b7d020186abbdc4aae0fd0def8da9291a187e6af75d3ddddf38e64b4a678fcb686f77f2d2b49)
(pk 7 15 0x3f8633d6390acfe8dacddd2099d9acddfdef7e2ffd9b8edee37f19ac1be930fced87cd3e16617b5babafbdc35b56ebf59438d70e2e6e16f749868d6175f4c5aca7105498a9ccb6cd1c0ec8ec0abebf29b82fa305550ab9f604033badc37f1a58dc1bf8fbb)))
(br 110
(br 84
(br 102
(pk 6 12 0x4088965b6fc5dc51b847b742225cbfb3ce177b9ee35ecf3e9272b9480c6e5581a10e4779f)
(pk 7 18 0x12bde1099b8b8d4ba3484ec54622962a916c6a52dc7b9b806c09d71784a71e303087c1f24ce3376fd987dbf772908ec45a9f109bc9877df79f38453aefa5299965efcf7e77c8e77684dd3f1f5a8d4f32061a43666655f70f36e238b9d711def0f7c77cfd200c47d55ee86f872b7553fdda16e1e6019b72bbdac51da18fa121a0473d576ef76cd21c643ee3707c07739f27))
(br 214
(pk 7 23 0x3bb0fbdd08e2edbe6684c3fdd91798eaf9392c892e4d5c2d42e2d93bdd1914776d6f76055c9c2f3e0fa903ca1ddabbdd088b284e3d23eecdd657d6bd2172d62f09cd9497dd8f9cc093abe3581dcf298e1eec8446b619a36ae847c5b0393bdd9f224af70ff3f4969096ddd9121aa4b1ae79afaafbd01f66abb1bdd0912115056d18894222e7412dbf)
(br 210
(pk 7 13 0x3d6d6e74875d5566dc13f78da88a4e11cb45d8c3ef72263b27b9ee6eda34f7230d7a2d0f4358d1d90683e2b9f62f31dc479cfa499a9fd8fe8db5ee46fc499b710cd6d0f37682d4165)
(br 216
(pk 7 15 0x427aef90912afbbbc6dc75293f3885dfe72925eed0c35cbdda76a2713a63294b1914b377694a4b494812725236beed3163437b9dd96df9087c95f49dab19897777e2298cb4b921356e4ebf3893ca1f138bffe7e9)
(br 202
(pk 7 18 0x738fd66949c0f06acccd556631f8cf99aaec1e85e95b8abed2938998e1ef80f518b453e1fb7e71156426878d293971a8b4461beb3334777dd02dc6d4450b3d81d2475182ec3ce229ce5a85e3f275d41b95d21f1f5cef69d55a1466e3dbb7c8eb14dc6c7e06f553d473340be511dfaca76bc43c9b1d6e4a7987e9ccd06b9f3568c633605e78c935f89a125eb)
(br 218
(pk 6 16 0xf718ee475665b7d262d13f59fba4f3875df45a7a6a3be47e347cedc4417293972949c423f3746c62392d8d0ebbf02fce73bddfa56e1db4323c26b927f70be9)
(pk 7 17 0xc6b3026f8e1fc644aab4606ddf033461fa1e30b6a738e77ae355dc6b32d6e16919ab35027c8bfb7cc75cfbf48da16e943411d0fa7a0668d0ca5b8da87dbfd38da88a1b06966070df6238f00d7b03bee7d336e1f98f8d1df86a46b9f63b64078eeb17943f3127)))))))
(br 202
(br 106
(pk 7 17 0xcf868334e573735fb6275cbf90bff4949680cc56d62e36848af227263aec89c4e6dad0fb3cdffb59fcb70f39cc0fd625bb939acdae08efbd4cc4face77e1387f72af9726e1fe2668953b6acedd2abdf7dac7750b50b)
(br 102
(pk 7 16 0x2a849cdab781c9cb44504c452e81cf68cdf581475ec3ef1c3f2bae49d5b642d39a19bb5acd6608549c6f1033e84deee77e4ab9271381f58bf3894cd066b155a1c9b9330e4e60a5727b92e5ef0ac8eae1ae85726e2fee50839b1551df936206d425f091c9c2883091d7ee6592e1f374f)
(br 179
(pk 7 13 0x497b374f1f10ad82d64d27442159fed24dea8848f374f556d930db685875540ed581be0e8525efbe4e1ff2425c2bc3f724dbeaf374f27946e4e569124faf8d610fc75189e4e2e1d4a8d8f1e790387c5cafe31da0a11d2d1725a6a2786fae4d98c76843f7b61f464feff86e4e6ccd035c760e973ca4cee167eb)
(br 181
(pk 5 10 0x1f8cd355725aa4e050d3531f7c1c6a4e1d91fdff2632ed64a67eb35b3)
(br 187
(pk 7 17 0x1a938f0d6662bde3a16b27f293211f17f5dcafa20504ec6a1657639ee865be7ae7d633b1487e5b63281863e72b7de912f754606e0ff7ba9ccb43fa3d0f9278d64c0df033fe3e470d6cc34ae2f9d8d58e05a829f98ffde93fb)
(br 173
(pk 6 11 0x2041c2dac9eb3166f4341a6c1a5c8a3f8d1dbd87c0e4207b127acda98ce6d66a3f829a87ee41d660fe12d)
(pk 7 14 0x9c1eb75ad24f518cf0d07ddbf2f74e31b87e67bde14c437b696d995cc727f6b1210be149c4eb15998ffc37478ef5807aa67e4c6d7f7b93d7f911d095cec3e15ecdd2cfa5e0b1debb4f11e3bd6d4931d0790daa103e661735a103ed1b0781e3e3d3b05d765a108f8b7f028382cec7a8c4d1583f59165)))))))
(br 84
(br 102
(pk 6 12 0x1a7d0eae1f91208b3c7e2f9cc2fc6ebf0e2aafee81f86bf032dea28b494a2b51d11433b69f21ac8bedae62f0826aa1fb937)
(br 162
(pk 6 12 0x4fdceb90785c1d4da367c823ab1bec31f09f093843147908367747e66aa1d33157c99dfca4133555abefad47a2fce2c169749eb)
(br 74
(pk 5 14 0x33c8ef692018ea1579fce60bafc315ce06f744571ae69f68692166c7c0c42d1ef727)
(br 197
(pk 6 9 0x471d909b1f7b90b3e572e597bb199b54b22d05b0ca86c692f799924745d8c85ed8d24bef705def0b1a4bdd527e7)
(pk 7 13 0x1fcb22e7357a624088e7c374f7172e8e8579b3ae929f95e6f1d47ce02975cefe2ca18fda8159f177f46d7ed273c0fabc26d65f7b8c5ed22a2ed63b570bb5bdc7f6b2fe7c2f6283687fe233307a1f08b663b6b65fe72061942d9561a959f17c528e15c84899a764704cd458b524e63e23c948ff68642163ffcfe4163239b596d0b93bf)))))
(br 100
(br 189
(pk 7 13 0x11d08aed4e69a491d43eeab238b9ebe2c6be2a961d76fc257cd40f118dd73c2b7299f710283deb6889660782436495b79ccf9cf0e39c7b18261570b1a4c2bf1f6b249f383f632b939128a1b1151ff39df857c8c555cb625e30916324a1df857dc5856caec686d4ef8ba7e2da1c1b6dafa591d6f1763e7e9)
(br 171
(pk 6 14 0xa572cdd2466edc5255720496c7e3b586d1ad5ad890dd3dd232ef38fc9c0ae36387dac0dafc2259df464e5fbf)
(pk 7 14 0x592aa1afc45590b3cbf9b61cd7626248ab274b9d66af83daadca0b21ad844b1941fafd061c3a309d5c71d5f0e396f59af1b2af16b171594416b5be5bf16ca3307d98ec2960ddfb022a6b2beb29cddb3dd6049ebe170e59230b8651652a743b9ce813421f87868e0fe3)))
(br 102
(br 155
(pk 5 12 0xf6f717c3742c8bab8fa17b96c6ab12ea316f4813877e1ad9ad)
(br 185
(pk 7 14 0xafd9f149c9540ccf50ec564ae4e0f556134b7439395f818ae4e57f586b871c707e4e975f1384ee5a48767d54cd156be96e2f90161c9cc26fee886aa37092c5a59d60a1e9b8728708f59f88d7e52b938221a4f336d5559b912a1bdc270e4eb1714dd456b695b)
(br 162
(pk 4 9 0x3142cf9b23c727a371c89367b624b)
(br 74
(pk 6 10 0xd99a0dfb9c7a3d7bb2999681b1f27b299b6b481028db6be571f846f6169588d65ea0657b9385)
(br 216
(pk 6 10 0x4f2b9a1eca4f5f15023ee17519ca825a2281cebbf167588afc8105f9d057f628c830e1)
(pk 7 16 0x7bab10aab8ba5708c5b087dd591caf0fec0334be1f72725e7b93a319e5ae97b2ba508dd2b369f848e1f95e1c9ec87350cb04af9ee8e97d62f727e7106110fb49738bef1ebeb10875f47155736a0a1bdbfd60f8bb5aa85c57276b87af8b12713a3959e1f8aaffb7cad4986bda5074d61f8ea3ddfab502ae4f5f87477b82f63091))))))
(br 120
(br 179
(pk 7 12 0x7b4a963781c31a4bda5c3b4259a81db93a485b4d1d65097b4d59fecd8da5c9d0e8e0c6d207cf37af85f006f3c521de43b62956438ac6e92b1b1ef611b91e0720b62a09df7b0bcc4b17d0e4e8e8c717d98e15f93d9)
(pk 7 14 0x1d58827be41f0815d8d1b4fe7b499f1d4f43c741e781334c6686bb4b7274b0398c0509f77d8d64038712bd9b1ca4e10721f519abf63a61435d5f6a2dc6b16e8f376d0894dc0e5c721b83a1e32704511272e268747))
(br 144
(pk 5 8 0x2bc88066c7f2d05ebe66a34a960992d29ef5f170df4705)
(br 106
(br 93
(pk 7 15 0xaeb906205b02af5715c5db6c5663583fc055bc5d5ead66b48c715ee7c95553ef202adf383d6f23e1c2b1d5ce350b59c16e2e56f2b85593fcccdcb4ff8c40a559845e4145586eebb006372ae2ff8e1fb1cb795f17d1e9f8af0e0317f2f8b9a9bf3fb)
(br 75
(pk 6 12 0x2d1bae45a36921d371f8bf3be816dd668782173ce6bff18ba8446b36d6a35822dbecf170470b3fdd2ff3fb)
(pk 7 17 0x552eed4bc7938e225e50fc3fb3d74598b1b588b91650e9bb516f5996fcdafe2e3a455c2bcae7254173d9e3caf929b8be571557c2b913997b10fd19b4dc3f17d6692592e5266ab2b31c766ab8b9686acaefa6bff1873089cf1975c8376979141597498ccdc97b5c6b31642dbc3aacd557f61b6bf28ebd83ead5787)))
(br 82
(pk 6 12 0x59cc35029cfdab4746adc1ea83f5782ae406933d9099a2c14859f4337c60d63b91f02667cd2af99b29d2e767fb19a46b276a81ca331f87)
(br 210
(pk 7 16 0xfbdd5e01dc9ed8c5c26ad221b7f43bdd047f36da038298f3dff2a0dcab40707b72d03d84f1b6f9b93fba4459e77662af99a112c6556c390d5f3348c7da80fbd15a1ca6a82c6ad22895fc686e1f988892bdd35a8daef81def7203b686c17a33f0c3dd0fe48ddf36872f6d02a6936da446f4d3df77e7b11f48b8e81bc7d7eb7aa9e85a06556d9)
(br 93
(pk 7 12 0xd9ce86f754f86384a81cd80e79dba1aca4e9ff201840d2a1c98fe4496c2ee4372ddc86fb3f18a831b77b0feadcc2377f1be33fd7b351e1123c4ab2f7ceabe4f77b01a183f7b8ab9349118b5ec03434984c066c0e7e387)
(br 75
(pk 7 14 0x2bdb888eb5114da2bdb808c207f7f22fd28cad6d00636ad371746055dc795f9fce0d5668f6e8622c13c829ee924442e7f2372f045b43a1c996837272afe342d46bb46da5a07e2e8f9c426fee2f8bf4fb)
(br 111
(pk 6 14 0x594a1d58313373e71d263ec081c37c1d55442cf297dc68c45e7fe73318ea732d0b4c6f7091)
(pk 7 17 0x1629fc7143f17ebd8d185f96d07db40693095268f6061637baa02b6b19bb9ebebe0d6fe1c396f2bdb86e84db6f48a29ad790c384c11438cddf98dc5015f529bb6f4a35ff390e6e0d8df09bf4afc22bf132d1b875d6f7905ac4cdfe7033861ea833ef26b545b1c39b91e79a8a1302c47c829b0db6df80c858c6ec6d4f2da5a22817fc6d456dbf93f7))))))))))))))))
(pk 0 0 0x0)))))))))))))
(vacT 200)))
(vacT 126)))
(vacT 131))))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

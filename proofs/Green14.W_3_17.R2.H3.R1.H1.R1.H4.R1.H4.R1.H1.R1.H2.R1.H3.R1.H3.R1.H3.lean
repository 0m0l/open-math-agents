import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1.H3.R1.H3`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3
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

private def cellTable : Nat := 0x1000ad8006799865e000b3000a332aca19664e00141000c88005c19063e001c1000c531ac618e62cc8b14649898005a40017a001a66198530ec2400288c1b050008f80031c001a200059000ec8008297c5ecbeaf5001048000e9785de0002a5d9752f2ba4003ee000545c9718007e40042cb7adc5c16d2e6b6400130b5ad45f969800274000ba00032599658007b96458cb3ac50002d8002416057e000765795d2c2ae16856cbfab460159302ac18855e000f7000cd8003115454caaaa5000702a2a840033a001670004629aa640011ca5a94539498004714851ca7a8d000b18005dc002a4a1a84511418004cc0010a000490003a27a9e4003ba000684e9392769c4000c49ba6c4f9358005f9344ce0015f000e1262981324bc9fa5c5012d28a961564ae00113000ae25294400172000c90002780011c0004e00039000142429012247e000364791d8001c4000788da34471192468c12445c92a2c499158006911444e0018d000ca8006f4003b487a1c4410d2228611242c93a15000bc8003e10841e000d8419058002ec000d60021300040202804000947f9fd000f91fa7e1023ee001b500030800838f83de000563d8f51f27a0fa3ce001a83c8f12067840021c779dc410ed2127640038e001983a8e98005b0e839e000f4398e58005d4002dc719c50006080072c001486f9bd000ff1ba6e0e036e00073000d61b26c0da35e00160358d51c26a0e434e001af0008b1a2684003006799d0009b80074c0036c65994330c9800450c831c6698c348c51d66212a30e0013d0007f18260400152000b42f8bd80034c0017c5d9742f0b917e5c400046002002d8b58007a8b42ce0007c2c8b18001b8b02be000aa2b8ad8004f8ac2ae001482a8a916e5440015a0007b00102800140a428e0000b00006142500a227e002290011313a4e4000260004c268991364c09e25c5292d000f612a4a40012849924298918006209023e000dc2388d8005908c22e000cf000df8002688821c4490c2288580061c00114419050004180017c004360022c1f87d8001e07c1ee001e1000160f23c07a1de0000f001150ea3a40005e0006c1c8710e6380761be001cd000fe0da3606e1ac3f8d420069102344002f8338cd000b90ca324000fe000430001f0c23040031c2f8bc1885d8002985c16e001b2168598004805815c318ac2105514e2a400186000b7000f380078c003bc2789c1404d0a22605212e0014d000498006e40010c2388c120450922204a10e001a30011180081c0003c1f87c1003d8007e83c0ee0017a0e839800720380de00089000f480080c000a4198640d031800198300bc1a85c0d82d082164001b415855000508003502809e001a1000eb04a1202608e000cc088210521004207e000f1000fa8007101c06e001e4068198006c01805e000b0058158003b01404c0e825000748002b81003c0881d000c28006480c02e001580280980055c001c80380c0200501a0201e00c2980430801

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, true), (131, true), (141, true), (181, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(brp 181
(up (br 193
(br 203
(br 201
(pk 5 15 0x38e798ded9661d57b9b4aaff3b6aff434f3a3bfd2a2f877c7e527af94ce7f39a78b)
(br 179
(pk 3 6 0x760fbe9e68e3f)
(br 189
(pk 5 14 0x1e4e28f2b3867336d53f9e98cec1fdf38facc7fca9e163f)
(br 195
(pk 7 17 0x59356e20d2cb51f22374404ccf500ae8cc576a47254f6f1ef73d9b9ae8f99bdc1def7247854797ba1b5e0e7f2ebdd8a19e3d34c1d3c0a8f22b99a8f53dbae549aee3050f67b8d3e0d71a47a24dd326a92044f250a06762e3cf93dc4773bef0bb2173b7b39b8c3b39fb591767d746476e3f319fdbc914e6d4953ef8da255d96ddee20ae5bdfac3)
(br 158
(pk 4 10 0x6ea55fc27f8f3a72219d850f13f8665)
(br 174
(pk 7 13 0xcdece6b23f7191b07c16d698dacb2bd9ce0e1073536def7221a3e71c4ea66328866b1b251735db9072573349f12162078d7cc953ceda545e0e677a85cee733cbddc8d40f8b05a575dbdf)
(br 178
(pk 5 10 0x3285af83e1e65bc3594361621ef8879cf6cb09034f3d1dcf5d3)
(br 180
(pk 7 11 0x47ae818a25cf5ed9f74654f3db911bdd2570b70946ade0f8be9b859675be054a9e8b804444a9ecf1e0f8dc947767c1fdd5b1b808ba551de4ca0ca18e29b42f2c43666f77f07d9f8d9)
(pk 7 16 0xf28389359b896377b818877241cfef5279bb98e146d3c4896732484fb881f1a1b13eb61c6b4a1b0a679f35c5d935c83f1010dddb015b10dc6c8bdf0b972ddf7358f3bab90b61ab3341df30f4d6f72510cdb72dd3dce6f534f70a1e160b218a26baa8f1ac2fcbb69eb6022ee37c0b717bdf3be986e67864a7f329ea0e2e1af4dc37de6ff)))))))))
(br 195
(br 160
(pk 7 15 0x17476581d39a55b94d97721cc04742c3b61c9152b325acbb94f0767312c2dbbb69f33078f3bcce30e25ef3b6e29300f6eef23fddc85f4cf6177bc36e9dc4509c1c4b0ef92131aa204cb34ce2968580a7b9a938c6bebbdae159e3942f4dcc83b4cb8960bf637514f177612f8f9005075b77b2d9ca279bbda6e3e5ee4a8e61383a97f)
(br 123
(pk 6 12 0x2b8da46d6eae5f325731712399d8e62e527f4a1e768db9999d4c0d7395d3c5c1746dab60ebe6ce38ad5dcc1d336594b3bf9b485d9)
(br 179
(pk 4 8 0x32e9309601ced64da7ef9477b)
(br 166
(pk 7 14 0x1fcf42a3d12024f0367171243485837f19abe64b1e3b6024b52419b3ab0bf28f0ecf838f4626b27aa5c1c526693c6ae5491d3e3c67dfeac2d1fe5bad8f27ccceb934cf93c6da41266b1e033285f9009a8eb98ec9535399591b74d605f4359acf84db485ca4cc93ae3b35b5c14ab814f45cda4d44ca966d3de77)
(br 153
(pk 6 12 0x46ef7136969994da12017151cb1bc6b713315c66e2f54f5127b9824cadfc8da544f53d0f3999b78f)
(br 174
(pk 6 13 0x3bc2e074d8694fdb385895360e2724b1e9b27c2d6c7719de96972990b527797446cff4b47401cd8388f342dffe5b85d7917347afd0b733cbe68d9cdf5b48a5074f3a85)
(br 178
(pk 6 12 0x1ecd318737b377794cd522d7fa789534570b61fb8f2e4e63be591eef0da6364539bbc14d0b29f913cabae4d060f3560602185e6dca67a82ebe7)
(br 180
(pk 6 13 0x4f2da4d9dec14839f45dbae549b4883a781b89b4a8b2da66b3fe4333d673697d119853d1b256ed334b63c77)
(br 182
(pk 6 14 0x14d8b4c7a792927d94b38a0b3c8f4fd70c24935c14bbb26218da51e24da68ab61e98f5f2c94d1ebf477)
(pk 7 16 0x3e6ce34fd999e8ba91ea06b937425afa7e43740fcb3bd5ee3c661733f2ba47ae71a43383bdb286b46ce6f1594474a47b8fb38de5b1e08e529b2b71ea6981b885c03cd7c951f2159e607e4059e3db49a21b46011a4fee8ca07519a9b27c262902dc36bd4c881e7a5d47f93c9b147fbb936938dae4f84cda73fd))))))))))
(br 179
(pk 7 20 0x1c64a6a12a8444942c9f3536ccae5659ec783507d6e3c3742ecda6c8fc465a6d1d7b2c80e612303ef77b4797522327c3b09bd7a85c6a8cb92b4d80e76ff7aad9951cda7e814d53c6ada49b01c6960a1eda7ef9)
(br 201
(br 109
(pk 7 14 0x3f9a2d053fb3ad93d178c3414b48a132487cd3def8cd7a84967ccae63d038588a3856c8ad74f115a9db71159c26773385adef69ef500bad3cedcef8051e7a4da3d6c3de37a96914e603fd)
(br 183
(pk 5 10 0x34847e3bd5f66d2b951cc3551578dea1d0bcb)
(br 199
(pk 5 12 0x1dec31fc2dfec35b399b4847ce732da2d83a03b385b98bdf61bffdc737fbd2d)
(pk 7 20 0x44228fbebfc0423c6b41abe452a1879f1ae10b42ff08f19cd688772631b98d9dfc2d997ccde0bf601055f1160785b3cf1728decb355a375ca6d27ef4e30dc74fcbf3d96cfee0de95211fa787afb4c8fcda484fe9fc63fb1b2cd3b30c7e1eb867ff67ace73369fa3d477371f9cd3efd5))))
(br 199
(br 189
(pk 6 13 0x6d536b0d1c54299e9ccd00e7a0a07642d07f21ea563847da791cf4b1d171b436b8913f94fcfd08d2395c4a6443a1b46e52d)
(br 123
(pk 6 15 0x4679af8b94833ce6e683e3f8182a6c37bc0b1cda1a8ec8dc776a2eff264524ca394dc8eecbce2f7d6c0fa1b03056591c2cf9ac9283f720b07d4e99726b299b05a3a373)
(br 182
(pk 6 14 0x950d948587406ada7ab030de3e42185afa97dce238096df037d9b0b623ae9e07c584d360a3bbed52f949e96200e6f2ef9170082b7424b5ad07d333ece2185a3)
(br 98
(pk 6 13 0x41cdc0c12eb7780fa7c6d8b959d4a4c1c28eda377badc41d91feb27794cbadb3b5272c3131745c5d10d529175b3c9b5bdf)
(br 175
(pk 6 13 0x17c1a7cb2cb54c9b2d5f297f0a6b2cb6ef906a795c15554b0cb4c6d633bac1f09b0f2c34540669d961f9120ff7e6458521772a65ec162f9f518e5b937ff903b9)
(pk 7 17 0x677bf28d91bfcea66ef3bd4808f59da81a8179cb7a7555290a1597598c407e819fe0f94bb63101be477794cfa792e168c427a0bb1c92c29344bffc849aae1605a980fbdfe5a472a4db0c534aa6d5858ce69196896a13f3ab4733f7a367f00a36b0241364d586fa537ff92e29a551c07f3a3812d14cda22f270a7a88bee977befadb7))))))
(br 123
(pk 7 16 0x6acd511c07472aff2651c770b9b4bfaa9f858443777bf9b48ecf2647e17721f859cd3c038fee59ef87e9e7f6752cb021bb4707cfe07d556db8ed1cfef51940721474539a6d8630c0db8060b862acb39877393c65e73f83e6daa8f3147ea50e149fd6c2137f99fc2c1f7a87aa90ee736953)
(br 189
(br 158
(pk 5 15 0xdb540b8bc92201e0ed532ae45ccc2f87e54cc65a3f)
(br 95
(pk 6 14 0xa67f0ab714071fa0ecef6f554b78fa9ac12acabf91ade5aee236aca36d3351273eb20e656735aad1)
(pk 7 18 0xada676b88d7ae11f6b5612e201fc975844da03892379fd076e1b91a2136e0e9e7a2a7320e9e7adc7bbab9471b9e9bdee3c6291f0702ac3e230cca459e89ac7b545bbafc9b53ea9a550b23caa31572bfae4c690fab5cb818c63c2fcc1ec822b95b4d5075a3f)))
(br 183
(br 98
(pk 5 12 0xf43a1ffb52aa0eaae74738f913d86cf07351bd7226d6f56dd52aa18f08bdf)
(br 196
(pk 7 17 0x5f4f727e4b41d5f35d3ccd49698cf42d570b65d359c2f7c2e9afa0a4b0c52e889fcd2d3d5f953585ee8111740dde133b4af1bb4ef210383f929010b31b70372f8c1f67470eac1ed33b2e9a6e61b74afe8c51c2fc8fa37e67d4f0bf2ed9b83e5aa4ce3431f37c5a35860ee4346b9fcd83842b6d87f46b70fe6df5cd5)
(br 91
(pk 6 15 0x1f09a4c065f4d85e71f8d055b05b9309330583a947186fbc61b073747108b1ba3cdbf227a3ad9103e214e53b18a385af9afc972bd0f4ccba42683ebf07cb55)
(pk 7 15 0x1871709522aab213b2e8de2ee181f913c4bf37c9e2c6c4ba8e3f0e837f93ebe7578c2e3e09a4d5f6281a92f8078ad36ef3b5f55d3c0fb3ebe7f629bacb7be43424ad3db856dd45c4a9635ec6e9e048d4b2cf5c9968e9961d19cca7f23213587e5ec0ea8fe0a06be7f07))))
(br 97
(br 158
(pk 5 12 0x671bb3b89132a72954d8746f1fc4b06bfd6c9576dd0e73)
(br 160
(pk 7 13 0x20edd96b9594f27964e69b6e2ea21ae0f96ac2e4463c629eecceaf0786bced365e187317515620eab9c5f2cb78c4d42d729eec56b94f3bef5d0e62ea279e70d5ce993d0d8bf78c416b94f77ba3990deb8d7ceef25f1)
(br 135
(pk 4 6 0x67290ae79ab8d93b)
(br 174
(pk 6 15 0xddc60e15c2ec1e89d4d401d2af9a660edd5c8deff6e6d8f0287be6aadce6431cc88007be666996e9e318f83d9)
(pk 7 15 0xa2ca59a0734c32b7dd03386daa99c6f69b98ee1d71d97f1bb2c85642647b75edfe220438f4e4d6e3bd5034a72aa2e3b861af98744a9a43de4d22b32bbdb8666ea3deba1aef4cb5d9ccd348e496240f4da30936eab6f65fc2d2a2066b759f024d0376d5406feceef4db719aec78bba7070b66a145beeb2cf4ffde8e359e6f50371399a87)))))
(br 109
(br 91
(pk 6 12 0x5a7a807cee935ab95ee542e2ad0b07c169ecbbe8f83be627349bd99c59bc65d26b94862d3f)
(br 196
(pk 6 12 0x5f6ea0e10e84ed077b951db38ed3dee0fc916b58ad3c5829c643a54d47ab4d6680c5c4655a7df0980cd7f)
(br 182
(pk 7 15 0x6eb3867340d576e890b3e988d45872ae76423f7d5f279d8b176e02858746ad8866d9c37e985dba8dac3f35828b8966a4216be43f5862ab6e8fcedc984819dc1f859aa37d65)
(br 98
(pk 6 13 0xb819b85cdded9dd60764e4c14dda84a66ebb2f6ce6a43f78fc839a898146506ceecdd658bdf)
(pk 7 15 0x478b3c381e70b91eb43190a28fdfcd51847ad67b213219b103d83c16a2e0f8f2bef075d8d6724ad2a3f55be18777ba1681ee964c3b1b63390eb6219d8b1ba63345d878907447bf535b8fc2367659ad62d0def7b3b951b95858258583e9cade3d977c1d1acb557030b648ab9b996526b69f7f3f07)))))
(br 91
(pk 7 19 0x4a1607d862b85cc8f4d463728f40707deab5ee3d5405415979c8a6d80e1ace03c79ea3beabe7a9186617393d6663d49ade306960a9eb6a641f02b729da0fad0b677b8f55619bc950681d326ff9874c625111890c2eaf8f483d865aff8f1877b5262f962312b8146336c2c095d95b758646071edc2eabd876648f55286a4cd668581afe5c1cc341c073f)
(br 196
(pk 7 15 0x563b8da9e8388741cb437749477cb258b53c8716cdb38684c5d374cadbdb3afbf8ba0242135f83858022a6a010bca58ea66563b859b72c1b070b2d763e9e8d2ed12b19cc7326d6e67bbc98f13cce9e2c4b25be10d073f9ecea6e464b340cc312cfe03bbfed50956859e90e83aa84a24af6965c787555868381c86d1c76872d2189b7d99526f67a8eff2a6b)
(br 98
(pk 6 16 0xb507283c044ec2cf5b998c6cb689e160a5d998398e3c3b0ee484833a8c6cbfea8fc8f2d1d0b9b996da1bcdcd6adf)
(br 182
(pk 7 19 0x19cc68f8882ebe7a6383a38a818583e123d6e8c4870c4ce7b6bd87e0382b3beaf9322c060abe051f8d9983d5003ae9e8c431fc8710d6cfabf9c2c1f12891d1babfae1c4ccd550355c485e587ebece5541cd4deb0684d9c1564d51bad94560236b4c94d056b)
(br 175
(pk 7 16 0x1181858a3e4af9da542db8cd863774951f9942d1e479942f3884259942f382b4c948dfea8310757c1d765f4dbdd4f6e3764835b8096f1d4f5d043cf6b73a809985ccd7792513a9b8490b18ca35ec7840f2b4d82b5cbe31036efe18a64f63eaa93150ccbf9f2ecc86263dd374ab85c4bd1db053dce992eafd5cb)
(br 49
(pk 4 6 0xced8bbd363b62332efaab0b)
(br 259
(pk 5 12 0x1d8871535fe420d177d3b444cd1bbc76bb0bad6d0b)
(pk 7 13 0x11485f41a871fa7858848e3e1aa32ae9b779ac3a168b545d354f6e986422b9e96c798661cc8491ec310c7f35a323fbced6c428b541dccd5473d5caa4c88a8062545c4b74f518f42a1604fa4384afcdc79863faa2c9685a93031f8756cbe3f0317dd0fd1f787e5b23d557c7e1f8b99ad8a85bb6d))))))))))))))))))
(br 189
(br 203
(br 188
(pk 7 17 0x47c481985a89c9bd4310f39afc63577ab931bdddececc7142aa3deef69546d7153c714de171fe1b3f517465778dc7c7f39aee8d85a5789a2a94c717cc111d86071e3d719fea8ccdc5bdec8fc46fd9b4feb25582d5cf6d4c63f9d)
(br 200
(pk 5 9 0x233650438f9b2147e7d1f8ab6558f4e2dfb57514f)
(br 201
(pk 6 14 0x368d52b549ee65e557b8585319e8a6169ef6aa5e0d089feb81ab4a868dbaa22e3bf0dabf22ab47eb84f7bc767627307e69cd3dee8efe7a9f)
(br 204
(pk 6 19 0x25de17896ca06e1019ae9e7a4f37b4c94b47c494c53032db4c96d4124da5bf91ef53b1c9c2d32797b29cd927b9ef7e47a76897343f9790f3a7ed5caaf70471e721ce69f)
(br 184
(br 105
(pk 5 11 0xd053b7d3733411fb8c557f33bf0a606e26a098c4b1fd1)
(pk 7 16 0x6fa628c4ec34bc498e2a0a39ce9e7a2a30d3f39fefcda0373f11887945aeec3369c5aa473a94cbc591aed2c77489d8566978e2b0c76662ebf22dce4afcf95c95f8a598a1aa772315ed1b39c106834b1aa8fba6e445e8f911df29fd3f3ba7dcdd3db4d6f1bc4818eabf26c0dbeb82e3933a6ddf19188e3356437aca6f925cdfbe81ab1ba0669dd14f418f))
(br 180
(br 194
(pk 4 6 0xd07e43fccb87f1b67)
(br 98
(pk 0 0 0x0)
(br 191
(pk 5 7 0x275ecf4b796fa29ebf678f2922e67bf0d67a2056af4f9)
(pk 7 14 0xe35fbd9b6a8fc6e6b339d4ffc63398a23c4dcaeffcba45e2e7f4d2b7b8b8dd22b713311bf9d2fd3c76f74e8bdbc0e3c1ed3cb551c23e63ecee232c6c0b6d2e3c1147f9b7d1154535602f655e3ae373d9abddc6aa54a6f947e23fcb3bf069acea3d9de56f2ba2473da6d88a8b3b8bdea94ce2fd))))
(br 139
(pk 0 0 0x0)
(br 144
(pk 6 12 0xbf471f29d4d2f239141710d2f3d4161b17c861b74edc566fd073882a739f13af9aa3f045e2afee47eaae99d)
(br 105
(pk 6 15 0x7b39b5634a36f947f7b1bd1b1963e06d39cacb88716923ff1ba4187f66d5c9fdf28fc8711bf1acfe650b1fd1)
(br 116
(pk 6 10 0xdb1e3f685a56a815aa6d1b81974afcb523de2aa9b4171b37e11f6859af4c86d491746c8da3e2e5ef6216ca3f)
(br 215
(pk 6 11 0x34d9cfe254b43c8c736a7bed1a64b7691e59c56676f71f6f73dd7d0cf951e9ef48c9ed9e1b4fe1)
(pk 7 16 0x249fcd7e4aaf94f42f39545cc7bdc0b0f3a8bbc9551ef75fabb79ec67e4be3945bdca638a6f09a58be5578867e47e0a9b47b6fe4cef71baa7a054f29d5ef545cdaf27a676f04b67464ca8df97b99f13c9ec7d0caae99e3317057c4ddf297f9330110dbe60486db97f1babecf28f287f2b4de8f67a56e2d30bf2b97a53cff1f))))))))))))
(br 199
(br 191
(pk 6 14 0x957b9aa78b4d54e91dda5b3bd81155cf621dbf36d511dec88c9874c73a5dcda9d47f25fa3fbaf1ec62f218b3a11b54da63fa55c32d)
(br 123
(pk 6 11 0x110ca5ff69b47446381eb1c74e39e2aab9c0eb6bf91d3c3aed0154fb98f4e19889fcd61)
(br 143
(pk 4 7 0x8eced3351b42cf6aae52d)
(br 223
(pk 6 15 0x7b544b4725caf223971bdbcd53a5b8de96df93a1d0c594b712766c0ea96d11dc4c4728354a7d67581cb204917ca16117792fcc73d8b94e7f00741abc9fa5b9f)
(br 201
(pk 6 18 0x29c8874c65b3a1e89351538f646eeef7189977eb72421e18f6fb4913bd867a9fdf3718a9a1b97a88a88b88bded74621163fa53833e8d272219e8e9b40d86f282d547)
(br 195
(pk 4 8 0x179ebcb7750cf51d1680f)
(br 103
(br 158
(pk 7 14 0x275ec445432407b871885446fc5d0c579ed092c05476fc469794373b4c71cb699dec795ed1fd4ecf446239f1f20873bca829d038e24b1eaa7d70fef764f5411b17ed12f3fc900d62648c404a675b9)
(pk 7 16 0x1d4eee4d91fc8cced7730dab62db0d9c4b51773527fd9ffacf53da39533467517971bf5c805c4e69db25dcf5426d538dafe0c5dc44e77e1c6e1dbb7e3b9d1c815f6ce73012ddbf2aeacba75511df23b4bf6794fe8e7acda04639f9a9ceb7f9d5e5fb925dc03ce4626e4af61bad3a07035c62a1dceeb61c1))
(pk 7 18 0x2d7d8e5b42deceb0b012d5fdc824ad722b53b2967597d4159f1a1a859c4866ce35457ee912eeb916e2066e90ae7ef90dc8d657812567579444c92c5a68dac9ea6b3e10fcdcc8c90849742c3bf13a88e8f916ff33a3a1297434ea3819437b3e6b941f3f4b43ed28e4e28507cfd052d1d0d0509a0ea7c353))))))))
(br 195
(br 123
(pk 4 8 0x3a677e768aa9d3c45470b67b9)
(br 223
(pk 6 13 0x7cd053dc6f68e7a17a0f98f1eb577d2f2d47dc8bf4ea287b3a9a8cc7f23a2f1f35e7f353ccdaba9dda4f25a6d2f074d53cb5ed0c9e07)
(pk 7 14 0x303dea0e62ae454124d6aeda00dea695a9cd6fc3b353fb3bd9e0b595c8078182be88741cc95f86ac9fcdbc97d411dd8616c5f223a729fdb43fb4f5356639a8ca76cebb9a98a6d3cb3de86ee2bb9a5dede62f91d147c8c578aa7b2637d2f0e8495a5fa9df30bf1b57b99d)))
(br 105
(br 191
(pk 7 18 0x29a387ea4b8dd6532214b4782c491fb14ed340d2c12dc2e67e8a6d5318f99fcac2e355fed0fbb96c6d1043cc6534277c66617318cc96abaed5fe8c1fae377104b5f5a88accc44b6e8b57fbe5ec451a4723e7e34886bb4ccc638dd476636e023ba3542377b8df375b5c25ed2efb08874116e9dd1007b7aa6299f95e5bc228f31462afc49ad5c264222b529ad)
(br 183
(pk 7 16 0x173a4de1a992dccc6646e4d3b4c6a72e476c60b9084e9da9728e633f8d0ffe62b71b6d188c5cd7b607d69c6d3f3feb8d5fb3fa821d9184c6fd410e818483268adb5ffd43545f81510b4df88bb0fa9593edc3a07d6fc3a05d22275fbeceb510e8967f47c6f2faaa9b466dd5bc4547e8efe42262ad)
(br 175
(pk 6 14 0x1640dee3f67f4726be63faa109a0a3b8b2ac03ceac5f2b7998cc6671804cd17ac0cd7cc7e8f79b9272ad)
(br 103
(pk 7 14 0xb2e2137f072f61f564fdfc130e518846f3e9f802bd72ed9bbcd956b7835dd6bb889744b9a8bf9a2fc7747daeefa71ad43ba2b22303464d54477131d9af0b3eb7ca8582ca29ca15dd46c951a3f0b46e20778cc5051ffcce6749f4be547e6285d39ae01eb1dc7e244aade34242c5403fcc1)
(br 97
(pk 5 12 0x183c2539415669c3ba7758eeb959055a5c70e858d)
(pk 7 17 0x54fe3f314256f07e62bbd77f9892d5daad538dced288ef4ed5c073bcc3d7903c15c4d5c15af8a6ae120b766b8169c23472bc1c82eae342cc3c750ceb377d3a4ddfcb43443236eb573ba20d66737d2de27e44f15f30ff5d7e77f58b6cfacb8f57b9357369abacc7314425635af59e371630bc84296b7bf9395f3b91d7b))))))
(br 97
(br 179
(pk 5 13 0x46eb0e346d71248ae43ab66537598e33f8746e57bab94624a3932fd0b05)
(br 187
(pk 6 14 0x26bc28b75c8af77e82b0c59b9586c5223d8dd0fd5308c1031b40622096a5764054479295fab26d763390fd2fc4ce6bc2f24c1aa618b)
(br 183
(pk 7 18 0x9b7c4d6757d618ee23eef21c9ca5c5373b6e9dbf65536d048885f549be6477cc6336ee46d512b3aae5e803328598bec84d0acdd0b0fe86288fb760a713abd3a60d51941584b7713ca2255efdd7ed44847b6ea2d4fe11d7edd5b89d7e829072aeb93abd1d)
(br 171
(pk 7 14 0xb20ed6e2649d7927b4db2f61f59c97d2f3a8e8ee3138cd42ef4335d234b1250827cd4a58d2d1a36732f076ddc4d07d4d6c33b2eb75ea23a38a88e8bd64465d711d61f19cd9fed5)
(br 158
(pk 6 12 0x3d9ed9ea852d72378c52fc8df36b98a442966184d394b6ce511b834a2b39a2f673fbdeb9a939f9d5389db39c6a98a3a87)
(br 103
(pk 7 13 0x385075161bbc1475066867f9bd8078352586236452487343422dcea315146ec0a13718de1ad777aeec3118d069b43af0d743af04a8bf501ddd55cf69e56e733434b7b03711adc60e31b3d603a6bac2646b2164335c55c8d7818e97b6e097518bb7cd0e3b82b5)
(pk 7 16 0x23e2191a3601e14b1bc3a5dcf56b8e2f4cf847137bb85b9a1c24876b380f6186d3a9ad72ae3b4d6cfba44d7233a95f78ed459cea3a875e06b90521164b261b35661f13a81c1c335fb0f32445ba110af1350e3750ebc62c5)))))))
(br 65
(pk 6 18 0x14e5dce66ae8564b4692a632d5e449e5a2429cc71f5bc6910b4f2d18ee82a22d5cc6c35385b0b6b3afc0ad3b8c2d3cb6e5077b)
(br 57
(pk 6 13 0x8ee9677b4f1ed5a7845ecf9dfb0f4aba59cd64874cab39a4a90ba4c25ece155712ae91135abb3a0e135880a53597bbf676a114dd87b88895c77b41dd2cef5)
(br 95
(br 158
(pk 4 9 0x8e574f294efeaa3c227e63)
(br 89
(br 166
(pk 5 10 0x9523351dbd8f70faa8f30fdc794ed10f56ce3d2215c1d9f2def)
(br 159
(pk 0 0 0x0)
(br 174
(pk 6 13 0x7e01213253dc4c3d3cdde2f47b1ef70a6aaf4c92aece324ba6d6a248f14d9ded11c5e91344aa6d0ed5c7e0fde910fdabb5037d68af)
(pk 7 17 0xdd1baf62cad35cbd21371eaa914ba34c45ede52eca1ec3c87127baafea3dc4984a642ab83fa3c093ee2aaf5ec5b5c9573736b24f66eb135bddccd04ac722bd5567438fc84235130bdd5d78f72b7be1cc3052b1e82ae8929b5044076752586531ccf5a9a092b77a880af13))))
(pk 6 13 0x186b93f12aa2682a6d9b8afed4aa1d3c45ea3cc614debdcc611ca7a3cd592f7af7dc5116d14cbd551e3bfb)))
(br 201
(pk 7 18 0xf15b42ee41e9fc46fd6bd91df5ed874e477beae9e171e1d616684cc5538c70c5e3ebf8927e0384c7637a9f0c6a54131efe917cf8c312f420dd868db1151343426efda9c7e0a6d3d530fe6cfbfaa63)
(br 91
(pk 7 17 0x5d39da53910d3c16227518a0fedee8e7a8f150594dab9771a169e61d4696d11deaaa9c8a9e06f6f71eeb6cd357b1213d078f6aef43681d1d865a768a81188c3fc547981e21e8e2af75629986a7472d334f037b8f648f54e9b61bd4e9f1e8e21bdf3df91d7e53fed)
(br 103
(br 85
(pk 6 14 0x54b267944a8fc551c9a9e30cd1313c4915422f1facbe82909addb2ebdc5d2f069314f2828c449ee0da9ee9e07)
(br 158
(pk 7 13 0x89d463c67f314c31ed188f68c69cf2f1a867fcea22a29bdb88bded5ade7b21cfe8db14c85ea95472ce68ed647e7f299cc6e3718862587f77709631255d98b4e228d0edbe194d4ef50d76d6dadea2e2b14622802a7f1536d1e2245bbb5bf)
(br 163
(pk 4 7 0x34e6538f1439c33faf030ed7a0e069e07)
(br 171
(pk 3 6 0x20ef98869ee32f)
(br 162
(pk 7 15 0xf68c70d2a7f1a84381baf5df300b5517b4fe31ce6299c7b48a6f0def991ebbd84c126133bd7464768df3e31597734768c3655f315a89b9da315dcc56a871ce9efc126bb846a394d5770e6fdd2234bca63)
(pk 7 16 0x374e330edc06eb2560fec545138f3bd6079cc4a8135bafd805470c025d4a9fc7d4d4839fdc79c73452b6e4f21d86eb034f85d3b47686902a22256a77e236d866efb67107cee27f3998683a2aaf7e4727b6a61bca35628a9a6069f18a7f41d1ca553c5893471066b0d7ed9c768f676e75713d343b612768adfab0d6f9a39749a567970c06bfa73531d9))))))
(br 99
(br 137
(pk 2 3 0x5578d)
(pk 7 19 0x680eed2d09fd2dea9c442f2d725654e34b3fb577b7eda6307a99224b472bdf7144695388b685a7a2d4a992699a79efa395b6fc2d9c5475a7b5753b681553b6dfb385b993ccc2a288d2de8547a887a8b0f7b99df88b6815116e633d1edf8c59def643d674f34cf65da08cf7e23483a5bd619a661553888c63b6afdd2fc9e6306827703d692eb17333566fe0ee9))
(pk 3 4 0x14e534f67)))))))))))))
(br 203
(br 195
(br 183
(pk 6 17 0x36a189df34f1e282bd07c5767794f09db8ee1b728380a5bcab01ce25a78042d845efa90d7fa0ef20f89cc73a07cf45c5229fed7cd3f3e5876e7f7)
(br 201
(pk 7 18 0x17343517199b85ec94e6cb4f1eee4f4953c494ab845c07db9ea79cdadf2e5ec949ca4a0fa914bdb5727ddef579effec3079703cdbeccebf17ae2a965be6ff4717eaff478aa5f3471873ca1527115327b159d)
(br 143
(pk 6 12 0xe6ce3d7b852c994ede4457947bfa361e4927f8f1ff2cedcef71ac6e458f20f96f702a9733441c4b3b7a47353b41dcdef7c3d126ca0a5)
(br 175
(pk 7 15 0x1fcce2e248d73bce25f26861d4f4a4cfc91b453fc7c5d23cf7ca768855cb15c98be4ce453147f671e7693994a76fcf253ec0fa92778d19cdd7f21b3a2867f399a677ecfd97f932cb0a975721e6edc7c943bf4e9cdec2cee8f72dc73b4d58f7e5db17b7df)
(br 191
(pk 7 16 0x2f8d6581c798af71b5394698a335f8c63cba4d25df21a76cf96cfbdf748f3d18cf739c36c8e06ed7cfcb72389ca494c63151e5263bf9d1787a5f9c94141ebedce0a4b7faee61b9adf3b8c64a25521384ed5194709d584922b03cfe2735f32fd28f73c7d1)
(br 169
(pk 5 17 0x1de5e3a1e326955df03de7dbe64ad5c263c5723c0544573a8576ea4be0a8ef277)
(br 155
(pk 5 14 0xbf322f9ed4107c77f6ce0be467412b92b7154b2dee796d59)
(br 160
(pk 7 18 0x21b12d9c193307aeed301c0f8f7123e5bd398a22e24ded1f6bf79ea5b39b4c0dbf8f307dec432f7f9656c3cbd0bdd1e8be59ccea68b6735907c3eaf4fe77e716de7ae18be5ed7ef74ef15622a3a55fe11e4977f95cbb62ede4780886677645659c3b2deb523fe61cc77f14ed5c9c9072a5)
(br 184
(pk 6 14 0x67292285b5e0af42ca19147a5b5ecd6f115437b4782374652a3dfa872a367696c98167ae28a7169ec9c7c6ef7445b69d0cd03e17593739ae4f172dea0a512bb)
(br 196
(pk 6 13 0xa1bb7a06451fc4a14059cf310c37058f33bda54e62dd8338de99cc5d9cedf4072cf24a9d465efc40cd)
(br 200
(pk 4 7 0x1ee9d719197cd04e61c8503)
(br 204
(pk 6 12 0x1eb532a8624ff5f9fd9c0fbc67472b8b4893e48ce456a24c92a2252d2023a8296952f4fe19a2bda32a18f63e2480b28f784ce24dccd)
(br 180
(pk 6 14 0x68365514b2254d5a476de4d57adb055976e23f92894cdeeb2bd072c59b8ace38ee9df91fc77cb0bf7b35e5651b659799a4dc57dd1dd9d4bd)
(pk 7 14 0x16f2589c915eee3d8b02a2f8cc73a3ce7337b253db923c674d2b9d717957e48b3fb73dc948ff617bdcaee2756617d0c951c8adcd35c9bbd3fc7c79297165bdbf14b394946cdda6f4fe0b3fb2d10599c02526f1e7697da75732fc7a2fd9b39ccea6acf97b93ae17f9cc94f51ee4672ba3e087a571cd72839d485))))))))))))))
(br 191
(br 175
(pk 6 15 0x76e112a23d5dedc072b4f5d53ca93d0ecde9e5d8fce1de7228d776399172dc5b1339de760daeeb679a7df1f93d1e7a946be732c8ae2adc93b4f259b)
(br 199
(pk 6 11 0x12da89cf31e668293eeb5e251aa7375eebf05d175af14ef9836fb40657f4f785f1a0d85fbae34415e477055399f541b554e7)
(br 173
(pk 6 12 0x1ba3f7d5b627052db714c8056f0c94e5f547797bb5996daa8436a567ea968ce8150bdc58f02ab6c1e0a7a127d4eb3cb1985c56d769eaaf92f8fdde160677)
(br 183
(pk 6 13 0x3bf5cac69fce92e0a2d9dbee70b27b86f8cff42734f99fefa3846cda19229b617e5b82f7cee27cfeeb177b9d)
(br 180
(br 177
(pk 3 4 0x6eaf4705)
(br 98
(pk 4 12 0x6b7c141b9d3d293f65a727f03)
(pk 7 17 0x4a1fb312bad1c34cd7578bba434cce26b336df20fd9929acafd90db1a59f7ba7828b3eadb329ac2c94dd031d235c37456d78356c3fa2be765c8e3f3f8b82afd98d406dc539bbb3fd73a2f7b28a788e5e2faea2e14f3285999bba13923928fc692f5d1f32df83638bba5ed395b745d8ece1caeee4a9e0cf62f9bba07d6dcf5)))
(br 198
(pk 5 11 0xec4e9d18d225bb5b1d9cf392b0c569e4a6af5079ceaf0a33dfcf8d7be27eb)
(br 204
(pk 7 20 0x1ae764795126272509c499fd9e884b1a6c99786b64c4ef64adc77d733bb14fbe33af9a3f13f589c81b399a13f59fdee740c4e9b9abe766673672e4a89d7f859f27cce5f3f9ccccd0317257a8bc9f61b39ea3b85)
(br 144
(pk 6 13 0x9cbc7e7555290d3de3a730dba59c4afe2397bb352b9d19d7a389c774e90c6b9a6baf5b)
(br 188
(pk 6 14 0xa4dc2d7c3da8e022c6205809bba352da3af86afb64f5db86bd9aab3db5d9d9806cdc06dd2d52ad75b9d3a6eebc7e27)
(br 200
(pk 3 7 0xbb3df1f81bb7d)
(pk 7 18 0x2d9159d19618e62da339c8adcca273c9d995779e6e886db8bba5da79fe3e178bbb3fb38ceecfe5936f441737c34f3b32aefc21d2ca735b2892ba5dce8d71459f5d3c69ccd79cbec5b11cd9c86edbb096ceba1e3b9aa9267733b12b0bdaa325636746bd29eb67f70df086e3ddc4e65175f21b3f9b12b015f034f13e77a8bf5b512289cd71739a78bc4b175b769f)))))))))))
(br 201
(br 179
(pk 6 17 0x75bb6249dbe84e9e91cf5b36bb4d79d9ea0bc6cf9a8b8a7f064dd293706406d43178f8293ef5289d3c6a524f828b)
(br 169
(pk 5 14 0x2fd38a71f98c8a64c53a96daa8f71b3a799ca492f73d)
(br 173
(pk 6 14 0x399e92c7bdcfe5302a2e645cb6fb0b8a7f23cd5b497da64e6779edb60cb0c16a8bd2a5bce65b754cc15722c1adab933539d0aa2ca67b7c14cc958677)
(br 158
(br 105
(pk 6 12 0x172fa944656ecfbf9f8289f98c1f24f78d5e9b1ed7b0f56ab7d51aec652fc5cea66fb4ef760fa99c26c44b3b07c76f62e9f67cf5e3)
(pk 7 14 0x27d367a87354539cea98cfeda11b947e521da9d367959754662ef73bcf50df68eedb54c3d5a8a727ddb2dc4bf5ca68e09f76e29b2fd729a3b92fb5e83dc8b25d8fc7b709d994f5aaf73dccc576d08dca5268be65386e4dcd1fb3e2f32b841f67ef3d6321d9994ae5ee6e9f21b5f17e1d7e3))
(br 178
(br 144
(pk 4 9 0x5e9eed8b82e8b5e249eedee533d)
(pk 7 24 0x957cf5c4b7b4575f50cc6534f030f71653d74f34761235ed9c0c1f29df8fc52333435281b70d312cd5b2299af8b901295e1f5b607cec2f2d87efd38198ca63f9d3d82d3ca77cccf40f840c575d95b39dc299a5c353dcc0073d0d3d4e4ee9959cefe7c7620e46b3984b871472e580548b3d31869b5ddebcca6673166a78fcb91cdc3848ef55df9fac4af5))
(br 180
(pk 7 13 0x9366252e763f8a53a5d944f8ed948aa96cedcd1f329a79a768fc216c2d9dae6722a32dda6692a6fad9f0dc5f5c94f4a69e1f05ae4c60cc9669174319ae86bbb1b44077e521a9d46497adb9d6cea7566b9faf)
(br 182
(pk 6 13 0x1be7df330317053d434d7d1fac5929a1bc02eddf0567f38455f34f5c94d1733af248d35f34d7fac94d9d2796cf52fa7)
(br 184
(pk 7 17 0xbd2ab1aa8f2934ec35c2d7beed82869d979ebb65cd61d5ee2ef60669e8ec697df1545dee69eab1f816c0fce764a66f63f4f53722b7084a78165d2b4794af340c7e6bbb6e473b25057a85e94bf9f030e58bac5af0bded2c74c5edcd9d)
(br 196
(pk 4 11 0xf71efb13aa7b85a62aebf75b33f994d)
(br 200
(pk 4 11 0x6753a74dd19708fccc0ccaeb)
(br 188
(pk 5 10 0x1af7c5d3c955f712a80dc816bda6bf3af711e64af70b5d7db9a6cc5cd)
(pk 7 20 0x8fc69470fb77b717b9e92adfae9e53be5f7cc4b1734d70176cec7e3d94dec57d3dba69866b524b64a2e7a1bba3b8505daa661d5acb17b15f36774c6349e68ca78f627616f9a553ca6f78f85b163f47ae52af732409489d2ead20b589922f5c9b9dfbaa6b286b94d3dd9aefa32659b16f4fbe1ad1e1b748b9a2ae6e718c8be7048b83e1))))))))))))
(br 183
(br 197
(pk 6 15 0x6b9e53aa9f0d777641ef67fa673b1a79cf5adf3bc4b719a6762f7d3e04dd0c0df79ea8e6eee35ffa833aeb05)
(br 178
(pk 6 16 0x5dcc3173bd95c27bb6b39a8200fd1af50302eebe774bc547cccf37734db721c53d4ac4e465c2d3749944b3a4b9b3a18b0d9e5eef79ccc582814ee3d3699d3d45b986774edf)
(br 158
(br 105
(pk 6 12 0x17411fc27bf663b7fa0c6c1de4b7094d0cdf627ced4e779d93e9b46d4f772d83d6eeed05fe5b67ae1d8095bbdeae167c7f4fa0f18ff66a27fb746d4e27010365)
(pk 7 17 0x17e04ebecf7db0d5f76ddea7412b20f26a42ee95536e58cea404ac4557dc7a5122794f757c9f346d4e276514e7abba6c05eebe35d8be0537c215dfcf818ac6a7c2b41f2ff0331fbc34a5ee274d99b2b706f1987968e019a37291a7577e5fe6d09f3b4dbce7477267af7bfb9))
(br 160
(pk 7 17 0x3b2e74c67d3f220e35a67f7b3cd31a9e7a2ef217cb3cae596bbc9144d4f47359d5ee6e2e75f7a74885d3ede170b9c54f33a78d6eacef338ba3a3fa6173b1de77e60b3d5dd869d8c8dc715fe7da56c30b4e88ade27c6943ef699d97e1)
(br 164
(br 227
(pk 6 11 0x7574a7f0b4c79ce6d331777dc837f0b73bc715071d973fce8f44e8e4fee94f33651e9b5ecc38ca74cdee6e2ef5)
(br 105
(pk 6 11 0x1962e1ceda6e901997ac5c4a1e66522feceda6e9258e912d946968e06d33d5fc7784959775)
(pk 7 17 0xf61fdbb893dc4271712193df238959d4ddefc83feefb6d3da915ea97741c33dd3df2794dac5147c8aa754ff2dc88b132bca7948520424cc12b1329ff7412e13b6e2f7e7489fdca26e838ca6ec64eeabdcb7994dd3cad07523699ba8bbd417ce4f34d6241d86662ef57491c8bb685eee58679c2fde028fbdd54293379ce2ef7bfb9)))
(pk 3 5 0x10df955c34f))))))
(br 179
(br 158
(pk 4 10 0x53f1bb2265139e9fdfef5)
(br 196
(pk 0 0 0x0)
(br 174
(pk 3 7 0xf7331f886e28e4b)
(br 153
(pk 6 12 0x38a58a33c616114b3a275c844239638a2b1389f2117d892a395c89e3c6c985ad838a9c910b4a128aeb6acca9f)
(br 200
(pk 3 4 0x3ad044e3f)
(br 184
(pk 6 15 0x9d699289c4b14312cf354b9a51e5d031bc3d4adc24b9ae4cb1f84b3987b16c9ce4ec63e50c92b620aaeedafa81871504beb1b9d13af)
(pk 7 18 0x913ce9e89df2273aeebdc06b8f89624e584bcd2a9372bc7e3ce9b886ebd15e3c2c13b6858578f520b11cb20958e282dfac6ddb138ac444b2fc8187cb5fa36f4715ee1871c5a72914fbb95e3f0b4b01b3f9ab4d6558739f6c251c5dd35052b8d8086f12bc09255f043cd1f46c6e24057cd89d079deb)))))))
(br 197
(br 123
(pk 5 13 0x5c93e76ef05674f990329c77d522b3d9bf0e297209ebf47d5fa7ff6c7)
(br 135
(pk 7 18 0x3b76e75bacdc929f202aabc94125bb8946de52ce3b65a8b5339e652e2e1699c5374a572ad3ef8fb14653665bd8f312d36abce14fce1ab3af7347eb0517122edd638ad34fbef504949c6f8957d3dda7c22b78d73a786e37b955761dbcc714153cb456c3167494ef2c6aa57a082f799dde5638a9f07)
(br 199
(pk 7 16 0x4f8860aeb188619d5ec0de65b3ae9daaf00b5775725221b873a0e41c71a1b672283a7238df17c8a72b649089bacb7167d7072fdad327ec9965b0304672d59d799da617bc03ea0d914e49fb3de2db849fcec3fa33854ebd8cea586f6d675bd89473bfec1)
(br 207
(pk 6 10 0x2793e8e95070fef894bde47e8edc2bb64cca4366f657d079d20e41ec97a0f78654acefd)
(br 171
(pk 5 10 0x1d994d6e1353cc2fe317872838bf5bbcabf4f5)
(br 158
(pk 5 11 0x30dc6d8a724f978d52a7bde61b8e3866e26a5b8fd9050f1252a5ec39b2fe7)
(br 219
(pk 4 7 0x1ea3b8ce3c326d298cf5)
(pk 7 14 0x3ac14cc9fd30167a54f587366180371e9ca5b2665e4f3f1ea33032f13b7e8cd25f7b61ae97cf52d9eb0c7a94cdb91760fdb39be663f8393d6f16d3d3941d6f7632d397aa18b9599a3c23f775c8a2e2feb99a0e9cbb27dbd9094895afef04f77deeb053db23f7b0fde5ed7b0c34c1679ed96197ce5a81ea37eba6ddf05338380a45d6be83f19aa7e7))))))))
(br 199
(br 171
(pk 7 17 0xcb3941e731f636bb996bce6ce443415c9286f6245cd6c3838580a95c49ac45ec2e75ee2ae1c7c993f623dad63bd9351399cf227dd06579ccbbfd1be1a75d354083cc9a0d89cbdf443ce9d74bda9)
(br 186
(br 219
(pk 5 8 0x16454ea9b1666cf6ea036f528660b6468bc5d0d1b67)
(br 123
(pk 5 12 0xe11a8e16bb9b5864a676ec6c1a95d2ce67cb5e4753ba59dcc77)
(br 109
(pk 5 9 0x278c98691b5e54ecb160a1dda936c2c4fb3895ec3)
(pk 7 15 0xce571ac3470d2339c46c7f296442eb0c8c6c34592373de6709036be451340c83e712ba59c0d65cc3d8918d99e9ccee90ac3aa0bc366ba0e4a3bb9875399624636a79d083fb1e7884e72561d50b9f73953ce8b058920c80ddc9cd9cf49a4ba3795445fb4a9675676b3ddd30dc68e8d80db74e69deb27d9c4af))))
(br 204
(pk 7 17 0x27443377b2db38499071b6789c95ccd0ec54e8e35ed3671895e7341faceb5f67399767c7335175f7a8bd3e005325372cea189c06dfe2753ceaf47710a16dfebd9c681ab6cebc4ee276c1fea0037b5aa55e344eea5f034a89d072e679b05ef)
(br 180
(br 198
(pk 5 9 0xdcaa6e7a7775910ba373967272ff7bb3fd)
(br 135
(pk 6 11 0x2e402a29f54cec3d7d48676ef73414cc15791467224913aee59d7b8774b3c42547115ef7cb)
(br 123
(pk 3 4 0x1f39c8a51c97e7)
(pk 7 15 0xae2f0d7ede59c1b008317b3eb7553c16943675ce2ae0e59d7a9ea9930d22724fa9e75c9866991706c66f6753544a26ecfab727ba0cedd3abe8832220e0d5f7d12f389d1fcbda74348ce4a9daa47889d550d219b89d5d21967222a86900cb65a54306d3967221c488369cb3c3764cf7c229cb3fd3a5e4ba9d5cb3afcb19d3c41d572cf6a70264c34a9))))
(br 144
(pk 5 10 0x25ebb8dc946c9f0ed3c27347139ee70f1a8671a7f3e219ae72724fb3a0ec3359b)
(br 188
(pk 5 9 0x6b27d6913906dedd889c9cc481a749d86bd07)
(br 200
(pk 4 10 0x38c2ec8e3010b50d44d56ef89cf5)
(br 196
(pk 3 6 0xd170313e735)
(br 184
(pk 6 13 0x92a24405c83c924a597d4d3f69d89ce727109088300dc4893983d51e86c1f2c2209f65aeb6a2697d51616974cd237a8683a9ce20e37a879e6c286cb5ff1a6ced2e9cefff7)
(pk 7 15 0xf66ae6fa3dd6921b4675c431aeac6c4b48099bdd751ca96522c4fc39c9b3a59cb98e838735f3ab63ee77b7ba7788e92c9aba56d43362bd9d07cb1ae3be74fdd1cd1c39af41f2dc528d00f0df))))))))))
(br 175
(br 180
(pk 6 13 0x34cc0967f6bc7295174f359e691ec5cccaece7c1a0be4bfdb03171d66b35d2fac85d64cbba063e66b3ed7035912d7ddb7)
(br 198
(pk 6 12 0x17d67397c9633bb69fcd1b2f99bf8ce769f7de61ddf7a8d74f76d37095b987639f0aff)
(br 204
(pk 5 9 0x12639b29d99f84ce4af6f527b86f8ce76126af8ed7cfcb8122e6830bb385)
(br 207
(pk 5 12 0x2e8fb5c39bdf91faaae9bacb3b4c35c5d774ef84b1f27c7e66ce839f)
(br 177
(pk 7 16 0x18f8a0455a7acb13d4d595f2ff6c2e9ab2beed82864f7c9041676415b362e268b14f1266fd67a8755667edf7ea97e2b858266d834ad36c5f965dc814b78102f59f62f51dade2eeddf2f8df65063c1a5b035f750f5362379af9a0c7a9)
(pk 7 13 0xe66a792895348df1b1f8f6949f9c88f05b2b84e66af8736b9a4facce56c1af9b84e7e4354aa8fc229a9a4dd9f9d0e35d6ba79a458d89ee61fc6c46d69eb2ce7d435b82411cd3c2585b2398b9ea78734a9e0ddfd3))))))
(br 177
(br 127
(pk 3 7 0x1bbfbdaa8eeb929)
(br 215
(pk 7 17 0x20d51df0d3f4dde6e1a7ae12e2768c6a9fd3c2c8f539fc5ca40c4edc77eb06b5f3c5a1914dd34725f76c5e36af58be32ef06e9819da7ceb9e78b66e4effa0eec852c89cedb88cd9b95fcf827dbcdd43b9147cee809a274753828b66c4cd52c4ea7b27bc1e1)
(br 109
(pk 6 11 0x376f8d0965832479c21b6774f741551dc48a26972f20b6f0d8f762c158d8f06c7245aa5e2cccc682fe0bcd5bab8ab2efab03ee507c5)
(br 169
(pk 2 2 0xef8f)
(br 91
(pk 7 13 0x1b9a06cb278776ba78297bb3da9c48ebba4f2aeb21897bb0ad879a58c4453c4972777c8b1ea0ab2f926e84df8ee371884f58760a123b9782463d69e2a2ea8777262f5078774f1ed261cdd3b664df99f7)
(br 123
(pk 5 12 0x6ef24e3d62f232385b84ebf241564772f82f5a08a8b)
(br 93
(pk 4 10 0x2b189a6eb5eedee84e19cc774f)
(pk 7 16 0x8f3b5f2f18795c62b6cc93ada62239af0567d0564485e37adc9054f5913db9171dd0297b5dd8b392d71df0fc83ec75df3d3465f59fdd4d8682bd4060dd7dd053d4afac6a771a7c4dd5e389927518f9377b2fb239a0b539247a0979a6a77b4623b8a8902ae16996cd0567dd8710135dbbc9f4db4d9f35399c5ba6bd65bcd4ef7c5d5))))))))
(br 135
(br 182
(pk 6 11 0x6e664a1aff5933d71dc25a92cf9eaff7f1ea66f34d94ebed31151cccaebc3f9a566a82522d9fd6504fd477d34dd5105782f6c82fb13fa928f1beb)
(br 202
(pk 7 17 0x7a88f5b41e3358edc27f69889746f4741a238e9b87ac566e2d93e25ef2e4773af7472bf1857a66e4fb87ad0599a359a657162cb1266b69d1009ac2a6ce31768a6cfe0a9f1e44995ae7f14bde0f5897fc7b95543a294ca437d7debcd3332f4da09de767581bf63a886cb1d449daf67c1435edea41ed42506c45c67fa74f)
(br 207
(pk 6 17 0x1dd12b7097b8ac3896b9abc14f3eb7fb3e7a8330965cebdcd050ba257e98d3a77b17b4cf5354994b3df7a380b4cf5178d7b71b2ca12a79599d99b)
(br 187
(pk 6 11 0x2b1db7128933b7faf279d6bcc99d6be3d5d8250aeb5e569ef317a299f3d53c14bfff360dccd2bcaf67c17bc1b)
(br 162
(pk 7 14 0x5f0aee4aaafb8c972c01344a744fbbc12ef65ce8cd3acbd70c404a4aeca0088df472527cdd430899a093e579b195a6c3a20a94aeef24a7923ba18a3a6c5241296e43148c51c2a2aea21555119dcb00a89457435cdb78a2bae51e22bedc14b12d7d4ee82bb32529113c8540446e482b3baf72ca09e53b5405b89eb)
(pk 6 15 0x37413c3a89bbbdc49d011e6ef515cb2b8b7476e2f538aaf08aaa2027ae9bbdba1bf84ca79b8f5c36699b9e64b3bced9f086e175bd4ef2b9b0ec630de9b8df))))))
(br 207
(br 215
(pk 7 13 0xc98ae15de515ba9e7af70db3a6e388bce9bbdbd894b28da069d4726e822ef6f51de279a8c8fc53f97bc78f9ed1f8b688a258ba0d91ea71b886ef8e51d50f0de33bd60fd4eca7afd3e8bafe7c8e82aaf60a5e779969d3c36fa5)
(br 235
(pk 6 15 0x1b0f3acf8aa95ece97bcfd946c69ea09fd7553f748d4f6523ef22e7adf7f832eba8f7bfcbee635782f6535e629cc7def65eff9b3c84a5ec86994249578692dfd3)
(br 105
(pk 7 20 0x12b31a633a932d67b7967d7d4f44770d1b98c6a57941eb2c91cf0e9bbf09519314447f4e655bd1b0531bcbfc68ff326377fa55e1d6a2f6af1de09fe414af736359627a89545781b3e0af2bea7d3aa69afb3e77bfe9ca23bc11e6d311eca7dcfa3c132657)
(pk 7 13 0x5be9c7ef22baa888663fd377a6e794e3f0ffdba5e53dfe3bcd173d87faf7c77d327a9dfe3f7bc719bfc6af32613fae410d6367faca747a20a7b67dfe822e63476e734f1ea798d0554ee025b3e8fbae31f3767886d3b236fa5))))
(br 215
(br 185
(pk 6 15 0x136cc634f5eef65e0da0875d9a741aa9e2717bdce44307624836f67989e9cf54e44369df)
(br 171
(pk 4 10 0x2d0f4ab2c7e79aa2b941ef7294f)
(br 204
(pk 6 13 0xdd726313a39e849995c27ab4d145165709eb0d83f6194b5da6ca4b353c1406c4329f0cbcd32feb1dbbda65eb69cdf)
(br 180
(pk 6 13 0x7ba791c7919c722aa5e49290c994fb0d70c720d849294f7b9c88e637b9aa74f27d0f4c4a5bdcd71a1296ce3949ebdb841b4e4367806cbd3922f29f435b)
(pk 7 17 0x1551cc67a4f9a23bca366a9d3c353ca4c6f859f27c9e53a7b37a87b354eb6f8406d1c15ea4febbb2861bec5c10cd8d97ae47b35ea3be996424bdbb2f0868cd59d0b3e2fb3181abfe4c68e5714aa8fedee44f53e72092523f4f797b35142e5ef6a727)))))
(br 143
(pk 7 16 0x1df7c689c27a72f82bac24afad81ac92b99451e12aeef4274cbb89fbdee6e64c32ec9e694682bcaee04bade6cd39e415db2fbb25373cd36e60d894ecf31a1acd25bba6e721a6e66e6c6c7e47aa929dc133)
(br 87
(pk 7 17 0x2a9bd38667a0e69e3e34e175a867ef2f60cf89303ef05b34ef6343f7b1c430191fbdbdd33bd7d96b9790da8f4edc9c3e4c98944ab2bfd706c7b51e127d9f3f26d832f6218fde85fa746d2a863f7b3988755da72178beee8ecb0cbd8194af7073045ea7c3)
(br 127
(pk 7 12 0x5bc684a41e138395de9c0d2ded2aee27a73271e3f129ea52eb6981b77f627473f218cad32c4dc8e255fc7f78767534d5def51968e941954815e6951cc982f0552ff4a458fa71f8dbec1b0325339)
(pk 7 17 0x1a86c6c5364316497ad361a23de6b3d69b06c3b27cf30aa6d3a4e80a8f5903c14324d9c92c981beb520afbc15eef1d676b7a3cc983ade66c536bdabfd15f3136ef2cf5af094b4e01b4e49ff631af778fc77a6d7f58639d748bcac0387ece93e77767c49efce9a9c39))))))))))))))))
(br 199
(br 175
(br 191
(pk 4 10 0x5240c8740e1399b19317ce9f7dfe4ac3)
(br 103
(br 185
(pk 3 5 0x1dbbe1216c3)
(pk 7 15 0x675bd3d3203f9c6f7ef6ac779580e99a7c3ba673ca98087fd329b3ee9e4cfbab9cb5d35c841625bb76f4fe270b4c1f299d4efb7ce9fa86e7b434eba823569c82b8f9362249e135d399a16dded354b16bf21ca56399ab6c8c16920f62cfe8cdeb1bbe7fe5fa74dded9e6ec8d89fdde5d30f0129711dedfcd906036f66e0f81e18e69d3c83e6b4e82d961c1))
(br 91
(pk 7 17 0x27bdae526dbe5cb0240fe50b00b434e7fc0ce59f285bafbcd1d6f996673c6655dde8f818dcf6fa98c41dc3f25a4a1434f61f92d07f2ca64de714d977ded480a84f95390b25b20af43399a065d2dc6bff99ba73256584b2b2f7c6602072cfb9d)
(br 95
(pk 6 12 0x17dc46b57997b0299a2f9efdedfef4299a26caf3bddf2d01d3d48dc68b83ef6633d4a29e18348d3e64f94fffe7ca7f0d233ab725a69e472ce682a98170c05538203f9)
(br 89
(pk 6 13 0x5713dc92b35df7b52630e3960681e14ded3c96794d7de565d345f25a72e4b574f9914cb407c33e55f065390096e06be57f967b0c673586174dd3efbd819c40cd2b9ea9f9)
(br 77
(pk 7 14 0x4e482410af67780bc349759abe5f174361f9196ffb2be3371377cc1f5a4dc72f62dba18466afff85abf43997696579d0ea3151618ad6db0c62573df263039390c4582c0f3ca2cb5f18b8a6c5c1431372be7)
(br 97
(br 160
(pk 5 11 0x19d595c196e9ba2c0aedcf7bce6d3358c575ec58f1)
(pk 7 14 0xd709aa5b8c0a6655dc7840c9eff249fa9627096c4b330c9ef7a3e3f52b9e069d1498fe5badedcc2b9b9746e7f7ed0327f0375bfc48966b0b1d60c6c7a0393c68965a74b16e81815feab8146b377169ad2d718bfe3e05712397bffed8ccdcace29e6771dd0c9ebdf7d91320d34347203b2c0bb4c0d4d334301dfe32657c3))
(pk 6 12 0x595f1a52190325f299929b359d54e70498c3bd7cb6864a0d807d6d0cb294692e65edab97ca66af32579d))))))))
(br 196
(br 179
(pk 6 15 0x105ee8cc23c83f0536f7539856d770ea135cb936ea34dfca3e509ceaeef73dc75fc53f1aee26d77f206f78213225f89defd05)
(br 123
(pk 7 18 0x238b8ef426e4a67d3174732ca621bf476edc82653e104c04ddcef88c9f7597d492575b9b4c2490eaa6e03c268cb299b809a46d40c1c5b6f8d8e2eabfe82398e61876d6ef6c6ee2466818293842f983ea73347ef0b9d51c8e6e8519abfca68223037cd4e1d2774fd)
(br 191
(pk 6 14 0x9dfe6c5bfd0b053eb53fcba3003912d0b42ff7b4735f784e8e6a5aff9b1ad36062ef3069a918281d53d2965e7)
(br 177
(pk 7 14 0x43410baa2482d5686356bfcdd26b8109c8e534f2bae5961aa86044ef7e502cd6666fe4f4eb19340aa923bba46e984dae1dcde6ce2d3730e7ba61b935d44ed9ddde1cfe5f20faae5df3a4fe826b89673f95193bcb956527078e6a206fa9)
(br 197
(pk 6 20 0x1b73aa6cb7b288c45b54b10d28780e4604fee14214fc94a7609e777e87096c4b09a141fa0c4396fe98b7a13d6669be81b9853230342825c14fa0a4ae90309b5)
(br 127
(br 109
(pk 5 14 0x40f65817daa18fe134d908ee2e6a8dded30ef83c1402dd01cad6b93)
(pk 7 16 0x2da6cc24f977e887848e277594456b96e9b103f5c2a64da9c2b537907968808ae5b77ef789b03aadb936ef86fea31c5f66cf30fe689d1b99de13299744e6c46b934db5392229e1abf69ba638449996e66851fe53f21ddc9d161e7fb9375255f973e50267335b95fef958402311151718ba574ad))
(br 169
(pk 6 15 0x34d4cc154dec39b0be5299e6259ae6c44b34177412c64cc2f9664a69e6c439badf2bffc9a0a67c4351846684c18eaa20e906ee8c29fb6c430bddddf2cdfd)
(br 103
(pk 7 18 0x714229db8094f366c7e837df09860c427509a9c6eb751115bfef7806c41ea742c382011a1679a6c0c169b77fb6a7316f014d37c6a69d5049f18e9815f257ea2e3030990b70084deca6d46286fe9a0f4366c4d3de99cd18287c7ca75085)
(br 109
(pk 7 16 0x684069e8f9aadc98846810074f424ab49b46278bad7301b0c026b3fa61a6b538927309809685288866c299a8c03ad363f46e5a33ee1fa5a9e069b7492a105ef3e985de32616061d54da69ecb342eb5a8f603b2fe828ea8c9a53f496c1)
(br 97
(pk 7 15 0x21112bbe4682098235624ad829abe5c124d0d170553e109e53b79d4d0deb67f4c27b5d49560a5d71759ae6210154da66b9374b50d060b099965c53b969a9fbc6e2766c0ddf9607fef5d4eb75301b2cf29d6e42755b71d392725b9de7f9712e8ee84209ba4d6e03097fe7386cd078226b751b6cea29b53a60a318fd)
(pk 7 16 0x1ccd3a834aff41ccd7d02ef110981b7051fe34ff4746dc06e4075bab0369b8b19ecef3580969ef41f0d846697d008d6e3708adee4c043a46cbfac675818ddfe8c1adcd62ea6cbb9047e9ccd62ea2bee39f421cdd6fa32c8bddc9acc0bbe553699a0898ca7de6c7e8cc2b508875961553c1)))))))))))
(br 171
(br 159
(pk 1 1 0x1f)
(br 98
(pk 5 12 0x38d99d0d444dd55ee840747031ee5c0ecad8466b35466c9e6eb73)
(br 103
(pk 7 13 0x8df529607a643ca272984f960794c7cc38cf913a5fc4e2fa71d6a965f523355e1f7d3a4070512a8e7ed38682a307c4fa6c3a87dabfd7adce8039d3775e42349b357febbe80df43e67fadcc2b09f2a7324d403bea663e3ed0d1699731b83e8f9cc0f9fcd57828d9d07d7c9e51d03addc4e64e2ac3)
(br 87
(pk 6 15 0x345cff32e2cb298bc49ba35475b6439699267884ca8e5af217d32cd65759715b2986beb92d5d1f19fa22b85987a6db763f32dc7266ed5e39ac6b71cb73f2f7)
(br 182
(pk 6 11 0xe5d28e41ff396f77f81206e2092c996387f9297b89d2b12794d6311f73ef959d4e598cae23be8df2524eb3e5bac4ef71d)
(br 105
(pk 7 16 0x96aefa377b1df201f38d9471a157d2bf9cb2868e1d7d7b5bc2cfaa44f2a2329b4ab8f93f854271d0b9938a3bd877fc470fb194c1735593eac90f61e1a21e7ed4abe936e3abf92b98c51f2636aef67d0f8e858a4285bcaea3e4fb42c54e252153574723587c742e6415c03d36372df4ed0e8fad5f2d32f6a4cb637faf5b)
(pk 6 12 0xf2e1c05ef32798e2c978eb0ffc7929faa61edf2b0ffc34ba12724bffd323a165dd8616a7e5eeb663)))))))
(br 197
(br 182
(pk 7 22 0x2e4063a726a6bbe52443351aa32795724a17965a433ce692264faf4f698b8cf490996969a38511cbc63a66bd642673396927e728e06a96eb798d5c6f5e2e8c8e098ae42bf527ab4bb8fdb9f5f21fa04b7207670b5e4233af218ee9f7)
(br 210
(br 191
(pk 5 14 0x3389a3919aba435524f329059c80ed5d1d333a2f67474fbec32d)
(br 160
(pk 6 15 0x4eae7ea7aa599da9e6e1211abe90fd886efa7996d0cb352c56134f6bae12d9f2880e98bad255673de20d7d2a76aa4af2abc88e046abee4777131)
(br 144
(pk 4 6 0xe91bdef861a9693aaf2d9d)
(br 176
(pk 5 10 0x18af2de03f5ee531ead04b2dacd93093f994310dee8ca6d4774f)
(br 178
(pk 5 10 0x7b42b21faaf017260653ef750240da7392759f2ce4d4d86f7e94f)
(pk 7 16 0x555e0631165f5794c0fdc06fa475311d78900d4fc9adb8ee17dc971495e0206b22caf7d16953292d6dc5da73a2f4653cde0b9fb75dfc535253c05c4f32d4703cf8f352458d63576e47df45cdebc628c67c00ebb9379b9377ed2faa88bfd358c690171fd3245cd69ea4d923e3ea06fa525ac47df5b975eefda2599af0bef))))))
(pk 7 14 0x7492af085d6bde64fef3d80bcba4a2fae1429e2f10dab57467961afa982ea72dd35245ea48bbcdde464c87f6e0a4475a3af66e221837af05476469a860d964488646d4a610cb28c03bae253fa025e66c5a60a46bdf7579d)))
(br 191
(br 179
(pk 5 11 0x7fbddf51cfa7923036953d4dbdc156c2607)
(br 182
(pk 7 17 0x3daf2d477d5b0d4d4d8b90c7c6b3744e8eadc4b4ac3a920668293e43ae793d5503219e6bddcbe2e06427704d3c15ae2d24d4e2746577171dc85e63b14f1dc5df403ddd19463521eb)
(br 210
(pk 7 16 0x1fe2384e88ebc923ba51a6daebca77fa8fd3fc19fef72e5a0971c949f557491a362e7d2d1a7d2da3fe12af74bda9dfe273a3b99dc384ce12d1b3a3b8b4bd9cb8dc6f7b93b9736e37c4af612cf84c0c8cb5f4cf82a9c0989224d7befb11b5e5bd33a3bb5)
(pk 6 12 0x2364fd6a49c26ae97b46ef1e9fe26396a6ce97b3a72dc44a2ef310c5e5a8c07074c6277584c709f845f5e2e5ae246ef9b9d))))
(br 182
(br 179
(pk 6 16 0x29225ad8b606795f984f51ce5a7dd609e75e40eeef75e759995be58e2efa3dceb6ebc5c4ecfa321)
(br 123
(br 109
(pk 5 10 0xf727f74be6122f5f0bd33a4c28c610b74be79c5faf139fdd2617da7)
(br 93
(pk 5 10 0xeef946a5671a65e35329e959ee5f4ddbf)
(br 187
(pk 4 11 0x1a6b25f7c163beba5544e2f177dbf)
(br 91
(pk 7 15 0x61ca0f16fd71dcbc2f67be0a6b9b1cd62a1e6565fceb667dd03308d05e64f87037b45f6e42e4cea673c47d74f2b9646f5cc8c28ebe472f1b8ea7e725049b883d9c324fdf830836ce7da478fdfbfdf374fd)
(pk 7 12 0x1a0db64cfb407748a93c9c0ab3828bf4f5c7775d5037558db06eee2c97b68ab38dd3d5430875b53c559df2bed07b4d5474b7e18e5064cf3c6d553ba3e677ca4ad4ca5ba44e6ace0efcbaff3128959cce06f68ee308d67bf33afc95abebaeaa391)))))
(br 109
(br 187
(pk 4 8 0x9e250aff6969a782d5217d)
(br 103
(pk 6 15 0x1310d7c7f9b031322721b51db9c33e5739be374cce7b458ee3a4f301d194dce5a67bd60b9e0a21b526ee5b319ab3e0a8c2321b3fd)
(pk 7 13 0x69b3be5612b9ac03c2b01d75f8eee4cd63a1fd7f5812e4d7dba193d7901828ee43a604989db9a5a8e7825e59dba9d0b1d4d6ce3a01e094e99f356bb753d98d5ba626b2b82cc3d60309af9df2c4f0b27a392729e41e01fe59df3cbb9)))
(br 93
(br 95
(pk 6 11 0x59336aa82a59371559e99274da5715a7aaee8c66b081e63156ed50691e97aae99bf17b3e9d0c73b57ac7a77)
(br 135
(pk 5 7 0x1675c77112d19af1097a38e9d3238cb3e61eb)
(br 185
(pk 5 11 0x5c9ed22bf27b749f725622f45f7eac3cf69eeb93e34374ea8317a77)
(br 195
(pk 5 12 0x1a6a2cf11899ebafd3c3ed0abd02632b8c2038b47a68f6febdc8d3be8e0677)
(pk 7 14 0xd6023301c691697aab686b4d7442a71266b86c5e1759ff55031784e6c6fd715676fc3f6a72aa07124b67814ac5cf4268e5d3b8248931abf5e9e46faced4312e445e968d36b12d1c05725a2f3a76dba76c620387ae53c7735b693dd6f8fe224ead3cc56eb473adb463a6cefb9f)))))
(br 103
(br 192
(pk 5 12 0x14fe35d31f4f01c218d6fd3eee165ddffd60885bed97fe7c77)
(br 173
(pk 4 5 0x47c15d64eab0aefa5)
(pk 7 19 0x35726b2010045494f475fa8d7878b6f68f28e5d2dc05f692beb80d7c0464b75aefc2bb5c2c944deb89bcc23edc96fd3e70e1270e56f6b740dd4bf3111913a6cd4f36e2b35023ccc7ac16063a585ba474be06074fd70b63a9f7e7dcf84e75efd3fe63be7085c4025e6f35d3c86692edf375726884ee06cf85dbebbb3e31ebd3009d4b3a623e755eb6cfb385)))
(br 97
(pk 7 17 0x51b9d42b2bbaffd7a6d1b21138bde6029a648b2ae3e7188ff4f08b5ab1d6bdfe9edd8789f7f8bbcc63ba0ae3df10d9775c2cd758fdbf788eb5e2e42fa277106279a4f091bba5f1a27e207a605a7bfdf5c9c394f311012bc5c0df4faed84c2d5c394f30eefa45b9f2b3aee276a139bc7fd9138deebcfa3)
(br 105
(pk 7 17 0xcee4ac4e23dc89cff6bdd0d613d9844e8e8c666b37125f67f893209d7a6c2a756ee26637330ccd404281af8d6d5b08972277b59261e75330299979d57e391a43426b21d176323a7f5c632d3a9dcd43dfebe3080e2aa7232be34773fcae7122da1aafcc8d1133074abb249fb931b3ee9eb04813b309072b795db4f7726311bf)
(pk 6 12 0xfda0738cf15e3ae53744eea054b18edaf6373b9ec8ed31b40df67fac1ab7813711049aafb899221e5d13cfbf))))))))
(br 210
(br 179
(br 98
(pk 0 0 0x0)
(br 186
(pk 0 0 0x0)
(br 192
(pk 6 12 0x6f26c6f3f80e8f3a29e6d437f8b9e66a60f18f6dbb7423bdc1b3fc7e360bc8426dc6ff211a72e5afd)
(pk 7 18 0x6aa75f8f53eed89247f23d5cabf08be5f2617b293dc76e42b352b963949f1577991026441833222bc776cf33509897f88f9926a37b35101b3f85975444c5d159984c4b3092bfa7f2ca26b0911791d9d184718964f8ead7973a143527cd882c7cff7b92e3600d1ea58973af27bbabcf2612f09fd))))
(br 98
(pk 7 15 0xf70a5646d6929b8140cff748b8c40d18bea24fcb64265d67109ea3acb386f597bb3f1be618aef84969188187a157ec9759f4c38d970a1098139b596753b4ef97d64b9ae0fbc42b261df2f987bca60574bda30988427c9b5)
(br 105
(br 183
(br 178
(pk 5 13 0x1fa8184a1252df29d4498b9aa70f9a89aadc9fd10df)
(br 176
(pk 5 11 0x17ea2225bdefb6f3f47d5bdec0d0cdb851b232d)
(pk 7 17 0x464ba06762ef28973a9beb8b7fc3b5c9a8a32e1d5b885cff664657d1f4a9fdf36e7553f7805ff368d9fe8fe85a7f9695c5b445cf9377fc7fbd365bdff4e8d9f4b45dc9a3109991e9885348c98f9ba7c77a9da7449fbfd21aea1bc808bfd03515f0b42d3cf8be8eac9f332d21b2fc4b114e4078863dd15ffccde1)))
(br 173
(pk 7 13 0x9093e00fb2d3fba51d188cb567846de24701165ed15c3becf65e4a2f3ab5336d1c51decfee92bf97cf5cf980a381b233078b3bcba8e7d5e570bba43af7e688cc05d2a2f628c73ed2dfd257a7288d35057d46c4a15c260b36bc7f467d21d5)
(br 178
(pk 7 15 0x120a84ebaef94cf4c4b35d645eb2bf4db4ea968a710f42b32a217cc21e454eb3962e854a289d40c2475513db96bcb28c144c1ba8af13be09764857f3e1a42ef37012d17ba51fd)
(br 176
(pk 6 11 0x4db5b897df68a362f359930d612f2bc6be943550935a328aadf6e1abea2020a5a2f6b5d3ea8aa5a92f94b4d60abf9f)
(br 200
(pk 5 11 0x5c47ef0569b687aa5d39f29fcb5ec94961735a314ee4c5fe85969e62d15d1a8afa1)
(br 90
(pk 4 8 0x1267a6e17d551703)
(pk 7 17 0x4cd6f1b80cd96be509a63e991c5cf323aabe55dc5db81aa5ab0e8c6bc73ed71a7c2f5c84a3859ac5dbd24d0d6671d490237f193abda9e6911d495fd906de1d7fae842e5e9f6e1b440abf7b9b4a3eb4d364aa334859a71bf5361b0ff4af57a4f62e29e38196a1050c69422fdef942564a71727cb5181b7e111d575c94462ef6f2f9f0875366f)))))))
(br 112
(br 97
(br 187
(pk 5 11 0x6b94d558783223ffe91d7ab0b5f00ec94dffba23af0b29a789)
(pk 7 15 0x15572f95868e35d3ee122c1e5d7fa799f61b849f0851d7ff8684dfe9f1b7b171221709a8acba9e2635169b23e9f7d4c3fd7c84ed47560616a65fde033e51727dfe5eacb224b6cd8755724d7fa84fd961979b0fdb3e848193e36bf76f0782fb943aadfe17de8cb27997a88e9b22eff46cf8ff47f4ba2cbfd3d7d5f08186be94dc2ff2befdd))
(br 187
(pk 6 12 0xfffa670c3afc4dde46ff5e0c6a82d3fdc94c3cbfbec9ee537f971f44caae35f94f39b5ec53efbe0975d3dfdabfb98e6e84acb38c2bee5)
(br 195
(pk 6 13 0x24c2abf3538efe73ca6d3f97c5ffb94cdd2fbf9cfea4099eef9926a3af47fb546cbf17df6692d52f7133840d3ec27b7ba5)
(br 185
(pk 6 9 0x2fd3652bc594224dec18bcb5ac349b5e0d99f73d2d648bccc0c10f189eaf42f6cfb517)
(br 194
(pk 5 11 0x374d7dce675317158bbea31f50b74b48c2bfa9b2d0385d9dda4a61303ef)
(pk 7 16 0x2e8bffa7f031d0f2d2ff56ce168e2fded55ee53f51b032d47ef170dd37bcb4bc0d1b0b2adeea4b4bdfe5d3e3e94d9c04d4d8eb9f57c126ac8587ad226037da4a3e7d17258269effe92f8a65a269f013017daa1652c1e4f5fab7bdf0317ef9b1786bdb3ee9676b3fcb9ea3a3))))))
(br 97
(pk 7 16 0x23999eb2c86057339a55949d59635e7f943377a3e68ebf57d4c56cb0d66522c67751984dec199a48812e4889f5bacc3aad74ef7d099742d1c0c14577f3e05af5f092ea798868bd9d1b7b7f932cb72615ffdad5a7996e4b934f037d7506b35fbda90498b5)
(br 109
(pk 6 9 0x173defd3c1772a8614ee55f8537b4c7dff33bdf2ba4d77cac2fa0b97b0dfa738c03cc0f2f71bbefd96b9738257e5676fb)
(br 159
(pk 4 7 0x61e61e05c98c3adb325c9)
(br 155
(pk 2 3 0x17e3101)
(br 118
(pk 4 9 0x17c5f1875f9aaf7d2e8bfdd5)
(br 158
(pk 5 14 0x17e03bdb11af33113b7dcf596e97b5caaccb5575)
(br 160
(pk 5 10 0xba390bfcbca62e97a7b2471e760f022c8bfdcabab01aa76c4b213fdf2b3cdbd)
(br 162
(pk 6 14 0x368cb759902ace344ca574b38d2b7b75c8ee92565f27dc1aefd7725e99deecc7f9e5f73d2b8b22e9b033530a3bd9299abbf)
(pk 7 13 0xaa0bf30c3aaaff39e8bff72e19255fdcf48bd9c2537fafd98994f74fb80ae53d2519d5dfbd99b51e9ee5dde16f6174d829e8149572afc08911d58990b9f354638c57f77b3d227b01dd02e7a61da6f952b38db1d72e581d9)))))))))))))
(br 105
(br 179
(pk 6 14 0xffae86cc34eb2111869cec41319177619beb0e32279b72fa8deeb7f9aa6d18229b5f5234f80645834be53f85f535cb2322bd1c29e47f4f886d193fc6bbfd)
(br 188
(br 183
(pk 1 1 0x5f)
(br 186
(pk 6 12 0x42161084bb48aba536272391dfcde252b2133d07843624d9959a022ebacf82fa189c1b7b7491b5)
(pk 7 16 0x6e2e3780e43961b03901ea598c0db2997fc362f7f9fcff126b4e5f7886e211dc6f6a18b06c43238b9a8864406c4981c8cbbc6f67dfd18113f971a8ec4fe0d9691246bd1de62724e42561cf62271286c86cf32bff6102e948d195e6acfc6cb3c210c00f0e9453af77913371b2252317ff059b)))
(br 183
(pk 6 15 0xf94f3dfed7d36275386e66b780eb9d8a129c25d15fa3fa215f7ca2313fd6a8db4c5c9f6affeb4f3e5f11332d35e1)
(br 173
(pk 7 15 0x5864f2f609fe53f8860657decad85b95c1bba21894ad844c8d6b67d1d11d28e575a2f2d093776c8e6b092d3fba446c25702009d41905591a1d165af227221bcb7470174a9cb4af7229d36a2462c2fe97b7f0d092e97f05193236110ea8e14d95ac877df109cea122ea2e25a77)
(br 194
(pk 5 8 0x27d174661090b4b5c1b33b27d237cc2c9c9b1385aa59abe5a7)
(br 200
(pk 5 11 0x7d590108b4c044e5a8dee84b89f5f2a8a305ec85)
(br 209
(pk 5 8 0x2e5392dfa9b17d48da817ae7f230bfea6cd688ee2bd5)
(pk 7 15 0x2c64c6fd3230d61202f6ddd3d7165192d72714f9962f54b6ba7c14f3a48129ca445a596bf2fd08db93182e4fd91a8da9e92274a13ec28e196ccdd3e1b80d93628c851b2587fef7146c4e4f9edc7e5d7fa17808ee0a25bbdc45e4e948e6c2712cbe42f997c848a9df2a57d2e42d7c85f54e21952faf7bd91b5))))))))
(br 179
(pk 5 12 0xf5fe7f6fb8a7d714b0bdd09d68ca6cd889c0751463d4faf09df2a6d777ffd59)
(br 187
(pk 6 15 0xdd095f8bee3eb21277cae921b525f536c20b069b95784eff17fd4605805b57f72278e0a7f509a91ec919673fde7b973bc84d4fa8dbaff0c35fbb6474f5bfc4f9)
(br 195
(pk 6 13 0x515e7f0b236ff12d44d67cff13a79697b8f5eec2462f9a66a7de9b03abf5652160212f76196f09ecc24a25a7c4abef6ef0480a37bb5)
(br 97
(pk 6 15 0x3ac2e535f9b374e312562e4f1ad6d9264f9794c5cd70bfd9f087fd463adfebdae9b5f0d8f5a8b5f745de60b2304f3fae7adaecfd9708b172b51ddef)
(br 184
(pk 5 9 0x3a5fc5e5a48442a6e159ef3d8baca37360b2f7d7b8b90a3)
(pk 7 17 0x184a47627fbd17e2ab94a5d2ffd6bcb4d5c253049da41aec4ffd629b3eeb6af3169048889eee8c8d4c270eb2f5eefcd91c7ad937fb8dd28ebdf45dfe909b1561731d7ba4c2fa27f71796b5460f6367adc204b35d9eb525c2b4be8f64b217ccb51cfea6139d6bdf5ee4221e16115b8536fa026a7d35f747de0e95f7227f77f97))))))))))))))
(br 195
(br 183
(br 105
(pk 7 17 0xb87abb237ccb6ff666bf41697fda76fb1bcd2d35c3b7d9a3b951bc4e3b233509d3a9318a718747fa36e43fd99a83b6ffa086ed1bc6e8f726f90f2f9d0db2663360e026a76a258b8d6eb7df)
(br 175
(pk 6 13 0x5fb39944a85dba55d8a7a2b3a9e94dcd0d9fc8ad772979671d0af39751f0b77e584b5fb3df2d)
(pk 7 17 0x159b14368cb606ef2d3b196cef42de4ccba687535de765c3a9a142ece769f7dee1ebdc76f715df15db6c3c26fd49e51e53b51b64a9ea9177b8e98c565d00f4f0ef96e3b03051a1d426ac099e6aef9d9742c126d93359f7ae7074ac1638acea31333b2967232168e7a131acf59c2d1dea7d47c2ddedcd0f559adff372338962f7c144e678e77)))
(br 201
(br 187
(pk 4 10 0x238765e2f07caea44e8ef53d8663)
(br 105
(pk 7 18 0x1499f3a18deff0de8f150b8a52a24bece666251bd78289cb42d036456d7b1507c52b93776cbef8b2860c3dc9b44ff42c6fe31189c2cccd4187ff7d2283f1f0aef93e457d049517d5e26b623250dc548af6d4cdeb2a63)
(br 182
(pk 6 13 0x375f87414cc8a520f8de3dc7b2cff053fe3ee4a46f165f9e7f96a3948ee7bd357291763)
(br 196
(pk 6 17 0x1dbd7696c3ff6aef7466a3dab4cc6c5262b300655ed459c511522b394aa584dc64a2cfab53cc6688f77cc9284d9d861bee5c27470a172d6704d9d592a7df)
(br 112
(pk 7 15 0x4628a3359f02c499a27ef03172791b52d2f07c5a633d4f2541f7bb51307fb0e3d79feb94c82d1bf7319a7ba94f46be0d5e9ebe9f0963c1f290f48c77e82dec8a660f9eb2a7b845fbcb93189dee7a478be68e9efd02cd058bf7d25dc7c0b6bbb12b570a798c672f07daa7b86f869a81979d87abdc2ac944c7acebe9e06769f5b)
(pk 6 16 0x2f7cb45e0fb3e35cd3d6a068ef761be869ddf196f7fc6bb2d79e875ee261a137fc786a65eec32f65e704b4fbe068e775b))))))
(br 187
(br 155
(pk 3 4 0xf2133cb3df05)
(br 196
(pk 5 15 0x2f9fec0f7ccade59645175f251da97a479e3b4f398b05)
(br 182
(pk 5 13 0x5d97fbd92afe327613114260afa4b1368a82f6d6099aa0e7cf3)
(pk 7 14 0x2359415dc2313414517decf781ea2daf22cc64f1aa78998c3dfa6a069e2e8c4f27dfa90aa751c5fcac798d14ff0dc58f7bf45c8f7c257d77de9f1f13df4bc2cafe5b812c281bbdb26235bb23b2513a742cdc9e8e62807f967be175f7f89c4cee3bc8ae307ccc26f2cebcce3ccce8a8fab5bef8bf6702407a599e5bcad9bbdb9))))
(br 197
(br 123
(pk 4 9 0x8a12d901cec771d8b80e4bc673238bb9)
(br 91
(pk 7 15 0x12a8fbdb8c04ec2d78b8e3b2d5cefe88a76a1b3b5119d859ea3273074f5f40d159d074f92a4a969cdf40d07562e525292a16736ab7898fa8df3193352d279b84331a9985b7763b9ea3c7d0703ef239c6b6838f59cf341f7499cb0869c91f7b3d955251dc6942f6f02d8acb673739a65adf)
(br 182
(pk 6 12 0x11ca969b351216be023d5f11d4b4da784e3247413b055a47ccb559992a097da98d653dac47352d5e2ef3)
(br 105
(pk 7 14 0x6a01dd9328f04b2bf4a965a92a439689a2a0ef62396858aafe3c2e7b19f95eb217befa8ec520e0ba1a390735462d13058d42e728f7d6c5f22ff680e6a17dbc1cdc5796604d18928ca726a41d9a29fe643383bd9fc2d8a41de483bcb71665042c52f2795e41d9a280f960b8e57)
(pk 7 12 0x5f232fb52f9bcc6130f44b478924666efb22fde98c4d1403f2bf143f3de79172b4fbe5b0723a7b392bd948f68e82a4d145fbd152fc1d3c7441c61c04a1a55ee3cb6653cae22b3a8609bbe0e0e85b381a0c74f19d1d58adc3ba777fcb7)))))
(br 175
(br 160
(pk 6 11 0x1d8526faeff52558a4dc8b3c50cde78ae92ce50d9c5f2dffe434eee432e6d5a54edfe9fc90a1b07eb8adf3a4bffc8bbb69f6f)
(br 137
(pk 6 14 0xff2bf90b13309d258a0985654ef4e93a13a4df80b7799ffaa5a54f4a51b39d81dc826ff1d)
(br 89
(pk 7 14 0x3d295dcd61b1478def53352c7a58aee236ea26ba4a740c3bccadcee79e8198ae3e4943cee54126c92b4e949fd99a71398ef37239ee249936d6bb856dcf4620e9e98b43f2794eca8ec59d9)
(br 159
(pk 4 7 0x176e28a91f456ae1169352b9)
(pk 7 14 0x3d0acbaef1ebbadcf7c83724f396cf3fe1ccf40fc8ba76a580cd633b73df29da4eb88c573f9cd52c8a3d00e65ff525c4cfcc7c6b3d45c0c1ba33de117053b7103f3c90efc9e45dfe6f4e88f5b783cedb976885cce549950c5cf42e07966b09ea4a33b3335ab8185f55666ab85c649b9ddabf6c7a660333174deb91477eff22339809fcccd777a09ddabced9)))))
(br 182
(br 127
(br 93
(pk 5 10 0x773ed7fb64dab856537de4da673c02666a5e2efbf30ee5f3d4d408e85d3c6a5)
(pk 7 17 0x26d91455edabb38dc24c918998eedd10f114d5ec56fc10fbf094a23dc4d1ddfeb7978d43cde78ae3b8abebdb382ee05f684a3cd1f69a9157c149f9f7e1dd7ef69474f6dd2b228157e7b9347b3a9137d56f7d290e98a23324ea2a0eee88f075156cc97df98efe4ceb7bfcb26e751ddfe628ebc96b57b9))
(br 91
(pk 5 12 0x5f8ee1516d3676ff01cce4aff3241c96eb8d59676770527c5b57)
(br 97
(pk 7 15 0x66a699adc6f82bb2c5af7d001e077b51a452c8a0ce1b4e57d64778e2c83c14a28d9e9b07276faf65e19cf8f378ed1da49478df9c9e13350d76fa1d97b718b577d8f438248dba82b209233b0dfbadc1ab23bb57418e62f13574fff1d)
(pk 7 13 0x12dcbf1282ded93ae333bb579d1abcca79e60931c8f7e4af6685ef77c4917dd0596a78b82bd63c126398a46dbca7697e378a83bd26b4b0776ae9edc063c747f124bc5a162b8933a8fcb0eece1c4ce39a6a131ddab9da1c57630beb8a7698efc9e12165f1079dcfedd74a02b5d3a6f7cdab98e7283a3531eb8eefb9c6ae20f14b317da9))))
(br 91
(br 179
(pk 5 11 0xbd18bb8d64d60386591f7eb67a8c3a5797d7fbd7b)
(br 98
(pk 4 7 0xf42d9114d59ef97c5cb4f56f1303)
(br 196
(pk 6 15 0x5eee30ee54d1bad15b4c0458299b388e01c09a00e2e0a3d9a0bc9f9b03ffcffef67c9465809a5a45236a4712f3996f2ce2e26f4ef188b85cedeb3df)
(br 80
(pk 7 16 0xb9ac5e46522ef669effe0d477b7fb58c4cfc8adee2e7a3101be5f17a32d22b516bb0c9f7292f33e6ae14d8b473d65e71e9ab3819d87a16a4dee2a6d3dd1f7e522d76dd34256ae16e8b5ddf0e16ead9693bbe079f0ec7d5bb327f8ef9119db5b0971f033b4fb7)
(br 89
(pk 6 11 0x12962dfdde53a265ba74a43447155ef746901de654155a0b64534083567e968ede3d6f315e5e839)
(br 127
(pk 5 10 0x67793332c0528fa8f0af4b0ebcf188cbc951b71bda3c67e63e677185b15fa58eb7)
(pk 7 15 0x3c969e52af73abe3da3646c74b4d67d6c9d7b49d23464b5e7e8193a0abdd1cae4a024e80bcf18d3359f0992a382896467b50c94dccc4b230195718b2dd70542ff60a2c49d3ab4d9668befbda2cb4ff3d999a828b2d0b587ab0d66033a2f1197bc93e2cb5b95c039ed46df5efc60d23f60392807791d2d771f)))))))
(br 196
(br 160
(pk 6 12 0x70b5259ddb8a3b4cd31705cd13b3ee85ceb96e2acef3d673bcb9e69b0d3d2be3ae171dd3abf374a69cf)
(br 178
(pk 6 13 0x1f4b4c62d7ace7d1ab90f0d92a439eae80fb10e0b9c4e5aec7fb577790e6c507e8296a33c96b0d9cc64a98e7477cb0b83)
(br 127
(pk 7 18 0x3b32a3974acfa76cdf55b6752b11de68686cfe755b341e758f23d99a3a9296970d6ae762e9f11fef782b38048cccea47b2d5b920169be9d999d40ec7315ede55804763ae83cce1b2b8f342b3428ac0a56696898f207526a180545e543143cae780a69697151dc15a33cb1ebf012d949d84cce6702566b7)
(br 142
(pk 6 15 0x83cff7531a32d3382814f3dd037b82a6367cb1ba751815432eb2c0cc6cef78f3443969ee8a6d43677b99bb6984380e9d50cd67dabb3a6c953e1eccffcc7f7bc3f97414d13)
(pk 7 17 0x1de8e011d04e038559914fff6f70ea0258bc98d28202ac4edc75188ffb01ccc95125df04c6457f11c9f43a09fe360aa860227473f83a27564a38f913949f6911b89afc89c47b73599548e9a60647b8b753a24b694bffb0caf77d4a90e633b549e31f4ae8daa5a92d3bf3fdd8e32ba5449a1b3347f9a9e4fbbc289ea966e70a7ead)))))
(br 98
(pk 6 11 0x30c7ad59c2841455f9bad03ef07a2e6ad9331a2d9131e81b8c2c9c456777c7114fe6a4f6996cd5e8b6765c7a2ef735ed8edb8d4131ae5bdd1d6f3df)
(br 105
(br 139
(pk 4 8 0xbc5fc53eba5b57473f90ecb1d)
(br 210
(pk 7 15 0x1aa2b570951874c95d3951e62a2a9092ff293cdf0a483d2aed9157834ecd59f20f8d99f4abda3160fb2abb95fc807bc525515fc2297a651dabca98a22bdc78954552317ca1ce35fbdbe67f145fe5c6e4551473755af7b317c8e9c5fdaf622bfb4ed48d4ed65ffe421d1c9f5e46f6797744de6ae8f3b4f99152a76a72bda1ca49da1184d436bb575e7f951bd4a5)
(br 224
(br 211
(pk 5 12 0xcad3177b7917af93875fe5a763b52055f2522bd8bd1b5)
(pk 7 15 0x10ebcec157df46a50cd3b6d13823345874b4fef62a38c6be8785dec54ae15dabd0c87f20b9ec5cae756d0ebc96ff97cbdfe6ae475ff343115694bb4bf14665e5abafdec740b6aeedc396c78259ff1b658b2b91c17e4a5fc925f8072a0dbffef41524d5c8765294d81d4627fa1e68ddecb7b6a2095b2d7a7c4a2d25464f82bb129adf95))
(pk 6 11 0x981bdb689dc59621c2e3c4cbc57b369291e0f0d13a085bddb744339550c2e296ca8de1d3300f3154df82627353341105ee892441e26655191257cd5073e57))))
(br 97
(pk 7 14 0x13216bf3fa7a6c7b9500f5f9b46aeb3322c357e797e6d6c087a31612be9e8208f92d5c5bb177d8f93c4ef67fff174bd7cfe4a99afcf00e27ff2b8560d2162f24ae29debf3c57fe4f0a8f285557325da08d16930acc8769dccbe64ac14f5d1d)
(br 224
(br 160
(pk 5 8 0xd2f35307f782cba47b51d5280ef71e93bb)
(pk 7 16 0x2747292ff17dd2daf7b3dd1e04369498c496deda8178f415f977d8f6958f174af7761ad5dfe522b049a370e531c7adbfa13f091e5209ffdc6d5d780b284e126d2f252e13849fd763b17d12d6a8cbf3589c17fab48c1e1a657d51dd2c63dfab0f76c3a017b9aefd191e7a2f957b89ddf78d5e3948d5d7bea0a7a311a7ada6c70e649a83de7b7d769f))
(br 210
(pk 7 16 0x14a3dba2ebccefaecfad4ac35f67f6735bdc08dd2ebb1a95b26361712b3bb3d1eab3381e10d4d5d2af3b5ddecf7ce267f9e64dbfc6b85599cba8f7b809db54f47be0f55a39b53ef8be7c6aecebc9f6426761a2ece6735a97ba78e9e93efa7c526323dee5ab24a5e5cf6ff4f7bb398da9ea3)
(pk 7 12 0x1c3de77b3efb497ba7843b3e4a7d67f1a5c3deb488715d04c671a3282637f4f0652401e4a64b8779a391d053e17caa79e8998c48f76afa8ebe2d3d5113218165a8f95318532a63e34f14978b9f5a89cde11f93f4bdc69ef4524d63d3df68a3))))))))))))))
(br 179
(br 201
(br 158
(pk 5 9 0x4e47ef71fcaca7d716a6c4d1c6af55b232337a84cb6e16bf18dc8e7f7aa3)
(br 196
(pk 3 5 0x119254f5af7)
(br 176
(pk 5 12 0x5212d5ae1fb5e743fb929f2c12719253d5cb8cd55af14f7276153c77)
(br 105
(pk 6 13 0xf60fa9c1c9fc7e630f305759ff1af043c84954e75eb86e14b7f1fa86ad78752b5e760fa9c285abc0c7ed56ce614fd6635246bb5893352334eb635735f9616d78bcfd7227ff)
(pk 7 16 0x132a7b68e3f1ec6c495e7602c3ac3c254bfc529c89242a78f1331e9f29e3af8fbdc7fb680e1d4f470b2f730dae353ad8b884bce6ff7b8f7b8fc420fa91e8ea3a7dc8848c940a7eeb3b94e2e7327)))))
(br 196
(pk 7 22 0x3413d422e4ab5ee234123c891d7741138e8222b87481eecfe477f9fc8d6d77f27907a8db741298f3aa9c023d295b6f7518f539d51bb1393e232d4170a87ffba7326c26ff65238865b722d8b68d4e277f905db1d90fe456cb0322b7a10cb53bb227f2da32bb843c60fd0c43aef36277fb33984e438884dfecb3bf407e54b4948713b50b7b)
(br 158
(pk 7 19 0x196389d1aee4f8049c7a32aedb1d6c174713a37301f3fad136da0f912eee33f888e90e23e58c750c0776ccc2967335089fce6ca274638c7d3f3a2d83ea8f51719d2b81463cad7a0b5db9da327c2350f8d774e9ce649d51cb0518edc9d01e09da3dd221bad903ced83cba4fb883b15b5b68f7474f7c9c65a11f1aee32d0d1e748e6a46b6733db938cf2073b13)
(br 105
(br 93
(br 171
(pk 4 12 0xfb8d432bbc50e98cb40c98c892af47)
(pk 7 16 0xb91a83420499a9d288efe232bbc53521db4c6655c9725629caeb9663c56d3595d15b5e14eb683f6c428db35676430f7510eb93507d9a8af16944d4195e01d98bd8c5e060fa3dcad911c6520ca8ae4acca438219a59a89591a9335220ae43b35114f34a8646a4c8964eaa4c87566ab95b5e83f900f8de02bc8507d713e563783f195bc37a33b3573))
(br 95
(pk 6 15 0x4e6b16ae5cc7e2643e7f473b2fd184e947f41dd119d856649acd48dbadd456c466321cd5cfb61207cd6e33f85a5afdfd8c88fe9ca3bffcaf)
(br 97
(pk 6 13 0x2723c1938dd68c93e46d1912b149a308a083e95773201ffc064ca4f9dc77fa1c16e9ced4d2457233412b35a8807ae44665ffbabd07)
(br 99
(pk 5 11 0x132bd05645b53b69cc6e67077f8238e5782c705ecd1c8a0ef77227)
(br 91
(pk 6 11 0xbc8cbbc7ce611826b6735e1f1c671fb5e06a707d1c255dc01d687ce3f68ea75f1f399103ef707)
(br 87
(pk 7 16 0x1941f2b3188775eb86d4cb7464a9b41fa72369ca86954578bdd8145ada636a825392bd895aea76db233211b9d4b14c80720f183ebba86c61e7c39d424ec77ba3b67f6ea19aa36d5f1f05adcd62317720f53b735b691cb1af413b21238573)
(pk 7 15 0x59473b21d4e3d9281b68e640f47332bc8e271f958500bb948783fdb6e974b1109778fac938b4242c04ea087665a022da3ed8fa8fe5b449578b6b784836d0ccd56a0ef14090b6fbf0c83f8feb67352bc0c16d54e8e2706e8491bfaf660653b51689deededa57)))))))
(br 97
(pk 7 19 0x7c070a0bf4676443a5d2b02c81ec1e568e65febb81f5dc8f06519106dbf52d2c8890e9749f093571ca1ffadaf4f6e59021d99af5ad828464f95c77fb75dd78bb99fe1d1135958462d1e567ea51769105b39c72332ff1588a08eb71f6bfca1e5a7d93bdd14e0fad9cd77279c79766e507)
(br 99
(pk 7 19 0xf5328252f68e0ca7f3aa3f14245a7a650b71bed27c5e5c0938ebb9aa64c950d78bafdeca4f56db8b51c213ed6d3d6e473b3b94b98118ea4bfd32758878e2eb613bd96d77735e2089da69f0dc63e2f5d9dd00a7b6528bc1c266ca381bd8b499477b29b957ad9cc7a5d0720e7a2ef6a7bfb9)
(br 153
(pk 4 9 0x4604915fb69cc74a7b95e27)
(br 137
(pk 4 6 0x211391978e66e0616dab9)
(pk 7 15 0x15d3d3225025eea4ced78954e3f3d5b6e03ef703892e68398789c2c5d6d8f74ab613b98594a730616776d521dc59217a064f212983bdd29ccbf2c30f7b90a085a5cb1f9b9121b065ee03ebcf156a79c65e0fa780da7a95b41c2db25e2e83bd4b72076911bd7b75f81b5ca080e2717ae4dc944ef43b232d9cd72cb5e83a912ad1d)))))))))
(br 175
(br 191
(br 99
(pk 6 15 0x6e68288ddb05331d82bb48ba7cc98cf4a738577c144f3140e698c96fc092e9d819abeff1184cecba06cf90f7f93fd7c764607259d)
(pk 7 18 0xc33db0c1a4c98589ef14d2a875e42db8281c0dc5d0f3298a1909553273a7a073f252732a16ec01836245072e66f71f5b84d3ac07bf544db78a6afe58e3aa7b3caaef385b01129b8b9ef39ebbbe46060b364e41f4a9ee693d9e43aadba02dc0c9caeb3e229941f3260a76371a060a3f0ba192e7a374dbf2071ba1ef))
(br 91
(br 97
(pk 7 21 0x13a4d349badb745beaac53126777ae81a7dfe0bb20f8ff3fdb9e9d5593276ff18aedf15bfddeb20f86df0d667a31cb01824ba069f75bfd641f5f9d17c8d3206d9cde0fa2977c317c259db82998493b0929ece646183ecf2c62ff8f)
(br 105
(pk 7 15 0x38ccc52656dc248f661bdfe4ae379a2bd9a7cdecb5d81453065ed1e69ec145c4efc4d81928fdd9ac3e007472ccb819b84606eb453b299af68434340db8086e039b7e0b4796ab23d98464ab51e1fb21a1dee94dbbb601066de2512eeb5cbdf)
(br 93
(pk 5 12 0x5de11bc8a2e8f340c1f23c626b55b2be359986f3b3586011870365b7d320f8ba5)
(pk 7 17 0x7b094dc0c7eb795f8b7f54b2f14693ccc7e36fdecb235ec183e27b734dbaac2ef9361af874d9d6ab0f3a90be3558c6a86f52a60b4db32455cc5c987ae7253247e066406f1a5f59a9e0a76dbb7c94b6647a4a192bb96204cc96c801d9cede962496b73ec4045d2a6f3bcb4ed54ceee2d4a680621e636f861d95a79b81be31bf298f))))
(br 93
(br 97
(pk 7 15 0x1c68f2baaa17f8de06283c0b7146566f4d23a99b8bb7798799a7949d557055d63796275519d06fa29d2b47934ac4a549a7ee866ce573251eaa4f732374574d1c26816a4a3411bc4a4ea331a7fbb76d941e52d63130f099083b22df365884ceb399a4f0eefda712588f4fdd29f2689d4766239b07acb3b5df)
(br 103
(pk 7 17 0xd6257ddb411c69a6ca0af8d30e210ab9aedaf9ea7e72287f329a01e526b2b1c793db4f478c6cdf861c7a9574294bf3a5bd64b2794cab7812b291899d3a9a4949db22425be0631edb9945865fce3199)
(br 99
(pk 5 8 0x3182a4f21b6f4c68a311ba5a3318dfbd4ca51e914a4b2dd41cf85cdebe33319eaee7)
(br 155
(pk 2 3 0xd035f)
(br 95
(pk 5 11 0x34959dfefe537a992d148b98c4af7b64f0a964d6d9689)
(pk 7 16 0x108e20284262585ccce9e83fd269a46f7a149d5998e743874fce76ef2d29bd4edf97e324c73a151231ae9a3f8de0f818f592589ac5c353c5cf14d63133537e319cc5ccdfe3187e76c94903198ab9922ef4533b64467994a653a5d1bc06ecd4a279de588c4c91dd9c9610812ae311df92f47a21174acfdb0043bf24f2bd3a8bac9df))))))
(br 95
(br 183
(pk 7 16 0x5f1a7504fdb93522e417b1a5f1b9cdde226d5adee29e7a1b9d457427c86b0c2e81092b713b70e5213f62e4f04aae0ac346c358757cdf8ec5cfc1ffd909a2e15beb1cbe6379aa1f99d14ad)
(br 99
(pk 5 8 0x997f8acedbadcbe0bdb093d0dd8732779082acb3bd2dbf)
(br 97
(pk 6 10 0xb2d74f0d5f1d82eeb8961cc32097679f51c5baaca1a56746284c5cea253c71994f5d054f846d37fff)
(br 105
(pk 6 14 0x6996a09286f0e0d25aaa55185c6e6a0eeb88b5d9edc392a8cec023775c6c828826ba22bac91f6c11d26dd1bdc4edfe682b285d3b7f9ab79689)
(pk 7 14 0x2fa6da6ce2efe4aa1fb19ce24afe9e1db73aa8b89b320b549e0a2724a9f7c14c605c9a92ee3783e2e295f177f413f0adc3b892828682869aa7a149a23732169a6c01c959ce387d54ad97f17bf2d)))))
(br 99
(br 90
(pk 5 11 0x17dfe82061db751349f9c79afb4c0c667b5df91b89828096f6731)
(br 105
(pk 6 12 0x192030cfb6dd2c6ccc98c6e68fffe0b17b5bd51ba76dc5ef81adc5cccc541a1a7206957ff9)
(br 97
(pk 7 15 0x1d42bbcff06d8b9b82b676eaaa26cdb726049bfecb7063fcd0f3670587e4afeabfcd6e2e1af4623a8c44c49365203346e95472cf856cbb289bdf11b173733314d06b7b2ff67c143717a2ffbe31dd)
(pk 7 12 0x23416ebe37053321b61f99058b41e2e6cc85c3e7f0d3b2927ab7eedf2f8691ccae51737e70c6aa7a9e4a8417331500e1fb2057600462f4dd32ecac7a2fbb7c039d89ede92eb77999de7f318f555de669e8a2a68cc147f1bdd66aca7e7bf))))
(br 97
(br 173
(pk 5 10 0x460a537f03279819fc153a6f003ddb6e75e7ecb4c344637d961d5)
(br 160
(pk 6 12 0x19da6e127c69d45d4c3155834df6fe24f2c4ecec774315baad6f719d27869ea78c54ca231e493a9f6f5d)
(br 103
(pk 7 18 0x29a6d80dc72a7cd079629a789d9c47640f6e166b04d5a69123d4edfaa8b883494563ba35b88d6e37efd5742b9da88c52153030575976741a0c76060a425933d325c4495883c4ec4b14f359d40db0591a4753ea1b8c39a0a6bdd0ae6b053a8eee33a31b2c3)
(pk 7 14 0x1a6d771c65714832a68441298928ae947742b9fe743281a75c2a6373d9e275c433ba587026ac09ab515d2914e74244e67416e1534f38a8ae99c4864537a9f08ced3adcc93a998569ea699032c4ae7a7d4d02c49993a9e7599188accc620faab3885674629f32573db207d771bc75389e85b205534896e8eb15d34b5ceb89a4d2655267306c5))))
(br 142
(pk 7 17 0x19a8ade4e53256f683cba15d95f17cafba77c13b6ea33203f5f80e4ab5443e053786411b751992b84601e4b32637f0fe633f53259e294cfe379d41fbfc26532c57463dd05359467d6dccb14245b6c56b)
(br 105
(br 160
(pk 5 11 0xf66ebf9b3ab4ce6d71de733b6e5334d34a7b0b1b6f)
(pk 7 15 0x1ec49a660fc287c097b2934ef030176ecf58ee0195a11c6e1c26a4f158cb40c98c49a1a0a9b76094326334addb7b334ad9bf08cd0531bd8a8681868283fb8c8b7e6ade269b5257046cced09d65b67625992dcd0464bdb420c59589747ab365990b2e2560673bf14d0adefd4d09a5de6958106f340c4bb6c517eb79a0aec1ddf963ec25fa82aed5))
(br 103
(br 89
(pk 7 13 0xb89265258a7d926d3c7ec30a8c6ba79bdf03338553dc36558ed863d07cdefa506f2e81510acbaef32eeb70b14fdd0570ef5c4472fe29ce5d124a4e46f5dc95d9a1da13708de68e1357c42355e753)
(pk 7 15 0x5f09fb414f00d7fdb14dd7263c52ebf53408c45d324ecce777c0d863b95b719efb930bedcc80c772ff6de50d056f69a8d86d33b0fe7aa6934622b07dc6fbb79c54329fab74499628cd5f2fe99d94cfced9e85))
(pk 7 15 0xd3257c053586b2be6eedbb4344998156f32424aca73c42d723051ac4b7240cb5584cd97c7af76f0fcf7de9b055f2d564f121aa626e4c9b33046536edfbd4c8c9f6049e452729ea7a53d914cdba4a7534486df521126506c5))))))))))
(br 196
(br 177
(pk 7 19 0xf7aa3cd53b94d72870cf5de1433439d4c224be6476e0727b053b17cca7ae249ecc2f733b79d775722b0ee975be687299849f5b1570c2cdd37439ce3210d49822d819cdfcd0f756763a1854f0cb83552c13eb174383e7f038eb73170439552dd7191aa6a7d301cf5887f9ba66ce6ac76e2ef3f99676e9088efc443fce6c9b7ce9215cdb9ebdf)
(br 123
(br 91
(pk 5 10 0x2935677db010f310e384cedb8bdf03ea71aa699)
(br 182
(pk 5 12 0x1f7b64384f8f7e56eb23036e0a015f5b50e829ecc5c4a21efbea9)
(br 77
(pk 5 9 0x14b3b57e664c8d23b2405871e7517c7b4f29da1bf74d541)
(pk 7 19 0x5fa9813beff0341ef0cc9d4e82c35f1ae97617f1ea4c81e21e221d3cbf4ea138322383dde13bb4676cba385313a7f781b0c02617489c0cc36aec299e5fac33b472ff07a36d2a85cba76d33b7c4aef819dc47887661d1117fa114f3fdf04ff57e641402299fd489c7f75b8e36226876a3115f257f844ea6d5dd))))
(br 197
(br 178
(pk 5 12 0xa7e57e1495ed726e10a9a5404f487fa9e1303)
(br 144
(pk 4 11 0x5c154d285a64f96a74f4e6134f)
(br 135
(pk 4 9 0x4738a1373bf84fe732dd70c4e719)
(br 176
(pk 5 12 0x2d8f01c2bfa8df79282db01e54a65624dba87f518b9f4ca73177f)
(br 180
(pk 7 18 0x6b80eecae5505557c5d430795d5f341467e962bea61695dce37ce3ceae929bb5f35994b50e7f0cc01fab7b4c5d0ce92a0d3853eb99bb41359f584cb490fec23fb2ae58c6f3c29a13fa083)
(br 182
(pk 4 8 0x27bb0b54e43c7fa06eb17)
(br 184
(pk 4 11 0x21c01c0cf5ee3dc9a3172988729b34f)
(br 186
(pk 4 5 0x50d0a08a68e078631)
(br 188
(pk 1 1 0x5f)
(br 190
(pk 2 3 0x11d433b)
(br 194
(pk 5 11 0x3b37298e49692a5f2dd12ee63aeec76be0519fa410620a997)
(br 202
(pk 5 10 0x29b7221d54d4e43b341fa9e01959438f74fd426b)
(br 214
(pk 5 16 0xd76e23c07072316e7bc68d9f32ca79d66b79ae6480a8ae91cadfd5f4f)
(br 142
(pk 3 3 0x6417629a3)
(pk 7 17 0xf6c32d23d6f2d298aa238f6ee935c8d06757204530728063e87e8d77b014135dc9ad904b4544146d71c68ded0e2d5c8110586dcb68882dcc63c9d7b21c5d36282dcb7a461968c505dbea8ca6f6ebf4a496df38a0cf762db5c12adc8c741769e4b4e23278b6d7fae6329a9febb257a3b2e9bbc98dc35d0ea741771b6155cc788c4a94d0e2ba9dda0ceb3)))))))))))))))
(br 187
(br 200
(pk 5 12 0x3854d0429af84fe810aec3062736201ca24d7e13fbdee2d305)
(br 158
(pk 7 14 0x39bfd94078e15b085ba31391923614d85cf4a1ef415608774f19fd18e14223e24d86dc4e8d5987362936e276de4863473768ce9ae4e8ee3b73163d04a3549d229ea886eed1a337e47a696eafc27e48877446276d3a040ede39b5d0536473fa6f937795849a9bfd9876b7c120ab15f243b2b1268fb7222b9b0a69d3d7656cc41d7332bef5d)
(pk 6 14 0xa70cdd0bbcf201cb7109cc26f54013d1770c36ef0985ce6dc7a2eef09aeab084ea6eec57367f136ff4f70b0dbbcc623b2b3fbbd37c75cef4d89d2df41)))
(br 183
(br 91
(pk 6 11 0xf9a365a9e66a4447a27bca9b62b0b3939e23c621d0fc91b601e3d0b61b08868f96aa06b72e66ff007e8d0b423e6bb9aebf217eadbdf479d)
(br 103
(pk 7 18 0x7a7f231590886ee827f23329c67f5d9d711d9d48d77113f877ee74f66e7657e77487174da345d5b64e1db62ff77a0ee8346c3813afb9d3d910b6c36e427be425c6c159bed0485ffe883f4b78d89fcba69967434456fdd0604cdcac2cd26d86844e357ac20a3b884ba0d3b5a6855df)
(br 93
(pk 5 9 0xd053b30f3b3ab317184fe773e948442ec614b6171a54437e74660a87)
(br 105
(pk 7 16 0x2b0275083c02e2b1099da688709ade6b2d0d355bcb40e57784dd5365c438f3170b2d1316a0cd8dc2dc4d7e5082dab3629b309d56ffa831b26c9c175dcd3fbbcb487211fffc4e2dafc690adb6e6a1a6a5a268c1aff8c9d4846b9dbf66c9b464eaff95661a8cdf)
(pk 7 14 0x5fa36c4291cac3061e5558e4fb3bdfecc4ebebbe426d08b9fd85e4233c7edda27319ea90c40cda5a6bbfd7d1b6523a048db1de05c986ebf025669070d3c356a91b9495a78de8867c61381c64b1fa2fe4751d5dbbc283a5d713f8bdfdd1c61643f930bfc0cb4c67a2711c4ead6fbe77)))))
(br 207
(br 139
(pk 4 6 0x23a130a3c2669a3984d)
(br 109
(pk 5 8 0xdde0abf2a105ce7a54cb490adb8b8285bbe0685066c6981984deb)
(pk 7 15 0x169ebc99bad055426460b45af5ed6dd77d066c16cdff5253641eb67f4c8243b4d94216d3fc850e05525ff04265c737b0135c5f546c057f1e735a0c3d025d1e91dba32b1e6388d36a2424b32a1d041acf9ce0d51040904b558879be486d1f6896875b039507fc77db6072a0c7c5a9d7941175b6212a9540edb82dc6e137b4102013112a03b8ccb059ebfd)))
(br 191
(br 180
(pk 6 14 0x2955013510d1461b9981c37634b8c0e01d360d9aa3957b32886f85bfe4784c84ee54ca6b2e0a51959759f957b32830b85)
(br 204
(pk 4 9 0x524e66546dfe6886e396851196971bdf)
(br 198
(pk 5 13 0xd77602f99b8b574ac2b331df252ab6c332fd436375121066a2fbb2e211385)
(br 144
(pk 5 9 0x11cd586529eccea619fe2e735261b3546352d5b)
(pk 7 19 0x872a2d81dd2277f84a9698f0b03a17b3d85b50d3513bdb0cb40c842e36733ec5c93fc5a51b03eb9a84b32a54d5fe6858ee9ecdd80372a5a61b006f8c4361ca9bad75b754b5b8b6cb63d3a7b44ac3876020db7277f84c00e2aa4c363fcff76074f525ba360625731c6fd497fb3342fd3a27fa9eff6e8da109da9ac73168c3b952d00dd834edba30397)))))
(br 127
(pk 6 13 0x1b72972a077e3255cc73b486d5b6b9777e11c7157ff4b04330b68e30ae2731dd457c5d28c57f960defd72caa9)
(br 219
(br 223
(pk 6 13 0x21c32d174d9aaf8c379451ae0d366a8ebe941c8fb51d1e45f6ebbb94347dc24575b08cb3ed50b46353edd0f7b70c12de9)
(pk 7 16 0xbab586f2190ed25165a82278e37414771638d1fcbec1a1ae447187479994fcc41ec36326c1edb8eff698f65b8b93428d84b46c0f4c47db855ae01cac85e78d36163ba3050d0d67da20f036878d1b835401ea83b78d774286c5e928e6a35368c74d36718baeefa02d862ae9e339d54782475ab9769))
(br 223
(br 122
(pk 4 8 0xdfe82b2c8c1294f)
(br 192
(pk 7 15 0xca32bfd3ea809a9b02c3bcbb2b6e1ede63c065aad3adc636d8dc4eb75b7e4103b862258915365baeff86fe83442412d6e0dd786f8c3ca8e34ade0304b7a7e8e9fb36b64d968526c1d098e97fadb0cde8fd3e9284fbcb8137be930b5)
(br 143
(pk 3 5 0x1b8a56aeee925)
(pk 7 19 0x195f4eb6181c37c70418acb0ef94eb0cb494d6086bfd9f09896ec14d709bcc7736077c905feb4d7de5c8e017606797b02383db8c4078c826a34192b2e3c2606ca1e0e4627de4dd82b88185a02e3aeeb09ad22d5fef06c78184de62a3cdd736848203837f29d825c80e82b5082fdf48ecd49d254d9591689ac6e3b8637271a94ea3e845a6dc35561))))
(br 227
(pk 7 17 0x2963888a3929b8642973ab424832c3f238df5ec920c938b4375a673d86a1a90840c1494fa5f03bca0e1f1d50180f7211108fb4867445108badb55d7344e67058c7f865043907edaa6330e929e0e60984513747b2cc59d0ea7ade9)
(br 215
(br 192
(pk 6 13 0x21bb7833332a79bd4b340396ef704620cb05b9691dae4fc3752c42377b82612d30e3ad24eb3fa0a2861d2dfa5c50ddb4c940cb43b35b8b8370396e1a0fd7b1283749)
(pk 7 21 0x473447f2530471016bb84d67c5a5172644aa25968081c82be34f604a4c055ad87db07bcc3f47d2d2d304f35f20e1807932b71a4815374cd71a0215d60d60f5b602b79d96c1061a95081d78b04c2be795c98d87965c347b8ecb1ba49658b98e0916637291dcb678b67da6616f66b3e99bde18682beb5d7252b45c362d34734076b94915e6871b))
(pk 4 8 0x4e7316f6fa5a6189ca53cb43917)))))))))))))
(br 98
(br 91
(br 97
(pk 5 12 0xbe5d1737333d0e94c3b3ab2cf4a77c3a0606d8456d90b0f32596527d46216c7536c43ff)
(br 182
(pk 5 12 0x29c7e5b7c14a4d75c981353a5470bcb0902bb0b558b5db930942173b7b83)
(br 160
(pk 6 15 0x33b0ca7176729619ed265aac763d5783c7b3d5677a62384bdeda40f1ffb9eaa91339da388a98f72c2b29a936e315d)
(pk 7 17 0x673d0a050376798b4443aaa8ef723d54f51deeb62d4798d4e533d7b97188194edd08c3424a59108fd183fc3595b0ad4753d0fd865c0ffc3d46cbb38154facb2bf4cb3a39d48f7b8fca43a5c0c8ea7de053d0fcf53d4e3d5a2def674513))))
(br 182
(br 97
(pk 5 11 0x238753737df03116507ade6b35be870bc113ec8309d7cba1aef829bcd4267665a7)
(br 118
(pk 4 8 0x27adf559675293735)
(br 94
(pk 4 10 0xb9585df0d6577cde86c7e46236a13)
(pk 7 19 0x25b4d9c4e8e375c46bceac4bbe07f896b7b8571b2654620a9324ccddc4b49c51f6cf67a75357b9bc646730b4cd6f82f59d69d06798dc0c568d9c7a3f370317ed8984f672db5c977c15d8adc4276102bb09c49641a11d4664a763f09970371e4c52e27a054a06369e814ed959acd56a9d285996c85cf42ef8d4ca1d0b8263cb))))
(br 160
(br 105
(pk 4 7 0x22b786a6bed88729f90adac8a11d97)
(br 186
(pk 5 10 0x16a11f9abb6164aeb671747e2be16761bacd49eeb35d75b)
(br 90
(pk 6 12 0x144e107d4edc8b3cf2cb3da2ef756e483d7eb362eb68f9db76443b8f659acadeece14dfe9edfcaabf518b5)
(pk 7 19 0x3d792291edcef01764f0a8acf7ad9e6ce71672d9b05e59c2075b8def74f4656ceaa6ac65ab4f2793ddb37addbc1709f848cf5acb2d5f24796e8f7b9efc416e4e0f1c5db5b5bdd9102d647b9cb47d8ada9ab6a089e57665a2a51e6307977bef67389eee4ab4f5bdd))))
(br 176
(pk 7 18 0xa2526308774b845d670d3c0c4e84f4b795d3876c4f65360cac85b80a7e24d3642c332b50146aa508fcf5682d0f5bcb82b89f90e565bde594f0313e73859d86b79e62ca12e8b5648586a7e2f73a855b)
(br 178
(pk 6 12 0x7790ab05aa509d44bacba14a13af261f9059de47ea43685b33b799d13ac8423f76dc9a913acaa8916824fc4eb222888fab3bfd644fe559e85)
(br 180
(pk 7 13 0x1e8f4b9bad032089d1f4f01b700d87ebaa58968f36717ba7b39e8f4b8187c4ace9b95a9cf40dc42fac467f640a8242754759713c975b85965c2753dc7e5d726b7a7544bad81bb)
(br 188
(pk 5 12 0x38c9523adcd9ae64a89769e1a74dc0ced8c3deee2d341aa55c4e0d1fb23f)
(br 186
(pk 5 12 0x2ca1619d87a293c20fa6ec89d08fc335b76388a7e4ad0e1b385)
(br 190
(pk 2 3 0x76d747)
(br 174
(pk 5 11 0xcd4495656c12096e428c6bac8c3dc554970d09fee2b6c7f495b3a8503)
(br 172
(pk 7 14 0x14ad5390fc221c8d497f8b4a422f79b26cb50e8d85c314330f09eeab36436a4bdcb818b50f7714bdcf72d2e3a18d551b89e606942d9b5929c0c8fee618b819bc3e2d512321b1db5530db5b66f0a07c218aa8cd3c0cb6937bff9868d984f3034ab60897746da0b42f147ccecce9c64e09592b412513b7)
(pk 6 12 0x9b6705305adc909dc2ad6d85c2dc59cf47ab6140cceb6c0ea83eadc25c4f70a31ed8272eaaedbd99b881cea3))))))))))))
(br 91
(br 93
(br 155
(pk 5 10 0x33a110f256eade4c9294803df37fa72a99859d99540875537191)
(br 139
(pk 0 0 0x0)
(br 183
(pk 6 10 0xd0b66be020994a393a8e7a4e9ef90b34313dc62845ef93a291dbfcd67598ea31f20ffd3c53d2eafe75b)
(br 105
(pk 7 16 0x1723d2dd4c506f07cc2d37faf33e0afa459aa8088e44a4ac57158baf87c219746f15c2e9ed052fd77d1a74be9d78c7b5f7fd147561e21e44e60b95a126c9b7d8f9cec87d980ad)
(pk 7 17 0x1c69eb54e2917befa2207cc2223d21aa8423d0155d72183ee3b217a281f0990dc6177a8f5a2d9e7241911352a649e0c5295a780ef444d71c66470a69318998b7d3da7f2ce3d4f1aefa9f4e991bd847bd20c46a38b3df2ce595f2d4f7cd28bc9e2d9df30f8f34ece8fd61d42de2dca0773)))))
(br 97
(pk 7 16 0x92ea9e7978c393d87879329e5f312bdd29159b8c4eccc563133c37940a06be1624999ff4e0ed1c8b396799c3298f3d81bac7263be8496b3d33a722315ff36c62bfc8611315ff3a11370acba8e55d7d4fb14d27bde68ba52567a75727f46206352bbeff23af87d6e9f344e99fd18afa17f9fe315f7a0b1f53)
(br 182
(br 177
(pk 0 0 0x0)
(br 139
(pk 0 0 0x0)
(br 95
(pk 5 10 0xdc32f73abf2fdd24a0a0faacf1141f5fb931bd69f30b55149ce9fbda93d)
(br 109
(pk 5 11 0x7e378d0b257baa2fcf1f87f9fd33db3e1fcf17464f2f7d1fbb12b03c7e37ad)
(pk 7 15 0x5f3b7485e4a2dd2fb4e3f1ec6fbf74a9c2c953def547266dbbbe637a9c6ab7998b9d238fd5dbaa673a155cafa3f2235d14d7114a6123266464a8e46495b87c457481f9c9da43da8bfe6f5a0a88a7bd2641f30bfc8d3676e917e0fc717b0bde9c9d74ae53d5a15be97c75974bddfe438f)))))
(br 105
(br 183
(pk 7 19 0x1b998848fe66a9c66023be9f8cbbb8effe969d6b7a866b7c1feb9de5d0b2b69bac7d47ecc8c77fd6abe1f02b6e755fef474dfd70badfe779ada66ae4d1815fd1b7ec3dfab73315f26844f91a9e3626c7e46cd7c3e3f56aff1a0f8110b85feeb07fb6210b131f)
(br 139
(pk 4 11 0x2f308d2e99245b808463e10db2eb745e3)
(br 95
(pk 6 12 0x4db2b972832c0f3d981ee9664fc54dbeb11fc5bf08dd6be430f8718b94a29ad81eb79595c99525f4b7959fa724a8e1f5fad)
(br 87
(br 188
(pk 5 10 0xef376b2ae64f0e588dc4c61fde0c9de6accae54aa1acccc32aabde1faf47a7)
(pk 7 11 0x1d8fa9a8754d972ae64cc86667c272bae4dbe36b0fb2a2181b8fb7174ed471b99a368fe1e0ab9926b5d9bda2e97b0f1acab97f0e06443d7db8ccdcb5595cfc597d7642555e23d87ca85955aef8941cc719bda0436fd2c743dd218782f1839e962f24caa395e9cfa15ccc9550dc6d73206638c915cccaaedb592b7cfc0991ef8ffa58b2aabdac3f674e1f))
(br 187
(pk 6 11 0x66798d2c8aff951bc75e372b76ef8cc29635be456100be8079db5670e2e8b71a55bc6ef676c583e38700f10db80c7efd5)
(pk 7 14 0x433142180e5e9cc7c6f1ed2ef1864b319df9c2cf9c2bec25f217f90e3e3a51a395f2eebee14dbe90c1aff14d265c425e212f6ef7ac8e995facc075ca1ba5839255277e1195c06495f9485e2e5778bd2c978d142c8efe91ccda1257bc7ecc218f96dde3e90c7dde5cb1462731f10cb6e34a0481a11f87ebe8eb76f0fad))))))
(br 112
(br 109
(pk 7 14 0x2c9a5a730d7f54c63f0e89f7e53a6d28d09e8b7ed45d18032dd09b945d6c6b0a991e1d0bf604b517d28fc68b94c12bf0e94dac7ccdd8347ec2f6567bc1ef71583e1630bdb0fa77bc7c8a5f174a8fef278d07c24ac78b2a9e8f4ab4e3124bd863b031736271df4da98d8afa6ee50ac5d4c74c60b7d2f072bf61a2e7)
(br 95
(pk 6 14 0x1c0faee1b1dd20adf96dafdd3c67b78a26ddfba439aa9e7e7a470095848b86a3c7efd4cc62fc07c53d9bc7ece53c32d)
(br 89
(pk 6 13 0x2368f869aa3309c9470484bc976cf553c5e9cf778aa70729e7e63032ce61e631ed31c7a30f6992131f7786618d5267a7be7475302a37b0cf14978d3cede9624ad)
(br 65
(pk 5 11 0x254447b4cdc975855c62bd397e798c22f99879991c569d3cc71f)
(br 57
(pk 4 7 0x13c2cc24f236d3d2b6d38da7e53)
(br 73
(pk 6 13 0x2f85d067c560785de9644efabc51846764bbea46878e3f0c430ed1b2361e568ec20fb03c3ac883e6d61aa9e7e1291470c24a4974b17a34ad)
(pk 7 15 0xe4877c961eef8f337f8fcf283d9ec37b53a83c4430fef1c1110f61e8e7a61ceb350c3bdca883dc645be2ec34f2d4ada32af93c24ae9c7e169e81e3c1e941e2bd3bfe3cf28ffd8a8451bc0b09011f504d530e8e114745a731a78ae7)))))))
(br 177
(pk 6 19 0xfa11358b81d0f8d1c8f5908df4cc491f75c048cc9be7eec37b47f185e2d4ae55fd39ea798c3d1d5cac30661d340d5a6cc3c58ac5efa94753)
(br 183
(pk 5 9 0x750d260ba7525dc1f0e8a7dcf6fd851c5bde848fc6d5)
(br 109
(pk 6 13 0x219852af5f7b47b0cf634c24bc62fa1339e618d7b254552c9a5a75e1ded7ecbef8b27808e876131b2ae307d3c35ed978fd3ccc5efd72ad)
(br 95
(pk 4 8 0x3b64f25470bf7012d3d)
(br 159
(pk 5 10 0x3d5f4c80f97533d2c49311706b0ba88d3c9e2637b504f2249667ac9)
(br 89
(pk 6 15 0x94253151d6f4f7a134e3f04abf4e3ff7177b01566617e9ccc6c7b2438733a78f313180431e3c3)
(pk 7 16 0x33e966131407dd860c6a88664889ac6f1f81fab6b30e3c622a797da78bc0ba71fb24040ba71f8a82b1ef71c3d0f78ae930b74da585d39980b68fe93045e883c22664b2aff04638ab8c8e2386634fb9471bc52e959fa3979284aab23174c70dee029f5466c310e3cc36399))))))))))))
(br 155
(br 97
(br 173
(pk 2 2 0x23c6f)
(br 183
(pk 5 12 0x1712be087d74755357d585f079aff4343d740c0d5d55117646131f)
(br 95
(pk 5 9 0x2d5a88b13b7925d114108cecde114390656640cd5)
(br 87
(pk 7 15 0xc91af3ccbf9c0ced0e3b57ece125f40d7c8fbb43be683541151d394d745d6870b15df3413387e6422e72f47a71e619cd07c85040e3aa9c2652b03fa1deb99d3ad832f257f1dd31fe3)
(pk 7 13 0xe5aa9c92f60da01e1506fda30d1a5c1049b5c94202ae4ae29dab963d7caceb2f893c9412b066a9baa4c8e6424aee5716054ed5f807c78ba0647c1a58d0f8e42f6ed8f4e5990765699036afa497b23aa87)))))
(br 95
(pk 7 15 0x1878fc2bbed47917db3ae50d655cc970ead54517ea8c8f29e1d49b9256724b2658c7d03c70e76fb55499628f5d99064ab116e848d47114b57c6452aa991484ad88899628fbf2fc873b401be630922d547968a88ec3c085fae2b922a9cb1e10ef996af5ca448eb9544577b75afc0176f2774349587896d)
(br 89
(br 183
(pk 5 9 0x422212065d7b95425487665aa3476c31f47)
(br 87
(pk 6 10 0x47c8f4729dd85e69dc7caaf7451570f10f471851eb958d182aa72322e7e300d1f2b2284918ef0faa872d)
(pk 7 14 0x17903cba31afacab00d841f3ccee541c8aaec8a5b68e8fdd2abcc2406c8a9401d531e7254756872d2c959ad4ece1f89909c6c63284bb61e09031f9879484ad8251e431f18d1cd8a0db10f09ab4396a31d8390eea94958f75e06251e872d3db39d8498d1b5)))
(br 85
(pk 7 15 0x5390ea29409f65e22a704bdc444ac2b6ec25768c124206a676d83c2587adb5208ae553b09290e3311718d2521cf64ab8d8494f6875b7623e589d9a8ba9fd8faff178fb095509290e8cb63c5a664a08ebbfdd64b4e5dce34a9146974e037d58a30b0e76e1b676affb29d46943c7)
(pk 7 15 0x81e5e82436c4693871ec8fb6ce6b7ebba40f0ac0f871db5c4d057664b946ebbea5d324b27548e5b47d0f325b1e0695be9faad81e71acb268cec57db3a6096354b454309da43323191406457ea0322d1187afeb2e958d656168d0666a91)))))
(br 84
(br 105
(br 97
(pk 7 16 0x5e062e0abe3e8d6615b7aa333b5551c8adb3fdaca40d326875bd7cad64c535888b7b42180a35db290c98a6b1646d910bc196ee35436ff583eaf8256f606234134ed7ea8d68e76be348d128ade227a1e22166b5182523a3d9bbdaa23fa89abe194ddc7ad44a20ffd5f5b53)
(br 99
(pk 7 15 0x44b12eed8aa7faa85dfeec0ee94ca1c2c68afd6b733255481d152714fb3d84e1d2d296e67041ec5df789ce636889d6ef6e6652bc5c8e14777c1dd5222741292b0594b331d93142fbda6d33e9474e57b6e2ae5ffa7)
(br 95
(br 182
(pk 6 12 0x439689c5c3f7f85adac8282c451cc64390417d0f0f834b4562a7efa8e58b87bf0084948589c5d3b506a95c5941048baa1e064debefe16179abe8711eb71)
(pk 7 15 0xc66b10f5bc356f2296df42eb2d675f635958a843d6f7b2201237b553588806dfdb7118d64a96b2ff14d1cec2fd85d78587589a0aea554d670e0fbe864ab6434b155eb822b758ad6cd655b28caa63474a5fa382aebcecea7e1922dc19310cec9410d197fcc41e874105e6fd6fa8f046f3ea1d14a64e1b9a22b789))
(br 87
(br 73
(pk 6 12 0xbeb27e21cd3b31a08636e661f02a2e7e5771019087c7d62cb5535afd1154fe7e16511b04e6661a8771eb)
(br 182
(pk 5 13 0xbf54631ddfb733199ed6d0ca12a718774b3f31596566b2bb89c4cd7cb234fc87eb)
(br 174
(pk 6 11 0x3732c5e7e62970b961dc412757155ca2aafa53711fdf2aa088798cfa534127c9468bb771335b)
(pk 7 13 0x2b6e5130c367e629de43a9847ef2b6eaaf69a6ee1a31864346ec662d5198abd64b046bb466eb19a88b9adabce10dcd415bc576d970071a57de2b4faae4e40e538c7d6dac7e85e2e8fb77b35958dbe0878184b704b0f76c74b67d34d3b31c3ebba8cf2db554acc63353aa9978d9))))
(br 182
(pk 7 15 0x5f1a799959f0be0984ed3e3f85968b9f5ba304e68b814becb3e14934acd68a7998d18b5d966feb87f3f329ac348df32d53839d73b102af75443cb5598efc5078496af9acec4e266629686979989cfd52d49d7438fe5a65309ac2d1cc64387c5635042e0a3550f0be9c580c35640db91b66e5d6b05aa11a324f82938ba1c6169df71eb)
(br 71
(br 73
(pk 6 12 0x7e6d1385b30d6bea2027e82162755150becbeaf8b8bd7c5d6a0aaf6c1a46bb9ad7c43cbab4560f9adfec3e0b7)
(br 103
(pk 5 7 0xb21ed22a3b4bfecbcd0cbfa848ec1427b63da2b056f)
(br 85
(pk 6 13 0x19f0b2f5914c7d530b5b14b228eca7966e7d9a42d55cbf4e52e272889c557cd034ab9ac256d4c142c4e538a96bb76f)
(pk 7 15 0x16afcbaf9576ee2335f76dc6de748bc54beeb517f453b63337b6e3e29938a61633b78d0b2be3703cfd96537f1d84d26fc3bf9dae33476cd6bf3f0b5633b7ad914533b48a5a3598bc38694c6be1dfe084e456598a13eab89d79d874e53289fe96fbfe8797c2c8a2fac9fb2ca6fe334105cf90d94d9f7d46b7d3a9))))
(br 183
(pk 6 11 0x379ca415078cd9413a7ccad33b357cd312ed9de7b174b9ab7947fd040d1766a58aaa6b5f5b)
(br 103
(pk 6 16 0x7d591beca70657e56157b2fcfd7828c64ba64c8d0abb5bc21d4efbecc670e630642d3276dd18bc4e6eb7890bc58b718a128a5b1565c105532252ba26b5bc6b058212e3db)
(pk 7 12 0x1d4fe5aa2edbac199b0fc392aed5f11cd58adbf16d8ba1cb4438b6b4febe682e09d2cb45c1fb798c54662e6e0d20ba23d0f5a0d27f410f82ebe8776d67ae6421e166d31e5864c7e02bd2e646b1752b42cc6c5)))))))))
(br 182
(br 96
(pk 5 12 0x8cae0fbe9054e5a2eec4388b39fc5d4e5a0b7e069e1bccd7711eb)
(br 124
(pk 7 18 0x17c5967be3f27d075c8257aa7ea4f1d76d4904cea5ee1f2937e054ed568276cacdccc875217b4d5df4f05eb3fc1141aaa4d7bdd182a02ed8ccc54f52f7cb2fc2d3c76876c8bdb81d62a92ffff9162a73a972d)
(br 144
(pk 5 9 0xf73a9985aa496ed895ae3db25aac5dd9af179e4bd1f565bfe29092feb)
(br 97
(pk 7 14 0xbece76066619978b82e22f83e0676fbc479818fb57bf5233b6e5f4f31438357b384e2efb053c0d946e29dbfd3c0c2eeeb474669d8ca82ff5fa0f6e7a31124f333d314ed0ea91772b5e69df7da7)
(br 94
(pk 5 9 0x195ec528db12f7335f11a099fd1d87c5d699d97)
(br 92
(pk 6 11 0xbe21cb5d8df97c3e15c1fa70cd4a3c8709c74057facaa0252016f3cb20cfa065a439e97)
(br 93
(pk 5 13 0x690e2c92cacf281189785df670c4ea66f747ac4f72223cca6d3ab37b97)
(br 95
(pk 7 18 0x1f42f2b36ee5f938ed9cac4e62a1c414f3a8a8bd64ecb2be7a4a9efd4240df82f0275353c2db42edff1aa2f98a9e7a6302c3c02ad484e412d09d7e7bfced296f1e1b5559d0e829e7684fb8fa3f5213fae9ebe276d2784a6978129bf19e790e2b362247eb283d6ab8a456f4b879974bc353eaa0817bb4c451ee2b1)
(br 87
(pk 6 12 0xb20ffa5a7f0e4cfeadcf5c5eea8be9f5967538fadd3c5dda08958c41b2ce765a58e7e3cf75389)
(br 99
(pk 7 16 0xbafac8c41bd690ea7e962c96c0dd5ee1518a64ce7843cbe6109157b09c2a62a7bf3da9cae2f177d5f0f812873fbfc0c5d7d64627b5259a741eb17ecd87bdcea150b5631a78aefe7)
(pk 7 14 0xa4d9deced2d3dbf34cc2a74f3b6713def77462f4a2657dbbd868bc5985ec168c35281037bfea1a2b6e3118d4fa69ece8225414f76ba17d7725353cba05eee2ce82b1aa4f5ca1615154d596d26d8581bcd47551dee8377094d41335cab13b5389)))))))))))
(br 97
(br 87
(pk 6 10 0x17945fa9a679e2ebe517651392c3c7d57f645ffabb41b1ca6776d816fd50eb2b94fd42e082d7e1999)
(br 95
(pk 6 9 0xca69f4eb0af26aa88ef7ea8d7e78ed1621a45619487c98e87107923fcf51ff2889d7c5874f7d2f87d56cd0f53)
(pk 7 15 0x2f1addaa354fe8e0b676995c28cd5f9e2f03175f7fa78bc1a5fe9e8f91c4fadbffb0e21e2f7ffeaa2a4cd4388c00f139a9e6600f0d251a4d0eda3ec78bcac4e07550420d5527d60fbbd1e2d3ce13bbf4e77918486bebbc8c256c0c7ea6afa881d553)))
(br 99
(br 159
(pk 4 10 0x2c42a1b8af4457e158e994f6d29)
(pk 7 19 0x2fb859c4e073ce132afa38170e95849bd64f84e2ee946ff5e32b848eb6f65fbdc7fbc0c660dbe9931ad84ffe06ec6737fd43876ebbe06ff174e57b06dffaed04e8703e45be0651a5d2bded285935529725786d31aa94afc44b26bcfaed18bfb212d981bef1b26cfc775df1d6bc0c3ea06e1ccfbc5e07fe94122eceff59574e47251daaabbccc1))
(br 87
(pk 5 10 0xec3a8bf52ee6b675f9928acbf53dcaefb87151320d7c685b6d53d3ddfa97818b89)
(br 95
(pk 7 16 0xbe76b23c52fbef6632caa965da63564f16272790f2fa7e1ea45f7b17348c2e9a4610f57191944e55cba56cf3cb1bf0d07af3bbf358b892afb85fbdd50b277b8ed3cb355ee75be2c887961d622e2a0104e750085a296d18b965e979a7b8ba52d4f1eeaa68b896d)
(br 102
(pk 6 13 0x1c6167985fb0e16d1819e51718b0f4701e7b21192c6fc2a166d339b55784f80db34bf0aaf7f9e5fd415cf2b0f0aafcd7b8bbb)
(br 100
(pk 6 11 0xcefa27a9def7e1556167e8d4f557bdf855184cddc2ced25175b6a87bfea6968194e565b66ffbc341aef478ffbac8581bb)
(br 88
(pk 4 7 0x18cd4f7d412097b87518fd5)
(pk 7 18 0xe49adef654446be9e66daa446664a72b674f3bd4e9f1f189d93c5efa760256b7d87bf70e7d5f4f6c467fbcecf48c994fcef6231a53ab7bdfd90d5f303d58186fb82d7cda9fdb1551aa1d9a5e6c47631e1c43c0c5cf7b387830f2eddcd26578046364ce5f7ce1d657d3c9f7ef74a4f237b1754f283505da674cbd932f15eec8b7b8afea75))))))))))
(br 191
(br 182
(br 188
(pk 7 19 0x328ea741899af054712cf31ff0e6b5b0c95b050c93628f866d89badb39a32aee6bae47d9dae443d8adab5e1959cd4f1fbcc4835bec56cf35e24d195f053505636a993328288e7cb01719cebbafa744b1ff10d726d73d89493547eee8ca31a8d065f2e27df9b21)
(br 197
(pk 5 14 0x1323351e7775e10df2d1636879693cc9f675e354fbe42d6478c977062e657d)
(br 105
(pk 6 13 0x3b66e6a1aed8909c845c14d536bed6239aaf650fcd44e464276239b0451935a0f8e658f91c040d49178082b51386b3cd7cd9186bb21109df11a9d90b3d7)
(br 109
(pk 6 13 0x1a928ffae4f012195b5fbf5a179fbebb04ebf09af03172135ddbecd8693e2e8fa929e420a9b2d799ae169e176b96a7beb7466bbee7)
(br 97
(pk 6 15 0x16d1cbf3ccad7a6c48bf2c4e1aa4a3e9be21a6abba328c4f34eddf5ddd8190836725c463132fd)
(br 93
(pk 5 13 0x6afd74f2d47671b53c85e98ccfe2a3c2a47212d02b551ef7bf1d)
(br 95
(pk 6 12 0x326c7138b66b3280e460b9c64949ab2108d6d7cac84ef5c6ee235155f2147c9623c1355cd712b051aa692b05151217b89ace21eca095f6bbf)
(pk 7 16 0x6d4f110d7bb9b494d6fc5b715257dec26038182bee70d21052f03257d761aef81becd89468542534d56d9cbb857d4754cebf33be96ad9ed3c5b1533b7352d177d462b0f1cd79b7d7609cc64b0a833285f999a90b68a898f))))))))
(br 105
(br 183
(pk 5 13 0x85f3473fa3646f63d9da3613233551fa28bafa4b4b9ed54b7fd7cbefa1f5b)
(br 173
(br 188
(pk 6 12 0x16d39059acb711fd2a3f254d2e6432849a466613a328ebfdb0c9331e1a47991d790ba46275e42bef630ef20382d5)
(pk 7 15 0x5e421261e0c934d4b1150ca3db9c3b2dac02991d2b074ea0a0355c470e01b7adb71096d0dc04d68f1561eba23f872ee0f2c5962f1765a3ff50d2f3f5b6ea8fd6af97b405a310f7a3bedb69b2b1395b61d991ac04d0d4e5c3c795bcaac7c135f35b2ce4cb8d6359aa3caa33eafd3bd84795bdabcdea876a3cc877cadd1))
(br 185
(pk 7 14 0x6b899bb62e6b1114ad14ef6638ea96420de6d24a7bf13f180103ef3cc8d789c875c2e110b8b7396a9b5e5a8e0edaa8eb7ee884aaad15e5a8e28af170bc7c0dd9088c4e428faedc9c8b9ba39ddf)
(br 97
(pk 7 16 0x4a5a11a8e271de47aee31a2f1f7b4a22771179c8aa6e8f176b8185e89a9b07c359f0993e2eec1448a3dee72bcec43236ab647478ed87910bb6c5135b8addf2aa545c9f0a51e6b8a6d198f8dcd6128f23083de6aab6552ef788fa72bc436a1338dfeb)
(br 197
(pk 6 12 0x25519473bd1f0b7f6976992d47318ff5c173f2d473b461fb32fa72e92110c0ac7e0a135f39e95b22b5)
(br 188
(pk 7 16 0x37891737033417376d29551b89115a84d6c35377196daebc0d1c2d8be0f342c355e8e2d818b9a2518122f230b5b340c9f09bcc45036f647d49331aed66a33c384c04cb9faa829aa3a30d57a398d4e13cb7103ef0931710cf31a8e02e37c428f96dde139b)
(br 210
(pk 7 21 0x17e06dc2696ec3dc6f8293eec144ebc3b2c25b6381be82efde7f7484b5db9d40c14fcc5512e68296b31af026fbde5edd36ac34b6de1b191f36d291deb87e35d1f290cad0bb5d1f237ecc0d77edd7828d72e684d9f463d88647d7ded0da9fa75c5e451a8da9c5df59612bde6c40d969910f098d5f3910c8cb68b5)
(br 224
(pk 7 17 0x22689cc6a2a718d446ebbb0ed784f1b1105799fc138cdbaf67dc28c30fec66e2a200e8ea77b2f5176ca2f6b3f21255d210d7dd83fbf46d47991cf3779a6ae23fa499f464caef0b428bb39b)
(pk 7 19 0x1b5b65bd1e340e5a5960ae2472547f7e0d1fc365e3787edc8e4ecfeb8d61d7b2b2f2d17bec765a3d552a17448da396970a5437b3e9521d710be89c5d2a17440e8c4301be884bc16a8bd1b7d7103093f477f085968f0b6d296b9a89c369f89ca5c6cbbf66512f5f9b)))))))))
(br 185
(pk 7 14 0x4daa6dfe52545c66a383694af5b5b6275f9c923dfbd8b893ddc64f848d7b012fc6c7c4eec74b408b7e27a3494ba578ffefa91f22b24b113949d2d4d8f26dda591ec3c195f884bcf40bb22df)
(br 159
(pk 4 5 0x2fa7c70321d2b52e9)
(br 224
(br 184
(pk 4 9 0x466508d78934857ca6e13b)
(br 174
(pk 6 13 0x173347187df33221989d7a303bfda30e09224e3fc9a0c43aac38fe38baabfc4e126270dff551fa32fcd81c422189c8c7e2266f7298de9)
(pk 7 18 0x1496b89334729bcc0f38e437d656e95e53357cd5ed6cf9b5dfdc23ad77357cd4b8332dbae3aa5bfc7ebcd5d2f635d1d7a1b2993a32cfb85186a8c6a8cb5dc28f7e6c7cdc3a3c0bbb83e8d794d364712ccaf2be071d6bd7e8a6a4f2fe97b21ef)))
(br 210
(br 160
(pk 7 14 0x1e42fc38a5c3e0f28a6974b399cba6bb1de9a587b92edd6672d2de66b5e148e8586b3bffc89f7cd3c6f0eacfaeb709d810afbd36e170e318c91d9d4ccee1d1e76f64db5c6ab299552a3f4f29f4b5)
(br 143
(pk 3 4 0x19d1b04a347)
(br 174
(pk 6 12 0x1ee8f35d9255ca2d7ce2365ef45ca59c0e3b12abfca63d47c99d1b12fa43314d362fe5742c357bfa2f1e0201dd26f799c4c9f)
(br 184
(pk 4 9 0xa37e51f2eb29ba4d464232e6547d7)
(pk 7 16 0x36b3eff19dd2bc58e557d6cfeb85f54f583c09dfb07a91d426e96729aaf93bd1b09c78eb09af04de6248f7d025128aa1e06dae37f09a098059d44ccd4dc64218249a1d7dce3f7b0fd37d2d4fa3ea37e4d74812762bde63fd580818592617aee9503914dece3f04b5dd2d6289ad709f09a92a537b1fbddd2ce6a5c126133574af77b3cda3)))))
(pk 7 17 0x17a391cb49abe01c0fa37b26e90b27c0b34263fe1471261f8301ffa42179f17b853c9e0709c9f1271cd5f40eee28fd8ca311caa3f74a3a30499b87bbaf10c35957df40dfc5efa4fba4499a9f4041b7088cff214647eed3506bfde2f5f9b)))))))
(br 197
(br 187
(pk 7 15 0x309daf70b3582cf7c854129877b914c37e1615470eefca63c71a09123a0cf1f7a57deea977291ddf53f2dc821625072733bc26e3052e8b04347ce6a49930724b7c2b0e40d984fea8498868e02efade56423b052b6110ea8fd1e3f2a5571a0ac956f92aaa83f7c8d715b08fd07e8d6f9f7930dc0508fd7dd6831f539d)
(br 182
(br 105
(pk 6 11 0x3f85985f57c16b475af3f3282c417cc26bcb449841aaf3f4616ce72dac3f3f92994c2166f)
(pk 7 17 0x2490a3be8fcb40b5eb2fabe632d477b9e984865ddee41eb3583af7359a1efe554789e1d82bfe461992d1daf4c62a3f9d8236ba3279bf96af21123fafa796b5984b29a426fa7a9eca1623d4bd9eafd1cc695b954b47e5dc95acf77f07a9e61451d187253fb70fd1d3d49a65e4f4c2652d15f985b3dee229f93eee6f))
(br 105
(br 183
(pk 5 9 0xec8c7e6a66f2be821a9de24d84b4fd0b47fc9b5de4b83f3b5bcfa8bdf5b)
(br 97
(pk 4 8 0x12072e3cb5e2e8e7f7d)
(br 211
(pk 6 14 0x192f5f5a08dacedc665308b57cd557fb5d27e8f12bfc7c30ad55719a928615aaae3fed5b0b)
(br 207
(pk 6 14 0x11b2d36d64a9ca129ca56c907a461fa4aa3a1195f48e84236b71370b9939fb2beef1d25a460a24d6f3f25135b)
(br 171
(pk 6 14 0x528d9f3f4d87e9b121d6bd8cb4ed848085c242a2b94997ac14ff8c2c4d828ba511d1278d7d5470bfd)
(pk 7 13 0x11a3e761300e8e50db4e59519b2dc9adebf3b0e164643c322f69997d7cc41e9c852dc63a266563c954362cb30c82672b144656308e3259ad995c7c2e66b633b786e8eb4b2f6ad6f1d178929503a5b5e267609886be47d6f950c98ce3ec893922a647645a8bd7cec5eb7bd9df1d53f))))))
(pk 7 12 0x8f2a91548f71d0bdecc28b56643b495585adb092c4c39549f057cfe5a44aa7a768e4795ad23bfbdc18ded28f8ba9df8655dc5c3a239df19ffec10b48c57d6c5d4c2c3ed2168b55430727f5fe4671d11ced1df706abf7ee93f4f4127e7aa160184bca99474f47f915))))
(br 182
(br 188
(br 105
(pk 7 15 0x3c9b536ba3096ccb0d9073e1f8d4d90b70cb29415e0b4e2c122ba70caff045e82168ea9548d0788ad323f072c610d38c705c47e442cab2c81b0fcde129b6e2f02ff2171055f7f0b1d)
(br 95
(pk 7 14 0x9e3f7a2e8255d92f20b8f23cc6e2f21a22c3c85641505e5571223052f31b8bdd06a9e504c6748baeecfaf9fab13d570bd5741b6f60548ce0504edab16cf312f8730ac9059c6f0fc6f0b5e241256090b30af67d18bb7)
(pk 7 15 0x3c5cb11324bf7b470113c78bd3da7e47e0722774863e5eef66153d502a6afa0a9dec6f1ecb0299f821fdd2bc169fc813fa817b6a458cf8fc393d0ae3918ab9bf92967411f86bfd648c7eda17f50ff2ce2dfc460aff1fb39bcc207039308def6e959138d0b1fd646bdc7f1c1383937ba74c1f89c5cdee91ae5e6818bb74777)))
(br 89
(br 159
(pk 6 13 0x2f84b2f0901cde37761c010c8ae24d876d11c8de7e99526a4f29844a9c8de7a153ca99cb13a7e9965b88e862673c9e8e0165a3bd8f)
(br 95
(pk 6 13 0xdd64a5c43d2a84b72ae68051cabd978a423d4e51e27372ae0af14df3c7267a22a4d1b87239789714f0deec7f714f3dd33f11f5cabf34f67f7)
(br 87
(pk 6 13 0xf2aa4a428ebedcccac46cb474eb390beb1bdc373baafa8f7bbcd393a7a9e76ae53f)
(pk 7 15 0x1eb2d9d1c32554ed152ae3d064dae4d1d9cac35570c455fe7802e4dfc6f4f2ae2180cec6f712ae09716d3b6abdd1cfc5e27b0bb472ce59ee3c128c9787ef335aae3d553515a711c19e8a7255ece42249e4336760de769a3dcde35769f98c951b7166388cb78727ecb0d2c92e98287e8c7b3ba776cc6e26e1cd59d))))
(br 105
(pk 7 15 0x308fc6d1a46610b797f3fc7e0328d361fc13084bf9dadc026e525f3694bf8fe9c1afb04c23f32d51fc7e652de20d32449582a2263cb1d40a89652b46cb5ed1495c5ac2726b7a30d2d210da52aa24288e6a6ad82cd494b54ecf9590d903020b3182d7d1ded0e87e5d1110fea576e2fa6dfc22b5ef88b42e4227592bb3d7)
(br 112
(pk 7 16 0xc44b0f082ce69ac0161e5e6a321fd46b61e71caba234f4167037b9756256670b7bf6ea85a8f3c66c3d7433cca396f7d49f7d64d4e588a5582d3cb51d9fb71e2fcf31968fc57223a4c23795afcf7b03fe1d6c24ec5b6746612b968ed31b5ced1e56a474160595c475d1c748cafe379abf3c0c99ac97d3f9)
(br 206
(br 204
(pk 5 17 0x29d36352d4da789d04851cb6147e348d9f030d2e5391f3c9e0a82a703171565)
(pk 7 14 0x3093d947a6f71194648596de4eafe46cde615f152ae1a02c1675f698be7cce274127d3c2625cd8d87279692c2c2acfa305dfc4333355389d7d9d8558f6156525698135f5e5a2f362d1fafe7c5ac23f85a780b5454b51846acebe5acbe0abba0804e9d6d39be271a63256111934b636cfaca1))
(pk 7 17 0x1e51e534e345869d91a0d52d308428f05f57c6984473f2d309e4542d1bf88ef444ea3f06b8364ecf346c7ebe5f9b209a5aab8becf99444daf59c6631f22a2f9ad320635559dfc4ec20d46c7e2a5f46c0c1495d994b476344e5a66c216df33039b184ecb4cd19bcbe76614701f91fd3cf))))))
(br 105
(br 183
(br 210
(br 160
(pk 5 9 0xe10bbfb5394edd527dfeac1ba88142d451566ae2b7f9)
(br 135
(pk 5 13 0x8f4dc237b6948756f06f657f211daae209d9078deabe430e9b5)
(br 176
(pk 5 10 0x370976d1b55c35a8dd1b09221a12c3dc56ff2235a6b)
(br 178
(pk 5 10 0x65d30efd7653b46c8fe819ae3791a3ea2079f0ccebf40f93)
(br 173
(pk 4 7 0x573b5e43a213fd519aabcfd2d)
(pk 7 16 0xb867d275d33b1d449aee2e76866fe258bf48cd1f55f2ca0b824936b80d266e33753b1462379184addfede61da374e9b05a4ed0a6c8e9c5f5c685d946b95cdceae2a3e7e833126510f087974dd9255c6523032155f2232e6f58d7513a519844bf6753245df54e761aeb539193e06dcb78476173b1aef9d3b930ebc8ba112fe885184257839f))))))
(pk 7 18 0x21613a9e7c6be7634e1b417cdae2d2e2028d9433617f35da86a9b5f46dc64b058b750d37dee913af8d71b08b482580f7a73ae4fb937130a6d1b65fa042ad6fd73346584cabf9f184434e5e4ca4faff08cabe43d63d909a5abe61ea3e437addbff1d95504d746ca233a7d619b091bf9a89))
(br 187
(br 87
(br 97
(pk 5 11 0x23e82e1510ee3d96b7fd16d4564f6df144151e9555314ad87af38dfeb)
(pk 7 14 0x66128aeb2de0b1f04ca28f9bbed75bf9f4d6a282b2cb32cb4b7f6323a3e763e91eb0ed3d7238fe948c456b45791cfb2a7b6c9d2c193f81925a37c3dae2a28a8f94584fce31fa3947b6c3fac7d764209b223336ea278abfc4124fcd60e5e2ba5b52bb68d4263776ef828b1757e3da3f5f98d6dd13582944acd33b512f5bbe515f094d3c4315782b8aff5d5))
(br 103
(pk 7 14 0x5efa8af6308872a1635cfb5780f1ecdc8fe9db375e0a31d938b2fc8157559f43f126e5e33e167de947fe3c974c5054c5655fd704209b9744a895877fbacba62f6cad7a53edbce1dc4c2b795894d44371eb174ff7b951657b4d5ade04d9f61f9addf)
(pk 7 13 0x66b6c42b26e20d9cf9ec4cb2cfdf52217f84ce2526765f482dd7fc8841365b47f8ba0283d87fa52bf6f0da4a133fc372ba3c01ff6ada4a53d6bc1bc7ddecb297b6a577c2f2b5f5bc193ae5f91663)))
(br 171
(br 188
(pk 7 14 0x65290b8d15ede4ff1f8a78c2f951a94c67192fb1d1c4cc9574a3dc5e475ef8c94886b90a6d64758c577918c63021fb71222ac8fd947781c965421e4530f7ebc3a6d1e31a3eb2451d52fe1457f0e0acb710d4a578d3712372235a3fcd5)
(br 71
(pk 6 10 0x719acfbfc342d9f7fbd8e85fc60c8bc6a3b8d1fe4888d9f7fa6d68abaee179911a6df4cbe469994fd4b3efe717ea015d0dfc8084ef69a8ad5)
(pk 7 16 0xb66e26e0e96c2e8b2c167621efd5ed1e0eb15485a191f45e8b8d14d74e564b66e5a162a517f9902a7f47a2c6510d7328efa6fc65146c9f698499bd85c9f69bdebba46bca997e9ef859f3f2238fd3ed10323a17e42f37951d98e899f1f91f18ea1b45c4dc88f685f908c875c36882bfd5)))
(br 169
(pk 4 6 0x21ca8bd32634532671d5)
(br 135
(pk 5 10 0x65fea21e1c66ac8976c441327d78351c44d63ea271a3a89aada36d33)
(br 71
(br 97
(pk 0 0 0x0)
(br 163
(br 103
(pk 4 9 0x3abea25ffd4ad6f0642f0737ced1535)
(br 95
(pk 4 7 0x95bdc40cadee1d87a93521197b799)
(pk 7 15 0x8cda03985a7c68f9773585d1b09e11197a7c1accbf4d14066fd448a4d2dac3c8f8b9b5b8bfa9742e65157fa2cfdcf964a87b8f5b32f8b9aede18ab6b2b7ab25435ff6b08d2c8f97db8666467df59bd918abf89a6fdc4b7f0e31caa22f4d2b6c5d6f7108db85d9adee3c39a878dcbf8cb7c722b32055b84dc57c6606e2a28a51718fb691)))
(pk 6 13 0xe4433ed0474309953ed47204da87cab09da8a658396a1efee3012525ed5c5322e4cb70c9c28e036d5c64a9fd1d18a85ede1768b8916d)))
(br 188
(pk 7 14 0x1751079af2135b82e226acab17818ba31baaac89821bd8056f5c7f072d310dc4251cd3d8adec55db092c9ac25ba30b647e288a1a5a86af8465dbac99964cdae6abc6635516baf38f4d7434d42849c6955156e244650914787329a84af5f2fe982d53f)
(br 103
(pk 6 13 0x2fd799f7d463b0cfd9056b18ad77d67eee6a2f05355b0d8fa317992bb8be3e6aca3bc8fdf083599204a544d4d5f2fd33f)
(br 95
(pk 6 11 0x172de228cfcd33b3b443c309fb2d787e5b37462d434476914a40252b7b8b2c58ade52b432f608b89b864ed95bf79)
(br 87
(br 97
(pk 0 0 0x0)
(br 73
(pk 6 13 0xe319f0e0be55badffa92ac93f0267efd4c6194bda646e27e13253187e219848daf8ded0fe4fa3b4cbc35975f2f8f9fd1)
(pk 7 13 0x5b3b699787d47cb6dd49f4b467f0153a9c6e2ede960da2121ade3ad50cc3c7098d848c03c6d2e3f4415735ed66e27e1c39d583c03d6dd13dab72db40fa9bf61e88ed6bba423a25bcedbf097123fb452fcbf653ac7cfc5fa3b709593da42e2c619)))
(br 99
(pk 4 7 0xa20238cd5bcd4557e36a9)
(br 83
(pk 6 11 0x29316da9526cc2a2db66c21286539536c4996336112c6c3403d36c7e6625ed013c389b624d873b56d8ed3f66e22e19bf)
(pk 7 15 0x16961ba89e6b6d625d658befcd003e8afc94b057a5b55bddb1db37e1d395486e5e1346d325290bdadc4a75e6466a22f173a8ba1b4b1bfed51c173ea028e942f5f361d2cad16d0dcbd45c4fc254510cfe26d9854dc5e466eb72bd873875bdc4dc3f665d610971c649b4a47d46e668ad8716cf6a6d949744df85c09903d7efd445fb0e9ca126dcb0a596ccdae33219)))))))))))))
(br 187
(br 97
(pk 6 13 0xbca6168e0dabb859af2506aa3afc78a68e6676135f4f5d29347b07aca3a79f564bd2aa4dfe8fb942d58777c3ce3af17af9d898ad4c76a3e55e123bb23aa9140eeff56d91)
(br 99
(pk 7 14 0x9ef8b3d47319eea47cddb334a09bdd6c8a2a892e37084ddfd1709efdf847ddfc394af3db7157efb5466ef51098b1448bc3df15655fe1622fb7bb51e2beafba41f5727a5bac6971c5161fd2dd6e4855d2393d2e3c7ee5557b916d)
(pk 7 17 0x9e6ab2fa5e1a92f8ab25e16da369289dc3876533699276b5254fbf3877b0a98d63545fd54f61e552981a07b07993ee25b6c4a5e9e00db7bb5334f5277eb942aba2f88798d3efcbae97ba3954baf74776859296d807dcaac2e95af3b17031aa0cf584c03c7e2e534fbf3dc0d0a38908a25593b59c4a76c7c8b7e065f096daaa4d7291)))
(br 185
(pk 7 19 0xed84f226b7256d89c6bf5012ecc8453c2cc6fef6bf542ee58ac888d2c494ca7b694ad318b4b3189ca60afbdc7868ba3af978e967f7a1ef8a1256a56df875a32f177b29347aaa947825a6d16889edfafa78e8351dfc4ebe765e6f)
(br 183
(br 224
(pk 7 13 0xa554f49c974acf299882ca565d759bec44589d9d66a6cf9832be7a76124f7e5a0355fd3bf666f72f93e35d684431b611745d343cae3864974cc4595d660f0dbf7f9489f46d77eaff9)
(pk 7 18 0x79a081df66102225d7bb28c2ecd4f7148baa1e7b37f09a06177b9ee7940d83c45b43d56026a22ff368e8ca9b30ba5ef77fa60f4f0b8fcf5599c3a56d6f96804ba2e9a1e571c951bc5d7e8daa97fbc27ef97b484728e8ba3bfd587656fffa4fbf83cff1260cce4f909184c4f9))
(br 171
(pk 7 15 0x526cef7091d265d29ebb9fca4ed2d8f05d0cb8d9e643b78d1e7f1324e3a2b54473551c7e99220e132ca9da682ced997fbe95c0fa8485536f92acec741901bfc363a7ae8955ddc28d994d1778db2db1d759d6ed8e46d8741900d15db32674c9d8b38cfe5cfae3673faf225dd61b65d35859d6a22c5fa889afa8f4647975d9c60eaf9)
(br 159
(pk 6 16 0x159aff3d4f239e8577e27360bb89a2df81627d25f4b8e137f9fc1a240efdb4a63c3a8c068c84222fa2e577e8e67367fa7948fcf51e7dd22b478885612a43b7ee9e1)
(br 135
(pk 5 12 0x4c28d8adc240f0130805144e6f4677df3367)
(br 207
(pk 7 17 0x2fef473bd1d8d9d3c5f09b3cf9b2c837a3ebd1d64fc1a663f5ed709a6d1c858c0fac1f83175f007667cd9dfd79f07798e934f09342618c24d4feb335b6508a6f1e57e457194c7cadde7a2baa025577f48126bbbb6da8a58a383b20363791c2eacb23146df4fb77031f02594bc5d1d6cfc293f47172147b1a3)
(br 163
(br 192
(pk 6 13 0x2a81b0797e526e1cc63a3edfbd8d3d9d98c75db8f96c5f87812396ca53c48f710d1f2d8e9f4240da8bab0773212769e8ea78ed36d57491)
(pk 7 13 0x778f7170e9aed9f0025d3427de6c51df4bd6c22f65e2faa522f12f70bf8e369f178bc3a2e8ebf5d60f149aeb07910c277a3adebacab0153d5622bc4f58684ff1a55d29e2abd037b9da8a054eac2766a669f1fefe1))
(pk 4 8 0x35642708b1e0256e13beab66a3))))))))))))))))))))))))))
(vacT 181))
(vacT 141))
(vacT 131))
(vacT 130)))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3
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

private def cellTable : Nat := 0x1000d68003b9d875e000ea759d580052c00308e9ba5000c73a2e81d473e0019d000a139ae640037a000490002e392e4400120e3b8c729c5800579c470ce5b84739c180062400110dfb7d0007b37ade40030e000a90002680089400458dbb6d000ff80010400010d9b646d1b136ad81b86be001e06b9ad372d640015cd5b546e9a9376d440023e00160699a58003cc001560007f000ee80020c0007e002206799d80015c003f4cdb346719933ecc1a065e0015a65995342ca1a264cd1b246919134ec81c063e000e9000ab80075400360c5b146318931ac440016a0013c619858004840010a0007d000f48007dc0004cbfafd000218000317c5ecbeaf500106800821785dcbcaed000fc800119745ccbaae460171302b81825bcc1adc6116d30eb640034a001785a9698005dc0022e000f0599652ceb216858e000cb000612c2b040036a001965795d8002ec0036e00050569598003015855cadaad0009a2aaaa15c54cafaa4589512d6a818e53e001c5000d529aa6400244a5a95000b780067c0029ca3a8c52145292a24001720018100046282a01424fe000e64f93d2869e4002360015d000f580012c000c49ba6c4e135800151344ce00211000f88000a1304bc98a5c4c92d8007d12c4ae0008f0003b8000712849e001ce499258007792448c94a444a9212729013a47e000cd000d48003d11c46c8ea34479192768c4002ea000db000d922a8a11644e000d9000458007640037c87a1c4410d2228611242e00163000648002490841e00192419052128210a40e000bd000678004bc0038e000383f8fd800708fc3ee001ae3e8f91fe7c1003dc809ed000a980073400224799e50007f1e2780f43bc7a9dc408ed22e7614e3ae001c90002f8006e8e839e00019000f11ca724003cc719c5001021c2704000c06f9bc398dd1d26e400142001a7000431b26c0da35c6d9ad0006a1aa6a400266000b2348d18002b4002fc6799c340cd1a6664003420010e328c98002c4000ea00052318c5800688c430c6398500052182600c82fe000c50006817a5e4003060017a2e8b91765c0be2dc6596d000b580031c000b2001442c8b18001e0b02bc5995c2d0ad80051c002e20006d001008000f0a829e001d2298a5152520aa28c5594500069142500ac27e0011d000858006509c26e001382689913a4c40029a00198258958005a09424c4b9242789116a484002e6000e10005b8006308c22c4691423889800564000ca00031000078000788420e002170010d102400821fe002230010e0fa3e07e1ec428f5000390f23c0861de00035000f90ea3a4000dc398e41d87180028c003b6001ec1b86d0de360701ae001301a86910e3408819e000ed0004c8002006418c328c50009f0c2304002da0013a1785d0be2e06616e000bf0004a0b22c4001be00148158550ae2a40026e000e5000278000b85013e002130001009a2604e12e002290000a092244000cc2388c12845800094000d421885000168000d8400fc2087c1103d8007583c0ee0019a0e8390a21c0520de0009d0003406a1a400314198640d8310a6184001360005b0011305a164004281585500105800014000041384c0a0250521202e08e001e4088218002782007e001fd0003803a0e4001b80d83407819800704003a2000450003d02a0a40039409824058118005001003c0b81c0600d80059c0037200097000530120400a01c0580c0300505e0205a00c478043a801

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, true)] (rootF 4) :=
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
(up (br 84
(br 86
(br 101
(pk 7 15 0x8fdf876d53f091d2ae44f3a6db3cd7cd65f0daec88c00efc3e06066aab7ef33fce13f0fca56db2b5a4cf36582238d8ec1b676d97d9755fc491fbaef8554f9e1b24d7cbf0b64991e4995756582ef0fe41a4c36d0bb2c30513d58091e6d088c9a366d034701981a025b03e6d6fcd2a8a9082f0fad7a8999bd508e06dfa80b3cdaa8a4d695d)
(br 99
(pk 6 12 0x140f456260ec93aaea6cd5aea861ff23ae326c10bc31b3cfe2647c1f314abf0e40e47dbf299a6cf0319f09b07e63ed9ebf2eea8ba1cb3faf7)
(pk 7 19 0x3670b5802fe32214ab4e3010d2dfabf3597fa5d5dc2e5145e3dde756b954ab5c3600855ae0252ee85c2f9b15770b9a002809de569904a1724bcd7ddc86a6a7052d3e66d19ea71f6fdab1e9a04afad299955d04baa3c360bc25ded6548f4d5451c6523b19501a4a0f544e2e9f1)))
(br 101
(br 114
(pk 5 11 0x3cd25fed50fced711b1924b7d49331ead1b220d56231585dacda49c964574d6eabf)
(br 76
(pk 7 11 0xe63dac85d97cc91125961922be49244bf771d8913fe2b1e65f924565457046bbb97ec8b19a4c7aa3f90648a4e0206becccab425848f2fb7e2692b0cdda39921364b5db324967b216505ec8accaadf303f376fa1e48acd25aebf5d)
(br 78
(pk 7 13 0x5fe51332ad0bfba950b867efe6554bf79ed8011b0d5a4223a4c8afde8b8eec2b66a17652ffccab5fc42e2add21709dd0bd9b6c8e776db7cb6ef1222c248bde4597fbe394aa0b6d6f7ca6fc5d0b9beca5f8deab7cd748ad2a8ab52aacc5b43c916334b54362ad36a0d2701)
(br 70
(br 202
(pk 6 11 0x2fcce57c31343b536a8991593524bfd64523e1354cf553ff19dc726a8765fb7c742fff60f9fe07ef)
(br 94
(pk 5 12 0x1fc8300546290a025fb35456399239067f49834d1b28aaf2bead5)
(br 194
(pk 5 11 0x4cc35155791c3a076d543baa2bcbdc75cad99f7933d749)
(br 196
(pk 7 11 0x141f02aabdf0ef9f826c90ed973e53ece37c2a9c53828e594fc1cb3f50df0c30180bd4a7c063eba6c2aa87fa3bbb5a391fed62ef51bf0aa747df0ff49ba80cd1667410324cdb0f06d1d3)
(pk 7 13 0x3b8557a987fbf43a2b3bf522a2e4d02647bab3d55656ed09aaaefca3a7be1fd4f9176f94f03551b88f57b7d4f8fc53436fc7eeddf4d0b240ddda030d47d0ca653b134147fbf0063fdfd30d23b5f06eee7760e18be41a4d30ec4cee3f33a48e9ddae539289078737ddde658320e19da3e61cef463bea39)))))
(br 94
(pk 7 12 0x369fe35a660acda5341f4e7f808cd6b5dd2ac2e0dbfaab33042e91df9fd1802690328c05467f8a9e6dfbfa4cdb0a8dbf9e692956023cd25ae173fd18feaabce67aa3fcf34ccd9e637a67f848edb07d2624a9985c8e49b6e9d18af5)
(br 58
(pk 5 13 0x33829b21c9aebae67c162e776b48726b0ea333a02052aa49d1826603ae8b9ffccbf)
(br 186
(pk 7 15 0x26e50c955443aaa26e267611de1de1c34a8dd77c3854603134ccc464891d34530ec1da1acc89b383f62329f0feb33f2b06959913930b8ca53e49ccc43d7493dfa42e5fbf09373ddc1da8cfe299b3f93588c0a53e55ad6419fe4acc9335397e7f7f8df4cc2796abae1664ff2fe4e6880a680b5524e8cbf3f8bf0ce5d8f3f89a0a419fd88d6664c1)
(br 194
(pk 2 3 0x1efd765)
(br 202
(pk 6 10 0xf2302e0567014cfbe33f7aa9fe07c0dda1db545992c28baabae483b77531c94cce821ca3c923e32c5d27ef0720d57a9b543b1d)
(br 90
(pk 7 12 0xdb2575010d21db54146fd6d96192be6566876d5eafc2de1340c936a9467f5f28faccc6d43c154e046255aabde260aa72aa7f46027268d4fd69bb90f1a49a3f8755528cbbbf134ff3321ed69fc7e1740cfe93139241eb)
(br 196
(pk 6 11 0x69f4aa57f52c39f9253e10b9b3fc9072430370829fa97cdace4b7e1e4924a450f6b43785ea193d68cdf6d99c361fe5529f73f50f20ccb47252717)
(pk 7 15 0x156a66c1ba9fc1cb6142ecf885c28978673550d1eea135dcfd54cfa686743dab9f4ab4675cb17208268b1ca1707794fb2a7e82ae87f3a99faa70bb2b6ceb02bb558b9611bc900cc3a4142f6717ca0fc55a9b173b406ea8097f364885e4b29262ece19b25957ca366f57f8cd9245d3766c10bed64d778bb341590c322e1cba8f800e8c69ca4d43ca7e2ecda755df))))))))))))
(br 81
(br 177
(pk 7 15 0x88cdbd527a374bbb5879aaabe6f6b74d19f885daf465d1350b94a788e5256bbf4d28b62a85c035f136adb310fa378ba4d75549143ce2f179ba40d6a5180ddc836b4985718031370ad6af16bb3f223bb89)
(br 161
(pk 7 15 0x6bba43b598de7fe3a30760dff868d0cff8ca87f652bb602a4ac39a28c55d4070d741a92636a1d1c2bdc0974c3055d23f86930ec6f36ba50e9a0522e8d664dd52480cdee91d526182887749526f90ec3fe8dd247773fe3f3)
(br 186
(pk 6 12 0x1db2e781d86f1ed78dd222b67a7e90e7fefc7fbbb2a4c7721de4830a37f9edfaaaed0cf2d61df52a519b7dc3bb503b0524e3c08c7f94d)
(br 167
(pk 6 14 0x7690e1abac7d1a022d369bc9ab537e8b5ab42609bb8ab4bd6cc49b36fd9e11dd6ccff67f73f)
(pk 7 14 0x99e3248e84dd4cf755d8d592ca22fd472bb8f770fca323bc5dfa9062ea1c93b332b540acbac25356a005ce13791f013bbbcba6b0e5fccf0938477f713358fddceebf297de5618920335e79b68cff3f91d6a49b3328ce5db36795358a80177654564da3499662a7fc7bf)))))
(br 76
(pk 7 16 0x10d063c550f0aeb6a8eecac1f9a90722db2a552cc2f4ab6a473cfb8f343dfd5464b28b62a5451daebe2cd1e4745c96475ae92485db0b19dfcc8a70951dc6d97cc8b6a2cc7c3b430aafbb8e5fc1bd74ff6b4d35bb925ae9cfe8ef15a96892eeca7783c91c67131f98e2ee2d1c914c677b301b5cb6057bbcdefca529cac5a45c8aa21b24c3b1663fd4825a8ebf)
(br 194
(br 186
(pk 6 13 0x497486ce91d31e6777113fc4375418105aae3a32a2ee8e20f554fef782f71adf6a700515e343dab51f948f65772a2c8bbfbccac6d6ce45161630059a14a867c636caeecfb5)
(br 204
(pk 0 0 0x0)
(br 206
(pk 7 15 0x1460fb3e865594144030de08377edaec6a70e5947d0fb9664399d5e1f0cfee8ad8cb60096133ca99f0f94b66175814221c81c8b7bba421c2b3fae1899ac647bb5ba4df82951f1d00d82e9645977e11e865b36a1cdd0cc2fbc0af7bbb591f5e1b7765168ff5)
(br 196
(pk 7 14 0x71637699455aea8b03d8323caa82aef18ec3e87dc920f994dfaef3f552560ec3e8f01a48543a31a7c8f8dab4e25551d63baaabb43cfa487c3fcbd407657b91c78f7cfe44456cfd6239bf678771f9f1be9)
(pk 7 13 0xd50ece981053060a3a7494677974918b05ea1d61876dfc58e5941cb2fec66e3245511f937f3f4350762aa8c098d46142f65d60287655a67d1c3f66f259abd9aa89078c7f11559199bc5bab50b53366a8f19550ec15e4722604c556a148b599942aec72c1a08e976131b6ca391f00bc468136650b4e671b327c27e3b33f0416c72cb0faf7)))))
(br 186
(br 179
(pk 6 11 0x1260ff4a4d1974a343c8e07da3e905f2156fb345e657f6447682d1a499f181a7f23f18edc6cfb5644555166f7)
(br 94
(pk 6 14 0x1485d2005dc5a7d94f448f5faa8468cef51045da5254a33f0b7bb8860aea05d863c5aa8947dc443edb9440bbe2243b061d02afa9d544dbf4ff)
(br 78
(pk 5 9 0xa7be7f52b6cbe11ea50a1cb6cdb6b42f61ccf94aaa26b47)
(br 161
(pk 5 11 0x51be5653e018a94f898572ba48e7f03b24e8c14fe51a027f05d5b1e361ff2f7)
(br 87
(pk 5 10 0x23906528f2841a8f13eea3626a8ad461cd5ace4785c9befa49aa2d004b0a2f3326e5)
(pk 7 16 0x789bc531378946cd78b79067f1fc3e57c887b6ce1926ad6690cd5135d4d7499455a0a36b3204e4ba5bf1f41f46c72653a5e44c44cb550d9d23e6501eff7c93a33aa6e8e126d5797489da9944d29136ad0168f3c6aba47d0887fca02563c50a6e8133851a3ed4ef368b91ecfdf23c2e2ebcb3cb72f7))))))
(br 202
(pk 7 16 0x1424337de64cfacd84ee87be26146bbc48fac264d1b0ce4dd6133980fd1b19fc8fac9a7f5526511b6b8b6178a86ed49ae22cc2f26eb453b43b6a87699f61df0b0eb8df5aa32432b18fe9883f3dc7223d24724567dac15be14b2914140c5a3e01b22c63cd5414723c81a4eba604c17b8efde29c90e40d5345411d)
(br 198
(br 116
(pk 7 16 0x54fea3799015ef61e8de25a00c935aeb45ae2086fba3999e64472d6d91f1717ad551c636e66b3147b6d6952e8a3d3e2d3685aab48e386662f544b605d05cd2d67d16ca6cfe2ad6b1bc551c889f533ca2d9b5b60d1b59c1184191cb4c6474cc3b6bed857682d2f80dae47aaaa34e51b5d6af166906d28a9556328de25ad7df1345d3)
(pk 7 14 0x3df2424a36691d6a7f59848199a9253aef53a8cfdf1b110de8898113de150f4f88ac6e8c1b0a86bb330931cc06150c4d791cd0d75ef13df8cabac8b4ab502c9554aabcfbc0bd5a2695ae92111d1f0cfa4dd50c13d3171bf752f8487d6b277c322c6875aba61b287fdece04cf3f9eb31c44fad19fdd23b))
(br 182
(br 121
(pk 7 14 0x4d4da9611b88153edb0040359ba7defdafd1da866c41dfa4c2f091f451ed802b38b86d468d22d333b5aa4df3bf37f0d6676a1ba89849bf820dacd0424ef52ed3b53b0a3eba127ef092d42b382f15599174d669da1bae8baeb0c8b02abf6b50a3e1377e5ab2b1a18567df)
(pk 7 13 0x26c599c7e678515133ca91d9a0a815846e029de45f5cc65214568bb7d191c8304d9e54130edffde77c26706e3b433df4ecc6ffe560d531069a0bd9e0286ee9a31f5553a69c58a31520c06e966efd4cfe261508988d55b3df))
(pk 7 15 0x67b74ef0c1bb5ddc7c7eea2d41a9991f3e46eba60158b45b3884cc5cd859f9f4dd0c5fadd4ddae45175a55a8fa1c799f4dc8ea7ac4787f0cef4e8c8f0043ad7b53ba17472991f170e9514f91c5a8737439dc36132d76b0f88bcf50a14eea1304f5d3cf8b32385eefac8f850ba28567))))))))))
(br 118
(br 194
(br 115
(pk 5 11 0x48a3376bed4f64ef7bc8a0cadfb7bd9c636dd1f5)
(br 196
(pk 6 11 0xc677b3e3d51a337ec8b5baaa38e450cf8fa30ef8ac43bb59f071fcc8f6384fce93ac8b5bbd512a0b78ed679aa3b62d67)
(br 204
(pk 4 10 0x5445a16666b56faa234a771c93f3)
(br 68
(pk 2 3 0x457b328b)
(br 206
(pk 7 19 0x11eaa8d32d3a0198e61a358da2e71469d5ac690e3f36b47cc8f0a5ad4ca1bcd6169f4ee36eb7e25efdbae7c7a71a7d3b8c0cdba80a8c88f1c5a523e298216b3c2df36ef931c542d1c9c4746d294e8b7ad9)
(br 216
(pk 2 3 0x2777e8b)
(pk 7 16 0x165b6a8ce99e6719c69137b39f1ea88b23f4087d9c1f644698ac812452608d3ececd2049183011b7335458c69a3c7f32a22338f557cc7e3341dc5669f4924602594334fb3a4d1f9a744092293e7071d9e264e8c715547cd06cbf63a2cbc56afda773cf3c7ea18c4ff9d19486db1b4fd1f9a746fec9487257584b4dfcc26ce0cddb5d87d9fce08742671e03f3a3c7f28b)))))))
(br 196
(br 206
(pk 4 9 0x134e56d777ac835e7d1f8da7c8b64ce39)
(br 182
(pk 6 12 0x11f46a8edac9e2b5cf23da5f21fc557cfc6c2c0bc7b580e8cdb7fc731c7e1d45c6dde08fa31b5ab1f1e7da5e0e4a6709362ed2b4bddf55)
(pk 7 16 0x31ea28cdff21bc90b8c76e5185f06c38998716c136b238d0221d0ca8c19b8c3a6a33778a889ac46d6c2e53ece1223e9355122d911e2d3f9e6bea7688da3a0fc6e8d4e6dc1d93bc1e19ba05017dbaa831a45b6711b5f6894e87a33fc58f1a305a811c66e7ff3253fb6ce39)))
(br 198
(pk 7 18 0x7f5388b8b7d51a6b47a37b41189a1b26cde9c45e4bab5c5a82e9b89a2fad66f4e262fb451efe450b47f750cc777ec9de26aa2cd416937665227783fc960c5a9b85a9aa88fb6445d3a2d3f8fa1145f30921bba9e74e076dfdaa8035f7535d1a3db6519fd1e2d1fc73d544c9a66d18d77c1143e35597f06adba3f367)
(br 186
(br 204
(pk 6 11 0x23c1e5145e8c2222f460995d7e4f2866db21437fe0b7cb2a6834e6dd1e38cf96518b76d9c349669d17519b)
(pk 7 18 0x7f3691e36c72ed5549a31d8fe9d6798e7f695551dc12494d33c56ad29b453347e42d4cfd3f657cec885f79a35abf9066d4e8e764501b2b4dcfe4195c6a88fe0367aa22a3467f155f3f1b2a221c1a8f66b580e8ccd7fc7b22f82dff98f6d65fccf45c06877b68bb5c698f5323635f6d511a435669b7071e8d9c36aabfeef))
(pk 6 11 0x5aa34b6f9357c2947a7429338fa8fc7bf65b67783e12df1345267dfb277b6f9c3fe3690b5ca4533a37)))))
(br 194
(br 196
(br 114
(pk 5 8 0xf49e73c61694ab27b3a3d5a42f1b8796495aec6de32c29d5d51e384f6b5d08a0c9)
(br 206
(pk 7 16 0xea8ccd67aea3f1a752941011ccad021f4460a8b597b981e52bd07419a0c787e23ba0b6531e0b752184457b819eb6536a1c28867e479061acba806d69d75009b4168710c290dbf05c19db9c6b0a1999f3e0b48ba3b252e712f7d93b46b74814f05828173e1a0b5de3d6b7145)
(br 182
(pk 6 13 0xda829d31f99fb7513b05f33f03b6fc6e0a49c7813f33ca1a4f1c2d4f6b1669d63d73732c7e695c3cdf84cbf6eb550db9d16ec9ba1df56b169e6c384c19b74fc2d7ed661d8fdd6ab9f)
(br 85
(pk 7 17 0x5e5d29c6d7b34e93a3643005e0277950a94f90b66f175376545533c9f1cf94165db36b4c4623b5a2dbbc0fdb3ae7386eea0bb4bd5198dad598159f7524cef2a0309e77e50992568ad70bf1c3bdaed6893b4bd017298f8cef2aa3f31eb5ad77fcc78e166ba8733a38ef2a3d9d13a034aa4fcb69c88b31f91c5719c4794c6155df26763906031ed1eb)
(br 184
(pk 7 20 0x410551aebdd8e8f1d8efc2b9b8dfe7dff6b99f7fc5e52519fc575a3dd718638ef3f9103b750f86f95e81fadb6b8b4179f646741fec20a16817aa3f3e5d8ff38ffb0f1986e813619b8772dc69d40a6f9f0f537157785f988f6e84dd73ef318fb62d9d4199179a2c056783ecb7b7bf43c79f13209acc131b82d77c60bf32cccfcf830e6f29bb06fd87c3b529ff4f)
(br 74
(br 78
(pk 6 11 0x3fe126913bfb836035d0fd6b4cfbbc95acde9ad76b1a3dac4f4ed91decff52cd265447e545)
(pk 7 19 0x7ec28b5642557ad68a72b16b186e73ca083c672b15694934aa9d1cad2aa7455671f640dea053f168939bd0dbfc7ac3d4ed90ecdb1eb4a7fe34ef73cf5431eb6f58f6cce79f2567684faecdf9e0b3ec7e2d0aeb0fdba0b2d4f5d73e820aff9ccb252dd5d84c166b151cd161de7c3ee564ac59809745a23c15df1bfe7305a559de7059d91f8e6d682f3eb4e3d7))
(br 217
(br 169
(pk 5 12 0xff8a120c2267f341756ee7c8a0a6b4dc8a87)
(br 222
(pk 7 16 0x16b6c3c2b5ee7b8c14598b765bf16b5bcf3e6e0ee04166b6381a138f3d034ce13ca1553a0f9d7d859c72920bccfb33b3f2a77b9e6c70199f59bf2959d39e9f882d1b3e41db22ca94bc1bd5ff)
(pk 7 15 0x7fd94e23244cf153d520b6e8546c6f711b586b742609bec7e068ef2bffce2796552f7fc28c399d1b644ec163350bf69be57ffccdb29dd71de53a811744fad401c14741e45516caa26ef3b2d64f13f222d2cf56d8dbb24f83f6145)))
(pk 4 8 0x13ce709ceca505a2de7ff))))))))
(br 114
(br 101
(pk 7 16 0xdf99cd5f0d40f19d4e861d4177471e2cf494b861f25a45264570f0c8ad236d74ea4a4c9d5a526cf9848a5a4c9282ef6474de01ae452f6d659e732955e92156dad2bb87a7aea8c51ae946cecfd603e94576db33ebc8782faf3f07fcaef5)
(pk 7 16 0x4599cef65a5359bd2d46d2e7854de3acfad7466b37a5e781db4a80b1a8d1c5591369462a7fbd378bcfc2a179fea333c3c2d519ac8e7f8a86f5d2977ea9f43ad29cd0f2184d04d5eb5fe443e49145a58d76c9b))
(br 101
(br 187
(br 181
(pk 6 14 0x7701c33fc00e1e3906a9979a1b5576af2bda7cbb381701cb0ea08da7ae8df2daed8de7460e80de6bbb5)
(br 103
(pk 4 7 0x1552c8d734e365df43cbb4f)
(br 199
(pk 5 10 0x86390eb9c376ea08fe20f552504568376519a0c3f33ceec6ad36f9b7cce82bb4f)
(br 176
(pk 5 11 0x10524aa9de1a9072dbe356cbbb7d07b4df4145233339146d1b036fd7905be7d9061abb)
(pk 7 18 0xc8367eb27642b0460320cf5ac6b67cdf6b450bcdabbbf7398d2cffba0db223f7ed7241b3fd97700dadde1b75abe43fcb1777e06c72d54bb2596ab2a280d19c32190677abe487fb2da6dd57ccf347dd87991e4182de68bbe7306d756a7f5d8181520fcc1b0103575bb65e47c7740b3fe61d1bfbf73f69e61d21c0d640ff9ac86c1)))))
(br 103
(pk 7 15 0x6b4979b6d94160b6c7dc6f01eb4900daa52a4a78de0b49eaf3aa882ed004166977028264f1c90e0bdae4fea594585e91165dc2a94165b35a3c9f943502ddeb3df1acba37eb85e9e7e1174b7d5e70f)
(br 89
(br 175
(br 185
(pk 5 13 0x3c0ba082cceee2ab3e6d65900d6a0b59456bdf555babb)
(pk 7 16 0x18e524ed0347349a6e036a8eb3c1d6fc17be6f8fd9e00b8024a2b3ea10623a7b840d6d81b7fac26e8fd5695242b3c9328f37e760db224d0c31c2059b4fd374b67b3f980af3ea39806ee6d6948e9446d70b6dac5e2be1835bb7605bbb6d6620f59a5f335d91b2a06a099e15455f36b7557a0f2d2ca83ecc752231c99c36675a5a559b3dc2dd15df45))
(br 172
(br 108
(pk 4 9 0x36bd283922d3eeecadb32287a480369)
(br 85
(pk 5 12 0x7d4b3683e950ca27086d2203107ba6b471e8e645491b485bdb)
(pk 7 16 0xd078e59f0c1f915bbbfe43a106399b41ef3d43639f3a083ad61a35c1af2b539808de4e64ac366d3fdf841c1ecf654b86ebe66b91e41eee488e52f22ca4087acdcd5a7d2f7d079225b3cd9e6d6b37e31b4d2f584a0e9545b9d1ade7dc95ed850fc3aea25e0ebb9be6cf7cdce82750d36d69454f0d870e452cfeb50042f488b4a44ab5e43a0bfaef9549)))
(br 181
(pk 6 11 0x2581a0f0bd76b565678b5bb004de2a41a0f8641e009bc6d9e77150e9cd253c864b154f49b3)
(br 176
(pk 6 13 0xfcda9f59e08c67b86199e056d8015577e7e0469dd7ea8ff8dc303124008a9072d9427aa3a2280c11893ab5ea521b3ce12389df337abc0e08dfa4f68687dffd24ee060d223bb)
(pk 7 16 0xcf4786c0c130f758062bde183861b3dbfd66f3f6e81cdbf09ffc7faa3a09904d4adf868506f8f6ea0f67c38235b840e4dedfeb8617b547ff5488c77c9ad3acf9dc7e072cf036aeb87766fd04268657acd69d6aab6e48f3ff1fb2a59253eefc47029bcfb6d818d50a1ac1ecf8610f22d7ee9d05da432b22b49fb3d3e99e11c3670af673d8776072cabb86ed45f3)))))
(br 75
(br 199
(pk 7 19 0x218555576827f368016d9ff1b70b186f0baa385336fd95da7805278987d33366f36ac8a96402e0535cdbdccf046df36d9399be3f988e0f43c367f1f59c3d0e4cf0d555de0fcc6f005c87d6437f826d56b379fe2f1c2dd36a1e6f11cda6cff1d)
(br 141
(pk 4 11 0x674ebc5c2cd07d239270c3e8adfcdecf)
(br 208
(pk 6 11 0x23869477643ed5db0bcd53edba8203e361a9e0050416ca47f339c1e0f93c391f7775e1a48bd511e0b75770f0efe65282c371fdf)
(br 73
(pk 6 16 0x1060fe267fffcf48321e190d9e4321d6719ec12c93c344384c1a830f04f82f1709b51ccf1d13c11b563c1d67924ff21e19b1bab34186a2a0b1b6119b1f)
(br 176
(pk 6 10 0x99cd3e99e0d151f13b0e7ce1a092d1e046b36f3f9ff67b39060e6aaaec4d5fdc3d66a74ffe6af496b9bd5)
(pk 7 15 0xab3aa41e3fe143bafee9206f3624364d55924a5e6a1e67862621a3c9bf7d5aff3029e28f1357ef8b292af6e82917547436592bd15dd3eeab7c34eeffdd83a8f11e45130ed98212f54018f23b74548a152ca48d26c16f1f307236dd03a145e22a396ed9df1f))))))
(br 117
(br 184
(pk 7 14 0x3b8e4b327d839496ad7aec0fddb2952aa4d9a78cd9d35467d52f39920bedfb368b670f739c3919df6b34f1312c97b600b858d3bac57a4eab5aec0573eab59f6bbe158e9ae8ace78202ed82d3b9abbf3)
(br 206
(pk 7 13 0x3f5780679899fe3fdba7f0c1567773bbedda67eb77c8708fd9f58340e9cc8a3f593bb7406b277081e3846c331c95e2ab215d6f31f95e2bba036706e0bed1f0b2cf1e3ec7e81f30e16bc7bcc076a05efcb3db040183e7e135794ace79f68930550d3ec529060373acc14f)
(br 186
(pk 7 16 0xeeff8743e15ad53841550cfd76db3fe63d53229dcd13bf29bb19ab2cda5a4142cd513d953b0787cfd9c39936a582fb41f84e1bec0aa7d8762b0964993d646ab482b388e8f098762b009cc1078dab5afdc6a850d5dd3b9a166618343e4b9b8397d92c3e1d93f7ecf5e3ffdc8a13e043b22bec010510ce6c85020b6567c369cdbf004ca3e9fb38afffddc1)
(br 191
(pk 6 10 0x8add3ed766359a741f8ac52b21ee1d83eeeffb282fb6bc4f4ebc9f62add16a830d597ba2b399ddbf27aecfb02e522a4c1)
(pk 7 14 0x50ed664706aedc2f131e69e26db352c296e10729d22da59ccd5a5dd25bf23c1cb7edd478539897aa1d98aacf87776f2dfa4d78981f3ec676b3ec34e666bb8721f018d94a935e19a0ff739876df852beed2d6524fd3c0082a9f6dd5dc566fd0c9daec3b8f00c995e55daca7c1)))))
(pk 7 14 0x88dd53d3a35d9416cd5917a3d7fc56cf1becab36d807e7225de7fb8393d21c16929d4b3fcaae7f99915a8736fb4ab36d94bdc1631f77fb387e1335238f224578b6dae926f4e9b00bcd4ca0b0b60b79d562b43de883479159a441ccdd4a86bbd156dc56ff32b5adb4e9b1adca6deeef))))))
(br 122
(pk 7 14 0x174bb61c29da8a3bca4ba5db0e20cde1da2b43a35aa43f2cd0a1520c143bd2f7d9ea35dbcc345ea15650aa1f576851e327d912e9959f645be96ef0be64ddce166577a8dfa19b416b5156769)
(br 188
(br 181
(pk 7 17 0x12d837fd9f155a343de2034ea52f369bcff5ae781cc8f8e5ba0be4772ef92a1771a55157938b3d4667a8e3cd8830fa193d9a2d8a9b42bac034b8f06b4787e0bbcc73641b46a718d952c720d0734645058bdf02bcdbeaab3e21d9e02d1a35e6de418aeb3f)
(br 186
(pk 7 14 0xe5aeff9cdbe6d57a3c14c67fcb258ed7d9b77d0fa30ca4191cd9fde53739b3c34b2b3ec877d4c86c369ba59cc3edab435ee0a00a5efa1f1f6a5a97546579fefe1963c4d37279b28f195)
(br 201
(br 203
(pk 6 10 0xcf69f20537557f60a1ba1cc17b2aa82ef99f215aaaaf2182ef81da6ecffdb5414af72abacbb6f90dbf08f76b23eaafb)
(br 204
(pk 4 5 0x21b54df6dcb0a54f5dbceb)
(br 206
(pk 6 12 0xa18d5667393ed20e5959f0d53a5929594a839b5069bff227f3f739c4368a5c66934e8aeb)
(pk 7 15 0xb3794b0aaf7a34e8feb2d69db19559e7c79637f4e95527b1bca231b655b0c143b068fb4367c7bc9b2aaf2831c9198dcdca64833f82b3c55e5371553696b31650cdacc720a1b004a955f31f6a2789eaaa0e7814d905768d555f7ce233b2bb60c9e1b06a2db337b58fe547369))))
(br 206
(pk 7 17 0x7ac7c47bed8c5a0ddf88567d834590f9fc4bd0288c8720c1f796fc872bacb296035992d66864f0cd375a63ca706bc86a9665d7163910e3c5a1cc296cd9e9d1fd66b59e7dbf4b3358e2c2815ceed59275952c73ba3b63c59cb16a03ac1feb6fc6dfebc96cfa2c1a80c159aeb45)
(pk 7 14 0x2fd4fa1cd375da1593336835bf7daaa153c2cb5e3903e397fd03ce3ed020a52b29140a87abd5596b24fad11f76406398f13c6905b95bf4dd910bad999612f1c9153df625c79bf3c59fefcad29d176b2fb37eb3e5aacf2a106034f21b7ebf53ab48aa7d2caaab35de7ca332b6caa7429feb)))))
(br 202
(br 204
(pk 5 10 0xcb33004307672d3c01a3e87e4e679879e6bf58279de34d9a065a747569)
(br 191
(pk 4 8 0x6f8ff1a775d376509f19cb)
(br 76
(pk 4 7 0x1275d029b803df6b7fcb69d65)
(br 212
(pk 5 10 0x26e13650ec10c3bc8e5eeb2496bb3dffd66eb2ef9fb3d593777e585)
(br 172
(pk 5 8 0x992b10fbe9611bad2c28132fd8f824f85ad04373e4f)
(br 201
(pk 6 15 0x13e33233405fb835e524c0f4cad871ae6f047aa598670c2200ecc92cf3f13dbeec9f08e6cf8d155ffb2f906852ab9f1e9f68d1be153d9f8267c0a737ec926c0a927e3b)
(pk 7 16 0x233303ca42ee43469aacf46a4c066f8f0a3bd1b2233eaaabf3cfb028767e198245ae27d663760784ce360e6e0346f2f58f21faf21949bda51eacc3fac034f0acf873018286ef8926ba48dcafdf4bd6772bc7eb34b6f854fa6457a7a0b7c6ab0e822d3551a2d0aa9e5f0925be6fb3c2a97c3acd567b74a5bede6f86852679f19fac374087e543d6bb36f1b86bf443cfb7e7d)))))))
(br 86
(br 204
(pk 7 16 0x8acbb335a5b60a3fd0f1ff5e1335d67ad26db227cd8b2ba02f8f1b1a89f5a6025aa9df1e6ba654b239feef0b767c8ba3615e8650bd69055d8f23eb1be6de2fe175e8345a9687a55cd12dde3fabda51eaef9204ef69782b6cd8ba527f1fc6560527ba89f77ef8df41195b6cefb495)
(br 105
(pk 7 17 0x80c782976c91fddf85ac6786b1e2db4a27c66b859eba77847e9f0b01238bc30af34e1239748085ed691fb9dea76ad364791eef6447e93b4a36ee0bc3a1f41809fd2625bbbbda50f5beddb2ba53e47d97515b3d1e478749edf838c1bd505ec7d48ac6ddd26b283b64aa36f30dc70876eefe778099e367f770bd244fae9df69)
(br 97
(pk 4 9 0x4b3bc1feef7ab5f21a8dad2db)
(br 99
(pk 7 15 0x6d9e43d9ed290677808195bba2079b5db22d6d9dcf47db3f18db8f2ec0a1f69102aab3fbb4f8504cce76414dbfa59ce771f64f799b06d695d168bc8f1b4045a7fc7647387e9b7b85df133414b3cd745b65b66d8502b6ddfaf9)
(pk 7 20 0x3227f9be27cff00406f1319fe87c0469f778f36aed92c851f9de3fc7fbaf74b0d402c7aea1e419ff67cbd00aba26695575e364ef4043f5ad6bf74943c4f81f6c9de3537cc2b1bb3e85ef140567bb56a4e69b2cbbbf9e61b32ae99ed6f101c050f3fecda48fdb)))))
(br 81
(br 185
(pk 7 15 0xde7fbd1daea035d238a8e15d88b3e3cdf9bf2a7bdc1c87426ead5357182eb56ce5b3525ed5467cfd1eff85aee459facc8346c376ef87f6ec6bb6c99105e6f7ab53a9268f2a3ab3f4dfac82efb5c2d751d618e52ab5d748d67aec1cf5099fb468dc4b36d9def1169ff0f)
(br 199
(br 87
(pk 6 17 0x3f0b6d1a418695ad66b280e8c8e5b63539066d647b9fe7e132b8aaa929600a1ef44cfbb59272a6f5d)
(br 133
(pk 2 2 0xb3a3)
(br 155
(pk 3 3 0x17441d988e41eb)
(br 73
(pk 5 11 0xee6d004e3460060231b5fcdac54de87b573c036aba9066f1bc036633401b37f)
(pk 7 19 0xef5e3cc856d67bdd2db62b553ba0fb4ac9aa2428d43cf28c696334faea58e135aeb226f4fb30dea3d70f3299e2d01f728ddc836780d911bd75975b8856906439ae340579906393cdddae348786dddf1476603679b422336a799fe641bd131668e67b75bf6b20ca974d6036fbf877956b6f1d1ddae8c79b5d1e788f6637aef5)))))
(br 206
(pk 7 19 0xf359469dd952d5546d989f8c5a27abde6c6b3ac7faaa76b41c44140a46846d0713000c30a8757814baaa8eefced056e8688f6fd20fcc7fa3d6617efdbacf0330e48321dbb0cd101a7d38ef04b697b35e93e0bbb6c914d6458b79834168c4b218e5160d27d1d381bc720b46b36ed919e390557b1b761906d28aae8b43cf5b28a93eca2c799073e911e7fbf5)
(br 108
(pk 7 14 0xcf0729e1d0a9bc0a1c9ea4c0b3fa84fc89bcca559f130bad52782b3f5efceecf051e80d1e474b808b4c8b45fc4b3bc354f24efd0d76bcb263d6694ba78e4567bc1e60c5b007bf5d827d4b51516b223b1cbfecd2c89f9116c5b9ed5ae2101cd08b22d2a7c3c6fc9e935e879c492cabb69)
(pk 7 17 0xd6d766a486e64db33c6d77143e8d5e3bb280da503beed6dfb5dc50fa33d178d76fcdaa07aab46ba25a1e06d2f89bc92976a592cf98f44cb2df8eb5951e964147227a0f968a3889f3fd0f3f0955ab5c5b69)))))
(br 76
(br 204
(pk 7 18 0x3582f69786d1550f6ebc574ff239c5e9cef3b516b6c7a8f6b5b671099aebd3f8caca8019df944fbd6d9c45a2d8e41ba70e5598b21fcd49ea46567116c5d23bbde8b77c2a3bc2ccdc74795deb945b3289f1cbd6b8b)
(br 99
(pk 7 15 0x67bcc8aa717adb1687360c265d5ff6b8296e926bb7dacfb9ef387f9ced2c79ccf7cf1a484940caa4557ad779c3cc19c5662d167cc298f79f39dc7cf373a789fd45b8f7c2d1e85f8c932a8ba7f2a1c4aba85f1639)
(br 97
(pk 5 8 0x23c832a8724cd013bc067fbd1b2092677ba95)
(br 105
(pk 7 14 0x1ad6dbcc7f91e91c6636540a337fcca4175c62d93f9de75e106372a8b6d685ef36dc3ce2278bbce7f0bdb6f3ee04fe772b79bd47ef8c6dd599569946c9f5e878f51e4fdfe7c89333793da7dad0111ed67b1643d39fcd65dc04feea2639)
(pk 7 15 0x23da7c5da48988f57efd6ba73bb4f9cc8de8f7129dfd745d0bce2d6010eb944f86e92718f82175fcde59ee93e2466467dc2e89faf38827ecc5b658780b7aea6c93f7f9c068cd575f84def1d749b3e6018ddb2f157f769f0bbdde2930137925de27c72739d45db227c720fa9dd4ea3973a08bbe3241789f878c6e5645573ac91e2ed916c4f8e77e2cff7adb)))))
(br 182
(br 212
(pk 4 9 0xcd6348b586de82ebc5610d59af6caaadb)
(pk 7 16 0x67acc99a07583a0e9b6cc954d83513ecd599df3ebc84f5fa0666d411d2c9df3e9f8f283644c8180b827d461774fb37b40d79c0d93bfa803b3151e8ad94cc27acb302a66133660e027799a96f3db2eca4ef6daccb3481fe63e1e6b1fbccbc5bf4da018fc3b6fc397acf9e4efdb2c22cf3cf46de4d6ff9f85af2664b4cdad8f3341ca1b7eef7b55))
(br 78
(br 203
(pk 7 16 0x106cd3dee6b9de7acd4b8f3540d5576d0c6dcd4ccdf8a736ef8e765e805df1bdf9f6cf00e19be7da666fbac1539672ecc79bd748f008ee4b17c7eb06d2c2f7a0059b670f0cf0a83dd7613e0a45f32ecefea33de9cef30e5ffee3a1f62f0059facee73bcc396e8138288c828a9f5d6cb59de1ef9512c06d6d5a6db31b47)
(br 105
(br 71
(pk 6 13 0x7ff3098ca9e053ff986ccf3edab4d2efa0d911cfc74cc8f51e99a5b1ea85d694cc85ed5ea1c277c79ff583f5acfe93)
(pk 7 13 0x202690d44fc17278eb297800c7bf9bb0133cf576c8ca9e6a97413c81e3a176cc6faa2b6c6aacc78dfb31fb1aed9fac5dea143fd9318da3cab42b6fcc362dbc5b68f679b63ff6704ef178393fb6c2fd6f73c5adb67f772cca4f46d1edb809aab3ea93))
(br 97
(pk 5 11 0x31995923c15d45a3f4fb31c22d6ad36a4e3524c4b3bce11c2356ad01d98bc1a9b)
(br 117
(pk 4 9 0x47e31c2dd2ad788e166a5956802f14fb31b)
(br 89
(br 95
(pk 5 11 0x17b3cef09e1564ef458159515b3e4f16acf736966f)
(pk 7 15 0x4f6fd09a5906d76789f1e81a666b906cf6a80e023d008f5dc5b0690d7b9becfd989f82779672c5e13e05478991982a3c369996b9def7cc23d27647a0af359d749c74cf0fa199a9ba3563b3d459669487b9613d24f953c7a3d126d6b37bca5e77cccf309826cd0fea9640ab3ae938e966cd776df53b9eb2a7a67159b0d211817b32c29ef36f))
(pk 6 15 0xd641f88ee5216ad3bc013d503d9a971ef11ebba2b334da4e6f16bc452f13486e02714984571ea4dacd4b788dad5a96f101c04effc22f1665989f657a6cef005e30f))))))
(br 206
(br 176
(pk 6 12 0x35b35dc3f8aeb1b106ebde0bb9c3725bcdcf024b32a58e428e7b2d71deaaa0bcb0e277e54b0af4b20a77a3d94b306a3ad9bd77b365871b32d45)
(br 175
(br 208
(pk 5 10 0x36a3ddc5b8ec86d4b1119067fd6178ad91c86e31b35dce22dd98b)
(br 223
(pk 6 13 0x6b756e9e88d59a5a7705da7c6f84a888c5110620e3cb20aa1458ea158e4478dae8b4ff5e1ef3a90b6cf1b17c22f45)
(pk 7 16 0x52a59a2e07946030831b0ea842bd0ef6b9e855980e3ddc4b051d6d15ed7dc147f163cdac29b5dd6405d6ee2da8c4be2fa8007b9923bc6589f77acb3415ea28e4ee05506df338b9dee316dad2cf3799d87a366d2231216ef3c676465ef4235b779cf5bf29cdbde2c478dbd417458d)))
(br 181
(pk 7 15 0x96378e645e00bd25e6896f455746c16d95ed990f6b20d1fae0e50f056b0031e6b478a430f20f5dba3d20c6c54876e91e4385295d1bc6cda8f131b417cf18b4d720c799b5bb3e82911b5f19e797b853a3e2c68bdb31c9c467fb5b3c28717a8faf28c151447854faa722f995edd1516bcd97b99f3bb5acc89786c55ddac4cef5e4543c3)
(br 191
(pk 6 10 0x3ba2cfd553cd028b0522c114acc5205799b405e85a5d34aa505fb8057b8cc6d7971e821492f210e5ea2d9)
(br 201
(pk 6 13 0xaa9f625856424567d643306bccb2dfbbbcc8b04c605ee2c2c6ee370dade6aa8350e0538c6c8a43d9557cc2914f7b304d67e0d8d014fd1e110fddc2daaa35e677370de41a39)
(br 184
(pk 5 10 0x29ddaef3153d4bd68b4791e08b742a09377ecfd1bbf)
(br 185
(pk 6 12 0x176cd8c53efda28d76d905d614f1b6415db1e1e79ad716ccc0ad717dc046f3b2dd9f479f6bfe86cf5946c1)
(br 189
(pk 2 2 0xed05)
(br 179
(pk 6 12 0xa8122a18a3156b82b76cb7e016cbb437c6457386979a6cc3516c165bd35cb2498443776a1e3578d705c7cfdced43f38f)
(pk 7 15 0x31c343abc41b3c068f0a85473200e359c3d61f9f64547abcca7dc3f31de964dc19a2c6fe2ca45286dfc786158e7ccdb8c1a916ed0e59e87acd78f66cb228fb76914b622eed9a71bccd6ba59163c1231ed3e69f20de9fe7f1b368488d38dab7bd9f38d))))))))))
(br 186
(br 204
(pk 4 5 0x21ef43d24ce63bd0782e7cb)
(br 185
(pk 6 11 0x16a4b77650063dac638f772a23e5b19fe370f23ddd9b5e00617350d59aee7755aaf12c286b0f51bd)
(pk 7 15 0xee1cb35e203b277bd5a9bcff03927d6a4b6b0a77bb9536ca711c132cb6a9d94d2d76b7b9ee3360e6d576e333cf466f73dc702961958dea3ccd6799e7b2cdfc7c66631bed39d97d8fe0a778ba2acf019fe2b2c83482e3591d426a705c755a36b8af70fd85ca962e802cd65b216166b5686b64ef87bd3f)))
(br 181
(br 199
(pk 6 10 0x2a3fccfd559e6b6bb3e7fe365ee1ae7c23967c8b67d1a83557a0a6c83767ca4157ea0bd879acee7a17b294c5a9d9faf)
(br 185
(pk 5 9 0x12db0b4a2b42259a18e4260e48d415939a2806773bc3d541af)
(br 115
(pk 6 12 0x16866af47ab51cb8b9c5bc4659375ad149ccf719ab3f28b5b65194d9132c8284d332cad5959fdd1e2d0cc67d5e0dee2ca2b38f76d9ccc59b44f3be7d3e3)
(pk 7 14 0xc69746f1018c60d13e974633f1e032ca2f117fe143c4ba35d36ad4de7f825d1c78b4a4241b4b8c29cf329478ce22278c166bd18e8cc7e2471c4af728c062a52cf696d409fc69665a78f7891eef6a2a416f5db3))))
(br 201
(br 195
(pk 5 11 0x45115caca979b6d72dff73e5607b3e3ba3f18dc30b4147e363b)
(br 85
(pk 6 12 0x4b8f05e479578a8cda6f174ef817ad284fc633f64c627d4211caaabd363d555babb0e5afc81b5d66bd413f)
(br 184
(pk 6 13 0x33c69169cdfb018dc36ab9d9f39dff3b8e41fb9e06583f965319a790daae760c96dfb61669063927bd)
(pk 7 16 0xc645eb0a1c5cf461ccabc56a35c291f76f20ec14598f694ff9f7fe0e3ee39dffdb11ed63722e5590a9fd1e0b2d3cb267c14cf9541ba57945b2cc0ae716b05d3eb9d75e395830fd9f9f0e31e6f1c4db3d0434e6f48f3d3792b0dc4b82e7335a3cf43b65594b10e8d0ecee8f278451a3f42b076de734f842895a05dc3bbb09eeea11daec74689cd761af239))))
(br 191
(br 204
(pk 5 8 0x478c0babe59f6ca362782a1e35e07e55922cda76a1eb32c7259c1bd)
(br 230
(pk 5 8 0xa577028cdce554e76af74b073028cc761b45a7fdf8343b66d9)
(br 198
(pk 7 12 0x15ce9e2bc285d152dd966bd2edba1b16cf56adbdc66bd0291a3edd40f71f9af3d4ebb0cc77bc81ad67da9de7b8a7ee375dc58968b16cfb27aea9c1f27c044dc7d764fe70d8fa0ed1a9b80d767da04338f)
(pk 7 11 0xf4b39e05592ef9d328f71e42d0a09b64f4b1118d96a8aa4f13e5855954bc955ae2d20446766818f96ca58459b6d971f745ffcf2cd7761c9e7fd951605409ff367db3ce610effd98dbb81859a7cb65ede759c0f))))
(br 141
(br 185
(pk 6 11 0x27623d4e7f1c8f828caff9e56bb2905037682a113796d4e7e0014464194cb6577fd806cf9167d)
(pk 7 14 0x388a91cb62d6bf705b2d3c1f40b54149e96220d213cad3e5ae9462a2e9e8aa8e5e78a33d27d9946cfb23785a1ca794e238ac3ecb6e58d7ee27db7160a99e33299407dcde4b4f33453a1ef5472f3cb35933f19828dedb058b0bf6cb6e5a678cc60aca16f7eb56a595178931dc5e8e1ed1b794ebb21cff90e14a92d0677175169680e37f3f))
(pk 7 17 0x4ddae713bc4f994ffb2aedab2d05d5ed73be04ca2b422140a2ab2ffec1f392d06c852bbe77fd5e0fc28b72b5fb80d0dd0f55519cb05775902ebbd0d9155647944af2eb06157e1cf1dec18bf4bb66f65a28b599834555ebb36aaa57852c9554306bec36b3af0182c791aaa9b56659446419de0af413e6cdab34b0b71e8a39))))))))))))))))))
(br 198
(br 184
(br 117
(br 167
(pk 4 7 0x18eef46361b6fc23053f)
(br 180
(pk 4 6 0x1873c21f35bc9761f03d847ee7)
(br 201
(pk 6 10 0x59bfa59bbb294a9e926fc3f2f95793ed9d763face66bcf7e04c89670dbf798a7ca89e2b6bef)
(br 187
(pk 4 10 0xce9d2fb7ef32d19c0cda3f1b)
(pk 7 14 0x43d6c74785f27d993aef457723fc85f117981490be9ef28f40bb917fa37db7de3bf11bfaf7877b4590bcc7c3f8ddf07fccdc46aecbb01afbcd1e6d86ef9f1e4fc4853ea3d1a019cc03518895ef36477ed15d82fcb4cccfd51a37c9b4419b4cefb2751e6c8ddf8622bccdf59c7b59fb21a2b2da31fb9d835e6fb7bcdb16f75d9acfb0cc7c23)))))
(br 201
(br 187
(pk 6 13 0x3c575466d15cf10efb02ef8fb67cde878a9ea3cd8672fb7d46078e6399d6a6d0bde465031b36d18cf3b1fefc79817bc484573273f4733ec01a4e39f7671f9020bbe79dad3)
(br 186
(pk 4 6 0x36c14058742f790e4f)
(br 177
(pk 7 16 0x1ad5d36d6f20231b1215d492fbcb585aca97020621c9fa6773f52343bf3ff51bd4bfc4633b9ca53ba1ed65a7336c40b880ba794a297ce0c4d6392811bf5f776527ebcfbcfcc851acfb2a04e766f7102e67df05)
(br 180
(pk 4 7 0x25efd9411434b3797f7ca5)
(br 82
(pk 6 14 0x1bf1f89e869a036b758ee6d35b7a79dcdac70c22bd6de6d1250f585e6d243ef3b9b7a9dd0f466520d9f369d3bb353a97e2b5)
(pk 7 16 0x1dd8e3f3a80c6d1ef7b78494fd6bea93953ec3390ebb6f0df75aa3d4c80cef3a151b6b4b7a3ae793cfb6b35a764f031f6d611aef1e184ed26114f49df9fb7fd1adfa48fc557c2cf6ddfa94a2ef2acc0c037f59c2959cf65995027da5b7c6d8d1b0c656429f40c7fbfa3))))))
(br 187
(pk 7 15 0x37e21dbf9121acde24d0fad4b486b52510f7efd34947a6e86cf0309116ef97c377bd4ce637d9e9b828187f4f8663440643bdfdcf525b4d6f311524ce37e9a1b9ea8c8753d6f30308a67df4ebccb41b8ce2bbebf2c30e268d90edddf4b5f79d336aeda267493f)
(br 103
(br 182
(pk 5 11 0xfd9de6747c5cf40339df57ecda9f407ef25b1543c3efa67e7ec35fd)
(br 181
(pk 6 11 0xef0e2fef83b796fa198ed67b0f069bef959b4369bf176b7de32b06e33f6f39661d6a860d4b36b7e873e4f)
(br 82
(pk 6 11 0x405c011be6e01a182ccc6d0bc368767e8ad7dacb637e9b7de3697cded67f8cb334bf584ccb023054b6682887c23f7053fc7e6656b3bbccded67e032cdad9b2dfb4f)
(pk 7 12 0xdf08de6987c149e3de1987c1408c14764dd3cfc37876d29b4693c9331a4779f053f2d9bea6cd7999ae230ecce7efd80649bfef3cf85f66bcc0c7e1659fb1f9e63b115e6eef7bf61182a9425d35f0f817cca61deb1fe49a5a7e3))))
(pk 7 13 0x1b699b62d66b3d371d99f11077024dfc9e54a7962a9913c2cd0549b339ddb1dfc969b680b9e922f3438becd79cb25bdef31f1b50176b06696784f4bca22b5a579fec459684c8bba19e1368b5ce6550bcbe569b9b50e533c2ca118f28708a43a1afa05e611cb37e7e50915871fdf)))))
(br 186
(br 197
(pk 7 14 0x6897cd85ef2a6eadf0beea6d2d6a5a545dd8dbf461465aca50a4a5edc3a717d1e924f0e6af670edfc1d9b4fd83b8f3d968d21a759a938aa4694bb0850cf518dd0c35361c9e0516a8d764f7087f6b966d0aa0d45)
(br 201
(br 114
(pk 6 13 0xda7edf9f65f93659ea118d22db16acf70268de3bbc36fd4c9ebaa36735b5c95bb45aa3644f7de67a0f43c2fd97aa1a7)
(br 106
(pk 6 9 0x24b342d38e4b35741364efa1ecda304ad9fdfc652f716535dfde3a93d4292090efa6ea143e319ae34ea685)
(br 67
(br 121
(pk 4 7 0x10ddc3ba13cb7e0093a80852ed9f4ea34d)
(br 116
(pk 6 13 0x1b6b38e20f3659339f28d185a9e7fc663518b72b061a5f8e70b5d9fc7be9d17546418b2df27e365c0f3469ed4c895)
(br 196
(pk 5 9 0x284febcacd8935e562da32ca6e553ab519525e57546778f324156487b3aec1de55f4d)
(pk 7 21 0x31817c98f7e8c54cecf135377fc3bd64d32ccd466a69696025211c0baf2b76926eacf6b6b59ab4b46b53f9874943db33b6d7c607eb356da2f8dffc8e38cb467f219543c2ce3a343c7586a61d5de94694aa0c06437fc7a642a6d018ba5213bf1dacfe2e936d6d21b28480a6ad2db1ff1e3b58809fdff1aad20adbb59d))))
(pk 4 8 0x10c8753a6b356529cced8649026715a0ddf))))
(br 117
(pk 6 13 0x37ff12d8720d25158dac9a477998b4da36a8d4ebed6978c7d12f1bfc4bff808d9f9985ac72c7d266fff227666966d3fcf24f32e1c3ac199d5685a36b4b35df45)
(br 187
(pk 7 14 0x21c3ddf3dea8abcb2a10fe3c96d18e268b71d95b346367c30a6b47ed942cfa88db4d37d15511be171afb4658df1ec96d11454649ffb72f0660c59058f631fb5aa2938b659b445d9eda5458e5bd0c743a36997cdeff1d)
(br 103
(pk 7 14 0x652ad18e5212f802d2bfb8e6623d4cb189269635f1f4ff96636d2667f9b4cd4996ca14f496c7878961b48b35c64b9bbb9de36513b57c0166b8c9a1416e36d1659aa6e2d3ff1a586ace45df)
(br 180
(pk 7 15 0x6d37a6e8f6b13524c6ca657cad253ac55998fa26b181da19b80bff1c1a4d9350116b6cda7fa7734c6ca4dd8e3c999b501268a1929d5dc7b513762ab1ccca9244f9b436ea8093336aee31b4ef13e9ba029d4d7a4e99cd3e2f8fe4a748f36c046d77b345a3e877b1a025f01e3bfc4d47a758cff004ef2caf9531a6ef658d876ca566ab2cd7bcc553da16545)
(pk 5 9 0x28171eb198e1559f6542f79648a9b9b72cdb9a3d502ef959b4a61f75c731f7df)))))))
(br 82
(br 76
(pk 5 12 0x26809bb4debac69a6c6d6b774729b7ebbbfc005df1975fde2b5)
(br 86
(pk 5 12 0x7f96cd6f93c71b2be266a740737bb6c8bb5a69deb5)
(br 181
(pk 7 12 0xb3d6ee366b78bb9aedb7891cdad52c2835005c6650f335b417bc9e7b4158cf7b3e670503d667c15acff26647056df1b46da5238371f7a30921e1459ef1791a219b3c3eef966145e40c833180dae77b75e3dd6a264b7bcde1257bc8f2df464720f595123f7a7)
(br 196
(pk 7 19 0x4aa2cc1987d0f20c8fad3403678ce7f6fb3c330fa266473ff18b7dc473fc17911aec3b430194e03a74c81987dd67f1e575f84b3a65bd7e8c6d094aac8a282cc2fee8acdb65670332b6dbda5a378b880fa955ad5d36d1bc48e7f9b3b8d9ff5111d4c9bdac476db58df36d976afd18f0b2b060191c8365d69affaa22694e3641b4a7fe34aa12e3ceb5)
(br 201
(pk 7 19 0x3545c36b3e8cfe9e0bf5bcfece490ab2599221aa98908bacd938e62681aa27128c2f63269070f468de7f865379f14fd60d98c168d4d9c3596c6dc45d532d6419ff1a798c99956877462f33d8ea251f8b5fb82c8fd1a9fadbddcfe36b51d0c6de6da33f84f0694e1987d161598501d1906630d5fccef102acb8eb18cd8e793a66cd06d1b5ca3f150f7df)
(br 206
(pk 7 16 0x14ec634a9d93bc355980cfe4dc19a0b9243e9fc83b20de5b4d65636691c833f85d6ee0a7f5bb93eccb0988c35672bcceb3019bcb319d672c8faddc74378d3ad14b21a99cef59946b3d6598ca9f467ff771)
(pk 7 17 0x93f86a57a1e9562e1bc25356659c601accdee29e00d74d2f41f46db28c2f4d788de496691ce214833f883c6a8841a6b1aa3da9fac04f6d01afaeb2a9cda996b3fca76b12776868c7db333f9b53c34b1b28517d0d4c59055f99b3d1bc4cf63a88033f9ff46368fdc5f5909a92baf13691d6a96142799f59b5ddfc6b8b9b43e66f7a7091d)))))))
(br 117
(br 204
(pk 7 20 0x3e08a786e5f4fa0d5953b75ef274ce27874b3af03d42f7ff459b7e9e00ccff9b8469ed133b3e1aa7115a7a1acdd86759a7f932acd6b6919c678f6b2f8e8b34bd211b915b2b6fde14aca4b65d214f4e8d220c4c97e85f0563a4efbc2c1e66877a5666ab3cd509665b34ef8bf5ef0e97c498cc80cb4a3d3aca6dbe9e0fa3cca9edf67af)
(br 180
(pk 7 13 0x1a4c7acfd8d29d7bddffa27bb83313d65cf874e8448f044ce856540cd020aaf28dd6733fec63f37ed987f46f30793ac8a58ff6979643b37683a756a155aa664f4e9bc7be3f677671cd7cc7be18f7f7e8d6b5dbfebf43b2487d6b777fcfff7e7c8f0746c1d123f1f2fd2f876067ef0fc934faf)
(br 188
(pk 6 14 0x1dc1f278effb27b3edf81acb19dd8313c4f630563f5bf015b587c74fe0f3c83af29bfec9e3cebff9dd1f9f3987f93383f1fbc1e15a93d3a419533f9124f1ef8bb7bdbf861f0ec9e1daf)
(pk 7 12 0xb30361dfd83ccf8fc3b2fd78b4a2f66fd9a5da6f9065787c6c833f24f18739fe5a761df53933245fd1cc357647b58a9fe3b8ec8ff41764453e3322aa33fcf2b37e9e4a98ecd999b1f62a366fd750c22832cc362237f566d6ee41a9f3faf3355aacd269e6453acafe994c2b4e94a2bef32b5d2c83c91c717ff))))
(br 103
(br 188
(br 206
(pk 6 15 0x21e9a59c6eeca0d790ad06d300cf5a69656cfe3479dc2b47e19e508c459b5369c17934e747e321835e426d9278fecaf298c3547b364899dd1614b39610adad2cc6979f257666e45)
(br 196
(pk 7 17 0x2cd81731d0f40bfcb29551e595d96e6eb30b2a65b8783067e4461abb21eca9ba9bf0305619967fd18fbb1db42cdc4b6a154495bfa9223df6fee332bca49f8d67ef281ea3c96d261e2640bc8fdfd256597932b59f80dc50f08c7d8d072db281a84b3d4a8b195163c777653fa7)
(br 85
(pk 4 7 0x4b05efc2db38c5c7500cde7ecfd665c74f)
(br 201
(pk 6 9 0x33587056fb27d4b6579032042d81bfbdc9b9259e0af2930b607fb0d21b68a9977456931addc6d26e27e679ad2dfb3f63a4bcf5)
(pk 7 15 0x38961249c758e259532d83fc36caedfd5fee61ce23ec7ef2bb5359eefe9614b36c9f54cb286b59fb8f07cc67e0fa19b794b83d3c233c87d252cbe16c690302da85177859badfd4b493f0a3fb24b02e0d7f7ba5b0ea618dddc4da97b617a9373a9c62e6d335b6ca6b7583dfd36f7a7)))))
(br 196
(br 206
(pk 7 15 0xf267fa9e41a17e9c9e4d06bcefd9b853b9f189e9a27ebd940c58b38cef659267c9b6624bbacd34dda2136ca4a9d39a23e53c69a29253b3f8fa866122938e7a011d959afbbe36d0926649377c68ba12666d45)
(br 85
(pk 6 12 0x652a28b915b671b213566b2a75f6fc27a496c873f0b67fb297698df0f903359345f59438d8cfd67b158ff114ffa67aa8e3a4cd69ac0cd7403544df3e12df5)
(br 74
(pk 7 17 0x8d5dbcb5c76edacca537ea99da930565b3be312652a565d81a1516b8b15aa6130d056fe8074ebe1b3ed9eea9550e4f3b89a8b544760343b5382b7f57fb495d9137299f926f094a076beeeeaf27509a6e5bc385)
(pk 7 15 0x13eca02af2b4aa4f4913f6427d8eeffd1ad48b6dfd13e47a9963b58ccd9359bfa89a4ac4fbfa9383f1892b2db83d8f5c8a7a04889f8be36bd9a887080213ea8aea68ded78ceedb638fbb210e141a924d499ad59c5613e8f24fac1e5b))))
(br 88
(pk 6 11 0x319242f1b3d1a4fc634f3d1b49ea238181417818c6ee9e93d7c9b6711a47a2f1b878c67aee148adb16d0f65c7)
(br 180
(br 206
(pk 7 17 0x434385e4f6bea00e1bb49e22754b417771a542df9f84584d2cdb24fddcbe08e98117563e34b531f31a598dce4d5f3ab588a9d389e11ca3b5b088ba9b0c590c55ac56d97131935da039b9bf76851539d49e8b494b773f30f4fc827cef2d988d4296cd45)
(pk 7 13 0x16677b5ffa0ef2db2818a82b20f679f89206eacd3182f83d9e5bc73ab5b3495b2bfbdc9277a161ff666bd0dfa6d24fb48f77ea9e6508a9d2ab1562c3be40f0047a5b4aaca9e7e07e9e7a931a5dd2ab2f97102f67eb4b1fb593d599b4b69636be26a04d6113df23d3f1b1309f6da2e97d4249759a9e063d498d2eb8f0f))
(br 187
(pk 6 12 0x229ac7517b5e322ef9158b6d6954dfa8a19fdf9be337d9b2cd74b1ba893426cdc4d7cc7479fe7a36a694269f4d0f84d87d6cdb6a8c9)
(br 204
(pk 6 11 0x117df2db6d1abe08d76ed0110d5dba82b256feb34f22b66e259ff4b03f211590da1fa232da58dbfe66b6cef6fcdc34234f)
(br 92
(pk 6 14 0x19f4d2db19de0184d1f09c21d85b0fc6d2603798b599dd1efd97d4dd4938681a0ac95d97113c370bed6d10ec3e0ac3417b5dd927c80ad24c7c7d60f13d258f0f4b)
(br 68
(pk 3 7 0x1b93e48b6ee82e8b)
(br 201
(pk 7 15 0x14237e1d9ee30bc6c635f6fc3b66e3a3ec8870ec27d9018b29e01689fdd84f92147c83776bb816d953ecb892459bd6bb30f1372569e92694ded67e594dfb77e340df387e43974a566bd7eec8d61aaa29ecff70d2843b4171661541b36e323e5efb1d51b22cd5163b3dc1b4fd0f0bc22df638da7a4d3ea27deabb0ecbe0d81)
(br 181
(pk 6 14 0x1656a103fd271a452da7f7c71fe817b1d512da5c3d1731f720436c98e8b85e716f89fa8b26e34b54482e96ffa84fea0ba877ecca8f7ed)
(br 189
(pk 7 13 0xcd7ed05ecacd3d9f490b089fdd9a27b3e7ed1190ebb640326afd13f7f078545da9e7b65dffa5989efeb19b59f459173d4d32a553643d9710f5ac547b59f446366b8db371c87b30f26e82e1f77df)
(pk 7 12 0x318c78e2ad68f1f07d4daecc2069a843bb3cf9654c3ed29b4b30213cbe1fed3f09104655b656635d92d85b0bd9b0fc7bb33eed770eed67a7e6d2a2a6eeb3ed4f7107ad69ecfd98786f3ed1ed765dc8f6b7759a5f68c6a1cfc90fc485ad9fa7bf1a3b7ba4f9))))))))))))
(br 187
(br 175
(pk 7 18 0x8e2a8082fed15bb86e418369d5349b241833bedba920a1109794d1b20ff61b883ee3a1a0e3a8fb2141c5416ccdc0742bfaee69a11b4c70a674b3bd144684883d6598f1d7933d24441a8a9aec701eb674ddf3f612f20535e83834215857f5ae85df7c37ed35a3cdaee369e477a4c59b5346ddc0cf293dbef)
(br 177
(pk 7 15 0x344fb4d20ddc3eddc74fd0c179ba7e3ec6b6f3eddcfd1a3ad1435d0ded6c3ef81b3d6f1e140bc9fefa6a1853a9fece40869be813fdef166cddf7bd74d6f79b436157bdbd1a7d9b57475a236848da124b36d9efa2c299c374507eebbed68b18ed7be367a9aeeef)
(br 196
(br 204
(pk 3 7 0xed93f688666d09)
(br 114
(pk 5 9 0x1bf0db598e5f6fb2ed0439f9f67a6d77b21301)
(pk 7 17 0x490ebbddcce3fe18d73d5d368da37d7d76cad14d1bf426beb536ee1377c68efd69f36bc2b55d06f7e85095ae828e81d2a839bd906fbb9064dd10573cdd26cbcaefb46ff1cde2a4186c1186e190ebb6fcc3935ac2609c309809debe1b4dfb466e0b6542f2923a1ba55c48e032c82c04ef50f73f0ba0a6d7ec9b426fd938f5)))
(br 216
(pk 3 4 0x116fe80dbf)
(br 68
(pk 5 8 0x3c33aeedf1f934054d921153a97beee4d007be9d93bf)
(br 116
(pk 6 13 0x4388d41ed1367f8bdaf19bed66b099b48562f1557850bb3709f919d66eca145f51fe93b7f51)
(br 75
(pk 7 18 0x13f57da27fb5efa74f0b06419b4475a58d3a7ab2b36a698cdad637f7eb4856a9a0aaf84cd9060d9357da3173717dad3a1872a03532bed66f33fbbbe7e3584ecad37458681d1ec5efd4e8db5f5dcb36a28fdafaeccf5108b367f84ec8de4753206bb02abe939e135d8be071e67a4b1c39a1f5826d67e41c3)
(br 89
(br 181
(pk 6 11 0x4eef806378a99e586f97a97a69a28b0ab453b2d14df345344c7b511bde2b51f8ab4f8afdf8b00cf454b58f00dad638aa2a4cb0cfbefdb4542262cb1c6ff68ba8c3)
(br 86
(pk 5 10 0x55512f8dc32a28f38914d992a39f195907e9f36d9102cf6fb226db36905)
(pk 7 13 0x369647df80c9f403545ad5a4159a01efb791f58b2dfbf69ab319c25b65969f097acd3624e17a1d924e7e548ebe09a1386062a41886062adf81a67c36fcdaf87e45114d66f29091c8a14d7277e123b8e2d27ab54d16933ed6e7df3d4d37cdf8c678dad66ee222cf57da28b64fd9e92d81e8db203398c645b2bbed8f)))
(pk 5 10 0x91bf6b22bd45d6a5ae3d98deff1bb372288b08c79e9b4269ddf9b)))))))))
(br 180
(br 188
(pk 7 15 0x27d987fad7a80cd8244d22feddc070100d020e9879df53345b1553636b771f5d1dd8d66d6f0e53221326b1a747159e55298dceeafd869b39607d0c0743240d22da4866716b6516b2dad262e4fb377df1dd8f6d95be4d0546d664d4f359bf7edf0cd2aa5a4a74929631cd9acaa59347d25bfc12963b013f)
(br 202
(pk 7 14 0x88f595dcee3f24f18cd6c291496324a5b1fb53406ffa78ee4f1bc6418869e1da753422ffbc9243b08925ed31306f5d0ed3a9ba6bbfec9da6efd80d8749f78c8a5a75953d16651f5945)
(br 116
(pk 7 16 0x1db7ef2d631edb29cdfd0d764db8f7ce222a997ff4cff8d2fe9164f2cb59fb898eb3157891c0622d1590eff8da9acde1cb5e83cc69bef8b2e2a17f507b2b7c4e022ce382aaccf7a347eb2ffe7c716fac950db378e982a3619846bd744764566ef)
(br 89
(br 101
(br 185
(pk 5 14 0xd766dfbcbe01b5a74f5662ad2ad53dbf0bc6c01a7b7e2a36d6e153)
(pk 7 14 0x578179bd3758d7bf1cdba12af1eb74df4c744b2db5d3a4926a758cd9ea79ac17b7f24c8a3cda74491d27935ebbc26b1a7b59530e4bcd654e845b2026ca5efd36d88b94ca45a1278ef510f030bcf4da36378d899163a43af6fc22bfe0645a6697d42698aaf817849b5a50cc4b369ec3cfc8e654915536b1f24b3e2ad6e1b3))
(br 86
(pk 4 6 0x368fc64b49239c5de4d)
(br 105
(pk 5 13 0x3c243bca1aceb2f8be123b277509e1dcd42f2f8e65ad3bcdb4a6f)
(pk 7 21 0x93939c3ad1aea0335a2e779bdbe4521d799f57a1915bf5f077e796d8c026fb3eb2d3e93fb098f07e615b7eeb4b09f2cc66f0980424bf1f6626966cd095f3613ca9797e99959a8b45578495de7c9fabe59804875e2dc7bd23c5b418ef27b68e15dbcb5acd7543c0641965259f6eabcaf037a97e2266038f09368da38453617a5a3ed40f93c24276637a5))))
(br 75
(br 98
(pk 5 7 0xd64d2493cdacc49a9938b5ed803126d7a9d)
(br 197
(pk 6 12 0x7d8713cad4330e4ffd98e74927ed0ad9f2197f7c5fb5e9da123f610191626a5a75b0acce29ec38bfbe1d456b)
(br 206
(pk 6 13 0x6bc60fb1cf5651e9da1a690e5f0253b36c92f8da87f782434cf12a7bf22536f229efd60fa9907da04600bb5b3c24fc745f0469d78b58beb37a046f101bfc031daf)
(pk 7 16 0x7e03d606f1d4c80d7dac7d5985fb203e70af8f6b153610fa4fb46bcf389f86c0d3c8f154561db1d648f1f1f83e9c587af2187626248761f278fae71d0fd8e99a6faff6028a18fa24d3f1dfe0bed68f05e2535e2532ab5db0732aef1deb32e741d31c6908c9a04671b30d9deb30d81afbd))))
(br 68
(pk 7 16 0xb31616b739ce92a6eabe16dce11b0e9a32315b3c492db3d37de0fc06c384dd4bf1583f929af44d34809927935e1961b67b6d67951416de29eca7ae24b0e147cb6b92c9e8b496b92d613d2da689ae20b670a3c693d968bbe1eb6cda589a2f2854cbfc4d494b2a37de1256c3b6d144424e33d3dc76ca9ea5b7ca1369a46b3f156dc99d)
(pk 7 12 0x31c06638df0f23b5e6a41a3de4199c6348f52c83697c4da3368587594922ee1c71b58e8eb5b305eb5239e2334e3654262387915e8de3945b61616d93d239122ad427e46678e9d361e46f357a1b4cce16b58f1d3aff)))))))
(br 201
(br 177
(pk 7 17 0x36927b2923a9f5d4b2eb762c94a3aeabb2ef1de40c438235dc30717d97dd454de1364fac262b1bd8eea122f20c36da3bff565d576067e1b6eddd1aead1791f66d379fa1fbc7da1bde12ea7bdd46cde7d8187e037f7cffc6b544240de26d67)
(br 137
(pk 5 9 0x1fa3c7308a4fbf0fde2d68f21c9dbc53faa34ea6b3f67)
(br 181
(pk 7 13 0x2f37b59dc0c2a5b66a9633d4f8b6030de6a8fdb3bbff661cc8b6eecd0878a9fbc4198559224b3f3b1f89ad103df0da3cde4ed519287b26781f4df242283da206545a22b6a4efc5770c772d8bb09b22dfed42a88063f50a3e7601e6a1b4561780cb33b50e3b39663f07d4780f1da50de7e17b45a5f22a01)
(br 188
(pk 7 16 0x23d5121aefbd913766e3bbb59f69e5453731fb93d762abe50c90a8bbad5ac547d86e739d6437de6b06aec5f12ae0d8766e3a7bf6598d2a15458c06c741fdcfc0184af8f136d949033493f86e706ef87e54bd2abdefef90fd2718e6fbad437b0e939fb7cfb6dad52d3d25ac43b29254871ef3bf)
(br 185
(pk 5 11 0x1bc54151f4f4fc4851ed28480ad5732feb5d44fb4f)
(br 193
(pk 6 15 0x92266179b5e82f456cf5457c1a9ed1431f6d143df0e94ca1b7aec0469d833dfb3da2871e3b8777ed2a3cfb43b5)
(pk 7 14 0x7e0ae3a3cfb12596fd422fa76cf50b7e189e60cc7151b00402f0cfc0676445afc321efea2119202a921046ee0563f1eb1dade2b537a3c179bc0c6f545dffe9e8621e06348aafdd888dff2d66e1bd7c8740887458935cdd9f7eec99f7ed251fbf036d6446fff3a7fbca50d)))))))
(br 196
(pk 7 16 0xd792d4f5c5332ed833889b94712d9ec5994734dc3e688eaedd45458f6fb8663c366033b49ebbacf7cda155328f36f1d511231cde3a08a2f6bd2f38916c186dc526b50d114683ec245242b5ea26e0d1d6e911ad6ed51b26316cf4eaa12793433368a1268662d8918fb6b48b6fed46486f3f5d80cdbe7369e89e5f0e9c42f893ed141d5d9f8837386aa364fe9510e934fe4d3)
(br 177
(pk 7 19 0x1a451d006e455126a4cdaec93bbf8a34253ca8c9374b4951ea4a6a0bef873296155f7716fa8f296df03471ce19a4a5dab5916458aa5aed7dbc2ecfb4f79d2f36d6724634f49cd0b2b1d27a4e3417df00dd46cdedfafc7)
(br 181
(pk 6 12 0x32a299adf7fc575926cc8daf2bf9c20b8668b5476fb91649acdddce360775a689e810996c28a4977a88e2dfb5b26b24b1c5e6b492a4557a848ddf1f)
(br 183
(pk 5 12 0x19a8bb1acc223d8d57a7a691acbff2232bdddac25662a6f5f)
(br 175
(pk 6 14 0x3edce7323c7a8a638fc88c83d61a9e35a3e0f921cc02a9cc88df61a92221fd8f5aaa29e931a1cc22456fc111f86a36bccd4977f2a108db282efb57897905d8e0306eb77df)
(pk 7 18 0x1b4df1a9398ed7241b47a7b7d259f0d09a0cdbf1d0db63b36ca4b7cd86dbe929a1b47a38681d36e78d7fd7da23f61a8d39c8f13ea68d87515510d46a7890beff91e8a4fd0375b7d253dbad1110da343a5f6894b5e0155449f8bb48cd2a24d8b1f5fb49db598038f6b7eca51125bd2bd5169f223297ba7f9))))))))))))))
(br 82
(br 76
(pk 6 14 0xd9bcd724a504c242a3ce0d13090a61789bb64915bd74ff6b4d0fea7545057cc636d39ffcd951ccbe2b5)
(br 81
(br 99
(pk 0 0 0x0)
(pk 7 18 0x13401856bbde4886a29080cfecaba878a792ca128ebeee2cdde9834148a713fa87aaa0b6f8587b966be0ba7ce4b11acf6aa5ace3655f05e37ec84456411384fe7f93e9c06d557c3bc7dfcc0318dbe3485535f5540289b780c696bb39235a34fe13ca4b3d6634a555d388d4cad607ee7532eacd7c5b2cc2cf3615937289b26aa349c5df46538732030d7cc199644fa7eea5))
(br 202
(pk 6 15 0x6fa85917bcef0d4834eaa2031e5e613de65879dbc834d39def4cc830fb8d55546499a151503e8e0f089feaf23b5c367f9fd513484cf348f83279fc6d3f88a446b1a68cffaae317533c8f7)
(br 86
(pk 5 10 0x1ffcc7fca38d95f16737b9dedb1fe0aca99907a3a2ed69ab5)
(br 116
(pk 7 14 0x18ca6b2036ab1f09c4c63fb3ccf903d4e2d9c5fb0b465305e030ec3e6c23b85fc47b2348d68e34a03b34ccd61b4c3e636b6945e3fb6cffb347ce1b6b679fc80aca176d8da8ac2fb68daeb591c6d23b6d0167b5d568dae7f9ff190ba6791f3)
(br 137
(pk 2 2 0x31cb)
(br 97
(pk 3 5 0x26a8c5ea89337f)
(br 95
(pk 5 7 0xa6f217b3ca33f8531b227f5476c968ad9ea3644feef)
(br 87
(pk 5 7 0x25a66ea4b01f9b28067786a20f13eba1aa1f17a3)
(pk 7 14 0x4579b1cb1a48ba2b0db6f4cf1a594e2b22eb0fe1134db24bcfceb8c2b4b6de32c2124e18bb44ff6715a4c6da5c9cfa315177c2cf04db69717f22aa0a584e3461d5ab17b3e709aa8ed9deaaf99ef4b6f87d1e59e2615e667f3abca6e7aac96f1672db6cd456feba25bf28d980d9ef3668939e37eb3dab52cce9fe44b59f9a61a4e2249162fe5e6df470f))))))))))
(br 186
(br 196
(br 114
(pk 6 14 0xb200b5f1c553aff9654891a3cf8da9d293d0de4842eb2c3e34df3e2cc3d8ea36b93da05690f3b06a989b56a6e33f3e81834e432901bf6b292a5)
(br 204
(pk 5 9 0x4ee3a8d835a4a526815fd3d5a5550fa9e559)
(br 179
(pk 6 10 0x1f49c05cf82d973c0361d467f29bb1fd9ea32d2f51999fe72d28ccdfc94ded0fc7a4eb2a6a4efccaaad3438dfbf98f465a5469d4d67)
(br 184
(pk 6 10 0x435360c60e6e6d1d90dd43b0767eca053d60c2c772905cf84d9698894a290294acb4c2687)
(br 104
(pk 7 14 0x3fe6fd65954c153aba5099cb2fe8c199ec99feb07e3a323459053ff1cf5b4b2db9dc921ac966336cca9da465a30460aef02cf5198da399277fb64dcda8bd95a7b43ad097e4b440d11a730e2eb3fc8150e920682a988a9)
(br 181
(pk 5 8 0x2953133feda45c1a27db69283e8ccfa332e9482d9)
(pk 7 15 0x299fc7f5a54677b510ec3a334884fad209b0e8ccda913dfe8fe7331cf4561e19dfd5d89094b3d0f53e0d94166f64419bcff43c2e89829fdaca4a9377f4664d60b148fae73fe0f3da32481f6fd9d76fe0fae73fcf5dcfe154e056ba2e739fe93a3c73f07cffe1c7fe1761c16b4b39643b5a9b4ff923d294dcce8b81dac84ca91cdbb70fed)))))))
(br 184
(br 230
(pk 5 9 0x969d228999ad85cf5bf8c7fce57914ec6639d9185d87fe9914e81d8fd4f1a77fa4f52f7)
(br 206
(pk 6 12 0x73c69f64d319de026693bf294b42d720e688da6864f6bb3607b8288a776b3b917363364287)
(br 94
(pk 6 13 0xd561cf59aa05ff4e85028cfc660a813499f3f6a94bde84fea044384f54cf82e1c9fce3fe965d1f9de8d0343d4ee0a9dcd)
(pk 7 14 0x411b4e84fb914cf0ec8a0b143870dc8ae7a7016fec0b9c8a267f398c394a9cffdc810686ed849e45db3f11427d4438452dce08c085026c84df88b443a5db7eeb041d1fa1014160595c8a587f05ee9dc7cd04506d02e52bbbfa9fcfff354a51cc0a5db7ebe568a51102c108215fd62ab56cee1d039f))))
(br 204
(br 114
(pk 4 10 0x274638ab5bb6473d96baa359)
(br 230
(pk 4 7 0xf5694ea332cb6ca44668fdb96a34d36f35)
(br 206
(pk 7 17 0x106987d2d65ea3c5943e5bc56a3850f41eb486ab38e374e594b06898efa31ab506d27782cce8d4b7f6694d870a437507634b4882fb21e764e82db53732a330e6ef750d034da0b3be369cc3b4a59534381b1aa4cea3054d0b5523bcdef113b486ab208aaef6cca33b4a6e6a09f2a530f868d9484c1de838e2a679d46bc5fc879ee6828144f8c76685941d65ee6b91)
(br 85
(pk 6 12 0x3fe7aca5f09ab45f0e07988d9a9a274163489b0dd5072d0882b21ab9f2e1cca15217054ddb32da59c50b9e171176de07b9c2f3513705a95908f40a55e247ca9791)
(br 188
(pk 6 13 0x2d07c0434a749a2a794dc3e3632a5e3da92d9434daab507bfaba00cda7d9ff8e1f63edfb54161a0fa1cfa65fe969056dc1efe3360fa3)
(pk 7 17 0x5a05d4ea9a4797dd76c14ea8682438be5699e0d26888ed82112fe6a0fff4478d236d6e123a8d17136d2d6817b626e6b079ad3d76a2ae5195ad3d13eb59d5186acd594b1ff6c7786a7affad20a205b781f3a607af859a9acd4d6b352db6cd7229e274c0f9d9cdce20e391dd5466079ad7f39bfaa65ceef5932a7631c2c9aca737f7ff87))))))
(br 114
(pk 7 14 0x9365dc362fd9776b00d1e0f579661e77695ad481fc9534b5f1d74ab27ff7a3067d67f0f766b8c356b43c9ad6a5b386b93bf2484e18938f4c9e61d3bdcf21da6d8de8a56ff1c46d1afc931d3a7a5f4f77b2155aa8d2c37a330d36ad5dc5a59185d870fe489a8f1cc76b77159d675d)
(br 188
(br 117
(br 195
(pk 6 14 0x63813341199ab1187d3fcfc4fbabe4fb279ff32a4bed375db7c740a30c164f05502d2c0293bfc7086f1815de384f39bedbe7cac3b3f11d1ebb20fc951b50c149e6a8eb7e9b9b)
(br 99
(pk 6 11 0x2cdc69ba590bb1b3520fcb6c20f186bdc1666b6c0b42e814b07de5ab5bf32c13365ffcd29b90792d61668d9451783f9c498fa7fe3c7)
(pk 7 15 0xb9d5a415dc92559af151925179616135db69369c7150d40234567fccc3ec7d76da3732010596983e0e38732af151801eb546ab659a7fe5a51e9d7731d464791e3289061a4f2b23ad2932fa7436ceb35466e0fc63198d37b49bf24c2a9694e80445692e71b1f24c33ff3afbc73182802cd772a318d23693a30d32cee35df)))
(br 103
(pk 7 17 0x654b7703634974de80b5a7fe3813e74b8f0d2eea64166d3b8690b8e77054bebfd07fc2eb08d295e31353705d783ccd42cbef1f76ad03ea0f17e2ed7c6da3be34926c11f6596fd0c7eee691b41a0ad7d8437e93e36560dab7354d131647d31dddff374b0d77c6fcbad6b5c2f1fe4d8bb5686b8e42fdc1cad1785c6671a5697b636dad45d9a7fe3904064dca970f)
(br 89
(br 105
(pk 5 7 0xa653dbc74e8beea5943d2d321b20ed44ee5395acf7)
(br 102
(pk 5 11 0x5943678e17db18020b3697c2170d4354c9b56bb6cded117c74785)
(br 99
(pk 5 11 0x4ec1537366686aa1e1a862643750fc136a6a6f8e4ef7)
(pk 7 16 0x1df1b5c9247b5505bf0d0da86769b9b4498f24b29b36f68c71ed69d0a9a0021786a99051d53e93cbe1a6fc15d5aa6fd42eb199f8cfd862602cd28fb8e6e5929b7f8c9e4d35a4f0369455a92e7051f6d32b19b5aedb329a5754313054d8224b7d956921d4c35508998d330a6a87c8347cdcdb9ae3bc46d21736b3535dd913b8547))))
(pk 6 14 0x31c6dbecd0da4705683c8ab8c9687a3f6d9a8d6e6a4d4ea6e57b55ad21783cb5269bcff43c664a7dabb6369ff9a9916d85f6a805d9416db8795c6630182d919701))))
(br 234
(br 206
(br 199
(pk 6 19 0xd770550419b5a7ca59b671a59deff9ffee93016cbbb4bd2c9677b2a69211a0e6f61ecc6651949ad049e7f8535fbe79dd674a311ad228ca71bd6b778d190b3e5293fb8dc02b0a87)
(pk 7 16 0x134fea592f4bd0b88d294b0fb63921d2f8cd0bac2c0f233cd2782b0e233642cfe34b0561d36c8098e94a8d27b0f65ff2c8521ce625bbe31671a79deff99f11e25ac3a7f1d977df8d2f47a9ece8834bc754e978d9ac8d95f02c272bd2fc766d2637fd2e082946671e6a036b014d652b347dc7647c35b1f4bd2d175a49b6633ed))
(br 230
(pk 7 19 0x7f7b8e65f63877d5b20b6d8fb1982fb35690e6fb67d9357b85f519759efeb0ecdb2db058fb198fe774ba3297fc1e59879ee306d66c662965d97fd346d9fe85c913d05b221223d85c296451be66334cac4becac2a1c79f)
(pk 7 17 0x1875f09614cae17059b627f709e49e6b5a5722256ed0f58779fa507246177fca5ee42e8ccd576922db0b7fc71185e1c2828382c2f94a5b2773fa8cda963fa02a3c7028795bfa8d7dfe6dbb9908fa7fe6e33fe63c0f04ad32b85d69cacdb204f6c243e3bca3ca5c0f6682e59eac854d0c84468564248a0bb595dc6b998b9de1758437c78740bff9f)))
(br 76
(br 117
(pk 5 8 0xda8239bb49f8c631a71d3a0d2d5c69db5ee2fa7524ba1b5dec22f955ad9)
(pk 7 15 0x104371e26f4d3fc3507b5dff24ac99e1bfce7a8ada31ed28a898038d06d44960c13037be2701b29a31d4cbc456cacc73d6d41286d46fd92c86a0a9c74e7702fb413d2677646c2f101d97a7733daaea1a4ecf699c72992a772684f926d8517006cda899916309bb6b21067a85ecb6f1a771db4503e4a3327bbc15d))
(br 104
(br 68
(pk 6 11 0x4ed1767cda9224b03e8519868da9eff8f4439228d199368d27ed50d82c45fb5aa0bdb53e049a9f21d1f8ee110e8d47a382e585)
(br 180
(br 103
(pk 6 14 0x6d97cfff2366aacb6f1c8f3d14a92b236d2a3db6df844a17a260899abd6db687bda48b6d9e17a4ed2a3e0e3)
(pk 7 15 0x495d13239498d6ad71db4e00924be4b631d007cb3d74738471c0463489b8f1b5271f82c8f5d6ba641b4d548acf392dae8b8fa7fe30bc47e6a14d228f5975e70d9c2cf1f5bfc6bb8e31977357a9d1026b3f0588780d1f2cda823a63b58d8be0209a3d4c82c50737ea0785f24eb8d17c75ddb))
(br 172
(br 189
(pk 7 13 0x63a75754652c193d1988cd9f63e0c9e91195255694e132f9ff4c89129f1a5ab435c73d24956ceff453e0ddacfb29cc29f3d636cc8e163ceae9aa47a9274f57602a38789e3d6e658cfda7a33ed29761)
(br 99
(pk 5 11 0x8722ed766b0ecfa489892931b4ea8fc8a736f2a342e8bb357acf0dabacfc7)
(pk 7 12 0x24e3678817296d8a54629df28e49ce9e065727b4c553c90beb35d0f1c27d4cb5d7e5ae98eea8636f20552f8fe493c4e76491b67a180178bb59e49a75d51873c5ca7c693ff1cf53b8db41d49dae63a4b3d0db437d271b6b56d188f9d9ea91bfc71c34c9e9bed736b0e3a0fca50f7d0f8d3fb3a294ccda7ad761d253a875dd4bc78bf089a8f61)))
(pk 6 14 0x32bfea305a2ed5a40bb3e4f492189f4e92eaed29410ed473b18f1d3ada1b6fd385010da9ce1c7239b5476a3564b06a64f0d))))
(br 172
(br 254
(pk 7 13 0x158aa4e3604cda5e3bb8bec3b7f9c2fa1e333fcee4f4b04cde96ba2f2b244876782b3da3053fc3402b7a0ac72f28f7b5096d5245773305620c025f3fdfc6ff1d6a7a7761dbe1f51989f3da36d)
(br 85
(pk 5 10 0x18323b22d766901b52914cb22cda7055a9502bfc054ec9466c1bd)
(br 106
(pk 5 7 0x67c0a27fb45253bb44cee150ecf02b1de25d36cb)
(br 135
(pk 5 8 0x37d9e14e71a5771c0a936a638bed74913fbefed18dbc79d)
(pk 7 16 0x15b4448b7d180564f0d4ecd8937f17ca814fe2f951f43ed2216a0bce29f387d8b8cc89f66a4483c93dba3014a522547d97d76ff8aa77496d83feb47c94660fe4854e35da0a0543efd1836d792df122fe0a7693c371c27ef9cc37cdf380be3c833fb5d0b82bb77fb8154f1ed47db4f9bed51cd22db2a261f85b7cf1e938a5fc21f7cfedb052b2cdb6bb064f13eff)))))
(br 94
(br 181
(pk 6 11 0x6deb6d9a43c74b2440a7a4166b4bddad49b663a489a58d2852a1f415d33e07f7c0adad22076912f82a0b57bb6c1336a0a1a589f35ed9ff07907c9a3)
(br 92
(pk 7 14 0x4eb5413e027094feaa09b46fdf6bb278e77f1b3fddf560f07682524f398735327f6891775da193ebe04c72849e7fc16914b669cc7f6946cff2e511bd4cb4a9d6b3fe52fe933599983c6aa3308b0ec8a45da2170fd37b238ed707a9f275addc02d267366a48fc363f71c235e14809745f6b0a23308b3754d9ff0f)
(br 116
(pk 7 13 0x1d97ca6266d33e09ef8170e731480170687746ca7f9fc136fb0f8e7e046cf9e97c0f9fad5dada66468b693cdfc1e4049f5e932d4a4fe2ebc48eb53fa4cc39eb9d1983b81ed0221420f1da53fcccfe08f519b0e27829ea959fd5)
(pk 6 11 0x23d0f2e8fca4a10fa7f8fc47f6c1f460d2d6d19fe24c3eff8e1f98e878fe0956a9ac09a5c7b5ea8de2a7e6a9b48761c1f89a0b225d2a21c85c3eead19a521e596a00a6696ff8e91))))
(br 64
(br 116
(pk 6 14 0x3fce1ba656418bb0e256c877f2a044ec5ce564eb5bfd40a9491669b4295aa09fc93132b45e875b943846c26a73a3faed0ba0a05ab42a551b3fff)
(pk 7 14 0xd77ad69be2b32b4099136a31e8cfebe3b3dad35dad81cd49107b0be394b3cd6a348e69b48b9be95bf68133cdf67e07a047af1ed6b42f77cb205be3fcff95328932b46a050dfd973a0b0bbe5b3510f7d028f32e6bae37e58db356b722494bcd233412eba97cd546bc61ce8ef13ed6a770fff))
(pk 7 15 0x31c70b5a31c9ed6fd9bea0fae488a1f2cf40edb5b461447eda996abbb5a3bff50f6fe782c1af07bfadfa33fccce13bae946ead53f810faed6d185775d3844f1c3fa2ed7c76f82c4fdae5195aeba004e13fa0ad57999bf9df910fe0b910fe915a91d46356855330fdb3bb5689f9166eb48f646095))))))))))))
(br 182
(br 114
(pk 7 14 0x2c961245ef177654c9fce1b965ad489e1b8be0fe2f9ccecfac916b2d5410d80948665aaf69c156b37caa52ed06c0628cde1a9dafb5f3d913e8994b5cdeed67c9fef0fdadef6721e37ebdb0135fb24597f6cce1b83f7bdbfb2d5cf88786a0fd605e4f6a868be67a7d71d7427b7ecfd384f6fd754e6713af)
(br 184
(br 117
(pk 6 12 0x1176fb5e38a5ac53e8b853e37fe9aecf2d9a0fffa67c76617c03642e71b82c7efdc5acccfb60ff3fef)
(br 201
(pk 7 16 0x533492abbdb32c62f9f6a77ef9d9f3aa9b9d9c24211e4f2fd18aad62ec653e377ecce9ddb0615bfab34aa06ef299486743537db88c0cb3fde7c9fef09e8d67835baa76dbf69de76fbde67413f)
(pk 7 17 0x2fe7c7a339bfd43ba600dfd2fefc3e6d2781bce6767e9cead726b352c3ad6a47552a70e99e0d98ef2ce9d4cd6bf6ea52a7cffbc7edd7de6fcdfd781befdba0d33a1ead381b89fae0d4e837b58f53b6291e91d1ad66fb4ad74ca6d6a54f9f3f)))
(br 210
(br 214
(pk 6 13 0x5f0334794b58ea347e7694a0342ba81567acfcbe110bb05b3292fff44d3c76aed029e5f08827ad5f4d046b0a252a342abc7cfeabd9f67)
(br 188
(pk 5 8 0x2bc0ab309ec27699504260ac1d84e1eafa114eb28f4ddf)
(br 92
(pk 6 11 0x962da4445ff76912cfd4e8f0e826960abe114f29de20b40acebd3a02d95baabced245aa8bb4ac8d6b4c1e02eca28bc3c81af07495a1e5948abf1d3c1b26e9f13e1fa290a030f57cee3)
(br 212
(pk 6 14 0x26c791abe6340a2fac1fb7d02f51705e6fafb5a3d35de751f97d1a7a13d6137ca46a3d37f3e0b8f61b237c6c2a15aa1f1e9af16ba9639be5282a1a720bd12b1497d35422769)
(br 76
(pk 6 11 0xec25054c4d04d8dae9ed50fa84d5a73fff436a9d0574be47ef893b7d74a4ed178fdaeec2261eef8df6b2fd95a089bb71d9)
(br 68
(pk 6 14 0x8145c43c376b0980d043e96f4d541efece9226f86eed348504f05bd6b6398ed56b1d09f17849a79c32cb36fc7854d)
(br 254
(pk 7 13 0x1422ffecc69e27c76bf6cd5853a1fa746905245038ec869f0562dbb44fe3b305f4e89fc68159d97a2c8293cfdd4b327897a686ea1df579aa3d0513e9e59b7c3727bb46fc79fcd3acdf3dea9d37d9afda74df7a9aa10d67f8d420baffd)
(br 228
(pk 7 14 0x5d668d3655e4f05accb313c286acfef85076fd99d14c254e1f3f9f876c2e9e479ed187fa876d533d8e27cf4690a7d9967d4ef87ad6a5bbd6c827de8d2df5937d332475854ee30c551f2fa3495bb42ba8769da1)
(br 195
(pk 0 0 0x0)
(br 206
(pk 5 11 0x7c0b64b3d49e25e17eca3c3eea4797cb31a531dd4bc9e25e9a1b8038f6ba1)
(pk 7 13 0x3f614354e87f64052ce34f0dd9ab3508a56a5e585170dd431e279615086fac02f67f1d9b2b50828c69e6ec7b7826a40f84d9f33d70782b1759f37b593abb0bbd4bd7536c83ad63f1d94e6a853065d4d4f02a0ba85f17bab1d66d69b461eb597c2936980a7e0b0149f65d71a844c0d240f2682564374e85530f)))))))))))
(br 222
(br 196
(pk 7 16 0x1667a72b36d666d1e0dc17594d5fd5ae59a9c140b1eead67a31c5b6345559c3c8f16cef3d5941a74d76d9f8415b6d76ff1c1dacc794d5fd5ac36bbde8f54a77614d0d80bdb6ea699c3d4d4e8dc336dbe02c3dfd1df695fd46f6b1ad48ec14fe846b46c0dda2c28bbb5fb4ea69a7d678ca69d3f916954df084427ad667e0fe9a0a76af29ebff)
(br 201
(pk 6 14 0x5945b0ea14e90dfb35d3a6421733fd45d32b7691bb08876b27e87ef43f46ec2c3e3b2a1df0dc2f833598b320d566d7b0a3d377d9dff)
(pk 7 17 0x2682f87a75ff2ccf4fea69d3f0a206b38377fcdf9359cf4445990885f59c3de80adb6117fc6e3bd66775904222caff69d14e350bfe1a29a7d43fea179598d9eb5854fbaa82eaa6df89acf5e352f6c2b2afdfa186a5e15058aa9aa11358d3bfd8f7501667ac0d431fb19b0a36cc598cbe5182b58f5af1d994d317d1e1bfa653a86beb2d68f4d67df)))
(br 216
(br 196
(pk 6 10 0x5997dacf40c52a7ea5980cbe1dbad79e4156675469b05eb8b482a75da0b6b4fd0a3bb21c0caf7efaebffc52c3a9cb4bab6cb4b6d0ffff6e3)
(br 92
(pk 4 9 0xd99052fb2b3c2af24431d3a36be8fd56b0a8b)
(br 212
(pk 5 12 0x5a65516ac663ebcaa0a067ec5cf47a47395ad4a75ed32aa5feca5a1)
(pk 7 14 0xd2876d575205dff2471a9c132947a4fd6a9486fb95a593f7b76150e325ffcaf5346a858701bf7ae636ba55359bfff50ae82dfc757aa105d3ff496d627ece851bc2b377b5eb82c6fe051769f432bd4c55fd244b0a2ebed6b3348bed67fcd23dd5245a7f18d67a0ac5d6b6a8775efe806356bdfd6fb5b1e3f627ac3bd4fa2ed6e3a74af6fbd34b1d085))))
(br 106
(pk 7 13 0xf7acacd7508aa3c0981617a6a840d509df17133da0775def47a1c6b91cedcd5fb594d59aaddf284ef1ef05f6b74b3ae9a285ae55432043a82a1d73f04c89ad3f1652eac3c8f36966785fba169f59960edaa6b6a8265fb6a8e85e9ac63faf)
(br 86
(pk 4 9 0x17defd6988c8f34ffdde4d23d40f2963db)
(br 101
(br 196
(pk 5 9 0x913bca7d640359d76311749b1eb4b2ed63db31b5c1f48726eb3f)
(pk 7 15 0xdf5da1b5453d71662aa67f2a94a9e6c20a29dabd0f7c9ebe0d287be6fb6d7e842d8db6c6f94febbc5b6de7fc3edf27d78db6953e9896475f17a683a43aed5e82a68636dfb0a237da86be430ee8413d26db6f579da52d314d7c5e9a5d9fac899171dfaecd22fb6519c2419fd9ad6b6e663c93542060a2869337ec8fc4f59aed68f12d5fb648a7e3))
(br 196
(pk 5 11 0x955be554c06af2c8dbed6be32c85b63591d4d8f017acfcb3ccf4ed267f151fac89eb)
(br 141
(pk 7 12 0x36f5cdb037f6671944a51590e7fdbe43e2a92ab7e3f634d36c954265b0b1b5cef4f1de4899d9bbf1619fabbff91190eb26fa68fdac85553a1876cf2a298fa7e26478c46956848bbfbff6324ea111b3)
(pk 7 13 0x7f5bf46d6b791d174b3f893a9f0edff37951bd662a0317a983a4394a9999c0e8a94a7a87fa3b4061f595d6312c9a154ef2a001dfa6b1b7ef966d6b6d2c80934cd599b2cd4ec76a8d52384a43b3bcac3c59c62f0440fbfe93121fd8764f63af8f)))))))))))
(br 92
(pk 7 14 0x306c382fc1e49e3690914290ef0ec19cfde2ebb98cdd5dbffef5a53a647bc1ece66a35e322c1e4882c286767e38bebb29050294f5b23aa996b4eb382d30a8294c7814cea31991d845d55963cd45d2567794da61eaf074be1505ea1fa9ca4142633f5a60e99d4e3f55)
(br 210
(br 184
(pk 7 14 0x68cfef6b034155e3a121052b404877e9cdf135f29050d91fbb062fe46986fa729051be1da712105291f0ece60ecee6fa0d38767f5f05149fd4e0bef09874fcdf2ed9e0a1d52132ff5)
(br 188
(br 195
(pk 4 10 0x6b1cc3a1ce9d4cbeed09b543b)
(br 206
(pk 6 13 0x8ac6b22b69c4563a31bc2309d33f8dd456302eb59117a8f8a30567f539660fee134ab5d5650f8f2fa99654fbc1)
(pk 7 13 0x11d2da7cfec705ceb5c8b97cd6b309876b25ffd93bdce635b5475d42604dfd0d5f1d47e08ef8d3a3493477078245b6b33c1483661319c3c5f6b2ed19aebbb182406d5597f1fb7750c09079fdf61227690c61341b377a320aee9c7fdf6d68255affef)))
(br 180
(pk 7 18 0x6aaedef0dd46eaa3e1e4ea765d67b191a3e1dbb8b9906922bd2458dde2d81e150ae7b5ef8f406ef4c741ce34155dabb7be083a056820ed05648b16df0769a1cfe8e6456f916811f8ed4c4412ee83ff)
(pk 7 17 0x2ce3d9a9d48d6ed391bb0e3417119e39b813458addd0f0c5b3e9d0d04cbdedf8d23faafaec3ecbf4485021477ddcbe28cbbcf6fc797fde135467f52bb37fb97e347bfbaecfc1a23cdeeea41bd60869f3db3f78fddfb42fbae1c1a60ff629101dd454eceea6eb1bbe8723dac54a0791f0797dfda330ed73d4ead29a3b))))
(br 202
(br 196
(pk 5 11 0x9a9ec3816cd143702e7c8bda4ce0187dfb028e6fd93514371aeab9f33a4c3b)
(br 184
(pk 6 17 0x4367c86a6fe915175d90e0a066a1114df598ed16b35aee98980a261f821d278674305d682a61d93c0d2905478981f27c663a730de1d8ad1a9ca4df7f2784c4f1d3f)
(br 122
(pk 0 0 0x0)
(br 204
(pk 6 14 0x4b268967a4d59f9017c9fa2f598723c2ab3e26359bd2d3d9f59cdc1a6b23d2d3a674f9f459856e89f5e27d3414df1ca729ed21c53b1767291d)
(pk 7 18 0x26537ee49e30d54dff0f32d69916ba5a1e49ec38d3cc65308eb27bb44fefbe3bd2e7429d69ac8aaed479e59e8fd6d19e9919d6bbc44f395b3ed5c42a09ed6b379d84f754d5399163696b32193f7cff18b0b03de54daa80bffd3a26142ed0fba744c9e13dbfdf615a4d76b446680bc5fba5acd9fffb3875424d)))))
(br 188
(pk 6 12 0x2aaead65d3b4135da613aba47052f4596d66b4a299f69f2785845bc7d7117c766d6454e98e53f2c28ee064533e1a6b98dae93019152c2d184d5d479fc3fd7ddd656d67be0b84e9d9)
(br 184
(pk 7 14 0x299af5ddd1606a9a29c482b367c91f7829ac112f86eef4d0e0fa9822d9c668b770ba8a8781d399f33fdc9e10f7ea6ef4e93d144cdfa34dfaeb4416fe21c161d0a532f93c0529a64f2440fde730a6870f875e4294a358727f502814a73c4fd2ba9876b055059da09acbf9f0be83badfd335bb8de7f1fd1cb6a18d045dd051a52873f)
(br 122
(pk 4 6 0xc6710bab30fbdea9d)
(br 196
(pk 7 15 0x20b7edd46cedd40cc88e987e1134a8fcf3bb4bd3a27c9126682f0a6e876b2793720b5d984b4f93fb4b3245a5e9dea0f71a77b89f3bdae3d3bda7daed7466b48b88502e89f7a1791553aef7145)
(br 204
(pk 7 17 0xd993d4b4e89fa4ace24de9d3b693f92d664f47b592d3a4e90ecf5f6b27d380aab2b67c5b6b4d45d3a967fc694e8d2354f51172fb1d2d3a958e8d992ea5627ded903d72b3c2ef16e59c53a4f2cf58512ddefdb35a1)
(br 76
(pk 0 0 0x0)
(br 104
(pk 5 9 0x1276944d1e29b744c87a73754e17b5a9c694fa8138f529d)
(br 224
(pk 5 11 0x55adfabcde2bf188bca0811411f6ff3ca71f91fbf0ea1dac1174fd110fb8cefed)
(br 74
(pk 5 14 0x2a3c6b0a0dd3e8c9b81759aa7ebf61437774dd618bbd4e8175c9ba7565ae72bb5)
(br 234
(pk 6 13 0x1acc464f10420e9f585dc4ec867ef6b3da5068b23a0d43278990eaf2cb4a864ff2148d6fc152204ca6c81f1d43015911a18993c29fe3)
(pk 7 15 0x4b25922b0988ca7e505dcf23794bf71e6236b27e6a14446cf3edaeea8d35babb5667851a5b3ba776104dd4fe7dc172c8ed0560fabca44474ee12136ff8b6d2f4e90d054d2b133b99f63b5ff08b648b4bd3a67bb42295f51bca4f2a729dfa9eb298e6a7431fac93aefe493b5a3ddc88c74a608aef5438527e3))))))))))))))))))))))
(vacT 120))
(vacT 160))))))))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, true)] (rootF 4) :=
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
(up (br 186
(br 178
(pk 6 14 0x93b5c0b688df953abc294501c6253aaa3165beef8959f612f0dc4087ecac3712f49c2dbf8c08d4e6203c58a53cbb37c27f194afe21)
(br 176
(pk 7 14 0x15c6c7749e2bb2eddcad31e25a2ad6bf8846dbcba4f74cc674bfb6e498e2d4e56a2ad131d712655e9ca19fd6b588e87c4227d49958c953d725f41c10b5d06ed1caa80c61e8bcd333e4ebcb35ca4524323b7f18fe2f10bc8552cf682288f71a225309a49fd979a27b378d9fd95275d2ea5)
(br 184
(pk 6 10 0x9cf6d6311769632138321395efe6d96dc57a631c9d4397e374caf53a4e533b0dbf80e3e5d85a3113857089687dfccbd76ee57228cb2ba833be21)
(br 202
(br 179
(pk 6 13 0x29aba399dd20386419d70af86ae19316ddd20389c435374dba5dba524bb6d95eac4473daf2c4a6e66c4bbd8b743714ba4d7bc8270395)
(pk 7 16 0x32f62a5c7bd021d865f00b9334ca4db1caf084fd5cf7842dd07165e8e21a7833162c070c87b790861a5e485749976794914be62f901fa8cbdd203dccf5a56504ed13880e19f20f44ed101dd37d4b1441fab99d1601d258abe9261f9007be8a26c589ea589c8176a2ce15cce27a6cc565e03ff6bc62e5e4545a5b44077bb7))
(br 160
(br 201
(pk 6 15 0x138b581eff9e5f6a67de1d642ed1c597a6ef7a499ddb94ae63ae6b1157f31bfe7fe98e9c75a8abfc375)
(br 80
(pk 6 10 0xee79bb1d262cbec59f1dcaf76feca2995dfdbecb4e5d976577f53b2b7c445d9fe9997f51b19)
(pk 7 14 0x35a3864c543c674e5ed0709c5a948aa474ca6cbd24cbf1e504389d97ac4863b4d1dbb33197c318e41e179b689ec5707a73932864b995ddd6a7b638a862caf30e73762386453c645439c95fa983bfab15d8c1c275db1d634d1c7c0cb2eb9aee91577999aef32d6ce413ed079ca66cbd8384e4933d3218c7861f159cdde37f)))
(br 118
(pk 7 15 0x6b1af8cf48a5f8f90c63e43112f6435e7b35c273d2fdba867b10bdf58709c13ac57f8a3104e7f7bc6f46985f56f8a3ed16e8be316eb446ebcf74e21af948f61b84e67c51103e8a5f97f282207)
(br 230
(br 175
(pk 5 10 0x1374b2902ce2450dc56d353bf612efb276a59c570daf82ccef7a2a2d9f2407)
(pk 7 17 0xd60380cd7b44f7ef434b1ee2d021ea58d9eebdbb4e0c9ed2c1918b4a9686939ec07065fc4ed13fb70358114f2c165748d289ec334c24e47d62735c568cef79c2633d65eb99baf065ecb99ee2edd4e48a6b77b6eb45b63d81ca7a8196d9f61d4eedd0c2233fab6c6c569f6070da1b747efe1273f316897e9f9))
(br 182
(pk 7 16 0x15aed0cba95d045f2bb4aeb5e4099d7357865ec18b2f5ccf75e6c23c311d7cae7f750cabf58058b451872edd20a9533ab58632edd293aa195f235a1af8ae5694ba99c2b4a5d4cf9a896beb98bf4ca72f0ad76b58e13da9a52f7db6ca71882a427435f8162d971f)
(br 120
(br 154
(pk 3 5 0x23da8a9fd27)
(br 197
(pk 5 8 0x1917e998a197582bb32f40914192bf5414590245a7b7)
(pk 7 16 0x2ba5b441f256c50dc634e07d1c4711d2c6ef7e2b44620751d2c628b68f9346c4cf4c3f3d8c867c50fa1a9d27824b80b972fc32d6df5768a198a190a34fd4a63135a4e7eed21f50e8f47cff7618a4e1f5383edf53a516895d0c3d91d8a2d190647e7ba6a715fadf453a99fcb4193f752bcb062eb4e7b1147e2cc56345c1b7)))
(br 175
(pk 6 14 0xf21d42e97256b131b3a9cbf298ceb7688370ed325e772648b33adec41cd7ffd03739d3c094d6ea7276af53f9949c3602e5cbf1b4b58bb48b4cdf2fe9efa3b9fe982f5d5c07)
(pk 7 14 0x14e7bd0c95817ae8153b2db88e19046dd0e08ca115391efa3dd7c1c3db74365fba21addae437f5d8890c8d5890d2746dccc699d4ff629fd774e5bbfe5fe501f44150ce286e8a2d07339b6ba06dc6897ef10ce280fd50c0381a5b83741c40e83a5df7151a862262afabb0c85fc1c3f1336d1a7e40ea9f411c9981c50999da219a625a9917038aa722db9ae077b)))))))))))
(br 178
(br 160
(br 97
(pk 7 15 0x15e7fc2413d6ad2450d79ea2c7320c5a5af1cec4af4584634186e6a65adc1ce791a4d32c5dc612290bd5d546b3db99ec934cb93ffa8b7183cabee65f75a13dd32789cae461b9bf67b92143397cad167851a91d349631d1233dd345a4a945f43ea477345bf61453e87dfc927ba7bb)
(br 94
(pk 7 17 0x1243622c529537991e65e114d5691dcd381f48c95763c6e649a72374d8f24a76a1e14593db0aadbe25b98e622fe1be6f5f4feab27df860257aae9960e09aae989e13f4d56f413f7dc712143e3257d2989444af535f55512b963bb9682d5ab7d569cdc848a8bc2d3bd56299b9899d)
(br 184
(pk 4 8 0x496faac85c6e1fa457a0d5be451b497f)
(br 204
(pk 6 12 0xb148c3ef4be253c9232466f2d9f6119e4ad1777287a60aa4e91ad5c2bb90c4be91ad46dfe9da20929aac4be5a2a5162a65ac5fa56e4ab1b173f1b97f11)
(pk 7 18 0x125e646c241883f4b09843579914c4a737ed237585ee4e5693ae0df0962e2e2db21ab79918dc8ab0d6e75efa07e8273175f58e613be846357733a0c557e2c70ac5c9f6b4d2ae4a7c3513e5a1d5ac4a0a2bbe2d68b5c2b38539b960e125ce385f4c22d49b9b53c428b1dad16c9c5e0b5a7e849e1ba98a5458c356d68f1757ec6356d6dcbd)))))
(br 176
(pk 6 14 0x25f294a5f5b94849ec0561294a1b2ab6bbc63115fe6526dc4ad77552ff5c12495ca9516ee7fd2e22adf39e524925fa1b14a75adc09864a7752ab661)
(br 184
(pk 7 15 0xddb08a5567bb2b56c5a18bc90c635e37c62977301ec49756528a52c774b9c8b4c40714afc411fb1d74acaf1b01fb9d35bdd9ecffa4948a6bcf658aeca43f6f2dade45f29f95d94898938ad5f49530f97f5b0455bab30925236f9ff52b707c29a4c05cc249360b31af0a4a57effedf46f9194c5be92b72fd2a7b01d2eabe7)
(br 196
(br 182
(pk 5 9 0x35c7eb983e293ae7a2a0984865fa546fb3d4a0a1adcd84af697)
(pk 7 17 0x1acc58a7855637cc47c29b9b5a038c2ab21e89ec3eb7123bdcc73678ad73bc8ef73678e6873c8ad2d1e14b9f95e578eaed0268adc24a58a7b43bcd0d32ac2402efb7349e9a468d629be30f92e612ee3f558f97348d8ab7790fa34d9ec078b17e80e91a5cb7434080e9725dedce1f1dad8af58aacab0f895ec6107f5c483f5b82413d9e87a16ef2e450958be516a5))
(br 192
(br 110
(pk 5 14 0xc54eaac245a57d6bd58953ba2e70faedad6e5f49)
(pk 7 18 0x1d5165f841d8a39824be2562c597e118217b9ac5e125e8105886a60b1cd7ea4697438ad21add56066f08892c95a040705ac5af1612a5c11aadaebfd1156b7d70975f7140709815dafc7c20e12a9adf4485c8d78bbebc592ebf360fa3456baa46125fa5e489739bb92e5dadc44bfd13fe3e17e8adba487cbf6b20e491075b9b1443bdbe36280e97e7))
(br 202
(pk 7 15 0x2ad8a0b4b8dcb7451765f22add57078bec58796ea6737b20439ba9ad264c225ea68a17e9aeffe14b146e25abf2176f60acf20d398a27948d2e1156f0297250946f5e4ba17628b491abc30a5c16af438746fce1ae1685d7da229e8994611ec8a52481ee712b987d5c585a79cd4614bc9)
(br 182
(pk 7 16 0x114da1b215db585112adc457b104fb451f2fcf2918bf4c52821144b83b41cdbc9733d7baf104731fb1758125c1f791e4dd098f384bdf522a39a987de4f2310f9e5f6860fa1d3450c44abf3a80ad1ccdefc29fb424ad05c944bebc3f6e610c482d6bb128f9ed6e09790fe38b)
(br 197
(br 185
(pk 6 11 0x7fb4505ff469272471639abf1446d580fa46614540a4e4b0c4b869fd76a68e535f0138b12c54bf5)
(br 212
(pk 6 12 0x5b8be03b5c2562b71f026acbef60d16f12b7ab58984c5499344485274a291a3563ce6281abb5b8f9ecad299ec26d6bb2ff5)
(pk 7 15 0x12eb105cccc07168584a5ebd275f9273dae4242668e93a9c5ab730bc4b716dcd796e5c985aebb1447b62ae79cbf4257addad4c074e97ceaab02c4b0cbe7eee4c216cfb0e63e820946da291d79571b0cbe7b4bef805d792b287c075f9be81125597dad2e25d4d23d12fd092f45)))
(br 177
(br 185
(pk 6 14 0x48c6225c12856738c296cb73ab49d232f9ec83862919cc4b8e69197d2ee64a27b0e64a27bc1d568e07411aece7629f9891523af)
(br 161
(pk 1 1 0xa7)
(br 195
(pk 6 12 0x185ce375599fad2ec50374b914c42542d15f9dcd104a4e50dccc2679b311d0a14b915ce62733d822a84c6fa0df9c61b98bf3f08c774b84a32d62611b312fd76d1116ad0eb7)
(pk 7 15 0x628b8148ca556be9165682b562621291aaf5c7fcc5232fc18b17fe91e0eb15d9561d2962ac634c211426577391cd162ea4f2d73177394594b157eb72a2e6cb7d16cca2dbf8a4bf43755b9524eab41f621ece58cbf4eeb97d6bac5dd2730e898a45095b90ef62c4e6061b9d5a04f641c0cfd3120e3ec558a3a4613360cb39091ba2cc427d5fa83dffab5be89ed23e7))))
(br 212
(pk 7 13 0x2fc5b58a4fa2d6295dadd7d1f1b1e10fd588785eb84abb750ae2adcb7409b15693adf14c2d112887cc69c1bdeeac6fd720d89afa20fdb8918f8deb987deda2b7589850267ae682b72f94f5122ac254e0962bdafd48de41b5f62824c4078de7)
(br 187
(pk 6 15 0x99a3e05c0fda849bda3103de2944073dd597603894ab2fc3e975dbdbca38e76fd5914bfd418e884ba87d76d75eb7)
(br 157
(pk 7 13 0x55a084a91b5c7cf63d9bd62288ab09445bedcc12a0f8178d367baf1af2c6d73d1284784eba25f456b87edc18aad96e60df45ae7b2fadf9cab5c8f6d2cb1eca6091a82d2b4486af68fecf6eae10a4f6d1ab41b997c1b8947d6e61)
(pk 6 13 0xb125f7dae85c175e9382b54aac0b55f3b5d0867f1a588386bbe784e767e8458835769ca598eb813e2304ce6bf1e12feac6e408625f37cbf02f3c4657862afd12fbc9cc86bf45)))))))))))))
(br 176
(br 194
(pk 7 15 0x149ec1246b5a11e883add12aec46a1846eb4d5b339495b43091f3de0cad94849569729d16e894f7ce088626ba907d0ee504d894f6d1176866396bc23bda76ad8adbaeda993ec45a38a33e827b2909a61f04948a71444124b8fd6da2439261)
(br 202
(br 182
(pk 6 12 0x1bc6fd7cf0842f8872f554e724410a34de4bd05dda0872f554452e3f8421293b4ad71b23ae4cbd2e6f46aad72227a61)
(br 110
(pk 7 15 0x5fb7638fc5f047e4c5772fb44a42fa3bc4d8978aaa9fb1d6f4cd11733b2ae3602f5b3d093147e132faed6e291c71555f21b2c43a9da2c371fe2b74bf5e14608abaa9ea343a2e4ff57e4825712b711)
(br 210
(pk 6 12 0x1734b95cd8fc572e5bc65e6744608e7645cc52bdcba7fe4dc085c6ad83697bd04355a65bbca8174dc445bd597c4a52108918ae2d72fba52f5b)
(br 90
(pk 7 12 0xae5c973d46f3fce5d3563f84b295c6cf2bb3dba95710dbbb44ae4a1fc6dc40884a511bdeead94d214b773c3839b8575cd597d76dd34494abb760eb65cb1da2b14b293c4f6b568a5d7843979ddb6cbda7c3f4cbd966f55)
(pk 7 14 0x156527ae2c72a3a69bd9b6520af93d932cbd621335e2d048f612b93484f0cdd5f061723712f1281ba6524f8978966e2d713bd54112bb1eac5aa7636e257169173fcbc13ee2d6aaa1d1221)))))
(br 184
(pk 7 16 0xab0fe0c612b9ae5dd3af1f6131f7c4637e7a7615ebc3e22df922ecab120faed1cae35108a556656bf76306ecfb5add7a24d5810e5fe9d2708421fb12ad90a9b3e932cf1235d3aeab7f1487d6e7b138308385a57085176b45b7ad707c48b1d70962332c666e95c258dafb69584349cb4f5bf2411825ad5c1305dcc38704842096f8425f4bc9e7)
(br 90
(br 182
(pk 6 11 0x5ba18c43e0993ecdd633d8d1ed0dbcaedb5f03e62ab2adbaaf53375ec68316373dcb7ae8eade1095c7b2babc213c53bc6f445ef)
(br 197
(pk 5 7 0x6515f561f63659b810f5021752d8b55d5be7)
(br 106
(pk 6 12 0x1bc5f1bc2178962b91846d5cc69b74a45d7499e624faf78c441cf7894ed966f56799697e31d528bfe30a76e9e7)
(pk 7 17 0x20db8be310d084b958906dc21128c4a449270263f6398a6ec6f797cce211d3628bb1aac10774d5ce4266de49f5d41a57777ba6062830cbe958fd6e431fb063cc34af210ae0dab2ff57bdba250fd6c7fe0bbaacc211c6e995b7f0f6e9f7b6d2dd4cf127fabe7))))
(br 110
(pk 7 16 0xc398a312bf3dc99f45bb8354baecb51c0ff15d79e58b910767dea5c10423116e9cb071077b5624d10aeee5aff8979d575b08e16511adcb664be2d714b9722e50bab639a2dc45b8a55892be7d2b6575d8a23c84d5ab7d52fce220bcd6a5f2f3ab7563be642ede7374254d723beadad61dec9)
(br 182
(pk 7 14 0x235fd6e8a5735a9ed4cbf72c670add24ad68852e5ba765718863092fc3d4ee637847c4ae2131883a4e121792bdcba9fee97b042f2cfede73cbb505c4dfcd583513ec895c3c39aaef1aac2221156c653becf4b2763f5b63dbec10848c41aae8ef3bd)
(br 210
(pk 7 17 0x314ae3f2e4426897621117086e573375e1e6e58d759e20e087badda2f67924f562df49dcf6f7a769bbcb44b4ff81f8770f3b3c23788715e95610b47a8a59e023d1295bbd1b25b44215cc5aae242d07c7116ba4730d79c51f6df1085254bcaf8a62b3c6c74cf3e98a288afd4086ac4888283bc2574be296e7b34714b5d35b)
(pk 7 15 0x67d1632fe0d8a0d0840858be260d2ef678d884e992c1a312912b18956cc3a6ebb25c3776b215df90842add4575896f4706378c3b8dc87358ba51cce212356e7b1fb3c6d6297021ab67821360ccd5a4c87ed89b6c6cfbb9bd7904deff826bb293f2af0fe69836086ade5969adc1a522408714aeff8ab2afb505d2e04d5a5cb7839b88bd))))))))
(br 184
(br 194
(pk 7 18 0xa643f27db745fa91d7aecc5d4131bf5e480e045c462a9d84bc8f8b11f79a61315eb629d94c407bb6ea5616863241f6b2b8af25fc160389c295d8132f23709d33ecc79c1f642d652ad81257ad8875f9f29d39882cdd2998a864984f697)
(br 118
(br 196
(pk 5 9 0x739cfe4a5276dd03a084eab4314a5210b06b9c9)
(br 192
(pk 4 9 0xe01d2d24e22d13b065b87c07e76b)
(br 160
(pk 6 12 0x9229ba9398d7ffc4e213bb94d297bfa139e5ad8f94b70e6b8e37d21b5a9b5c2792ab7a0b1a65a19920cbba1c1967e7)
(pk 7 13 0x579c400f6e86325f7b09c5a0f97ebcb5d1a190654edd0384f830279636b11baa6530996270dac43e83aeb9e1c0ff8ae682f404f6eab0cc1382758b28debe1d7308e12d75a44ecf8dbdaf927f4e2ee0caed4dec962760d4a0918701fcc9c5be52d5b29734b1aef483bb648b4b98c83eee6f177b7537be7))))
(br 192
(pk 7 15 0xe528b47eea9211d56d709cff865f064240755dbbd8feeeca038fb534b9b00e528c58348ee629583508c49d80e82a7ae431888389caf90bb539c2145570cbe55dbbdb7462432f8c7c984534bc95580e3e1884ba8fb1f4b807d236ea5cb72f42e8b84edb972407e7)
(br 202
(br 179
(pk 5 14 0x973ed40b9cfd1b63c31f849487ed3708f874ec27fedbd7c9657904e07)
(br 154
(pk 3 6 0x738ee9df921c27b7)
(br 181
(pk 6 13 0x86ae2bb88dcf395b8277957a76e231fb756ff2b298985f433d84f24ae5b9fcb2bc275b864f6572f8921e5)
(br 171
(pk 5 11 0x29de42886109e859e9dc9338641933a4b5a6c0c84c97b)
(br 145
(pk 4 12 0x15e25765f4243765e13a5d34bbb82cbe19)
(pk 7 17 0x4d76ae86ab1087edda370c9dc322657dceafc83616952e37f20d5384f565f17309fc97ea7d57bde865f099a609c21bb438af49d9e5356794b05b3e9aec6794bc5af560b1ddb6bed582c265465ab099fe0b7a930a221d59e52c174d77732ad4c4e2d11338250d4e3f276138522756fea1f90a22ae994d7c903089f213b74215d9c4921bd3e7))))))
(br 182
(br 210
(pk 7 13 0xf69d8273de36946c2db9db85a527b084521097d23c5507b2d476965d332a5c2b48748c216fb3d2e94416cba584ed9f63e042cb1a6f4bab17c5a17c6a1fb69631bc839732f86191a38ab536f5b8621f2fa9dcc482c270bf5f85e22758b5cdeb990b907960fedbd)
(br 106
(pk 7 16 0xc56e9da084bb775c387324c7f377ed5658892de08a15b8c4fb5f0488a7217dbb6f04c204e7efdaad731842539375e5b96f2978575594b6c4c82ca7d53b659f424787a652db4b58b5a0adf5c30bfa8257c71f06a1fa53babf6861104ebedf1263534721ee88432842a6de475cc6fdbab48c166bcb083a46dbc1c0b1309c1084e319df9)
(pk 7 14 0x2c45bb7556521a95cd9bcab4b379fde40b60c7ca9046c40bd8eb997b7556362a212d21fc6d0e3504afae374354ba3968f6ab06afed2b5e58a89c2d54fad20b55a5ff635bae3115c2e4e1fc217f52e5a42cb6e635a0bd7559b14c621210a1863ba4ed9e836e5a20e8e61)))
(br 196
(pk 6 14 0x6b84362fee1c30a9dac211894abaac277aebe8c82d73378499f7982ab6e81c2b9b15c7dba1380e4109c075b897932aac42f41f05baadc9db740eabe7)
(br 160
(pk 6 13 0xca3094d83b5ad72b8c24509dba5b87079a7830faad42dfca6fb3e8bb194cc70efdbd0188d4bf4c3ef5dc32abe7)
(br 145
(pk 6 12 0x307a616a7091f49c30d598dae1381c115f0825455df6e61075d1c6d73ee074353b70b9b1c56dc0e97e7)
(br 210
(pk 6 15 0x7c1f169cd76ab2dcb7f2bb1909c3f49c5cd5f6e91a5dba8d360e6bb058fcc4071f184279d9e5ff7745c16193cd5b746109e98bf4e530da460394373f25f5b86496a13089)
(br 110
(pk 6 15 0x1623f2c5236b5dc37f4621696fd948824bbe89360e52969cae6220d1ae0d111fa9d3bbb0b1f258c50c245121948c47ecbe8216115384a4e3e5a3dab)
(br 175
(pk 7 16 0x38ffbe8cd946229b0758ae603bd00e17830f4ff56eebb38a5a5caf5d85b584b0b57a62d138ca624b11d62b98b7061382718e1debf603f8995fb15d97060384e12e75a69d8555701c2ca6ca0b01f1c1a540b5ff3d6946d37a6aeab329dd90a56ead60b3d9c8a6ae7efd8fe07d7)
(pk 7 16 0x21aacb7c186e1627a07b7432955b775c5f0fe98c4076e94cfa0d2ad052dd59f18a18447f6e9688296aba60395603888ce974e642ab4b67c622482dd2daf1385cc0f6e52294bb74bfd5043f4eca4c50c6fd580e8201daec1aad73b743364ed56ee0d6b4ba5a46dd2fa9a18c44e08b2949e862038669c271b76e13a0a19b2ae9f8f9))))))))))))
(br 202
(br 182
(br 110
(pk 6 13 0x1e72f2dca6c852eeb5e535bbfbe428a296ab96e884ea918330a2867b7abe431f6f3560435697095b9ef69237909d0cf62fd48dd4514511027144a145a18948dba525f76c1)
(br 144
(pk 1 1 0xe7)
(br 177
(pk 6 13 0x910c74cfc5af97dc849e972ab3d092285b0782d2d6ee97b2ac96b75582153faee709fc809ab5b914571382c452da108b3dba5faf)
(pk 7 14 0x1297c7b973b091ebc46f484ae579ecf412d79ef356ebc89c37896e46caeb109f2f06de53a8b10ba5b6272ae6eb6c2775748aea7c49cb7a5eb825d26bd7bfa5bc56cf3cba42b8852c8b174dc44917b5646824423784e57085ec1397dba10951ec7b46ae756dd3609d1a91f9861d397aadec1d2136eab457bcce2896f5edd13c1))))
(br 188
(pk 5 11 0xbb48dbb0c0b5ccde9625b722ba8a40782a697)
(br 160
(pk 7 16 0xe8fee72f7384cac516139ed30ae12ed3dd3aec3a29d7357dcbb827c9784e450dc33ff1ddffa19d8f6ed0f7727fb53babcfe13738d0443b4c2c3d0a2daefe121904feffbe43dd387445dfd3ddc8a6198bd0b61f26b84e267461fc90e309bcae1875f1c53291bd76f6fddc9e4871204ab826e62250e5011715789c3bdab)
(br 177
(br 185
(pk 7 20 0x25cb4168bb075bc5893dcc5b6b4f58e4760ea72e67f265ce60e93b9fde17363c99c1cfff39b139710935ccde932e383a85ce5426e9767c5b2f9667a5c7f265cef648d2dff0e6e9a11387374d6c138d85eaf10ad9e25149dda49cf6a7af74b9e2d5b50e2b44a6ad83)
(pk 7 22 0x5cdd29daec3b56521da8be5eee711fa337bd870fdcf1697c5316ac71cf2ac0add23f4312647f8b0304970fc11a778ad1438499784eaddbbd8ae1ba6e0ddcf16971faaebc25dceab8b0df1438bc4118742773e2bd94b444445a05871f9b5f))
(br 179
(pk 7 16 0x1771a13432de04813a80ea1be8c2e90894a5c91948684e629e84ae6e931425a53619e1925f8add292a10ac958333ad3bb714d2895bb74c20913a5eafc82d84f6e15d87b7290b08a2ce9058457207654b8edc52b80e25636758b228c9e4488a131af7987cb575e148dcf6971bd9e5085b2b594a5fde04e30a591d4fe4ae792ba9d1595ef2dcde5226ac51)
(br 181
(pk 7 16 0xb09578e97c0b097b5b81bb3d2f5ed6ab4395e12cf3d976b93092652eab68956f61909f144465c533cb729652be2a04162262ab67b6795a12f376bd027b4397d83e70657d558ad2465fad84c51142c38e8076b9d8ad12e9d86774fc97524684e4353b58e80773cec9db45497286d111c4986ad83f25b83ad1ab6509c32f3ef)
(br 183
(pk 5 9 0x12ef6d100712f93a5ce4ac610644f6e5257ab)
(br 174
(br 106
(pk 6 13 0x344272b9ed9e3db442774a5bb59487a70e8f6283b5d87ca0e213bbc6e2519f9087a7795ccc25bb1dba52433df9b9)
(br 195
(pk 6 18 0x93db3c154b75c8688b229ff6e523146676977fc8b3fca53ac38c3fd10edc268443b76284a1598bfb314276b94ebf2286194b3cd1294fb16251d21b2fbcc58d0256e93c5bde87)
(br 203
(pk 6 13 0xd149d9e01d16ff9289bc93a1cb4b8a4249d9fee203dcc53d3e46f3741b396b74d3bde25b1d72cf3f6613bdcfc80e191b1d)
(pk 7 16 0x576784adcd167adc344409b9d4e2543b70df0cf6ad9480fa23a6291700eb745769b0b155b1484d6ec57fdb0ba686fa4bcd2b1c97a229d0ffa8792b292a469bdef5c123a43ae253ff4a425876c24bd2f166ba2cf64ac4bc5b89428b4bec3ce74a1e17b58a89c344a73fc5ab6e38a689fe191aa4521791dae240882aab6cf3fbbc5d2b30f9))))
(pk 5 11 0x19064c3f890dbc03f732f96064071557df52d87b9dbf9c5)))))))))
(br 182
(br 194
(pk 7 14 0x3b4628b235d44a127b2beb86f1b5cd8312dd2b84e317b5655a461209d36ec32bdaead8a5e9bacf798609cc4c22355ba64ea94b92fac272ed0d4c273c0b7967928849155b431113b0946a94b84eada1c11f)
(br 106
(br 196
(pk 7 17 0x5cd0172b91a571f15ebcdf6f09de437a0ee8210976a4cbcc87e8839044ef34ca41456e31795cd044c10949b63ef3778c0842753e087fa6b84ffb2bd5841cef5c84e217b4b5cef5cd582cc2189421854cdc168613a08a704de24ae09f0eab45)
(br 204
(br 174
(pk 4 5 0x19a9cf641144d76fc17)
(br 218
(pk 5 9 0x13a58b5ba6797d23d7287a4dd1458333d233c2df09d2b)
(br 185
(pk 4 6 0x10d6e60f356e64622f84948be7e8737)
(pk 7 15 0x1d239b7c176e60c33f0ae760b2b841dd291d30af2c8362a4642c1cdc57786ec7c60c3a3ea71882760d02570e9b70fc0a0bb065092f2058328497e6a7e0908441a6fb7a79bd7813883a9a469f5908c495bad798318ad278a0a468eb91f15c3ed6dd866107cf65f2b80d3d9ad41378c3a42310c4838484ae266bdd33717c62a12b859a0ee95d8375b7451))))
(br 118
(pk 6 12 0x37c21ed67a2d04ce3c69aacf121875db2c25947cb7285773b144a15cde25cde3370ed78bfe52331)
(br 174
(pk 7 14 0x572908442ea79fb537110c59e7b0843dd0c3e2b03a7d88b3ebc138c760eb10f8931bc51c42087b77c3daca2bb2908b6d2c20e1b87a73e24bb1041e584842cac7735d29c3eb986fc84214edba31e74b61caeed8b3b4255edd29824367)
(br 94
(pk 7 14 0x1e2271b5cdd424df6e1bf76193b5cc25e2f62e6db9d8b99f6216bb6d48f8f30d5e4348db63e527bbb07f6e1f6d94a4612dd8239d15b07290fd07ebc646bb09c4248d3b7699c13ae641c7c3137bb441c27f211d72e709c42469899c9da347c37a08c70709d2c4d7d3)
(pk 7 16 0x3c48fba120e9be9a4652532e8420b2909277e2076357396cf1f65f085e2ce694bb232b8f820eb9b7edcce1092c55731842109dd834512e66f530851a03f4d6f734b5394a47c2b1bdf61d2bd7896be91f9))))))
(br 210
(br 174
(pk 6 13 0x1fd1888427588c208462ea79678646220efec6f8a594213909d4212fd8b14e7b09b975588c2de57)
(br 177
(pk 6 11 0x210c8c418517bf4b404dc885bc163d8c21842ee63d84e308e91087f5c160975af8d3c41f1b05e3186461844778a478c2d313dcb22e0b56c61284c5a557)
(br 181
(pk 5 10 0xf097d2eed17d9c226beda956caf6e9499c12b9a84276ee3b7)
(br 175
(pk 7 15 0x17333dba35230212b9d362c64a315a8636efb11a5d79f1184be0b175e51a7d845b657d75209daeada5c8399457d72a5ccaefdb155908338669c8438aa12c84c871a2c945715d7cba7d86277c27defbf71a2aa4572569f590875fb97af2dc210625aae2beddd8145952e473ffc5e4be138c24b0b25a72e933ebeb)
(pk 5 14 0x78883a584e57094cf5e30b287b097f5e20b156e94cb1eee6096fc63112dda6f9df9)))))
(br 120
(br 118
(pk 6 9 0x2c277e3ad52ccbd331221229c09889658d6c72c6d62468d89f052f4ba62f87dadba2583af87)
(pk 7 15 0xc5a51852e974cb15b842cbc247c7b23e3258c2fe168495c4a23a34252cae2bdb8c76f042bc3ea288eb6fe453babf6c85ef1895edebc34ab700b9de0daf1b3da1d317da512d1da5255b98f5a12571b1f0b11c1655895fbf1048954cc6cbc2dfb35a271a169bb97aad8e095c77cbd7))
(br 110
(pk 7 14 0x8b6eeabe1225084626e96512f8346ec10897d439ab0e1fa9c5cdd4b51449fbf2f1ad4b82cb698c6bc3df4d0d2e3df6e12ea974343c2cb487fb2dd0c2131f214e5eb4bb462588eaf7dbab652a6b14be5e65e6b8790f3f8cac93d88c4538e165a08b2f18852315be5ffb0b70fae3e7bc93ab)
(br 185
(pk 7 15 0x6f61cfea64166454cb5a0b5d6d891b5bae8e46a5cdf8e17d0c12315a9d57dfb638feb82e5856bfa0d33cf62838a65b797a1968c6e58f87f13fc255304286977b14c422522a5d6e8631f105dcc91b0ec731c2d2e6cb93a862b7fdcecc6450b4b95)
(br 195
(br 145
(pk 5 13 0x63105d26fd716849028b2282e590373b71bc6caf4c214b97236087f657ab)
(pk 7 16 0x18b3c31636430201995d06d56ed65a2b94891f4b5a53f8aac8467fd82e5822a565ac18c52c12315599c13070efd8ce82ab25ec86c75cc19046257d7642552e0c4d074dd83ac419a2fc501128ab15c8f0ba744a13725594896c75f0e2131aadd23148c1f27213051a91fecae5bb752e820895e9859b))
(br 175
(pk 7 13 0x3129532084362adf88357b0c4318143d1487914f64a971978b462633d8b44be64a0f021616825534e6d46e46ab33d231f73b2b85a222ab119e91ce5334ed63fbf118ee5622a05e3eb41322b4164eaf845b618ab64512bf60b9184a2f8454a9c695e588d52129556c7d94d8c1d7)
(pk 7 14 0xeb3ba95c5d78b1d8c96c6fd813053b378a8a3ae0debe0edc411522eb816c1e1d4e4a97219bc866ffd95eac2914f2f9ca2fc4c70132f7b128deea0771ae56a91d3293a4c7723657ab3c4ae54ab14ca7c5fde9b1128de145d50ff7ae21)))))))))
(br 160
(br 210
(br 188
(pk 3 7 0xeeb9ba432ffd375)
(br 181
(pk 5 10 0x578e87caee2530fac422af29508976902abc5)
(br 183
(pk 4 6 0x33397694d5f943f5731)
(br 187
(pk 5 11 0x20ba84747174a1e985cb8ef822f78945d3ddf6123db78a68bdcb2864de9da1dda57ab)
(pk 7 19 0x3d2b86e133ed42065c46d7d04d5c278b314448d57895393f8b909c193fac5dc272d2e58eb1d757a7d312e431d758b29b0c40ce2b8aadff22f5d3ebec16bc2c1b0fef2e6919235d2ad4291df49f502ed117a2b98745a85d38a7f4c579f6224098af7aae2c23dace4ef9698947c23abdef508669891d)))))
(br 188
(pk 5 9 0x2727489e1d7da61fb317ac68179bb772187dac4a7a19c5)
(br 106
(br 97
(pk 6 11 0x57a4e1104a2d4d958bd4ab1c5574c2474eab9a3425baa7e4499a61af395f425d55d1b734e1d2dd63d315ee4c6ed23)
(br 153
(pk 3 3 0x589d5fbab)
(br 183
(pk 4 7 0x1fb218f08e93953a9a47726211)
(br 87
(pk 6 10 0xb129c3aaec548c27a65ca2dda023f213536f32f88aeed531129def1d2e4ba85d94cb378dab)
(pk 7 13 0x65af1cce2655c8dac44c274586f90e26adaca7a82ed5a1e52474dbe5ff20af72cafdd5888ab469e108c8d5d6f8443e046ad62d6fdb7cf0dc848e98a1382a5718dc98e2465642c7397545b799418dcb595ffac84643be9cb2b15d316ed9bd5d383c33b46bcd37529aac74afef)))))
(pk 7 14 0x11f2f6b652187d4d83a02ee13e31728b58d31785372c78e2514b295cc446ac41babd36e86209f926e127b3a4a7d96724de2c26c869c191d3b84f9deb4a0b9ec6c55c5e6718aeefd6ac5261cde794fa3279111e26fa1ea1357fbd7))))
(br 196
(br 118
(pk 6 18 0x5b99d56d11c455b06f2869d0cadcc4cace25fdb0fae0f968327855b5ce294e67296556f9cab7a46b14f267e74305ddf5af9427314133aaded3)
(br 188
(pk 6 13 0x79628161379379dcf0e2896dcca19296b01c4b0477b76b1289dd43f539dc1a2529c51f1cf4e9dae67b7eeac2ee72bed78a0ed70562d0f9733dd5d3)
(br 174
(pk 7 15 0x3610efdeb8c2edadae66bae6034c41f2b51ab7628e8d77a8741ca39dae1a30ab66f46ae605eae6f57a37a84e2fd0552ea3428c11215c13a6ee78b7aadb1caddcdec09651c597f6f47b753d655da9c1f650dd5e3bceaddc86121d04f62b40c7bae6527acf753d8ef3d3)
(br 204
(pk 5 11 0x1fa76a7ca3e861909cca86bef909032ee057620f84c995dd3)
(br 175
(pk 6 17 0x76a198a0e295ced654ecae12252b40b29adddd3b4106a9f157657688964e2ba9c13a9cae12ca093f0598d7841f4d3b414be28955bb1751232469447e577731d7)
(pk 7 16 0x4be297323b75271ea3373b0ffd12809de5166f3112d79ee9edc15edd2e62537604745d7dbb283dc9d5e16cb3b53e2c11efa92705bb80bff9bd2fe56202eedce77b1af172b98c2be8587b7af13fb1c5a7730afa1895e3a57b74f09fa472670756c1d2bdfff27b22d875795bce739166115b106416918f77d1ad630b16c113e2d3))))))
(br 188
(br 118
(pk 7 16 0x7fdfb48c191294bf6835609787d62367f86d11881c276b9a4705f0e5a5301d7e0963eb9968d86597e1cbf01e0409f965fa0d5a462d1385bbbae44baea7ab01f9c17ebfe355a729b0b7cbf0c69d0ead052301de85fa1aac077f7704ecbda2d65225967ab9c5)
(br 120
(pk 6 12 0x1230587cf6ea821693b3f8aeb52377c55581abb45bd0647e791e82c2fb7c6ad895ff55cb04d574c7a0d43415f)
(br 210
(pk 6 17 0xadabe5d19bfe7fead7301cbeb72e605b9556973112a513dcec7d4e56e4629c1729ae52880ebf0787fe9dd5a2dfb12a975)
(br 145
(pk 5 12 0x7d77834156c5a00e3fe071986d1ab0657e0332655b0b55bb9e84715029753)
(br 195
(br 115
(pk 6 14 0xc56e94894ab4b82d23534112c1720865dc0e683adce67fd234b8956e1ffd9576265770947c077932c13f0a556e15329f01c4b73)
(pk 7 15 0x2ac4abb863f1e2810dd8a96ffa5e1a997c7eb7a710d6f9576a662aae9c4a03e895601d566780e0b315dd9e55f6b71101531c3e555a6e0380755dc96e52ab01dfcbf9d98a25094259dbfe91eb92e250584b2dad76b72f95a706e9b82cbf2fd31f))
(br 205
(pk 7 12 0x230d04a4878a3995b1cd0fa803d5895be918e63f2fa19b062ab6b89407ada098a52472f816ca5491bfcec5229db43111fd56bb6ba71f2acab0ccea86ab96133aa1aed577d6b95b07d5622bb7f2ae9c07d1)
(br 155
(pk 6 14 0x5ac08b6b10b7caa781c52fcb44aab027d8d0cc4bf7ed770255df4b9a1a46eb4c4362e54ba77a259cd765287a46ab2ff5c07)
(pk 7 14 0x3103a054d6f4ec51ff4ba9a4e9301ce6306818693dcc20edf45b28e67e02daca4bf41c5ea0ff0595276b7c74b8735b883bd2df7e9c7e6cc507f19bf65070a56ea78148f14fdd5bd14cc4adc0afc132c65fb59bf576c558ab6625a0393b059282fe76fdbfe62d6a080e9193b1cd2325d71f))))))))
(br 192
(br 174
(br 110
(pk 5 11 0x6887d73172e682e2971d514bd273dae6b971395e2afd87)
(br 230
(pk 5 10 0x12ea86dd09c0e97fd44efa8743e8dfd83a624687e73ae57)
(pk 7 15 0xcbc1372db68a5d69041d0cde54cbee6537b7498d4dd2247b41b9712b833f590b47f7be577fc3e20b887dff4e91a83be576892f03854e921e362b2f31a35fc240eb14b138a7ff02462192fddcde83e69c7b7768ac44469dbbb456257a80397ebd92f44233ca18c6344384403feca75fa1856ac4f097fd4510483504f68604f4d32fc41dd56e7ecf6ea54071fd7)))
(br 175
(pk 6 18 0x1d0990dc8d5bebafa0c2f16505c9c1ba4cd348d2eb16bba57e038fb4b9ff70ad234085b6c3ba469b8dd305a76138335f94e2e4e1852e5ff50bf39addfd43ec4b76be901c0b5f40725c5)
(br 185
(pk 7 16 0xb7beb9c97017425f9bdce972ad7d4d63aa04f73b74bbdb8962c5f816e746a5fa984ee972fdba7db589c138c243ae69715a7b49dbae9a601d6b93b5c56ceedc1a5f86ebb4b815aed2ccceedd2e7da386e8effc856bba62989d69e931)
(pk 6 13 0x15cf61ee1b2dd9a2d6973d994f697074bf4b89daf17a868abddb1435e28584ae7a9846c09d02074c21387f02bf24c8fc370cf382374e2849733d8bf4ea7d4698e8d329c1))))
(br 118
(br 166
(br 187
(pk 6 11 0x688fe3e4b1b97225c89ce1b83709fcd30bf5dedc9d9234edcfe69b3ed112c0b58d10de2cf34cc3bf96b72191baf)
(pk 7 14 0x1e4f6fb67dd4b75f4bf3fc27588dd78e7473fc2748c35ac3d83706add42feed0cf384e03eff8758c087f0cf3a05adba13afc44cf2fc6c62861386c5a8e0b51c876af61ed0c628b5f8bf1b8bf09c5a3181af04e6d9b3d904825a8fe6995e188ea849cf9234bf4350862cf1d638273da0f9476d8dbd))
(br 174
(br 120
(pk 5 10 0x1f7697e8f56e3889a77512a1cb1c4f4cf384316fb9c4be32c078d0f52d3a71125fc1)
(br 210
(pk 5 10 0x53f2cf6f81f5caffb44a1932865b6b94b14b6deb5c4adcca1929098b)
(pk 7 20 0x5888adb2dddc97df431ade5b28c5fb1b01c75b113a203145636b06f4ca65b2895b6b912d16373cbaae54bfab7430925f8701c7c294112e1c071fd623109d11baf04a590ed46c33c48970e9d13f8ef7ae61d0cbe9af05733889049eda2b501ce2beb75ae9c8b799508f60c7ccebe1e9bd062f2af365cf44f604bd87c1d433ddcb45b7aebf)))
(pk 6 11 0x1fc9dbbe55cc3213db88b8d15aeeb72fc276e8689186f94195cb2dbb77c9a29b9e5625fa0d5cddca157c6e1caf2e4328b5df6976cf8642745b5c6e135fd3)))
(br 174
(br 90
(br 181
(pk 6 12 0x278b588cb6cded1374075c9a237860fa72d118419b767a95329c32ae639bc470fdc94b4420c5bd4b639848797d47655cd889)
(br 91
(pk 7 14 0x53a1948191b5386f629c96bcf2432d5289ee9c07d114c3e84652d11263905cf097e622b890c6be2c15d4d4ec772ca82542bd34167b2da84b1c05b71a662ca038486212ca41d1c292b88857b91b294042310709657f1f)
(pk 7 14 0x2fa46657190dc4a019bee0d14ae1bdcb6cb768abc3bd5efeb91f8b0c2229bd6ec71219064612a1bc4914370ca715a82121fb7b90bf121f430497ef37257c6d37b0dabcf63d956306ff6fe2ba2cf12fd1a577b7edbb72ca3d95e1ff22408ab8497e8d68d3499ff5087548f31a126f7731)))
(br 106
(br 204
(pk 6 10 0x2d8754b74f62fde4071fe13f5122de2cdd1897e137275974e43308f6af75417107025d6e51613afe983efde5)
(br 177
(pk 7 18 0x3dba8de7b0907d72179ec7b9f09b05f62c7cc425946c12309ec6d952bb98244ee2047b98f98a1b3cf6570c4c20f9b14a350d9fb60f84e7b1241c67b9fb4dea72172eaec3a62d129090c5ff76ae67b4ac0ff684e0ebb6e67b20fe40fa51538a762cde7d04bd95ce138b6dbc52ba9fb429c3a1f1b5f5ce4be2f2150a35a245f54309af)
(br 157
(pk 6 16 0x12e7218457179b6cf184e2b480299b7948e227588dc2dc5e0bffc2b97b6fa78b07ea187ee609caf8b82107341c1adf416f5887cb95237a0b4453b4721f2b10f97358d7c5f5)
(br 120
(pk 3 6 0x1d62d5d0d8a31)
(br 110
(pk 5 5 0x374ae311edce7f57f7d1ba52e211efa522f11)
(br 187
(pk 6 14 0x18a6cde1f0c50bb745bc5bb462ff9622c6d5c373ed6e1875718a5b297e9da0956b1f06d5c62c5468af0ebc01efa43ed60c37188b6ea5bbdf9b9)
(pk 7 13 0x3aa346c5ec67da185760cbf4586e368255623e1d6dca47cf686c51ce4bd838baf0567c24ac418baf0aa5a93b52edcde87e41f1b0e98a475b94f918361c3bce863ae891a50c3f3da225cd1aea1f9d905d908c53ebfeed1d79d83bec5e5)))))))
(br 194
(br 74
(br 120
(pk 3 4 0xc4fe5461)
(br 112
(pk 7 16 0x31452a70c8c58a2fa1fa7f4778ad4c3e4be848f85b3621aec8ac52579fa8b0fd7b08e00b28a7d94cca2fda4562a2c9f3856a65be86192b848949594c6e2c8a35000bb7c63e26123b06c0f29f652d4a47c12b1461ed756f91c624996f2f07c4a0912e0d17b61288a644433dab980ce2c74fbc509fc653849b6beb2f4996cdf09ea1b09637be7)
(pk 7 15 0x183d173a2d978653a67b146231a2dcedbbebf9d43573b6e98653a54ca45eda77b9ce655f517b69d63117bea2dce19b99b18cde0f961ee8b4993e835b6254eb19be726ff52d916f611d228a5e61)))
(pk 6 13 0x10f6f86afebb8a887e22aee6c62985bee7097b0a5cf0f0990ea1b7c247cca7b6298afe914c276f3a2d422dd7dc85b13b46a5fc8d828baa92b84f3ed81bc52f0c5e1773bb1fcce3))
(br 142
(pk 0 0 0x0)
(br 154
(br 212
(pk 6 14 0x1ec6dff6f95c7b2b8547d5edfa70922b0607dc44a125742fce08232e2c19044bbb16fb8c1ab0612d1db36dfc821227)
(pk 7 14 0xdbd9c41509b494fa29071e4f7835f6746286e54fe8d775cf183213bfe5731bc869e4ad0ffa4483b18746efe93ac625a10221d79466a10bc8edf20e8b9081bf1c18ee3eac42542e72666f3b9b85c6fc320e28490d8309457131cf604eca2e72bc1aa760dcf9789f7157be9837fcaf3a3c849df7d429d65e19edc7720344cd7db76284a3a4e317c822f23f7212f0fc1eddb))
(pk 7 15 0x9c6e85c6162bb849e5bc8646e15c265f68a05dda13cbea60c32f65b2e613b44f78c4a292b864242dca4b6ea1962954b63eddb2e6252589c9f024d8aa9d876f98a307dac3d309538aea7099c8f8c18c46c558a531fedaf37caeed5bf503e256ec5637bb90dd79c53d95e9d73008f9c5a709532bf58b))))))
(br 166
(br 120
(br 177
(pk 6 13 0x2f00591188c2cbc7aee7f05e31eeb4059cdcef22fdd6bfe560178d235a597a17ed0cdf41fbb5d5e8c658eebf17e0b5098865629196823c0add87468febced0cd8c1)
(pk 7 13 0x2dd0c4a91f915c327f16e6225965b9fd390e5c15d4e4ad63e196e819bea5db888aff2a70dd62dd8d16fe43e0d4b83e223a0bf5bf6866bc3749d4e5ba4e1953b588a5e080b65ed6322dc2cc3d3cb4bf5))
(br 110
(br 187
(pk 6 13 0x4b314bb211e79da0efe8956e318baf14d5edd9c8dc4b2d25927161b8964e49901b840fa687e428adda27e4bae416b7530352ea63768f5)
(br 197
(pk 7 16 0x6ea4ee7810f0ad2167a973cbab754d2e7b43da3dbc9db4d0c3ae642f2f4bf504aa652b1750b4bc11b815ee22d47252949d63047f86976e997a0a5cb1738de980b1ba5faafce77902cf4bf6b2958a5e09bb1a1b296ea5c7482f6e12895d7eb712f4bf58b)
(pk 7 14 0x11e08c43f5e768c5730fc9d6276eea348bea3c9e6d49c8ae7593237458c573962445ab991c8b69fd6e0e1661c1fa315f5dc820dd5e8f267075f9ad678b48ef4b99e41a5f8f316568bf1ba399e3f50f56e9dcffcb0dc1a5f0c47eff8475fce32f3983662ea8b61c6f5fd7d8d3)))
(br 210
(br 181
(pk 6 12 0xdd870e95d6efe8e258dcabd2e03c58a15b8fe9bd81182ef27b13b53ca7e03952dddf449d9e98ca9425fbdc08b701e2d42d1a7)
(br 187
(pk 5 8 0x4704b6e57bcce5273cadcfcd81bf96e893a86dc0e5780edd9c893f93f2ad1)
(pk 7 14 0x1162b542fe81a1d2bd622b59415a7baf1d46bca4e223e3d24ce224d2347093b94fa0daf24f39095a47e5625ca767fc1ad2bbae7e4b119af06e8c72fedb96347365cd72eec70692721c939cfd1fb76766ff2056791e666bea5f68118d85f390d9fae75e547f58b2962c7472d12e4eb911c6c328d2bbb905c3a577fe5d7bdd3)))
(br 155
(pk 4 8 0x49c3fb5f6e9387fc89324a25781097e5eaa7)
(br 145
(pk 7 13 0xfc3f162e7a9021b5cc5d78c8ef2776ba86f9636ee26ec3c99f3302155cbbdf45f5dcbf0657d410ffcc99c1c05b0b0f8fdc62e590237afa6206bc94006040fba82b9e1f9332e98898797)
(br 185
(pk 7 14 0x60e2501cbf7f45bbfac1d4e976e893a6b97a2514ca42a896e643f1cd877c58bf0596e831735a4a538323f40b80b0e25fec089788e9dbfe315ccb9b7445afb8d2fd5ecb0949c8d89402d6dd094e158bcff5cd1c2501c7c0b6e97e97eb8395)
(pk 7 15 0x3292e478b0dc038fc644a13ea463f0cc99c1c5cc2c1923c092bb1a6534e5a0e25a716252229d8944749e9c53e0ea36e660f39a641025e8167b077a5f899a6111280e12d3f88c7815c881295cac446086647e038bf4b3f80e0b41810d00712e0e02ebe5d380397e1641c7204ffa951f)))))))
(br 185
(pk 6 13 0x96ee94573b72deec1a5f9dd730581d2edd0252c3fb9d7a4e53bfe4a21be1d2e49d5e29c3e12baee8b1b84d7f4c5f432767f54e9da4e0b03dbb74788fabc1f57aec3abfa6919ba6147)
(br 187
(pk 6 11 0xa2194b5c89794ef6e3f09dba03ae64e0f8274fa5fa6dd01cc1d2cef947ab915e5ef87337c5dbd792718e3e1457e0385c866bef70ea2cbb60e960278b5f7074baf57b747)
(br 177
(pk 7 16 0x17ec3c30ae2b59eee0ae0b9cffeec6e9d97d6e16e8e39bfe11b3c5fa7dee3a0d8a84e372fcb8aeca37623e2721bafd3702d6e5f1f1a213a59e87c7449761f2fa6f3e82425fbb51625e9d8ff38196537afd169f4beb73f61ebc0dc7c4b8f84e539fa1fe95ba1a0baee399fcbf47651bac493e881b97eab89f52b50b0f175edd8d)
(pk 5 12 0x16e5f388cfe9323f9ac5a8e157d86a18756e9de51f09))))))))))))))))))
(vacT 198)))))
(vacT 126)))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, true)] (rootF 4) :=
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
(up (br 184
(br 175
(br 182
(pk 7 12 0x48cbf4b8b42d18cacbe7246128b15d233d4ac53ce99ba4b156d6a7f05cb14c1d719f56b7532fd2e0c95e67529767f38d653aa86571bd741f11ce9752ab14ab67dad4173935d2f2cd7169e82d62e74ba793)
(br 210
(pk 7 15 0x5f15b7d1331aab7dc52296af9f14dd39191aa364efa465fc2f99de2f29ddba7201f4e0b05fb2ff46a1bab6243c7a53965f95a53db54120d53875ab572cf356cbf339ec9cb4ab545fc40943bcc1aafaba697)
(pk 7 17 0x5dab660dae2b7cc0b4b06b263f63819114ed48bb79b261630e19c197e7e0ce3d3095712e0cf9e0c12ead53566513da4e5729f6574eb9e6a48b96cc1ac46d394bb55d2f4c73c95c48ab5addaa5231d5fcf27561b6a848352b68bf34eedc1607)))
(br 95
(pk 7 14 0x11d356bb26573753965f0d04a4ad8a9bc32cf4bbb8d8c7751fabb9e985b24c9a84de2aef6e03bd852d52fd0cdbb99338ad5fd2c1b194b08c9536531c8e7f4d4d5695ae25c1aff6ba38ced2a5e197d4e5fcaf9)
(br 154
(pk 6 12 0x5baacae0f46ad706db95dbbfd0542505ad1a87ebcc5dabadeadec0caac249a87f6af700f2a350fd41f207d79e4cf356d56e93573d6c2dc6a1f4e2c66f2f)
(br 210
(pk 7 19 0x7779a5c04d244e4c55addd2d71a9fd7fc03cab26ad9b06f12ca194fb56d71a976a97fe41b0dead5bb97e977b0cd973d367b0f6dead87d2fd1bc9bcd7d764b3fd252e5f93b15a9714da9517defa81b9bd2d935584ab626a6f9df93d80794d3)
(br 182
(pk 7 13 0x2ac70adebc3d96eab435a65d2316f5e1454f043e9bd713b0684c24a7c85a125252b3f5e0dba4bfadb3e527ab143a63d66ab637ebd5e4c4b8353e95d7ca49a9567fa5cbef66b9bad5c99274bb4b2fc95)
(br 174
(pk 7 13 0x3ed9e60d8d9ac9b841a07456bcd4f0f5d2e52032ae8d60eb74b9b04a9a5f1daa6381195c32cd097fcb37bd9aebe9eb1cf66f0c85eb79ffee9d9514d34b8deaf29e59e92e98a552b743c9f9)
(pk 7 15 0x162385234d5ba2f8ae131fb2ebd3095ebb3e09ae974115b6e0d2dc9598e9621c1197e417701e17d3577b1aa535be0d351aaa625d360eade0d352a7bf216a9737bba763f0be98497dedaad65393)))))))
(br 175
(br 182
(br 102
(pk 6 14 0x29f4ad4ff03573a1e34ffd5697634e4fe5405a92b75658a2b3fd34be4c58bd3ff8863c3c32349dfd22a0b64c256feb21ab150cbdd7)
(br 90
(pk 7 17 0xb7b1638078acb95cbf0325f64c16ae6399e5d97ad497678221933a4e6cf4a96a0bb90a9c2b564dff7e863847de2545aba5e66458914b7ea667ab54bc8c12a195c3260e2a19a2f7e8cfc75c9fc32b17e1965ed7aa27e67e21289756d0aec4255599def2a11ec4558ecf55da895eb2c62d027bd028b095267b594f8c1)
(br 95
(pk 6 13 0x2d628946a5586a55afde6320c86631da5e95515b1bd064dcc86af515c5e66cf458f72622e5fe39e8a8f727392c46c47c9c1)
(br 100
(pk 6 15 0x8e978092e54feb50ac5d8395eadb3d2e93dd9ce970b4f5d3174c225b948907879d5e1152cf3395ba6246975257bb5ace4ada5d16cf33d59626756c1f6cf1af6ab697ab5ab0705c1)
(pk 7 15 0x20f4e3ae473bcd9a35b53fc1ab1d727f238f43311c8191b5a2433b23ce8139e99ece56225d4daa9c84ba734f4bf558a68173aade6b7cd478b17609b15d2717d2e01e198f5276958d73330327f576339c7d5ca2f39053e539a9cb232e812b97f162c44b333d45f5a266a6095)))))
(br 174
(br 98
(br 100
(pk 5 11 0x2b6b743976894bb4cf7d06ab138448808d4374bab6a762c1)
(pk 7 16 0x5391ac39ef68257e4b3d67069690bccf51a971a8f6a0e1265291597ce338946739ddaf794a1d33a6b668d3f98b12906894dc6a58522a6e0df42733e9c2253d9da5fbdfcf8a209b1212a5849ee194d79e6829645c6654b5848f3e76b4b09c1e1e09141c32ad96e2453650ca97f4371284f3a0f4baa19ecad97e7fd5d7))
(br 90
(pk 7 15 0x99a0a5b3daa61ca593749c54ea6578b16f0cb73fea86daaa45a80ed5e9c73f6e75ba2dff61c07f2796780ed587b38fd9b6a94c48ff8e0a74e251afe99e0bf4afc36ee7f74a9d94a6d13f60ccdb5424f213057e95896e9b76a88dd50077dc37f092192c496efeb9af3a5a282eeb4eb674bf603928a5aa77996e4eed57f0fb52d1a663a99ec6c4ab7ef)
(br 194
(pk 7 14 0x454d4e45c19f6b277d0dca6af9ca2cc1b9d8a8b9cfd23fb3545e72fd8ab55ea6e9c99d2af0cc39b8ba75e7410aded339e70c20dc953fd8eb53fa9a91ee2c7729e7c9f90ad39def64e9abd8312276d68ba5f15aa4edad0d06e5a2a6122d5acfea771530c84e0c09538bba7275b)
(br 196
(pk 5 10 0xdb068b0ad3857a77f5367849832bba457e7f32e424aef32c4269bd)
(br 192
(pk 5 9 0x410933a348d76a5625e2b4486d1717480e15d5f300ea61393)
(br 186
(pk 6 13 0x550ec50ebcf11836558e7ab1471921b156ad6b71ec580f4e0db18ca2cb7a79d92c52a76aba6fa8b7f055d5a2526743d330ea7533a54de80f93)
(pk 7 17 0x325257199095c90ad6a1ed271b1e2bb5b953fdc88822ae62c121c0e412eac42bb143576f25dbaabc1b3b2fb0465e8ae12962195c455e977b4cb73dabc73bca0950d4afb50390caed160ee77ad74e60eb13f8447aa5ac7ba71a533ff2678a0b5487a5d2d4c3603a5ebc9753b15ca0bd67)))))))
(br 194
(br 154
(pk 0 0 0x0)
(br 183
(pk 4 9 0x6516a76556d8c16d1f3)
(br 192
(pk 6 12 0x3c72693ba4af2c726f32f32e3ba6e558eb13b487065e5ff812577d01ab10aa43a6fce6b38178b3b82cfef2773fac5d2af48c3e1c9d310e23baebb9c5)
(br 84
(pk 6 11 0x15ee5491d2e0debbae38a48e9d82c26c423d896ab1527b6b4309af0d2f8dca5d6a7b63ac436b51db7db1f333d3)
(pk 7 14 0x4562c71b86baa9f141945c161267194a9fc3687ae82c26c419c1be6320b0980a9093ba79c178a67d635e28670722d391fddcbed8bde79631be94e4cd7763236faf317ce972fa5f55c360b2fa5f55c1783f38349b6941762d1434bf999e98caa776e280d15b0133ac4baa4e7a6c1d0cc569583807a195c97a67e0b09af)))))
(br 196
(pk 7 15 0x1e6fda05875d99c5b7389461c5bc573894f357cbc5233a4e3ceb627fc473e0d16c3bcd634c6745a9a9c50178333b0e4a2bc2ca55ffe2099d629196ea68d65e9194990864cf024aefa60ca4b65791ca6520d53bc807f8adf9f1449dd2e22d6b504ce4b371aa9bbffe625d7)
(br 158
(pk 5 9 0xa5ae0cdd856875ceaf3b8fd5f761b0dddb632e25ec4a705bae3a5837e9cbc07)
(br 186
(pk 7 17 0x3aac5e8b185de29bb199d97969621b008cfd676712c46d6ed68e3071b5bc9956d94cbd1d62160da7d7499374e3d6c1a52fe001c9eb5bd39370e95b4712b74d8bad314adc3ffcc8b4e27ff13dbb89ca0e69e9c4d82dcbcf75cd507e80533c63207edf5aeeac19837915afe07)
(pk 7 14 0x16e1284ad6810b1d236b7710c8fecd0c8b7ba379caf16cbe0c150b40b596f9a9715e257f0958ee407e78b12316e34bb340702d7383c992d371230b3bf38b7063c85b9c8ed6978b1ff468db8bbf880b45d9b8d2f93a6291ad97a46175b128a5e84bdce1546bf82c0ecaa69767)))))))
(br 76
(br 90
(br 154
(pk 4 8 0x242f3dd5b744a7ab1)
(br 174
(pk 7 21 0x60f4c57435894b2b54a9fcd8361b33decde7f61589b7ea66933077e12eba6fa354fe6d6acf179aa193ddb85d6908d31645500f126895e4ef112e74e89ed856bea2d333b9ec48d5370734253f86d93863be4ce22412ea83c55bcf7e4caa64543297379ee1e1564dba571752ef17b1fcd2eab16aa383e9bd2edd0c8543ebc4de99c5c97bebd)
(pk 6 16 0x25c97e74102c29f16ba5eda34d5cb70579736f15a8b4dee93d7b02454d9bde27b5a827267a8bf325940de18c9fd0fa2ae95aac5934b9a4530c9b49cdeb571)))
(br 70
(pk 6 13 0x39fca9294c57777bf9cce1634cce039fca928fecab197c5054f5d2bf794d4362bba49f4b87136939bcff3925ce2ee253fe3ab01978bd9395f44a83e4abbac51cab1757d7b93)
(br 80
(br 145
(pk 5 11 0x4bd6e8724c2c2acd36e93d774b83225cab356b8a6f339e8cf60e1f42f789bab74d3)
(br 95
(pk 5 9 0x55896980eca3d2d593ab01c9a8fe4be4713d36651fc4aefe4c99fe7a713717)
(pk 7 16 0x59dd6ea6d691d6c156aba8df9970af386b66c694d4cf4149c710fa6d62d106d04ded50c9526a3f436cb2e12fe5a35bc992ef419ddc5fb352fe6caf26348cfaa19326879350cf687f4b8561f968ce62f5608b94f9278a4d469cd366b5e5a26f2ab51bd63564a7726a250380aa0d1291d7469389c27a970a697c9d6d8af7895ceb5d157)))
(br 210
(br 177
(pk 6 14 0x64c25e1bf73149ab26538fca533b1676156f12f90df8a01eb73d7b0ae6f5bbdbcd6c252d44af6531a2d5ecde254cd15a722bc5f8855620b669e8cdab5bb29ef99d1)
(br 181
(pk 6 18 0x6f17eed3db220395cceada482f26a0788b7bcce93949a9578805bd956b477489ab44f76a09b1)
(br 183
(pk 4 7 0x7900f2f9e556d101caf6e1fb5535)
(br 173
(pk 6 14 0xade4fc89aa2c340fd1bab4912b4634c568895265caef1141d1589aa495c4d16779c953bc57777b13565493d807ee094d9eda2ef1a499767)
(pk 7 14 0x2a999e9ecf95b76bd160a0fa212d79b0d8f4a0ea7d1290d9ea2d93af12155ab265266891e8a47e935156f1284a6729f11e82f0261ee966e4cf63733896352fe6ac4d4cd135f324fab63bbd935656f32cb98aab748fa791b45ab6254bb886cf6938f6470cc7ae96399a2fc4ab572ad5b338de13e652e57d1b7)))))
(br 154
(pk 2 3 0x1e4f75b)
(br 174
(pk 7 13 0x218d8a8ae6f83d0f2d4078eeed1fddf0e8b85da5fe457af1fef6923da1eee27d3db44ba4bd95d6d2b57afc15532ff45ba52293db5ce516771206ead9b12f58c1cd17eed492b8cf091bbb4ba931733bd)
(pk 7 15 0xd1a61229cb8af8b8b4dd0b7511774bd85a0b37a46e9f2d74eb78aca0bfc50900f2fb76b62b80badbc4d9fee97b168add7a191c546de229978ff52e5a91ba7c9ec902c7b66c967116ebba06eb29411fc1f08d8f33974a2eb6b1a637)))))))
(br 78
(br 86
(pk 5 9 0x59c49738eb95b0d52f9317ec9ab899a72ae120b65d12b6f786af303935)
(br 154
(pk 6 20 0xf6f34695c6b40b636b7c9ec4a09505d7e95b9cae55d279a35ce57c7033e4f7e23db9de36a15de6f147b1be86c7b05952dec4ae5b16fe424f793064ce57d72e4adbce2de2a109d1)
(br 155
(pk 7 15 0x2ba5ca4160594817e77d04b5b3f8984a9725fcde618aef3bb752b6673f82c7166bccb9156b52ec9abdf4276e459495b57a63fcccdd05ae412e295c07aedd54cbe86ac9dace42479dbe5)
(br 84
(pk 6 12 0x48d2e7147631f99a9378ba5393550bba49a894c7c1897a4b9c8ba4fe3e422f7db516c6d8e7fa5cc553cd7b)
(br 95
(pk 6 17 0x127159e191244a19775fc5c5ad70aa55774d4e138f918a57a6b7066250e34efa159cbd816fb9fd8cf6d72b3304736e9c9935378ac114fa5a56364cff6ab1)
(br 90
(pk 6 13 0x2d72b125d6a5bb877e8485d239c2b55cb55ee0a6724c98b65d238b91b0da030cbed5adbdef6ae1902d6197dedaab7b95771)
(br 70
(pk 6 12 0x976364cf648ddd2e573b80f4112f8b931071cbe89505dd2e54bee4c33e439cdf4d2e2d77c57b5f98bef)
(br 40
(pk 7 11 0x1cec99ad957fe56cba7f95dcebf384ffae4bf20b5a55d226a299192738609b0c92a92f90b4e906f9d935f84a0b092bcab4d6ef61f28e0c60eb627c3f4ae55721ec9adc9fe4a047755f55eb61924ee95fdcf39e63571)
(br 145
(pk 7 15 0xb2b80f41092f857becbb261b2d4026f756395b1b60e8e62bccae03c678fc337d865cb180257c996ac9f484d30e372ee6766bcc321ab9d932fa5eedaa56c2d74c95f5ef24ba433e6528b9c571b7)
(br 185
(pk 7 14 0x4e4e10058d83b9d272e826b7d73eee3ba4c748d83a38333a51c57d73ce4beccca601195cf8b270dfced6c917d0d539dd49c5f6e4ef39ea930ab6fae7472a5f4e97f5c8b504ada2e2b66cff9a52ad583d339c16afefd4e47fcd0924612a64557e5b84dda1223272606b72eee719)
(pk 7 15 0x14aa71f891f6a9cbeb27371fe2857be91eb6672fbde1f91c9374b2657002c9ac48e2bfbf7e84c26dcf326a2566a4ee95891d932b80f15cbeb268e3f02dda7f95c8fe61fd38078afef04cff058ef83beb2697678635a9558c47154ad83a15b3dd279e4e092e4d52a97e2765fd6cce01ed6e4dce503ca57991e0c9)))))))))))
(br 154
(br 84
(pk 6 14 0x35fc4e10ef982fec4fef31abc9c439443f91e1d8b07f163af0ae36f1b97b6883fdcb4ac7f14e58c5e10c03ead6ef1b90ed33d5dce8935b5)
(br 90
(pk 7 21 0x29ede2c1b5893eee327bd8e7bdfd7219ab2c4fee95d871364716b4593f309984670b26f3f4ef0c95e8757509e63a0c888262c13e6ac0890e1d0c8f3d140dbaed5d428d6ec316225aa7bc475779ac6ddbb06b65f9ef60c94d516abcbf00f2ac4a36fe1967)
(br 174
(br 100
(pk 5 10 0x1059de257091fa2e45e3dc1395a35e4367ff1ad86af3)
(pk 7 18 0x1e46425229b833e257469a27acef30438d4fe688902b9553235b909112949af6bcc2b8912fbc7b04bbf921c651600f5db45aacfce2b86487e2f304e09dab70fd2d56f72f63065467257051af30d927772be3e436e95c90f74846144ce4697c2f3f215d4267b974d7ac42b955aba5bab14aeb656f44c1c2f6389be9625746b1c0a9e9b5892f820fe57c9efc5a25b))
(br 155
(pk 4 6 0x2bd6c1536feeeb909)
(br 186
(pk 6 11 0xabc4fe5f46427605358258a396e01f93202c1c324071c774cc014d5ce7f2ed6e0d6ea3952ec03d0f27e4e77b)
(pk 7 19 0x1dabf67816ce62b261a095350c392f4d59def29593821bb05ebde4763a1809a6ace4749ca52f95f0cfebfe03c25e701373b3a6af7f55d9519f27e46282d059c25ecf250716d7d3f894176e33aecf23c93564edcced55dcefc46778b26151e26efae964fc9ee08f71b5b1e21c362e98247ad86a0d57))))))
(br 155
(br 192
(br 174
(pk 7 14 0x175aeb505e2ad7a7c9895879fbae9d775752dc870ebbcc891fe5917770df9ce58c1bc562ed7c9837f8c5ce2573ab1446e424b9385d426c40eac5397f095d5f81b1d78d386cf31d8601e1279d8d32984bb92eee9ca984e4d274bcd)
(pk 7 18 0x3752ccef203fe3c9b9f1775ae972bac5272c597b1a176eb27721203cb10abcdca9d2e13d415f5c95e7764312bcbdf4c7f6957225efac9ab8944bb26afae3846d2e1267e714ae7a1b7))
(br 90
(pk 7 14 0x15ca77899ac9bf94bcd58ee53f909a5d595de6798a84be47eff0c5599c078fc3562a578629f34c58b78bfc9b352c49930b19ceaf795c36fed288a6696a6120bb70d8ef4b46716091bf786de7ccf2b76724ed580e5)
(br 174
(br 157
(pk 5 9 0x58bfcba5fb1887627f85e60e5375fc2def4528df3374b890f7bca5cd4b)
(pk 7 15 0x3beaa1849bcf550d933d889e615af1fe2f5a9ed390dce534c85c532af1298bd83bd0f54cafce339eb29772664cf41a7b12df4547b7fee4a12b877bc5c93bccb90e97222f5e2e26c860892e2b7aa4e789bca7f5a8975f8bf7121bda753f2099ef1299e18e14bea7bb70d90c36c7df2a5837956a4ba1d3f906e72be99c4e7b57d2fccf97263ba5cdbcd3cd))
(pk 7 16 0xc514e97bbe66e98a2bc1b8a57297f52a5c22b3bf886d3917eee2a4e574bd380f0b1f337a599d72538bd5761273801750bd5c269819cdbfb2697528d2ae486d2f9c52baedd4454c26dc33f971182d97ac46773bde3679a59bc036e93e5))))
(br 95
(br 90
(pk 7 17 0x14b56e4d5473fcccb9197aaca6cbfa5dc9407b552e12a9a5c32ef6e2dd9f4d76cbd2cb5c7861cdbc535bdcb552eee5a37bd7b3c9ec3e9b10d3a82d50bc3556f5b12bc865eeaee47b3696e23895e7ac1cda46e1)
(br 185
(br 99
(pk 5 11 0x86b73150fa5e67fbb92745de6547fc9948a0ec99fd2e4935)
(br 93
(pk 5 13 0x3d708b5dcfe713dba5978949a8496f7aef3315)
(br 105
(pk 7 14 0x89d4643322d81967d5b8ce5169600bb93b67bbc9c2fd8aa66e5de087f23a4e7fea9dd9e7a1ccfedf0c5c9fe72332867e4e802d6f51c58cf46f1935a80b3f55266fd6aa72273d50ce64ff17998b9714b3385dbaafd5b47695394d4a737a7262a18ad49fad586f71257709aa3ab696a6194e4feefe64e62f7d)
(pk 7 18 0x176a70644b6e970c5a66e5e6967a17bb9be99fe0026723904338e7b8a2fc94d92c23e54b8085a975b45f260deb73db94b639fe362b5ed272bde67a17b26253d8a44a03e3474e4d5b738bf3891d2dd24b4e3d867a9762158459ea737e4c6e1d58de96c76a9fe3d3631e7e4e49a53f956e2499c22ade797e39eba535))))
(br 145
(br 171
(pk 6 12 0x5caad2e5ca5a5c6f546f1b86e97a404f583bb9bcb44a0b78c48807ccc0c9e8dd599d254a2d778b9724b1d4171)
(pk 7 15 0x12904c981a56d8faafb1babb94b873b2617ead58964864f31cc66618179bc75159271bcf08f938215379fbb972cbd6aae5c86507ba4f46cdf0c6729494571b75126c68e961fb3d272a6f71a6127b523b073d77a66f6a968d512f4956970ab71b977a68e2ad5fa9aa01bb))
(pk 7 16 0x46b4a49c5d392ad35272af4cc5064cf4d15993a767c93758cfecbd627f92603c4d4081e3993574e0e2b493b73747fa9449ec5ba9ca6a7b0c8e58f987f49c9343ee48ee2197c3b164ca42f1930be9e0ecf30743c738d23c1))))
(br 90
(br 174
(br 185
(pk 6 13 0x64d4a4e639e99ac723ba572f63786a52a7931bd8e2f12b7150aa5c25938660e1563ad4e174a95ba1f5)
(pk 7 14 0x384e253098969c29ba726ae2a97ada8432673a7de522c4ce32c9894254c56185ae3ab848a656b8e7b4daa2b9e697c1d01065c2d504807b54f45e6cde0aa350f378962b1990aed564cf4da99378bd6abbb9049e66c552e6f5c866dc535ae38d8aae52e6f0aa59bd337a1b70c37b))
(br 173
(pk 6 19 0x975a813727a975bb3de6176824b72c9bcd0dd2b767daa5b541a56b4d6f8e0b7b15d010bd5e91bcbb9c4d905dc4b2579addaa9777172878dabb8bdbc8b9577994da9565)
(pk 7 15 0x64ce91fb2fa63850f4bc118e0b1b23d37b05f2986b97ac58ea7c692fcdb4a7a32fb73d02ab5ad9bcf46e9865ed5fcc25fc86597ac4fcceea4b92fe41fab72ed509364babdb97224f5b33d36abcb5b7618b7f25757fbc5292f6ecf1978aa5e195d4cf425edab06482e5d37696b586f60b43f8296f795ede48cebf25)))
(br 185
(br 105
(br 181
(pk 6 14 0x8173a6aad865ef1a456c9451760ed78a04d4c1435f95b5391d7217a08671a5c1ccb27171991357f9727f8bc2b56b3949c8e875635af788816b937a1af86648dec9ae403d053969527433f)
(br 179
(pk 5 9 0x86d507e6d72d2eea4ec9853ae7278ab75d94d589aa7286d513512aad93bb47)
(br 93
(pk 5 8 0x32655a83d760079fbfc05cb9bc029981ca2ffbea66bb47)
(br 183
(pk 4 7 0xd54349c4a6f3fef364ead3b)
(br 199
(pk 5 9 0xcddd49c93cb24e92f7bcda5a6248bca5ef01e6743)
(pk 7 17 0x34a9693a5cdf6e5597d4e52d562f4fb4c27d498d2c98de7a728e19c254e5ba2fa6ad97dda7f8473d38d598b5b26a6fb7a70b326f0969e2fbca48b9bc979984d2f5429dd49c4fd96529ba93e4c938da9def6a9bedc6ee95277be9897c5535c8951d572413b26a49d38bf74a5336ab4a29c4aef7d4ccb5cf4e51c079e63326f157331cdad2723e7c3))))))
(br 162
(pk 6 15 0x14f0527750d5600c3cba3a46a0948dd2bad2826d07558bde91cd69485efe74afa7b8387ed6e383fcde7)
(br 182
(pk 7 16 0x60cd6dba5c31d727ad548f06e91a98bce6cdd375d2a583a844bc0583a2ecfed56c52979601f0ce426139a03d764ba59ebcd9b6e2582d72e9ad8edc52fb56dc472617235c509306d6895ce97364bb9c7e52bb4243f8d92e5cce2d6f263a5ec6d2f6ef7d308e971bb749dae19ce09434be4c6d5bab)
(br 174
(pk 7 16 0x79a09e67fcb3798e47b9076bf77d141f9f14a4e7123fc31489424f71b9ac725cbab916c8ec5826c7f3297f17749dca71b7f74a0e682f798d9e72e66989ce5535267b36190ee47f8cc93eafc75ee839a272621edebeb1cff017aeb8a09b1fe3fd8e3680b07ca4774a9e4cce006e44bc9a9a91bdd2711b5f59a4145afc48246e1bd)
(br 100
(pk 7 11 0x290687e93b9e988e2385ba4b77f24697a6fef986e94c046e06bce5add9c749d291f9d327d3d8759e70a396ea1ea74a9c170707375ad6a6bc66baf43379e697ea3be366b5a97b708ef693a9dd2919ddd36a2047ea5e3a75b)
(pk 7 15 0x37adee4f52de697c5091bccec75c8c87485f6a679ea39bf142698817773bde73bbae47bef3380f435bb1c4797298956e5267838a23b1c22ca5f70731c7fa3e83bfa3fb2a5f9c6b5bf6dd8e134119f318a1553eb1d2e3076eba6fae700faf5c8977e5160eb7cd6eb1e99ce2fad9b))))))
(br 145
(br 174
(br 80
(pk 6 16 0x7483576b7378c8945d33726c71276bde8b128d537a1b16b6251b7bd83095f9e98a678bb277222b49cc619b974a5b889452c5c2512fcd3d1e893782f749bd72cdc9d3)
(br 70
(pk 6 14 0x5ec1c326d9e866f5bb54dcc86a962497c60d6e45c9bd2e963fdea94ce49d8e571b5ca5f9c1be4e2e3a48e2201e820c84afc4bf3b0716f7b2f71)
(pk 7 14 0x64c1962bfc7f94f9d23537a5dcec18357485e37a5f9d8339c9f7bf73248b1bd1fec55c864252e1b2bafca52e45376a499deae617c9c5c79a5f9d936a849d30443d8bd32f343a4f409eaa0ef32195d98b4c446a849b635f91af32b89f3fde65d3ef315e6b78be771)))
(br 183
(pk 6 14 0x3a6faeef3495749dce05aa3a769d6c4a93817ef57865f6a86449c86d56b51d2e6f9225b7)
(br 177
(br 87
(pk 5 13 0x719d8079b1bd72938053963a66b5c52b848b9150ce284f5)
(br 199
(pk 5 13 0x362a8b64dda3a62b5f86dffad8bf56d4a639bfdf8a01e8606eadbdf8a19f3)
(pk 7 16 0x79a0ba94a00ad5e8e009537889d46a2db278a3075bf48f5bddca65839ea381ca2c783c3247c536671d1043a456bf06e8124f97abc93f3fbc79df5934b73a95d7167660e361dc6c549597b07c5314af5b4749cce03c2473a056e866f4380787bf15288dd7a09052f261231f150d9320f363a15e8ad1ca5c533bde67f59dc9)))
(pk 7 15 0x5762953856a8e6700425e183ad51dd252d783407a491a57e7092f92972e9204e996d69bd2f24ee3685db0a5fcc0b3bb840b3f150a8bfa8250da5e48742dd2b90098a5f6b57225770a9ebb8b5c52fb547bc2dd2ef010b6b71592eeee19d904233544ad6ae5dc751c3647136e7f48192adbcca516cf3e719))))
(br 179
(pk 7 14 0x1ed58a4e962a5c32ffb389321a709396ec30902f4d5ba973f5f865e9aa5c8b08d7ea511eb66eb348e05f621123f99f308f40f65e631523a73e664c097270940f926729a5dba47ad88fe653c1c29f6e284d5e4c76b5a8b32f12f674d5fd6ea5c3f4e4e17488e23a15ba55eb62919964dd2dd60e48d1fcc5312c50a27084cb98dab13566b198aada564b7d)
(br 182
(pk 6 17 0x1836309ad0b1bcedc24ab7bd16ae326c1c588ecdb755cb88ec1e4604bab7938b4e4267f8721ca5097bcce307c52bc6917cf4cb164d8d272b80f)
(br 173
(pk 6 13 0x127bcaf4c26a1bafdefa7ee2ff5a66b9d56e92ddba1be4c2bf7a6531dad84d7bb38575897ecf7bc2aaacdd69434434d5bb3e949dfe62afdeada84a4cef38d)
(br 174
(pk 6 13 0x33935b7290e95d2e04d2ec5ed33ab6538954a93d33bb354ccfef25c098e99c13934392efb53c31c4a515e2078ce88ca6340cdf5bf4ca195253c3f3)
(pk 7 16 0x33845d26ece45715be817932c4544cb147219021baba9ca79d81bc08957deee7459dc91cecfcd0760eb164dce4e4a7fa466f6a9c944efb5ce813fc51356717e8d48c2ff260b73a37b4cde91fa2c7174ab99eb6f7d32925c570cac4dfb97b0725c33cfe64dc4aa1f784c2426a0b73b3a995d2e53ba49ab8962e764d2fe75bb7))))))))))))))))
(vacT 92)))))))))
(vacT 126)))
(vacT 131))))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

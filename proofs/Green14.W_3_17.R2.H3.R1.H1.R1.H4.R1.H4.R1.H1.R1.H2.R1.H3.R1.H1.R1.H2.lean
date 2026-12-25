import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2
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

private def cellTable : Nat := 0x1000c280022400120ddb746f1b9800239b86de000ae6d9b58005ac000aa001c06c9b18007e40039cd7b5d000ee35ad6400188d5b55000da352d41b069cd9b4c6d1a58003fc0026e000870002f800854000a4cfb3d000fa33ace1a066cd0b35000d5332cc400244cbb2c68995346ca1a464e0015f000c48005d19063cc8b1d000ce8003298c62cc6b15000b08002f40014a001b26198530ec218860e0017d000ab302c01825fcc4afc6497d8003240017cbdaf500097800299785dcbcaed000a62eaba4000b20004f000fe2e2b81725be000b45b96d8006096c5ae001b05a9698007b4000d0b3acd000508001d16458e001c8589612cab016857e000c3000682baae15e56cb9ab5000b68003195855e000d2559558001f40032ca9aa5000288001bc0007e001e25394d8007994c52e0000900114292a414a51e000230010528aa2400018a1a845194129ea01504fe00191000e127a9e13e4ee000a24e9392a29c4002c49ba6c551352b29a17c4ce0018f000c92629840027c97a5d000cf8002a12c4ae001d7000d72529440006a001df0010024a9240038c91a45000148000cc003e6002250010723a8e11e46c8fa34481192428c12645c93a2c4a9158002c91444c96a25000a98006fc0012887a1d0003021a864002f085a1444109222844002de000f24190580066c0009600047000f0202801023fc819fd000381fa7e4001b87d9f50006d1f27c1043de00145000981ea7a0f63cc839e50007280061c002ec779dc3c0ed80059c0028c759d5000ac1d2740ec39e000cd000de800754003a600038388e11c6700e437e000770003c1ba6e0de36c729b5000ad80025c003986b9ac360d51b26a4001e2000f4348d11a6680e633c7899c4c8cd80062c00342001b8328c9196644001706398d000588001140039600040308c1800064004205f97c300bd1865e0c42ee0009c2e8b98005c8b82de0014a2d8b58005940011600049000ed8007a8b02be000662b8ad162564002e0559542c8a9166540b429c6294d0006c8002b40034851944290a180026c002d2000842789d13e4e4001d44d9342809914a4c4002f60018c258958002e89424e000e7000a41224809223e000f90003f8003388c22e0017e228898006008821c4690d000218002088420e001d820881800200801fe001a81f87d80068c003583d8f41f079800350781dc428ec2387512e3a40007a0020d000f80e238400038378dc1c86d8007a06c1ae0009e1a8698002306819e0011e198658004706418e000ab000e88001306017e001a61785d0c22e4001dc2d8b5001028001a85815e001b7000310aa2a05614e001c4148518001c85013e000c01384d8004e04c12c2c89418849800454001ec2388d0003280015c000420021c108418000bc000281f87c1003d8008840042c1d8740f03980080c003dc1b86d0001b800818340cc1a8640e0310861840004e000160b82d8006e82c0ae001ff0002d0521402a09e000050010404a12400430118440982105e1004407e0006c0781d8004381c06e001990002e8001ec000000b82d0001202a0a4003c809824060118002481003c0c81c0680d08a064002660010a0280980050c0016c0380c020050160204800c3980433001

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(brp 174
(vacF 174)
(brp 202
(vacF 202)
(brp 76
(up (br 90
(br 98
(br 86
(pk 3 6 0x539d0be93ba67)
(br 156
(pk 3 6 0xdafd019d1283)
(br 78
(pk 3 7 0xf5f717b298b699)
(br 176
(pk 6 14 0x4a820e0eb9741e5364f6b75e355fa441ebe7b3de706dcfc4535dd6f4f9a8a636bf59ced56d1c4e3ceeb16c15f97)
(pk 7 17 0x1783e7484b6d04ffcba2d35de4cd50a547d2fb8bd6dd6672a8a69cda4c9b79ed96906247111220fce9faa6252ebe3e557dc4fd2670532ee565fe4b49e41754ce276d2fb79a27cb4acce29fee70baa7fc7b51ad97416b7ce48acc1d3e1b27c3cba3daee5de7aaf42d8976cf94cb87b2ea5c9322459d)))))
(br 84
(pk 7 16 0x5b430cbff2d9eeaa63ce557f95435fda670cd3266323e54242aca13d20ab36a34b85424cf4db33a700d0d88f396dce5379323fc0fdab846c9e4cd81ed328940d9aedbce79b60b4f663acc2f9cfd7336c8fb7e73d472bc7d336976973dc0e3c79534e3c9a82297ad33cb)
(br 88
(pk 7 15 0x53ca794f57ceaf8516e60d42e69dd963fe4353c5585cf9c29419766acc59a57a5e570b6496160c160686cf4e9318bbce22cb28bc8eea9e6ad31cb815249dd8f53c58153ac8ff8f65d416b05a09ec54fe972a8af499d4fe72a944e4f74b8ba6a35992bfe49e707e6acf2673658c92499d4f66c648d5f3955c7de79a7)
(br 100
(pk 6 15 0x1ac7b20e338ade3ec42a4f6d358c8a4f42a4f53cd686db9e03eeccc7612a7b2eba549ad3f3815161d31ec9a215e3e7f56a5cba9d4b6a9e6b9d)
(br 105
(br 72
(br 93
(pk 5 8 0xcdfb9d157f603de420f8cf2531ce7d341bf61)
(pk 7 18 0x4e8aa9e673d67b9854a60acf0594d4f3dcf4cdb1982fb2b44553cca7756f114cfa7d9b0892fc040c256c32f522bf0553019e5ccab3c24828ad799657315eeea74c9292ef3e580d9e194a22d7f912ab675ce442bcb5b410195e72b4e65d9232ffdce3216b7ad844033d299d05f387c16720aadbbc2c1b987e8ac2530383e5253cf4b5d))
(br 86
(br 91
(pk 5 11 0x299f66a0eff3bb1e7b091a992714649adf94e583)
(pk 7 14 0x3fc5e3fd05498858792577aaf3fa5cd73a0d64dbfdd2a38f091369714dfa14d49febbd22ffa3dcb4c25e85a6adc59d0173a64e2a3bd20245674ccbba5fe636c7b4b88ead9c57ff1e327a476579c1b98f47f8298db38df866bab66fec067b99dac3105b671350bbf08908f242fe0227f072e39358d642e97f9ee35bf98b8a985e62a8e6accb))
(br 74
(pk 6 13 0x5f83e161525c2edbfdd266f39d7fe74e780cff6799e9e5b4b85a44a9d91962acf689e85fa9bf2b79a80cf476ba29e3baa625bd319fc8e8a95bcf2bcce8f2a3f8f51e49aa2b2d9)
(br 92
(pk 7 16 0x3344435d51d7fc265b3c95f3f3f5c6ba26abfe9fc78592ec0d91916bc8ee894b49e5ff8584e2225d81925c4bacce82d6c360613aa78974d5e465961d589d07e979587572fd042d243fce51696bb888572747b4b3ca8d7ff2857cf73e7)
(br 114
(pk 5 9 0x579742412beb974d45d192bebfeb9ab3c9af383fcd)
(br 162
(br 190
(pk 6 15 0x19522a8e6a414c6639abba01b25c7cfe6ace4bc65053f859c978b49285e6a0f34245477414c9fef8abfe6994d6d9abf599c9fc6a72e93ba0cc4ec6571f4b99c9212d6f7)
(pk 7 16 0xc93f2792ef381147568e716d8f26b7e1e6bd4c1b3f859fae7f79174fe17ce229faec9c9785d6dbeb9a9e4797fba41424c92ead2ee3e64829ff1d1fbaa55e3e9701992e92494cce220c9688325771316d12bb21198ccf9a049e52ed6626af7019fdc7d66006cd3354c675ed6ca53dcff7e1dd47419fdb4c98825331f59acfbf533b))
(br 87
(pk 6 14 0x299196d5d23c66120fb09ed7f66090480bfd31f14f7ff4a53f9cce3dc1dcbb65b73c34d920d9eca01ce85b3da6535de9)
(br 67
(pk 7 13 0x58a83849dd2bd2ecd591eef29311647ce850263c14cfe8ba2561078aa8f9c6b3fca3ef052aeb8a774c9afa5289ee5505cdb61283cbb9e0d705462aa7bfcf71ef6c795b61cd0597)
(br 97
(pk 6 14 0x1c7e12497ab128599a958f748302b31829e5fee933e6866bfe3dd2cfbfe022a40c05f140af700cab9e8c0351ba4f72b847b849922a95e120c1f7f992e92533db)
(br 176
(pk 4 8 0x5e3fcec7173d78ec0ae2a6825dcd)
(pk 7 15 0xa4527bfd73573a2a25d978ec95c7f2144bb3561b26364b4a9e59a8ddd8f05e120fa094dfa3b649fe6bd23bc38e2afae490ab25fe47b9c5d74bfcc4ec26d833dc9d29e29995d98ca78fe46a62e2a7991614e3d5e799d0a1204bfd4f2759015df5458ff2a7bfdc4c90908db2444d894ab9c333a16ba4ee541054f28f06e264d76cca0ab67b15a309e90a5967cd)))))))))))
(br 99
(pk 6 20 0x5183cf6eb2fc3ecbff073f87fdd2bf33679753aa54f05e7b811cae7f90ad956b5f432fd6d9a9d3bb2c13f027f3568f5f96ffcf49642eeb9d4f39caf3)
(br 78
(pk 6 14 0x9735f048ad7ab41d9cb3dccbe3dc4140ac83fb2b9818bc6db4d79b497ad033d821abda8f735ff56812ab981e97af426658cb2a18b)
(br 86
(pk 6 14 0xd5c7ce2ba56c767aca2de6282426ac83b35cd4b9cd08d6e70658cb99ff209c547993562d7d944bb392f2f1fa3e18503)
(br 101
(br 46
(pk 7 18 0x7a64f2a79d31e32a286f3c54062aa61936d9ebe8697dae65995e598af3bc90951cd590a199192f992135977a6722171595c77b5cc6b699cc78651b7321657335734e7479cb2b9932b9ca5d7f69adcc0cb610194c554f5f2de4741f6e1807488dacc579c0e58b)
(br 94
(pk 5 13 0x5b07818b307b28be73253154eb893acf5f0a4973)
(br 70
(pk 6 13 0x61e7b612657ccf095d012756c859e35715b43e73249965321b3c6ae7320218ce76ac6291bf004ce9cc72f686a54a62982e759e971fd0cb0a2fd8e8a1766aca6365ff7f1df3)
(pk 7 15 0x69838b129df6c1e9d154b12c5857309d1b48a3a22746d22bfeba65b66515c176f3561152fed0379aca976bfed310bf8ef9f380e04857cb7a3c632c28581aa8632da8c5548f961553030f19b2ca4573dce4b0531b6036d34ecd759))))
(br 97
(pk 7 16 0x5fbbc1c0e7d6d91ee2befd6d996cf345ff92dde5faee64e79925b2a1b3c1ed81cf766df61e719a02c88aa78cd95466b2df6cb7d6cf19961adfe97cf3a327a795f0ed1e5f6b6596ffc173a479e54f48cd4a85)
(br 106
(pk 7 14 0x3d09fb79ec79ab643b076799473bf3e97f9e3fef26ac6574bb64c4d41acc46efde60816531ab35e86583b18a47347fdb5e452b792e3d4f167b3a25d8ec3f0cd66eb23eb62287fedecfaf479d26a427953c762c38a3cc6bd9730d42efde658c4d476ffdcc395)
(pk 7 13 0x1fe3b657758c40f56bd91aad90a18064d87bae6867d0767bb36aaf9ac0cefeaaf9ac9599614e5e7bff17ff340c019939a7f811c51db53dc9f38a7b80d3eff7f654f9d2db3d2cf25fa78bfea799cd024b5b38a86bef72f81b0b5e7))))))))))))
(br 80
(br 98
(br 70
(pk 7 15 0x3ab89e82c92970500769aafcf664f41a622dd674826488ec2353d0ac145ec912449f44f4146d85d43924964f417880d3d058eba89f0b41750f2e12e56d6b43a98b8a6c169e0ba12c22f714926d1d057557b6a88930985adbd174829eb8b7)
(br 166
(pk 6 14 0x16e5ccba51938ab6340b6cc3184b88d5fb6b3897557eb68d8e8cfc4ae221d0c6da357d840a2b9791812995fb31a4765056da1c5a8eb8ba482e27b56e10a498385dfb5)
(pk 7 14 0xf58755adaeaffc82162d7117949a89f7557b889f41750e36417feaf971ed7c3d57872f978d7dc14ce315f9aa5cae9e1235b2b475d4cb8bee0a5fb0b3d693114cfd5a166471f06d2ec3a9ba78630c8db114bbee9d6464b86cb6eb5997c74694f011d57e560ace6d291049ecba06318a3bf2ebab50eacfeaa48ceb60bd8aa81df9662d970ded9d)))
(br 100
(pk 7 17 0xe2fe26924ad2b01625ef01518cc682c39773dadb224f6225b77a75367f2b54f339c548a3e46326891c68cb35c4289a56cc568492934504f49ad8d8fc234449ee38d66bf1595688235fe5c62677fe93d7e0a3ba5f6897673d48c56074103a8f09f8a8248dc7134d37f3d896f87b9f93693dc63ecc3fd9b6bfcc2cd096cff471cfd2ec36c6b7)
(br 94
(br 109
(pk 7 16 0x124d120809091c238d1e94772081926cd745f0a8706ae3d3bde0216423697673447533af85a5c7559a5d7cce1cf6474d80626341a2c9247df2fd990a5e463998b39a37e01bfc9b38a673db9afb5)
(pk 7 13 0x34c2620b058dafe74cbd08fbaacc0d8e95be1890c8cd57dc50ef7a8b8f3173864e8c5cc8ff5cd1eaf8139affbc980c3b179315313dc7571861491924490a238a9acb892cfcd4e3f3099d53ad59ccca1a139a5c2c553a044f91f2b3ef1a65c4c734778364f98167))
(br 97
(br 109
(pk 6 14 0x7e29a83ca2ca0adf69e99c920b1f6488e7aea920af26d24a3cf47ad59a6d5f3448e670ead)
(br 99
(pk 6 16 0xb35f073a99052c948cd585969514cf8553fc56c07862a67352c07356425fcb133fb7033f64a4f0255775b65accded7dd3d0d)
(br 88
(pk 1 1 0x43)
(br 92
(pk 2 3 0x144735)
(br 74
(pk 5 10 0xde0db210a9f8a73455fcb3bc4e7c96262aef3935df35671c31b09b4d6e399eb0a8f)
(br 82
(pk 4 10 0x396e64e399354c6c39bb51e52ad)
(br 62
(pk 6 13 0x6684ebdb8b7b7beb69d1e5decd43099f0dc86bc1bf8a72cd969181386dd2cc83180ff15c4e4d607e0bf9c4e4ff230aad258cd86dd94f24713a26640de431b5)
(br 101
(pk 5 14 0x136f0d7c0252fee9015fc4ac91ba35a3187cb3485fae68c3659677b2db199188e4955)
(pk 7 20 0x9f2d8ea9d127128d7ce5063a7cb0930d5d60ec88a54dc3e6bc06e45faa3c3327f14bf19a10f907c7447cd96f24b54707d3e82d3026d386be49294f8abc9935a084da69f41adf501f4fc30341290e11dbf269649511c5fc3f95294b649616864b260fbc995b878866b266d0649c237439185)))))))))
(br 99
(br 91
(pk 6 15 0x155eea7c9d962f749a4f2138fba2132f7486fd672eb40949d19adf667b3f95130f6544cff7e1989bff4b5bcf6c5937dafba49)
(br 77
(pk 7 18 0x24f321c411525409a6eca94316da71323eefd6c98b4cb0a2b0d6227a4915724fbe39dd174908772f98e28f742cfe15d1d27886e71e65b4dede328434da4256731586f7f1c0b310d3e6b4bf293771e39e925b588e1)
(br 175
(pk 6 11 0x556b118f03b27133ff825d4216b373a5325273093785db11be73293d321c2c6e9d248db32f8f69f71cdf6854ddc7e67a2bbf)
(pk 7 15 0x1c7be9d38ee956853d03e18490d5a0f1b611d77c21b9df749aeb4f46c98e2164c1107c5e971eff33dbf166bf135d2545e0e0f6588924355b2d1cedc7e6492cdb52d925876359d4cda3bcd1c364dfcad71f089623bf9484d90e0756966cada58b3d15a1))))
(br 109
(br 181
(pk 6 12 0x312881053dd7dccf42651310583afbaa4a3c36b2ba8ab9bc80e3c93db40afcef809485b76aad)
(pk 7 16 0x1044e584fff13182cb2d8b0ecaad0284d2588c78275e8f4bbe0b49aa4c7c9e06737a275041486592c9afed19a436dde0b313560ae64d5a3573622ca7a0a071e13eaf4173795682a5936221dd403948290ce83eb7bff155f13b2c1d7dcdd5e41a5f0573918f5fae95f23b70e391dea4f48c149692071eadb3))
(br 95
(pk 7 20 0x4dfca2b7a470dc438bfa977909257ec850d1b6a857bc5f13714f92481291eca44a68993510954f24761ddf0121bf5488f66dc9a93c2f028b0900afcc95e0ebe1a3a91d6cc808ec6e587c99114cded0b3594950285b72a8ec9f05578f9646c98dd10a6e65e823b2ed35949e9ddf75e43d12a4f0d34405b86a4c54ddb5e7084b86625255cc8565ad)
(br 93
(br 101
(pk 6 14 0x7307dde9d1c55f25c3eb7dd2fa49e873269d5d154b8f320ed9a08afcb32623f83e2abe74bb48fbb87010b1949bf3686808ae104f9992490d54937ec277)
(pk 7 14 0xe6ca219fdcc983ebbba88af22177af9f23b38a26cf235940d90ab9ffe0086b9cb09bf609d59f3fd9031167419cfa08dd011365767b832c4b529e594cdb9b727c38ee7eb3e6f2c389f3d9369a8dde3d9ba0fa194adc397937321efdf9cc350c2bfd44acdbe66db81e1))
(br 91
(br 101
(pk 5 17 0x34240d044f91da46c9b9fcca4d91f0f2dd7b47f25b91dd9a27cc7af26dc20dad7dd)
(pk 7 19 0x1a7f3e4493d9fcf9659d1db2060db09304c240de426f1ef81cd5bff1354706bae75c5063e1260e6b1886b242ff038a64b0e8d6549e18d549ae3b279391928d89fd04a8e9f0f9a3c82a4d3e4649f28223bcb8e347766bf1fd0cb066bc948c4ae666e11dc684a3e84afe5b2b7))
(br 101
(br 175
(pk 5 15 0x9057349e7b1d134cafc1b663d0f6182d99991b2b6966bf49399257efba77)
(br 83
(pk 4 8 0x17de8bfba5f74c807cbe623bee994249)
(br 196
(pk 6 10 0x28a8b6345d21097f260d6d0b2506870ab6ad83acd7f7c7f16c69d527b9d9b71259)
(br 153
(pk 5 11 0xae6f4555a0ea15b499e9bbf80fc724b113455b1e21856d12e682e4f0d)
(br 70
(pk 7 12 0x36990d732fccd508eaa65092cb63665b5225fad9743ce93a0fb996c1f3db3125f94ce490990c42c2ceb284d684532be1654525521579756dd4c86242af332c2d6efc98be3bf5216d06b6b9d9b7)
(pk 7 12 0x73132d3991426b61612eacb5a5f0d295b2164e2aa1a124973078f1931090b1cd95b848a877583c2bdfb0f55332c2c5b7ee58599550e840e0f35ba4f951af8d6336ba262a4e6071d9ae462385a1f5b3399f1554a20e39b729ab57ce2c925486e4c6ecb29859924a1bf))))))
(pk 7 19 0x2fae6b717f2d9fe9635dfb23b259f24a4e39e5e9c4517936b2135b4e67c93da18389ae2ff7e05a75c5fca2268f31d24b69cdb4ad987f6d263d0b0e068f0adfc20bac93436b3b10485b4c944f226842fed67613493b8d6962ac44b1d8624c1f75037912455939b743e95685)))))))))))
(br 88
(br 98
(pk 7 15 0xef128d2907d6f56ba9559f8baeb754f8481a253f2ebf0dce8aa292f2fd6d2f3aebce171399c9214b7f1067310a49642ebe970f6112985d5b0912ba8673affea9c74e9929978d17e7b4e673125c6f3e79c7c15542e970b4a74ce7e18c69c45fb8d5338298ba993fe2ded5f8eddb7)
(br 84
(pk 7 16 0xa780c92e74c6976238543212e3b4e9e34a77c2a6a774a7d623dc49275738d6527b65e71327f9fc07d29f09b7c5cdc08808b4ca634be19ce641fefca63608c30bf29d54e64bf3faee6b5f032a6a2e25d7e1b86120d0b9340d94c924f527210a3549efcc97e6409b94de468848a9386bba5f2ce3854d6622e164906bba120d4111a5f4f67)
(br 74
(br 97
(pk 5 12 0x13dca4c99c52fe6a2a9a9ff8d3c921224e503)
(br 124
(pk 5 9 0xe3e1fd8575cccbd2633fb8e161e55f2c92642efd92e9)
(br 99
(pk 6 12 0x2fb98684ab41e0447a877e1705c9286e61f611ee0d0883e51b6e94e0b2724b9a1a5a12f9254f430532160b125909434e1bde7356a632481)
(br 156
(pk 4 9 0xfe872dc753c2cf6491be1)
(br 166
(pk 4 10 0x7f9208d110a967b9915c2c556f25b08d)
(pk 7 19 0x7afe9d437327484d5cb1501ac132171ed1134abc7e7a24ce948ea86e79e6ad6fbf0f23ca93dc140da8c81f480d89ac5cffcc85a743c9eab658c5319eb243e385c882e56f32a66b8e164b3225bf0b8bf57f33216550cee0f717733ca185c88663dc4f2a7957f1fdd212df94dbca78ba166b3ded991573c2fbc54046a701e1))))))
(br 78
(br 97
(pk 4 7 0x1e4040354847629e12f55a494e67)
(br 101
(pk 6 15 0x268194aa4eb03ef0c7ff0e42154f29e4ee3548f5f153f8592448c92414273c0d4e64842eb590aa85033d01962fc2a5996e12a9e49053f8180e1)
(pk 7 14 0x3135731a90cb370a59cf3bb0db0bff03e7601044c56c36c2341aa79ac581b3135adbd0d96216107c754b5a5ff81f613759bddfc0a4912a9e1a8553c344a36c8cac85aa94b8f9ee0b6a03d4fe6aa1ca7b9b8bfa1dfa72f9ad2c3fe961a7fe649049cb3de8369e7353d9e6b18cb37bf67)))
(br 166
(br 97
(pk 4 11 0x61d3d0088ccac61ea5a6ef3dd3aac365)
(br 181
(pk 6 13 0x738aaa827e6e27b8bc2ef454c9280e65e85b2934621633985cc5543990b1ff1565016a3fd04751f5d9e7d3f5043c3)
(pk 7 18 0x1ccf2cae728f3cea7ec73bd3dd5acd3442218ecb5ee78f019616648f5f43971c7f39e64571385a3d55ccaade8614656f4b1718815e85f08aa08abdfa9683ccc584a6340b8fe8eb09c85c3bd325994c6865e86a90b184f29f29783b2573fba5383e7ebb4c767fa595a34ffcc14622cc92c5c160442ed8cdd3840bab5319ff98167)))
(br 142
(pk 7 19 0xaf412a1b569e9e59e6b4b030225211e54f6a4c94166975fc0c79effd7cffefcff97cc6466a065f819ab570d8b24851c4a81924a65d4b1a71cf282cf20a443648c31d69e5ac31919a91e918f77d8f6bb66710d9adf8362c28d74f3d149ff0d0286a4a70f6cd2e1b1294e5)
(br 70
(pk 7 16 0xc2e3ee7b6ef21fd8f5854c1f13a36c2fe970139c4929e7b8a746b4f29f318a995fefce212155194efba4a37ec053a53eb0553bbc84aa1bce5f1503310f6d0c71dc69e52ca49cf27465354f7e42277387ba7bf5fb603270253965e39d7fd5a35634fe3afa32d4fe625f3f3446a4d25eaaf85daa26f317)
(br 94
(br 182
(pk 6 12 0x5c651673616affe42eba1e83e9dcd557ccf2325c7519f983ebf23cf0bd2e17273fda9ccf618cee68642824d)
(br 133
(pk 0 0 0x0)
(br 176
(pk 5 11 0x2925cc0b040a1771dc7bc71f35bbd54a6342e9c09753fe356becd971ec5436979d)
(pk 7 18 0x174f6173af45433f7b944f469cc34e94e4a2492eceabcea1ed8357ece174f62a12bf9d3fe1c674eaf42efe86611597019d4497331b7a1814c50c0a87ea492f17412e2f5e89aa1a74be68349d2f39b567a20a7a062a86e60d4373b35fa5f342e0d9cba5555f92306deb88d03eca0aaa2a1d2e022451cc48aafe3ceace869fbc0b07dc5cc4c1))))
(br 96
(pk 4 10 0x3352ee594afb3dce971ff73)
(br 54
(pk 7 21 0xe71df367aae6ad9fb8e2e120a96044d60a596cfe636c24b134a42584bc683d12fd775fe7e626828b90989ee2f35cb0d7f2f9ff2193abfe5a3858c7b08b24e6150e58e39caf852f10cb4728b8fcb3107d39d9cc3584476a7be692c6b1709258d45f9d5b2e4b38974c3c7ceb417f0ee466b1e2c73e6e5)
(br 86
(pk 7 21 0x8f73ba434d5b34777c9f9a5dc7050342fcdc7059d0bfec7ef584485b2814187578fdec30180dab738689c7506f38d84c3139a80af9ab0d07a3ce8f75382bd0d0883569efb9bcc970d3dc865e07876589d0ae70d21a709218493a254373df81cb4b9ff)
(pk 7 14 0x25adf9fb3dc466bf85258d55028154a2386904261b533c240509cfc872e1d947342f1dd542ecfd7fca22ff2c671e4949fc68762c6b0767e54e2bc4d1b25d2f3c13d511cc65adebe18cf57e2b3d549a2e17eb72d3e5e7))))))))))))
(br 84
(br 162
(br 96
(pk 6 14 0xf2774ce2f89cf3ce8f03338d9ce793372e776d8f28f5311e4793b9c384e2b5b8176037393876b8d902ed1e2efc79478b99)
(br 152
(pk 2 3 0x1394d77)
(br 78
(pk 6 10 0x1954749ee4aeebe82f6e79033a99c6e93d8e8b8e06119dd9a5c753922a65c713dd6e5f4ddabbf)
(br 156
(pk 4 9 0x9ae383cf7ab661adc1b1579)
(br 124
(pk 5 10 0x1664eda4e38d9ab0d5b695be381f3876644d336ea1383ad9e28d99b3ddb4bc8ff1d967b4b7)
(br 200
(pk 7 14 0x5e0293ecc6838a350ecc0dc9fcf8894f69a28f09c0babcf148f63db21298dc315d696c233aaf9a836036e797635ee3dc349b7f99b1a809dc1f6d94cdc34bce70d8eeffb55a1660211a8ae739dadc2b1390edb9779)
(br 97
(pk 7 12 0x7f1ccfd1d93c65e546bf1955145d2be64d5e4a80792b7150d977332cc158dbc9bdb5fed0089793c30115d683bafc9cf7337b42efe23cf293cd132362d8db9c6e3b336c9623b55a150d8cd1fea152adf9b9787)
(br 86
(pk 5 9 0xbd39c8222714c1c9af563be2e66a71b862b)
(br 108
(pk 7 14 0xe494c4d57b8e36b33702bb7e706d676c1b4bb1285c1b5f4de4f03336ea166a54c7c719cd49c6b273b99bc44e71383a94d59ee1345cd673c3f5076d60e6e5e738366f2799b7503bf2f990d2fa535f83939c97977322f0d3fc7729813dc3b88edf97955ee00efcbc094c1b86da5fcbf3253275b08cf150cfa0d73b779)
(pk 6 12 0xb6e3809a83325f456bf195328bc9ce8f344c870fd94cc9a207c7134f752bfa4f1ac0d1e336d2ec471596cc8ffafbc95))))))))))
(br 98
(pk 7 16 0x55b62c775c9757149ee396c2573667095a7fa345b698d2925715df0b03c1ab60f0747543acb85b84a03ebbb0e8db0bab57712db5716afa16cadc0f9ce22daf9ab2549e3fe163eb703bf34c075f83e2f7dc56dc2c729d7ed855b6dddd2dbee2f51f4a7e5c27aa2b3117)
(br 78
(br 96
(pk 3 4 0xb657bff2b27)
(pk 7 21 0x71db44d29e9dfae722631352ec2da671abf396e6d1218832b358e6a9555edae2fb9faee3858900f5ff1ce76b73b8546509b64d9ddfe13647db1aaa308d6d3cb735b28483554242d964f7b8af5decd2ec259a5c564ba76ea4ffcce32540c24640e5cec2f3f8099d2e51e138e1656329c26333d9a5c68ad6db9aeb40f074785bfbade35549ecd7e973cc3))
(br 96
(pk 5 10 0x7115bd113baabde477df27357673fe9e3cabc75a789a361dc5e797fe0fca792b99b8f1217)
(br 100
(br 97
(pk 7 13 0x694b0c7b8bff1ea35bb9c3dc5e34a4390463ca8238d28b88251a52ddce31d98516e2ae95b394e0bc9c770b94ba57e0bc9ead6e321efe34ca28f88e11ccd9eead711a522a829f138585e36d87)
(br 87
(pk 5 11 0x263e3e6cc68ca63347682e2f93c3d53e8f3e6cc685ca8089acba7cd994c59c74ee9)
(br 82
(pk 5 14 0x59b8ea79edff9ff870a65dd2c6fd3fd0463a62bb31a642e0d0bbd115bdb70b)
(br 77
(pk 6 13 0x8fcfcbe2b290599cfdb8569aca857e715a5d52937de57d18369e5a0a8d47b6a9e2be2068ac95ca2ddc42c9a3889a2ccdf8346e8f2574e02234394e1)
(br 67
(pk 3 4 0xbe6427b67c8d)
(pk 7 15 0x18468ada2e20a31296b271e70e3cecabd6c3f09be887796b8ed2e2847ca5adffecd84298d159905aef1a171c71ac958dde2ecc65856c2e9e3ca898c6d17df52855b466b1dbb316d46342f843329a8c15c2d162eb9cce27b88cecc737c5b1a1766b4022d89e33b30251a53661771ef992687a953746b6b88010ea31b842ecdb70a5b859c72958f85d7d9bf))))))
(br 94
(pk 7 14 0x93c17b6db5f33b93e898fdc4e2afa1583e0d2898db41156db083eb33fa5d383e3c4c6239e78ead03274106a3abf0d94cc745c75683554bd9af0561a55252d144c5a22aea35f9fd2e9c671e5403ef703dde0fbd73538ea0f996109c69c533aab3fb60f652f0383cf6563393467e62dad10acafbe5a4e273cbfc2ee646cff2d670c56cf72de6a4fda2b2695e7)
(br 152
(pk 4 8 0x6cba0e7f298d61b4ebb99b)
(br 120
(pk 7 13 0x7fb78c46de2f9711f7389cff2e5bc4a972f1d9fe08e625f2fb1f3b89725728cc6b623e6ed0ff8971727b7d699fb885c078b9ff02fb41f56abf9de473ed3f9347f7491d4bb3fcb88e9fc479725cecd59bb64f)
(br 104
(pk 7 14 0xe2673cadb23c99dc4636d2796c1f38ce9f39cc81dbc3a5b3f99d7fd10189ad5d5e1fa5d80d6c649d4a625fac71e0cdc7d916d919b9e5c1c5349e97e262471fe1fda72f7c6703f7cbef249e47413fd498b7)
(pk 7 15 0x1acd98cda54a7b83b9ee6326cf73fef8ff354b9efd67fece71de891d6c93da661d01e3966bf0749ed3aa2f93cb9ee38f5ecdb2fd9db8647fb4cc86df33b7751a233b352e5f8092bdf2ee47e39c64f0cdf339344e636cfd474d125749ed33dc7bb4ea8e2afa4f134f7b6676fce1ce36af391dcf72a6e66c2b3e03093dc653e37c3b2f6c6a4e2ae66c25eeff79))))))))))
(br 98
(br 100
(pk 7 14 0x5a3b85d90dafd2d6ae4a28b092b8585ede130be99b4a4f5c40b71d1eb182f28b8e5adf3cbf611cd9445690156b76ae17996af9ee3ff8355a7a0b2b46989685b7e1705adc4c1e9f972b53e62bf0bd3e74076b8d5485291cf33cdc95c56f0bb31485afb6df826165ae3842fce2fda6c3ff8a405a65115b704ab7a4f6ea7abca21582b6dfa5f3ddd)
(br 78
(br 97
(pk 7 15 0xf42b8388e51aaba55f3e41b616ea4741c07ff711667a5beeecae9aa0a5b5f05353d07c222f16f2809eebeabb40bb6be0a2b91b729e3777aef54cbb47fa7121ab2ba4f2267b54266a7a11144bdb41aca6a0a2b0ad389c8c146afa9c83c7557876d75c10eb8e930780b2cf927b289cf)
(br 176
(pk 7 13 0x1c4dbf9563028f4c834c92d51784ba85d75199ec1d43848cd22f57f21541c66caf4eec1ededc96cc6e89c94ce3d99cc50462dc3a928732f6fc757f91ae6ad6f7fe37b4b66a5d1ec109175d67b09b35fd3c26d6db4ba1b489c9b3af)
(br 214
(pk 5 12 0x1cdaf80dbd947e929d41a93d7c042d6ede5165b35f84a1627339ab8dfbd)
(br 181
(pk 6 11 0x75cc635d9ababc94a1881baa9ef4e92499c8e80b529e725ecf816eb6d0467e23d09b2ad232bd5f351a8b25715797f6b7)
(br 192
(pk 6 11 0x13db11dd5c4aa6717b6af80b705d751d5ffed192f1d41ea8ca771261636190b1a4161a0ffa02af00df6ea783fb3)
(pk 7 18 0x2dd5c7713d39219b4c24fd4fad83b4c14c4ce2f23a02626717b4ebc2c9cc3bffba87a3e41ee9a62cd33e41ee96f1758c193e15ff6ea69a0905e29a683d1dffd7869a0830b75335a0e95f6d355e8e6ac2dd69e1186ac2c1f4fbaabe3a14cf85a0811b7126093d6506abe3ada7fe041632bf2309027ff0b7aaf2deffc2cf46b8d9b7))))))
(br 104
(br 123
(pk 4 5 0x925d4a78f6eab6e79d)
(br 166
(pk 4 5 0x14a3180f97321dd3d5)
(br 138
(pk 3 6 0x1914d2f54e54f6d)
(br 182
(pk 6 12 0x1d2aa2b6d06ba1b4b8a783551e8a44477b3394ab6415bc223a0ca57d75d4986d5d3dd5cf)
(pk 7 14 0x11cce6a11dfe5068a290311c3c8355a28f37e1b052d0bb5e1b271f61b052453ebb27c5d3dbed4a033953c8e036318ffbcb6a9f0427068edb1e4138c6f20c360fca5d3755695e0f8f2271f6d33aeb6ba9f3d945d6ab8f9e3a8e9496daa13968a4c9454f2713db755524831454f2955979d)))))
(br 97
(br 81
(pk 5 10 0x3e4a795b7441a352b649e931819953d23394ee90aef91d2f)
(br 75
(pk 7 15 0x6bb093c81877594445a13034743c28dbe2c27ebb3c2b53c4d7d3184584b6654f373dd853e1766134c72267bf5c5e7b46344773c2c253e3d650ed457607c42a33507f3dfe7ba7104c2c94e8bea8281b9)
(br 72
(pk 6 11 0x976fc54757e7b54a796cf53e83541eb741ab66340b5bb9ecd7ea31ff892be0826cd7f9e1d546bf5992db4e13739a93e105)
(br 69
(pk 7 14 0x4e08a9e0483295110da2499b9440704daeb05b6ea044d7fc8d7893e1ab6b88b44f3db93ee7370f14f3a9e76dbaa3230bfd3e66a81939e94e7e1902a7a4f1b94fb7549c7fbd1a3d6d052f)
(br 51
(pk 7 15 0x4cea353e60a7d6cf559898914f58f90f0f973a21afd766e11d2c93dc094db561ca0b5d613fe52b8ef0d3df68e965045b54f7f9ee9f4cda6a7ca9e523508f10ee273e4f3b4e91b83d05d7b4635138e4d877329f3f)
(br 177
(pk 5 11 0x17d278d145921e81bfc31b2a9ecd4e0adb4093b2b50aca7a70167fc7cf7)
(pk 7 13 0x35c2567d9b775a7c4c73b2b7054f81a885a7527e1219b02d32883de46eeb050c905cf0b090dc15f47da8c632b7710dce737138266c6f46c97a0a277649ee7a9e5a80fb25ea7387c109cf0bf6484c6371aa4107d20b097156b35d20a2fc950425936d383fc153b2948c60ea1b79376518cf5a8da83ead35183cf90d17adf3e1)))))))
(br 181
(br 176
(pk 6 17 0x776dcfb4e0eb35dc929f41aa62a78bcf575811a7dd441738b4ac9ca475aa7fc99abb89c8ea4a3ea9e1de81e83bab529add533df6d)
(br 166
(pk 5 11 0x188089fa498fd339ff0732f57d94cfc580ee9aa2b317107fc9af838adeb6b285b5)
(pk 7 15 0x552907a09a924ce0e526a9881b68d373d52903d763aa940a9f8e23b044ceef75094b5cef407895d67ac8317b3683d760105529e99dd67c55277133b6badb2bcea3a8b54f7a24f4adc1261921e749920985061683daba8c1debdaee16b6168d2752a9a99e7d770b1d6d9287b13b6b25aa64f94c2c29493395b699eb9d)))
(br 246
(pk 4 7 0x5181650b2a98809ff6e53)
(br 86
(pk 7 17 0x220f53c32e220ba44ac8586a72d7f92df39313eff20a0b034d96ce95e247482d394822312f261209d754f0615d42dab1b9c185a71ecc42c2814259456dc3fc9d4ac11019d7113a9b6e36cc06164ee21a38db212997e105d093dba80831fe4ea56341a7b1283ab199d4993773b09ff)
(br 153
(pk 7 19 0x6613c4afd750024e0d3516e983d500ea9893b4c1c07d75e1f49c1d5e270662362dd50d0516974bc07ff86af57109aa0a7c8bc47339885e069eea4dc704a2d46196a98bd75716d0d3382ed84ef97cf41e160de39e555952b9541d4605b96f71d948a1a64dc56ea99cc4aadbea0e5745ae24d6db5f25b6d2f2a8689d569eb7925b58883e7)
(br 188
(br 182
(pk 5 8 0x912da0ba8fcefe44a5b15aad3c33ad87bf61699d7d06bc99fa919d)
(br 198
(pk 7 11 0x1bf91781838fb474f482ec681b567cc498caba356b796f06240d0e030d01a76d5f5d274f034c5fb26c85ddc456b333d3d9b6c3d17b0ea3a495d262c7a163e96c8f9e8301ed33c4ff6647ac3ada5b26556dcfa780a4ec9d6247d6ec1)
(pk 6 13 0xb17853f512a72d11590900d75661994d9e1e0333fa1227d903253d0b11402d8e35973f116b1ce8af12b8b222a7427ff)))
(br 192
(pk 6 12 0x3296b687b2e85280bf6232d9d71644533cab7c67f43d336c0418f1c69c9339fc588b70e4afa6796b2b70309af034a76d33bf2be0fd22cf0a57eb748f1e7)
(br 182
(pk 6 13 0xeb8cc68e4a9ef4c8aef1fe799e18bb6781f759d0b5d9105d322bbc7e91cf27f4671370f1239e1667e5820d24f6786ae8673dd647e081af91d33e68da0f3d969cf0be36f)
(br 194
(pk 5 9 0x24469ae9ecc85ba82c24c82d7db4c96b71948b684857cf71)
(br 166
(pk 6 14 0x659e75071ea4f527767edd5c6a97d2b02aab2ed16f1e89eafbc4ce5d754e870b1a2a83ebeb8848ad398b686fe8169cc5b4cf3a99cf53a34cc00b4c2cc8d29b78ba91badf)
(pk 7 11 0x315f154c5919db6fba8b43fe23eb6c8b45d4fb6ba94f7a7b1a4f8ea7b4fb244e0a2c6558c13ccebabe8855e1e2bfd1741e659eac6166632ae83c24386574f60e160b51a7cba0e2bb78d9d))))))))))))))
(br 100
(br 97
(br 169
(pk 5 11 0x774c6774110abbc1107b6a1a7138476b24e689d05d6e44e562f)
(br 171
(pk 6 14 0x758a9e9242ee7131bf9e94944353baa42ca9ca76d0d4f4a2dc6a0aa4d623e6908438fc2e6c0bf3f783f045f9dd8f642f2b)
(br 173
(pk 5 13 0x8f4e9538fc9206a3e23838bc26c4a5a6adacfcee88e553f5e43d339)
(br 155
(pk 4 8 0x1aed31b35c44735d9e83a6361016693)
(br 153
(pk 6 11 0x199090c9b36afcc67a037e294317fa90c11dbd99cb75d62f9fce5b8a8e2decc396fce490ed3)
(br 177
(pk 6 13 0x2de47c15c5e98ce5e9abf3847c5bf55e67ddcc739a285e7298efc7745652736621b354547c4cf4e609319ab93a08d531b5db5d6634a85647)
(br 189
(pk 6 12 0x2632935ef3f85a1717e98fe6adb7e3506bf923b300945b435388e5433f9c4c92676939485a23bf8d6266ee2fd76ec11e9f8a1615b3137c9addd)
(pk 7 13 0x1a52d7ef5f8ee869ac472ad31a64e345667affb8e15c9197a63397a238fe339eef479cc109415b456e257b9d7ed60b9926b1599ee235236b88e56cc526a1ae34a51f2467baee42e97f09fb5ecc52ee88e0b5b73d5a7751ebf699c85c1eb))))))))
(br 78
(br 194
(pk 6 15 0x34d674a705469aca40908c8af1a6b028f1ef7a4f210a9c9fc8f6578576e2a739f9eae93207e2bf8fc5288e2c9fd98fe653ec23531392a736d3479a80b70159cf1093a1bdbf)
(pk 7 16 0x17e82ef1de523527d9834c5901194e1468234f6cf3c0fd224fc9c78a6b60735be5f49e5256ba527affaff7647b8a0a506df5adabfec86493cca9b7adbfc2bc2d4aa4477bd99b45617a721e7a3efc0d2719e15c56349fbbb332bf7a5f0154ad98df89ecc527f7a64ee0d290698b3dc6de0946ddc0b7))
(br 82
(br 152
(pk 0 0 0x0)
(br 195
(pk 7 16 0x2eea5b504d61d8bcd7de17504b799ef6788e6b24a8c6e6882eca468bb9499679f6342f7c1f748478d6d2ad6660ad63710373504c5bdb06924c4ac8456367895fa357cc4a4cb4c5dd9e342e860f8ac879c43ff97ca4518d43415b15e7c787)
(pk 6 12 0x17c566b1fc7f67e2b7c2b0ee251a29909acfcfee264be3b179899da212bbf03af9fc85b709046e468f1e29a0ee89d2db698d)))
(br 181
(br 87
(pk 6 14 0xc3d1152dacd0135aee0a1aa971646b410136f4a0535f492498510adae2021c6b71569916389990c4c1d5a1484ca7)
(pk 7 19 0x4367e268edb4846ef456160ade99ef710a9c82265b42c0b39c4c98828ac2db5a87db556b6808ec2c675f2b0e290532920a564851aa90336e2532a7930bda9c43bd4e19b71de90ced4f0104d7abe0265a8ca4f1f19ca27a358c3a2a0a51e22d38a5a8d7699cd))
(br 195
(br 166
(br 117
(pk 7 13 0x27106eefe7a20bf9499df23348d1cd74c67a5a043d2d5b344c9319e88e4633ad9a27f2da3caaf96d23088056cbeb44734d3a2b4133d9f8f257c08c5f23d5b00fab432384afd7b17cbd2ec631ee7afe1f204bbad9ee2b5f3f9f39a764d2a383b01089f21d8fab64d5de743b11ca8e2ec9af7375b59b)
(pk 6 13 0xa50453237788f28e69fcd14e1d2325398f3602a59713a5668ec470a51e4a928a187c7a67bc66d808702ed05e7bba61808ec47be41295f2b))
(br 190
(pk 7 17 0x16a1ab1b88cc2b9d32bac206e7a1b8c1149ac6619e75d05eb698342e0a4e8616821c2a2f8d2964f5a672c29f71a31ad9e7216826795ef3bcd61e33f1ab7af8cb3c2a1886954111e7f58c7a678a1db)
(br 194
(pk 5 10 0x1693f5633d0a86974235682a3788b5b59057e7)
(br 182
(pk 6 13 0x245d608ef53d1a6b5d274fc9913a34c50c2e4d53d6fcf613883c5875d3a7f8d17719858d1585db4d6ce2eeef1a0167add2320fbbef95)
(pk 7 17 0x13b4c5db51975fa2a331a27c5577044046870b9c7da1fdac169f2ebf5462a331a0d05295787ad9d5f08e0f1463415b4c4ff0b968ef3fc9f7b3e56c683ce93dbf42d38b79a4eba179d0685c6b808349cff07ad974c6b185ebf3ccf5f056d314fd4707e44d336adac6e25452cf9d19d7dd25a171fc9da6ba4a129159)))))
(br 153
(br 169
(pk 6 14 0xbe7bb8f9f2342a0cdcedc54d6e951ba569a946ee538269dcea313b8f82b6870920e34d64dcd21)
(pk 7 17 0x14c8c66e3e23b166af8355afe4920870f429c81f9a7f4e4c12afaa602be7b00828707a8db87c8d431ced0ebbe46605d2249eca42d7ab6d7480b17a8150262350dd252f9178cfde9fc5c9f39b50829d633447d1511dc498fe1a525183c1f341ada05b8df9fff))
(pk 7 11 0x4a4d6ead488c49d7be71bab522e7a29d2949445d2298fa5d5288e73809a2a7a3c47a2bf802fe056e7e8aba51f6e97bb01e715df23cddcead0e76a2b537c6ead5f08e4e42fe209b934d1e771a2873a47fb3c31b3f3369cd4f59)))))))
(br 78
(br 97
(br 94
(pk 5 12 0xb7053e094fc7b89301c56aa7a4edb04273c356131e792a420b27c1b3d959)
(br 72
(pk 6 16 0x370afe1a1d5faecf1dc30d15924227a7205a5d5c499949aa05ca2a65248ecd59ee71deab65a4f)
(br 91
(pk 6 12 0x1ebadc4d49bbf369368f33a4f35ffcaa0664a8ff15371da4f27ba7a495dc483b9ee3bda7aab3ead)
(br 96
(pk 6 11 0x11e16e2ffc2dc1097504c78a7889c56dbff9b67c980cd61aaa2b3d3899094e2bde49fd4865852b48b4c79ff8989199f27ebc3d5149afcccbcf)
(br 99
(pk 3 7 0x1b4a52788e2b0d3d)
(br 92
(pk 6 13 0x6a0cdb8a2e27bcb12eae7852ff1216134b0967a4611394e2f210abffe09af8add4c8379)
(pk 7 21 0xdc1f5f0451d3965034b23b7564371475e47bb2db0a1fc86fae3c903e7bb3ed89c84e63a79da015b4e5ef1d2f32a19b8bdde1a05060d569fc85851f2b50586d838fc9b3e1bc9d85a5c435e41386919e47f12d58516aed8d435c4a55b0485f21d9ee4e79aa713255a6abe289de42517b8efb4ac48edb3f2117c9e2ff9e4e5eee3818ee8247)))))))
(br 96
(br 181
(pk 7 17 0xf69f06d6d87ac9f3dbec2d05d49fffdc41c8ff9375478dd655f9e016548af9e47fc2d9e08cfb75a7c0cc7e64884c9015781b923d4fdf49dd5c4c88a417580c7cb208843daacaf21e5380a9658ffdc5e9905cf17b5)
(br 83
(pk 6 16 0x858286b6a7c31ebde8ba385a3dffb89e8d931b49828ffa4fcf321d1c9f88753ef50126bbad8d999649e7a1ace213216512f)
(br 190
(pk 7 16 0x2aa0aee0f5b16ef85d9b087a6bdd9ee0ab693d7c34294e5e67010bc9caa0a6eabd740bd60f14a7b8bca554f56c38d93099dd8bd8e1a4fc1d89aef9f93f829f011399b3961781c2558de9ae2a83cbf953d5eba9f09b305cf)
(pk 7 19 0x43abeeecf4a5545e0c2f699383f3d2bc9cb7053eac65bc201af9d8bcf74ff471b26135983f02704baaf5b1b1b9e2709c4f5e0fc988a36b31609cf25a45e4cf73920216be015ee98e0ff50a24e0227af0093f474f9327eeabb8d88b2dc40176f126a7d977570d94a03070bda616f4470d94aea4cd777acc2eacc6e7ffe27d04173d9))))
(br 94
(br 142
(pk 4 5 0x1e85fe8b282688c2c829f128d93)
(pk 7 13 0x5686164e676d7505888aeef455ee6410dabd2785d982f0c78531a0374a6a0a030982198bcce045a38cc9b0612178ecfe4a9e3ca8cee6e2129ed3e47953d6d0889c95bc17c9f1e5371578d8dcf05abd841f9cc169d5ec2ba12b60dcf8471ff49e167a3cd6cf4b69e0904d41f30b999c0e7c24085338a7a9d46670105704578b344f5382c08dc7b893))
(br 92
(br 99
(pk 5 9 0x1d484453f4a4231a22ad3fbfc424e7672dd9e0118dfcb)
(br 95
(pk 4 9 0x84e49c194b07c227f48d39ce5)
(br 70
(pk 6 10 0x96ffcdc1b3aa5a18bfaa021dc73c4301b1d8880af75d4dc992c25b5aa0f0e131936535c25d419599e0dadafcdc98674c2eba9961159daff832f)
(br 101
(pk 6 13 0x2584f0c7617ff99e96b48be247696b65f0d18fda7cd2db9c85d984cdce59e0786be4b063f899b9ab3d0cf8a76b6177e23c99b8580e11759)
(br 109
(pk 7 17 0xa60212cf717fe0f806f151ecf26164b679093bbc1f1a221c7252e87cabedecc079f6353a89e63a090b3ccf0731413b32b98196e2beffc62cfc98fd39079892944d4756784d0787cabee2dc089c8bbf)
(pk 7 13 0x9a8c6b957115c42d946c6f663bc379f89e795af1f88f0441f55d68ee3e7eb4826ea2af1eca6780b99b86e9fb3faa42caff328983c59540c123642c277ff8dd920990b32afae910d9a83ff22fb0945b8cb219b99260de588a7da3cd729973cfbf))))))
(br 82
(pk 6 16 0x1dc1d9ab8f4b213ff756704dfae228d21094b2f2fc56150db36e1c89b3c2426cf753771cbf96045b5fb3f966e64ff1ad1d399d815f74a3bb3896770383b4f743)
(br 108
(br 95
(pk 6 10 0x24626a19df7cfe0d3f93fa9081f0d7792c4ae94fe4fea0d023613b2bac5e797fbf10e1)
(br 99
(pk 3 5 0x19730ed7cc4777f)
(pk 7 16 0xcf154b395f2589b0e944c8d69c6d7ec23bc26122ac25a5675e9c0d4e0adc20935dd3e1236ea2d8ea369c5f2c848eb4cfb65642b0986c54fb7f94e032f21e796ca53af9cbbf3b1b8a8ecff1dc373a8dcf1951cf864ff967505e57ff25cf8ee759d4c932de22b8f9e36395787f9f41263243d9d8bc9b2cdd9e359eefdf8dc5ee39ff081)))
(br 106
(br 176
(pk 6 14 0xc4a4bc7617d5350295cc999aa6b04ea9ad0efc6f6676274365317b8ca92a3a59f2e662ce21734331292f7f)
(br 99
(pk 6 14 0x1c8f83d49084d71263715262fe1fdd66a435e64ffcaa59b9ff158a798265e3bdf02f647bdf526bef)
(br 93
(pk 6 16 0x4b20814be744edfdc7c5616f24fc9b98542c45be641537731def898ddcd94067ffbc2b749fc1f26cca795bc554ae66538773fc3bbcb9c1bf1f2089c50ef7f08c9c56515b0a1)
(br 95
(pk 6 14 0x13155474b65327c8966ee21ebf1344fa6270e428621946fd84c4f2e926fe2743159ac374b7f15337e389ac59d709ff5f)
(pk 7 14 0x174ea513135a59caf81598ccb2563fd2e6479d4caee425f6e1ca73c8a6fc84989dc4abf9d23e5d27921077fc20b084e5fdd24ccaf8e4365196fd73b97d2fd238f2fca84eca51966e16fe6b5f7130c33ff430b4103bad2cd5afc7b890d6f2a8bd3e826b7f5f7513f14dfd6d7f08ef864e7db8df985093123474ba9d93b)))))
(pk 6 13 0x339a85411021c80bff2a962bbe0cf2d7c4c0bf8e395079ca58fe9cff9cc0bf7457ba42e2e3a3fa424dd3c365))))))))
(br 82
(br 72
(pk 7 15 0xf7124f7bf371dcad53c6ee6ad48df099fec8a944c5c4e215d696c4715b44e6de5818b9ff9ba2723b1ddd35a3f9092db94b11171fe564906d3c08809fd96721a5d925ff9222696e9249f156d563a068e7c14b0de7375110c926b614b17d3016597)
(br 96
(br 162
(pk 5 10 0xac377299cee5f97954ab99c5edac81795b985f9ccbd1336d11a2973386996dcd)
(br 152
(pk 4 10 0x14fcd7a2361ef9efcf7174b4bd2b3267)
(br 194
(pk 4 8 0x17e9f5bc3697056e6c37e1b4b9309)
(br 54
(pk 6 13 0x738d99699c968e2f6d1fc803e7fd73363f92612c9398552964a3c5c4d73159309e90254f05d93365db60398dfe5b21031edcf13f0b19698f53cd7d1)
(pk 7 15 0x1576aee226a082f03ca755c45d97319c5e62e6cb4f39f69ce5be3c680128baa3d9522e932a7c19716fbee7652d14c1e82e2f1f8d829fd71767e9767241970d3a41b885d2953e7fa47543fd93b4ce621a2f6403cd01414b990adff4f261113362617a5c4ccdc78189)))))
(br 162
(br 97
(pk 6 12 0x47d6c771585cd10d62e7a2b3c935617a4666c568438ec9b97fcebffb55a7a041ceb4b8ef567c56eaa2b35edcd16f6e5)
(br 101
(pk 7 16 0xe67f36934fb0739c6c8f37b317e1b15adf397edcb3aa6508e71b2fd6ecc31b323a3a3a9ba3c3e68c9a2127a10b75b73346cea38dd9a720f5b39d1ecd5be7b48fb0d8fe5660f5476d35a165b5f9fca6568108f9a714ddab144fe62ad17)
(br 95
(pk 3 4 0x22ecaad)
(br 93
(pk 5 11 0x2667651e4795b9c7471dab57c87989a16555f6566856529d99da7331010767bf)
(br 99
(pk 7 13 0x170b0d9ceb404b7e66b15ad9939c25771b42062e39ded3d1586b71b9356811ac2c2aad07b6a101c67b4c89a6b18aee2ead3d025695df8da6286a8e1a2ac479c2d0e50f356869e81cd)
(pk 6 15 0x359e4ab4d58c44859ae933f2389a175695bd0e79864c60a8c7727ed3042fc9fedc557fcec2d4bb1ddc7738d9d282744ede88ad8dfed5691d5f4f9acc94491f48ad5a2e0455177f))))))
(br 104
(br 166
(pk 7 15 0x2f15ff9077cefb6990847672022fff22917df716d32ce19bff2c433664d142be32be5e05458dc5a2e399e939809923bf84241b789c30129008b690e9fe18091cf4572e7339855e1aab9937a2ada4d)
(br 86
(pk 4 6 0x3d344e65117f05fccab899)
(br 164
(pk 5 9 0x17cb7aab3d7f9dcc03f981c799eb79cfa79c67e1b13548a79a9e477f23dce32ff3967)
(pk 7 13 0xda68974f56d0554239fd6e9eea7f93383a5c0c74a0b450d4f017f1c916f68d158644cc796d0cf45e624b9ee223df4875c45d2ce43317f1d3c73de61741ed35feafebce3db8e48b9f38e686767b8bc56521c7b48d4f6d0129df320d153c049c7aee4265c4be413be77f2d823ad9ef397e1ccc197cf))))
(br 97
(pk 7 14 0xec79242024eaccd88404cbe2c7769e8569767ad4178efb4d4f6466d238029f21dafe1d88edd14121668c61db3f210a8e7c56ea78983f1d11c3184e69cf7fe18d338e18c2736180a462b67)
(br 95
(pk 4 8 0x2cc7b338d3111cff4f43)
(br 99
(br 109
(pk 5 11 0x71cff3731156df1338ef4e94c59a1b4f6d21010b)
(br 117
(pk 5 13 0x3fa9e77b9ed9d1131167b4d4f0df7899decdb611308cc08ef17bff372a31e7bbf343)
(pk 7 17 0x27efd9a04a15b53dd2da3a46177ffc1388ab5bb8ea79d45de72d90b9c6c354307bf55add773d85f68f7e47b9f0871b89a75569c84707f9d4f1cade104d7fe6e554f5bbf0563cb7f39d46c3301f2747745461b610a9bba22c2e9bf03eb7b9ede6df008cf74f39d2d6a9e4dfc21657d0c7774a71c6f0c04ce6ed0b)))
(br 120
(pk 4 7 0x12e78998b9c0eee7a7b8e361d81dfb5)
(br 93
(pk 7 16 0x1089290b0ffcadfda09151f981863298f01651e87cac2adab7a0937491d7371c762b293d9f14f658f7fe7a673c2a4202069f2904dea9f041d81a0f3bff2fb3b4e65e0acf4ffcc2ccba4a5bdf97c7a18cfe5e9f74e1)
(br 101
(pk 7 20 0x482455d2bfba27f29216d3a9cf9cbab66d29339e39949514ba4cafb707ad9742ecc1bed733d026ac842efc135b2e849ab1a0f5f8342d940d5a7a52e766373906c6877b42c3f78e41a18c7abe470446d7e5fda179a5f91e640cc57c6ce42cfe77334a43555b476727f7485e1)
(pk 7 12 0x2fcec7713312fd041a7f21cf753add2ade263ed957e279fce1312048cbfce3cf9daf9c730dfcd034a3de1226627720838ecbfcefff3caa7fb4cfebec2dc08e62386f9c1a127a2e7620b47b9c384e889a23d98a2bedb7f4f04988581b6868100713e77fe637ef5b841213bd3e46ad2b)))))))))))
(br 72
(br 97
(br 153
(pk 6 11 0x1ce54eaa33572a825563ad3750abacce87ce024c5f5f899f20550ec301656e1bb9c5538d1a6e74e67057166b2db)
(br 94
(pk 6 14 0x12ea9d15712481216ea75a18a84b8b5c74a23dc69874ac5f2a3d43350f5b41aa09ba8173d16e78685c109d3650a8f45cce2be7)
(pk 7 15 0x19a4e10d383d511cd4866b39550f15170a27c9a9dd9a1721ba95effd2d902226dc561401aa4311dfc52aab62b088c8cdb7b70bc702e4aee3d50284405917fe6afce436e1e72f48655c6a11392184a3a826b5dcaba5bf8ce98c867f6bd315808fe36b4372894a71a8524e5)))
(br 99
(br 94
(pk 6 9 0x75166414be673c649c5a7f951e9242f9c4e0a7c869c57ede102cad0c14e62bef2133456f7059ecc8aa7bf)
(br 181
(pk 7 16 0x1fc0442e7bb59a82d9ea42b99e8559f7c1fe16a429ee6815078564292ab77c2ede371cba85b9fbce3ad1c7126e6374a7fad74924e732ad3937170202925cd9a1102b98782c9b2a434ebfa728cd59c737310a492b)
(pk 7 14 0x370a02527a139cdc55b15d680cb05614a47a04392407b3c52755687c2b271cc858084a5926f82ef319fc775bcc9264697c4e0ae4527512ecddc78ec4476c8c8a4aa5df1b98b8ad2111ba194af934147356bfc713d69c7568c68a4ccbf8b8ea713a9feb4b490dccf57c3421e605b81ae6424d7ede1)))
(br 94
(br 181
(pk 7 14 0x2ad617104ea4c0c26063d94df6254d8aa738a74f24eca762775a7d7c08415dd8aa852aa7654373b50586b4dceaf99134b62a65979d55ee73a481dce9d71326a353dd0c2b99050d46534f9e4139c3818a84a9cd4922728f35f2b)
(br 182
(pk 5 10 0x6bd498a8f6cc344c930315678b8f4d467955becc2cac2b7f9354965)
(pk 7 16 0xb793eb7859ec29c406aab6e36f1719715f13aa86b9afd9b095016c44c4053969750ba9f315b3d82ba9911c7f5f053543a2b08b9327454483d06265124ceabdc404bedde4202a8eb781ae388c949f519db35f0b2b139aa1b895e86be3fb89abfc7b068a15091909af0f674b57c32b69d5dcf76f0975b3cf)))
(br 86
(br 95
(pk 4 10 0x329ac329dc50a3b1597c762bb361290d)
(br 89
(pk 4 9 0xbe1664fe1ac26b0365)
(br 91
(pk 5 14 0x3d74a7396101cc94bd3fa7c7f96be6a2b1720afce418d7287731cd)
(pk 7 15 0x22b114fca69c2b326b1d42e6475699cc88584a79d05c7975262462b73434edce67ff6672166ed5c963941bf0b132b20b89bb4c5f9c4309290573034f842b0b611a77abcdc6211292ae2a6464a4ca522a0c1101594842e87f8a52cd0f1deeae217435f15737e2765290d21c2d405656a424e6b0d7f))))
(br 198
(br 181
(pk 7 15 0xd4c4dd034b21b9924fd41436acaf20eef40c76cf5f731ac0d8872f2e7416a344b489afec22e334f7c3a059c81bdadbec6ae6059409b2e442ba0ade2617ce563cb99fc4a0616095cd66f65283daa06f25a43b80ba53dcfedd6a872c7f0105249933dac11ef6d38af171589dccffcade8172b7)
(br 195
(pk 7 14 0x1b92c0efa329606115f07c716455313b3223870333e58b8caca1b982e0f808073d3a1c663d8333e5a7018b32a198e0f892f882f5ccf7b1f01651eaf86b72b05a92e64e80ede962e3d67996595857e7)
(pk 7 15 0x984ef8ba9f3d835bc07e5a5e89fea949a81b8b2250973a3377b9c88c9339dbf9c5a55e35be2764c416d5315f07f2db8c45ccf29607043c81a5c741293037dfe8f7013edddb937a28397a7f0d790fd8142e66722527cd82e043595b818dd940c584e1)))
(br 153
(pk 6 14 0xd5dcc5a317f2604f9b25707aa62026adc0dc431731aaaa090b985d43a7acadc282e375477f730d05ae6ddea709)
(br 195
(br 106
(pk 6 13 0x33f8e5a91a702c2ba7ffdcdeb7344172499e91ffc97d2065216c8a4a84e2b555f3cb73592d94f8c50d56d827ffd9075f4b2af7)
(br 95
(pk 4 7 0x15779a3aab8869fc688e77f17324d)
(br 91
(pk 6 13 0x3d03018aaf8e77937969f3218f1dfc5c3c9f682f49216062a32490b8a8ce5849363985e5848a82e2b1db71fc3e03ef91a7)
(pk 7 15 0x190b13456e6790c5cd96588ebe4f9a271227644490d0af9e16273171c4d03644338acf0faf29dc44d2a988b86b9b7097a0309731929711d28e909ff3b5452f9315f177f3a4ff5f0f2e3b9f3bd031b9ab2fbc8d7de422e3d0d24b9854fe1f38a3fdfa73b))))
(br 181
(br 105
(pk 7 14 0x1ce8e81bd053de19914638e11960ee6dc06cb247aca76094f2779ed9e01f1dcd88928bb240865eabc7b3dcec4d817d80cd100d2cd6f6fb491ce4c4905960301de4c8fb2c64a9bb283e8ab70b3a1e94b2c0bfe283b76692426b7c1638ff3d69d1b5)
(pk 7 15 0x15f571ccadb990135b41e92be732920315579b8e267a57cc45dfce73f89a65c4d6622571cef4ff66b12b3b193a56b29731b81b13a5fca2144e472dde858195811d29f156789abea4c4caaa64282d7c9607134165037a6885b8e2bce5602b1551db28f42e56dda8a4d6ca64dc4d43189fd550c6202dc5c6a56f7))
(br 209
(pk 7 15 0x55e2689ac264e5a22a58d5e5b9b3d7c5bc189a2ad5cee20343733128bfd78037ab66b65fe19f5447714b640c540696d4aa5573e7317f822a9305d16ae3564088acd5a7ca60cfebe739997fa4eb9191ccfe4cca5a75f3515b7)
(pk 7 15 0x16bd3a5a5d604452792aec94ee26a2e9fb01913d67e0c5590c89aeedcd7d38e5127135cd9fabc88a99fb9b8dbce93fdd6b65539a4bd27cebe02b993174d6f84c0596e095c078ee64d7c9d29715538bd2944764066286e634cc4078e4ae4f9c02aa425206be4d7f))))))))))
(br 86
(br 104
(br 87
(pk 6 11 0x2fca9ea186e9d4ba943310e01965f434b4bf38a6257e39fe827ac8ea3129356ab90ca531e94e618d9b008b659e93)
(br 162
(pk 6 13 0xe5f0dcc156a6b73df4b82b7cf429ce086b4e6a0a97356be110117a9f35a5c089d91589cb4ba52572aee273c3a2d3cb1)
(br 123
(pk 4 6 0x373ca19cc04f24f74ab93)
(br 182
(pk 6 13 0x19ca99274eb8a94f2377a0a4ce365404f53bccd68648cd468a19699c9d751a99f99e93)
(pk 7 16 0xa4079928acd61573de6862f15b70d8d133852f1cff413c89cd4a66e5e350f0454b2732d9ab27a868f1eba9cc6a7ae3e3b01088be3a0c6722b2e13f294ff3a8ad0d3944d5cc753528b99ea18c7d7d910bcea6ac050cf53a973932ce4ce63c808ed6dcc98a8a65c09f334454f63f3cbd1399d91e9587)))))
(br 97
(br 99
(pk 6 12 0x2aa7a74b4eae2710b6127e6eb64d2ca79c94fc44862aa787c861a7a095374f266232c8e947890cf54f5bbf014e6a2b)
(br 87
(pk 6 12 0x4e1b70cd2209dd5a128cb358ab897e26089441f82141526d84dc2931c33ce899b046580a739)
(pk 7 22 0x824d2c48f1f5f1dd9418cac04a5a89d0ee51122d9ebfe5830fa510ef868e948ac0625fe51cd0131ea4a26604e1944ab9ebfe59ac3c199adfe3b9509b7f8159b35159ce89482986d13d28e6844128372397b82ab6122b7fd3c05380a1a060252d429e86ff3dccc053828d2da218c9b5b3c944f5fe9c5602cb9a00b5721ccd01292f)))
(br 99
(br 153
(pk 6 13 0x3dd380ba227c9485eb66ee652f4b77ca7a105034760b7cf939f4843cc08669f341d42b9b89cc085a31937f05414a4d6177c9cf431359493930b7f04f9989ea185b7bf)
(br 181
(pk 7 17 0x7373d3c6494b9bf8ece4667c3ffbfcc4db9a70b2a03b7ab05e77c2ca9cf789d268f3a990b0e06d912a74f40564e26b26c9d3ce50dcf4602949373710b0f1c42b983af9789c4e2d3f6c5f1fc4a7a4dc79a18bc161edc73f4a1aee06b648bc2a17398bf8d6c8ff7cf4cd5f3f97cec0cb09ad9b9c86fcef86a4fccf735afcb0b2b)
(br 188
(pk 7 14 0x2a12808ad3d0c9d16aef2c0783f0c5459de720f4b0083ee9e6058d43a7f385d357e8852c3c1fe686521c4eb9ae9ced9d4622a1e43964b433d0e9f261c9f2bbcb290a15130bef32a17ce293dffce652ea963747981be7305cea189b4b3a8769884e68f210f9f21e71071cba55d1386b9cb3d25b8b99f21e9f26fe12ca898c6715b4fd3cf59)
(pk 7 14 0xfe874f057486b5b42032c74f317a59aef815d2210196be6653cbfcf9ca44ef3258503e04a486537c38e21591ad0c0eb6aec2c02ff7e886e7b7e997d0cd6765b7c8d12c15363b99ae57ce7c72572b))))
(br 95
(pk 7 16 0x189ac426a62148696026b0a62b4f011a3b34538754745e16b8a9b71344c5cefe359582285523f8867fa79f2357ca4563faee7c87652110115af97cf7ea5f7323b31acc4f46b0a66f0dfcd1329c56537e011866b4e6a26d0ce28d344e262e9435fc1aabb8faf94e165)
(br 109
(br 181
(pk 5 13 0x2752ec84c57fc1eff7a02c93454f163ea780a6dc7dc594318e79948a6fb5)
(pk 7 16 0x7d3a160a06734e29eff291dc273fe9ee6bf230ef14729c68eba2ebf64c061e9f1539f8b555c688a863084049cffa78be463ca7c06057ca595ad18621595cd7fa418c9b13a0f317868a701668b63c84e7ce1cdd1de49bacb258f9230ebd017ff3030c668a9e048ab9afd3c95d9405c45f23b3))
(br 181
(br 105
(pk 7 16 0x714752da6510b3ecef372986e609de3f33581a19dce286e6ff1fe82171d1079a3a642cc7a57a10822ff258222ae7d2d426ca9e8a67b9d433a5351abfc980f93e74f1e9a8ddcd4f1321a9e25358fc3a3735a591e966ea7a653cd684054da1a570a3bf4a545fc64737ff48c5cc3e762754f131dc11e60cc9685c4f3cdfcc988f4181)
(pk 7 14 0x1a9e2ba6592ed94cdcb69d723b01a5b99e858e2d6421ac8658a9793a531521a7bf8730fdf315bdde2fba223bfabbd95e40eca8408c16ae939839a7f35a6792e3f7c43a7fb57790e09d85))
(br 195
(br 89
(pk 5 12 0xbe9c50c54f061f214e021a156137095b2f730e5cd39080cb5f)
(br 91
(pk 5 14 0xa792f9833210707dd3ccc4d616640c31a765)
(br 117
(pk 4 7 0x43a794f4321cb2f950af3372f)
(br 101
(pk 7 17 0x433edcce6d2cb71f877a55294454716e7de091577a91f68f64050890874e2f9f22dce3a14bf67da3aef4ee723218e3b7150ae6139085373e65afbf8253a7f057318a1ad90af99964373653f995f6fa60dc2cb39874321f7afb9)
(pk 6 16 0x3f8377215ce0fba4c47f3973251badb744b0a643ca40c1b870a647507c185ce82c4a700cc406542475861d4f458af393ae76431f8973f34ebf4f)))))
(br 153
(pk 7 15 0x370fe6fead5d23b0067f3fc4753686f5acf2424c24dc72421980eead9af4d5cfa41fce4c4d666797ae9029c29a3cf91d4f5c5ceab9300b75189dcfa4bc6680dcc34224239079fe426b05377a9c48c682938a8e429dcc3438e6d1d4ee61a7ce6978fd19a773e91390b9af9ddb)
(br 124
(pk 1 1 0x5)
(br 119
(pk 6 13 0x1fee2862511e140e74244e8573194c6649ac319cc243186c8ce7d2823c72f1386b510cd498ac101)
(br 142
(pk 5 11 0x1de824211e7d950a7a168954c1ac14d10f2d71829c4ee29f1a26c7642bf2c6ac63)
(br 105
(br 91
(pk 5 10 0x9d478e2cb73ba42a7f3aad1c98e77b4f0b23c1863)
(br 89
(pk 5 11 0x5b070ca2e61fe7f3153cb40aeaff2e61f210d)
(br 87
(pk 5 9 0x1c411152114fe94d13d2aee61f0295723dac84993a9625957c3b1ed325753)
(pk 7 14 0x1a289c8383fa551d3c867501b0d3a0707dbe94145d09a3a7f792dfb05f78352e747a7f8eac7129305a7f934eba515063974a1a714636b1880a865a0c412d7a08f5b5d41064cc9757305819d4487ce635914e75e3a3937e9a22a171e4373ffc16bd0d0357ba596a61741293097375115ce48d1d06f4033da3699ad68efd9c944bfa4e74b2d84baa1))))
(pk 7 16 0x30ea18631c7f34bbbbc979b7da90ba496cd359453a7609f1d3ab390281ba553cc4e605a8c5cdce42ef35603233597ccd1ae6048a8d357313ef0598b9dbc0b1bce4eac2c0c09ccc95f353b398e82fd3c6f38340cebdef502a10ea341f5f021ce7151ce58d6bb3a4b0325bd42b992cf40930ba14243e12deb5e143c7a868f537f2f)))))))))))))
(br 94
(br 74
(br 142
(pk 5 9 0xd42ee23d389a82df99e7b2bd6cad9a71e82afb3869544da797)
(br 97
(pk 5 9 0x1385c163a13a6dc5a8699c67054fa0bf89cce47)
(br 181
(pk 6 13 0x6a0a496d711ac20bfb0944285c557b61416aeae24c2c62ce3e48751606fb052755e2a676d31e28610d05fd46b62a4f3c7fa1b3daa7)
(pk 7 16 0x3aafa75b45d09cfbb7b2925d62cf60faca754ebdcf1fee27b21c783b3c4b68034e023b6d9d13a7c263c2c0b098f436def25b32198e6b07e136833075b1345a25af030963ecc2ebe543abe4239e424757a7f828bfeea0f2e896da70682b3b697cf44e23bf8b93))))
(br 152
(br 99
(pk 6 15 0x7098f0974e2b01158f3889c173f17ceb593a267b3f91e2299599ab4bf7808ee2777e68d73873bd4e4209cd3340d98f9d9fae9ec73abd3b34049ba811358ee0af45240a4d)
(br 97
(pk 6 15 0x5b078a90cb68265a214267b83c54d10310c4c27bc1e739a43b69ce700f86aff822f7553fd38bd96d84ff91585e2b0d49)
(br 96
(pk 5 11 0x135f32140a15b8b0affafc9e6891b8b3f014ebe2b66bfcbe770b31b9a792f)
(br 109
(pk 5 11 0x7a976091281e7e688983dce097515e343b6ae70f49ba8707f251cd3d0335bf)
(br 181
(pk 6 11 0x1486fee94eec9d13aa86ca06432504f4dc53a7b12a3dd443e2755b7da710d1e4da717b5)
(br 195
(pk 6 11 0x7107be29cfe0f9d13a9d94a2550a55bd3cef18f431de345be1a765e7011994da7134ff58c12320e9d4e7b75)
(pk 7 19 0x1baeb05e064c3c784cf68242ea250ea276cf5ea09db759e97f38244c0d12abc3d13e225299a41fa7289a9fc0689e9ff40e750c04f7a09fd1f0ef29449a22aba4e89bed3bac1357a741f21db65034e0d768fe4ab1b3f2f0f1e07329574e7fe7039c5d9ba26336d83994119f3a7751b)))))))
(br 172
(br 97
(pk 6 12 0x717a869d47f89758cf84c22af5289a8549425388f69945391e9d1528e6993a8a33eef1d4cabe087015e492829f7f)
(br 181
(pk 7 19 0xbfc9feb6e3ed338bc2e4e0edeefb08189c7b5f73e7863d5e4c462049c4f97f214ce2f2fedcd43610f252bdf39cfcda87596894aadf12d994e84da8ded38e59de81e257599d63e714ebae3a4e5100e7673ead32aa72893bcef69f0d5c7685c9c0bf89fb3cfe21bab8f35b0ac9de83c1)
(br 96
(pk 7 17 0x61a2f2709415b3396c353e675f2f81098f0bccf3a30df33a0f39cdfe01b1cff0bc9da89a13b5358ac4de8e1f2535dc39a06d851f7c14e4ce7f8ed04ee14d3e023617417381f090bbfccefe0533f11ad9)
(br 83
(pk 6 12 0x2a9f0941104ac5eda04c9dee29d738bd0c01e7053d1799c27ba5c3ccda014fe17b03eac65147b0a8a173985d54255f04e7677f)
(br 92
(pk 6 12 0x1c7e6cfd3f1c74373e236170706c2e0611d19455ff1743e9e2b8c11b105e2b8e102f2ec0c3f7501aa85d905e74410be10d97fc3ed770eaecfe7)
(br 87
(pk 7 14 0x38a1905d5ce2a93f82f51ea0f9d59f24abc74284ace1751e6b41c3a514e0d273380a0e1139e5cca6827a9eaf904f57ce855f38a9f13e13b2f80a7c145c2fb571cd2faa989d80cce620b842eff1ea553e0d6d55c21705cf6aa87cef7)
(br 77
(pk 6 16 0x699d3e862bce53a255d3fcd50c3b353fce5d4ac67582e29c648f0d15714e02f577a087275cfcc6ac45eb7c359fe9cd47b178d015f338c76b8e1)
(pk 7 17 0x2ae0de44d3206c384b098978cb6b0bfdcc34410621974d505386a653a087731b615f188a9cc069f4e87155f0af389ae2646cafc2f276072ba124d99b6cf33a75f01af8564e64ede4714cc13dc9f411a47068c4d67b8699deddef923dcca6829f5f188b97f084d20b98db083e1cc217273ff8f81))))))))
(br 182
(br 153
(pk 4 9 0x1cfd4cf7cff13818bcf907314bdb21)
(br 97
(pk 4 8 0xd5b351ecfc344e6aff3395)
(br 161
(pk 3 6 0x1d65ae6cf433d)
(pk 7 16 0x327ae61a715b4b7b11327adace03653d7b36acc7c90b86ce43b3df79cc3df0bf23352d27737f97c0d1fab88ba2cd1dcff3debd6f17d3207af5bf8e7f8d9cb39513a34be8f4eb28cc1faf39071b4662bb2fe990b78a9aa1bc94b7cf45f3c5fcf02f0b8acf6d49b39be067f95bf3f47f8343679eb987824b4595ccf46cc97c4d2faa81eaee6179f26234adb))))
(br 192
(br 177
(pk 6 16 0xef015181a2347aa3b3d46af5f0ad965c0c493af66794a1b77addfb08ef9d3aabd9e1ee746612aa2b47a75d16c057fc57dabb995)
(br 133
(pk 2 3 0xb6cf55)
(br 91
(pk 6 11 0x2f8ce5503e6c9d1e19b3cf2a019e8d9fe716781953db4e8ccf155971732b7ec233f333acf0d6153)
(pk 7 16 0x6afd11149f3dbd56f2fc3ddfa5f36fe78ce1233f784ed1431de54f53fcca6344d83658f062e626d8a94f883ffa53d57f9bcd939eab64f5e27556ae2685ceb9ec8ff031a8567b179e819ae69ab33b9f780da67f9ec711b0bbd1907d9d3bd47acf94c674e7b7e979d))))
(br 177
(pk 7 15 0x5bc55e25f82dbc3617cf65640ccaea04b9d9bbc3606ce7340676436c1bd63af69d60efc7abbe7dd6bffd068ad9c6a2ad5d7e1b26c28eb48c259f9d418adb48699e5e747b411eca33d99037f9d4e4ba7a809dcebd09d065dcd843f9ad531437361b7b2994e3b1f83f30bd4d5c17bc050488bd038f)
(br 197
(pk 6 12 0x1ec783c7a278ae384633657af1fe784f23175a83624ea4f86c252e348674c25b69aee5d06e75e94f896d665d1d4bab788aaf177298e79ed9)
(br 142
(br 97
(pk 5 11 0x48caa7c3176e6d9ee255a6ca7bea655541678221e650deb)
(pk 7 16 0x31259f23713513a77f7654f5a682cf3bd6f5b417764e99879c45bd6751b156bc2e0cf3aef35ca83d06de75158d96bceb9e1d73ea396f13e7d9eceb3c6d51cea82d31144f09f3fbb158ebd51c5a229d4cecc9d67aa9242f65555473d9d4b433e6ac7c0ed69cd3d41208ecce17179ea2ee3ad31881e227e7ab60f33beceec62760ba1eb1882b2b5bf))
(pk 7 13 0x7de4e428275c1f5f87a1b29aff34d581c7b8984d42ecf17d1b5ff0b57ff3d95e8180931e36ba3da3175d6121e5a0ef22aed994c6ce81b3f92584674ebd6d12ea3d20a8c0e3d3a0f08a565c7a7bf133)))))))))
(br 74
(br 97
(br 99
(pk 4 9 0x5db85849e9240a176b6d0d)
(br 92
(pk 5 13 0x2d52dc1424d6069c8e99094902e9dc73726f89fe404f726c939f89206470d)
(br 96
(pk 5 10 0x143a82bc88e4e0ad8c90b93aa9a8186cb096d)
(br 87
(pk 6 13 0x4b79370c9794c682424ce3845fe9f01b8e3bdf0a81a08f32c25a7c55e41b50750652f28feb3214520f808a82afaeacd45c37daca4e47)
(pk 7 21 0x65756061cb89ddc7cf7b652791d4dcf214240c6dc6ea2c23b3dd1dda01dcf918c1d1d5f01964b610b4f877daa30947405d454cbca3c1a5d88fa9556a187495de4df6ba3a3a7b945d24e472f84dd43b9ab701f1c76088d)))))
(br 96
(br 142
(pk 7 13 0x1ac6b035f6482814d4ff046ba67f9542e3dfac797d8fecf268f42ed452dbc4c69cfee94f20206c6fc7b9fc4d09a1fdad1d5f5daa623a832d8bb319fba5010bb5afb387e4d6f577e3be50d)
(pk 7 17 0x4c962e4e1367f9a1acf090fdda380adcb0eb317f5f6d2796177ec2170faca5f4057e171f939ceaef9f2c7257a75d1c2e72e2da55297477fbf261a164b5f1229057470d0be1757903))
(br 99
(pk 7 16 0x130b091eada70ffcca4242c9c08244fbc7f0b13cd0d0c42804a52ef873cc19aee177fe31f8cdfed304e23cc09f2f4fe16611adc52b79d46252755befc96cfda60a7f3fc5cf4359)
(br 95
(pk 7 13 0x1557cfe523ac9c285d54aa0898ed5f13894d11b661442815a8d5380edd1e66a8aa25317f5fdb7e353132beb30b8697f69dcda0b9ac9ca4987b54a4389cd458684e1258486c3)
(br 91
(pk 6 15 0x123971c25b9e40ccb88f46a7975b8f311ca46aaa8e938448e9e4a78f9ac6ec414b3ffdf1dfc0c4b6e4d17)
(br 89
(pk 7 18 0x1b85c75b6a85015b48f6f54da7a1f146dbbc853816c3a7f1eaf9fd950c2cb6d1038f091969f5b3db2bc9eba9ac298b681389bfe6a98bd368d3aa4cc4f5fc2cf5bedefc4799a4e167a26b2b70f57cbf93564dd4f91e5c78614c43425b7099)
(br 85
(pk 6 15 0x3a9ae2af20c525173149aefc84d46f84f2430b0fe4f099e7116277e17ec2722cffff2e2e6c453606653bd04ebeff14be5aaa8c90bed1e67bfb13ab11da2663ae286fe6b17)
(br 87
(pk 7 15 0x23a14acae6bedf68424e1708a45d373a9694313034e552d2e3a15f11c5c175a393b886b2b3f13a0828ded1c84d626f1de99a71f51699a682e3f1d3348edf5dc1f6990ed6506fea159708dc15ebc82e7905cf539578989ad94359)
(br 93
(pk 7 17 0x323754854cbc81e5df18b69aef92127099c81990b3126cf4da7ae942e3b989979016bf9ada66af78c97cce6bbdcc2ede23ccba5aa0fc1334e41d1d0b6d42523fd94659a410b71d0cf264e399fdbd6daa3255078185bd6def0623cdb997a2ada842e9efc13152bc267b9b7c285c7ca90d210b0908ba2e3eddeb68f50b353e1)
(pk 6 16 0x2d2cd71474aabf1f1608cfc27fcb111618a74ef07ecd92a37ed1d7fb34e42edcaae9467b282ed6a305648539fb708b8ff1c6e4275238eae2ca7))))))))))
(br 92
(br 70
(br 166
(pk 6 14 0x4eebffa3a1771c96173574b1586d47169d49a277ecba2b09b7f94757fe862a9345c981a7f26b3f3b99434144c4fff951ccfcfe6bff9cbd10d2f71dcf84171f65c1dd53f92e5ee389)
(br 106
(pk 6 9 0x28c069767d7f901976757ce6c7d70469f1b7f92614afd2e1b27ff86bdd165155a9357c652b5ddde9d1349cf)
(br 109
(pk 7 14 0x2fc16243eb85c0e745a4777eb869a8ec08c7d74920a5ba45c6c2e84d54c62f164c2222744eab574a7a22f0e1dd8749b9e1aa4b2ffe4bb7a2162cd8b3dc8236ebff17f103ebb25ae5b3d8f6ca722f5b64a09d2aea48e953a3b208da4819345b414913498d6b319aeba23697e24b2d29d258ed3a792be26b5e7)
(br 97
(pk 5 9 0x65503e7327143309ca3a1704876cbfe028e894e43092f)
(br 95
(pk 4 10 0x2eca52924e127444a6467f138d71)
(br 117
(pk 5 9 0x26b66b067f175c67426ef0159b0ada74bc1b13615b04ddd8db0ada7e7)
(br 138
(pk 4 10 0x13a48c0495cc8bd1d296b1d9ceef29c3)
(br 101
(pk 7 15 0x4ba5aa1e8b25fe6584cd6bac232a1b24bac2b7ce64a613129ccf0c929dd174a86e3e9cc9263a74a135b03e96b7ce6538b7ce8e878b47320d93aa021ca22994b10ba4e8e8183989329e1919d2818eccbf84d774e93abb83e4ecbce643e6a85e584b5)
(pk 7 16 0x156fc7f8ec0e364caa6b35039d0386b72e94234935cf154d6926a864b35431b105d2d531354327ce74a0f6412288bfc90924059f848ffc49f55ff09aac7262ff988493b6359894bff2e84824bafd0b135fe7f3a2fd697a2879e34c9bbd3abf288bfcfca71f021cb655c43489adfcb0cd9692d5e759e00b1c985a39756c06aa4a187e72094d2cb4974d4d662ca7)))))))))
(br 46
(pk 7 19 0x4b33f3f65663ed5c4bcb134fc02f13ac6cfcfc4d86128bf1cb4b984c95d042dc70d10dee5fa2078bc15c7d1facb9fbf5c3496cc4fd7effff6e2fd9566cf4886e5826cf41370d8b9349be71b8c7e12a59d52ed3a11b7e6e7134e74d8ddffe7e2c609b3c5d665d1741eee14b09c1148b4905d4e1b2c218b933926830185d9)
(br 122
(pk 4 6 0x5a40a2fbf0d91e0a2e9d)
(br 142
(pk 7 15 0x26268e6e55c0f8d6ab34c5247513951d9e26967f2b492ba6c13aaad292919a8584db8784b67b89ee95d7cc59a9238a74b35314db8efe1594490e3b1217f5507755a8c44d242b9cce4d)
(br 62
(br 166
(pk 7 15 0x33c5abf9f8bebed98cf7e5597866793f07e6abe825769df8a65d3c326168e33679297461072567f4a2e91d38a2625d7f19e429c2bb0a5e47942e05c9f98c791f9e7d082c5550c36ccce5f17617386255c5c1499342d07e11a589)
(br 182
(pk 7 14 0x17422929fa8238b66975fa5e789d6bb571c4f6c37e3bb97a6822e86716440bc12e9c9faaa4eef2eeae4cbf6ae9741131609c94279d5decd2ed7012dfa7288ce5bbd04bacf2d04ecb25bfe79482ca11f395de3e58caba63f0b9d1b)
(br 91
(pk 4 6 0x34e58c29f85eae7365cf09)
(br 161
(pk 6 11 0x9cd4cfdfc2b3c7315774e10b855ff2659b0b99c51202e1b3f0bb2a724622870d11e5ccf052b)
(br 175
(pk 6 11 0x350bc2e0b232999e0e9d0b2983c124c12715662d2abdb51a702e530b2f05a7652d8d0595a8fa5)
(pk 7 16 0x189ff0a5c364c5d0ebf518dd0d8acd69108c1d2e1e24555cc71736bbf94aa37ec6ba8daba98ff1682d975705145a98d1c1171f28890dadfefe59cd2ed5d7fd0c989d9602dc94afdcb2e89e3fca65d13f9185b635734affe10983a5ad96d9ff371121fca55d29b2e7a7))))))
(br 38
(pk 6 14 0xffd4bf8ad54654db51058bbc84a57d84a26a970bc8c293a853dcce2b0b863f11c2ec5a0ed7ca4299c562b82d0a865ffaa1a4c240a2bca4d)
(pk 7 15 0x145a4d39875222a8e12179f9e3f73163f4427553b69857e88bce6755f1998850bffc41179cf3e7104e495c38b45d0b4b0a26e539845479c9f5d3a160944cf444d2b17a779f389d3a2f050bffc02df130b43f45a8ff2f89a7d03c9a750d9efcaa72f44624ef5134280a4d6539fd12f10a1b3e103f9703f74a0a128711ecc7d0fd1739317)))))))
(br 96
(br 190
(pk 6 12 0x265aa8e1619b452615965731d29726059dc767ba71752cd608d73406aae4c2f51a3bd2836082fe77fef4735fe79b4482cd5fafa8d3e620b4d5a2aa4dcdcf9e0d89)
(br 142
(br 181
(pk 6 13 0x9c0592793504d339307a7d04a67385db912bc2e82b616ffcc53e144af94af029e42e05de414a571aa4e58147f4fbc94ab653cf)
(pk 7 13 0x2aafae6a4c13adceb25234ae4135c281e25ba4d6f60f075ca6c9e93fd749723aaf2271fb829ff50720b3d9437ac9f67a752c6b790f738580edcb8649fefdb44042c01559d1221b5e11cb6579050bab79ef559a1a98cfe2f14a2953e636f5f0b9f66338ba5e821606550a4d))
(br 182
(br 169
(pk 6 13 0x2ea5af81d9390e833c84e0dc42f35cc3e574ce0f7c3c81e6857758d1b0bea746ff8bcf93ec0f3f60f7cb8bafd593c210e86b340e5c9616e919cc4ed2e33dfbf)
(br 66
(pk 6 17 0x5fa743588aa3cb0ae688179a8ad88df3f9a32c2a8be5ce8d031745c88046a974677c2c9b08663e2fcd3fdf5889ae17344e48bf3f85e74e4b246c2f0b3ff493a26521b6d67)
(br 152
(pk 5 8 0xba523b48a5cbf7e5fa45d21a9c1b2debaef13612f)
(br 153
(pk 4 9 0x1cc5e1fc5ef35e7d9ce083cce7b)
(br 161
(pk 5 12 0x4e55749a8b8ece59b2e25badb5a20dcc797f098d)
(br 171
(pk 4 6 0xe673bf96eb2fd9a432e67)
(pk 7 19 0x79030751594372d460e65d916503979affd6f11eebfce6bff7599c68c4418b815b11358085de5ce599c6c66bccbce99e25c9d9af2037d89766bc97c31f036eb51afc65df8368da5cd6aa177905d9799cdb59588ddc3f9f65573656af2077ee32ccc061f0bffabf519ce799d2e07de031fde4bfde1a0311c767f51439689e5cd3a671b5d4b93)))))))
(br 198
(br 152
(pk 5 7 0x27482b7846f46dbff0ed7e7b939fcbf0d9793)
(pk 7 15 0x7f9cb9e68fe773a1b0c4d769b5fcda0ee6022bbf7e0ae74361ddfaf97904857ed85c05e5d9a828465a6743635bf19adcb9b4bf288d8bdccf44560c96b7e17438dadd51a949796dcdf0d4253f565c1ff545e56317f471b4e8d13e0b545e4eaf4caf7a21a37840e0fa7ca5040a9f2ea08da5c17ed1db9f476d217e17f0bef66297bf0925c2708686cbbff93))
(pk 7 16 0x2f97ed8984d05fc1a5a4febe58ffabdc6a269fc26939a84ad39a324357cbc6c7abf826b49cf3fcd154d626fe2b6698939d8bcb6cd5f177e1335172a9d69193095b3566aa3cb89765236134bac744d462522db73437485232d6f136d17bf8cd0197cc1625d93dd17cb135cc6c68242f053fd9b2c9f4b0f51adcb9d66a2f3a30afc36e64fff)))))
(br 152
(br 97
(pk 6 14 0xe286d1e91ba186e2a5bea0e321e379672fe1dba52c517f278e8270c07c3b62a96ce21413cf5896e3c3359c8e5de9cc99e461a2793b9966b5)
(br 195
(pk 6 12 0x54b1f3baa9fe7b8a8e64c5eaf71b974c8a97bfaf8c89cffd20c31077f10dfdee431f5dc702262fe31e9670be3b9a31338eef92199f99d0c86bed18f05ad3862a9626b2b73b)
(br 181
(pk 7 13 0x864b219dcbdfc4799eecdce3ea1ee9d85f6eb1f698c56ca1cecb62a8e99134f26fd21ba93583cf6962b671a226815b5db2af8dcb32b77971dc46e8f714b09fc79b898aa73da94cb5)
(pk 7 15 0x1de48cfe9c4e7f4e8aa5bbcbc0e96ce25a7778aa0b53bc4b1a726bb8ad0c55179aa7967b94904d7ac6a7f5bca43b443bc3dd67d96bf251e2949b21893bdcd44b4e6a519d137fef2133d594a55b0732b75b86dc44d94bada60eb65b07cd8f07f8bdfc9ad84d71cd69f4e1))))
(br 156
(pk 7 15 0x362ab613ebff2c0866a1769777d7479636139fe58565a0f2f3affcbbad90b2bdc4d844e9d80a8c319d3cb9bf9cddf7cbeaaf52101c25b1311c9c13af155477fef32e2889b0b297c081bdebe02ff3bb70a31df6feedfab6360ff01af07d020c5f66821b9626f22575)
(br 66
(br 70
(pk 7 18 0x35989d9ee315fda07766cb1ad55a77f6b8fb88101dc2a7dd2023b5575739315004564c54dac354a6f904020636c20ecc6fd8594294e6b50a457cfcc5f7b9a8775b43373e2b0c11f3a631cd4bc680ddf45167a1dfaf87606beea53379663473917a631a9d8ee217b937f01ab24d7a72d9a3ba0811893ab7cbdd9)
(br 198
(pk 7 14 0x17e1a3b19ed4f7689d29094a75888b8b4a8a0fd7c6d0b94b5e0fc9b2b981fb3c6bd16e0bf97a6098d9ed7ff35ce040b1cb5f353b97e6b135b8217e26427ccb08d925a4ecc3aef2173bdc626a1b061d9498ba462526efe1dc9ffa2066a159)
(br 46
(pk 6 13 0x14d2cc5756e62ff1d318c8dcead84e40801dfb2b30d610276069c5739b9cb3c72e77c08e6c938a6bd299cee421521af9a86c9afa7343296ee29d17)
(br 38
(br 153
(pk 4 6 0x3f8b8350f8e208d0bb2b705)
(pk 7 20 0x1ab22d2bd224d51d3a06189d8bcce7206bfb41f2505fd2371f1db88c49819a99a669d8bc84cfb594eb2a18d97db4d42696dadc5c1ee6e7c9642efe1a86dab6033e6ed96dc2ebe06762387f6476b607d3660b83617030532d4526a1773bf9d285ca4f93fb38842f6c173f91c6ae52b75be9e3826c47cd74af718a4551d9ee24eaa3ad8553b66dc285f3f))
(br 153
(pk 5 10 0x99f34343b41689084c5c33df2a9ee670282420eef8b82b2b7)
(br 195
(pk 7 16 0x1b8676790c03c733b77a3b4d1cd0c52303a7cce6e839a3d9dd540955ee71de88564642a33a19b9eeabb79c6d66a38d10b92df1bb8fcc08c4bcf0aedcb4335a65a04be8696f7e70f719f385e3b86d9f533cdce974fbc3b9ce5b0469d23b5783)
(br 54
(pk 6 11 0x2e0b8290869941735a8a4f72a8bb2bf8f773a1be447019aa090f48fe1a423dc379a2f3b)
(br 83
(pk 6 16 0x496eb31653538a2f3dcce3b00887608c4292bb2359a994a27b35e39c92d7db8c93b193582e6086c7cd79b15495d7f9b28b294b7730b7e2917)
(pk 7 14 0xdaf447b1d8762e537c3466cb431306b2cf79a86b6837e2939b4c08ece69623bf8b84d95b4522e1adf8e0634d88cf9a7ba0867529ad68e06b67bb2aa9d9a80d51db4d428339881353b078a6a04865ad9786a2fe381be433b8e762f239ce675b217b9fae47bae8edbc77a20631266a146d9)))))))))
(br 70
(br 124
(pk 6 11 0x1c09ee3b80cfecd15b51b3796352e93e7f93974d5ff3c13bfb344ecdcf3517e3ffecfa5df3dd46ade58561)
(br 198
(br 166
(pk 7 15 0x3dc39b5fbf30cc65db3f05e7bd985ea3b3c0b8fb2ec78a3eade17be6badb3b4dabe6286a2838cb3d0efd843b290761737f0d4b930986ade65e89aee602945da59e4c5299b79a626bfbe9ae5bf9d793f017659fafe5d8a28567eb4d472220c23bab1bfa5c2869927ff85e0ba5d5767ee27d7)
(br 196
(pk 7 14 0x19e20836a15703a7c19386cfcc427ccb69704ee636d4f67ba0ada5c0d813f9ef3e4c0e7f5b410d4b8af0f3e1cdf0d4bf3e7ed0c4827db4c76c21caf046d13c52eb1dc4f64fb4d05fc985)
(br 106
(pk 7 19 0x1ed7ebb98adb6a5c51bd4f526c31b69f46c3b3ddb4d73498c5e2b970d6fc677e580c67f8575effc9c5e271b067a93b0e9f145ec555cdc47cb0e6b514563ebe77039ec7fec3a63b9f69d1d67e5148c47538d9cd5f7c7d86d84e7352e763558f98b8a5dee4c4e86c0ee3ac3bcd945041da77ebf2c27af0a2d4f77b294f97504af0da7d070937f)
(br 104
(br 176
(pk 6 11 0x5529350a5ced4f6356d3dd63e0323337c4e0eeb3588e64d473c8acc8f839982b69f97)
(pk 7 14 0x31a8e915aead83914b82b1ddf3dcbfd230c36d077382b61df1d28b50d419dae9fa3b9f263dc178eecfdb5041af86a0cc456be23262ff9c4ca3225fa7ccaa3a445149abb74b9b8f8109a445f03df830115b597964b1946b77e3564965d294052e65041747d5b06f1558c38032d6d8afb9931b))
(pk 7 16 0x6681dfbed2ed328a3a2f6a2faead68e3bcb1774ea465e7a7cf634dabcc6aae6be555d3da7d049bf87f972756cbc624df2475041b7c91c6a1febfeaf3996be839a1ca09309f79dc96e70fbaa1a1d7c73968277cf06d669d5f978109c567f809ab9c22aee656ecd45967b099ecf8a975baa62f7)))))
(br 106
(br 166
(pk 6 14 0x71bf613dcff7f0279359a59d97d0d9ab1f289dc4b7fe907b943ad317c74563b2604f51ba49e1288eed457934b1704cbc26fe0f5477fe07522b97)
(br 194
(pk 5 8 0x9f9572946bcc520f7d2e2de765294a5c193)
(br 178
(pk 7 15 0x1c764afaefecd0ff1d15b509badea760ac76f566cb3ddf619f8eedacd3dcfe9e582d4e524c6252ba3b9fa8d8375fc567b85d48c319fd3944ee5d985c522a6b3597259fca228bacd4576fb4b9d87)
(pk 7 16 0xc5b5d20bd68e7f8dacdb538ee33cec5e627cbf90cbf35c127975f05e9c843b8e9a84236977e8fb0719bf4a5be9367e683485efca611d4e972f3118c10b8ee7c8db1cbe8d6fcbe6e908b40d777dbf662ecbb8fb9fea698875662a5d91104560e5f4567d9f4e4af8dd47))))
(br 104
(br 114
(pk 5 8 0xfb231cb8e6e9f6d4cf55391da469f0200b4f9de8ed)
(br 97
(pk 7 13 0xda43074e759ee1e1b61b7c220994f83433734d1d4f87839b49c28a8a4d7dce0c04572ce5a8970cc90767e4e470cd5758aca206e93dc7607c56be770091c510b1a5a3abe022b6b23)
(pk 7 15 0x2189a44eec4d2231cb5bc86919f22b324d7ce1238ed517df0ff9668b27bb68dd1325c7e3a25bd6199d308edf64b8fa59edf24e622b28b52199353dc8e273505f2c64acda2660bb064b44d6af06674d63e4ae358e8d48e7b83b68a8f486b03918b584d3197383365f6a539679bba4e3e07234e6d288bfcb50cc1d237f9679ee4ee3e6a5247288ebcfd881)))
(br 95
(pk 5 10 0xc3a3230b5beb69f4bd5077351acd2b3111d67f7cf6629f4b9fef9)
(br 93
(pk 7 14 0x7fa7cbfee8f2c36c2ffc01be7f0a97f2c85de4bcfcd17b8f39b92caec017faf9dca256579b9fc15e74eb3c6ce77137c2008adfb1348d7cb3dbe403f345e06367b64e601a7cdd9e86d101710e4ff54f901965f71e79b1d)
(br 81
(pk 5 9 0x38afb0a7c77022477d0cc9970bd938e72f9)
(pk 7 15 0x258dd2cf936626fc51a0f18c0f9fea24e3257d71ddc51d3e42fa757eba3a66983e678e510a237caf370dcf0d697d33934f9e5c741badc360f899c94e1b0be4bdfdcc4e7f48c6ae65ce71cc456e77f2cbc7f1375e2b7311464df1f22b474a6827c54b8398cbcd2bc2895e7f5fb34bf3e6e79c4b3614b06a3abfe73c4c735cdb865fecd5f2fa633e7a53b81))))))))
(br 198
(br 46
(pk 3 4 0x6e521acd)
(br 30
(pk 5 11 0x5a59f94bff0dcbcd55e3b4b4b8c78fb2be25d3a6e2667e91399ced1d09b5cd)
(br 114
(pk 4 9 0x29ce4c74a374b6a3b1705becd0d)
(pk 7 15 0x5d1785e4f3a822906cd53e4cfd3d89a0a584cc8d9a93a7b4b0d91f9c5c339ab698dbc3582a34fad988c5be781b108eefe86be9706cba9798f5d97e1b4fa9482bf6c98d42e1b478302d6d646b858c5a673c91a8e27389f6eb35268e55c822d131aa5dd1c2fea5b1342c88d693349b20d5312ab3d399e2617656f5e072c3754757ad2ffde881ce85))))
(br 46
(br 104
(pk 6 12 0x43776b76f0ecd4f63d9315d5f9da28f1d2f475ff2fadfcc78ce0f67e2f27556d14adba4d467e18d4808ac8f2e63c78e076544d578e128ec7d708dbf3)
(pk 7 17 0x192919236ae97413b96054d5dbc6acf9178ef57e768bd1018d2e726b2dd6673acd6f8111c961ac4f90d6fd58c323199221d971ba38b2c4316333f9b48dfadc68d697d5c55c4f09d819993cdafae0f9a813a53f5925d48d84d468b1fcfc5dc63026ac9c029f972e013ae5d3e2fca0f604d5cbbe7703e392c235b17b087206ff3))
(br 38
(br 124
(pk 5 9 0xc4366aaf96cf370ca5c7f48c14ef8e6a7b81ed)
(br 68
(pk 6 11 0x74afad992de1d8af3aa3ed68a1a3c97033214a954d1dfc4e6b431598a7c0d9f91c4e41031db349dfc5f52b5105dac7ecd8495c4af2e47dbc7)
(br 50
(pk 6 11 0xe95f5b436d39e73fda232322f0ba63e32ac6abaee3207318d171036a32be066af9052b24f74abbfad81f485)
(br 58
(pk 7 17 0x175f13b3531cb8c46d05d3acb8e9c199d2e420e3a7030b54d6973133e6af89c69d8d590eeac215f5dc7f66adb54a0a655e46e2142e427138b04ec6d74cc6ff1c4286ebe642b3e6bf8cd02bfaf989d8699c2ee6b44e32ef925c8e5f4749c6442e286a57f0ed6e46f7)
(br 42
(br 95
(pk 5 8 0x10e3a91938d364e25109c369a95fcf91fdde4e9b)
(br 79
(pk 5 11 0x3441414aeb88b8659a761717850348c9b7f08e919f149b97)
(pk 7 16 0xf9262da7f868ff0525d7d9a621ace0fe590cedcd0d4e3180c2e64621ace43a4319cff5f5d58f9233846d858e8867c93115a75f0d20989386db21918861471f198242e214274bf1ce2c8b93a5e38e6e15fe37e79762fce2b8f83e062f2885d39082ea4688271e066563e15c4a39aa50ddfe7c94dbf858f9f7b78e47)))
(br 30
(pk 7 12 0x273fd5464fb28c8c5f528ad852ed44b8ec5787563e470ec6ac96cd65ce931bab1fbd21ad9d2397159891c5c4e6a31351a9fe7b9acc78fa5d95f1952275391d862b3587f9ba73297e911f2dae685)
(br 62
(br 89
(pk 7 12 0x321a3f9886ad8f24473582288681b7471596511061a4fb3d88edaca701b17a76acb1585c0dd38746a61973fa10fb4e7b23d2e2b3581ade1d3392e96e24b9a9899d43a07cc4a2dccedcd)
(pk 7 15 0x424e2e7f8a2a4be1aa51492dd2c7b4ca24235356da374ea50576d110cb6129e1d58f89d44bcff7f1fc0626c3a43356899c64a5756dd7c5c4e7f3fe63e919711aba69a38037cb582ec2f33b89452cc9f7b45133867c3bd331aeaf347c90b9881db1488743db52717f4a7cd662022626bc3a96ce14a5c5fd29f3398bf8d62b0d311781ac7cfbda47))
(br 106
(br 169
(pk 5 8 0x27356675f21139b997133e689b48cc487a462f9)
(pk 7 13 0xf7018a5fe7ba5bf8a505f22747a5cf8bd2432999abe976e061ab7f0b4d598f1f031ab8cb83b69f1bab26d947c69978657e9c792434232d5cdd67233b09791975943376afd2317c8dc0c6758f81bf54b99cecf93ff15f5f36632f99031785d376538766bde3284377f039621a5bf83b4e8a9ba181c7a70ed9c136ec206d46585f79aa5))
(pk 5 7 0x975be70b5ab9c52a4e435f5d230bcfe47353a5b56c766ad917)))))))))
(br 30
(br 117
(pk 7 16 0x6127678c2763b9ab71783664a6c22f13ebec93ad3e07bb9f3a2fb2d7d3ecf52a46e6154b25f3b3c6d84097732c2d496014e8065f38cd2940d9ba222f239f8a961b39f3c9c033ae88cbf1cf7)
(br 97
(pk 7 17 0x33837515b338c60e97ce64011dc639188584919dc87413a4a91e57f9c944ce869c55323193e69a85ecd159391c5148cce6b2133f0c617dd58aca40ba49652d402522908a4651391791c5c3726322f6d1db58ace3e513ac29d485287318bccf485)
(br 67
(pk 5 8 0x17da97c6b1d190e76334a45ed11147b9aca4c591b61)
(br 77
(pk 7 15 0xed7c475ff613445d5f50c98c8a325d2a5767b5712b8ac0545431dc5edc675b657c4e1db9d98bc8e43779b944cb561e38652c96c967149c8cb9b3f482bc732be8e97c6c6e8ed9b09d8e3f30bf1fc79665a85)
(br 127
(pk 7 12 0x7c535ad9a2770d5579ad8b88e344ce0c953717b555e39ee0aa4736707b37e62e2f036111799520ad4260a64efbc4ae3b4b6d398222f3955359b87b6b1c511cd61717f39bede381)
(pk 7 15 0x1adfe98c2ad341579bbd2aada6a1fe9cba7b0b9a9d95eda18c345382e3bb3f4814b565d998382f52ce1edadce6e58f9b83a597a633fc714f66277da04671ec072e97ef6ef52a633fd3d51fe919ad89d8761d83b337eb583ed1791c0a62d45797ade7f9bb9c250dadee7373bcbc7))))))
(br 54
(br 68
(pk 7 17 0xaa088757fce37f4421e69651375f29e3b898bf84ef49fe962a9cc50c1993dc52428eaee55c15e63923fd2df1588e0665a96d0cc8d5235d58ecfe48cfe2b358191f8f2e1cb997a7c2f43326e7643321df1e5cf93dcbeeb430b993721aa9948e5daed)
(br 58
(pk 6 14 0x1ce0a0671316d21475f24770c948c5d9a8627070b89d94b036d0b2e7331158681f8abb9d2c1b9988ac3538652c2a10190cb8e6da6e1734ec4bb73296f7)
(br 124
(pk 4 8 0xfe9737e3cb0300d9b2e6a0ae7b4f7)
(br 162
(pk 7 16 0x452ae3fc3d6a9d8bdd26b7f4b8fb1f67782022be2b35a19d8ee2ff36a1693f2697cd8f37e38185f989aceaee06efdc96ae0c35e9e635be0ba9dd2befe554b9575f129cfabf1e3c6ae2a2f4bba4d623a73564e3818539a0b717)
(br 166
(pk 7 16 0x1ccbc731582df31321ba0fdf337e39aab6dfc2d4470befe641415be4e23b57117e905c657d573174aeeb3159d8a45ed31dba44b0cb7aa3bff3524652e24d0dee43144da9cfe3f8ee0b233511f8f2e09e5cd5878e7b8d)
(br 190
(pk 7 16 0x1e759ab1b0fe7b8ecba9cd47b8ecd73c4d95f309c41e267b97595f430c2a3e64ccb5cd1393e2a4d7cd65c4b8dbd5473a0dafd774ea5d856c47dcd23043855fa43d54b567e6ac777c64679971e95f317f0a59f7c9cc88ed4aab62b35b3d0e5c77c712e4cc851a82b99efde5b43711f47f339e6b8c9a853a4c79c1170d)
(br 142
(pk 7 15 0x239a9ee74afb3d6cbc0d97a5c9b25c9a742f3fd9ad4471a8298f49eecfc3a351d938d52311c5c47c9f8765d48c3b47dab93f28cf74b877d217265a163a0279d8bd2e7bed354eb3cc4374c624bb71296688ed4da4e35175f9d89cd5eefb)
(pk 6 14 0x1a601979d8eb269d67b51d6553a3558f856a2d3e3cb9ee11de623f4810e992bf4fd27fa19abbb06678ed6ef9ee2aa8b4d3a154e839717))))))))
(br 142
(br 124
(pk 5 12 0x36fd07cb5b7580dcb4faa938117b24ba008ee5b9e463bff15059b2fc7)
(br 106
(pk 7 18 0x3dcc5445ff834701b7790a956d2e766a6e3b8347e3bd1031b80cc48f4b63939b88f4742e827d9f23b64a7f7563d9c5d65d69bf85c71d92da75975c563e42d37f3e476cea50c4466f6c6eaa62170fb6fe4dd4ab663c791e7e19cec63d26a3fc7ffb49cce76e9350d1c630bcdd9a5d0b8e392bf15be91899df26b87455c4cf45b4ee0bfd1e9034b3f5db4f922f7a27f26a9b)
(br 62
(br 108
(br 123
(pk 5 12 0xec66ad1cf8a4eb792c5729b25235ff0233a46f9)
(pk 7 15 0x42be2f002c9529ad3ad88e016748c9f779bb9cffe26a1789112d7a7d7dce0deb01c8c08fe7f8eecf6607f48d7cb277781131390b4ff14239ae6804763bb3cb86b0d6bab174e0412d2bb4d4b54d6765f035b2f4b87dbac1e975b4f9fec9199ec776735bf12e6b5513b395130997e267390f3648bec63f1149cfb6bade54a6825a3a388e5831f414e831b))
(pk 6 15 0x1fdc5546367e389381bab028fc4910d9765a70cfe5d815ff3e5aca57dd2a512d4a9fad818a5a802e94e270c696cebfe6a47))
(pk 3 3 0xd1c4fed2d))))
(br 122
(pk 6 13 0x7e8a8c4d47f244365a1633569c6beb2c0d8a8bf3b4b88c98fa8d398e7e4125d3ab3e4c45e23358616b572613188c49f3f432d0462622b572fca97e261188a2b049f029196bfe2e511)
(br 117
(pk 6 12 0x3dbbc7371cd3da4604cd2f19a716756c6c4e032ec21445c523028635c5a2397813c56cf3b5b257e8ff84d402ef48cf8a337e293cbb7)
(br 97
(pk 7 15 0x4b710d8c6cfc5ccfc05f3d7ddb2cce6a86bedc4e4beef9c1717887b79cdcc21b8aa5ed2718c3b90ea3f7561fc6307f96beaa8f955231574ecde7db319b40a96c21748d04ec97d36c044631785e08a9159acca12bc315afb7da47)
(br 77
(pk 7 13 0x1ecba2a989d8ee6719225021548aff3c5d596a1eaf2c7d92b80df2faeec26d2d5cd709e796945ded435aab6239f2c2620e26796c93b5f4ae4b61355f02511928f757f95b82aa7359d9a89fafcd50debcc7f6796cf139fdcd849b281d2c134347dfb09d905d979a8bb95b85)
(br 127
(pk 7 14 0x375579974dd6d9f90cfb25769ed0a8984c6a2bcfcd9f82a91cca55415af79cd0cdd6c3b86c475bdb2c764b2589b744115bda82a4d48bd54d66e1539b5e707af36a2fbf48cdf681)
(pk 7 16 0x14dff7471705e537fc74a08f76bf43aa027599f6f387b47a5d863fccbf2f1fb4fb6f37129bfe276a909d8eea518b982cc633f0173b69b8b91c5f84f1bcb18cc21d48cbb3a478f27d451137710c7d273029c02d402c4471a847dcd68e71447d1ea7557fd399cbf0f69f9cce6b427643776cf399bbab97edc4ee673027c8b8288fb998b52f1ac1155413720ed213bcb)))))))))))))))))))))))))))))))
(vacT 76))))
(vacT 144)))
(vacT 131))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(brp 174
(vacF 174)
(brp 202
(vacF 202)
(brp 76
(vacF 76)
(brp 200
(up (br 194
(br 171
(pk 7 19 0x1840561431bdbcb892076fd227eb84f5818ebe83f69fedb490b79701dc20f80ea9a42b7a453b7e6c73e1c4ea9bc61255830da4d76e9d5181d0367878f0c2721fafdb9eb95612cf33cf5c24d7038f6c66603ada56f6d6980fc6b7c7922a6bdbad9fce015acf9554e8b30afda61683f1f5945b9dbb3c240587ecae72dccc16a684833639fb3)
(br 195
(br 178
(pk 5 9 0x1ae2292859b4f399e71b99dd2e15d888b4cfbb4255e483f4b9d423cafbb7)
(pk 7 17 0x7ec6651217a9c8ab7ce4ce425f0ed7d653abd970e6571d9c86697314e4d37e039923f2fa6436bb73198ece4eedc3f7a62d5fcb8ee0692bda7c25467af9e15dafd9e69a1ba8de2d3908db83a391cb4c9b6e9127fce5f84d34554bc329415ced31a4be8eafb9f4c5651d4e57d0faca85ce69bf160d095fb358b057369069978aca77058edb59ed39703f62b7ef))
(br 90
(pk 6 16 0x581dff19ae775b1b08759281d31467c6775b1a3dea6207deb313da454d47ceb3e8a1bf0a98493ab79bb3154d61e7)
(br 176
(pk 6 15 0x576a6f1baddebba8d3e64a6d314cf65273ed5356fbe3d8a6be9f1ed3ed73b3b85ae70b5c794f23e9d4f569df8750f459709)
(br 178
(pk 5 11 0x3e8956f535d63d816a6bda998a3d3eeb3b8381fb2846bf357652597)
(br 180
(pk 3 6 0xa697075bc25f7)
(br 182
(pk 5 11 0x27e4316fddb4d5c46067c62dfbb5c6137b9dbda6ca62b7)
(br 184
(pk 6 14 0xf43a89e638b4559c85ade87841bc383eade3787a2b4c645b7ee6e5c2d3901f8797fb8eedc531ab8732dc469f)
(br 190
(pk 6 14 0x2316f65775c615dae027cbfeca53ae42a31ba2f3ae315942ff6d55708118ae28f7e1c121f5ddbbd55ae0bbf6119fab7)
(br 166
(br 181
(pk 6 14 0xb1dcc51ecc414d214ad31bcf6348467d0fadb7d316f86616516107fb816be7b1bcfabe84ac3f73760ece0b1286f348460b199360ff75f6184a2719e1320e147f597)
(pk 7 18 0x5515d8444aec63e2bb13ce556f82ce405f719b3839ade9fe5739be1cdc98efddf11d19fb7196f0fafa1db083ffb8b78fa52bb9ae751987d3155de571d9cdf369ba72ce6ae7a71e51eb2d14296f653ae757a8cae161ce49c6f1a68bde12bf67234837e57392188c51f0d18aa1ddd8cd7c3ea633a8d0eb89eb7bbb07e33f5d397))
(pk 2 2 0x14c0f89)))))))))))
(br 178
(br 190
(pk 7 15 0xbf2dcb9fa25174f97ec72fe8c27e37afcc7217586a9fdc4e629f13bf4637ea7941bcd7249ecb655f998f98fcc5d6ef0d53911d62ede7794a9f4884fda98e27e2e0748922fb7b2c6c3ea585e4aaf2d4f65299f6e24b736529f1bf46cad0cd5a25e3915bc91e70f)
(br 192
(br 97
(pk 7 15 0xfba765ad1f75359423a3874f7f56db4d6b6995f759944354d06aab2ed66dbbac3eb69961ecb53e7c6e9f1792b36eb6341d9ed3a30975acf1184ff7535b52c2e65e3556ea79221be70f)
(br 181
(pk 7 18 0x3767e515af47ae6728cba8caf5a06cfe35214d46f59e654d4265910db686a0f9f69f07521aded0b6fdc6e0a6c7f5a6eeb521eb60cf4aef5b47fc7eb73d7679edf9ca910df387316062b5084f27ed5cea379a59e7383818ff99b53f2bd53429b66dda6513eca671b9c3ff5220b1b0199da33522b66bad0b0b59bfba7)
(br 188
(pk 5 11 0x29ee30b4f8e278a237ada963d3c51bd95cb69f11e516c9afc88ae7)
(br 180
(pk 4 7 0x1571b993d707ff76503cdf57)
(br 195
(pk 7 13 0xad0078dcc2e7ae9d4f1aec729ead0b9eba138cf5c0bb582d49fc93f1c6d67e8d20e3d76d2cf7b4fa978a1bf701b9d6d2cc83e99b98d9efd3b99efbad88ae77ae4b9fda3d115ce33dedd6b60633dedd60f5b2b07d3e77ca00dce65ed6d8fc4591)
(pk 6 11 0x4b73896caf5acfe30f72f3122cf33ff54d6d2d38f6a80ccded13f18948b181837fd52a79adcff719134cded4b39c73a59eb8dfe73459117))))))
(br 182
(br 196
(pk 5 14 0xf6fb27e72bf75815fb4846bf7aed5ef8386bd86d6c7562ef6c7beb2ccfbbed7)
(br 188
(pk 5 10 0x1d58074461a2230eacfae222719c51688881779be957af27e6bcb)
(br 152
(pk 4 11 0xd3c66afd169f675759ecf5c377aebb3)
(br 124
(pk 5 9 0x71c9c667f6cc5f8b78f3c7aeb1ca8ad5cea2d08f3cb3d37b)
(br 204
(pk 7 13 0x5798e7acf2bc2fd7bd74ba26d0373346a98e1f96bbbfee245b3093d1c5cb30745ae17c349eb49267ee3a39c5da3d7fb9f71bbb41f8ce6dabb3dd23e13df619da1a2b0bfbfef5c77e33ee645dff5e15b91235f7ae6793f4b17075f9d9aec9f9ebee1a7575e981d7b)
(pk 6 12 0x6e9613f0bcb33b9d982dfd83c2485e5afccf66ffaf02f2cd73b2fd6d2c972e5b7afa628abe85c932cd7eb1c6fc51f5d88acebcb30716b7fd))))))
(br 188
(br 171
(pk 6 14 0x7d9ebdb07e269ab2bbdc4590a7c2d3525a91f6856f4fd7849c442e3585deb68841d5a076c2d65fd1ae1f92db6bc0aaf2481fbf54d8fc966b9fe3)
(br 102
(pk 6 12 0x971ebbd10ed23adafdacca53d7638ee5f45cfd8ac2b7eccabc865a7ed8c86a45792daa616c2c1fbed4c2f4d)
(pk 7 18 0x192109a168fabe90bcb2bb11db5e512589b6c170d5309dfa966f35c2c1c96f5d6f0de0cbf2be8eecaf2d4fdacb5e5dd2c654c57cb6eafc462fa63cb170dd21569996bbd180d65fabea6c7efb1091405cabbf7b47d5f6bc793263a596f0bbec4d5dd3f6ddf660744195f13df6a74d)))
(br 181
(pk 7 17 0xaaf6b333dd69f330a6f6b30b31288cd4816278cc330bb33ed0816cf7b33ecc75b3d7c5a13cc54df68bb1f7534c5b9a9453ffa35ce2279fa843ad8173216daa6d99ec0ca6b61bafd53678cd46fb0a5fa675b6e913ec3a72d8a66e0e2d211669c841f8ff44f227b03bef3e1e271c97ecca22d6e0f48bad3e5f02a319aee07a9b1c06af336f)
(br 196
(pk 7 21 0x373db347f07fcc02b7578dead4e493533b8a9aeb9719d9ec86eaf32677175cb870b6ddd72ecf1a2becc6f534f61de2e16f6c8cb6959ad87be069f16617af32939ad46cbd701eb67d8378b6d2174f818703b345fd)
(br 97
(br 171
(pk 6 17 0x962c911bc39fb4b09e0e164eb6ef534dff49667451b85a5bac66d7210857d1f5c6bc6385aa55595ba7d6eccda434f)
(br 173
(pk 6 12 0x7dd4d52ca639b4ce16bd03af99dbadd996c37a46b6efcae1575f47daf1bd9e6385aaf115a663b777add98d)
(pk 7 16 0x710e6e87fb3fd19f876d67e50d5c439442ea9aca6817f7671ff6781c2de8d01c2fc61ae1ca2a6b9b6ae2073e998644279e348ecf4c0759b9b5242747679903a426ecd07da6b8373e995203a6e05e8f47d0b0b307445911ff3d5f47d0242eb638dad5c6429cbebf66ae307ac8fb666b8121d39631c7929a6e1748a5a7e375db)))
(br 90
(br 195
(pk 6 14 0x19dd6bec8ec456780c2e7157dccf47d13af97c6f09a6385cc4fe5903db2c7dd3aeeefb60e2d69eb3c147d01ed96b7c636cb5b9f15e5fda7b2d6da7464b0b7dcfb88cc7e9f0f)
(pk 7 16 0x2fa983ad8cfdd7fd2c123d6a696a5de3da77dd4de6c4e2bf681d963698e7b2c386556bc9d2c59c8a60abecfa78f7de03d68bc9672fbb58175a173906dbc60b2777aef6c0b4eb603ad9ab4ae3e6be353cf61e29070399b2cf829eb535b1c72c6fda9f77a9a0e0d53d7bbcef5378c3ff42280357bda5ed338bd6d901ab78d4fcaf45))
(br 104
(pk 7 16 0x29eb5337079ecfd35c39cd8dccda9eef16df4d71d6cbf44d5f0393f09e536ba8afc806a289e7d018fad32594a3e8cf9b5158e077343b4332587391d6a67297fa1efac1e97cd8445b40daf2234c6f190242dc0cf63da59de3daa81bf2cb3c7d25b1c853fb44be8e3e8067e46cc3d8714d77599eefb4d193153cd7f7)
(pk 7 17 0x12d225699376792e45f76553549394d2b78c2d94a2068b7bef0f72dfa16caa68cea83c97ed544f77baed80acadd22eb3ac2e5adb1c9137535faca331ba337da10cd7db43ae35ea792c2c1fe32da9e4be3fd0f75ea798fc187863888cb9f))))))))))
(br 196
(br 176
(pk 7 18 0x8fbac4507e07408b3f3d7275507392cd7f974475d9c8deaf9c239456a4e358ad4fe2c8b47ed46073291add99ce55d34a699f5156daa6eae2d970c51ff534b5abdf6e9f329cbad1eb60e9f0f2fcb316b77b01e0a8d3e326eda11a7d6c79534ab6995ea6a9ee75556316c14fcbd98d)
(br 182
(br 122
(pk 0 0 0x0)
(br 166
(pk 7 17 0x1b55a55b5711f3157d37a9a1a650f18e15ceb956379c886ab84f650f6babce693d7d5434be0e6267731da1a0abdfbb708d3736ad1be1ba45e7f3a5a9859d1e6948f578ff8d7d31bc3cc8d76ae49fcc86e6ad37df1715e28e34a08a2776134d5eda822ee61e769455435cf36182b8de731bf34cdfb3)
(pk 7 14 0xe662521a7f1fb0f1e1669cd2b99eb86fbd7f0dd21ad84c8090ba5386aa8adec3ef4f568363456ca1863da6cb4faa1c35f63143acb23430f18ec2615f5df637d84e4948eabeef5c1ff71f15afa9a7aebbbed9523e6057c7d2ed7535abb086f5db)))
(br 190
(pk 7 21 0x415157d6124f15aa956cadc379ea13d77096eb607375d66b291bf08177868fb09caab70eb67dbd4ef5b6ed1458b62db1b4c37bac661c0ea328cfaeec6fde9fa28294395d9f6eb12168e87fb3754637fdc25cdbe11a25cc3451207778cd9cb5c246e99f0b9b73ee0ae7469fbe24f20a9552ad57155cd57beaf175f9de3d136347d5e1cfb24f876c52861e36515903)
(br 188
(pk 5 14 0x7d7e6b75a8a6f57ad816412d90aabf66ebf5069e17b19bc1e2289)
(br 184
(pk 7 16 0x56174c15b0de0e0a16b60f430ae62a9a43019bf43f2d3b46f4dc9e1662aab2e10de1e2ec637f1376323911107e1c570b0dd85b6ec61bc2e4ffc93f22db303bd449e79569bb010e628b42f08150c44417b198a645b6628a1c2c5a43be6f11b7)
(br 104
(pk 6 11 0x20c75a70d6c62b39563571555ff642ae18f8bce7fc87fcd8e9a93c0798b4b36108c736dd8472799b16b9ed0b4d50c14a4df7c86d336b216a9ad343736376876651fadf33)
(br 181
(pk 4 8 0x1df041ebe819bc455b)
(br 90
(pk 4 9 0x7ea08eb03ef160fccb632d84d3445)
(br 210
(pk 6 12 0x7216dc1eeb0583c378cc47cebe57698348a3d7b4ce68c1bd1f07ebe87b71b8de06669a9f97062ed0d56abef83dfaa6e1)
(br 214
(pk 7 17 0x29a7e4875647c84af75cdd535b1e15dc381f5b1b88d38438ee1f4ddb608da1d7133df6605d9a4f514cc6118e6675c5990eb9ba2ccb8d9b5c35d84381f8519bf5d22bdcc38cdfaef0bbfea11131566d8c736dbe3359bd70d1b7)
(br 180
(pk 6 15 0x5f03321cad956dc6f1b8de3437e6af80a387d8c6f7a8cdba8d07bb03332e2b4ddb771030bc230b99cb8b7030b3345)
(br 186
(pk 7 16 0x15b8b3243710f4fbac0d6cb6737c330951407fb59423ee2bbf7b4fee74acc28ceab5f5b84365ad395f41f81f876e55818788f81846ebb62ac4b1b150db83d6d66d3a34fcb94f758dacee2fd36837ef7dbe1)
(br 127
(pk 6 12 0xe5453f63495e72a53af851d03b351d1dc2dde66cddd99ab66eceec5bb335cc5737b1cb8eeef330d2b3f0e01b30577e9966a3698861d460a5eaa69b75de6d7ddfa3fe178477f5)
(pk 7 20 0x77997767796c0fcab37423363011584f75dab9933b5dc4afa2872dbbc1c1fb4c3ddd8daaf1ff0b5687194a39a85f5971f72dcb87c207eaf2adb10f99f70fc5993301fb09bae2333aee6c0ff4e5ff46173b31d757bf6aa6e87d3aed35b2accf2e1cc94577625c043e11dcc26c63ff0ccf66661fd95c5eab2fea7a8ccdd6169fe8d))))))))))))))
(br 188
(br 124
(pk 6 9 0x2c78b4d332ef08d5e195307779d74f826f0d28f75ba4effd92e4e627aee76f9ce76577375)
(br 182
(pk 7 19 0x75a18557240ea47bc51c3cbe8de8f88f43488dfdffb0922b7d8f78c0e9124ba3957157e6fc84d0e89ae876c1580b4cabab50922d8c576c1543c34a227db3d45a3edea825b0f47441d6d1d5a65983afc8076db7f269026bf2636fd584d253d5aee3483ebcb31bb0c7ccd1ed9a60efedc917921ebb9bb031571c971b883a92af35e3c6983a49b4f41dfbbb8df7d0af7ed249cc47dc7bf237d1cb)
(br 190
(br 238
(pk 3 5 0xe1a177d5f)
(br 224
(pk 4 9 0x16dd633262e603cea642baae6edf95f4d7)
(br 203
(pk 6 11 0x125b18ccdd96c212ef38cc8223e881db77922a6bfd300d7d3ba3d1f57d03a1426587896136dde3ed4d7e0fad)
(pk 7 17 0x2b40c9c0e97719b9a1090b8d77327d301d090fa72c20774c66fd81d840e8f412ddd573436c2d2f455e2b35b9ab659548662e62b55b607d2ee31217614e52bf4f87864fa175f68c21550e49e173d03a7ae3bae6173dcfc7740eb765dd0c2f5b2c5509ee9b6243bae3960f9909beafca7047ea083cdd03efa254653ef))))
(br 198
(pk 7 18 0x5659a0bacf1415d1736dd9f6eb71b1ed8caf8f225568ad7264f2b6f9f4d341215b1a67d397240156bc8b4287d39be0e878a51074c8392b4e93dd63920758e03b7ed89ccbd504074d472e3923e13c5dcfa075baeb31d7cee27322f2cfc91fedd9937bbd4d09)
(br 184
(pk 5 9 0x2b051ad0806f4ab871a5028b5e957d320db19f8507e2d6405157376b6e4991189a3f1cb)
(br 214
(pk 2 2 0xaf09)
(br 142
(pk 6 13 0x2fa23efdabe08fab6208698db1ddbd56e3a97a30976f5ebde883f1f47e47d7a7aaae33d324f713c8b85a17198a64233d307becb)
(br 238
(pk 3 7 0x5f7635784bbd6c7d)
(br 208
(pk 6 12 0x8449733b828d282ddc1e58a74f718a67edea1dc9ceb3d45c42e33bb76a72c09ade2bfaf0e6fd49fab195e17a35de588d4d)
(pk 7 16 0x55e592d7eaae3b1a9a0b5eac917ab1a45aeb10a0db5dc13d7c843490a98a7fbd3af96fc886062083d1a3b764307b99460f6eccc09aad0563dbe30be1de401fa67dbcb8c4f5fb61a4e3f537ad79464240bb38fc6f1eba5de6bfd594509e12d1873651ad8275b1edaee2eeeb249c7ee31994c86bcc7d3fd8350c140d3f967d))))))))))
(br 182
(br 122
(pk 5 10 0x229aeb303a35cfc9d57dd31f97ea44971bcda914781d247f4dd98affa2db)
(br 198
(pk 7 17 0x4b7ab0b5f5de18b2dde3307dd1d7d1735d7ea6877a9a7b51adaaef5d1c75aeed3da62cb5f5f912c2fb4c88f6a6bbd4794b6cf4151bbd94beaa653b9c80ef6f582b6177e0e8f6da910b4b1223487b1a45af5aecee0cd1dec19723f9e160ea9a2fc0ee7e5b361)
(br 190
(pk 7 17 0x11f75a59c80e7addd794f5073d0c5fb9d2724ebe53d6e96d71d70e61e1e8793abe3bc60f43d38756629451a56c380f950dfe5cca25f55f6f7e19839f60f734b7ae7dceb9f60e96be8dd7edde337592f4c4ac5170cc1e4fc33078669ffdd5e2ab9b919b17095a1b87317e458c21c6b8f5f7f275d7db129770b9240e9e9af2df791)
(br 184
(br 195
(pk 7 18 0x5f38d542c3496b636148c17102c1ea97d9ee249076e9d86fcdfeb4c973eeca55b8b73db9778dc3c62a446daa622b2acfb7143732c15d0d2c2d9522c733ce409e9733a25a18fbf24dd7767ae6933d8a67e57ea5b4d1f)
(br 162
(pk 5 11 0x3cc7694b8d0cddab522cf1566d3907c15685a459e39fd97)
(br 90
(pk 4 6 0x38c8d5651ec1eb79ead)
(br 230
(pk 6 12 0x6503bd4ab436e5fcf51922ef07a18f77cfb5b3b96cc56d434148e1067c1390b68b8db18733fd4b682cf0f972fc444ddab9c9fd)
(pk 7 17 0xdd8e5e8e5042fbf24d8ae628b5bbbf690c5ac72fd1ad96c3d9411116b63be9f691679c9d70fd8aecaeedb9c85fa83cc75b3b8e5055efd209b96d041ff71691c2076c22b98aca861b1fedbafd842e08d3396e4957a1b3edb8873f57731c668619c151fa8e3b686cf0f97)))))
(br 169
(br 153
(pk 6 11 0x73673135a5d22aa29abf12bf2da4452f094e538fb2707117ee28afc85719816dbc7fb3f4e3fd81e66be37fdc55338ed2e0f72555f16c7399aea68de3362b7)
(pk 7 18 0x12cdc6d966fcd81d7dfa4b1885d1e6c75d2c2bb3dae65f920fdce331518debe644e2d7741bf17e875afb89a491cd5ae28d7d1d227471796659ef5c966e02edc9d4f392493d7dacf082d2b354f3176aae167b450cf271d59b4c88e43d14d77e41aeb376cd06f3d76b159561e2ac3fdc6787839918e31c888de7a724cb5dd79407b1c6f5dd9e82a3bf97))
(br 171
(pk 6 15 0x57b4cad37626b0fdce2b70fbab459b4d7b73915d04cabf5358451566d3a6b2b7fd7585165e0e797d611b485a9a517ec36e66910f559b89ffcda8a72e37e90857da6bcb)
(br 153
(pk 7 21 0x1c7b54d072f949fc6e6aa171cbd42e7fb538e5c119d85df1ea55f19556633a6fe83f217e34b8ce9bd236df5f9091764b8dd7cd997cf672c719b383915c834d9714d169352e5592e7255f1be5eacfd3742e67f71cdc9ec67199cbeee2afcafcd2a9d8581066d6fb99d8add22d3)
(br 195
(br 124
(pk 6 14 0x75f8cfb32918393ba5f8d2312b711f519ebbbdef3c3d82d6e2b88ea331721bcb83e15d1f12edd46eb82ddea33307349de15c6e8ffe864f79ea3eb)
(br 204
(pk 3 6 0x4b199951b3df7)
(br 100
(pk 7 16 0xe3821bb6d179ccb99ecbbb05cd22adc56e19315e93fbf10546af5341da63d956776e163aebba92093f698b816d36e1f1b9eb4d7c9f85dffecfd9ca9a67a8ce5fadccc27ea6a9ea36998a4a23e256993fda370b0d69fecbecf2f39ef)
(br 212
(pk 6 12 0x76e7ae12e2d6efcdf8cdde13b27ece5c904fbf6d0690aef42285e5869fd91f6e3f6a2b69ce79bb43ef07821fbbedf4d4d)
(pk 7 17 0x12e1a64f62fbf2135c6863f5f9a685f71994ded2395f7ebf3b4ee36b3cf5f9439702c27a5f6947cdaa6b4ce58e3d7a2cf32da45db83963bf2715043882aafc8f5dc508a04fcf0b7588a37befcd342ee97329b0b9eb9276908c9f8be5ae6dfafcedef1b99f5e4fda6a6d18aa72e33365da6421705e8dbcb)))))
(br 90
(pk 5 10 0x1dc672e247ceb9550db65c5fbf28fbdec393deda458666bcb)
(br 181
(pk 7 19 0xa2193f6fa7242cadc2c72be995f2d1bc6285dd708b46f60b38d0d4471fe956fa1b3c2d46f64a0e73dee44fd67b10e73df63db89d7084cf7ec2c66639dc570bb2b7f5072655769bb657eb767862b7170e28876fd32d78719e3b15da6cbea21df5ea37c197)
(br 97
(pk 7 20 0x2aface4dda2a9a160650dfb7dfdbbb1cfdd94450de6935c386eb893f366b91ff5194e57ccad70e17638c518ad7d36e0b3903df1cb3aeecf776fd0f4959efd5dc6f656b85c2935c2e55a894f35c6815ce68a6ba7071ae15dd70e0f78397ad15bd18f56e08af55373da692250751bae259de37a9ad2b35ddd14eec2cdd396b9d60fe533)
(pk 7 18 0x966e694ca46bc23e676a9eaa7591ffd9d7823bb4be33eff424f7bef776315fb07c86cfeedb8f571315b8ce5828a6b33df4abd354662b73ae3307ef99eca479b1d7711b9ef3d2dae01cc5be64ab6ff7))))))))))))
(br 190
(br 176
(pk 7 19 0x3ee750972b89fcb8c3d650f9f832e36553d54f51f390e353aee2e3117d4eb053e410f38cc8fa33cd97cdcc8cf37f7170e4397c1fd5ccf56239550fcb99d5c87829f18a9df8ff314710bbd5cdde7d8de8f9d73ac14f8c54e8a514497eb6253d20bbdea314fade7ec90c0e52cb9ff1826fbd7)
(br 104
(pk 7 16 0x9fbf251a44155b98fabc37a8c15234535c4286a37115ad86ec169d699b055519b34479954d112b4bb9cab5e99cad69456b6dd9572e3f613c390ccdfab9df12b83f0ff37546af17a92adbbe30526715b76fbcba5af956e6e362b7)
(br 181
(pk 7 15 0x57b2ab4147a9ddf79f6eb53378fa08ccdab44e514b8ddc3f75505430a5397a558e6b6f50e3a7dc560f17abce554ab5b970e07858e4ab3bd2e5e1c0e0f17fa80efc9361576ed95dcc9fd6abd0caf03d3fdce6ab253178c39610e7dc03bb1839f7d43e98bcefb7)
(br 90
(pk 6 10 0x28ad361298536c6e3579bba283a2b5c671ab5e9c686dd95a168b2c55657ef3d4b5dd0ce6e304a63db4f452fb8f089)
(br 153
(br 187
(pk 6 12 0x2115438ab7dce747ea5b6386954ab824b87b7298584bb5210eb6059bc943d6eb7546edd030ffe3412981878e55e62b286d1a7)
(pk 7 20 0x1d27eebb66e949b8a51956d4a55b4d096cdc392ad956db90cb80bd7f6228dce43baf4ab5b210bfdd51fb23eddeaaa075d672d34fbae27a30e0709e2aa92ac9d6db9ca7cdd2996cb655a737a8cfd87929041c9572ffb211cfddba7cfd89195ce5b87f7634d38382555b60e34a42ab7fdc107fe8a4c77329adaadf03))
(br 216
(br 171
(pk 5 14 0x3937759f49f81583eaadd6ca5de828f83f0e370ae0e0fccc53f703)
(pk 7 18 0x4252753f2ca29fb8aec16379d7fdfab775990dcab3ea44c8df28727fb733f709820172beeddd612663a87c38fc8d5c2bfdc9f80a1c9f29f738f2fa84b7ef4f8656e121cdd8695412457de0855656e1249ef0699a7b65512b9b27e3512a11f9ef0dff701004bcab5557fa995541f658cd9538ab21b7090efbc1d3))
(pk 7 19 0x1f7cae628d276e9f759d6ca7ed39459b6c1634886f4ab376fb9d5ba8dfb758dd4b5f5d6669f32b61c7dd3e13777ed6c67fa10a8d3bad7731dc823ffb53ce554c870de4e75b62587399103e25eae08757a891bdf742ec0b651223219569b48834b570ebbbf2a303a9fef)))))))
(br 198
(br 184
(br 230
(pk 6 11 0x75cb20e7a7d6ddecaa30f6839ea3bf2ee826d0ae9fcf18e09e37bd67db652fdeddf663aede1)
(br 153
(pk 5 10 0x272abf25d76c374be13ecf8d0c66167242ef2b7)
(br 195
(pk 7 17 0x191e993ce785a7d6c2a9cc8e7b69bb4fadbf2fc916de618e4c70b29537adde1c6dc56b2b7057ad76490e056349e098e37db03f586ee1bac6f190b0775c10f250e9bbc376d15d22645a78d6c915b7965cf4fcb8dd9c8dddf3f24fa865575b89ec5bbc71719e4c911cfbf17edddecf652d)
(pk 7 17 0x5dc843ed1bd94eb0396a6bbd3e13b1ddf6ceb4b395b53447c1f09ec777c12fa8c555f374e5fa3bbd85b4c34b1dbbbcd375aef6ccf77b4c17d66ec7b0c6e845bdde3823d93b3cb47b9fbf))))
(br 176
(pk 7 15 0x782ca12a35b4b4f81d2ccaac66d4f31432df284b5c0cdbcb3f4b7aab8f6b60e96e8fb48b8dd04be8264a688634cb8d548bf272cbde20997ae8e91025d1d6efa099da4e59472cab61c4f0e8fb4a9a6595b84a0bae9766094e48f45a6dd3e82f5570dcf6fd394b8716e5bf)
(br 192
(pk 7 15 0x144cbde2ae4d9a23eb8c7a875a1c55c7d5596dd72cda42fa59c96ec1f27eab96f9b6e2e0cb5a66c4f374b6a6df550fa2e0701559c90fa55abd968dbe10694fdb3ae145fa6911438deee3745d142b55eda723221da4fff50c4fed9dead579b6f9934aae3bd5e13cc8b7f41677956dd99169a7286ed96b4ab3eb7bf)
(br 181
(pk 7 17 0x534fd1a44fc5714d6788f47fdc4ab6ed0c1fca1d7956ade3088956e36297fa38aaafbe6422237b145f3166d5ee32ad0dfbb42bdf42ce3320b7199b627eef07fd1682e529a375fa34abdae667a8f4e495e558c7f8c6f0bce27d738cf5be07fd33637b760d7c6f266d7f6ec66295a66c58f4ad7ae874ab6ae376f56b9f9ca7d6e9f)
(br 180
(pk 6 11 0x1f5c7fcd3114e959abef8b99039de537cc97cc9c60e038458dd1cf15f93f27287bbe6e1abbb08cc33ca4d890b)
(br 186
(pk 7 15 0x1a682bbacd46a2afa2f87c23b9b40fcab56b76649f8b8dd94c83e9f1ddd6b351b0998aed5e72a2b08d7515853f012278acaee599758ccd707d45824b436c07be992fb28cce50434cd99ae91ef)
(br 104
(pk 7 15 0xbe4b0b485faf662014fa667ba0f96c4552b4ca2b890cdda9463a0e9d99d70e39b4bfd6c6f5675cd702a19ae04f1148895666dc41f9d74bda1fd4b33c50d70e07e7ee9b9bf50e4c50f667d33368ccff515845e2d98b767abee49f8cafbbb4bd3a31ae6d2cd992acf1433a1d168e339b35145bb4afac5ef)
(pk 7 15 0xeb9cb2ad8dd7ad1d98d567dd8d27aa8d8e00875e49956d47666627e6c157c6ad4339b8deb2994ab66810e374a5ea2fa3c231d2c6bba094466be20946cd45973b852d523e82721ae0fba3afaa2871981cce500fafedfd199965f597ef368f56d57df044faca024157816bc5da71f9ebf2426fa5f4e7bc65d765b3d3))))))))
(br 192
(br 180
(pk 7 14 0xab653630e1879b7a985c955c7229af0beb7ef7ccafd3f23aeef3931efd98fdc20a3bf79b4bad9ddabecd457e46b719558c5afc85aaf4b9ebfdd917c1f254bbce40d1cee9cfdefbf2ca1adcfbb27ae4509)
(br 210
(pk 6 14 0x1de16fb8bf66e6ccb7ea3328781189a17fbc36e38feecb9e32d6969228b3fbb696536965a32187afdf93a3cb3ee3ee132ec2531aca066d2530996ab1f76ecaeb48a7d2d9)
(br 214
(pk 7 19 0x627b07bf4b8a3f5fb97ec50ef0b909dd7313446b4868885d8fd9eab01efd95c4dafda3697dca43e9efd55a07af63fa28f53ddfa5cb7f72ad3f3f41ccb3c07fd1ee7a8e5f28d76577893bd6c77ed7dca42595d70a53217ef1f51f1f92909650e39a3b33d49d5a5592e5ffa8353ed092d9cd1863f0ee9cb85b8135eeb5b28d5e2c62d8ce5cb7666b85d3f67cb)
(br 162
(pk 6 12 0x967826bc6f3a3923b48b87e4cf4e47c6f38dae3145db8a331d3db973a3a446b90cbaac6576ec4fc6913d5dc42222724a4a35b97148b8963b6c76eaf0abd799d98abb4cbb8cecd9)
(br 206
(pk 7 14 0x5b5dc7dd9cf0b11f27eb60f0383c9fadb5c5b67e543293ee866edb41c2d3df8e30b29bf0129af8861e1194b8584948cd7df7b3196d176e0b3ba0574e42ca666d65095990e7b920a2dfda451d9e2fe5c2ff765097eb7f5)
(br 166
(br 110
(pk 5 9 0x86d95d9de3284174e77fdcddfe9c8c72983d46c21739e31d7cf)
(br 195
(pk 7 17 0x1c8ec8fad8bf3d9bbcd8d3fa0f65c6f079f2ab84e3f17e7b1a466da5eb9b29bacf75d46a475ccf3213bbb2e75dc4466d234ad9bd46651bdc9c59ee9c939fdef2a81f5f871bdcc3fe2b5f99994238dc9c642766467f45c0e277e48fae609e28ebe0fd8ce48b1bc0e3aeef1118628e35ce49bb6e58c16963ca0757672c7)
(br 104
(pk 5 9 0x1637def9a2645f32fbc9e3feb4811b98771911037df3d33f7ad1c8ddbee15db17630e659b)
(br 86
(pk 7 13 0x3283aae0f437499b18e12cb6c1a5fa1c638df6cfd0fa28e3f7376ca75c1efc6577eba41a273374cbad1cbe28e34ad8aff76d212cb84ca65e6871d30849486b9a181a862c861aff6ec12ca7f277)
(pk 7 15 0x431196c1e07d8cfb9967eca2366c4d85bf4ca077ab3dfacd93f0b11d15c6066d3bd5eafa9b8a8ccb8c273d4f50dfc1ea6e27a9b59b75dc677389c839d74371cbdf82133623651c96c77c07694858e4817fa34b369c4baa871c9331a3eecbb1f1e130849b4887984b2ad26f)))))
(pk 5 13 0x436dde7e90e785990615189f4f21b67b0b29bee6763023125332ab)))))))
(br 176
(br 181
(pk 7 17 0x22839c611a1a8eccf63d9a83df7a875d341c0e81dd79453759bfdd6cfb3eecaa6add9a7c6ee2a6a7fd595f3d5c76d782ebef5712d01c28baee6caf43f57f038b5a9de72ce4ea36e9f97)
(br 195
(br 210
(pk 6 15 0x1d097da6b85db8cc255f2c296f7c97fa0f8bf923efd17aabf7de378dd5e915ff0828fb7776a34fcb8d)
(br 206
(pk 6 16 0x75b5d9c8adf72951bf6b61badfeca38248fad90d510bd9b48fafb8b9465507a09c9991ff535d83e47cfb8bd4ad9b5f76509553da1348cac995ba7c25d7)
(br 110
(pk 5 9 0x6d0996534686f2c1ee3c6198dc6f760e32fb8dcc7e132fa623eb665de63f37fd)
(pk 7 20 0x3a11bd65b42407e11cb3209cfe4c5543f33611bf81f99b08c56a68d0e382432ddee57c6d1f54d7df9b6571fe9b43308ccda9a34037c73c67605733c9e3fe774154d7dc0293bd5355774703bc41f48bbdaa6beefd3932beca2b28c6aac8c3f91ff5378e5c38d4d7e5570b18fafb8bb700e87e965a5dea35b4f9bc0d822ffebbce4474f))))
(br 97
(br 186
(pk 4 9 0x7dde33829f0795e8fa8c57957041e96d7)
(pk 7 19 0x8f88add2d22f56ef091b6084bbfac3eeeeb8dba45c5de12eb8af3ae962d6eeb09d3075c84d2a18fa961db8483eef332bcc9de47cec3ee9867f555dd83c131427d4377188d5e579903bd6a688377f5093746629adfbc6e12eb875dd6e2af65da08a9eaaaba28f4a283f7362d6ef5675dde4b25858f6a44cc2d4bf503d35f7171cd183c070b9aeded92c1eb6ef9f))
(pk 7 18 0x652c5b5e154149deadf7af4b64f608337a81d9637a9ebe29a5b3fa35c1c51f299f4f142c6d76d2dc2b8b47188af562cb0de59a2ac6e2379c6af71413e858f6a45d1cf5515c69a37168cdd7957f717))))
(br 180
(br 104
(pk 6 14 0x1cda634c9a5fcdf4d8feef4022be31eaab63315f7179baef3bca5a6c73ee629a502315fa31d7efdbbfbb5e4d98a55426a8a526b556e8bfd6f81d5e0f33)
(br 90
(pk 4 9 0xaa0ea98e49dd3787debe8a06cbbd6c2445)
(br 97
(pk 7 21 0x2fe55ff77f2ace455b35f8cd4510cf594dd1d8bda651c1f8503cf456558ecdd699cb38eb83f5f5a7fa1caf1785e14f452d2b08ad56f8578bd3666fee55b8c698adc7efdd5408bf55595f9654603c1c27acd7e09f84c76f6c1620d6b72ac3219ad2afeedc25366f)
(br 195
(pk 6 15 0x7180abc3af96d54698adc2c3331788af167e404f315c7fadc6857f3602e3315b93f390bbe06770333f3c61ff9b199c8ac5eaab77dbdf8c233315b8591431db8de2bdf93ba8d9)
(pk 7 13 0x45015565072c7355f554db2999c6718d38c1fee2955bffa62b71bbee01a74db99566f14c7dd4f88d8c1d7e4bee6f10d04e4a38cdb0c9cf1fe96dfa7a39bfd33adb2fc86ffc9398c3fb37549c98eef7a8bd56fb7bf)))))
(br 184
(br 195
(br 214
(pk 4 7 0x2dbacbdd3d73ac46f32c5aef)
(br 110
(pk 5 12 0x1906f5b71b899f6cb83bb2b8472dfab615c15c1d7eddbee37b765)
(br 94
(pk 0 0 0x0)
(br 102
(pk 6 15 0xfae275d2efbb683470eeca1fbc7e2fc5765314b5b838b762dad07edadf633d70e4ad99962303f0b5b536bdd7ee1)
(pk 7 17 0xe291963630aef5278dd97c9733f15eeb364b7e4ad2713783bafafc35f90ae332dda07afc1c31f1b1fe48df6c8637b88b4cfeeca168debf71432463789ae287f7650adc966e15cfca441f86efc8de15c2dde912d65640748cb20b68b42c0b4ed50e94415f7111861cda077de18ee2d1a07fd363314fd86378b6fb7779945aef65d623)))))
(br 162
(pk 6 17 0x7187ec46411a72dc923795607b4337b45ead374e40dd665e86f91369fbfd397e438d6721e3909e3924e7222b1d7ed8ad0abfe6edb50dc6060f18818d69edbd7)
(br 166
(br 97
(pk 7 12 0x10d97f65f77666e226cd8c46e31155f4521b897d0cf5ab8c51efccfcab651698a6f0be1c6a4e51437777ffb1a538bba37e99aefea2731d47cd8af8655aab28b6d6c2aa522c86662bf8c3f0f)
(pk 7 15 0xdea331c2b83dab880f3d997a62b6956cbc60b65f50de5a867a81554098f7c1bd7c85ec2c71df43f52896c3cf562771c628748619c872adf7483c0e37b38a55f1bed8aa72fd875b7109ef5fd02c57655eeb8c7f1bcc554ab0d0b4d99e1))
(pk 4 8 0x3bd225fd14deaf1b19e29bc3c53cdee9975b))))
(br 186
(br 195
(br 203
(pk 5 10 0x1dd995f42e0f65519d6863693227a8d7dbfdebf2faa307cb)
(pk 7 18 0xcc437927da1cb16ddd8596ff633519fb199a433efda57d121aedc2c24eea9e065a4091696fb488c0732db84ed22335d56c50e72cc896a2576653afbad8486d875cbcb0bb08d73d7037e9cb0afa0fa725a119f5d32fa52f519d1855b76af0f21b6df9f435c230b324d85abc969a1df0bb7fb8122cc82ef24a37d8dc2c13de6975e5))
(br 181
(pk 5 11 0x31f846917255ebe86ae26903fe97d2d5b431567d5187d6d316fb7)
(br 104
(pk 5 11 0x1460773555bbe075f518087d316fb450380956d70bc1ff714c660fcab4bd36e91)
(pk 7 18 0xfa12160f778eb0f2aa8d7dd2fd079cd7cf97ddead9cab6e0cca53dc49c909f6eb5fb78409ef55dc8fa0848fadc32de8c53a2ca6f46fd390b4175998ddfa061e9f0cdd6be0e6427db1d6a3ad321632d9b8ffaac672c6eef2aefa0ddb155ae93a4c8d51fca569567d6e9f3acab329196d70ccf72f9bafd079566774adb74fa0e197))))
(br 104
(br 187
(pk 6 13 0x314b66b83f3e8fe67ee1b1e107e7d01ca5e88eb7f7778cb8cc5a3b30c8bfb4bf76307e7df50e6d5e6729b6a1f1a8c1f9f5f70f4b)
(br 100
(pk 4 8 0x1279ebbc9c7f1783d49acab21adb1)
(br 40
(pk 5 9 0x12e298093b8d92159adcefad9fe5f01074b67)
(br 177
(pk 7 10 0x9a8e80b8ce3d307e5b0d204d8f4dc65553470fdbb209c4ecf521a0b763a1f443d8dafa62cc4d71736c77d022aebfc7b4622713eb361eb1166c4671148fb666b87e054b9bb15b68ffb52adc6c5)
(pk 7 12 0x3d9fd5424fb36755da1ea57d9e9df41ac8ffaa08aff5b3d3127905a6f24149eddaaedd7e431db4d98a504456d2dd16b1658962d3aef60b6fd6c3d815573d336f7d98aba652a332e61ef4cc9af6fadf2cce6fd4d73d41e6ba0b74a462b8db591addec2b659dfdffd)))))
(br 195
(br 181
(pk 7 15 0x3dfb57bd46d970e14ac9c4d8db5963a97e31a613debcd9088a313ae1e19471570a5dfb28a0a8ccdb21817854651336d2ece1bac8675bc21c0b7ab72e0713c5a691fb41c22d71309a4e4ccfb838cc2b35a5c7b8207a703d4bbf8c13da67b5b6ec0ea7457d71862dfd15ad339e321ed31462bbcdae319bd6edf70c739613ba94fd9c968c5779cfeaddf)
(br 124
(pk 6 11 0x1fb4c1c0cdbaef294179a77023ef31e5d1db65b246122d971ddde7760e11a94d27dcc20f160e072b08aaa8f99fd)
(br 100
(pk 7 17 0x10475c1a5264777c7ecfde9cad87369b5fbea73de2d1eb7cf447435ba33d56c3c0748dc6b69c042d719dd6ef4c7ae22d77666cff3317ca4dd87079ad6c0fc1efd5b33c2325f32fd2ffaf79de07eb61e77c9e6677)
(br 153
(pk 6 12 0x1dd9cbf6be2298e5f291a4054a31ce5d70e2116a0998a5fb0ecddbefdf5062df19e575b31cff39a3)
(br 97
(pk 7 15 0x63af9f4c875f69c95617939b181f55f682bd5b0e0d33b8cbf92a997ec2c0e5fea73de7eca2b743c1a0f0cba32dddb74eb83d79cd19c65b07893d5786510732b9c7e346b66f68f73369c3b337540d3ff1aaa461267558289c5a670bc996070dfd5f0955f682bdd324f3682f47314e6d46b67d33)
(pk 6 10 0x8264849d5efd5f0e54513d5e09e93c1f161e2a8b7e9c83c162f059d83fd7bc05709ef3155fb48fa390f33))))))
(br 181
(br 189
(pk 6 12 0x3c3ab732bc3e63e7241f6fa536d37f26a14a2bb2774b82e194715ec2e6c1cced1876a5ea8537483bf9782db1b68fff707039f7f77ce63fc3331a83e5)
(pk 7 18 0x19d527657a7f71bee025b650f374aaf62d2d98eef1499988697b3b8c777998e8da77374412157b2e1779d70e13c71a7779949ddee483878b4530b33fd1faaf2d07be32b8bbfd90bbc34afa199dd75b218d2af218d2d29981ce485de6e842a34e52661e2d97))
(br 97
(br 179
(pk 5 13 0x3f6d55422020f92ef8b5f703a587832adec61c5ac7213310bae2fb595633091f4c7f5)
(br 187
(pk 6 13 0xf52faf74c52b4455783f3eba3b28e4f7ee1cf50e438b5eacbf9221e573fc9ce70d18cebc9b634a7275df707ec2cafe09e522d7a8aca332e129fb986aa4f0f)
(br 171
(pk 5 8 0x1d552deac1f0fdfdbbd54843b5c96722939673bc28e0f450afd25a8a51b6dd)
(pk 7 16 0x47c639157921f5abfece40fdfbca1c289bb2ab93252af0e2bc3bbfbba280ffbc22d2eefdbf856fd909ca8cfd39777de9c1b6c52af21046af1abb8fbc84391db7663f6387ed775c03e57038d0b48ca24fde63a8d047176bffb07e5f07e8222b1c84caeb9fb71760fd540fd56ff7b5c3d012ac3e14bf5))))
(pk 7 15 0x3f5ea1fed7cabaa4205a15f023272aedfdcbe167a047b954a1c35aa87838dd29a11f75f0ec72f810d304cc52af2bc08c72f23e17d52faab9956e5d7194ccb45f7e90d084c9ecafb9540fa8666b3907874df17e57f55ba3))))))))))))))))))
(vacT 200)))))
(vacT 144)))
(vacT 131))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(brp 174
(vacF 174)
(brp 202
(vacF 202)
(brp 76
(vacF 76)
(brp 200
(vacF 200)
(brp 198
(vacF 198)
(brp 194
(up (br 176
(br 97
(br 181
(pk 6 13 0xcd3e1c9d3a23f77898eda7ea0733667a12ddc2ad367ae3ba686c6ee7394fd181cc8cce4abeb)
(br 110
(pk 6 11 0x7e373bbc4adc095ce3347dba9a9fb3146b78c95182876ea684d14bdd4f83c34985ab7908995)
(br 166
(pk 6 14 0x777465139ce72f198845efd51d1438734605716b6d18fa3b4e95dbf5e8332d47ecc3b072bb578eed77e36aeb3778b5ae5dcbb8bfbca30f457efa816bdf50cbd6507b3d3)
(pk 7 15 0x1d67ae4b1e699b4783e54b79481daec984c3ebc7ae35d83ebbf189115ce8fdfa0709838797707891b0391e25ce12bbce488a720e330b484edce55ae043c6243c15656a8f11557d427fabe0a9ae7bea3434ac9ae22928c88afd12f5b9e7423e25af2bb4f8eb2a9f9d3d13fea2d09e431ea6aeee703a4e99efb3))))
(br 90
(pk 7 14 0x3571e2295652983cca534e71a3c77ae8dacc24f55999df16f555d07cf6bf150e0f2cd3523f29555d3ddf03c3fe9faeda0212f536f78a6af150a9147dd49ca7330a7f64e1c940e478bb91fbff183fe8be2bb8d3a91b31c685dc89fabfb7bd8bf5dd3ae4a4af39dd)
(br 83
(br 117
(pk 6 15 0xae088f78f62a9f4b1974eeb8d1ed73b0b4a5235e1ad74f6eb1deba7b758cf6fe8cd3457895c675d7466eb323e52c67199fd531b09)
(br 188
(pk 6 12 0x654d772e8f4caeeee84807a775afceb9f6bea612bb8532514febbcda1d59e295712a4f24935de3)
(br 195
(pk 7 13 0x8fd3e7755eeb71534546f0ad945e57bf4e4bf2a32ba2e9fdfe124e8abda703e4f9580849b909ec8e29afba733b68ad949f333be31c84922af23f14aaa3e72ba9f3d8ec295d4f8cce48e23d753e1d91fce9c88fc7fbf63347ce5e5fcbf3d9f60f84f5df)
(pk 6 14 0x7d3e652781f03e9f3726678c6eeb93efb535d65327dd65333369c6653a422988dfe29994ea3f1d7169f6eb299ae76f4372948fc4ce5fc67ac925314dec537ddf))))
(br 181
(pk 7 17 0x2a6e51b9dd60e72ca13a255ca594e6746b1a555d9c2a5e3ba250734bb78c3fdac64ec1f4f83badfc729f759993c3dacdccfb9d098968d777583bd0d8a6badf6a635ba475b584f5141ce33943759da7c36537f0f61cdc4f9bb4aaae676150fb506ce546eb327db3df)
(pk 7 17 0x6885317aa9bf947e47cf57712bbae2c839cdb64f09098488a253d337c5d598bae42eb58ba9f3b3f70dfc2664bc5273736f57ec8498784c1fb47951891087e30391e2d28cfb3c81d4799eedd632e3fd5327448d)))))
(br 178
(br 192
(br 97
(pk 6 16 0x7a66cb39f3f594656bf783db82aed35f436cae9e33d1265b49bd18e36ebbdf94608c4b5726e7)
(br 181
(pk 5 11 0xf5c1f1dc8fc53694d5caba9bcc6469357530b35d38a6575ae7195eb69447a0fb573bb7)
(pk 7 17 0x330b32ef74bf57dd6bba7cda65f7131f1bee47ea5cd74672f89f1992b555ce7cad77991307fe871b2d6a99a4657d659127c5dfd4fb5341ea63d2ae0935f8d7d5d133b8d82c0c47ecae3d121e8935d3b6825abe37ae1ed4938ac7aecb5aa3174f61206d778dae457382c657cafba07617611fa9623f7537571d2675f1d83fc602cfada12f79b7)))
(br 97
(br 184
(pk 4 6 0x710703759c67add4d)
(br 180
(pk 5 11 0x11e261e75d775f7a9baeb51856938186fdd2afc61ff0afb95)
(br 171
(pk 6 13 0xe31375819e9ac06260fb69ad9ce3ca2dea28983197dd07efc31e8beac27fb0ca4f78bf52ef6b9f04b697d57feb71674507778f442cad448affd6ebf2b0668a6b9f739b85d5)
(br 183
(pk 5 11 0x1c608ad7d5c1a28bf6c739c8a2f47c0656337b4fb82b68368a2b6a48df885b5a5)
(br 189
(pk 6 14 0xa2e22cefbf4f44ca2bba3c38b35dca3c65dc15a9abb73dbf025667adf4c18eb353c669415b5540e7c18c124531cd51e34b3f4671aaa3d665f59b73def)
(br 213
(pk 4 11 0x3533a2b7849bbf51e1dc40dc8acd1f46d3)
(br 117
(pk 6 11 0x13337e977779fa47f7ca38f177d76366b9b84eefd766ece374fa3dcef4386b83a26fc6e29fb3)
(pk 7 15 0x276bbb32a265f95ee72a16bb8be473d09a747890aa8c9f239eacf8aa87054f4122b461da72338ccb9c0cca2bbf18700c14a93f7dcf6cd49ad9c4c65769f0d2957e352aa1dc47263d9b5c51aff183b5734ab7f78aad738ecdb851484d2938dde88ea465ceef65da3f154b2bbcac47e6e7ae27af543b5))))))))
(br 90
(br 182
(pk 5 9 0x32a3f48fc92a7eebe1a6e2d6925e8bfb79c57ddc6074576807d568b22b7e5)
(br 197
(pk 7 15 0xd2bd0c6aa5351e24fb5bcad6d47abc2554aa8f5f03e8f5f6b02aaabd4c2eeccbe648220eef27550461f2aa3cefbe0e530bb5356fa28a5b7ee1981858367a8598bae176fbd157ea614d7e9c42fb2fca6d67dca6bfa286b21b3e30f)
(br 92
(pk 6 12 0x1747186d741ecb2223d4c591e3b6538d5a3647e161ce30797435d741e360748f1638d1eaec8fc56aea8c6c0e858785d9889ad5bf702aab991e1e9a534910e88589)
(pk 7 17 0x255a8f6504ed2b49d1ecada1cca1b02bee55de0f16025f77281d65709ccc1d7c6c0112bb83c84babe7bb3036af23f1630365a6967f75234a0efbed0d5b2b8d88741e3fc1f664ed7c6569554d941e3da7ca6eb6d0605eaf622f560654f6fba96d03daf8d7d477e2a93b9828587198a8670b060abf5a1a93a935f19ff))))
(br 83
(br 166
(pk 5 10 0x7d5d00beebee4e1599df74f91aca5f0ff1812579966d5dfa0fbf)
(br 195
(pk 7 15 0x7e91e66e70286818489c34af0d739ff0ac372b95bf7e319b73ed2a33b9c1f15048ad535ab1b89b4149cf6fbbc63d115549caf04b1d58d2278aabfae72f9fc8fd95feee2a4be6b75a8a7598e7b238d5d05b9c1b19b9d74ad3d51e66e72aa6f31ebc6eb06c916395711432f5e2bee1a4aae80589e6907a775af8edec7b23dcead2aa6f3ef)
(br 181
(pk 6 15 0x3f51e9f122f69f2f94a7db49f5379fa80655b5ae07c3f8c4da7c39857dc9dd3ea6ea9a541e4fa8b514d2a0f03cf6a6fd7d8f72883e9f7ef5851f57581eeb53132f)
(pk 7 15 0x4d9414578cd1e1e2a037f6b55eba3209fbacb22265dc1e9ff501e16261a09be2b5aaf7dec609d69947f10abae8a83c53424baf45539ea11cd57424694f9210f3d728a835135d07c7a44172ba90fdbd4e5603a3483f48b2ed1f202797dd1bc647995eaa6f1858d21a12674fa4412a683ff47dd1324a9bc616adbe3f8ecff07b2bab5ef3))))
(br 181
(br 183
(pk 4 7 0x1f6653e8bb7e83e2bb599087)
(br 201
(pk 6 12 0x193150d80a541ece531a573078f11e5313dc7cd27eca62671bdf48c46b81645ec1de848bd137bbefd)
(pk 7 14 0x1b98d0e9eda87875194ce309eb79303ca2e7078f1eccee7019ec6f55ce5209879f47b5be23d3e5313c7b29b59a40ffd00cd7d8dce8f23e7ce603733c95eeb2e8745315a497dd9f0ea315ee96d4dbd81f2987f197ba7499c14aaee49534a6a328f1910dfa5518dc5769c9cc0fdaca6fa1d0a83c9fdaa6f1b3)))
(br 197
(pk 5 12 0x1c6ad52aab7ae8599130a62991c4d742ccbec0e18fc777121e2a9a7d55de0eb30f)
(pk 7 17 0x576a31507d14c7578caa31513e44394c5d7a8d24c9f6447cc96f15098f049a405ad01337cf233226bbaf7dec60b1347f101caa8c77939ba54a631fd5497713a9af84b5a7d940ed0e878bba7cc777a927655d0383d5e34a7c9946644c68f765723f3d09dbc610f1bc7e161a42d95c982aef2981551a095f2e89ab5ef3)))))))
(br 182
(br 90
(pk 6 13 0x16f12f781d0d735649ef3ae0756f129228fb3615d0defd86f333accec45c9479cccf6f1c936dfaeee6e4bb911032aa3)
(br 97
(pk 7 14 0xe31bcd5dfc5a4cdd894be0fda67a8f13628ceab05e2b0e4e26ce78cf48f2d06f521a1688c98ab62fdc7ae9552af28f50781d1185e677a8aeca7dd958bb45e48ab67431bbd26fb7887c6eb1572715b38ab5ddc806ad6b9d8dd1da9b846e2ae93e1a441a7cb3bad7d5455b901e8f8ec88d99666eb08ece5540cab75f495)
(br 195
(pk 7 17 0xbedc0cf65f7ed54ca2afd3d87a9a8f86ef5f753508a2bf4f41fde8f03abba9bc40b16b77eb2a3d22a691e558eeb0ab0372150ac7bf46947c23eb4e4895222cdd8eeb24ae8779aff74ab698aa6b2f3052ed247cd710858cc47c51d1ed723cd75508cb4571aec52fb698bcdfadf0835c6948a3ca81d77b4c1e72492cbcd82d315bbf52249392e2156b8ae47bf58ea3bf)
(br 181
(br 216
(pk 6 13 0x294593f6996f0f03a0afa9f6ef07611de55775bcfb3db63d5efbf41cf495779240e98eca19749c953163a69488c58f)
(br 110
(pk 4 6 0x15031edcdc606719567)
(pk 7 19 0x1fa8f778942d3ed1e0f7796f2497d362bb916f15314de3dfa9f6eb8f691244942496a3c1feb7d0de2ac709bee9e81be183de895f74ddb298adc54875a2733a4837bd5f02bb2b7154d9276c74119888fda67b0bf517e10f62aa5946e7b0ddd6a935b6b2c74119c917bd709278cb793f0c6cada07bd488944371957eb6adeca911c6da54f522a3be23e655778a83)))
(pk 7 16 0x39210d6a36702aae938c1fa3cc57afd0fdb751e5da746f8dd2ebd5a3dfbea553598e0ae5d2487bf6d31f255aabd81ed3e64c7b248ba03895b9f64947974a5118ae629b486de079cb5c1d1367186b31f43310ec9ffa9cdb8de3ffd6e37316c6fd074cc38ded374d)))))
(br 90
(br 184
(pk 5 10 0x47b29e83cf7540afb9ebbd953815482572e9edf7595c29ab52ade3)
(br 180
(pk 7 20 0x1f41e2a319bb092e8f40d0cddba3d69550c319fcdd84ab40e3c5683c29a5fb814921206ee81ec2bfb7954f50d66ad035bfbc588fcdd9ea47eb7aeebaef09be1f73ba545afcb82494a2b083ddffa079af114adfaee5d36375c5d8f2de0f3df78701e14f4246ecfe867a0a38bf7520906155dd1e5d2fdd714a8f03ef0e6b5f65e3)
(br 177
(pk 7 16 0x57951d6ad078ad7a7d27804ebabcc5128a9e9147d1b598367a251f4f617770973ba25af03095ceb4adf96fef16629759a53db08eb7dd493916fc433d81ab48bde59afc5fa90351b1ff614a1b6957bee451f41f51bae55978c34abab526ec53455983e0f733d8f)
(pk 7 15 0x7fdf74ee8163c31ab4dd814d2fdc4886d66eb61336d128300e3c59857ab613312f1966da8643f536b8c4a0c1383a20cf44a362ae339ddc844d1839d69dd2fc36eb55293776faf2b44a160c24f35276c7ea6625e32a651f47fc4ae347890f11e251bd7713a62dead037308f4f5a6ac8a1143356c7f195ef))))
(br 195
(br 180
(pk 6 12 0xc7e13deaeb09070b009f1ec77580f5e78a9b1bcadf863df9ba1b75ddc154de103a5f836115e2836fbafc295ef)
(br 184
(pk 7 16 0x3bc62beeeb3bb08231f5f761314baf6378379f715cc435c2315cf146f39670fd0c4a8f10af9fa0fcc7094bc1f2eb8cc5e9a2d761c86fd0381f35cb5ee98a4ab35afa638de2d14aa9c98f7c21e316c3bf6e9f)
(br 181
(br 155
(pk 3 4 0x5b5e5765f15f3)
(br 190
(pk 5 12 0x77abd8ad726c1ebef1a18b4e77c63936d8c2318e7d81ebb09ccf995)
(br 171
(pk 5 9 0x3715db1f1819f635db71bc0cf70c31736bb6ffa6bb91)
(br 177
(pk 5 10 0x17c05d7cc1183a2d7622c74ca5c4202be62217ed55aed7ce63a9718feb7)
(pk 7 16 0x9e5e0fbd5b8b0f5156e72628de2e18a51997d294e466e6d46976e5f4ddecd231c2facbe9906672067dd7604f162d5f4c7e25e72205f3396bb31cc7f47a85ef5bea8cc76e19ca8adb5ebcc759bbf822b5b9ba4df0a949fdf09ff52ea3d30728655946ee6cd2eb1bcc516059506917e86e2a52b3dfef)))))
(br 153
(pk 6 11 0x2d0b4c75f4dd1618e526bbe8f3168c3d13ddda3c026610bdaa09f7c62e623fec38255f0e3783c697ab52866628c438d)
(br 175
(br 159
(pk 4 8 0x3d5b9456d7e98a37f37593f)
(br 186
(pk 3 5 0x10c35eabe82d7d97)
(pk 7 17 0x66528254798b7d6577ede84a7252ed18bcc5f7e92a3d8e2941fa3cbebc5317ee3151e3333947e82a1b4c2efafba02d7d8647e1183f26d1e2b98aee9b4b408c2b84425436398bf76518b472e04667be8a383f5f4302afb2558360a3cc6d722a3c3328868143cd71ae2d22b3a204f51936ce51435f18bb8f2ebd4d25f0d32336e478c95f158d22f0d2ffa9df997d08cc82797f2c75295)))
(br 199
(pk 6 16 0x1b86cc95e5a71f93f214f84cb86eda4cc64de3c853e1eeb5dc5dcdd1c89e4fe5c874c51b76bb0e7b)
(pk 7 15 0x17d9ee871bdcdbd58d2a33f51f3744057ccb58d542f8d0747f463fdfaf561ef47a73770d749e27afa093bb09f56a306aab69bebdd30de52bd44afd3b86e42120f879225583d3e210ee30c50fdfa1234b75ddd72e665dc7768f848381c3168dfa35baee16d764fe5c0677758270121655f412f5bcbe982daf0d8661e5297598f)))))))
(br 97
(br 171
(br 183
(pk 4 11 0xaf524322a31bc8f9523c4b081d)
(br 180
(pk 5 8 0x271790e14d930d87d19fee91ff706c0c295)
(br 179
(pk 3 4 0x16d7518368f2489)
(br 181
(pk 7 14 0xef4791ee272a32444a8fd5d925185709ebd454316a8d9237b71a894668ee6cc75be7566483672a30cf85f75468fd5c5590a3da52afdd8c2b546cf0d943e37478583a1fcddc3479c686a347b72f122151e4798edc2503333e49f5)
(br 175
(pk 6 13 0x6e27c1f0ed28556f35f5d9e858fd877a8cf4523cabf53e98fa440e0f9ba9f7a9ae8f66c0e8de49)
(pk 7 14 0xdf6f328d9ae071bd4551b70f87a49694266e6f09059cb77d58df084326fd61f57545207dcdb1d460d94fa8d70d83e86dd7e8a7d5a10926499b855b495e0fc37e87095186ff60d90cab0f8392fd89c30fd5ea333b706c48af6ed8c923786ff4cc550a50b749a8c51957e83848d9ae075693db83eaa671e3f68fc1c262b7dc1dfb07e169f22f868f339c6262d5bc3edc1d))))))
(br 181
(br 183
(pk 5 9 0x7a8c512957220b37991fc84cc1c4334a378b0736df2f)
(br 173
(pk 4 8 0x2fbf6349b818bc554d)
(br 180
(pk 5 11 0x162b5361b1473f643a379567d74713637fdc56f193fdd)
(br 189
(pk 6 11 0x650ccd944d76696ee5f5aecccd771e3f80e270d45776386f55699a6eb98e33616e2ad1d288d2b5dd78ed84e31b1299039f)
(br 192
(pk 5 10 0x1fca48fc849da67ec843809e6f6ed377a7e3736327c6c845e1da501c0f85cd908cdbbd)
(pk 7 14 0xf57d034f94719bf45234867199a45eddc5a62b84c9fa67051ceb955dc2c694c96f0d1e09f18e433654ddb57919c4f9ba907cddb5696f85764c453903a1696347e11fa8f289920fb7037a3bca3aee8f2f0e568466e94469320fb8c638f2695aec55a58dc50eb5de6438b4790bc21568698ff19591))))))
(br 173
(br 180
(pk 4 7 0x4d771d6251b61397795)
(br 184
(pk 5 12 0xc2694c28fdcd81bc1c6979ca3c1f1a4be28e2f391a55e8fc2dc36eb)
(br 188
(pk 6 13 0x219d79f031548a3c349e4040e379509778d2de33244846f072bd61bc2538dd3ae3ad23ddb6307129513f51b55efdcfe165)
(pk 7 16 0x77bac12f56341ceb128388c0e64ce919d6d44a37a7c4c129f133c9b8daf0275dabcf4d28e3f23ebe0eddd6273777aeeeb04696375bbc69bd1f9d60e2df5e0e54eb073ac1d37b4759d6a4c71a130e4aff3923c16e5717938ab69575e72d31baf53969bc82302956199ba8fd1f3e9f9fb23f7364d9c91c8f7a1bdea0e28e5793f1a4ff31ce63dbe1))))
(br 175
(br 180
(pk 0 0 0x0)
(br 184
(pk 0 0 0x0)
(br 183
(pk 4 7 0x386928838bcced29dd)
(pk 7 21 0x912466a7743416694e5c6ab8f47bb4beebeed5cf15951e6289e66cd5ca2e332472be7762797d1408cca44639c83e55eae69455cee8ae66daeb7954f84aa29cddc39245bc6289e77634aef456e1b37837b7151c70c553e1b159569630ece0ae07e0f9c871bc72378d20fd14338d70f872a9c36857250b5befa75c75d7d0b34b450685717d07ed70dade1ca2894646d391e1b772a9ff5))))
(br 183
(pk 3 4 0xf53aec34d)
(br 179
(pk 6 14 0x23f33b281b6a6c2a8b03e427ff181f6388fafb8cc7212f32aabd0e2d0f15e8fa6287d68751f378be8f90884bc3f4fa559abbe8cf69d731c6ed948f93faf55f56e1b)
(br 216
(pk 7 19 0x1b4247d056390ade71a705163fed773741f9fd48acab0f9dd95db24e43ae5beee11f947fdb8e18761a737cbceecd5ca1dfd9e95dc791eaa5bc495d99857f765777715d894cfd46388f998572ad5e19b732722bdbb695bc63adf7cb786f0db4e4bccd85fd95)
(br 189
(pk 5 10 0x23e6663b723c986c3804a4ef49fb715269bc29f)
(br 180
(pk 4 9 0x23f0a6c541f0d944e577)
(br 177
(pk 7 16 0x6e374251e077f61b9ba129b330851f39bba7d7d31caf124ff5f127a03a2257ba66721991e576fd776af0aed1e47ff6af2111cb198edcfd8cc84c70747a5784711ec73f84579c65584f42c339633926365bc0dd15edeaf09ffb31c11f98e51ff78485b8a51e47e2abe248f64694e6ee5e5788606c732540eaee1f)
(pk 6 14 0x361f7056d71a3d3f0ee99cf965436ead7a9b0d8ae1288e3578d8ce128849d7ca7bb0da7e1291cf256a3de80176eec4f8aa6cccaee4437b9c2dd)))))))))))
(br 181
(br 166
(br 197
(pk 6 11 0x8f7784cc52d0de1d5e221bd7d0b579a47b078dd9ab2c40e88bb5e4b9b32e677837937311e22395f413cf48709a464c5624a0f8d4e40eb09887)
(br 190
(pk 4 8 0x545b983c733e81d51438b4c531)
(br 99
(pk 5 11 0x309ee1864a331cebb0d8f89e3334865ec56bc91783f7cc2621c526207c1e1990f)
(pk 7 15 0xc247e3b9d7375888bc1f3689554daaa228afea3173698f2ad7f97a07b20b270998a1642ef09e6f308acc43b5038ee2d3df187a233275fd4620e3f6c21c0ae623be9841dd751c300e3216d7391bda77d8ea8d86f9470de2509425161bc4a16773f61785e8a2bddf0a2df7b2898b8dae10991d761b1f13c642c4effa8be4e6384a26669))))
(br 184
(pk 7 13 0xf6c6349d6a683d7d4d1e713116bbcfb18bbe184a3e95dbbca3736bea2ecd214d0a2b552dbe08cfb1a4c7f434aa43bafb0a3f03e3b84ac28ff8c1288c5289e5761b30944d20f83811abbed8f3e4cd7)
(br 180
(pk 7 18 0xd2828ad0dcfadab8493ec89851e73eb27fba27fba983e0378b5c44f071f431a18d8537632ab73007bacfaf28f32067742936ad04a0e364da3f08629f4efc64898a72c444a7b312b53637fdc8f39990323f0b53763a42ab48fc248993bf1a195aaf2575fdd2a1c63956cb1bd4c40f0991899255f4d93)
(br 171
(br 190
(pk 3 7 0x27215bd7d733361)
(br 102
(pk 5 10 0x11d2ae8b58acc33e2987ad781a8c29956c74e6c660f81993b95)
(pk 7 17 0x32459560b4fec662156c94f98bf875d79560654bcf43093736a6b38a44a69f27cd2bec039f4895e55990e192a7b7f6a1426f43da7f340f9a50e34a9f7f67758626b27fb1d1d6c25312a4f3250d17657997594c7b914fbf8f67d895b1990acf9fb3ed2e891779a13fd0a999e8f62f151bc18309e5fad5c4464d560bdccfb71269277)))
(br 83
(br 190
(pk 5 9 0x1366297c63f59454a1b137aecfba2f5f758b5a538c3198bccfb)
(br 192
(pk 6 11 0x10dceb45275a46fa33e3323d93ebe3dd79ed689fb23d90f19302a9cdd7b147759a8f628e9f6728f78e432d68de2326ab)
(br 189
(pk 6 13 0x6429575a44150328f79ffee84f98cc55326b3dca8d7bef826e9272fba5435ddd7de512a5e31ceb86ca2bb8cc3e295d63329e1066fb8d9a635e061b9f)
(pk 7 13 0xaf0b2a559c95e5593e160616df34a54c9bdde7797d6128efd4f8553e69312ac642ab24c7573d056b595cf263cc9968c52946175d451a4c2becf944a526ef917b051162295664c46657ac5bdba13c1f1cdd7842f663f18694ffec9f5f7e8d9564dd6fb))))
(br 69
(br 190
(pk 4 10 0x455501bada5314c45a7db5d9973)
(br 173
(pk 5 9 0x6716fc225316a0f944522706be03045b5f6f657b8cab49e060325314c95)
(br 177
(pk 7 14 0x2ee03f0cbbbbc1f9175a104f31dfa056bcabaaeb3dd5d89f09e4f630c757955dd3fea5f12c645d9f6fdb4a672abbbac3ed45f5fbde47e4fe15bdd607c0379732ac73b17d7e945de4c08bc65599ef28bf65538d28f2d7667638abeb731d75ffb2f)
(br 127
(pk 6 17 0xf69f008582c9b128d8db735eaaa524da94dd385de731a50db9936985bbc1ff346f033d0a2f34ad4ec778abdb384c3e398d76285992bd61ed5e6726fb)
(br 197
(pk 5 10 0x1f61b6215d9a562ceef2884d9dd77a7e7a61779cafa69317b26eb)
(br 87
(pk 6 12 0xad1628ed7655a7c62c9fb31f98a21d9b1bd477cd8792f528e9f7b31c289bcf7fb2613d319eb)
(br 77
(pk 6 12 0x31aca4d2b9aa94498269f313255de4f985df220b537b0a0c5ec6f7ec4aad179329bd0e464a858134a4fc9ece16f91114a8d287b0a42ade33d26128f64c1c3)
(pk 7 16 0x767dbd84ac4390665a944ad28bd263daeeef4f94dd600f1aef3183da6c9a7ed76154ff33982d37279e8c8325af6515f64dde62eb299bb09bd17d34a724c18424c26ab324bc7d176031898e4c7aafaf6e3e9f3743d8aaab2932d05beca26906fc2be8d6c33e4fb5d86dcd772a51c063daee530335c375e0b0ad8fb2558e6066b8955a578e444f8d29637b288f651fbc4f))))))))
(br 177
(pk 6 12 0xf6fd1994a23f3b09e5f0366fa988ebafafb9eb9bf662bf53e17f99eaa5af114ab71955768f)
(br 102
(pk 6 11 0x6be7abfdd5cb44a4210b249ca38ce5206fb0a531f31c0649731d9a67c0a253c7e066b3acbd4814f77ab0944dfc67ea7ab639ea8f19895395)
(pk 7 16 0x262335c9fcc6e6028de7da18949a8ca69b2dea329b633146c337ab4f9bb12b6a94fba316f9bb6d11f8929f1aa7ee722030dafbec9bcd78ca4c9f94a7a15056994c275eeb0bca629d7a6c45e603098194ed1cfd430329b4ebc45519ea7ad0657f1193558662d3ecc58f)))))))))
(br 188
(br 184
(pk 7 15 0x779a53bf8c776111fc622abd4cc89f29858a390a3d0dc6b402bf8683cfa3d86bc6927d1ec216908783bec77ae8a68f070f047e422dd8d5a8f7a0eafc2078521574efc61dddec93)
(br 180
(br 124
(pk 0 0 0x0)
(pk 7 16 0x2777aac79f755e8662ec7d7595f1ea67dd031afb8a1d68a64e2998afaab8a86ee83851f74ee9ba86be060e155bc677a3f9950a83c491e4798a2c4a860a3bacdd95129f40f62ec0c7795befdfd81e75a8a0f3ecdd530197dfae6286fbaad0ae62b7eef1845252a07c483e9c9baa6a2853eeca848bac777863afddff5d70feeefac2bde1abefdfd9dc57b631146f3eec883c5e1))
(br 192
(pk 7 13 0x66ca34935dc2c0f51fec1535f6ab48fcdaad23f3bb21230eb28eea4f61431eb2d6b924c278c72435c51d23c77d611c926378488c2ae34f839742477612290d5a2b477622eea47991f0961af)
(br 124
(pk 7 14 0x6987763c4f879cdf7c67198ab4e40cd6da47174ad24863e1e348de32ad736d7edf603e695563da9fb4f8151e4ffec843cc29f34f1c743791e497d8d29f3b87368f0a2ea493e31f0f1a46f1186903b9b0cfd793)
(br 83
(br 156
(pk 0 0 0x0)
(br 183
(pk 4 7 0xa6f51ba6bef2a0f98afd)
(br 114
(pk 5 10 0x333f5c0b1ead6d3d1eb2bb6bba3d1981eaf5d15e34f931740f8f6d1146fef)
(pk 7 15 0xfa6f651e5d53199f014ba9f7df18eeca6ba29b4a8f61af2882ea9a7df6b78deaf6384fc6f17b5d98bbb156e945fbfb09cce883feec1f330abf53e79015dc4d53e27faaeec8553fc635e3fbc86da1dd3442ade86da4c27c19ae8b56f4fec6631e164d2431f0ba4c0d22534788f2653488de47fbb19d78493321a9a7c7c8acc95e30f))))
(br 153
(pk 7 15 0xcda61a4eb8de420f101761466b7fece45681fccf428aaeed4d6f2f27078f0d6fd16b9a9a7c28e427ab01218f31fbec3334f18b7d682bf60f1bdb4a87d83c67c6344eebd58cdc679014e47e212f6d2385d4f94701e57441c5b1e34d79309)
(br 114
(pk 6 19 0x15b555faaf4f9449f07ee32a4d6f7eda6ef1151e14caf5813af169f3d14c1d3fc6fd51878dd7ab551eac1f0b524f5e4f83e0f71bbd1e54455d08a15be8f7e89)
(br 102
(pk 6 13 0x4938fdd2b687abc7ab57a99cbbd741c0f0d079f568d21e4fb0ed467f276948f8535c3bf43ad6eec0c71fbbff61e0ead2a0d7ab698a89)
(br 206
(pk 6 13 0xda55cdd9241ab436de8f150b14d229f4783878148fd5a550d569380c29471a51e0291f9267c691bd1ed293)
(pk 7 15 0x1a4c86553e121fb0d26d37da7c8f8639308f8548954ffab28f0de62bf53e13d60d73ec1f0364a84aee1c0ada5693248de150518f9dd83d184878d30faee531dd1367a2a140f3901ba4a84a734b1eba0b7580aaef6f34a53067aef33dd98b4675aee4265de8f0e45))))))))))
(br 184
(br 216
(pk 3 6 0x84c51e250e2d)
(pk 7 18 0x2f769a24988f6fecd07e348b00b5a4c256e5d674375855930dedff4134d998667b53438a451bd59ba5d07e4c1d93866705a6e974f64cd21bff471f876ef46e8726fa3070983adea6af748616b6f869bec6903c58fe7ea7076e0d6575a1ba6bcab4d80b35879c92485b5e4c1c46156da4c0d5f4db71794c7f4ec7e31b8429b08c9bf57c1e3c2ad1f8ec4d84649af9f))
(br 187
(br 133
(pk 6 12 0x6bbbb2963c730fd6ef6a849eaef9b380f1efdfdb2a6c9b4dd6157449b8d399c11fa6c9d5150f)
(br 190
(pk 6 12 0xab4d9ae0e0f299bb1a6720293914d9ae1cc1556dedd3e1dd6047184da88eeb4db1c2d39150e455366b8383dfe3f8542c09e81b5136c711426c98f43c1c0ce6aa7)
(br 192
(pk 6 15 0x4cdd7d366ba7c2c2bd5a060fdc64d366b8de1ba6cd713d384c5f5ee8de6907a8db8d7e309aacb4546e13d8d546eab0995dd7b1c6b93662558694e69d5f5)
(pk 7 20 0x14dd2054fc473d390793016bdd58cf93ba4d461a9b35c1c0dee7b4ce51854d9af7ce6c650d434d93071366bfa87e069caf854e68d366b9a43d57d541e9b27fadc02b6c8a7c62da9f88e0985339bb161b813e50c681a6c6ed72942727ebdd26be8fa6faf3d41e7a950b00c983ce92a9cd7e31b89aac45))))
(br 190
(pk 7 18 0x3e5fb1535a8ce5ead32e995d2782ea488c9b051573776aaf87f9ad54473e48a8c1c1dc4a8d3ffb7ab4ce408fb212f8d3ea11f316c69ba6826e9a4c3c26c9e99254c1fcdd420f397ec9d7c38c7f56e1303dd6d35354d5411810721558d62f49e6aaaa686ecfa7e23b98421dddbd41edede04f2874c5ea1ca6d7)
(br 193
(pk 7 15 0x47e4fff672118725a12295bc85baddc656848a67ed496f3151f90b76bc009bcba4223558dc7488f8d220288d560ae4923f0b299cdff5265bdc610afabb73af0fd8ae9b08cc5b872a90b5c034dd23f0721af2a9ba3eec6724cab4d9afa6eb)
(br 199
(pk 7 15 0x9492af710f498a9b87954a45590b894cde627eb94a8afb3bb3ed5aa285b8f9b7407d12a983d364f4d46eb0dc56de7a7eabb3f4dd42eb0e2a8842808bd5ae329bacab4dd343edfa7c8ab742412e30e1ec6f1a5badcd775df)
(br 196
(pk 6 10 0x1fce77c278be1a9f839e4471197c72dd2f769a03c85ba9f9ada6215683f3af1ec0f51bf427869bc7ab2617ea6b83b7)
(br 205
(pk 7 15 0x559b922254f8789ba694d1d91fabcaf7dd5213078f67f4e529f8e439260f2d29aa0949df51b7406f0a867c99c3c9a1156e257b63370f091b8e6d4d3ebe52724dba26e9bfa26d74059babc69776a69b08d46a5016cd862acdcdebe7d849c97c11a49a412496393f5)
(br 211
(pk 7 18 0x539650b4a478aa6bedd3bb2e9ba08bbda4e68eca6388dad546b74aadff50e9f531d7d364a71aabec1bd4c2ce57c6b3e4dde30d62355827eaa7ee6ddaffd2608fc47e026ea99c934de99ae42eb)
(br 214
(pk 4 11 0xcf75cddf552129bf42c466bb7)
(br 115
(pk 6 14 0x2f3e428488ff2ba6c2321871361194c35fa9f2e89b08c1fcdafa0942ee80d4c69f908188d564c1bf998e29848947b31fd79b070dd57930703b5c6fbeb7)
(pk 7 17 0x420a28dfa6f38d4d7d89e18fd9aa6bec92d30278cab69a1e6c21bd94d360a613a637a8d36118386ea6c231c7d9a9b08cab42a3e6f570844f094ab21e6d3f1386948deca2f04b8d0da6879d79c61bae9535f613cddf0a57dba6b7adf498c75f4e484f17c3a94374983fe80f01395f27cd9ac736252d5141671fdf4c704f358557cf9052d7b07f52fd1b7))))))))))))))))))))
(vacT 194)))))))
(vacT 144)))
(vacT 131))
(vacT 130)))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1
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

private def cellTable : Nat := 0x10007a8001240009600040699a534ed24000d600014689a18001d9a067cd1b3d0003f8000d19c66cceb35000f4332cc40014ccbb2d000c332aca1a864e000c900078322c84002c4c7b1c6498d80067c001dcc5b15000f58007398861e00068619858006bc003a4c1b0461181800311805fcc4afd0009d2fabe40017e0011a5e97980018c0044cbbaed0001d800839745ccbaae50001b8000c9705bcb8add001148008716c5ae00225000022d2b416a59cb6acd000278000716458e00010589618000fc0042cafabc5815d2caae400420adab5000322b2ac400370abaad0005c2aaaa4002f6001c0549512a6a817853cbda9c6314d80036c003060015e52949296a4400162000a3000378007c14450ca2a850005e282a01464fe000a1000408006893c4ec9ea744f93928e9c400196001224d9358004e4000ea001884c931800429304bc99a5c4d12d80064c0011a00161000238007bc004320022c4992524e9212848e00056489218002392047c94a3c4a91d8001b4003ea00086469192368c11c45c95a2d000a222a8a12c44c9ba245311180035400356000924390d21e8640033885a15000c58002d400386000670000420a824003be001f640901206801063fe00195000fd1fa7e4003f07d9f5000148000e0f83dc7c9ec3f8f58005d4002c8799e50002f800140f03be002043b8ed1e2760f43ac839d4420e9212744001ce000de398e51ce72400152000b3000551c2700e237e0011f000bb1ba6e0de36e0011d0009f1b26c0da35c719ad0003e800668d434e0008a348d1800724001386799d000d819a660d032e00146328c980055c001c06398c320c58006fc0007a0008300011800850c02fe001fe2f8bd1825e0c22ee000722e8b91865c4003985b96d000d08000c4004005996500030162584003b85795c2d0ad16a5640018455955000a9800598a829c5494c310a51aa5211028e000d30009b80076400442001f22789d800094000a44d934270998008309825c4f92d0004b12a4a4001084992428091142484003320005d0006011a4640036445914238898005008821c4790d0006e8002d88420e001db000e3102404001103f8fd0002680079c0008600013000060f23c07a1dc3d8ed0000c0ea3a07c1ce000701c871800154003c0378dc1c06d0fa364000f2000441a8698002b06819c358cc2086580057400198318c41906110a304001760016e1785d8005a85c16e0016d000de800794003742b8ac160550b22a4002b4298a4168518004f40032e001ed0003d8000b04c12c26895000f180075c0004e0005b0011508a224004120020610841086200460fc2387c1203d0921e40036c1d87413839800250380dc2786d000a18004b8340cc1a864140310be18400302001b40b82d8006b02c0ae00117000bc80026c002e01384c0a0250521202a08e0014d00098042104001ee000c7000e203a0e01e06c0f834088198003ac0031c0b82d0009002a0a4003fa00058048118002781003e0017e0380d8002bc0034805814030098005f4002e40380c020050260201800c1780428801

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, true), (180, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(vacF 130)
(pb 3
(brp 135
(vacF 135)
(brp 126
(brp 180
(up (br 200
(br 202
(br 194
(pk 7 23 0xb6fe753117bf92713bf6273b1b1f8044c8c6dbf56b207d328e1b31b5bb96f2fa755c35e9cf5dc629528502cba6fcbcc6d63b7a1e5ea7ab0e1d554a3f0492786175bc7c9cd4824e5444bb5565e730e528c0e29627efbbf927360576f0c5dce764120cd47c9abbbf70c1c7cbf594f1893d567c6060d8305cf9989aaac7ed53a95716678950d4e56a38938e6bd4327a1d91)
(br 178
(pk 7 14 0x5b49e4a6fdfc6f6f0f27791863a635a37a4d4688435a4637a429426df23dbe3e2ef90381c68df262fd15be3e2e45ec0d233e4f05ef8346c9e75430c74a29f3495c5fb41a75277ea5b1f5b9b16bfb90758afe79f6f7c610b68aa191723dbe3ab7fe331362c9b3a8274b3a8b1f83b0ec8a42fe34327a94c68ac7e1555858399dcaf)
(br 184
(pk 7 15 0x76bde9286fe442c311887bfb5b1fb97c3b0ebe02aac98f529b58764523061fd40ec3b7f3d8d0392def75298bf9f226c868aea08baab2ee7ed7ecbe1a1dfc847f3db0ecbc5ac93d0ca9a50308469befd9c469ee2a1d3)
(br 186
(pk 5 10 0x6923d1764e52bd18af456341a36ee1c3e164797c3616973b7edfc177a8b73)
(br 162
(br 110
(pk 6 10 0x4502f93c93c626d3e7b0f98d91b1b435173e625dd6c7b1b42d09f5dfb13465f9121ae7219b22affadbf)
(br 106
(pk 5 9 0x17e465e5f35a16f73d0d9d4f8cea23c1d97c185d43ca9425f231335a5f92bdb9)
(pk 7 14 0xb6799de5cc3dfa73d2e63596c36fca34784764c03d75f772f0b28b9344b697c03715be76204f9ed74d816bf7f2fdc26890f64cbe36f906f6f07c1b139c7e5faf776ffac3f2f02979f6234b739e1493bd12b23a8162e4db443ceb172f2fc1ffae7b2c4ef8f2325ab2cf1beee45f0ef45db46c8bb10540d15a65fbb9758d)))
(br 182
(pk 7 18 0x1a3679a652c3e973b327fe860d219bd20cf939ad09109a5c619dbf4d32ed2785b7e454e23dfcbe1f30526d72f7edf910d978bc4767848f6843265e6f7c7a15530329592f452dac86bf9cebdbf22453c24c6fe8c222d277e77d611723c2d2f8689afc1ff14b052f2fbb44c54fb4e156761ecb78a2b4ef292f36776fd91ebfb9096f69d8cf4a4593c9d8f93d1ffb)
(br 142
(pk 7 16 0x1fb108d84a46b237ede591a7cab1de5d6b45a84a0c7df57cb5c9ffd7a11ac91256f807f6fe7f01591b3bef472be18eb405f1819dcd46bf8b2917a1cc2d030aafe993d9de49c5b9279aaca195)
(br 106
(pk 5 8 0x94128d06cad769f0f9ad27836ec0c56f3e6b42dcff17e479193)
(br 199
(pk 6 12 0x15bea7535956f05a9dce5973f19ddbe37e72bdb2991a44ab22776facb5c6b511769defe6c1f17407f8342bf5adcc94883)
(br 214
(pk 6 9 0x55ad9b15a6564ab1b59ed0973e4cd1c6ac8ab1ab626a736ad7c6bec5bfe5192835adb5d7e23d1bb89ff)
(br 102
(pk 6 10 0xd8ce7e359be3e3616df9be89e145c971f24d65dc3cb57759a6df911defa1371cf464a1b1a8d818ad10ac7e58eee9889bf16cfed)
(pk 7 12 0x4a359fc4ba3a2e24ff23be7f12bbeb9fcfe8fb446138283d5d99d6d7dbfa9cb84a3bf7f19fe302a9fb7914defc6c4aff2edff5932d9196c3ddf77059e3d5638f5ddf69da99d708d3c460b3ad6ffac9b6836992364e028ad6c7ac9c4a1345dbe5cd93a36ffac883))))))))))))
(br 194
(br 178
(pk 6 12 0x25cd9a9d4598e0a1f95351be96fe6cd45af0d9a8ab36b2462f86373e75279318e7f28370c20f16f72627c9eadeabf9)
(br 176
(pk 5 10 0xc5c55bd55a76aa593c15749cef3505c7e2c16f94b435395)
(br 192
(pk 6 14 0x76a8ea1cc1cf7e35a31b0fb9db7c3f1f0493c2aaca766f9b5e974f7948a47cd97eb24f62437cc5eaae1b2b50624f3982c337)
(br 198
(pk 4 8 0xd9a8fc469eb2a70bc5aa9595aa06ab37)
(br 175
(pk 6 13 0xf5a4f591b3a8fc3e397b62c05c12ee36a48e5031b544f29271dadfd77703162abc24ef78b656a8361be22c556e7bfeb4763545baa193c064f0df135559facb1)
(br 144
(pk 3 6 0x1946c7e6abd4b)
(br 186
(pk 5 10 0x88e96190395355e81e180c8765c7111d2c38301a23a9)
(br 110
(pk 5 13 0x6cd54e11b542eac0f031b1f86daaf0fd4e0927c36507cc498dfe5cdf8d87)
(br 179
(pk 6 16 0x53c350813cf2f8daeff43d92199d4e5e21fd13b6df16c39497f74616432f05d5bf81747c7aa74b94b97bc319274b04984bd89b)
(br 182
(pk 5 8 0x2f2aca03d5a331d954f64bf0eb0c5556df3615293f)
(pk 7 16 0x1b79e382e7f73948085bcc236df8325ec45e7fab0fd929ca70ba5b2adcf9832b20e8ca73f17b50fa9c1c97558632f04b12acd7f80e07775f6460f1397fd9b2a7f3aa58faac1fb4adf31739f9d80f12964f4a7fa5e539d413c518bc755f6a7ee09148938e63f3e24f6d2cbd8aadbe6c62bd6b0c2fced941ddcbf0eb57dbb83c36546df0b4f)))))))))))
(br 178
(br 196
(pk 7 15 0x160640f9735a26792b8e3c1947bf6ed179e4ea13232bbb48f16910ae278fbb45e15b23bfe3b91e6afdb5d2e2f4b91f173a83c99103b00f56f1645fd0cbd94260a47832965f773b178f87d2da56b652e857fe73)
(br 198
(pk 7 15 0xee671fd6dddae57d2bd11809de4f5e8594d7a9d858339e172214a1bcb7a8bbd25e87fcea7e22fd9b0f8076f84a612571fbb4318841fa6d37a7f1f53160a5e1f8ad41623a47c8fc3b)
(br 110
(br 192
(pk 4 6 0x131ccf09ae169ad4edc9bf)
(pk 7 16 0x193a98d945229b1b43986d568a96bf833aefd9146c5a8c7c21997028383206628214aa0f973e0a833beb6fd9cbf87d42368c0e0c8da5d193f05a9bfb55e130652abfaad0c0cc53f9aaf9d81cd54c6fe5c46b2f6539d978362bf9584c427f133cc6d3184b498ee3d3c2ab1a978b9fb7f18e1c4d14f8dbf4b4d774bec7ec737e190198a860a5f3bbb))
(br 192
(br 90
(pk 5 12 0x436b9a9cbc93d0b5942b824d57a28d9bed74ba9bf93)
(br 111
(pk 5 9 0x1a5169afb1f6503af1de0922ccb925b7d2446dfa651)
(br 97
(pk 6 12 0xdf3381b9f27efb3fb80c694715df6b9141dfc5bf48f7137c8f3f8b6d8c9d31a652e1a724c976b8cf146704af34a2b519d6c6bfe57)
(pk 7 14 0x1a514cefe0e298dce5a4ba0a3591075f9f44ca63eb6c41f63d78cdbdec86d15fe89ad80ef3df97698dd7e15ec8c6368397a0f6594d746e3583aff3c784572f225472b24456071cd7eab627e7c2784570ae0ebf2218fd7f151fb218acadc1e4caf5c9f85cb21377cf3389e1de0f31a65e8bbe650ae63ddfcea43779325517eb5))))
(br 90
(pk 7 18 0x2371591a47b1c2dffcbeafda48bd1ac7360a0ae0a6a2d94984b932c8fc4cdf29585d55a64971fa64de58cf1b390561dadcf8093d86174d436b26a79977f8760efc9be161d95c193f14133118ded306414dd15d77e35828323f14628a447e1a5dd8045470ad66c39a9a30f32696bb558a9f94d15aaf)
(br 97
(br 157
(pk 5 8 0x339567e0c82e6a6f99c5b267e479ad311e1c6b)
(br 187
(pk 5 12 0xcafd9de31a280ca63c3b071a713383adbf677fa9c5fc1ca503ba80791c5726b636f1cf)
(pk 7 16 0xfe1f8d3f7ea064da18aa59562ad0cfc0ca2a59b8d27a3bfd4153ccf9a91367530ed320ca2d3fa1115c14fb2896bf61a1cfd910b45747e78d63bb7cd93d0f3d1d142d15fd54ed8195343671f6b7bf6534f43e0e1f8f8335bc69f1bf6fa0eb7ea051f94a075345753571bf1913ada848a5bfaacdd43456a6c6bbb)))
(br 111
(br 197
(pk 6 17 0x13978dd6deafdb3c751ba2fc622f983e64e997efadc4ca20e03cc2373f2e8d246997a2b5113bb7febf6d5dde4c998df18d6dd07353ab11f1d4c437313edf2219)
(pk 7 16 0x1b88cb4ae27ec3b1de643f771741e7254c28a1f19f307aac07bdb167ba871a9e67f6fc8e25dc7c5c0abff7678d3fcb9a86525a8bdc6ef8b48a0e4c6398e62ef2395be39f1ba358e634c3e0bb737c96799756b559f85515aaf04b07ee138d2cbfa3feb3c0ffb22ebc5fbe1934a1a651))
(br 181
(pk 7 14 0x3ffb0fafceab2178ffed9c696e931ba1635930122778d3abd73c23a5142cbd2f7cfe8675a2990868fd8e755e958164cf899d287251486c73a8fa2ddfd077d3451ac73a87cbd17d59e0d0b10cb32a2af5fecf7)
(br 195
(pk 7 14 0x77a9d94971037fa2b2f5e9efc0e5e926b535f9a5645ffd67b7c98cf0e167d27b64995da483b0ed7e44a530ecceb22a3dccb7f1c55a648965f855bcf8dc557a596933af419a65fea032cf0e449ebd4375)
(pk 7 18 0x4b0d06a5b6ee87221f66d5e93c8dd99c8a7cb6fe8ae45b3398d3220abd22bf9f4b0b11efd8ffae2697dd0e1f6e8aebd051ac8ddafc67ad8716d2d6fdcf8cf279de2a615b0e0237536245cafe6705a4f1d417b28eab0133a29581dfb1f0d368dd15fe937f0d22bfd6d53ee67bb5ed9))))))))))
(br 198
(br 186
(pk 7 15 0x6aaad150c37131a67482948587e993dbf8da265dd2e8446d33a5ba377ccbd65228611d27b6ea1cb293f9f6a7f6afc201d91f9582c0ccc6c702431c8eec619e8b19f5dac8ae29ef163f328ddc68619)
(br 182
(pk 5 10 0x4ed6367d353849c766797ca75476d9d95dba1e3d9f11c433ea65765fd91)
(br 106
(br 210
(pk 5 10 0xba64f636351b2fb5b0103c14f8ac8a5e9)
(br 218
(pk 5 15 0x6aaa0cbf9bb4c4c7a86ab2ee672eaddea5f2b9f222b1bf3c7911bbb4ce9)
(pk 7 19 0x955633395f48ddba44191ae2565a88fa6ed0c2c8ddf675a6a88fa436fe6ea8f2c55531a5ad93d2b47bc173503d5bf49ba6eb7431b0642ff809f17bfd14acfeaa832e3b4b5e756b1cf6097f3a856868a5e2b859c93c95ba3e4c963e7f4b97b1d3b3ec5f97b2ac91b683f64da3ec94650481f4c0514bda9fc328f)))
(br 238
(pk 2 2 0x4353)
(br 210
(pk 5 8 0x14a72a8eeb03c99fc9ebecf72c278f8a50b22572dd64561f6adfe9)
(pk 7 19 0x4627d6d456dd771aef37735d322d4e2c6043f6126556d4675eadbe8d62776164c2f371da184a23fc95c2b998df22ede64f6fc94e49257a489a5af2c17c6c7f76b74b4c9c8af48309626df8f5a4dafd6593505cafa4970c875bc2d3268eee722dd5777d26cf8fba52dc5da26366e435471a9b468ed4da7f133779cb3b))))))
(br 192
(br 162
(pk 7 15 0x14367782f73680637d6d56fe1978090fe6d7503fa7bf1ad18f09b2f8c3a5c8e4df82e1b6905eeb25ef985face7958174db9758774b3f49370c0bbd6f78486c4dc87353fd064927e905d69419ded24a5fb1)
(br 218
(pk 3 5 0x4676fe56b7)
(br 141
(pk 6 14 0x53cf76a326e2446953312794a41bb4ab29929b4a3f3959e3b3ccebed31d2ca211c9ecaff)
(pk 7 15 0x8672753e6b72dbb488dbad4d169cbca44c91e54dcc3777e3f3e3621b923125118947f4fa52cd21e7a4e60b7be34935de7a454f6e34ee2387d32361f539285604be7b986cd72a948527d4e0791cbfc8a2afe3994adce4c4728a1e9118c2aa8e8a2f37057a7ffaa960d46ad26c9dd6ed4615be349a6a72264ea70ac2e478e921))))
(br 188
(br 90
(pk 6 11 0xfc8d34b149b90c88f8c787672219b8df37159087e211ac17f6fe1ba1911770ef545331011f1686543109a7)
(br 186
(pk 7 12 0x58c86bd5f67b35435fec66e58f48d2447ca4ba7f09c7d2cb2963f0ec6290d465703b742b9102237dbe67d7ed2c4222be36c705716bd45431a174faada88f6f9ba47d466307294be1ed4d64ae07dd1a6e82af48c302c861613ba44db1)
(br 218
(pk 6 15 0x75828eeee70601e5df8c7e21e2b9755635dd8ac131f8595ff6f8436bb8b19b47a7bcf0d2f8afac3863109c91)
(br 111
(pk 6 12 0xbe3d872296fd8b647f81dfc8fec44fe44552ffbbefb81516a7f8c0c34a4261845ad74ef09218580ed61bd6dd0e0b393f8636e9cc8e47f6c4d24442d48a96bd69df)
(br 181
(pk 4 8 0x29b78c6bd2dd2906ef6d2a7fb45)
(br 106
(pk 7 15 0x31c2775630e18b1c38dce5ec1e172a6d207bfeb9fccea68fd51ece4a4120203b531f2b8841a9603c3884d203157b640b27e91f552a29ec3f3169a6bf14b491e07a5c0457530cef30c715191)
(pk 7 18 0x1ac56e5f0b4b091f15a1889130d798be390619e98ddf1aaa879ccaa033e6b703d0f1b94c6f7696125d17e2fa79ac090080ec56e4ff48d54aac48c5686f61b8ac84a43f27d9012eed238da6fb3488409744300f7093dbe615b4af835d69eb6e86a4933bcbf9e6ea9fe8436636781db2ff39a6c80523be8698456bf6232d261a6fc1185adf9377b65fb187)))))))
(br 186
(br 204
(pk 7 17 0x1204a5be67f2fb552d7b6429a95d8483a5831a5c315a332887a9a5c6884be1ba2fbd3b6aa5d929019049b9f36aa5a1839a52b0b85fecdf025fd7acadf6aa59b956375ec314c4e7cd2c1c0d0d89b07e2a58533e687fc24319ec56f2d28ab5)
(br 90
(pk 7 16 0x6a3e1220cdb3e9fac9ad337c65084f85aac2e559ff11b5948fd3711698f9761922fe966c2d8aee33c9b997def5d8ad96aa192296d5fd86e0253df3698830dc93b28d6f4a82b9598a5d4709395c0caac9e462c3)
(br 111
(pk 6 14 0x697c9387daa5f71e4783bfac67edbec74b9fc1b8a216c27235587c9c971afe18d2c977f12e7c7e06a6c5636ffec321f7f5eb7c453ef7aec550c32452da87cd48dddfdbe73)
(br 181
(pk 7 14 0x320b5aca517dbcdac724a2b48699735bfd7c4936fb7fab1ff6eb1b9aaf4a29485a58c442097f718e60591ff473f847d6b8b5d8aa5a1a286417d6341f5ad14a469fb452cbb5eb28328b648a863f4b0567a363f7)
(br 97
(pk 7 19 0x53558fcbed5091db5ff916aa7a7c22b23ea1cdae356323cae0dcfe1eee25f12b5ff8fbf22479ff9ca637ac7f6aa27bca051f91e1a0ae469aad6cac2b9123cdc15fc2441c508aac2e3f1cd2cf855634ab8a2b0c1cfda984e2b81d157c3e7b32bfa1839edc6344219)
(pk 7 12 0xfec74b0adc5f4351563f84191fc3244b7c52cdc49c6e4f159cc2b0e1df7d12bd070b5cffc3e771f5b965f2edb9aad2de3d7a8a570895f32fec3a5864ee0acf9956f1fa4e3228aac67d7a570703a5bfb28646d9))))))
(br 162
(br 173
(pk 7 15 0x3f9e5f5b3ab10ea3dfaada51accf55d8c9f0c271751861d5d94344ddc3abfd8d562ec30dfe4e09d65dd6c2426975097adbf7238fa2950f7b1ccc202e3e072ea12f559f87e3e3981be3b6e5d6c45938c731f30b12fdd361ef710b7ed8984d9565e8c05f3)
(br 97
(br 95
(pk 5 9 0x52b65d9c9f3064eb563a8fb278fdec36d59587dc4ea3f1acda8781)
(pk 7 17 0x349f34315f5928eb2362ac9e8d9cd679cf51b067b90cf60200f1d832ea4b9633680a3c18afe9a5fb10824bcf99ec58ccf4b1cad0d0b4e3c968be477ec1edd158c20b82427a211b97fd867b48a7683276bcc2b692faaf633589737f171eaa12548ffb0b778c39ddb7d815da0425c15c6352b4737e4b45b638b8860af33edfb051d631a2c66c1f65dd7eb5f))
(br 111
(br 184
(pk 4 11 0x559ddfb0b559f032af1dfcc2cf31)
(br 204
(pk 4 12 0x1fa185516f30a1e163ecad2b12f)
(pk 7 13 0xea2de16f06ca1f433bf4b110eda4b48d717c1a4b1fa897702768e35bda5ddc68c563ed8b9dc5e1687b4a2deca3d6b8c375621ac6227775b2fd8dc8b584fa469b6d7773e1f1f9dd6c26196304fa4d30c34d8c5d2fb6d735619f6fcb5fc3d63e33a84816f096ab158c865b96f6978b8d2c4f2b1b918a1a239bf58cedfd61d5c58a28590eecc293ddf3)))
(pk 7 14 0x52f86b1dfd56191587362d516c261b56d2b91fc34bedff5e92d8d626d27b184fa47bcdce267d8acfa4f2d89bccfa5f76825a45f13aafc767f73b2feec61f5b0f9f79e3d512fa1acf73e9453df704eadfc14f6756d0a17ed9fef27bb89fd157f5df572aaa73e8e7ef1f4f7e87a5c5a61279f00907afb53832722dff5d58d9))))
(br 182
(br 106
(pk 6 11 0xdd51d4c5514ae67b2a2a301b73247358281628ab2d902a2d14459d9bb2849f8126bb8c1e824547e7f2991cf6e4d8719bf0b9cac81715ac8c4e456b29690bfa47dd)
(br 90
(pk 7 14 0x14ead51d0d1427a2adc25489ec7538faa3a1dd9da26092fbfaa3a18ad91ca2398e4f05450340cba5e0be2bb453709159f81509657f6f9b8ac3ebca6ff0c522b653f93cdd51db518634ce58e8a312f863143396fa29b8274d4e8aa8e22dd3945374b2129ff9b0badccbc89d45eed2a862f4337157196ec6d594307fd27)
(pk 7 13 0x348f8dcbd0d2ead9476bcc3eab621f63f7613faf2b7456c806e4456426d771b2a4eb7159785ad7f4c7c5589d4a5fac97a9b29b86e2cfc31b61aee0b48fd2f8beedd705a9b2ee9b)))
(br 90
(pk 7 15 0x1ab85c4f24e7f6ab60d2f05371637c4ce57afb11e5233d05dfcd7220c68da8f2f9821eb229398d30631dab695a67afef272189e61ba3b7daea3c213c933702172c9c0f972a0d13a8e2233d15713fde5)
(br 218
(br 166
(pk 7 19 0x33a30a397eab1b352acfffb0af1bb7bff23cf7dbb20df23dbfeb48e49c0ffe2ae44ea5596fb5dc8983569e7fd177ec8f2ba30876bfea6d455777eb397ec428b9b3e13351a9f19b3e344714a867ffc88358fffafb015323fb06b175da8c6c4647f60eec17e479e18c8fec92fabd2fff2b)
(pk 6 13 0x1aac629493f5894251645ba2b1c8d87d4d7e351bbb59370ac6d64bcd412a97f2f133707a467f536a7f367d51c73fd91551c3d21))
(br 111
(pk 7 14 0x2c644096204ee8e477aafd697a423c34f69677fac4dc24eb75da5e9860ffe9106565da5f0329644bc6e8c6b6a7bc89a9eca888719cbfe943965e691110ff2fbb0593291bf950c43ba2da9e965153e01f972bff288433fb)
(br 97
(br 106
(pk 6 16 0x377f89d3155fe1a72444f4aa39a4be1a4618842de138dca82a28a6ffa4a4f6565e3f8b3d04c691ef5250502e4408ff49550645729f)
(pk 7 15 0x6e4f53374e5483915c9bbe784dc7eadbb4478b70ba1eb26adf91bb157f56caf483506424e4730ea1207b778ec05e5cbce4a92e1475ad7652f329aaae3b153f941291e733553955c7e773e1c8256e7e0cdadf21e3f6bc760effae7136717cfb368576af30cb2e1aaa8fc255b9f025761a7797da81f1d9ce1a5f798afaf48ef1b8ad2e1ff))
(br 181
(pk 7 15 0x1fd76b58ffec84bc7f215fac8a4546e07910df8a9481e37fd9f4272f5272c9b8a9784829fdbcd657607c471ffe0ac7cbdbf1bf7381e88e47f90e50b5cb137bc05154ff6090096ba3d5bd57ef3f72ff83bd2c8808341ffb2175824f5a2eff08412f5a63ea1f5fbb17dda0105d147cfebbf50fd133f6abcf5f95e9)
(pk 7 19 0x5544e99c8324728bb29094472ad6b5d8ad11c097c688ebb15f58b7096fce7492cbcdffaa387f452b3f6ff76085fc951f4c5455ad956b7ea315587c0f55b8fde0fb12bfe21003dcbe7fed1f9f1a1ef15bb404e6d9dee7fe210da105285297dc7fc3183486ec01309e6634c6e87ab7aac5f14b7613a4fd884f50d0ae47909f96bd53d9)))))))))))))))
(br 198
(br 194
(br 176
(pk 7 14 0x2d0cf316c597af45fcc68f09b9e2cbd6e1b6798ac830592d4d3c7a3c983e5e2f5ceb4ded02cf39a5f90d19cac9283f862e989a8dc9e3139490335163ebd9d82f0ec3e05cd57918bd6b4ca5933d83e2d0eedabfb)
(br 178
(pk 5 10 0xc75931cf9d52c9e0154fcf60f26678be4a3e6934dc2cd39a93c161fc86d1)
(pk 7 16 0x1f2142e82e366ab38e053562c3b1762e8fe765e362f1b46176cd38172f9aa78f932a76f95ea1c93e594bc67931ebb7b916a38db1b7776876afb16ca12432b9305ad97cb17bb55db71948ceb4bedc9d8ae9678f6a2f4791435efee6863cbdcf5ba21393e17a5a647dab0ec5e6c16bdec45a1a686dfc5f350dec9bf256f1fb08eadccfa269db56d6b74d4f37)))
(br 178
(br 202
(pk 0 0 0x0)
(br 206
(pk 6 14 0x5e95d4d032868a0341e45aa6898ecad92532f222b1abbbfc519c26fcd2cbc37b8d47e0cff4ad23762a89e163a43451b064764914d13fd91428f5a2b41915df0911dc3b)
(br 184
(pk 3 7 0x599e2a68e92753)
(br 197
(pk 7 16 0x7d71229d8ea68d62f45574b7051adf4986b220bf986c4c577f3f84454ff93b2ba478beddf217a993c4fbb3df4ae445a774b23dc44dfb0bf0dee26fad49a4df855bcfc6c873b1ac5924edfbed228aaa29d0d115abcc5517af6495bc286d1dd)
(pk 7 15 0xba5e3e570fad63595d1f872442e363f2e82a9c6abd2b2f269d61268594cebf23eed3f85a44142d358475141d6172052257a509644e6682bfbad43450fc74c4ac5e96ae91474ba59451d227c082f9a0a3e1afe86052c9a95285505d291dd)))))
(br 186
(br 106
(br 184
(pk 4 11 0x315c50b0f818af4a7b5da1ba3b1d4b)
(br 204
(pk 6 11 0x1e66b17f828ea58582cbfd1d8960d3b4b92e7c74d92c2a9b416a6cbaa6bbf32fac6968d5f997dd1d92a18d)
(pk 7 21 0xdb49c8d27c7e8696bd225f9a85888f9b0fe5fe27895a46965355f1b3e86963a8c5ea5fa8587f9689b6547816d27c12aca2b49f4b72ca34d28634cbb1d51c0d1bb0c791efeb19f6e696a8f4c1f6397da510de8ecb21a723f7476718ea99ed2cac7aeb97c8c8f0dd5)))
(br 94
(br 184
(pk 4 8 0x1142db9e950d7635290b1d7b03)
(pk 7 18 0x148a467694cff12af94d14da29ff1f5eb394b5df535a1b859deb2d524753bfa2907fffacd3ea7ab507d9d252e640b960b27afd647cf5e63296d0e628e94b4c1133fdaa861696520fb99e3599c9ebe9de5f7f290587ca42f8becec3a44a7d79c4533acfd77738753b538e58c0ba76e271aa3a64999658f55e3ca4ee778b133f564fab3dcf8d))
(br 184
(pk 5 13 0x149e456374b5db297c33d33d85aed9468b6cf2fd35db287d2cdcf66d8e3dc31d)
(br 102
(pk 5 9 0x6b949ae969c78d7778ad212ba3b4b16e425a13eba31e96925f9d85d20d30b29fe2565dd)
(pk 7 16 0x35d36f10766b5aeaaa928f0b45fd76e69d8a594771fe83e4f53f56396624963e16455dee65716e66938f2ba9d9aea5915472ba52b73eb349c7a77eac72f8cbd646eea50c4f38f3bce07c1a5c71faeb1411c483fc8db4b09f746e91828c139ba96451b53748a185b490ef7b9b)))))
(br 202
(br 182
(pk 7 15 0xee1a6e651dbde770d538f493cd7f6b9129d342ced6bbfaf04e6bf8d31edf8cefafe86c70522432314182f4353795d8847b51ccf0d38dfcce5f2282b7e86454474427c3bfb0a64c2ec5861649c34bb0699c55495e229f0a0bcfc54d24ea7fbdd)
(br 106
(pk 7 16 0x2b1307e3dbf1a82ebb78f1d0be7d1098b647932f2539e9785d81932523cbc56b6f233415ab18c48a9a28597b471d2507cd50cbd4c765caa790bc948f6d47110b1d7f693ccc8320eadc16ed7a9922a8ee3)
(br 188
(pk 6 12 0x82897f3fa305b4a4f3bb82c16146b067f1a5385a27f3fe90b4f2e5f082c745b0bb4e28ec1dd)
(br 176
(pk 7 16 0x163d32acb7c9afc471fa4a9d979199e359cf4dfaafab462ab6de6953fc914160ed8f7adface49e37ef99a3d4ed2c7499353b452f4104d3b8216d20c22dbc3d4eeefb447a584d2c209b7b59efaa726bf231d4c556ed6a58c26fceb3d76e8e4ad709a9c3d33cecfccee968891ed74b1e9f8d)
(br 166
(pk 6 14 0x1d6ab3d4340b060baf517ac56957c41325068461afe2b5cf499378f5b5eeceb67a696e0b76068f1b41a4a888afe4a0337e82feda456a560309441d931a088d2575fad2f8d9f)
(pk 7 14 0x10c860a45c67c2ee6a55899f246b7bccd0e8a493cd17b354e834c7f4a3731dbcbed2adaac8f14eeded29155ad8f5e6690524a4792920ff0f7bd30ea09e4fdd90d34bcbe49cf2c77f411f05065f6e27f7c835d81fbde0c1763bc9f6e94c5))))))
(br 106
(br 184
(pk 5 15 0x5daa94c4938ac14f65e9aa63aaaa582c84279f3dc5)
(br 182
(pk 7 14 0xc629d892ee1aaeac6df9e3d66982ea38354cbd320a6e1f97cbd14ae8c42859322fa64f7ea8e427c1ea48d74f6d697caeca1ea9277af670b368d0bcdbd972d4caba2f17b6a1a3e68d72e6fa16df9c635834b181e174ecdf9c6991f33121a4ea6f0caa9a0b6579dd)
(br 210
(pk 7 16 0x3ae373d03c71a6669c9ec8875ac2020ba4610dd7a7532a60a562695c8b48d5a4746d3a9adb829f9b3932999cacc70d89b1da96db445633747dda294c0ac552f54cf9c91badeec3592b7025b809e4f7de6a2af0a6eebda66d472a38281e37e9903c14e5a659f7f)
(br 176
(pk 5 7 0x2da249651d5b264d9f0d4f9adc8f9a1b639f79)
(br 188
(pk 5 11 0x15d4c2c373a15ce42c75bb2abf83414249741e6fcc78fc1a2cafa4793dcd0ebf9f)
(br 174
(pk 7 18 0x15bc09d6b8c0c4ef2d248d934b035e4ec0e15ae5d3b15c1e18daac63e8de503339b8bedc98bc6e456e3b2c467b1d6512be84fdae7b7601308181baf1371dda3c2b2ba53491b17a993b6d352b10cfa610b49091b6ad2432f1bb386ad26fc953b15db6ec98bc5eda6a8f79)
(br 204
(pk 6 11 0x4b5fc21b1eff760b1d02e30c4be9874ddec894ce7595302e7ff8625ee74ec6cdd4d6468ee5)
(br 177
(pk 6 13 0x1ce5e11aa955bf28affc08edae99c052fdbc3103f2af35caeb691423fe7e0fd45f050be7bf56f7907e8a7794472c68d564771cfcc352e7bd9589b)
(pk 7 16 0xd42d4c3ed942cd407b3e90d46e9bde49c6e21caba51d057a6c2531d020608b09674a0bcaa3ba658ce2261435ea2b525af4fc9674ac2b9111963612c2e0689ecdc2b0d4171fe9452bd33482a28ec3bb09d95c6e99caf)))))))))
(br 210
(br 166
(pk 5 7 0x1e5cf4749dd8419a45e5f25637e72151c9a3590b8e9f)
(br 176
(pk 6 11 0x5bb47d564d65bb328fa497a3df22f66a2b28d3e5103e734749be596ec7cca35ab3b)
(br 177
(pk 7 15 0x4a754d32650eb903c2e0c8ae160217ce80863cea9bfccacd528d4173905f841287a4cbe997f05a983217ade0d15cb795262847a38980cade8e273b364ec8abbf0eadc5d1b9bf0d9dac657d5)
(br 182
(pk 5 9 0xa6a706eb72f0d099a0d29cbeb7340a5f5b3715dfa5720ecb6ed178dcae41dff)
(br 112
(pk 7 16 0xd1c94938ae825233af0f5f08a765a63582c0a58e88d7bb4571efbb30b4aade751c67b65dcc036324e524b34169d8aca616752e6339acedfc9d9b1b9a7735fd2fe93d06ec37e2b82df64f6105a9c174a12d2572531d7f9937)
(pk 6 11 0x6a24b88d771a9db773b5e29feb891ad899590f4afde983b7a9fdf4c9e3f9ee58b37259d06be4154aeb73066994c53b44662b2a63460eff8acbd3434a54d1e1bac8eb6e5))))))
(br 90
(br 176
(pk 4 7 0x9a09a8bbf2d51f3157a3a9a24faa57)
(br 182
(pk 7 12 0xf430dd6ec7499a1216e49c997c44adb3c74997fac259c1d43096205e12fece624cd74967b5d3c8cf6f9c2634a70aaf7b3d247d98858efd2b826574ae0ea1cd097f00df45a18e8aeca6eed6d)
(br 177
(pk 6 12 0xbd653384626b706287261ca993716c4e28595cbd8676ad9f26fdd64c3ff58de8e068c72fef96d07595dae4635243f0714f5a36520c9d5ec179)
(br 141
(pk 6 9 0x290945650ec1058ea0b2b10ea4d650da8019a3726b2cada29650eb532b6a09062a3)
(br 175
(pk 6 13 0x22b294cbd9a3bc43e78bcbf994681fd1ff2d2e662ca6a2fbb5fd3629ff94e82ca34a747b894dfcacfcb7057f964b051d99025d44c97b53117b68b)
(pk 7 14 0x1e46e9bbff47ca3c8bc4a791552d94699efa8724521a03d16095c19a634726caed23c2653f27d2ba3a9226571a96cdbaea487404c2b738c984d24e226a702612ba6426687be2a9df2bb7903d2d94f94115c295e1249e6a1832d84e6a1addb696cae990276a0c9c8aef2027386ed3202d4c69a28b))))))
(br 184
(pk 5 10 0x823f15a490406987f8f39030dac9a9ec93e54b533743)
(br 188
(pk 6 14 0x16c0c2ebc8249247868ce7d56f2e8fcafa4a4673e4f19d13574901b47fa1b4e048ce263ccaf152f54556099d2e0327e95394af95bc6c3622c6d8b)
(br 181
(pk 7 17 0x2377eb13ca025267008f87e3599eec12aecf93f4a33b0af7487f146968e6d73af7ac5716dd221f1f93c4b0cef2c778ae447c6c8a97bbf42e9e46df4ea45dd3ac8a5b7458ae3dbded2b137)
(br 190
(pk 7 14 0x764172dda505ca7f1c54b5e912f1f1b4ac8aedda60b9109111cfd6408d137559d5649e7985c07ace962b8c27a2b7ebd2ecbc7c6e6952af6983c529f9c6691baf4bc2e37e6c091b721b3cd17929)
(br 175
(pk 7 18 0x156d338ecdbf4caa758dd4267c6d6ea1add940d7b6422dd1f6ee7395aa536e911f27bad12b61a2615ba9efc6b590bcfb3686867bb16f55f1dafcfc2608e56aebbe89f74b361b595eb4b1)
(pk 7 16 0xc76f555d34310e9aaf4a7517c7731d28a874d7b641c3dcbe67a6769c2269e2abd3430d2f99d2d7b64313cccf4ceabf08d64aedd4bd53f221612d27ae9b496d65885cdba164446f75df44fb9b355dc2c62d222f7b25592769159a4bd850d19efc1f7a6a942b43ade01a4f598ac9ae27dcd9f)))))))))))))
(br 194
(br 186
(br 201
(pk 7 15 0x77bd98fa5f0e520962b75e8cc1dc56c57961f599b4c5dc3aa38faf6cb28c4bf3385c16f0e2a7e3115063d7dfc190e45763e63fb776a4b6aee2ca4306323d998a590ff62a335965772ea1e6a1d51c353bf38321c54f9b)
(br 169
(pk 5 10 0x6a896fdbea33559189c2313ee2be311555999b0ebd)
(br 176
(pk 4 8 0x99596a85aed7a3eb7)
(br 179
(pk 7 15 0x1320b37330fc6e8c1b43b286e7eb29915d185a77f49dac852ff08c3a242c660f32be1524e37f5fda4994cc27b30647e374617dc0b7be6d566cabb039870b66377b5f63e49d56127ead6bb1f1cc38dd89b)
(br 91
(pk 6 12 0x5cd46e59228b8de9db559b28c4b6e33b2648b2a3594f4df3cc8c473beb7a8d5d6b67abeb73620c87)
(br 80
(br 90
(pk 5 13 0x1fc393ad3331e6ecc62c8d956439c04593d48a91fd82caebb)
(pk 7 16 0x51db90494adcc78382bbba4b8f1bc4f5ef5b9883fec520ffd98ceb6a7d01339df646a44c4c2b7360393d64d598fc3f161ec55d561d6e6c14a87eda919c832285edec4d48c0c931e9454da6439f3e8d948e7316ebdbd7e39cfb7cd8b370d9ef66bbbd1b9b748f31ffb02fd1e9e998d7663c7cbe47fb04b7d31b8e5))
(br 256
(pk 7 15 0x1bbd427b3338f8dff617c7e3e374ec587e99350e15f527797e9fb3bcce0abd24eca37893f724b582e03b2a1e8d3b15cc7ea27887cdf57d9ab317db3199afd5acba622fbfbf62a7c17259b9b0da5acbe93b1b8de07654ec6faea5db232fe2a3e962c5711aca648f65bfbe7)
(pk 6 13 0x1cccceb58cc7d1bd5946e33a77ce0ffed3b1fac8dcc3a315c2bea29cbf52447c4295f6facc7cc42c2a271b9b))))))))
(br 176
(br 106
(pk 6 12 0x232fcd4ea9acc4901b7fdef5aef35782d0c62df777bd2cdbd48cf803265eb5bb8b5b9143bb285ce3edf534bd0c435e0be7313e3327d1d83797bb8b3349d5)
(br 202
(br 110
(pk 5 9 0x1f9d4263d4321adcbc775e3f233ed537846bc7c13c1d8fbfdefc6f06bb)
(br 90
(pk 6 11 0x597a43f95d999337ccc2c0a3a6498de95adbc48c8666160644d82c8f7c81a4af098c7aac7e46478c579bc936b05dd91d5)
(br 157
(pk 5 12 0x198548ccd36dc5e859bcbf12999aa691f705a6934166d772e66fdf338349)
(pk 7 18 0x12d651c5d0b395ea9c6617ef5b82d7e4c5fadf719bbc0396bd0b1f35226c47aac89bec50d6fc45ad240fe86a2ca72a490359664611f9e92069a5effe49bb9281b9aaa93d98cd4e86b7412dbcf8886166cd4bf4b3e431de7555ad9be49df56f8b3466f2d647aeca731e866fd5))))
(br 90
(pk 7 14 0x1b7cce26ed16e49d7a5e4d04f8824caea685e67ae47b3c89bd6bd51785f57aa57049c1a49a911776035ea9c7c8fc87caf5db56693c88fa30474e4f558307e2391e95b6e33cbfe4ae2f0392bb336ac3)
(br 169
(pk 5 10 0x1c4c4bc6c06bd3e9a1f4db7330deed77314f26c9)
(br 192
(pk 5 11 0x1d49e119955934de25e25935494d266713c8b8aacce23dae066f465e31a7)
(pk 7 15 0x264717b5f69e9a75a5b4d3ad2526934f34f39fb9a8eabf0f7c5f534d9bc4f592568ae06d5c93a0897de75ac5562defb0b08f379b350995dee09456695d55518b715c730e76d7b7dcb1db364af0a7379b1faca6499167c367a920c22378947cda92bf0faaa6c5dd8bc6ce5649acc24e2122a79a4d39223f4633392282a7366fd5))))))
(br 202
(br 182
(pk 6 15 0x17d99482e6a08cd565b90d1831899fb7a08489dbf6ccbc3ccdeeecf157ecce2f0b6b8a973299da495749c5ef781e385f8f8b59430a3889a68f47dfcc7d391)
(br 196
(br 177
(pk 4 9 0xc6763a9d7acaf50c5291)
(pk 7 18 0x1f5d668e37bacda4bcc751b24fee5956366a4b775e2c36f5af7a9d652caa1816398d9137bf636aac6cefda76aace6bcbe86a79a17aadebe6dd92b44a7d162a8612cd1985da77f06403e3df1caa0a5bc061ed29d56e8a3095fc550d37b8058e7505154d97c49a95a558a99f17ec0d76fe4c362e9780a92dddc713abad1bf6eeab1366559aa94f))
(br 178
(pk 7 17 0x7f13a73531e0b2ae6947e3eade9e1a6a4b680a9cc99defe9a934e2afede21db90e482ddabb4b0bf18cefb8e0b2d97e6d350a9a0b92bc1902a48c4f80a67a72a4f4df92dc9a1be9d6e630c7cade6a65648c7ca90c2c2b1c3e9abd0b2fdede2e82c5d36bfb91)
(br 174
(br 144
(pk 3 5 0x5b7ec12a7a4bef1)
(pk 7 17 0xcecc2f1675a53bb79c4d4082dede5e8782ccf73becd2b1d3edc0e07337697b7dfb17a3c526c66024ce63399bda5b1c196cbc731ec730fbf02525397808b4de34a36892f97fd8021d7a665fda6f81c5a4c52fdb7c5b978b14a78b79fb9b9b5d0f666864d2cbc8f7d5592a76df25cf7fb92119f3becc75b338313dc7b9797a66263615619a8066a4c97ed6fc9f9))
(br 144
(pk 7 16 0x4659ea1d7b6fd8838ff47ad02bd6974178799c04ed27dbbf60513d5b80f133baa301787be331338ba028237dfb87aad3d6e013ab8e39dc2afcfac727a48ea87a485aaffb50187ad29c71d6e6a826d3b)
(br 177
(br 192
(pk 4 7 0x2f3163af406ab31864f01)
(br 188
(pk 4 5 0x19efc721eab0abd3b81)
(br 110
(pk 6 14 0x2ac06465f20ba944f5d243af4eb8601ac988b2733129477177d4bef2bec3af50c2892bb0ed44615773d5ec17ecd5be6c8643b26a5f9890dab81a4b7cde39fb4f)
(br 169
(pk 6 14 0x1a99dbebd56f5b815565eadeb7169d6d28bec276956f6dcefeab3536f20553b4aab464ed6ea70535624f)
(pk 7 16 0x33ad23bcf1abc7a5c067aa314e6f133c98afc0a6231b38f6c47c5244b8996f2f09b9cbd1acf7189a8195e352f49478d498eebd5626f26c034b9b14aa7d297d98e156094ee73df1971620a6abe0b7aaaea5399e3cd49ffb0083999edbf6bd4e2605be9c283aaca701f51fb4a8c559ccf781e3859b591780de95)))))
(br 141
(pk 6 18 0x165244ed0d56e292992649fd97d980d499fbe165f9a83ed56cca43d69cc2a97d987cc2ab4aadeccbf0d54a520cd518facc6ff38fb46025f85f714818663e3df1a32fd6487c1b7)
(br 110
(pk 7 15 0xfaf509c1bb9f47da3213fbc0983fa3f056364d5c274936e271135f8018b851cc2d1bc7b5585d0646e6dbcbce67b060ab0f0760fd0f3a83bb4647533f5c8caef737dee6a8c63b3165d9e8fbf6d061f8e6b25ff73de39b101eba6a2fdde4fc8b637bf6673b3d83827717f5b36350571135f8b)
(br 179
(pk 7 15 0x464787312a1e0a89266d2641f974d9ae91fea876c1b39a1e1ef5f6c4e687c5c0f4f326dad77e933247d46960a3f25dce4fb9f4f602465b6d06c7ef79cca41405888df411fbfec0ba6df4e67a857ec59a162be050ba5f5bb2891f8cc277ecd9f47e1fa84d86cbfef62ee01978e2f6faec2ebda6414fa36d5caa9315059d8b)
(br 106
(pk 6 14 0x26a5e3def65f3505775f9f4bcda76054eca8054367db2679c7204bd99f5b40a7d1f63f0105f7b13533cd29e3554e10544b9c3c2258c97fafdc36992fe487)
(br 204
(pk 4 7 0x56e5e6a0a054c953de867bc9a487)
(br 188
(pk 6 10 0x125fc677f2ac74102be896c92fbde1c7b1516437cb1fe308f237700c37fa7334b18f0b4973aac3f3d)
(br 112
(pk 7 12 0xfe92739cc5598e7ad8714aac6c2e82fc67bc16939e7bfe8a4737524b68766077f05559f182bc79502aee87f43b7f1c490e60be7aad9ada9e085d0aa366292237bc6cc4a8f6ab7bc2ac942d9748ef3c4686c77db61b23b5ab787f9)
(pk 7 14 0xfef8cbd6b160b5f813a5b8bdfae93f45b9b564b2550f5d9e93ce1d4e6f79a887c47e143f73a19d512fb4efe8c0e188ab3d9fbdfc2c8696676e926c1f8be9c71970b7397ad9505add99c43f6b8276af195d8746385ce7d16e2675f9bd67b86f35774b4b9ecb755924d6769705e6feecf5fb3df))))))))))))))
(br 192
(br 110
(pk 7 13 0xbd7a6afe5913dc8632f667f1cbb9f496f999c53e18d41769cbd570c0bb32611911b71665e6e7749130322352cd0bf59eeca9adf35ce5564c87fc9b250ec174fc6cc4d40387765d89b886d7fae87)
(br 178
(pk 6 14 0x3fbb9a5054603c73ca388dbfbbac9a5474e4f869a6797ac5be954d436054346549e1f3cb349a58dc5b05df738d90c9ab79846e1f56f308dfbaf)
(br 112
(pk 7 16 0x1c4ea17495fc6e18259463c145cc4a31a2385d0dbbac8ff3c376e197872480d5675869e1d6da363ee1825967623279a52e99d567c18ce415b29e3e8619872f309b04a762fc1c6e9ccf538cefb0493c0b9f99fdec4310518c49662a9e3ed409519a8bacce414bcdc13d33f1b356f6942abde61061254ee4b28127e0bb50aaff59979bcd)
(br 111
(pk 7 17 0xa7696190d7af4de308b65f060e146e5aeacfbddd2c3a4b30a772d75ffea59856b031a58771d8fd257de3979f59ea74986c492d5be370bdeeab31354986373e0938e7b66525ef99acd)
(br 174
(pk 6 9 0xdc0ebe860fc0ff8c3181d95aa52f988cdfb84b0766372f7ced823f19e3d9ab7bde61199bf1)
(br 175
(pk 5 10 0x346d74ed4ac84c9aacbba7fd33b3052f)
(pk 7 17 0x25bf81daa4f7f6613ddea736c31882707feca0d240766fe67055ea9d94546ae4b0c82855a9e37386acdc2675397a31f32f7bc058e27f39c2675f86f03a9c75fff415be6787dc0fc2b4ff50f0e450ed8bebd539dd2619f0e457667cc7bc4203f18dbdbef98af323f4ec7c336f853bc0a9dba8156dbe2ba9c7e5fde187e7bccedbbb7d8f1)))))))
(br 188
(br 106
(br 112
(pk 6 12 0x73d9a82a2472423e8f93d126a1f1c6e27c33de66077bca5af238aebb751a83af47cd96ef5af79983cd)
(br 162
(pk 7 12 0x501490fb2fb1e9a00c96797da8d7297b31e5f7bcd46b24668614ee36f79ae3be60d93d42b22e83055d8c707aaa6392d6fc73f78ea164f352fddc066b948e7ef2fa5bce7d352fe4b1)
(pk 7 15 0x620f7f7d6a185f8d98a22bac9759803467d682eb71b8b529a3cc0d3b307662b72c9bf1bfe6718a967ef31ceaaa8d86e2d0d36f4276be363f5221d8d8b3e13c0d7c6d34fe2ba68094b3461f828f9abf87c05fc16190ed55bb)))
(br 120
(pk 6 13 0x1f434d538390ccda38078e64107ae1c2bff35fa2da6a848c1b3cd7b70dc2cff39c6246605b09e083d1c31eb9a8729360b53a2df)
(br 98
(br 111
(pk 6 16 0x7bdaea9c4b0b1b94b1ed9194be75e87d0efb855ef293b84e0c6ec45ef75bb50d75c5894b9fbb316f6d3b7081ccdfca40753c1396de41d99ed48768c7b15df)
(pk 7 18 0x476b914b01211c045a8415ea070529438cdb79831f79b904759652cc661c157aa721dafcfe0e877603858dd0ed97e7c028b5383bf91b60b2790ec7ddd4e0ebf1495d23c1c8cd6ff107dce43b5ef76a21a9d3456d817aed5d9e95a47af54fc67602b6cef73c10e43b1f7b9de752966370394cd0a9ae2bb35b90ec526fc4f5aa7333a83c33ea6efa3))
(br 90
(pk 6 14 0x7d041a9c890c55c31b9f7bc0a16037a92669a4c1090ec145b1d4ebd4d43b6497f3ec3bb3de0539496fc30f89e2c5d7bdfc54dcacf6699f11890ed054e296a5ee39b)
(br 178
(pk 4 10 0x175a5a77a8db1d04f8c71fa7bb4d)
(br 174
(pk 4 5 0x53af4cc033aaae087)
(br 111
(pk 7 16 0xfe1fdecc7c15596def20b5dfa52c7620c3910b0c45d3e7ef33e49abadc591770f9a19a8746cceeaa509cff0d6e6a167c1df90d1e43198c682ef6c773bd8fd0e3e54163e3f153da19baf47b15df)
(br 97
(pk 5 11 0x670ceb77df1d6a73683057120a182db05d7a9f33307f43de0b6e0a5b3fb9f5a87)
(br 181
(pk 4 10 0x49433ab7dfccefa44df591543ee1fbd)
(pk 7 17 0x5a0ff11e90d4e7282f2679103fbc2ccf490b22a75db1fa779c57a160b121efcf267799cf518a093b62b8fa1f39f5c4275742e85d3bc67ef0f78bbf59e0c158bbbf8704cda86ee0e9cfe2ab73e1fbb5ed904eac7bc8fd770eaee4d6e4f23ce5b7f2b95d33b7d9af57e01fd448ef59431fe76fbb8b5e7adddc1488fa1f17f37))))))))))
(br 178
(br 197
(pk 6 19 0x24add7cd29df4a765928f0ee374ec78634b3db758e5e32c937e1e5ba1e6ceb349a6e4c0587c4883f49a7aa96ffcb7824f)
(br 112
(pk 6 13 0x4ed2c559f46b263a087ebd55af3d9b05e7e0bac8927eb26b6b4baacf93e19d425592058f7badd7cd07d6e96826ceaab37)
(pk 7 15 0x1de6cf33523fd2d643f01fcbf723fc169d1847fa5f10158efeab0db13e7527c30bd2c89b23157a9b9256e25592375b5baf23345f945b178296f59973e9bc1f3e6cfb7226c0a5fc59467927313e7527c31256e37af2334f57f3a904bcd90cbed66e8f)))
(br 184
(br 110
(pk 7 21 0xfa3edab9a8097e1c54167d5f8fc6c8ff06d3b671909e0e62eb9eba9608637ecae87f2e0c38a91462f331fab7f11fc1a4bb9a93e18dc0bfeb2ca758d9a89e6a31872acbe18430571a772ffb0b3556381e0b988857d874ee082cdcf9ec2328cf31b030e9d9bc3505710e7b99d58e5f80dfb67b29aa49b0e2f37bb)
(br 177
(pk 6 13 0x35970e2a029a8fc38aa76be4315c703948dc84b63c6d7446ffdec8585fae4649ccad4febecbfb8d493b16f964bcd60893ac9534a02a9cfd1f9a96f650e2a1faf6fe39b)
(br 196
(pk 5 13 0x1b7bc0c9e963e85dc524c49e755929fe5e0bbb43)
(br 106
(pk 7 17 0x1ea1f56b621dfec8af1ad6a1073facd0c391153639deffab6bf0d81d96847f809e365fa8c18bffd1f918086e187bb4ec3f5e7f0522ca86bbdf1197f2c833173875f2761b4ec7f6b33652f4337)
(pk 7 16 0x15d64a4bf21cec558093cd439133b2a301c2cde57457594b06e6f2bab2962acb9e0b5def979bf0ccfdc15563b9c1a18fc3a594fd0bb643152f330be21aec556732af1c05d8e6123350e459871ddb1639c5fd23370dd78a8526a2d648e7655c32ec8ef9b)))))
(br 110
(br 182
(pk 7 14 0x639c4de3f9d8ccc7df09cd8cc151acb288c6cb724ed71b734e2f6382c31dc8b2c5caeb7c4c6a59a31ec87c55fbc2eb28c063e92c7361c334d2def7e4dfcdf36466782b9d42466ffd8938d4adf05b29bbfa198e49d0ff62a941c1bb)
(br 197
(pk 7 19 0x5ed50f3a97a0504fd92768edf97260b2f3e8da77fd04dc31807b3ff567aac9e8e087311bb1c0b9aff6e18fb29abedfddcc42c6ecbf4416bac77ec39b067f0735529ac17ecc4038218dfb3549361c939f05bd6473175f18dc131208d58bf67eaa316fadddc15c49d8dc906ff66aab04e3c3)
(br 177
(pk 7 18 0x17a7e3c177de8782ec735738737bcbc195607fce7891ba736382f7d93e08c26a0b506ff1e02e3b27b113c26c7f61f9565efd8de0e0b8fd9519041cc5fb6f9b592a55bf9b84dfc6e37aacbc27c48cfefd919ab7cdc3)
(br 157
(pk 6 14 0x6c1b7ee5d561c466536653f4eca8461692df73838dcbaae681524c556370c6e5b93437f54611874d0b6ae13b7cd9fcc6760c0335050140e0a30e6f)
(br 162
(pk 7 21 0x1731eb6136380bbad8c69a1f1aad6d54aee13a2419d4aab74299a31346db20d2455dccfe9ae0b8e3315590b84639f5c6f4b89cf7db06926e0815c5346c7d94e05468cb88551b18d25de182605fd058e46776ba18aa6cb8decad4031bc6d6dbf05c04026fda98f018293d25346c6f4661fec01fd3e8fc9f8f646f01a0a2e16a49f7ded5cca2771365fb1)
(pk 5 9 0x1e67db7ddc0c27a311b9ce1759b6677a73eb9cf636eedf827773d9))))))
(br 106
(br 182
(pk 7 14 0x1340cbb0b05c070ca4241606592966371f070399a485b12f610503988a9f87c6e9a6cfaca5f6f99c147c77050e5e9d87e3e4f6fd9412c71c098a8de177c66b9e11f1bdddfcd95d5cd3527)
(br 90
(pk 6 15 0x920aca73b699cd4c46c36cc37ae0573a4897130f5c22bad607357910aa186eca4c6ab28936927c362b9d4b644bf2918d467035e45966a1aab763738667334d5f)
(br 112
(pk 7 15 0x1f56d94ea8933af4248f909d4db9e6717ff594b2c1da499d7a7082e3b518f1946a1c6eea3ff4ce8c5ed92fc8c6e7e3fadbe65e70858bda8d1dae5cd6b0e297d7bcbcfb10556b49d55ccc0e52d65cd9f42bbd9f50ca4cebd6507becb77bc08041d0c358cd0dd82d2578d4dcd)
(br 196
(pk 6 13 0x6c0c588d6d7a372c23359723dae53fd64bc23c0cd2afb44cbcb3db47659a0b0bcd659eda3b2cd555feec6a9b0c46365fac9f)
(br 174
(pk 7 13 0x1d6b31baf40f423a32a4661c2bb5010d5ef52bd07a101763a332c1d782fb3bec0473f72fc32f179b461283d5b8fb04cb95d1dbd7a8ccb2321cb6065ef98734b21e51d848385eec0237910714add7d80a197db0bdf33507176174665c5792368f)
(br 111
(pk 7 18 0x1fcfe3d8e67fc70e6c762cc62ee520c3915d8ea87ac98bbadcb259137fa335db28adb8557877fecdbeb71b97a302cded63f9afad231f96cbf8e7f925f0c1cd0f1f9b8a48e1adc547df7984d58a49f)
(pk 7 17 0x3ff72fb29fd6cfeb66115621d7a50838aa321b98f315b82bbdfc5fa2bb05af1ce574059978af70f1c9436a1565291bac9782d7e7e167d49ee72fa4b12f2cc35b847e5370dcb25e86c42e1cebea458a9f05f23fd3ca5943bff3bcbe7305c045f7cc3942fe0263d12d43b95dcea47d75278705865e017f10bb979f03faa3)))))))
(br 182
(br 111
(pk 7 14 0xf9ceab8288e5e0c5b82ec4bd56545f349a01cd7fb72926dac9a0946413e1f3761054379d89a58b3359098ce30944705d574eca395dfc3037957221297352719818ba371f0252c2d36d63d07f77fa3797d897b9414d221ca0872f65209fa59fc7)
(br 195
(pk 6 14 0x7c5608ded94e372f4bee411563f10b2c70f04bf0f53b05654d1b930b03ee438bd96765f91291bb1)
(pk 7 17 0x582cbedbea9d950d76339ded96c6b339e7d65b714788ef85e574313df48f436397a9cb73e65778849bc33431bdb7d9d99e677d2fb891e9da4f341c00d1ff5dc3a9d2dbecb64df6797a9d945421fd3a8733c14fa9ec90c6eb66fcbc93bac5f6664fb71ba18f41e6931bea126eef53f83c48cfe8546e49c57430de0f3788fe4df48bbb2a782a3)))
(br 96
(pk 7 17 0x16c15ae89465565f0e770b6eb6abaac23a325b59074177bb078c7e87db5f34591f2fee5f6aa101fa1f354355c7c6a5b68f0bfb8dbda3b9ed81d1e2b845941ed8aef3e2508176e0e466999194b35f89b527e9c79c575f852cabb1f4377fa7097878c8683f4be43f47385ce6a1d18c7416b9064776cbe5b2f95ccc0f8471ace168f6d1944a3d2676df)
(br 196
(br 169
(pk 6 13 0xd2828634e5e0b9a85ebd2eadcd4d9f17c934a62078e05310d988352751560ba3354f33)
(pk 7 17 0x6a365f1ddfbf60edd6bde7b5b9b8b11adaf43eb51b666f9631d256ef8c921727fbca7f8376c4c4a6abd6436ee1b33afa7059104e457bef0591e1539c5bad378dd3784c579daad7cd0de0b478d4ea0b930df567b328f64f2662ab377fbb0f781e3782e8c2c625b826c2f360a160caac9f))
(br 94
(br 90
(pk 6 12 0x7d2d9bee727829abe9b8b02dbf6d2efa33ce607935e950c59e4e9c6a38a3495e1b9a97a99a0d5f54a9c8cfa68bf55279988d7c3)
(pk 7 15 0x4c5d465fd432cbecc154ebbb239c27f70949b70ef6d797df5484f5f76e2f2526bd53a189eab711c56e3d4493370b64c75a5ff1b717ad8317c947cd1125ee726fd265f3bc37c597af525eabf591f43eed4b72eca4d56e5bbb949be68cf7f965f4f14e675e2e9f16e7981a938aec7e79cd538281703695567cbe1a3))
(br 90
(br 197
(pk 6 12 0x366a2f7ccbefae23ad65052f312f83998dbe2ab0fc4a7191fe6e350526c92d80bff126e3c324c1)
(br 169
(pk 6 12 0x67bea6a249b9c6cce13ad8374efebc5e97a49373ad97c92d28dd6fc447bf948c4a71cd4d9f)
(pk 7 14 0x1be06d742373b8a79f44dbe2d659a9cb716dfc0dae6d39d88b559b8376c159a0a9388aad8dd6b07b347fb71b81a9c1454de06d1e53939adf46309a926691a9f9d78273e8ddb37f9c39b12f86cbc145a09be36b20b0a397831997dbc0c14bda3b27b1073060b04a9f)))
(br 98
(br 181
(pk 5 15 0x258f847f4e11adbe5f9bebd9e3f979b27b10173f72f88dea7f2f8f9bb705)
(br 111
(br 201
(pk 5 9 0xcc86fbdcd752c1a6add7a219ffbb7feadaf4f91)
(br 191
(pk 5 8 0x19ecc2e16bb61f8ecc46e538dd36dc2aaa51b9f)
(br 152
(pk 5 12 0x1dcf34133384156e4cc2c6eade3f43b621db5f0717)
(br 92
(pk 5 8 0x2081a691b6bd0ccf35eebb7c38576adf6c12df0673)
(br 100
(pk 3 5 0x61e8dd0c73)
(br 79
(pk 3 5 0x432ddad2eb723)
(pk 7 16 0x25df4c5ce5ecf0ff4e96539cfb867ae979e53db873ebff0646d90cbc4e0cd0d4e1cbdfd6e475d6a50248678d35ce6ba4b505369ca7739cfb8ee3db57d70e5e278c8f78705e661f5d2c8bfdba102fe856dc6e5b860187362154385adc6e867ccc867b5e11c0e69a0cea1c3aa1e1d341d5ca58739b35b81cf8dc751f864d03825fe9d2d7a3)))))))
(pk 7 15 0x5e7096dfcf7b13943cbc383fb6e22f7cd0c06ee5e6e440b335fdb8bf432fdf1a50644bf3cd1f3418f279d4e704174198405042ea79ddceb617663e62782e7cd98297a9caadc5b2df7738fc172f0eb73e03a9cbe09117dbcd2591292f053707fc54e074b4dfa7f5599dcea77517d4e7e1a3)))
(br 92
(br 117
(pk 6 15 0x1b9ef67b29f22650e70bf9b19ed5ccd0c88f50669356b2e636f31124c942d895f5c82877f7bc0712db7d3e4333021b998294af3f83a0dd81c4b6b6fa3)
(br 174
(pk 5 9 0x8adc0e16fa877d9be25495e00efb82865e6a2dc1efb2f1ef396e9206b67781)
(br 175
(pk 6 9 0x178d9e625160b2f1b3f97dac5fea7c9e2d60644d93d6417ff9c35164f592f2c9a9f21979fb1)
(br 169
(pk 6 14 0x9ad8fbf9d49209c07b626f8cf339978a71d898ecdbe6c136fc96a33c1adc140a7cd2baa3)
(pk 7 15 0x2243bcfb8e6109baa25fc3829fcfaf4060a893a9df4f6465c7027f7a4acc12f0c798e2769524fbb56b2b12f060b679c25ebd3acc2cfb67db2cc410d1d9d58830a3875b873b141b67cfacf139795089de9767be6c36329b5beb3f46d98f96e0a673bd4aed6b6a5387cd4ecf050e5395b6332d93c3f39f56e0401829b43896db7ccd79f405aa3)))))
(br 174
(pk 7 13 0xca6a251986743cf32a18dd190f0b1bb7b633af77448cb2e5f6ca5e2d43353d86706ee17a9168cf77eb53b2d973b871ef38d525ef030bfdebbb7024c165ef78f9b1d77e3f1b9abea19b21beacdd86a5baefcdaf21bbacdd93df)
(br 97
(br 100
(pk 3 4 0xb2ee2eb3)
(br 169
(pk 5 9 0x2fa793d1b0d93e245f5393f88964c68e4cbe6a961d4eea7f558d979f)
(pk 7 19 0x777f5b265f164985afe1ec7cf75566deb6ddc1cd4e7cea94da97fa0c14384f47852380f41308b4157c393c4a960a9ccc23aa799cf99300c550f3996c2e6717def7cfac267d1b5f52cc209b5c41498733af0983f26b218f2edb3ff72f0e0a7c332794ffb70be02fe1c880ef675ae70155951f3397b51ef4f652f37)))
(br 181
(pk 6 12 0x19a84bf24f70f3fe0b49e77b10aa181faf503bba1948dc0e7d5677c48fab5bf99c9b7d6557ce5f066521e93cf5ebfbd47b558aa1c48ee624cbe47e976ab134bef9b)
(br 111
(pk 7 17 0xb3141772609bf96e06370b65773e0f87238e77876c650e96fe34726a17f7c650d906073be5fef381c2d19a19e4eeeb6ae35ada18b435d0e16c5dd2e3d279e5d9897827dcb304bcf8d5c997cefcecf867f37b582a5f5eeb8dd97d4feab8916ec766fa3e5ec306b4bb777393082cf9365df)
(pk 7 15 0xfe5f04e620b04bc09fd44b7cbc59b8668c90c82ea4dfd12ee09fd777cc0327887eadbf97d8875e87d624d0e9c12ff5ddfc3831bdd8eea136b3df65b2ef8620a4dfd125b86b73b956f8dcfd9)))))))))))))))))))))
(br 202
(br 178
(br 196
(pk 5 12 0x31d10654c2da4268330c2d4c54deed7ec0ccb137b)
(br 192
(pk 4 8 0x4f4505da68b1c33d35a47b7c1935794d)
(br 188
(pk 7 14 0x29cf1e2b07c2b4a5dd29d4dfb0b446c968528aca60216881774448f21189b07f8ce216d2fd83a4bf887a48dbfeeb5112f41d2fbac435a5c2d07a1bc3dd70b7ef70f9c82d0c56b4ef8d18a994c141d2d3ba38e6b93)
(br 206
(br 173
(pk 6 14 0x29cce3f3107720670ec3f3a954e7328ec2b452b1c9a0c9a8aac3bee6fc6bbf66b4344dc8190d6f89f1cf054b)
(pk 7 16 0x1fba954e8899d534bd0f158e90cea61d8647628bd4e168a0e0a22465d35311d13438acdf23c44f3c2785b902dc91538c61744f3c15a86c7b90cbca72b174624dbec9e4d3fe3cfc8bea7563fc62216481a461c8b8e86470ec0834a786756382b7153c90aa2734191d068745bb))
(br 197
(pk 6 11 0x92a65ea98aab729d4c0acd711e5519c551d5bcd0ba677f02f721fc688320fc741cd6691c7)
(pk 7 15 0xac75fc029ff17fade0b638ac39b1fe33883e786ba58ea705430733d59a56e0a39a9c89347353913f1173d0f8fbec44fb1eb790ce23e0e0ab6ab38a1efa5b91f5471717efbf8356e0a8f37810f97838a563a1e2b6f98e158fe94568e83edf02b7dd538a05c5057aaac17534d223619))))))
(br 196
(br 176
(pk 7 18 0xf6530b4df87ac4d26779f6da3c0ad9a5cfb473d2676ada489b9d72250aac6d6d5516e6b4917d768adc79c7b23d6d70751bd74d72475444bd9c0bbceaa99df2e4f8da35b78cc799df25b5ecd479bc45f22ae714b7c89cd198aba691d59d812fa8de9155e85998cf4f63d89cd23fb)
(br 182
(br 106
(pk 4 8 0x4ec667845775348f691d)
(pk 7 20 0x1ddce670325a553d9c6d715a526f35ff898751b6e6c3b7fd735cb9bf9ad15a521197c52d22c2e9f37c5cc723cbece9226a7721bdfd114e6f95a0e4ea99bc8bf815ae54c8832197dd94cec1bdfc0f9c06ce1b9d9570abab46d2ae664419ccd1f58db1712f98c3f27b3dda67eb71ee479137cd19bb524ce2945cb9932f01bbb0ec5e3ec78a85e9a3e462ece6f7fdd))
(br 218
(pk 5 9 0x112511fd9c47323c55dfcde0416a663ce455c8830746f31f11c145dbb)
(br 166
(pk 5 11 0x3e67f2f52f885cbac45c47c2e040b9f1a22aeb7bb)
(br 156
(pk 3 6 0x2b78e8a99e6f2f91)
(br 174
(pk 5 9 0x73bf7dd42467ec197c5ead9bdce925fe22f5f084efd8d5a7c66d51d9293)
(pk 7 14 0xbf0b74c7aacf61b3d836946e82e052a805f277eb7eded12788809480432dd639798e5edceec0263d9e0e98e753773793c4c5bcfe725550f37bf60bdcdeca80a540556bb353e34a040c674d8e4f0599948774a4447bf82d0d7c42dcc0821e2bb159a5523eda1d0cdcb74085505fdbc02538ee3c3b)))))))
(br 184
(br 106
(pk 7 16 0xdefe25a09555ff5c9a0d874d37bfb5f9e87dce62661f33d72f8e1739c91810ef2ed77e60514698e1fbb152f1d14a98a97bfebcb4edc60b0d7f1b2f178ecb821f3d37ea4be5c8cd7b17ef89737892a576694a42e5f0b795718272fbde1d8d2a6829bc1c82adbf30e045e17760b2f2a12bf3d1dc68f0bd1edf331d2ad79)
(br 186
(pk 6 15 0x13b1f32ae96c7059b56f06f4edd664e9d9bdcd04338a672afa505d7619c7ee20a6a2b07d298ed285b73bb290b7b8ecce1a622e9ab32f89e1655c67b)
(br 102
(pk 7 14 0x2fd339d2438a77dbd85a58790ea60417285f292e724a1ef26229c5078297a50043a080c02bec3bc9f1ec8cd258b78bc2d2cce82fe0af65477230e4d43c2cd57a09ed2ce3451f317fbb)
(br 206
(pk 5 12 0x1d378d76ae13ff1bcbe963b042f492f92919a178ae6a2b929)
(br 110
(pk 6 11 0x2ec3e666fd550a1d927155ee61f15075dc107c1b4a6e623060b915274a360349019a97c06651fe438e5248cd2188cd411fbb7f79)
(br 111
(pk 6 15 0x2ccd15045b1ccfc8922ab293382f22ae299989a8ea5867141d24760e945b1f8aa6cf4b0b80da538f7d3482a6df5f104d5fde4e3228a03639fbb15)
(pk 7 17 0x10f4b229acf6b8e623768a4582229ba507c295059560ef20c45359e064d38d7d25fcf7a48a41c1c1114d13b46bb15cf4135d048337fd34abb1cf6dac8e8338c55377c49678114b1d4d2d2418af38a6863a526f0741aec54a608e5762f5dbcb7e69c47a02d4e94625f76020f81960f9e33851811d2c1b9c3f7)))))))
(br 186
(br 176
(pk 7 14 0x37dae9aeb919bac2f9d554ecdef850463daabd1d967125b8b56d8dfe2139c9b79bce282964a8f05cd3b23c4a8cb10fec278f8e8efa10f94a1fe7f6f0e9f0a19f15830fa59ee0a305998168a7ccdc8d)
(br 204
(br 182
(pk 5 9 0x520c2c4f436d1521e3816cd146f7f1a0a0b330d1482bc3fb)
(br 220
(pk 4 8 0x622b2ecb7af56e310586a62fa2b3)
(pk 7 15 0x6381573787069549ea6fe5b3f9b073faadb42953d75586f0b53bfa7fee1cff29336f9b4b07061f221f290733d4bc714998a82a5839fd2d125bfb038bff992d1b3201e18faaca5ff1cfcc6a9845994eb783bde53f6f0f83ed9f17fc721a98faadc4681074a510a2ab78c55bdfe1a9dd87188efe5298ec1c577dadc2e5f615417013ad2ae3)))
(br 190
(pk 2 2 0x37c8ae3)
(br 201
(pk 7 15 0x1fb1a81bdbb9c60500b114aabe3b0c7fbbadaec568a0ae2ab863e06b7fb8caaccdb5436030e2a0a8cc569881008a85dc6d501a90041a18a82fb99be6facfd1de0e5ffd809fd67b94a7b9)
(br 102
(pk 6 11 0x4e2a15a15332aed706f2ae39bd82f55a41bd2abc79ee641c8a160e6b44b9bd3b6ac5c0e4a1477eb46dcf34a062a2c37a76ffaa011f19e8cc86057ac5c62b46b59e5f39b9)
(br 179
(pk 7 13 0x50bfa76290470f8512db11852ff5b4eff69902d7c0bead288c4cef573b7d4c1666df73b4a3d6921d0b29330714a5b233f93c52faacb9ee533103948fafb5598bf81d2dbe3f17722acf6cc27316944d89e17458d802ab0e625bf73)
(br 245
(br 230
(pk 7 13 0x3e2a7f7c3d63bf5bd454a52ac1ca4f53d91510729f5bcf45e817027f7ed4cbef689571dfad47610d882e042a9ec3114b7d85296f15addcb1e1c916956e67aa07290baf44ba252f63353432a6cfea62a3a522ae424515228a99aad3f73)
(pk 7 13 0xfe67af788e8381d7dea1aa1ee28a88e839b150e271372eb1a2a23a0e2a529fb1cd25171d2f8c5ea5f4fdcc06dc8a50ecd4843330546f5e236bf8ef76e633534b293ccd89e457dfbd5))
(br 91
(pk 6 10 0x16f7fac279be8bad98f8022ca9082be20e1513de2b6e401666a3e868f38d52935a42ebee1d279d68ac16ab294f773)
(pk 7 16 0x979e98f07293da643b7d57464ce0923d61a4f1b5d4ef89499c2d3d117f2114c2d0ffb48ac7c336944f62944a15a52e7f67582ce5fb2243be14ed88fec7c1e6467db1194fd6af82c84087dfb2bce05ff1bc37a5948e4860af6529e94a3929a94b31e43dcd28a8175c6047e0b9ec545ee619a20e7222e2bec1e647f1bd10711eb6fbd948fedfeb168f9b)))))))))
(br 188
(br 204
(pk 7 17 0xe94c04f09c86913131d994e550b4ba358282ff81434621b4ad0e9bdc6aaaae5df9816988f52e464a46c96aa8d7ae6f0deb3ad2d0e098691ead3ab42d9705d1ae2ff0701c341adfeb10cb9be086696274c7c2c6b21999897466541afd85d5)
(br 162
(pk 6 10 0x1bc2ed83e476d9fef770f2524c8f0b43323b66f1dbfb830d098c4d7de1893c08d8fa2831aed75a49e8a0fb8da37e1)
(br 106
(pk 6 11 0x2a38f93c16495fa1bf34ecde31acdbf90d4cea3da19d7e31192ab34ed0c6b1c0c7e5ca8e3ecfab617a51f430ac8d0c2a3d1)
(br 214
(pk 6 13 0x282c74429ff18f6fe4f06051b7f4782ca76de53bb9741748d70329313d956b7edfd525df236fed52fcecd2d51a1f5b46c3785573d1b54702a3fe307a3598f96c35f45b551)
(br 144
(pk 7 14 0xf65b7d46ccd47d667d16da365ea24141686ab49696cda5cf4a3ad83b27b5d9a1ff13c4602139746b0547fc62d82bb8db309f1c029edfd8f6c9e92d7660c47bad9e0b23d0f1b678f53b1a06b31db1e7b53316611ff54e89490d2f8dcee08828a5f0ba60a33c3d5)
(br 254
(pk 7 11 0x25f3d1253df0d60a8f0156ff18e87419bc3ae2b60a151d336b8d9bc2d9d977e15be54e6b052f86b77279f1b7f8be4dfa4b60ad58c997bf776f81514cd4c521bcf694f60cde7bc6b157118859d8ab5ae87a52bfaa3bb5d37b54dad76f8d)
(pk 7 16 0x9b7c6fd75fdc40a538e10af47c154e52a8e8b0437963b7f41d243155e9985b68cd4d6c3e0a5304be161bd6c6f97cfbffe0a2bd21f0bee0ca71f3198a53e6df2692fe5ba1ef533b605eff7060f5b58e672d988174c991edf2dff9dea8d3fc37eb8d)))))))
(br 152
(br 171
(pk 6 10 0x3af546636331bfdfd7f923de04bcfa5f7663dc33a6a585bbdb7d064d1285af80477d566161899e183cf)
(br 182
(pk 5 11 0xd564604e4bde078e167b19f3c025efdf79a3d9781b3)
(br 197
(pk 6 13 0x491d42c5ac276d10b4a821d4f35b7779a6396d18d98a09dccec73baf9a6ebad2618345)
(br 203
(pk 5 11 0x16c74c4bf1b009b4fc3b975a096d2a52df7412f9acd)
(br 209
(pk 4 8 0x26bd93e48cc8cd7b843ef4541)
(br 185
(pk 7 19 0x9bf084d25dc5a05bedb6aee244f7378e44dfb2f935278ef75fc666e8ba1d34ce1bccdfdfbee5bc0b5fe4bde2f934946fcf19f775a7bd6e5f8f4d77ade0ea8c755f870a07278ee4a56f072ae4f09e69fcbe18c420775ae7bba120b434ed249ee300cc4e97e77665e9dbf934ccab8e415c78e7bd6e63c5d6a7c23539771d6d7350f0b4b33317f7b45)
(pk 6 12 0x7543df245eb461c9236b73aa1e17352c04e6d35dc3a768b8e1f919d6181d3b457f2f85a783)))))))
(br 182
(br 204
(pk 7 18 0x198ad05256b432f0317dd8bcfc88e3beee03b6bb298faecee3e275b98ec02f78581999746b0f9fc507cc7e674c7c54be087a86168785d1fad6064f620b311ac7f762a8ab13013bceb4c9e3e031f9f1e5d854fc5662bd54b8e4518f34d66395530a9ffec1ffd87ecf81be33ac5ed679985)
(br 106
(pk 6 11 0x1a4551404d22a63d1551c7e021b06cec568b3730aac7450ad4f17872f78d23df1d31cf65ea60c3a5f763786f47cd)
(br 174
(br 98
(pk 6 14 0x67678371223d6a76cc06a6fa4f16b4a2fd38fb46433305a3586af3396e7e17a58b27b1c0c34cfd7dce2ed33ad916d09c06e2cf2238f734a0c97f59e447bbe221a8f)
(pk 7 15 0x5f6b6a6160f9d1209a84b703dcfafb415adcd4c02b71602fb8ad5473f09b8fddf015a6fdda21eb260bdfcf2de9c89f4f091011c6c9979ad168e3195acf0911305899476be3c6d65f77c26dfcf1a5b5d8bc1915ad1e5b2f530b178ad4d0eac67431d2376768bd6eedb44f536653073b))
(br 90
(br 144
(pk 5 13 0x104fe8a7ed86b3aa9d182f7d2c34be5398adcd827158a511d3ee60a7f33c3)
(br 214
(pk 6 11 0xdcf272f3696d8e96a703d31fc48d2edf5c3aa7230a3302d26478f46f1a0aa6719e8a85b4a6953c18da70acad63d6dd4ea8fae0f5ae63d51c8c68e144ad79e0fa9ed8684e46140de1)
(pk 7 15 0x14e160b53b9c4ddb6fae05db0adcc9e53cf04f7d9ee776c91896e758a0a4f3317a98b0605bb4abbf8d2d6bb39e48cfef37cde38defb615cf2d8517c6d143abb09062f9bf211b5aefe2637e1)))
(br 97
(pk 7 16 0x1136ab50bb5be3bae0be9ea6475c754eb9868988a8bac4d1e5b37e5f16915fda5052ac146b0a53fd27f47889ce5f0301a10d6cf1d2fae67099c33c51543331d7543ca67fd672112b67a1bb8ccbe45d60c75053c066718f01724422ab399f1e5e6d3f0ea9d4c8e7887a9c54048db0d768e853e6f)
(br 195
(pk 7 13 0xd29ec5696f51c12137fb2539d13d2c14bccfa7229f259deed7f15b2df9171bc639c6d29ed7e6978456b911e1a961f7137bfa2692f2a397fc25b9c231878dea77f414474e4545e72a6d2aecf9b)
(br 42
(pk 4 8 0x3b7b8d23d2c69e28a5f0d6f91e6f)
(br 98
(pk 7 14 0x2f38f399c63856eb973031ddaf2cc7a85c62e67720688a9db5fc5a28ac5b4b6fa2a34c50c5691d1884e5e2c1bf506a393cab5df9799c16bb58d89a54eb63a73a53b853e0ad2794d149fd66766bf110b0d2f77111380b7be2ee4fa9c73a28b538a82c0d9eeb3f6e437585a3f761d5ba9cdfbb5c28237c7dc91879b)
(br 122
(pk 6 11 0x3fd60b2f333955afc39338a597b13360b55ac88a19b21b4b1113f6b0cdf0f58ed33eb2235899b0676aca18d82d151bb29cc79d)
(pk 7 12 0x7c77a3dbe5f7688a664c6793479de4f22f68d726df2ffc3d638bcc478cf3df7e311efa3eda0fc53105c73b5788bb92d1adae2634bebf01a29be26dfbb59e770d22aa3c5dc8efa50d11c85563a29f05ad74c1f6fd0f22a1a3766c63c6fb8bb79ccea78b899d))))))))))
(br 106
(br 204
(pk 5 7 0x86a66bb3063bb0a9ef497a8840870685874bc633315779)
(br 174
(br 80
(pk 5 13 0x5d8185f1fb9ac626740967aab9b4cc7d9570ad06f700af648cc1c6c2dc9791)
(pk 7 15 0x333553d2d1d7a47a765e804d20dcf9e345473dc9150f6673983770ede070f15249de0456357825770c62143c9d894be479f6bcffc7a19e636b25b8d8f551cf64c033d93d28df7611e6b4f62301db6f25776e617db78d2ae22131d251be58bb2f496de6b4056b771f79d421cc23b5f772f1a3787))
(br 218
(pk 5 7 0xd54714a7c2c1306bd54702ddb7e1191eb67c6d1)
(br 176
(pk 6 11 0xbb5e8fc44dbd46fa7647a2251a391b119de3845984e0272ea2a3a3d6b9c0436596cbec846cf8589e9)
(pk 7 16 0xe4a854bedc6939455b1507d29f914ac7a9189e905035144cce4beb58e3493cd58ea60bcb454409a4695e84a347c058f2d151bb1883f43d55f5a89ad592f0b18ecd4cd9ebde5e04725e160c01b1d135a274c16ec4f0b2a3a464bf4b1335a37e2b1f88c94465f9ad118dbc22b5c877b)))))
(br 176
(br 90
(pk 7 14 0xa1151f869d68cda2992a2e4c3aa6676c37adc31a286f13061a1bd159ee75b0c607d704432f3349df2d68c6fb918d6cbb1cd7a51d94d0ce7e49835248668a66d1f8fcb435385a20d0fcb0b39068379cbf9a173df5b135ac3f11c3e825d15059aed4a06cd450b6a44d9143e8af4746f35767a481aec8cded)
(br 98
(br 92
(pk 5 9 0x332f53034d5b4f3d282448cf6e1b34ab38542166236798683)
(br 102
(pk 5 13 0x3ea9c83b1adda89f5a3b5de6a2408592af587376eb8fba4cecf3e06310be66c1)
(br 214
(pk 6 12 0x18bcd27818056fc4bc5e2c3af91b0b2f622551d96ea17e6fa3e28a5e567b796ef9465b8ac2de0402565979f)
(pk 7 12 0x3e9d5772aa24e763a9cf31f689e23e0fb44f1349f5385b683f4504ee3f9a3a334131e2414d5e3bc7441463bc4bcac36ee3f227fde5b2f15bb482a74de21d5b07555d77899d4e7e769fb726886a67b33372c693eed29af462f33bebadbe7b15bb4e83))))
(br 74
(br 102
(pk 6 10 0x559fa8525a391e137599c8f3bde609cd04ef34b7d2277b5224ab6d3bc5e67ee4f4abcf3b9ad4b33b846b5f9425ea63e0109d2d1c8f90a3)
(pk 7 14 0xbd37e37eb98de3cfeb233e3033ad199e46ee06da21d2031545690c611dc11bc6f9cf19d196cecd0c59e1621267b7f10a510dd8c48c13a95c4be6f6803455bb7e7210ad695ad1dbc734b74d6a4cef2f09f17e66ae5cc6b09a9c6dd1cbdffd5b2f468f))
(br 110
(pk 5 9 0x75888d1e61bc5760adf98d75913bf11084c8ddcd)
(br 102
(pk 5 9 0x13df45da391e7783fbefad1c139a45ce6b37f3cd8cc563e7d0b9ad4266b5ddaebf)
(pk 7 15 0x1b5e92abbc756b0dbe9dfce3350823a55b622eeb58ead942fad3ce77aabf19b466739b449767bee0c9a16d2892591554f295a77b9df9e0ecd7335ea2e38d5d9f35aedbc46bb3578bf2e66d69678bb9ad2509caacb9b6db8e4ab4694debfcd562553d85677ace73c18d279cf5e8eeb932f46fa24da223ae369e73c05cd6b93222ef4a2999b2f068f))))))
(br 206
(br 174
(br 197
(pk 5 12 0x2335aa733b7d0f19c2c741bba49121a1fc47c70c74750653368793)
(br 112
(pk 6 14 0x431546bde73f2878ac740b9a9d54d0fcf218ac879efa3a4a367a15a4f0557bcfcea8795015cbfb7a981ddbf3c0e6bef37eb79d408363f3a2a6615e3a983)
(pk 7 13 0x1567fede7521811dc18ec54697cfc0d230266a6ede13af1c978ea49117de959dd4e92332f1fa9cea54927524fbc56441c0f1027f7855351594f9e45261e5e90f017159158d491242f8f7d28ccbe3b815e0099872797a49583)))
(br 173
(pk 7 14 0x43cdf817d61a074d64330bf781a78ccc427354b1c931d2dac8d8fc37b9d8a1e0c188de46664ae5d675b515697260677b6e78b67e1631cfd88e4d5da07b8e4be3438752feebd2782c1)
(br 179
(pk 7 16 0x63dad265f50ada5bb877f530be861dfc5d41537c28bd62acbfb44d42faeb0b6fb14ce4495d62ec137c9e5ea6872c6fd6cbe4166a79e8c431fb3c3f62ee76ae61dfc2d1505f0882facc2d136073a2f86d88bf0f11736b7ceee3a9277368c56e2e4c16921a490d27a2e4c6c0f6e5b9)
(pk 7 14 0x1a9d57e86773cc923f36f787ebfa67686bbb7c2296c46cd698df0564742c2305dbe887e72eb0e3aa714621d2f868ba3abe4359b909cd476f05d258e7c8383a9bd146c7591d7275c311367b4def960424b7e1c1a5ec71137899160d3bb))))
(br 230
(br 197
(pk 7 16 0x5280a98553572f82a9da4d5d4ed25f2940ac70d07eb6fcab5b809a50cb72a9a4fb638280cb44163a37e92021c441404dba4f8bed5553d315978f8e83c102e994df189bfe9074941059f0b81bb7431589bfe9070d4103a09f1d20a4d32f620b1d29908146301a142cd4c4f87dd)
(br 204
(pk 5 9 0x1561f5b9d628630a8ac6663885ca4bde04394c5ad570d4fdbca62702b1c6303bf90cb)
(br 185
(br 199
(pk 6 10 0x198b198f2deadfa4f7870f93d2fac885f18d22c7c281dcf42b71dc89db1d5bd0cd47f2c7d1)
(pk 7 18 0xe32d11efd2bd454edfc3a757bc7ee749388fcbf1d15a3a8e97d14346fe7a2489e94518ec38137736aff4a768a2c542102ded2cb8cfedfa41c34d290bb79f1f3a53c25f4bb50fb9b4ce04c299d674a1974d29e2b54a0b7b73952af5be668a44cf8ee4669dbe4ce44396397bb78ea271121ade17))
(pk 7 11 0x7c1cea1f3a9c5182b73ad6e92563a5bbe30b07723fbde7e2b0fc5621f8cab7c871a838aceb04161a3ea682435b9c998fd6f0d65daef74a1f8c727fc874aa0758e08f955908945d5b8c735f90e821725541d295))))
(br 197
(br 144
(pk 5 11 0x34a28558fb46eeb7a58e83c45fb7ddc18d4e0859f7f)
(br 204
(pk 6 13 0x7685118aa3a032de8c9a98f07428deeb0ab8e1783494a94d4d86d773ad2f1d8b8b79a94a5582a898759d4ddbc2636c71f93d4c637119dc4abcd7f)
(br 120
(pk 4 8 0x4a4d27a08fdbb73299bf5583858305)
(br 110
(pk 6 11 0x860ad5c276b9ad56f690fc6b31e0f44a37b7e0edcfacb73ba190e4adcb195bb781c4d4f4a4ad285564a3796c5f6ec72ad4fea763d062ac1a4b7e1f346966828f8ec1)
(pk 7 13 0x7f46e2df1317c921859af70593d1704c58ae6a18bb6e0a6903d586ddc1c1579565e5634877c2c79d7fd0c1869cfab21d6f638edeade16b71bfa7ff59f0d504be689a4dd6bd6bb7cdf67f71545e9da0c905e31cdc70277d17537497a183a62f4b71e8abaadc405bb793c98dee3de68281)))))
(br 203
(br 190
(pk 5 13 0xcc2999e551bc182e2957a04a8dde2af511dfe02f154ea69bc47cc55e82e671d2b)
(pk 7 16 0x14e1a6fc8a060d37ac8da5b39869e3dbfeb0fc6755a1a1e723a0c160419c6a9c0a1edab73e011b02ade2f100c9471fdd60c63b46b26a3a562180aaf897a1a562af34068a1a0135779a3b78e9b3d047721353a2ad96c74bea72502e54a67379e9de1c09c08050fb600b343055bf100d9fc935f29288d2154ccceb71d0686bd452b0e16ba48ad6eb3d7ffe3))
(br 155
(pk 4 11 0xeb45c69bc4e685bf998f91)
(br 209
(pk 6 14 0xeede1380eede9d84e6f125c40e4dc76f8fdbca72292674eddbd0fab16e63b8bd697a9e083be7de1cbe41cbd6eab52474ac2c87eea9c5)
(br 185
(br 204
(pk 5 8 0x388ab89e261311b8dac1a2de63cffad199ae3877f)
(br 189
(pk 5 10 0xfe682d37491038502ad6cf0b0ba1d567ccc8905220299d14bd1aac2cfa766f)
(pk 7 18 0x1f231d13077c8e2ed4ed6b2fa34959772d6eeb234dab5f2b59303f3b7ee6691afa3ddf1a80d561d4df25e2717b8b3d6e47912169791e34df34710adc5342b25465fe94419cde771a479f278cc8c77889bf86f23cbe3373a489c5c38dbdc4cf358ee42f3571699a8a694d725b2f97488b)))
(br 190
(pk 6 12 0x34d334896ddc9abcd34d18f9268f03519997c1ff7ac6ade00a9698499f586bbb51b5d8a8ff06c8c515a684ce611ade295f27c3e5f4d4f059d812fad14a5f3e669aa66f1d)
(br 187
(pk 6 14 0x1d0ff697c3d4fd0db3e624ab6fc9058c399b4d0aac996d1e4d1dcf0dfa2787c1a11fb56c37e86d93ccfea890de89128eb3fea32dbeac8eff198eb1c9f3b)
(pk 7 16 0x22be9d69ba47d450e7a99cfdb1a43a693228dee8e515ba9a33d5846ab0e9b6c5e39054db6928f132c6dd13a602cbf6d42ab4d0f7d9f855ee61734c7db8b6ab052acfc3e382a97c8bd6b18c712a9cc358e4ce5994292be6a98ffc9da43c9511ea89d723cdf898268c3f3e16a65b93ddaa616dff5ff)))))))))))))))))))
(br 186
(br 176
(br 197
(pk 5 8 0x6cb7431b75518ac82ee15db58fc43e862b31e82342bcb)
(br 102
(pk 5 11 0x1ca5866f869a285cc9aa63e763946652b2f4e63f)
(pk 7 14 0xe474332e62547f65b1d1c7f58b7279d1b8afa9de391d6ae395c33b65e9b097ecec66ae852bdbdd6210ae6f2ba82128746c88fd97571c6f95df995d6a8de251aae4579db6f10d9de38b1eead0e4fa5b56dceca6868a3cf8a09de6f1287c563f12fec992ba3c963d86133d537bf6e5f087d155d199631ce5a3c031d1fee77b8a095c1b78f5846d9dea6cbeafd95a3)))
(br 196
(br 182
(pk 7 14 0x14c2d630e8753dfd3b597222460ba1a9ac94a592f7e5bfe71e9d80ce80d3b379fd1eb07fe7b6b2892c8e93198ffacc6fd846fe47eacbf60d7ceee203152b8172fb58ceadc9e2ae48fa80cc7998e48f70466f651d7981acbf7632ca5888364e2903fdb13606e2a2c2eb206cbba65c7)
(br 142
(pk 4 6 0x2998f2aaaba55d94c175581)
(br 197
(pk 7 15 0x750c2cfa9910faf42c8f0650fe87486d2bd65fe5743ef782a3ee14989d21daaa46450d7acad247fec0cbf62eb74d20ca19fc196eb31cb94c195583639141363faaafad27594876865b77a64463f723cc504df1)
(pk 7 19 0xf869e2c9dba0c95bc568e50b84152beca14fd696573db0759416d2ca52f5f7298a57cda47fec463fe2199a8ace54af5f0ee6284f2dcd94321f3372650b1b86a662e87cb7a4a95ecb998f74066985f141226c66955c48f5590ef1c574a0ea973ac8a54d6527e83ac7f67bfb8a40c8aa9a19f226c18be21531fcea9b49a55346b27c881))))
(br 178
(br 94
(pk 6 14 0x3f8e9a4991cd64a59614e0ff17a834c146e2a3af699f506fe962a1af40cd3793d8d4c45a58a6169979954686631cc3443326a8f0ba4f1f9a914c9ec148f4b1543c7)
(br 197
(pk 6 13 0x1aa1932536639741639eafa213fcb9ea216d06a1cac152f1c3a91c7a988a57b654b8723fb25dbec1da5b1cd9d9eb4a8afccca7c56bd02e6a99a63774091ecdaaa19)
(br 187
(pk 6 10 0x7245ba9611df1edba0c91b64503bdfd1123fdfa8171f839de064f60ff40e77a4fed7ad2340a61223f35c7)
(br 117
(pk 6 12 0x12c34dd22bf0161cdeaa9d113f4ec1a06a5fbee91360e870e6ad5a7c9644d92c886faa300d63cc8da2e791ddd227f7c211fb1cf69619)
(br 102
(pk 6 14 0xcf7e67908ba59945c2b4f8991bdfdde0b52e37a76fe4b594da487965231a8aa6d43339f1958918759ee35afcc991cd0c1d953b3ffbdd164fa1a98fc2cf69619)
(pk 7 13 0xab4498f413c2238b9e42bba966915572ca8b9e52c193e426e91e12f239bdfb4b065ecf2395548f4b99226c8225989f07fa7f49fd92dededf11439e60f711e964504d92c1c324b072ba3f7f15deefa7f07fd832dbea23d941918b283a6f2bafdacb923c190e96031b16943a5cc91c7))))))
(br 188
(br 102
(pk 7 18 0x14aed56d5530703a992d713f8cf5d69748e0e075321ddebadf0937d3b48e790e6bed4dc67568c6b1fedaa03b8b8f6fc7b5dfb966b85aeb1bd2ef7ba63c139b5c47d665ef758c27368f1eb1aabbebf3faacf66c786766a95720a7142f777ddc0486c79f3f993fd7c277bb8026d6fcb6abbf11e555bb0f2211e5768910a2b4a525d1578fa622be16ab715433e57)
(br 201
(pk 7 14 0x3d6b5701672c7c12bb25f16a83a8a7cf61f29014f5db577443013a8a25bebad997e3e5f7717fc5aa895c6654b6b2138e8d4ae8487b18dcf412fe027f956a5a3bc6d96bc21b97fda587)
(br 94
(pk 7 15 0x9e9dea693fb3fa5691fbe530248adb7f89de0b714f4bfce222eaedc44b69437ad23c4efeb6d063455d8a8d775cba2f518aecbb7994d314d4aac893b73ff3bdea14cb9b7aca6bb0b294b116dee25a2a1a29d9145f1f5a2dc04027b55a2cd4d7642773bbb7b5cb7e7352dfd4fb318523b6c0918bfa9235f34fa88f11efe6f6ff5a494d67b83)
(br 210
(pk 7 13 0x452c447b663bfb353f6163e1fb66a66b2d76892fac7b5323ba6e8eef92d763e47891d197bcc78dfbee489fda51b1ed4d157688eac7fb6eb31cb8fe7b31e52ab3722390131e4598cef47b5e8f956d)
(br 91
(pk 6 10 0x389de1aaba97dc0e3a77c492d93bbf39f9e91c4eb4bad7a2a47d422cd0da41c3e86e28900f2eaea5f70fb54e81f4f580675a7d4a5)
(br 93
(pk 6 11 0x75a43bd66a392946cb7353107dcb742d2ba9d963226207d68548eaf2e31e7b1eb4be1d4267536227ef92ca4dc883)
(br 111
(pk 7 12 0x4785227378a41f2714839111531cd570b66b1fec07dd22721622ab31ed5be0c5561f74a4e48aecb18a948398f3ecc72e11e5f7feb077ecdd558f7ef49390b6607537c3dcdd2272c4d21647ef83)
(br 179
(pk 6 12 0x34b7c75ba0b1d69432c6b5b907b63fa90ce67fb149c8f8eb4fd460ebe05d8cf998a1e69310b76f29988feb98f55f5829eea3eb59ee75c9)
(pk 7 15 0x16d12469677b8beeb95d00b9290e8a534838e8f62c0964ed75a79d2edf5809eb6914cc7aaa0f8aa9a199ff441d7ff62fbac88e4ff38ddebdf0deff23889fd8f25b7dcf4e304b7489fd8f148cda54dd7fd760edd4f4a566397)))))))))
(br 96
(br 97
(pk 7 17 0x47f62baac2eb2cb4d2c140cbf62b0e2a5583c3330beaafad0bc63f38452852f39cc17cf1a7687acfd0d6f904b7ce1c54472997f64553655b9846ee733f7433e0a596980bbddc8a5b5)
(pk 7 17 0x312c61941220b7a1e2c56ca44dc1c2858b9d561d6c7d0edf1b8ae0ca1af65d91fb36bbdce92df0a589edbeab0cbac15a48d7ecae452c9635b9c1c0ee7b253dda8149f6676fa0db465fb5f21e3914929a7a14aa6fac7227e6ab33b))
(br 94
(br 184
(pk 7 13 0x17610b1ca46e8630f14b3a5b3fb885fd7ed2e762927b314bd8ccf63bc42ee66dcc77f9b9a3d2ca4ee6743331a8c1e6bffd2ca5ea157293c91ffb75852fffb05fd1a67924e91b9fbb5)
(br 98
(pk 7 16 0x2f8b53223729a933d7a5f1bf11d6dcd49c22dc040c58ff39fb673a7ece17394a98e8a475ce7c89f4cc62a8667aa198fa84731db64f3bc97ee0eaec145514fa9c1eb094479fa08e63393c73385c6294998ea7a1f4314a0a19f8e834619dc5ce0a450546bd3e2a05c0d7b4c8fa897368ff72247b5)
(br 100
(pk 6 17 0x77e86d558cd2b67c9ebd02fb9d034593ce4fcbe2ffd0872ed535a1a3997dcbefae3c3ed5c9c4fe244d55d87ed5a64f068e67d2c8cec63f77397c7715afcbe9d8d4b2247b5)
(br 102
(pk 7 12 0x38ceccc63c9d9c6868b647b14f3df8563a61de2a1af6c94b89f19a182eb1948cd63f848a527d18036b454ed5655a28852a825c69653521c62b2fd31f0ad774ed63f85a9dc0576d22a8673)
(br 93
(pk 6 16 0x96375e9dcbededefdb4b09f5fbbb14814b6a9fb7d713eade96d5e9f0057675652daa6a471c96522b7b9d12747302aefe13e4419c46bfd2daa067f4b6a9f94d315)
(br 201
(pk 5 11 0x892daae2713bd3c8f86525b35d435f7175b9c89f5fb715ea1b55c9f19a1f71995)
(br 101
(pk 6 13 0x396fe0eeabfa1a3159492eb2865f29a614ad65d758eb2ebbb574329462a7c4f5f4befe71e062ffec58fecd4d0c622e764452eb158fb5)
(br 109
(pk 6 13 0x86d52fc2fccc6e754c9ffdc4a4887452ce8c338bf2333dd8fff19a1cb6a8cd488daa48f296d523297f09deb)
(pk 7 17 0x3cc79a853b534677817fd05fb7164e3fe91b94a9998e8dbc7454fa32850f293f9f6ab3f4523c9f11959aea1e7f296ab2591d2b71fb123e9145d12cc7aa2cfd11a76312785fd44b9220c555188c75ae9ad4f19a5a48b22a599a2534ec886697b677afc8f0672e07fd18be77f62343d64fe8c99daad7fdc4a7aeb)))))))))
(br 106
(br 184
(br 92
(pk 5 9 0xb6cf6f9b1e5267646296a237fe71c6694c206f2b1d3)
(br 90
(pk 4 9 0x6d8e5f17c84e65dc6794b)
(br 199
(pk 5 11 0x7729846e0baec15e5291d0634abedc639bde82a555563109f19d3)
(br 101
(pk 5 9 0x1aafb2d590e9ece71c52721bea296397cd54c3a56653e6386cb97)
(pk 7 15 0x335f0d7d0e9f8d90f1f9650f58cf914bb63755558c718a90cb9b4ab58e36b1cf570a1e976dd68fe6c9e0a99bf9c64295ac79765a355f0d7b077bc2792ad27bfc55727bfd6e5f7c0b71aaa29d743cf25546d63a93ca1f6c29361f256a99712df65d8ac7523bd9bcaa8a47c56976c679edf2f8d5dcf7858f9e77c68d64d3)))))
(br 160
(pk 6 13 0x1c6c5ce373301042790e349ade670cf4f7e4a7c6bfe10f1dea694db8c381b2fff013e4f6fa3095f9a47276d6cb0596cef7f2f959a82b0f0cd2998cc7b2b17b)
(br 98
(pk 7 14 0xe45f696e89e4f4da79b9c04d34c2e0714a444a7e8c453de12b1b49e7f948948f076a1983b5c71a8ffd4448364ec719e890e3edf555e11ff5d8edf1c72e07ba19afadaf57686aae1689b)
(br 204
(br 181
(pk 6 16 0x3e25971543333cafa554b0cc545a18371516866697b568ce48d0dc550db41f43fe8706f14554fd407435bdd94f4a2a79364315c7)
(pk 7 17 0x65a1adf0f8a87b178cce062b4d0ca64f2fa76cec854e30d2d68a86fe6b4396c6e1a9db7d428ab743153e198baf62b4cd80e1affae46b701d8e36bb1f71a77665c88e7533da1e452c7c54dd0c1c338d6a9b52c1d8e5256170394b28e6f525))
(pk 7 14 0x58cc79ec0d763553332b18e173e0fc6ff325a4c72c8ad2bd1ece3739ea02fe5f4f39e9c67ec96ccc0c6b43862a5bdf9f0c2d5430362f0911179047eb35e82eb5a28dc7f5b0f0decd8878fd552f99c8b7cd547ff0beee52869e0e1a479c3982e86b733028c3ed522799db9)))))
(br 102
(br 184
(pk 6 13 0x5216290b5da582d94ffd013d3469635b7cd9fc6c668d2f882ccc674c7365ee860e19d2ce1becf6a6430709d1bbf383e7cf28f9a5948753331995b1)
(br 109
(pk 6 11 0xfadd350a9f1187165c9299cfe671faf492b20b92ca5aeed30d8a5aae5ba0709d0c15c64c6399ba52d5880b64a63e0afa8c96bb0725ee94b502e7)
(pk 7 12 0x166ccefe0597c3537bbf5fc43febac7d4eceb9b5c409ffaecb58ac27388db57769a58550c152cb236e4fef9a40217333384e065905c4a2a594105dabb568174b29339afaee88ba0bff1073f782e87fd368e143dcf9e3ffad43d9fbaeb0e3feeaec294048617e20de2eeb6f9b06e4c66cbed4fa3)))
(br 92
(br 181
(pk 3 6 0x3a58648bf9b)
(br 97
(pk 7 15 0x4722df65f512d129117b6f84faac1c87a779e6c4187897477cdf9db3f8a2407297c245aaca79819b279aedf67a77c79ceb369290f33a763f259b7f3300e67a552339514830cf4da63c0f546697439d8cc0b9fa04e8a6dfd94ef2083b734be722a56e621b6a619)
(pk 7 17 0x6ee2295eaeb6383e96d5530677c75b3c0cb3cefed9c7a58701d0ccd8e970b8bb7c410e2701edb7c43d6bb6867c32eb22bd378666f412e616baff9b19b294a587ccca57b048a663fc73d418a504e63308c533821f83df00a58593cd73b)))
(br 90
(br 111
(pk 6 15 0x3d59ee77d5211dfc883e87cecf7d594484faedf4b052c52c17be6644190c771f5437a25c23597606391486454f914108b365fe963386414b6fb54d4ea3)
(br 105
(pk 5 7 0x12eda3591231e4bd4b1df510cf8a99e3db14a5bf894161963f1)
(pk 7 14 0x6f4b592ac156457d4e71b81aed2dbe6f85c5994fe96df0ba0d302cde9688534dea2a3a534139df434b3f12ef51fa99bd2f3cc9c3e39b55bf150cccf575a5b9c4a751897413352fcdaa39064071c160b3bce6a82b1d052f7c278f9b8a99a1b689653ceab0322a0a009d1545eb7aa19f531f94e251f1)))
(br 98
(br 181
(pk 6 11 0x3fb7c8fac013a0a13b3fd446df77189ec3247e9ce52ab5325ca6febdaa9c2e7ee072ed567d1916f9b)
(br 111
(br 97
(pk 6 16 0x2ed0c556e04b4917f4ba08f19cd5461691d29e70f6ab1f948753065ba1998196e479dbbaa04e3758f4a2a0ebb30aad6ea6698a867cb7151b99c3c45fc75bee1)
(br 100
(pk 3 4 0x47275bd5)
(br 79
(pk 5 15 0x297aadd93b1cf373ad76c270661c2edc65429722bd)
(pk 7 13 0xa75c8c917ffa6a8f1c302d6a504aab1714b9d556639722ea105a2a18f9cc7e0c1f23cf8e1899871154c54ba375b9aead7fcfc10f2442c0ff817524333158c80d7a4f48be82c8db3c6412d8fc19120be1232f550c2d58cbf96eb5dbe7ee1e6ebb6e715228ad08310e728a7c6ea44e06e2abd45d7b652670f))))
(br 184
(pk 6 12 0x7cbbe27b0e9fd567c8a9a30a6985b8a1e7e0b5305a9aaafe423f1ec7f8fdc1fffbe03f13d80d4d18af394c7f46138a9fde4f6df5f108771c1f3a3f6ffafd)
(br 97
(br 93
(pk 5 10 0x105a5d61d067d4c013e4f53ee43c7789551d33b77e91)
(pk 7 16 0x397337476854ca60edb5725dba0edb220cd25266971d1f0ce841bcca6eedf83d66f9f9b540556fe7d4c1bc527a9bfa2421e6eb0b99debe11dabf17723ce073aacc7c5c4ae5ba1dbe447fc413cfc730373e9151b99c3c0bb75069a7a7f117232e017f79af95533917f4f41cc759d5506330787fd))
(pk 7 15 0x37fe3aed9ca1e3736f1155721dbe41638f88cbf9ff500c3812d3fcc703dc02c76efd6f9b993df98946ecbf587d9feac7388da062cd2a2c64b99fc6feb6cc705db09c0ec7ddfadfd74895b00976b76adb167793dc22909dbeee3bb7ffa5de13fb89afbfba6ff58eecdf4b6eefa7d0e32a1e73e80bfb39d)))))
(br 111
(pk 7 18 0x7b758328dba45fc03279c9c2d55956793d9c913f985a467315701a29e58f0e44b986b7710daa52b76963a0973b6335f4be70970b4b9db1dee6a97ea7e65cc169ba82720c87236c751ffd714c8c1a0a5c22f163ea83393ef86522e6a89fcc385a772f8eb2e76f9ffeb9aa398ea585bbe07537f096eb5cc2dffae0677c29075f3577f9d19f)
(br 101
(pk 6 16 0x7f37c5a59d7dcdf4bfd16c74f5dffea17db229369bfdda85ac3bfa5ed873aa96ffbfc43ff15bdf070373bdfc7db076b5fe6976ab7ca78af8d5fcd2dfc849ea3)
(br 97
(pk 7 17 0x1daa80a5697e846e81fc20ca0994fff1de33bd475842d1b9ba653da58ec8e95a16832247067fa5b8f4164ed53f8fad83f976bb274f5ea3a0f7fb83beabdc71e0ee4faa829625bff7c4bc4df35ca41c6de7b536fbf8657c2e7be0ed72225f525b559390fd)
(pk 7 16 0x4ac9c27abd1b80c9f3de371f3becfaf703cb5d09d943287876afd5fd73d504191f2581a0b1ce47c19ee019f56ae16f77d1ba9e97c59d032724b5e9cd91d3f05a5f88b32ec732fe682fa965f71065c78d539aa80e4e477c0b7f914b29368f57598e3e82d3bfffbb5)))))))))))))))
(br 184
(br 190
(br 206
(pk 5 15 0x178440d9a9a49a857351ccc7dedd2ffe38cd4debb4b291d)
(br 218
(pk 6 13 0x5d03c6e3a527c8de331cd67de527cc74183e4733f3e66b78a174d09f15ef49291d4d07f14a5378e943f2fc78550fce84ecdfdf7aeed6e60b99cdd3437af03bb)
(br 98
(pk 6 13 0x2f0171b7bd8599bae7a1fafb55a245da3ed2fb1ffd0783450e771531057bc0e0c45d704e6a621df3767c66121c69a215ef781a2d3)
(br 110
(pk 6 20 0x17ff1d184ea6645921c0ecf5fc6d63aabe518ba23177e831f05c065fc91d6cd0e9d81ca7153b1f211500a7db997a489edccdcc9f5504830f760f)
(br 210
(pk 4 6 0x34cc6c740e3e0f15)
(pk 7 15 0xdd4dcf5ef295d95606a67cab2a0aed2b3531f30a5a27bce8147bddc4a8c271858ef78fed80e65bd1ff678284e71afeb81f8b41829c6920dbcd9de2dcf1280d9f128f0c5ce07f49afaf9ee5eb6ae9140c45d184e0fd184ee35f1f28cda079e890cd365fb8d0e1b3c7aac54aab085d1795c71c62e8aeebde8a1ba6bde2a1726a1e3745bb09))))))
(br 106
(br 94
(pk 5 12 0x1181e1b9d214329015978ab8e590cd259b78255d6b8bd3b1d43b10eccd14bca51e5f)
(br 92
(pk 7 16 0x2ca456370d9506dd4af2627cbc79aec87e944a62e739d2418094965eb6c38041cf29c287b9c8db6fa5cd2d83dca973b01ca52cdbf5be0130a2c95bad913c9080e21627c66db62aa6084a4cc2dc67902079e53655917869e66a767f65467f921f6f9b43b)
(br 90
(pk 5 9 0x1621da48d32a90f2a4348ce32b1490ece33e96ed)
(br 196
(pk 5 13 0x16dda371b971dfe5e04524a5c62af2e432c535e876293e9a5f)
(br 178
(pk 7 15 0x453741730e529838fd95eac74d5e1e4846d8e7cfe16f1534541f2e038ff69dedf155740ec276bf811c9bd19fc621fefacb3cf87e9abc6935ec45350cbc1eec01279d23594d01f297a28d03a9b12b)
(br 210
(pk 7 18 0x2e5c7e60537cb83d0f96072f7f05cd49a0f6b26db81d34eb4bd4d1b08be15bb8fdf6f786149050d2976bf83ce375a03cb62a7a545298c2a62b9ab28a5253331f46040a8dfde920a465bfa297dedbe79)
(br 218
(pk 5 9 0x6badc744f521f9f059fcfb73bb007fd7c3564acfef788a7e2b0baf04aeefcd4cd)
(br 226
(pk 7 20 0x2dcc24d465be71f3d1baaae5531507e1c0935842e1d6aaa1dbaa62ac46a5e0aa7f39bad0ab74bb8e3082e9a75aaad8c621883fe51d86948575da1ca3b58c04354c542ba1c18aea91bc1e6386f3d5549a37b7f7403b4d2afef0e8dc37525e00a99af61ec7358e6a180e5335fdbf43c299b25550ddca1d55293d83bb)
(br 162
(br 96
(pk 5 8 0x1de16ee92dd0f85bd466beedb638d8846dd977568ab81)
(br 204
(pk 6 14 0x16cbc6f1a97cb9f4756dfc7c14ee0a3b138e04f8e1692cf1af504e30aab8c44f2e6dc639034eef0c65c62ef3d0ab8f9132f55)
(pk 7 14 0x284c21ea5bf9f9b9dfdc624aed6b7192862e375287a8906a6107fe6a3b0c60e13149cb5c64b6373d1ff1c561af9516fb3add288abecf0b8369a5e2546c205d972fb8dae6605c8dbdd4a976ba727f4d0131fa31cf1a3080874186dfc7c4a67b9dc936c6e3379143fb6cf0d80eba9)))
(pk 6 14 0x2d8e39226e30b1cbca8dd724f353e0eb32f9794aec6e35ca456cddcbdc92ed7aa85514777c1fb93e3dd8e23e5))))))))))
(br 94
(pk 6 13 0x3a2d9ec8cbbac1b8b1f226f210bc773bd6de54884cf962f479137cd0790d3daf9a0a7f3a868a533bb38d65b82c51d468760e835e52d0ec9734be533b)
(br 92
(br 210
(pk 6 11 0x5e8c4dd1d17296d03f1134cc1dc65e07db01e37efa28c43795075b67a1d81d1524160e6fad91acc567809143b79)
(br 98
(pk 5 8 0x1b032372718f323fa0d4b079a0d7d1b06bc9143b)
(br 178
(pk 6 11 0x4ba596537ebbcca07a9a185f110c178cec2739dbe5e9d88cd17a283a6acfab1ed976794b224efe449c31d8a9e61f5e67f57f3aa308859173fbe0e7954d8a5ac919b)
(pk 7 16 0x676f8138fc6e0e97ffe9a3964036543eca6fd1f8726a5cec4b6c23f44d9defb5cfe65df44894d5daecf1f23f51f12c84e031d73e6bad831e9c7bffd4480d767cb530e79c21d3458cfcf3329f03a764ec1fd2ad4cbc7daa3268fef9b))))
(br 178
(br 102
(pk 7 15 0x594b3844bf697e45653aa98ad91843e877659027e251c27150b37dc1fee456719e760a45daefe1c7b53222bf518b21dcf5f4f63733a9b10bda3bb81d1ac8f0e5ed339de4d151ba185fd6d1b4cf9e15430138fc555f4c1488588a3746451b9b430b3e4d45532f2bdf1beef074b49712cb5c8f7369f5dade364e0576953cc1cda8d5d)
(br 98
(pk 6 12 0x96c23e79451eeec61639edc915352edc10815d9e5554b3d8518576050e79f91766bbc873d9766bbc9d7ca9a1e791)
(br 96
(pk 6 11 0x1dcda92f94b0e4c28ab6961ec8976d64c4ce6d6fafc96d73d9165197e99dbfea75137281e96117f307ebfc87d4d0caa30ede6325bf2973b)
(br 142
(pk 0 0 0x0)
(br 90
(pk 6 11 0xacf5909d9444ebff1c28b9108421fec77ca6f13ffd1bdf16c8ef9aecf057f65ed25d56cf23cefa368c3a97b92288e093cf3d)
(br 192
(pk 7 13 0xb7dec8659a3ebdff7c4dca3caab768bda768fa9a1a2979e45bc645e3fc77cd80e8a16db228e67922979fc7aec5b3e4f7d8cbab77cd73297ef9b41c2a3753434522ff38f07ee13f68e3f987e56f52a3)
(pk 6 12 0x1dc63db33f386c5e0e4f7bfaa24fe4de2a15b329ec05aba49c5170f7bfa9dc14ea369a8c1e7298f96a5c3bf8b4077563ebf687c56755da18eabb18fae2135684319756ffdf)))))))
(br 210
(pk 7 18 0x2dc17977c8d5c5917b2b3d39053dbe49775bc20f378f6ae86f1b2c079a070b834d9dc2cbec703a309c5e1756e3268e99bfbd8366f2ba269bfb80ecc5416dbb40ff24d1a4d7b7f5307b0816456e0b7b15cd1f5333020a46ada483e6f24fd76f70e16337b530967beed5c14de774a778a5b8e978de30808aecd3e63e1480b333d015851405fd27470ef2df)
(br 90
(pk 7 14 0x2afadf03bd1c163a2b1b87e7cbc6cb6fa369788ee45204e2cdc73addf675a18c4f05178dd4a7cf7b9056175e1b3533f979148042ca4dabbe23a68edf199b4906af9f2520d012f6d3e6ef8bccd4b)
(br 98
(br 226
(pk 5 10 0x1ac1ff699f275e3930a906ea60b5b7b5d5e66df30fc8eb5760289679d)
(br 34
(pk 0 0 0x0)
(br 174
(pk 6 11 0x6d12edbe80be46138df3ceedee30aadae94809ae785fdc2ab7c887c9ef8ed6e026715b0b97915)
(pk 7 16 0x1d21ed2872796ba5bced708ee3f8e2b38cc79c7297ba7425afdf9f77f2f9636eaaa07f6b52acab313e6601f6ccd0c34273173d4539ee3a5833bb5761367a8c9d2f881bd4f19c2431762e9841979afbcd83c79394a5ba86dc52f9c3618e1e0d9e3015ca5c3dce7d187))))
(br 162
(br 96
(pk 7 13 0x5b4652c34ef185980ccd6fb8cafb6d24347cace797adbb7bcd3886ada699afcfa7743c27cf492acefb24b490d5fb680678cea4f45134fb02b303ed1939f677c48f7a5a9ab6e3ce1a3e96ddab1df1df72aa5b7d4b87a3270b6a31f5dbf25ea1494b3b4bc0518ee073cee97122f979da8da5e717d8b5)
(br 102
(pk 7 15 0x134062e1ce97ebd7537b84b84ff35d3bfd7ed00a2e7f37fdd64c44b94eba680f38bf93f4b249bb0338bfbba4fd6d0123841596a847cc2bdf3da43fe8d1de496a69c6ee43feb89de048bad652eb3f93197fa3b27e74611819619bad19ceb292f96dcf)
(br 152
(pk 3 5 0x39c2336f91fdb)
(br 218
(pk 7 17 0x7685a229ab884faff5fc7fd78916cf81fa9562d84ffc19af6be73ad93be445033eb3cd4a13dbdc3737c84b474ded6d08baacdad9b5f5dd968bfa38946a57aeba69afd62fbb423b12fca3)
(br 192
(pk 5 10 0x1f8719b7d027fa468786cd79f5d7c1ae85a0dddff5d24e309ed)
(br 214
(pk 5 10 0xdad87b2efe739c6f84dcce36536db1f71cf98fd5530a1e34a139d05ce36523e75fd7)
(pk 7 15 0x62be3e711dd4acb75c39ffa4ebb2dd1c1ee7a32b73054943d7067acfd7490b747719ae769c2e7494b534634b3f80cbcb7aaa92308ee0dfccc1fef0fc2e2daf8f7beff06c477bec9e6fc3f4493dc213c1eee71f3e384847d61ab41e719a3824e70491214e3dd246ab2464b72d718353add84ba966f6d8c4d4b9fd768a0a45ee92e3eddd)))))))
(pk 7 17 0x3b2ebb2f090353742dd4637771f866f946ee9e1689d71aba368e351b16343b9ca36bacc470f5ae967debb158fc2c777c367cf3a24fa34d7ed11455f28cbf1a9ddf0de39f4b))))))))))
(br 90
(br 96
(pk 7 21 0xb66a8979491247297dda2d9287d176c100f36a0b7df4bccd51c6736a1add05484a7db585a3ca14655fc90de6d994be4825b767a48cffadf6de2ed9a2569f294b12c19110cd2b842441223343848b2cd6b9e4cf4c9cbe097efab4fdb1e4cb291eedf902e453292fda248c53ce71fa225f299a57d522934591eca1f45fb2f43b)
(br 178
(br 92
(pk 7 15 0x19cf37d0bd6c15cc5c4caf54ef915b28696bfe468d312c8505f205b2adcc4147e7cbcc2f9726e7d1b45d7a0afda2898e78a597c30b682267e2e44169732ca5e544c81e2a17c446dac8bff6157ca5a31e65ac28e4a39e697ca44db994a9973c9cd)
(br 98
(pk 6 12 0x7f4b11b1e992fd4979e5e53538e8d75adeaf0a2664f2235b6fcde20fb1d36d86b3fe84b0d7dd7231711dad120d6baefdc26c02fe61bc4463a897c9f0362ef979ed)
(br 106
(pk 6 13 0x4de4f0b2bf326aaa3856bcabcaa810bc8ea666b2931f05bb0997b293d4d3426aa9ca64573f2b22195a9b498ae0a3e7848a3)
(br 94
(pk 7 14 0x9f12690d14cf248b5fe888683efebf464d686bcc4849c9e6bbe50de49e79c56e0a1c7db82be9d11733d395531a99e197a306877f9195ac77e6b4bc1d35b19e2f21c7ad7c5f4a616799255b325fef817c4bf9c16e76b89b7c466b46a57d3e73de6d81a26139768f2a88ff2adead)
(br 188
(pk 6 10 0x14ff5aeb7490adf212d15e2fbbbbe1e1cb52e0b05a55dd3cf122346ca6bd4b0b1f7f2653a9b88a85cd)
(br 100
(pk 7 16 0xe8aa5be5f08987c2c2ad92d75bee89ff38f093154d0df23a4d122d35ed9c41dfe5e1a6b6b028abec489be72855a7218c997aaa3a2deea0d379220687dc475e62e44bdf26c03d94bf329ca4dacbd1d8926559950cbd6ed647e4172e689aa17cdacff123e4fd1ad8742cbc1668ed04e57c798f1178522652f714b7c9136e1)
(br 174
(pk 6 16 0x2f1b59208d63f010fc7e6d4e15ad4e09411d35dd99578a93197b45dbf34be5415b9c8250cbc9b5df90bd95f271454af31ab767911519cd639651ac54ea305cb)
(br 102
(pk 6 14 0x22eca4cce6d1ca28129eec8a56f9078651b44933ebb1586b92e2d779220b6586e23048b90cf916d028aa197b533a3)
(pk 7 16 0xb984c5122a3f2f26278acbdf9bc205c5514cebb3ea2455e17e7ba1fbf3b7c5c99e13f89b3eda0826550db453b6139246b6bfd67dd8fe26cf495e82ee965c9594c6b1fa1828265496a9a185d8a7c8b8162a995a30794c2d24bc43654563a09f15a9979379218acb3b7e402e76b9950d18a85a252d1)))))))))
(br 106
(br 174
(pk 7 15 0x148eb29f911088badb65e868ab8e3cf2ed1caf475da793f6e6d50910810d9e6f5738bdfa5dcf2424e6b1f833b455f2af2497ca48868127edcd2e570ad9431a646aa662a509a624e71efcdda447316f2f036ea644cadf54eb4748979095)
(pk 7 15 0xfb25a50a38da64a5996ca698e8a8972ad71e4c4b48b2d1338d4f74465e114f9993d4f748d54e75b24ef227948a36b5816ca0f2adccc782916647e1886ada2979ac14542f2a4cd3784920a5e2a720b278abc2a643ba2ad0be261eeb81a2c0f3909991324c84cf0476b49973b731ac159e3f923353049c97d272b8cf0555a3bf35a0b53069f034cc979d5))
(br 174
(br 92
(pk 7 13 0x151c0f7e61e909e4728267be84fc82d0c09782907f4379e2f1646d8bd26163856b5e179082754092f3c8abe5aa341e9aba4dad121a70f1df25bd4fa160c89c77c34de3ccd53cfe93dc479a5cf3947e86329faf53a3)
(br 94
(br 115
(pk 4 5 0x12e444a73add428ca10bcf)
(pk 7 19 0x7d5389455aeb03d04a9d56e797e3cb55176f85bad4e1b4cbc51c921a5f82d4c55a7e2b9f3212804cef95379064ca097a90190c0274121726d6034c851ca50c3a05f229a668e7912c644f263b5a2e8c24e257efdc63bf03ca65c0249d32f944b55ce2112e356949290cfcbc6697f9262f25d98fb73a312434ff7c5b97b31f66d2324e862509f6e25212bc41a2a52255f))
(br 98
(pk 7 15 0x5998846652e39e6a95616a7336a8bfe42418cd1b6292f6a893b5798cb629231764f2e24fd5a3ab52e6652359e2522a7210360bc8e4443425f4b72fe5181faefc2d6df658f5f2e3be45df2975b4b716fb3c164bf6836d)
(br 100
(pk 7 18 0x5ebd25bd5a0980adb88a818ea1af47a0f07a71b9410dd7b3243d51323a3d0dc54cceb557aa1a26020ad322a6a7cd059d306faa2c16dccbf1dbb0cf4e17397e650db58aaf2114cdb291759b512b61ad50be9b5b23195ac55a26fcc9fc4e3cef217935ba98dcbe8622eb662f685f45f257704265f6a0de99190f56b758aaf09f9)
(br 91
(pk 6 10 0x4e11eaa56e5a97398c2f591e8d418b97a5e44a85f413f2058eaf40e79319e4ed8f350904025faeb474b2517954c8f9262f7c84919ff1)
(br 97
(pk 7 16 0x55a3aa7547532788d08672e8cfd3297b75049e6b0bd9833dead67194cc9db2519d04bd324caaed4af7952a3a5a4e1b0fd4c93af1d030e92a9149ce54faa53098fbd503c7e87769901a1adc7da909069112bb4ab596b98de4ed39208633926132fbac4b97e847ebc7dc9e184fc876a5849e7748b293ccf2286ca7e3cbe40477eb5)
(pk 7 18 0xed8267083760f6a9484cb309d94d564a7ead67d53bdecb8e6aa9ca59c84338d6e62503792dd4ebb4cb5416427971020c682726533a11a85bd5bd32b73e836613f2711b84eed33af2638f3bb4ce967143058fcf36b263c812a8e0fedb)))))))
(br 176
(br 142
(pk 0 0 0x0)
(br 210
(pk 6 13 0x22b54355172b3c4a82c7be5c8eb2615673aa4f3c4a57223929c165223445d1895d6b2f9133e1bbed)
(pk 7 18 0x22e5e3a955c910d179abb7345d6e0666a64d2b4b77c99b955447a222ed1333531a3b0422f97288e39115f8eef87dbe456d1e22b6167cc3fc7ab111167bb5c444da30d99978eef9bcc724f6bd53e468e8dbe8f221bf094c9e3a44395bbe4f1eb714b6276b23aa57)))
(br 98
(br 91
(pk 6 13 0x8b88b8b2fb63afe0f9d337f53c1021538b1f8b8f7e1df503a15bae70d8bf11129cbc72745e7e1222a721edd521b85121d4b25)
(br 100
(pk 6 12 0x74bc1c7fbe7ace5171c28bdbeb8ccbc18f2160814e23881beadc1227e2855c42fe74ccfdfbf97b74881be8bd5)
(br 85
(pk 5 12 0x74ed2333eaa08d523c0c5bfa09199c359823f5128beaa09543)
(br 79
(pk 5 14 0x452f01f044a216783f5dfea9791e6e676c363b5059e7f4c152c74cc4afe8c4f8689)
(br 97
(pk 7 16 0xcc7dad8291357f3b4fe0a7f8a2f2a150507814dcf9fc4207d353c122e13d39225cc7dc5d422f91fbc65d089b978e8a7d723d273f1aef345ca806cf2e87cfc199b036aee244b3d2ae33f90d19952596dceab7ff583e3743b623da6614220679b886c543018db3d2ce4e97cceff6bd5)
(pk 7 14 0x7c8252c76c5c525f09d57f0baef8f0aacf15052f1d31c7d148f43058fb1d4e63bfdb912fd710ed61bfa998514ff191cf12f3c97ca38fdda660f54fe7f033a8a294b4bbf8183c6e7bd7acf3303e9a9e0db))))))
(br 92
(br 182
(pk 7 13 0x1667017bfc46b738db902b28ce08e70e7bff58e5054dfc12f094c0adf3733b284f3d18d8ed1a5bfa222c7412f31d04079ca7052f652e68c0c232670e7db1162efee225a2062b6c9692b2799ac8baca24f32e6e2fe96cf65463cd65abb28849fd)
(pk 7 15 0x891ad94846bd459e1b4c26fe5e6e5b3e5b2a063397c92a24ebcf1b6f9137c166e2a6b09ed5dd64dcedf227f1f697fa8ba31cbf9bebc8866955c9137ccc8bc831ccbdbca233aa2e92df0d2f446281a9c34159731fa206a7b65f4c26993a9499a99b80cc40f06c35e44c0e29f0f979582119f27a23a62a39df330fc9387ea62a7d99b7f2f1))
(br 94
(br 182
(br 105
(pk 6 13 0xfe8899fc18fe5cd4e0c3db59fd2fd442e2715adbe8b9ad73bf8d199d42e481f43093a636bb31194c723bbbf7efc092a1a4cf09adcf)
(br 102
(pk 5 11 0x3adae1eb7d171e3c4152d75acdd17108177ccf334603caf1)
(pk 7 15 0x55a675382814dc0cd5dc4e2b62d4cbe06477c49992907d56a7d72216036f9c179f53e245c9bf9138f3dac2efc0e9a19f2213e53ad9f93739c47d99c0d6d0c0fb89266b56c84be5429c7e82213caad2742059d47e4e4e7859e91927a46d8d61140ccde74d0f6ae75bfb5cf24c67cd7a127914750d4c4266ea058b9344a3)))
(pk 7 15 0x132b644e29e357f4c99e1474f22b6541a8b22fee3d6c17323a6e7f49198c586979f3fa4b88e3f3c34be99244d127167f39be1d509302db8aa713c3f6ff15b0503373f81ebd27951c5259e4d98bcb58691894a7cf26b6074c88a66644a468ea9c53d31d33291ae64a7067c9fc699a99b8a88b4c74a4354eea119ac51d18aaeda9fd7ec1))
(br 182
(br 102
(pk 7 14 0x22f6b7c39e2fafe8c02dbbfab45724c64dba3749bf97ec87209d105b2fd37025ba54fc1784953ca28f88ae5bb0c457288e6efe666c05452fa199b91399042d73ca2e267c365f7f11eea2ea7132fa62a6704338233f914cdbfad627be55b9dfdda35d92cb9db4464f36c76034c882b050cfa3eb)
(br 100
(pk 7 16 0xac85ba65452c125e3fa0912cf577e965e4483329513eb06dcfd6464d325bfb94750809192323dfa1c4a2e317f1b8fd336be2656ba7279451ba18d75e43d3a4d0f179040f6ef5b2965128b909b227c15acaefc854ae3b1b86e7c8a18d7148b9d33fa4c8c425ba3f309969a288a0bf19b4bc0cdc88b)
(br 210
(pk 6 12 0xfefa8a9e22fe2f92cb4ceb6e82bf9102b2917f32afed11028b6d370e8a406d90f6d20bb5fd19f22e965e45fc666c15640ef31b749cc9171472a2904915f)
(br 84
(pk 7 13 0x1171f9eb9165e764eb252894b01594dc7cff0cca5474983701950526e72f882c2a55b261c785a4dceedde379cf1fc4f8c89f6b1f716793008eb52b5727bae8bc133368916c7daac1e82cf0b45acb3d38f0b4559e0a1393a3)
(br 204
(pk 5 8 0x32db66d22a24e737ae26961b1388e099e3c1b8a16899b979)
(pk 7 17 0x221c3c51938bfbb4446d6b07ce20a3f59e536cd75bb23e91732c821698f290ab98f09110ec1178e8284f6863dc9cc636bcebc68c8148b91067bf08b8fc13dfbf35933360d973464ab42543f45fcf22e4446655653ce89d711960ab89ea477aecb4c784e4e8c0aa70f4e47d2365ac7bb43d194dd0dcbc93))))))
(br 190
(br 173
(pk 5 9 0x19bb40c741aed0522420f00feb223f32ab29af)
(br 188
(pk 6 13 0x36d1d1ff08ff4f1f4c5564f3594b3051d05d39fe3f050b4f2230509d6c4e29f0276fa48cc56342e8249c54ba6223a677aa7)
(br 197
(pk 5 8 0x1109d6de43c8fa252b7370fc440de41383d6492b316980f5b98829d)
(pk 7 14 0x1fcfe9e5e52595b0ae55109ef22c7357cacadbcafb3e1c767ffadc227eb779293708ff86d12a4b76aee76fa482dac4f39c365cbca5995666b34d4e3353949bb08fbef0d5b55be4fa463eff4b4f6622fc63f4935a63a53a511a5be4565e67291fcf9985666078faca797c53e4f91f597c6f25e974c55298927078fc4a14fbde4e94c748d383))))
(br 158
(br 196
(pk 6 11 0x4d1772079e472ed16dd278bb297cb3dfc1e76bfbedb3ea2eaaeb8eb26fe8e992ed776bac8d1)
(br 192
(pk 6 10 0x3345136f8d6198aa5adf88ee466a701e674c251f6af21f493953bb488e49e99bf91df0cf2726392521)
(br 250
(pk 6 13 0x1f5ce362615df2ffe2f89ad87c6d14a16a48b08a86b149846e3ec7afb152fb739da5308c34c55d4a6450b8a979871c1be4c37ac4a534cbc358dffbb21)
(br 102
(pk 5 13 0x711b0f5e4969d644443d1f157293fd92f898a4534ccd640f63c265df59118f471521)
(pk 7 16 0xa88caa4aa03d3899eb7e18cc7f5be89747797692d178d2adcc28dcedf59151d019b9bdf93c8cf83e6217592b0d89affee4e2e737c5911a3ff7398984a4319b84cd2fc6798a463a605d788bef8319cb696e2546297581e4c376e853e13368d97826534c746e31dd87218cfbf9521)))))
(pk 7 17 0xade1ab6446d5613c35c58f053ffc89b755732bd2648b8810e3df9937f521897bf8b1d3719b732f3f32f7f262f46bd0ba1557b6c71e7d3004ba0a7c7c86ef919260bb675be8eff3dfc895))))))))))))
(br 178
(br 192
(br 94
(pk 7 16 0x34a398d318e72a965a54e39ff1bcb254862a3789cd0b44bb5d551f536394d3d15a53af5de23d7a5fb1c5a048e6679b325935229a22ff4de4050d6fcc9ac52ec92b6b70530bca2af11e7c61b4ed72dc1628e415849723cce1a54fab61aff7bb4fc61a6b320d790cf6c4d7a3)
(br 110
(pk 7 18 0x19e4579a24aea631cc7ccdf5b136b8b463d763f05df0884215547cc2865e8a0bb518442128c9393c5519624bce1b732a291595e172923b956949309a5795bb29dc79ca3ccaec95bddcd)
(br 112
(pk 7 13 0x678ffd27b571696ff33eb3ce6657d413f3ee5b27dbeb94c141c7319efcda4559953adc680e27975f3639e40e1fa250f279e65d7c21765194d93da57ac42b05c8c724f2e1e8bc1cc2bd091e47e2b5e985a96e0e72978225a95a6567b54147cd)
(br 174
(pk 7 14 0x25b89f4cfdc6ded7532cb2e17b2ab7a1e341697b2f75b17b273630994a80f2f4bc2504ff8ef8fb6c5e38adfe6e633f1ac65e2545e6f7cdbc5ee2b6451a3c36fbd07178386bc202431cb0d079902d415b83cbdc47339df0bf7d6c351e6f0da34df1bd9e97c453435e8df89781e97dc1e40f04e4edf55f13bb7d191e976d5d)
(br 214
(pk 7 15 0x5f9dc9efa03bff75b7d4191ec8541b3244bcc5955bd8e790ededf7784e9215ee1f174576cbc075ff10b9f86f6b97b29f9a658a088fdf37d136151783a2b2be63bb2c5225e86991f264ea7e2a171d5335bc0b80bb483dfdbecb23b09148bca3)
(pk 7 14 0xf97ef85e7e0ebfee0f94cfd7f6c1bed9973c7765509fdf363bc751b3bc177c5ba1b49f53657fb64781adf360ab6ee47e7a335c359be6c273ccfe8c68622a37bed72bb97e80fdeb493fb9e6d54ee23bdfcfed27ee2374cafc4b4305996fb4db0ea17329a8ea17bb388dd560afe8654fe8f3b99dfe6519f5248c273fb491e82976dbe6d1))))))
(br 110
(br 187
(pk 7 16 0x5f8ded71d6fbf32ac15ae3bab8687db1daab93d56a618c528e8a60f3dbebaa6a31ba6a9a72468b95043e156f6467b7f886b9d96a1e718a6ea9d359e8c23e2cf73bd757034c43aba14e0594fd0f45925b49c7228359e8e9b841d656d594d07c2b2b5413294d1774e5340a8f7c33dad39918d11ac8b44d6536b3c3b275746f89)
(br 197
(br 190
(pk 5 11 0xd5647e7c8a1faf4682834ba109f1542f26360aef248b6e0f7f)
(br 196
(pk 4 6 0x2eb34c4f1f05dd694d)
(br 210
(pk 6 10 0x397be602b70f986cb95d3107f744c2adec836175195d3c89e513c5db73d85c26456905ab1d47c35fc9af22a9355526eebf97b6b5)
(pk 7 15 0x1b115a8e9dcfc550d4743856f83f3a93d4d7a2a828e80a1d7c5c67b895733fb805de4cd0e815eb46d8e1b7d1745543cfc0aa93f98ebbe94bed0f62ca1a875eb89d5256ecb348a1b1fb2b1d145522c9a655988dc0e9a27f181db58e9e1a87133c86aaa35536562b7639fdd))))
(br 217
(pk 7 12 0x249271f1888d144e09275bf765074aa5d15a513184c4615ef61349e2e31fba2e0b8e63c9bc867e1bc6c344c37433f5ee4022aca3f0fd074a15070ee54522813fba1d22ee93190ca71baae0a49c3786a2eda8a0f05502c1008aee8789)
(br 102
(pk 7 12 0x5235943453a8058e611851b2b53755637a4984612acada09c6d64dfb2b12dca68d8e15434d26b93f1ed24e1363db1c277988ac730bdaddaaf37443d28f37972ca1877d65dcd6dc6a98ed0d9589f22828c51524ea0a61185157bf7f078c28a45a6b7394d5e0a97addbaa6bd4ba283cfc1)
(br 177
(pk 6 11 0x104765c8312798938987b174514e37a52acd1d9fa09071c0b5fc9e02b20f62e4022a49d6e7965454163ee816a6860f18b4add0e6f)
(br 157
(pk 7 16 0x1b0546e7491ac659a91e840aa149f5248b40a92ae8de0b05df09bf33cc616570995b7571be15594e41efe27ae137f4565b724bd59687a078b9fc2dca68987417394d45d5c9aaef7)
(pk 7 13 0xa935fe0802956482bd92e1e696c5dfc921591dfe08d804546f775c24cba2f7009842877ef527a36fe491bddd716b289aff95f9bf6920a18505fb0f41e4c847b454bb8924db426543cfdbb909b504f68d5d184f28a0a6f)))))))
(br 106
(br 187
(br 115
(pk 4 8 0x37cbc218c8fb638d6fa229a0ecff5)
(br 94
(pk 5 10 0x6d223790a649a0a744f8a234c673bcae91e8c971d5eaf)
(pk 7 14 0x34a95b94886965238ceef221de34ebfc77e81bbe267d3bc4e5c8f463bc7c338fb778efdcf1c93ca1163b27379c4bcd3e911d48ffc1a0d33c64028dde7f37c48bd4d124f574b2e722d744fa82fc7484ea0f55703a2aba33add143ad767fab1dc20a38539a4f07bfa5691972bb120d7d03b3dc24d2ba1b12440c9)))
(br 197
(pk 7 18 0x11e3d429de31053af72551a3bfabe8da6b29d73c750167c90e0d4aa1391e0aaee48e8bbbfe990f5303978f21a9bdc63e48aab7052106bfadc14ae4569071d15d3c214ca21091697f554d36e01690d625b98e53e4d0da6c9050ae9553223b368fb26db817368fbca4c6ee56bbbbf9bb4c26b2937f0780c93f3447d27)
(br 144
(pk 4 9 0x2f499352365ee3499f524ec7)
(br 94
(pk 5 12 0x9aceb64dee6d05b5230848a95adefc048cc46b1c5e6f347491d5b1bfd4939f)
(br 177
(pk 6 13 0x1aca2791f763a488f7fb60635b93e6594171501ecad1dea8d6c9386f03ba35a06afc3d4cb47df1dc683aba131b67a4a3c13fcc77e47eb875edec74cbf9be47)
(pk 7 13 0x6b9266935e11dc274d16862663223d1a84fc99508100527749926475ec6f91d8802f63aebf4369aca6132c3d8e656db61ddc953a8c415dd24089a02e5258439b74341d5ecd4fc7330cdca5086d19bc5b1bde6b2ca462ba1a37c8fd5b9e22c3cc2c753184546d242bdcca2a3616610b90d6e0a613909d19f96e3a453dc92dd2685ea04ca65779a1693af))))))
(br 98
(br 96
(pk 5 10 0xd727b329a716ba9a1af73ed9de4b25fe7dc4d965e1a77b5)
(br 92
(pk 6 16 0x1e8249c77b88168ad36d2c5707716fafe64725e0e1b34d4a7155ba32f5bec72edbc60b624c95b70d362fb390fa59785afeda257a1a799a85)
(br 102
(pk 6 13 0x8b8d8bcbf09e5c6b0bb3f1cd37bb3844e47c54cb4390e446e3ea6c57fdcf334956f3228a023923322a8fe92e6d3846bcf)
(br 151
(pk 6 11 0x2d87693bc7277919902bd0888afea2b6cd5f3cef46229645dae075d97a7a8cbf25c6ed247d457799ea694062e14a162163b4ae446f51d4062e23291c8d85cf73a7ab5)
(br 95
(pk 7 15 0xdd6b8ae897acb028ff56be23dbdf18aa1af5ba36832edc27984465b23c9cc2f654ea791e5350c272302e45625c1368210e794cb95b9f1ae70b5311b9de19b4362c49f4a2231b41df)
(br 162
(pk 6 14 0xdd0b7c6139f34d7d06dea9b2ed4ea4d18ce275627f1b7e67abea32a3587e9a1631cea69181451edd475638f6c75e624f1f05d362163a6bd6db0b9)
(br 81
(pk 6 13 0x5b4a2dd05a191bad06c3fa763c33a8eb153476ecfa3a367c36fa694cd55c889581636aaa5af7ba6af)
(pk 7 16 0x2650cba75a2a469a6f8a94d0cc56cbfbd1ba6893e944d286691766536dc1d15d342cbd30dbf75e13c1edd1d4d21b484cfd5b87fdc5358e886bb7bb185557234b8a2bd2f1d2b132834e4c90b1c9906f2eaaa5f7f525d1216f76d28a83d33dcd9f))))))))
(br 96
(pk 7 15 0x8c46530b5eaf2695856ce44da34df117ead68cbfe24d64e656bfdb6055bf93b3f8c4865b613b7e6911a9f4306af49e725817074bfcc315b67874b535ed91159455a4f75cdbc6364e3bc7c6e0a992a451993aca6965f98721a2acb3c1df4f8109ef7d97f35e2f228daf7269197adfe2778ac49397b5eb657)
(br 190
(br 218
(pk 6 13 0x1eb422af2295c90ae9bdd6e4ca74d158173e34531a261e6cf5f8ee5f4c7cd82a9e4936deec675b050d26917e99d9ee3d1e535b8eff0f8ad1)
(br 102
(pk 7 16 0x2af4a851c0e31593530978295222d695fc3e5f4c350e5efe174ce3e1843a98b5aefe2a915b82dd82e99ef54e2b070c478496e7931875e912a3701d7afe0a441ea715c6f76f60984c5a4b4130ea7c9cefcf29c3e1c0e54e7ebfb7e64537f3defa9c6b3cc531bdd9c8afe83c5)
(pk 7 18 0x75ee772368e9278774880ee4e4f45c38ad32e5ba955347cd345618f39fae7ee256eae95517b73bc916893a647d3cf3f47077b9186f3c5ab7d77f26229339220abd09bf96e28ea6dd9fc4c422851557fc1e7ca64f4f69abcae0fafd347f1b3e9a74fea6927b5e0a1d49c5df038aadc0eb79a1845a0b9e4dbd17d3223fa9c51507228382915eadc8f328f)))
(br 102
(br 95
(pk 6 14 0x384571f388de4e3bc7bbe0e2694eec1c560705024cef07f34886f75184d0f2b81542d5bb29322927c2bac88c476d7527eb50570b499109cef592ad7e46da67)
(br 175
(pk 7 17 0x4ca6b7c277399c9bdc0c65f8e7be7e6f9e68cee157109d34e4891ef9b1782d77be67159ac0634b594cdf63f760dbcdc4fdddfcea4b0b1f15dbb0f17bba4595647d887ee445cef15d1ac958afd)
(br 85
(pk 7 15 0x2da4bd93ef92c6b3456a72679bf8fea745bb5915fd02d7a6dfca98845c7a4c8b699cd2867d65178b63934bd76e3c637f31d2ca98f70f323509d5a8ac947597f07eb28a6cebdcda3691aaca8026d45c9bf85f8b52fdd887)
(br 105
(pk 7 21 0x1148cce1a875550dfc9636bcf74e4fc0e03d3bdbe6d0bd29f343d28e319e6b211a1a2922bb5990fa5e39d47b02743726a990e3eb2044453229a78f55a51cf31e611d64da844a399cf3047597785d07224275bb1debd3a9590da487885ba99390e2b1f3bb742737664bd656ab37609d0d640b109b8bf8f89a3f32450f360f9b4fd4d2d195)
(br 188
(pk 6 14 0x1b454bad29a1c9116808aed1cda7c0fc15a463ee6d4dbb14eed88ac0b0c6fe8a7cef4b1fd7e36462bba15725ecd26af4ac57df07)
(br 204
(pk 7 15 0x18ecc4fc17ca1f2f3d82e1398de8599c2f1f158c60b8557133c50eed5d6b36b70159bd45865333af4040bac99cf952f4f286ca6739838bd1b05cf3339fadd2a89473cccf765ecb099583cd)
(pk 7 15 0x31cce7e8a61184ae021b2fd64433647bf2c3ce6a288bfd3bb32914d33af4ac1cbd30858bd05cc47fbe672f5e4f8cede359312b07727ab8ad61f39226a966c6571ebf7f3895d643e1f1b7f4bdf33acf71ebbe96b2eee2fe0eda3bca197226707465ad12725f9b457014541e722bef839321)))))))
(br 94
(br 92
(pk 6 11 0x4df48a4b7cdf447f844c7fc71e3eb6118e74e4f5affc7171ff0cc8428a4f4142cdf5e3efec77902c99de965eb63e8f5fceaa7d7222ae2d)
(br 157
(pk 6 15 0x15edae805d25ae39494f7f9d4b4d13114ea6eafdc7b49e73ccd427bdd6c6b0fb3a5a3)
(br 97
(pk 6 10 0x223ab7973e9f7e33cc99fdf59fc4faf5353bdceb6672b099ffb8aacbcc9edfea793e4ca6cb)
(br 187
(pk 6 12 0x6902f122b64d4b23f5644d3d82b4aca9930efdcf124143d33cba6d6b9a93592491fb1235591d53e7)
(pk 7 16 0x16bd5b369aacbcc4f4eaf55f97b343a215937bf019901693cf09adf3b7c27f4b5f71e9c56dede16ce8a91fe96da79927efa9142732954554d0d4e978e7c27acff0d7fa6acfd14e9b243d591d514150f57263badaff7cfb421f8e95510cc9e58e7c6782d5ad2c727afeb6b73bddf4c4faee3efdaeb69ff7c93f1bb)))))
(br 92
(br 196
(pk 4 8 0x33be8b7ce89497d95afe0f)
(pk 7 13 0x3f8e6aa9e5f435f47fa890ff3923bf346883f3aa4fd678159e91d180e67b27f461fe39586d32b2024f06f4a295eab7461b59c73e5ee444d4fe8ab73107678a83c92cf258ad107991179210df32be626b721973cc0f8e111c1caf8a59de4bb6da5b9c8fd781c452c4c86ee68c4f311a29ac7185f99ea367c56ca8a11797fc70daf722d))
(br 100
(br 197
(pk 6 13 0x1321ebf3118ef17f3fa7a361a914dca425552c9a95a3727aaa8af6997ff8c87995269af34978e89e9af8c8cbed627b84ef7f6d248eb2877f82a591c7)
(br 187
(pk 7 17 0x5b99e697f4226a65cecf02a2ca94c49eae394bc77f1966a29deea26dbf53fa68ca65952cd4c938917a7589375352f89948db389deb67b027e0567a243d6a279c8c4ea71efe4ccad28b25ae96443b33f4f53d53d4c8a6a3)
(pk 7 16 0x184d80f3da9afc8c990991e9b7f2fef5a443fbf03da6864c8841f2e4cb6a6b1c1ea580adcb7051b8850f163d6aaaf74cc2bc0c729e49b4a63d2dfc84530bfec73f31e9dcc7314936a5c0ba255723b47fe97ea4b4c84d9e3d6537ba44f96e1b7ffa87a3625cea2e3b9)))
(br 112
(br 95
(pk 7 12 0x17617b372738f4b16b5c5d268027e6104e860aea1c32d36b27d65b365eecca59fa893fdc798fbfbf3e69650eb9abcb8fb07da33f7bc8ec4360d871587a96f649c992116e92799b109d4f8d2ddd07ac9c93a5955c569649c1716cd6a1c798ded942d6d)
(br 99
(pk 6 10 0xead4b650ba0f532dd056a567e67c374f9d472b702757a2b4bfe077d25893b752da8fb5ae47d7)
(pk 7 17 0x269568ee4efeab045e476e9b1dee65358f2c76a16727efab92e6aa19ab62d0bf1ea481692e9939c9cd8f1e55a3add750f647d73eaac7d5b4b9a99976bf386c78dae4f1f69aa107e3ee846daf6c16bfb5ca67f976b92b5f19b97696ebdfe8d6d1c9735cdbb82124e9b97eb5463eada4cd071e0e1ec5dcff45ad76d2568b323eb92daeda721d6d662d72bbd)))
(pk 6 9 0x8cd57a44d889dd49653391c719dd48932a295a7844b9f6709ef7226716b4708dbe7f5))))))))))))
(br 106
(br 176
(br 142
(pk 5 12 0x6bcc9d48c93b32ba886d6c89aa67497857d51d)
(pk 7 19 0x33530b1ccd4a3b3b90cd0b7449b9df658e1e4cb49f9254d84986803b0d263a8cd3da31d7ad25e4c34f79d219aaaa553480a6a2560322f50d1f8d88e53e22ca7b248bc3d935392ee3b34890dd846668da2c95b82caef7268f6429556eca4c5cd6eca95518e43743337b1c90a551a1b1bd14461a571f9fd5))
(br 188
(br 174
(pk 7 16 0x1f9cbb5414849fb5454434c1365a377bce48cbb7cf7eabd85626a6b19497c1a18da4e4127848cbb7dabce6903958136e0466ea569072929804b1df70383227b973786ebb7bc1c1abd2b0350f7b0b49d5574442bce6a88bc81a5c422b4c790f40c88f2346f028f1ef5223f557a5b91bb1139e064524a64256d257)
(br 144
(pk 6 14 0x378ea64f48feb4059867b30531effaeb1d5435d2ecc2c8c279540fde2fcacfcc8dddfca8ae0b0d60a43c08ad9814dcc77bcf9828ddf991bbbf9521)
(br 94
(pk 7 14 0x2102bf4a51080bffbc37532c5f17fde8c9d4467ea297e34667b2122bed0ea8f1e7901d899aa6f761e4076dbce37a97c7e025bf1c7812fe9541e3f6de5fd510963352a5740aa4692ccce8abd2ba5f7ba615230c20ab19d1ba9a1ea809f)
(br 210
(pk 6 11 0x348f391ac549207bc2391d739bf63c07addaab19c8dc3a56fb376981ccd7a3e8aa6040e3a6637b)
(br 218
(pk 5 7 0x6de35aecf793cbe560a0f019f1b1c34e41eddd5)
(br 182
(pk 7 16 0x3907638e5bb2388d8e3a9699687a524c655a4cbe31e473c207451bfa869babe6e812dfd906ef60783b4a9a557f5f8c4f99fcbe3ee40b2907092fb76473631e775c1afe3a31e7d4f7c63c4f06c8f2d2fcaae443c8d172d0758cbe91f740948e47be6f01a934246a6dd91d5d18f32d1504a477f728f)
(pk 7 14 0xf8c34267d8f3f84aaa38d6304868348793f1cc73fa484aabf58996bf81af562b1b8efb3f9ef718de04ae81540f1c7cd0cc7626c138efdfc6cbee9f1aaa961a7a858da551373a421fc66d03d71307b2e0f5553c2398256f2d1b46807aed1c4d2e48f96fd01e38663555f98e6520c639aaa508dd4c2647d79600598dc58ac96a1b97b)))))))
(br 174
(br 182
(br 92
(pk 6 11 0x6f8a73d946f1f181b097b1ed842b181bf314cbc556dedf92639b07ab5bf32606b4ab5899c7b5a5702e136b52527)
(pk 7 15 0x3d8bf7ab3c541cda666de34fa366d2f0bc04d6f506b6836d6031b5addb422dc122cb736f57d50ddef877d08d9e4365fbe785239bca44c7a33bb45e160eb6f6ca9219c5649ded9467a93ba6eb2d6b55d0ef197d7a82e24665ee3c05c65ef3372b1bc8e80f3d9082ccce3cbc6b5a5f2ba57))
(br 112
(br 92
(pk 5 10 0x39d940794d35b010aed63c87a6c655fd086b4b8da8498c1bf3)
(br 111
(pk 5 8 0xccbd635086a3af65ad78170f6ec7b528997)
(br 87
(pk 7 18 0x3d108cb65c0ddab597a0e04bd256c94571bc63da494b287a6df2e8c92868aeda0af318e637b390e210792fcab7496a2ad4b97b39b780dda92f30180a997a31185a32cc9455a571f4f68c94a4819287a2bb68dbc571b938aae55a46b711a90a38e63cb6d64a7d811d648cbc230f4945711d83d095e442ce3d99c7b53cab749aae129f63cc572ad4b2f66bf)
(pk 7 13 0x5d8abb5ce965ac5773bc8392f6c254b999b4182b0481c2eedcf03021ecd54d632bb28b715c75484838696a6d030e2b83d7958c0c48879e0917a5e12d4facca6666e654b3319bc83d8c5e09721e698ce04bf742b839797a70816d1a25d19f784b12ed1f5b4d5ba5e66f7858d2252c674c6a67025f24bb015b2fb721))))
(br 110
(pk 5 7 0xcf6573ac64b9957adc642bb9ed22149a118595631d03692b)
(br 92
(pk 7 16 0x6d7d2d8521c573c9f6f51bc86540efb1a439499dbe79022de3af19bde32db490e79b1854520f6c0e52b702563291dbc56b194cbb8c44de7902153bc56253c94d31ea03256d789691dc6792b909f9b2978de79293624aedc65da58a8de0781af33c8527)
(br 187
(pk 6 14 0x328eb57b39033332db17bbcfb25a4015b53cf7e63da980f42ccbc965204579244846ab6066d3bd245e42f229fd1f8a7f5de5e9233236f8bf37bf65b4289779a64e78d)
(br 197
(pk 7 14 0x25b483908ca7b7cc96b1db81b798eac6f6ee96774b2242d1d8f42ff8c425b434bb196d24ce5ef99651d7dac76f1925838363453427b0dbbb7c35f4ced1d8f4864ba67b8c85f6e2de32155634b9243ba19d0c575b095b92ca698caee5bcce4b92b6f98163ae3b18385c10adb8d27)
(br 157
(pk 5 10 0x16c73c9d6b281db8e5195b8f9adddbc375b85cfc3e6f6c732b58780d27)
(pk 7 19 0x3cde0fd6ee3f78c731fde0f61030e3dd284ce139cad8e8f782e07b51bb0bda1a907b7ad3ad670f30872b1b309c2e33c743034ef89490246f58f9da8717dbdea66f38c74355bcf65237353392ca61e49d6e4206a785c6523ab19e3f790f0383026dc8a4d08490ed57a86d234aae7d0b8a6e133a1e77c4a3026399d4ce435a6651b8ea4bd9c9fadd0f4379))))))))
(br 182
(br 94
(pk 6 11 0x2f85f3c7b6f15a60a35d2499deee5f2c635ad778f2f8b3a6797c93b48dc743b64fc775cd184c672423f2caf8171cee45b25fa482fa8ee8b6468bec9d19f)
(br 160
(pk 6 16 0x13d244249c2ca189127cf028197a48cde165a63ddc9e1688e4315694472f49f5c67378421e9f0bdfc7c841279df)
(br 195
(pk 7 14 0x22b9554c7b29bf090722e91e6cadd0707c3b1019874d904c3a98fbde3df6d9fdc91f7ca4d815b76e838ac6ed2b991e8c718bd2416e425270b7ba09371f5b8e52707e28591ee32636979)
(br 97
(pk 5 10 0xda477a99e6733fb9b491ca6fe5f968985cfa5f131f0736029fdf5cc1a47add955d)
(br 111
(pk 7 13 0x661a2aa60598f7d6288e6118bb809622ab737bc2ef605e30b62897749cee8adf198dcf652c454a109c9397ad6f08b58bf8ec4c21c6c4c323877224e87989c6614508676fe7ae26f6c7308718ac99bbd3006c5d9e9c7f50ca85437ef6b5a28a8b2470e6fdd0dda56edd108385f6cdf8dd9fddbeb181cbc0ca9f)
(pk 7 15 0x1bb2c4c5b0e2742fe5f1b4cddc4d2ce71dccd2ddd48e3b99f76ed2cf2e3d71deeee71aca6e329b9dad1a00fd27d977c1c723bfb947931877b1285f9bdbf99dda69df1d47dea8f1de3ef793ccd2f75bf))))))
(br 210
(br 218
(pk 4 9 0x2d8eeb65f2b81e7c0f4986958091)
(br 196
(pk 5 10 0xb0895ecbb573d1b4427ba3a1b5e915de9)
(br 111
(pk 6 13 0x1f310dcbc371895784cdc81cf7ba9244150ed30f18855252e1d15d43e3a0f8e1a5acb0718ad9fbb03733615d97cb1f15b7)
(br 152
(pk 4 7 0x6958873e370cc397a2a353)
(br 206
(pk 6 11 0x8aa9aec0d536fc148b12ca38557cc222b8eb32b2c8eee8dc460ac73740beac8dcc1e879b42ab74a87)
(br 230
(br 204
(pk 5 8 0x6a4602013e2a721570757872d395cdfc8cb)
(br 209
(pk 6 11 0x33808d23fdc3584561ca58afdf1cd376225ea1b2c56fe5f6e0745129cc91a57602472d1)
(pk 7 15 0x29858e95cd26972b1fbc727c60fd281f152bb4a032d23896dc56f2c60f14ac25f62486811d5f60fd29592414341ce71c2943ea691c1c120f76dd8379d6925c8f35051511e090795d2ad09e92b8cee58830aec358ac60d5d95cb9569651e13d23115250381da5857a8ae5bf14d76032d1)))
(pk 6 16 0x3fa5ce3c54febd452b87c2bff0525e33a0703aed6fdd9e0a8c89761d697b49ad760a2b2c7d4cae83b5113a978aa98e63a15d7f15e58391ed4de07ed02acbf8e8968715dd)))))))
(br 196
(pk 7 17 0x99ad0db31b8e80f2a13dc856372935a2ec56d74698e91ffc4c44a97e514c1d2bcaa0f13651291d21d46c7b4beb81a24f23c4474ac07a9135d80f651289e92f88e1d17aba785fc4b9b2ba1b091d1daaad3151dfe5f944d11f74a6161b444da4bde439223ff51c9e4d88929f)
(br 204
(br 218
(pk 5 9 0x467e36661b8f6565e68e309ad1bff279d332325)
(br 74
(pk 7 15 0x2e9b97e5133e6b7091f070894f47c3b280a1d947d11f1c1ed2a94872b5b8dc4f1f6b7d4be753a24e7bf893aecb7e898ddf98f782faa486beb1c3b50f80b900ffc4cbc682775530343817aa3)
(br 162
(br 201
(pk 6 13 0x3e2ac456661ed8984cc661471984553a1bc0ab2cd7e2f3ba5b2a84bcef33d7132d68950cb8cc69b35)
(pk 7 16 0x25a265ac7e3ebee8564bee24892fc8d653d0bdad1fc2d423ec50f21ebb6a61332fd70cddcbe473781ef767a85248d9406cb765ac8cf9b0998cce61f2e6c23591b39e5fd69cea106f5d68ecb2e91c96e78d0d4375cae9781a362d7fdf40411c6f0d2bbdd89b4191927985647c637fbdaac68795f5))
(pk 7 15 0x16d781618e80c1202cc398e8ccf0e5a3fbc3ae6f112dcaaae8c20d178cea6e37c7d9b8a99c6c375556f763a1b73999dccdf4f991b78caed3278ea914ccca6551d2b119be1a5f234b578028d9db71582e465558c1ce5522e4fe5))))
(br 94
(pk 6 13 0x2f6c912162a86b277be8dc86371559333ae7b525caea33d40c0f3a0f2719fb206a4772e4789a31e475b980ece32f86fc68a51d19da55b8e83ce33ef5b1e9)
(br 218
(pk 6 14 0x3fd8cf6467e5d9b0dccd6446b6b36311237b29a1e52664f2f6a22374c63987ce9282c3a97f89912f9fb4a5b010badc6cf801461759332b2c9c65b6fcf8e98583d440fb1e9)
(br 206
(br 171
(pk 6 10 0x3b59450d4fceab2bb090c2bb77fe8912df1b97602fe955e62199a261360dc5667f4bd1bb580afc451accb)
(br 173
(pk 6 12 0x1f4ce2696b222047239f79789e4d5522673f009133b08172c4c1c5564707e941d2799984043911899fbc5d2fc701c2e398588d8cc46f0f)
(br 175
(pk 3 5 0x1f93cc25e2b)
(br 179
(pk 6 18 0x6656ee02aae7991923ddfd448fac4bc8c57ea87a485cd6b5da497c30eb158def3f00a28ad0dce431fa34f01e2c8830b943660b96cab18e8af18686f4b89985c875ad89b)
(pk 7 19 0x1f52efcd6c385b91aa25f952d7a674509e8c2c899d84350e52bd03985ce8c899d14221a27952cc2538eea248739220492751aa21d4f392b0acee358e1fb1cc565c9bf0c41e0b763927bfb7c886ef65c3)))))
(br 208
(pk 6 12 0x1ffd5ce62d4bb0d361b732a8244787a3fa423639ad2f858f97e26e40ed2328a8172fb7e1c054ec8d364a645a4fd7e22a6750146693ae325)
(br 97
(pk 6 13 0x66d237349d4addca42b31eee4baf8d61cf506e915a1adc6cfa5879b4a47c515440e9645949ef381d6e96bc7d7721f9e1c881)
(pk 7 15 0x62d21c12694b3e82ad6616945430e1f89e1cf96cbf251c0e4ff5479eaca013bd899cac5ad8542bd150a11362fe8a1f2809288a1e47b26397b7cc444d2f76f9f87781caa86660b91450497db8e30fb1f2912a16b4338d89f71d143afb134b751bfa4bcc4ef01a91b99b09b)))))))))))))
(br 92
(br 96
(pk 6 13 0x7798e5931e6f382db44912da22072334de2da5c89ad6792908148b5442cf961a1bdf9badce2749)
(br 98
(br 100
(pk 6 20 0xda20db5d23b5d350472fdc63e997f6ae0a712fdb40f4842a677bfc13f888e5f25e7e8c719985979b1c7cc8aea8ae17a8f111d53bc465cd)
(br 91
(pk 5 11 0xe20b6ccebf44b9c2e7c51838060b50d572fc8ed86cd35)
(br 102
(pk 4 8 0xe517222291f54d46b12fd)
(br 179
(pk 6 15 0x65a447aa28dccc554e09eba5ab6dce8ce7153856b759ea8ab5c13d74916a8d743d4e4518d70efec40e991f7f2257e9b18ad67a8da3961b81cfa16f54a39325406dcd)
(pk 7 14 0x3eb89f2ff2e7d19b7e367304e2672473982c7d508cd8941cd8ee44a99b6fe1c231f1ac577ffae208517b6bd4c857963eff2e4b17e976c271b6be3a20ae3e36fe4dc702cc4fc23aa6f5c544b6c9ace2297416b9ac445411dae368edc722b913d778c54358586b0b99235f85)))))
(br 176
(pk 5 11 0x194d4576917cd7e64cef0d1f993e27c84a3b2935bcf227797a3)
(br 100
(pk 5 7 0x6b9de1a133ec8eb6bf247154615d648daed45face5)
(br 95
(br 162
(pk 7 19 0xcb5d644b9ec90c6ae1ecb81fc80cd1d72ed4bf0d411e4773862d22739410b43144d5b9cd75cfb571ac6672930d34d9de1a06a97fa4c64ae73842d759309db499051be20f35ccd86a8efc0f33433670d59ac8e36f5956eb05e2415584e77929a3cd1f2a7fa4f47dce7d8ef1f81bde0a6a0518169b48c4607ace10d9c2b30cef2c92db)
(pk 5 12 0x176f965971dfaad049b89486aeebd282525f6ca79299a4cef465085db))
(br 210
(pk 7 15 0x11bde2b15c345b962daa4f1184eca18b1daa8db09aabde9259c5b236e671e8c10da65df8d61ab226d50dcb2efe09b90511d65aba5b2873952daa99452e9f0ce8d656c6c83b1311ca54334d26e50f499fdb48c368baca6db0e077f3bc57410ab6726359fcef23f5a81d565f34b36dc4a43aa9adfd19e247993cbe696d15ba325)
(br 162
(br 115
(pk 7 16 0xb3365197477f2e64a39aaca13d721689a86ca658831ca68da2e11c4a1b653bc4a992a1c83e11d2e160dd6ca6d32659bce653304701b284c6f2f1fd1286c4a7c5e878fa09571460f9b4d32a6a080d63694d6537f4bf328fb4625f505)
(pk 7 20 0x3bc4bc8e77b37207a2fae6a9aae594d4d722e6d326a5f931381ad36bbfbefd55d969c84ef32fc3575d9abb9294b56bd44e966cd62e251985a13a0a2f64ef3592e03dce4c318b9de6dfcfe166277bccbf09b5e64238b2aaea71549252cbc27d82d1424bf2021ecd1ae4d652db477b2a6816c8e97128879b3ab358d34da8b8321ea74d713bc0a3))
(br 97
(pk 7 13 0x1ae75019bc696d216a4736173aae91c9bd6d82bc509e51b4cc883f15a60831560dea4a97f42e633363f137adb00e2b499b2fdd50251cdfeb9d0d1279ac5ba197ea8757c85f296c83f52c195)
(pk 7 14 0x1121a3edb6b91367d592476bbacda24341bb67985ccae6d331b5bfa0dfd5b592a5935eacc836b2b61b595b2d9f8486d64365b8a0de57b4c675e9f2f8208db36fd6b898ae7d893e96df699f16d10d596b89bac57449bafc3599c4457fa3bc6d5635bcb5)))))))))
(br 96
(br 100
(pk 0 0 0x0)
(br 182
(pk 7 11 0x374da993e933c5436ddc2f8d770bfd7ae4d20ef277d21e8caaae77bcf7a7953e9cb98dd7ba8c994d388d63ece1338ce4b063ec8cd284c7a09afc491dba1e66d835b42ad15d752d939938848cbc83b8d57ee6f)
(br 94
(pk 3 3 0x1bf110ae68d)
(br 176
(pk 4 7 0xac7dc4e5f24d0d5549a426f4b)
(br 98
(pk 7 17 0x1041ed9dcef6a10d4be5dae20e96059d4f1a9b9ccf55fb88755df9bd5425e160fb160e79bd5f48b8f38ce1e67b619e2cccbc1edafc678ce11d4246d878fbb86683adba5f8753b705dc537ca90716e1a08496c34560ee743f8cd25df99edf20e43323b9c6d6893bcb6890d71679deed2501fb99cef769b794cbcd05e8967cdee77b505e0fc6d9debf6d)
(br 162
(br 95
(pk 6 12 0x1ae1a9277b8a589aeb4b59e75aed9f52cfb2d84ef84975b73d9ee3e49773d901eeed5086b52d8b3ddda76c66686b69c435f4e2b6dabf)
(br 115
(pk 6 12 0x1642dc43d4fbebbbacf18fd19ef384157e4332b845668aae14af53f4d336bbda970f0fbd5f5aeca4630f1e7)
(br 142
(pk 4 8 0xb2aaf743d2431eed73edceab)
(br 91
(pk 5 12 0x44bb81aab6ba377dd7c2924a32b8e8e9334e2ee93f4ef)
(pk 7 17 0xa10f9f6cbdafaab73baced0d3917ed5cabfaf5278fb05635ced66badb7b27460a11a295cc7ba70f6bacef057e819cbaceff5046597af5a0a5acbda5fe71de4bae197b496bac4a0a8dae77c4814350cccabfa331586a0af9d4bd7c524893744af54b8d597113dae25461d42ca80a1cd118fb6b9bf55527ef7)))))
(pk 5 9 0x197b4be35c4ee89523e7b56c67fa8c45657d3388df5c5b524be3747)))))))
(br 196
(br 210
(pk 7 15 0x1d4472ece6524c654ba09329725f2235a3a392637026e3758ab8e7da3b950487994570bb9e8088bdaad04a97ff88785ca4bc29970f94fc27b3a11fad467f5973393625a2e729736398ee92a3c13784b8b9bc54beed65dd1ad227adda33f98d132e3ef384f7d9745f2737cd)
(br 98
(br 174
(pk 6 10 0x2ac2aad8e13ad615d80d2eeb0b4d765683c0f6b707423f5e2faecc2e7e3f215cdbceb76a245fce67ee7d6aeeeed4483679c51d5)
(br 181
(pk 4 11 0x1d7bb3df2feeb1b2f0509375ef3c82c1)
(br 111
(pk 7 13 0x25cfbef75b9aadd41061e182e4896e58a7825229c1e72447fa773f709c8bcb19a9bad0c8a5bb5c211eeb1998ea09ca3d54b8480d76724407910d2742d7e60f39ee772207d8ceb5367aa24772d2a7538219b9dd79)
(br 218
(pk 7 14 0x532217c9ebbb1f9cce007cec2160a7ccc1e45e9ce82212dda63a3e2b80f6ed5551cfc1f01be30791466b963ebfeaae90be0a4f3a3f1b8fe7c1f0406e23f0faeffa0be4a5ba73)
(pk 7 13 0x8a5adcd3dcd72a337738ce629cfb55ba7b4b3a692222fbaa773bb8beeac473f1a5c63aa615558dc9e6973d1d0307b7623c108c74fca713d4dae0f392201efe37a72798e17af7effdc0f9cce743702b1745b9b5e9c2ed54a71d29673fd5074beaabe5fd9a9a9e094e7309)))))
(br 182
(pk 7 19 0xedcb5da73a0f840fa73a96b241d93049a72b899d6b5ba15de122b9803b0aeb771be1b2dd23d67385703ef083c2bddb8dbb645b76fa97ce91d700f767bddd65f22777597c881d824bca62ad23a89d71ae3a12d3da1d17c790774e63dba4cfc22220763baedd3615dd6dd2497daedd75a9a5a2fb5dba0760922662d05ad77c995129c1edd11eb79)
(br 218
(pk 6 11 0x14dda4403dbabda63993f5c7435cd8e830197d84567c777a40ae75d67c8a9c10ae66a62d)
(br 190
(pk 6 14 0x25d5629af615daf565d626e315515b32f03c152fd3dd767a3989c470ccbe965ebb137181849dd24b6bd73d88fa4a4496115773d05d6338d763d697c0d845bd772a8a9d)
(br 166
(pk 7 13 0x234480ec4b23bb4f0830ac8abf727b2e5f25d93b730e92ee5b98349055cd6f7492f96db996dc839544bb27ee925f1997c1c470e8e64c1e57069584076e4b617513fbf15c1e7caad3d7066bd2f9cc1ee7a0db9de603b09f95dc154fadd241ee3eb)
(pk 7 14 0xbc064f263a7580b9a8acea6746efae1d5d7da9e23157449ad7580f262225036ead6c75eebd30cc6d19a9ae39ac89806b7af11fe4bca8e836b23add111dbed730199c565e527e222ae6b44fe9be5)))))))
(br 94
(br 210
(br 74
(pk 7 15 0x82d32e5f45ca7649735a7c3a82ab5b117b5851cb5aad29cf64f8204776b5591e92b06b0d68f6b0a386fd5646f3a482e24f559b82cbd7a7ba60477350474f6f85b9d47bb11951e09f0f30d9a832e4ca8e6b4be972ce9f914cc455bf2f1d17c8bcff)
(br 98
(pk 7 16 0x3fea9197f97dd422ad4bcf3b9c2143ad2d413adbf7f38f552e2f7a9d658cc3e2ad56ffe41feb45ce633cfa2e1f0a75187b5f602bb163e2dbeb36faf698741982dbeb776ffc61dc736ea88a7d4f06647f77fa0ad4df7d2661e708e25f5b233cd43d633c5c8eacd)
(pk 7 18 0x8897f54217320d6a92b26944d0565dcf69241498abd0b2f17af6dcc2c7b14b05ad325c9eee1a5e166e2c93d99785950a9d4be373a2ad759ad2fd38350f5b9aa7adb19da3a5dbf5bef18e52436efc5927c64d6b9ca9f)))
(br 98
(br 174
(pk 7 11 0x18e5f2f0d57c153434c82fb952df711c246848639668f543cd77ecceebcee8ca50fe4612f63a1e993844a4c9aa997a08be5d48b75e863da193df5188dc4dc993da2e7706cd4faa0be85f4b6df2fe30f29b85dc709deefce2989f909)
(br 97
(pk 7 16 0x74cd14a59d4e0fe993ca6a7e23fa47997a0bd47e3a33a9cf81574f59ee27e3a679f27f729d5522691f87ecef23afe29ce83fa29f893d7aa98a783dc53eb9737f36ffa3aa98a7d7fa0e6754d20acf292f963cbf9aa7782c54b15331e4a5fd4e334c8326454cf57ec3ce11c6acea4f385dcefe7)
(br 181
(pk 3 5 0xfed2e71d7d)
(pk 7 14 0x13a582ed94d51da52e84530b43edb3d2f888a5a08a7dd6d14f3d2697f4b3e895478c9aa29f54734b3a8b3554e39a59f05af5823f9f27ac60f8ad8e4fd50fc103e71d6f577f78c2cfd56967385e4e8bf1d0e8723ffe7f792f8b1763f7cbce9e91f0d716b4a3edf0eb7fbff4aa17bf77b63a73eb97dbfc479fdd51bf7594c2548457915535e9f53c199))))
(br 182
(br 97
(pk 6 13 0x133d6d97c33a0a2d32f153f22435e606d31533a12782d69fa19dcb73693a2f9ddeb6d0f16eacabe9f)
(pk 7 16 0xf780ec98cf64c023aabb9a729c7c39a7aae0764c6796b4ee1aa11d7dd6cf93ec892995385d33a8e81a7eb23a6e55b897d6cf87d56bccc5b2226d6dad7e1f2f899ce4f0d1acbf640d6b628eb586f77397d7e89d737ca6f527f70e97e77eae92444f497ab9f5cbe1acaaa4efc49dfe8b41675edb89149e70d09818691faf3))
(br 97
(pk 7 17 0x1c215be57d819d59aee0866bb09e94b29fa9e068fc9e3389fd3ebbaed2c1e93b81c529a621f04d5425f7eaae3080b345a6524f798b6eb7b2a01aac9eb7391f667d252461978e5630d5b8be0c27f45be9451e511eec3d6d97df5e4184e64a45609f0ee5f5bf7985cf0498c6e26967402063bb97586b47990e5332ee3a7)
(br 181
(pk 5 12 0x348e8d7249e799dfd43581d2fe5f07635a33dcef890d7ce5f7d)
(br 83
(pk 6 12 0xb252974ca667bb1dc0f55aed6b73dd204338082ef7e92907e6dfa4a458e8369e6453d2824f09fa52ed644dc2c69961313a87aac6e4aa07bde39495ac096526ef49f)
(pk 7 15 0x1d8dc2fa4fd2dd279c4dbeee158ffa80c28e8adf29c2e5f88e4b4c8aeab85faa9e531e9224c2e71305d794c6aae6963041de4fd2868b4c6f84e3ab7dc1effb86c12faf4fadec9f5aee229c8969972ad7c270dfaeb6bb8ccac956976c92414339471774ccac82c7566d7cef3)))))))
(br 176
(br 98
(pk 7 14 0x284a3b5e99ddc2d5521e61059c9d29a1e1661360ec1227e2f0b9baa26b7c9a8cbf547b5322138d2b0e48ea8e5d6bd6799c44e519b4682c3532dbc4a7c392e9a81f7e1bd7354f07e4691df8a84891b94dd5413ac89dced1ad19aa2b7088db62e34232fdf0df9214b)
(pk 6 14 0x732d97b2cd4fc79e3fac769ee6858fa8cd46b24ac5eed75910f4ef55b89b5deec7c686b5c91f9))
(br 98
(br 188
(br 210
(pk 7 14 0x1fbf392e6821a269146bd0b071d0d970da31faa6aa1ea733a29a521a0f96853aa3badc379e58ccef477e30ced8ee3cb13c0e1d3c794a5b83f2d054d821bd61aa09dd6e52361bff96f5a47053d6736df214a627b89d51a20701227b9b2f9380ea7828fb953970fa9b5705c702b68dbaa3d8cffa98f82c14ddf)
(br 100
(pk 6 12 0xe874e5f2120b05158152ccf059703eb07a3b23e92581cd00f6ae5f37698a8cd7e3bfd3608f20903678366d713bc24596e66873754d553435e859f)
(br 97
(br 78
(pk 5 12 0x4b401db678ef59c92d3dbe100d9ef87af55b791)
(br 226
(pk 6 13 0x13404dd4d0322534c0d907796bac35ce02aa9d59bd8f60dfae9d2cfe9e63c6686834c66232dbfad2e697f5473a79aad34cb19ee9cd22fbb7cdf9)
(pk 7 16 0x745b2de5ad70deb0f2c91cbe6d0cf14ccbe3af20eebd525a6e9ba5be21077bbf4f19c2375c7af9cfa9e1aa58c171f83dbbd691c3a29f53a9c12097c6def92907799a55463d04156e2b2fbc955417c86cb806bedf21c3414ee8201cdd5733bb93c18d60a1a0f32d1adf21adff59c886021e6e9)))
(br 91
(pk 6 11 0xe63292dbbbc245c4a1069e6b1d911697308bcf5d2e5b73b5cce2907977f5f80d6ee21747dc9d)
(br 79
(pk 7 14 0x53b1d191dd4e2d058f6c234235a3223eaf30d0e9ded411933bcf3df991b6ef34023bbdb161a7782b7b1fd34649ebf2321b120473390f5f7f6c56a10de7045efb7fc41b6520f195086a5816a17bc343aefd3d5e9b)
(br 85
(pk 6 13 0x16f7f53a33dc25a5bd4ff4ce2322b2f9dea1eb7fe708bfbd403436d12f30d1a505fceb50fb6ddfe40e1a0668ffaa8213e4722cc0b2783cefd20109c0d0f2e5f9abf)
(br 218
(pk 6 17 0x9dff4ebbb825ba7244f6293397e696c0e53df541af9691fbdcbe340e431d353309c706708f6ceb6ba686f706047049f606aaaa69a53d616bfc1)
(br 226
(pk 7 15 0x1d6943c785ba46aa9a2c673a537e4973cc3523a6dd9499e14847064429a9fe32393a5808fca398f6783b65b1b7729139dd4e7b9a3ec1d8ca59480f4d294bb64d13e386ea89ea7294d1374a28e82ddc1)
(br 162
(pk 7 15 0x5b03555dc37496e08c7ff1a4c50cb585a8419987d99a845267c5aeebdb0d0c780b8a9df094cb9edae0fcb690307c1ef58241690b03d7b7dc297bcef33b6021aa1cfeb1d72c04fef4bd70e32fd23cb92e77bad23eb907697de0882fe3c7dc68973da860a5e7ee80c667b348633dd8d07bcd)
(pk 6 12 0x2db5cc796dbfebd2dd2288bdd6c2d29759f3327c1226b873dc7bd422b0666338e63b1c9fe90885a3a952ed83e6d4fdf94738f07aac703b))))))))))
(br 174
(br 100
(pk 7 12 0xda39971c9b59e45d4ad21d2f064ad58e5c1e05b4b2e36978fae3c3d97078032e30808e859783d2f19085e07424bfa4f3e93de7e414ded1a5df616e12ed06cf23423db750f714b3f0120c8a9b1d2fe9ceb716f9d5)
(br 91
(pk 7 14 0x1da4b4f49e0d2d832342d5c77c481a97dd6f5d389c56debdcd5447776917b2921ebbb188ad9ba0bab53d19c5e71d515ee44341acb49e8edc76f75b1e7ea4f44a841c5cb73885adcced5d4355c12e1f6e85abbd519040dab84767bed284cf47f2073574f65a16bf97)
(br 97
(br 86
(pk 6 9 0x13c22be6cef4b1aca6259baaeab2f8af3c778e90f464d9153fd196be9b7a94ca52f3c52960e3376f3ed58ac1db)
(br 80
(pk 7 15 0x5e364f2de787e364f0092f186df727cf16efb012f060f027c9dece7384b6fa0f964b36f39538d52ddcbcce209c8791d2b54e0f3d8d0ab07809edda1caca713dce87cb0bd4ed304f634770fa5e2106847ee2dbd2c20b4a6a1a3ede1078cdec3fc81ce5f2b7030be0eea9)
(br 192
(pk 4 8 0xa1771f93c6b2f9dcee0c4a3586b6feb)
(pk 7 16 0x52976dab86bb727039ecbca496b6f38bb4d2884f57e3f7a9c26944a10dbb7ab46957388cddd0c8ea8ebd8cddd0c563a45c8a11b0a38d6de2840aac6b17dbb7155d56670d4f46b363b0a38d7f45650929c2ed770a455e09ecceefea0e2e3392c1d4238dcc66ed8d65f01d0f1fdb713397c6b221b1705e1c36089faadbc33c9cbe86370d7beb))))
(br 79
(pk 7 14 0xb599c964a0c1633b63bf5cf2dd1b62d97dbe52e86020f0ed517e971b1a0d047520d5962d1f63d1ad5776af078d77e971f68907160fbd75dac9f63b8cf70bc1ed85d97c5d2e3edab81b170a4f1cbdb8bee4f21)
(br 210
(pk 7 13 0x354979e823392978043db0b7b9ccea71b98dc96848e83ea8bc4a690fcc60d37ea733add760adf602a6a7c712adb1d3975af1ef7056594aad3b8bdb98ab7e0adc42b7107b096d49c40f386b87a9e5c2237d5357b)
(br 73
(pk 6 15 0x1aaf9ee45a401f2ca46e5bdced505c654e31c0f96a750b551338f5b65f6e1243357bced7d9764e165e1f81e5304394d2ddc97faedcf)
(pk 7 14 0x50955fb59e03178091718b9999ca419e852c1c114a0b49c4bd4e526709b7b63af8a32cb52d2ea725b5d53b54a707975b026ea9deae27b638fd781e35572df2eb6792ff917b5698a6a5aa2f14cb8bfac259c8b97ed5dd602386877ccb82cce1aed5e0697e5aa62f16678cf3f7)))))))
(br 181
(br 105
(pk 6 10 0x1492da7de4402aae3d65c09daee329a66cfedd22695148d54057fdcd2217fdf08ff53112b10c1d14f1fca1e27a9911f8e99ca80a3)
(br 111
(pk 6 11 0x78d9e37fb8aa7c8869974beedf1f861f2f6f8fc5515fedd6b39471b86addddbe452c520e473c1e31bb9d0ff7adcfa3)
(pk 7 15 0x1a3edfc7411d9e531f690d01bbf3f343009d67bb4feb9a797a3f011ac45535fc12086e90767bb7d7b87563be54ced4bb3e32533fde241d279dbeacfee12e709e3ee673be25beda19e84a1278f91ed4b299be97708dfb80e97dc34be4437013f8f1ad0f33faa3258662cebdc16b722540ea4768b6381e7)))
(br 111
(br 100
(pk 7 14 0x370f475a43ad2bb2196790585a03c2d6ebc45459382d785d152fb7210474fc65e66f2c705ac687aaa72393f3c831dd522be9aa2169a7f27bc0e08bbf228e9feabe40b4569ee8b909f)
(br 79
(pk 6 14 0xa4e76bad646d82cb9f70d2d72c070d5e8f1f750addce0d50dad77ed5d3d00fae277f7abbcb904cdda3a1984e8a11c386bba5a3)
(br 97
(br 189
(pk 6 15 0xbad2f50e13adc034bbfa08766751b867d52871bb08a867876637150b81c6ed2fe7e3992a52f451b9f)
(br 163
(pk 5 11 0x1a05df283ef071dd52b0be8abe7de30ba8722b7)
(br 166
(pk 6 10 0x30d539aeee3aed8b9dd730bbeeb1be41f2e0736f776ba2e7722d745e9c5deb078c1e8a37825b771d25c34dbc1d84ab0f89c191e7)
(pk 7 15 0xf65e04e1e0adc7bd7819cadc36c658cc27721da94c27c3743a678d4e435b9556b868360be1a7eb14e087c12a675431bf714ea705f275061ab7e72264e184f18e94c21a72e8fe2e29a18dd4eb75e728e0caabe7e9f4753d2de7f7038e3aabac3e37a7829601e2f040edb825ef9ee43061a44a7b7e7d5))))
(br 67
(pk 7 18 0x20b8badf9a9c35fc1c29c7ce875338e5c0eebf93ac3c21c8cba2e9e8eb1e30b53d1f5e4be7209852c1c558e3e60b1cfa5dce3c644fa169e613b9c3e5cdfdf7d52c194c2d4e138dd2f9e39f548c31052cdc550eded955c06b78b915381facb707038dd154c12a775c11399eb8833e3dbdf93d01bf919719fd65cd171d0303be4457d0ee3232e1bdc1399a5ebe9)
(br 182
(br 189
(pk 4 9 0x2f67d094a58450b53fc6bbd75a948db)
(pk 7 16 0x2594d0d4e88382b197f21ad7ca382d01a0f591a71e37a853a986c652e2ff409cfeb58f1db5a96aa6ba82fa44369d3d10cbf23216ad67edb57e703d07c9c0d2f3fb8b7aaa854e620dcbd8e076c0e079efa1bdc0491aaa9c4e7c9c6a7d23e30e1f53115a439e5c75553c14b2d65e374177431e61e85b4dab9dfce5300ed8ee321e86bfb570baab9fbb3d7))
(br 166
(pk 6 13 0x3eaf59eb60d061d0eff7c9d6fee30d97ee2aa3f43c271743825fceff25383ae29add8d2df277c322b3)
(br 144
(pk 4 7 0x123c6cf73f709c663721)
(pk 7 14 0x2aa66134c218f9486172ebb6c75c1d393f2d86317baec7765b617c88c94cbe7f71c985ce1a2ee59c896c5875d6a517c3f740ad4bf943cc2cc39d6a645148dd1454fbef73300d9ee2069f5080ca89f5c2a8a0d06cf7391416f15a0f29739fee1c07bbaaa12a78209c7cab866675a1e7f3aa75382f225d05173d52ecf6ae78c1f61151de753f721))))))))
(br 97
(br 195
(br 91
(pk 6 14 0x2c6413929062b0e371514e1e18e7481dde3ccb986ff25a219f5dbe1bb4c5d4e45ba53839795d5)
(pk 7 15 0xaf56eb4bac2b4f223ada43addf22a2b433e0ca3a0d32dbe9fce304e93d837ee0a4457aa03bc827e47af70d1e4960d387222123baad217a9e0837397955e93ece69050494cb0f98f5f6a722e03bec3a59a41ff9ec04825b76876fbf99d78246e2b0f1a7b4777f2f9de3ec561fd50dbe76bf95ab7b92da7d6999e3a9ee1))
(br 110
(pk 6 14 0x1d538171d3aa1e708701a1eb701d582817d40a34a6ea70c5cd53c8ac0a2a3a7dc81a0dd710b7e09c9e413ba34877c9b78dfa1ea73842e36f48ed2749472cf0d7a4cd1)
(br 105
(pk 7 14 0x3b956feee342abb820d799733bb746b0714c6eabd3c763bcce0a39de7cd31b8d798a85cbb3a808accea73a777f2e60b9e11d53eae775329aaf5474a7020753538e95cf19b4a5805561c53bbe5ab6d73985667539d251d482756e93cf199d0f5389482d27c7b6ea08ace830d67b338f86f0f349a4f19a61ea76bfc808ad1)
(br 101
(pk 6 14 0xef66a7031addcceb6073e5b7c9d52e18a7d527a0999ef6e8ae98385c3735f89c5ddab9f0309fdc0dd4e9c56dabadddce50f2d9f2789e2b413a3994c9e0f4887ea8ea051)
(br 160
(pk 6 17 0xa75d3b74bb0df8a8567b081b4a29cbed273aaff6e035b95a58daa733fab89f00a9c9734a099fd5c59e7cfeea97dcead7aa5bf9a7bb8ef9c24f)
(pk 7 16 0x6929c3b7a0a18f34f6d8357d42ddbecea358727905a48ad28697df7c17db0db0d29c080f58eec38dc54d2aed4a1b7cb61aef140ac145b6fe1a410d6ff7213e06d321e12dd391f2787cb70c5788cc9e33b63586cb16cdbc4a61e227fa9a530d337cfe9348a99c10729c1c055615b63ec38fadba449e8c2f30da79e17))))))
(br 160
(br 190
(pk 6 13 0x33a82e5e3ffa9d6bba25f4f93c2a06fed23c65e01978a871e37f3e4f2de709dcbedd4b7154f691dd84b60c56f7be9fe70c22ae06a5fc426d671aa169f12b7e3d2e7ba7)
(br 210
(pk 7 16 0x29dbfe24f33b09a4beec0f8f69615d8a4c576785b454f81f96d561385778e4b751be7b696134b27a738428ac0a8e64f33639c32da7b94ee7e2ddb7193872512c7da65cda71775f87de79e67fd)
(br 100
(pk 5 8 0xeb14a752ecc3aa48eb1ff389c86bdac2d73fcf9dd9e9edd)
(br 91
(pk 7 17 0x27bd866d2dd67b5d84567080e9c2f8b8cda5aec275538948cb87ba246e68c9d7bf38707e2572a44bf75bb9ffbb4093bb5f9cdbce133bb5fc696fdce0696673dadcb6ed5b91950b8f39c2010396677317d5)
(br 182
(pk 7 16 0x2dc58f8ebb19eccc2ddb9b0b1dc88bd8fade4136c2f07b6ed138f72c63e5bfc2c67bdcc2f1808b27b845baf3cceeb7c72852cfbfdda0f9c2f7d3d7fb975b38bec0fe23f035084e797f07a7)
(br 152
(pk 3 4 0xe21f611fb9)
(br 218
(pk 5 11 0x70a9c5d8ada4fa18560e2e5080929fc03dd999e06dd013df587)
(br 85
(pk 6 11 0xcda462b18ba1c5a9dfc6aeb796070b018925fa9d402970474fee17efe7b6399fb84ea10383fa69ed)
(pk 7 18 0x2d76770309d2ce32d9f1fac7fc7393c158e13a5b1508f18e3cec201f77528471e7613bbac5c4658c8e3f1dd424f09d9e0a04b65ee2c231c70b7b3c613a8731739d2fd7aeb4f7b189e39b1f754ee30e2ec727fee13b7e1c9e037f00f5d2c4f0b01ee1387e733a9dec012f5b998b639a416897f0470ea7467bbb49ee1)))))))))
(pk 7 16 0x17f77bd154e798209c34ac8812c45b779629a5fc98f41d573d38bc8bd71ebffa40d7fd20a8a521874829fc594a2dfc797b89b81a6aaede74bfb686e776affc7be982b5776a857a2ef845b696eee4f937fd61c890cff7c16397aded9fcc41ab731aaa9fb8b1aec34be13a280b543851a7f94af4bd9cfe0abd45df015ea970ef9311bbfb69f)))))))
(br 100
(br 190
(pk 7 15 0x8c3272149712f856920feb662331035ad142de8c979a97e660f490240cade8c6abf7698d40643d1c53e3bccd327254a77a1c7a4d31f1acbbf0d1f3475b15869f8d6dfe93e98bb8d4c22a88ec710ee9d)
(br 177
(pk 7 14 0x16e5088532c2dd264dc371ae76675402e8d674c3cc4f92c81851dba91df2f2992647754a6168add21de31f2b1bb74af46958576c7108ad636e9d0ea657e7bd63cb77e118d6afd7ae42d758bbca2deb1a652c9931d503b0b7ac6dd88e7e1d2cdb9895)
(br 160
(pk 4 7 0x6bcbfcc991f8737e65f97dcc8edd)
(br 83
(pk 7 14 0x3e977eee91c58bbf2cb2b8feb02e16ab768de3d2163f5ef5b75a9f4ce2de96926549eb6e958c216be98d5dd0fc593d2cdc27bdc3435164feb6650b9d25f4cd1528cefa4c99da4fd6ba635b1)
(br 159
(pk 3 6 0x7e8a13ad7d6dd)
(br 171
(pk 7 13 0x775b5ac2d7a86266c758c12d396852c96d54c92dbf32eeeb888e797af5b750d14197665694f0ba668acb422f15e3eb7a93d4f7d0b82145f79edbb326556ad3d578176a95a190f49f8993cb9d23e9452f064c81954638413976f1bb5185a2ec05bc62ad74f069deee7e6973b2c9eb6eb5)
(pk 7 15 0x12c66f53de96eb5debb77b92e24be1bbbc1fc3c6b32bb984d777b76621fa4ddba863a8dd0d2db47b691acd332399a52cfc18aa334b1d0c557ee6d1b8ab5cbeed449de86693db2c9eb6eb5)))))))
(br 210
(br 110
(br 181
(pk 7 14 0x1c6adc14d3962413b9f3c508d3fa4cbfd2601d7e5cd198967bd40ec9d0428f9078973b3deae1690d6fea6cf27be91625f3ee7caecbc7c6e015d97cd07c4fa40526ca56da25d103931a85ea5f01e5f5cd3c1283dd80be50f4525d133cafe8f80a440f38e5cb9a98feea3)
(br 174
(pk 6 12 0x1952e693db5594efc16f217cbc1208f6cf2b035ea127282bd9425dc679b19f30bc9db8d32fa38ac92cab76d41bb25)
(pk 7 17 0x32bd5ce1a0d130e7d678692d691f07759ec94261aead029e5f24a079c80f3edd820d5b828b98d79e73b6e8e5b64e6cdccc207b7435a3b78c6b221bac95009d55ce1fe1a179702e398fb57bb09fc9283082ecdf31995873744566370b8e65da2b7359054b88ff079e6092e0d5a399311ca0e7925d25358c396e97cb973820ed26cdd09825a43eaa3)))
(br 102
(br 142
(pk 5 9 0xb292366b4efbefcd1c4db5d645c4ca6b5693dcbfd)
(br 91
(pk 5 11 0x2b22163e3499cd55bf916767928e2266b79c4aab490e09da3bffd)
(br 109
(pk 4 7 0x1647ccefa465e8d7fc463587)
(br 181
(pk 6 12 0xf9230e74d26037df877f07c56b2048085cd6e935ba4a4c45171280a3fa01692d4a708ac382c911af9f4cea17aa2eef)
(pk 7 17 0x2854dfccef545cdd2faaaffc47c6c8b80b55f23719f48afe8cd9eeb19d646799c12f6970f51253341c372ec04afe9f3a49498261dfc9768ed51b9aba457f450b33397b4c92f9ac3ace43b48dd7a4dfcce70b114c6dbaaa9646cf86c7d554c63397ce68c336eb9cd5faeb4b872f5e99d4c98247974627a3bad7b3209439e66c1)))))
(br 192
(pk 6 12 0x12eab679ad2a37690f532e477690e2f41f2769cbd664e4b40af2725b6415b8cf27b5b85d199475b8dbf6a24bbbdc125)
(br 74
(br 166
(pk 4 7 0xab2d85cbb4bcd18b9719e4ee3d)
(pk 7 14 0x9707df477f97ada9a3053938636fc3ae6247c272625eb793b68f6278aa99994b4797cf16477ead8175580e79e497759d423ebcf16c77adf5b5983add7b55950e015b948bccf449b8ccadec3d0b692eff4bd49777d6d142b7aae1a958e94c48cd7f9f938463eccf98f470f65e687437332e72a8a62adfbd8bccd4c3ba3a6bcc1))
(br 122
(pk 6 13 0x366ae55a4c68d120dc1fb98836fdfb34c83c93bb2e235ac7dac9b4cebd4486b33f72f7572c8749eb)
(pk 7 17 0x7391b4739d121ea6912165d24508efccdece3da3b29cb4932b18efc6d23963b9a25d568c977c2057bf2d653e188ecbaacaa69dc09ddef1e92e1eaaf472c66218fd1f2a0d0f5e78cacb4e65ccb54e9958d23963b9bf465a739392563779a1e8f655a6b43d4b9cae71716bca235ac287185653e7583fd68b8539327cb2e651b73ae64bfdb6490666debcf44a5855b39dd))))))
(br 162
(br 188
(br 102
(pk 7 16 0xa3e922f98c10efd2effae8932e0207dc3346b5a19b40413d5c2dc5255655c136b2d19bbfe97c03de684c1b6a2b1e3cd58fbc8678f4d1558e0c60936830f9a83e6c4d37de2acdbb89a683498204dc79ee5c2d04e5cefcf39fba1b3bcdaa1eb)
(br 204
(pk 7 20 0x2481a09eab2d1cdb9c06f7a336cd548e6d4b8827996f55a32966a5b46058343dc56f9d125b5f804c45f91e7aad6fdefe73804d4fb8a5bde35897cf55c4bf94bd65b7f08ec31cf5b7feb36fa0b4349013dcd0625bc182e393)
(br 44
(pk 5 10 0x68cb9dea6d0fb7abb9b5bf0aaec9d9ed7419b715f0535647)
(br 174
(pk 4 8 0x3efdef0cdef77cf1ed631ecae5c0916a093)
(br 84
(pk 7 13 0x3573643cea4f2db30f84e866bb3368dea131d13cf9858ad9856c41f07b5d3327c1e719e35ad85937ab68b65f663ec5b260cf599fe0ebf3862e75b279fef07f885a4b97338f1ad9e0efdaa0fe2d5d18525c159e137f1f66d3bdc75c2d891f0b8f0f4e73585a058fcb9e404793ad76a92e1e8ffc26ff3ce70b36bd7ff7)
(pk 6 13 0x338415ae877e12d91d8e655a1b384f3d7169e4efaa4dfc65a06e4762d68f9e05464cbf6b7a8d72e64cbe12e4c2d7ff7a481fd4189))))))
(br 102
(br 95
(pk 7 17 0xd97c4d3085661dd2fc059839036ad9befd23b6ba4c633254d73c113194a6f59304bf5ce739f3a8eabec7dce54fa3cc4a034275284f6ab12c54acdd68c18b9ce70b3a847fa3e6bb6b7593025a1739d6fbf1f4617e0a664c8c0b51d42d243579acf39de352634971739de04ab39c09debf6d)
(br 142
(pk 5 12 0x350a3aac99de6900aace3bb3dafc22e6d2a024dc5dccda519355764598ba325f9b)
(br 97
(br 105
(pk 6 15 0x566a03453527ef268820eadfcda2b353f710db567c77bf89772254d355df1dba84c7784e6b978c57427f36f006dbfe65e1e01b3350daf6ee6a4d0f539504e2b35773a8f81)
(pk 7 13 0x38d78c276aef527a25d7b4bfb2d349b5fc4af33f509c46dfd43ae2082d78dfcf90f33308ac0e60f4d067187d846a7cc0ca9afab077486d2dd4d1599815a8119829c414ce1ea13f805427b8b9f8f8879fb55f))
(br 91
(pk 6 12 0x1645734928602e76a73aad247d7e1420c4ceb6525c5fddc3eb2ab4d5f8bbf5faca85afd)
(br 181
(pk 7 13 0x2690c14fd67b84e45163e59464bf2336b0b403dc078085a848b897bac9ac57f4be768997bbb5d0552ef65f17d72c98ef663c1382813bac89b106b2fcf3497b7f770131d8acfddd0daca182d428b12508d9feb)
(br 83
(pk 5 11 0x9a2b6bb5d31592c9f1b0168ac0589ffa5f35721e2deab15fd2f9480b3)
(br 190
(pk 6 14 0x591b1a5340c5685ddea1172a253a89ddcd636f4d661686b2bfa59509c2a72635f08c8effb52e2777d7)
(pk 7 16 0x1ce693b9e76315accd219b0ceceb8cd7c6659eef53b843dcb377b3ae3fa2eab36b21b43c05fd99f2d5d2139ac57f4778b8fee33e33b9cc182777d5337204e7ed5330273f6a99a1fb56a4ee9ae71e1e9abaef6804adfbdb562e132fb338cef6977fa09a85aa0da5dfb4547bc2d77fa7ecb1))))))))
(br 86
(br 142
(pk 7 14 0x9e39f90dbfe93dece37581923baf5701a5daba2efbce25c7f3cb980ddc2393494a12fd5c50f5851f52e9b83b5da33f28cc73d8d8e62573eb8149e3648e175ed7df8fb7738f3dcefa3d9c66a920a06d65b05493be79171291eae6b02fad1702a4b52fc75469a7da16d)
(br 97
(br 70
(pk 6 11 0xbe9abf1f60ff6b5cef2feae1312b7535ffe93c0382a74d32fdf5269fbf8b8bed765d5d9e4c66c4474d41361d4145c7d93eb)
(br 120
(pk 6 14 0xe50f7f105798f7cbf9fbccd88ba476fdfb3cdbb685ea76c4912ed00cd4dbb62e7c412d80b98b837959f37e80665aae8b9beb)
(br 105
(pk 6 12 0x6704d450aac99f956fe8a6a7cff0f1febc6147393bc5dd4051c7dbf92dee4d0ff93ffa9fbfa7098ca91c9b96e9296c6d96cd)
(br 85
(pk 6 16 0x19e48e4c627dafe728906ef6ad8367808e0ce5e6fe9a6d9680fd512269c7897b5fcefd5c160b27)
(pk 7 15 0x3ab9ec9ed77f0d923a6bad5e304745c66333608e159f41a1276d969fcf54d1b7d0a24f34b465a978bbf8666d59eb2ddd12bbbde1969dfc5c4bab9ea8950a9c29b9b2d01b2d0591c74e3dfdb79ddef25a259b07b450b9fad0c79bac2aab59433f77361e670a5d356b07895eb61e09685d4159ad093cf8ea3e043ee775eae25a6b8dc1edcf)))))
(br 91
(pk 6 11 0xb6ed496b8164f3c286da4bbf6fa84d828bf6c49643a7987a4a5ae697e9720f6b476bfd)
(br 99
(pk 4 10 0x27a9717eb2254ded45d93bf367f7)
(br 93
(pk 5 12 0xee92e7d74ba477597ced07fc3e9f6376e32a1)
(br 89
(pk 6 12 0x50db356ae35434dbefc7dbb93164746b77264177d7165a39e63a4d19861b5924b2cf8f3e779a1e6aaeb2a1265f6bf47d1ad6c11dae4cbea1e7)
(pk 7 15 0x2c8943579bba5a395f96d6595247dbba5dda8b9657e3209a7dfd1ac1bf901d5ce175935b097fa364fbe7bf942ab0a46ce72aac4b593847414b811c539ce4f2e526a8334cf75bb43e7d70593f71db17678759effd7ab9332a2fae22e11d9eeb7f5fe7)))))))
(br 84
(br 97
(pk 7 17 0x2ac0497a1cf01828e8db3c756d5708e3ed19232ab0579db023829946d0f0ad04fdb5cc02b55b1d33412d796d571df92f171f7a39562cf4ea3e3a892d8fbbb3dc4084ed5c943a4f679ac36ab047fe1b6aeab3bc9e12836cc7dabe527d571f68b8bc6f8829ceda893d7b9dc4a9e8c9dce25369377cfd7)
(br 99
(pk 7 14 0x7f31c6a5413fa182cba2f7035083b9eed04877485334d63e59fdc2b4d06ff04f931e8afe77050264e67a1cba0956a054165038b9300556e7cf2f93d7fd731c2cd2065f02d5c0714070c1a8143268ce7b84061ec943d3580aab26a17f6502a8595aeb4b5ed6bb68b5818ae7cb)
(br 93
(pk 6 12 0x23b4d01029f65f09ce3a38162e1bd749b192da85fcdae26a509dee237cecf09e5cd046fff7d74b)
(pk 7 16 0x2ceac93c26ffda4d2df6e52f96c67a778d8a72874d9e9737e6ca0f5d2c13c2ce364f2e52b593464ea27809f27a97dc347018d89ef6d51e9d5ad9593933bdc5fcbfab875265f7105389aa77716213932f8102727b9eab96c07b8b1b16a38936d3e07a2564e0105aae6d27ab8022780d5736a69a84b425fc78df7276bcf))))
(br 174
(pk 7 15 0x75006d874bc2e285a4ebf474ad18b63a560bbbf39f54eee3b191eddc7a922fc3d3cd642c1eb4a85ce06827624894905fd5b696d028e89c9c3d07a68ef7ce865ac2d0ed8daeed2043558c3d2c609e63c9d2c4bf39e5b7c8d1c05ed95f268efb0419f2a168f245bbec0748b6b1df6025eca30bd85be7b8f9ac671b28ac034907c1dded)
(br 204
(br 201
(pk 6 15 0x232b7dcd4591ffd1d7f449b52c67ae9709437f7b8293650e706313d763d17065b030a050aacb12820eacb081589af7ed)
(br 93
(pk 6 13 0x35808aabc63fddce0ff71195cc4b04576c1b12b3cf202cb6c410a6aca8ddc92ca5dfaafd6b68ee63f5cb99b4b6feab14a368d420ccf1b41bb967295ed)
(pk 7 17 0x94e9aacb5776b9c67ae6032b0d4fb882a5b08d7122842cbf65597bd27b53d09a8406527d358790f540bb0f38fa3bfd71edaa3bf774b933bf3c2afd6adb9d9e4c3db59766a1c7beaad6dfd7368ecf26ca06a83823fd7f7b2f6904bc7e5597c5353e1f32a2f353e0b956b65ecd84fe336b0f461f30bb4ede7559de1c49b)))
(br 74
(br 244
(pk 7 20 0x7a80e0bdb2b485facb2aae24fa8cda8b956ea38df71d6c723d01a194b28dbf5ad26cf0a9963206e20fc9ee3eb4277d6f18272fff7e5f35a7efcd6d9104bef0a9c2492fdfb8cf2cbda5989118fabc6386d9ae80dede8b0525f7b7b83d4ad76be5945fba93d7)
(pk 7 13 0x348b3f4bf5575b016f1fcb1c86b2ea0f4a58e753a3de1ebd80949f23c61d75fa03771d5b46b987b0d5b4e52c73a930d64f4ef2fff7e6772ffa86d266677bf8f999adf73ecbb21e59471e926febf1bc67144bea470a6092daae02dbc9a3d7))
(br 214
(br 88
(pk 7 16 0x22444b2f1cba33dcef7e6e70c2879ed7350811f9c43c56b9fa9eae2a1c71ddcebed7350fc93d1f9b6d9f4cf6bafae73eb9ff7ef30db8437127144fe659654b9ceffcc6de3d1d7c668925a1e878cf31f61e877e3ece177cf449f47da26d64638edf4558ef62d97b07677e3efc5519399c7049bd64708d126d94746b5041b46dbd2d32a5c7a19a3e317)
(pk 7 14 0x46b603c9d59eb5d1ceb793b8c3d03fef27d9384f30f47b7f650f6243b84ecb5ed97270fcc3fc7da3078cd68b9e6cf53a240fc7e4efeee8d96d723853194b1fc04ec492e185f2972e70ad7dc15947d8d68c36ca55a373816dc5d73))
(br 54
(br 190
(pk 6 14 0x1540d6b467e9ab6c4be4e71f9e02eb8183c68789ebb2d3abe51879a37da1284e3c77e279e6ba8ca8627b443d19d75f0eff5f2b6b9887a30ad4911a26568d9c7f697f73)
(pk 7 14 0xf6f97732cb896b55192d79387a55a87b4bfae1d76be4bf3b5736b97e240f5ece3cf325c77e7081b3af63d7697f5cb9e792df2d23e7ead9dd94bab987b7c84f68ee3ec997cd30fd7354ac50848632f8097a587e7b3b427e5aa306af6d744613dbea13fb56cca6c35a27aeb5a4fd1e6edcf7ae8e0333465da5f32d39bf36979))
(br 190
(pk 5 11 0x39daa4bbbad930507e8d122f5b3ab9fb8af18f7e63dea2f3db9ecbaed18349ed38f)
(pk 7 17 0x62ab718c4969b7ae6591dfb1dce376c3d1c665a718635cfb41d2f43310668eca892a6b8e2920af503d74b43d095a67a8cb8eba4e8edcfb4769df9ad290fa3793b8c3d97261ceee8c4606e2926ad31e5f650f75db98c696f67d01a4e8e3a18c4903356996e8e16b95ba3ab3d1ab57f5d2ce617c3d337b79)))))))))))
(br 190
(br 218
(pk 7 14 0x19f68c77cf697c94b67d5f61a8c3bc53081be4d8ac078de659a22fbac8bb9f6d88dd8d9f42658c1fd7a57a7cc75e2275ce83f355ee5ab2444a0d8a52267ef1ecccbcb7af4bb6a1981f6470ad978ad7ad27e6a98c0723b6fc01a35b8a3bad9322d70deb993dbda571d3)
(br 177
(pk 7 13 0x5d3ad26907af40a572b7d7522dd175c970b41eb1916c830563b157a17263b1b5e8edd85d992ad3254897d098af39eaf9ee5eac8d0c27514d407762ad5aa505bd14541fa37aaf351b9a6dcbd2f8b75c344cdc47)
(pk 7 17 0xb66e86efb4606bbddf68dcec777366a9211c5308d5edce3dccfbc465696cc34be45764d576231f9a4dcd57613da88e1112b3692ffe85f462639d54b2a529e35ed86718ecb986a33cccd2cd438edf3dd9c26ed73b4db11aff59aa12e9294ed12833a30deb12c50612b48fd89ae2635fb899f3158965504ee8be7bc0c127e6abc3e849fded3)))
(br 182
(br 204
(pk 5 12 0x6e2a8c98f7297ae2f911686c2fb5d61a6be5)
(br 102
(pk 5 9 0x35ae4371b4353a2a20d65fd7694609393fc9dece37d699)
(br 86
(pk 5 10 0x235b7584c5fac8ec4bd47746884fafb5ae5f)
(pk 7 17 0xdab19a9446b1b9f277c8a715af94c88d129907933b8b60dabbb8d6285ab837701db46ed44a5932ff5964ce5f07ed99c03b1df867c9d2dbfeb23321bb5967b4bf3b47cef3a09b3b893d1adda444f1fee5e3a7c8677314f675b32f3ac6b2f91991d4b5cced6595a8d1276ac99c889e451a25b476b2bad13649695a8cee6cbc8a3f4475ba64969df5d7))))
(br 86
(pk 4 8 0x5b5e87aa3df5c6e4f0b1d)
(br 102
(pk 7 12 0x1dc459bad183d9b98f768e3b9b99bad18dafc07baceb772f9d66bb18cefa5ff96a3adf5184edab224772c9c72f9467748e366b095b45f3385eb86b68e091247fbb39aeedf9eb4ce9)
(br 101
(pk 6 12 0xb235bb4ce3a5ac7c0dda88ccceed0d86cdbe63b175a3f31b2dd297ae260ccdac85db04e0e68d66d99df3ae59ed1aeef3292ca4c8ac7c18ced7b5e94beb)
(br 93
(pk 7 14 0x79ad2f9b65dc874444aeb6d35d1c798e8deba68ef25df9b78943e07b47777cf5e93d81b3ccb715a1e6746e5f27c9e19cc42debec2e7bd0f44adcc495f27d33a4f607e550493f2951a3e56933d3d7)
(br 91
(pk 6 12 0x27a4b9c279b49efb52c3e4c3ad27b334ba1348dd0cf69e05a9c9415b7a44ef0fbe40975e93df692d3d0ea59ae240ee53dcb81e9b7cb931b749fd)
(br 89
(pk 6 13 0x6b0739747047691ac55a265cd693192fd25aeb07d8ee577339239f26a3eddfaf4876dc6b46dd3b9a97cced24f4b0fb89d7)
(br 97
(pk 7 17 0x371533718ecbac6f9693c9ecee7ca1e7cce7b1c9f315817878dcd4ce8eba581b72f9ca3dbe47effe40767532beb272e67b36e65c98cad71d76bd96313d20e37e72f94094abf276a7a29f2bab92279251ae2533e5dd285ab9d436a115adcce663eed8ceee12e94bd7eb)
(pk 6 15 0x77298db4a652c75f4d276f5b757e34bae9cd64cbe04a7b971acd2ca3f7bdcbfae0091527d665f9509efb4befa35b748b589)))))))))))))))))))))))))))))
(vacT 180))
(vacT 126)))
(vacT 131))))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2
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

private def cellTable : Nat := 0x40037a001886c9b180077c00420d7b5d0002835ad64000b4d5b5500032352d44002c8d3b4c6c1a580020c0010cd1b45000d6342d0400158cfb3d000248005c99c66cceb34691998001e4002e2001af000f432aca400320c9b246599132ec84001960015c6398d31ec619862e0011b000998006a18861e001766198580053c000aa0002500100302c040045a001ea5f97d80084c003acbdaf45f17980086400448bbaed0001f800769745ccbaae45e17180007c00414b7add000fb8008596c5acb6ad5000f98000816859cb4acc5c1652feb240034cb1ac460961306b018457cc4abd000ba8003b15c56e00193000692b2ac4001b0abaac569552baaa18a54e000cd000ce2a2a840023e0009b000dd80012c003cca5a950000a292a44003e20004e5194528ea240008600220509418007fc000649fa7c5013d2869e14c4eca6a74539398002b9384dca7a6d0004f80014c00162000444c931266981344be0011c4b92d8003ec002c495a544b12926a94400116001c4499258006292448e000c44892180039c0011e001b9000c123a8e11e46c8fa34481198005640030e001130007222a8a11644c8ba244611124e8815243e0016b0003b8001590c42e00046429098007710841e001f8419058002590440c86a05000bc800579003fc809fd000678002dc003fa0019f00008800020f83dc7c9ec3e8f58000c0f43ce001cc3c8f11f6780fc3bc7e9dd000598005fc00168759d5000cc1d2740ec39e000990009b800528e438c729c50008c1c2700e637c769bd000168000ac004286d9b50000c1b26c0dc35e00075000df1aa6a0d634e001a4348d18003d0d033e0016c338cd8000d4000b06599500052192644001a06398d00036800308c430c62984330c18007d4003c05f97d0003917a5e4003405d9750009d8006c0b82dc5c96d000c6800438b42cc5a965000c2800234001285795c2c0ad162560c02ac6e954438a9800244000be00062298a5800790a428c539450006e1425040027e001d1000d913a4e4000e04d9342789913e4c4000ba000a62589580028c0043a001ce2489180009c000d44791c2408d800814003c445915000e51124408c21e001c2218858007608420c49904250818003d8801fc4b8fd0003e8003a07c1ee001c10008b0f23c4002dc3b8ec1e87580058400176001950003f0e2380721bc398dc1d06d0fa364001aa001ed000178008a06819e00005000e90ca3206618e0003c188610d23040017c2f8bd000e40ba2e06a16e000f3000498005985815e001b50003d0aa2a40028c298a4158510b22805a13e000810006309a264001d425894138490d6244001f200084118458005ec0041a0019a108418001040036c1f87c1003d80082400346001c7000060721c03a0dc1d86c0f0350861a4003560004c0c831800638300bc1985d0007005a160440ae000bd00055052144002201384c0a825800224000c200197000378000e02007c1083c0881d0460e4002840d8350007780019c000380b82d0001402a0a4003a809825000b40220801803c0c81d0007f8001a40021405814030098002e4002a40380c0200501a0202400c238042a001

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, true)] (rootF 4) :=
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
(vacF 78)
(brp 80
(up (br 110
(br 114
(br 101
(pk 7 14 0x1426a0685416e5b016ef7e3b4ba509ec0f36ef05a42de56a50849e9ee0d2b1feb88ac214be3d396c1e69b3c25fea7472d83d0dee699581084ad678fe1d9df95bbc0456a7873ecefdadefdd7846d71078346e4a8b8efd6cd37b8b41e052f0ad2f01a723f35c4d3cba710a9)
(br 186
(pk 6 13 0xaa39d4b9492edd2b54e1850d48ec735ae2db6c2da1bdadaa734d1dfd4a5b1b7ca3c6827a48d5e4bf438ecb2b0939f7)
(br 204
(pk 6 14 0x9f9964f589ab39145e830ad79fe1889f922f8ec77f4d78fbcb7853cd97e8d8e875b32d3f6dd1789df0c3f1c35b6151c73179869ff6f7f4490627ae9b2e397e7f0945e83f7)
(br 178
(pk 4 8 0x196128fab23cd8fe6febdcc6251fecbf)
(br 194
(pk 7 14 0x36bfa17efe894be89d2f35e3feda0f6598c0ada3fbc6d2364e2dd4b1665e1f85a4f44b0fcce8f1e6f4bc6d7f449bcc62d4be8c6f01b5ecb7f41e3fab0c69fbfcb6256bd1a46d96f2368c61e2fc3e251fb5fb)
(pk 7 15 0x6946f9079bc2e02c4484dbce150e8d18c3cd797e658d5889a33fa17ccb017f4485f624b88405b63815b4156c744fdb52cd81ea4a3a59636dc04946de6c43ab2f6d7b78d7a851c9449b443963e02b2d852dc25a5e96e17a30f0c625e3b46d33f7f3622599b402b653b2dbd284b7a903e6c7cc237f5225fcc35659b41e21ed61aff))))))
(br 106
(pk 5 9 0xf9d7a732e8bd6d5d19107bd12cf09617c5dd3)
(br 116
(pk 6 13 0x10eecbbd2c5a32fd989a85cbd94b7fa1a0216bc88dc7f9da032fcdde96031ccf46b2f6213b32fd8b4030234d13a5effb797b87868687cffa3)
(br 76
(pk 7 15 0x7286869a1998b48f2f2399bc9a676179b00c86deae9b130f32f1d85c67866cdbb08dd5d2b89fd8fe1fc6657de210b95758ddd79fa317afb9b33820ef195c7520b810bd9b09c7a588775d7a37aa3ae63e1a60315bb77a5)
(br 124
(pk 5 10 0xfea3a4dc9ff3bc314b011fccf55366f776537b9a3)
(br 186
(pk 6 14 0x5254b318e35a7d9a605dd52f28865fbe7769cbba930fa16fbc9302928906d4b353ba3d87cca3a97772b9f8b614772f8827a771d0b95fd05132b52e52fc4ae1c7f7)
(br 204
(br 136
(pk 5 12 0x25045f56d7a30bddae1f0717fd067f0370d3b8286ec2270cadf7)
(br 86
(pk 5 8 0xbea3c202aa3bf6525fb13eaaf9d1b954b21eff1)
(br 196
(pk 6 11 0x8d965f6ac94036b01554fbb8aa9f4da92509c5ef673bb9ce963e038a0ea9a6fec304d36d647624b0d6f0f)
(br 178
(pk 7 15 0xe70a9639dfee26dc855f733a3548e6d98459134def04d54131baaafd53a34b617d95aeba41a8e6d88c45a4aca83827bcabda8d9f02ee401c199ddd0f1e05f17553989b551ba91685f62259ffb0f1c8333eaaee84fdc5ea5d2aa6cb646ea54b3392c7)
(br 198
(pk 7 13 0x1c6fb7f51c5e28bc649e9b6f7225f6e0be9734d1780d7a1e74cc2023afe8c23a0ffb9f0263b390faa391dbaed61f259b076130edc8270fa5bbc73c48bfdc64471da7110e77bc477bd54fb57f61e0761efeef9fbbc3)
(pk 7 17 0x9bfaff88681356fb38cec1b7fc3c9e1e301019cccede9fc5e2a86bb294a5f322ebbc41dbc467792a8f3ff7771ee14667d364aa5a2f7f5bcb61ee02ed0f3a6feeb1bd5788aa1ba91978fbcfa9676a3cd92b7b91f))))))
(pk 7 19 0x3b096f38c697c03ddca12de9e7a6f0a77be509877d787290cdf72f89c3b45efe9c609aba9bd6a2777ee97b861f99d3435fd499fcf7099480a7d3f8e7f8aa871d0d34c0c3da4fb12fe80862042d02ab7769e3d69b3985d3a0147175eb90f0554ffda38a6d487bfc9409a6ccae50d3f0fa582ef1f))))))))
(br 108
(br 198
(br 116
(br 202
(pk 4 9 0x3291c574730a5d3e72d30b77061f)
(br 194
(pk 7 10 0x21c650ff755c07007cbe555b2d6f4bd57858303efb10a7a7db597b7fd13c39dfb22364c8d91aa710a7f294fac12dbd2e8e6f06d337becde6e77187af0e2b80e26d0407c297698583bb)
(pk 7 14 0xd7ec5fc9436393284ddab4dff00c4e0b84df60376ee15b57706cbff53aee45fe3fcf317f69c9d7d1c477daf4ff06dc8e40e558937745f033b8f84be7e8b51e31bcdc5eea71b3b8f84d8363a1c0e0d8ae69bab2a08e7d349f5c1a693899bba89178cb75d0383)))
(br 101
(br 99
(pk 3 5 0x1934c07616f)
(br 89
(pk 6 17 0x3294b306cae2bdee7b8104c3fce4ab659da38ea6da62a377baa0e1995cb604efd88422acafb84cae3ba736b84e080d52470fa711dbecb43a8283bec0d5)
(pk 7 16 0x83b69b7b99cb6ab136ca8ab6376e86fa5d468aeb9602b7f1095a3409b2c0d1778469c8acaebee1f5b49b2f7c6fd7107f6de15040e0b6aad89c53673551bd701ccb265565409ec15675d73fd5c641dc072b293caeb8cb965816edf7b9bfbad3)))
(br 161
(br 89
(pk 6 13 0x13bed5d0a8d11a9c5775c6e0faafa9262b0b5bc51d01f2c9b6f751329caeaedb10e3371adf529011d21c3e7194c1aa417503)
(br 82
(pk 4 7 0xaf766fecb0ccd8ff6595c5c46b9f7)
(pk 7 16 0x11a134d9560fa383601cc6e403a34279626ca087d980eff0cce719167dd06173a9baaf80d290baed9b919893830f81dfe57b6099bfa34b7942fe22bdff010b201156ebe1f38cb78f0ad1c8ef7143e5385b795dcafb2c3e16bb67105d51c651b06062ad26f70980e2ac07cb339ee014715f5c0757866ebfb859fe03a4caf6c8e1f5b2da391fa87c051b95dc067b)))
(br 196
(pk 7 16 0x41b595c3e78ce20af663e0380ce32beac5fc01c83eb4b70b92178594bd2dc2f8f4bb34723959076103de1e63e2b57c42a58fb0178b5bcec051d36cd4b24f57ac1f0324c0696a83e83191063e67ab0c2066707bc837fc57540fcccec2e4aff9a6aeee0bfd7c076980741ed82cb597e3678f3f9a08a5b033f1d5bb)
(br 76
(br 70
(pk 5 12 0x617956e370196a9b09806f5c0714376109f5551763b78a3e7a1f57)
(br 201
(pk 5 9 0x1dd01d55d45db306c4b3bba994c8806cc7ea9334e19269157)
(pk 7 19 0x65611d5721a39bd984296a73da8c6038f3af5ad28e86a432519bb5701ef0ce1426aef261930190cce9301a515d1e1b5443257db5bc46b5da8c7977abbc80f364394a390fb518cca35195dab8ae72392ed5e1ca6a80fba2ba186b55c3e022a9dd722a52ce132501bc8acca35ea69bb886ae2b052af547c6406f35d)))
(br 201
(br 206
(pk 6 11 0xcf4575576bf648937e4eacc061bebecc5521fbef333f9bc377bb09cf546777ac92c738d51c2d840629e96c3ab33d757924538a0e03de2e054ba57a7129ea8aa77ec2e7381)
(pk 7 13 0x13a962d395d985074b92cea9b49cd3174bc153882b4c09e406720b218fe67d5772f2be037919a3a5eab374a7971ba6e4bb2f8f98dcddd64966f5dabe9c54e06a8a46a0380ce57613daa1fccc59eb2f15ebb04e8e4b0c2fea03475d8beacc2aa291a8585c970387f031b6b5fea25cce7995c07eabb79cdbb09288c42a7555d81fb))
(br 206
(br 191
(pk 7 15 0xb09df665338ea0ec215e476038e15a0ef214af760b8963acc618e036b4cc55f93f8661fd6168399406eb95933418eccf2ec23dcce672e03119ede49753a6cef50cf43ebb8e4b764d6f3f61f91c6e2588f17a0d7e8f77a6f4380de48e3e373b1bdc94b08763f47f12fa9e6bb661e77c6e76fb10895ee37bd5dc6cd5)
(br 121
(br 169
(pk 5 8 0x7c56679c496ebb12aeccc0738e141cb1b39d0dd4ce57fb)
(br 165
(pk 6 13 0x178e479d7f0985ce1d72bac7e8e7b84c5b2617399cae3b07d063739c3f33abe57059df58610c3fd4e4e701eb7187b3339bb)
(pk 7 14 0x7567abb860f3578fe5e94bb5ca7bb0c915dfbbc9980cf71a8eb7ace7983f6f46eb1bfb0b05c1805e79f539d98fbb2096f4e3393a9c958d7dc5eada5f2bd5c5e956f7a5b58850eeb0cf733a0ce5e6ecbb1b81ade038e57c5b21fde4437a871bb33b)))
(pk 7 15 0x3c96de6f4f70fa9c3b5ecbb08595c5cb6259753bc95857a7870739953db61230069783332bbdce88deb88e25595cedb1c95d360994cbeb0ea6cae57ce44e980caeaf25d1dcb4c077afdc7dc73a69c3718a5077a3746e69a5fc80b5e8273b0ba3cb95f3a576679838b541d4b098b2d6165ac0a38d609cec5a8179722ef)))
(br 81
(pk 7 15 0x136f39495ac062de52aa6cafac06f2550df280e0c573a1b8eb0aa999e7019c7a8041b4732f57901b91c8653a9709c187d07ea330f91ddd79bd7deea95dee550bb08856c06942380fa85d537bacdebfb234aa52940615ade475d6f10af2641dbd0a47f30607d2f72f2eb37ab)
(br 191
(pk 7 15 0x610a6557af2668385e4e0af12d485d683b0b915c030b579b70ac0701ebbd1fc0f95ca407d6170cf71280def6831d99e5d848687018cc2c072e039ede4525a8dcaede77a9e43552ca457d40635916ca3c30a5281a4d81bacde8597aa59ce7b17a634714161c8e674180cdc7c030350e373b084f3db54fce5d42e5e0d703f0e72069480f58e3478638de625dc2bb25d5)
(br 181
(pk 7 17 0x573322a4deb1840bca0e03726f6126d845c9441bdc5d1b21f80b084d072553db157e22da5e0fc81633dd14abe3b0b0bcbada0e0bab80de407d7d47b956137900dcdb0c6b6ea52ecb78def46fb6f1795d826642f43b781579d4933cef775bd1ba51bf92ea1cdbad9d1baf466291b80fac70cd485e03eaf2319d8ae66075d5)
(br 66
(pk 6 13 0x22725f5d81b79338e2ba3858070be719e68ebb66765d82a3495074755611659bc810afb35b1d2b39435c0779ea03)
(pk 7 16 0xec2c25fee83808abd79af9eec24a8bd2dc4b6622a2c85eb308b8fe8ac57fb99fae4ad6f27f01802134ba83af4656a8c84c59d67f3f203558aa3b0b5b1961bd0bfe56be5b191ae474b954b51ba1ef507ca2da0ffd00cb5098c9b9e38306e6741d6d4b0a1c2c1d97b85e6aa5ebe03b3086af948eef50f555c1bdb4d95ce8972cb098585e6679cd6670338f5))))))))))))
(br 178
(br 76
(pk 6 13 0x4fa92f6bcd0ddd10fb51dd0d2b0ba6232071c76aceffae9c463bd47c0fa36f429980f0605af1fb31751f41859f1e29fbaa0de6eea1ef)
(br 114
(pk 5 12 0x1dad5988f6872bde48305d48ec52873b52fb93186ba71d4f95eb62b31ea16831f)
(br 182
(pk 5 11 0xee318e44875790e281725d2544b4bebbc7d7c1357c3112d2fa3abeab4bf93a693)
(br 102
(br 181
(pk 6 9 0x1a5aa353e0346e5a884aa32743ac46ecfeb2a86edfac1fbd2a9bc2e21577583f7a9f9fa5)
(br 101
(pk 5 16 0x27bd27416549a187fae28eba8f6656a9284a3baa145a75f78eeb)
(br 81
(pk 4 6 0xca326f39a50a5baa2d81a8a98eb)
(pk 7 14 0xc2b67252ca877f39777a94eb2f46e9b29471a1af584743af951ba3eb3ae13291b82a9457bceaeac39c2eee718a585c4b015618bef5dcbfd7c753a83af47293d6a461651d7787338176b50e25bba4ccef3de1dd4851de1cce1b9cebd0b5f148dcce6f6ffa3a4d0ea8ffd7c738968e172fcf7b56488369333bcf1e3b815dcacce52ea39b2b54142da37bf5504a75b1))))
(br 174
(br 101
(pk 5 8 0x3b477750b853544bd6c42beabb464298eaced03f6afb5ddd6f1fb)
(br 54
(pk 3 5 0x3185a7eed47)
(br 181
(pk 6 14 0xb662115ea3cc2c64eb06176d8185b0be7cc652fd4ea5a827553cdb560dfade816cda9c76a988596bddd612f4e73ed118c841d699ef46b4bdde8ddd7b6aa5)
(pk 7 11 0x266726c137199e96523394818260dc151df50bedd615a1c0a9bb9c5e9ceb42cce6b5be1637ed4a2be2353f51cc2ea7197705e0c29d47429dc168a55f775b106f7a1d4d88ce6a73d92e8388c6e94864797398ceb0a54beb9297a2bc2fb4f6143b39c31f6ebaa63ab))))
(pk 6 11 0x2a3c5fff2dbfa8ee57a15ee179945ffe72c4ff9cfd9179cd50192e73385fd4e4ea9f5539eb95a0677b56ab179cd7c06f3))))))
(br 114
(br 174
(pk 7 15 0x633656a5c5bfb0db370e032d189b40a964fa953801b57ae9c463a1fe42976d310a5b6b6ac32b60d9f2f5ab368531870bed2f428852e8d0eb6e569b42c28867e0c230cb56bda70a6283cb)
(pk 7 13 0x76ebccb63f3d010ec04eb3e65a9e4f58b54ba354e6f49db378ea1a6293d64694e107edf3e41b56c286de8b8844a8eca4630e16499c6630f1eb4db7e6ebc6e16874f8b65abaf4ba983ea4f829a6f23bdefb37f6a3183b364a8d1d45a6a06928867fb46f8d7d8dca53eeb0796f3))
(br 202
(br 206
(pk 7 16 0xa74bb8cadd1dff0ba67419ff540aead0c2b776838abb54c467585c62ff2f4c60c178750e7fb2a4f42e04338d599cffbd05e0355281b99c2cceab5614d4d5cd93fd7a177382e4a7185476d)
(br 116
(pk 5 13 0x5ed39af828ddbe0b4af6acdfc424a6e870bda8e5b171f)
(br 196
(pk 5 14 0x732f4cce657a1eb2b7a8ad3152020b9cc73aa947c774aceb4ab0cac865531ca85d03)
(br 101
(pk 6 13 0x551f1ade2b6653df5ad9895d84dde46a8c7abdda8e62b677a83e2b722195c9464af0a023e2bcb)
(pk 7 18 0x1364a8edfd0711a9c8e2e731f0151f0bbcc0f9585ddd02e8f8ae9ce7ade4663f18ac2e957bf45595e867b02a4f4862e94eb0b0a3e5e8b52a1220af6f0c3f0a3f1d2faa57c068e16a1c65aa9b0994a395a17019cdb154265688d6c2fd4280b2c16b729d63e0516b57ad0199cacea528fe5888eaad6a5eccaa578f)))))
(br 116
(br 174
(br 195
(pk 5 9 0x15a52dc679b582beadf77a6239d62f9f70ca58577)
(br 177
(pk 6 12 0xbb95d5e8388c429f00e283038e9b4111c0442ee23fb312bdb046975b7f97a973cf5609aba5126063d34aadc5f3beb)
(pk 7 14 0x1e6fbd68af81af310a968f6dacdc28138a58be7e83fe6d6cabaa1ff5c4da5d1aaef6baa5037aef4418828d108525bd7f81a029ec307b477988483ac23a0a37b52683056d83f3b506ba554a49ebbd17c136fc3032f46a141adefd9f6bd7f8845b2352f68e314ed25ce31fefb2ae7125a5a19bc70177)))
(pk 7 13 0x768ed37fc97a39fe651da5fbdff1a6c282ea3b862bd0ddc8e7dfd38989ceaf3594a92cec9266e4a9bfed5fc78fbafa5e8e5a1c92836fbda4cc7d3886be2e0a718fd1a682eb0c3b579dcff8757))
(br 101
(br 99
(pk 4 13 0x37aabe672ea665d884f6571185cd3616f)
(br 89
(pk 7 14 0x3ecc1b3b948c95c0a99bdc25d3b438a838af7ba8f732abf47c37665709b62167f8f83e573fced1c4bace08ea9c47c760a968ea3e3b2b998126c0d535401a3e0a8eea8c88411dababb75b58c423e325a16ceaa8f81fb)
(pk 7 16 0x622b0f9963d99d76146f551599e25256a0e231680451efc6e742db1085c7cf7054ddae6eb2cb67565bcc2fda563ec7c8e3dad8d59ba8e7b78d5ea1e25af5290bee577707c57970c3a72862b69e505b5405ab192b446216134caa17e8549ea95a23196ac423e560ec562a3779ff2a8847ccf7c2b276ade54dbc4a586a9a6de6fd7)))
(br 91
(br 174
(br 99
(pk 5 13 0x8385eefebfb1bd38ae8649c65b7ef6dae0b54b4be3515d7ca4feb90bcdfce7af7a671badd5)
(pk 7 16 0xf637d59d1beae9577a6dd2756edf3d8dcbd6f94bb90453bf7eea9897a65baf339c969ce823706b7a377f8e3027dd7f4f6ee62ebd72b4ea7573b60b8ec769cc728673d5c13bd51b7827388dd42d14eb6d887dffbaecad9ce7fac7550715f193915de3a7ea752dfb2a884b55b2f5591d526ac1de38f74d67ae47175dcd5a5eb))
(pk 6 13 0x79433aa18b55cff2abb96ccb672f0b4fb97a5404bb5f34f59430577ab86656ef752abae1873ec06b32d3b1f6bb34cfb7255d7c3a31b78831d09f553f9668e2e55752b))
(br 81
(br 161
(pk 5 9 0x65bae56b1d25c7c972b1aed818756c2f9)
(br 70
(pk 5 13 0x22f23bcc2d7aaa9d329473b88bfa94a372b3392a9d72bc4295a3e3a9b96a151bee57)
(pk 7 17 0x3dbef614061df2bc80e39543ba1b3551c652f79de2aa5ccbf2cd2f372581d65f2f72bb56cc062e6b2ae516958f3256fbb47426b6731cc158395c4acad6568ad3a7341f5665bab29152979133a0bdcee95dda82731ed6db7bd1d438ed2bf5253a8ab036592de9b8507f9dfab2fc88ae52db725b6cbbd007d494dc1bf6bdd970e3a1ec07075d51f)))
(br 76
(pk 7 16 0x777644bd692669c327f767f86e722150ebb769c6657daaa2721fb51a8c72655027d7b7ca1b301852ed35887195eebedfba7098ebf697a6e8dcf1a52ac10eb2fb131d3999ea81739f5468eb10a3e1afb4ed130a86678e7305296209f52b1e634b51587dd5541f0a031383)
(br 196
(br 182
(pk 6 13 0x25108531c94b4e739bec048e1f75507bd16fec5c531c6facbd398dd1d2e9496ed70d07d4ad)
(br 206
(pk 6 16 0xaaea7346c5e0a5aa3a34d32afd91f85ef306b2afb69d06234b8efdb56866ad07bd05eeb7f477a8fd3c6130e9bf691d593ab992d51f0b2fb34c25c34757)
(pk 7 16 0x2a95939b08bebb7fc1b7d9a66f05f541861d2d95e329758ce63bf606f561ce6df5b2aa5d3a364951d05cfbd7ab41ef4bd3988cae371d238edd794eae73d5c33c60c525ea3893d034a639cc477bf75d06fb8249dd4dcdd293b5fd13033aa08930303639d7ecfb024715b133aa93a9cdfd15bf9a7e9337d652c56736b374a72a7bf6b14a0debed2d51f)))
(br 174
(br 106
(br 89
(br 161
(pk 5 9 0xae6e6e86e3d85e9c462be032b4ae0a9b9cdb19)
(br 135
(pk 1 1 0x43)
(br 139
(pk 1 1 0x15)
(br 191
(pk 6 13 0x33be151585ccc9737d2ef1f72bc302fe446e3df5a6605f54975a99532a0a8deab6e974afbbd41c0272bc652efb7bdde8eca71d958dc2e83c7)
(pk 7 14 0x1d8ed6fe0ef5a799cfc895812b8f7e652af8ef5b7a1d9adbd3d998e66e99c38ca8feebe603370ab6fdc6476d3bc65abaf29caa94dbf5fbe7b9ba5a9bf8c9564b7a33398cbdc265ac395c558abee57ca033c6326e76a0ac6574b9cc64af17fb)))))
(pk 7 13 0x6f8e994264a033702b96e6e4aa59566673bd2ab2a6545ce60e785b8192907ec9955b84c745d4f6de3f619ad4aa3a16d2c3796e73148ba0f7a13d58957a01bae3b72fb9b80aad54e23e5019ba4b542609e57567b2380cad20f2b1))
(pk 7 14 0x12949dbe250763f39ac66ebb3afec1d297190652154714e6ebdf5ad855928a178fd6341fdb90eaf4a4bd3fa940413a58eeb03bcbad06526eb9770825974ce774b7a6e850994b39ceb9697a0e25229728f04654a4d68be77bd4a13d7ab04cce147614c1730e37))
(br 204
(pk 6 17 0x2391546a7efeaa8dfce7d4971d3fe5ebb8505b29d8877775022dde3599ddc12c3f255acbb271c701ea9f8b414a5eb2e751d8c627542abade9a694751bad84ea915d7f693f7)
(br 70
(pk 6 12 0xa4540616a52871bfb9e37f48abc8f188bcb529f213373cff51d9f503bef75668dafbcb9)
(br 54
(pk 2 3 0x1917885d)
(br 66
(pk 5 12 0xde9738ceaae187a8c62e30bb92d2f34df61ffd7d42af99a61a6af9469ba6cebe0379)
(pk 7 15 0x15c29ef27018b5652ac43978ecaf8ec25aa5295258765a17b61ce21e1b3258af439dc2e9d89117d655375fd398e99c261f633ad6ebeab74c3709b1e4a12e4bef0f5604ebe97623b6a85c46732af59ec771575ad9bc1decfdfb99c38e0316cdfaf9abfa23438e84b0b8ed5f11aafcf5))))))))))))))))
(br 114
(br 86
(br 178
(br 204
(pk 5 13 0x25ff752c949ff9c6dff1635baffe3a8c65fa30a2fbc8263aec6618333f4d979435adcb)
(br 216
(pk 2 2 0x62a7)
(pk 7 15 0x17614a13cd464f0b6251929f12e93d5385a6c8e78c2d4a5079b7a7e63436c1c42fbba9d72c61de24f3d4e3664ea94de253cedf7fe8dea58a2114b0685eb28cfea8c2de58977bd494eb653d43104ffcceedda89dd6dfb81684c5bc62dfef1a6f14b2d35d9f4244ebb4be435dfda51420bca3df3fbe0b571a144e05cb69f6f76e7efdd9d46f75b7bfe596f7f)))
(br 60
(br 101
(pk 7 16 0xa2231288c5ade2b278871e1da0d52034cf559a605d5bed9956cebe6cebc0495df8a653dc95a6f9ca64c521dfdb02ea8a802eb6bbdf9d5e36f3d8a4b6461429a702de21d625d6f278bd8ed9eed5eea32b0112a8e17ba115bdca4029e8f9e13da6d68ff6df7631c337ba9779e31a191c4a77e9b698d30a9b43109edacca02216f8da3cb)
(br 118
(pk 4 7 0x53b787b021f8a6f2ae3497a9)
(br 93
(pk 6 14 0x1d947c2625c46b4df640bca4905a2ed6c427b43177b0c5dee38ae2edfbb61b4666dfb10bbd91b4a3bdef189b5daf2cb56eab1b5e3)
(br 91
(pk 6 11 0x8d85a51d56d763b6582acfb42aed8acf1878fab7a58e252385d1ff4156c425b52f7f2f)
(pk 7 15 0x31538087e3343b894e27b4510817af16cefcda288408f16e93b7b2c54ba9fdfa50dfa31bb0b5fb6c94bd6f12a5d630b5153baf651b29dee10db9794fe549d4a4d378cc2ea78c78c46ea010bbcda9430bbd9df834e54e0349446a7236736b9d906c56f3da1621b7acea15e44ab5c17ac436d96ab)))))
(br 204
(pk 5 11 0x6b27dbaac67f75c34342d8534fdc9f9eff9fe2ccf4d93fd1d0dd53fcb3af9)
(br 72
(pk 6 14 0xa12bc2b31270b7b9fe8ec36c65a588f2b8baf5287ea127fc3278ea17695a9291de5a758cfb6328679d24a2b0ef)
(br 194
(pk 5 7 0x9ec7659a66f33a1279ff33191ff32267c93dee63)
(br 196
(pk 6 14 0x142164f9fae227f76174647799a8c61acd3ebd712ac46e8c19fff3d96328698c097b9f11f0b480863a36d0d33518c31fd91d46a16d4a2425e2dad472f617ffea30319579e2d98cf5)
(br 48
(br 76
(pk 5 12 0x33bb434f33682af631a7ebd2fe34c5245b8c69f97f9f75)
(pk 7 15 0x4fbc21cf4de24c65b254f8dbbc2c6d24d3079d0dd859b4d4630db1d574627eec2c1a897ff51311437616a53e03d9fbbd91b2ac9fbed84a6153a7c466a31d09ec36cfd4f7b9e3b4dbe98de2d3e3dbb5fcda4dabbcf059b4337b8b1b57bcf0e2bf8da2acdb7a27fb4f7d46d0c3ff8e6db6bd0a135bb6b4efe31d19982da70d))
(br 24
(pk 7 17 0x164e440b67cb5256fca2c15b42786bbddd45c4e4bc5f34de466538c81ae975fdee9318d8b34de466c89b68c0d82d7acc2fbc84736dbff999a6f2eaf7caf30b7db9ea37b8082cfd263233f2644d31e9954779653ca3eacf2668e9782c0b105999a66467c1bf3fff680bae7b6c34f77f3793110fff079c9ecffe936b50d16f39e3263)
(br 216
(pk 5 9 0x5c36174deffe7d93c37fffa4c362d9eb2c4bfdb561e3d7bc2b3)
(pk 7 16 0x1008b67cbb0b3b67dd54946da21066d653e79ddd08c8be3fe0d6dc94abde29c59b4642fde8325de1de5dba85b7cfa4cdeea659e77616c40b2cbf439e798be6dd65d8621f8976dad969b2d494da3cf4a9c46a1c2f8116b7bde7f3c502edaa14705c051c2e7c8eea1753e57fb8daeacb47d2bd284657a77f471fb46670d))))))))))
(br 116
(pk 7 15 0xa134cd496ec6f0691cb6b8d0a5cf43bae90944858d752ad0596096deda0a5dd66c5106877b1c6241bda8e3f6da1dd748df18ddec8d8054b86a3ab23e0ad17ade28352baa1f4c3035bb23b782b7d0e7e937ba963012345a8f6d36938a2555e2b3ac7c0b5bc1a69e98605a7b34dbf4a6dd5ae1e7c7517cf3519c650c30a1b6877501a6cfff6af77183)
(br 101
(br 89
(pk 7 15 0x7bf068f62d010543f91b0cc8df69ba596fa909751a0d14cb0b3b54216d30495267687c2da40d39a47b12cdac6caa3421d423fdaa349b48a3cf690225116e87f74e7637138f69a652a7b620ef8f7c78535509366ec381ab6416554693116e24d37b92a9232090c0d63c0528b536375b21)
(br 75
(br 177
(pk 5 8 0x5c50456de210098b7badb18cea4a7b93cacbb2d07d0d1d02deaf)
(pk 7 17 0x29d2a0855b2d853bf10aec9e560feeaecd3a7102a4938ef1589e95c786feca81a1778eb9e3782054af2d6249cc44263c5a7bb18205c7bdd282eff7e655388b217c3dda455bcf15dd9883198976db8b4a3ef0cbf86365e9cf2eccf16c329f1eb64398abe8c82cb6fa3f682f988f995de21cbe2d54e4a23e7c165977a4421503e57b37ba8da4f70fb18681))
(br 82
(pk 7 16 0x728ef776b2c163f40215bc2d9a1b4bb4d24aa11baf9bdc37414544a37f9c0ae0e7f6fa641721e9c2f0a86799dfda45797712361453655a7bdca4f74a8692007feab0594fb87a0d8f75153c3644cb439e7282cb33d421eb2d0deddf)
(br 103
(pk 7 16 0x2d75058ac2d71e17793f2a1fc5a0aa3862177aec9e2dcf3a9b8ec7e27fda166667e3df6623bf4793fbf19a4e2137d77bdd45c8e58d859564f7a79e1eba8ff7504b2362a8df79e6a2adf8c3f6916465f60a98c8e3b2b393b49fbe2b7769ce7bedbe3408f7f712848ebb5781f9f8217d6fda323b464571dc82d7d9d109ba9)
(pk 7 16 0x32a2d4692bb55bcd91537bbf1dfbdfd8d4e093b0ca35db965d8b49533ebc0a08a7279ba9b6f6277ee418c56bf963014b71f163c2dd9a1a0150b7c37f82d1ccc0342e9d1b3dda50ccc8d98c6ea38868166a37bef8e4ed471f43495eecb5195936f7692d01a5a9968a94ea23a93e55362d8dcf)))))
(br 91
(br 99
(pk 5 7 0xbd65b5214b6f842ef1ab11adc736fbc7c6f0694a0e9)
(br 93
(pk 5 9 0x158fc211f3df9887c64633f8ec245c242b6f95)
(pk 7 16 0x2f59ac46a4240d238c67fbcab70b5269db0238e1607e4a88d851d88a4bc76c223cab6e4beb7b69e07f168c45b1c56b11884627f85a952ed97acaa5c971ed7bac8f5bf5658f8976b0ff693c655afb4c41efd3d4b5c7c2db8a5f693c8c436fec0a8ef2c41d79d11a901c7610beacb13061275395a9753fd0b2adac4635a388346bdfe42dd6de9)))
(br 99
(br 94
(pk 4 10 0x1ab7f5bc0fe8d172d27538841a01a129)
(br 181
(pk 6 13 0xdfaa8c75087a93885bc75ed12f7bd2e2fe8adbda6337b9fe01a5cd353856f7eb1c9fa5ca1290ff6e588759ee93c1)
(pk 7 14 0x53beb886372b61ebfa63ca4bb7234c7b285e34d1a53ebdf99be1601b1c2dcfb852976ac7b5e85a8b0c70e35eeb2ac25d86d7678f11dee1f0155209def7b6beafb7a9be1fb6ea10b4b96d4864e52e4b9c85858edb8cc2d1ca6ed4283ee38d389fe820fe58275d80ecd59e1dbf683e5b0f5d7dd0c52c21599ff7897de351951fcaf75e0277e287f4b95bbdd507dc0727)))
(br 76
(pk 4 9 0x77f32a3daf4463ed3acab79)
(br 94
(pk 7 17 0x2187ce8eccba9dd780af65d7c32afa89311fc7f41aa10a5bebe46f650bb66b138b5746558beb1cb617760b6b8208aa38b509ef66985de22a872aca72af58f6b7d5fe156f9defbc4621511252a737426364e0527c70f48e20548dae20d654caa4e178f6c19a1ff5e5ad4adf50d4e9ba925bbbcf)
(br 93
(pk 7 12 0x34ddbbf8404a51c2c4743f710d8e7f8c6cc0627bde9607fefcc496ea2938ba965a1f1988aa8a4e2e7692c6656b10f83ff7536c24eab11dbe8a84ad7939c8471fc9a9c36c50b7c7fcf123194231b7c4d8dfbef)
(br 95
(pk 7 14 0x161fcc91d76821d5b510a7226f4243acb42d309092fe1385b84d6e731d7683f7ee25ca446ebcf2b63bde27ec3a97bd34e0c1fd95f700d1b8aee231bcc1a9e4e32b6cb6321eeb2dde9e5a65b1fe4f264f)
(br 89
(pk 7 17 0x7db3c3b011fc59fe1566b1c72a4ebc495e55af446be63fda06366558f33fc7a738406a711d9a9cf753d1a90f985ee292320ca54f4655bc9ffd47b9ca1c707a2bbb4180c3773ce54ef03fda2c436c3bf725da2a1fde5761f6f9fd796fb932a8adb3a52d045)
(pk 7 18 0x1077e6b83f1fdd4743edb8912786ed6108a9887e127f4f76862487e3fbc5016b7fbef8a72833fe6b886d8dc1fd85273908cf34315dd8371185c85baf6fe9fd3fd2fcf18d984637f0be86a585d77eea7a30f85a887f4fb63fa3bdaf721a4e17597cc5ad3dec2c2545c2cdd35edbcf50082752d97c2e1f8fe0fd6363fdd83f1632a6217cf19f4657dde11c9ff35f7a9)))))))))))
(br 124
(pk 6 14 0x8cd62dbfd46f37efae36e4cbd02e38c63fbfbbc6f6cba8d773362afa888dbfa4c6c8faa9d7e1ce0d66370eaff55385d26d)
(br 72
(br 90
(br 74
(pk 5 10 0x29dad29899c6420b9c76093bb9e0e7267192b6def)
(br 94
(pk 6 12 0xaa12058e1626976c5b36d63a637d45508e3ecf7733155e2de7e1e9cba0b471cf0793db4f75de4312aa0685a5)
(br 174
(pk 7 17 0xaa21418ed632f11eeea4b5918590448f6127fde85b58ca511e08f9d3c588feeb6867f8636f124645091187751b68d5399c5197562756f85adbc66c1375086bd4fb6574d8dccf54b60bf53d95b65a89167f96cb582132b8a048b3fd1d97c8e7fde9bb6cb66e96a2bafce2d99c576aaad703528eb84c645d656ef)
(pk 6 12 0x18c278766314975512dd5238be5f82bddfa97b0b46c338a7f8f75b6da9fef10b05a3674ea88d9997b4143bc4ffea1c6fde8ceef13fc9cf))))
(br 174
(br 92
(pk 7 19 0x10769f733cd7a3816dfa77cef74a6e9484ea97b3619e664a34067fdbde671568d74523da5d6bf53a9ccddac9b275d6cb52541c306c75edbfc7bb596a4b0cefea706e387f52c2fbb24ad66ea9ea89eeb86fea5a79c9ba4b6daf7aba278996d6b96a139b2dad709b11af87027afee76bdfdb3dc9e8f9e27bfc599c5)
(br 99
(pk 7 18 0x511a5d91fc77f9f1c1512f7aa0bbdc8e7f0be3ac70bebc9c3dfaa4d4e6705f4c7fb4d8c83bf8f54adde3a89a233d383ba367a89a35d1dc33b7d44803eaa112bde94db78c8594e75d07551bae982fbaf6fa8cbfef4ea751212ea77ea585d7b0bd29b33b79edac75dab6542648ca6ce999d543bf93a34a146a6d4e24bde95f307ece72331c5)
(pk 7 19 0x7f9987e24bdc7de0ac630fcffde64e612214b85745a1a78d2242c56dd2e265bd65256ef05b6e06b97feb84da495aa89422fe3d8551136b29abee190bb5803ee48f739194f6b4b95bbd4e34db4ba9e6e347ba9c2f3c468d672d70caa8cf55132b294bad78fd411db1edacce16bd37)))
(br 92
(pk 7 11 0x28ebba278f39f99c5d1dd4f7571858d79fc16ea12c7f06dc7467ce5b20ddd25aa156b7df9396d1a8a8aa251eb0c2589e1676978493c042e3b4bd98fe8e1c6eeae3ad24ecc4f56452175d63e7e9)
(br 94
(pk 6 13 0x25d4417b44a2767eaa0b35771214fe69f93e8638fe18b30bade0d955ac85653ca5d57b11c321babb5224b8c45a13793c91f128c9cf)
(pk 7 14 0x115ad3b923a732fcc44f0be192927ef9c71c34c9ea213d7b8f9e35e5aefe67993fc4f127a88b2b339300835e383bb3d1b49c7aa07e9780c6c8b424e2d248d91517d705c3ef0571de212aa16f1eba78938e1af441bd9224f06e7e0aaead92b6e2d262ffc4accc317e250a6a88c74971d9fbc544df1af0e3f5)))))
(br 90
(br 116
(pk 7 13 0x5f3ba549a3afc2f5dd77daa3474334f493ca2ed21cf8c8871794b5126c4a3d541ef432356f90d950544a7d968f27ad29d74732a251d2ef3b53e8e323ba95376ba1c9faf95f435c50f0451f)
(br 106
(br 174
(pk 7 16 0x495d47fe7d93d12deaf0388931a1864747b2b8fb11e7b591b8ec155194e323aaf009dddb7716eec88c2d52d4e6e32571987efc61754e75ce8cabed727a6b1c3bb0cccc614efb58fb4c6250dfe8f0435031a1b5af5dee5dd2dfcb)
(pk 7 15 0x2ea2839953f16e19afdf5c42e08d4162442d94d4663806baf985f882f7e3b2cd4630bf76af5465bf76f16a7411a8ed7c4fde2fb55254762d967f97e8f0cf10ba861f7e22353b2c2eeb63e9cf))
(br 101
(br 174
(pk 6 15 0x9e3de88ff65a38b270ddf9dade33dd556c7f3c6ca2414af8ecb13dfe5a0b4151fe8db2cf9d94c62d6e2295ad7bd4e3e715bed6942789459feca636fb5c1)
(pk 7 13 0x17e18d7c58fe8ed228d7a7e51168eaf13fdf35ef18604c551318d795820b3c42d0f7c9118c9fd7d04164891e18d3afa0d1063865f998ce0883be3197ef1ca2be8a788e4793d6abe4737e4d9a1b388ecb5c47fbb597bc944766e36afb2cb4d466cb31e9cf))
(br 174
(br 196
(pk 6 13 0x6f04ef52c054e0e2348b0be8e1bc2d1512d1c50ee2d1f2ff6a6a5ec4f6f435c60db02a9c2f4b78ca5)
(br 92
(pk 5 12 0x5b3107693d75b19318aa22e2034f7695d46a813dbebd7a7dd6df798ad98daf47)
(br 76
(pk 4 8 0x5c53f6f8e988939829899)
(br 172
(pk 7 13 0x67acc016fcf771935e0dc7e630d0caee3f16a96319c72f87916fb579e371d6baa09b7bc655e4fc02a5ff35529c494b1fdb253799338a2a17a8c2fa18485e919f0dda27dca2d22529959c657b)
(pk 7 22 0x149056dc6e0aa6b81f8fe28245028ca2b950cc9fae278189fbbebb60ab899ad51a188fe28995d49a3427a4cfbc31bc613dda2b495adf1dca0759eee67b68d1fc6ed34b093a34e6f9d7bee499c64152b528c474839dd9efb311d2b5a6d99d966d44ca1308dae29b25d41de45cc51bb7da44325a6882b38ed5)))))
(br 186
(br 94
(pk 4 8 0x27e86af84fd55da9135438ecb)
(br 98
(pk 5 13 0x1be821623bf1ef8fcc63498abd0cd1c591fc5de275a0baf94ebb12b8a3c3)
(br 97
(pk 4 7 0x2e231c32fccd4478c9859bc6f5ff7)
(pk 7 16 0x16102b550448731f99a7beafa08c607117ea2a1e802242e8aabe34c97bca5918e68e66c47ff9c82489046b5f0968e69c31be318a15eba8a78af9dcced96a12f1d9cebe2cafc178a38a57e881ccd5072efae231922afd537c1544378aa3bf773f78955718f0fdc16866682a71232dd81fef9231c168e1eb797eaabd57e19068fba5))))
(pk 7 18 0x63635121dc72766733cb76978fe6bd1f7de22bff39985c3b89de83bec6a2da45ee3bc43941edb099f2a7a88c82d1da58814af41cec2e6225a544c6188f6d622786498cbd8cdcc1))))))
(br 92
(br 48
(pk 6 11 0x9ea137aba06de8e454f8e47225aa6277f4fba95a38f81f21d1b7f1192af5dd00aa988a5b297235c6f753adebbb9e9f5da3e9)
(br 94
(pk 5 12 0x5b2bc6bc2eb6ec97b750b257f3fe52247c867999e79d4496dae8d9f3f)
(br 117
(br 161
(pk 6 10 0xca2cb59ba8d04e54fc66731f19b9cabd7f5c1f83195f392736c1f51b3c73165bea31fccdceebccf5f)
(br 60
(pk 7 13 0x1df5dd95b1fc9553ae4f378b4bf3c73278b297af619e7dee34ddeba79c9951f8de9f5cce9e72870ba32b11385d47cf09e81a94abace68ccc0347f4bc94f10cccec051e3728cf3f87e026633dc887e4fab5f2382a02ff8366721bfe7f57caa670ac941dfe3ca8e4d18add288c7ce9ea32b511dd866733ca1d7173f65afe788ab99f)
(pk 7 14 0x1bd8582b23f85930d5fa31af1f035c1c57f05ee53b86f7ed79917689b28d1560ebd46f91ebaba3a7a73f9e22aca7312e4055bd9c6afa8c6bc7cce054c8c33f959bc123eaeb0abe9f2be9f4fcf20c94eb92ad9c8e70fc2fe7aecaf9ffb52e7912fe121f8f82f3cf37683e72279b3cfe9e573f)))
(br 89
(pk 5 12 0x521683f643fbba377ce9710e6306b8fe568e7ded6bbae1f6dc6eb6dffb2ae94d5)
(br 159
(pk 5 9 0x11a551d2d51a0b27d19f81a4a2353d44940ddf)
(pk 7 15 0x5556fbe8d11959077651a0688c7dda1fc3e28f5a7999efe53299fe73b49781ff4dda0688e877ced9fe78eb9d4fc461bfd94fdbf88ebe41c5f52506fe9ea1ab449f4b9cc654fc464a7d3cea33d1d85893d5eb744ea73126f133e623e3ae9ef9dd92d76fada7e75f44dc27b7f2bae147aa7e25d7ebc67d175ec9472b0e7d5d25aa7b))))))
(br 68
(br 121
(pk 7 14 0x1c6cee0a27ae21feb59813f8db32ffa68c3fa19d75f80d6fbe7768ebae25c1dbaedfed7863b9e683aff5d64f2885279dd10b5a3c9abe260aa2ea718f9e1a1aaf8fe773e650555f2bebf1d74fd5d57faeb2784cfb5e96f6e27a4f73036185fa893f2abe278b61cfe791c5acf372b)
(br 86
(pk 7 13 0xfb0b10eaf958b517440bb7c2cae376157859f10eb5cf7e147577cf1ba8e7e566b46b5f026b62c999b12d93ecab7f1d72b0b09bbf16a6544f58caad95c3de0ea175dcfe869595d0c6a3d32b0b2bc999)
(br 66
(pk 6 14 0x57c18bec640b0cf99fd4c6699bc282bae8d9ac8d8ecef1d8dfae4f378e853f6be2dabe1679ef933ab9815279cdd442dc9e73afa4f3cde46c7eb4cac4f49c7)
(br 186
(pk 7 17 0xde737515d2bc4cb5a202dbe2ef2d70bea938e3b82c57a396a16ee3ad7d4575ad27de280b3bdbea3ae61cdafa81b0c9ae9e5605975e698a7d9a693d1021efa8740ff487c096b85b5f549c70bf55bbbbb4741d772fe16d7d4a2054bf3158f0207beaca06d134c9e939e6de16bbc51ba3bac470cace361476f1c636627875f60a9e6ea570c467557c5f2d9f)
(pk 7 15 0x3f93cca4e1be28cbb8e995a51b27ee90c6483a8b5826323a2d46545bff64a2465605bbad76b8fd4a2d6730269af44e6d7f6278caee4f9fbaef0ecbbae716cbba4c0d01516c8dca2e32b0b4b8f95c4f2bdac2d199b1ae876ebdac146a8e3291b518ecfdd465265627e28f9460a931deea3ba87f7f788e3f8ada46e5777336269168560465acd3fb9f)))))
(br 216
(br 194
(pk 7 14 0x14145a3f0519d65b7de25d5c53f24e6a20b5843b8738c4bd9143b0ca7157813b0f645a9775de0aeaa3ab1acc8e93d47ecac13d6c3d0bbc48fa8ba81649fbc54b92fd4ec123eeb38d186a17808addd9f97f14eca9625a34cd3880ef7dba8e8068802259c63b51b78b456b759fcf)
(br 94
(pk 4 8 0x12693927a376a8db1d6b)
(br 182
(pk 5 11 0x25e931d7d96cff935e4c9751a28ea8947ec7ce375)
(pk 7 20 0x13bcc400adad4e68d4d7099e64aba6acc67c74504988a568e9ecca9bcc4539eb1dfed447c735b75e09c1a8373f6f9257d4b2c83f52c9531c2121f2d27e9e308b44b697ea07e73a964a988c4270ecb44b154428abc5d4bf52b38f3c7387e9785cc5f63c8be7311457cf8ea8bec7cafa5e3aeaa2fb0be782e62fb0f805e762baeb63ce3a3))))
(br 204
(br 186
(br 106
(pk 5 8 0x5190ca52a888c0fe1a88e8b5cf329868dcfc4871a1db12ed5d7e88b)
(br 161
(pk 5 9 0xaf38e383f87c5d16a3404eebae169f3bb4c2cd7c5)
(br 101
(pk 7 18 0x288ba0e3a4a85f1bd071fc26036771fc7df1be3f41c4b261316af8d66ecaf020b1f07ebb099685f2545086a3ef858b8f1be2a8d528ceed641506362c775193dac85dd85684d279f9eca2d3860fd54e4aff5c1512c95197d8fbb12cd3518105a8d5f0f96eb)
(pk 7 13 0x2965fb780bb80dc98b4772bc1fa181de2c8602f34dbddc7f077ca8db69709cfe38558bccf1c25d93ba18b1fe8c130873f2458fabe309bab609ad9a8ffbe3ccee07d35d1a25ef16098b53b82bce7e678e37b0b5d99e8c8e47d701c5dc46aa9ae7333e54f3ec0693d3f52c7f8eafd1))))
(br 202
(pk 5 9 0x15f3fa88c864247d5f07e8cbf1d5116091f06cd7944d7c3028e8cc39fc7)
(br 198
(br 188
(pk 6 13 0x1dce425f1497d9d85d4486d590c5a73db54b90ce5ff311dce53e67eda8e812199cee12aa13339da7bec3176d4281a23feee64b66178917df)
(pk 7 17 0xe758bf8371783bd672235e8845abacb99034aab63d84e88e9453c7586a25ae130763f37a6ff9a6ee720da4c5518bc9e28bee19a65fb39d4c4e5ab21989cbfe69a4d49ffb9749e677c9f827356ec8272792ea30a0e2c9efeee0dd7c7704a6a4be29492629f1f1d5110c3fad071d51fb07e625a3bbb538c48b8b))
(br 194
(pk 7 19 0x23aaef9a6bd0b07fb5c9edf0361d8fb1eec8b5d82dff2d03e2e1c1602c78fee714008271fcece714ad1282e8fe5ae4fbd0550ebb14ad1d15e3ff64324f97de251088c744fd82b9a89dd058e1f51aaee291dfd31dff18047f12c150ce934a939bf80a971c01ab477d7e11a881d8ded729aaa22313beec8e81de1de1ae245f5)
(pk 7 16 0x6faea7c3b8b5e449316f15449e09771a94474dc9751574743247f8ce3ea2512930923df3383564a9392a2deb8a489f5d18849884e2deebec7413654c4767d4459bd54af09551bdac26ab1799ddc5190af26c8fbb8bd7755123b8bf8d263b93cce1f75192fcf7ce38e7f)))))
(br 48
(pk 7 17 0x6e5127dea1aa1091627a1a89dad43297515fa23a2d7628cfdbc3e24a22d251647f131ef73c86ea122d763704e7a5fc504e7a12cf33cea2242fcfc1448bbda300aebffe175ab13e717719c367e0c61a798aa22c2f8ee8688c74de3ba41f1613423a93d42f309498bbdcf09fa88b1f5d976174bad1abe6a1426a3e16bb0afb2bd52de85df37cdf2ff46d3)
(br 60
(br 174
(pk 6 15 0x996cafecdae52ebc373a235e93f44d69f6f3224de5535e273d2fe9e0e88d2e132da951ea21bad32193f8cc65c892d87feba8a7af607733d925de734fa8988b)
(br 198
(pk 7 15 0x12fbfe5fc2fcc73d516ee4526cfafb5a25e4faf8770c4af66bce366a0c6cd7a27279e71d0ffe7811d8de9f1d023b5ef3d19113e799ef3a88f3a7e50258fcc45144ec7bed7e6af38a2fb3127e577af96c4619e873b927625aaabe2a8a5e0551552fecb9e5faf70eec69a7d1aa2324fd4b4f1bcc8c4e1b8d717f97a852deab9e7df558c0c7)
(br 184
(pk 4 5 0x4fcbfba886c286cfd7b)
(br 194
(pk 6 11 0x296de2a5d447e371b0252a595dbf2846aa257fbb0163f27a5e280aff93f297fbbaa05a896949d746a895a7dd502df3e4739f501aea524f33da189d7b)
(pk 7 12 0xc29ae33dc24a0b2ff2725bc9ea217e132798535fe70768fab4a28264fa27f30bd73e2786bbf98d4bfd517f335129752d73ae3bf69ad8a7cf44145911a8f6a569a8029f553aec2871ffe75f9c80bc138ed0e89c5938d99dd33a7a8dde5)))))
(pk 7 15 0x13edf9e33d7f79c3127b7e79f997eea798a4ebce8a1aaca9f2fccf75e316ac7d97ad10ef9e6f3cc9f6f772fe247d3c7d92f6af5e992252aeeb013a8dab774357a6427c3fdeeeaaec8943446b0a964aee5fcbf07cc59af73c50909e4acfde629f24e6f4a09eb278a27b9a88f8b0164814910bb1f3f4ddabf3f))))))))))))))
(vacT 80)))))
(vacT 160))))))))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, true)] (rootF 4) :=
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
(vacF 78)
(brp 80
(vacF 80)
(brp 82
(up (br 90
(br 118
(pk 7 16 0x6fbc4ca8e774a82411ee6a3f00e82f7dbb4801ceeb7be8e6a9779e282df236199cc29df7eec953c5ee78b9121ec9e7c4fbc6e29aeffcf07a66a8776491c0cc0e6fcefbf766a879ef7037e79e771d274e3f893e24ee46dff46106d856939a8a9c6f6178efae25c5fe8e833f9e410ff69f4cd2cf3ceef73b51941698f46c449dee48dbdb4da35efbffa6d)
(br 116
(pk 6 16 0xc3d77887a896af201e119f098e9b7dbf66c8242a30cac816bea2ee5abcd185380f343c3d03d9e0988c9ca77bf49c4213a5b7e93780fda3b99)
(br 101
(br 180
(pk 7 16 0x1dd832bb2a199baf3a244dbc43df724ec3accbf396daf79be9451995e9c9a4a37b3c4a6f29e3654945d27b9ee7fac6240829b71f362aa33a614c7c41c5bf34a474ce6d215d7969f39efbe374b442bb3ce92b78528a195e6c1)
(br 60
(pk 6 16 0xf25f03bc41298d9981ca47544e6163778c1875443d7a63578fb8f14d0f67a9ddb5f03d038d596cf76f7407b2d5f66f793)
(br 194
(pk 4 10 0x7fbe3410ebfeee9cc074999b2cff0f)
(br 103
(pk 6 11 0xf1723fd5c487b49e29aeca039e2a73fee39e28e90a693654d3a243c0709a9b3a243d9ea75153461efca69a7428587c1)
(pk 7 13 0x1ee0e2cb410bcf1fe3fc337fd19d41c461e07a69343d1183da72c669ad2ff038d273b8d380703c07129a01f781e039899759525a33c73c514d959665298855ceda85cff32cda333c1ef9c51a497ccb412379ecc15a68d066921039e2932bae34f8f017495dbfc5ee75e373980e9326e58de742ab849abbecdd1be3cde13140710d187eb)))))
(br 76
(pk 5 13 0x3cd1b94a5bc623161a301eb73987a096a01d28919)
(br 81
(pk 7 14 0x66be6f2d3ace8f7a376990989510f1f711416f80b646ecf5baf3a1e3223625b022f32761f711a0896fe781e73691efacf7b3c6938cb16f56e33821232b503c4c5066745309a0f5b8910b0878c96acf9b)
(br 91
(pk 7 18 0x19e269c2de548c8e88426a4e2b7eb0875d7b32b874f189118541e8c3ca6b651996e9cc1475ee7b8ee16fd49c2ea729de54c533213623c9cc743cebd6ce62878d8474edae57695c3d6f7c534a29a199110ebef7912c243b561737a0e15eedf41b0d1906297225844668784c944d12570f251d532b6b705dbf5ee32b5)
(br 141
(br 117
(pk 7 14 0x3cc477e4aebc1c3afbed3efefcf18956a323483fdc0709928446758c24ae5271afdd1c4136bf76d6f279ad9f7eb8fe6e6d81f276ee541eff1e1ef2cc4c110e93b08795c1df5d1c584968d9e5a9a446b7)
(pk 7 15 0x7b81f0dda31ef9c3d66072b80fa30889a03c3190cf58ca1c4f50e3287346b41bba1eee1987bfaffa32d92ecd38a9ee0f0dbeb0f2d97759743fd6c3ce4dc49c76c16572eebdf5abb3ce8a707))
(pk 5 10 0x2894cb50b398281fe2164ba5da1941f470c22d3ee82a7))))))))
(br 102
(br 180
(br 91
(pk 7 18 0xf6ddac079f6696a4d6749c9f78be704e4f9da382aebf59076b35cf9ca5140f3a3ecb893b2cd07aeccd9ea61bb6e1ec1e9796a8388c42a41d0f1993f900f3303fae9f9a170997a39b74f851b83fc414a6174bde5cf95271f548cb10cb3cc5e6be0b56c287a7c492e9)
(br 142
(pk 5 9 0xa51b88ddd782fce568f9c423a56e549cd73df87e5a92714fbe21d0f)
(br 101
(pk 7 14 0x1e217e7425fbc7282ff854cc8cab8cd32be9d1436b9df9246bc73c0be12fe0166612fe87f6091a343a178cd0c2bb6515c4f2601f1cf17f07a17a19396bb0b722a0a861cadaf26a14b4475fbef2275f711d05f9b550b5bafbef1f9c533d0ccffb065e2efdac1e170243078e98968f3788c476cfa32baf92750929e22e9)
(pk 7 17 0xe7a15740ec5bd94bc83332d6e217e4577fe7ca2a4c14ce3729a4da41e7a301eb3f29b84fc689f5e5ac234bc699e877ce2d74f15740226b68d198b90ecf014bde2b8a5df3bcabe29852e534715bcbeafc0f29bbaae9846f2e9788d48cb1))))
(br 204
(br 202
(pk 7 16 0x790f13d5753e3cc1a94397ec8899a290ba68909d5dd86a650f62af8fa7c6078dd639b314f97fe2d680711a89be67788da83b39c05bf8da8dc2e8fbc1d616fedf0ac47e37c58fbe28f3e6529a3939e0364b2bcbfe656fef3fe5fc382e7c5ff8c3)
(br 161
(pk 7 16 0xba0504e9c6be510bb78583c06eca5dc0f39d0e1f8275d95f04e2c8b45fdd8101e5f8ee5f8cd7c0abccafa76597dab37abca638165ac3d1c463aa335ad718dd3397e77ed63a2fd36ec9a49f4dfa203db195f4238e19af81f7603a881e231d51b62f464980efeae2390b65526351bef9272ffe39e654bf94f9)
(br 68
(pk 7 17 0xc232613e8e76ba30f4b96c7594dc336306e325ad19cb3caf2726a6c7293a5c2f5986342d47bdeb2fd2e25d22359acacf770b6b4177fe8e07c31f935c2cae7d2fce59e6fbc14a68e0f1d3915d0d94f39afb2beca23cf0e51b6593887346514fb9e959f)
(br 172
(pk 7 16 0x9e35b3d27adc5299f4ad015d75bd64d175fa6d9051f8bf2b9bb3c072d7249fbc13464f2bb3c1b87f3563130d90df379a277e8aecf01ce4254ac64fadca33ccae0ff788fee6c9afb126b2792bbe539f)
(br 186
(pk 6 15 0x1be7745e4d72993dbe3a0b27876162581b3eaf65727b22e779ad06ceed64f01cf3308b2f69b2533e92516f9b82a88d44f3e80e773389e7733efae22d279f)
(br 184
(pk 5 9 0x3f7a6a8a6cbb9344bae253de43643f350f794d9a3)
(br 198
(pk 7 16 0x3b168a48bf4b897e41465dd1646e4f1ac3f3bb56838a2fdacef6c97d8e4bf33867156c75f6a232ee04865f92c777a6011fa494c3de6ec2c6f38370c6a191223f29ac7e493b597b339d91d46ef2d70525108ea7ab1cd86a64838092e33764beb10b9c10a5de5d61ae8f61e07cfcd0c9e4f23bbd3e243cf201cbfb69fbb17)
(pk 7 13 0x1544a616ef7613cfa9ae764a8161b2b935e7e689e1f52f349a9525cedf61eeeca094d15457e0781e5fb2ef58fc8241e5a12320393c0a48b43c2de4ecb19f4773e926fbcef37e7e689f9a4abc92d2fc3))))))))
(br 161
(br 186
(pk 6 13 0x3fa975b611b88dde9f6534cb88d6d840e656105fbb53b8b2fecbbf3ed228ca93ad8dce7aea7d86882c4f97f3befa5c5516936fe4a671dd9da803adef8ebb29654f)
(pk 7 16 0x3af34f95db092e2d6118f054a66b344948f2e8f6234bf90f660b83ae56ebe97824ce84c46979aa6d698474a697af9a89b3e8ca5c9e23515302a8cd13a4de32a1526f038b1afdd7efc731eed905fb0af7420f79c6bb6fb01246f97e240a5ec2258a1c890f6fb4bb82ae297196f8bf03cdbba30b))
(br 101
(br 68
(pk 5 11 0x463a867d6fb783f6e1602ff9b288b7118a32c3acee9c8159f424f8ed21727)
(br 60
(br 186
(pk 6 13 0x18fbb6f3b565612bd3c2c4a9b09809ade99dfae9788c33bbc25089e4d676bbb01f28ef6673ae3f4a8a2bd842c2d610b9efde98580e04866fe6b23455f)
(pk 7 13 0x7a60acabb12524a81c522d0f42d349a323a1f0c72ca862401d7e771df283c9e7230b7a0e258cc0712f58a48bf2fe0f1901c7627eeec33d5f9cdd824089e77f4e1c735aece349b6ea203a398f4786a1cda3))
(pk 7 14 0x66cae4cef4d0c93432b8a321e0a211d5101ca216390d279f6e2159190cbb9f5c84d8bbc4b1b85c4653240cbbbd1c51d38ca186333465721d9a372b6a4fd87d191a0a4f01e38fb710bcf)))
(br 91
(br 181
(pk 6 14 0x3280fefdac955d78867fa160fce81ed617840f691741c16bb2579119e43be272171a878071f7c8177f57e9d4d7611bef2c88dd35bba32bcd)
(br 68
(pk 6 12 0x288c42b6322985e11ac3cbf6dc3dca16a32f2834d711b0a0f46cf9383a4191e8e6879343d27b3ffa5f81e15076b49dc8dc9aadca6d683aeef)
(br 60
(pk 7 20 0x6fe2375f5a5e4a859ba2be72eb5b28786a75cca07bceb9b463f0bfc1dd7b5d6e973389a5fb96c628db9c85a5f349732f65dd4bc536e4a423365c2073b2dba5e16141e37b607a8c35650a07bcd1cd3a0f44301e69cd199049c81cbfabe674f)
(pk 7 16 0x1e0a48cf250beee81c7752f971df29ae531fda3610ea0e21dfa4a1e33344bcd11894262512f30f04ff459d8243c6a5726e78540e22795ccd763b792f6f325f7fd2a064fe9df3bd631204d6c32f3344d1878b9fd29b28173a321448786edba689cf0321eb6bf47b01c9e08428780f344d1c7))))
(br 136
(br 198
(pk 7 15 0xf224f0eecbad42299db72b4fa250ba694c2649ceb9bbac50f02afde99dcceb8a180bc761daf6354d65187ef612c05952672e8dfa6b746fc038758768e035b8a838eb8ed97d6c587be5335b78dd87690fbb)
(pk 7 13 0x196b65e9b0c30ed2f37b2aed91611186f4d8ebb14ad618635038d6bfa285aeb255275b4d95081ca60a038ee19116186464d957fdf5c4a776331f99dc87beca2d685a6382b6e5323cf))
(br 172
(pk 6 13 0x2cbb286ce68db2371926ad8ad298da993a1d5b147ba30fcfe8d73c072d95a3ba85ac501c36c879287aa42f491a1f854f)
(br 188
(pk 7 12 0x4a4fcf5746432ae93c956ca74629a6bf9879971dcf46fc317eb092e3ca734bf8ace5a30f00e4f01b43038e46a2ef9e6e21d268c8f4ceee4527efbc8324a3b34f297258780f1abbb3d345e8c7e12fa32981b21eff9c97ecf37)
(br 68
(pk 6 14 0x1f36b21d29b0bdfa0db767348d7f33906fedd3546aba7232839b461e190375b61a39a1743c2ee21ccd3c9ca6d185b3cbf27ef8cd1a46c644b8c8ee7a73e4f39ffd)
(br 60
(pk 5 8 0x7191d5b611368ce43c971ad150f02f9cf1f8d61e1e9c97e16cf37)
(pk 7 13 0xe94d427995d6529e7abe3202b3cafe686828c795e756ceca5f0e866805dad2fe550abef2e4130e94cfa6a316e53792fdcb368c3c20c3e697e4f2b8c864f39fcce53585261e5fd183b26aee796c74286e0f0be4bfcb713494d946a9a9336e33d66eeca73e44f3b82ea4dad279dc536fd0c7e6b3741fbe8fa75070a53f39ffd)))))))))))
(br 114
(br 204
(br 202
(pk 7 16 0x19673bc97e2fde4178917b9f21ce81d4f87b2cc5f4bf9b335ad04b2de53657e35bb1cbc8e45ad471ad181c5ad6f3cb2dad471b56446a1c8b2dad1da71bb11cb292a256e33efb9e17ecb06cff80b9df619bd3e25d9472fc6209132ea35f66bfe5797f460b124a8edad47cf7f8cab8beb5abbed)
(br 101
(pk 7 15 0x3b4d12d1d6b85fa95af6c32d36bf278d6ed5e0726fea42d76c49ebfcf3fe16cb2b24883ce98a3df4107a5f49cff867d0a72cbf474191c1446bfdf06f96167e6820f3cf584256bfe7f8fa2fddd1d71b4382dfcf4a904cb7d20a7931b4713be35ed)
(br 196
(pk 6 13 0x2713789d5a097e0791cde62cbe77f96fa5fa0cd6b409d38a0a3b789cf0b050161279e69ae077ac3c253cf3de5fa6c3)
(br 198
(pk 7 15 0x418dc3b3febdbba934345e83107ac9e8be392472997648bc8ff789a231d5b869394c4d99a26b74b80c3c1fa35272c6f1baf64f1235cf13476cfde26c3d9e9aef25f9fd3a6248712f5b97accb0bbc9e6680dcefa07aecbf1919609dab8e74df435299bc6b1d5ecf4103d1c063a6facf2fedb1)
(pk 6 14 0x12a3b4da3bfa7fdf44aafd35c1e4a69bd4e241bcb0051c3b5b474f2fc94d4be4d11cbd859217d3c2e24bcb79bd915ec6a6ad0cbf8efa0baed345b5074268d5b3a6f2bda3beb1cf)))))
(br 72
(br 91
(pk 6 14 0x1e6de7f9713fdc2f6f0b6795979e361284dc6f7a781fa4160be364771b4f697907b107fb4afe8fba332fde47f896b2d4bf79a383)
(br 76
(pk 6 11 0x19ea36f1442974a3731e7d252fdbd483e8de9d854c2b7891997e159eb087a2ff7a5d62559eeea8c69d68734fa613ea3a8c57b09f59e163ea99ac4c25ae15f3b0d1ef13)
(br 196
(pk 6 12 0x36d41e359ba1ea293d18c549ea22f3d84cf4d079ad4527a361521f506661e1d09179fbcbf28c51999f4928f7c70ba1)
(pk 7 17 0x30a8855b1e361d79ea309f9e2540535467d318e9aed20f2385a9a16b187a1766cf3e8d5463efce263e83d465b51624a81f27615205bbdbba0f5187a22a93fce07858996a51ac649c3b5ea4f1d2b496a2adb0eb24dfa7ce56b7ec71f7c91ce8284c1fb6e94d2f9dbedbdb1ce4b0e7ef))))
(br 60
(br 101
(br 116
(pk 2 2 0x37c3)
(br 70
(pk 5 9 0x1c689d1c428690c4a1a0f1dde9a293104a68aebeec3b4d0f02dd9be841f0da30b)
(br 52
(pk 6 13 0xf628afd0dac5faa3daeec16f1daf4c2cf60f52255acbb4111883ac9532e95a02f6e2d0a838f2540e79764a95e0f2b783f6de948d06d563addf7b297a6f7ebf33cbf07c9e5)
(br 202
(pk 5 10 0x1652624725bd7eed10ebfc5463ca4c563a1ccf546a28d37e57e7a1afd91)
(br 198
(pk 6 16 0x5ade9bb75f9d3bb02a9d45b7498ef6db80a541bb29ca205880297ddef4f089e19c95e9b770e16ed75fa0eb3af6b28a508d04f6a4a256b783888535051fba0f)
(pk 7 14 0x17e07c385a4ca49e1e98f0ade945d8a417bf75e0fc7976e34be0367c6ed9516e89d7e6616cb414d07c31e73b589c25ffb2fbafbb0b3b4e449118a3f394859bac5423517202518d37e76b2a4a97689dca35453d91cf))))))
(br 103
(br 91
(pk 5 13 0x4bb2163a56a18b28e3d35c493927a380e8c179e0195aed6d079b735b6e03a34383)
(pk 7 13 0xb5df694a535841e2fdaf798f5383d1d88e8bb7910f493683e18de13808da324f237ce4729d7e0f17fac4212a435afc99af8f07376a75f83d0607818bf3911a93e74f17f1d8d180ae54ebf2788d7cc58ddda3a964a142e6b77bf6b05eef667a7c6354d768df431cdbd928458dd36b6e4adf2fcf))
(br 99
(br 222
(pk 6 12 0x17e05be63e605a052f15b7c7dd9f60b8f8e47030c346728e230b5feb36e1461bb6b6dd7f360f)
(pk 7 17 0x1769e5db6ea223e3d0d7e2bd458684c2db95a5216a2c8b3086a376db92a234f65e78f9c46bf00146cb91c22d374ad6df1e57a1ddd183ddd0cc2e020fc54b8cc1faf1e1b7614301dda7a083d96eedf318452b52e32a28ffe7de07776236ddbeb74100bd192726776165387f1c78e5ebf7741e0d504ad25f6f664fed9b))
(br 112
(pk 0 0 0x0)
(br 97
(pk 7 17 0xde3cab701b112af31ade53fcebf29c3d6b12ad64b7f913e7006d6f192de0f6a71192dfd945444ede2489c78c6a164b7b2279a15fe58c2826446adfd94bc15e311b3c6236dd84951da5e9f3615e86d6d192adbbcac6da0958de43da30bee83c58d7ecb043bc6c336f9cd668cccab78a6d3e711a0ebcfed1c61e8da9b07c31afe71e344e8f36b184a9a383)
(pk 5 10 0x9a468ea5dc89b4066f01abc6c3358af6cd93704de319b4bbd365b5a0d1b3))))))
(br 202
(br 194
(pk 0 0 0x0)
(br 48
(pk 7 17 0xf2c7cd0de9b5b617659bbadd2b23eb7a4e9b41a1c6a53a0dbd4d6e1f4867c07461a84aaede6373c25e47d9a3ee79bd7f463ebcbaf078ddbd48a147a3288e9988f3c4a6e0595e7dcf3107f5f3f943d2ec239acf5e4bb23aef2b3d797c63ebc8fba68c4f890985afc3376c88de44b3dcf36a1ea2f774d45fd08fa0f3cdfe03cb19)
(pk 7 23 0x8ed342f26d05ad6b28ec05763d3a69aef28e533cd0e799ea3126d79798af26c51e7c789508d42276576a9b2ded28772fe6352b2cddd368da6266f2cb299912b6ba5dd9a3350bcc9a67a89db46d71c182c696e9798d8ac9d3b5dcbea0c7d2b22ed26fa1032eb9666d4d65c69e6ff284259b2eec09a360c0c031b5dd1882f199a97808e31aa27333492f22ee7a30f)))
(br 186
(br 48
(br 103
(pk 4 9 0x59f6d72fd1193e84014a069774623353e3)
(pk 7 16 0x1445a39872c8d2d595105d9c79f708eef077c858619a1ebc682976f4a2368c95bc48988cc3d7cd8a375e373c9aabd444606b5bf93fdf58f620b28c0a6d3544e98e999f4ebd44171da1a8a54d6f176a14d1dc7a1a890d76deff255f1c128bba515fa394e7d51d251433ed1e58ff3e30dfd27022d19cd1be3cfa424d3e319c70bda3a8e0bfc8c3d9f))
(pk 6 12 0x27a8d2689f1e311248af9cd70b5dfb949f245bd46119f72a363d085aa5dd78df1e0a9f699b31e489ffd95f334a7c8c2d6f0fda47d73aec7d97897ff6d1b41ed4e371e89f9))
(br 198
(br 118
(pk 4 8 0x6f09a6b98b2ddd0821af6bf8371)
(br 48
(br 196
(pk 6 13 0x5d96809f4667d9a07b08cc8df393f8f3ead95ec456e03412d42d70efdc799633f3ef36e0bb2faf43f099f66997c97c795ec497250b82f07bc13251e8ccd8e9bd33e83b44e7ccf3c549)
(br 161
(pk 6 11 0xbf32d04bf4fc7195d8274a0c6e0324e37299fc7906d26f1a83e7c26479b57856ff7f1a87a380cbfb611a136eada6c2ecd3e037d)
(pk 7 15 0x28423455b6e826833e8fa6aa7adc3c3d28594fb9602f854e1e7a796a45d96a35adc3d01a0b2c2d5a40f166f91070efd2fc4ad2973e9e44fe7de0fb4e5fa143cb51f5288e2f6c690a938787a3ee5923c9f57a73cd12c2f3ce128d3cd0626ebe6c41c394e65fb4d6f77b0043c3d6f1921e0887760f3ee5edc3a707271d319e58cb7885041e93a99f)))
(br 108
(br 112
(pk 2 3 0x77f439f)
(br 196
(pk 7 14 0x4faedbd99b43a6fad23393508fad21cb3936fccd617439d8df1518535f536de82d3efcf98c29f6f3e6b1a6d0634060f9a3407372c4984bb952cf157f30188e6dc541b77f14c274225d778a9b5dd01cd830066dc55da8fd3bf8a1123f7152b29325eefecbd2f3)
(br 70
(pk 5 9 0x558c612634129a4d48a946cf9b49a6e2d8e8b93e3bbf39b)
(br 188
(pk 5 10 0x610ab192f2cb11792a0ad859b25db4499e9)
(br 194
(pk 6 12 0x123e9bd139f309ccc3f1272529d2829a4625f50a5ced926c5ed6be99e3d63790cf2e6c657d9f)
(pk 7 15 0x27c5b38a5ed580d263939106d2638cf7e0325e392bcc5efb342535047c689e85e472fe6d29a47129ad3e9a9090ba6c38318bcaca4f29ab31c6cf41b1da8944e9be9b300d06de673a3543a425bd964c079623c5ef2720caa18d018f1789a0098a5edfd0e7ced71280bed352f1acc5ec174d66e7797d17ddd0138cba719e74bef2793b4bc6bad))))))
(pk 6 11 0xcad2134f9f47e674c314fb2afda47229b694f84db6ec64249158dbd94e9a68cc70ca3f9))))
(br 194
(pk 6 14 0x1348fbc9a66cb0b47791304eebc241697cff4d7c60a9a4d41035f8db49b0e5ba124cdd120de59345a32e685baf4112cbdb7eff8ed1dfe21c90b24d368365a1d066b30f)
(br 228
(pk 6 12 0xb96cae30f472be6812d7e17de29c3d2edb886c817bed636dc3cbf73cdc7934af13e57b0cd2fd778f5ebceac9a11e6896af7fc3c1e97e8d8ed9abb0f4bf26c7c7bcb1)
(pk 7 13 0x46c34279c17340b44e5dbcebf4d821e867be9895fa4d7b96f21223926f821ea5f4d7c60ef794859760aa0caf05c941a695216615dd39234e7acb963fe4b2c3b57b1ef30e29122585850b8ad94165e7b8f30c3cd0f)))))))))
(br 198
(br 112
(pk 4 8 0x49ccef10364e7aef203)
(br 184
(br 101
(pk 6 10 0x5df697a69d41c0b0e2b1b99bec2e464bc74cbf3494234d3341c5e6c2b9d1b928503cce9ab39a0a3a533910241c46662f8f)
(br 91
(pk 7 17 0x3aeeecaf202717b1aef8adfa3a5b2b098bd416e3bbf69d866814754e355ecd332b9ccbc09d2f2bc57a0b7dfaff0769ac2634eb6830ce6989dfb0b23b110da068ecc69de5bc78e92b409ccc6ec217ddc5760da46eff2b9d17238a5)
(pk 7 15 0xba5eda3a3b04197a76556db4774a0ccc3a3b09a832eb6dba452db60d2225f783a592b49eb0a9e68c2f7fbd5d255381379b4de04666e577fbec6d11134ff3130b6db4ba9c945f1e3ec6fa584ad2304c1d0a7974c5bcdd28346f9)))
(br 202
(br 210
(pk 7 14 0xc53ee360319c1b7cbada79cff17735da9760bc751386d794b8b8dc74f6f9746f216f35764d3a220bb784413806fbf8d4b5d98e31e3a6d9b6f0a29253d88e5e21e6846974bcb42ca1e9ca5899e8ed0e3a7fb6ce9)
(br 197
(pk 6 14 0x1b58576d7352dcd65782f764c4bb35905e23764cde45c1f5e79a173688bfe7fde40862de7d08cd21cdfb5adb2f)
(br 188
(pk 5 11 0x4d2901250092c689d24ba360c9f41b79d32b48a20c76699f9)
(br 70
(pk 5 9 0x11336fe4b9d301bc92e2cd14c06177f8843a7341b6d)
(pk 7 18 0x665b59affbb236cbc05f49a24791a178576366fcc40b95b3d1d09d0f341197a710ce6d9bab337d091793312cfa4f986de6dbd86684bb2c2dfab04e9cb4fa5c6937e9f9a236d4e226dbe6b0bfeecb569f368fc0ba5bc56174bb18d25c9fd625cc66a36538a5e2e2137eac66d033a644ecc6d296f36ce9238da020162dfa4ce35fe3fda52f13ad)))))
(br 200
(br 101
(pk 5 8 0x3e9b90d770edab188c0241958a1bbf6cb4d1375be9d)
(br 188
(pk 5 10 0x4f984a5cda83c78c795c7cd36da2bb63a63cee574d9b4579)
(pk 7 18 0x2d85738cf5b6e4a1da39ad33d6798d6c2fa6ea585c90914dcd3a63b23b9118619842607179ced68080337e868e29bb69709c188db49b657902cdb58e9b76b4ba980de5f72c7d0a3a1ad7d3cd4c91418515926d0188c83f2ee235b4db9273b5a26d63142e83a5de4423b07ab11c061ab934b62301d66b413a4d614bc469b374382b7d269f4471c89d98bb1)))
(br 124
(pk 7 14 0x49cc5b949e2ee99e2a3365089ec78bcce856f813c1884cabeca46e315789f51aec97ecd13056cd798e50679cda4ce81d9ba5066fcd8a0dd7714a46e9709b6c85dc1b4cdc1c8d2fd149b652674ca80a4c55de5ef)
(br 91
(br 99
(pk 4 7 0x9f176dc263b2f5ac7b0ddd725be57a7)
(br 177
(pk 6 11 0x9abb1853efa56532b5ac31a74fb30f18e7ee9b5ae698e92969f1ad5d4bd5a0da0db6d934cc9f299feadeb6a3fc5265789ce2a3dcd799d)
(pk 7 13 0x2d3be549c2b5234896fd385a59bf35320e136b6fef17a489beeba1c58329c6ede2f5ae9caddfba43f4719cfd72b17ad7a58f531cec29f65ad8dcc5f668bd46d3b09ad960543b7eda36c18da358aa774d85adeeef9d93eb66ff5cd655a2f69f494e5e4d6fd37d06dd2b8cbbf4596f95f2c622d295688753b1296bada905bb7ca45a9791c5bc294cd799d)))
(br 101
(pk 7 14 0x6f3ae82d637b5d966f61316585ce9a45b483bae56853323298cc6e9f56dad0725de3e9b89adf8b86ea6298dd4e3c56a6b08876ac5aad0bbed84f985229dbd69785ccb7f926836514df5883ffb21b7e6e3ce866573a009f346beb58842f63)
(br 76
(pk 6 13 0x12d394b097e88475acdb207656cdd25312c2694a9100817a77d471d6b308a308a4d8c623112ca9b8855b803bc42caaba94616e8ad78f11cc535ada42b323)
(br 161
(pk 6 12 0x1fe21dbad22b6e56b08ea9c972936a9c9753a456312c3bf46b693a971ade75d29104ea9dad2e2e4ba4edec26f8f14d06d26d23)
(br 157
(pk 4 8 0x21ccda5275eb59f45)
(br 135
(pk 5 8 0x20b568d87158a50e177769c5b4710a8d1be9616d)
(br 201
(pk 7 20 0x6d5e824cdd96ae9d5d6f252b638b453a5db65e2d929ba5ff64b9b708097a370ae83bb3e8452f06ed8cda490dc492ea74a3376c9cef1b6ee29ae2977f8b839c676d7d6949e9dbca7c236abb2f346fb48dd055bdb210fb3402ff1155fa1f5a5cdb3a0e5bad7bc74ceae8b7bd5d1d02dc5)
(pk 7 17 0x6b097cf1eb655075b18a9984e83934e1dec4d3b7adf5cdd378b4a42d296f09d5d372ba1c84f4eb683a56103c682c2db4e83b7c6aba791575bd84a506d8579e3134fac6d3e96c0ca6ae9b8228e6657694a2e20a974eb63741908e48a9d01704e8e283add2d047dfe9c445ada0da975c57b9a36a5e67b361be90c22ae0ba390b0926743b0691)))))))))))))
(br 202
(pk 7 16 0x93dfced971b39d4de44212a7317bf69076bb75fb2e94dbf721d299ce37058babe11c39a59c4388789fc8451e68e507849a72e7622be4d92b5e926e0cc78bcd328d40a9284d2fa72f789acb14e73e25e6122eedf19061ed4b24b17b5b4921e76b62a37f6b3b8ba6179f1f6affef1daeb109cdfe1b59f135bc7d3ba0c430edf8bdb4df9987f887b51d34bb5b3d10c5ecb3995c3)
(br 94
(br 180
(pk 7 15 0x65452b4da9779de1ff6d37446d5c3338212a49436cb95a23108e9686d375da9de189fb1b5040b82f8fdece682e0eadb39a25bc0aabe292cd98f39d1a7f9351a8739eba9b25e4c4b1)
(br 161
(pk 5 13 0x1bb2d1c2b78c7ad8e82d7536a79a051d43b3d38ca73da5e6e5aec97c4b3)
(br 181
(pk 5 11 0x255b4da0fbcdeda00b9b71cd662317042ffc31196baf2692a3b09c389)
(pk 7 15 0x23b31218f47a70b76de438968ede7786da0a3a4b36330a0bb7b6d7ca70a3b9b779bd4e3b0dfcdfe00b74d92a5c2e9b778937bff2c24f3bc74936f4112cf467b139b5763f4267f892d12dbf26cda241567a8eee41d9ec38591d2bc1535af68ec7ad81746cb1e3d9d0a4b3644e48841741dac0b36a8bcd69d9cd))))
(br 194
(br 116
(pk 6 17 0x264d1df65d78770e3792cc23b3bf644abee1cdee725e5aae1b8ee9a8ede374125b9ddbd7cd632551fff947deb8ed7295cefac3effc0c836fc82373bbcccb262311)
(br 101
(pk 5 9 0xff9067d15263fe3e8a4a4c57333e92bff78ff4199b289fb1e66624fb9633193ecd)
(pk 7 17 0x1d796eab7de1bb361324e6670ec3b610129c29224a9cedfdac92e241bbae9bcb2252d37c425ff474d7f9dae5be8ed5ffeea0d765b0471ab65929c91d6bb2475e28e99ce63592929afa0fa4ffd9cd8884d87cf3d47199a1bfbaf9b0992eef307668299c91fe25ad1139c98560e896b7acfac24aff04c94ce7dcb57)))
(br 182
(br 210
(br 76
(pk 6 12 0x6e4af7e5699136adf3905c33f68750e5782aa734537381d539a5ac41475da9ac9c657859b3e2bdda85792b8af36612ed2fd64d61536f2172b9e72ce3f789)
(pk 7 14 0x379be1c25bb53a20d954ddc7386fff1dda3994e3110a0352706499474393b26250644f2e63d3e2318f4d9d08a9d0fda8312a734c2de3b7dbfe657726d4e0aaef0bca7721a99dbcc7cb8511c9a0e6d7cde3a08b7e63cd6b7e508bbab8df3766dc2f26e0d178217f9))
(pk 7 13 0x149285c069c4392ed3852fec55bf02ed69372240bac974b8fde24d8449c9cd4ea6c446eff229defce75305352e33fc4c9873ef12a77910f6b3437efa721453620e21cb7e7394f78dfb8d8ecd791bdcbba4d7f898d9b097746fd9785e0505885e8dde6253724d930ff93739f))
(br 210
(pk 7 14 0x1052f077ac4497785f31538de62ee2161538c5cf28e72627d6d1a4aa7171dd7c2bcedf64aa5e6139c44877db7994a77dd7c5d2fbb1ab08896fb05c26b68d0a95afbb98f3bbec764aa5e37eb18847697dd8517c6fd6c76d0766297d7c2b11470da15bc76be1588a3eb250c5cd4dfe3698b783637e439bf6d1912bbbcb)
(pk 6 10 0xa7724da981701c2defb53d7c0ac475bd1791782ee7fecbbb37814d5aefba7fef2b39c39d38aef78a710eb5b728742a9ce75f11)))))))))))
(vacT 82))))))
(vacT 160))))))))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, true)] (rootF 4) :=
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
(vacF 78)
(brp 80
(vacF 80)
(brp 82
(vacF 82)
(brp 184
(vacF 184)
(brp 86
(vacF 86)
(brp 88
(up (br 114
(br 116
(br 194
(pk 6 12 0x21a036546b3d92606010fbff4717886c5ea1ad949c01b5e00c4b4bdac87dafa34d679ff25753cefc6a30b412fad2fc6d7d086dc7cdfead344c34c6833f)
(pk 7 13 0x1947e65b93ab7d2821bd34f3cfc8db5e3f5040fdaf4117c7c9f87feedaf41752c891af3fdf43e7fcffa3665596030f9a8fe8c27e3e98e87487d17c7d38daf50ab6426cc7179ff347cc54037d0f9d938dff0ec04d4ab1fd1c34ff9c6bb1a4e47d770d83))
(br 76
(pk 7 13 0x252984a94fadeaec62255b8a50bfa35285fd76a86ea1e98cdea11d7faef582647af464061dd6149fb7e34a2bb23e182b7d1a532fe035e8f737061f983a1228f6bd665fe1c0d50829ba3bbf49a48f29e8ca6350bf92a47ff4ac69d636f84289948ad4bb4b6e8fde34b1ecd0d23ca623ca656c44199a27ad99b7d)
(br 91
(pk 7 15 0x7b84c64c52fa36799ab725048fe7228cdd49d3d438d66fb99b15d651851cd39f733d6adcf6036d99e8639086566be8e2f37f352f03dbfbd619c9fc9e1fc06074640d0eaca8b79a6253c30567fea3e0afebdc9f7a438fe18d9e1f279fec443f73fe6bab3827d)
(br 92
(pk 7 11 0x3fbb215fd1ecd65fc7ea1d426b23d4fb8940d1ad1bee1325279fe4e6b36e7b192d45acb89ea58a8a8feeb2509853fd47e93fa238ff4acbfc29d25fc3952dfc467b1848f11af9fbb4eb01f5)
(pk 7 16 0x4f49e79ab498f2fe1c75bbfe536bf727b153de18dd56e7beb19805ad2fe78d5ed67b0ddf72aeda187ea1cda33fe43ec8fe5651bff0d0e312f33141ea51ffdc9f9e2864c8f7e32bcf19568687464e5064f1fd1efdfbb)))))
(br 116
(pk 7 19 0x43486baa7e031f00c0efe2f76cd754787a211f62acf692a95a83a7c428a8893c6bd8a99c56464ce11e33bd1b1af610ccd75114fc32063ecfbd095d62f3d836ba4640a85f0b1a366af4c23fcc9f11e4aebb4f6864efe11679a9f8f8a190a2b652e93ecff3e341a1a43a0cc884063ecf27c3)
(br 90
(br 76
(pk 6 16 0x5e81ba42aec2d99ccce0ce67fd399a734fc649fc33113f167c337f55fd42c7f603d23214167ce6ff0b135afdf1f)
(br 196
(br 188
(pk 0 0 0x0)
(br 118
(pk 4 7 0x334ff885a4a478f6bd1f19)
(br 179
(pk 5 14 0x7c331fa6bdfd437b5843fe2373a94cf15b0fcfd53983e13a4519)
(br 186
(pk 6 12 0x2a82f1e9b739cc39add123c28e765f334da974e163e24466150d39a7c33aaa73985c79220fa1ad857f48fc748ce8c733af88589bf147b7853a91b1)
(pk 7 13 0x58c46fead91f4432fa97da87d5a69c25cc66d203399872fb12d714b614b7fcd7a9a322c29adc9dda28ca666a51ede140b8b29b668687fa9a428e6164f0c37aaa6a9b4b30f884e63987dd4918687429cf0dd311)))))
(br 176
(br 94
(pk 6 11 0x29ea8328cae67543f4d792de04e8ad9da533a4adee99d47bd11f16bb03a73e6d44888a0dcdba8c2e8f0a2df54fbedd311a7)
(pk 7 16 0x862bafbb299c02715447edbaa891f19d8a9980cf7331918e1d183e6ad98ccdec3e8f2b86709ad91e4b54f733cf89a22b9552dc15123e510fc4aab7bea0fd38ae97a7c9ff7094a4f88fb195c27c6a853751f33079e8b71677fdcea9e8cf9caedf32a199964943913943fee28a7751f2ba274332223dce9e78fe0a7bfee57a3bb))
(br 106
(pk 7 15 0x5186432bb2a8d8a9994c6687573c9f11e6ea7d57c462a2beb50ccfc4a6a46d4739998b152b2ed3b4aefb435512f7522b9b51e90d315a32bb3cd68f8aac2951d3cbf0c89ca5987531b5acb71af1ab65f3b2739c952c9a5ee5733171911)
(br 198
(pk 6 14 0x9e577b86771b33430ce294d54ef3c7f165d999e2bb4784b085958c4ef9d34fd1538cf74de2722436ba44f4e9c31464441c8fdbc4486485f1f35e07c91fa6762a9b26663)
(br 44
(pk 6 12 0xafb39d502b3624aa711053736f7891e11570f83c51f55bc2ad88e92788d1526112b94d6dda1f05323c0b788e99fcf)
(br 180
(pk 7 15 0x14c3091f2b824e633192bcfc7bdab2926ca5327d9b795f3c0e6d7a98c95fb5293365378965b64542b937e2a0116b09ba78ce6832b944515391f2dce75536c4a223ca5c95544aef723f3e7c521f25bc4f45ac2deb6b5c5f1)
(pk 6 13 0x195ee19e7d0c8f45e937695dee28e623c9e79c48f425c8a21e98c57f45b29926bff990c2f9c94c3dca3f9af7b528db0caf77333998ab73e337699d1e27bdcdb5862d9aa9e78b))))))))
(br 102
(br 188
(br 198
(br 176
(pk 6 12 0xb7265334a08c94c37e48a4c6685059c4420c46a8ce3cb19bf4199c67827e82b3e34f82b260e8d37ed22a8944e8cc3)
(pk 7 16 0x9f0fd26332794dbe163d13c4fb14363c0bc52aa3c2f95ba0e7380db8d95922d2293c156f2f8aa570df6159cefb113b07627bdfc23be670ec22564b0b926b23c6f85bfea127d9dbf06d1a66d228b7042e88560da7849bea283949f12110b6946afe124895c3cf))
(br 182
(pk 6 11 0x7bb722753164486b985e936928b1ed6011ac89abad4c9e930dfef8a4fb59cc9e144e90bcf)
(br 194
(pk 7 16 0x117899a2d749a5de721dc6cdf94cd2fe7319a10df95e27244f3c10ff92b0e2d146f6168f0889e1b3b653e82aa0b4fdbd8486c7f9a5603f4fa7edf83689f7c4b4824504b5aac99f7d07299473889f1b4afe126fc9f69a252b7342459944a4dbedb93ce62682a284546c6c02ecb9cac089ac7b12c6e56c38ee529278a49e56168fcf)
(br 178
(pk 6 13 0x595b517dc1552b3f191e4f0d75529a7e3ed2f8fd7ff7c148f1124aaa24f35a12e667142b339cd3f6f6ffe783f504decacf8e69be1b)
(br 186
(br 118
(pk 5 9 0xdfd8d95b286a6706c7e1bf2b52d2a254b43dbfec78169)
(br 105
(pk 4 9 0xce0d96b95995a4a6a24112cf342ca53f)
(pk 7 18 0x1a41c8badfc2b2363988a6a557437e233f3ec37ac0ba0def845043ffbe49c99e4c24e419173be5653f0bae667ca1cf7d0405e19f7dda3fca135bf58dbfe02adc2305fbf261bf1d82fae58d8edba3f49d2abb3e3b517abb954bb7d7e875fb491daebced341125033e4db9c68bf44a3748a044e6ed9f7fca66919c456e085d1194557)))
(pk 1 1 0x53))))))
(br 198
(br 180
(br 106
(pk 7 14 0x871a8627fb18591aa1daf120c8e86b892b699a24cdab4a1c6a245a46a876bc49634389245a66afe359cefea6d53747544b187c7f4d9731e9f4d374466d496e2534761e183e39d55ac4b570ecc3a822fe8208c3fbf0fec4a9)
(br 91
(pk 6 14 0xfd1650c2b550fc7fcf1c99557c4338fcb5ec7d74bc3e76b32f8ab248a0bbf1f3469d0e758efd899e7e68c43d67be8a63375cc47f149)
(br 101
(pk 7 15 0x53e8ce627d1ee78ca5fc08ca291e5233bef14109612d863f4e424e5ad19f3cd68b6a93e3c4ba8d12b1b151660a62d79acfa67120c9fa7d65f33b16e0b84202c3f7f27a33c3c34171636efcb1c6c35883b65f1199eb3133e7cd)
(pk 7 14 0x21eb23d2ea2671b80b49c8f16b41a7b631fc142590cfe4b705343ab959c5919edf5ed50bafae1d8511b08b3368493c4fa320139aa172ab7c91fa3f9af58cc2fb58c5325d7d89ea1b63aa266b1))))
(br 176
(br 92
(pk 6 13 0x6647ad805a1cac9866bd94fea7c7c243e978d691462b6653394cac2e88cadfc35ccc2da446fef5)
(pk 7 20 0x11b2eb6143271ad850cad855fcfd08faa9f159f4c2b3ad45fd4ff535b28552e1e18a6aa830ff3efbdbe96bb581ae4235275b3ae6e9d84c5247216df4ddc21341c9ae83f3a3e8139c891f9b24ec63163c610f5f7599e7c256347baa886b2b775cfa6e8d72451b91e3aa23293146c627a8dd3e922479e70bf421f1d50723f58ea899e7e19d748b))
(br 106
(pk 6 12 0xb4b6052e25c31fc2973a5d98b64bd6468c52ed231872957b5adb5e43191d8b1f62619c6c7c1b07f0bfd9883aa3f6d5ae5d31871af8858fb1dc32927c7ff10bcf2b)
(br 56
(pk 4 5 0xed4865328a5cc57fdf)
(br 186
(pk 6 10 0x4faf6182bec2e49c97a8d12cca63312d0c338a973b0d45c5a7e09789d8fe3e8fe2f9261b0970cf13e8105b92b)
(pk 7 18 0x1f34c10b02c7c3607daf0b660fc1f66f3875e0bdab1507127251507436f85cd66b4b749c5279076149a1b2d649fed923e1958f998a6ad0d6575437d06d2cb0f5936b1b58f817c2cfd6206c964302299c3f8b23bb605f4f988a6747a27163142c3e56b094d3f67049))))))
(br 94
(pk 7 16 0x1c6febd365337519cd27994e42ea2f3593cdfadfd8ed7deb4de24281acd2e4ffee786302a6652ca9cc9ff1ea19bf18fe2950b9319e3d588662c82a5739f539c78156ddd4c55437b2b98a7ae7cf1ac216b1f93d58eaba8b22aa894e1aea4887c439d60a859e79b751873f3420c31fce4e754867378f51b78616a19fe7cdb82e3fb9f3fec48889e725fd34591b)
(br 176
(br 106
(pk 6 18 0x7f40d86becabafedae11f445949ae7cecd8c3e2618377c6187dfd86bb42d7aa8388d2e83aca4fe565158daba5743e237f6085e78b5c48f95d9e0b30e1f130cbd5744a911)
(br 119
(pk 7 14 0xa59587d42068d47393d110441ef648f57809c9e8899547929ec089adb0ce662293bc4cf7646a0999abd0f6f3e13e2cd088d7430cb7db85c3f3336e5906f7b71fe7ce731330fabc310567c514baa7b2977b0e49df38b)
(br 92
(pk 7 13 0x3608e7822dec4b17a0c12c459994426fe8f5b1fd0362e18563e1c83624acd6671f1f82de26733f7d3f9f01b52c138b4578271f2bb182feed67b7b33959fc0fcf38f982752cad3f0ac3f52daca7e3f0e07e1f432c6865a0aeb16444242d0e4f92bb52f1acc5)
(br 186
(pk 7 14 0xac8505f4c7f39438bc726b33cf8cc90accee300de15b33c9a6de25a16a7e19acdd358fc273082debe8b2846e75c46c255df25e2550ac412722bc46e7d9b197c47d2b87555271096d4c42b3edb888022c42231d290c42a10edca4452e8f)
(br 178
(pk 4 7 0x323ecb84ca69e88f29a967d8739)
(br 194
(pk 6 12 0x17cd2656df23c04f42220448f2b126b4b99c594d8c4bc958ca4b256fb72c62ca1cc81465be8391e3af1096f8fb6e2c0543b7d96c393d119f)
(pk 7 20 0x442cca871e1653ebec5a09f7813161f43d4b704e2d160a8a5338c93c6c63a3eb2a720c8881b630b4139c8868a48b9b02dd9d64223ec59af07ef1112d21a3f41797cce4aabced71cf822720dac69fdf19c8f5b10d2d4f8841535eb1d0d521c5647adedc7c4f8adb88f5b163aa9f7d1ceb18b2db9adb79ff16f88b3)))))))
(br 106
(br 85
(pk 5 9 0x1aeac11642c040ec1190bf9c97ec36e3eebc10b0a89)
(br 180
(pk 7 14 0x189c67e9943b04916bce6356356bd0e35e86922d58d79c8a1a48b570ee6247caecf3af0b2ed756c78e79e026ac596780ce24988ce66d44997c9516bb507c466e9575af7ed8f2b8b201255ace74e273cf130f0c39ac63ecf655544e1cc5944e2619550c48fb28151668c3b3)
(br 182
(pk 3 5 0xf135e4be511635)
(pk 7 17 0xca3dabdac1ee185f875b14473a5cae335d4995d3cf0496d706c5a17b8d388b4150b07cac928da82a39c3858742d2a0fc0a27fb12afb6af1e5b6fa0e4c32b02f5a0bad6890d42dcc73410d9db2ae560efb2319d911baf788e602232b95c1288b8628ff4946a3e06bc376a5717b44587e1f3ca243194f9bacaa3d90c87d443b0fa8dae23871adbefe8761cac871f827f))))
(br 180
(br 91
(pk 6 9 0x2d15b0806b9d58e60b61c65cb110d0e06c13ee785a47ad8c9cccf7dfb02cf8fe0a3d6dce672941ba5ac22b149)
(br 186
(pk 7 13 0x2711faaaba2543f3104e047d2b04b6ed68fd17af5da8495a25875ad1654816604a7a259bdb6e095543b3a4edb85413810e69e892b861cca6350133aaaea84487386ca2a5089ce5947fabad1e7398986e7)
(br 92
(pk 5 9 0xa43f92f78c394d5288528852b38c79c3f656bcaa0252cc3f4fe579f)
(br 181
(pk 7 12 0x3d3bd91e7d1912e809c625d0139c3f6bc57544855193f5c890e6aeb4fe3983f39bce0226183eb187e5297809cab83ef8887e35d3ce78b595dc8907c15436b1d1fe1195daeb45b531085e7359ccf3b9125a5512a294094f61819f)
(br 201
(pk 5 9 0xdf8c63e76fc11e56f92f186721077d3912f951f42f166433957)
(pk 7 15 0xe8e32d39c39ce742f38cdbef12b8fe52e443158a5332ad91e146318517beaba71b47b313ec25fcdd2b44625452d0ed2dc085908cdd96ee739c3a124dbbf19c890e55d12d79fc3503599e266261a1212e46149d9b5b42399cf89680a8b5af04e8712660432534b999cc4873611f47a3f3919576854b1))))))
(br 56
(pk 3 7 0x499c9cca61fdf4d9)
(br 178
(pk 7 16 0x3785fd546393299fae4fa867f4ac9ff76bc4c65217f7695d53aa47ad83f5be2ebfe1f3ff0e283eff8fd29a6cb8c6f671bc4533b287310345513f5c8483e245f399bfcf3386f602796e05e3e6b0a8a6723d6cad017b1e96f861958560d99c4f040d9)
(br 182
(pk 5 11 0x1213cc66be08b1a8a69b238ca652a172f4c153ea20f8e91ea305da94c6a2d3fcf)
(br 194
(pk 7 15 0x11e17c31b7c2fafe0084dacd77b84bf8138b402e70b5c6290693014f23c438c8a7e831f0104e39cb4d617fd328b7b20a8a0a7399d1f04ac44ef12b09e2087db6a71ef8b0ba6ddacdf14ae7c2788ce794567f5be1ae6f9ccad915085637d7cd9120d08a479269e2c922f4baf98e62fce7c3fe33fcf)
(br 186
(br 68
(pk 6 11 0xa9b015148f9f6f27827a6dccae3596f61f2b8be56a69314c09fad2b5352dcd26e422f732b9f8e62d7d)
(br 92
(pk 6 13 0xd9dfd9102dc8c8efa984bfedf71b33e50aca622f737fcae4f71b125fe6c8be11e4f89d968432239a8ef98c2fbfa3d3339ccefe12e3644ac7c39bfadecae3fa2e9dfc373f)
(pk 7 21 0x4dac39d687c49eb42f95985ce1da5e17cb4523c1ce4545248f4b8dca6db8e86f8a53ed7293ef04b5e104e532b48f316dd2ecaa893c04e2a893c084fd85c617d27a8b9a5f5d3795a4a53128955e9292725603f2b75ca67dde760be3a478ba5f361f4e649b9122835c39645be3e53d656e736f817d5a882f578c326a1393993c8f2b4a6a35d9f)))
(pk 7 16 0x2b41156c4f1b8e8cef358efc412bde2cf839cefd1a79c55b622be7e6c38c5d3ce4f93f0e0d9594d527e4be1749e1914fd062cf88a92ddda28363d82eb5beb88f27829294c8f2782f0291e4f6f4b773a1c62952ba1b6afae1cd1b6f93e7c612b07107d6b75d1b254995a0baf148f278be054f95a8d94c6b25f98179fa1ce7e9a85d4f95b7e1a2c9))))))))))))
(br 118
(pk 5 11 0x789e32dc2e668f4fc6455033372671bc65545a541)
(br 99
(pk 7 17 0x3fd96d63d891074bb39ba1ff7a933747b0935b5ca407d4093bf52e885bad53ac9c111ffeed9d5ad052e535d05c67216b47b7822ca82a2482dea5db23c50ffbd5b0195c65bb47e7257de649a670ce5845d5be82579b)
(br 135
(pk 6 11 0x411ed265af5195119c648287aeb2cdc2896e175bea143216bacb10b5a3c19672d56c8f1156b5b23c07da839b)
(br 122
(pk 5 12 0xcf0ca82d249680db3ea3467ae996b68d2bcd8fb4b)
(br 81
(pk 6 17 0x19d04dd2b5634b9c69b16bf56f6569314b82c4f1b77ed67db582a64322e211e2d344fa32a4b667287488f0cc3d8c526d46348e2320ab28faf119dfa1dfd54bd8c429b37)
(br 112
(pk 5 9 0xfa14ffdeb1a9c58d4ff68f13f76a9a37cb750a8e4d6860353a3c6e8d9b)
(br 117
(pk 6 16 0x154b52ab4b7879116a178b2d1c4952d6a6ea35f4b5cce3aea733b2af1e5a0942e46215478d261f9d1afaca91ea2262aa87485db0cbbe678cbe678de440d9eda79b)
(pk 7 18 0xfa1fc4a54379765a6c691354315b2fdead5bc8aad11ab6785e53124c9a73aaa92a75257c412abd4aace4adb2c6fa838faf197fb09157ec494b7de9f72d372ddac39cafea629b057fdb2ad589ea6344fa2e1c88b7d6d36428f61)))))))))))))
(vacT 88)))))))))
(vacT 160))))))))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube3 : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, false), (188, true)] (rootF 4) :=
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
(vacF 78)
(brp 80
(vacF 80)
(brp 82
(vacF 82)
(brp 184
(vacF 184)
(brp 86
(vacF 86)
(brp 88
(vacF 88)
(brp 196
(vacF 196)
(brp 188
(up (br 118
(br 198
(pk 7 15 0x6fa0d501c19dbdb713ee03df866d07ed2430d782219e719559c80deed2de073691cd69dc9137fee65690385ed4e9f01f7cdb0f3ed9940c7c337ef7f1a9980e4fb99c24f701c7662258fc3355cf9ce79df7c52083b7dc32999d9e21ef87b3dfd97dff430a25fdfca532460848b39f72b)
(br 204
(pk 6 15 0xcf13f29f4dda675b833fe255f60d87e6ff8f667ca3fc30dfef9be67437757cd2be765cf82163253393dd0d9e8207)
(br 186
(br 194
(pk 5 14 0x27e3f32553ab659e93ff71b501c0636e689c4aaffe6d1959e9b5563dbb8ceb61bdf)
(pk 7 21 0x2544682669f65fdf1260e85fe9b99aefeb51c911be9fe5247dc33df0394c46cab01f485f33156e07df1ff7cba017ff354fc5ae66682df8cc0eadf7c62a67be1cccf7d7cdbf01cf4cac9cc19fff7d5baf9819fca8035e7edfb1ee7bebe61e93ec7b34a0baeeab00d5cdee1e99b7eabdf6715d75f7dc922237a45))
(pk 3 5 0x10dee83be35))))
(br 198
(br 182
(br 114
(pk 6 10 0x6f94def9e0f122ac4b4a0a1c50f7f7bfdfd0e02869966f6def707a27fef3abc0af769256302d91f336cfdfd65d437593fe97679ad36f724b38f79)
(br 124
(pk 4 8 0x259dd770f29d960f3b8080f778e1ed5)
(pk 7 17 0x690595e77089943db14167690239e0891ec5574e08b787fcefa4dd0e1e08b4822774763dd97fc044b04b111aa383cf6a7ee128d9014747d51a43c3ba9a4d9fee746122ad22c8889a27b9ab3ff270e3510e1e5580d7bbb92e914cf69053f1948969721e156670f54728446a52515085e9f713f942af2a5154487a9bbdb)))
(br 186
(pk 7 15 0xaa9fa883e386b6770b1f4845e50d413390467f279116907e41b63db4a3c1cf04ee49921eef9c846daf04ac8272224bf920e9141413558620d5b61633f9a3ee1430f5856579391e72c8d95662a8693512ad963d1e6e216a1acf67c498897add207)
(br 206
(br 200
(pk 6 13 0x194b836171b8ed57c850da0d98c719b6570caef610156d7289245713c9230603c2c28cbbfae2ca5635f7)
(br 102
(br 204
(pk 5 11 0x35bc8f68d121e47ad85510286ba2f86127db7c7cfd30f22f39323d3df536583)
(br 66
(pk 5 8 0x1eaaf793588ad95c5bf9423540f0886179e70f519be9959)
(pk 7 15 0x79775e98f394d44886c2250794199be4453f0f37dad53e268447bee89670ad56424296a9f55897c223d91be44b388a8f68d1307943c7753f4b8ab3247eb2a9eccf596d9554ba224ca6533c1d1a2ef90600d50b91b07bef1e16ba372ef237e43d00becaf253f3ce93ec591903fccd008ca5c7b7910f3406a93491153)))
(br 108
(pk 7 14 0x3a8d142add07dfe46d3cb38eb2d1a29e46e9f2980cda636cd652f2aa0902aa8f1e9bdfde45c2c85de4054b3a12aa374ba5f8c21985e761779a34176233b4fd844aa69fb3116cecc42fbf53f013e6432995e7985c3f1e617fb08e3d5c012a893e611d21296e838fd3480bec57f98e23844f9a5d1af22f0617ff16c0cce9f0a72cb17ebba799cf92b99)
(pk 5 9 0x35ecbbe9f9454eaed201b7dd3790eb2a489b4c58715))))
(br 102
(br 194
(pk 7 21 0x6cec3f008ec023f16b4878446f3b0fd2dc225629205514f4070240deba96ecac61115896078b14071951832880e08bced65a4f3ca23cca673a1d25fde0892a2ab1e737b3cc5612ab378ca45b70073d15a5d0762c1e1c0f6901ca2d282ab9f9a6b1ed1c579dad8910adacd8e6825351d3d0ecdfb2a83a5e25c38a0887b87293ede4914e2568f10f356e8d5)
(br 176
(pk 7 14 0x105421b08f02169709827f63383c2607fdcd8ce0dd5144646eaab187acef42fcbfe4db8642a1c8f0c8579690f5f6766c55a094c53a2d2513b3e1fa48079229eb8d959f602750f5444a16f0b06e259f2f84a843f4913579110666cce47988901d4db04448aabc822632e1e656941dbe28cedf6971b478e4c80f8f)
(pk 7 13 0x165300e1608f2aa3b12e0ab2294faaa0d261b05379114da3ae2df2ad9c7a07e8e1b7a61be697bd9eea87387f07468aaf7fc141bc7955a42e03db34959112ac2b03d07ad1c3d23c836d9c9)))
(br 180
(pk 7 16 0x1594d0e1464b6438a978ccd7fc7c7a4ae2271fa7c6877fcefe1fc3244ed925e8377fd21cf3602dec783fd6a4ce55db4482ca6d853e147c7a6695cd2489c80d8ab6898698abfe570f411e642ef1d8fb07c1aa58dad97b4bcb29b2bb48a6579f9a21dff3585391fb6e8f4f83da5b4494555a4ae6707a7d84aa32fe68bcc4aef38df9ada261aab)
(br 114
(pk 7 15 0x15a7cb6299afc7cd12299e706c07ff00fc88f09b2cc5556f2da1b556ac86d6f8e321da7e491d3e2428cb2c3c570c8e7380a1850515f6d0c1799621b8ae5f03ca42e1cd1b46d5790e2eac2415b54f8f0582ca5ad971fec4d4db2cdb1cd7b108dacad10d082b5a7ef20841a32d3f86f336633608523ccefc42a2874d8286dc4cb352b72369fd0cfe9)
(br 117
(pk 7 16 0x1b46eb0a7cab9a029ec14349b1c15e76f7e9e86b90d55a4fae4df20af4be6dff820ec4b2bdff82726d49f5de61cf39621a4c058f47cb1959db55ccaa840773404c5d74f44b82576ae1c8737e82a13931499d4be9)
(br 124
(pk 4 10 0x4d856bed074780907b656f36ab349b50e9)
(br 201
(pk 7 13 0x6b221a76d127fea8e95c571be6112cdc0c1a89771d226df7a4ae2eda11c590b7bf9ce93d233344db1e6cb39c499624af04e5b66e4ba3c933a0b9480c2cdecc28e69fbfaa8e9485db8305d5cf635927a1651f48ccd0fc9a6d92b8065729b62d9785984e76f0fcdb24b1ce69129bad6c0c3)
(pk 7 15 0x932aca61b90e170111b685e9093ce4702f3cf36b18dad640bcec4b01119ec830182d8323df8cae37ed24895c5b2f0fc2d6f7d8b83b473e69b11abc03cbeda0b249318a9f349e9199b6c239b6a91e9701b2c74afa4738f31d49c725c839cf051b062334aaa9c92b9ec3210bec26da7641f3039a242f495edc3))))))))))
(br 194
(br 114
(pk 6 10 0x17b06dff826bd1c49ac8dbff37b06d356cf8c4e783d693e313fbeb8b487a273c06d949412bf7)
(br 186
(pk 7 13 0x6fcee111d7df5c56de4229b3595baa2ace369b04658255af609ca22156590b7c6f206368267df08b999748a02304ef95be131cc3f245b73bb5969aa17449ad64489ea6836df2bc10b2bf7)
(br 172
(pk 5 11 0x3edaccd2bb2da474d2cb2ba901905a58a92cff9ddd7817a96c54af8f)
(br 204
(pk 7 19 0x766f32d5d35dd044822fb468f6796fa7e3dadc18dec2237eaa5cc8a7ef4e0d066904ee0d80ad84c91941ff7eb6669cc1dc1bad9df079245e6e9cd3fe98d6ff83c5af7e2d925714b86bbc83704f4d059c5008fe6f66706c37c1efbb82d43d59a168f19c26208ff36ad13799f7)
(br 180
(pk 7 16 0x26a2f869bc3d32731178ccd3987906fc6873baba4c25c47a8bc87ae17aad3f0ee259d45ae0cbdd5ca3ec1eee9b191228e5095510a7a52328f1d36e6f677879a154487b9408ae8872a4c7466690eff96cf88f07948ea1d13c1f71ee872bcd1058f3b95d0e1ef9db4c788323dbf4380caf34f72bbbcd904ab36cf8ff99dee1e74ce64e9)
(pk 7 14 0x1ff1d8364c125e3ff94515d0bde4bdbf590365a3a1c63b25b719879beecb31eae3ec9aebd3d7e343c12bb687a7ef35964b005e4ba259d92aa5e506f834f5a597b2259f195f345753f0665ff77))))))
(br 204
(br 114
(pk 4 10 0x33d1bf71bc9e451ff3d063f42d0d)
(br 102
(br 186
(pk 6 12 0xdeaa7ca4aaa3dd07112790dc473608f5c737692844da8ca8fc42eb8dab7e6b1ed5d023551ea4f20d834037ae0dadd182570b)
(pk 7 15 0x2991e3df75442bb817517b65d0b26a9b2bba1a5fe0c0dc10af3909fbfc1bf1bc8f2679a242e1182067147544fd199a0179fa480bb3449fa9c6ac389a24ed91935e3f6f4f41467391faba4b0b84bb4ce22876fc8253096935b0b844979ff814831ec8f530d782677309bdd0f510a24de089d8dcce9a321cccf94a69a1f0672ee7f))
(pk 6 14 0x39aaffca62428eccecb67a32720af1dd636f7d9d82af312a3b0adf2796328c86b82a0d92a2ec10d5ac7b67574d)))
(br 186
(br 114
(pk 7 14 0xdf312944e878255855b4989790fe0feed7766cee8fee3df0e77ccc5795c7dc0e47b7dffe296b7686d959601310acccb32cda9a2ac559ba8da54b8af26a368d6e208c2b68da56e9bca5595ba6f6836de9)
(br 102
(br 119
(pk 6 11 0xf28202be42c38263494e084c442e7cb626f94fda53e4b943bb7fbe09a988395dabe6df3dd5)
(pk 7 18 0x2d96c096c423d845ce06f96db6e5a3956fe457036572f69435ec8ab9ab1b0ff9e7df8266354367e46ce42f8673f0355d2368e9b2e317ce7fe4674119c73ff99b9c044482413baebd3fca15d08be3017306dc8ffe4116fad9ed1f5435a33e50bdf1cc6be556488e534cef30475c9a416b67ce47e3fe512222897d68e65046aa3a3c0889822bcae21ee9))
(pk 7 14 0x24d95969b254cbd68b646d3f4fd54d91edea2a626d1ec229b384c9bb614d6cdfbb46e948f79aa289d0170108e3d069d4528116dc46a51f3ede21cafbe1137d96ce1682f22b3045e44624b89c845ac4a3c119f250a67374de6d8cc2b26b961e86d4448dbc8a2565b6e9)))
(br 180
(br 202
(pk 6 17 0xfc273891eec35437e1edf3b92617bc9e709792fec55554c242e0f556799ce3cc2aa24f3cfb31dd5c3b9e7791fc65562779b465df7ba85a4db3491)
(br 94
(pk 5 11 0x571c6571fea98bb802143c94110e143cb4776d4d)
(pk 7 16 0xed33e56f827737897fcee41bba5582a66f43eb59bc9223f80c65df539cc6fcd7f3050f399bccb7e9f9e62992b790e73809bd4879be3d791bc3c442f74c7a9f82a9c1fe455de02df4fd4412d85e6ae2aa64aeeccda2432de9f9fd563ba4c7358c3d1be9b294b83de72bb82926dce41e03c8f58f2a7e4805deab314d2673bc9fc29b3792bc14df7)))
(br 114
(pk 6 13 0x1f78aa689a1bf712651c683cb11eb64a738594e97b8263a5e209887b565a3df2a092cf72ad045076af6ae1c97ad95665c1c7bc8f3966af3b3)
(br 176
(pk 4 8 0x3dcee8e1dfdc77d2719bf25a1a87)
(br 202
(pk 4 6 0x48d4576912f3960b9bf6d)
(br 116
(pk 5 10 0x721dad96c422e870ba447311dbee9c2c9a5e0b064758c1749bfcb)
(pk 7 14 0x1550fff7b8de2ec7b4ab84ab9836254d59896a1c4b14f1e0b159bc80de707b1b9bf38d6c3743b5949ce9418c7c3858aa766482ea380de4e61bf71b79c14df92ab18d66ff5958dad79d5c7f0af664a3fa3e935a6f6cbe14df9c603ed0d7ce5cb0e50626d857c571ef7083aad1c76cccfe49101b49548757134b77))))))))))))
(vacT 188)))))))))))
(vacT 160))))))))
(vacT 130)))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

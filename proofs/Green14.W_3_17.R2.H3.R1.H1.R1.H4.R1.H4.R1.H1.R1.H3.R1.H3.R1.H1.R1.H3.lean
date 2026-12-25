import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3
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

private def cellTable : Nat := 0x40031a001d5000ec342d01a267e00175000c933ace19e66e000910005e332cc19a65e001b1000e032aca4002c4c9b25000748002d400090c7b1c6418d322c619662e0011b00075312c440012a0020b000fd30ac240006e0021460981306c0400022000425f97d2febe4000f4bdaf5000db2f2bc4000b60001c5d9752eeba400350b9ae46197180025c00224b7add000388003b16c5acb6ad45c1698003bc001b0b3acc5a16530eb218a58e000e7000f28007c400050afabd000282baae16056e0014a569592c2ac4001e4abaad000698004715454e001890008b2a2a8400354a7a9d0008c29aa615252caaa95000ae800734002f0a3a8c521458000b4003fe0021c509418001a9404fca1a7d0002227a9e4003749da75000612729c40010a001824d93526e9a1444ce0016f000df800691304bc98a5d001108008a12c4ae000824a92980075c000a893a4c4a12580029c000ea00204489212469012447e001c44791d8005ec0035c8da344711925a8c13245ca4a2c5891580059c0032e0007f000328007711043c88a1c4490d2268640021e00147000d62128410a41c85a0d000a18006840017c81a050005d202804001f47f9fc410fd20a7e40015e0019100043800660f83dc7c9ec3e8f5800380f43ce0007d000dc1e278400274779dd000af80005400074759d500116800188e839c749cd00012800768e438e00046388e11ca7040039e00076378dd800668dc36c6f9b5000e98001c8d835e001c6358d51b26a4003ea000a2348d11a6680ec33c7699c3c8cd1f66640026e00164328c98002240036a000cc318c518e620c830e00160308c18006cc000c05f97d0006217a5e4002b05d975000fc80016400032000562d8b516e5a40041a001e22c8b1166584001145795c2e0ad8001a0ac2ae000f42a8a9172540c029c6594c450a58002dc0023e001c8288a1146504002da0019c2789d13e4e400082001de268998002689825e0019e258958007b40015849924250918006289023e001102388d80031c0011845915000ca80017c003444390c220858001b08420e00078208811124008c1fc4d8fd000408004287c1ee000ab000b90f23c07a1de0018f000e580084400400398e41d0718007f0701be001321b86d0ea364001ee001c30002e0d234400162000530001e0ca3206618c338c41a8610d63007617e000ff000650ba2e40019e000b8168590b62c05e15c3e8ad0005980024c003a2001a6148510a62840030c2789c1504d8003504c12e000f9000b50922440027e001e10002608a2240007200034108418007a0400fc2187d000c207a1e0460ec2387412839800374002fe000980d83506e1a4002ee0008f000720621840029c1785c0c82d0661640037a000d00a8298001bc003ce000080982580003400430118440902104e1040041e000000781d8000fc000cc0d8340701980013c0004c0b82d000158007d81404c0a8240601103e084004100781d0001801a0640013c05815000b4012044002a40380c0a0050560203800c2a80429001

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, false), (88, false), (196, true)] (rootF 4) :=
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
(up (br 118
(br 110
(pk 4 5 0x372cc5bf4e07d9a02eed3f)
(br 198
(pk 6 10 0x7ef72d174df73f9b59852b1f4f66bb414b48d8f8671a96ad8863f8a054a028d7796f3691015237f)
(br 204
(pk 4 8 0x2ecc893715690852b2fe0a91)
(br 194
(pk 6 15 0x5ab36f0e7ad8a14ac45237bdf95a7c73d68ee4a9f38cadee1407c180694fb7baedbf9dd86143eeed9afe66e193337d18ce4c382cfdfe3e06cfc675e9281f4cd1ed61dcf5a91)
(br 186
(pk 7 14 0xfc2aceead6018eede5d9f82a3ecd7e2665dc7d982d1035bbaef7929f8f8bb7e32ef9206c951f5b4c385a2910de5fb04c88fccd9871f2462803f1c7c772475c5dbfcd0fbb338233c7d2b96b3af)
(pk 7 18 0x1cdafc063aae818beed3f1f6b598242455ef9a01c55e03b30a565d916fcf74f969669f3a77c1fd38bb6b832317dfa7eed2b06d7d98937d30eb5ad7bc54f9c66f66a52b0a5980c8d795a7cf63e2fc9a84ac49bd5b0a054a91e7))))))
(br 186
(br 180
(pk 7 16 0xcdd032f453fec3194cc5aca8b564bcaede94b56fd7453f2e8eecc1bc73cbc3339f0aa976667e1da7ffe0a3280b32de656efb743772f79b4df6a066b9b813f002dcbdca9ffda108d6fb52292af747b220bbb7e9f3f09)
(br 116
(pk 6 12 0x2304bfe3ac92ee2b88f45132e27fc6b8c647ad27704a23d252f1f67824492f19f96093f7fe3e57)
(br 114
(br 202
(pk 6 14 0x3fcc4846627e2f56c22c6bb39beeffd21988df47c433ffd1f069d79ed7fd94feefa4a8dd61)
(br 198
(pk 6 11 0xbb2ff73633a0b3be5f84fcbff88461719eeb083f252d2105ba0cebe526a119ac4218947b38c29fb27f)
(br 188
(pk 4 9 0x847a8f9c138d14791ea538d14e0a4f2d3f)
(br 90
(pk 4 7 0x30a149ebfba3f1150531)
(br 94
(pk 7 15 0xf45b251e87e7b3239f796997138809931460bd799eca486956f8625ba64286ae703bdd73f3632efc16090ae36a2f1482dd390eb0ff9492f1d5f45bf271a490fbf27c229710ed3d90e4f)
(pk 7 15 0xfe2fc842e4965b5dd1ae76429f89376ce3f4e24243294a620b6eb2e20f5cdf119bf38cb635aff3146669ed2f7d9cd9675d0b90c7fde92fce147baf76721bec12326590cf294beee1))))))
(br 90
(br 198
(pk 5 9 0xc28524de1f95d90fd76988ce0adf2f1ee476623167aeb868467053333)
(br 94
(pk 7 14 0x266e2402de94f36f8a045756dbcde6a66ce75ca292fb2ba55914524bd3ddd310b3c8f00779b399cf6641f18a33084894f2066efa5a35d76f0a39108b279d70347ca9bd1f24615ff4437debbf2928ed467)
(pk 7 15 0x16fbce57370c431d7b2a8bef9c3e7395dc14a39efc5e020ae587f5d9a1b8ef74bacd49cb40d1e5ffbc5018bae725c3e94b44a5bef44712dcb64a12ff5d84292df73ca8e7236fad673dd0a4b4ba27b58a15d09fc6293ee32ddf73a2884d44653eedd90c4a4f4a6e469df5fdd1cf7590ec24b345612ef382e12e3)))
(pk 7 19 0x23cf72d457904f59763ecfc1be9c35b8845b3bb490db88058f7f9776b03582b7a75ad8e0fed95b16b186bb45656fdcf253cea514979f70dfd21d76f1c56bbfca4b46d3c6f6fd87e02fe8aadcba5d988180d7525e4da17715a18ef031e6d948cb6ff6e7133f67b825e51525bcb4cfdcd38beb796915c4defa46a7936927d66fb9faf)))))
(br 114
(br 204
(br 62
(pk 6 14 0x77c47669ed5d9f4c83c2ede5a463112df7842614df23e6fc895250f238a5fa885d85cdb796af2cefa956f2537c62466384ee242e9f1)
(pk 7 14 0x5a1bbace82e8b897b9bbf0f08adf992b167b664ac3dcd988b519670c4c85d3736c271466f81346e28536660c5d557fb9b61e26544ace207a54cbedb1ac5e7ffc59c8a5e9a6242e1e2fdd9e4638dde624bc424f25e135fa4fe4bd6c3c11a56ff2b6c485))
(br 194
(br 210
(pk 6 13 0x70d37d96dfa4f47c26b385326204567bf26b0e3a2c8c6783f02b9ebd2d0ff124f6310b9690efc175e96f7c0516f90bb9f7e432b2f0fe7)
(br 216
(pk 7 17 0x2d193e1c866f0be418d6f13af6a3b9b25da70c4b5bcf8734e1765b112df6bd2d4a05791cf0ade02d38cf9f3a83f07df8ca0f2d024bb9b3684fbc5b62057119e56c2a433e7f1c23d8e1c3d3e4300e505736d38038faa757b43101d3e26b1cbd3e553f8caa58a897ee78dbda73a8dac7379699f2758b838ead511)
(pk 7 15 0x12e2a8b4f87052f436de9f27e4f2160c4fc86465a9f4b107157894b89a7cc9361b389792fae022a87b4e73cb4314f93ebd18d9cc496b890c7eba1e39b5a4318b860a1f96b9ff6fc1f87968c8fc9bf4625dbdd2b7daf9092628fa975)))
(br 202
(br 182
(pk 5 8 0xb65a95bfaa898049b4f4411f90db2944225f17f2a4d1ffe7f)
(pk 7 15 0x132d76c316eee555bc6f139fe2fb7e11f69f37c2e4c4e2fc1cbb653ee4897c2478f145558409c5569e3d88ebc1692e3125df90cff61a22d6547b13ed3a4f268cf3f135093e33c96be6fbf03dc34c77fca4f4d692a246bf653ea4af90cc4ebc41554f9c8c33df4424d65a17bf4c8641c1b5bb14f8cf47c42127cfc7a67c3ff))
(br 210
(pk 7 18 0x3fe589a428f8fc7fbec67b228e4c678ef07119cbc2b3e3a2df60731d1f25c1759c973da4b13bbf240a566141cac985db467bed4715419e9a5d634447c4b0a3f5f8977d92f0f2d7851d765e5a1e3db593e6c0ae287b5df9e33ddf5f97e93cc4a3e4d189f9bb81333215449685efd319d3e93c86313f2382c01e5a4d6277773d373f37ff)
(br 188
(pk 6 15 0x84943e663d09a99878f51f6f1292edeca5c3ea969fee8cf03d583f1369f47c3f4f09a93c042e7eb547e28b53583f8b473f81e93cad787e147a21e7e10f60b)
(br 198
(br 208
(pk 7 19 0x69c0707ff495cf328c3137e15ce37b124d2173b8969933c31a3f9186796164cde4c30e145c524c36de18935aa5a42bf37d9b538afd27b79edd06cea03a297b8924a4bfbcbd23c71359142e3105649532e4442d4e7c4d3ede64ba65bc9f2e75c5a9880ddf8ab6a3d1ca7d278c4fc9ae7f911774a4bf44babc19e99296af53fc40bc5847bf62388299eba9f35)
(br 116
(pk 4 10 0xe305ddc43d05ccc15847aef8cf)
(br 222
(pk 5 11 0x169790ca292112f6f0a3b9f843210daf43d352781e1082bcbf6dd0b8cf1ea3)
(br 92
(pk 4 12 0x1770bc274b5ed6d7643a885f9ddf23)
(br 187
(pk 7 11 0x235f90847e43daa4ccde9569daa290790a5e3750588d165f416e7174cbb54594fbc715df2579a5b2fb9cb4ce5b123e954cd76de1eb9ef4365d4cc366faf455b10cfb77b04e3b8fe6af135)
(br 201
(pk 7 15 0xbfe20d90589ca42231abdadccc5f90cdf5a919f90a3e4c6f522103c7a93c94ff54672cccb6bd2d1a7089d43da1c75008ee464c3126afe8fe42676abf231ed1ed96dbc6f8dd0c46443699a0b3f47c85f6fddf326789ab)
(pk 7 14 0x65b62d4a97a95be8ebfc235fe1f4cddf6ee6f8b6f4366783aa6c709c5ff95bb1460baf5df33c0e2f7796b222d33cca5a4b20b657b192b2d35f25eb788cae0bfb24bf169fb9e3ede9be33dbc33d1c9388cf3a8754d7b089978e2696c2726f8c1c6a078a3787a3e93cac26edb2227e433cad298af)))))))
(br 234
(pk 0 0 0x0)
(br 174
(br 133
(pk 5 8 0xb5e2abb0525fe6ee87a0e01273e09a7c6798f36c28fa5)
(br 208
(pk 6 16 0xfbc233fc9556bbae97e3dde27b0a715d3119e7fd17dee10f75f633d36f21651c8d2e142d2b7467a5851f20394879bf897da503f26da90f756831b5ace4e7c64b5bd3fdf)
(br 117
(pk 6 10 0x83f8d6d74e363e44b249b68b4e97147e91b09f4a723e25a05188e4867f8e03dee31173793f18e47166f8cf1d88e477f227)
(br 110
(pk 6 16 0x4b6a4c9386d3f9405f7da1b97843dbc9f3c97340f4fbda14b28785c0f4633e0e39eba1e33d27f7c3f41dbefcca7ba5407b63be53756fe919f4991b1dee953ed731)
(pk 7 14 0xfb06c4bc20debe38b152fb32e3f90b96f58dec46c72c5f6ca7dbc4e2b02930b9b0b1ebbe5767fa465ea497b941ede8838abbba5fe96919fe3217056f3292e7f08a72f8aa13fdd100359e1e9f2373ce7ad64633df692a29f5f27e6b3965542e07f3d2749e4326a7c42df7fe4b0eeb0cf235f19f27f14925a07969a7269092e8f92e8dd)))))
(pk 7 14 0x24948456c04be3a968113143b29fc249d5c6430f250e5bb90ec7651769e8e43c5f07c950d7e9263c41caf85c86f275c2290b90c0f67ad7c9fcbd2423cb0a022b390b1a8be9362c8bfbcb79b)))))))))
(br 204
(br 108
(br 202
(pk 7 15 0x51c7b509ee952b096216e37e84ca6325adf07facdc4ad33118ea29a5f9c06347e23559994c57b139d550736c968380992bb4e750e56258936e9d07014d1c58546d9ce36bfff0c5cf39d340d676109)
(br 198
(br 135
(pk 2 3 0x2f4d21)
(br 157
(pk 5 8 0x5e72ce4cb3a10ba68aee759d1ed903db3f395cdf313cc23f18e42e9bcf)
(pk 7 16 0x6f9693673d90c4cb672b612b81b6aacc74be9a2de2414ce71055cac7ed1eb9c2f4431559d7d1958b3a3d53a9d119320afb11315e6669c0e233773f98d3b7b2994157c65c07d52888597ec5e77b1e407b1798c96dec0a98acae0bce1fa38cd79312c8dde64cc93658597a6b887142e7464d9598fd)))
(br 194
(br 206
(pk 6 11 0x9a576689a02ae211a6bfb5472b33ce6239deee26e8caf9e14934dc70e312bb24a0c6eb396e1)
(pk 7 16 0x6c4b3686eb3c4779b0534284b51db88582e374bf74af3c63af7f8778c139d57b4b560a52d905253122160c4b51c4d584b6e0d2e01949199b34e65fc602e9ab366bcb7296f0aae11ad26dfc456bf22a625f473b726dfc42665fed072904f9caec1f315c4657e3e4ea06e7f8df8711a2c4b10be75da0f6b3b9e4731))
(br 174
(br 76
(pk 6 16 0x14e0efd608b93375dd679ca8fb18d36b87cdb77b67da8bc9cdb22fb3ed8f44041a5323ebcb758bac320de72a073dd32b3cd67570ff1d0eb24e49f4cd94e4a37647caf)
(br 206
(pk 6 12 0x1150169380db10532d4049a68b4dde6564c3a91b7fbe7916eb5149668dd2a4d6507c8d66bf2d16afc0c7ffdf3d9)
(br 106
(pk 5 9 0x47b030e6fc06bd45372d04ec77d5d92ed8920ae7d1b1b3825d5906fcb53)
(br 101
(pk 5 10 0x15c3901c042ec71697842d7a83626ee3b9b90e69ca4b7ec4256985)
(pk 7 14 0x70c9aefddf624fe4475e4b2ce6f968282c36d79ef4e2f4b48d716ffd9e5d6ca0a056fa584d0ae2992edc5e9890b93372df24d3c88e95497992a9a06eb608b7344c5c819ba2a489b0435d2796dd6efc8a9a2ce17e59340e5447c50fd04c9bcf1ca59680c96b504de5a3dbcdb94f03713aa1fa22ca9970d979cf45f36c0b)))))
(pk 4 7 0x2ce412f67afce2c2de8482743b)))))
(br 117
(pk 3 5 0x666ca7452b)
(br 110
(pk 5 6 0xbd0df5c18c97c0f280747f726b036f6bad)
(pk 7 15 0x39ec864ae5693eff4b6417952456e1185ca414dfdf35bce345a83e0a8dc6b9feeb45a1ca895ebb34b335c28c77771a1b994251450a576716631050155db359090b830180cbb5ff6f4dd9b35a7966be29d9a5f5dad3d67e58ad344159c9aeb8a3123c82ff9bc9127e9e6d8c91819be68c933c81d1027e593628c6edbd09d))))
(br 198
(br 188
(pk 7 12 0x18f0717497a38896cb49aba573cc23075f011bd193639689a4feaec0e2ff3f2b86ef33f311ba0b11f9e4a9eefa4b5d90a6ce348fa78554a51a2d7625cb57c04df8b448a31792b95b9e39e8cbe4c26e34fd74b4ae6fc5a386350759cadc695c8e7f1bd1a11a7e9a31264164687647134daf)
(br 212
(pk 6 15 0x133f320adc4d8e1b33f4e26d81bf7795e9eff735bcac5d37bd26f7e25b78d2c713f47b2b5e0ee23b77312b0b9d1c4d14f89b7995b4fd99bba34bc49b3bb1f)
(br 202
(br 224
(pk 5 8 0x134e7508962caf35ec4b47d77d5457248f607e7)
(pk 7 16 0x6f5eeda8bef3809f9c05163da4584e390384745b89216825eb102257d68b93bb8782651d90e1b26c8c3f8a6795b2d2b4f9762fb868ba38795e6663822424e6623b9c3541fc60e37f88e1ee190531475d87ccee1c4de635ca31c8b13a6f35ec4cd56aaa1e0932db8b3e4171b5e89ba85a1eef91aab7426d27887e8d44aec238a6baaa88f67))
(br 210
(br 218
(pk 6 15 0xb4469f3f37707f01c238e5259d1462ffac8d0447519b3ccb41064be5a44a7ccb4170cc726070224d19fc53c9b5e9a2123422ae20ab0f)
(pk 7 15 0xacbd32c45b45cd84ccf3f356cbefc589bbfd2598eb1a385c7f7395a67364f9ce071fc3fa913e5642cb71d30fdce6f4abeaec0e3fdb8a5ea21e078567ad77386d777377f9550ec0f6a991aa07255e1df42815c34fab15c5897cdf3f77413777e1cddcf8719196573a32ba0c7dc4a7c4d67064fc9b44bc9a310ab88d16b12b8aff5044eec3c5fa695d59d))
(br 116
(br 90
(pk 5 11 0x6b83c3b11211bee0c4fb8c32dddc291aecbf9ce786f662ef7f91a4173b893f)
(pk 7 14 0xf18e447e6eb6689a0451f9b358f7f88eec99b22646534cbb37e85f7fbea620933bfc7dad3eec739379d1d34296705de8e2fbb7d06c65eff2f5dbe9fa33105f6bf14641119d49089309b2a3705df075c4829af62d863a3f7364d20a371b10749a3107724d23595c6677ff3c1978c65d6e246f3d195d8666b39be7f))
(br 208
(br 108
(br 226
(pk 5 10 0x2aec1b2ef93abcc779d7f8760ec85be1d32b11979dbcdf33743b31)
(br 106
(pk 7 13 0x14aeb22fa2fffaa3c939e884d1b86c22e997293fa38d8ae23b11a962bacb470fd7ff43558d1f739caeba0ecab2fd411cfe48b7395c22ba0fd1db97516df0233f555359c955f6786d7e3151ba7f1365bb)
(br 74
(pk 4 7 0xd9363109a142eb38eb0b7)
(br 76
(pk 6 10 0x32db7baec3f73b8875badcf24d288f784d7ff11fb7dba384dbcfd365fe5eddc3b739747f1ec1f4d)
(pk 7 17 0x10a6de5a7e9b0517e9997290aaa6171dde5b6f02c4d68bff27579b700a98938efd0168dc30b9fb095ce218765ba843abac745b7e8e08a2c6a4c2e3b0fa9b1be30f74c71c872bf6c4cef384dfd0165a0db728e53a55e64d89b1b3cdba1254365d1d155387127771c38c3b4ee7798369b1bbcd1ac14d)))))
(pk 6 9 0x2d2eb3474bd2dbfe3c3abfcf379fa5a1d5fe172a3f75fdcbff88b3a66f8ea588cbaf32b829faf))
(br 206
(br 119
(pk 6 10 0x12ac968988d69bdf80899d696bfd0b9e562ea8b4e5f4979882648c054441cd2b2dafbfe7)
(br 74
(pk 7 14 0x41651dfe4b159bfd47c0fd1934ac412b6aa4c5b2e21e1f992b71231bdbb87f98410f73820a32b07c3d97d37b108c3c36787a08410fa209d440f6cde9c44932b710dd948d333bb90e7b47052f72690b8a32b010fc257)
(br 76
(pk 5 9 0x71b5cdcbcfcac56649b389edf829235d9fb20bfcfd9b1afb24bc46ba5737d7ff10f)
(br 223
(br 224
(pk 3 4 0x5d2b73962def38b)
(br 228
(pk 6 13 0x571096fb9b97c7c8a8e1cadc41bf38cd13f3e89b73286fc4cbf2b91a08e74147cbc72b3d88e2cd1bfc87)
(br 220
(pk 1 1 0x5d)
(br 256
(pk 6 13 0x3156f2eb1537b32c49f3c7dc504b384590d9dfeb3b8934620a2d5cac514643843c5f212733)
(br 260
(pk 7 12 0x999632ad859cf16458ae8bb15ed6f797c03c82a57b14ea9ce273f21920790b9cb6575dcacd061c2ba0a2dfb3d6f78461fe744739dcb85bcd8a8b1513bbcf792e922887c581c2920ae9550f1050e1)
(pk 7 13 0x2e9f8789b2aec3bac6540f254e4ac8d7c5fcd0b0cae5fde827381e43b9eeaf61487f9c904192a44e2c8b59d7c0f13c503caab55e6bc2aa8218725c1ca0ae16072d88ab390a920872b3af87e1))))))
(br 135
(pk 4 5 0xe5f66192f3f210f)
(br 157
(pk 5 10 0x995eb8032a5e2559372fbf11bb0c9b42560953ff72fb32b1587f9c2f1f)
(br 256
(pk 6 12 0x23edddc415c3cb7cec2cb88ae94dcfce7234259b5cbc98dcbc6e5e571fe730c236f64dcbc46bf3ddd6c87908bff7372f1187b89095f3fd)
(pk 7 13 0x71de5703d289db0dc570f73969f83f465693b12e2c8acbc58a32115f3c7e6b04376190df95c8d04c30a792b5c85e7dc364d39d7e212fc3dce8203facd9e578a03dce7e432655c45ebf212b186c6b34bcea5f210f06dc559e715f3a88fcf9d3632598bcaf9e3f35fd))))))))
(br 125
(pk 7 14 0xbfdf6f4ba967d71f72f116a25e41a38177b3f3a2d85446cf4165c4373e4fc9af36f135c361a3b7125e482e7458c596fba51cbc9b58d0bdc68e6545d38df472ed12fd53549abae25183b9d7ed974313f04dba4118919fb27f0f)
(br 89
(br 185
(pk 5 9 0x30cccaee792cbcac2f1c97d2c2b9bb2c2527f7d2b0f)
(br 203
(pk 6 13 0x8251c96a58e5f904952acb745716a08dee295050f1063e1e0aeb9e3e2b0f0fd1c96bbb10c8783bd1c394bba51c8c9762235639adc6ee76ff3)
(br 155
(pk 5 10 0xe8cbc3b0559dcee21e23266e7267381cdf0fb1)
(br 191
(pk 7 17 0x3a8f69296ae8321eba4b9724ba2e203c8247d692d1f37dc7bc7c96e394a392c8caeba7592e4ba2e2dc0f3dae2208987afcca6e1dc07dc865a0a9b1b4795174d3b568e1ca5af03dc48259c679ee25bbb9be0dd32f9d43d2e48bcac0397d44e39a643fe84101d6c98624daf0fbb)
(pk 7 20 0xb57da53dd6390f0b90b24a415f968e7210f47c82148fe681f2aca0e59165b6debc29230f20be9475e9fdb81397c397b50403e8e4b4d7ee755d81cfa01d359368ffbb8c917e0f7b53300ee8e42c8ed8eebd6a81c0f932a1bc3deee2297165eaacda3b739c27639043bacf24e71dc0e38878831ff19cf35975c5764b4daf15969743cfe0c5d65d73b72b0f71653)))))
(br 215
(pk 6 16 0x11f178652d2b92e99185f778f8457a3299236e02376f26cbed87b4e260893209be1faa268fba89936e72ff3)
(br 224
(pk 7 16 0x11f1bd3a3fce0f085c43d1fb6d3af40fd5ba1eaf5aa43a662aad5b63531a371ababccfabb755208ae75bd354eeb7625b167bb95a2adb887a3e650586f18ff6c08eed541bd814ae052b976fa66e878885e6e82921ab74afc4dcaef46aa2f38b)
(br 161
(pk 7 15 0x6b89b2b4edf4726c3c07672c70a594b0cd9ef69948ef6d39749633aede5618d0f5f41082710f69c2ee12087b9d7c63a095dcff42b0fbb8a01568c68ee1178c8d94416389d0769d78aa8bcba3f78c449048d7c3cfe5ed7446b3ae8e4be1f44a3b9e538049843ae7ff72f2bd5)
(pk 6 11 0xf73ab35bce2756e1baed348c6546c43f8887f1047f1151711baed96c4037b74e24a6a2412d877754172dc9b2b750f)))))))))))))
(br 202
(br 210
(pk 6 13 0xb8c4972f2b27cbc3f68e67cbc8497c72b8f98e5107b03baa904394a97e0b1fe1e59932aaa23126819440c3c0f6128fd3c7c82cf3aed)
(br 180
(br 104
(pk 5 8 0x2fc7a32037b1d57e5ff5b28ebe34cca656c872308e3e4307f596dd)
(br 90
(pk 7 12 0x3c62596b7b4e571397c3e87f38fc3f4666e8b6fbe773cae7400b341f6f32f079c4776f66f26cb330e373e7c1f5d2b35cacbdbcb32b5faabe432c0e8b5d12ccb999369c16da80b2d99583c193ecd7509)
(pk 7 16 0x6e26d39d59a8f0341c5af715a6c96eb0b75dd60d9037ce5d5ec5501262d48c079cae99ba717edcbc02956f46265552a4602dfb93799778fef9098e499b37c7f5d4fc2f6f058a80fd39347b39cc48e1c3b7109e7802a157c67e2f4643b2a697cfaba1d830f)))
(br 136
(pk 7 17 0x8c98a29366bb75b8b7b3592189b1d2785c0d76b3427669524064e2869ecd9238f84ba6b53a70f19133adcb322ad1d3efb1c92f9ed72cd942ee7a4f4fbfb5df37038f84617455a9fa3e06cb7fe44b84e3f3cafcfbca3f03d2bde89ef24a2bb8f16a74e1ef7478fc0d3f1463eba7c58d25a3ef047e1f857c2ea6cd63b28781a1)
(br 226
(pk 6 11 0x7424e1bbf3e423d2b0ca2a5772c87dcfa6d3a809cf01cd2e8271c98dc980b9e46c7424d650f)
(br 108
(pk 7 14 0x68a5f9404caf24602dcc202a269de5769d67c3f0fdbe688c9675e5117297bcdb1d514bd44133f8e2f6b1374260af46e7d2f26d44128f6624dc7669e30294172c28c054469f620ca251b15d5f11bef91197edb25b2fb1c3f18f93a827072eb3a89d24972ffdf194473953)
(br 90
(pk 7 13 0x23650318b5dbb7995bc6242945e42216ff43a422559a8a492dee5f94de42f71790b7faf0478dc392f28a3d1d2551eb64b8afbc97660ef8c47e52b4d2b98b2048f4e317c772be91cf85fe9709de364845ef1bce7cf1b1c67f0d3)
(pk 7 17 0x6ebb5b6f22b5c4ddda4d783745bddf64a8eb87b8ea37d652b5ec90351cd08cc19206a28395f5aec372b47a37d038ac838655596eb66b8eaf66a3e235e4b280e8abb22933703cd379b97a07968a1)))))))
(br 210
(br 180
(pk 7 14 0x2dd74905bf4f97ebd078af297e8f95fd2dc77362c5a161ee2aca5420e586a39181dfde9d2b91646291dd17a161681c361905e71ddb465af778961ddda27195178aaf4bddf4726051ed369370c44b7712d95c35c3aff7d112179c52decaaec38e12258ee21733)
(br 108
(br 117
(pk 6 12 0x901655ae07ce0e6d35be595f9fc84f96bcdbfc6c70972c722d968e53e141fe73f137987fbc72999d)
(br 201
(pk 6 14 0x2316b5ed4b3bcf8d0585c1ea8bc9490ccc2fbee2bc949199d6706ff633845aede53e363a285c243b57)
(br 194
(br 183
(pk 6 13 0x36f3937120978a84fce9705d3e670829372db573c0657e6f9d164dd715f790595c44e7089bc2efb0ec4e08e85b1595)
(pk 7 13 0x888d5c741d95e2c468b1d08ef052da273ecda4f9b798aa7d80a0389d076d79e112d2e14a89549944986dfb5127b0be6ca397225a5cdc969329b1d7e73adbcae99b29aa73a36e4e7f7136aa5e61c33b295d3339b6aa67aff613e703bb3b8c549845e6de173f1d13162c93d3c4b84f144fc89a5e709cc3945cff67795))
(br 174
(br 123
(pk 5 8 0x9a51373646fbd3c4cdc972d89e28b112e56991bcc2f913149bc506c07a2b1c7)
(pk 7 16 0x1f6d75e86d13f5bcc10b2325d072db5bef1c269709df6f33ecb42732f8e070fb25968283de10f75db465ae5a6d232e41d75b26fe64c6e0385baedb8e0ad3a3bcc5717d340fe89b68b52c8d2e31ca463474d9e5f4ce6880caee780a3681a5c72f3eb334fb75c8b5f0da13aecbef3eb2deb8b57aa4e7ad7ee2dac9f258dd3eaa97bcb4f9b))
(pk 6 13 0x13ede521d849c2f945e6d1663b9b5c3a668b7d888c8b3c756722acc7ab3a7b5abc8ce3aaa984890c50a3)))))
(br 72
(pk 7 15 0xebf7034796829fad9d3c7b95f5c579158485525ca38b30c3fd23bd25e8962fb922d452dc84ae486eda1b23a2032325d6cae2e38fb46570b5661229b5ad85024965aa2929f365b26c70d95f9d71cf6e1bdacb5f63a1d3164bd1d4206560cf51d2e5a15e43de4a2927ca3e3adc06b4ac56cfdcd0431dd75b2494f7b90d6cc31c9f95af)
(pk 7 18 0x3121bc291994b99e73c24743b06fe5d99893a312bad646561d64f4560ea32b12f24aec85504850bb8cb5812e190ad68d3e5719ee087a920938d319b240704b774ab7f7cea108512d927cb42e3f09396094a10829587ce083c7))))
(br 180
(br 194
(br 206
(pk 5 11 0x1164a81368c87b1b5f68ba395caa23cae3e47c7709f0f4d5dea81b895d9bd93)
(br 217
(pk 6 11 0xd74a98666267b58a8fede6d138aed0b47dd4066d155aa6aba8468e1b79c3b39d8a9330129d71681b9cac163f84526f2a659223faae701df7b)
(pk 7 15 0x6465bc290c9edbdbe1aef70d969f895265ade7fe4ea2d27c6d43c9d49f388f8937fb3d0587634eaf9e0ed74b51568e5fec38e3f0efb5de1bd95f542926b9ec89a9ed2830f1cf8e2aa544160f4f93739ff3c332acd6f2eb080b9caf1c46ea335ae7ee72ada8233f99934ad3ee714b795a7cb48f4f9fbc39ce07354acc20766f71f)))
(br 218
(pk 7 14 0x1270843b3a9b36996643679252ac2df6bcd8a3b7337b0e4fe07e1dc9c2987eb4fe43b3dd643b72575076225856ccaf884c8304ccb7a169c22b94187f34e7e5edbd7c062f37033f31c766f874f0e8fe88c7eeb1f)
(br 90
(pk 7 13 0xc69b43b010180b789c375b0ed7fbe83c7321a77b4634aaa61eb42d9a6d185876026a8e406fa116a9fcd54603231bfd9b4c2f1c1858fe4c3bfa270c2c7f77c30b2a9d4270b74e701c84589bdd2be53ec0979f65739c05aa57d72f6d39d94570d5abaeda036a10f6195a7f34e83b10b5fe64645665230107dbde0807679ce842ddaa37b1bb7b)
(br 108
(br 74
(pk 5 8 0x349324f96fdb6fd3808dc72d7053a9b956e6d3)
(br 206
(pk 6 11 0x136ed00b7d26b081f38cd6e9f2d016f1ced5737bbbed33f1a71c80a9345f5d3680b9ce5f915d74bf416ddda72eaf9775577cd9fb236aed3e57650bbf6bb5f9f81b37b)
(br 182
(pk 7 13 0x379ba36abe9cdb0b9c9aed6aa6bac26f3a4ecd21093fd374239b636937bcca42b6cd016f68926d288ab9c79e6c6375dd30a3c829b4eadc6dde3cb76f26fe89b00b1fc97ed8394ab77e732cf68fe99f91ec360d8f7b572c367fe45a9fea836be35d2a3965e7612690e0d9)
(pk 6 15 0x9c39bd836424996d1ba7cc8e71c07c98e2aac4ae6e92eb4f8e582cd00596d9276e8428d76d668738e01e264fc1d4af77367b8bda31ae6d3))))
(pk 7 15 0x3234e3a7510d3016f03174e92dee77c3656f77db316b66e2e7be95bac1b207ebdd0b036e0251f79a1657f50eb8ad1ef71fbc8cf58f71eee7d9b88325b24321d76f4d9bcdc0c067e5a6734de8a02cd035e1ae4dfbb79b97b4e4517982dcc867edd067366e02dbfc85)))))
(br 90
(br 117
(pk 7 13 0xf15f92aa07c8bf309a6d113e0ff3073aba261720e9f6cf1243eba83b6848b68b3a13a28384aeb4e4533407c89c9565079a7798c32a89a1e1fc6b1155e669f96ba145ab60a0c0bb4e0603fa460965c7)
(br 103
(br 133
(pk 1 1 0x37)
(br 159
(pk 4 11 0x4c1595bbe87afcb30ba54fdd656f7)
(pk 7 13 0x116799e634ef3439681c130702467ae80947ca4de744be1bc1c95a2078304fd1bc12045abba21619bd68e8daf30f39776a41d52a2be01dadb1a7791b41a54b6afeef66f07bcbecbe055a990ba3dbd687d9ed66b6e14a936f522b7597c0fe89c62452fa5aca1e37328f3f257ac9547a519562d0df0a9257d32e0c6b9bb6a2dbcc541e973c94a557beb09c7)))
(br 159
(br 99
(pk 6 13 0x31a0ed97cb794f3a8ca7df4b5ba2c5f794fbed12ebec9ff253dbcea270e9d6f6c727ca49ab)
(pk 7 16 0x2d41477135af5b29e6058789712ff65425caa6c13a9e66cf24d9a71bd125ae8dababeca01e5462a6d2599bf2039b8c83e080f6a9513fba3cea2552cb5bc4fad8fd70c12d3a8b979b2a543c8f23d6b726d29e75d735d62375af1a7cea7e17f28fc2729e754aa6c07afdb9942212bdf7b))
(br 194
(pk 7 14 0x1b5cf0ba5fbe09af34ab2750f4614f6ede66e82d37f293eed06328eb8926b2deac0f1ee954fb4fa78acd707d2a8a8ad37c9d666ca76695b7f981f2b22a0c28871d4c4f9d43dee06de4a92aeffb81f9e18cb4f6f2bbf)
(br 183
(pk 5 7 0x29329292d2e5a25cb57595b46d79297983)
(pk 7 13 0x51ce92bec9f010a43d7fe4df5c28e75b7ad2a379e6dd3e19ecd88b5e698f269c0d6b6867dd3cdbdcf213ccc136b7b9e42cdd3fe92a96973c8188de5f6024e545f2695012581fb958be6d01c0c73766fcd09af818e59a958f139e63a4a02de292f9bb7bcc0f2918dc6d3daf33a5f6f25d7fdc38ee030b83b76da4b7dad1e64b7df5a540f7b))))))
(br 108
(br 122
(pk 7 16 0x5d76502f58dd76cd0fb01efd67cf2b82c50a5e51a0a29eb22a95091e63925bed76a45cd164f28a02f5b75b2297ee40b1e515498ff6945ed72fb2a54526e941c80b25656ebb38dbeb312556c65456c09f8a8fd9d576a5b92fb11159371b8a7b29528979c8a57dd632e5f6c2944b0b2f049971c4dd0c7b7998fd)
(br 133
(pk 6 13 0x623f14f12fac971cf980930fd4725beca4e2b5d7149c8cd1ff945eb6e71235fbcb5c3f296453ef2374fb04189b49be59151fb8e6c92e9b56a3b846e9f2309fa04a5)
(br 112
(pk 7 16 0x5265cf74566bac62be1b9ec32359ad7cf1973127e425a9148e936392e5769caa84b26b97c60bac2a519016392c4ab6a5b902c1b5b25ca1ca55244d2ec7157cc66c9452f0b33a7761a7b0abfe5f96104fd)
(br 177
(br 103
(pk 6 15 0xb53ea2336f3bb5fe1d838a525440a52f36551bb5ff7b3dd2e5ed910295d99870976532f3ff436cfa8fd8a78286d5a52c891fb89c260ab8779d1ccbf5f72a2fd2e5b216bbc7)
(br 125
(pk 5 9 0x96f71f949f625daa2d45e44b65c252c89db)
(br 101
(pk 4 6 0x659442ba573138a694f)
(br 123
(pk 4 6 0x1948f9b313edd6b6c8cb2fd)
(pk 7 16 0x136d732e66dc47e27470a76b997b5934b08d30ec933dcc33f473a652b861dcd99336dafb09a6d6ad70b7dd0997fa26f37ddd8bdac7ddaf6c1b6ec98e516f33365ed622ad12d788b5935d25bad927c2ad64944552db5e4e647ee3f7dfc87e26756a9873dd3e668ebb13e57798c4c93e980b850753efe5f6263f056b94f35f89624df745e49269ec96dffdcd)))))
(br 195
(pk 7 14 0x1b3d16573f68c6bc6639fb58ad8d015794a8b8ba700594f3e7129dbaed2a58b1d2abfcc26fb611d715fb775a7b8167cf79552711d45ac7e9bb9e7d63a2485e780ee4b58b31da3aed332e2c7bbe4f35d14aef1dee02cb7b)
(br 123
(pk 6 13 0x25bece9cba6cf41ca3e395df6a4fda2e40402d61c297dc57bbad9f31e3235137245405a6158e027d94f9f91093093b9614fc62e9c13f1a7b0a13638ff13d132771b5647cb2fd)
(br 87
(br 127
(pk 1 1 0x21)
(br 155
(pk 4 9 0x25c9265e5628abdfb9fc12968926b7236bb)
(pk 7 16 0x928a5d3a14f0a9f016da05ccb7c7197bb5c84cd92acd16d5c492b658d6e9f4c6eb64636052b831e4a2b04a16838558751256e37515b1b7174e377daed91016d74f93e521894b4e259ba7db592ccc48fd6c055d5a52dd3e9b880bfc129c6c297d92c363f4f8512e995f72377d86dc53e0a4d8a92e69cb24989a71d4612cbdbed194b76b9970be3f9)))
(br 159
(br 91
(pk 6 12 0x371ba3e0a11473a1c16ea24d169763f98b30a18a4eb30c57a62f3a729e8aa7dc4b54fb3e45a79016f3370a370b0a9b5d9a41565827d94e5)
(br 89
(pk 7 16 0xe5825470a425ec894f097f351c96bafb28a626f3b52f56b8e2d1c2f35b87982a32d60a29366cf89ff73cd8e4b6ea446f32ba7cc48a6e058f73c2cd7304a78b9311facc312bac69313653c05b5d9a9fa392df6825d9d668c9949684b4c3acfdcdcc1f19ee8ad7b529e159)
(pk 6 12 0xd701653cb1517dacd30a3ddb49b246371b85338e315f75ed8e1380b29f6a371ba7c28ded4ae5ee9c37a3ac5f652c7f3)))
(pk 7 13 0x7b83f60af0112df4078ad4c8c82c52cd3e570b4cb9e53cb0b32fa7ad561c2b8ba71ee4b5a1180cfd17d8c5425f6e25f62c727c3bac5f6e29f5a98c8ac42e2afbbedc548a5165e65d3ee3f478c9652c8df9)))))))))
(br 117
(pk 5 11 0x19b66b7819bc040c50b2d59b7f16696dbd0cfcd779851e6028f668180c29fc52b)
(br 99
(pk 7 17 0x5a75af97a36750523a5a03af53587c3047e4df2da7a6b5eb2262cfb85f18fb90c05ab0be7596af43e0fe4af4c598f030fdae4bbaceab0e1d42f2065adc06927b81bad35bc96b76f0a030196d11baf4b6497a065be514ac56cfd)
(br 81
(pk 6 12 0x11e478cf5af4652df46576b464194525f516d75c9b0794541adeb936cade1b0a0854efb6b1185c0cb5b97d6082b7)
(br 92
(pk 7 14 0xa31ef722a8b05e7ac32e53dee1b4d67e6498ef97277d42ca7930fc66d9265f0dd9d116b6ef72f97a5a5997cffbe5addf172f6c911ebb16ab5cf5befd9c50b9015b16fb919970df9d70fd8aef)
(br 112
(pk 4 11 0x7d2318a4baccbbdd95bd76f)
(pk 7 20 0x1918bc860955285b7961ed4b78be9f6829e2b364199b7932e5999b497581924dce58ab912480ecc864696bb5b3f8f19b7581e9c2e7eb0e9acea8dbbe81f3c5e899d4fdb81bcbea105202ac85dbcfd61ccdbcbe8d8462353cd852467efaf21229022301292da3efae458463167dcea1b47909c51e06f24231b67947b4f19218b7629de9b)))))))))))))))))
(vacT 196))))))))))
(vacT 160))))))))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, false), (86, true)] (rootF 4) :=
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
(up (br 180
(br 94
(pk 0 0 0x0)
(br 90
(br 99
(pk 7 17 0x3323142dcc8a82ae7c9d7e85d66450548d39942d93ca5261df46e3501c95f50fb86812e58343b71ae7cf8be4f98619b4f29c0d8b1e28942c344a50b319cdee12bca3bec8a72cbb8ec6e53ceae8b49460a28bb96a36ed0606e0f5d1f1530e767bd4bec39bd3e199cf064a5385)
(br 93
(pk 7 15 0xb3218f2b329f7d22ccba9ed2036d969eae7eb97bbc84cc50ace5ea9eda4a7b9ecd8d2be9ad4e4a015be1d8258ad1c652ce7a61335fbee2d4f9cc25fa4d29d1e1a1298defea09191f52c2d1e061a9fbf853cb534f82b1e48afcaf)
(br 117
(pk 7 16 0xead8682b1cb305456e5be2fe571cb7a49d1eeddbe736305f95b9c5def71b9bfbfede560439c717417dc96569a7c4b7bb3639942dbdb90553e93480a84e4cd28a5a9f033a6f3ed1dc0cfea334fa6e35d076f719b7bb788b39f8d2475efb908d1cfa19b495d87066d23b95ace284fff16a7c94aa31a7da4a72bc709)
(br 116
(pk 4 9 0x9465f09afbd653d9835cb05d7)
(br 115
(pk 6 12 0x7a8860a81b9e5d2bbeb9e30c0c966a5b2d2fd9276662a09462cc56061bd9dab9e70b3f92c0806f535212585)
(br 92
(pk 6 12 0xdc5b6e9eca790a2ad4cd8cc3d63d923ca7b7b54bf24ad148f07ae3704f82dcad5b94f0643ae57e780919a2b781a5)
(br 68
(pk 5 11 0x5391a2ff6a5d13b5db5c72d5140b706f529e1b96fc78240edb8240d1a336f)
(pk 7 25 0x69658a1d21c1f26352d22bedfd74bf64aedccb929a430cc8d3ea93c396e4554ec1363fae92338d27d16e16b6cf58a286d449f491fd6e65c19cbedcc7ad475a7b312bd2d0d2b46a9c8f66c479f686a558700a9e068cc79597c6e57256b140c6647866e79f4609993c0c46ac68cc9e071e5f1ea06748d4799773e294f790dd7))))))))
(br 92
(br 104
(pk 5 9 0x42a32fa5635242a9a4b56088e11ffae8d7b6e6218352b7)
(br 176
(pk 5 10 0x9edae11c86d3ff32570e1ffcae965b4a12741c96fe59e6be3035824b3ce4d209bab5)
(br 105
(pk 6 13 0x251badad57a64a786c0c6b4790ccb8b7f5b95982588ff5b96aaf74e5f073f51e66cce8ab5f5)
(pk 7 18 0xfb369a95c9639455a8dd6a06c81ec3b32021ac8a035e67b67587206c8f1bead74b700d9ff86b16e1206b1aaaf3497a2ad5b99dcc58955298f45002e3cbd62e6bd69c476a80d8450e23b7093d4116e67ff89645d25e64dd6b7439673339975db2ae9b92d66653597edaf4122f5a990d6065d84af5d3a5))))
(br 68
(br 64
(pk 7 14 0x6461535cbd3db04bd6e5d6d75138b5edfd17c532a2b20edff2b83d9ed7037f06ccd86d0d9b3cae3599b649ad2797c09d0c929bcd61ddd06b5d1129c79054e309693d35b7c5299ce3dd77609)
(pk 7 12 0x1cb79068191eff9323c0c0653a3ce4067b0559096cb222390c6f8306b416ac1adced829d3588ecb7d7426ebb661811b2c1565be4d35b040f86b0901adf04a2983e5b894aeff83e65c9f1))
(br 104
(br 178
(pk 5 10 0xe28f493736a18df49683aff98c6b6907c69b5b61ac7)
(br 112
(pk 0 0 0x0)
(br 202
(pk 5 10 0x5b6bb2878cd57a1aefe5b3abadc45584223fc992c7843b4b08443a4b7f5d6e67)
(pk 7 15 0xbfb343fecd5872fa50d94e8794a7b5c4c7544b4c24a113cc591a1c47248086b69004c61ad26708c16348d68b7d84413a76114cda304086db6cd0ee0243934ee6b351444ed80f92197a1f4a0d63057ad26a561b2c74cf7f2fe0fb4a48d4b46ba4b059a0fb49dc61dd6e66860b1f4b2bfed7b6eb258f))))
(br 172
(pk 7 15 0x371b95e92d0686f9cfd4315432f8c3f5e214cd6d52f9d390e3caf29a4f5048415015f52b3a35c789dade2a1ccae093a738c877fce8d6b56ec8b4b53384b6ac33ea56c1088bfad4cfa95a5035bfb8d5d18735a4f6b87575a7c9ff29096e041b07323997cfaaf1e5358df514686afd914e43458fcd06bc7)
(br 106
(pk 7 17 0x1b86e7676014ec35baefe7d26ccd94ef5259d6bf8f0931c6c4eceb8d1ba3c366fdfc8f091bb04d4ac8f234bf06ec391e6fe31c982b532ebb4b06cdd1e6bff14b4f0dcecedf48f0db4f237724512c9b06c7bf2286fd5cc6b8c3090e4cadfba29d2656933535b4f758aad23d82a7589497ea733a135a4f07cd867da2af59824ad769e72b51cc7676dc1d0d9b0ce3458f0d)
(br 161
(pk 7 13 0x4ce439696e4063d14be00a3fd4df005e7d499be87ae3d5a498ef88031ee25a5e9b137a8040f4837c554bea06bc02b503d73d4989e9e226011dc276fb68bd7e2ed033a6f868d77f0bfd41a5610dbe02cadae0db538b2bee3b989422736b8115ff45e9ade44760ad41139baccbc55d1aef1e734682fe7c1367844cee21377f63b7c344f147b7d1a87ff)
(br 91
(pk 6 13 0x2b3de496732509aed9b59ee332212afff699cd3b089860ab16bbca1553b9ac36bc7a8357a9e9)
(br 112
(pk 1 1 0x13)
(br 124
(pk 3 6 0x71f5638094eb5)
(pk 7 21 0xbeeb29c4cf5095e062963932d1ae925e35eb3dc61b060a3ca50aad75eb3c3693d253592ebe0faa1c25fad120e92d708f581b71c51a8f6d706b9aee405af3b3cbeb50be0f175faa51749b5a4b3ed250054e79a618963d76d735d7524095e9f6b75fc5174df5e1ff33b223d39bebcecfacf03d3b2359ebd35a4986f2c132e1b5a9a78ba0f2265c36f501a292c26619f6b4f4b1e8d0d))))))))))))
(br 102
(br 92
(br 198
(br 161
(pk 5 12 0x11fd06bf53a7122ca3f92ce9d44ce4daf0bc5dfd62acc8f235fa1)
(pk 7 15 0x3485ce9de605da77a44c86a5a01265a35b725bac049332a2996e6175e8f1a59484b5cdb91e17216900b74bc888f6e32c985c77928a5a9228b0bd1bd17a3cdd6b168d65d12af6bb1f7a8c6b97a3ccb99ae967d2fa2cd40d6cd6e5e0545e93fa649634b7fd5eb347a1521170e691b53d566433d8d92722a4a8f6244121692d1ff5255e1a068d625718fdab58a67))
(br 178
(br 182
(pk 3 6 0x184a56cbe5f91c67)
(br 195
(pk 6 9 0x2ee8f8849103d3d66d22634dfc1248f7cca4d92b97078f13b36b08764c6b0229d99b65de4d22379296931ad7f33af)
(pk 7 15 0x33db5fb7996fbbe190ec0d87be3723e0a99b4f6b5bfd234ad8ce19e3f89421b8ee3cfec372578f55ed2eb83982cd0155a8c2d3e37992cf634f75db1bf8e3cb50ecd292bf618f42358225273c121e9e19b0fe904d6fe96c9c2a4b2579f8d78faf0f9a91)))
(br 182
(pk 6 12 0x729ed6abff5276065adf90f48c97b4a319c255e8ab5218680d7e2e374241c962f4a110e424bd9291)
(br 188
(pk 5 10 0x17ad50d61f0063587c1a2bb90fd578430f8345a8f86fd424ae6f25718b5bfc5)
(br 194
(pk 6 13 0x3701063b9375853d765e023ba2c1e4414a2f726a3607b1963fdbb549fd928bc3ba2cb4b54bc893dad46c461394af65a82d84aff64ed84ae8f391ac5ed23296eb2192b2291)
(pk 7 15 0x43d3d67196d21ad31c9ae6a495d97a66c864dbaf49d52209b6240a9a56ce53d891178f06faceb5bf06b21734db063266df40d61ed8527d6cc8f6f378a22e91fe1ad6cde6ef37d86df359c9cfb06b66abc4dbec0d667aaf4b7f))))))
(br 68
(br 198
(br 204
(br 194
(pk 6 10 0x3aacbc0456e2a4993d8be2c467727621678a4049ad735ab93c8f3169ad96fb737b449900bf0edfbf8dc9afeebf3)
(pk 7 13 0x3a8afa1c8eab34af2d679516f6399f5b634dac95e630996bb1fd5e6da90a515bef3696e6a8f30f6bb47b941eb26ea5c48a8de0d94f1ee22e57a5ea985fa4d21dd1265e4bc6edff516d62dfd50bfd4cfd3f0ed2a6fe26938e9c6704375fb5c95bcee892d6b65fb99c6e355a3))
(pk 7 13 0xad746e4b3be997c04bc6eeb71f5069b95e81861b53c7bd59d517acb8805baec3256cb1eb72171b08fbaddcafbe1da6a4e27595af533adb99fba40092ce90dbdd75c83adbaedc6f6e9e9cc23f1207bb5844ab92e86bd5c484a3))
(br 204
(br 202
(pk 6 13 0xb6e6390100b0c548ee665faa65709701de03014ed44e53d932b2b84805e6656c997a7b46233d1917)
(br 194
(pk 7 16 0x46027322cae4a83baf78773f8e083e31ad70644e1edbebddfc98271dcaec2465e470df7d7af11ed618f5d8150c371796914b2a4b891f61c0c3b9b40c8fd5a40b00d055bb8895e6071f07009cd7806facacb5cbda6ec8b5fab3a65131b81c1c0597aec2cf52c2e6373abc97cec9d80b153dabbbd8995d778e72250300dd7a5eade7b)
(br 172
(pk 6 11 0x15c760ab5c737584efebb41e883a9eefe738a931e2c692e7b5e074e6e0fabcc9f12d9913d87b6146ab)
(br 186
(pk 7 15 0xe8761487b37c0c2e0582fc7860a3ca7f1a76dd901579c1c139ba2c8b3b26f68c8763a29cbe3b8cd1271f766f7992895bcdfe3377d82a9daf3e95cefa0e2cf6892ff579f13e90ab8a2be99bf579805e6a4c8cee7b)
(pk 7 16 0x1147507b0ef1532a0a84d6b4587b0ece51a6f3225714599f511e754c6af31594f3733bfc626f5798a29c59c9c466d17781a3cdd6db60e4eccbb54ea8f645e6033adae66d92b7fa9d6f569031d6a5b9657981b73902c69deb63b935e26d2f28a5f7634db5ac75e656167afc1a9cf6e617)))))
(pk 7 15 0x3cc77c231e8b0686dbe1d716f00d5ad61d47789a4f6dcc0d79e330461b88d3d7fd7594e52dcea3366e722646c65cc75f8f45385c6186d9d53accd8aa1b2f9d8c893b2f3db66e04112f97b6d4c7e90f42f3a23b1c863ab8fd4c2c71a8f4353987405bc78a70d99b068bd3a355d6ece90e9912579c79784d71f7b7e437ab8969090f5ea090beb89ad80bcf8a3)))
(br 188
(br 198
(br 204
(pk 6 13 0x2151551d0d610851e636137fd48d244af48bd626e562d5f29349581a20e169390730585275e8f3775869591e48997d314478bc9d618bda79d244b4770d2b09)
(br 112
(pk 3 5 0x9a19c60969)
(br 119
(pk 5 10 0x1089329ed918974f1b929268604918ef7b14ca2e7a90a2e9)
(br 121
(pk 6 12 0x2c46a1a975ac5e92c3fa41770d695e21eb87ab4f0d6ba12fa23865aae2aa2bc1f3a769091054121a20afaebb4c505dd783e46a2e3)
(pk 7 17 0xbe4621996fa93eb9261703fa41a79c2cb941c34d12f5693ade83fb091b49972e42232b7d1e0faa20ec88ee1b6a41cead26a178a2d252ee28ca45578586df436b9323ead3444c4b29452d0d092fe4cb4090d49e1771871ad1d5fc53a51bedf447182d6f98d17d41db7c7b0d021c35a6d5b0d3b84478d1ab552447f4c7ab8d11c9b5fc986a304d29365abf8684b4af)))))
(br 204
(pk 7 16 0x10a8bc5ea25f0b9d71a8a1a6934c9cd31ed71a53b9387042ee5a4e3a1a95787f89742217597e96e068056ba41dfcfade93b0b44839debf87cb5a440d1e26b5421bce5cb5e10736e52522b35781b5d6e100d44c6bce909b8695b98992d1e488c2bc0ca4912d16d9c7a932d5e7463a2c995d7922728f0d2b09)
(br 186
(br 48
(pk 4 9 0x1cd5ca44c8b3576066e8603370d49e17)
(br 122
(pk 5 11 0x3fcbe7bea651847f9158ebadf2284af183afea1a17148ebc982eb7d5ae9)
(br 121
(pk 5 12 0x97712b58350f8c3d285ae0ec0c63b30d1f1d0d4ae25a578bd1ddd7eb140c15e8ff50d09)
(pk 7 15 0x2356b17283d759ed1ac50ddb08d3f87617694c754a128d514342437c343e168f86860ae9961adff51f435227d245363a14e0225e150d0916d367aa76fa1702ec123eca60fa92265538c129d8e129435a4d43a854b629c23b07c66f36bcc99c8e86b9af0a70d0b922d3c01f534a1531e2e1b71e0918a6082495e50d0a9085cbb15445f5644a75e8f210dd7))))
(pk 4 9 0x334fb40d0ee0d5a095ec5691e93))))
(br 198
(br 204
(br 194
(pk 6 12 0xdc910dc3ddf95865f8ce682dbc254897a3d7a732cf35d1e8a731d5ab18686e1f2bb8bc751e59e6f98c24459fe307477015776f98cbc340f66e64dfbf17aecea8f391cca55e9)
(br 172
(pk 6 14 0xb38a4843d83d112730d632b06c857fc4718b3b19221a436c37716f3a5be62d5bbd84f49a5598c5ed22ffab50db11e1d16eb372457eae5676138c870ea589673d36b)
(pk 7 17 0xe562d922d8a8d122e242aa24c958c390ee3411b586e243eab8d09ce22464eac35ac74cc5948cbc5456b1d5fbf863f53721797dc7e8dfd57375af7789b2567aafd09b92b2fb1135897e3cdc8634dd7f4873af1c05b8c6fc2dc4c958968f5f2fe571626054e9)))
(br 172
(br 194
(pk 7 17 0x7347cc9c6f18e87cbd259690c64d869ecc68a2590cb514952278d7914cc78998ce868734161a4338dfc5fd3d96aeb2c98ea5c186bd1e48d8703e47de8ae7e94e57275c4ad75e8df96a14f8d059ccb5e243464e77e3ba435c36d2977f6b0bfb50f9969ec98eab)
(br 48
(pk 4 5 0x29c365b5d8a0dc92b)
(pk 7 17 0x17ed121b24b88a766df849d7ad3fe983256c35ba3c0e86b747ad7443d5ad597e5eba7a80a3d2515bce6eb6e2b2611ce61a26bfe81a92eb5d4b1eabf17f0563ef42e47baec5e62fe1b8fae4b13e1f893991f235769b23ccbee1b9ab9b5e905d7ed242bf8f4bf1b115c5eabf90da8bfaaac27b6cf21b32454957f697aafce6e34bf1cc6d6c07239590a611ed691)))
(br 124
(br 91
(pk 7 15 0x2f5ea29bbac5e6feae214b88d94f5d9b97c9e56712b4202536f71212b1237e13049cd7fbd75b72f62aecbe2c56787f2b4ccafc6c06afdcd6b75b72f1103e7ab8a4f212b4cdcde577f270451f7932ede63132b5f991b5f)
(pk 7 12 0x8bb9d50d5dcc5790d99b35759b9bd037b97a8dc8dbd4931f7f12c5f8f45d898a9365653c450bea86a6c8e346a3b8443298f4bd7e115af8f72dce2eb38bacac6c2fc791e1b45ab1278e85c1a44a63bf1e56bf7329ec9d4735a893c8f0df0cf0b214c8b166591e05ba9))
(pk 6 16 0x6599b25305f4a732225538449646af06d5ef2bd2148eb8268b5e65d6bad7b14a785e42a292911b095c4965ab5a6430a9f4cba29496b2258f08494cc58eedf2b))))
(br 194
(br 124
(br 204
(pk 7 14 0x9dc588ceb0697eff1a7b79ad40f8353196f4f602d7641c8b31a8f38a3d837a4152f1d5a9a88f656a0efe4ef1c6eeb29d1e4d765e0d5aa7b3b83b80c79d4bd8e1d1aaf561ccbcec91713937ab)
(pk 7 11 0x3ac555aaed153d8e4ea06d96f2f2192c8e269ec8adcea1180b749fc576370129457a9371e1d24527b88dc6e63f549f1fd60123d6b2bb9963a3fd90645b79b46d9db1c8f6f2f372923026b7f))
(pk 7 15 0x71843155bb89c77a06922e27ac6bb7995a922bd869c6948f326e6f326fa24370f77e1e39ec74b57915e71e641cd7a3c7db4ee09d613ab7ccd2db5244346b04babb83e1a3da2aeb865bd64963ce257874a5bcdc653d9693b5fc2725af5f8af0735ed4346b0bf86f8c430f6ba912397a8f332783a4891a35ab))
(br 172
(br 202
(pk 7 17 0x5adbd8e4d7408b1c6a03a47a554b67375934889c78eb5f9ce3d90074adb35949de84329d79c693d29247f90e398f6bcb22a978d41f49c87a5b89a3c024d246a73256e8407da4f48b7e276f8dfcd217e92506c9ccb0d541ed7f24a6bb5cc6b)
(br 200
(pk 4 8 0x1757e4a178759a5e273795b4afb1dcc6b)
(br 204
(pk 7 14 0x1d38dcc97869d37c9907244bc1d0fb49ed264ee0f2720ed71159b35c78d2dd9bc6f41778f78cdf49c849171eb38b34f6aeca31e5ec105dc75765ef52447f0d38d2dfc3a06a138c1f6b8fb0d2691098e90b1de7a63c69273d8b6277da89d5ee2e619277e71ab)
(br 186
(pk 7 15 0x1792944975ea57430b81a111eae88f1fc35285dbc9a1098bb099759cc8606bd4e34a9109b4aeb747842ae688fe4dbed9a46f9373646b8aa1a0350923e4e307d280d4ababc8e1a8e08aba574cd218d3fcb35ed1542aa542d73485d9a05ef495ed1563c39dff10c93d3760687a4f4af2f4056ce6eb1fe5ee24c3e719d)
(pk 5 13 0x1938c256f7dad924a45563e114daaeaaf61e89c2f65161bc3bacbf2f2a9fc4f4dd07b)))))
(br 124
(br 182
(pk 7 11 0x176171f56a3607c4ea7d2123fd6dc1a1dc040d789822d858c2e7632e9d845d643aa1aaf4c9b9081044beeb531e3e8c9ea7b25bac6cbc5f2d6fe5e6a2f06dbc725e4773037eaea91)
(br 186
(br 119
(pk 6 11 0x5b06cdd6d8ec8ee07b49e0f8a7d85b4f0ba6112f8ef86b2f97a1f1eb2a4f537253a6cc9b93b154dd481)
(br 176
(pk 6 13 0x495ee202cf1aec376c1b06ed9abac6e57a4aecea2441ae31418d27f55ee26aebfa0dde992117a73f1a76d3dd67ab8a3dfd31b7)
(pk 7 16 0x1e4f5bb4ec916f116357308916daf21710d85bbb65bcfb0ec9ed49bf88d86d08b9af06b5f93b45d9f1fe8dee2365e429b06dc4bd9b2f485d6528a53cbdb65a9977585d9539d44ee2ad4a703beab3b3d65a8e78ff407c8beb642aa152dc3c11c83ebd8eb57138ad4b66e04d40c6ec80dbc8a3d07d7e187c5b99b06a03bd78e76fd439b7436b)))
(pk 7 15 0xb51796fd4eabb21dc9c5b922a3c6bed992dc7875590ea85ee3bc84c83adddc35ee20e5790f1a566532f8dcbc0ccb1cbf6fe85ec89d4ca3d3d9c8eec75b41e7632bb0bb239d37c849bce3cde65855a9133865fb7ccb20e3907665972bb525323898d62f136f2f1cf7cbb292665c3635dacea91)))
(pk 7 15 0x21263ead5246d152213faca46ad835785eca8d0607c913c8eaf48434c6951e094a6b0c6b2b86c625aee911d66fe47993449d3b88bc364d4eb517c5478b5c6b29103ba06c2f455b294690b89a88d04de5468aabcca3d281dfe152b))))))))
(br 114
(br 194
(br 204
(pk 7 15 0x1595c95a6b659cd84050ee8bdcaf5e6612b33b988c278fe6bbc78d3db0bec27a3055ea572e1124abd11be1ce698f2fb46b464acf19cbf167935fda457cb4abb83e566211937337c138d7e13dabbdf9c6b50af1)
(br 124
(pk 6 15 0x1cf5fad5bc647e02afe434f92dd6a79ec383df06c1c64aa1f94eeb7971bf05399bf269f7affd7f41d9b1b063b0b9ef4f8d54e8a4b5ef7)
(br 196
(pk 6 13 0x171b3e18a52d09e02253c32371a0b11b25ea55d2edf84fbf8cb09190c27968324ddff1b8e7c1cf9f250abb57e3b32466247)
(br 188
(pk 7 15 0xec7214e7e65bfebf8367c23057d1886934a2539ef11ad09473dfc3379cc25ffa316a864784b53e1ba78de4cb43427c35bd0f0f90e36f4ae7a154f969bc9a7c7e5a6f250696e11689e8e2b8d1794ab)
(br 116
(pk 6 13 0x1f17b78621486e2750867507d3585efbcf8c6141686268d57bff2d16bc282dff5e91f9e0d0ee0d7ac960d1f94e14e4c2fc2ce08fcb4e1a2d0f8d)
(pk 7 16 0xbd5dcba44a6497ba6b2f3b94808a49fd97f068aa1f9927b5ab7b152933f41fffae86a27b887f5fd359d5bc5adf0d83e03596f399692574c7ee44047f73a9ee459ad2b784df8daebc34a2b59789796fc6f39b9e67e8dffc750db9e12dfca7c784ac7b8690d7e5adebb0f4f840d88e4b456b86fe1eef90eacaa49fda3))))))
(br 204
(br 110
(pk 6 15 0x34a3188d2d76fbf2538d0a90b9732cbf295acc6fe1c34da78d7d3b09ff6121268dcc130eefdfdab5b9ad1d68b6dbd5cb7717)
(br 89
(pk 7 15 0x38d72e1772cbf7ba89682e5adecabb42b142b4cd204775ec3ff1ee750db799bd22b05d8aa0e1b6f653505c725c9a5d4fe355aee595b722e395e05e671aabbe64bb1dddf6ff2c7f86a15c2512fd5ab904c5da6fd7b0ffdcc7d8d9edf0d3484cbccb235621ad33303e8a5e42d36bffa3)
(br 75
(pk 6 11 0x71a4bffb096930c5cc0ae342e0d0b4fefb7dcd37213f5d797fa4bf2fdcb39f1a85628d3ff39becdf5adc6815318a3)
(br 201
(pk 6 10 0x17e355c85e94a42e2788c1713d6b20e3b308ce75d25b416b5b1c2e0b9dc72bc41fc675234d26932d582f2c055373)
(br 117
(pk 7 16 0x1163552d12c36bb1a88a81da472994427a302d31aa71a84ed74c8c956ec4c29ac63cb88d76d27732cb620ee5f1aae4dfff233509e144ad9f68c42b8d234b7f1aa03eb85b4f8d5c84f1d9182e13d85e64c74f6e0e5b2613cb76b136dff898f36f2d37c34d5ae0ec2789d6f1c176509e2dfb695d9dc33a76563b933973)
(pk 7 13 0x3729bff92d7e5fb724b5397e4dea4b66dd69381373b6a7f73a97e478cbfedfa456d26726e6bf819cb57f087ae94d6c672dff8f45c390e17d24aa23d72effc6b9700e266b5ffedbed1c5))))))
(br 60
(br 88
(pk 5 11 0x18498ff10cbcf25efa7053f9c6ef264160ee5ff725886b709bc628d26e37fe67)
(br 92
(pk 6 11 0x17ec8b265fade322bf624866f732ee7b9f597678939f6ae8a7b7ee3dde613fead95c99dcc965b72cfb5ee53a55e32f33ed9a4b5da1a7cfa9f3324bf4f)
(br 116
(pk 4 8 0x13568ee11c2670a70ea87154526f6fe4b)
(br 188
(br 75
(pk 6 8 0x1aecd1ff4323935d9e6bcf70d936b9bd7b9a7d5dbdc9b4be439af7e8bd25ff84f26dd894b49fdc5)
(br 103
(pk 7 14 0x49bed644c2a25e7ddaa87799838591afafb591ffb9eb4038ff133fb7a8de8c7133cd587644775affd696ab0ee7a89379ff270a499fdf66a1fc5bf5838e1ad6f1fd7c996d61c9dfdcc4cbfac3a3e4d7d81135f77a5)
(pk 7 13 0x258eeb6f36f27ff2ddfcffaec993b45dfd1ef723c0a5096f57b93ff899eec8fd2194f7fd708d10c7f1dc9b8dffad1f6feffa53fe6a7d6f4d727cd0e4989453eb93bfb9836de7b86dafff263fee34e63d5ab637adb5fff5c933f9ee4f66f2d30d4e18e6936bc3357ad463f5ee4daed2f9)))
(br 76
(pk 6 11 0x7a99cde5a790a4b960e5bfe9b7fd22aa7d2755490ea65f2a249a3a82eaee0f8f51a4771a2d92af0f74f11ae79ee5859e9cfed4df927b2512d1acbffa32fe6f8573e526ea36943)
(br 178
(pk 7 16 0x46afe3fc5fe2b4f1eebcca2f96f9bd6c32db7dc1d9adf44b683af19a4a2c37873f90763a4822bd8c37dea84e3fa9264ccdf035f764b697093bf8dec2b7e4361aa91c927ed09ecb7120d8f22c30db867f58d7203b8d4d7fffa30baffa62eb7fd5b5e752c3b9ec8915218db099538f77ab22c72fb6de6629ee6f8a6537a472cca9d7e8a436f3a91579bdeefa6537df)
(br 202
(pk 6 11 0x6fe126bf1ff7f5d3e92c4b64fadf1748d3750596f087a5f70d6d76665fd75332c7fa311b78ff5d692dc511aea543)
(br 52
(pk 6 10 0x2d4665b4adc516dbd1b4817ba7bb2db6f8be446d2fb11b4a5a6c46de5eb79fdf6bb32f342de9e5e4d5d13517cbed1a5)
(br 72
(pk 7 12 0x5a7f56194e24b5ca56eee26ef8b51b757f2ebdf48bd3925912daefd187ff01867f07d25f48ed3744684505925e57a72da2ad3fff7462668ccb488c2e13df4d2f2d709efa172de590dd4b)
(br 172
(pk 7 18 0x1f56a65ae8ade3bf94d67d1be7f4927ee29d2c7ad275135b492d9965d0da4b4fd3fb96d25a52c1774164693328b0eef757b5a5dfa572f732dc48f6c43d2f6bef1365397a2dbf3ff1094e8f137da22e4576c8c317a4b4fd2e84559177267ba784fbf927350df59e2adb0b1faf75e755da2f97da5)
(pk 6 10 0x3be6f8d4fb08ab7be9384de4d65f5a938b531771ef2c5aaf62996f7d379912ccff6a6f4dd)))))))))))
(br 178
(br 92
(pk 7 13 0x3ec7fad6e249afd059f67fdf6bbc4a319061936a7324551f49fbebf3ae9196b8cbedbefc256ba192df68b4e9e3ec671cebb4ae959aecd654edb9deb612c7fe6a71377c7f8e5f12ef87d2af)
(br 216
(pk 5 11 0x2fccd993d486e2bf33c6b096a434ec737493dea4dae886bae21fde75185777937aaf)
(br 76
(pk 6 13 0x1e4ba4abcac179974cb5451f7e43ff9cb21dfc4d99d269338ffc95fc4d7ff5fbef887f9ee756f6e6ffc8755b5ffc1f37dd5e7938cbd24c9c699ff8ff19d7f09fff89fa3)
(br 124
(pk 5 9 0x1c5ff46338fabb4cbfe1332795811ffd27debdeee275bf)
(br 188
(pk 5 13 0x95bd0c8c47d9a367afc2424c8eba3ed761dad712e59310766e1bf975795a4f69ee3)
(pk 7 16 0x3fef76f2d80ec25fb796b0fffc0a7ffefae4ade7f30fd315fb8a3dd1f7fa786c3ea8ffd7fbff25f8e5071dc4c19bf2aee43bfff871e1dfdfd7836b6e261715e5d4cf8d16bb6925efb0b5e675c22ee78c7741d7f3ff89718c8adc569e5b5ee26f6507dc57f2eed9915d9375c17766ffdb95ffe887142f4dbcffc98ff77e615f89ffd590a3))))))
(br 202
(br 172
(pk 7 17 0x16cf5c35fd785ad54493dba7d1fa7c10cf5c4b57d62b4f79212ec7e4971b7cc70b47adee5dc620ec75b1707b268fda82ccb9f8af2425667ffe11eeeb8a5fdff7bad77e9f2bd26f329f213fcbf261b2e8f595625f41eda7c704857e9fbff1)
(br 188
(pk 6 14 0x1760755ef841559b843b6397d3b0097da5c14585f01430b9085f430ff2cf44330cfa4f7183d5c6facb15457c7b9b5475d8d4f409bc6f433dd3ff37dd)
(pk 7 17 0x2b0f55bf8b72fa5a30b824d27188dfc6fc860766f9aaf4cfddfcbfbe979977ddd1fe5677cdc97ad865c56f56c4705f4e9dd09bd504726deb6ccdfb9d4bc09ddeab1cbdf6db7998b7fd20cb263fddf276dfbd087c308a2c055cb8926b59f61132df397e3d507f7168969e1a2d3b2d60498c4d4c74ed16024dfda737f9f05d94ac315fb890efe712facb74bf3ff97)))
(br 188
(br 89
(pk 7 16 0x3f8ee17686048f5708bf928ee6a92c95ee8dbd0ffe2fe3b91e1ba51da4bc26cbc6a06d92a7cba7e62421ffc47462fed223a1886d3748dcf1bcbd9abb25435d2312791aea1b4ffc7e5af0498861726adc13d)
(br 103
(br 112
(pk 4 6 0x6f432ec2e0be1719369)
(br 124
(pk 5 9 0x1ff25d7ade23e172c11d6affbcd0dcb236f3d)
(br 186
(pk 6 11 0x13faa1f929e8463f9ffa171480ae85fec4613c65c634a701bb0b8055cfd81c36b1ed93129342855bc0f75dbf08fe7c8faf5d794fe4fb9717497f542ac893ee09eaf)
(pk 7 14 0xfb5da1ad210b937934fc161eb790a34b6defa7d5dad021edb796a1ae9ea142a2d5d8ee386fdabb4168e7f088d74b4ba4bb7af43e5f00dd86cf47f68847bd6c3bb1d6d74a4beb4983aad7091a862187d08b6150ee357868e7cffff))))
(pk 7 18 0x4fb79e9589f49e08c0e62c29f268c327fcd27b8ffe0fcf5befe2da4f7f6f4f92c5a011dc22e5d3e7bb092e8803eec89fffe3fdc63dd3e8d27a157f6aeb83ae2d05c867b498ee385ffc0b8c45123ff89bf87cf76f26b1c9ac3b82943827a14efa4a3571ffcde5b773471b49356bc27ffebf8b3d7686170c48b66b2bdc054b47febfb8da74f)))
(br 196
(br 210
(pk 6 11 0x17e0faf456e18c60b4f94525e53e108c534fad84ea305a311976171862206d765e223b899f0c8d7cfe30ccfec1ee1b5dfddf)
(pk 7 13 0x3cbfe46df9961052e9330bdb02afcb59462349e85414ca93d7bc81ff24287fa366fe6e51ed76b6172edff5d1c6bc295a5118f43fbf1c50c8de083fe25f1ecac145d922bf2c8eb2b5df918f7f5e7171a5310971d48e498628f5c43a8c8c51f94e864785c1bfcf84cd0583e30df6fc5c3f2b310c5784cc377e2e310ecfe9f03e5e153))
(br 200
(br 101
(pk 4 5 0xbf8707c8b914adcb7da3)
(br 186
(pk 7 11 0x179328935d295f8c327b22d2e4d8abf45c260b6f48c2e3f401c2e3f6185949fcf74f936f49c14ce935308f5c4d70571d50be11c23105eeafda5919649247f69d3c758ae3f44fbd7082aedbeb)
(pk 7 11 0x10b49dc4eaab63f8c53e6a5a495110726f1cf8c568cb4cefd19c56cc8bfbc6971b66971fbee5a0b461c871732c7a7be9ff898b3d84b646b0a5cefad238c8f4b6291568a4f5b796eadd)))
(br 92
(pk 7 13 0x964da9cad2775bdc5b53a4eeb7b9d6fcca757b997ebeda44cd18469f05def6ab634234f9125dda53386dfff9bdf44dbec68bb80fb385a6ec9119c69f5d0114d6fea7c8f645efb9acf0d7fa7ef7cd2b1bd3fff1554e20b567db72d2af12b5c5dd3e4c757b88facf65af2474ef34faf33494c933fc92a2f33a71fe75465b25ae8debd0bdfdf66fbb24bb45a6ff4f)
(br 76
(br 116
(pk 0 0 0x0)
(br 172
(pk 7 13 0x755491fda2ee719290c1f5124d0877e0fa348e07aae574a71335cf4edcf9bf5a1bc3fe4e349431e545768d65ffc10c43bff21b32ffe6ff1043ba2ed17325e4ce3ddffe3c9c6926544934bc9264bd1a14efc2d6efd3d9938c87ff1fe0f6473f)
(pk 6 14 0x35d9a1386d913fab0ca76ee926f1c56a4b7df871ad6f4943036df7e6f433f808adbf5f74fb7dbf85399ba29cc8bdf6edfe92b)))
(br 116
(pk 6 16 0x7e28923449f1ccdcf71a311821a97d8ef86f47ab1df69998efb43c2267a24df461458e7057a3b9e996fedc25b08a377c8faa0dc8c3e1a66be53848cd40fc2b7f)
(br 172
(br 112
(pk 4 8 0x46b788ed266fc84cb)
(br 198
(pk 7 14 0x6f17324317e53af2969e65bce2ca719966617432fdd6ca1f0a535ec86a24316d9eea2927ba499513f97e92643e365fb8932f457b90f48862d378a16ba2e83fd34490d62cbc57b17b5d16db4dff9)
(pk 7 12 0x1f6b7aabd96dbc4e1349bff241c275faf06f89c9a5c2ab1c8592cb62a8c7bff2fb37f54fed2086d99ba13cac32188693b0f0cbaf243659a886426585c07d969c3d622db133434294b65e34b8937c864732c278ffbf3f3e97efacbe37f)))
(br 124
(pk 6 13 0x167b66f86e54ee236752f7bdf8b521a7b0b8d9d403ee5e7d32eb3dcd12dc88e33d554755f6fd4f749d994c5b26de8fc51d4f793c86a7229d5bcbdee1dc86a72647e58cab)
(pk 7 19 0x17a2a3e0ec30e6d11cf21b0f9fc0f94be8c3ddc06c964dee420ff2d96f3ee2b4f16b7f917c6696dfa67f3962dbf5e1e9317aeaa65a8abbb78f41f135889561a6dea3f6fc87ffba32c7a420f83e9f5dc94f4a4fe3265931332efdc7ebeeedfc46b884b3dc068822fb1f9fd6a769213c50b47fedd5fc7ff7c93c65dcf186bf46ab))))))))))))))
(br 104
(pk 6 14 0x8a8c3415cba3c0d373de2a3c79befb92a3da7d172e0b9a25d70c869372e0f80fb7d70bc92d5d617c4fcdbf7d207cfab0f7e36c9cff8ce6934f65b1f2d7052fe2deef)
(br 194
(pk 7 14 0x5724a0ce9cc8ca3d7e0db32e8ba0fbe1d677e5f9892fdc1e24704144f2fd8d19660fa3c035f14c7a4d7703e18e25c60a3a0d9f00a1a46f747c500de43e9f05d70180d060a1f31a7d7b499c5983233c613d291ec8e323c29f129c6653e1797)
(br 117
(pk 7 14 0x12b343cd8ecd7d3d1777c0f8773d053383b0dc0b1d9afa2e03be10d189e99d66dff50f4efb016440cc2350393bdc3d60a86b7db0df721749a495a252788c064dff72cf434477ec62fc5c3d33acc5dad8b67f7d8b830577c2ef7e30f0e4eb31d89e9f)
(br 159
(pk 5 12 0x1185df5f60632c0f86237d0bdfbbe0d04f1898d1e4dee3b3972bb861d81a347dab54fe9)
(br 124
(pk 6 14 0x8d3b69ebd94ac38a43af5f20a9f2ea7e2c7708f5823b90ea7652e6dd93d5b96a97ce9dee66c4629c17557b8a450675bb)
(pk 7 15 0x9eff806e34175cca3c5c0a8f4604f5d3d3380664342e7bbedbf90dc27bdc8d1e11ebaecf4328f17238ae377ecc02e0adc183f834281bedae0bb9fefd66bb13c4a63f747c51d82e037bc547a7c77ecc5995f5dbdc66311e33832311ae8bb996c86a7dbe8d))))))))))
(vacT 86))))))))
(vacT 160))))))))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, false), (130, true), (131, false), (156, false), (154, false), (152, false), (162, false), (158, false), (160, true), (120, false), (84, false), (78, false), (80, false), (82, false), (184, true)] (rootF 4) :=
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
(up (br 202
(br 194
(pk 6 11 0x357086e753ae5eed3f1bdcbb710e0ee673e009d399fc0fa7dcb81e9f00bbe08aad77c27e70e56071f1b405940cea6395cfe33)
(br 200
(pk 7 17 0x5fba01d676164848719d3e5dbcbb9e2543c3695d161ecb79cb8f5b86687b7003e5992b878f63e85433ca386033fd163d0f9dc50061f3970360bc878f53b0cd0aaf19e0d41f1f9fe700766d219ace719ea4f7f)
(br 182
(pk 7 17 0x17035aad9834d2e703da292e5cbf9487087d21f82739e91ce5cbe72f948769ff8cf1f0a2926e7ac8ce3a4d8c3d72e255d9e7337f2339f9247ab65e492ffa33cec3c0d478199379921f48fb5b4b885a763d3988770d6f9c74432ed10b10ec9e9cffe1e338cf1991e1719d6c2fa890e8b7de91470ba66fad90fff1e8e8ce1eb1d5)
(br 196
(pk 7 12 0x12e063d2f665a16bb5f699a0afe1770c421ac5e6e3a9d37c414fc15da4d647d6d4163fd31057fb2be9344743f3966412ccae70e56376f2f20883f7c6ca73a1cf1ad9040487653f88656cae72777ff0f)
(br 204
(br 102
(pk 7 18 0x4bb1f9ce6d225d8e339cd28e72bc9c6707fb1f9da4e69ad44d84aee720a524e632b8ce2ba643b540b0675720b0819db6c0f03d5d8493f385da778c23b03d5dce41696e1da06736165627d9ce9dfc4975501c1e4a9b771df4d6cbe6ee33b081cc9075436eee3531b98c77fff8338b8ff97d6ee1d94d4bfbfec742a33cbfc597f540c9387a7767)
(pk 5 8 0x4cfb21576f3981f209098dce5718c7ac241b7ff))
(br 108
(br 116
(pk 5 9 0xf4220d49d664d30a091f1d2641e70fd1f458ae3f261e9ed29e7f33b9c83ff)
(pk 7 16 0x276746519a66e262eec3c309ca9b8195c865f19370337cae430bc9132b81c517c5f01262fb681ed9764d9579fe01adb732753d13b008ab6df617daae6da26ccce8f5044ddf16d927c32ce3f9e89e919c872091c1995dc86573be439e8ce17a73732fa3f0ccc7a44d49c472b319c30399d66986710e5e11739edb1a43533a6570139ad9fc83ff))
(br 102
(br 188
(pk 4 9 0x21c983556bf94788f65358a5e1a1769)
(br 180
(pk 6 12 0x35d3b1c9921f9cae370bebb6dbecac06b76794025f35d7f016eda369a5ba760bedaeb737d80b9d3bb656c9d)
(pk 7 13 0x51610e98c5563af1f8bc1a3c651e255e8b7f03503d998ffe2f9fc8f21094446a4ffee71f81f0c37deb521c0c044b9b9329cef8f41baa43b238cc6d700ce8aac70ec7b660d21034e671b7fa00b26e631271fa66f9b4d5399e0f0c7a18d32f9afdffe9)))
(br 188
(pk 0 0 0x0)
(br 116
(pk 5 12 0x686a757d413547f2f342d06fe569db49d4cc98376bef7d66a76825ecf2b5e4ccf)
(pk 7 15 0x261f076b25e63efb49666e0f8b34baf19e1f98d05b0f0f9c6ebb4554ecde56fa77aaedb65ffec00a2f35a4bc0db8e642355ed25aa5fdeda6f3295db95a76b6c81ab1eed39a12b378f2a25cb5b3a625903b2788e7e2d9d312c9781d9b499e5b328bf79b9d0ec67ccd04e71da99907fe15c7f0ed33413d))))))))))
(br 186
(br 102
(br 94
(pk 6 12 0x2cfbe6f8c97a3c2e58e02dedf11c7a23fbe0a6e3a5125f270f63e43a4f23a0613bec5ece875ccbc8fd56d41)
(br 180
(pk 7 16 0xaf62375ecebec1206430133b11e12ff8f4554afb021af859213ab35941d730e90ecaf52964bd94eb9d405b8e65f8f17cdfd52bb680694398aafbf394ca3a02da25cd1ccfda476aaf0b6bb0d6311c6b)
(br 204
(br 122
(pk 6 11 0x7f2e598f62fb00877edcedc238f567691d2cc8385ce9cdb562fb64658e76d7db24aa485567212f7a82db)
(pk 7 12 0xb6b38f0deccc6174abd484e86d798edde630eb7b2a4f6c1d2676c784f1e77bcce1bfe7698d95b83777dff5db5caed27693acb99f4b36e634ed94278e626556ccc601171e9677382e4d669b0ef1c7327613eccc61702c3dffaf04c16ccc61763af00e7c2ceab331b72105c4f3fa5))
(br 228
(pk 3 6 0xdd67012f836f)
(br 122
(pk 6 15 0x1ea437384f0a93c7da2dce02b213e28b9b98403e8a90c76855b31d9c1b8507c44be9d9ffa46fb9cf5d7f208ad96737f4996f579af34bcdea7459b348d64ddea13df)
(pk 7 17 0xa5a7a55904dbca53b45e9efbd484e87faccc6074c73b7d6e422ce14c61d0e9beb3ef0d5e02acc77bf1fa5cc2f59869e09c6013aa971c1ff944071c745e53c4f4798cc832816a8aa8b4b967ff31804458ebcc9a7c786991718ba5))))))
(br 98
(pk 4 7 0xe5f7c0bc31eb4905ff)
(br 92
(pk 7 16 0x11e827695c3dced41796f26d7695653e374795df4effb79895da55c62f3243a469f72509024822ee71b34fbf5693d7084177dbeb5acdeaae420c3be2ee5cdf5b5ebed3e9473386cb72ef717ad4769c68f4b144f013d15cbbd41f7c1a9fe7)
(pk 7 19 0x379787404183acab86ecd5726dbc42acdef8321170ed0bfd76d720cccf5ceef8310509df855c3e5dff2666b861a1566f7c5c4f1901aff0457cccbfdf6638332fbe37a2af04ee663a05f41b7eb8da1235c1bd5cb335aabd1e09ec3413f07e3a4367a55c87a3347a5e1a7692808bee1532f34de3a94fd6b9f))))
(br 204
(br 102
(br 198
(br 180
(pk 5 8 0x2fa2c57319b516bdb700e635eed9aa65a6ff)
(br 181
(pk 5 14 0x1b5a1665b9cf698d6715e961356ee13798b945e934aceb332d8649d0ce3561d525)
(br 106
(pk 7 15 0x4db31243c94e61671dadfca5465a236039a8ddce732fb6ef17c2286f72cbe4be73929924be2e487d20ed56e74aa48270da7f40ed9829340e1717b01cab39950f46d8928a575b4c17496915d3399d1b95d8070d87a7163bebf7bd5)
(br 161
(pk 6 10 0x15a3d7ce615829b83f29d60a1707ea81c39808d41f94f18d41ec3f4676aaf0b33abde501e742e33ea8730149cea1166742bcaef86d7fe8756b0543d1)
(br 206
(pk 7 16 0x5e56c8842b3878d40e18c3dd724e64a125a43c6dea53cf229fb908bfb66ca1e4a070e8a958ed2766d2e6bc1278b015f6617d720e03af626a60d94f0f114e69a3b544275faa355f6cd677aca8364a27ef09a1e7821b0c9b227da8f2175bd473017aa6d99f44f1dadcb550a257f90a6ef30a893693c16e67)
(pk 6 14 0x92d20219c8d1725f013b5df6ee730871f5e321de716d592eaa039a96b00e31b72166d730d2c68f601e57e966dd670f31c538ed038ce953))))))
(br 124
(pk 5 10 0x37bce0e744c8e320670e0e8761f0828b3ab58ce4770ced3183b5df1d933185)
(br 180
(pk 6 13 0x39c1cf39083319555dab121c7f06bcea43b0634a547b12c544ddd344d63bd96a64d72f6d32a0e1dab3326a8b22ceabdb6b7732b9d)
(br 178
(br 121
(pk 6 13 0x26e581eee213724d4522c05818f859d40e0ff48b53baecce815ce32a2ca7b33ac83a4ecced01531d1dac668582798e28ed1780cc63b62c1c7267)
(pk 7 16 0xa98c514936d998ce8ddc471d5ea294ef9317835fda3fc09c6a45c91fd7bac3c3af0f06c5ef326a316eb0e1d7b6d0ff5707b33bbc0edcb5ea210879d65d9e49b5edb66953a22ac6758bc298c963ed86f26743b0e9323d99c138cc222ce932398c34ed1776c2b5dd9a2d252aeb3ae76420e3fa8b282b25e43843b07728b366b5319d19c7683))
(br 174
(br 106
(pk 5 12 0x2aa4c0c03759c383c948702d76140766032523914ad2a922892e30e8f45d99d)
(pk 7 13 0x18e92a26a4e4db93602c3c352910b1b9d03c55c33da23e7623bd40a1b4aef0743c27b718d9a6efdf70d77f40e88a24d169724e8b59c271e9a9f419276f26dc8b49135b84ec71bbe8372a933b0f5e2f4783ab384e6a95de197292b66878bcd435491384ffa0603d9aef9820615bc5))
(pk 6 14 0x23c5fa22f9fcbc45d998ceab10685cbf248399c4c937fad9f7aa02522711ed75fbd9aa658be37ac60efb668ce5f498b0b9d16df6be172b163c5b25247))))))
(br 198
(pk 7 18 0x24e1d2090e5e2fd54d1372e3380a564d3477998cdb9d6de4ae740ae791ab64ece06d5ac9c901ccba8a6b9c295bc87e8e24a2cc2b339a5534b39cbc951e71ce9a735e410bf42f9d21cc959363135ee09f3dceae59512f7d31abbb14b7a4e0fe9)
(br 178
(pk 4 8 0xbc2e4ec70e2390933188272dbf39d)
(br 174
(pk 7 15 0x8414bcc74717abd8d4280cc6bb5e41514a135dd88740d62053dd954d1e48ca8d4a80a93403a8bdeec95030a578a0322ab32698d059126f4e5d2e4c5b36bccca0c83cf0dab1bd0a4ec698db817f773c3aceebe59926a6144b0f2d1ede606dc4d0dbe5e65f9241522f20db1b97ad8e932b72c82c6612cf27031feb64d319050fd)
(pk 5 10 0xc2410a93ace2ed59d842905919c927545022482dd1511c949ac6939d)))))
(br 198
(br 118
(pk 5 10 0xa4dc8772e0a3d4f95966b663290e83663ef9a8fc670cbde52b6147a33)
(br 196
(br 108
(br 201
(pk 5 10 0x61ee95876995c575d5f1df355d1e8765b10b2e58f848214961b281)
(br 182
(pk 6 12 0x49516a925443e1f6b282c929d445f57fa51bb0d8e7fabb26bca2f25e5117299930ff55)
(pk 7 14 0x4475925e1d4384d6fdd24a79d43f2b1b1147e75eebf54572bca79b790e611d73af63393522d88948bd6f0a8904b61b26bfaaca2b2bb2822c207098445dc281b99e12b8ec9510fd1c5b45a0a897dd9d65ee1acea226eb1b0d35ce8b0dd277ba7c44512f4fcccc4d9904ddd6c8274670999f888d476cee7570153366c9d1ed5fd)))
(pk 5 9 0x525dc31d0876ab2dfe1bee70a3b6c26852bb5445f47f41))
(br 180
(br 201
(pk 5 9 0x6f5637570259024da1e1981e199497a0f0cdb408768edb0da775f)
(br 206
(pk 7 13 0xc3657d2f9bdb4012fb2c424495c8b39ded2fb7752ac3192ab1aab5dcdc793ab698d5c2f8ee02ae7e9f738786a6d5dabda88092ac25f523301e19b1503864da51439480ebb97b57bbdb)
(pk 7 13 0x12751c44aff320d549cc24b664cd9f2f9dae70a424e610ee7824df0a71a4f3b463e756571bd6cbe1aa9fb9d93ea8e6fb9c5f7937edb7cf86a8d47aca4ff55c3c254388ebd8943645879b46a1221c731c88e76955b633)))
(br 228
(br 201
(pk 6 12 0x3394ef90ebfd3e04ef8ced775ad7faf9d61fea9157d651073f1dc8e995acee78b3aff0f2e88ebfcefe932d6719c76af8090e33)
(br 187
(pk 5 10 0x197aacd3e5d1729f3f2173c025f2b31b9e9fb60790e21cd40f01ccacd76db5466e7)
(br 117
(pk 6 11 0x335d2161e0661e33db6f18d3313ba6a098ceb38ccaeba1faa04546656c31f0f4fa1c2694cb3b443a7c76e9)
(pk 7 18 0x5f794a8ccdc79368ce438cf7a7c351f8d374c61bcdf77b337c87318cc26b33f31fd4f95b9e1f242ce3373c3cae9f18cadcf4fc91aa4a079aad6334fb9f781c326e7e99835cf21cc6efa7c116c97ee9bb97d6b5da33529fd20796b36af7781faa85f37ba9256e7a7c21c3d25aa33844940f19f78cf086a252173c0b95fba8f6e7e10f4fdb))))
(br 108
(br 124
(pk 7 15 0x15bca4e57773d906e335fe56fa9a26a4f1f326373d3354ca4e1356c32b4fe9fc4d31b9e2b938a24accd95dcc6e7b20130b520121c3bf45fd510efadc79b23cd96f025ad336bbafa9658438f0e046166e9a3f7d0569bbf542b999352ba67)
(br 188
(br 117
(pk 5 13 0x5729a4ec2b63f8505dd842a4ec11274dea332b91f4f98ce8aef749f3f)
(br 201
(pk 6 13 0x13463d72b3b72b1e46694023f09ac6938fd5d867ca2bad3d14e944ae016573ca4eaedacf72b355e4129aea9e5ed70e8714bda21d4574f6ad9bc97553e77)
(pk 7 18 0x29c7e4386e9a4e459300ec3aab6561a95113fa5394710fd296f152a7d17fb342535d9f8528dd2ed596ca55ca2ddc072b0acd559c470ed2e1298ccba00e12bb2c52e905ae1c12ae5762fe8bf7faecac981ba6d7293a892108ab4f0963199d)))
(br 116
(pk 7 17 0x60a4836e79fb9c29955d66025fc10dad97877d515dcf7a14751f14f2f1c86d6d1f3fb1a05291d04dd83f7949deb6b3045cf04d8d5ddfe08ad97c7ee75ac7393473c945fe094ea42acd1ffa3085025856693ab8fd1f3f8b398d7cbc270becaf50bbc74040a3f47c13424df0a3f47c09fc04bc8d56b1dc28f8098c8d52cb)
(br 176
(pk 6 11 0x47cc6497d6bbdd17a54c619452bb331f96692a8ab6fa433f198ae6e958eb9e633f80a9a9382b03d8da389a93bd56c32bfa268fd2719849094d23f7594ac1b2f66b28ccffc3)
(br 201
(pk 7 16 0xcaba0275ace8d5527332a6d29e791b5f2f158c6331828b946d0e90bded6be6addb611c6a18f2dd6e63af6d55ac56b59eecb8a92a4ca3715e2824b87bd9d1b4126e977b875eebc52de2fab9369d1bbccbec99b276581)
(br 181
(pk 6 13 0x1b86c731606cae2dce18d9598baeb6f165e88822eb75224f33ad7a56c9d5966bb2863e72246d65f0cef83375b29d5f92739075b0173b77b833027accb0bcac50259af7bb)
(br 91
(pk 7 14 0x798f3b8729f16659270663ff25c38335d3a0593af2b1ea93af45652b13416d61d8b990dabd33df110353a66557f78e6e186166e572b2f21c89288accbbdd7cbc8708dacde1132a22708e5e392ff3db)
(br 135
(pk 2 3 0x94bd91)
(br 199
(pk 6 8 0x66ca2f824232a49066ba5ff23622b86cb1665a8ebc3aa21397914bc33e18b1a6593bdd791265db)
(pk 7 18 0x32ae9cd84cb248da771e6cb25d7160201658cc0cfca8927285f11c661b42212ddc735ed7b4759fc7df03519a8f16bd32c1ed4945527f223dd43815ee4661366e9392711c8707d9544908ccac2b2f16633f5f1b2bda44c58f2330222cbc05272dd02f957ceef17866398bc892eb2f284765dcdb))))))))))
(br 102
(br 188
(pk 6 12 0x12769e7a89a1898fe09355e2daf45298f379ed65814ac2e0fc285d79ae1fca584126a21c3f8aa11435b37ea898fe6abc6a8d708d549824a63c43561bc3)
(br 124
(pk 7 13 0x254af79aa438565faa02538075cd51b32fbc78f8624a5c873b845bee4d51f9b927acc6fd63a84e6a09c74ea1793865e09085cfd305c8fef372f1f998b1df31ab5ffa459b80870d318cc88ab478efb27faa1315a198f866c2cf6af0b659aa9)
(pk 7 16 0x439beb5887014a9097ef1b86cbea51e252d936389209186c8ef8b2fe5117bc7f11611647731545275425b36104fd18e9ae9e41253c357c683f9df1629f44b6516ab82a71e437160edd543aa852bb5543aff09d339c2745b66abc06a4eb3ca65c36c9163c5c386c74855a3c8f3525523f17)))
(pk 4 10 0x8d3582ce6ac85ae5eb317)))))))
(br 194
(br 180
(br 102
(pk 7 13 0x11ef231ab0797b2931503055983f28e606454af8edc012b9d638742381b1e76110da900c5b21aaa71d97e853c36a443b1caebb5c3016e17b5c758d85e529da458bd9d6eda638946a73036b83db993ac72da7f)
(pk 7 11 0x176bd40150113847bd8a5ab8e015631c3ab91a6380bbe3a5dbc935ab842a9cc3bbb44f99610a434cc8e7e18d16ac0cb32b4f9da116cc941b483dea7e69256f4f9917da7ce62ae10b1f))
(pk 7 17 0x31b2c7695598cb19c02a956345814c76719825e768bb17db54ee5e8bf058d16725d08822bd3185d45e5f6d28bb12ea64ed16c745610895d4b21128b09c4cce7415a62a9dc0fc5c674ece32c76c21ddf7743aae7f045b8587603b3963d88ce3a3f94ab8a70939f134c9c31fc1dc769a43598777d1fca55c5384fd1f0fcae7797))
(br 180
(br 218
(pk 5 8 0x15994198e5ecd696e33cb11feef85308238ee13f650f)
(br 102
(br 206
(pk 7 14 0x1b6c5a168398aa550761519d9d47a83faca2b12fb54f55da6ec68bca65697abe9d48b5bd7616a97db5cc04656a8094a2e8e5f573ad077da54be1973db32c1aa57acbf8aa4e5292b8098a9497c0734b66e92db7b)
(pk 7 15 0x5121cdadc01ef90e21db4c8787cac709cdae76c03078e439fa63bd40529b99e708a91fce73273a93c97ed83ed6d09d91b4a42c3459b7be45a5472520acf3830da35e755449e23f3b1aed0ec871fccf))
(br 108
(pk 7 13 0x8b08d893e7f292ecc71a8089cc73a9859627205318068e1d816eef67d6de71bbf3b5465bcaab09cc8e1d8731cf7d3ede8f7273f0dac25b987320d1f3a8ff97276255b56178def68e2fdec03bc1ba7d15f532c6ae0767a6b2b356e642276c9cc047b97806f68e7b9bdedbd5cfc1fabadb9d0ce77598c19d)
(br 94
(pk 6 11 0x12f6f1ccea5e572292efe5b9e06312063d4bd5c9566833bd860ebcb11dbb9d42a625cf9f69)
(br 117
(pk 5 9 0x9db971d0102b18ac6d19e3ae76dbda4359f)
(br 99
(pk 6 15 0x191efcb234ae6ee7f3af494e5b9e3b5cc4ac63711c95631e195e819d018c9b9de76fec30c6ddbcac15c9f9ccf0a65372b30cd6f21d554479f)
(pk 7 15 0x1163d8bedcb802ca2958c9ba2eb8af79d0ae658ade0e87d5ca82a9bde7e9eed7a95c57636381eb8f75b1a9b46dbd9d64e580dcb1aaff33ae631598e07ae95326785e70e856dfceec3690305951f79c76eb86eb347bb0c769d2579d9730e69388e4d1dad769def72b8e59891dbee6ba55cda5915b481fd15cc6792db9a3cafaede94defb3e9b)))))))
(br 174
(br 117
(br 116
(pk 4 7 0xc6bb799e67218fcb12e7a6786a630a571f)
(br 92
(pk 7 13 0x5d350309fdf2489718c63f2f33fd316b1ccadb0dcb64fe98d30ebbf5d7058bc7f797e5940f9708ee5cb64daff44c0b3f0f39724b5e8e30c331cf796b11dcb81816396f0e2a98d29e36536a76634e3e368da7fa5495030f9cbac49b7a2c7f9cce5dcbb61c7ccf)
(pk 7 13 0x326563ca5c02138aa6a067d2509d8e066f1f7bf7c798f98ca7228a7f260a50da064b1f2b934c6059e6b1305e4c7b67959a627aff458731b7066632baefd3f0f130c31cb5cdc995897033f1e5743c950a84f2b03f76f00bcd94ec7f97)))
(br 116
(pk 7 14 0x39679934298e0a7e9d95c438295c7e9d81cc74ec5ec76c693a398e4836f2eb1598f4c7953b274466bc847a279c92614839e66326fe0c9131da2f27e72ecfe83f322cf2893126372c625cb319e99e079306ad553b0a19ff4ace58d4c64c05a3bedace5d3b3a638dd625663bdb9706b2797cfccf931f)
(br 103
(br 92
(pk 7 17 0x4bb72619ab1ade8e9875de50ca9709d7a98180cbe18dc72d4be07b7f40d40ebddb5126bb1cd7b5f4a0345cecb5aeaf524bd49fabb031aa90c81d7a3976e646e6457c2a3075a98f2a760313c36d1d3b034952036f173294b1c274ed33deec03f2db514edbc27948c6a29aed2c7c324fbeb5853df13293fc3c2e33)
(br 187
(pk 6 10 0x1bc7c33171e8dd76bd6fe5c198742e1f3b09e3784f8fa51df07b68ca1fcb907b518592abb0309e491ab713fd)
(br 196
(pk 6 10 0x25c0cde07b32b019e8ea4b864911d7b1b934909d1f9f94c75e8de4a91f9aeeb4ab28195fd0f)
(pk 7 17 0x3ac0c4a2790a3c4213d7a3f0347e6b5cbdb5c274a8c277ad1e063f291983acdab5f3c843303db492f530e827014581d7b49134923eb0e65fc8ce7626921d2692330449d3cbcc0f074380cdc6e838ff2d63f3dc2638f46e759233522926f7bb0a5765d95c0783938fa5132b47c9a0ccad9a424d4937262720e952b9ffd0f))))
(br 187
(br 101
(pk 6 12 0x13ef9c36f09ec31f2c57b7970d2a0663138f8b8c619b289dd8931cb09fee18797a19032e55c93b13d00e06171d31d943f97)
(br 91
(pk 6 12 0x27818dc5cef90e4c72171e8cc59de67a1e8ff36bcd3159ef311c23a6c23ba7b770c42cd59a497f970f13326e25d072f8c72a4ab0a48e40bcbb712e392fb2bb01531ceb87f9)
(pk 7 12 0xeb49c5d663d386de065fe738f8bfe76ca238e81f59c872b98c65bfc8712b95e64c8e7b621ec8033ffbe9277e3e5fea389bccb1b27be1e173be170ebbe07c2e66761fe412fe5ae93627adc4cbe53aec46aec7d0a8cf0eaf467b76fe5c6f198f44f)))
(br 91
(pk 6 14 0x9b96c631db938f8dd343a390e7dd2a7e7b98c5c3c23d9351f6e4cac3f970f76129ecac8e1934bd65292e6d6ef9fe31cbe6d4594f979f2e25c075fe2e4a43b72eef8e45c3dbc6785)
(pk 7 15 0xcc297b46a4b875e7623902e474785f8ec6f618d95e67584891e9672bf7c199483351f358e2709ace225747fd89b57b2ceba3cd768e41633520339dd9cda5729b147ed6368dfac0cc603319fe4ceb21e7bb8626ca09d7ad729e95a3809fc65347656e1fcb9df17))))))
(br 94
(pk 7 14 0x229d43ab18b4a8772fadfd85b03fd75511290c8ce90e9fd7c22a23b8a5bf04524b8ee7f514ee875d2f51eec80b01ddf0dac47b94e8ac8b826cadf2dcf77f4ea96ce5eb9b96c7f2facc44fba57eb98270dd36f391d41d45842df2ccb1d19f487f1de29624e8b1dce761d7983a3357241c7f1deea6c70ee3398c4d3c398dccae05b974faf)
(br 117
(pk 5 11 0x2e82f6259caf6da4876f2eb1c72984ad9c1c77137988bc54c4ef8f9d2e8f58c3bf2e9f)
(br 178
(pk 7 12 0x9d104e0e3919e8867d26963ba1319c0ccd103fa4d2c6b311233131958f6d164487617038993b6aace7419b29581a503695b6059743b6c1982a549bbfe87d818cd74ee3963b72eb180a65b491ab31980ab32248dba630bb27f)
(pk 7 18 0x4b6a02f2b5d8f6dbcad2b446377c75cb80cbd9d59d96a9fc3397c72ff43358d18b0fe8b22e8fd9940beec70ccaef4fe12927cc982fa22099ddaafb45948e19cf55611dd220f6c970363369654cc5cad9dcae7d8b6abee8839a22b82b2c606ecb25f29ddf6553acc8c8dfabd55dfd2be17219f2b48971dd3089295ed956c675f3fdd))))))))))))
(vacT 184)))))))
(vacT 160))))))))
(vacT 130)))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3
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

private def cellTable : Nat := 0x1000588006cc00194dfb7d000a437ade1c06ee0015b00060372dc1ba6de000c300054800459b46ccdab646d9b1800174003f6002010001f35ad64003b20001c6a9a9356d41ae69e001ba699a535ed2400360d1b45000bd342d04002e60019d000388000e40002ccdb35000168000899865cccb2d001028001019464ccab25000298001319063e000626398d322c619c62cceb146798933ec44002fa000ce6198530ec24002ee001be60981800601805fe000ad000c92fabe17e5ee0009d000f98007a1785de001c85d9758005f9745ce0006e5c9712f2b84002f0b7adc5e96d306b61b05ae0013f000d52d2b440011a001b7000d32cab2400154b1ac4599612ceb04001de0016c5795d2beae400276001890002580006c003fcabaad0001b8007795454caaaa4561518002795053caca9c5694d8005194c52e000ed000ca8002ec000e8a3a8c52145292a214a50cada850006e800511404fe000f1000c28004dc000ae0005b000f12729c13a4dc9da6c4f1358005840022099a644d13127a9813e4bca0a5c5a92d800474002dc95a55000698002292849e000830002f24a92400382001ca48921246904001fc8fa3c4991d2528e40010a00183000e98001a11845c8ca2c469158005ac000f200090449112268811443e001a3000c6800124000ca0004e429092168410c41c86a0d0007920a8210e40c8da05000a08005a4001407f9fc400fd80044c0033e001a5000e71f27c0fa3de000943d8f51f67a0fc3cc809e50007380066c0015c779dd000cc8005c40036a0003d0001a8000b8e839e00219001051ca720e638e001fd001031c27040000e0022c378dd1be6e0e236c749b5000fb1b26c0ea35c759ac3b0d51da6a0f034e000c9000358006b4001646799c340cd1a2664002ac65994348c9800534001f2000a7000cb18a620c630c639850005e800560c02fc6097c320bd1e25e12c2ee00175000a11725c40024600047000fa800008b42ce00027000f7162580b22be001c5000ee15a560ae2ae00211000e81525440004a0002a298a514e520aa28c5a9450000c800050a027e000210010b13a4e09e26e0020f000141324c4003c84b92c268958006e4003d449925000f38000c09023c4891c2508d142464001360003a228898001e88821e00055000f010a4208620c459042d881800260801fe000c41f87d16e3e40011e000b61e8798001fc000e60007d000de0ea3a0761cc3b8e41e071800478701be001390009a0da3606e1ac3d8d5000978002186819e00092198658002f86418e0015d0005a0c23006217e001db000e60ba2e40038e001c2168590b62c4000ce00058158550ae2a40018c298a5000400a2284002c6000330002180007c0044025895001010922404c11c2688d0005208a2240035c218841384109e204002ca000e00f83d07e1e05e0ec348750006f800468380de0018f0006d06a1a400316001300c831800340300bc1985c0d82d8003d400198158540b0298002e4000da00088098258007540008811845000d4042104001440f83c0901d04e0e40030e000d4068190360c4001d20015e0581502e0a40027a00153000c880025c003ac0781d000d08001800c02c068150003b0120401001c0880c048050260202800c1c8042e801

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, true), (75, false), (77, true)] (rootF 4) :=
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
(vacF 75)
(brp 77
(up (br 89
(br 159
(pk 7 18 0x5ab251693fc954a479e59aed6035b1cff514b69f15004a9c7d98146211fe5cc4e2638ee6b29124eabad9ad4477174bb12a63bd484c79714e1d7db3250ee4eedfdb2b46ba47f7b1ed99136fea5f6ac9564157ae942aa24ba26b2e611cd10c4d6c27051105c56b2a1d351daa173cb32dfcd9b32ae9a85d6635a8739eb693b95d64710512b6d225ae5)
(br 99
(pk 6 11 0x9da6654f9781bb198a12f53c1a3105fb88170a9eba2024e384bfdea79d42d65d059a6b4d116989d22d522d6b1787e69751c2f5b43e9c77)
(br 174
(br 93
(pk 5 9 0x4ab6ee8344c31fb0df65e775e7991dcdea18b58265f5b3da7)
(br 156
(pk 7 17 0x365969cc45405dd2da53b69650e1a4fccb20c2784d4bcd665783c6e0078be5455e17ddc0bbba137aa3e324179953e9c792eddd65240615914b1a794fae8fc5b1e9e0d273d968ee2ec07159770efe5451e11dd3dc2a23a731a5441730a8e056ad4046ec3854b47d994a2417192c68490b1857359c3)
(br 120
(pk 7 13 0x90ee5d8994b122593cd99586b37e31223c9988bb328956ce68225561f06af0c475cdea56db881ae9ccf54b1dd382f31075cd38f251dd3124404e63a4787e26bcb69ed76160c58f775323aaf0bd38d)
(pk 7 14 0xb31ee2969de3deb734113528d9ab65958a97326cc0c3c0a7f61ebc7b15cef3de647707c4780cf682966be45743352cc3e825a7bd64b5135411799ec641698bc90c5e4172b656cbc3ba09591048a9ae08770a7b7a87f3cf4e289fdae19b1a1d7b9))))
(br 177
(br 142
(pk 4 9 0x46d64ee7342e2f13cff2d2604f6af13)
(br 162
(br 67
(pk 4 5 0x28894273132eb5c7)
(br 109
(pk 6 13 0x2c4f68a1f1596209e3e51bd3c23d9ab22d78f6811b8ea771fc4cab6b2c4f74bb62b2e93b89cd73)
(br 166
(pk 5 13 0x28828626c89abd46314f97ada179688d0bf9057b8a7ccaff8e792bd1c7c9)
(pk 7 13 0x3551c9bd956c9f1680ddf2adecbcfab6b04efc9764779ea2e8f6baf2f10b9690b96ba3c2f9653d08ac33e4bcc42e5bc94132b10fc9b3156e38d96fe6eada9bd6428e3faf5d148c4bc5bcce6d73428d623e3ab62b6ab1897920f85e5a9bcc0fb9f9518aad9624ce83163fc87c0f9792ad83ff))))
(pk 7 19 0x102a2ff425e3cac617749f76c638d743e24e6b127c8859e68ea7a7ccaa339c105f081be91a4195cfea5a069d603705c776e1a7c7eff1d2cd888b4eb0ed3d74b68a345b68fd641492a68b80e5d7916a43ada4be74951ea2a0b0e2c80edffe890f33259be91d0c16a248fcd)))
(br 156
(br 87
(pk 6 14 0x4551e6b98d4a8d77d9a87366a9a5a87e62bc0d077b50e72c6347a0415cceea3b9d3cd52d092c4b9c3263e52c7ac029351b5c32a1ce94b77434d4985ea1f1a0e218f835d)
(br 95
(pk 5 10 0xf2b2bba701c0b07c160a5eee922a27ff5181f07b1852cb5c3)
(br 166
(pk 7 15 0x2ee0afa85ce928b370f82477cb5b93320b051cdee11a17f25dbba1fb1226c85973f24a6842bdca20f92f3c47040f1bad779e0dd5fe4146a182cff1786a10f8ecf93088a40c889a17f2f3dde4351a3a9e1d218e934fd243f101a5f6ce69c434fa9f48ec15d)
(br 81
(pk 7 16 0x5797964340f55bbad6590fbd0f6f3cbc54ba0a8417a9f4890d7f9580e07b5aae1855f49d44350c58207d0dec4f3bc187b178503794b2d838caa434741a423e039774f3d4a7a88280f772121f20fff01ef65a2f4786433cddd7454990c5687)
(br 154
(pk 6 12 0x2bce8a84e7502a22b7702a9332c383c6ea629043e373dfd02bba0e9e0305bfc571e2ea38ac34b)
(br 90
(pk 6 12 0x2d7b799dd5787de5ccb47739ae8e690e1dc02b69691e4f81c05a8ed712a99c8077323dea187776c4284a58d753ee80f4c3)
(br 76
(pk 5 10 0x4d040c0b09a0889d03474fd201e6e8ad659a47eed81c3)
(br 182
(pk 6 11 0x26ad4da04885e0396515cc1bcf29b04d28aa7f984e6d69c1f29960684d9a282538fccd0c250c3e1e09a6044755a12cd21f8b83b2dcf93)
(br 160
(pk 3 6 0x114278223f694b)
(pk 7 20 0xb44b251a73e81aad0894dfe82caa34e271daff2520a1e795182cf925217a8c3b8e68e23e5dd0eeedd23a013d44eee9ea136092f1f8eb9fb44043f4247ddc842c415192da8cea94e84f3777b419577f3482e03fe51d447e976d731d1dc07751f9a48f16d4fff8f036d17c882411f2ec8e4d953e9c9f1395bb603c20ba780a2456bb8fc3))))))))))
(br 145
(pk 5 12 0x1f40c6e995784425034b0bf671813b0f8d578350e9615abf1bfd4453628cc174f5d)
(br 109
(pk 6 12 0x7d467022b1d0b5627b82c657d678a88e8dc4b5a7d8c2545cdf63a9f2653c74febc821ac5265ad04f5ec524cb59abd906c6b641c657ab)
(br 67
(pk 7 17 0x96b1505e4826c0b9f0a43054157d2271fae87f07dcb980c5db41bc7949c17025c50ae93099c89d0c3e11ef6964a96e7a6b94ae24c136bad6b6f250650f0fae958e8903e9665265997b5dc7)
(br 81
(pk 6 13 0x476c966e5e40e91fe51d391c8e26097412ff7b4cb5655b18760bcf8e725d31a2eb4ea1c1d8e47f2475d2ed43932f)
(br 95
(pk 6 12 0x437f8d93ec61beb682ae868ea99569f42e8f21dc8aeadaad0bcf35c104d5b39f2eda17bb847a1779ead95d467290eba9c24260e933d82d0b5a7125dc72f)
(br 162
(br 39
(pk 5 10 0xad88f3dab4723a2aeb58aebb3d8f3ac4c1)
(br 160
(pk 5 9 0x82168c5f7f547fd2c0a3a0b4b51450eacdc86353f60c7)
(br 120
(br 76
(pk 6 12 0x233375142623f4f868ad91e1bfe3bc9dc5e840f815787c1817a8ee2b13132a7c31ffc617c1)
(pk 7 14 0x162ec3ea41ba126ab2ef9896517127cbc099d4fa12ef982d948f1cc5e0d443e3b84b9b92f9e589ed6d3284796d5dd4e0961bcb3410ee0c55e243bcb031f39aeeee1309d84cb4eaee5e829629e24749aad040c7c0be5b159881de712d61cbc3b87c18783e3f94f12575bff))
(br 141
(pk 6 11 0xfd4d2eb67a82a30e4aae7b081852d2a62aa34ba42b6b1a982f94b2e8a8aef3cb69af)
(pk 7 15 0x12dde66bb664c6e6cca9b38a8209d4c232d41b115342e2f05262e82891fc52ee05247e0c9f51ac718b53ee6c7beffc1787ea6ae6fe0be2b195c2f06bbd4c77af25317a5b9b1a095ca98bd2e041f178774123c28b4b7b2b9de5a5ee67a821f061f895ddfe2a2b6f6b13bdff2d0571ab066bb662509afbfb32b14b27e8f)))))
(br 141
(pk 7 14 0x1f7c97454d982ab6b3ca8977fc698fecf2e8ab5bfebc90e47516b054f97921cf2dfcbf928fb4b033f98f5895a0e55c51dd06102b1fc7757f9056623a1f122e86dacd2c47c763cab7d8208ff20b3f8c4b68e47a8cb5ed5b41434ead5c7f412a33d769)
(pk 7 14 0x1f294a5b66f723ea6f6a172897bfc15e6ef3ec40e150e213106a0a8757d6c1e5eba00d7749b4e23a2b4c8f83a853e5eff0e8f81b7b2ff06d79cd0cac2b0fa18c37f6d7718312f5b5f4749)))))))))))))
(br 81
(br 159
(pk 6 18 0x664c65fd2a50f548c992df169bfc74478d9bf1b6e846cccdb3d52d593ba87590dd540dacf2b6a43968ce74794b646d648d7eaaf2b689dd2accd39)
(br 109
(br 156
(br 177
(pk 6 13 0xb5d4a873d0fbd9143e5ff9b101f667cd5b3bba0e97a43b39edffacbbb217b360f50eb15fbba5d2ffda90ebe4c3caf2a35323)
(br 201
(pk 5 11 0x145aad5e050f551e89d89940396ffadc55457b6c8dc3727bfd64b6ce674eb7035d)
(br 172
(pk 5 12 0x25b7cbaaaff0f83e3745d56ad43abc3ca2fb30dadcb43ed9ab22afaa87cf75eee93)
(br 182
(pk 6 14 0x3327a8be216df0586520b4f1d5191523665543e7a49089a0e3aaa249ced8ee3519ed5843141e8b925bd3c743b8ebd9c7b0fb39ea2eb)
(pk 7 19 0x55e31d155edb29f1fe71ac76951a882b3f6c5b8bd23a5447e3a160b0de0b86dca60b743416d7e291b3a88fdfe5f52a2771e277d01c652b48c6550efb158d541acf7e5793995024d09f5fe769e2eadad9228687db2145e63c0dd9b642e6618bf05076319c1ec74eefcab41c1e1f27579e629329dd50e89d0bd5bc8c9)))))
(pk 7 14 0x14f0ba2dbb683e24563cebec32bfe9e1d7fcde05df43a1fd7c7defbd4d93d991ba0aa7ffe3c7decdfe53c3b7cb7e7fd2aa8fe5d9f14abfb12b9487c9e33e8ea7c6e7a7da28e93026ae8aa5f9499cc8d9267b277b1116f96fd9f5e0ae7b8176cac14f117d23fff79d20fd89bc4f1d7b6b8a527ef3a8afa837e3fd2363f657f4b563d5ed2d51bfc05d46ffc78d))
(br 143
(br 142
(pk 4 9 0xd704e966a7a7cbc4ee7b3dbe5d)
(br 122
(pk 7 16 0x134796b3a72a19232ece50f2f294f5f49dc7b06bf1d1e67a808681f9e72bcabef90c8e0d3e2aba132e9e818aa7c2faefbaf3c553f56f2070bc4c0c6c4c9ee987b6555a46827293bb9)
(pk 7 16 0x2ebc54f0f35ed6faa29d8c2ad5e1bbba724d61335dd0dd3cbc7909d91ecd727d5d442f0dabc1b07832b929cf1264071a13938fff6991dc8c7bdbdba8a5283a05c99ccab9140b8ed5921a5886de23f01193b277f35ed65286f7669cdf0ff5f4f8d97fca7775a67254ff58a0a6c3)))
(br 99
(br 100
(pk 3 6 0x29437743e5994b9)
(br 76
(pk 4 10 0x13259c746e8fcbcd56efb1d)
(br 162
(pk 5 8 0x7da918e3add483176ca5e35a3d272ce1f7ddf)
(pk 7 15 0xb53d236cd48f3d3e5c692871a1fbe2de194f43487246d65f482f5bc3ed85f1a2f1b61614c73586cea2741530af66a3e3baa2cf0043e8606d92aa68a4efed036c952354d449dedef82e7b45e90eeda28f6fac794f2fa4b753d48d51659a2465e1f7206df350f85e29ef682a117a3d2cf7c3e7b45ed60aee9a87c1f070c5fe96697c0dcc1))))
(br 101
(pk 6 13 0x3934c14a61bd51ca4d4b3ee826abc9ff7abbad343473ca48715c721f2b80bfe9eac2aedadf5bd4358590e1f13eea39592348711e095deaeea6423db4a36bee9395decb3790f9d)
(br 141
(br 25
(pk 7 15 0x1f415bb64a5b22a7d41d30ebed4b641d580fc30c7f0e95a91b2fb5567524e1987a7b8f8f57b4d6f821d559ebf2faddb2087c75e635263664985eceafbf28a38f95e57c332a2752678eb15d813cf451fdb2b15f23bdeb0f6ada67d156b3f9463a2ad656ae364556d03865b4025708f5f179fc475d156b2bff)
(br 67
(pk 6 13 0x17c5faf477478418dea35fd597ebd9e2fd7a3ff97d048fffac4313f3c3a2609232be6b82978d68e679745f043fb231bc59447b4c86ae3dbeaa8bdae0fb4fb0bdac4c1b7)
(pk 7 14 0x7f5e8eba9189caaba9188f132765b85686133d19290d46b78661286cf63af471f02836c77cf2b8518dec7b1abb3b548c01238a8e93a8a8c479eda64357f68457bf6afe9be558fe86a58c53e791e210aa2ae063383efb5116e83c8b52c629be4c939748fb13ecf545ed02892fd335ecc1)))
(br 177
(br 174
(pk 4 8 0x15ed301ddd47431fccf)
(br 67
(pk 6 13 0xbde5b21fc62fa46b6bca08fe11d5ae0f83e749dde7e39afb17db2825ff314af263fa7)
(br 162
(pk 6 12 0x14478ea389b5ea28e5d8e91ccbade795e7fc714b28f42c4e695ea44de7a382d3fc949d94a28fe2704bcf25888f79269a23f9f5e20c74d063fdf)
(pk 7 18 0x291d50e779785e6ac6b11df3ef80f2f5f5d79205dd821f10850461d7b0791e523eaad405e7a2a5d3ac277e4f2d704f3c3cbc3baa02373d5781b3dede6f97c5e7917c3fe589e5acd9ccfb4435d6b2b2fb5d13ca0afa8819dc61d1f9afb))))
(br 162
(br 160
(pk 5 9 0x55b22f051ec36598ac1f0dbcf8a745994bda085ea34d052bce1d0f9660abeaefb)
(br 67
(br 200
(pk 6 15 0x8ef2ab14bd89832bdf78921a196fa469f0de72fbfc28560a1b76c7df617cafe6bc3654062784d7c5)
(pk 7 17 0x26df7fb2bf795a21cbf491dfef105c93640c364d6c87cbecd7261b27e93c86e2d781b7b2ba7ead467451d5bc7b628ce946f2be482bfeee521b291fbfeaf1e1fd7fec574d521b0afe6aca84d5526bf2bd7882567b567ef26aa95cf6bd45aadec0dd7afd05e7b662e7))
(br 163
(pk 5 10 0x63c541377dfe2f335d6eb3076f8db00b95cf8d9a8ded412f07d8d46cf05f9aeb3ab)
(br 180
(pk 6 9 0x26aa9f477c53dbd1661f578f596809990bc47f91e44f11e7b97c1d93655eaa1b588aafdf949e765e787c7b5fa0df3cadd494df2ceee5253e4281b44d8ad1c97d8eff83)
(br 110
(pk 6 15 0xca5659f979eaaa6bc11f1c48e3ac5ec6c471fcbc3600ac5e4d6f8361771de6fdf9b20dd8c11e6f86ddb1e6f86c79be9f35268b37bfd44f4b314f2f2cd3e2a56fb0581)
(br 190
(pk 7 17 0xf3c3646f0dc779be3c8762e565986da907979451d743aff32adc2f0dd3c7e4d7ef1f93772fb33f61b3023f9e8463707f90a178768b5f0789a5e1de11b367a3f7fcc52f83de41ba405af86c1eff267b3afb06093f8998f67d50187b63bc8bc05b2937ca782eee5d050e89ff278c55293365fd9b65772f0dbf282cb32ec7bf)
(pk 6 14 0x58db3a253e815161a18c4d459a9216d3eca33d48d14f2ec5e3bb3077c651d6c81869ed5b9fddcba1d030dff)))))))
(br 156
(br 87
(pk 6 12 0x65d5185db6dd1b50e07de41b5a9519dda1c5d50ef37e430fb06f7f90c6d932f29246d6cfdd0fbd318745e36c02fba1b2fbb8cbfea30eb5aa81f992944740c6efc8f)
(br 83
(pk 6 10 0x5bb3adaf21b0086d93e2f12b70142f06f6b6bcd3c56925947480b26b141c6ce743567125e151d51ddc3acebbdb)
(br 161
(pk 6 15 0xf6f3d143dac5e6f9743e02bfdec3ef25610d4094fa211417086851d838a43503ed51790fadbe207b58d2f353be0f153c8f925f0d7743cdf297b65de2783)
(br 110
(pk 6 12 0x10d0851206d97910c68282d15db133796d0dbb74443135f01e580743067486438112069f0bd6d416b03ccd20be8c2f865b4360121bcd531aa899b20c68f2f59f2b)
(br 98
(pk 6 15 0x27ac5e53fb333cbe4e90f90c5e1a0b3ccfa8d4719dd63d72c7b147170797bfc7b0d0fa0c341dafe8978ea8038bc2f01c3e3fbb975febb14c72ec30583)
(br 86
(pk 6 17 0x18efbbb15db1783bb5302e4df079e63b5bc696515058f2edd54ef8be7cbeb7636c8bcbe5da43ada11e5f4c30f6087beaad9150f8285aef6087be2f0f959493578d1e414689ff)
(br 90
(pk 5 10 0xcccf850d82c55c3a2c357a8807016f6f24dacf37e3dbc87d257a88d)
(br 74
(pk 5 10 0x6ba4485fa40c16187e4a7c058627335351)
(br 78
(pk 6 13 0x8fb779bf480380fba19fe7a0c3480cbb6cb5a10fb1fd8653db17e820a1f133361f070de5461b1a433f11c689ff)
(br 66
(pk 3 4 0x2de1a96b)
(br 70
(pk 6 14 0xd82adc5d80e07bc19fb5e6a6cb4a8c90cb14beb16b2905355bc279446e97ac4d4278ea6f6c31ea520ded354b1aa202bc92a3fe0d47514b3f)
(br 102
(pk 7 13 0xcabf632fc5e6e00ea6ad5f1482a45ec7f40a2f7faa7e4fa3ea21950ef85bb299dbc8befd20a3cd22addc71baff2b2ad62fa430d817790b69f78d2af0f1ed04a1c79f0a5d582abe2d5)
(pk 6 13 0x2dde6147befde5d13780bc717a8c16f97413a2ea8b711e329763df6c8bc2d97e8afa7b410f1ed058c82c7b2a03ae91482aadfa0bea387d5e2619d87cef8e96f1520a0c6c3)))))))))))))
(br 95
(pk 5 11 0x919217afbea0b3966341a91b3bc86fb6430db0b05e07d3f5ed9e377a87413a5d)
(br 189
(pk 7 17 0xd530d447e96194ba5e02e5df3c2ebda88d790f83ef21bf4f69dbe2eada861f0687d3e0d76df6194e99f53e74bc1f4bd990e0bac6077d4f2cda74923792cc688f0f86cc6a1c344a89d132243e96a42eee4b510f875321bb5c2e9b90834bff)
(pk 7 20 0xf86c4a583543afcf41eff0d87c0c97ea8948ea7f161f2fc689e5e07ac7486b2df13fdad901f07777fa94b5998c1ac60dfea2bbdd1dda02371ed19c13fd46dc1b818d1f21aea467a3df097db2f69661bb11f6f86f1ef25284361fa79dd2f96637390ca46f6c69cf8f2a330d3fcb3cf1704c8d0c3e17021492ca3f4fb4c165bae87d71))))))))))))
(br 99
(br 159
(pk 6 11 0x26a18a949e806166a3a711751cac73cc04ba91890e3fa46631c3f0515554fa380e6911dc11633a89ea5a416b29d6991a897564bb)
(br 85
(br 109
(pk 4 10 0x7abf1014b096d8f55a873acf4c8cba1f)
(br 162
(pk 6 16 0x392d106687f45079e932f65a725efb0514d3c0b91e69c9694a69c96d5df084bf98a5a9ebf1d742cc29c8c5055b2d2a26ac4f65a83452f58310b1f)
(pk 7 17 0x51212a112ad15be3cce7e55a47490a5a95f110f96cf88f9c1f865d2de7df47e5291b587f1e5f01c3e225a2f5bd3d2d80bd105e151c3e4707e1bd5ba896859f467d14b07969500e905a89d0e57e0c3a16a2978c96b7475255065296525b7e53042c6cd)))
(br 141
(pk 7 14 0x106ac2a95b81fa026ba22f8be085fbf85905a8558bc8b2d837eea79e82b713c18fb04f45f821f4babd30bf1563ad496e411333c554aff9e5fb129ce1fabad83f98a68149b6ceada6b16ead4a23bf548a2623aa534191246bed32e87e4045f84d67c2dc5e7f6b2fff686cf543d27f3c9e115bcdaf)
(br 156
(br 87
(pk 4 9 0x8e960a36ca5d65e52852e18ea54b75d)
(br 116
(pk 5 11 0x78bc451133e9e0a6b9c034885752a5a650c7e23e4e5d8a9d)
(br 119
(pk 3 6 0x10c1b5523060b35)
(br 120
(pk 5 12 0x2f4ea427114126a4b6a614a182f7ddb8416ee90d4cb35)
(br 122
(pk 7 14 0x4e3624543962279ec865640564bb194078f4f9b33c4350fcf277f6968f6b286816867a0c88bef96d1784c27c0b0e0b035a287590d110301cec8c2c4f6fa1181d626963da052cb1fb56b25d878a809b225a11b10b50cbc9e05c2f7ef13cad6d152f8afb42575)
(pk 6 16 0x54d4966b1422d586f14f8ee9ec37b4eabf2b092c6b1968f65a9c862a5a6aaa655f4b0b218359d826ded328896e3c3d8886bb6cf0d23062f))))))
(br 171
(br 76
(pk 6 13 0x28a652d4383c16c0b8df1a9459b7148d0cd41988c6ce621b1719c837a581a16e2629f4e371434296cc69e1dd8de6282a1d4ad34b0b)
(pk 7 15 0x6a0b03558be1a9e33c3b5db313868bcc41f3aa1211942d2d97c8c37102e9c676e38c1a132958068417a7a7c005020ddbb0c3fa877765841bcc442fa97538602f4ff6df0808ea328ebba5f230680b94f32c0c21ee047e0d0efc10f68c6f87d54b30d05dfbcea2f43d3))
(pk 6 13 0xb43e5d865918ac7efde853e7ef4ffd516b2f0c4352d9c52534f06cfe787c29ecb9d3e3f188ef48c2d8fc186bddf0b4c53ea7af97f5d))))))
(br 159
(br 85
(br 83
(pk 6 16 0x1fc9c969acadea63ecbf92b7094eaa2a794b4d3676509cd8b2657a443849ed5b5b9b38abd4d6ce3a45699d4bf912bb90b2a32668749c4b3c7)
(br 120
(pk 4 10 0x133ad0c698c4f6bfadb988d52e89)
(br 121
(pk 3 4 0x2ab58503)
(br 156
(pk 4 9 0x2899e079c28e8ab32c55dd3ea31524b3)
(br 111
(pk 7 14 0x34c405fe05c6b734e19dacb4d0bdb54b3310628abf15d7ea356fed588bb231223dab2a33d2297fada7247db9ab9687e28eac2d9222e75300eb38f0900e2280eb254e808dc9ab73146b77db9d5b71c7b5bd4ad9519444620395f394601cf5071150e49ccb4a3271e2743542fe2b1150e4e3679f)
(pk 5 8 0x7b48a46c58f2d2adf56e51b3cfeb0ae3fb199f5b11aa69a1035d))))))
(br 83
(br 109
(pk 7 16 0x994bfc747dd28c75a7111eaa98eb4d4616dfe484d0e698b5db424a91db535373ba7948dc73fb523cb36c3c6242a5322d6646a7cadfdfee69c76ea68a74adbd2333653ab74b5605229d13d283a0b9689ab69d504fc5fe7a3066c7d2ce74359d05a59e9e1560382f15fe5a4cd)
(pk 7 17 0x1323d0a05c75f6b701c8e9c48e75518750674f4fb3a89ffd08224ec4f58bd108196efe4ee279eb3277fa3f9281106d989d9d546741455f7532a6e4aa7859a6f1189e8a9a7f613eccea09fb33a833af534cbfa7dfea78e8faa7a6489bfa166dde66bb64b40ceaff2ce9717cc356e93272fe995253536727d8f04d950077b3a0e8ad4f995b3a96b957))
(br 109
(br 156
(pk 6 11 0x3986ddf9ecc69f3b483ca0b63e953c158b63a31f48ea2d5c3537ac846b8615e6a843ed8ffc59d74657fb1a8c9)
(br 180
(br 177
(pk 0 0 0x0)
(br 98
(pk 6 14 0x55bf1356c9b62326dbd81b42558a6d08c9b5ee5309d5d6b932a7b4d36bfc1197e570da0b89fa7315bdfd543683097a3dc5)
(pk 7 14 0x5be34932aa5f2a77d8bf1f2c9ae2652250796ec86efb3dbbf93d88676bf58efe4daa1ef94b4460f9444e1bc6b7766577b0f9409af7ca13b103bf2c4e1bc07523e550ed9bdb647d4dbbe557ad8a42836be8f627026cb996cdb29dfc7d932d37a9688c52f62663990f955b3da37beb996bd)))
(pk 6 13 0xbf54cae7a8e8c7f8a9e1d9f1717d8ebc457ffad3891f8ceded13a1c317f893d564a1333b2d119ac9cb5ee9b016fc54f698fcc4588889a2b4fc4e8950e5fd2d5)))
(br 73
(pk 6 11 0x17e3622434e3548f33bfd0d744e56529482eb2e90d4f1cc3708578aa9539839a4f8c40323c2a39ea933bfd3e55c852ce85cee8b13ca974cf5557)
(br 141
(pk 5 9 0xab6b18974d70c87fe5dc62ff6b4313a6278525631ab2aca975af7f)
(br 163
(pk 6 13 0x26176623a3f2b0fc758f1203f8b4cd32eb5becf8a2842b4c4cbf80e312a1d188a865518a9580f56d7fe25b5578ecc55469f42a2d67f8ad4cbe53375a6bb35d5359f3)
(br 115
(pk 7 15 0x215214f3b6e9d52ca85d46335e9e7a8c5e259a8fb67fa17c7a7217aa2a72521bf2d9f0f5d989d83a5fe9e9d8c5d83d3e3105ff9660a5d7bfff885c1d2c62766e842661a9e4ef242e850c1a8a7c07fe5f81b7f5986d743a312d5fd58e520aa206aa52f1a78070074f851bc23aaaf12a59cd)
(pk 6 10 0x3eb59b26e8554ba06276b166bbb4ea880885393231370d4b36b4e5fc56315d01e2b2dff18bda4c7))))))))
(br 93
(br 174
(br 73
(pk 6 12 0x133907c744f2fe5887d6e27b94ca9419d96df2bd74989e5799d89e5fcb3c5a941bec7ddf152ac19aa118a70bcb3350c68e7)
(br 162
(pk 5 9 0x4cf75b2f3596aac5fac52c9a2e3036b6b72d5fb3ef80686ff3)
(pk 7 14 0x1eafdec65fcb3673551258020f83eef3d5fbe197f3109188313bd6f7cbfc3fa2ee347b6f9664ce312313a3baada6449ea9616178b4f77c56d2cfe44be17beafd2e3e3045e7df427b7a8adb2e7108fb5dbb909515bbc9958c1b96f149aac16795592e39d15be0e8343cce6be13775cf1bd42f7342ba5fc02c8b0637129617ace1cd)))
(br 83
(pk 7 14 0xebed7769afcc315dc48a4896b91e23f1d06252e6816e69ee9453eddcc525af65b969352cd394f7c5fbb97dcbf7e98620b2fa7395192d468669aae8b697f77639aa8c46fbed90eae9acd7a8d33d44ef92f9)
(br 162
(br 160
(pk 5 11 0x56cea6753df6a7cf04da2377fecd2f316fe7df1aad0d52fca39663e32bf797f7b)
(br 180
(pk 6 15 0x3e5e07f64ffe6f3f929e6fc90e2b2ccbf806d3bcac622ee93cadd4c5d922a13d18a97b79e24beb6677518bf3c2dc59edb1a55f88ef273ec6b63c95b0096835fbddf2fb995)
(br 73
(pk 5 12 0x33bec754a205ed5b96eb8bfe3a696df27dfea2f13287d4672fb1d5d1a95)
(br 67
(pk 6 14 0x17aee3a1f51bec3f87c1517f90fd6c0288719ea3a407f9c49a8f197f02f26f3efaff98e7c97640fc7394d152bce6fc31a5036c3eed932ffa6b88e72bf73f3c678ee63ef6df81)
(br 97
(pk 7 13 0x3d8a24d7eb73dcd3cc7ff05a581e1f2ecfbe60b3904c5b4a3ef3ded3cdbafc8a3f9689bcf7fbd8a3ced3425691c7e5d7479e2259fe1bebc18243f9e1b75ee65e0db7367673791c848b69fa7a3780472dc43b1fdaca420a8050e73dbe8f2739c548e482c47267b58bc68a9239cbc54fd435f5b)
(pk 7 16 0x15e0f9756e0b4f9e7b1631a502d3ebf01a7e94b705a7c9df253ca95340db7dbc968fa97f96ec69f0f16df9f6a69447127478165d678fbfc9f5b8793be4a29e3ff20b39121f452153fcf2ea9add79789f3283f1d6e159a329f61e7dc5d5f7e07c199490f62afa50161faf5b908caba2b7e7f921f64cb4a4ef92f3))))))
(br 156
(br 73
(pk 6 12 0x31f1eaa55bdf293516c0d451165ab7be3a6a59930994a105d36ed9a8eae8a544896869a95)
(br 67
(pk 6 11 0x7f8db21bf05a4d708a9486ff788bdcfbb6d034177cce970c23a7efc3a4e7e25b5ed353a4c51260387c1e483e250e21c43ee868750b3bdaa2737e2951ee868595)
(br 43
(pk 7 14 0x22a1241177690b6226d49316f8be1f8aa5cc537e1aec123fdb17c0d469fa4d5febad613f4a8c21f519a9504a5df5b43e6aa2e67458a9d6bf9c7b54f6763ef9cd443c96f1518e9aae8a8d)
(br 154
(pk 6 10 0x9679475ba9bee631d4c99aa881f32979e789865936f77c3aba53d8f7378ff87bbea52e181feea3bfe2e2783)
(br 166
(pk 6 16 0x4b17dcdfbdafba0381c34f8951d252a31954616efb997cbad61f51b3b9c38a11775cfb62dd4b59c96a8978583bd56860c16244ef9aa59d)
(pk 7 16 0x161f4b7ef7901eeeff3cb9950a9fbe95d840f6b732917b99684adc0f7e2825fbffd4fd00b26fb9a5b285e452ac4cb70bbb85bbe0fc302de28ea2ca04c545e179ff0a61c23aba5ffa0c2380f7dce113eff2fce6a5f248a8bb0e038ed79cdfe24ff1d3ca0f97f86c383116f87d996537))))))
(br 141
(br 67
(pk 6 10 0x14c21f089ed5b6ba6c5f0fc242757b5633b156ea6e2ff8f2a17a1a3a9b687d85a3df078a9eda43e4c49baf33b0992ed84e3cf243dc44e7c1fb6e3)
(br 43
(pk 5 12 0x35f4b42026c7f42b1ad9edbe4831671f5fc796e8e96bf3ea4ba0fafa895)
(pk 7 14 0x116b35bcd6cf484554ba82d8bc16dadec3a2f7d93150f3e043f0b597115ab1e611ffedf03f09eb5893aa928de4ca2b7cdc7515524b1155df6b8a1141c4cd714753f91d97396e5f4b8618ee2651d15e0b33d4622ce5e4bb65f138f2fa585e43471dabdc4be4c438ea3522dcfe3)))
(br 76
(pk 6 14 0x2c5a67aeea5a873fc0dd3a831b0c7fa5c33104054db711fe563618c71a2e05f788b4b0c435ea5fe187c536a2c630f1bfeee434f10abeb61f4b0b)
(br 166
(pk 7 11 0x13ed33d6f8cf7cce0cd5fea23467624252da61a3e6232a7c3428beebb76fc3fa00d089bf0cbeea0d650dc49437dfbd2c3f770341a952c1ffe5635510ef375f83ebc9f4b66a5624bf9d)
(pk 7 15 0x29e3ad31887f55a7d089bd8f06a4683dadc5e844c369d21bf4eea05086840c369d21bf4adbc8359c998b83dde6e4353de4f54b5112ce7419dc33f69d4f531be5f2644cb92a71350990656af1f))))))))
(br 101
(br 87
(pk 7 15 0xfe00e49aa5d541c5d5b802391f062735d612d3eccf739f20ee23cd4f607c00e2d2c77721b5736411b645668fb2bff81891dcabf37e29121dd2c3e0fc2f7dd063ffc7711f5609b354b6b132318f5b5286a852e68f6ab69bffc83e1b9f2b9c93)
(br 156
(br 80
(pk 7 16 0x3b815cd769f42ceb75190cd4eae6c3968821ac62226fca278b9cde69f023e30e3eb75f976a53ccbaa67789011469c4407775e224365496474e435535a55d25829aeb02a9e2bd2f1a392a50f)
(pk 7 14 0x35850d8abcb983d9351a94dc3b8b45a430fabde5ec44dd7e0c03227787f4a96238ee86f7f4260e74276b1ae30ee1b2c2aff635553cc61b0fe8ca2227af472403a18684d3021e437740773b7))
(br 145
(pk 4 7 0x9f1cd95fe5a26462652d3eff2d5d)
(br 177
(pk 4 7 0x79e675431891cea20afcb7ca8f9a7)
(br 171
(pk 7 15 0x8f3dcb25b7677291908aa045f98f1e591a155655b8c50c48c1bfc9de5763f32bc0108abd9dc8cb1c4e1f43391274bb7a96ebf1548d9c15912d35278eea33c8cba4ca7cd46224011b)
(br 162
(br 183
(pk 5 13 0x121a1451ff89eaa51df83f140eadacd52d043eaed0a7cd4480f38dc7)
(pk 7 17 0x1cc0a5da8db3ff39aad7956a59df448b41c0815af90dbcf2dc35ab2d057200c4a055c232d424f0ff9822aaba58f944f028e93291a8c1eb688fab6b47ad96e6cbcf57878e969adcc243cb4c583bb9ec98b6c879693c458f9443cdde23ce403f64b49e3e511611c10acf53be403dac621bfe879c71aa7c011bbf))
(pk 7 14 0x18cef031fd8b5282444f063a6af09e82778fe220decb4f2b77fa9e2aa313fa60b48c6d76ea3312d1ea824c96abd1c90f15d6d30e8f8c22ab6b8a5d152dcca8ef2d3aa47841f2e8c455d4ac433adb4b43ef228eda1f157a9d)))))))
(br 87
(br 156
(br 95
(pk 6 10 0x155381891b0e8542cca0f92b711c4bba963f0c98eb4382a9c0c4a5df83aea0513dda5)
(br 39
(pk 7 15 0x6cd4648f88f146788ea9ece39ae1b0e82a3a978a9e4793e44384ee952ce8db110ea78dbee978363a29e0a9c791fab1d6509671d0b5b81b24768cf2a32eee58afc6b27d0e1787c2f51a8a14f4aea13a21ca32b3d4fe778ae8f456241b3a454f80eee85e481f06a2ee9d31e34eb26ffc84a21a977701ca9ad7ff25ae95)
(br 121
(pk 4 9 0xa448184b297e01099f094eab7)
(br 143
(pk 4 7 0x1c5510db6b09ff0281aab5c3)
(br 83
(pk 6 11 0xcd73affe713531e573048579732a339789a4ff793db666352a3fa7300416ceff2eefff2a419d)
(br 173
(pk 6 11 0x1b30bc770056e4b5108f3aa719f66af59f50a8b5936fc89aa73047d182b9a1ee9cde7828d01cea541a8ece2b3da2aa456a367842a2bff035d)
(br 177
(pk 6 11 0xa40d0892f0f6a1c7ddda3152951b5c3358aa8d74845d6b0f9d53817e67642558bcf4db8ffc7b6751a3cb)
(br 171
(pk 7 15 0x3e0de296cab70ea7d48913c775e7b9868342a44d4cbc12852dcc7d4c30936af0d875310def115306a52c2d743aa2511d0624194012f73a9a5f93ca7d6ee6bbfe11ee6752a774485)
(pk 7 13 0x2f39eef1dc7c55afcf58bba396646e7907979ee0f83dad07015de7507e7ac6a66b793d1e578e8f95e1a5e9c43dd274b0ee4501c1fb3aa42d61a970711d55e4bc14556ce6f860744d4d2c7ffcb70eea5744f06f61dd1f79057787749f3c85eceb55071df48f60e87)))))))))
(br 145
(pk 6 11 0x9971a879679e338d6318c8c96d9d438cb8cf57443a4743e1e0c3fa8703c6e7783062c60d2d0fed5121947cba9f0dff)
(br 121
(pk 6 11 0x1e89b4c637bfd3e0093f7e6528d3cc63124ff27c17232eaa9954f02c754f15a64c198ff0bce854f2aa9e620cc6493)
(br 174
(pk 7 15 0xaf11e5e0bce890bdcc0cd6aca22db285ee73e5d0bdcc5477090900a1315b83e7b2b61dc4599e0438f63b83354bab27c2f4369b3c0b8ebdc84b987c17bdb980321033de9ae24bc3eef27b31438627f0314eef6bd987f132e29fc6516797d6d368f60caef4f892f732e29c778e13dad6ea22daf04c2e75f81f359b4b8c775)
(br 177
(pk 7 14 0xeac686bf4b090256c971adb9bcc24fa189c6f3cbc9f159d47f1f19aeada8d4eb671cf35d5b3ea9e5f5e0652b11e3bb2a456f6686f2f5f96d581feb6a7becbdce7c512f53c49444ff9743bac0fc9b53c4bfcc4043978063a7)
(br 73
(pk 7 12 0x6776c62156ea47a5d76c78adc747d9e7893d234e51b1e0b2d28fb6180b1e5a4e0c95ff7eae4f2a76d232f03efa4e2f84cec7a18e977fe7cc633b13c1f3553c753932dd5b1884ce4723f02edd0653ce50cb8a904c9cca8605e043e0d7543856cb897880aedfc7)
(br 120
(br 68
(pk 2 3 0xce9f73)
(br 85
(pk 5 10 0x17e2f13b25aa5e794ae80c747c063a18e32163e67f99476fc4a7)
(br 180
(pk 5 9 0x7ca50c31528624bca763e9b49812ff1897b9835fa7)
(br 166
(pk 6 13 0xad88f50e5dc9c47bfe05368135fab702d6436b39676e78625613a926735e48c92f7307c5e7f9aa7399f)
(pk 7 16 0x1f04bfd36a7698f2870a8bfc9c4eef4b4dbcc2157e6bab6869c445c1f9aeadec90c3e4e0f794fa87d35c48de610fbebfc4bbcbc9923433d793cf3078f465123743793cf33d078ceced2d8f9307cff1882f7f4f0213cbef3d0e8967432f390fd79cc1e9b687066b56c4b9a6dbf)))))
(br 141
(pk 7 17 0x540bed7a88192efe69a1bcf13af6b3d3de6b8623aa59d5e55969503e9c16f5b3da99695ccbe6acab7d93a5eb2ad459c80bb78f1dc32afd2d47e5232595b0f997b7ad5e5e670bb9d0cbd6ea496c5eff058ea592cff1d4f9c779f126d47e5837b3a9e34d0cccf431fcd71515df4877e8a7a520d071dc66ba8d4f2f3c8ef8c9)
(pk 7 16 0x5f5e0082f2ed7d18106f53d53519719365e49455eb17fafd2f9b29ccf42f188ae009effa581419aecca9b166bbf85723cbb86d85b11eff032fad83acae77f562b9487dcd95466bac2f126a125c5460ace8dec7ff94aecfadc6b266b6e656c349911ee61512317f8688f031fdc4ffb706034ec0c0fb1d3b2b81d592fb653fc486bedf54bc67c77)))))))))
(br 141
(br 83
(br 110
(pk 4 7 0x1a98b13bd3f94715089a9)
(br 190
(pk 5 11 0xee012b9fcb5a6179ea4c95f1513eb6e9add460023b95168193bc9d0aa8dd69)
(pk 7 15 0x27a8edcc4f4547465d622d32d146d62262a799e8e5aea5bbed4611452412aafb4b5f2d22ef1527427f0ada092d33ae31fd562a87c2d6ebe179eabe48ea5c726189ea3e91be32ad1eb53152f8197462743151addd44da7519577a9af96c72b904b4a8e8eabe3a5a267f4e9)))
(br 71
(br 84
(pk 6 16 0x10a08914921a6964691fcb4aaa9742af3ac876e3b80ab77d8ee2f2dd7505d4a4f2744c3aa71e053ec14d3ed05f5a726ca854fb224bd4852d4c70fb411785477ab5)
(br 94
(pk 6 14 0x5f412badd14b7faed87ff6a30d5f52efb4ce875c7af2d252fb1d1fae85c51cca9b48fc2da8caf0a493556d68213f64b2ba0abd57495)
(pk 7 17 0xb70b68e5d698fb1dcf557a09a8a2fa09b413ca3cb65620216ef82dbc68d6e48f2b74742a425564e93623b19296f710b77cea5d226ddb412f65a784b35137e8d4fc7b584c938ea017a8f512fde758a6a2b35889fd44a86c95cb7ce309ddeab2391e8b41cb5baa7877936a3b89451c5b29479b7da611136f97504eb4b5d19d)))
(br 171
(br 76
(pk 6 12 0x677dd162d485c4c47548311d38bed9d7d4a5d8852cf017c6ce374b8f0210cc638a959389d36a7c7eb7af)
(br 90
(pk 6 11 0x512be2a8feff3d85dc475093d88f5b5ea5a264b5abfc2caace24f4b54c329553dbfcbeff6a752d9f)
(br 190
(pk 6 12 0xa0b2f1d4321e32ee3ac7a68e4763c7e5a29e3f2f355e563d3a7ca28ef77c8e86ce965705aa4f8963e9)
(br 200
(pk 5 13 0x261a7c0e3aad9f1a293a899c491da80202f2bc6a43f1c155662a7a893df)
(pk 7 15 0x4142f65b93a3db40a8e5e3e0c42c635c7eb3b163a8aabbe0ddfe96d98e0a055b904adb257ab0371fd3f1f1a2adc2badcc43e3aa2fa9754fb04979c8b517cc58b5111c8a71016aa7d7c9d0a8a382e47ce551f93a7d1c9f6747be56ea25c752437d19933eab1858ea2916922f5)))))
(br 143
(pk 5 12 0x15e31552f58a75b418e35b454285f1d48be4b4c47f921aaa3a99f)
(br 95
(br 80
(pk 7 12 0x7c8b139fe4d91c156e5d6795633db897117bec30c1f41118a2882a1add1c5722cf18d500b8b2f5f095b40b8e85e62457e3283181ab820c7c8bd5f196e18c3080e3cae3a2aea33c750d1c1f1788cdff)
(pk 7 16 0x19c169d342da39557f1eb70ea626551aee0fa8c9df4ce0be3d3e0b0459d57dffb89ec83782d3e542f24fef123a8d6e9a2392af51a640a2b91c8f5198880976a655b59082cc7563befe8aed94d2a27c2e71795359d2e3becec3014ba2f3f80b532651cba2022454630b9c761f6c4d788c4a25555d4f2a224fde57b62bc9156b2655656cf75425aedd9c761c5))
(br 73
(pk 7 14 0x4c93dba92ad1f64b75fd79056dce316572fcc8ac4eb15b8aa6a38cb56891c27a6da0afedd48622a8ea76455d22aa247e8136935c47909787e867d22a6da8e474d274fa9ea6dc2c116c8faf96f353e9b51ffcfb4718a2b6414aafb86a4c593ae83)
(br 80
(br 88
(pk 7 16 0x16e9b407c5e9fc828b74efba78c4903ebed69f1e31eb74e87351cfde54122be546a2fb47fa067e74e31c78536fa455fe41494da4b1897638caaf039b8ca2b1472eb58abcc2d3)
(br 166
(pk 7 17 0x19d929600df698c546472fa1479f23e1cfa313f84b5aadf50bed1f714351979a61dc32d5a689f14307526fc87d7c13e4153cfbd4863a790ff8b4eda275b57e2f7d8778bd049c7c9b70af2d6efab1aa471d6996d1fd942fb7430bcbfbe0f83cafe7d7831a6ca86dc546b75d)
(br 192
(pk 7 13 0x7ef112b9e4799f4386ac5f8639f415149c19e74ca3511479d6e2686f01afdf9453efd2fa79338a69d2dd0cbe863a3e43519fc5af16e4cfd8fe851c75bb9c514e3fa5bed7d51622346b751475d)
(pk 7 13 0x12ab52f24e55adafb4290eca21125fb2d307df6a444190d489b73e8458893c53ec45877d947292edb848ce051feda92ed3d7cf28e759447125ebe5b4751d956e2b96d1d655b8c97712bdf669a91585f52dfbe7ca4557c161c9b))))
(br 94
(pk 7 12 0x151d6e31677dba1052548bf1d4ac4a56d12542aa9857a31f6d4f8935b1bfd3e554fbefe95e2f0b6824db8c66217bb74f7f4d76d8e5fa53219e08717e998d35091d35ed48309dec8c38c57c5f8daf7f20eaa53f45b54f8eb7520eb65b5f57c5eaf992aa2bed49d)
(br 178
(br 66
(pk 6 12 0x2b6629d344f883b90ceb6540da61155a8c3b818ab4ce8f356067e014497b2b4d6e074f)
(pk 7 13 0x790ffad49f4077f21f77a9b24884a682b4c3c9201ffaf3642d9e2ff679b56789ec45a754ab13c0b8914d924f5e5522a47915e5e01524ada16dacfeb7a780b7fa8c2f4eb7af1e4bd7c1946cf5616ffece0b21a7d788f6983e0cfe7e56cf2bf5e1e52bdb2011f14802ff7a8595))
(br 164
(pk 7 14 0x2f82bfcc59df6a6cc60b67b7d89977a9b24554431153f0cf4cb38cfa35488a99391e90e265456d11e655b88e0a36ffc251f4c772fefd88d3c79740b63c91e49673f3e86dff8faef1ea72db4ade9e42fb9f03e06a7bfc9551f93d3656cae7a9561990ff95af0a54dbec3e48fc548b5beaa98ebcada70f)
(pk 6 14 0xf163c47938578ee492c75e2cbe4005eab68284447ada16543ab252b847cb62a111b626553123b8f6820aa6df05228e135e651cecae993bd67d6e2f9eb1c75e22a9a11a35d)))))))))))
(br 177
(br 173
(br 120
(pk 6 13 0xbeeea907bc85e35c3359a2675219eda7b4cd59d744fa750e3f8defc9b17ca7a7fcf3a975ad3ff8a308dd9e432ec5893af1215fe7bba5e9af2435d2b15f7dae33ba5a67d5)
(br 156
(pk 7 15 0xbed60f4b4f84d627b4f9683fc455590597632a8975569e6aa33581aad43978fce94b98592f3d9aeb18d140cea115ae8b43d5619e546aa3a4e0bbf696ad73d79ec9cd483cb61953daa2a32cbc9dd79ea1c1f48b29cab8c9288ac5ef39c7d3ee3033a7328755bbb7cbad62a5635179eddd84d681a20fff)
(pk 6 16 0x1ccf69dc39a29d132d37033bd873db38d6b2a36fe2c8bc481e3afd90aa889358c5cd444e3678108a7ab980cc9e5bb3561b24a115af366ac9fce229d158ab3ebff)))
(br 174
(pk 6 11 0xf6735f3dd896abc5aaf1fe382b8a2f1cd8df629d3baaf272a79eb111775f568b20393968b619914b203e3242a03b38e8902b9e38734cf)
(br 95
(br 142
(pk 3 4 0x7cb57c7f)
(br 145
(pk 4 7 0x31a10949dcce36c163f)
(br 182
(pk 6 12 0x7d1f5a3f8622ec7f5fff4fb1abc4c74ea303e15e45a8f5e5909d7c4de5ee7b17e7079f4ecd)
(pk 7 14 0x9f432e8171779218a8bc277c8e1734ad965e405a7d631cb20a3a3c0fffaf263fa72f87cce1d089deb5ebde23b6ca0b51939961c3a26183e6c50bb8e4d31f447fce4d86679f09b136312b4348d072c4fe49353eb14a658c305a8c9b8741cee305e4b0e865f6fe828e4123e1ce8c53ad))))
(br 120
(br 182
(pk 7 18 0x1e89eadbca5b330bba4c85da0ab67532aeffea45da156ceb4f29efa31be3f33cfa73397dff0e694b3c31529a238c9a1d52961f4e8bb0e19f4bfe0499af29e530c3e919694f48c7f4e436ca47349)
(br 190
(pk 7 24 0x2fe71f8faa20087d979efcaf4ef0597d63bfb583ceaadffa74333a965f671f2463ba67fb0e3ad70ca599296e27fcfa74d1e7ac53e1f18a275321fe4cbbbe5a9182c9b0da61f0bd23c648a4bcea5a96cf)
(br 166
(pk 6 11 0x39af87668d6eaec444296a4bb0cf6a2f3e0bf38c465ab4e43791d3cfc390c4ffe695945ff625f7faad29b710f5c1bd629b0d230bd230f9fc9)
(br 192
(pk 3 5 0x863f05c21f)
(br 194
(pk 5 10 0x20ab7368e736d584f2d813bc672d17a2e94d3a1294b8677cd)
(br 202
(pk 6 9 0xd3421d2fa464d3ca7b38b4fe87fccc8fe85489feb4c9e1783f96a6c9b5d8e65b198f28fe3a3e569f)
(pk 7 14 0x27651887ca5ccea277c7ed300082f7c90ef936268663eaad36fa332edae186430f90df43e176754e84ba4b1f22ce8f93656279f04c79612fa7cab3f4e27775357c9918be0f730c7c9ecb53e39f92d079d6c4e62f07a11f941e567556d7d9eadad3ff8ff4fa46d92ec25af21f17dfe0cea0b0adcd48956ec53ed69e9b)))))))
(br 156
(br 166
(br 102
(pk 6 18 0x45ddd03bef965950e95187d45db0593c09148145c23ab7d3baefcc99b79e814351d78b6bce642366c3f2302302b43b2322bc88ec4796649cb37d230fa8cff51a29d37)
(pk 7 15 0x5f056ca5a0b2efc5460affc16a2a785f2376f394633a8b47bee1d990353ca329e5ece07db0b67f859d28c2b2701c4f396e3c3a965882cbb49cc7d9e18e70c25792d17bfc61fe82ce829e414454e79f))
(br 182
(pk 7 15 0x37f54c5eee8268502abf1590acb2c49c4d02961f48fc73b12a6594b25878be9865a51a5be8899e5794cb017fa8a9ce9e43e3da71795ea34f80e862f7a3a979c8ba95180fa48914a646b2ee8a9563e22be8b3491277270fdf3fc011d51a7c5f9c9)
(br 102
(pk 7 16 0x332f91e788c16cc8fefbba1473386c40b518f90cb194074b0f8a2927d49596823bf569c2774ecea309d0cdea047c1eee80877a0f01cb64617a4667a180e7b3fd6df09ef9522b360bcac072d09b1ef1d154f82bbaa313d1a9a5bbebc5902a8de6107a0e7a4a66ca2f979ea34ea2058b279ffe9d475f1708a7b4e5aa7c8aa19e7a088df1387bba518ffd)
(br 94
(pk 6 15 0xbe2fa2ddb8413b2a1f2587ad75f17c5e7b0a5b3c7f14a42f852cb42c854e1c7b0f831145f0ff8e97cd6169606735b610ffd)
(pk 7 12 0x5f0ac282c071fa7de4154efa4f9761b479f1150a975460b3e91c34868f7d4fa881abc7f4f3a25f91533d8a3d4adec4b034e742a5922a448cbb1fbc910a80ef77c3a134e85494df2fce3650ffa4628ea603b9ad753c3e54ce7e271ee93c957b4b6f8cebba8e4da93b8f)))))
(br 190
(pk 7 12 0x125948c55462f39965496cf8e8b27e53c48a9ce8c596b518acf824bd467e32505e91ecafb9be962033737aad98f15164fc2f9f5f264fb9adff0d90f93ba9a76a32426a3732d533e52dfc99132d91e3)
(br 110
(pk 5 14 0x14f7fb712ea88c5497ec83e81038a919ec7f13)
(br 160
(pk 5 12 0x31eb2be5f0a63cc53e2646e2f3d82396fa0f3aa27318ab6bbb1e2bff292afb)
(pk 7 15 0x8cd3ebefb27e115147c5fe2a5162d8c47a80ad4b0b29645b1a0a16c9e968ac8ec41405684d725bf8c55b17d6e2c547d48591196d88e6a9946e61baca2d00d2cbdcf183fff4f0bc9e212fad8286f8aa447d3cbd642b6a1bcac75494eda3cb4bf17b20a9d4539a2aa6add89e9326add5b23ab)))))))))
(br 156
(br 83
(br 201
(pk 7 12 0x3d4c91eec40dbd95521301ca7833a209d2be9ea1d089c53379e93804929273d054253c9265e135b875cd45adf67543a3ca7baca1c1d0d8283aafd06c08781bd24e812683aaad)
(br 189
(pk 7 14 0xff09d4f397de34bea5949eb9a6f84aa5a794be17af82d477731b32beeeff83653ff97afbd0159d1c2c011dc9090f09be9a3d07112bc482c184c46a89f6642307937dc63c93ce741311a4f6ce6c8987d7ddd3de64115cc8b132f357911c6ce74794243e87)
(br 98
(pk 7 15 0x18c0682e2499baaa0e222f9393553cfc61ad66cefed98be5845b2252d484ea5652fc9aa87139eabc352c6e83aabdfd18cbb1245077749d1543aad5e5798c464f540d8e590b2877755eab1f293916aa0bd83)
(br 90
(pk 6 11 0x6ca52c5a3616e6a3007a99f4077a126aaab5fef652814b7326f2121e123a89854b9f)
(br 44
(pk 4 8 0x8a8e0a0b7d01de4b1415baaafa7)
(br 102
(pk 6 12 0x1fea785a2dac87ca9d180aa40b8ee7aaee5c47e166cd8c03e64b6a807664b45af67c99a94f929ad3d0f)
(pk 7 18 0x5affbd67c4a34f80713792eaee8eed8fd3ea6a79c035fce0f7d471fbfc4e340622d6aab4817d7a0525baaf677fd88ca5d82adc5a0f40aa6b2ff26974f0f69eff2d588ff47a7a593299f351f858fa057b0b6b7be6a3c693d7d471f9aadc7858f6de548077b9e1)))))))
(br 85
(br 201
(pk 6 15 0x1ed5543a0e73bf1010852c9dcf5fd4c2943dd4b275786d4d54077b53ca89d08a88f7e2aeebcf50e83cb05bfd0206bab7)
(br 189
(br 155
(pk 5 7 0xbf6c87cdfc2366e11e422cdbcc34c094fd)
(pk 7 15 0x57c2ccbd1e1a339217bcc279ebef3f5eac45d0f816a5e787de8fcc9116d1178af8bd6e3e33748695eab6711015bb3f917c1600addee2e5f29e859416b75d061e7f8af8bde88a16713071380745d9a896908683c8d5042a281cc8182ea63ae79e5e7aa9783c7925459f8c0191179eea62fd3d6ecfe447a7bfc7ef11d5d2aea8864a1510595bf))
(br 195
(br 137
(pk 4 8 0x79eeea8a3965aefc79f7e4e470553ed7b)
(pk 7 20 0x52ab4f85b67be31efacfacbf087e196baaaf87c54d57db3ef2a2a32a552ea89d05d05dacced3efa3d869578fd44a545bb6bb8a8d431d14a187d6544afc4a42c1d674e430a7915ade178ff886438417483d82fc694ea22705a8953cb657f3c0816d950d79454b225b99856ab52ca5f9f05b4438a9151f92089d4dc50ac36d139dd7d8a6387549))
(br 110
(pk 5 15 0x12d9b4161c747c15ac34baa57c0b2cb5a7d55397c5fa991e3aaab69579)
(pk 7 17 0x2f8eb74cf443adaf26b058b69f76fc51c4e5afa22109155d206ea72df22ac2db2a66279f5182efabca49ddb372889d57e4abbf155492f97d4c30c817d5ae96a355510f86c33ba9a885bc883afd5f0aa95e9e7ca8f7a6d0335aaabd14af069ce9557d46054b2a0515a8d7c548abc9ca54638d)))))
(br 78
(br 90
(pk 7 12 0xa40bb996826de44ebeb5cbf0a902a586d7eabd42ec3f2cd57d46ee355f52ea0f280f0a8c674e0a34a32ffc75354b5f0b6d4dea89a8ebd42cf6b0e4be609d58452fe97e6f4868842d551969ac3)
(br 86
(pk 6 13 0x65247e33b3882ffc07047f9be757b459e603274b520f7d3fc1e1ba4a6fa975e96d02052ce71a12c01f25a23d4799d4485d91e26f9d)
(br 98
(pk 7 12 0x156af134e12a3371cebc4d114bbc82bf4e63280d1d5fd056b6f97b5acd4e7540386a9518f61b0fd6ecb082b2a34e7e2ca8a7f38f3efbc4d401efaeef61fbc5de01bbe1fccabc984cb5df5426593da9862783)
(br 84
(pk 6 12 0x1e4bb2e2874857de9377c364bfc5f13e5fbc28a7ca19a9ad558cadcc530fdb2cf109c31a1ea9c361a7e3aa915e7)
(br 110
(pk 5 13 0xa20059951ff0afbe0aa34eed8977dfe34b222565f0024c56ea551103a9)
(br 88
(pk 4 7 0x5f1b81929aac15469c96b)
(br 96
(pk 4 5 0x1774ea32fa8c492c6c3)
(br 116
(pk 0 0 0x0)
(br 102
(pk 6 15 0x5b9954a701cac177c1546861940ba8efa1bc7e90d478ca5e20a8678a664ff43c1f2cbeaf82a1d5)
(pk 7 15 0x519ad38689f9887cbda5abb2f9ea96259760bbf7b3c088dfcac9762c97696cf1a0b6b1ed26badc16b5c55c1a6c6f87f1472f83d52cf659f6dfa4068e0dd49ed2c0ef9afb46816c36fa59ec4f63086fd4d2cb76aeffa5f1e52d60cd1c342c0b3eecc960637471b5405a2d02ab47ed92f5c3))))))))))
(br 80
(br 84
(pk 7 15 0x13874f1bed61f55590ef2986a7aac56fc4c875658550da81b7ea1c4c28ca3282a71e65be88a1a08a6052c17cf3ebd719f49ea9207c482c37ef0866acec2ddf2e21f05d55db1eabe7b5541366bdd79087870bfbc26be4eea54150a269f085e1b52f22417b5bd6439d536e713a1673f)
(br 90
(pk 6 11 0xe84c68f2aa8919cd574221a6af5176aaed4609b5aacb673ba82057b550072d7ccd2e646110971a492d105dd85ac32186be8ea255ee69c0f2ada1618444805e61ff)
(br 102
(pk 7 16 0x35788e92d8b20b04d7c89d5e9360daab79be2bd1d4a70da15db29084eca99bd89e1763f5e5be67937a8654cd390a978a438eadd77770fca6719986589b4e3bfe1d03d024e8b930bf96efa2bcf7796244dbfc14364eef76e53c61ade51f85b0f832aee9578782c3243e70171b39568eaf4e272150e3e279988ecb4f8bbe95e415dc368e27bf8d9cea1d5)
(br 98
(pk 7 15 0x4ea50ca44eab2cd4f50d9497aed368d45f7c0da9796520de31bef8a386eaaf98d14ff4e034b1a1383aa06aa834b5dd3e5b176c1bcba32f880d2c3757b63505f0c9d3396bb83477e3063c86a3cb13b0ea1c341d516cd999e8e1b519f88ebb1f9654686ed88e7)
(pk 7 13 0x1942ca15dfc9775d6b21bfe28e2ec965d8b65d0300d878ea37384a44bc68875ba916c7e342ee9033543e22105d8cbb52d60683c1763aa16184ba61a3bb6433f14df17cb6ff00db5dd2c025d8b77c7effa205869e00d8dd9377d472d8fc5fc399c47e0fefa58d06b0f54182bb61f97d64beed8fc0247aaa34e135f4b29e05d472dffe7)))))
(br 84
(br 96
(pk 3 4 0x9ca31ace1b)
(br 110
(pk 5 9 0x29791212a50dac2f9737a6d3ca044bd1d)
(br 68
(pk 6 15 0x240ad8a6f84b415beee86dcc990cca1b82f8330b5e37c56fc26f2da9df78bdb8e909153aa8dad3bb6157f85948d0a93bb612cb)
(br 154
(pk 5 8 0x4b40bc4144b3ac1989e32596949659d9a8be1aa92c174f)
(pk 7 15 0xc612d7d4fd13c6af3a520a5f8459421f6762f6b8602fe61bc6a4ea182f6c160175789ff45e0a1799d82cb420ba782605c4f35845b4a8c5b0c7a8a6ad875fc21d54c29d9d952f99d815fe868384cca86f6b3b845e2d4e13c2a3af29275fa0e559f6117913714938e9306ddd5182a93ec3778b4f6a154d9dd89f49ebf1921d01c861874164e5a4d5)))))
(br 90
(br 94
(pk 7 17 0x3a88b1bc2d9b2eeb0e03e64f4cc855a2976c6a67afb407a42612a0f2e1258253d4b86bc0566614b12c52c39ea8ba9a5d8c2a3f69690b537047ac4b57e0f6b4ba5fff4a5fe1f24344214b59c4d5)
(br 74
(pk 5 9 0xea960eb3d56abe25a97b258905299363df1263a6af5)
(pk 7 15 0x7d1ababb62eeff06e9d6a6be794430ccd57c484fcc07ff0d5dc3b68de3f05a9bfdec5f6761a4deabb3ba75270f8e8363742e9d4f2c240a94b3db5306a8c6eddc3719c611d3ea5a889aad469ebcaf01d49206a0e4cea84773804999a94d18f41ece011d33a087f0e22899b8db5c24352c84f6ada5b8712ce051abba789c4a11386ee7b34b5dd5)))
(br 86
(br 98
(pk 7 16 0x1ea90d4e630d6b76c7e16c4aa9b82ad7b286a7a2037656d17bcf1ad943562aba5db01efd438f6b9a66ca4ceda87aa0d177db872c960d6bef7f8bcb2cca66e71129d56af3993c1f078bb11be8eaa86effa2879999e8eab578356d5d83f0cf2138688cdf9906d57a871bbd8c3e307d1cdd5eef13ae9e51d0d871ba87aa2783)
(br 102
(pk 6 15 0x4eab338d4d045e55a3a2e05998f80e5dbba3da90eb704dc4d8bc0b89c4f532ed21e901ef82fbffd94295b806fada05cbb0b156af31ad76d1d94edb3a38282e03d5)
(pk 7 16 0x17ef3d6e0f7d8177444aa078bebd2c3ef32d8969c4c13d652cbb359ac1713cbb96fc690013ca4d97bfc0796f3a112f59757714ddd6e3508074b3c786670d339b946584d9cb5389d2fc4fc35a1ac994bb05d21aa284290d6e05adcb27516a1bb74671a9b9ecec86ceb705c863f5da9177a5558c0b87c9cbb43d7db)))
(br 96
(pk 6 12 0x2ee03805d5a73abe13a580f9d0890480e94cb39c752d9c44e963a5aba0fff0bf086c751c3)
(br 94
(pk 7 19 0x68f40bea284732b29682c7acc6bb4815e2a610d25a946f35052986eea335af81385ecd5ae587c340b6779edf5b41842d5ce586d505b3e81d3991038d4a5835aa9b06d52fc2210d16dfff4de384f58976d6455503c68551a3adfb62a76e8e07bc0e935637d5c51c2dde505df078c715e3540b32aab1bb6149)
(br 88
(pk 7 11 0xce21aa30174db378ea03a8de83d1f4f1c61d3b382d7c7396f17d2589e396c0b16c03ddc13a4ddde5b08aacce2a1c5b13b0f8c19d1947994c5dccc790fa3ca67b6eccc029d9c89b02f8c3aa6e8c9)
(pk 7 15 0x156b2be5db585a7b412e9eaca116c65274b2ed10ed616eee31aee97acbb43db1def213fd79e8a7781e1c34133d9772c4e0ea89d7c1abe5daafd035dcdc3193963730e0ebce852039640bf977450fe58c07c54f4ed9457a72d0eabc07c7544e2afc86c3eca63aaf52402e3ea4bad61abe04a70b65e09c744e8597707b196bf796416d66bed85)))))))))))
(br 162
(br 120
(br 83
(br 68
(pk 5 12 0x1aa052f71635dcff786f25484df02d0976369f67)
(br 200
(pk 6 13 0x1ff6304f6037d29ef27fafd4de93254c67ff0b7499cc8621e9b498dc5833ff3ca5a02d9c996b51fe0c9)
(pk 7 16 0x16b3200474b4359c6eaaf63d9693c05b7f5f06e6370f6112fa4c1e1f099329624d71826990f8eb98183eabbc416a252c7aadbc95b1de6d14bc86eb6f3c1df6435de5b9a89c7620984c0d2dd3ae761a1df4ffa84d4266a06a50e70bc9af20a94b73d656ce63556ffe6dab)))
(br 85
(pk 7 18 0x12cfaa287ca91205b5b986f2befbe19d5eef1f28b5789ea025afad99def6ad8306b9c46e32d6f180b87595870c6dcdc71b5d596e678e994b5cea87fafd889e1b4dc4caa57114bd9ccea7b5226c60608d6743fb385bbe5d33ff8917e047e5f79dfedefc169dff4b9f1eab752a7890b)
(br 84
(pk 6 13 0xd4eb58fa0db29dbe7573026d447df3a82e8153c672f3a85a129eba1b9ea9613c67500156c7fc5a59d73a1ff)
(br 74
(pk 4 6 0x1099c75adea7346fa7a9)
(br 86
(br 96
(pk 3 5 0x5dadffc3675)
(pk 7 17 0x1066bb364c4e6becd75b95899e448c56ff8731f12beb713ff1582e7fa15d3a896750f897560f579d43e0ceb3a112209ef339959d57c4b1a167ff1037ceabba13cafb710db9ff9749b28cf18afa9730f2a4ead33e094d8932b994ddb8315bc09b8361f5bd7938cca2ad9d41f061333efadc4d53c836a1521336adcef37fe652e75e7339aef667f))
(br 88
(br 70
(pk 5 12 0x17d9e4d971339f9eff27a8f24c3675c60bb937e52d9eac67bf98576e5d)
(br 102
(pk 4 10 0x2eb4565797addeb743c06657a8578d5b)
(br 119
(pk 4 10 0x5dbc8fe85455b07eadacea2b)
(pk 7 20 0x2f263e5d83e315a0042f5f654da32ac51b7445f0eab9bcba311ec1b7402563bd627f04ff78fc13467b8b5aad5b41315f19738fe6e18afc3e45c484dc4ca5de7811d55b5bd40b867f2823f976634d8156fca7bf714dbe4f51b9d018fe1b35fbf3dab7e4f53abbaf0467fbcc4eaadabccafa6e1e0d081260634eac3a08042f0f9de0bcadec8d6e256bb09b2e3))))
(pk 7 15 0x5f653189426241188bb1318df1f9d126d6e1f2f093710b64efddc0fc2dd2e2fde48cad95df199e365761f5f133af511ba3abb8c47ebca3d4fe2ed9f7d6dce33df750624cb4cf32ae88cd870dad8c7b8975797cf17706931bef3)))))))
(br 160
(br 110
(pk 3 7 0xff415151a2a935)
(br 90
(pk 3 6 0x20896767d5b51a9)
(pk 7 17 0x3a433a7bec31537c949e18b3b49b1158f71a35f133a42915ccbfd90fcb353f79771d6a56229d7dab617b7160decbfe329762ca5ba7d2d02b11bec57ef3a4ba7c43d4c5a8b156d14f6aa1f7dac8eea2051d454b51a7f6ca42b19db548c3bb99882a885dabab65915feccbfe39b29eabb8560b76f9dc7811eb200bc5f55b1bfec969ecaead9abea0a773aa39f)))
(br 180
(br 201
(br 186
(pk 5 11 0xccad15db2ff0b282d9254ad22afd2cd9ff66eff28ce28bbfc48aae27df303)
(br 172
(pk 6 13 0x1b30ee5941553d88ae8f73d96fe18bedcc1548ed0de26fd945409eb32cdab612846ab3336514f717)
(pk 7 16 0x105460b2ae45a66b14ba4415facad062a31df9d10662a5b7e82962b6b22cb7f42459066617b66c5819980a5ff2ec95e2ed4659fe58a5f8e8fe5d9962a7bccfb53d9c622f1f82f155a3173b5ba178ab32cdd0b3fca00b9c5ff29731f97e81fe501fb333457a96245d90fd6bfd9c5571)))
(br 178
(pk 7 15 0x4117d2d06b63664d78f6820c25eae6bb0c54b3bfe3781d595f7b676a2d58fd07b352475947fac8f686531de0f654cc56f713f4674f3360f0c95ed416ff6fb26cd2c97b2facd9bfbbefc7a8cc01415195)
(br 119
(pk 5 11 0x15f7f5ff146f0b69f53c3d43ea7be8bbadb1989f55b63519eb499e56fb)
(br 195
(pk 6 11 0x6fe6a6cb7f8156df412d97373c67b16ad88c1de466a5b8c825ae754d996b64d92d08c8337f37dbf)
(br 199
(pk 7 15 0xaecd94edecb47cacc80c570305a4bf5a0f95e059903c2fbf7784be65b7e1f0acb5cd5ecc83c584bfcb54ae33780cd71908dc1ff433d465e31662a35919ea35f8ee1ed7e59c78aff8bfc5d35b01c1)
(pk 7 16 0x187dfd9b3ed6d5c3e7acc82d25cc0c87e84a6f1d18f5da7c579a8ffcd55ce673cb6fd5b77a08c3ab85982af204193e766f56cf403411f5af636673d36e6f664f504551ec06edcde45923d819d1ec5e4deed8fc3b8fa7d479c82b4ac0b55e6fbe7a82add2518ea9412dc63dab6c6a35512863518ae2d055f99993dafc3bd5cf43750446cf))))))
(br 119
(pk 6 12 0x51befc5447e6a31e84d490d1f90a2a8d3df77c14ed64acf52b921bfe0c656f68f292fb53efddca477)
(br 200
(br 84
(pk 5 9 0x28ad22f22e2f42fa6a328177d26bd9c0b24d8c9670dbaf73ff)
(pk 7 20 0x158fb2a26d488a9bc374d1e7bc4f3d2b89a3307db3786f1b829fbeef3329daee0a3777beb189bdf53313f663bd5efebc2efe25df3ed80fff06fe34bea88fa3754d7662fb04834d764992cd50a8892f964771deaf7e4dec6a20df75e2a699ab8c73e3c15ac94bfc96bf2c8ae9ebb8dcc4a78516477030c5e38f1762ba25dde37c8bf62d96218a1670049a095))
(br 190
(br 166
(pk 6 13 0xbb0ad96f8bb2cf3005773a0aff5180a8baef554ed49e34648a31789350dd5b60cfff16fb3e518277c3b8038f4fe7)
(br 84
(pk 6 12 0x2f3168408e1b106d261f8e7e22f59aa5224f62f0cf2b7b61bf2fd54d986d2a86e2d48db0fe5ad54604b393c5bedcd992a139807fca57e51a173be57dfd)
(br 88
(pk 7 13 0x546ce0fe7af62cb64f52605277006b62c969b923d80da0ab24f1ee60d123f73570575905178fc90acb4b20b8f73060059d450a8cce0a59c7b99680cb8a9e132ed685e26ad9ea017d518fc9bf0772b95)
(br 192
(br 186
(pk 5 10 0x146dfc4c36ca33de6fb2770f69dc193343143f8d)
(pk 7 16 0x1ecaeaabf17df62a7f45ad85f378cefb3f268b856107ea389b39a8d172a7d868ad3c2ae6743f0dbcf43785d15264ee039bc2657ada2f3307f24595187574fc260737946e659370fcef7315bf0099cfb51922a51891599b993cfb05151f8af46158fc54f7a178a9e8df7c0b83eaa063be3ca224b2a30de532b6f4addfb64bf3de6054170dbbe14bf165ce162cf477b1))
(br 205
(br 228
(pk 6 13 0x8caee65d2c82930fe7bcef61ea9e20a5f24195b2b93cbea37b04f3aa546ce2d135187778922b7e2edf6a32f)
(pk 7 15 0x12c2f3f1ecf4ad9f9ef0781e4f8a128a7bdcea95c7b1ef094559d7de6c9ef164b5b2a027bdec1f819aa95c9f29df83f9f9ef06ecc9fb7f3de7b8b260f95cb23f3de1ef1f967164da84974ce7e0c6c8fe5f3dafc02fb0fe4cfd17fa56db257032a97d8b1fd388dc9afc7d3fb9c4b57e2bafc1c5c59518772b857cc549f33))
(pk 7 13 0xdfc4c93c1fcdb3314ae2c95d8f164fd462baf8eee62b7e15dcc98577e2a1e29ebb9a971052508a9747e6e675dc3b8282f5dd94b882922c8bc74fc182aa346652da918bc02a4134f35177a78fb65cc5498bb32877732c8f6cc89f29c5398fc54bb42ae0ee3f15bf07e5c4922efb5dc7f8f7306e8f))))))
(pk 7 14 0x23c2162d2ea75b3d412141bf3ddf123adafcff18afc2a23b8233d3b64c266eff1093412b04691b35c1509ed163d41437720950a953425941919eec8d9af8464dde5a450551068dfe86e07e350145cef25c551003f53ba080be28baee843b9de83b20de8d0514adff3)))))))
(br 95
(br 182
(pk 5 15 0xba62126e1bfd2d0995cf2712464a7d5f026e2852c0f1fe187f429192af7784e71d)
(pk 7 17 0x10c3e919236771422ea5a17ef1df56198f31bf7c348dd4c59c24861b6e2754fb3e3ed80bdc96a89432e87d04c532ce96165f97eef413a4291d0e02c3fb1e3d9d8ac7d63e045f676ef1fe18e8d246fa0f15975e58caa1f41863a252dfe11998b3a8b1a6f1b7c5f8465c60fafd5154fe3accfd21af7783))
(br 143
(pk 5 10 0x524353d4837fa889068fe1f1217fd3a86cf5ff23)
(br 102
(pk 7 15 0x1dd313f8774c56d4186ff6e23b8cf45dd8f02f0d4f0ee971006f2a5b2b0cbeda7b1f485e17d22e2eed50170be1aa946ff1fd7f8a9a438bcca00958fcb8bfdea318dfda16d8f3d5fe1f3b7cbea79e8ebba0b3ba0b1d76eee1d5f7aada43ff23)
(br 174
(pk 7 12 0xef33c1b1b39fbd2da8a9e4b1f258069977bf787cf586623ba623d4eecb214cc357fd2187e86a2c445ea794f48c3e179fd9d85f7a7d321648c1e1f0d5f8dc4b26562bfc736c22061ad350eef05a89d)
(br 83
(pk 7 14 0x1885b06fa969f3e81610de5c71e63a62bc2c3eb7329e99c62b7bf4f005c2991ba598b39f862fa0bff04ce9bc86e6d0f55e0ca437ebbdfe5c7320c6950e7a1e7f9e51f4358b03c67a4c9d)
(br 76
(pk 7 16 0x5286fd3c27611bf7abca985eef7ef1a3103ddd5f0dd098cb2dcef5b41e3b755fb8bd5fbc8cd2c0ddadada0fa2c0d42add216d5ecf0f830187d2c2c06c6314bedc321abd9d2cfc1cd7e9265db86a7b3c33e01dfff)
(br 182
(pk 7 13 0xf9eeff742647ca67c1f0206c0c5c3d84b8bfcc61a999fe31810601971be4c8765a1936e782041bfd2d0df860f1fa7107d0a58eed34f1ff3e009cf2718b84bc7ce2ff26474f49c43dde1793c4f97140bfc34cfbe1f290f83af)
(pk 7 17 0x6e38c795f4ca51b7423f06b384b77c2077effedad83c817aa583205531eb0bd83a314b517dd76e9dea7e90216c2b079de1f076f7e199c1f6796293183f0c7e5605feb390e17a82e7c863f3d90ddeb740a5ff896c19ac57eff424318a5b15bfc0ba33fb7cd9115b8f89f4f1f545adc43a58d9dfe211d86a7c9af8f1fb713ca9f3f7cce3e0b0daf))))))))))))))))))))
(vacT 77)))
(vacT 105))))))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, true)] (rootF 4) :=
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
(up (br 191
(br 197
(br 155
(pk 3 6 0x157bf89e96f75f)
(pk 7 22 0x134090679bbef70a696827bce488f7a6c081b437b32609b3bd533b9cb5c204e15b644aef77dccc3dc8b5a66599c8535ef876b71bc7a6c9bf4c6b5cae371de64d39266d6729644e7adbab2dbf509b3b9ee88709b58279dad668ad466c364f661f6bd049969ee73f9aad3896824c6fe452d8ca6bb9bdc9a3f4735209ca124ed73a6df49c8b0a2d5cf72d4e4f))
(br 162
(br 180
(pk 6 15 0xfbdf575dee3ea3357636775bf580a1b735bd5eaeebb3b8faaefa8193c64573dc3d9b09ebf54e4dfdac237339abdd71939879c80f6be66bb7875a82dfa5)
(br 205
(pk 6 12 0x3d1f7e261ef39ca69fbf13b7bdce41d9cc983ce5ad14d60dae67bccf12147223dfd9b33b9ade7285f5adf5371ac2b7f0e2b7bae264f)
(br 200
(pk 6 11 0xa37e12d289e7373cae6b1501a115e612edbdea215cd1e329729ddf2bc6de156e8e2d471689fcc1e23)
(br 115
(pk 5 13 0xdddfc18aa069b4a8437298463726f08fe8aea57d27812e772ccaa1189e0ede52eb)
(pk 7 15 0x5539e574438cddbc722a9510fac1d08f3a3a1702876a5728992bc6f814231ee7226eba9504cf7ceadc0058fcc951c56b6adc968f2aa92aadd4c7264af106124baf9d1bca76f2950b95c728ae8be8a249669f6b17f6b04d9556395e8b5b9f554c453a12bc6f9aedf7faf266a542e552cd3352b4799b6ca6f4cc196ebf29dbcb79bb5)))))
(br 121
(pk 5 13 0x18c0c4968fefae6d99ba098d02823fdaeeba1)
(br 169
(pk 6 10 0xe4736f6b08a970e5be2e2bc330458dedb5bafcaff4d6a5045466e37d7dc089e13d8df687)
(br 155
(pk 6 17 0x2107ad74bade236b6fbc3a12d237f633a84a555b5d070300d66fab7de9985c586b42b33542f9c7d54bac54ebe8fc3224852e9079f54adf2ef72587173c55039767524f)
(br 151
(pk 6 15 0x6a42faa514c686db225f3a42d6156b8c7aefe958b6ccab1107a0e1299c2543154a9b61c23f4096952dbfbaf5e4bd9bdc4f)
(br 174
(br 142
(pk 4 8 0x9eb6d7e22b7eb0313)
(br 102
(pk 5 11 0x11858c9ad43923f49aa2d0df9da5714b34e4ae2bdfd7aac7f)
(br 173
(pk 4 11 0x2dc6b0f7b7e776b661da39f65d0cd39)
(br 119
(pk 3 4 0x1d2b9339)
(br 98
(pk 6 13 0xc7f34ae1126b5630ae961c57f397e8039bccae332e3952e98b339b59ca5e68508898e44fea882334195ef8a29719ba6a5988f6c54e51fd2bb43b)
(pk 7 16 0x5772370166a58a543385299c8192c7de52a6f4b276bff587972145289a8fe557d87ce031fd8edb221cd295d2c4c4f61c263f95c4fcf5e391315c9fb31ac3f466252a6b4535cf566b4d5b606c391ce56d81945b180344d51761f38ff6f))))))
(br 180
(pk 7 15 0x12836a9d8dcb49845f59ce54eb213504669c84bf43a72828ab39ca668cf59adef359325328a80df4ea13946716f83b8d9c3df4afa52bea975ce8fe68d9abb9190b352a2e68fd4a721e08beeb5bc0c4d9d9bfb)
(br 186
(pk 6 11 0x4d45c4f3decd94a96b6c99a8b1a6e6cf7912958741c15917227a12beb0a5d67bc88d74aed5b89f023de2bb19d3b56e8b94ac59ce6c4f08ebc1152ebfb)
(br 198
(pk 6 14 0xf75b6a542eb9c93759347e3f84ce4adf6ebdbc85ae0426724f253451fbaeed09a8b9305e31ae6c51cd2fbaf2975c3f9afb3942484df68aa53942cf)
(br 201
(pk 4 6 0x4cdd14cf7d9344e1)
(br 192
(pk 5 13 0x18e6a5c0c7f75d2d87392208cd39458107bcba2e59cd61edefb)
(pk 7 21 0x31ad707936b3de0da423dc45b2d6b6cb7d1694d0c55015ae8383d5e25d483689c6855f170a9efc38af1bdf07a102e2e9722abc0fe6599ee96324c35d2e341c735aed78e931abc4a0f170f7c606a70e2cd173775f162bc6f099b8a0f61cfe68ebb36b5c1e75e331fc9b5b0e42214b37a5876b5fcd0063fc72623b64de69209c2426e3fc5df733)))))))))))))
(br 197
(br 155
(pk 7 18 0x26f110235b88b8aa4a464ceb37d06d60a61b974b50125f64aa826cadf9d494adf2e59bdc1d89dadce786d6f0656f2cc1a093c0c890deecb34b957ee30ed4bd51bfb361dbed5889eeaa97c6ef)
(br 195
(br 127
(pk 2 2 0x13d6f)
(br 151
(pk 3 4 0x22e76b47)
(br 183
(pk 4 8 0x25ced451f7df036296a809ea94ba7)
(br 119
(pk 5 10 0xad69c2df0555153ada85dcf139a3ce5298fbcd7f5ee31df11c8f04e7b5df4e76cdb)
(pk 7 19 0x3ef677d261cef86d02fa4d044a48c8b39e8ccfaaa6e730d13c1eaf8aab03456dfc4589b5096de3eaab5d604be87166d56d36b55f6825e8d7be27ade2773cf742e45a721ab9bdd2cf4b4967ae4883dc2996912672373bc6b8be7a824107a9daad0bcdb26724585a824ce7a5b59c9e89638fa0daa894459cc3685c75351296c726b3)))))
(br 193
(pk 7 16 0x11dac36822a9154a1ab6b7d56608d54b864fdf5ec41d8c8b7d2cdee4cd0499aad9dcb37bdbcab635222a922aafaf722a9ce22aa9199a0482cee5b6f24cee557da12bb66a40d1502f61ecc04f72284af33228d99ef9f5a1036326aab928c980d361ef6676893dfa523ed3a6fb22b66094f7033cf5655b7b9)
(br 185
(br 201
(pk 4 11 0xb76ec367ab99339e474d7a7222c3b)
(br 180
(pk 5 8 0x209c89ea8463de728b84c3e052c82c6f76b)
(br 198
(pk 6 12 0x9cb303c9b3bbece49a35272c4f2992993894d9ea84e2e0fa21bb76b70ee3927a26dd4a69611b4794abd459cd6e374139e9ce4116224d04e79cc74581)
(br 120
(pk 6 10 0x4588e30d1b86ec622e2e4c4bb98ddee1bd16289f97f7648e64c6e9741814e099cb1a8b066ed298a9cd1018767294f387b8884699b014a67248465d5)
(pk 7 15 0x53634b2225c4584673ce4186ec9a0a1d53767bd1707ccdace68cd15e0f67708ce7832081866e8535b933b776d744e53835331ba2ea2ce437f6774cd6a17735b93394e73e041cfce67979a13671ceed39f89c3d7761ae3f0185afded776975ba7392609eaa2f9c3dced4e73bb99b4c926626e6037a3d298dcf7a2cb7676772499a8b639f57)))))
(br 119
(pk 7 16 0x1a815e8a181933d09bcea9c6ef0f70949937ce776393deb01a912fb633d269da1d9cbedadec8857be39d641631a891f44d7c613a64ce49e387b1ad6af453bc49cb1bec8c08fb6a2272a4523dd3df7deec27af166267b3548d8fdd8771cbe6afaa0bedaf4c5fdd876fa9e83b8ed326ac18df63aac482dd566e6d9c931bb0d6bbef637fbeafb3)
(br 183
(br 205
(pk 6 15 0x39c736aa8a2aa5ef937d3ea580e3928b01c44146f7f369745e100c938ea37c684d5c9aabac537d9d2e193e81aa92fa81160ef9ef7d6adad387d517bb1d45e3b5a71)
(pk 7 16 0x6e0def86c1fbb0944bfd84dda9394212837d41cbd0074aaa14543bfbb17c3b8a3a7f34a554a40e39ca28693018ffea964435393d11cd856369b67d6995d550eecaa849fac9bdf54214db243491549d0e7b650c53f45c843b7d90a8087622066d96b13d2dc89ba7a4de7bc2501aa80cd4eec6c768ed1da8bcde7bf76129edf7d5389c1d836cb4c8ded74c7ab))
(br 169
(pk 6 14 0x691558d449cf4e2adee9b608bdcae9b71c9c989c9a07563dc4a73c07cee1f776b5d9daf1a5c2561c34faab39aac32259f3b89a715cf715c231af1f644f)
(br 203
(pk 6 14 0x13796bd10efe494e4ae9659bebea4ef71e86d2df51ce2e06535cf7d5bbcaa06ab4d0edf5278e48b)
(br 175
(pk 7 14 0x7aa6b88b6fe9601eaa199a919d51f760d3f1166bec36661bb1fa1a5e4685dd4d46ee465a9a7b1f7de4c045df9a03b9b9e5aef211316df06ecceb5d38d1613a6100f5f29335be0dda2facdcd8530f7d1351cf85ad5611676a1faefef7)
(br 180
(pk 6 14 0x88773cceec63e81a10951d677c45eed0b9081f313c377231fad4b4224f716956c8b638373d0dcd6cc250f7259d1d084ad6f8f7993)
(br 205
(pk 6 10 0x6e83821d5536d2c7200eb42545f76e6aa12e36b445936df76638128cb3bb3a5cdfd9b57b76579bc709b633b2cd84bcc5a578bc093)
(br 200
(pk 7 14 0x107032b894fe513c41d170dad6c9309031bb1abeeda6d61304d5da9bb319eb773fb285c4f6be65f4b8f786e366d6b94ad74b9e8798f391de750d3d1913b76737c1e0c6c96eece4dc39afeec459c8b56bbde4e2efaa338e1178e06e90d43dd8918c4c7d326d68cc6e83a6fd)
(br 160
(pk 4 8 0x13fd4b43bb357363)
(br 105
(pk 7 15 0x277c05933da2133bc1be815f6a7c3612bfc3ef04384b349a1b53b48496ffc06f03630aa6d513d3e424eaa9bf566e62715cb523263d1eb01420c6ec71c3dc985a3676a7d3937eb985a86d3193907c7d9)
(pk 6 17 0x1ad268a9acda58577b894267b95d3eaa27836f36983f7304a4e68f4d0d1f7a15f7b937d4f4267a6e071c06d7d5435cc2545c99ea18e9bf406aa961e93ce83b9)))))))))))))))
(br 185
(br 193
(pk 7 14 0x1b8b056f99eab7e6ae52ab17330370d4b9196cc699e2c9dcb59dcb37b97e599aa0834970d3733e1f167b9f8cef54f4aa09413b71a6e767845adcb58b470ee661141550ecaacfa6d620ed154a3d585dc62c7184754c68afbabd37257)
(br 195
(br 155
(pk 0 0 0x0)
(br 157
(pk 5 12 0x2fd2987abe0ad637814a6e6b41d3b5b32da2e3b53b9ef6a59945b225)
(br 119
(pk 5 9 0x21df3b689f702a45f8eab6ec90ea9c591da66a3b)
(br 207
(pk 4 9 0x6ed4371aeaae60d71b3d2d39)
(br 102
(pk 6 11 0xed7e970652e2bb20d70edc8fde00a2e974e728207619154ba7d9810ed47554a6ddafa7637dd14b)
(pk 7 17 0x1ef2770b5efa76033208940d1b9d9bd2dacd1ed41ac6823777c36d1e5a2d3de769cf45db222c21bd1b66f13c366fc3b077729a733a0bedca5d11cbd0545697056d41d85720cd044ded73bcffef004a2d37c5cd9394330b9e3444f4e079e9694a73909bd3b9e4e2726e5ae7a37ab8e0ec01391c876564e34d81daad39f6f435074167937bec6e85dfca27eb81))))))
(br 99
(br 155
(pk 3 7 0x9eb745410da963)
(br 177
(pk 6 15 0x31afd55ac7a31a2f9d1cf5a3cab0694d029c7663268fe23473dc8898a5144cf7221ddf35)
(br 173
(pk 7 18 0x1badc1b5272998af160e68818ed53076b76029c94d0206b711394bb16d3471fd9e96166ce9767715a76a1ee999cb76b74e4f9daddadd9e3f9f88e9d7c7f2411c769d359dc73d6ecee9afe5395999ddad14b62ea835cc5addfe26f93)
(br 93
(pk 4 9 0x145fe26f92e038029b6ab13bde5b63c3b)
(br 162
(pk 5 14 0x28bbf9dad298e86c4ab725ce786c230681123762457056ed43b)
(pk 7 19 0x26c5966720dff6b35d14b359a1ef7c36973d266a52f36389e1446cd61ce5147f4b3f0984dc9ee3fb1e48412ac7354a59c894b8f76a064567aa297c79dad19949fc1ee4e6f3d3745a6c062694d2ccee260dd09cdb08c4f62e6875a26a1b4b92f3529a5c7055ca38fe4d5136d04f41a59a8945ab))))))
(br 141
(pk 7 16 0x25d2c7bb762614cb5eab748cce14c329197f246482538899eab478163031eb58297f6ccf71c4762dc2a46976cc1358298ec6777ab66099df67bafd67a609970955476b272cc7e543f2fed656158532d6b0e21d9e967a635c224d559391627b3b96603698aaadf9ee15276ec909ef5da20913b43b124b22cb308897c6bf27a513c45a6b6683020ef1623)
(br 127
(pk 7 12 0xf4a7379ef5113306f42a0a97015b47a8bcf7f45ee350183c233d5121bcc71b6944b8fd9dcf54b1c7a0506bb1b1ed1f9e881924a633f3b9cc0f22d9de953b9cc0c6a495ad5c354db5fbded60fa58103ace437adc1b59eea205511281a533a2e2a37737a4f)
(br 119
(pk 7 14 0x450776a1e912dabef888d1bb633a039eed40a48fc6a246ad6cee40b364c7e59df13d39333dc4abcc66e45d4d835bfa09678cc61a075e3726297b9251f8dd0259a70e93a9b1bd583a0d444929b175f56394a0a6d12aba66b2cdbbfb)
(br 162
(pk 7 19 0x35a39b34706b6a532fa8b1d5115bf944f42e13f9b5a941913d4a7e7b805061c49826d6d733df765f48c0dbb474b92b49aa25bb22fa5dacaf15de575e666702e73dd71a4cce792dbddda75d2d8bb8f0aef751be53a3b4e796814568af8a23623d7c9eec975160dcee0d06a2514f86bbb4fc3dc8b2d1da29b7f7373b6ed7e946ec9f11339bd8c9999b1169727026ed4b3)
(br 156
(br 116
(pk 6 13 0x2a86354ad622a8761d5ec6a5be6361c35f592def133a2d4ac75738b56d32b5853dd896071445bf8d0c9)
(br 102
(pk 5 12 0x7f7d1d2e0d021eea5a514887bc557aab1aad1c7e35cc596ec915a98d2e1af17)
(br 200
(pk 6 12 0x279665178d5e069355a0bd1f4d8562ec38af26279eb64b3371b22227eed4a4595f2e168533d3757b0f33)
(pk 7 16 0x364cee0d2252b98f13a1afe5738910d72cea9559dd3313578c89e0ca58cb32874da5fd2c35c9df9834a573472cd4383be0caa9cf00742e191bfe47161dad947a50e92550e7f2e3168a979c1add9bb1160c0d99e2ce92e1943acd2e4b68380e26af39836eabea92d54dd14fcc68a2767698b45d16fd2b50bfb6754bf41ffcb353d7))))
(pk 7 12 0x5a0e5c328ba9b02548d76fe45bbc608e30d45d2f5e1ee99cdeb5dbb12f36a09f9b85aa2e6358dbbaa02e936a6cc63fd56ec5652b767ba2f5e2bc6aa8fec66e249b504aea22a374b3ad4b3)))))))))
(br 195
(br 193
(pk 7 13 0x2a918acb4411d1134dbfa2fd865bac7a82a444ea5b9d1c84b444857ff54907553b48739b90c5be1d85523a6168ecbfaa7b9c1d99e7a53238f8c0dc0ce90dce99e6b8b98e290fdab)
(br 119
(br 155
(pk 0 0 0x0)
(br 174
(pk 5 9 0x319d0793b5df1cb66319d3949c988e6cc64283931c93a16780f04768764f)
(br 180
(pk 4 8 0x359adf53d4e0edf390ec9df534ce60c7)
(pk 7 18 0xbf0ff17e91fd45c9292860921729ef6385c86fe04ea0d1276fc72652820a6fd0494661d0c9bdf8e0dce8917127745af6bdda7047be03829e931b9cfdfc42ec684eb1e6da291e0d361206b890251d9b75e63810e93ba7befa9c8771c459e005d1724bf58d198dc235e3b7c5f93bb1df4efa9cc71ed1177e7a7b91dfca9c4776ef0e76229d009667b7df67682a77b))))
(br 155
(pk 0 0 0x0)
(br 151
(pk 6 13 0x16a173b60587ce3bcf63d29ecd6c66e065243c27c08dc65f7565291decd415e24281ab1747ec66f7c7f)
(br 183
(br 137
(pk 0 0 0x0)
(br 141
(pk 6 12 0x17515378fa22261c15241276ed6cc4da14c016ee16b0535fbb009ee1fa8b5f79aed71c7da1ddf0a48fbe359144e5bac3df3ef54db3919ad089d8764f)
(pk 7 14 0xfa32c7114f6bd0502a02fa13b5f99e03794eb4176eec13b0946c06f52a119e8a7bc1d93b81ce4a68a27a6f37745ad06a99d1d04f536d8706f02ba8de8407b942987b9d0c6d78b58940d133afc3fc21b24a97125a7e3d6bfb7c40d3b17cf6060aa87637ab)))
(br 169
(pk 7 12 0x6b04e3516b4b2212aae6d65599eaa0d8ffbb0d1957d541e75aa70e5602e4a96ebada03c76460dafa76a3a84a7b83ce49c6bc7045b9afa766efcab1efd39ebf510e7d59d57ee6679adce19c09ac35cf59dc8c38d6fe7aab529cc71cafed7d9)
(br 175
(pk 6 17 0x810b67de276a474efbedf797dbef01be1710efbd7dcd4edd4bf563da3775357b968e65ad3753bc6b93e251d4a2d3b435deb58f6881ef74b72bf)
(br 141
(pk 6 14 0x23934a3b3d2fce79ee1c5bf86ecf736ab6fea5f68ce25ec8d6df11dad37dfc2294f73db7e67dfc585b7c6bbef44f1ae2aafc25f687a1af8b8e31748ed593b393)
(br 162
(br 201
(pk 5 11 0x76b990219123a1d3debb9bead09a53517dd90ec51424d568b17)
(br 199
(pk 7 14 0xc63754dbfa1980cc4bdf9e89aac3daf4336355ca648bf133ef4a65d6ba20da95567575cf7b7f33c3515ce3b43bcee16b1e785c0f52c70525dbb1525947a9bdd73de8cdbfc332949d9bb1346046fe7a1b42e249fd)
(br 177
(pk 6 14 0x53b61d7c7f10cd8d7da8be128542e779ee772fc70ee041dc21ac27bcf4b4fc471fc76be078fe267a84fc917f39d71f7a533ae6e8b5eb7608bbf76d1)
(br 127
(pk 5 9 0xb47de195573b59535a0567598d83ef3ddded647cd9adf73)
(br 231
(pk 5 10 0x3daff6fe84679db441b03c744c8cbf7e76baed44ec25)
(br 217
(pk 5 10 0x129cf1a8dd0bedf07f87998cea12a1671cf3de867ce0499daab)
(pk 7 15 0x73c26b9ae5c7684a9725d7e3a4a5f0198feab1df5680873dfcafa602be50d9693558e6eb867df75d664c6e7def428a0481bee77f4ecbe3769986e8d5037e9db9e1284de81be4de83fa19fd5155301085e2f6b766a4c4b7cfbcd872fcf556c702d9bbe6d8ddd7baeab07faf079de7a94d2e48984a3b5a5317cef55bf633dafa25f4713b3bd570255a289fd136cf77d42ed44b9b)))))))
(br 143
(pk 0 0 0x0)
(pk 7 16 0x73d30c8928895fa46e5076feecbeeba1395cdd6ec49ec087d9b673cf4f75ff313b26775c360d52846e7a1b2a5fa16c9cc4aebbbc96d4ac642e51ea1ce1b81598563a1a3ae36a542370d6ed2c55579251a57980fd5286d9bbf7e6cbaef742ed45f916129ee5fcd812a112a43736dcdd766db2ef316bba7c36eb83cebc0b9dae5f5ae7783e8b0eb86c1fb39b426e278d7)))))))))))
(br 193
(br 141
(br 205
(pk 6 10 0x1bc263571ed150763d66b3d954198d3457c4f718dac0cf16448a83b194052e1d9ee44e5ce40a103df50257561deae9a964f)
(br 180
(pk 6 12 0x6b2a84d614321104ab47aed0066f50b5a0b9e552a913a66d02579c85ad1441d8ef9ca16553df1980a819d1625113fd304a41d1f4c33f44f)
(pk 7 14 0x3e9ea289e73d6ea50e7d51ea0ff4834da69fe964df10eed528948a37557db0e3dc7b48d6877c1f149707bed9e0de6afe6b1ae45873c0cc119ebc6461b980be9edf3c59e7be2c0d70ed7f7899e7bde51497f3bd54f72a25c1e8afb8d4ad607d5d318c74f5ef39ea2aad79dca445709461f18f65c371907916b81)))
(br 200
(pk 5 12 0x22ea25a73841e01e355a16b59825cc18aa9b0c9ef6b07ccc8b8ab5e1c0f6b6337)
(br 180
(pk 5 8 0x7d484477f2a8589f5584fd4a838c7bfbea3f550f)
(br 205
(pk 6 16 0x355bf7d5d708c1e126ec67dd60cb761e71347a0ef6f47b16d622cce977a3c45b160f3f22556b457d49e2f948b1bdc137716459dc4f75d2fcc2211bf61c1a1f33)
(pk 7 19 0xa554a541d339725d073d1be72941d2efab1efea024101d2e129a8a65d7d8d5491caab44d6828e3242d6aa97e622d4a1f51737088b3de5f4bbebdb5807086e2d54fa1aaa23529543e661f49b76fa0bdbd1eb5d8b06a2d1625d33a2c7dee7897738506a914ef41d091614cc5d294a1e7e5f7d54a83ad04a9bd6bb1622c970d83908537d1f969b81a12e2c7de1ea57b91)))))
(br 169
(br 155
(pk 5 11 0x1f414cfa458294d77b99e3e99ec3b3aabddaadc4f6c8cf554bbee3)
(br 180
(pk 7 14 0x4fbb113552a0e721ca0f8c6efb96061b27b9b45cdd07fa4d3ef643652e675d4b989eb739190f7a6b29c95c4f2a3952df4e2944f4f0cc9b6577dfd1f6377b5b9aa398c9ef9f7a6e60d735cf1781)
(br 200
(pk 7 15 0x1bb5af4a6f1ecfa7b3de9d3765d733bbedf56e7b3d4333294f74d89e52865b548941b674cd8f37ffaa55aed4128d717f63c421acacb75458c9db90b180f4b9ca7bdecea1aec64f4c57529c9bb39d35aeb7d98e1ec255b932694b8cfb67d2866c389acda95ed7ea20d4d6b397da5c4bf4896d1102b4e0526a56bb2114d1ae27f3)
(br 175
(pk 7 13 0x6ea6d2cd4743f528ecd29557225da66780f49209cd1fd07a2556b86651c385fa777ba6f527b3d2fcf497b5d4db599e83cd239319b1bbd88b1306a5d6ba9b8e83afc9acf61ca91ce507094095ee91a9453158e6fc83b0ea53abffd)
(pk 6 17 0xfeddb644ed1e97441eceb9bef0e8b9ea18370d7e7ce23f94554e473bb5bb4dda2d755392a9ceedcf0e3f9588676a668ea52ffcdf6727b6ec323de9ec9453793fe937b765fe1)))))
(br 155
(br 118
(pk 6 14 0x550f34b6a58ca474738aae2d4a22ced0a627f33982d48c8bfe60733fa0352c6bfd90aa11f95bfaac33f)
(br 102
(pk 6 13 0xcdb6657864843256299e21552a5622d562c57230798cf62b8ba92a8f676876060eeaa2e22c3de1d85864d73b1c5339eced036780d8cef3b4f74df)
(br 90
(pk 6 14 0x39455dda89cae8f76b7f39d78f72cc76145070a4961a36a2b0e67e76c8457e1ba414c7478fc92b7f0ed5f143de6c92876cf016496287b0a495cccf2bce3ea56d74df1d)
(br 82
(pk 4 11 0xb34cd4a1deb7d45d497d74ce320f)
(br 97
(pk 6 14 0x544db160b61dcdbb01a29ec3baa0fc56a222dd9ca1920e842d137147b3ead656a5c3e71bb3bdad172b39fb43276d237606b323b1b760bcea457e33da97e9d)
(pk 7 19 0x166fb8d4aa2dda0e748ae6a562c36a7398d4b943b0dd9a8389ab767b87150ba7c962bc3e745df43d86c7306bb9ce9ca0768da844f6ef3b1acea99c3961636edf476a8dde343171cf3b18391896631ba4143b67191555ef70f))))))
(br 175
(br 151
(pk 6 11 0x4bbff1625d6be6c14f7b583e94848aa2d07cdb581f4a2941e7b8a379990778aad4a84e5fb7c420fa514c25cb5f6fa97360f3f)
(br 189
(pk 7 15 0x4c7fdfc97b375ca51cfc3868ff54810d4d392a076e6ebc08f73faaafc64838fec3908feab1dcdaa88483d11d4df35a6e70b8866bdc84f74dea5a988a739bd0be94b194ed453686be2c8ef6b1b947737347fbf2048deaf1faacd7bbe2acd1ed846fef6df89a0e45516a5b385566a94e452e72326beaad5ed32b5152aae3be14b9df0955429a8cd768ffbb)
(br 119
(pk 6 13 0x1ca3fbe06df7b00dcdbddf6fe4e38e5724d63dbfb50995e1aa2299a4ceabfbe03eec1d56be6dbfdf048fdf545bfdf17f7f766ad734e5f6f7)
(br 173
(pk 7 18 0x266eb9ef8b3b4018d528545ccd07634523937a054717f4e51ea72bda1bb32f28480a19e7edc596eff7c67be8a6fbdbd1fbb097fb8b75c10f6b83d864e512ce83e6efb7607b3714fc5f9afb6b3d98b516b043bdcc04ddfd35f8b9)
(br 105
(br 91
(pk 4 6 0x902896503d55aca91688481a5aab9)
(pk 7 21 0x1f655c6a45aff0781e196b0a73351c1d00e4619261a7bbecd7df30e8fc4aa67b8854c089db36b5cf76cc2b08cf724392e686660d428aa410e7b4dcd28872e30d0f678f7fa67338921043d4cf704d84734ff7d131eac7bb37541ca7bd1554460f9b4a2a67b9352b52a855150d487e4cd1fd6df3594455f515087de0faf9a291fc3666d38e42afa57b4b))
(br 99
(pk 7 15 0x33d16946a14d55afe8fc2ad67bb9085c1ea3bef2888d9c3aa4ae68754aa40b2bef6fef6938e430d35b9d3751ad8dfe0a267b34e46b9ac72393aa166ca94a1552b11bf39fa6d0a735da06ba884e44ab2523924d2b48278d351d9e4d8a0342a5127f056883cf4f6a98761ae2618f53e6763479a3f8a492921e56391fc359eab5df)
(br 120
(br 180
(pk 6 12 0x85d72942ab34ce3b3928b094d42e7bb5d22a3de7ad7f4f6ab7cc6eba1552581beaab96bd3)
(br 213
(pk 6 13 0x2fe5ffaa4d657a9da6687365a6e521e7b4cdd3db4a6a14dbf97f0d71f56b83f3606e56369251d4d0cfb5d4b43f86bd9339)
(pk 7 18 0x1eaf998f5d7079fe2c4cc7dec7ba9cb66eb9e92d8d0f319b4667254c6a761fa60fe7b33396342cd8fccd8fbce7c2f7c988103438c1e63435ec396d28bf352d4aeb92d4a524d3b434d99e10b938b664f36d7f44de0f75d4b8b025c2e73e1078fe1a5b33cd93396cea81b8d6b4d126a3fdf07f9b4d0edae14b7b)))
(br 141
(pk 6 13 0x25d443f1ea4a8e71f6ad5455befbc784cd55f7daa37c91fe987b116bca1ddf7d915475aa9ed26552c62c132d815ae679f7bd3dc6b811cb4d2afe88af4c05e249ee06ed)
(br 96
(pk 5 11 0x22e6d4a6a52bfcd57f123a03122a6a83aa8c83c83a5c0d54160d5fc324942bf44df)
(br 186
(pk 5 12 0x1aa672ea4a27a66da921ef9b4311614cf454566aa53a3d8a9ee3d97556b19)
(pk 7 16 0x1aef83c0dc59ecab0788dd76b13cd90d2e2be8b636b455f55ce7f8c954252d07a2bfd7f0cf8a5f55ceaf248107a2b51da5048acd4f79b52a883d298078d52afcda96040d5224078d52524cb79b52aae2c0d3a9baaa53516b7b8565fced294505b3a8df22d2816b6a6f62dec2135168bb310db40acee64dfca7b9bef3dc8b39a101db4f43bc5b5eff33)))))))))))
(br 180
(br 97
(br 183
(pk 7 14 0x15123766e848736e86e910d28386f386ee6c212a0628253de06f667bbeb1c40968dc1f34f78e8033f6adc9dd8dd8dbea7e66dd019bd4e7d75826bdc45929c1badce8616a71341cea2b5)
(br 174
(pk 5 10 0x69b98b5d074d0ee12a09eec0ce835cb30ef3b596b83d9c6e83b5)
(br 178
(pk 6 13 0x5299cf783c74cad7343a2d98c5afa94a7a11b2b2dd9ad32425a639a51d13fa42d60969bd1d13fa540f63038fae7420f3f)
(br 182
(pk 6 12 0x1cbae849c849f3b5b4c45c995da7b3042e7accb5f668fc3b3ea14fcc03f7f75cb5f56b3bdf55c4da94b59da57269ee1195c7ae4b706f1a969c9ca9c7fbb)
(pk 7 17 0x1a6cf5e390b446fad2a7633362cd6e9bf4494e2f76260b5c9a95ce909b59509fd75c9c26a50ecb76ee1b973708dd92a2d1ce43d2d15e31aa668edd92a5e28ba71516dd04c943faa6c90e12a6f5ae62d3793fd3586046ed38e7612c70d96fbb6ba44dc64efa9c9d7304ab898aa94437bc5a98e1878cdc23b07)))))
(br 183
(pk 7 16 0x1bb0f68deed0bec913829d1bb1b0c935ac286cfb77649526d22b9e885342d50aa9ce429526f2d3d5240c5196bce03949ea38764dd864201f45ecccd84a7a3b524dd721bd31a65429b5836552a23c06f6bddbb44ff500a3f3b494e9640a5a0e873a189d2d073a40b5c57db5)
(br 174
(pk 6 15 0x20e0a1dad77da681894c0cdd1b507ce9bc2a8a9a45cefb8675c9d073a13a68fc073741c96316bc21b4b62c46270f)
(br 188
(pk 7 12 0x4e8aeb8993e728ab5d26afa94a6672fb18c9a95f72df508f054e94ce89f75d39e89a38654f95d389becab4c926beafb8652a38afbb1f9bb45c60391da673492c7a4efae31bb734f15299d4319)
(br 104
(pk 7 17 0xe4ae06e62669a3b5fd2d762d8ce7364d735289451393c4675c3886df5fe724e2746d033eaf738fa734c313927d096eabc99ee331a74b12fabae75c4da9d373389bd5d4a490c52268f9d0c169a3d05dcf26a949c6674326926ea6c13244ffa1ee774337d6ed6e27c58137707)
(pk 7 16 0x3b8d1507672b9e9cbec9dd71c93877b31e29d349a6e83b501bb773ff68eaea54d45527d4fac4dd0d897de9c7ae5360429476266b0bae33b9ef7d39538986e84dd757bef161a96bae1b4f0cc76b95af9b6b0fc8bbec9bea4e6e133d4d8395))))))
(br 200
(br 115
(br 186
(pk 6 11 0x3bbf0a6d6a4d7bb25c05c554c5c6452bf8fff1194e3186c5cf48ba7260a8aefc340e3dd3)
(br 198
(pk 5 12 0x14a9a056326b172e274d7bcc61e4cc59e81d19b5a109c499b8f7b5c5)
(br 192
(pk 6 13 0x212763d8d0778cbb76a509182b51aacc9a9514f6dfa0f7cc5a392ece0b26351a8a83c5cc61a8aa57da6f0f25d4a07)
(br 189
(pk 6 9 0x3de524ccb3ce4cd4aaf190aa5a1dd80f0f34af05637d97ec6a5974de9c2ce6a332161caebedda334f17)
(pk 7 13 0xdd4edb286fc1907b58aabcaf8b9ed299d3342434a0637c58360e033de84bf3d0951742b375c571b85fbf75cf6ef4ec0143331496df4333d015abde2764d529703d9a54e0dd5e323567be841e8ba5cb5cf41a9752b1ddd086f4eca56ee2f1c3578bde84466562e0f4ba725c7a8b9b0788f5e0f4bbde0d57a5c0f33261301cae83a283b2706964f)))))
(br 160
(pk 7 16 0xc6af2fc5c350ab75212a2b38f66ed999c6efb2fbee94e4afbb13d3a0e2fea4f4323ddda13ed174cdd909557fa376b74669df45169fed095e6626f636ed7d0cce56e9cf508dd369b)
(br 120
(br 202
(pk 6 13 0x13bb119c2190d63fa2bc9bae57a4c7a6068cb18ac4b4e5c0dbeeb83d5e574bc78279b2b876e4faa7cd42509eedcdd27a53ae574b3504e686a175d2cafb333eec4bcd0f37)
(br 188
(pk 6 12 0x1b53718f4355defeecb34e09a96915434bad74670ccdd86cb3a2c1d8c748774ec36973da6c39a49c0a0cefd3bb37)
(br 177
(pk 5 9 0x394facf9de919f52cc9c3bbe2d3bc3d4ef7894d4d3e6e8cf28bdfbb)
(br 166
(pk 6 12 0xcee1db16721edbf3aeece5b326fa9e80a6cf4ec9bde5b49c34f65c4edd8d7da7a72fa9abf19)
(pk 7 14 0x3e8369c8e58f536c3abc1b27ce6ffe93cb908bf875397370a927fa8cc9a4ea4e6fc9a72c3a5d449c194afcc38fca9a1bf49c85459f9bdddf1bb4bb1e34537cb34ba7390533dfa323d09afc274ec26f6f9d72fe1d95db3390b499c95c1a9bf580a9da1273d971d4aff69e9495ce4183bbf1937)))))
(br 105
(br 188
(pk 5 10 0xd2892150ac6630d9a06c15f69cf69a4da501e6631a74d08cf4369b)
(pk 7 16 0x4d138d9680db7fa53a0e1a289341d87279a144f7836bd9c9de9d8b67731cd135ec5fbd8042517ef6ef5ba0e72b16a5678a53d8042562cef41fee6ef813cef3d1b091ee91bbc6fa709b77c55f69d143603ccc0926f7a94368a03d363c6f86beda603fd190f6276571b7da957c5f3b40726684d8d341b4e44f7d4acf698be9d0b18684e9a9fb17))
(pk 7 16 0x33b9e9ec2513f374a59836825517bd083663c386a5e69457e0390ba697ee6fa5c0d5fa74d3bcf5ef0ef2b8460a375f94af7a74501c66661de9d35445652bda6c0d3dbe4de83cb950661af780ecf09bca5a3cdd4f17)))))
(br 160
(br 186
(pk 6 14 0x1eb97da6f2761cc3a6fe712b8fe39a6f0a66abf9ea890ce7760aa5e0eaaa5d37683d83aaa95ca91fc9ebc17f853587cd95d378fe4e56524f14aa1f63b07571b9ea29daa5724e4f)
(br 158
(pk 4 8 0x3db3627adc254b52d5)
(br 198
(pk 4 9 0x26aaa5d8d4a72fb30eaa3fd14b)
(pk 7 18 0x1668b9c859efecda5a5ce4ddd71c876adefd198ddee9d0719e895df67297543953a58ddf562f1e22b656e577b88ad33afb1feaa5b17bb3d03aa2d56d7bf07a2a0e4572fb1d7a29c28b298b7eaf9a4e3fa0fb34a62df697524efa89df5d993c2745a252a5d2d9146e9da94a2aa9f54e72517d49fb3115b29ce4aad1ec5eedec45bf4ba93d397d92e9bd874f33))))
(br 190
(br 115
(pk 7 15 0x31a5d150a2e1a4c844f4e0793aa846c384cb6fc67a145d349f18ff42c61a4e4c866bae6f1c1dbd22bc507556342c380a2a87ddc0f4df4ecc7e24caec3a14e166aa009d63c16c3a94cd0c725efc190a2e16dfb18460627a2a741d9b5516737e8aa0f432e598d4773b1987428b83cf5f5389a581383b1955176fe84570eb5c1f37163d41d9bd9a5)
(br 105
(br 91
(pk 6 16 0x7bef80deaa17e9d4a9a5fbdf7d55f7ed2feb684f44fa9a9faab33182986d4ab697f4ed5b24b0aaaaf95e29c12a0eab34724c5c4e9a3f634352355b490f)
(br 137
(pk 0 0 0x0)
(br 177
(pk 5 12 0x3d9b45d874ece26bd89c28664d678c383de29d0742d4278d8b)
(br 97
(br 162
(pk 7 14 0x2b74550601cea5f43d7b4d5ed6e7309794b729da8b07bdaf2b2838a469f7d5e563a493ec5c7b2915bafe566c66dee8bbddf827454819ece43c2d537f873a420f08c2610eae154addbf1fc7b0958e6f61c6b0a2eef212a951d10bd83d6e3f8a6be266c4c7b0f6337)
(pk 7 13 0xdcf4ea903423d4363528517fa7d14bda0e3d8b95e11ecb38abf556fe0ef59c7149dfed25f71b90b342aa2ab0e7def65b9c5a51266aaa547a0686fa7406ce5a83aa920f03f1cd))
(pk 7 15 0x1fd953a0e3d126c4765bf5a5fd393718ea5ffec2691fc64133a7677df84ac3a708d3507aa098fe7a9d3e279197432c58ef5f8467569fd8b8034e48ba19122bf6a43c7dbf41c4f1fc9b7173d053273d7d829c8c873b31f60cf58b08c9ebf0f57)))))
(br 120
(br 95
(pk 7 19 0xfa369d347d62c6df50ed371a15b8699c344e74dc3ab7061d5b86d50ab186b98f1f9ea1af2e1dadc925c31667374329f424df50ef7f0ae42b34cc98493e59a7bf033ae5fcdc670d598fecdd525c4a1c798c7f214e9bf6f84f7c3b2acfb9bb4a0de5cbaaab70d17fbea5d3)
(br 174
(pk 5 9 0x9c9846b5d3e06d1120ef66977e2dd6bb19d0f12e756bcd168ff87)
(pk 7 13 0xfe9a9c58cd3630d87a12d70d6fe13fb7e37f677be570d8dfc36f79339316faa69ce3d984f2e8b9ef13879c89427602bf1d4d6cc721ca4e7d2712b017a3e93b013abbcb899bea6b011914db01390f06137c5c1e4d2e394bb65de4eeb89d351715249ac6571326717d99b83d77e6c9c466ddf872fbaf171387b9ba297a4e4dc389a2e521e25a5)))
(br 136
(pk 4 9 0x17c562a9587631eb1c29755)
(br 174
(pk 5 14 0x52bae8acd99e99d1393f2a534b09b458b0d7ba5a2f071d79a57272941e1c278467f)
(br 202
(pk 5 12 0x10925f8fea50f78fbccf347846c395a2fa9ecbf0a7)
(pk 7 17 0xc04ab660341dce2865c0673cb52e325178c7a9bcb32d42e5dc3509edf1c84e5c322510bf293339cd89fb30f685d341a16a2941c56bae3fa17bf4538a02069d345011fcde1fc0c653e2a73b35639a4438025fcb548dcd40c7f5fccc73b3cd921fd0d36139ca8a186b9cac5df10cd394b9767826c5b1b0141c514f7e08db7e8df9de73b31453e1def)))))))
(br 166
(pk 6 11 0x2a93899c80d5d441b517d4ae4b87f389359b7d41e72aab72b3eac59caa857276e15c9e9924b83d2ce59bd922ecd83d6ed337)
(br 182
(pk 6 13 0xd529bc26578b83c9af601cd2be726c245d54fe5f0ec36394fe84577be4a04e5d9d4cd213f07a6f1bb1b5f5ba93f955bb2b83d3921313327bfcd9deabd700d095476f65a4f)
(br 188
(pk 4 10 0x3dc037b6fe5773ddbea9f4eb7)
(br 194
(pk 4 7 0x8b8f745c8bb3b95d553dfa33)
(pk 7 14 0x1b269a1fd340d9fc749836fe5c269abf0e64d340feb1eddb2adf364de1eec5df92e1a095de4c9fe84d0c663ee6c1a3b2e6ecf72cd3b3d4ddf0b5cd7d8b5b95cfe08d9b6ec4e11df33d19a5dfc5c33c4f3bd4ed4593270f6918f636e64dd7cd95ca764e7f26d89821d8f66ccde996e4b929b3333d2efc7b75cef3ae9cae23aa0ef434fa5c23cdbdb1666c76750d72bb9))))))))))))))))))
(vacT 187))
(vacT 117)))))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, true), (187, false), (77, false), (79, true)] (rootF 4) :=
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
(vacF 77)
(brp 79
(up (br 87
(br 90
(br 91
(pk 5 12 0x5622eedb80b1effcee69c43cee63f9a236e726bee1b2baa72d3)
(br 70
(pk 5 12 0x1f87efbd3057d5340586a93bc544e673b5bd8fd31a0b)
(pk 7 14 0x136ac167267788641e2bbf2133c37621ca27bea1976f3b9a71ca9a427286d3963ade2e61969beea81bcefa8cedf5d32d394d2b9088cd17ae1b7d5561de74ef4faed8fd54140aaa5dce7281b26b6d556f5f92f9cd698d06c1672865cdfec7a12691b50c3b0586e378369ab6fc058659cbf58c24c9eac7)))
(br 82
(pk 6 13 0x148363639499d1548ca145c1f347e0bbbeb1d352ddf0d9da4f85ce9c1b0fd0fdc5f3d7f9da260a1bce9ec40ecf54cd7d9ca128bed2d3eb)
(br 74
(pk 6 11 0x6e28e511b6363c85c9ce58db9df67dd550c733f1eaaf6f3917521c63adc64a983895387551723b98c9caba0996d57013de96c96df52e2b142e7570163d3df)
(br 78
(pk 7 19 0x5f97f0db670d9e4cf42eeba13b42c57f877d3739bb6a9e5f50d550cf9d78ff73fcba6525fd81434b7cdb06de50e25fc36c39da46d54c2754150df39d8712f2df3b5ea17ce30e6ea545beced55d6a2f10f47676a5afb95387df6f4d1d493b9)
(br 70
(pk 7 19 0x2392da397f4e588d45c3f4d05d6d1e9dbacea1fcf91b52e17ce5f7de184315afebce147dd1cfbad42ecc838afe8da04d9eaa2569fcf548e8ba945793dd31c040b9d6f82a7de5cd0bb4c5fda6f17342f491df7864c43551fa2e982bcb9)
(br 141
(pk 4 8 0x258c9756e2b9fd3358654af9ca7682c3)
(br 171
(pk 7 14 0x12d8df6321eefbd5db30d9fe06b7836f415db2a86415e4bef66bee8e0d86a173ab4e7f38b78d4f91d6f6cc1ebf35f7863ce734e3bee2a6e68b9d48b7e74ef3b325b661bd958e64e5)
(br 100
(pk 4 9 0x29e773eb78710a60a1fbd3cc5)
(br 80
(pk 5 9 0xf538f75a2ef276e7c85452d15db396aa388f9dce9)
(br 75
(pk 5 10 0x42ebf9cbf5bdf55f2dc6619e9fe472fe76afb7176d0be778a7)
(pk 7 14 0x7e320b349cb14342e8b9149c17589de4ba339c0b8c4da368dce856e2de5b7efacd29fbc723a152064bb9c1538ced6841f0ca5ca8bcded87317e36c735f6e6c37d89a864376deadb9dfe7ef1e7623d2fb7d4f5420f2af563f9e6fcba00a1ce9c13dfa13d41c373cd9f1ca2701a5a68d3b6ed0526a17de7f3d5)))))))))))
(br 83
(br 91
(pk 7 17 0x7a85df60a3f01b32779e93e3f2bce0c6c7afade2f06c52da96d5b9aab8447efa7a3d27cd218fc0fedb01f5c7aff2b9b4b2221cfdd738ae39e649954c56ebdb6d7ee1259727f828b2ffb139433fcd5373829bfdf6a4bf9d50ba1fdf59621285c243bb6cf415e21cbb53db46f7d4e39a0cbcd9b43658c34b3a868331163c3709a9f9c95)
(br 93
(pk 7 14 0x3ae0edd79b3e1a05894db7adc90e11bbb59642c913bede1cedb2c915b4b6dde27cd14d2c4b22eb930991c535ba5a7014d665d7705a18b7a74da49738fb91559375d739a72ad6f452c6268489356db1eb11fe708ac75df)
(br 97
(pk 7 14 0x156e4b389a734aa91bdca16e3a7c67131d3e7e0921864ce0d489294949c7c78435b93390d25c357f29263967e81d9272a7c1d96b19e98cf536e3ce52e8ff39ca715d0457553961c89ab3a2bec3db1394f560ae5d0c92a9671cb950eb)
(br 89
(br 160
(pk 4 7 0x5dde20a52567a2a7fa158c3)
(pk 7 16 0xcddfeefa96c3ec55f414653a5b05e3c975921434b9f90b1a94303b270613c6aa1b7798f1524aa5fe861d8d8e065e4f58debb8905832c78fcbbbc56f0ca9fb964a50e682bef990d1bc842a682cfde193f0d2a447dce491f864340b3c71e270c82dfe598de0abba1f37a0fc370bc4b2193ec330c874d58e53497e423f709d8ec376d))
(br 101
(pk 7 14 0xd659052e684aac99098da9c07c713850d11c7f13696c4cf8368da4c9ca5eee4c394d05961bd6ce2ec4f5a412767264b4fb43672d26169fbec8f397511cd5fee49cef0d824286c877725dc930754787f49d9ddb0dcf958eb9123b943b268fd1d774fbaf6d8e6dff7)
(br 162
(br 160
(pk 4 7 0x2a72aee3958b52915f12c44f0ab7)
(br 141
(pk 0 0 0x0)
(br 180
(pk 6 15 0x1d76cc76fb13d2cf504b247a4750d9a8ace54109033f3eef48377ce209cafb9d429e86dfea51dcc7e161ca7b9cfb3fc78ea1b4146f4d0eaae961b419f028dcef7ef4dbb9e95)
(pk 7 15 0x22eeba7ca3cae824a1ce8e0f7ee1328f594120cfe70db9484a9a5c74b65b4f47b0e724a67fb1258be892b25b63d9c3b7f899f5b9f9f68ece252e0d3f394ce960cb98fc46735bdec125d526b987f1babbc52a208dfe86a26ca4f7c8a8651b4b68ae3d7705f1075c6e6d4b5dd537781bd4c991b4da458aff71b2577dd77b7a5933cec8ecebb828150d8a5c15bb5))))
(br 174
(br 119
(pk 3 4 0x4d2cb547)
(br 163
(pk 5 9 0x4b10cac5a1dbc95723a875ed846f2147563ca3f3b7de5bf7)
(br 169
(pk 6 13 0x26cb9501d877d89b2efb01e185972b69b93e6a42456db5c4d2c931a0a1f836ac44679050d08d564f)
(pk 7 20 0x16d8996d8abed2c244cecc4ed368d658e5f5e24c9f50f3b05a586947db72e030d132e7b313b23786db613970c0aa2bec4fdcefb6c4dced2c2910b7e7350d0578f3b12b21bb660a33cf82b9db6cc8ec6773c5abbb99cb1df6366741c1181966db16f0d89e79a87ae06cb2eb93392787e8e72832548debb9642c1547221dc30fb950c81855dc7e9f2ce775))))
(br 180
(pk 7 16 0x4723bfcb2fb5249c91c7f8f0d54fdd1d09c858e69a3f841d8ffece4474d4ff30d8c9511dadce1229d504f71bece619775781e88b5ac876e54335fba6e30a8554e64a4161b6b2b849a855f871eadaf2bb80abca32d62b36293e25e47eb6fde7)
(br 160
(pk 6 13 0x1479493c5ddff9c6b1c352ccbcf99c14afdce508e7ec357fcd47413aa59ca84e5f67dc2c3)
(br 90
(br 74
(pk 5 10 0x83853e8159e21224bd3a90a37bea99a728e3ecd731a12e66b77)
(pk 7 18 0x3983667394684dde384cd26bda5a7afb9fbae723ede2e76d4073d00e4807fa1e3f5fe03f90cb39f81ecca128f2d133d019e71bcfe684c9baff8e4d02c2ea961b37da5cb9219724425087f34e5f707136a15dec47e0d0ccd398a19c49f5089b1466bb938e399a1339099cbee379fc1))
(br 96
(pk 7 12 0x358de25ed2d3d61c08b9dbcebf708a0e8334f7e9054edfe78a2dd1e83ddb9988082e69251a0339fb19feeeba086d1bab739358a0d84bdb675352257fb9539af683a912bfdd34ace61)
(br 80
(pk 5 15 0x3d076ffb1795dd3e4a19d7ee9b9dcc3ecf9eacf88e51dcdf61b4b8b78573fbb5)
(pk 7 17 0x1ddb5795e5353e4e747016e76250bca7e5dfea44d7dc072d221d83b4d7a9f41cee55dce4679712e606a106dcec9baf3309fa968334e5f62b91bdd7b6c251c251edbe77f76a671cc321377fb99d1c9f3b0e6c960814e59612c65fe72c77504add3f1dcfec316dfdd052cb42369efd9a87cce7c454cb4998e0b65e391c92cb53959c378f)))))))))))))
(br 171
(br 93
(br 143
(pk 4 10 0x4cdfbc3f05df24affce2a868efb)
(br 97
(pk 6 10 0x33675edd725b1126dd7754da66e8939e466971f8a3fedbc159fb928265b1f965ee5e51f80dea598b76691)
(pk 7 14 0x1aa3a59351c548cfae0db7d854add77b9647bb3a6bd354b221e91277254db0a62791fae97c04756642b3d221e5373b4deb16593566fae66ef319e6a3bec75e601cf49644eb87186fb2b5625b9e33b5bb329ba75266cd9355449abc4ea14fee7ab227cea1af7043ac94f5cb6f)))
(br 89
(br 180
(pk 6 11 0x4d237c7091bb52a9a603b986cebc2ab620c9f9f719950f57e976c7b15f47daf85a331f864ac3)
(br 156
(pk 5 9 0x4b64c71ee8ee61ad4ea8627794b65f51470b2a128a0b10614b0c950ac33f)
(br 95
(pk 5 10 0xb4ae44b2be84977dbe86fee054e8e01beb4e38d)
(br 80
(pk 5 10 0xb49797fc72c9e9f5557f4c477d977da1b4c2ed55f0b453f2395)
(br 90
(pk 6 10 0x1457c195bd020afba1f32151734b0fd086d7c49bc710a8945085c7051a1f78b5f746ffa415277cb51097de13e99eb7864691)
(br 94
(pk 5 9 0x45cf4c5fe3b808115f3f0605b4dc94b55ff544691c161abf77)
(br 75
(pk 5 12 0x12dbfcb2035773963d5f2e331df62eeaf13e5f4c52bf1c9c93d)
(pk 7 15 0x12d8432eaa7e96eee1a0a16925d7dc32aae644d3032bec60d0ddc69fd63ce4a86ee25a163c7e9c5e57c8838b4ebe5c6cd7cdc4498e1ee3d2d8fa34220b524a8bfe3828252e1afb1df7d381091ff5369f32d2fbae42e6a377412a64638b2eb624baf8fc34be1cb1e0cfa9282e5cbe4b9125d7c192a31c0d3d2fe9c436fa63de25fcb32efbe76f))))))))
(br 101
(br 80
(pk 6 14 0x968273133efb1cdbd39255aeb755b4c447de1b4c9d1c36e6f2432ff422ceb769b99ce0c5)
(br 100
(pk 6 11 0x3df1e35490d2eff8da5a4de8cd16acc7bee8b548eff7db1e97550f08da4cc74e2affa452d6724a0f3f)
(br 143
(pk 4 7 0x19d1c5db1e06c755b9e2763623ba91)
(br 110
(pk 5 10 0x47925439f050d13a2bec341555e44a975f)
(pk 7 16 0x1c5fe3e89eae9925d64ae67b95c881b4bb9c6d1135af01e96861c483cc165dcedf6495d46cdce383efc05970ea9f8f7c9f5b93224928281516191c165c3e04fa961b7fb987e860a2555481a8d864ea44c7be990369f08d31c15cc3ede029207932061bf3a4a44adc0f87f516ac4363c4df0d84fc739576a477da1f303675c3e3b9dff01)))))
(br 99
(br 120
(pk 6 11 0x25d8d3e49468ad0892f8916a9019a8d4f897fdbc895b74ff351a0ae5b9f153797b89fa15673f825f4fb4c2b4bb4e09aa5b9dc3)
(pk 7 15 0x27cbea3c3f66e6bef9cd43d2cdbce4b7b66721fcd2a1edbc7a4b9259991bcfd3f373837159a9f0f7ced339b7ba96f5f4de023d5bc5bd4bcfdf387ebe0ba60b6ee79f2b0e7bef2eff6982ac9521c9ba69964f77df9db5227d9cf354d259ea6846510d3579b111ce13273c8e9c13c9a87d4876cce7fdcd736447a1fcd83561b))
(br 97
(br 156
(pk 7 17 0x4925ce0cb770d3d79494ba0af14fcb64775c5a0b6a06c44073ae7354953f3306d1768f5602e9365e5118e24a5c5aa19597eeb82c013a9397ebb471d4008aceb9d7e131e66540d059d48a09391bd9eeb99946ea37afd8bd981ba9afc4e495d50c71b38438aad6f2a54c0bac94ea4e2bf593f)
(br 180
(pk 5 10 0x8554a8fd0c3207115897d5fd25dca82691fbea7e1aac7)
(br 120
(br 100
(pk 4 8 0x13e2a24259bfa2ba0804e76ea9735)
(pk 7 13 0x6cdef2d81f8f1fb80825588326a34bf5292819d7363eb1e4946893380456365bb6611b32c5bcb80ab835e51b41ab89d45618edc3605f46608a456ceb70c89119cf1e60545f6095c883573c83330c93234513ca821b6e40a899e4cdae41264dc7ba946697092b9f9115d9c4adc2348456e562958be8c8ad9c9986517d0e2b775ccdbca4fa6a32b7439f))
(pk 7 15 0x2fdd7095621b3d26d33d5414f4a2cc0457062508b6b6f1b366562a5e6be284b1ea3c2bdbd6215d9bae2d7a263315d62b78ebb9f02d9bbc7a592d06454bb026a6e48741553ea8953572b7))))
(br 156
(pk 7 21 0x19ce0db4b6fb89036e6839d1c488cb8a39d2c1b26fcbf08fdd2d858228f2e92b5521cf3a3b57920b9bccb82c476a75eaefca8d4b2e60afdcbb05abf10bf5d96a5b5862a675ce67136f47515b8e6b5c4f590e2f21157aaa7d7e7533cba16b9ebf6aff0e2a2f39c68bbe78a1fbd65ff9d1cba164950c1a971eaef0a5a8953f)
(br 173
(pk 6 14 0x34c7799c846ead6f2bb5730ba7e9716236b79cef66574b6a5bf9a7037677369cba189d745462d9df508d95dcded1ab76b1c734b8efbf939)
(br 95
(br 185
(pk 7 13 0x11d9b2d3973b4b238b1fb9c9534d9d1ce7b60364fdd1d5e62cfe92cf85a1bfbaa853161b31beee6eeb715c5a3233bd31cfaf1a5783ccedf52c2ce773264dc5ace59165ce7c68194b9ea0682979eee3ee2aa302065da080f9855ba7)
(pk 7 17 0xab2cfda11531fd067ded15c68f726da1c124ba621d4cae979d6e2638af570dbec1458abcefa995d2f38ef4b24395d2f3adc4c74ee761ba6dfbb3609e05de595591c8f2dbe9578f33beaaf33b35a1516b3635456e241b13e369c14ae96fbe70dd6e5da186e56ac71))
(pk 7 16 0x379118d141492e8fd2e0e7b67537ddbf4d64797a861be627c1438acab82df3e7e1ab254cae064baf588ae7e339fece414b37579f25c6acf34e25d6ea59fcc707eff3fc153adde21ab2ea1fb4c4569f6aa3f2eb9)))))))))
(br 174
(br 89
(br 90
(pk 7 15 0xbe43a66a24275758adeef0ebb9f6e847f7273bc9727571d5f677c1c2868164eeb9de1b341bdb6b78b7fddcd7de47f34b4e5f52c82b784befdcb7ecb6dcc154da6baebe829708691)
(pk 7 17 0x1da7ea20a259af30dde3ac27e6d75e0b2e1da0a9c4493ae378e3b628ab25452e8ef10b15c683b65a57735fe026bac4fd01db5bbabdae282d1c2282a26abb8d862ee6afa7e0a05a880e1b0546ebb648d5c07ec8f0d6d6b0fddb769581fc8ade168a820a25fb60a8a5a2b82c7dbafdbb6c4ade5a7e8ff70dd3))
(br 91
(br 163
(pk 5 10 0x12e2fe6b0c6a162b122a70104f3bf3d79cb5a713b856e9563891ff70d)
(br 175
(pk 6 16 0x2534fb1cfd452a66a5661f3868b6c4baff7413948742e566d11b51534ca83086bece4c78fc405fbc2cfa725545d42439d45b721acf7cbefab6c63b6d6f72ef1acb)
(br 160
(pk 6 11 0x1a9ccf97f4ded815fdcbbed9a66eb5f39452c676bdb25a105cfbfdc792e2d8265aa36adde238a8a14b862dbfba0afc275af99ce7290d121352b6995)
(br 100
(pk 6 13 0x17d0412977d0d52e11c4da376de2b3696dbae2aea11e97067e7136d8776f3af562a3886ace42fb8bf6c54dfeeaf)
(pk 7 17 0x19d3aad6da0807dfa43b539dbcc78fcbb46c4031237023ccf27b17355e302d149c4b1b423cbb1213d1611dbcbb444da75b793947ac49df339c0df3ac55626db17f9d3bb5fb87eb7350b5d568de7e9fce7df3fb93e4eaf9a865654d6d91b534bf3ab325145136ffb90a595e73ee9ae02ce26d1f84685dccebf77012b41ab18f13f74b41729539)))))
(br 93
(pk 7 15 0x38be969df3e15673edb17f73352cb3bec9edff728f370d5b8675b4321df6cedd2a6e1b9de84590d51ebbee9ec47501bd7df49779455116afc332db03797f39ba9f832eb83f97f9745b6c48e7b36729d6de09564a037a8a2b0ef39c065d70b75861db4faef6d899701c9baeb9d51995fba591)
(br 119
(pk 5 11 0xb162c458fbef208d890db6c5b508823f687b68a1217a65708a6eb0d)
(br 101
(pk 7 15 0x2415ad9d3e23b50e2fb6711e5dca69f784424534153e5605018fe18d40e5d9cd697729a846a57dbc384cc30ecedcba108a5f4c48b6c8afcb686cea1c6dff725d5ed737e826181444e4ebfde6f19c728547852dbf46626913f8a111a414224e64fe76b0a4b3ee5725ad9cb509b99d2df67b8ebd5abcfd6f39778b46a7)
(br 99
(br 154
(pk 4 5 0x63415f8b505db4ed3)
(br 182
(pk 5 10 0x339683b2d0cb3a59534c48a867e82add69f6c549fced70e4355b4fc4823fa7)
(br 196
(pk 5 9 0xe41b21db62bfb92cb286cf3e02d47ed0b3a691471cc1)
(pk 7 14 0x6cd6de0ecea1b6bb6c2b0a8767578d3b2f86c961ba76779dbae1bd478e56d939df620ecb2d30d88efc4e1199da611a8f822c86c073a8fb9cc5de547807b14b4201cea15675bd0efe8b0b39d1cea1b0b39d2c4a74d118b5df3e30e8b6f25c472b86f175219f16f4711adb4ffd099431bcb13aa339f2a16b59652f6dafa08ac25c47ac6dbe76bf0cd6597515727dce5f6691))))
(br 156
(br 94
(pk 5 10 0x1d707638ade96820167e72392a8a13f4896df39da0a5f3)
(pk 7 15 0x2d0d0b613969de2297bb92120be212f1be3504435ae7395d044e4b5f6fbb6f12b08b5abc49f7cec3cf85b68b7599ce9727370d00f3a2be91097d15aacafc3cf9f82e910896df0ecfcce5b65a06eb9115b508c70b16fedd08cfba8f39a8866ee099739274b7d433e1a01f6f2d416abe440a1afa72257715af858828407730d75c89f95))
(br 162
(pk 7 18 0x968e0634484ee57779c815084bae8435cd2eefb117e5777f0115fee8ed43bec4b41aae28f8e2b98f0b56fbbe677b51c38a10377eb7a5a095dc05f77db55f2f8909ce573e4b5bc4af82f8945afb1ef1d61dbad50853b657778d6f9747e2c5794aec7bef9e88f789e9634a859ce251c388ab5a11f74ee73c5751e28f2de02b11fda8d4b4b25dbe1fb589f137)
(br 141
(pk 6 12 0x3c4d50c4fd0fb6b0d2e8ef22d2cade8657870fcef2163daa38581487a6d714699fc77c503b45417ddabcb4fed2eb79695)
(br 84
(pk 6 19 0xba26d0965ab4ce7bc4c3f5c22d68e3573b790df6d0cac48b45615871426b17ce0acbb4225cec38a43a396cb95dcde5a61906449d739e5a77e0aedb1195)
(pk 7 13 0x59ac5b4bb512eb1b6c03da8e275edd08ca8119543f130e8a0af1122a46f452cf3b7d08decdcdb6d80a273acbedbc0aea440c8287e8382e1c45a8b4b6c9dd0702866efdba1188957d1771120f877d6b0c15bb82f89b86e0b7d451cc2b9daeed9bc86e3675015a8e256d7)))))))))))
(br 180
(br 91
(br 90
(pk 7 14 0x350f33ab9ea0e357d913edf53d7d2c59953095948fbbee6d170b1fcd0fb9ebdf38ad4963d72376170ac3624a43efc63f3b98fc4c13e8fd5d38ff4b5f2b722b84483ed72bfd3)
(pk 7 15 0x2a69d8c95218fcee024f95afe13e710185c725ceff4b7d5ca63d6d880a2a9d331fe2840ae759ad482fecac3e3c563fce722fd6f7b8fce59a7d5344633bc4e780ab85fc91fbea93922d3be63731f58dabea8a875c3))
(br 93
(pk 7 18 0x22a56b9ea6e703dfb93f3cfe44043193a6a2ace75dc65e2065f79cfd1c73c3711266db1df6f3d3c95a1d30ec0e2faa6eb430c5bc9ba037a72c88bfcf50c927cea03b9a2a0e26f30a6968e8488e6039efde184573b6c89d5d75fa0fa6545929457bb80ade2c7aefab809ea769df)
(br 119
(pk 6 18 0xa45362e769c9beed82d8f4f9cbfc0577f62e02fa95c7bb80a1639a49cb52cbcb5832078fce5ae6c30b349aa179d3)
(br 162
(br 90
(pk 6 12 0x356789e72ab6e865e42509ccd26d26eb3b9d9ca7515c7179ed81423076beafbf412b84865efbb9e8e76f393cab8ea7b04e5097dfb3c54a37df9f)
(br 97
(pk 6 16 0xb1ce12a5631dc057e1878dbac7e7f27d4b8fd8873bc4572977ac4923f93709aca06570acb8e7059ca49cbc5ad8f790a126d949476b9f243bd)
(br 161
(pk 4 7 0xeb8c89ba9a3f394388b6847cfce7)
(pk 7 17 0x7e8e0b8d16eb86d8ec91946d42fb03b3f13e54bc413d5ce6fa95f1a3a99f1f518cb8ddd353e3249f505db5394eb6f0cabbe34d46fa987119ce35730b42145dcbf96853e672a383b473ae5fd99475232ff2cbc921caf2e78fd6217f9f8da20e3cc96e7370fce52cbc448299ce552f10b21296b320b9c4cf8fbac66f664dc642bbe9dfcc15f61e23))))
(br 178
(pk 7 14 0x3ae2232037b515bc9e3a65f8ac1672afb3bfc197d4e505920778cd79da9c84a187346aeda186403be923df267b590bebeb34229a6ad6e4fb05825e51e871fbe72a4d0f5373f9078a8ef7dcfb8306d193f)
(br 166
(pk 7 16 0x26eada3294de5a649ea7c6a2739ca684a9b76cf411edbf739373ee72d3779e8c803adbf73969afcf91da669b96bb1a44724e4fb120db54dd3f294783273a7f4734de729a3fee7239be13620c94a6879ace5627b7c370ce9fd8639b4fee721ccd69df0b)
(br 110
(pk 5 10 0x9f1ff91f5571fa0e7a3d225416190a8197d7f0cd)
(br 94
(pk 7 13 0x357306acc8f94887141cf7ef621aafe2a1f48e6c2b4cdbe2b8edb4e7c9f76da7f457ed1c0adb6b7cf88085353f74dd63d4d664039b9cdac5449ac6ff54fdabc3c4d7a01da6726eaf19)
(br 74
(pk 5 11 0x2b536859e8e2485ca69cc7f771a96a6df39b4d1d7719)
(pk 7 18 0x9d31ffda6a3a379e8f3cc029fdf9b809babc645672247d1bcfb589d306d34e5ca1ac33ce6be893969f88bbe9a6bed8f137e934c6997f3e69ca61b58fdd33393715ebcc78909055702a973f71734c7e1ae982b931ebbbeda6729b4e1c391cafa37d284fb15ce615795df96b846427a039141c7dfec3b42e6c477ad7113d0c8d3a5f6e633210ca69f95))))))))))
(br 186
(br 100
(pk 7 16 0xa65dac256f6b0c80e8de453e136a7ede75732de227e0a638b5cb944abb422fa8fd3e2aa2f243733b7c432f43c489e81cbb59580326429d213251f3ed65624abfbc42b5f8a44bef16b769d0661c504f51ca4569f26de3193296fb915bd14bfbbc3aa14bcf891ff1e115f95d1d0a7c8e97d619860fea5ea39ac8a28836f4fbb4ab9)
(br 90
(pk 7 15 0x9a97277dc3fde20b7a575f8cf33c864a50a1afcfc71ca6a5893bd08b3d4d39435f9f827689086f742fbbfde24864993ef98320ccd4b7d9ca18fd7d46378967afb26c115a1bfd7c9730ccf8cf2fb54b517376904691)
(br 94
(pk 7 16 0x486a13eeb17d9c959caaf10df0069ae58b3de5d0917dc0ae82fbf6e5edab75f374fa917e5b2e1da89ca36393e0a6ff4b5796d44dabcf464573798fb9151355f3956e1ceda769ca7a6e6e27acca0d28a97353e844cbee83b9fdeb)
(br 154
(pk 5 7 0x83db3f29fc70bfbc9ef30589ba76cfde63cd)
(br 115
(pk 7 14 0x97fb97642e2cbccf8bfbb45fcf696cf85325ddb487e9703fb372fc462fd351d137f74145b5c57259acf92eed7792e1583c999f470f701d08199fdb19dbca08ac29d33488f158ac9eafb02256f10ccb9fbfced3c5e6176b7a52970b)
(pk 7 13 0x5706608199752444f9e888ca9c7882fa88cba1f126a7d0bedfe5fcad443f63c4f42e41209c8ccf89ac58c99ef29f15bee44fbafd04fb910836257be17f650ee6bb6ffb739249ac798f25e698e7dc0763c56fb02bbe9d14e50bedaedc7d9badcd6eda58ad7dfe4d59228f3e2689e7e5c2fe6b2fff7977d9c9176b5))))))
(br 189
(br 175
(br 137
(pk 3 4 0xcffb12e263e3)
(br 193
(pk 7 14 0xf3dc85cd17ee72670ca29233aa657f20f0c869f8cf0d1f648fd47c9f76a5463679f6a6d351cd5c98b66fee060583cd40c8b379cda33c7e7bb18a492fe038e05955135737cc68a4cd0a3fdd32127da2bea551d8c0d34533ed8c29a29154db9b1)
(pk 7 12 0x134df787e1aae5a73c21cfbecc545d7d8c5cd390a6571f73df195f669b65ccda5db30d2a0d7d818fce5393ec0f9d8e45319b7908683c42afcd83cac8abf99933dd77b88b0cbfbae7e62c56bf339a97f96f191c0cd545cdf)))
(br 195
(pk 6 17 0x5bd9906d6f2dbe6d38a5b607697be4e5ad97de3b9ade28902b4bf1dcd38ddfbea5be333d0dd9939838f2b6d6ba93df9da7d7)
(br 176
(pk 5 10 0x5bc5fb7a101fb2fb8d65c972a84a3f9cd39)
(br 178
(pk 5 12 0xfd357c1baefba534b01e0cc052f9b4c9a2fa6fd736f27bc7bd9be6d3af39)
(br 115
(pk 6 15 0xa694c87ee967a2114d2c6e1a25f7e3d8cf43299a6917fbc080ca5c7ef52c36eba7af028d51c64979b6f06076fb9f7b6c3756bb161195d6f0d4652de6befc545bc1e8ba70fefc5633)
(br 100
(pk 5 10 0xfa876cdbae252eb78420d2e5aae1da7d6eb7b9)
(br 110
(pk 7 12 0x2de7a7ec7a667d4c7c5d2e7b7ccc9e86f91e95cafcc8c95e99a5df59afb9f7522b421cf970ec2fe9dc3b1b0a3cad378686d36fdbcdf78761b5fafbf0577d4a3efdf763e045f9e9b81dbc570db66faa6d7e3)
(pk 7 16 0xc895775c16b70d3f2df358f25dc8843bd9fdc3617c36977ba77dc1b2bc2a4340d9379fa77dd49cdbc73ce5795f16b97d6befc2dbf7dcfbafc13a5fb65a29a17bbadc91552068ece5860fe86af7dd73710ddd450c16b7522b876fbadefc3633))))))))
(br 195
(br 162
(br 115
(pk 6 11 0x298c8bf411a0a6ed3d1e2194bca600297b7c09e9bac867a178a376a2e9e8584c9f9aa2afc161)
(br 161
(pk 3 4 0x1025be3382af)
(br 182
(pk 5 11 0x59bf04df9478aa2ca6004e5d702ab5e73a39adfc0a1319afd47f)
(pk 7 17 0x1acbe1d453785537e8cd14279d7b797d17bf30e443a0af82aeddfadf4592d93c3b7b7b3145f13c1926fd3f5e3b7152e855ecf0a33c415fa6f79811e6f86c4f3ef8a5179af466341a1f789b6a283036f45bf7d5f7c79c61dd71fede67a338e19e8af3055e13efdf717e83036f22bcabf1882ebdf897d6388c0eb0435e6fc745b7))))
(pk 7 15 0x25d4e992e7e442639e47e8cdea10a6e2a0ec6f39c3cb3ecdb644428afb355365d911ee72b109d4f52506e495e50b3c1f7e3b4f39d0c5211173ade22cf839f8b7920b5cb62e71bb9b3efc0dbb60e7a792db247bd6bb3c67a6685e912ad633c1124d5027fbaf6d97f09b908871947afcdd488d6ba338ff7))
(br 201
(br 100
(pk 0 0 0x0)
(br 141
(pk 2 2 0x473d)
(br 156
(pk 7 12 0x5d9ebae4341c7a3d5de7d6824bb399cffbcb332ec970f996f1cfb6ebc41d6840cac2ef386428f7d507399c644ccca86c9cac59b846b728fbf7d50638a3df51b36f61d0df81f1475dcd7f6f28f425b071cf3a395413f)
(pk 7 16 0x17f2efabae7a824107ade3814349716976341a2305bf3d1e30307990a04cef2b708efcdc0f8a00d5f2e7e2c97ff13c7fc7a8257f9ce01cba98eba07f5e0f4ba3df818ede70a036a663f47af9f5b8f2b7bf40846fa9b842e0f646e11bd238fe08c85bf3f5db2faa08b795c76aed7973a38fefcce838f2a4082cec8369b9456f0b7e8cc96e2eb))))
(br 75
(br 207
(pk 7 17 0x17e855e51eeb82df517e44a3d6fbed61ba128f7d5d75782d872bc37367bcc387b589b4d44bc94a88ade6f9175def2d8a9910dca3c1ef2eba5df83706dbf0d835d843322fa947addadef070ab5bd)
(br 141
(pk 6 11 0x97437e831cd5ac1b81913d434d97c2639ca596782c9bcba8a712ef2494898d0c7d3)
(pk 7 14 0x4219e456f28fbf05bead6b73d3c48e2027533c2f7cbad65367342cf7d5ac3b412396b5bce665e5b0d937bf416651775dacd6b7d27a1686a91b65bd071bcb9ed36290d81734b42fab3d762df05ac34571fd04ce8e85da969b81283c4c17d5d71ff1e365f5833eb72def43b55c0dbb764cea3c6cc5d9b2f29772e235bdfa7)))
(br 162
(br 141
(pk 3 4 0xa8719745)
(br 213
(pk 7 16 0x7d46cd4529a176b8a2335b9ac17dd5c6afbb36d6b47fb78ae66c10e96b7c55ba8f0af8d9d5e3fa29ea33d916d571ab9b660bea8a51e5bfef990ed7dda3c5ab6c0a5a3b5b98362ae66afb85412fb9d97cbe3b7339e6aaefbecc0a1a571f7e6edd916f39497078576a8f051f7e3db96f1babcfbc5cbcafbbdb2e23bf)
(pk 6 13 0xa302e76f33de5ac6bed99ef226fcbf5366bb796f66604dcb7893582dfa339f0304dbc1f293bd16372ded4af7e2be3664230376885e2bd)))
(br 90
(br 141
(pk 5 9 0x51471f94d3685ac12578a3cb9babdad0cd)
(br 156
(pk 7 19 0x19b07b586f7c128675735bd9cb479fb8a66eaf33e5c34730d0ca91686f896de7370b7bde6714e6cea51517679ad483f0e4786fca5cd5e586f24cf7a12d9da970cbddf733ca6f91470b16fcd83de5cdac84ed75c34f5762df2ec3a12deed3d05fde0e0456f374533cedbf06a5de914be3ddda460e19e371a97af11bb9de613f19de47e4306e8d4ba1228ed6b7c1)
(pk 7 19 0x1ba05b307a4afedf14457a975bc6e76d469b14d9fc7967789ee73edb5bcdd874502b97679b40776b3c7a7943531f59745679f96da18e3b415d4fb11bfed4a2b3d874716d9ecce122865f51f8add7434d8a644faa122d37076b)))
(br 84
(pk 7 16 0xff4c8a051d08d6bc5634d4910dd09258e1141c1ef269a3a4a7ff70fbadfe2b25fc3296820026e4bb3d2d976839ce4976b1e7ee3b576d6839d2531a15783f0e42730729037fbe743c61187b734ff067398d7cf5771edbf3dd9c58d)
(br 141
(pk 6 13 0xc5bcadd456f67a112e6e8426a4a46fbfd6f1ca2df74769a16a1b9a9879a8aa5a64739415359e094b916bbf0c0ca5c8fd805b3d6ffb35427e16e5a3f3b59e8e6a456f6b2b)
(br 156
(br 80
(pk 5 12 0x1ce28fc59a8e537146ee757eb0dc5fe03911e56361f3f945ce6861e33c545c9)
(br 96
(pk 6 13 0xcf225a8235f70cf19e76bdc8c50b4bfa39135971f74da6a44925d250037f9caa245cf1635874507c322b36fb82fc89ee2c6cb8a28e5fc69254528f0a65b7c1f6f)
(br 192
(pk 5 10 0xd25c34127692e237b8fcb3376f39114f8bfc14970b60b0f984bb9bd42f706daf)
(br 69
(pk 6 15 0x1461a911daefa5db89ff0c865fd7432ed89394d6edce0b62e722c2970d6a0673a1523165af77de1bcf3)
(br 115
(pk 5 13 0x25cd4359c656d4b676a1717ed69684193b7ef4f8829e7fc8aa50c3)
(pk 7 17 0x1098d0bcdf0d5b9125c23b7876963775cff3b5eb581e52039128f41dd717e0f6b35236f092bfc8bdc590d6f41dac867282ca3c64b792f279c3a13ae22a6383222a2cb781e345d8725b4745ccce731649b9da85afdc794babf3b59a86b7ed6af08bdbca16f22813d37fb8a59901ca3d6f3775d5e52f5af164bbc8cea245257fc333))))))
(pk 7 14 0x12ecd9cf42e3b50b99f9de9a6f26319b6c5d85373b088dd337de9933cf6f1cd083e29251a6594bb0fe41e536336d8560f33dd40b14c224944a0e0f6292541d2f4d8c83ede7e25d6dcda5bdd429a119e536f4204d377430216f5b6465d4e1cde386e99eb)))))))))))))))))
(vacT 79))))
(vacT 117)))))))
(vacT 131))))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

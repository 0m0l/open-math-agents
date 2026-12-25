import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3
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

private def cellTable : Nat := 0x4001ba0011b000ba37ade1be6ee000930003d800129b86de000606d9b5800689b46ccdcb650006d362d84001dcd7b5d000cc800724000e2000746a9a9800189a869cd5b4c6b1a58004f1a468e000b6689a135ad01ba67e0013f0006833ace400224cdb35000c38001e19865e00086659958003e19464e0016e649918004dc00300c7b1c6418d332c619e62e00177000c680072c000ae001ed0000f80006c00024c1b04611818007d9805fcc2afc6197d30ebe400358bdaf462179312bc4001a4bbaed00073800304003860005d000e32e2b81725be001bd000db2dab616e5acb9ad45d1698004740028cb3acc5a1652eab240015e001850004d8002396057cb0abc5895d8004d15c56e000f1000a02b2ac15a55cb1aac6295580069400138a9aa5000b52a2a84001e4a7a9d0005f800164003bca5a95000ee80011c0005e0002a5194580086c00428a1a845114128ea01484fca4a7d000d827a9e4001289da75000d72729c14c4de00149000ad8004b9344cc9aa644d93129a984002ce001ef000348007a12c4ac96a544b9298002292849e0019a499258002b4000de000910004480000c004408fa3d000148008591c46c8ea35000138000891845e0021f0010422a8a11644c8ca25001088000391043e001f9000e621a8610e42c88a14481092428412241c91a0c49105800594001d081a0441101800511003fc979fd0005c8002e8fc3ee0010a3e8f98004e0f83de001b3000b81ea7a40037e0017a3c8f11e6784002d8779dc3d8ed8003540023e001c10003980015400070739cd00109800888e438c729c500024800130e037c709bd0001a800140dc36e0003b001051b26c0da35c6e9ac3a0d51d26a4001fc699a43a8d11d6684002660019e338cd80028c0010a001d6328c9196644001786398c330c519e620ec30c7e984550c1800314002b05f97d00065800670bc2ec5e97500075800444003045b96c2e0b580058c003fa001fe2c8b1800110b02be0004f000fa15a560ae2ae001d9000f3152544000d45394c2a8a58007ac0007c51945000e28007ec00066000370002013a4e09e26c4f934280991424c0a425e000970003b8007489424c4a92425891166480b423c5c91d000b48002d400154459142308980064c001184390d0008b10a424002604190500036800208801fe000801f87d8006287c1ee001901e8791023c0881dc468ed000ab800378741ce00099000e70e23840018c378dd0004f0da36400190358d41c86980033400152001a10003f0ca324003c6000641886180019c003a02f8bc1805d8007cc00406001e5001000b22c05a15c2d8ac170558006d4003a8298a4150510c62806613c3389d000a680058400184258941304909a2406811c3a88d000ae8004884410e000ed000cb8006ec003701f87c1003d0821e4001c01d874108398002cc003560005b000ed06a1a4000f819865000d4062180360bc1b85d000ca8006202c0ac168550007a0521403809e00143000bc80069c003c20020d00021042104000a40f83c0881d8001781c06e000a6068190460c02405c1282d000a98005c81404c0a825000be8004e81003e0018f0005201a064002fc05815000508002c00801c0480c038050220202600c2280430001

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, true), (75, false), (195, true)] (rootF 4) :=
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
(brp 75
(vacF 75)
(brp 195
(up (br 193
(br 151
(pk 4 6 0xc99ffc262d74922b47)
(br 174
(br 169
(pk 4 10 0x7f635696252ea87e0ebe6a4e8e4f)
(br 177
(pk 6 14 0x23807f74f68a72cb52547ee6dfac1e4f32abfe039aaac93c7c0ef360a66d5956c0fa691327a8d95f3034599c2acb6723e4267189b4f4521356f8fd6aca197)
(br 179
(pk 6 13 0x725ebeb559379c0ad4f6c192929b6962754bdb7182d94d692ec7466f8fe9756e0d8cbda8a3275a6593ace7c9ce4df54a5ea61f16eee8429270fc5)
(br 166
(pk 2 3 0x14d460f)
(br 154
(pk 3 4 0x3fb7429298537b)
(br 156
(pk 0 0 0x0)
(br 181
(pk 7 15 0x146e4eca6ac8383ffd2e108f83a5d46450a5dc84534c49b03cce1f10d6d4c5ed4977f654374930bdc62e7c3eab9aa0efe979b1478d2e0e4ca4be5dcad10d592ba2b8993c263d136c9718ac53fb434284e474ff5264976d0f)
(pk 7 14 0x3dc9891012b75fc0dfb5584d1f4b9db09be3f9b00fedb252983cd83c4c5894c441ce7cdfbbe30a6db3551898352655845397053110fbccdfc7310298387c4d478dcb2537ca4262951a5e5937547e6a1))))))))
(br 142
(pk 5 10 0x352783ccab29d0d41f4aaba6d95fdbe13e8fb9155a0e3f7b)
(br 177
(pk 5 11 0x157650abfeca6456cd863e652059b7c0c80d11d7f264806fdaae2a15c84a1)
(pk 7 21 0x1d83ff7432a19f3b82dbff867209c347849a87b776c555803db70c4f29cd4938fc9eab4799978cc3b1c284c098a5b8ccf196d42b89d89dc4a9271697ff472f8ac3c2d9fb123f13478a0e07abbf7b03d86bf2ffd6422f9989d3c4d1397d865526a6275e451f83b0c9f741f93c4b361fb90d1)))))
(br 189
(br 151
(pk 6 12 0x422546e08d34e90b682bd58edc19b1e621234b4ec311aaca67b19db798cefd529dcd555a5c5af6634dc7)
(br 187
(br 117
(pk 5 12 0x977610a04ab0aeca7996430c687dd89d457354ee552a5e75f9fe79dabf)
(br 180
(pk 5 9 0x122d32afecf85b1cee2aac393dba4f45296517c98c7ea385)
(br 121
(pk 7 21 0x38211a3f06934bea0a99b7b667cfb757ec8d0b39d0979bd9ff9342d91c7aa3b389e31b954bf939c8d371aa6f8c86e43d549ad9097935d49b3fab428c220cabd49a43e2c30eae77971cb1ce76d8b235c48e2ea569fe9755c5)
(br 174
(pk 7 17 0x11a7ec8d354b7ce4cf466eb384dfb432f859c5ab6f64e667cfb2ff3a2a745f558f8d846e0f5ec850cbe3960dd26f1d15849caa5c31aa56774935d66d691e90b92a990667c9a79cb646b916db36cef9b69d43371cd1b297ff)
(pk 7 16 0x2d35a15c5d49b3cc2d33c2d6e37ab843830ae45754ebccb528ab454e962aeabfcbfc154a3b863be4f8fce34d32d21715f826e196909a6e2553b1cbb8c98c646379aa92ab2ad0b9)))))
(br 141
(pk 3 6 0x125599dd25e9d)
(br 174
(br 177
(pk 4 11 0x4c52e0a944748d20f9dcb6d04866aa3)
(br 211
(pk 6 17 0x11e154ca8c4ce3acefff76558b22c7b660de6721d8a867c4597f9fcb649584339c8f9aa14537153377275a5d56e97b)
(br 155
(pk 4 8 0xf4eb18d84de5b7203ae911)
(br 117
(pk 4 8 0x7f4bb097d4c3ac3e20dd4efb088a1)
(br 119
(pk 1 1 0x75)
(br 181
(pk 7 18 0x2ffe379ce03a726f2ffeecd45e3b354213f3388379e3179fad0953a335262f37fcc1f61ab37fb99d17194699c4e385adb452f55ffca971ce41a9816f3bb2ffe64194a3af342e40752e544316cd4bdb8074bd47b44fa2937fcabda155ca1371f)
(br 91
(pk 5 7 0x1149f2f24748d64a767ed8c3b2ab96d292da1)
(pk 7 17 0x27d439d3393d4ca50b91b88ae5b610d1db62de74e6e3edb62d3799f182cbeae2fdb378b4dff89b7345a1bc5748b5ce57610a2b9030dc4b2dbe7169bcdff9531064395de14b956ea4f9565575657cd083d424e4d2e54421cfd484dea6e42a109d601d2afeb765fb66a9bff0dfa908ef9c9ae11d4aa97a990aac822c899))))))))
(br 145
(pk 6 14 0x26978d3085d2aa4c70aae9376127293a13208b69d8f140955e7159bba65e7e04e966a62979ba453ba7493b6f2f8e74b084d3b15579499c565e7e9ac8f276fc1)
(br 181
(pk 7 19 0xca651c54d5479782d4de563150c6a6cb7514ad6a551ed8431844e6ea675a29613eb1dd8d5e2798caed868fe91368a43619b643773391897b74e83b710b42b9b9cef304e6c8a5f579449568427c12ff8a8f83b2d1ec3e0ba6a321899787cfc55a75c12159cb42ed)
(pk 7 19 0x1567eb4e87c9b3d28cab3116ff4723d1cabd42a65f1cddd3fd69b04dbb8f4eb13612cab53b8d355aaa6c4189ff3f89b8b748a5c4cf53235b84c589d659344e39bf07ab0d0a1bcebfd6e091dd2b3ea537ac7ab0e282314bd2e334985c5fae396c34c4fc4745704b55a176bb)))))))
(br 179
(br 197
(br 174
(pk 7 14 0x22886a55a4e5e212c27723b914e5e6aa9fc9de68a9cd58f72e28dec7b4eab4510d653b8c72ea03a55758a9f3873d4ea4c8842f233910a7278f953637487c9f590c9532ceb756e07d083d2e4d273326ec7f321f393cd39ab3ac6f8c4d2e394edf)
(br 176
(pk 3 7 0xe31116190d3abf45)
(br 177
(pk 2 3 0x22a375)
(br 166
(pk 6 14 0x7bc26aea0f6644cf30ae37b9d997705d4b7e5355fff1518dd87ce9d135da1308935d97e56383737c955b7b9)
(br 178
(pk 5 14 0x6a37d7e06723566a6f6e9f3e0d34c2b4f6b1d6772cb595999aafc3c9e27afc88eb3de139)
(pk 7 15 0x2d775127c329bffc3b964f8787b51352ece164f8db352c9fe9e1368ed47fd642aa91d80f3cdecd310e137cd4755466bd32ff93091bc9e79b0cf61e6cf0f2d44d327d3816a3fc549a24512d8679e34e10aa8772c89749a964e39c8cf0f88bdf3b279d62399b2bba309c9fa99359bed68bab7))))))
(br 177
(pk 7 14 0x6d9bea26e4f04838b7138d6db9d3c866b08bc83c2c0968b6c857e3e198b6e657382c90db6dc87a6215f8b0f93289b6e721e99149b79b1d35b6a6c75e681ccc55fd2e6421595cf36addffa60eeea9779a36890779addabf93c9b7c4212cd7e47a253c138386a3)
(br 199
(br 176
(pk 3 5 0x972f510745)
(br 153
(pk 5 10 0x36ccfa996c7fc579c0993f38396297b51)
(br 217
(pk 7 16 0x239b8e93772e7252e32bbb7be5e6eab33fe6a4f8d44435b33fe22ecdcb39e281cf337451f26b0fb7c6adb37a2749da28dfce3337dd2f340f79a6fe7326e2f73b53a4f337db01280e9ca89ce48c8c9f25994ed)
(br 196
(pk 5 18 0x6573affb1bb35423aa48fd2e4f9b8f6725fe6a8a29157f560e4f)
(br 207
(pk 5 11 0x168aef474ea82afe754e5d85915f979905a8a754e5d979aa71a979cb7)
(br 166
(pk 4 7 0x19833eda1f5a49889d5)
(pk 7 18 0x154b5599f395aab2799a8ed8597b3c0627f884f347269e69af5c60ecbfe720327aad623913847ede07bf95138bc541eac27965f670397e110bab093ea25e73770593cbccff8799084bcee389f33fe4b2ea81c3e6a678d44f3359d95dff19269be5931d884cc9b4a3b33cdf26963aa37dd9c85aeb5d9c83f3978899dabf3ab7)))))))
(br 157
(br 91
(pk 5 11 0x33259da2a0ee986356cdedb2aff6d3cc76396fad279ab23daff2e25b)
(br 93
(pk 6 12 0x30b9ea4f98437c8c554d51cbe20e1bee9979c458b79ea6db51931fcd5b68e7b2fea52068f49f154d494b97d2819f7cd95c88f9)
(br 95
(pk 6 12 0x6a0e661fd95be91b9a4e983ed255a5c0e8eb5964c03ccba658a76bb369fdb55413fe972cfe8e2ada97a3831fd2fa3a2d89dd525d697349ee44be4a2b1150a9d5551491)
(pk 7 15 0x1ce57b7cdb4cc724e7123975a32aa759ac1c54193f95c1b51577152ff2aeca6b022ab48c29716aa0ea335c1b7c4d67f55c1a39eb2fa25a4c68324d5535b062a65a528c2252d649d55be6be428c8f95f5ba6a26ae72d))))
(br 109
(pk 6 11 0x3d91890a16bb3d9a8b628ba5d5256d354128a15c4828c6a61f1d676e2a7738889daa9044628537bcd18aad40e6e32baa915f8565548a31717b43)
(br 181
(br 174
(pk 6 17 0xecb0b070ea0e34f3b9fc6a34b93e2a4c264f8b27ac8a4dc6e4fbaa2938188a54e895d95922f34bc3b51d2f48e938762aeb48d55ef9ba1990b13e2d7713e764e8ad5e71f)
(br 192
(pk 6 20 0x373a8cf13653d66aa5c6aa05efba993ccdcb1bbaa7dc4d547fd1ce416ff0b445c50b2253349caaafc4f84f537be55355c4f337474b968543)
(pk 7 19 0x9155c4e21a69dc71c7110924a1c3be737a89aa6ae97be55219923bdf3b6e11169bbccb184b1ce24be2a505576e2325892b8c7266f94192f37472c02b96c3e7083cea361c711377614904d5466690ef8a2ab230dd729927d0c76a2c38ebf55bb986eaa225cb67161a1aaa8cfc7392a2325ee42f3b3cc1572d2f1394f3e72a8ef6ff9b96bf1f)))
(br 217
(pk 7 17 0x16451eb3cc4449bb372117a9eb1139c445bfc1c0e649adb967f2766ecea16094fe2907abe7c4ea27f47756558a5dd9a878e919354dfaa141c9f0f5b194779c33a05da89aed01eec4e1819b0c1e455583a8ed4f9cc34137761683a39cd11565eddf59b65e7397bb3cc2f3be7376665c31f)
(br 169
(pk 4 8 0x1fc1d9afc5a385a76e916bf4f35)
(br 121
(pk 7 17 0x4d58ab4643eda0e227aaad07f533a982d21f4ec96a6588998385c5cee099eaac75d1d6c752ca1516d22205da52c88e8e9c867d4747226abe472347544a59ca5c6127fe73561cb9a6a7d595dc5d60f79b7d6038ad8f9c9e4ebc0398591f513f1079bda54ef536771c4e555d6a31c79cbc8a18beb2d0285c3)
(pk 6 11 0x1564c1e5e268c8fef374aaa6b04aabdf373540ceddd622865fd4e721956293acbfcd0393c8f9))))))))))
(br 199
(br 177
(br 196
(pk 5 11 0x4da392a207cdf7f2692fda3c51be4b9bfd71b0ca29bab)
(br 153
(pk 4 6 0x65334c433ff6bad89c51f)
(br 91
(pk 7 19 0x1940835b230d09f54189ecde0735b6f8ddb7d24d2c6f370b01d26fef060caae3ccdffe2594bdd00ffb194c49a27c1dec2db7975a0ad03fc1cf6bfbb9843ce97f269315059106a89ed670b07116e0ce662c2d35ce6db7e989ed)
(pk 7 14 0x1675dd073306dd2726a1666a337436726ae93d9303a14cf2ac62542f56e0b1dfdafedd391cb71c838b6e8e458ab71bed90f4cd41ba22b76d075bb7e05874dba9c8cf8189acce36957f39e99fc54d7f62834cf918b65dcc733a15bbea914cc4f85a1ad675dc9fe9a17690b85a9d5360d16e6b6e15673d5360e7b19c1b7f26df))))
(br 153
(pk 7 17 0x7b939ee4da21f163b74d697526114cb0ba63b260fc4f4c37dcbdba7bf381e3a7ee0f8a3e29091916bfb4d31ce24bc272196b71914cd89b8efe4894bd9dcb1d05721874ed9692ba593d265f05a283cd97b68f8fdc564626db670489c52f070d16703b45ec2624e707544c867a2d8acb41e93ceebf01d149bfbb76291)
(br 185
(br 183
(pk 5 10 0x5f37c7ce35d25e66e70c945365eec7e4d86dfb2f8ca25bbfb7cb)
(pk 7 23 0xa5fbf78a260378d2ea2666f8548ffecdf130659a41c15d7e7985e3cc83e7c9bd99995ccd22d80eba62b3da8e2a8ff1ed465edc76271cb0cd95e6fb978bdb8a44b8b326ecac6e75f13da851fc551c0d26b6da5bda162a18409de52f2f7407bb7282b96844c41bab59dfb3cc86267ecf36e138f3604cb14bda154429dd3f098f))
(br 181
(br 151
(pk 0 0 0x0)
(br 143
(pk 0 0 0x0)
(br 145
(pk 5 7 0x13f4890c73392caf30f32d9ee5e0752c8684a8a2b7)
(br 155
(pk 5 7 0xf125e7ed095528a34849be427a10a7cd31fa28bc90d)
(pk 7 18 0xa217d9cd313099a61c7e5bcd1ee5ad9df197cf32c54f34ed7e6fd4ca5f44132d7f16384c09aa66eecbe4f971d0a0ebf51cae09aa544d32cca5f1c1c9fcf82f4252658ec8a5c74283afd0c5155d9c75219393ecd2798fc99472ba16ee1d8b7ecb6a24f5face85132fc345e855fa183f512c9e2712557f1c3ca20d21429462ed)))))
(br 180
(br 176
(pk 4 10 0x7e4fcbf52789a8c1b3345)
(br 166
(pk 5 14 0x559d32467aff1d88a49f01fd8a5d56a9e9a8c315f9441b47b75bcd434b12c763d5493)
(pk 7 21 0x161f80e8686e25ef968fdd2f0b1c8cea9684521465cfc2359bb7c313789f55739a97c39a523dbd5ae935324d51064d50d8922893fc3cfdf10b7ce4ed443f1349b1c61ba4f9aa11f87edf25443447748527ab17b936610a3c5b269353d42f7516d1e9f0bcce88368fb114816ea2896dcbf919df74ceb69478a4356707ab)))
(br 176
(pk 6 12 0x4b97bdd7e4f133909c86a91337fa93c1d983719e927cdf58f55f93c3c309d8a65d56662673d49f7745)
(br 169
(pk 7 11 0x2ac9e721f3aaad62524e2cd406962fc9e1ab3d58dc65e68717c976fb6ccaee3f7475125e3f4e4f86f3727c7a9b3f0e164f8a43d52b2fdbeabffe7527998b3b3717f297c7f711d3eb147a1)
(br 183
(pk 5 15 0x6adf3b036563d1d89b3b8fc1c1bf76e856db0faf934ef97968f39)
(br 171
(br 141
(pk 0 0 0x0)
(br 119
(pk 4 8 0x1d64faae670ef9a63f58a5d95e3cddf)
(br 109
(pk 5 9 0x11e55c5bcddd377cc7339cd24cf95de69e6122fd5379e6eeaa8f355733b5)
(br 111
(pk 4 8 0x1526b14cf83190cfbcd)
(br 104
(pk 6 13 0x305f319656e8b74bf8522cdd2f8475fc7f42dd1fa28b2f7219e8bcee6d1e23bf8f49859db4d56479f8686e29638e3239c28fb1)
(pk 7 15 0x9d151e438e6705465f3768fe70ce55d9775d26e2f156e8c935fc876c271937763926bf93103fd1e0a5a6844c9a1a14898ca3d853f5a33ca504f9db75776722ad36484deeedb95a2b47372a0580c9a3c9f458eab11c759e9327d1eabbbe3f54374547632ab9dd9c8c655a6d8e6b2173955c921c92971929b1))))))
(pk 0 0 0x0))))))))))
(br 183
(br 197
(pk 6 15 0x7b2f2fab206cdcecbcf61df6fff1c8e7fdcd3dadd1d6c6df2b2f654c3e4f7701fdb3d51869d5a8ff97e5c42d17971c3db2551964f83ccd1ce6741d86eadc488e4653add8f)
(br 185
(pk 7 18 0x2ac7e679d8fea25f2576e94197c1b01b13fe6ea2e9ab6d04ee84aedd16d31ab91d1f2f4e962ac94646e71f9cb1bb09bba5e674536072fc8f22689650a4bf8374b8ee8fdf8583ce5e5d22d9e4012c535c0c835995dc41ab3f5303eb7f792e62cee76a3dd15711d64af2733adf)
(br 177
(pk 7 13 0xcf15094c546e4667b83559512ce4114f933ab1f19aee8f06c4b8a8c0c7b1c5e6a254cec94b9b0678c8a5cd10f07b23133816db8ffbf3f8c9bafccc3da8cd60e8f9b3903bfa3ccd44e47b332dd5813f35ff39989777b07cde88360655986fd9dcd5367b06d1e1edf)
(br 176
(pk 6 10 0xcd3e4e974d936a951938bbea355d69c63d8a5464e735a0254d9d6dd37c5ef6064dddfc82d83e359d520f51ed)
(br 180
(pk 7 17 0x36559d83bc96c940df7147dd7c6780d46665580dcebe2adcfe4ab51b9cb323dc8fc7e5c9be2fadbe2ac2721e2c51ea332ec1bc8ca2523a6ac4bd13914923dcf6762fcf381d2ea20f031f099c7b56073d920351b9d95cece495c759d837ba16a2beb2518b1e9371)
(br 181
(pk 7 18 0x294faf12ffb1fcd9d64bd583e5f5652f95463d64e6f8364f838972f9b558cf277b9be1f3bfe0edc6fbc9fc1dda883664be2f739d8371c1f0ce7add299c1b73d64b3dcdfbf13e8e0db0afce51e161d477706e98bb1effc7e592f9be3f51e20fd673d64a98a883e57)
(br 161
(pk 5 10 0x3cdf354f8361be5afc37fa39eee4395f99ee9f703)
(br 182
(pk 5 12 0x3d37db985dba4bcb01f59527391efbaa49b2937ceb00e09577f74bb74df14979381f9)
(br 121
(pk 7 13 0xab5183bea357ba5e58a99d65eac93a8eef91d6e933156414c6d23be7275f999cf356906978364e8f3351a930998c6293ab361dfb3f9325a273ee0aab2074b8f93a8fc9cf385ab2290f)
(br 109
(pk 6 13 0x77906d1e7901d6573ca88704feed128f9fe5873563326a455cccc10b0c49a68a8ce562c26a8f0f)
(pk 7 16 0xb5fbfe5f0706cbcb0b02d1f6d9b9396bf1523fba3cd4d6296eafe047a4bb6cb537effc2b1cdb475e13e3fcae6b60fc9bbaacbb8ff2b9a203b9d3ea359c3be3d1f0eb60d56bba7d4666e4724da213d10ef81cbccd77b393ac7dd2e0751dd03064a097cd5dc596cdf9)))))))))))
(br 177
(br 197
(pk 7 17 0xf1961b6858ab2ff65b710223226e224b1f6e8aa3a3c3600aac2ad838bfb2189f972376d4b99a3ce46eda8f39ab0361e2a4b64a8f1522df00f45beb6a26ffd4ab15478db06ffa09eb66a6e734447883beb7390ce54759)
(br 153
(pk 4 8 0x2d4a07111f6113738b643)
(br 174
(pk 7 17 0xfedd3299cf3630c98db8e7c64f908c6dc8492a8cd5a774372133cd88bdc84f33deeeddfd8bdd2077b7f6e90ed8c7776107aac0f137b411f10957ce4121ace396ea31c81f6d96d075084f8f9b99d5957146e4122a3fd9624c0c156a723da29088a192e3edf039c9bd11ec448486a3ac80f2155990a36a867dca89ba2e34b9fdbe0ae6c1e8ab11f29)
(br 191
(pk 7 15 0x992c207c56e4df8a8518cf3113319e15995189ff470d969b29dfa86fd583891913477b09df81d624d39036df350f620ead620ebbace47b539c8e8815b373889347d47591d298b9205be7b4b8361f29)
(br 111
(pk 6 15 0xeb2efe2a6f12754ce3be434c4ccf5b3e3a4c4b655a6d4193127a41dd31b1710da41b8f52a03960726920d312628f07c22b02df)
(br 207
(pk 6 13 0x454c5ee4f8178ccf148fe1b1526f36e9bb6fdf0507c4f3132ffa3c543375390b40d3ba29068f4c42c3610cba29519dbebf)
(pk 7 17 0x1bb6e5a38a8f2b2728544df04f189037023886a8fbcc6788e0c4c36a315bc44ce226f78c9acd57be7bede24f6357d51eaf1190755c0b7ff884c16277138e6e58a306d1fd2c194633c3e2db8bcce333ff15a39ee856e01c3114bf702df6607395ebf28c522640bd574b75360ae66cee7b211f51db)))))))
(br 197
(br 191
(pk 7 18 0x67cb24fd5a0448a2516cb2ff2bf08aefc97d7f1cc8cbfb51e74e57619e6145e26e4273becae6da08e84ecaec6494f59bf33aab9ca3a6d1df47f4dd97fa83644744b2501fe7f9c9ed864574c4968507b42ff395dd86644849be0d2c9a9cf26b6be0b60d7d94be3d1)
(br 117
(br 151
(pk 2 3 0xe77ecf3)
(pk 7 17 0x75955530fa624d1ea26987655eb567f2fc2817f2bdf1345d43ee8899a6abfe5a3d8644a216d4ee20cabd40791752cfcea37272a97cf5ba20888354c9c5af955fd46df0c93a151575b2f8fb0f95f83e2ad0af2ed47f97d7e657136cbe58b6a35fb0c8fb986f24d68f1554caa1f1617fcb0c5ba7b74416ede54417457fdd7e3b0ddb6be2e8bdc9f75ed))
(br 185
(br 119
(pk 7 17 0x288cccadc54e57e15658f140578a472c6e8ebf79b8c97a9da3aa7b1e837a27b2dfb8aea1e2919eb2d7f6734c037d3025a2b384185719e77390ee0b6e2a720da3e62012d1753d9d73b877a93f1598a720d934288f06c6493f6f706cb42afeac36dd6d591bd2b28dff72e8ee71bef70f963dc7999c995833a9ee3ccc599f2c3)
(br 153
(pk 4 10 0x2b90e2a1410604196baa7bdb0ee2dc575f7)
(br 141
(pk 4 7 0x550bdd23fb68e4d33)
(br 171
(pk 5 11 0x13564eab89bba67b9eb4d655713d906ec16deceab7c20d0c74ceccd1)
(br 176
(pk 0 0 0x0)
(br 186
(pk 4 9 0x2ac86f6a2a306cdf28b8b379)
(br 192
(pk 5 7 0x515183609a226cc7551e8aac992a28ae5cc8e8f9)
(br 174
(pk 6 13 0x3d9baa6a3454794a6f591bee94783246a2579af68fe711ef61d57ed92aa6433da13697ff6cc82ff343b8f53133424c1f64a7b0f7094568a906a959f754cd1)
(pk 7 14 0x515588ae9131da8dbed87b73a8e29789fe608c4ee2da46766edfca376d80d8f9bd5bcc07c64b45b5486c1a133dc537fd8ddb65106dd956388fda3fd1bb85b7ce473ff0bdb391bee939ca1885d8816b3acfb231f64b45b82407456723ea537acbf62ce590db49b8b3)))))))))
(br 203
(pk 7 18 0x764237cf603ac31383174bb55146bf757b1061f710419dbad532a615cf5bda0dc5109543d3b59c15cea5e0d909daff9f457b79b562179a179ddf590d4642474780eaa842abe6842a0d64351d4c3ef7e4795552979d5372f8363575fe0b33350fbf8a9060f47acf9e50944aefd4ecbf681b3c95749dc761d10668b9)
(br 169
(br 145
(pk 4 7 0x67eab7be196f7aa55f9)
(br 120
(pk 4 7 0x2424b484bc426a5e54ec1b)
(br 111
(pk 6 12 0x75077fc99990dfeac649790bf855d356b8bf9eb74b6c242605b978df197f3331bfc0855096ed)
(pk 7 16 0x7ebb999ad9a6c3751e7a9093e5e214c90978bab34ff9d318d56adf28f6199bf8b33b479169f6d59f751f87832ad5dfcb0c1ef0be4f62cc88728ecb52e5ec3fe22ba4ecc30d59f33b6a655a143063e64d32c7e2a1b0377fa99aab7d86db19b0f062d06c3337c9acadc47cb89b3e6d9be1a1f06c546624f21e5a3361a5c5b29fed5f))))
(br 176
(pk 5 9 0x4b917f8cdd52e7b59f69c979776d519eec64ff54bf9)
(br 174
(br 166
(pk 5 10 0x1d42183d56f6a354cfdfb9b5ee7f4e1fe77607b9)
(br 119
(pk 2 3 0xea1f39)
(br 182
(pk 6 13 0x73a115aa359d0ed1616716daad43ee7b1d64fba879a6a935fe164e6df39338edeb6537979c9be310ba81994dcac7)
(pk 7 16 0xab2cbdedee1a8b4b2699a3d317bfed467232324a5edb519d53726bb134bce426bb2f39e7c6756f0e509528ce5d2df4e36ffb6b9cfd8b376d0ba9bd8f833eadf03bfee8407403af61df0f0cd093efdaf47953c20ab25428f0ef2a941fad1d53bf91eddb1d63ab72f7b3aad461426e4e2f1923397b4311e73e6855f52aff763cd390f93ef6eb8c5f399))))
(br 178
(pk 7 14 0x1b42fe7c1e0ae1aaffe912836f60df3542f73be3feda3c5b062bc7b266fd41f74afc1b8af3466259512aa5ec150dea8f3ac5fe47bcd332f3aa8dbed06dd84eceef666b11a899ba8cdf2f957ae139)
(br 184
(pk 0 0 0x0)
(br 166
(pk 7 18 0x1beb385935199ba995d8756ef64e32b1338f0ebfb3cded466ae2267b9becc12a3717b3313ca0f47837fd7e0dfa83dd82c7e0f7b2d47b88371ce28e0f06cd51e3a65f7b1361a3ccc2bed39)
(pk 7 12 0xda64596c4fa42dbf90c59a8e226f37df2f79849e6db0eb6a4c2ec5ef83420865f841e59389c9af74ba3cfc6fb4db61219ec2a2698953a5db49ba5d8fd97c4c9c7e2decdaeb0fdb6a46e2a4cef54de6a3738edc8c279ddd61576428fc2df)))))))))))
(br 187
(br 117
(pk 7 18 0x42d4f0c7f15ea3f07429368b2eab2144fcbb054de77e43cba98eedbdf062a3167f2ea2677dce75f342a77c7fa106c5fbf0b2144e65634d501b0cacbff97e8858dcbfe4032b651feab5695120b65bc82bfd0e52fce242542d1567e98787ecc8397d36ebe57ee2272561910b7be4576ab1297790a9b9022f6e8864ede45a8aaeab420ded)
(br 169
(br 119
(pk 6 11 0x6a8312a8e4b9c89039cc084a747c18562c22f351f19380c49989ae5b82e3934e41667ca5c6a80c49e6e3da26d5c034bbcb72944df2ab952d)
(pk 7 22 0x1cf9347c06ed0bec455d2444f99eb3acf97b0caaf664c1a3a3597ba53ba62830c54ac1b0dd32d041aa567c893ec942d0a05912156f90583160cedd21663a2d2242418fbab25618e92242c97698654c91d1acbd381ccd863f0fece2cec183cc913d6c3323639dc8a42906225207722b161ba97f4dd5))
(br 201
(pk 7 17 0x138960dc9dba499def867c154e25b9da5e8cbfd429270f8d3114b2a326c9e149fea2d2f2ff91f87a2d13fd43ea32fb8a176afc4fa5cbca33727c84bfd57e0e3f14655d2276bdb0c1b)
(br 188
(pk 7 17 0x26ac6696e7538ba9c993b669b55c33eaab1687f28a83c32ab5d9c8e4b65fd6386e2454e7a83b0da61624ea2d2edc161687db8a992f89ca8e217539619db791dd43bea55929ce3da75338530832095c92e133b2a3790cedc93a1f217c88955ab486a37547bf)
(br 153
(pk 7 16 0x3b472774917f84d7be0330f58a3e79458596cbdec63133b758bb45f0bb615b33cffb652958a134da142b6140b199e77fc0e55b4b416deceb60ced55d2052d2316e560cde6aff156326c5271fe7229d6698b09a145bb0b02ccb19cd9b42baedafcbc19dd445c5bbd8943)
(br 141
(pk 4 10 0xedb1459127c8156f1752f7f)
(br 180
(pk 7 16 0x8e762628188b792ac3a7c3dba8a4ce28f6db7499baa2f90915ab3a546e22d6e22f93371755f1e4c89337175393b2d279aac1bc6d522135852e664ff5168a1f1c4e448ffa951ca2b6fa60d9322b6c8556ad2290aadbce7dec342909f4351f52f89f0623d1f9df13be1caf836fc745546e94585)
(br 186
(pk 6 14 0x970ecb43edc727b7cc9f1edc4b1f37b4bf903d493397ed38c138adc9d9b97fa83953893e2a97cb0f83e754fb0a5d17ce50ddd87c1de5bc1b33)
(br 192
(pk 7 16 0xec449f452a622dcbe0d827ad9b4527c582aece7297c84c18720733979b98536ec76798a979b9aa7353ffa827ea4f86b09c99acf5625c87ab4cea227b454bc289f019390856baa13543d277bfe6e7209ded92ff6139433211452716eabe3a90ff2729f239217f453b13acfe45c7)
(br 174
(br 196
(pk 6 13 0xf93fcee5844213729b74a5c0749c854d97e894f3377b0bd0a5c42972f274d28b691fb2727fa9df)
(br 194
(pk 6 13 0x2c191633e6aa29eaac225b31a5d56be9b1351864bb6640faff684aad3d96d461356a8ca87ab4a129d698a1a1)
(br 176
(pk 4 6 0x132709a6d464e865195aed2e4ff5)
(br 209
(pk 5 12 0x4c28cf612ed87c0f5fe6c849c65c8ed469b2ac97a9d65f)
(br 213
(pk 4 8 0x495fd35a8caa25d15aaec264e1f425f)
(br 212
(pk 7 15 0x2703a16dd80745b5129baf34750c6463d262d90cea67fb2290ccc1c8416dece58326ba99fecdcc944abb9b83baaf9113eea4d8b6a326d0c9b76f72c89719c9aa31588698ba9ba297c88251d53eeb)
(pk 7 16 0x2ac5bd820c3baa5929fb33453aa72862cfe0e6264457b6e441159f64aa927cb3e4faa4749127f6cc64f8b43c8cc81ff67aa31c9b8b0f472450c228aabbbbaaf9d64e4b25e5f3b1fdecce8c11e7d34a33928c45ecdcce6254d47d20b3ee7cbea6a37b01c71d7b43c64d83d4939e93)))))))
(br 176
(pk 3 6 0x55b797bd51107)
(br 184
(pk 5 11 0x6ff66e12ab38a102d57fc54e51ff6b3eec122b5a136f4b97f2f5)
(br 102
(pk 6 12 0x26dececdce556158effba4be1933dc5d5339b91638622d2ec5a268e25d231a2d0fb7ad2c72e225984de1765f1b6ea2ac519bad5bb2f3cff8de39c896f)
(br 178
(pk 6 18 0x1d3268306a91f74cec4ff620ff97cdc893e0edd316ff627fc9cdc342107dd323fcbe6e77cea5f3f80cdce48ace4fb325c6b6dc6e77d6ae379b)
(pk 7 15 0x710cb352a39771e84978041524be399e4c54c9a126dda5c2d3e392f1613769727f09fc1a9b154bc5ea26772425e6e768a713b2cec31c8e76dc7643d4e314fd89872dece9376133d2e3b0b4b8997ff151465b709b0b9eb57)))))))))))))))
(br 181
(br 151
(pk 5 13 0xa463d5a47fb0577be6a89b192c63fb6d512d2a4e7e2daf3134ce8e0ee9)
(br 157
(pk 7 18 0xcaffc1ce5339d5eb0bc6ec2d359bc2c9cf5fc2f2c4aed1d05898835df7cf9a5d85a764595cf3db37c8e2f753cc9f472c1cb24672ea4f83f67cdf024679bcd11f213fd4444f868796c220e1c948aab222326f9df9430862afc9106895294aabb3e460687c44a768973fd9fbb8a486ac9774ef35b68cd46ff1)
(br 161
(pk 5 10 0x9c49b97c4da1a887d1cedfc219acda8aa9368e7675ba79cb)
(br 162
(br 180
(pk 6 12 0x2356a3918bc354897f951812690ce104bf2311e912c93e64dd523e0ffa6f25f6717b9d45945ed5d28f59)
(br 120
(pk 6 13 0xdbfe6f4eca2222939e93045cef7c5f512f3ccd5349e86e5aa28a564db9dd467145865a79aa8e72d2f812297f2e3)
(br 215
(pk 6 11 0x6a97cd41ea6e592a93e11ac956f2b3a6d3ff179da67352fb71b66a61f3f4cfe9f11320ca5cf3075543)
(br 207
(pk 6 10 0x2fb6c1cf29b067a77c65f9e69715aa8260e226e7a19dd8768a56812a698b70739dd473e810796a628a47c9906708a29041c220fe5367adf)
(br 87
(pk 6 13 0xd2b3bb3ccbc4479377c7eb23b618899e0f4518e9327c79506ca0f2b144be55607e89556bcf595cf36187a9662a09a820cf42a883325fab0f42264f3352ff917b0cecbe798f87)
(pk 7 17 0xb38ddfc567632443c9e92b89ba6233661a592f790beac4c2574c449b1279a70f4ab6b64628173e964cab24d8694512ab079327cf26313ab12798774a08ab1d301da9e1228ad02f29b2d6e412a9fe897b50561c27c1d95c0e5ade675f))))))
(br 180
(pk 6 15 0x1143b51ac88a2f5519d447c8450aa2ea6abd862f22bcb0cbcb6a3a93aa2a150c06f52f195cc9ba5d56725ee9a153ec3452ceab3961a8af914bcdc52c31f0f)
(br 192
(pk 7 18 0x69b0d7e137d65c9d875711e376a5f518316f9d8dd444c4e192f7e136a24f9b992fea1f61898904fad5ffca0b496515a8833364fba4dd86a25e246ea29fad68bc56326ee45e4f8bcef0d7f1c9b4527dfd53558fe2a7aab514e5e0de3e5c9c9f1d93397becc84f2b543b1df3993909cb883562951ad229397a1f9)
(br 207
(pk 7 14 0x450aaa325ef8cb92f3b32b7c9f0c97e1936390689e773f13e6da9dc6315bf9681af179592f8737224bb7cec9c4ea99542644973b2727e626416d46462f905216bf9bf364f93a2f985)
(br 186
(pk 6 13 0x45714cda2aacb60aea2a31d71b28eb33b7c9f373aafde6afa8d465c2aca6f6db0d315e79512aba4bda8266d864e4fa293)
(br 198
(pk 6 16 0xa397470a3c6fe25726a24e8a4ff96181e930e8a4f990ec44bce547d586279426363a9707fd8bcbe27675193f9619e628d2a928a291547949)
(br 96
(pk 4 8 0x4ba3c9c297ccb8adf29726ab27eac3)
(pk 7 19 0x2a41a848d3669849782acd926ec34793ea25ef7cecc3375101a7eb1c5e4f84d465fcaf99fd2e8f2f93fce0b752c64fbf99455593827912d4c0e82723b1f0bcdd4a76ca419b55a8e5c20e97c65527a4151e359c529728c393ba49f26d50ddd3b66a133551939d52e4e2672645eab518799c2622a32702629c6ff364e4ff52c741bdfdcaf194b8ff3d6f9)))))))))))
(br 153
(pk 6 11 0xc753073de7078ca663f16db456b18bd46e8793459a6160f3f0c904904e1fb624b46dca2c493aad111)
(br 174
(br 185
(br 211
(pk 5 10 0x37e885f7e3aa9a2b3f91bf61631aa6c95fbdb32a342391be850c2c3bace1ed493)
(pk 7 17 0xab72f0975f56774be89c898b3d4d448f26a6dfb07163b915928c64db3e3975430ef531075251ab32548b4474419caac8156b19d5db167f74beb26e9cb2af80cc8db8f81628f91d79aeaaa62b56c94c87bfb21a8c3be70fd642d87e5d085ba45b01d1e03e468f41a2cee2deea8c16c69755106844269904e44cdcbe86df))
(br 182
(pk 6 13 0x1c9befedd36cd5fce5098d46032f65397f26b4c34c9e3b69469b27ffd4a5cc66f8fb3510a6cef9d67ae951842e6c4cd2e4f94f5)
(br 109
(pk 7 16 0xdd13b53741df54d5958c7a13acedfd4673d43ad4ee8b6a36d073947a08a9904be6ae93716c213e4155fe73d66711e41518ef9b9c9d7d50c759c877d0859cd111eeb3923e8a088f422576a0eff5430f)
(br 141
(pk 4 9 0x36d5a0335107fa38d6b22907)
(br 91
(pk 5 11 0x7f1baa76cbe13e82da725f654b878dd6d8675a578190d1)
(br 94
(pk 6 12 0x2a6555293b776c97277397bcce50904f7dba552a6652f54d0a5f6cdc8f075f39a2154bce688bc29a2728443310f)
(br 211
(pk 4 6 0x412fd5832d509cd1)
(br 112
(pk 7 14 0x45273d369cc29349f1ccd87a9b42aac77c3c14a14da836364a8a722ec442b3aaceaab156d37b113b25650aed7f2f0f39a21849c5934e54eeeb5a5e697bb039c97b768a0885564418bd86d35309dfd876c5e18b9d09c97e6b)
(pk 7 13 0xdd2aff9343ade6d4ce57d6dc2755904bf6cab44843ad569737eaa35932be6ab2f5120b7856cdd36d5b55ff13dac21fe6a9bbe65e97adeaa252374865ce442735a76139da1513920ff10e52a273705b2a5ea6274db9512f2ff5210fb723b3545da39fe589a63f8e6e5f27512094e3)))))))))
(br 180
(br 176
(pk 4 7 0xeb27dc4a314e41b33)
(br 166
(pk 7 14 0x1bafe163b8391d560f0d99a3c2c0f47655f1d3f7f6cd68835b112bd14ce759681ccc66036513447c54899d7d4cd442a1f14d5b191d441fc5d80f244dc486e407d118e3a5ce989ff28eeb6cb0ae4705741)
(br 191
(pk 3 6 0x1c99937aafc9f)
(br 110
(pk 5 10 0x48cfad631937db684ec6d962688f34f546333237c3f94d48f6f13ebfad07ab)
(br 106
(pk 5 12 0x4226d66a97650f9796031e6a2bf3acdc431ba049f6a6f6f8dee77277d42c9f07ab)
(br 94
(pk 5 10 0x9ea055be79f59714449cf55f9be1e6137ce4eb43108e6b47e4c1b)
(pk 7 19 0x16a56e964f35f9be2a1faae3c1c21269abd5443e482dbec2721f2113ca4fb886216eaab1bb449144dd1cb7112754787e5585c431cb6237c0e8f212fa2376d83d58a93e0caa3adf242d08a96b51ba381f6e4247909c8e7724cc944a946392de03745841342ab510951653a5c9910b3c7bfb6e751bbeabfad)))))))
(br 176
(pk 6 13 0x832a888e346fd31390e689b8388886ab2f6527c9b30527593eab39ea6626e28b77075b7e3ce45e971cd5d94866fff2129c467f90d9afc45143c1b)
(br 192
(br 178
(pk 6 13 0x726b64216d6274c34dd2c978ef8dd5a2b7216cd45e76823bea30689ffea1be410d27132c96427592f3bc251bf)
(br 184
(pk 6 9 0x9328b4211e86179456a6ec762a728f217aadf38a3ce2851da8524bbd55f3f93ebf1514ed8361537cbdad1)
(pk 7 18 0xeadd5f8b2a6748f4524d1d8c8a76c3d5f2fa244a30a5c934feec994788361d64c9f4da10b14afdb66ee25f0dc5d4fa8758a51c552e14bbea4fd50887edd5125c9f2921ea0dd68cee7ad886125e2cf90ea664cf7260d67d94bd2eedf327c9f506c8708582e29bfd44c9ce4166e5edda24e4856fec4479832f588c9be87aa8b5)))
(br 184
(br 186
(pk 5 14 0x2d3b2d7f1cbe8aad1e1f00cbdc86a41e98a4be620d8cf4be1)
(pk 7 14 0xdfec4c1cbe6e44ca760e679be11d7cb5c5eff4c85ba1f2fa255a3d843b7bf84f31d99e6f8ecdf4b99f418df2a89a8df79ff2c37c84f3133573ffcc6fead25cdce4c6037aa6f39fe3933eb7f67f6b570dedf30458cffe3ac84e70e5bb88f35425e24e4764c7673942c5d2ca31296ec49cddc26cb7624e70879a1652f4d818bf463f5))
(br 178
(br 186
(pk 4 10 0x195cf516c20d89caa6d7e334787)
(br 198
(pk 7 15 0x4435b08857a0dcf845d5e7fcdd444ceb3a8ff7aa131116de208747a291e721f0191fea88ff1ade4b31988544cd33ff269d4cc2dd7ffaa5116de73e4d51ad5fd5cc20ebf6a1bd84b47865d4be8f664d3a9c935843edc379ab32611214785aff3e5175479c868dfbfca08a8ff3527619b)
(br 96
(pk 6 13 0x5131d5acd7fac4b4788460a3c31589bf2afc9a1be6f370ee5f2c880f914b3fcd599f619b)
(br 164
(pk 4 10 0x4186f91fd9393e96449aff61)
(br 102
(pk 7 13 0x5106d69a898df3516b70d7fb0b6d528f2f3b089aa11be1f372fb96637c84764f908ddce46191aff2f9cd101b16cbe42591e7c47ac7a9aac256899983edcb01b75136173968f2115b279f6f)
(pk 7 15 0xac8aff18876cde6f41ff5883fec0ed4410738986c7c8baff2f9bbcc1bfd43e424b6c425121ea8bfc4f9054456591e54a3fa699cbdb842db26b14793e3921a28a060e47979c81b35b35567478aff9140c8b3))))))
(br 190
(pk 6 13 0x3310c82f54dffc52334733dc8fd96f9b74bd952eec8423b9fa643940624e6c42fdf59c4833512eef3b9eb67fd41b)
(br 182
(pk 7 17 0xb0bfee9268a8df06dff89cafc6610b6cdd1c9f1643533c77d98fc58d50950a28d2474d0cc65c90f3eeb064a5378cc52172ff5228dbe32092f213567fdb61cbdf26a2e38e3189726ff3e525687f14896b33548ca8e7e67145995b8458f8d976d5a457122fec57fa5ddf5)
(br 171
(pk 7 14 0x74c9a63155537e2a5cbc239be2b897ddc52ec32e42d2e6f95474d598a29761bc933736265168e6a5e451be4a897b91b88f8cdf4ba897b743117b785a5eb5d9f8df27d452edd2896eb21)
(pk 6 15 0x8a337f19b7db712f8362fb6c841b2fb386ebee2425e771cb17c9c1c194d5b61fb16e0d9396e3d32f05a2ba5b62b4bafcbc8834822f3da914a1cdde68368fdd3f)))))))))))))))))))))
(vacT 195)))
(vacT 123)))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, true), (179, true)] (rootF 4) :=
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
(brp 179
(up (br 93
(br 102
(pk 7 19 0x7ff98d67f3a051c22413fb1b6f3828cd2aafce777ed0e63e55228f7a028c6f77333405704cd2a9bc02bd637d2837f5ad8d4ae7d7b2ca573f25b23bdb27e55b618cab1cb1f87fee2e8f72c7ef6d51c5de7b3e79ef199a1671617d0500a736e0637019524bdd926162eba99b6453364cf0b689f9)
(br 99
(pk 6 17 0x9df3c44ef7cf112a482ef98b6c169f4926b6cc6c1b6d824e05a770b7cf3e9bdd5debd5535735f8e66a989f3ce35d414457ef636d3b1fdc637b8b584d6c9791580db26abf2a1f)
(br 95
(pk 6 12 0xd72c54d5b237fd3eba8bd6bbc9a9f5d71c6b0506c6bf8058cb08deb969da9bf386c8b5cec6e92cfa8eead5820593eb9bb18cddad57ff3)
(br 101
(pk 7 18 0x1b8831821206c6e78ddc18746327754f220ba4b65e473c020d16c536d116e18d52fcc734d093e975d2d4f540266939e3ebaa626e739de0eb824b791505d73c1dfcbcdf08e66e6c9f86962539fb59af7739ae7b934e785934bce793b9c7553f897b888f722aa66bdafcd71f)
(br 174
(pk 6 14 0x73b54702a15fcd70997b518f9c0698b73d09d0ad57e06a1ffabbab4b6e6f15365d4cdaffcfe1f093139f556b8b6494754f6ebf77910fa2a6687f1ba82a0e2eb57bb5ffed)
(br 182
(br 105
(pk 7 17 0x169cca857ddbd6b243e668493e3054927ad0e63ebdbdc900818e779e0126eb8d7e72697f486bd2ba47ea57152439af554aee91525cf0089f1fcc5e1799a7c23eb67e66c68e1c77eb9cc731741ed0dae7964feffa7beef738e092061f7b9ce013e83bdff)
(pk 7 15 0x11b550fe583a36a3a83a5a0ce2b0e89c3393cf7d40e19c9e41067ea060f8e73a3b64667d7119bb46fc22715e72d39b53f4ef5adc1240a2a85f3941bf93fe89dfd8ed63e9345a7403d20731a7d6cb08a9399837e641d11b663f3aae73eba8a646f4c5d056bae19b88b8ed7238057e3573b5cfbfc5708d40a1fdb57))
(br 105
(br 110
(pk 6 11 0x1d53a92b985aea25a84f043ef70f7cd49cb668480aa53796c6169d070fed337df9c0157e1f83aa911e724af6ef)
(br 94
(pk 5 7 0x3683a951b7538bbc1ce7979f822abbeb097a7)
(br 90
(pk 5 10 0x19ddfef9ec5490bdaa7158a0cbc9378ac9c3f6b1ae5e3)
(br 86
(pk 6 10 0xac339a83871d7f7ce724a2df750648928886f2f0817ae5624cd63e7754e1f4569c15f3925f7fd)
(pk 7 15 0x17be63f15931353bfe60b077d8583e17305a3becbb99b1fccdfc11851cb3eb198d1b270731bef3867f3630cfc139fb86f1f3073519dce83a9d6cb1f82852bb9a83a585be96bd8a924570441cb477d84e8519d576b8550ad5cf842461354e9d506f72dde5304f3e966a1799e5e17359858942fcc2c4e1626a427e6fb3f1f67347d3827361165ee5edfd)))))
(br 100
(pk 4 10 0x1ae9d25677789d1daafc06fe35b1fed)
(br 110
(pk 7 18 0x1ec0ab4c1122987bf444b0719f555715f87c0e16a622e9983920c116b3531c21e0f65b841d540efd2af04704b73750fae09ccb31bb5a94a0b42f3ab4d34e730718d3cf6c831afb4e96fb855705beb82a57e9ccc6edd7)
(pk 7 16 0x77ad658aaeffd243e924e0e3aa03e1258cf9e9d2c2714c63a2daaa1d22ded70513852167d3351d3eb81675c0b4e85d707c3fa6f073f5cbc025d5c0bfd4289dfa85c2121bae7e13eb978167db8ec93eb829beb40e1640bec6c9399bae7ee70535eae5a178c0a5773e83d7fd3343825aeefa4ed6abf))))))))))
(br 95
(br 102
(br 185
(pk 5 12 0x1edcf9196ea66996c8a63f1aabd611baae609aaf619028adad87c7ee617)
(br 118
(pk 2 2 0x1379)
(pk 7 15 0x14cfacc7eb58322ffc3d0145956aae7d1d9de2e7d35416fe3ab1f71fa6e6a6782c6ed19ae09a66f3d8afe794ac1630d5732a83bd06b3dd8d3d7b51c8ee6195573d4a370fb4d8ef433320285d419aa58ab4d55499da8e19c66098dce0f2a814c1f9e2b812a48d0147d5899351045335bd39a39e87a5757b52fd07ba8aff05dd7197775ad0810f2cfa0333575d70f9)))
(br 99
(pk 6 10 0x8961bceafd48cc84eedfc5d28ef38a467658ca75cec109c1e4d608582f180cc93b9dbfb806d9f98c155)
(br 186
(pk 6 14 0x1e82be701f9c60f9c1e736a2bfd5e96032731b82173349d7e44135ce73fd2de58c74d45c139feedd7086b39e85a533050bc26685df42be64975cc15e87d9)
(br 96
(pk 5 13 0x35d02bd5f96bb8bf2f0be78dad79cc1110ed7a5b71b4dda8ac457ff3)
(br 90
(br 92
(pk 5 12 0x2e949c14de320e73630c8885e36ebf6d)
(br 87
(pk 6 12 0xf715a36dc1b9915ff0cc3c47f42bf73d8d49f8cb0735b9926b68ac1c4439ada0ec6dc5607e427162785b41d8dd8169c145d7fd7)
(pk 7 14 0x81636e76bd2f4c6a2764c60cb5742e8546d44ca71d89d7e662cc9342d7a02b181abbb4051942871d24947b39ac67332dd7a47c85b1eb8f9e226bfea949a0bb2190c9affa5938649a5a43a35f9637f2f5e76b509c5a04149a6f13abad4657ec1)))
(br 87
(br 105
(pk 7 14 0x1fac632337084402fd029aba43c0539ebd05dc1c1be6306b4f1cd31af7df35f8161d1dbaaba031913bf5fd419f60322ef18f2314bf4061fc9d243a4ffe1d94deffe9d2fe0594ddbdffdf203da160c8cfa77f95dfd39e03a50fadab6a5fe3827d76017babbfa03660b37935d2ff01c155d14a5bc83bbfd018e96680df3c9f193)
(pk 6 10 0x70b9fbfd4a197eb066f1f6c68612629fe9efa433dafebd19a51f535982c1af40a1a585b82e93f5d217ff08aa7))
(br 92
(pk 5 9 0xecbc6c2a53ec060b09871927d963379d76b5)
(br 82
(pk 5 9 0xb3a88a2b985f3db24c5a04142d8c9d5d6abf)
(br 111
(pk 6 12 0x6452164cfb39ebaf4779cf5c0575c7b42c9a29190d2700bae0a629294fb755eaba4c146764161316aeb715054f844e79eeaeefa1d0b1e7ebbaabac6ff)
(br 105
(br 182
(pk 6 14 0x2317ba7552aeff019cf0cc33177dcf39c77f035ade538b05268f264ef18cc537907268bfd)
(pk 7 17 0x138fe1e22279da1ba658eaa24e1fff4a27668c403ccd4a457a5815f19fd3fb97ac611f33a0b336d75fec6ae98c5f907032585cfecfdf0177af1c0ba91051eebd575d7ca687acadba7c93b9e014b5997fc6633f994e06273b2b60aefb95b7fa53cf00a73aabb52649b843b2c660e4e2d5d199105fd))
(pk 7 22 0x17b8c524954a398d775018aed1161fd14a95cf098a666153f3fa85daea2517d4e73018db5d4939f3e88cf69f7fbae730eabe7a739818524d816305c52667cf7b223aa237af5873c66bb18f59bd8f68389c8fe89d7a73038d63edb2c62263731f6c62b00fea04fd2699a2b5ebf9cc0e1d05efc7e9cff9fdb37a3981888f9e9de4efaa07060dffabd2c9a9da505)))))))))))
(br 199
(br 102
(br 185
(pk 5 13 0x163085c2bb3e4f5acccc95b8c632d24cde71ceb8ebfa3b1977ad9)
(br 118
(pk 3 6 0x16ad637e93bd)
(br 122
(pk 7 15 0xb934770a57e3139b73d0761743a736e0eea5fe2c8ceb49ed1daf4bf73af4b4e68e5ac06736eaee15dc3199e5a7ba881ed7571399f8a29d75713eb1b9ce6dcaa547ad4a2a2897969cdbfcf)
(br 195
(pk 5 13 0x21afacc286be9ad654cd32c1ad0e8c4a1dd6b767b15b190e867815139b7)
(br 200
(pk 6 12 0xc9dad678d5ac7f840cea646bb34cd70ff1580085ce669bde1ac3b7bb9eb59a7b51dbbfde854ed0e6d7fa3afcf4cc7e2b81)
(br 180
(pk 7 16 0x2cad618d33d99f42e31a7d0b9e867b30ba831f5ad8ce310b96b710ea899ef74ead2e79a6b5b1a3bfde8c8ca53835b36e23b1a69835fe8ec682477ac7022f502a9fe588811dd62c6ad6deb4516339b53f)
(pk 6 14 0x3f76b59a99abd1ac096b3344fbd1ce0433afc2eb1d46cb49a8fce69d5f85cb640ddc1e97a175addf3fb876cc2e05ddd5d6b19f7a35338104d7bcfeffc5a4dd3b7a66c7)))))))
(br 186
(br 121
(pk 5 9 0xe7eb93cc2dac64f06f39b41ec243717cf31baf393c9)
(br 100
(pk 4 10 0x388b0b6a9491593ad57e4d)
(br 141
(pk 3 6 0x18dd7692222b)
(br 111
(pk 7 18 0x178ee6081667ae60feb06678e7b71b96921ed4583fdd9077305cc7eb64b71c61affa599ed92f6339b89e8cf399aec6e95160ff415974e6bfdd760c74d8f5db87db06bbad6dcb4cd27687a6091236c8686cf4dc4b4e16710737246b9b80859272246aefe81c5ece1)
(pk 7 14 0x308ac3330d69cf2d7cfae159afce4f00be7fa5803715ad9a957719a8fcf079b41f081db45a21d63407aeaeba9ef9c730baba669e481db1893be784336f57cfd73983c5741ef9eebafce4f249858be626a2593a7e3)))))
(br 105
(br 182
(br 195
(pk 6 14 0x19f39eaa50949e00176cee432f9dd4e64f2c89de7cae7b0597f39cc1dc6d23a8594eb314a593b0b1699a77cfd3)
(br 110
(pk 6 16 0x10d676f54d58cf3cbd83e731fbe8e2bac677ce6a7b513992009cdd465ee8e9c12bd5f96b4a75d476259aba0373e1f192389510f2f46a4ed0d)
(br 106
(pk 5 8 0x7d752ce7d757d8c962bf4759cb23bdc7b2cd3568727)
(br 98
(pk 6 12 0x72f5449e506f1a2a2c9ceec675a33f7da51279cc3cdac2712b507b75b37b9f398395745714aeb5eb9db35f9ee75b08dc2e252c8dbaa7)
(pk 7 18 0xad151572f3b1e968dba8644f661714a36eb5b8577471bdf33dcc9cc5a47cccd2eace90c1e5175e7f5ced5d190d1d2f7739ccedbc93bfccfb5ad67da0b2f73b0ecba50be7c8e1f84756617510529d21b9fd7164ec612fdce6bb865775f9cdd4f7d98cfdce777b6b419dce0edaae9524bba380d075ec77399bdc19b894597bed5dc903)))))
(br 198
(pk 6 15 0x10eb2b9ec9e13d790fe796b087723e7fe1afce4ff5427a0464e791dad1c9c2591d67611913f8a633a7d0bcb3e8916b5516d)
(br 180
(pk 7 15 0x2e733eba944e6bd309db783bc8d67675af995a4571e993bb58bc0e0159d6b069d85c3364ee008b21db35ed9cf461660ff7e70bc04e6d7f8ccbd1adf30cd5bae7617e7093b4f13a8743d33379cf8c42faebf6a333b00dace7fffa5acfb2f6ce32b12d62b29eb5a3dea1ac64fb3d5f8014eb9cbfa5fccf6b8cb)
(br 185
(pk 5 9 0x9192f39e5b9f33086c69d6b85c2d0cfb3ba79ecbe7)
(br 195
(pk 6 15 0x6b88c4fb7bea29d25f33b2a606727767ff0fe713bce732f6570eea23d4b2e29e581d321ad753766f6b8b393b3ade738bf7e68e58732c1c902cb48da753f9cce1)
(br 190
(br 204
(pk 5 10 0x3231eeb9da941fce2cf83c666a1a408d23de7fe2941e583bdc734fb56f3ba9a924f)
(pk 7 17 0x35c9e5efe07aeff4acba6f70b8f49e43a1777fc07ebbe61fb586787ac8d3b077fafe9466a527b7f39ae735ac2183c2cebfebf9fcb4ac8bb53fc72ca9a04e699efe1cd3cfd5fbf87becf9bddce9d5f8b47b4a0595e9bc2e5839625f7277f8e1d90c67f15f9ccbad241e9600c5a9d982c8f1ab5eba7009cda8164fceecbd3a1739a799))
(pk 6 11 0x7b622d23bd9c1e03ce69f4771e90c0f034e07abd2dfc062a4c704f8d378f6f7219e87afe5e0d0b2b4d9cd32ce59c65ee171eff0d7187c66d7ce646330d0b23b87)))))))
(br 91
(pk 0 0 0x0)
(br 121
(pk 4 9 0x9b89cd4a586760c54c1)
(br 101
(br 185
(pk 3 5 0x4eafc64b27)
(br 200
(pk 6 18 0x2e1d2f3ce7a74927364e64e5846d62cc926979f464e62c3f5da82a7361164b64e79ee9e38d53a9ee73644ccc380ac70b9cd7e4c9148ced)
(br 154
(pk 3 6 0x74f5c54bd1b47)
(br 87
(pk 4 9 0x67963233dec2ed58d5715)
(pk 7 17 0x4e9cf528fb40d8aa426d360d672c7323663399666fd19ce9314a96380bf9f5dcb075a75dd42e0c8fa4c53ae2d430e99625d72bce8c1feb9b51fa6f528a75ce63a8babdee22468629551d32d39a0c7c23ddaeaa35dfdfaa5192f7db9f5fa3a75a80bebb5ad0b4b9ecd2beb73ebf7b97a74faeb84241f6e79cc2ea543ae9d7fd096320c75f9fa64bda2f28e574f)))))
(br 111
(br 81
(pk 4 6 0x73924e8e2a738a8669ce77f483)
(br 85
(pk 7 12 0x11dd223964d6dab831a91293aee5f388e491c1cb73c7f7147249df5bc00a3b7aa5672382eaeb7e1090f9ebf4dc4b470d4336a95fdf355c1a19a7ddafe7f39e1f7692ded955c98a52db384e68d15)
(pk 7 15 0x138bd69366747119f176ae12de170b175d51a0913fd0596f278e39f2dc5442d84098a5b33ad8b7fac6175269ebce8704ccf5c1c649c3431d9f1eeb99ac22592745e4c67c4a88eeb8249baf44b0bede9)))
(pk 5 11 0x98bb3a0d379273e4d7cf55d54737acc4ee4e3f49caa732d47e79cf411d04355251ae1d2d))))))))
(br 195
(br 102
(pk 7 15 0x7e71123e7ce19db8e740ff470ce0a3235289fed50b75059ba36e24ff263f42bd840ff6d6c88963f698ba3f9bf516b33c3edc5d87a77f8928f64f739cdb9bc6e73468fc900a4c082ab9ff6a9fdd2b11cc4c19eddf74f3b70f32585ece1)
(br 190
(pk 7 14 0x3d8ea125b0ee0e8daab8882e28da749e2eb542a8bad53b6f8ed704b8a74b46cbdb8028c935ae587802cb27d80463bfd6b6b90a5e9d98cee7e879ecb21d24710f330b7835dacc8b5816a64e9d13fcb603d09912bb2f2ea69d4fe702f05156c9bfa7ae092a65a15c43c4ee29d2697aee771dbafc60c2dbc541c149abf5520843ae99685710fe743)
(br 194
(pk 7 16 0x79e2b2ced7e33515c667a3dddc0727a9c6d45b89ca8a24174d7eef0f92503c537e88aa8d33df397fc34cccb04814b8ea3ae0156b6c9d9cc22efa7700a5e7b77ff3b6cd4cfeaa58ecf62787c9ed677b9ffa36a2dd7ed5428467406f5a5506c9dccffb68776c87b5d1b4e93)
(br 198
(pk 6 10 0x4c4e164e66a782b99a890db8760b3db3b8299aaa189c59edfc533985baad29d6a9da0c7)
(br 202
(pk 6 17 0x40ff37068c9d879b3ae36c737b48de2b86e32bf0f3d054cf50941bfdfa1fce5a14483d2689eb3ea5b5b76c9f88f832f6c9393)
(pk 7 15 0x470cde690689475c27ac547252734dbafc44410ce555fb5c375fa88dd7e4184ad7fefd3657ed5698783d105aaef3b15832e752ff477cd45bafc3d15decb07b512c4f0393e6b6b8835125bb64fc494aa2d0fb640f755f88e33b7437386aff0754c3ee7413b1d639797e4f7393abf41245ebfd9291c5de1e1ec3de69057e583a75a62e93))))))
(br 102
(br 185
(br 100
(pk 3 3 0x7d242ef9)
(pk 7 18 0x3c4a5e73cf4b056a7739d71d24a3e5890bbda620cf2d0f88613b96f3ee008ca74fa1f733340b43e4f3d6733258e72785dde7e9912812c2d3a73f3fd1c1eb2db9ccab8ef40caa87c8ead35b2b24693c536e2e3eb085c3e242d235b9554ee8fee2afce0aef65ba87543ebb9edee5baf9053bc12aea74e7ee2e9eddffdaa7b9ee29f93376477a627324cd793f))
(br 118
(pk 4 7 0xf498166f406ea757101b31ee1)
(br 106
(pk 4 7 0x3b859263e8fa1f5a5b96471575f2ad)
(br 100
(pk 5 12 0x1843b0be1308864f3f099f47376f175779cd45b922b35)
(br 186
(pk 6 15 0x14dcef73d5a439ed4e676ef243e2ee1e85d7a864fe71cc02bbb510c9293cd439eb591a6a7b052d3a8d9cc975c22b79)
(br 90
(pk 6 17 0x15d3737a3f11b6d6bb9333049bed0cf0ee0d408cbddb44f0a888e63709821fbd12cc0552b91cb43e336b15965e8c80d0aaeba81733398b216a5effdd76f9)
(br 202
(pk 7 15 0x1de4697bdcd4e6c23983d5adeedd1cd34ead384514b2f76eb4a75dfb48d866d69d6d0c6859768d86b6bc2dc57ce0d53b854186342c9eedfe0c8c6808d51c14f4e735b5b715c0960bba9f5919aa398d33c90528b24ed0693)
(br 82
(pk 4 8 0x1c6a0416dfb53981efb4ea3e1)
(br 190
(br 120
(pk 5 11 0x6604829d84b799aaa186f7a9d0b0b8049794f750b74ce68203)
(br 110
(pk 7 13 0x1ec8d35b0f1e3a7d19f7a8105b7e46db9cd891b53d1f6732f50241b4a74346c747b7a79811a424a736e4251eed3e8c8d4ab596bbb6c0816bdcf482356b6732d1aaeba921f4f4dd3a566f502f2aebafe81f190f7baf41bcb46b6abaea493)
(pk 6 14 0xaf75ac5adf673dd2011f50d6ecd42c9e8098face62caee6c621ed4168ca187cbdce9d0ba79a616ed37a5ad62f233021e94b6b10c74dce494b6d3df70b2bb85b5d275cc9)))
(pk 7 15 0x3bd6b506bb9eecc3353a9e412abbc557b9f5d960533d33165ee13ceddf7a0b8060414f253ef39a6f705cfa14d8d34dee16ed21a34d451a58016f0eea505c4c34ef695c131641a248c7b23a0a6f705cfa027a6b6e68e48d0269b1a587b9eb9a6985d0eef739be5d55dfdfe1de4af42e634ef7658583dd407e4831c7789237dbbed))))))))))
(br 99
(br 185
(pk 6 16 0x3eba9cfbd85998a7dd7e07d79848d44abf6f592700625b5b9822ac6160a0e552d80e712db779af7ce167d17a74cba9849ca9d49256d8e9eef05f1c640a73f24e5d)
(br 100
(pk 5 13 0x48a2eaef37926ad92f638e07574ef28bddb937fda7527f21b924ed93f)
(br 85
(pk 7 13 0xb510e6beb0509e883a081ebd73ef22f39815055639074bdbbbc60c57ee2ebbce98a6c18ad7a1f0660fe98a65bc8498dff696fdc0eef7b6fce5177d74320cbdaba2e9cd4741212ae8aff83a8e82b5)
(br 105
(pk 7 17 0x138c989f1d750519afacfd27a993f9c3e3683929d79000e12d0af2ef5749e62beb6d4f0fb980fbf82bc4a29710777f3bd81c3eaba487c149e8859e44870b13b4253ba476663b7fda5bf7)
(pk 7 18 0x1473bd38d033169c4b8b060a3360e105895105dbfc731cc98f7e8979cef4e34ecf2060fbfdc41d7a1d554b6e2e9a744e2d7ad61d731c6ba9cdb2f638df73b37e11fcb0e9967d27bd6f74ee226b9f77d289f2b871a87414e6ef27930d04f73875ee175ef84874e34ec1ef72ce7ddfe76c71c4821ff74c50e8ba6aef51bf)))))
(br 96
(br 185
(pk 6 14 0x73ef58d543ebf35cdd7e9a5939826bfcc164e79e016cb19cfa74ddb2e785ba84e7343a5998a686ab1ccf6b8285bbdae7ee7)
(br 180
(pk 7 18 0x54df45d7b9aefd7bab45dde7ccec73aba4cecdd99f0f9cffaf98be30f73b20e1510bb9e5e353bf987ccf37b9d7e0f4fb73ebe31d9b83985d7829d9e7cfad4ae1f1d9baf4058cbd738175ff8ef0d555df4aee7d733cecde1f2f54affd8eb4b)
(br 100
(pk 4 6 0xd727b27f272f6abf37)
(br 186
(pk 4 8 0x7ea628dbc85c9a0024e5b5019dbcb7)
(br 182
(pk 7 17 0xafd13ab5b8044e609f57eaa4d60b759af655d0e617d7473051b755753839fe96053055a02d44fce752f1616dd3c17752f15d6c99b8a36175537008b54ad45e2daea537aff9c0ba9a1b9f5645d4f3eff39f330f4bcb3a9dff41)
(pk 7 17 0x115d7713b9f74ce62c9b2fd73ce7c0473cfb73e7a5b9c2e2ee012ce6fa3f4b4d0d474cad80afd7378cc9d5a486f73f4d337de83cbd9753049e38012f73c6bf333dee761e340941e3d2daa39da76e0307aa5baeb805aafc3e6e273a96c21d2dd433ebcaebab8aa805aafc2dd483ad43e9acbd7d4f1cd0414388b402d75537a95fad79dee2d26e5bab8ceff))))))
(br 185
(br 207
(pk 7 16 0x15319aea69b658daebd1cc39ee5afd56382cbd3349d2571a99e5c4275c74b09d0a5be42e97dc7fcedc0b6ee6667d715f859ae53275faacc40a80c73dee0a66b1995d7e93b86696d4ff6fcef637ef)
(br 105
(br 186
(pk 6 15 0x35c1dc2c9204a7bbc531dc52c3fa120612f666bc89e29bbdae2933c49ef180b310b7573)
(br 106
(pk 5 11 0x748b6bd14fc89138fe0a67bce4e2e0e5a3a78f6f29def1389ed72cd3ad)
(br 98
(pk 6 14 0x1e4542e529992424617d71e6b4533093b3336a603d4c490554b096da8e669cd3dde00b96c9ecf2cfa9d0199af3ceef39ff)
(br 110
(pk 7 15 0x1e43128946afccd7127f73d85c2c5a66bcd28da2e164e1a41ef3ee716575fbabd96d3a0b8ccb1e4b63985e773aa8d4eab226a479564cd1a42c1c4d48e6fa16e77085ee69ac2e1f09496629e3c839a6b389717bef)
(pk 7 14 0x557814052312f32165e13e041a64f2de2bce331772d6571496c3298a7d6a39f356a3b69d5177072dd5cc079bc0a7cd69029cd2d9d527960f45f699f3bbc903865311273175b6573d991217e74eef03)))))
(pk 6 16 0x1629ff3a5d5de0b39b645229afd78e69eef4e9397fef7a6082e75b24e173aa1ccb75556b82c7)))
(br 87
(br 100
(pk 5 10 0x271592501affc8e99d9edeedc178ff0b74e27c75a11bda4d2700b707a57f)
(br 90
(br 106
(pk 4 9 0xbd05def87d7e2f6f97527)
(br 94
(pk 4 10 0x184cc1c9e7b24da0fe40e66cf6e2b)
(br 110
(pk 6 12 0x36abb846e33c48c866b57b87ad7846a1bc8e8b84fbed2c574dedd7eea5507f2096d075e9ecb1ed7aaeba83f9137619992f46c58850f75575aa701db414cfd7)
(br 141
(pk 3 4 0xb99bdc9)
(br 105
(pk 7 16 0x2c0950bfa32aeba9bc1693f7b96eb843f0e0b1937af55d75c29c093f1dad25e1fd1d53a360e18d2ff59bec16259b9a0b357b81d5b749246dd5381dfaced60587613dbdc2d85d7f4658d35deaf4983279ae0217e356b6f2633279a85cc216a8333d5d1f8bbddef9266ed06a2916668dabaea9f083f9)
(pk 6 17 0xc6b77fa658bae90b9a627aee16d0b338d829bc6f3cf15be65a17e41fa2e9d16a0ccf68fce960ccf8ad64bc87))))))
(br 105
(br 84
(pk 7 16 0x506b5aeef7da660ff082ef7f6fccbc979067ae67fcd5d1f67799af4bdbfa010f55f6489ff5e5bc19dfa4e5e0179032f4383df39b84b6785ead89871cd790706bd8489d191385e7fb8d5b4170f9eaf404eaf26a253ff)
(br 110
(pk 7 17 0xb9a6234174f1418b879a643a2b666d063fb4c8d99f1906af41c664f54dd85ca9bc69f63cf43279ee105c3ede58cd1f62e0e0b8857d80d5d75050ee0f87c8016680cec981e2b66ff2266d07246254efb8f2261644b09e7960d7b3d55acf6663342f91d99a9e5e37b511aa99ab89edee4a7)
(br 94
(pk 4 8 0xf1a8d610ebef69ec93ce30713cf6cf)
(br 86
(pk 6 11 0xfb506661f666adfcc874e684ad2cc35cd5bc4becf3f0a7199a938939a1deb83c4ed5efe8ad9aba5ef8c2b7f31eba4bdc65eb1fe87)
(pk 7 15 0xfc5cd31d8ffdc6b83cd59967cede62be130870f3ddde8d41dec5619fe9f4adbd51023d19dafb06bfa875f66fc2f9813cb757de1bb920ada12995ef92787ab3e2cef73d755eb5fcaee3fdb8c1f8bb09a67b075e8581e2ebb9ed85ee7648f12867dee7be9c64c3d08d2dd59bc83d7d9ab5cf64a73e63f1bd02cc73465ee7b0e1359f683f7de10d)))))
(br 85
(pk 6 13 0x19c6d5749df68d6def9b192198c2599997124387d1744b060a0e2738b180886b33c17062b7da83fe3cf7cc2433ffe940efebd615293f9)
(pk 7 16 0x2e1e78b18e85c5dc3fa165f8c567aa3f3310bfa332d6e6977cb3f4cf5acff08fb0ba95d2005f61900abb4a009fa36662e93b427fd6df22b051bc0092a50518c66553ec157bfae200d2c3a07d96c7fae2a5057cd7b0271ac18704e39bfa7ed65c44f083902e3b7c69c50e8ba173f7683aa85b3c2de45e9ef583fe794475e250b219ebd7da94cdfe0d7b)))))
(br 84
(br 110
(pk 6 12 0x6d473047330b3c60872ab6455a8c9d8d449d838cb71849db978f80ebcea79eaa71a2dd7)
(br 98
(br 154
(pk 4 9 0x9470904a36d4148d7bb735cfcc1)
(br 104
(pk 4 8 0x1d9be125e5b2350e05)
(br 174
(pk 5 9 0xefd71e9ec7b1850c0aeceabddbafc78d77ebbab63a76bfd9)
(pk 7 18 0xbeb9dad28e6bad626768e4cf9e9821d20ad4aa2d77ec80c10c0adcaa35cf7074e6815eb06d57e412c12d7645f96ccd935008823c6e67d1b6a550539f4d072fd9933044d68574af75c332dbfcf08d737568d6d6712931a85d3a8de10dcbcf3e7d6fb0047e0635defab4cfc684bdc99aef73b3df6f6b1abed7e5ed))))
(br 94
(pk 6 13 0x902eba149a6799afdb23213ccde5b9ae543e13b7c180708ef6e6ba3d69df5d1bb5caed07)
(br 160
(pk 4 10 0xf9bbbe5b0b27550ae9056aef)
(br 180
(pk 6 14 0x1359bcbd2f17509191b0e9250ce5539e11a7e73dcfaee5a1851b16d5ef829cc029339b0badec7288ea8baee1d9cc148d2f4f77bdf6e208995)
(br 190
(pk 7 14 0x135ac9e7db75e993047e8e004b09da9ce38b58f4fb306d49eccf968edc56b7755f9f921c5e78ba17d719d90b235ee608151c3773e6a9d56afcb1f92d96f15a253afdb2127e0ba695)
(pk 7 12 0x9f61742e0a1747e176f1bc6448bdf69c1f9f789180895c5cfb5ba50216a29d8d8bf9fd904d020a325413774ea147a2a8dba826bb8b0b92d5dedc12d9710ba7b0f73e4c39f264de87b24ee1e2c9c524ece13d1304279d9a936f37005a24e017526f4beee0f45291d371526a9b126c7)))))))
(br 81
(br 110
(pk 7 13 0xe6ddddf5100a2d5fe8e85cec231052f0bb78742353a0edc7c0e250e87ced7fde2f0b8c82ea24f0e87ced04431eb2d019c69daa89ac8c42e1624259e558746e5a0a122c1dde2d38d609d57b5)
(br 85
(pk 6 16 0x11c61077be8d9647e2170a9bc4a668294d1b2341d453ddedc3e21bbeba03bc938b12afc9d8496cb78b8e125edca265df7a0baa26699fb26e0285d0e6e484c091aae88d5776b5)
(pk 7 18 0x3bd7adcde2b195f8059c2daef50659f50eba82ccdb48d754f77bb5103b50bf76e49440ad1d13b22f0b8b5e8bd6b6b00a66d4cffd0189e0f54dee6a4a7204497e0f0182ba4ec276a2b019d906755ac7bb68ce874d49092a4d6a26a2a1c512892173349a5e9ef206dc0371a147649c4c3a71a68e82dec7)))
(br 105
(br 110
(pk 7 15 0x2f4485c8d19a46af53defbbc64325e3fb41934ef5693bc643c343e85c056af777edf221d169453dde760300cc87f683804987512d4062b055ea70599e16178741492af448b4135cc42e531f40217122d6a4d63e0a16bd1b4ea7e1)
(br 190
(br 183
(pk 6 13 0x6f2baea33335a8e239f5d65906a7753053994cda4c5530b9a96eb5a5e8da749053172733790317a599838cae2e2f882d074cd05299b44d3f33f997a369d79fd)
(pk 7 13 0xb58b5a1dfd0f3780381fd6c556b249c4eeb531c2c4dc42e474525df5750b5a7e834269685095dfad019f84c41ffa580fc8585b895e34e68cc9ace1bcb0bba9e783ed68e74a38b56b05b5a8e2c915d1d38052dd6ee488755a5a145e9cde0056b8ef5479e8e1eda4c17aecc3c6829bc33ba5eaa742bec57f41666ea2a9fcb5))
(br 154
(pk 6 14 0x1e582bba9770facce617334a6b484cbd1bad16b132d77431bccf3f156a031cd358f3c032183c55f45a04900c7)
(br 182
(br 98
(pk 5 9 0xcd3aef1510e9a9fa4ee3d332cefc60baba2a050bef7b9d88d2f565445a7ed)
(pk 7 14 0x4f2fbd6f1eb13cd416d6ef3a65df78d3ec665df2c75cff99de54660593f33278a8728327a89eccdeb0b455efbbdbeb4170f6b4963b3ad977c7be7c5434d70e9d7bf48f5804fb006d66bbad687ac9e2a499af2b4abb673cad2ea27e61e7a3807bc25eebd79e933474929e6987c61b41d4638fc74c71648f777b99920103))
(br 94
(pk 3 3 0x13c39b49)
(br 200
(pk 5 13 0x247464d6dee0e19506bd399dab41d15def6b23b6bdc1cf4477cdf5ef77368a5520e3d3f)
(pk 7 17 0x6b93dee3c992b55a464af9a18cde79f5a74749e166ce10dabbec43bb3825abbcf4b1b4dac1656907779fd5691a4fa93c9efdcd32c6300a15a93c5a402d5de4fb586bae29f27e7791af706bd2643d6f7ccf26a19c510bf4bddf325695ee31a93de47cc0afa635f626ba6f9de805d716bdcedde26d65e91beffe8485eb4b07a295accd6a7ebbed)))))))
(br 121
(pk 5 12 0xf774c5ae7dea0428aa93dcf0084e4de49adbd4f2da2b0f0e7bd6012c3382ff75c14c1)
(br 91
(pk 0 0 0x0)
(br 90
(br 180
(pk 7 16 0x35c2c8d57fe5c5d46bb783f0509b782ca757700af49d1742ede3fc2d57eae864a920540a4c7032fc33847e679bc77eb9d20f6abf2ff403335740537b19624be4eabf574cffd1f6ef3cf2aeb8cff)
(br 110
(pk 7 14 0x10e9826a46db22d1c56678389ccf095758d0ac5c4626984978acb4f3093a2bfd14d7e82398accdb8e95b87414399384c4bcf2b60aaa3ec6f3325ef80cc177aba5a1f6bd77c3a2715bbcb4e655d719)
(br 141
(pk 5 10 0x2ea201335c5d4066f002037917337537e163)
(br 120
(pk 7 15 0x3a455a92577b89cc064e2c77a4a733dd44e658829ef4160ad30d71539924c9dbc33160a1e5effbd2779a968d96a7d9eb05d700ad4d9126a444aa48dea8ad06f773c26026fbd17a734e601152606c6e21c164e0a2a2d087fa66b8ba4f2fb10deb27d7018590e87b828b66b5ddcfd939b5c9ef416493b7e1)
(pk 7 15 0x2e4e589c9a24fc2dbc1795c337349c6469147642f7a6f778a82e6699b8bbd4459ccfc98522c1f82d134e36754e891605b8f4c9f3e8d85c661717e48dba8e78585f133e9a620ae90b173f1bd542dcc42beccc4d3f2dc2c6015d2609bccd9d611cd7ead6e933098b2732c2d5e90e815d25e24a5a484cb399f83f19920abd39c086bfe85ed2322fcb187)))))
(br 120
(br 190
(br 101
(pk 6 13 0x99f5d497902e4f49bce62c098b92d91a99ba9eee7807f458536b9ae01437ad546ad979275d499cd0405c1c14e65d4f1f6f28d99817175eed705b4a7)
(pk 7 15 0x13ba9d4fa4ec68092d979161a89fc42f027246398b51a13961e13bcf2f399efaff01743a4b6458280139bd656dee16b25b2f3ce6d42daa8f72725e5f7ae1ac0ff1e5b27b052febfa2a93d3ad75fba40c5246aa19d0e9ab5d3a1392f2fed97db782dd912e90195))
(br 154
(pk 6 10 0x34ff8ac15b5c15eb0e6a8bd51d59aee03260f057d849535c064f7b904547f01156c8e7905ee8107bec033cf00b5deb05bd)
(br 200
(pk 6 12 0x7349351582e7334ef405355eb8b796734c0a609aedea91f63a631a73b5ebde8677730541bddbc90f76f24c1031502e0a73778ded9332d41873056080ffb893)
(br 180
(br 110
(pk 4 6 0x1cef4874b5aa828bc160a1eebfa03)
(pk 7 17 0x4bc954d71816f22def35d7fd31b5cd4d7169f6b59ae55779cc5a5bcbddcfbd1f4d42e275796022a46b097d8a83ec926f20f2d1e4b8131dac589557dc164c05ae0a1afe5d71829e7c9a90fa5e017be4ddc1702def2f3ec4cd75ff43bcb79d73a67d16f38ef4241647d2d7779c613ae0a2b67015ae0e6e7de8ab5c903))
(pk 7 16 0x7e8b4dfd23989e9d168ce1d260a2a046f79eb3edcfa77f7a477fe969d313c6353ec175c553aa7973e7a0549af39e6fa0c41f71cff8cde4e7bbdcf968effd4e93af346694e99d067d93797bf487ac6779abfb196037a0deb5af58e2b92ef17a77c948054e8a926099b18ef4efe9cfc8193a2ebcd26f1)))))
(br 100
(pk 3 5 0x2d398c93f9)
(br 85
(pk 7 15 0x35b1f92d915bedf30fd4402f9b307a3f270833de348d248d677d8fdf3daef0e7bede718e63ec9b0be6633f096f35d8fc871474e64e35dc58c9d7a43a777d4757a0afb0152b977ddea0c5660ff)
(br 180
(pk 7 12 0x5519fd2bb925248cc3672f7d82e31d2f0d3610bfebbef4e3478d334fab3bedfa0a5bc9d30b82ec25e9cf7d9992f20be33998c057963fd7139c3a0cc97905398fb61bd810e2aaf492b19bccc009cd7afb37a832c0537f97eff)
(br 190
(pk 7 15 0x1fd49d2db3fa27b5b3364e62750afb6cbc6937f7c89dbc014bd525539af7f4de59e7f3e0053b643e659e7a17f59bc934ff5c7ede8fb41d198b874cf2a82771afb41db58ccc6808284e4c5b07f840be63f2f5ac157afdd7272f7f9ec9)
(br 160
(pk 7 13 0x2747da358c9cc13f9ad67d96b5e01bd0dec7627ed9cf4b1b2053d37934640bbdd9f9b1f93bcfb3cf193364ae2199371877a46c85ef58de446b3eff431ae9fd7164acde58ce7ae7e7e8add21cdde7b629d34c0bff5fd56f5d2c7e4f2bd713f81)
(pk 6 15 0x2633a3f3993bf8644bec09a36299eba5b2f54348fdf6e2668282e698fc27a5bcb48cd07a8961745931d3f30baa20b671fb3)))))))))))))))))))))))
(vacT 179))
(vacT 153))))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, true), (179, false), (201, false), (195, true)] (rootF 4) :=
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
(brp 179
(vacF 179)
(brp 201
(vacF 201)
(brp 195
(up (br 199
(br 177
(br 194
(pk 5 10 0xd2c4b6c39b7634084cf6a21dc69618ebf01b144f74261625bafdba7343)
(br 190
(pk 4 8 0x131df33752363b90ce3145d)
(br 198
(pk 6 9 0x51fe08e39c75cd33d84d16d4477375aedb0ce56064ac8644462ec53a93595ce626b2846862e93)
(pk 7 16 0x96e14c76d025069510ee11711b86b4c6da36ddba0ae39c73d9376963f5b6dc9a1611b88bbba26bfc705277ce6ea8ae914dc4f6e98345d1a498cc223b99ea2046011dd8c991c3c238adbb65ba5b4c06979ed144cb46f6e52fc06fffda393c7b716ee503b968f144c16d7eea221a8d89ed003bfb710d0fa9))))
(br 169
(pk 7 13 0xf22ac7742c1feeb49345896a907934ac5d0daea8b1dce62ee536ac4da249ab1ca6db491cb1dd12b9ed3915b6eb613629486845756ee9346ecc4cc9a563b9b49a1a26ce07bdc5fdd17deedda9273f048ee4e2d672ce0b58b766a907b29f85bfaceea4e6e9bb941e7e1bd3)
(br 171
(br 190
(pk 6 12 0x1b47635c7b368f453fdd19a8f5e3f5c4bf7764dd2f32bf17db22469ac5ee3f76732f6ee5)
(pk 7 16 0x4501c4aaec23a33b31fafd76355c60c9372f3b8e473ccdd15b6273cc4e3d7104a7e1ea2b643f2434bc24fd7ec1e8f3f6cbbdd10dba5eb134ccce61cccd246e5f6eac5fb163e51bbddbad9bf0345e3f3adee7b452a826e66f957e3af743f7bbb35d9a4ed09b33db6db172826121ef776736e7bb6a3cebdd6b97ff))
(br 180
(br 166
(pk 7 14 0x7b9fb70bb1c0b8e23738c9e854c9a3dd3ef0533acf5623ff72f85488cf5626e2577b913de502c67dcf648f7767b11098fc5af8765ac4ce503e76dd1e67b78a9131fe52ad732b5c06b18e7be767b2a45c0ff0d2a47e222c49ba65ddd)
(pk 6 10 0x57473d6311cdc9b74535e2fb74dcb1637f779454d4ca90ef95621a5fb742c133da999e2954ace1a0ed9bbc9aa584f7949))
(br 184
(pk 5 11 0x59782b33cb6ee24d0fe027603ae24d1597957e3f)
(br 181
(br 102
(pk 7 15 0x2a40f4b17567c483dfb54c70f41ea9fe4cd93f09079d71e26cb60f5dc7a1f8f7bb8fccd2fb7068a91319d6bb8be034d9db9aa98e01bfb135743cc9434ddc66b6de7fe28225a2b99189a3878351e6465f13371b)
(pk 6 12 0x1b7fb0574b22fb389cbc5e581a9b45b3aa63824584c56e7e0f5676e1184c726869bb8165ee20d12dc4ce712f3577f878b396d91fa3c112c73964e3757))
(br 173
(br 102
(pk 7 17 0x59ef1c2258e84d31dfc690f3c6469fd0ce1993624c046669d9e86715ac4b374dcee3bbc2d3b24341b971e6c268a24138aef4d97e3879fb33c8a1eef19934dd498c4aa4538f0eb14cbc2f88cee39bbdcb099d629c547e1)
(br 192
(pk 6 9 0x1243a4313ba12cb75f96335f827727fd1e0bf2301d48e968b84fd9144ea61a58536375f14c7)
(br 200
(pk 6 12 0x279dc1d7b71b84f58bdf3b6bb73258beb619cedbabf6c8f5ff6f2c24ecdb3ccdff96960c497b78aac6386e2c55de47fe4c1f9f)
(br 117
(pk 4 7 0xedafb67997890acbcb)
(br 204
(pk 5 9 0x8ae1dc5f8552588112bbc2d0c6767cf4986ebf2635d9a3d8cb22b198ad1eef0729)
(pk 7 16 0x1f3d77f5e9c432f2c483701434b2115e0772f3d7e8dced98d73d1a498865e521bb06bf08ddb65e1dc6d931a586c638ddae19f7984efd8a60ebcdb0a6bc3e5f38117f075e2f6dbdcb6e6db5e3d68475f9e85edd7eff6711cdd7e12c6efd5887db208daee72c1dfbc9d5c1e917f4b2f178594e39d33979effcb1ae59b97c76cafece292b))))))
(pk 7 14 0x1ce7a1a5aeb12dc47e24c18782a7ef832a66e22ef434b3b66b97410c8bdea6e2b12686c71531d837f3718cb2680bccb17e8c9341e23a941e79bf8ff5d5d3b1901dd3dc6efbbbc5d31bb8e16896e8d90d4dc7174549a448e0f07d61643b8694d9ebf7fe5))))))))
(br 193
(br 117
(pk 7 14 0x23bf93621878ff28c9fcbdb63f1aefebb898f66f6407d4bf6283c286485451f8784fb65f4727d4936884cea2495b7bb6c2322b8c84e51ffe804acbde5f07a98bb48eda45124342939d1389269a626078983a38fd0c8a4ebe4f4ee1)
(br 154
(pk 4 10 0x1841edb8a4cd308dee4f51)
(br 190
(pk 6 16 0x3cdb7fcad4d9955c3f05b1ebd8f6326fda15364bceec08db5ec532dbf5b63dff14cc1fbd90dfb3334f649e9dca12548466b6c9562db149e9d229a64f4e878bf696bc7)
(br 169
(pk 4 7 0x3dc0f54ed26a747e4f)
(br 177
(pk 6 13 0xd942bf816e38a9343e0f363fb6449e68e2a230f12baba02bf7120ac1a67fe4d39f398c4ebc5)
(br 176
(pk 5 10 0x22a6ca93199e44066d389e6399597ea43ca91e9edd314eee4547ec99e5)
(br 166
(br 87
(pk 6 15 0xc62449a4347b6cdb774cec19b5fa643dedc62fb1bdd9e3195760471e5621a3c0447b360da95743db4cf7b136f7022b1b72bfeff)
(br 180
(pk 6 12 0x16d7c1393ba3c1285b238cb2feac48871fe779454fdd531ed213d73f433b6e2ef3dd7438d49527b5fca40aa7fdae1e2a4debf3bf19ec93f43ccf7f575aef3)
(pk 7 16 0x630f4cc25624d0eea90d07a6f2c7191360f8fdee1191ca0e543882804ecf5b6a96311c3c34feff6b812635b2fd634de58e04794de0e55fdaef300101a3d3211c7816c7a233cc4d489abbfc3f28a90d4d83e3824060d26e52a63abb777b)))
(pk 3 6 0x8e38afcfc9a4b9f))))))))
(br 117
(br 187
(br 197
(pk 5 13 0x68778bb62da884669915ce2d847b50a0713a625b08ce20e8a13650d4c7f67e5e4f)
(br 183
(pk 5 12 0x1b59dc529d0f57e98b8e51b477d9dcb0742b8a7434bb8b2b2369b513f2f)
(br 87
(pk 5 9 0x2d36035690c484e8a1efdab459f827a5b3e1f8b46dc4861e1a1e65a15d479c52b)
(br 79
(pk 6 11 0x8a7981dc5b50aa28a6f0d1145b087d03b2033f679ffdb0ab883b69f8244ca25aaffc8a25c7693625d533c71fe5)
(br 122
(pk 3 5 0x56c7e0f053b)
(br 182
(pk 5 10 0xbc5aee00e2eddb114b1db2f8e862bb1536ea5e00dfb8a868571ca35c063dfd713f)
(pk 7 17 0x2907a74d34295b69b5528e1069b2d872b6454cfbfd1952b6434829451134c1e99f4e112b533e582a0306c515c082b06844f4b4293b15b4ada51f3f6e9877588adfa112f2b0ed80f5a5d7f4fdd92383d52e394db075a67e2c6d0a9d0cbc4dacfbf60346f5c3ee2119c51b2361fb27eba5fb718a47b6729b28aca0fa208cb6d3f)))))))
(br 169
(pk 7 16 0xfe322c8d8b575b3949c8503cb272b238b12292f938b6a99a607c06be76bb8b7b5ae1a65271345938828527217fb5c3cd30d5526c9c1ab3e9e2c514aa69b693140aba032b1dc481d150a69b686d9c4103c0f64ae98905160ebe2905bdb4e4f3f)
(br 119
(pk 5 9 0x3ac0626275c6c8bb63a14cb1e6d77950887)
(br 211
(pk 5 12 0x4eb29bc8dbbc5914d34291fe2a8f073b1390a1bae328b20c53f2f)
(br 91
(pk 6 13 0xe3d332e770cb15845216d714f4d1e0e239d1b60338a77a717680d6dcafd6bb64be14854e5f9e48c1df08a49d1eda0a61428989d1e0a296d771b)
(br 79
(pk 6 13 0x30c6dde69a147e1489baed1de0ee71fc6c4600b6dde1bc5286feef19ebae6b82976759e986042293da44e86efa9d506a635dd79dc2d948534c5e772210f2f1)
(br 115
(pk 7 15 0x2751b2711432f34c46c2377b650db68a4c17c6d3bb658865e75a16ee3ac2d36ef4e97ba6ebb627779fbb65e8a8d88a18787597ba7b7b434d0a11a71483a291dfdb45ed97868ef6c88d717789f9ad217b6eb41b53d5b4590d626816b44e8b41a1d758462221a1addf1b3f)
(br 121
(pk 7 16 0x410ee6f9407f3aba9b1fc1d1ea6118085823c39499d4ef7593d88acc2e9883208384626e27e0ad3b28fda61fa635cedb42504ee29ef8aea46c23167fb42bbb7b2ca4dc56d850fc8a476520db23fdb73e7703b6a147e1fab24e856dbeb38b682b8da141bc621253536774f)
(pk 6 15 0x593f3856055d4d80c4f4eac57719078a4d342958118b1ddead432140b8a0b1b14838689b8e8f568b1140ec8e9867c06058a39aaee100e522a362db5d3273f)))))))))
(br 169
(pk 7 16 0x4e99e3afcb269a616d707ce85ec91e5f2789dfd106fe667e83dfcb2793c75fb64ac278e16165b209549e60ff0d06fc9465b258a93835604b2091bfd5a012435d993c07802f4d983d1a64b8327af9cc96e7e4eb18276a368ffa0fd485f575fdb22a3682b724472d91a3da90d3f4be19cac5f190ee3a64b6434b066556d74ccd39af905364f2459fe5)
(br 102
(br 190
(br 120
(pk 7 15 0x15b2669dcb225ee5a8ebf60b26b626d23a4bf45be3ae2b481c75cd25fb7e8b54904fd8f49afd16664d0e2a742a44a290ded699b0ee9d0f01a41f3641d3cf169b92fda749b7bd8964ec58d8be58a76597e9773acd537aa6fe6e00aeef74324bc20ab49ec9df5)
(br 118
(pk 5 13 0x42893babb36850ee7e660fc92fea6993d3a8d936eb57)
(br 182
(pk 6 13 0x1bba90dfc6f4db8bf58207b6c536d0025a9877964532f3d8da743d7ecdcbe5f3658a9b4edfb01aba0f3993c0f0d29bfe17c3d1b7eca89b63455b6b49)
(br 122
(pk 7 15 0x191aa48220cbd15d67c16c9e5f0516a3cfcdeae8e29bfe2d07e2c5305169cdb85b78eb54c46c2520ac47fb628864f7f20a3e7413dd9edb8531fc54dc6c7b87fcedc0fdb63d54cd5f3699adfd41a5b5629d27a6cf76462f9ee2a6ceccdeb77)
(pk 7 13 0x1ee857546c5a40eb61e19cbe7ba367edc0d2aea6ce2ea9d3dcf6861ffb33feda0d29b46c9d608349f9ee4b27f4b25f60ab21e663f43a91ce3f0f57433298fd9e46d628febfa1edee3fe7014d56d9e6430ee6266b9a45f7dbf6ddd25f36588a6015ecfd8ffddb87a7ea04643c14cf50234ff2f8da74b)))))
(br 184
(pk 6 13 0x3b408231ba8e895e39fd0cbc66847d24d1b80a761187cdeeb6563f13dc423005c5effc1f4c57ee2467569011ce812a0ead20f3191a4e3a3cef753fd9)
(br 202
(br 182
(pk 6 13 0xa8db5f6319da71237fa6c25b4095371c0d730fd91aeef6295d76bf6bb9ed0a8db648aeb1d363ff7)
(br 180
(pk 7 16 0x5751ab4ba95d54c233d015c4baa7b16c5f014916057753d83deff8ed28bee71b91ae3de0aecf0d05306fbbbc441e07888f4c6bdf89ee5b1dcf74b203a75a67106094a53f8a03b86c575719d0f63685)
(br 187
(pk 6 16 0xee6b69bfe8fbb843e280d6ea8f7ed1b0f1526e38e2869b850323bad8035a12a2bdb250f4e837f9360f8e4f2cbc7ee369b3f)
(pk 7 15 0x3416fe875b1e959d75903cc46447e57fb7ec6c1a53620f4d9dd310cc899eaeba8681dc343e7443389cc74c46861f0a59f1121a3638ff1597c71d406b473d325472f0cd6ef87db819964bdfbfe5f478da2960463d6c91ecd88adc5666c7b9dce644fc8b773f67ad8447e8fcee29a386803a1e9b857b))))
(br 187
(br 182
(pk 7 13 0x2ccd5d0aeb9c2ccedb1c513b49e3195414ec9b08360db43ba6e2ed85a6cf6c8db4464f8e456356bf51b16ab99ec9fb55db50a3f46c64a8469eb8a6d5a4546c9e853237571475b0d2692ee4d29b22ba99a178a185fe9d57ff)
(br 180
(pk 5 14 0x1ae27b0f4e249ce1cc8ac76cebfd6336cedd30ddd92bad86c57501ae314fcbc9e85)
(pk 7 17 0x6693674f631ab69b3051cacfda38ee8f0914d3a0ae0186f4ee8d931ccdd4347b0128b68f7126a1a74e24887fa1dd6946c3c7306a37627ec291cdcf64693c21a6dc47a4f458f6223a95db3365d6d14c164ad98d877278786e447ecf456b16471b2783c34b046f991636857ec9e733f)))
(br 181
(br 182
(pk 7 18 0xbe54ce65e54b3ec66463dfd8901c7659631e96266d3a22131b1a49a367230f03c0f5dd0cbc0e38233349a5c5fa4123452b8c567d15c71d5dcf4eb4291a1c75c4eb2354a730f7ea197ff03eb14c8d8aad5dc07aee8d9df7921a3f)
(br 198
(pk 6 13 0x419ccbe6680d0571f815c7e3488e3c5310c560d08346a7493b88c0d235055dfe0b497521882071e291768aea3db446c69d85)
(pk 7 18 0x64563ae592f23d2b98238eb642475d8150c02a1bf7f65e8e17e469b6f1b7cc7e8b2cf89fe827ec34d75f38a4d91a8dbe64c423134dd1f9dce644fc11a257292308d1e3eb7505756629e8fc9a5e4b2c94472314f6a7419e3ebfe8f33b9239a014e64a75d5be3853da33b8a6db15d4fc34057fdaba9d6d85)))
(br 180
(pk 7 14 0x11e423a8f1dcfe1a0a66f8e2d3b19ffd3a23295f5b01e3b95b2aafa380cdca84a7454c4644eb2c1ccefbbfa63d08891fcdd1dd36342c9d64c7587a7477fd0b1913a3b95c61daba1193161246b747811af91a558ccf3f)
(br 177
(pk 6 13 0x3f4460444dfa0a233cff9b807dfa2360c14f337ffce476c9368e232ee26e7b6425376385097ea39b8782300a395)
(pk 7 16 0xc111479d603dfb1dd3114c2999a21a2bbf61ad907c7378d874cc13375b14dbf6b3e0f6c86ab0649d7a6d90d8e4c223b15d0539a23198d91b3b08d620d1348932a0d20f7eba9c4537510dd61dc471dff49aeffc54c3482bfec1119b88623687fb0f6385))))))))
(br 96
(pk 7 17 0x618d9a67b71750ccfc73733d8d0c3effb64ac1bb649d7afc4190ded62738533ed624ebf0c6c1cc4ae4f4c5c4f71d7ed336cdf0ce80a6e1db5d69370ef1f6d7e59d620f34cac9edbee585a6cddcebf0234ea6d8cdce6d72c82857533275e3777afc8e6ef72c6cb3778b1d6297b7b89ec6366bb64533a864c4f610cc9e220f8d964d3f)
(br 177
(br 190
(pk 5 15 0x43476c743bfebf895f8129aa5a3c1dc475171cdc04a02aec5)
(br 194
(pk 6 13 0x90772f2348d8d33d80c0a6ff82273fe3f49a2e38ac52b0915d42892ffd018afb9a6ffae3f6a5756b708a6c411129ab49f1db718c8c827b2f2b639b838e2bd9)
(br 198
(pk 6 11 0x82db110736c3e4f07113db71a6118112410d27b0594c4f6223a86a6db2d763818a4d8b3db8889d31a49c701dc362ed)
(pk 7 14 0x1bb5c0d63da15835b4119201090f8e06b9f111d118de1a5b64127c7372234c2efed8670d31f5c5ed99b58964739ba60b8e6e0f698d700afc96c8878ca40d31cddec98862b0acccc60781d104b7a3b1c6d8e6e3658c34c7d73fb666cb3646646c73d93a9))))
(br 171
(br 190
(pk 5 11 0x8ac19f936bdb998bf3ec54ddaeb1db549ae497c7)
(br 90
(pk 5 14 0xdd0cf32a805c4d55f905de77afcfc4135466bb994e09c7d904e39be3)
(pk 7 16 0xcc7eb6c9e94fc565e2743235b1b2320bf4cc6bc54d014043ed18869005d33d924d5480ac1046937105fe1a56c563320af8e238fc2b6e0aa462a8fc2b7b39cce034649c7fb6bff72f6a8483ba992cca53f218acdabf9c0283638ac25b27e664e00a5f838e009b97ff1f8dd832f2adb261b9bd8db49a8a02db15bd86efec63f26808adb7aef3)))
(br 180
(pk 7 12 0x1aea9b19ae66ff0687e0d3358a3dde137f6b90439219a335cea92a4b7532247bbd04c6798e9fe80d8c563fb8248f667b805b6f3636e7e104537b846ae9ec763f2a49ee64a581664cf12dc263d48a96d893d9eb8b57f86c53bc2385)
(br 173
(br 192
(pk 7 14 0xd51500dae2297dee0433ac41258ffdc60cb574bcac2ff48a52dc8a2912267ec37fd97c49629137b64a15950bff502acec87e88c4c0226297914dca75e381f97db8dff8c968f35e2e1)
(br 90
(pk 6 12 0xc20eb12c547e1ed78985676d722b9f89b09619f3bbcec90cc592c3621aef32ccc2fffeb70d914c8962624291281fd09d89d8eb6c753114eb8febf0c7)
(br 87
(pk 6 18 0x183f76ba9459d62f7c7eec2ce0a1a4358b6c9e21b5f251ffb9eeef54cb584a98f967f1261332cc8cc860d36c676219dfa43f71f98f5c99789c3b86b7e96322b7b)
(br 203
(pk 6 13 0x668114da04b6a84e031111979585e0a86760a76761169575c1b1c7e26775844eb2b2f77b7)
(br 204
(pk 6 11 0xcc0e6e4313b253aec4b09e4ebd4b843da4ee29613d548cc9a4ceffa66911dd743766efd75893)
(br 99
(pk 7 17 0xcc9b111584b6c9c022b5884b0feb6446771c7e158676e023132096bdb63f0fd3485b647e5619c3f374cffaf60a4ad622224bc4ec23f63153dbf4ed36db6ebff70be8a2aef6e2678e6e32665ec1ff0dff8a4be334f6b1bfe82b2f2c7f8e0408a56232f8ed95f8cfb8bcfe0e016d88b31f9303)
(br 93
(pk 6 11 0x5401578486b7b1c77f1f85617a74f12db6e16247e47370d6d83f3d6d937b04bbcb7b86dfe88d8c4c7d7)
(br 120
(br 200
(pk 5 9 0x3da04f4339fcdcae28761185b34339e930bdbc562baeb1)
(pk 7 19 0x119fc52c2b160c11a04f68610e88deec619cbf67589597831ddb177cbc0d624c83a48fddb43a2b01318aca828c48cbbe2bdb2f00dec4b72fc567ac225df6f15103360360c4c0316814300d36bcf1a8101178a4ac14dcb42b76090acdd9a1acf7334a60a05337977c15eb24bb6ef3b2a95283a5df1581d5b37778bbecd2dd7))
(pk 6 11 0x57efb65f6b89e27fb9fa8699c4979612430189979afee2b6335c86effd3f090fdfa24b0577b)))))))))
(br 176
(pk 4 9 0x7e22bb08b666645656cda745)
(br 181
(br 166
(pk 7 18 0x2a43d8cfd270a934afdb7033a05fa468b268be02231c8e19d67dfb239dbe6322f6dbaee136fe8eddeb61e03d8d778e3eb039fc1c5b1ea6d1d59011531c676f3b84848897ce86046013726898e321a08bcc7e20c0d59d522c9d364d87c7192b)
(pk 7 18 0x11f080c15bb1a7bdf334232427bdf779d804bedcfc645623a75fed8053773846107f64197fc6135b1e9a62b14875e1631489d4c71f91c232f8cbfb88aff6005b6dcdb1211ff1f8eb2b0f4302352ed9e6766a95bd9))
(pk 7 16 0xddb21c54c19358c5bbc0f2c7ddde4de1432393458fc664d7cdee45de32dc08f0632a9335747ed54b2136a6ef413bd879f6c665482c7759c9cc2069b1483d0e385f6e32c22a8ed519b1f38fd6e14c647e66874a0218c5b06f7cf7c1ed7434b31d7fb6e201b180543fe02f30224b706e1648645c46f1507a349b538e370225235c63ff0d))))))))))))))
(vacT 195))))
(vacT 153))))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube3 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, true), (75, true)] (rootF 4) :=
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
(brp 75
(up (br 77
(br 89
(pk 5 9 0x33dbb0cd40b44a05baaed49d4b934871f681071202df)
(br 93
(pk 6 18 0xe8f4b971d52b9eb10f9003797cf6573189c69eb71c6972fb7438f82ccc3bca8d1c5ee35ae787ad5aa3c6e4ef479c97c3137)
(br 109
(pk 7 19 0x67c179afa85710b82e05152e267400557206b39e17ca97122d4db897851ebd01349c690e37f9d1f2fb065a94ccdc249d713e78b64f377f71459ad0acc9a40c3879ea0d0751ace224045b957a23c4b365030c4e24e8755dc8174b9fd253bc9e17212d83abaf41c189fccb85b4dca50e17f06c6724e6f0206306e46ebecf3c38ff9)
(br 91
(pk 7 16 0xf9e46210d5a74b0da2ef9ee3cf8661a7455d3d8642efc856c066785c812b752c3ad79ef06c8131a7d986e2173d69b2fce355bc638b06c3da2b032f82e85c595b2fe3f266dd103fdd8730c63033b7d6dba56eb4be7f217af6c01d3c42e77cc0cad7ac42f9ce9cd2ade360cefcb9)
(br 145
(pk 4 7 0x4e81b73b05d5a738314d69d00d56df1f9)
(br 85
(pk 6 12 0x3867b180d87fd477a8f2f9a89adc1654f74d1edc3bdbaf71ab52e63214bf91582de5b873517)
(br 82
(pk 5 7 0x4277b607bd06cbd6e97d1cd43117dbac303)
(br 67
(pk 6 12 0xc6dd31a5eaaedc3e64c3957235b8f5b51b8901171468e7ac2e6b7a5e765f428f2397c5f71a1b)
(br 94
(pk 4 9 0x63eefa8cbecb7add30661b065df17db37)
(pk 7 18 0xd8652d860e56dbb06db062b5ab5d8842e0ee2c3792acfa1b0b2b7b61f49fbbe1706cf587ad0745d769d5232fcd77a6a11b862314d6f9b0c3399f620e27f9ef2dd7f8c6d83a6b274bbecf5b060c45079457f31bdad575696b56a3c18d595aca67bbbefedb5e9a9b867d7f8ceef8364d986ad5aec9c480832934ff6ef3831569b638ad83760126b0bb756dcd))))))))))
(br 93
(br 174
(pk 7 16 0x5304e532faa8832a6e9bdfd8c9dce5e0673c2aaee3be4f51e30834e5e73dc854ddfd9397cdd7aa6f56839cecb8cba723e03e871a5c56dd2f9484e73c06557f378abb9f9e34bb74be6e8de3e5f273293ff2a4c3df778a5087c9ce7e360cbc565f2d37085de852241278de2ce7bbcbedc725f377aa3e3355ca44b8f9b8b264edf)
(br 145
(pk 5 8 0x84fa0c5eab7c5638a8c0df30e1bc53eb8c7)
(br 85
(pk 6 15 0xe471a103b35f8a97cdf3f5a6cfac187cbecbde6e0b39a5ebf33feaba3939eb656337cddcf)
(br 79
(pk 7 17 0x5a39997cfe2b6e8a9be5e3efd6e2098fb55f6bf59796ef3f65f337f019f6e21d1e77c76d8aafdbc636522e218ccf2fbdf22e259799a17ac632d7e666ffaa12972ac8e1cd225ee267d5a6d096bfad)
(br 109
(pk 7 16 0x712de35832e3a4625df6edd2f9113c787ec4c366e243399e5f2f091e47fcf77ed5f8a82c620671fecc00bf8f9600cdecc5a5ce7b70e372625f37667db745f372c9c3113e4e07c024b89396abafc57d5)
(pk 7 18 0x25cfb01b183155c0da5f6806cde8d63fb4561cbedb3747885c6385eceb6b9c1883ff13656cdeffc43e0e1cf0f872637d6e32f83f2e3f94c1cc66f072f8f80e223d6d1bc7f197c99395a67bf5f16e85306cc12b61df7cfe24e71fd71d09b96138313d7fc566ecc2156d1d41b2aaec198eb4a8bee7bf))))))
(br 109
(br 174
(pk 7 22 0x6506b7724b96ae2d83135572d0705aa0d1f95836e1565a5328623724ac65231916d36960e4cde3752a05560c7f93897813793bdf267f74973755c9aff97ce4507ff2899f376d396f1f204fe0f4a3aa85156d5dcb59bd5d41cb8e4188b4de8f37ca651bd8d95b92fef9c93bec0cab8d4de0c4589e5271b8de5dba4e07d21f603355232aea52b2efe52e5bd)
(br 145
(pk 6 14 0x1fcf4d65f47c521429f5570fa8a6f27d5329093bc10c5448d6e978d3897c9df1a3be067d87)
(br 83
(pk 7 16 0x1fc0703257a60a35ad68f092b706d7e2aef02de0b77106c425fefda7045b1f941bc52124ca8d66fb584f870326ff8c1f790ab64f4a38ed38b35f9c41b30467c9c2a66fe4f97c9d45c4ed0b75f6098f12349b95ef93a5cdd811028ae0e5191ad795e79389fe37897f0e02bd145baf48433e5f2d00cea0cfb16bbf2a5c4691e0b706fa4b)
(br 195
(br 155
(pk 1 1 0x9)
(br 100
(pk 3 5 0x9daa0d5765)
(br 190
(pk 6 14 0x1b57e6a0e667043e66bffd62044960e01aadbc132d0e741c1cadcb276ea5d7f6216a555fd5174bf212d19b2a6d0416e20f018bb3afd69b4f)
(br 180
(pk 6 17 0x127eb208366f463d3090272a5dbb524afe4106c0b13e092dee33a65039686513b4e836bf4ba3426558b0e6a84e927d1ac5b2ee88a9d035285f5a75a97c9e587dc16eb7b1)
(pk 7 21 0x16019ad3ff8711fbf597e29f61cc15fa9402164d2ddfeb5b7837891f0eb5bd5c61fe293ee2cc0d573f9fc9a42666e0b79390cb07aae8421372c4cb89289228922895589aae5ff5fe512e599b5)))))
(br 76
(pk 6 18 0x3747f2284d16359f606e90eb58b51e49a9393ecc9a1b9827d99e12de4faae3e3746b010f1d0ec201e9097fb598cb4bd55d3963a402abaf4064fb307a5)
(br 188
(pk 7 17 0x3f68a2abf046b3cf008fa04fb3735c60fcb961c45cb1e0ab03162d74921cd51ecc7eb8d6813ecc11e37183f2e665a94671e5294a033825f279f53a0e03336e2a8f6f221a5e8497d7a066e2aa50ab74851edeb598cab4bbbd3add1ebf156a086dd0e425a757e2a8f3bfb40e09b33d56d72a5db9666032747e1)
(br 209
(pk 7 16 0x17215152b893c335af880cbd124f1f55d4b842c8939c427085c45b82545ba5afc9a18dfcb339ac0446b2b619cdc025bf9681eb063e4d24a012d823fb8a8b30327d4a1c4e960e785c48b536e394b27c2d46a54249f8f)
(br 55
(pk 7 16 0xda0178d249d6b6f2d77a07cdc1f2fa049268735c61209b8bf59085be3490e4f93a940c6d0e0f352a071bc48de4fbff7ed166619e9bc6a50903331f7d8df5713ae21cde55d7a79e599e1157a5278f)
(br 111
(pk 7 14 0x2484c1335e8aa5d4a6555caa1be5661721278f145566b6dc1c2bf5b0560ea04480a3c16a97282bde6e662c06a4a20e8fbba1768205c42f9536244de51377276e589ee2fd6ccc147e1)
(pk 7 15 0x36fd6dd27957dffd1e16933cbfebf47e1151b8a8dd7e662b851f52228b1892cc63704ecde3e5f37749d2025870496034b77ff1507daae679685fe2b851e16098d602e43704025fa0f296dc54009b962b851f520aba40256e5c409e79bc51c6fe26173d7eb37268fba402587669))))))))))
(br 83
(br 94
(pk 4 7 0x3825a2f7076c1b18224bef5d2dd)
(br 151
(pk 4 8 0x518aa04de2b5fd9e6fc77a2116a2bee9)
(br 85
(pk 5 15 0x1466b7059586ef6ee928da925124303a3de455de299ca6b422f53d868f2177d232f)
(br 61
(pk 6 15 0xdd23504757826ef8674d6a32f0bc9cb23d9a789adc175b2b94dc415e0983ef2f947ba1df071a3d08bdc173a6b1ddeb77df39)
(pk 7 20 0x291eda6b51e337bf89dc4bec12f6e851f9ee094504218a7c14c54548d365ee973b744c5c178ea8b1d6dc4fbfe58ba49cdef53cb20eaf455ef98c557d67f98b9d37358835189ec311564ba4bb193a0898a8de254d8ba9e53f23e939c4aa469adefb9ce2c155d9bb1d97af433e6a98bbcef2fcd640d60bc6c1b29bc53356ea949c54bfc147a118cdcbc2b97cb9)))))
(br 85
(br 89
(pk 3 4 0x3912551b735)
(br 79
(pk 5 11 0x30c9dce29a94a99e7cf060d7c908ba20db067266be1fd39cfeb52bb)
(br 145
(pk 4 7 0x2f6515ab5e339e3756b9d1f297f9)
(br 87
(pk 6 14 0xab8a82e4f1103e18b1f197fde8270e94d41f0d97c5e8f97cbc5335423290a14fa4eab80ff97cd5999557150ce072f1f210ab2fcc636f4d4a539a5e9707478bf9)
(br 157
(pk 6 11 0xc63e4ef9e17c19cd4027b8c1b0e5ec70fd65e3297f8aa3f789c5ac2f2e56fcd1f1b2bf97f933)
(br 67
(pk 7 16 0x5e91c070d61f184a5d1d4bfc3ed1f1bff9009a8636f49a2f47268ae1acadad626b41cd5196ad5e89c6033352fccf2bd3533cbf571e548c7cd51f280daf995f356b1a2fbc6ab55b09a7fd2954793589019a803f9b33e4dbd7f275b15c358c743fa5e8301f7ab647afb7)
(pk 7 18 0xa24f159b8670ef618ffeb24a8f0632c3b6bcd193cbe6b445f1db0c95cd4bcba32f4df3125e569186fde4f24a19ceb2f431eab0db93e19c9f8220b2a919fd48cbdbbe3cd230cf4a121f56cd58c5e1f357ac5e062e2f8485faa7ae9186c148c8f7867175128c9eef3be91978f9a948cbc9f560cea3355177f044f0f9a92091f272f2e8360f8ba121fa466abe8d)))))))
(br 101
(br 106
(br 180
(pk 7 13 0xb4d61720a15864701b29f67a2b43e7dbd69a3d62985bbc8542c31f370dfbd8607facc381289ba04a2be6f7eb3e66e07e46f653c74dc3e07dbc94ba28be0d99f671081884de03738a97d774d61ff285b1)
(br 174
(pk 6 10 0x2139deb378de5ff991f28f5d69866f4e909eba22139deb83a472fb6c53619bbe6060f939da0eff)
(pk 7 19 0x6dab4849dce512f8b10bb79a64d5613fd60f8ed11f2fa7915fbb39e3a077ed86b16d986be4d23ac5865f2991c9a4c88fd61d626f14dd64e23b6d45eb2fb702fbd6d30e8e4735b6f519e3a7ccbedc6fb1270d11df37ac2ff3877f56c1d2c39a55af5b0e3e50be8e585d86ca42b703a3d115134cf15ad3b273f)))
(br 94
(pk 6 13 0xab2a5de48851f961ee9bc4bf998705f2be594cd08363fa35899727d62f251b6c1b7f33eb48d6ab99b29bd5ed47)
(br 82
(pk 5 9 0xb27cc376971502d9ea5ad61a5c54884f13fe2a4f97c49987)
(br 87
(pk 7 14 0x2712dd04f0ef2a5618aa0eff767f15a97fe3e8e61b9e30c7d4a1cd5ddf14bfc4e7d2aca75a5cd7c8b86f35fe4b99e1d1ca4655087054ac3feecde3ca97f9bc5509a8c3fe6a634de6794a1c7acde6abfad179ac1025b3ffb752e8e2a1b)
(br 100
(pk 6 15 0x5593ead7cc4fa385c53bf23a970c25f6be622e937d697ced1dffc81f252f141f379ba0e97d4afb27)
(br 120
(pk 3 6 0x5293e4e4d3765)
(br 90
(pk 7 21 0x4ea509e9dddeec485b0d0a0f52a75e42c4d02dd4bb0de48897fe67870548365d950ac69bc33cb07abfedd5293ec31958d2246a574bf9da7f6e8365edb7ac48f9cd0e7a94ddf7eb13ffd535)
(br 122
(pk 0 0 0x0)
(br 78
(pk 5 17 0x1b63cff4b8bdfac30f6cf587dcdca4fa5d5741d7496b396741d74a95b76b329f9fd3bb)
(pk 7 16 0x761f051bf58fbbca18918fe540a5ff8777dbcf5e54bed8e97757352ccaf7cfc269ca8d6ab82f8fe56f35ab066e90f5bb4b8f9a97f28cfab836592ef7cfcca0fbc92555ff9b8375619eabff4f84162e0935575acb4b9257794ca634f5bf5a04c32f67ad6c1aaea54bff0fd65f1fca79fec3db221bccf331f5287))))))))))
(br 89
(pk 7 17 0x159ba8f3733e830aa3cdc5756051b9adf1c3eecb27c2b3b97019f0cea57be3188b9c8365490ad2e26d6619d8dce51c4b6c02f5977c125534ab61464fb9dde2dda5cadb0f2897d9ba7d99e9c73471779555d3e6793890ab6e5ce6b43aa1f241d564fa888ee74ff906c6e8ac5c5d06e5c24a553e924fbcb6c55ce2b7255979f5e4f25545ba9ccf0335)
(br 87
(br 174
(pk 7 18 0x1eab0cada941f52e515feec7fa5dd2fb6cd4e4de7eb6193cf589ce5f34d620d864f39e2ae6e328dbb7e1d9563039bce58c7c2b2f6eab52eca6ae69fd94aa0e729735a51736cbe7582ebfa949d866995dd2f3903)
(pk 7 17 0x2a667fca1533d94eeb51e8e02e678a6ed5abffe582e0ad5aa3fe2aef6c0bc3fe2b572f8249c87751cbe0db79a9c5fcadab453e95bb41c072cfa4f878c61956dce877fadba05b1f6ddf93a38ba3c67c4318be799ce83633d09b6fe36ffbe68d0f97afcbedd2fdf39))
(br 95
(br 111
(pk 1 1 0x2f)
(br 81
(pk 6 14 0x1141cad9651b3158a88ea57799ede0e2ac16194a67bd51561af060bd52a6f4a6f46b4739033ccbad61bbffc212d1d4633dbd82c355df3ad)
(br 69
(pk 6 14 0xbc02295fd9691bbbe552f9732955ef81878d61a35b9188dc5cde5f2a9c97fcc8e84fe01568acbf03dd)
(br 90
(pk 6 14 0x3fa3909c87f425e182de679bbe0e63aedefb19c8f86514f18addbe65edd4bb9a3b019be9451ee85c7479ca7)
(br 76
(pk 6 13 0x7f371f655146425b1ac3529e54b2fba8d615586ece57f8c19f619c6a95565433cb52b0c032ffbedd1ba0ec301ff66c10dce3718a80ccdbbf3)
(br 174
(pk 6 16 0xa0cfa176f6183ea52a512ad46a54d9089b7afce728844d862ac64ffcdef845629b075e2fb586fdd7be425e0697)
(pk 7 21 0x18c9dd8a97a0444066e80cbd77c611ba4347b51cc107d4191af9e9b61c50b6e8265a11543e8b41a6c3be6ec2f9edaaba3c03565ec3feec062a08c4e696c17cf1b78bcfe5f2f304b5593e970e72654bdf84ec3fe0c36f76a22a8f394ec101d7e1fc71ac1f5f370766e5e3f9a5fdf)))))))
(br 151
(pk 3 6 0x13fdba2b3363)
(br 81
(pk 7 17 0x294544ff3925cde5e723eb8979cf24fe678ccdebc24a8f8190866a56ec3471576793b25c9a4237af15134ee8fab6141890183cf3d2ffce47c551dbac119e776b30d7e6f25fc8b374de24dd4286bda813f97894bb539ad00ef565c4b76e9aab457e617f2ec3fe4d3937a35be66097cf54e7bf9bdf36f57)
(br 69
(br 94
(pk 5 8 0xf7fcb0c409bdf373fbdba3733734b0c85baef1f)
(br 90
(pk 4 9 0xaadd765e272ff3963)
(br 92
(pk 7 19 0x77a0ea8dc14bb19cf510ba0448be4623b73cbc89dc13c8aad46dcd4cf2f9bc487734863f2309f535c57aac617704b3ece7a04498dcb7f1a1cf2310ce5ea25f6f8604e199b78f09f4f0ce1fdd)
(pk 7 21 0xa21714ae635fcb6185f2a6b18e0545fcd4be6f6573c2acada5cb4fdd2f39016e26dde9751ff186ed2edd0a32a9796ec2ec34db752fff28bdba97074230c1dbd821bdda6c84dda0cbd5b2f9c82d86edefa5c1b691d1bdf4697b73932f34dac4825b909ce31f))))
(br 111
(pk 3 5 0x3191a31c0a6e889)
(br 105
(br 174
(pk 6 12 0x156c31d9ce30785c4f518ab19c8fa94c30b9dbf9c93b2c0ad65e0583f3595b755b65633e6a55f9732946a565dd2f13d46179703)
(br 145
(pk 4 12 0x8d64f9259d7139e4b29f4eccf2f)
(br 67
(pk 6 15 0xec1be6ba0c4a04b102cd2409bdfd948b0c0f5864486b1da853e8450a8d0b12f9b78ba77bc36a145c8b8a752525d1e4f335f)
(pk 7 18 0x231e9f7be7a91b751ec303b0d358f1adac3ca0f44ee77cc4ebfd6329352fdeb10574c4a361a191add2981f072c9f27634bbbd3c619d83f785a3a94df48dba5e2e518cf6f337bec3a24d68f3353baf986171dbbc6f3bf9894ba341c154d64eec3e0e174beef0424aed1c8e251a3f98d5acde24ba46dd332ff546f24af7d468e8f339d))))
(br 106
(pk 4 6 0x28cbe518ba9d0b877f)
(br 73
(pk 5 14 0x3f893f892fb78acfe6f46b159c818e6ae28ff2aa5d7ee0bbd464d46b12dd39ad)
(br 117
(pk 6 11 0x6d1f30cf949f0c5bd533144534e85ca9d902f983189556c2a76aa5f175045233b25c99fa5559395654f194a8ab2a07b7c82d7e9e550555505ddfad)
(pk 7 18 0x134a1acc1ca5ffd86814b838de5439a463161b824ffe72a3ca4e6083a5c17fd1adb41c5586e797b8d3c8305f3ccf612dbccbe4f3dffc1c55861c97b7a6b61a5f698e877d19549e4972b0d570739152f1c5f5b435a9729c8ad57152f1caae2b41a5d868131dad)))))))))))))))))))
(vacT 75))
(vacT 123)))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube4 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, true), (75, false), (195, false), (193, true)] (rootF 4) :=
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
(brp 75
(vacF 75)
(brp 195
(vacF 195)
(brp 193
(up (br 179
(br 199
(pk 6 16 0xc3249cc3bb83cc319c9e9ad7a6a09938ba2a179c27c2daa2228a728d2101d77358ac39d01d9a2d595358889be7b97)
(br 181
(pk 6 14 0x3bc224e7d2342eef2114fc81156b0ab3918a7caff9f06be43bbfcd38b0d46296120a3ddc77ff7cd1d7e1e0b653518bfcd20b9)
(br 197
(pk 7 20 0x1ad872226b6cddf7773e9d1caac857e4bb1ab460def8f9d9be56953e9c93ccdd52b6b247c9df86779ad9df7773e9d618693a5a482bf4b88b91ddd5a9df2c30be10cd1e2a8b0c2b22903be586a38c633b39f35ac279b3885165f6836ff93d86c6caadf2acba68e292245114cad227e53abf61a8ed2758784a35593d3ae6a4529845d449ab2326fb5)
(br 109
(pk 6 13 0x7f6d663bcd58706724fe4fe057f26b770b64f6903cda8acfa64f1144d626bb40eb1356661f33a6dbf)
(br 191
(pk 7 14 0xa2ef33d14f28a3e36d4d3bfc16595c4b7b08b24617e72f759e4f2c3bb93538b380d2eabf2077956b90684f08fa977977a284e3da64ef6daa6c327e980eda09da3e4e738d2e2b3c993c93d7ffd56520baa698b5)
(br 111
(pk 5 8 0x3cf1817f2a2661ccf25c6343e4678499b3a2ed0641ccd0e1)
(br 174
(br 102
(pk 5 12 0x1ce422b0bb6c76dec31de1e3d2155993699bbc9a39ee5e42442da8ccddf59)
(br 104
(pk 6 12 0x2111319909f5b9472aa763e731b6eae7f633cc4254ed46034eab655eac0a6154a4eadaae26efad2aff3)
(br 177
(pk 3 4 0xac96c9ea3)
(br 94
(pk 6 11 0x1574752ff190bd17f8ad1d385e3c74cff4b84e977be676eb42107039e3a651457fa5ead7a1c8388b6969e66d3adb6a35ac9af52f8df3)
(pk 7 16 0x151b66aaacccbaae8e779ce54e68990b6c0795b779921a53cd1c426a83d8546c3474e3e8db327997a161a8c0eda46ce33abfe73de8e5b4ad8e42e9cdadb618f9ee4461f38a4397a4ea32639070b4bc7cce31093978ad1d572ae176de307d2ed55e826a527af0d52d33fcfe1fefad)))))
(pk 7 17 0x56149e6ff158cc87bc9e1c2545df8630c3afc76a5278ecb5215b19b4dbde728f520ec327ad0cf69390b0c13dec3333ace49de693650bd3bbd7e9eab04b3e7c4f2a64d526d7d73e43844f6db8b0c9cc3e722b2b915adb92ac9d1d0bbeeede0f90aeeb3a39b64f2633c22c4972c39d))))))))
(br 174
(br 189
(pk 7 19 0x18dfcb6fd9fece432cebe42ed13c7427d23ba5b4423d36ff6ea2a3d9c5c26a93eaf5ba4e8e9e0867550e327b136d64fe15b8c9f6ff66f476da310c2959d3a3ff73b05d339e676325e9dfd9467617fe8b362ad57b3b0d592742a2e128ce3556c6a77749f49e8a7b97)
(br 185
(br 182
(pk 7 18 0xc377a6c87f999866f51b6908e9347cbef9a5c67198c64842a3ea5135aa77b7d69363bd44e4fa6fe351a09091a20963acc8eff3128deece1de3e8ea3c67e3356b1afd3142a892e6fbe61534f74ce8c327a3f0307d5adb529cd7d6c6a97c7ec34d8c9de3cae9)
(br 203
(pk 7 16 0xa551ab6557a69aae2b3b3f6ab39f21ef2ac56827d518dd1ef7904a57edb55a7b811ce648256a3a920456a356a887ff653bc1cfc09dc1c77908ae67c3df395546ef210e6f84ae5e7e3e778d1c3f07374fb97655f)
(br 143
(pk 1 1 0xf7)
(br 210
(pk 7 15 0xdd2a726573aa67d27979055227bbcbd5a57fc42235ffbc829b3bc86a4fa4fc62b6a0ce415a2aa5ba6469b73e71d559cdef36cfa77effcbf09eef1f2ab28e76cb4ef19bafe5ef71ea0a5cc8ef6193d8caa39c9f4dd42f75f)
(br 119
(pk 6 11 0x1cfb6abb2aac97a0c1ccb1cf77cc64db2e0e8f67279de42c307558db2e6ab1b0ea46d0797b38fdd5)
(pk 7 14 0x15aab6b62687c8557de7f6356b9dde824f1cecb8d56073355a8a093cf44331a2f7877ff45a926a093ecf89e668a45ab56bbca9acf8edf78ece568123512afcad3b7ba0cb83e427d7485a7da276079341f37d0998a56fb299ba55adb216346f797e5504da91fc32192fde823b60d2e6f8cd1ae94c53dd5))))))
(br 190
(pk 6 13 0x1569b549f567fe1a9ec82abfe158e4d27a7020a759ffb2bf62e0e652e27a5c1d7c5f8b6f3586f759)
(br 120
(pk 7 17 0xbd462f64a4e905464f7275cce17a0ead6d9acce7d2f0ba15676e309f19502a1758a13d9f7199a2b067f1bdb71b077709d3d3ad50df8ceeb79c1e64e672f82fa1f7d3bce214e3f8dab3e67df79d3a10e35e2f569fb915031b6bf17c99dd6da4f1bfe5)
(br 154
(pk 4 8 0x865f11a198560d4ef81adb62105779af64f)
(br 205
(pk 7 14 0xb87513fa15670739420f45cdf39589530a4d609dc7a760f67b489e41071ed595a857f234e43c0f01b2aacd31bf572885c4363b62145720ebe2690885e6b6b0c421cd3c631bf6469eff079315646f7a890d641764a55e33231045d92923b0a266fff1a63d210e7f355d2766fb929)
(br 94
(br 180
(pk 6 11 0x27a3a55ccd86e92d88142ab4572ca30d566f39ca66ffb6a50650a26a3fedb65150868595cd69575586556267d7cd57c655d5a32a5fe7367)
(pk 7 16 0x3f2daf4e6b6dba05df1f32a32d0ce81c634c56dbbb60ab211f3256269774a8c5e2f7b0b96cb456b4267d47677fa533085be79936a37cd9515aa506ab0f3b3e6b6ab93f1b2ddc2e13a82a327944ab48bb28fb6cf31ce64f3136da8ffd6839a1746994ce81c1b9))
(br 90
(pk 7 16 0x193b6e8641c7ec1283d565768542e73bbd462f7b21150b96b6cde354de798b44f0b9bc99cf3168f93193e6762d1959f29720f32d55db66f4237a8d5ed0de51909064c5a2d8a47ec7f6b4f18841737b6cc8d526936d0886ad46e5ba16c8d51ed137524246a8e945e413da8ca3db592b21e396dbf6a327fc32feaca142d26084b53a324f0be334dce5)
(br 145
(pk 7 15 0x4f4e87038ca07fa282675f6dfba13d93f680ef72785f19cd3352b68cbb66f9aa4f322ce3beb4b2a127a2afa1876ad9ada8d56355b42376a1518b113429b356af8ca48123514854637b6c86b39ec7b9066737cbe747ba13b20d5c9f8c26de7ab66f1bf6cec9f96ee39d34866054783)
(br 180
(pk 7 13 0x33b6ac9de5053feae19bbe129568215074d0a49ea38556c05df5b2d833ed93442bdc1295409570f90bb62762842a76ac886ae4f51ab1087c606557150ba1c66e946c75752978cff3bc852eff5609bb196767)
(pk 7 13 0x2a6b64d45323f51be62ce3f749e6bd6dbe741933e52853676d8fd5b7d84ca3b3e2b108a546ad84c64822da045e42adb6e946654933e6702a313b3aaff85a32db0bc5b6a909bedb1f03edb519692e321f1522d8fd655b37e67084be671926caa26db5ea8c84df1fbbe3)))))))))))
(br 177
(br 182
(pk 5 14 0x97f51a7d66f8a9fcdf153f9be2b35e5707c876d5706f6b0916399511291aa37f58b9)
(br 189
(pk 4 10 0x36aee3f7b83714851e9b39)
(br 196
(pk 5 10 0x1be26e040e841b9700da341ff9bf149bab0c3131557b41c351c37e2b9)
(pk 7 14 0x84a061d36fec2481b3181b46907683c5390fdb189db1456afc66b1db237681f9fab2b6ce18fbd86276ddca9077230d47fc481dfdbe8f39214be116b5181b46ac50bb48a8f21c2721e64453359ffab4661c2362801acf7569b3e91efdd88346f99d49b6ce4b85b47a5cdfda1e640b67b078ab3ed1fa3a3c03ffef6f90d28827d7359))))
(br 111
(pk 7 21 0x3a3cd865b44b197e2a1432b1c7c513705debf71090e4bafcbee27d3f4284b8a076aa848cb2a3cc603aef5e826fddecb62e20f40ed1730e88da8f4089ef6f8e99cfef61072f7137d46ac8e0e849c09b8b7c96dbf93a3b3)
(br 181
(br 154
(pk 0 0 0x0)
(br 157
(pk 4 8 0x58bfab556bbed4707)
(br 109
(pk 6 11 0x9e3f0b838482f4aab9f76936ca0e28d8d94b44bbe85ca8e279bf7158d67ffb5571efbcc09183bcdabef)
(br 182
(pk 6 13 0x5cef5f9155ff5dc633b52461a7bd775f86466ffd83e286b0c7228711a7d1eafd4697073f39)
(br 186
(pk 6 12 0x23df7189b71c672972436e333c1d2fb672652a18fbf2b0c78a2b494bd5986e2bf2b)
(br 192
(pk 6 16 0x7ee6d77322bef97093ec2a2b7ecbe257f94e51e2af433c022a591e18f7f624d58a974755d5a4530b892adda42561b8c2ff1d3efab)
(pk 7 17 0x2945312b117d1b15c56705ee5c714ecbeb3e1a148a1755df82729970cd359d7eabbe8ca29b8bbcfb0ce38a51a5c485cfb52ad15bdf5622aaf2b0d7e7da94356742ff26c29bbcef7397d4cda24bd7f95862c70a60f97c530bf79a6e27217c642fde0ee2c3b51d87cf9de0e61b08a68f2f81d1efe7070d7fb4e45f5fc78ae377)))))))
(br 156
(br 176
(pk 4 10 0x1971a0c4f718a12b793acec3feda8f)
(br 109
(pk 6 13 0x7d07453cf109564e273befa6b68a45210ffc0f02098a424e5a4c5de09ffbe6a9616f7d1684c547faa03d49bcffc49e894515deca8fb1)
(pk 7 17 0xde3e6a99fe33dcbbc566d479c809ace3e45ee2b479939fe4f14243e8adb748394561b7acffca94ec28f32fabd0fadec3156dedb5ea8cbc9b6bb08ad6679ad9fd1d1e6e9ba8edec3588e6a95461f7645ef144e511a0f565b43a44f04fade08ff1fab1fb893d1)))
(br 154
(pk 2 2 0x8e3f)
(br 109
(pk 7 16 0x1c977f1222d1713883ff4085c5b4bb557045b494b9341c2fcf8fe2768fd02abddc5f52a5d5958bd50f1f412e6933c5a8f7bebd8a12fe79a94383299e0eadff638adfb48f04ed0e6f3f23cdf56ab8c61752a7d7b556699f557b1ef)
(br 178
(pk 6 19 0x3c49c6ff269bc7d620c45a0d90b6d2e20465cf8aff8a9ffc48a3c2d37a3e28380aa6f28feb562444bd6ed0745bf)
(br 190
(pk 5 10 0x13c49bd176a383b89141c7c608fc5a67a39b56747fe2fb749c3)
(br 176
(pk 5 8 0x2c41c1e9b6503c53078a0797707e50759f0d57)
(br 186
(pk 7 17 0x7473931b297c1516e1a38d307ad2438e5475491ec40ecfc6a501d620d95063ba23d8ba5477b1768ac9e0470d628f944a3ce52efa122ac347d12fc1f3e91c99517c4b29d87d4a0dc56f)
(br 194
(pk 5 11 0x4cfbbe293cc37797a5f6ebfa89a60c4fb2fb557)
(br 198
(pk 6 12 0x797a20cb8d095c1078370c8ecafd83e728e0ec7094bf2f0d6f1cd4ed8a190c30ddb151e72977d)
(br 192
(pk 6 13 0x3bd36162260d8bed47a6e5cf246219444f6c5b951c563f62d97b289da2b47fe4bb2af57edd3bdee1387fc317ab1422bf7781fc3037aa977d)
(br 204
(pk 4 9 0x2aec658d4a897c4831da7d)
(br 180
(pk 7 14 0xb1235c70dde726ea94dd632786740997beb4bea32e28acf8b51e72481b37a3cc67609c65a4cf7b8673941c723b7bafcbccb33b8b9f1c701b16a3a5fbde64252f30c469dafc8986bf07e0b8af71fee2952c8c1d4452a3f15197ee2a377a3a5ff61394258d1cca270c56efd1b14c60da885c9ff2fc19406e2bd37fef0c8f538e2aae977d)
(pk 5 9 0x9e220eef214d9c8a9bbcfa53136531526f299307fda8c535b)))))))))))))))))))
(vacT 193))))
(vacT 123)))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube5 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, true), (179, false), (201, true)] (rootF 4) :=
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
(brp 179
(vacF 179)
(brp 201
(up (br 197
(br 181
(pk 6 18 0x7120be776611f9d81f3b8f112abf4716be0efeafa668462d07c783aba07960d3c8b718aff0857673f47a0bbcc78a83cfda8be0d7cf1f838b2f3ea89327)
(br 171
(pk 6 11 0x79e7df4bccadd7b85c887790cbf5c45ee4c344ff3cdd2f14b663c6a3b7be500939621742bdc34d97bbee1)
(br 169
(pk 6 10 0xa9045b6bee98317c3eae8b7ba762dca03e3c820e03920f575b4fda91d942dff23950ab5130d)
(br 180
(pk 6 14 0x5e185bcdd03135f998c8a91c9e2f292351626e38cd765716c44d78f0cfcf1891c4f9ffefa85)
(br 122
(pk 6 12 0x5d6716dd3772afc2785deedd3bcb1e477f2ef1f8477c77f350bb0986fc6454fe2aefca8f0d)
(br 182
(pk 5 11 0x33d9276ebbc8b087b91d9fd89c8ee7575aecafaef0d167793fcf)
(pk 7 17 0xa6f7d710f757e0b8897cf33999a763f7fc9c7c5a08f5cac3bdd117793b19fb0677888b5742279ffca6c83d5d778e67540266bdc3abe44644475f88bdf670957634723f3e754f36b8b77ff2711cb478aafd8435f4222d3b05ff8aaf708c9ef9e9cbe73be7b65ee1190cfbaec70a0b7ece7e400a38b17d707aba364b650d35c7d712d214a6ae9070b5)))))))
(br 195
(br 171
(pk 5 11 0x399572b75ae76f7055eead7fcadd3b178376499834e2b)
(br 181
(pk 6 17 0x20db42fafcd567777925e4d07167e1bcbc64916fe8de12397c1a776726c7e0e2cbc98bc468527)
(pk 7 17 0x118d58e0f651f97dd66e88e1dcbca3fc2354eb6e8acec7ecb520ae3a3c7e520fc46767597cc42b2fc4a397c451f97823f4de5a3b707775c4f35c9cfc0f07e5eeba6f70d03c56b119291ae5b4c9a3749c583afcfc5269d48560d2688e0d7f2d524d31d5c7583b3d11d65f7be760d1f8eb704d7668f1d61c9194b175fe8ed710883dae5e65262887a76d85)))
(br 169
(br 200
(pk 7 16 0x3dc983d6d926bf26c73a660df6bf2c2d7e0ec1d69ba815f8913fe0f53f2c5735cd72c4f9f17f7a74dbaaeb6b5da8271db57e542c56bf13ff6735d7e6a813d49b516ed213651507b6bdc827e8f)
(br 154
(pk 4 8 0x73e0f0b6aa98998ac8220895c2ef25d)
(br 186
(pk 6 13 0x3998d023a405836c92f21d1e1f66bae7b9fa99c061c9796ca3cbfbabf653741c173ebdf695)
(br 155
(pk 3 5 0x375f5ee0f35)
(br 194
(pk 5 8 0xda2b3646b8fc875a2bad2bf2e8b260ac1cb174489ff)
(pk 7 15 0x1ba662b04931616c16f2418b769ca7b9ab74ba0baf77d7917ae3e6f7f2bf2a0e3f4593428b7ff691c9e41158381fc8a426bf477751d49e09523a25f48ae0f12b974585d3e8cd157f245ed072609ac782177916cbe2b1775dd6072f85d5e881db95d4fbe4e7c9098bd9a90ba7f323249ab142ed0be66a596b934c45838583f05d777))))))
(br 171
(br 213
(pk 5 11 0x3685b6773547bdfc9b444824d78442ed9444a9651e564e17b2bf6ef264d0d)
(br 204
(pk 7 12 0x97933c2da8f3f58dfdb5d339b51b24de774fe2e2abddae5f6eb691cda2217dd457759fb564be76738f0e31c9333cecaaf85f41d9aa3ff6326f96c958117d568a9eed3194e272789b5377936d0d)
(br 110
(pk 6 14 0x3c9cc0359a94fb792fd747873eb9f5c403845638eb85c362bee98435553b198ae111f3940dda8e3e8fa1a5ee73f26eb6b06ad2f26c63989aeec64f15ddecb57)
(pk 7 14 0x17b65a97ce60f3b6ef93649c022b1f44c1a17ef8e1844775393455cfa9cbde425a8af9cf25e8f631315dde1bcbd99abcb191d84bc7d016dab84ece2bbbc8ed90d27ae095dce715dde00cbf7439af8ae79bbc57ae8e23d8fcb68ac9c0357ad0ac451eef650472f909c7197c8faef457268f2fabb695))))
(br 117
(br 180
(pk 7 19 0x278b738b9d6e984c6c113d3355dc559794711bd747922a7e87dae2ae45533ad23bcfbc898971fe121184256c620477fa3892c278fb80df447ba675a3622e3693e877fc3eea9c13eb893058b82dd57d2ff7ca169ca5e3789657d46c4cb01aee8f710d038997e0e49743e951742ef17b8387bfeb8eb9d89b2967e85)
(br 176
(pk 7 15 0xd9dcbe1a4fc565e4f11e7e5e431f6366a15074fd905ef22e9ff9c72807aa53b5f097d941a4f2e899e41ccc334d85dfb4ef25eafd705c4de45d0cd389a1bac9e738a63c11b89fa9d94ffdc07fdba65f1341)
(br 182
(pk 6 12 0x47293838d579f6362e85838caeb3ebb34747cca7d229e1135d1d85987eca4f08fc8bf7184459448ba8fefc43f41)
(br 186
(pk 5 13 0x92746c9893d36f77048224bf1e047aee29b270b8be11b8f04891b2c1a1487)
(br 184
(pk 6 15 0xf22e0ee28d8651eb0afc8a36fa0fc105e3c0ef7ceb2fa368279712e80d73ebf2d1e5894d5071749e11e56d71193c1c5de721907cfb81c2e0d13e147bb2360d075651e2e9049f67)
(br 91
(pk 6 16 0x17fb85c5dd700c9e960d2fdbf723575f7dc9e5e2ce73fbe59efbcfb97b3beb8a85c89e4382dc42ecbfc551b0d03b5c0e7d2f157569593cbf9c9bcbfc525f8f)
(br 187
(pk 7 15 0x625127afdb64b22b89c2ae8233237ccb120d0e2d9e7c497875c55957704788b5dd84ab1d1e1f63c1d4a3b6cac7f49c3ea3960e45ae2e979b2ab93a18565e0b2b2f758890c5d4114f9)
(br 191
(pk 5 10 0x89d60f3b2c1702ffd95fb564acbc0b996cab25d2ff9)
(pk 7 23 0x8c35d1c832fe0aa5b20461df5dc4bed93f4be1ddb22e75f3e4f5f968f01c59388fc91048b02c07f5c75c542cf3fae227f9dbe90c246aa3c2eef2e1022c224e78aa7b8be83a3c34114783a7b5dc6ee19c6ca41185dcfafd1e0b4d999d93f828f8d8fa5ff36702c5c52449dc43c8aeb4892360d79d7150b0e8fb135c43279347a4eb1f25d)))))))))
(br 187
(br 115
(pk 6 10 0x157272ffd15174168315e4e4d168655dcf8351ec22ca461683114ff455d216834119350d54837d3085d8c5ed)
(br 101
(pk 7 13 0x71abf171cf355c7e65217fb069b3c8350ba3a79129b42b2bfac4aaa0b5eff939a148a087e7d06916272f391d71d6538d095f8a83f3f047d791617b41c7e6d070d3545644f0b6a14da850dd1d4f)
(pk 7 16 0x3e8b2711f1c54905508dc1d98f6d160b4085e1068afff3a3bb01c5d3ef912ca08877f23f175b4bcfa240e19ff37b65b4132203abbec70e68aefa85156ca3e511a3c07177ca3c23dffca3e51741e6c0831f97dfa6ce7e4493856da5bad04b1280326969d8468f6dab8d979198f0fc4bfcdb88b47ca0e9ed5)))
(br 181
(br 110
(br 182
(pk 5 8 0x3ac5d611aacac2227663aac97a799a978ba7dfd)
(br 102
(pk 6 12 0xc25e7d2db4432f39afcc2585b083c7ddbfa178b555fd6f9308acbcfa0b4edd6733bc8affc896d1ce16a41cfbc5f91377)
(pk 7 15 0x2730423408ac542694ab89151585a9c167d2d2f4789accce26dd6ad63731a8462d849c734708d3c1a0777a3cbad50025e352dc71785c71981bd0f8d5159b49c8f01159cdaafde630423428c9850a22da0e79a3e7d6354f33e939aa3df62f1ffd3b)))
(br 180
(pk 4 6 0x2cfa07167e3ef1885b0893ea3f9f)
(br 100
(pk 6 10 0x2fc1e177193f90460f177bc2e9397d5c6361177ce50fa49a9b200e5399107273f034fae099a4ec2ac93)
(br 154
(pk 3 7 0x352f9aac20d73ee31)
(pk 7 17 0xfa1aa11be9df9612f07831cdbbfa45617168460ff213733aa8b4230b4fa48042719f8fa2b79b50236a824ca942de51ffa736a1c9b7e9ccec441c6a895dcec1e2b8530bbed91641b548676bd07888bcbabbf903c5e110d15d84ef0790ced7a222eaefe44d4c71a9aa0b355a8c9daee8579ad5643eaee77c1797782f18467d3340477cd8bcaa9566393)))))
(br 180
(br 176
(pk 3 5 0x131745bfe0f)
(br 110
(pk 7 15 0x14cb794785cf42987ce632a9812b2f2412613710712f2316de4a64f4789b57d2cea9077920899740ba051dc4b0d07a5898ba17c10464427528f11b13333b33c90caf40208fcb8899e61f3b7579c8d8ba2224e626e3690e6d5693babe50d352bdeaa4d5ae6ab1a3ad2e7c17bf2782ed73e8ba321a67d3d5a51b08c472f9fd)
(pk 7 14 0x1f5a82f7eb48e24d7d52ab57fcf837beaf87dd76a0ebf3f2383b2320b89332a94cf174226aafc5d0746cfc4ea5773085c8d85c7e26d4557f6735d69069fa3f6a5e8b4ef287dd719398e0eb97c971e7c5f7e5822fa2f4d0d527af2f9ae0ed57e585d3e93236bf05d1b075f967e23fca365e262f2e3)))
(br 176
(pk 6 14 0x17d3eb632f350718d4b941cbcd57a54c66797afea41e7f3565209317cecd505cd5361cbd4d95078d456c2111339e505cbbfc26238fc9384cef29838bae24e7917d7)
(br 182
(pk 7 20 0x472f0b3b2f8db886bc6d7a9b0d7259b897c237d0e7f83ae669f536031c7e440bd838e227d2fc6c7e7629a6d7fc132354838a8cd35fe769e47e217c7352f9da0bac47115f9613c499c77d20e11366a913b611c12c7663a16aefeff07efa5435e0f13a5c7bf28cd564474f156bab2ef7d0d)
(br 173
(pk 7 19 0x16232fd73357b1c705311066697bf76222ac8a9191495f90e7e9a6290cd046663375ff4525ac1c72fbad1e04f3363afc45f4eb2c346b99ac19f4d756d5cd775b50d7b5af458bed5d692c8ae9e38e0afd1c1a5878824f4db5fca3f087590f5d7e7e006f53675b5c2376072f1f01a767599ab4c711efa7e39ff43e9f5f901b6917e393c7e17e5ff6c8a891fcda3f0e5)
(br 174
(br 102
(pk 7 11 0x1aa172f9d97a6a84699e39d24d4739a54117d02efa4d69e3046053629963b5e9744338c51c56735f4bc768e732c228e113d16d8473506ae9d95b81a90ed542e1fad0fb1ec2bd3bc8feff)
(pk 7 17 0x8dde2cbe31af5b2bc233b4f0b823134ad04414e33431af6a6bc234f479ae2e530fabd268ac234c53c533b99c7781d1cbf65fc4617bf11c9a2ce73611af55d0723cbd04174794c1708c7de7fe57483845e8b99baed4c617046c67326b5273f023411af86ce0fcd5779db5cd43e3270d7c22e66ef07fe5d))
(pk 7 15 0x5f26cfdd9ca0ba8fab84f2728e2fd58c578e47a3f3f84ca09b3a6d77589529e585d59c7ab1c2eb05d7b7e27a704e06b04a716bf77c7478686f5e85e3a3c2f93eb63d90baf729f87ad94e2f9aa586612bace8fe7c92f6c97ac65eb9104f711173564aa66b54efbd0b9d89e191a6c9e531e97844e2c35ded422bbb0a2be547ff))))))))))))))
(vacT 201)))
(vacT 153))))))
(vacT 131))))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube4 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube5 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3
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

private def cellTable : Nat := 0x40017e00079001048001a9ac6ae000826a9a980077c003f8d3b4c6a1a535ad21ae68e0008f000a3342d01a267e0011e6799d80042c0025e000930002c8007919865cccb2c66995336ca19c64e001590005c80066c00168c7b1d000d431ac619062cc8b14649898003940039e00204619858007418460e001ec6098180070c000e4bfafc6017d8006617c5ecc3af5000628005f1785dcbcaed000ad80034400392001e3000218007d1705bcb8adc5c96d8007316c5acb9ad45d1698002bc00174b3acc5a1652eab218858e000cb000c98001f400368afabc5815d2c2ae4002f6000f6569592b6ac4001fe0014c559552aeaa4002e2001c50003f8001b95053ca8a9d0004f29aa615252e00132529498005894851e0013f000c528aa2400182000f250941286a01464fca9a7c5893d8001440004a000364e93980016c000a49ba6c4e1358000240042099a6500010800819304bc98a5c4d12d276964003d095a550004b252944000c2000010002724a924000f6000464892124690400052001f24791d23e8e4000ea001d2469192368c12645c93a2d000b680021c000c889a25000db80078400396002024390d21e8611042c88a144510922a844002ae001144190520e824002ce000b30002e800251003fc809fc408fd800508fc3ec819f50008e80052c0016c7b9ec3e0f58004c4002e60007100050800770f03bc789dd000cf1da760f23ac799d43d0e91f2744001e20010f000d9800688e438c729c4398e18005ac003006f9bd000771ba6e0e036e00169000c41b26c40035e001be358d5800288d434e000da348d11ae6840031e000bc338cd8005b8cc32c67994368c91ce6413c31e001bd0003180085c000660002a308c1186604000785f97d0002517a5e0c42ee001c62e8b98001dc003a85b96c2e0b518a5a4001585996500073162584001ea001ab000428006ec0005a00015000061525440003e0022a298a514e520aa28c559450004e142504000904f93c2b09d15a4e4000da000a8268998005909825c4d92c2b89515e4a4002be001362489180065c002ec4791d0006c11a4609022c49915000a48003a88821e000a50002a80019c00442001fe208818000e0801fc418fc2107d10a3e4001843d8f5000660f23c0861de001750009180017c00400398e5000ec0e238400100378dd000340da360741ac3a8d5000dc8006986819e00186198658003486418c348c41d8611123040033a000d41785d8004e4001f02d8b4170598005e4001142b8ad000e0800244000ae000441485180076c00416001fa1384d8008340008025894130498000fc004282388c120458000140004c21885000f5800798400fc2087c1103d09e1e0500ec29874150390aa1c40018c1b86d000a28006b400360198650004d062180340bc1a85c1602d8003240011815855000bf8002240014c1384c0a0250521240034a000b0088218003702007c1183d000a98000c4003e00d835000fc0320c40003a000340581502e0a40009809825000eb022084002c00781d0006701a06400306001a0028098002a80801c0580c0700503a0202c00c2f80431801

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, true)] (rootF 4) :=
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
(up (br 188
(br 182
(br 180
(pk 4 7 0x13f79845dc6de4a70a8ee7)
(br 192
(pk 4 13 0x109e430caaa7c2abc7da2fed93c664ee76d)
(br 199
(pk 5 14 0x1baee9fbce0e76739aee39caaa7c94fdae11b5b99e8aa56d)
(br 213
(pk 5 11 0x4213dc943cef28f6cd86af7386d8c1332aa08271f854f92cf6d)
(br 115
(pk 6 15 0x27f3379d624dab69915b4923ce6912dbab24b4f448adae916f66059a927448a4edaaa5f22b6d3c55bf86db77c8ace10ee6330d5bc843b8d5b2df636b)
(br 153
(pk 4 7 0xbf698c7c0fc956fedbbe45)
(br 104
(pk 4 7 0x49876d6b09d22429d1deac87289f64b5f9)
(pk 7 16 0x93cdde823ea9398dddedad34ffdc69aba4ee72a0700f7c5614183498c771bc65cc2b9ac20d66d36579c6db77cc7cb347e9c9f202d598adb149fa62ae93fcf26e8be9fbce4d318fe738840b4cd9b7d253f79fdeada6104a24311f94fe948a14a7fbb57b46200cd46e126e3e13d49ed100dcd3f26bce6b252f6c8a4edacf55))))))))
(br 192
(br 104
(pk 6 16 0x6d1e9336e68fb5f7cd6779309885a2da2d7a647508d368af91d7d305ac28f37d0a6c9025bfea76acd7890862b4fa9ddceab6be297e260acee3)
(br 153
(pk 4 7 0x33611e898dc16f9122d5881abd9)
(br 172
(pk 7 14 0x11e0d11899f5ccdc154fbe9d18d0aef3ede151ce32416b3d2a93192ac5b9f6837ffd629f20a3c1061268c49d4b6b444ebc06da79b11a8dd8635b187356815fd5dc9dc53cb34b44d84b7ef6d27cc13d0a31ab)
(pk 7 18 0x54bfc4abecb5860a5afdd24b2a7d24e8dc7b9a77a5afd69c4b582a88c94ef140a095f8140a312ae98859b8fba334c0d9d4fdd1aa8626b5a43670cb21881a6c91a89bbcc17fd839ff2d99d9496abae6ef511907f7336abbc66be29b50b12675452492b5fd7149d573c6e7cd2d576240ce61a7aef27da24982db9d39982922a15de31ab))))
(br 104
(br 153
(pk 6 12 0x6189bbc0a9f5fc24fad7bb890a3cb5753e541ba7dc5cd0c153615869d3bc7f844cb5f436071300b7f1303852dab)
(br 180
(pk 2 3 0xdaa51b)
(br 165
(pk 7 17 0x787c4a87e2f63493e83905bafebbc4f5c72879f711fdd54fbedf14a1f06dcc35e89bbde55eba0b7dfd9b45e9f13bfaf28f5782df43174efa7585baa7d0dbe5463511ef77478fa2f362eb890cfb5eb101db8551e2f5d0bc50a3b54a4f89)
(br 173
(pk 5 11 0x6527be7d2f97d75e4becff9f57f931c48e9f4d3511f4a29a1499955ae15bc9)
(br 190
(pk 5 11 0x7d6336063e8ab589985ad51d850abab60d2bb24c109cb44aba7f0fd715b5143e8951d)
(br 102
(pk 5 11 0xd61b050d181b371f68e980fae48e25b8ad3bbcba14e8f0c0a230389bbcd96df625c5)
(pk 7 18 0xedd52181c9cdab8141b12945f43742797d2d68e99161ea74d43ae4b8a24f5449394e2747b3a5a25af44c63ba35b0d76663615de21d85bab24b4dc3e0bc9e0aefbb886e7a275983cda185d9f7552d9b031695a17783bbca1435fd3a6180256a751fa7cfe478523c9f2a88c257f619b27d6be8feae7a69beb5938b3472ab0c9cddbdf)))))))
(br 180
(br 124
(pk 0 0 0x0)
(br 220
(pk 6 17 0x36550eebf07fdac2f0ef7fdcc550fc7d07fd7ee2f22163ebce685486375d733ed785eae64af2424fdcde45f9a263133d58e8cfe9fc2ab17a7)
(br 142
(pk 1 1 0x29d)
(br 173
(pk 4 9 0x1b45766bb4db9c5e6727)
(br 175
(pk 5 8 0x33a52d70a203f7b9507f3a11dfdaff57825424557aadd61d9)
(pk 7 15 0x47e0ff885bcab964e585982bfe5e52a7e60afc3ccb07e18739096161ba2a311642815656660939b552bb392d7ef260e1974d55c66ad24e27379d5d2f22c778de5a2e1304f2362a8b6aba311ccb37a2af723f6aba8b855457b2ce57189af20bbd7f2cc1c35109e152aeb0dfd9e451031b0584c1d3))))))
(br 194
(pk 7 19 0x4d63e268d18a315275eb3d6adcff7db6bf4fc5133d90a50d5b9e06bf45a5b6f0c5ab33fb2b0d6e310ef56f3828d5f268c6759aef86d1d36d17cf2f3b3a54da93a9f1eb12a557927454a29f8c6ad65826d61eb)
(br 153
(br 156
(pk 4 10 0x32bdaf5fab949868fcf42bdc637f647)
(br 172
(br 186
(pk 4 6 0x3746bf21390377ad1b)
(br 114
(pk 6 13 0x1c8782e21dc2abf427b42dcd7ffcbdc6c8fdb1c42189d191c5cd0b735ff7d028d92e5b0db156e377b877c3)
(br 105
(pk 5 11 0x9a47ab01cf5746e9f85ff8987f5fb47b7274c517b1f69c28fc3)
(pk 7 18 0x55a1c9d1e194330b479ab989dcd7fce0addc1a4275591d6b6e3f49d2adb9c3f493abf5bcf8d85738d0b3de60b9d6f3ebf5d1903c3856bf5b8da71b855c7e335e2b5b8d8dd2742d50b5f6f4aa32071d8dc3d373f1ee45a842b42d4a8e4551e7d558d847e9b3c6e6ab5c1260c34cc56bc13d1aacff0adda227ee10b9af4f8a8ad7e26355aa4a3))))
(pk 4 11 0xfe06ae52322b0aac6e576be7)))
(br 181
(br 186
(pk 6 13 0x17db67f1b6064ebef24764f14c7f3db42d3c5db66a5c597c0d696798db50a2d680b135fb356e49d6b4b0b6cd0d2370547a5df576dc3)
(br 189
(pk 6 15 0x79314335dc148f731da580f6aa99856f0382f15771bed86260e89384fcd1afacd576cc1032fa4e1939b0dce2a75a277f6d)
(br 177
(pk 6 14 0x17d6a1ec6c5a329f98c5b0b13c50bd4b74c13fb680692b50f63139a9f89afcc7c501d279257cd851574b7bf167db485827f55)
(br 183
(pk 6 16 0x261b8f42b15711a581a32ba67b350f9527c94fc6cc13fa593ee1c928f0d52bdcda84627fef1bc7bb0c4cc77d08d9fd74becf1b42e937)
(pk 7 17 0x1de0b63e6c8b77b04749eed866b4a661055432f7dbcd679b6c384ad8681c364c61d6f5d0d2b1698284a2f7189bafc68b8a66c5aa8620dfb627f6d9aaa189820b2d2d1478b9c6f5bd627158f9690cfb1bdb6e6e90c4c1058314d5fb370c2815e48e815275ac5548b59a62bdc158616b0efa117a2c6377)))))
(br 186
(pk 7 16 0x6b031ac62550a4e6bbf07c3deabca9574ea96a9574626b5d55575108a9fb6d7e0afaafc5190fe321fa5afad64306c76aaa50c43f4b6d50db34858e2adafbe96133dce5fed9640dad7e73590b0c902d2caf5f9697e0d62b74bbf860ddf592e9aa2f3c61df275ad6c600b61d7b21b0d81bdcc5c35b9fef86d3ed)
(br 176
(br 190
(pk 6 13 0xf04e6bf1b778cf5585a193fac513f93da7ca9087e81f93d877319a8caca4e89eca5435c7b7dac62358ec3d9f914fe9d4a6d655c7fbecf55)
(br 196
(pk 5 10 0x2d52a0b8bbcab5b8c4458d8ca7552ac7304862afab7128d72f8d97de76d45d5b56b)
(br 199
(pk 7 17 0xa23227acde43c1721a93ad6f3c9678b4e8cb5b61a4b799a3ef84cc6c0fc4f73bcf259e2d248dd9df2a6dafc0c8ac482cd60af73d16839b40cda462f9b2d071897dad9d16b6db85f1a231589bcf25ace77baa816d509e43533b26b625b57cb2f36a9257c85abd0d7)
(br 97
(pk 6 11 0x1b9c4607fe7528cebca2acc9e107703f926d8d93a1be2fb69b5913c2f4da85fc8565ee927fcf)
(br 83
(pk 7 14 0x42da2fac8d739f77a7b2bafd7bc807e8e92f20fa8807e0fd59e55ef97c6cf255dc1f5f476a865f793cf33feeb9de1a329f89ec4eff6269d0cafb9f54ae92a25492162dcef6acb5e50df6254a9fa4e924923b9681fabde50afeb)
(pk 7 14 0x99a95b9fce84db3cf3d5989b236d5a17907daeb89989e0ff9b60583ff9d03f922fc1a16d8ddf2489c6e36af7db509b46c150d59b4cbbdfc6bbeda496a8564559456525c53f79daebbd))))))
(br 172
(br 189
(pk 7 17 0x15db6260acf271b7c54cd9f775f807527ed9b4b1feacbf31f493696ab15f8ae734a4f3f93aadeb6852d8a667fab5f9e8d92549f9a1fe93f68c4272081f141463ee7b67d0389a93cdb698d54353663746cf6dc3)
(br 97
(pk 7 13 0x2d42cd1b36cfe6a7a262bb336d1e6d82c28db05acc6be50a904f8a135ff6b3eacd0f906456bc56da26b457f462f9609f167c7f3d731fd05e4da7344567f7904fca7d1eb52d083)
(br 83
(pk 7 14 0x6e2f174fa5f096874d7898d9fc7f1b0387fbbb55e267d872eb69fdb13f9f485773f81fdc298e86a95ee7f66c7d58b5a2da43b6d591cbeeee1315b6a0a5a10610dd218c886b46cff0e0a11afdb437dcbf8f1fffa543d21f93c98afe8b78d1b9f406dbee492d6dc3ef)
(pk 7 18 0x334cd9e26678501b6f0d0c94b2b793b9b3d86998f6f32519a123c9cf4716b1524ea1faff9f4ad0ad4b336ac59b464aadb614035b5fe4168366f910d581a3dfc669feaeeb6d86c6177ca93c176c8eab276d2102f0cd97e3cee4a00d2c7f6d3300ebcc626b52c4e6ccf0781e195cc75777))))
(br 175
(pk 7 12 0xb3291bc02f3aba8e5d2fb59f6c69a26b0d4401f83efef3a0ad27abee8efdbacea2d341bee8bc9a0b1168e136ac6dc967c4d61a88c4e910e1ae8c6268a81749ee8c633d07c2315078c6ad6f9d00b26e7813c9a05aa8794fdbcedfac3452ac21b52aadc8aba0fcea3d7)
(br 83
(pk 7 15 0x4d11904fe9f8d8181af720b1b12118d4ffd34b58e2cfed5c8f642a9048cadf8656c4fd06d7aa7a20bec91252e7e4d571c56e75593648300e496f9c495278320ac55e5aa7344fe59fcb46d66123c8de19928e2f5659a1153392cdf3a9429256577bf)
(br 97
(br 173
(pk 5 11 0x14bd5ba01dd4fcd43cf71158fb440b4feee2445dce9365e7)
(br 179
(pk 6 15 0x209355ecb58845493be4fa1e9796786d60726a10dfad4d80e0fbf3ced64d2b0fe417ff08ac2c95b8229367ebf0566a1575bc952a7)
(pk 7 11 0x156a05598cd0b9d3fc924acabc6d662cffecd0a7f8b1a8bcfec4a2d6608cd483658c232689ad734188a9faccc649594fe2ccd065aa417a944606af841dc0fd7410b03f782ba5e669fd3f848b3ce87dcfefa38b9be484f38befde5364a7)))
(br 133
(pk 5 13 0x9f869ade89d0c58db0d782e5e58623a26ef7d63f254ab259cf)
(pk 7 18 0xc34ffdda9e9064ac818826a6cb35e1e81906bc6ddec6590d1aac9052f36b924b46d66120ff1fc9558c366c94b3fc5a94299a1bd6b7052ed5815ae13591f8adac156f240b6a5920b988f07c94bcd15adebed85e3613305cd84f3cfd6e18a5e6e4a73456ef22958c6a61e24540baedce93649de7cf)))))))))))))))
(br 194
(br 181
(br 176
(pk 7 17 0x4e13c826de2204fc787778b4625513a1eda258a986de4158df3bc5444b6fbc9e64a5fbd8d3279d24e55327af7e72ee37299c941d47139e7392e3956b60be8edcf8c9e35125117c9cbaf664239fc9f1cde1be7ee3)
(br 178
(pk 6 14 0xec15770c71ef85d4c33690b71c8e533251a0623b03c7408bef346356f93e39bc57be5303e32253f)
(br 180
(pk 4 8 0x6f15137f446c6aabdf)
(br 182
(pk 3 4 0x61ed654b)
(br 155
(pk 6 11 0x16641277481e376777833a7c4fba77a99ea3b698e3756d7736ab8c4aa3967af3bd4a7f4981e18954cf5e7f49ccf5b2b19dde68d86b1598a526da8e3398a8f6b31b83f14a1f77cd)
(br 166
(pk 7 15 0x31aaf3e8a2c892720438a6b277a23becab7c8103d86dbf39b58e6d29ac6dcb177a299eb986b129b6c1bad386b125a2b6e7c27e2a3a22ac5b63799e75f688dd6e66b78f37c3722b1d978a6b0f9e0d23232f16fb5df60459fe2cb448b322aaab6673fa694a79d16bb14b4b1dc56888a19b46fb18ff165b528fe6719228555caa32358a068994f599d1e4e7f3747)
(pk 6 13 0xde471b98ada21617ee3edb704b71bb6ca73e3bc6fda3103ec6e80d2b73159c7058640a66346c7dad4fb4ccf58a0dc473eef47d114da2393d0388c35b7bbebdf)))))))
(br 195
(pk 7 20 0x102d61ab718f5deeef28d3eccd12af65a56ec943a55b1c64bb0d95c62680fedb3c811cd641fdb67876fdb40cf9709e06bdb8d54ce39edb1c64ced164f18e1d5eccf56e3f3899b0e7d625bb0c47eafcce7dc1d5555a7112cab120428a94813784a322e1d79c13e1a257d83aaae3da64f0746f1e7c9e37cfac8cb8c0759d2eaac1)
(br 153
(br 155
(pk 5 8 0xcf27653d77aac6791aaef59f2563d3927af)
(pk 7 18 0x7a322bbef6c6dafd8d5085b458fb8db7b2f916ecb42c7a5361cfb149f63e3b29bbe391ede6ac0f42d95eefb4d04757b767af64f8eab17e16fb518d15b98b8e52f7ef0d17a3bde9fd9e5367534f76053a2ccf3170cbfb1076f23a7534759569becc37463744971c43143b9aac648eb8c32bfce8ab352a3defb09e87650a276db8d7b657a3e9c5ccf913e7))
(pk 7 17 0x1334fcbafd9ecd4e7f4b0a6c6abca59fcbc5818ca27413f83e4097dabdb8c4ee316dbacc0db43a1b53fbecb8079f6582065059d4fc327f3574bf79f29589cd4e6084086e4f1966db897867f4fd160fb5b91cedfc518a6087436895e7ae1dc8e62a6ac9b9c8152ab89a39e29dbc4d1a336e4bca714dbc641f4fb689))))
(br 195
(br 181
(br 203
(pk 7 19 0x1b1483798abdd546ea78192aae3b5ed3337b440c3b24e28bc77a3dac5336264a587de7718ef0fbce975cb85e0f98979ebb386749ae069f8e297490b09252cce84fe0dfcc8eac50bd13338325c6b1338b9581d495eeba76d0debd98dc667cf124c61d6579d680eb2c9175ede72db7)
(br 178
(pk 7 19 0xb36054ae32d18e6f715c74f42497145dc684c6305097b31a107778d3b026895132520456d7f9ca9d189d264252b672ba74cfa9e23a665c9229f24dee317cf24ad154c943feddf311992cf37b04491bc2abe1174655ebd9bc92cf57a0542c6951c5922e6098f443041f64f25083)
(br 175
(pk 4 9 0x15ce45ed123817638557c33f8ff66c15d)
(br 176
(br 127
(pk 4 9 0x5ed8e135ed254bce06d131a1)
(br 197
(pk 6 12 0x38da2bd97b7f04ccdc858deb68af7164f9c11743e70fe4fe71a0b956881a13264f6b172749344cafd)
(br 177
(pk 5 11 0x42d606314b46c154a84aa6617be73ef25a92705081aa87a0d2e3707e925b4f)
(pk 7 20 0x22cd9488c6e7b3ee3193186dc6f38c98d9ebf53f2d0e4a4456e5fb1e0a8697bbbcf4378c803d8df1e9fad8c4478df3e869a782785c3e8697baa81f0946c91a207b2fd31f7383e6302ebbd9ac68c3ed11324955acc717af5fab1999ac5cbd86b8c6f1798dac6e6c36e637af116f3c9ad836d168d07b56f31b1f6c167f))))
(br 179
(pk 7 18 0x3287d0abaf60ab99c142472e44af6343455cb87d7b4b9f1c5116d19272855c3e5d7ba797b67a139bcb2af614d15ed0a955249c8aaf684c8de03e37c94b167252c15554f3f9798cbd91fce67)
(br 182
(pk 3 6 0x63224fef2d6cf)
(br 173
(pk 4 10 0x178bf6889a87c81f9fd5c3e5cc6e3)
(br 155
(pk 0 0 0x0)
(br 159
(pk 5 12 0x1b40adda232448553e22705deb100f67048e62ac57e9997eeb04d1eb87de7)
(pk 7 15 0x1756e9c179296e3e284207474be190c59971a7f1a2ef71a14b2eb498d97cbce0dc0b274227b3033f9b4cc792e23d39b4cc9ad207f451c599b5f9333ce0b59993fff61851ad27c9308e1fd112d1dc6adea5cc99a5d7099afc8ec32e1f1bcc6f39699659ad2f391aa9f98d48c75e18b109fcb90a487f715165d2c890f84f998e2a5a06dc22dc57f6670fe8ad263b1))))))))))
(br 178
(br 182
(pk 6 13 0xba7d77ab66b9f1fd912608d378bfd5b1ff1e62c6493214a6fab5779d24935bcd0a35a5de1a6f0359e52ef57d71d93b187ad1b6d3e2304756d167e38ef5d3c09554b)
(br 176
(pk 6 11 0xae2b09e2b5b3f8c94f55437d3c45aad09bf5886c8cb59250b5aaa9e53c6499c959378ab4fd5cde2f6a8e63)
(br 104
(pk 6 14 0x5d062dbb2c96d714da7aef57d58d0e206655adb756cf421545575c42da6234fbe4de5597eb69569d8dc60e3ac6b8c2a9d249a4497)
(br 83
(br 203
(pk 5 12 0x2b57933f47b1dc59644ce5a4d8afd3f844fe4e3818a7dbc9bcc75623ed)
(pk 7 18 0x37b71d89afe4896bf4ccf42ab852cbb161acd5d263d8a92cb199b0dacecc7086246f6f24c6b57f83d47b1d89abc5ac4364acb038e22c986a10623ed04d7959af1fc295e4e2dc9d081b488586b68748aa05088b2aa16461190259274ac943798a2ef4b389192f9d1ca165a5931533625e71747178cc8b63ab))
(pk 7 18 0x4b2fe48ec4cd147eb75a3ff47e2f382999ea2c29698d8184473fb02425539162e963182c2429f34cd6250832b84fda15a58c6969f2e857e6191eda3749234d4ba6a54285d92afb2604fefd91deb6ed80667b78a84f03a046592b3648d440968933157da592a6939249a4e5cb389cf)))))
(br 176
(br 190
(pk 6 14 0x73434b3ad11d8a9b192d591eb5bdc620b9e9690d4a853d3cfe2cf554f154c6e3597a6795d7)
(br 184
(pk 7 14 0x356b318c96a117344c0a9546cea12f6099f27cc684e915cccd626e654d80a07ebd8dc92dad8d1a94eaa962c792acfaaf59d1922c32f59d23472cdfc23b1c242a4d5e2bae3279b2701da33e3203ecda4f30da4b476c0cb4ce9ab5ed13c2327b59b273476cd7b508cbd55)
(br 196
(pk 7 17 0x3d9898aa5730dbd8b8cb3c3219189ee23039474f291beb138bb3ce31718b51561639685c1193898de6233ac1b67aab52d6382cab778b757d59387d81aaf734d2e32e0b2d6b294a56d1aaf38dccb85c0b6dc72d189317193b5aa8dadb5787dc70d7)
(br 193
(pk 6 16 0x795789bb78642eaaae0dc454464b5c6bf75835c6337b0a78de1ae8ebb58cd596ac8f4d8de660ceb1b436acaa5ab35c165b8d8edebdb5bd56f6a2fdcd5464b50a7)
(br 169
(pk 5 7 0x483ec437b865554fd64e2acabceacb0f6d7)
(pk 7 16 0x6b5bb6c513256b1bcd8e6ef28c4cdb1d5cb46203e4eaeb75fb58c561ab8c44ce3f0c34e921de7faa04d75512bfec1dd5e62b27b8d44b8ede1a016ede8e21b8c6f7beb30dff6517b8bb582953f82adebdd873fae9e03599fc9f628683ec1a5d9eaa7b9fd5b03ec0e7f56c62095ad56baced1b55b2a068f65ab21755273213b6db46f8d561a76f192d59a5))))))
(br 182
(pk 5 18 0x138240b6e731648cb1f31b024d528e9154907c62a799db59ee3)
(br 184
(pk 7 16 0x24a5aaa771b3a844e7f0c40d566706dd1abc33309d56f59d4cc98ce96c9e077eb7472babcc6494b1d9c11501f605afd2cbb3a75588effd3f18de4a2b5d7e59a482b9aac316da5a68ab98d091cd14f9c1034237c934414f65b699f6c0ee14702c05ed985862069f992b446f923381610371cb00f8a3788d503966713c09f5c5636bf2d0db3a76dcd)
(br 180
(pk 7 15 0x6a11dfd98eb873ac2a9a26f319c6726cdafe430c62a512abbfec3e0b36d66a3b130817755d8f64266d7dc37de5f953bd44f745859630c99abb8a3b83e5c61c2f752986848ee28ecc3e64d0c733797147707cbaaa72102bbdeb998c732675b7b88d3b1c1331a3a7f57a93cc7bae5705eaf1e05b0cfe55369e57cf)
(br 190
(pk 7 22 0x471b0f98d7e135752cdafc1c218c1f2eca1b5ba15d5a57e1bd658fafc5f34115de2bd3fc908eb53959aea503e3d9f1fccaca38a50f82c3d96ceabdb2dc6c965c9aa542632d25b9b0d9d387f65f3c2687d642b9343e5d5577686e7db67b29386327599d6b269026d82237475313189da2cbc53f821f2f4f)
(br 186
(pk 7 15 0x2beb87c6357b2d69211c2493c509ad6e8e66361f31855f908cebf49b2c08b9ff3c156c9b5fac59ea799c8e0d2c1be298d4a4bea8ac86b8c6810c71f9fd7f860617cf01f2f4f33ed8221f731d95eced)
(br 166
(br 104
(pk 7 16 0x15ad7eaf1b1b87c421f18caa7bac7377b190e6d7db03e31affc9270c02cfeef635fb0c6f6d812493db99ca3fe39491b91d881b458b6ef11877150fcfa7139c9b6e29ca2d029fb7076a74f46e1f0771b07dcd3a681b5c73ac2b4d24a04573f93f95fedb579c9343e9fcf0afdb35d88a59e7f4d0fed)
(br 179
(pk 6 12 0x1ecb02cd5ade4578acb6b27c315a94ce8cea2455a94d711d2cb21f03ef39d40964e90296b25242dac327158519399f)
(pk 7 13 0xbecfe5fccd862a22e7ca4ac0fd73c83e3b40a71020fe781dcff164719668af1b59828154c5c256f3f89ae2cea1669386062dfd87f3d544b3191c9ad66d644d1121dc6f591c6ae62b5ebc634b3e8772b956bc6f349998d2c8e14f758df8c4633124487f42feec5812ab0ce90fed)))
(pk 0 0 0x0))))))))))
(br 176
(br 156
(pk 6 12 0x53605086d5f834782add0dfaf2147a4a380b5bacc0d24d8b55d246c4d5da9faba4a3924de3289)
(br 178
(br 165
(pk 6 11 0x31c54c70ada31decbebd946bc2dbe4cbf3e3596dfe6d13af19912578698dd19b7e4264774645f9199126f)
(br 97
(pk 6 13 0x1fcf53f6d94cc61ada576d9a69f866c3925acfb711c92896a11cbc2ca346bc0e4795b0210f77d7b0d876592da9f83)
(br 181
(pk 7 17 0x49b70cc8ebf5ef1f1fd5e5a19a4b6c8ebde897ebdf9529257b4c45cbf5e4c4a85d8eaf9f10e2d8aaf64310ebca767c626415eb12389f0f6bdbcdf325224682ae7fe48b992a898ebdb5adc0c195f18a9eaf2a6f14f5ec0e5eebe3b1a1)
(pk 6 13 0x56edebe3b698e1a5463df9f2ba1a46e2e476d0bd7ed95dacb41a553e47068408e0ef98d816d422f7f8daf508a8debc664498e92bd98e924719912dacf426f))))
(br 186
(pk 6 16 0x6d5789dac0c3dd69f0fb1badcd843bf8e92496b4489d084f7c1f6d598de06a55b9b0de9facc1f925ba4afa147718c8353e4324e84a328955)
(br 97
(br 155
(pk 5 13 0xf3a2ebc8969a7689d1c913a2cadb44793d78334fb454f479589a48334d668526b6b7)
(br 169
(pk 4 7 0x8eb36d09d4de744a9ed31b)
(br 173
(pk 4 10 0x1256e9fa946a2dee432dc9da75e7f)
(br 180
(pk 5 11 0x69a95d1a7239fd5cda4745b56d9b45c9da66d3f)
(br 183
(pk 6 11 0x13113520b4662271a31b4dad0c53c6b4dae7cfe1589afdee21ec77e4a7a69fbce4e8b3fc9)
(br 192
(pk 5 10 0x13e9df3186631cfc8904eb305af0d16ca264da8b570bc42d16d34f3e69c9)
(pk 7 20 0x7d98a6cfe4fc3316f73fd99a97ee63b17cc605acc54768f365ef74585e8b9faf6181c33822357e8c5e89699a74a9c1b9f791bcc547b3a347b458cda63d0c0b3a37d1a953a25245ede4920faf7a30f637836949f4c26927fc318fe6d62207353f686f7112bda4c5e1db9a6f39a61bc46ccd4dafc56699126abf6e069b52a7db2fab81593cd63b5716d3f7ab37bed)))))))
(br 181
(br 196
(pk 6 13 0x14f4fd086dbd1fbdca6705620ef1c14ddf6e05e386e8a94adac586b63ef8bfc9d6eaf13a7e5207adb6f1eba1)
(br 180
(pk 5 10 0x6d618dc99a75759823b6ab73168d71be3a10abc9b)
(br 204
(pk 5 14 0x2dc0cb718ad0168696b47a949d258fb6f0dee7f085a668f6c48c4ac462a7e3c5a1)
(br 124
(pk 7 17 0x1695b078a20f7af716eb42121c1c72d1e0b91f04a924b72702ca78e5a27528313e1c787051dde49ad9fd0f54af5ecd716c33fcf91e8b3140d3f6b529fc478dcc543f150a29936d6b470571d26ff0bd6c2a6b45974febc922ab347ab6dab463d797bbfd867f179f16c231)
(br 88
(pk 4 6 0x4917b557b5795d242796af61f)
(br 40
(pk 7 15 0x1b271b8227054f20a6213a53a31e23c9dea95aeb9ad7e542bc382bd2fe3dcc546f24364138afb731777ab8a5cca852e637ea882931e6b1557add3f1f4253db44e223721d7ad)
(br 184
(pk 7 14 0x2bf1c9c06d1f21b27c3209fc5bcc92d66e1b6457b921c71ca912ae3508ae927143938d6b131513a2ce21ae67c6db0c1a1f3e2a14daa5688be7067e9c45469050821bdc7214fd1e726f3e5f0d048a98f1ef70a31)
(br 172
(br 210
(pk 7 15 0x1e5ee7f1fde71f006358f1e63d7154f992b90ff6e05b6c6efcc76d9fc19a665dc0b6dc3d992b895edadb223bde4ff8e3b437a795a6381566f4628ddcafcef13570efb75fa05abbd392cd8af75f8dc625b98a058de9f8610f9ff53)
(pk 7 15 0x2bcf4bf5361e39fc5fa6d4a2df1d86db14c66f21bbf5ec3d1be38173301c198e87155dc070617521b156b0a639bd3f1f16e331c102e6661adcb799d3e4a13c86b0c311e89c66840d861898637a7d7ad))
(pk 6 10 0xc717ad842d7b459b0b8b65edadc94270a2a7272502d9c949dc56ad3c315ec3e495709e9f16abb684f0f8d)))))))))
(br 190
(pk 5 11 0x54536d52a12d7b797c0e853fad5dc65f71adc3786b358968ccd689)
(br 180
(pk 4 7 0x52af6857703ae5ec6d5e5ed44c633)
(br 204
(pk 7 18 0x8e06da18c4d5d7bb15b816db3c832940f1f2c4feb30ecae06ac2dde9fdb68f11155703bf8e63ad26708bef2f54a3c87e96ac6f8d0bf6fb5bce050bdd16333127b9ecfaf6c744819dbc9)
(br 196
(pk 6 13 0x6381888db6c55df130303eb1acbafaee075c060b2d17e3c2f5cab778eedce3bc0907b5dd86c7bdb6863dff5c98bceb035e6bd668b1b4e33)
(br 88
(pk 4 6 0x15715aa1dd7b0db5e4f)
(br 40
(pk 6 10 0xd8a925560ac72ff98c79ceff9f6fd63dc465b7742a5ae3d3ceb1b49152be3dee0de3bdc6e4f8633)
(br 92
(pk 7 19 0xf55c35db94debbc4ead865abfc5361836d8f5866c36c3bd97b0361ac4b4666b77af6c72d3f8ef5ecff7dac0e44abd6cbe6f69d539589c4891fc7f0ff81f44866bfc5b27b0ee5c436b10f562e4ee2bf5ec6dbd85b37811fd7d896b6d85fb68943e5cb46e1)
(pk 7 16 0x2480cf6af75d6aa487cae19b92894852586db1b67f8f6b6d1fca94b5c99abe1db95c5df6f0ddb8df021524c786e86f7618336a950a663736a66842afdf6f16ddec4362a7af77961a1bd86c1fec82d6840cb49cabc086edcafb17b882058bb1dde85625dc0c6e46a642dae8d7b1b6046e4eb1c319df)))))))))))))
(br 181
(br 178
(br 166
(pk 5 9 0x9d66c710cb68b8c8e7264848e964f3e458d)
(br 97
(pk 7 15 0x10e1e2a4d334756c4e03e2b1f68b284d055e707c82654f4825f033d1dacc7a9e3cca713d2097edc9c87b6527061e2981938b45a56bf5ed161e34b76dafd7b45cfc91ec201935d63e5308d7b0d03c94b42a40b79e88d0938ec4eccffc4d86d15fb729c90acf)
(br 182
(pk 5 10 0x3237a594e48e9061f967fd5b37c98b5f1e4c5be93a2a5)
(br 224
(pk 6 12 0x17eb315b18a9e1a1f2508a7c9037855fc971e39568864afa448692d8d4c2fc1d0c9066d866b12db7)
(br 169
(pk 3 4 0x59a7e5a4b7903af)
(pk 7 17 0xaeb10c5c6063784f0cc2a74a66292946e9f0f47f5e27adacd8e00d74ac4dc98e0635acd60920a91b81f5e03c9abcaacccac75777acc63e568d13378a40affc9e4c92e7d1602acd1ce29686644e6a2c6258b35e56f4f0a902bf459a2d67923afd028b13ca634b3458ec5ab7638c54f37c931d775752966cd6d850babf55f1cbf0d2278fe5d6b10237c9f34fcf))))))
(br 182
(pk 7 23 0x5b816a51bbcbce6291d085379e4990371979f6e48d318762a248aadf0cfeaa65491b8ee9e6f0dea42aa073ce6371fe7d0b3a7f8fa2d8e30f6de4fa44b2783e18ac3b7438a4527cf97eb73bbde51c231553d3e7daf8f7f449c2381f994db0cc3a4fc7733fed)
(br 192
(br 169
(pk 6 13 0x270cfe56acc8b71b0dac0d7efd245a62dc55f93a599d7c6771afa69775fbcebfb65f93e18538cdbbe2f63)
(br 175
(pk 4 9 0x11ff68a3b3d62b30f98f7d3f)
(br 179
(pk 5 9 0x6787c107dcd3e1abe458bd7e9e7918a8b47fc9f644aac9)
(br 197
(pk 6 14 0x53ca4375ab99f1c31474a9e221bac571d2cce154a23f0aaf3f9b98e5abf5885d62674926689ebbcc558851045b6220935289f7c5fe3a7)
(pk 7 16 0xc6278e31bced1417786f5f7c2f2d7787d33f917497b930bdf98c797bc956f178501b1ebdc79e18fe56b8d243240b8ae35f529df5cb8629759a4a94b69e67b14b0b1268dd3e144d7e2d29a5eae268dde4379978b)))))
(br 190
(br 155
(pk 3 4 0x5a68591d5b)
(br 185
(pk 6 15 0x23a5b6c2e8e84db4c6323bca29e37bcf24dcae96ce4fbce634b5227c6ebbb6b14b016966f6533bce13d9eda1577)
(pk 7 15 0xa9bcfed93c39222ae61f92dad112c0fa59525a04bbf974369f8164e62a3ac407d1d31a12fc8ea7cb7052e23c2aaa799f6c4b2e1ee85564ed98f34493f87c6f31b8f3f8a17717ce2c50c93199d9e27e4e669b92b1e29fdb44f033239fcd81f2ecf6685d9e18d889f6afd)))
(br 196
(pk 7 18 0x37cb6cfeb106f72f2295c79bbce60756f63f19cc346771dd755af44d994ceaf186bf40fd3363e0aa72f46e221e1ab370426b0d758f83411b79381f3f2115d1fd269c1bffc89c82bbd7e680d8762148dc33b1e69094356227f9adad052b31b86b2ad1b3ff31d967c6070838f99b5881df295779ce3844e0a37818a61cd45cb)
(br 184
(br 230
(pk 7 16 0x8e06786c7c7d4b7c47054e6cb45a7f07a58bb8e0f73428e19ccc924eae320d1df5a369f9fd66bba394ac7c146737275fa63f33cd036f5b8e07e59ac9e5fa40e8a2caf574cc4c67c759a1055fe798ea4f1b3fed)
(pk 7 14 0xe30091a4da11678685b7cc3612782af6fe281fb6f5dc84822726b40c1a307de39555db9d68d8071eae111587e1bc5d10c7f8ae4e97db3b293a15a7193accde683b72e7fc1ba20d275213e1b3d16db23f3346b9706d9b5ef75fa1c52411730f35ee924d08ba4e8e8b6d9258fa2c67db71e6a10a0509c3d09482aa91cb))
(br 180
(br 169
(pk 5 11 0xae8b61accfe3606cf06e0ace3600d28f60601b3a3d93a95df353f)
(br 173
(pk 4 8 0x4c50d1f9fc733310b5ff9)
(br 185
(pk 4 7 0x188551caa0f826af3dc7aee64d)
(br 203
(pk 5 11 0x3747b475985cf4fe6723810b7347b15f2bb7cde2712fcad26fe29b03)
(pk 7 20 0x4e09a72e60bbe6f4fc14f8f63b731537ab7df170f81b8df7cfee7e5694b1981811df6b4b3024ec9e2a4f1c06f68d1aa7f637c72682ae28165fa7f77e3d9b16608583ea79c97eb8b1ec3c546f8e2f3306f8e4d15f1c9a5c63acc640b8f61fd115d9c0b6b4cc6f694fcf2ae0db51c1ba5ccc0c7353c33bde667f2ad1f2b4ab9eeae47d65d3fb1)))))
(br 204
(pk 7 19 0x1b6dbf1dcc766d9eb7589240d6f9a2149873e90b1c536074a670858fe084c6eaf58acf344ec74cdde545bd4e95e7de61378a32d60fcad0056ecd2aa14b7f007b736d9b66853ddeceb3439ab57eb7c331c0cb586b731d099e5e3e3158e5bb435abef99283eb4b6d2d16cf6d0f0c3422783f7cec66afd0df063c9f52c704829f4baf06a83f7f9e5)
(br 108
(br 224
(pk 0 0 0x0)
(br 216
(pk 3 5 0xd665196887dc5)
(br 186
(pk 5 9 0x7971436065b3f56e3236ad53c81af3357c13f1f45c917)
(br 166
(pk 6 13 0x53c9d62a524939fd8eb145a040471c6e32bf92af16a511d1553c47681f8c358bfb53c6fa21f)
(pk 7 16 0x4936dc55d2498e5249d22ba6883f6de7f57a348b55ee463a85a4e78629023752afd2ff8a8e47b1d24147ad9fc9362279debf5993b1d5e6393ac4280abbc95993e6f908eaf3f8c449878f4fab6ea93ebadcef2bfa769e118dcc7491eae88c0c5c9277385439ccddc5b789c1b8678f936dd04c71e81ec828e49ef1274e67cd86e1)))))
(br 186
(pk 7 17 0xcd2389e859e40806c313d751ede48153d77b54e640bc81aee86bccd2056805ab7b2503a56d3c902b4a9e8b2fd2b6a59255e891fc4f0f8925a469be2496b1d5e2e443e9f07d2348bbdbe4da44cebefb18f83e06a52dbe2789f36c72d5ba1913c501954ce07b699f6d9a313262c6243dc503274742bb99)
(br 166
(br 124
(pk 6 12 0x2cd5bdb6b12b7b6939121f4b420aafe849e793cb6c289afdfd87e499e2c3e95079b6999387f8a1c8ce7f2687f440fc5b680f6736c3fc52747)
(br 92
(pk 6 13 0xb78f80ab33446f862d87d690ec8127b8b0678b3be3cfe2396a7be83de28524ea3ce55c6e3d1be39c55fb738a999fd5ce674e7351af)
(pk 7 18 0x11d8e15fd572708807fc471c71fec95799c2a3b4742378b6d03f5291fef443e9623d9b051310b0e64b1aa1f4b0dd86131bbbd93ce0e3986792fd3f9df311be387f454ab71c8ddeec311dcd8662f96719cb32ae6414b1de3e296891f6df)))
(br 169
(pk 4 9 0x2cd86cd92af032660ace5abf)
(br 104
(pk 7 19 0xaf23a48badbc7f26886f6e4e2b83d0ff45662a06372bae828e55e1fb6fc738221c9de90d6986f202ae83f1c6e1be3e5a9a6ff84b25c44968878dca4375d3d21b9c7a08aea568afff9ef0b78aa56d49b138aadb6cfe0cee2431573d13677ed38a5dadbdd867f6789f3e05b2196a94bbb4461ca74ceef24e3ea5f331)
(br 161
(br 197
(pk 5 11 0x629d267c72698e19e3eda4e1fde3b6b1f36b1fa4f20d99666ea5)
(br 203
(pk 5 9 0x7c6e673f8163398a9f20e3e017249ddf66a56d)
(pk 7 19 0x98edcc464e3739939533811e8950151e262a3721e8893a2aa18b90e454d147fcc55293b6aa862670f98e438521c4dcb9938dd4be531716de174282c9c7213edc3711438aadc9d7ee92dc0b18a098fa95a261b1479ade16cc5490ff794b2c6898ada2bf4574c56d4692be9f6e61f5f6c7e7c4e375b974e4a7f3eb73b44e5267dde33)))
(br 152
(pk 2 2 0x63eb1)
(br 191
(pk 2 2 0xa56d)
(br 203
(pk 5 9 0x5df6d6e1996606f75b93aa86233ae8f55eef8f6da199249aa9f43dbbc6ece19e1ad)
(br 197
(pk 7 16 0x180c42c9b686e231d3b5de47ae8a88c9e3837d1927149a260c4ce2a8f1f67ddf8e146381e8b6a96fc315e57e8f60fb1f2dc7209351ff3c83e3763e735a4d2605b317eed999a2bf7f)
(br 83
(pk 3 6 0xc720bbce54aaf)
(br 209
(pk 5 10 0x2bc0d5caa4e9982b57c70352afdb4ab9e7f)
(pk 7 14 0x18e216d109e92438adb6eafdee7f36d79a283da3d8ba0a15e34a3fd110b24ab95d7f86e9c75282a07296720a94aa2a855ac9abb942f990b0578a40ccc673d078aa0f2b1e4c554cc835eb7c81d5229f157f6c393a20fed7d93ec2fdb7aee705d38fa3e54adbb62d52887b925703eb5eece03fc53fba7457e314d18164d3fcccae936fc9d)))))))))))))))))))))
(br 192
(br 178
(pk 6 15 0x34c6921a3b1be2e63935778c3fb8c6606138c61290d12e33472db48f9abd85e71610d53f6c9fadcb49f3c0319df55)
(br 153
(br 187
(pk 6 10 0x225245afb6e3c08a9f9e84be74459087cc55b974e216abab753cdd2c857c42febab39e8b016c3f385)
(br 173
(pk 6 11 0xbac45946a96bcf86bdb8cae03be2ebdc22fd742bdc1ecfeb3ac730c56157bc7c23570c2f9a1761a7050b83909355b7fd57272d139149d13540bc36dbcf9d55)
(pk 7 16 0x258be6c2c71eaff0211c0b68afefa5b8caf9ac3f395d8fafe2c13edc31ac5e786f6067196e7afe98ecafce3f22fbfafc0fe1818c644bce5f09e7ab38ef7b65b91c86c4c715ab933e8f349f42b516bda7)))
(br 104
(pk 7 18 0x2bedc0c1303c73fb355bfc84f2d6d4709fec2968dec4472d840fb4fed863f917aee84b73c7d3fd89625df1d096a38cc842bda3b142da6dc75bd70dd629a26623b8dcfcb0c669c7366d593936f9879e5c0a0617b72f9129a217fcf1a37c5e44ed8876c0c177f5fe331b257b)
(pk 7 17 0x1f47ceb51a93f593c2a93669fc596c2960622c0fca2322f42472e9c68afe4a95fd2779f6d7b08f2d162f57268176db89f96829865b6709240582b5cf2fdb91ebdb8d2c89062fd5bd07b42e34fdd1bc98a472e06be048ad3eb57b4e33))))
(br 190
(br 104
(br 178
(pk 4 7 0x6311cd1a136d5a489ee3)
(br 166
(pk 7 15 0xf04444a65339943f7c67a2d9d6f5c674938dfcb745c7951eb0d6207f3d160774d55723ab4bd2df0d16d1a4a697c22473d4587d9e077493d62c30fadc669c1dc223747512714e287d026d84744c4b5caa27e28ab45baa723777888ec4a1f03f6963)
(pk 7 13 0x1b16dd511154f87c3b8c315367f3eb73ed813cda15fb6cb44d1c5d63186632dc4f379a474261aea1db58b461b58b28c3426d62278772d03e84b4bf45abbbd55a38cc5f0f97cceb5a2c666f08856eb5a3a40c9)))
(br 153
(br 184
(pk 5 8 0xda11dc859658aa4753e965c9666a2cbb8d9f8667516cf57d12d)
(br 187
(pk 7 17 0x17ccafe08dc3fdf437d851688eb12745a5974265171587b23a2f9fc7b7dae852fa936c3f7bd8cbfa23b80cb3aca5f8c0db6cf1befbb48f6c8115598a7f6531a34a145bdbc3e459645e1034488f210a22f4868bbf)
(pk 7 13 0x154f86ca1f718635d5a7fcf16aac61c34abdbb3f34b766acaadc6968e051eafc3fb0fa5e19b3fed84758b02bf4ecd55add1608e198ac6aad39e61a24b88e9e9b6977e2d3b661aed8b3c29b606bf0bb6d1f361)))
(br 216
(pk 7 16 0xca36b32ebad6f3968185726b57ac4a5819ad26b7c2258b877c32382e92fee1854440fe1b14d8192534318efb4b50a704f56cfe96d10542da1d36ae93f50ee8da22b492b7856a06bf38b6e38a3207e497429c5a574464adc9a38a0f975f93539b79c1ddb)
(pk 7 16 0x24a58b9fc0b248b9fd2d3f42e34e79dc64b0c6152db5d1e19d1b8d0d3adcb20cc4acc5dfc2eb2beb77a6c36cb6be6cbe85697edf34c379d098c5d3f074c303b49fc7f034f9e1752798c1d205e71bc0b2d598b))))
(br 184
(br 153
(br 182
(pk 4 11 0x3791d56855bd9adb6384fbe8b)
(br 230
(pk 6 14 0x857e8ecf275b8186c7711eb4140d7eb71b198cf5b8de3f9af73024eb71bc30377fdfdb27a7c81d10da14593cb)
(br 216
(pk 2 3 0x794e63)
(br 169
(pk 4 5 0x318193301e3f9abf2d)
(br 133
(pk 4 9 0x38b988bd61bdef89ac34e8b)
(br 166
(pk 6 12 0x156e33f946cef94b18619a702d2e2c5f4d5b9398a05a386ae66cbe62f94b2903ab9164e8e4b2779b7cd2bb3a6356fcf)
(pk 7 12 0xa4544d3f7d8155650b263639b0cd80c9969c563b73e6b8f90a3135ba38b735b63b81dc7a5a7de8b46ce53e563f84c07b4fad552aebd78872905ab07b980672e7e5c436ff21dcabdbcf74b11f811b0f7ca5edb356ecfc716a59b956cf730a63828ddcdee988cee7d1)))))))
(pk 7 20 0xc552dd47e528f3d4cda22ee34b25a93d9d3fa6724cfcd5ec1dbf67d9a5faa16969d9e5cb62c62ed2f6ade4e0aceb35b47f49070803e8d8fc2be39f6b33fa7ecea58180d2e7d3b8c7f09fb4d993cdbcd664f9f3278ee37c924adc3a272d31c21683a8648309e4dec4e06435d3250d1bcc6f20eaf7b6da89))
(br 153
(br 182
(br 185
(pk 0 0 0x0)
(br 172
(pk 7 15 0x4d5f27f037b6ff27fab2fd5b9de6a46907baa79a79ea68071fd03f29a9f5deac163f81b93a998096e77f7ce3e0e703898167be5c9d5dead9734ffcd18ded9b60fbfae4e899f947b150cf347790c5447cb467957abb2d3c4bbb9fc540efe5a37f71f1b02f0c99b3c8ebf3038637c7399f5b6c30db6791dfd8dcaeaf5ff76fc71b73f26e73eafc6d2d5777d1)
(pk 4 5 0x15ffaf71b6c6bbf180c571f)))
(br 193
(pk 7 17 0xc27b1d94f2e626866cab709ee2b1f3789ac76296f866efa100cb41b2365943fa6b144c6f7d0a39fd618ac5868e198c0d096ebf68aa934fe3dc7344f46d8f1e47bfb623b6d6e58901a5fda67c63bce49825fd42af238dd6a7)
(br 169
(pk 7 17 0x149e169c35df6ccd7275330cf3f8c5cef0502f4644aacbf618cdaf346bbafc18eca5fdbc6e7fc3e355edb3d3402826f8bf95dc96b3b69987f2af34157f7c5d351ccd11559a35f97c6187c8ee6afc9bc60c3d392728c54a50e151dd4faf07d68bf4f6226b6d5d8606b15f96e5)
(br 166
(br 173
(pk 4 6 0xfeae072b98b86f739ab7a7)
(pk 7 21 0x18ae5cc17ee51ed5ef55cfe371fc28738aab9fc6f4fbecea3a695c9abf1d1a6b1d3c58be9a4e8b17d349dc9167f5262b987a9a8b4baf9a459333143c45a74744cd8fafa6b1d179ab394bef2968bb77b89a6deadeca62abb1cf23607d352c326289ab77aafd1a72b7f1e188b3fb59aeadee6474cdeebf1e52dd1df90247315863935159feba7b1))
(br 186
(pk 6 14 0x3399a0f6bbadd8fb0cba4d7be78724e6c0cb7c8ade6c0cb50d2c592d035facf09ae0b8d8ebb81bbfc8b40dc633879a1d8b5343632bf59b75dc0d1c061bbb83f4f)
(br 189
(pk 7 16 0x1ca5bbc470cde81ccf0385668981f0ee5571453d343dc755b157703595fa389aae55346bfcd373edf461e8d1d75fe3b98472a9358a630d1bff30a2664d0737590898fbf45ee18a6c6eb209c9a0fda2076687736b3d1e18ef09e55b1c6ddf2d5f371f)
(br 197
(pk 6 18 0x7a793d4cc7ea0f6d1c78c51bc6efebf7fe346e8d6aba68163459a5b1e57936e9fc1b1c9cb2bfdb)
(br 179
(pk 6 10 0x63c3268db1c3998ab37da688d202fcaeebf6309ac63771aff0fa30c53fc1ed7730b1bbbce58e52c607a21e5c5dee3479cc9887d1eef63374f)
(br 203
(pk 7 13 0x2ac5a074b2bd2eb89775ee7b9fcaf1a57eab06575f8b5c15595ee9fc36ab16dd23df6f2d4b577a7f679bc3ede8f5be52cc64e0de6d9e5b3e1b5f8dcc7dee3c30d968775ddc74f4d)
(pk 7 15 0x11f75a2e37b793341ed8fb45863fa2b722b7dbbc378771c6fe07b779de0b03872e7df866fc8ab7b7933046c96e8f93fe782a379c85637778a9c87d1e6c3b96d3d3431b44fb7b449b743edee7f3141878f5c9a56550631bd570ddeb7cafc18356368e7afc4f0c3e647b0dc61f4fa6cb))))))))))
(br 104
(br 180
(br 209
(pk 6 15 0x1b59a631cb288b3d5e63aad9e846fc877be0e8c6f2aec30dbcb0cb83a853837638db560ea946e84ab06e901b1c860e955def8a5ab63a1ae4e8e3c8dd587afec6f8e85877b)
(pk 7 16 0x3ba7c27dbfa669b8f6c36d856f2387cdac4dc3dbd6356a40f9e863ba7d4783b913c95ab378189ab30361afdb70df05d5989a2c9a07cd03f28e2e1d09f02a9d5fc79b4a8dd1c0cc77f1c8f7b9fcf5debe038743d8b6040e6318c8ef37c1dc74258a106bbd708b1c6dcc867929d64f1bcdb1cc774ab6388e9f577f6e6febd23cbf7dd877b))
(br 182
(br 196
(pk 6 12 0x1e6ad8edb156c7f20fcfa15dcfcd5bd619628586bb8cc051d90cba89427919bbd7cba4b731478dab0e91d)
(br 178
(pk 6 12 0x3caeedb0777d5ac5b59e36cc576f0e9030df247204fa7919abeaef819b692da9d5f4fba49f5f076788771778aa9d3c91282af1b5627deae81d16da510677f1cfa6f)
(pk 7 18 0x8262a3a51651bd93cfadce3890d34b5888520c9df223a7d5b3ca957d8b361db43d7791fcae948c2f03a2da9fc733403f1b6e7875fadbb71e46f87616303e4bf5b71d770621dcd5ddef7ab843bfcd597eda231be3a695b95d1ef69d0dbeb0c3663aad7ebdc0fc1f6beac6fc86d0aff7a6d0167d2a68ddd951cc7c319df)))
(br 178
(pk 7 17 0x2d258bc866036dd596b69121c6dc9cb55ed15fb690d928e3c5678d2c58e2628f63ecddb58f916ac59556654901a3ac57fe4677c494c40fd5ed6890691647198028981d1ead358e06d19f7c9bc05b32571455c469705ad1af3faacd181df425f5897d62ba33f26797ebfada2f6963)
(br 186
(pk 6 17 0x3681175dcb43b83f7d692fc2102c7c0efe197f021d22b2d032056ec7beb4ed28807c89f55ee61def9bcd61b678bb1d770ef7d8c2bc3e9f2ee290289)
(br 166
(br 196
(pk 6 14 0xa4ab01dcdde23a89db5f1a3b16798e0593e06b916e2b6aa88b58ad2f35ce6dc0a225d51a7f1ba686da71cc7779b763d72f94a9c5f226ad3549b619b98f)
(pk 7 14 0x55b6939b6dad195e511998e19b3d5ce50e190f140fd1989d12810beefda8f5745d59b55e510548e9c0bbe3a3494eab40ad233b10815fb100fbe072276c810cd638e3727c088415336d224475601fef58883dac404e21a16aefa6834051b8a86abda3c5618677d69b7))
(br 172
(br 209
(pk 7 13 0xc55b98c82849cda2a858ebf15d88b4ab2d3183e558313a94176d8adebcbf0176bcafd33b11a363882c549b716b46ee8e63afdb59a5a7fbfcef529b36992b93a6298d08dadd9f81)
(pk 7 13 0x210eff28223151e8dbbc9974f5777f4868faf2c46c2d58555fa490059b0e6330c9aef721f2e97eb1cfe7a2687757077ef62aee8e06d2abaef636e0b55774351ca55dd8115abd096d8b457e0cb72931d7e144d02c8ec3639b8314c75c8f8f814263afd08352ed8c67f2fd7787709e5a063bc87b35739482d5d8ed))
(pk 0 0 0x0)))))))
(br 209
(br 185
(pk 6 12 0x259703a5a37b5c92cabd2c0d7bb72b9fdaca5cdd1987e52c37c92d4e369275b52d59949fe1)
(br 180
(pk 6 12 0x165f69fc23af9ff6819b5ec372c0786210336bd8be68319fded36f2475ed380b03cf)
(br 193
(pk 5 11 0xdab35b8191cb4b30384dab35b8b87486f62f8bdbaff3fa12968b1f2dcf)
(br 178
(pk 6 11 0x2763edb9e47174b16a94279273c9d9abe976e164812a64cd1a3451d6ecd4bbe37b6a1060d1bcc6bf7b)
(pk 7 19 0x7a4fdbdee4d7e6781ec519873ef364c54b4213f7c0c6c48ee1f69c14d76a130e4b1f3661cb0b6fb6a119062f84f5a5e4fe92c7d3f420c7963f65245d9d6a4f9e2d0347ca17edf490379319682e6bb4c56696a48189f17da8f6cd032dafcfb700d670b6b3d6e4f7b)))))
(br 182
(pk 4 9 0x31f190d83658437b64eb76d)
(br 183
(pk 4 7 0x27243a0755d4ada9d892d)
(br 179
(pk 6 11 0x39934b823a170c811b92736dca4709aae5d24aedcf9a10365c503ee2e5368773ab31b6a1a9349646aa7c55651eeb97b714aae0de66de2067cba10c64d61f315a1a4d9ccaa7)
(pk 7 13 0x186ce98d9aaed4b82ed4b7280b71623db9fb291b5997da4b36935aadc3a14b86c4971bd096b02da33aca1f79732052c734fe58df262c2dfa36d669fc64b96a39b46df86c4934c50aedce8dcdb7298cda7))))))))))))))))
(vacT 198))))))
(vacT 144)))
(vacT 131))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, true)] (rootF 4) :=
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
(vacF 194)
(brp 78
(up (br 84
(br 97
(br 70
(pk 4 12 0xd3f28109542d3e87f490dc63b6b)
(br 162
(pk 5 11 0x3361871575298b9e94f8d3d296c550e1a647d5d29868ba047af751)
(br 180
(br 164
(pk 6 12 0x15ac7b9f4bb5a5f89ee516b1e45d14cfe2d46a3b6e77a799eae814466a119acb79ca43)
(pk 7 17 0x36d685166d916d46c9ad68a5d2cd66b4b459aa2ea5850794849ac2af73027f0582447a39fd9a336b2e2c9fd7e5e6d38da5e7b9fcf5ccb3af2e9fe9884244223137b9ff35ccd6f515e91e4b9ee98e65cf5ad0bd29cec2fbf11957974bca1eabdccb84c25354d59d9e139789c0ed61942076b8b6d975d4b65732eb5bdbb))
(br 92
(pk 6 14 0x3d2b2d64b1fd81fca34fa6b03ab6525907d1d2c6c5e810a6ca7f09542d3b5992bd355ada67d17b9ed9709d696b352e5b9e3287717975dbb)
(br 169
(pk 7 13 0x5706bdc5ece191775294e962eb2852cdd259527b8a8cb385dd454caf4ba8d3a84bcd3848345c6d2cb31db285d30c6b232467aaf0d5ad67f5eea569b583367a2da8d46a1bd194c03d40ad66aeb97c47af751)
(pk 6 16 0x3c95d8fc55e7a67b6ccef22f6a29571e55ec6d4f2caf73a019489c0d0fc76d6d4ffe27abbd5e90bcf575686d632e2f3283363db23fa2a96bbd59e15119b6b43))))))
(br 162
(br 83
(pk 6 13 0x2cab976f75901e525a7d96defa619452307ffa509ce197a51f606566b711d514b406d32f3d23525)
(pk 7 15 0x861cfad69f01ccf27755a95191ea1c514393ecf059fe14f2341729d17bfe3a33dcaa77a97585a1049922046142340f9172a2c502128b81df404ec64ea85b0b53a1753b3f4add51a1953a1aeab2cf8ffc8bd2155d47e7d4b6870bc51f4bab827ff0854f8f456ae8fd3e11ea81fdc2b757a576840b1f9251a5d53a1ae2e9d3))
(br 83
(br 166
(pk 7 14 0xb17181fb2877751b3189291ca639c56d6af6a0afc4e239e58db56e363a3ca55f5c6acf632f14b5d8acf59c57038d7196a82415317b8dc8c44f42311cf6712bb3d8895e98641be2226a1299c6a2232ffde26739c671cf9ec22e2789595)
(pk 7 16 0x7f47a1fc428a88cf3e924a5e1aabf68063747d918e721b9dd94847ef94f11108bc55d74f59c5d22f157457a4f23414d2d758f0b78bc81a236324a2f0d9fe3fd8254b96de3954e8ed0c1fde936f4b792f7d224ab5f5054bcc6ca438ad708bcdd0aaefa4ae2f151da5b3d9))
(br 69
(br 188
(pk 6 11 0x5d2f1db582f53a7d1db5f56bee1d5f7352f192a21f27f3eb5b2974ba7a136479431529b59f7a852c8d)
(pk 7 17 0xe35da1fa7c64bc5d64179709c684ec653fdc63f8055b7ff09ea38cf708ad38d4350f5c1a227aeb7e00b3584b3da19f45ccf62b4254453e422f23f67b3d474e1423ff8842c38430a2a22f35e79572b974b0bc7fb9bff4217dc6b2bbaa9bc97388dd3))
(br 153
(br 48
(pk 7 14 0x18c9cb4bc455eb2ca2180492bc429e89d9e0a7e2d402129aa02cedeea911384fe212546de44b2abde2b292970a92c9d74bacaffe17885319ee984c44f6fc0bb51df54b193c8c96fd00951e22a5e9f25a3857a4ff)
(br 169
(pk 6 10 0x2efbab61a3dbf06455e5c65ebc2e52ba2f78bdcea76c624aaf963f67559cf65d7f08612f1353fdfe0dd3e5cfff85)
(pk 7 16 0x5643572f1d9ee9f509da8041b5c6a2f0088c794aec3aabcee7f66a5e54b81795730d652e6375bf0794942cb026735d3fcc64e5f2f4c5303f2eae355d571a8d51c275ca4b9a6bb2caf18e369d70a28d21aa1655760ccee13c0d57b5754fe2b639f9fec1567fb01f1a2a25139902877965e7c4b4f977102b2654ad8ac14c635ffbdc9aa091b82a91ed788d9)))
(pk 7 19 0xf2555c0e37733d1fd767a9f50b32225c4fd4fabd2c44b9e22fd728f12e174f91974ba8e8428c85f99e88f19ee071b88dcd755e221a5d8465c64b659f1697557939695b98a8534b955308965ebe9027bc975d114ba747519578555d2cb9670a7c8c03a5f89e25615cdf40a3c52d7d88e503f0d1db5f563))))))
(br 82
(br 96
(pk 7 13 0x471a57b05e23dc4f59197891f0f4349ec4f23ec1436b0f712a7daae9b5b6f47baad3ed5767ac123eb25e07af74f627e991f0f4353d8c42a0d131509b5782ab252cf74b49146714f81fbc123)
(br 162
(br 97
(pk 6 12 0xa9e91f4ee38824f456324f9c4a3b74b64f8518ca7c85df056a9c58234f49c455a85636bec5e60a7e71423208cd8811794d7e8fd1cfe3306a3ca50e991)
(pk 7 17 0x13b8c852d634a2545e14dfadd1e010ac23858b983ee36264788c8ec76b632982444c92879441b1a273e320789a7c1a0911520d389e88fbba74cef04d3d9abd254a44f6f42bee3d5b85e45479b3f9123d5b1b29158d188471a522f4fb5944651f))
(br 188
(pk 7 15 0x1cc670b21f84ad6c10dad59f39d94b06d8943f03f60ac8d53d9507f95b6982304fda9d59430af59de609de86d7ee74696cc1195f6b4ee35f713551827530565750c4dad497dfd31b0b626bcc48ccb1d52c97ac86bb8c4c4b0b755921aa91e5)
(br 97
(br 153
(pk 7 18 0x674c66de999c41a6aaf9f458e22fe7ca31305d2daccfccd8598ce225093ef9d42f3e71d36d8325e5a674a6719984e5d95142e369a52dabd6fdbb2bc5f08b79dc4c8f822322b5e2f13dd73c2e7a7173014b)
(br 181
(pk 6 14 0x15ea60af8bdf684239f08ba4ca2e17bed2cc18f3aa58b89a7cea2f1e2d234544d3e96e9bb3c45444bee098211cf8780ebf135271)
(br 195
(pk 7 17 0x1c22f2cca452cab759ed0bcfe29cfa14e154eebef6cb878b53faccbc6f0c6d613f16a3f86a95997591811db19fc6067cc6704feb284bc0c6f4ec1054fe52db2f9e11c5ee6222a4d2e37b2aedd84e1226714227204d8ba222e6ce7693993592f0accf5709ca5d27149a8dc22b38d6cffd460b5845648e6a2b6797ad4b)
(pk 7 16 0x1d1f5592bd3f5919220688eff436b2ff15304e8d764604677e8d495c7ae6bed34d7aff74970da07d45c23be264fd7e265b7ff465e11fb1a41e9d1e5cbee62f11a3f21ae8ad964f0b8085eed1cb37502c8fbf88666e60958221f51a88cb87b6e3fb3a40a7032f2e83e998eec91f64f2cc04d82a2e46f77503b9cb))))
(br 90
(pk 5 18 0x139e8d07bff3390c65cdde53653e60bc5acef196b3053ef12f4b)
(br 69
(br 83
(pk 6 11 0xd0562d4a5c5e52218afbbbc44bb6d11d82d696734fa5978555d2dde22755f69f6a5d144545a58a4552d97994f48a4ffaad165c4357a629fae714abd310167)
(pk 7 13 0x344d251534c4c14fbbcb8bc4f8b9c03de1b8d5d0683a910d750abca29f0b8d0b8dcc13ffdc5a5d4a6e912bda63fd2d7c51078cabd2d2da7c4f2cbcfb31ad54b152f2f8a9093a2d9ed42fd4c3babc6bbe7d312e1115045752c4f21e538d3a574b1529a7efb67))
(br 83
(br 153
(pk 7 16 0x3c4bd161b3556d77aabd2c788a88bbcbc2f5fd32beecc64d2af84bb8b2e3d1fd2fdf0b1de6a962a279745f7dcb62e86a7c863297969d05e2d8f45849f7dd574552ec8557e363b4b01)
(pk 7 13 0x1ee8606a1f54b18fbc7521a7c6e60918abbcbc63c7948555e1eb30555ea62fbb0abbc04b85e2e633048875233d0d0cceeafd6b2656bba6d63b58a6269f23970db591cbda8a6b27b8aa1ad97534dfe7f57d74b45))
(br 153
(pk 7 13 0x77bc55e2edf7522965d03c06841e6a44777d2c4f01226ae7b3b8a445ffbdfc94359dc9ca6632b4b2bca97148b9e2f74ee847f8db5153d0da3fd8ac65643785856d55f914b2f0bd85a9d3c57fd85a98ef67df9f194b1bc236452f16339bc4544406fb)
(pk 6 15 0x5c6f6b17ae98c648dd4be631752778bd74c6ea51f7258a4b98dd7c40add55ea65cc63427e8a7aafbbb945c893eaf318debec1)))))))))
(br 90
(br 176
(pk 7 14 0x4ffdc6de8c6d31b0a1a3931a62f10a67f057fd85ba8516d955fac513b7885842d85e25ac7f8f48ecff2a9e96b29a1d3175d30a5ff43a91cfb96e36618ff699a789092a8d92144edee259c48b71b3213de2bde2710ae6ef0d9f)
(br 162
(br 108
(pk 6 11 0x2667fdd5a7ed31c4fc10621869315fb21b219530ad3f21456576f0d3c2d69590f9dbc6f2c8e777b28ca9e247a5ceb)
(br 101
(pk 5 11 0xff69854feebbc731ed63c9c6ffa1d65ad453e53)
(pk 7 18 0xdc0e87064bd947109bfe0dd7e0fea76f1987e3b7cd2aed63d3697d131856213bfeef065d49c67563b4f8d6a2495a78586496794bab1dae97b5892bea1d3fe93a8252d3e76f7a5af28514d298a7c929c74c3c71008f5ffa8d90a7534de924a87bc2881e115afda6153ea47142ea3d207b214b29f6b1dbd55096d6a885b129a4cbd27d0bdffa5d90a06610aaa9f6b53)))
(br 108
(pk 5 14 0x927925baf2f10a7890f2f4e7b6b1c14e8c92c389ba432e90d3bbcd7b29f6b)
(br 164
(pk 6 14 0x3ee9e272aa147b946ea3ce5e8b20583ca614a3b9c7fd9446e495c634c983d859446e5587ee42ffe1614a374bc393b7cb1fe7600a6fe249542dc85b3d5d4c57fd85eb19cc6e3ef)
(pk 7 12 0x1c8371ffee4310e4d7485b486c6153e5eef05d9b954cb957b587f94c1e148f23cf376e487e277bd3ef944b0a12ebf781d4abc55d70503bbfdd3e19ecd457a411f3acd67e258cce16ed9)))))
(br 97
(br 162
(br 92
(pk 7 16 0x5e2997464a61308a63bd36b05e06b23056485977d37cfc10642c21821e3b2980d4e99197dacc9e96d642bd0c90e14f566d512d760f0777ecc10aa165cbff7102149a97531bcc16b19666d6379828a03d30fe14c116d75e91a305e95d71)
(br 81
(br 77
(pk 6 13 0x14beb74fcadd0277ca88944668594cfef71ffd901eecb47488d385b1a115250b1119570f)
(pk 7 16 0x10efb7fa6f8b9308c1e6c26bfcd144c15fb884cc15f17b7052f8be51052be905ce2216ef82a7e98c397dd575c43fd9313881c64988cc3eb0b8bca260af95d2dafb5191108afd1facc8ca4be87de6a82cef9824ebb479526b75a05592d3bf5e95f6b3c1035ff1ffba567d8e70b6a76e2ff035933ec14d8d))
(br 70
(pk 7 17 0x14442feca28710bfb28e999d43a07cb58598286f262254d47222350de227377161e4e07e585ac8b845858f49c143e476d6f05318702aae0de55c127e4f05ac456df0783e9f222cf1343df2237cb322adc1fa65103db3ad62ec1)
(br 169
(pk 6 13 0x59119e8ecd4359439112f6988c186be9653f8225e2306097ecffc5313914a7a6d6c50ee6229bf82473fd025ad1fb3dfb3d23b5f2767b36c85)
(pk 7 16 0x3f6b2157ecb765adb352fedc6af4e78191405bb2bdb99e8a533abd236291a0cf74c3b36d14bf19bab3de92ff1dacb040b9445cfc18120aa79d0764d7427413031593df52320f0b8cafd65858242e07992b222d237b4ef8064fe45c5f75191117b4978cef96b1760cc41bda77c66692ffa4ba9a542cd531117529e1656fb)))))
(br 108
(br 81
(pk 7 13 0x35abb98a972fdac6c578dba4b473f3ca2fc8c6c6b537339c2d96f2bc8aa55bbaa1b20cafd4a5dd417cad66cd6e245a1cb6fcd509aa6d891582a95af2fa4732d59cad6576bf49ad3f3fa94dadcffd3f3fe7874ae948ce56b4e122f9b5ba129968234ea53c456a5b75f2ec1)
(br 176
(pk 5 13 0x9fb6c29f625d45373f12d0d91c9ca5698d4fd9fd67ff8623709c42a71b75f4f97)
(br 92
(pk 6 13 0x2bcfe2bdd2f255ba85a39e4a27475750b15acc58d4810f807dd252453381fd32240fb252e10bd6579e0a628637e5)
(br 70
(pk 3 6 0x46fbfaaf636b)
(br 169
(pk 7 15 0xb6225cb5e92cb12da1d232a63f6b55a673ed661f0eeb22a5daebc595db9b1b68748cb3acc54bb58b37548ae6719636d08aeaa54e5dadfb0932b58d4cae97ec0d64d82ee91d72b6dfb1859733a5b0c54c0743862f4acd76c85)
(pk 6 15 0x2ec96d4fa85ace0ab3b2da871d7cb120cbeda5222a55de7b5829455baccd4b854e633194b85b31bd2dad7d56539aeec0c36b55d9759cf0579ebb63e2acf9d))))))
(br 110
(br 176
(pk 6 17 0x2a01cf1388bf025c56a5595d96c784793b52ea55da7eb2371f86c1f298afabdcea36429f8da77a478b6bc6db6f812781a775d3)
(br 177
(pk 7 17 0x23dc6ea85ee2394684c82ec0afd4a9fa3ba88906526d8729ee2b1665d08a97c164799e6a995d2f3a8497d8bce2b4caf2760ba1438ed1dd4cab4365a8456092f7a29818b9c4762fd3)
(br 192
(pk 6 14 0xbcb968ecf5d574a40aaf6a0df9e676de746a5a3b5d6559bec5ab2ea339484c22d5915a1755d0504a8c0cca4b818ed0825b44d75d35de3)
(br 186
(pk 6 14 0xce0ab30cf7dd6eb3b6489012b2b3be52ba06af6d178410b7936fbeba6d5fb22e1aba40f23299df8c33aeb3d3fb215afc19122e529fd3f0f5186f04bd6fb)
(pk 7 19 0x5432164283e409af198d1ca4b7032ed86b209033f94602c6f37ea1672f2b7a2d766a765b7d890d4736e5c17321900b032d076707df33acf056d428b6a5e34c777c3bdda682a5e3b051580eff501e5b99cbdff6d3388eefbd0d80c859c6f28efdd)))))
(br 80
(br 109
(pk 7 16 0xad3e96d62684bccf33c565ff5f2df5e2a5c26da0696eb95a817b2a1cbb43fa56acefba95e2a32b32ea31aafd48252bc86bb9e96877ec521509d3e90fa976d317fb2b898ada79e5cd6e21e175f173831159c5ac5cbfd38781e173bc13f8254604bf66c2d518f45bcfde52bd0e71174f878aae94d9)
(br 101
(pk 6 14 0x5f6caf139388d46328abdc53e2f15caaed465c9898b50f539aabdfb2151a7d7604bccd4bb699fcba1be099fe5b47ece87748512e84575b1c4761177d979acd5ded9)
(br 115
(pk 5 11 0x3cdf5ff0b632853e5c7396d648a9f4fc5f77d080e527f124feb)
(pk 7 16 0x3ca7c28c566c4d08b667406035b7dd45ff5fe626f10b6325c631db897c7917672fa1598979ba410f3368f6b2dbe2e0246d6912f57edc85a4a309fd2670393437cbc43f2f1d219eecd49fcdf2e29b5f8950a64c9d2256aa589b2b50542d97655d393cb2f3bebfe04ea1f8b6c4cf8cd792da59442196d6bab936a7c4c550b50a36b2b4aa45f2d14425e951d9))))
(br 100
(br 186
(pk 7 15 0xd8b9f4c9498dd5cc4eaed62b1446f4c57daf83ccfc603039aa928ce6136a519ce331e298e77533818ed0e074223f7081a53f67877737dbc135e73367384ce57ad099af51ab9abd6ab063f)
(br 176
(pk 7 15 0x399d63ce352c7ebb7b96e731333ad4fe2a5d76ead6399a89b6c6cfe5de6d5448f7d61b01c782b2f1fb50fe5de5cd0a74509b5ad0ab3c0d1f9fdee1529237305d31cd6607b9a739e74f7cf3f97af)
(br 164
(pk 6 13 0x562dd76e65c23f7be99ad16d24b6d76a99e29a299eef8c985f644932d1d8ad35aca4fe7391fbff16c0f1f5ffb523)
(br 155
(pk 2 2 0x132f)
(br 171
(pk 6 12 0x3f60e0f153e94b985e4099c668948147e8ecf4b260e51d6684fd99736dd78fe2a52237b84971b)
(pk 7 18 0xbe141d5c6ab31ce8447ee0ce4c653a7e2b2dc137322a3f1e99cf6c174b03675ac99b8f08b9f7339718c52705825ac02ed45866a6e3098ece5b6e75e8e71b27a9f65e32619fef822a9bff59bdd3b68a77c4529cf23014a48dee2de8f599c8edcf4cb85c699f4baf85048d9cb9c2098c86514fe5d9e3f))))))
(br 92
(br 101
(pk 4 8 0xe512e2f1585c8687420b93bb7a236b)
(pk 7 16 0xe6873e95e1b33b5a5c58e6d64eec663f0db5a19fc2f09f74435784ffa189ddb25d624d5ac60aca5978b82585325d0eb2ba36878e7439b2bd6c7e17b5acd0c8c2cf2843bfc2f30ba7e5ab2a68717f97320a62d97624643f974390d642bf65fd62cdf578b85b0ce5eb22e16eec3c32d60b62eb21e1b874fcb582f4b3039e8ad64fa7f510ba9))
(br 96
(pk 7 17 0x351511bdd644cf464b2059164d677a6f9780a732c45b6d93cb4cf6fe37a6f9664d3d1180ef9ac2051335037ba8f28beb27af72f65db0f49fd778cd8edac0a09841d85519c5397cf4e2b45a26f71755d7db6bfdef96ca7ed79e01602c0d9c26070b764bdac118762313be6f28e2b4d65af6ec07b8c5185bb25a7b952f214d2bed7947af76ac1)
(br 88
(pk 6 13 0x250ada8c8073f8485b0a7a0dfbb5ac5c8684354ff8ce2277fe8a8ad2cbd9ac90b3aec67b26a30a8b982bb8ff7)
(br 72
(pk 7 17 0x4c2d9fd5e389cc4a13a320f39858f02a7f720eea782e626af04dca963eedac72ea579f79b595ed4a4663f2c8ec5ffe336ec966f8e3ffb593a2d9762471af972fe5596097f5bd0255e2a04ab6f208a67b2f5b6b34b5735af4c464e7285b6b43)
(br 68
(pk 7 15 0xab22e0bb12902f726232e16677e327fc26466a0deb567719225642978feefd43f3a9fdd238c124cd47fcf2059cf3a609d28ccf76f91fac71275d9fc27eebe8f6b6095185b5079c412bf478841cc135590a595d03f2996b00e6a8f2f7fec2c5b4304e2f36ea12c2c0b9d667f090ad60f237bbd)
(br 94
(pk 6 12 0x6988abb338b55e0f18313facf7cbc18c664dea449822ccf74def7f2ac83044fea0499ef8be60953216d6412d64f719b4c4f7191225e7970b6b)
(br 124
(pk 6 13 0xcb6f8e37a3d9dd66960bdf4b28c85668f3e8bd905efa588d0bf65f28d1e0ca7945181fe35d8050ebaf11eb25930576eca8fe0fe96fa232a8fcbcc65c590b94f70b)
(br 60
(pk 7 17 0x3f6f2060f11df724ee3c9465c2e1f0d95b9b6ef9c6bec102b9a5bb208f2cbaf1c8b55e96b2be0b9dfba2b8244626e4d52cbce3d60f04bb9acebc842f065d422e97df6fdb5b90295ed4bea65bc2c1837dc6072facb9d7a59771)
(pk 7 16 0x59f19825c2ebe672f0ebc6123cc3f5ffff805d21c5d2db42b3651d5eefdbff4e5fafc7d6c4d509e9ab73b9fd1b3389a60af97592f2a077305d4f044eeba2543f00bff2f2bf2f18570cfbbfcbd67d9547ecaa3389655e3ff2f6551804f5d239c0a9f83d57c862ce2e4f47bacdc9ec3f59ade167d))))))))))))))
(br 188
(br 98
(pk 7 17 0x19ebb7284d4cd03e1245866571b84b7fa861ce0626ae8f09b346daac7cdf71ac8355b7d2d48652d64b23374b2734b592cdd43feb187253b5c7893cb123227cb6fb123160e56b)
(br 83
(br 142
(pk 6 14 0x76b543626bb42c4a0f16a11b093c5f2b4794881659de4b1234119482ae9fb1dda52ce2e39f1c93db049f3e846726aea5ea16549f1943)
(br 124
(pk 6 14 0x699686e1b15bb174ffb9efb697b28552d0d893285486ca42d89608ba7dbe608a82a1aa165b7d2cfa60f9f7e48f3058c7fe0a0f15f2e2e3)
(br 96
(pk 7 16 0x116f29f0844b3343f55bcddc4f82cb41243bb175c9aa7c1df2f04a26e3592ba925fb82571b54fe513e87f7cc6c10850cc6077d3e608d00555808e75aa725aa177c4ab204a14724cd4a83d0167f9344ab29f0a2b1b2f2d53d5f046c92c898e77d)
(br 102
(pk 5 9 0x86fbbc5ec484c39265e3b10dabbe85942f9885a8d)
(pk 7 15 0x24b7fc2501bbdc0f1f85ad538ab8e273be081eaecf73bc3f495c8baa748c739eb3fd8fab56f9c4259f3a94d6e6a3fcc114a5b7d64c1f25b914e2ffc568b2d1c51e539b24689283b2b1b1df7dc567ca7c4fa97fef727cacbc359dd745ec742c4b6b2aeba0958cbc3696bada63ca1c4762312fb8ba5d2f1ded522fdf0574e2a16e4be60ac9cd4eaca7d3d8d43)))))
(br 153
(br 156
(pk 3 6 0x3ff2f655d0a71)
(br 187
(pk 6 12 0xdc03cf6f912d372c60164edcffd754b31508866e147a36071b97c297dfd6e72a872f81a9cd2f)
(br 102
(pk 6 15 0x1d40f1b050e763e77ebbce3bfcd4d9fec48795d73ea074f8ccb57275a74ce3036da7c640b5d91d5d7db9f345a7de12f)
(br 108
(pk 4 8 0x362dde4150e36fda1df)
(br 99
(pk 5 8 0x1753e373503850ac1277c21585be75422f12cac4cb50b905d3)
(pk 7 12 0x1ead81e071b80ee31fe5e3b093895c6e754b2f191d958980f087a9fbe03afe9939a87f8ed56127117f4ca27a6a431fe5617b2aec3ee39affa1dc65e17996f8ad0b53ffcf60fff721ade3cbee3433e0bd0ca27bc2328ed6f7d9e0e2fba9fffbc23fe3f17cbd94a6cf010905e760f12f2a9e985))))))
(br 69
(br 108
(pk 7 19 0x4ebb3ff15f961724cd77b3a846ca34589fc345eb1169f4299e50db2bff2d57f2fedf09fa12956e4f96b5deb7707fa15f65f2433ab5a49c81def9ada0c6b1e6fb6f34ac430adaa6c490ebe36529fa1ab27db41f298094fd7437949b24931b0414eb503b4cac64a5ffc92a355d4f8dbddb4ba9f0a60f3)
(br 99
(pk 7 17 0x12c77ded613febb5ca359f6a51739ffb900a1d3e578fc99642a5abad62dd34e566d1ce07369681f34c63dcc12f85a84b5583dca4d73bd3e8728cac5424ffc4d3e7539049d97492826c94c074ee9f5dac9fc12bafd93e3b04d585)
(br 96
(pk 7 19 0x7d4f90348045d2fc489f2f1de6826723b094fe577e8fa9fd310eff0a0042d6c0a1e07806b8b28b260a5645946bb05ffc5feb215c626a1607d767b7fef42a3b34d0c93047abbc609c91e97df12c2aba7f2fb88aa746cb53f0e70e74377288511297950ac1b5)
(br 102
(pk 7 18 0xc49383be9f6ea0771616d70fc2521f84aa200d0b4fc93bd3e361f53e2bf728c6c1e4c1357f71b1583f34bedce449f53ee3b49783fa8c91c90cbcfabfc4e5601d75ca5bcf6010a0562639dd5084b269d2498597b04fad46170fd3e40afad3cc2e878ff039300bff182d6bb0ae37799)
(br 117
(pk 6 12 0x15dd5cc0cc13fcd65e3467a2f6bbe6b6312dccbdaf697c7fa49f575cd3f091f9f53e6b49573899fe073d0ded2e8ed3e60b99785)
(br 115
(pk 5 11 0x166eb98e20a51923b02776e55ce3ba49735d6d4ebe5e21eb192baeb5d0b)
(br 93
(pk 5 12 0x2d37698cb6974299403de9f491acde7e0ace2e6b8577ba7ecf612e417ff)
(pk 7 15 0x4f8acae573ec91d8bc64388ac51cf687dc64bbbdc240e6e57e6e4da2197aec647f1d946e67d07491652456b54e292dd1cce686120139fff9ec267d1581c24f57ed0fd4574ba87ace6ca7d144653aea489794fa92182274fa0b127c94674cba93663f10cfb7c5d5f03e549cf62b6b38cf85))))))))
(br 176
(pk 4 10 0x4f9236b7625b4c6d61a9f)
(br 102
(pk 5 12 0x859e4344494e3e7d4fa064bfa10212bfbd4bd4e839b55cd08dbfab4b0b2fe32d389)
(pk 7 17 0x73125cd2d7c243d66263bd2cef0f5dc9faacc5d374783efb8cadc9667342c611f9bacdc9e989179ef783c9b68fee517b597fd9ab7923fcafdc24a63a162d491ee5b77032bc5aec9b69ac5ec6e4478055b03b58307a8a9004929897324a1e522b3347faee0fad81ebfeef737d39a8852fb99467c65929f224c6c74362c46e4a04c7e589731a0e6497bc99)))))))
(br 83
(br 162
(pk 7 17 0x17d94d7f9d58e51d8534d6538dd8e40249418262ed7865dd66fc0933a06ca6d7fab65a56c1312dce2e409761b5d83423fc37952fb42471fe8bbb8ec5c235d8de322b9f2f04601750a3d75bf15add4d7cb42eeabb9140c130357230643c76f4bc0f15598ec26bf07d96ef7cf2e25a175f032d5995e693ebe3fc0d7e5ac1d3)
(br 80
(br 156
(pk 5 11 0x460b2d24b5d1ebb15190c6db0dd0bd1eaef74b1110d09509dd67)
(br 166
(pk 7 15 0x5ba9566749b54a1e5234d7e0115b3aa6c75baad0b389ed5e9f788c88864342a23e2a68a157793f4223e207e7c6407e0f94d6979be5e3ddc9eb594c46298d098bc57c47178b5cfdd86b9ab135dd8d610ef2f56fbe2bb9009acd56763)
(pk 7 14 0xc72dca578ad089856fce2cf7c2a4b2b8a89436770b623d4375f65150dd6218557d750fddebfe325f8583cad1b4bca178ba5eaf55f90d974bc562c375d3d0167be068a89fd46a1a2dcb625ae866c4a7dac472d3a1ee23945a425a5e3b154fb3b5df87)))
(br 153
(br 89
(pk 6 13 0x7a3b335811b1dc58bc2fbfbe0d359aa1723c8f7a750f1ba6814b9cf75d15a74a74c7a15b5558ed34a3d745f4b5dca862f494ca0abf84711dad)
(br 91
(pk 6 9 0x4c5407ae01eb98c64bc74abcf8592f5c6b9ecef9a5250e4b9c5ff5ffcef155701091e8e7db1cc699df1dad)
(br 92
(pk 5 9 0x13bb3f85f117e27b8cb25e86873897e0701eecb50a6ab8ce7)
(br 93
(pk 6 13 0x1302bbf7c94d55c572f1dba454494e2f1191d8496802af78888c89844e70af1aecd457bef4b8762fc4c865e3bea00abde22232265cbf13051b7a2fbd4bbb2dd3)
(pk 7 18 0x21d5fecfe29097259f774bf096abbe0ebff13d8f05efca8ea7a14075f9ec79d4240bffe7b57350ae6bff8a9771024e2af5fa18d407ba7d5780e773f843f495c90f3dbc4f7dc530302d95f8d81610c8ae73f85ba36ae5e1c82f53f81deeae7a5c0af722294d2f73b0b2f10bcc4465de3b2a0201d2d5fc4077b8ed0d4606b1cf7ff2fd492fdcd4e7)))))
(br 195
(br 155
(pk 4 10 0xbac755aefcb591c24e2752b)
(br 190
(pk 7 16 0x1a6c48e6d2530a46ee50e2a9f0cafc0d571e84860adb7a9d54aab1b85f796195ddd17fb4c28994b047558ed1b1e88d1c68c6c814d55818a647174faffb05a8bfe27ab6f21980406ab6d43622cc22e8e3cceead9a81a5e68abeacdb715d7031b4dccb1b3d355deaca1da7c558271a3eb)
(br 192
(pk 6 13 0x73132e05f9808ac01ef0ac0239c9cb3b7ea69319e80473abc5642af6d4bcb5c1339c56d4da40aeee8c1589e32c1a328eea3072eb)
(pk 7 19 0xc81b6bce55971b12158c8fe140bde778dd4849df3e130c84ab60aef5fc795e3703a3fdc8f3fabcab71a2d8cda6dc75dcda0d1f96b8af2e651cf2cca4f8acba68735797e30d47036a1d562f1479feb9e29a066846d36fb2e965469f558a11123bcaeee80d6371a7c555e5f58d3f26557eb2ee2ad6ab0db6aad1c23c76ac10abc4ede6f))))
(br 99
(pk 6 15 0x194f1478aab97a2faa585dd353feb4a52b1f69e5d568a5ea074bbb3041bb59189a94960e0501572e11a15dc0c4b494477643f7)
(br 176
(pk 4 11 0x6b5f0bdd46de4fe6e5f1b0a3fd66c703)
(br 96
(pk 4 7 0x13d68db5bdf280e1d85157bcb)
(br 95
(pk 6 12 0x2eeeb167f9691cda0c47295dacea8659795c5f6540cb3f9b47f9fd7ea5472e2950ab976baf)
(br 94
(pk 4 13 0x18c9ec46988cabf2bc45e9f2f8d156b)
(br 190
(pk 6 15 0x56cf5740ff15f53a9b0a232cc47ee8658b7598511977788845e204ab9c8dde0bf180ec576ef26553e2b67fea8f5dd0d7)
(br 196
(pk 5 13 0x719b5de1abb7536aee95c61b22ba842691efad3bc351e86be5)
(br 155
(pk 3 7 0x4d3d7557cd5be5)
(br 192
(pk 6 12 0x215f8acf5625c0d2c6b42146b572ebf5e639d86e4e2cb703727563b45ddf1318e373faecbf1b6a38bf2ec081a1a5)
(br 145
(pk 6 12 0x652ebb7557238debb81a1057a86aeb59d7dd5b06ee44574643cd62eae06579a0d9baee0781)
(pk 7 14 0x275d2d7ed6ba1bc5d813d3610395ac5d5d081e687973adeea9f26ab9fcba5d88ca3b4bf2174088f60f2efe87c5dbe451cca0bab89e5c731dd46cdc3dcbf1950c757e32e6059a9f9ff2879948ebac7754fd0d98bf96ee32a3b3456f2e4d8eeabbddc58065bccd1ff4ff2ed)))))))))))))))
(br 181
(br 162
(br 69
(br 92
(pk 5 9 0xa28fc1e3b0a52f70d02bbd4e89dd76f8d2b)
(br 108
(pk 5 10 0x25ca3fbf388dbdc14a6014e369306eeef3bcc10657532b)
(pk 7 15 0x71dc3ab62fbd0f0ec3b0f0a0777c1ee5497d0a63ee051b1bf40f4c42488450a7e9390e32989bc5d721297665312f2a08fe6f8c8ae5e32be4943c4b4d3d42a7d3fbbf7706ed296320d31ef03cfa98ba8524c04395aa92b0b779de653495df601c4efc510c808502bd2f8a264274ac336ea645b340b771cc3bfa5b8aaee3b37b897c64be12751febf679bca6c1)))
(br 176
(pk 4 9 0x7637864891bd891b9f0df62ef3bf0b)
(br 192
(pk 6 13 0x148b7aec451e372e8a850d169be1e0d23f67b28b28505ed2fb3e5f9697785028d0b7898dccf6567b0a7d9f2b2fdde50bbe9f0ac4637dcef0ec7f8c97b7)
(pk 7 16 0x14e8ec99e9de2deb3235fab663acd08ec2877ddcbc1476668254e88c457e0a3bbea42905bba9d1d96ebf02ddcf20c777fdc328f55b2913575150bb49252f040e52d2695d1158b3e2ed37c3c28925727d095de222ea2d5b1317c2cc840ad211f3efcdf2a57130bca856142b17f798877ac4ac17cbfa6b29d2bbbc195a3f28d11f651ca1bd94fc17d9f))))
(br 176
(pk 6 12 0x1ff18eca2392f03afbc815660f0ec8ab652af0ed3af9501dcc27868c0a7625acbc6f5f9f0bb9fecfd64e06e9)
(br 190
(br 196
(pk 6 11 0x6d0b7486077888d160584e6737243118e758d6e4ef52437888eb86dea221fbfaa2e6cd67e501e8f4b29735113cfeeef5)
(br 166
(pk 6 12 0x27eac509cb9851189ed315b86499f446e614ffa87b1fd1407b70ffc60f912ce9a1036274942d767f474e540f85310b0fa739ff973e26b68ef156deadbb71e95d7)
(pk 7 16 0xf23fc0861fb9513fb5f774867f29f18011fe14e6520f264313b93bda5858b9dceb00d9ea2494dbc262311292d21e130653ca1358804440ca41ece159488accf4261e110ae921dd042c1ee4bed7445df94d60fde4079f6eb3c7813ef01ed7243018a7de4352f111d72d543f1bc44f12bbbfc9c94dbca60fc5327b115d0f6f5d730fd9c1ce5b5bbe1fb93eba4af5)))
(br 192
(br 69
(pk 7 16 0xbafc76842b1709272d10af8c81d5dcc025daca9cdc6d62aba28ae990ac4f95767c283216bc03b5ae89a9429e7bc57ee05212e3b22171dbabdca2e6ae22ef7a0bbcc7e4fb58b958d)
(br 153
(pk 6 13 0x240e5c1341f60f2d84d8ab71b93e86e8532adc764405139f575bba9444417af2fba85439476f41303bc4457cb84729e97eefb97e0ab773570b798d4eabe5218d)
(pk 7 15 0x1e2b2e3c412a4bf139f0dd2d743c8c58f35d6b01d7548c51be7dc60dc5bc46325d951c3fe10a09b9b581cb837855d6b3fd0fb83bbeba324451191113ee6f7c09fc7fe51db5bd32aebc91fc79ac5cad0a7c2b2a343e86a7d8911cae315ef)))
(br 196
(pk 7 13 0x21297baec4de20afbdeee69890de22314486f11183f214d28ac7fa845c667732fb9ba86f7191f1201b989eaf11a1cb36d9e4efc675e684ea86ee08a1ea960ee9e2bb8ed7435c60dda52c35d207ac8f291edf6750d627bd3f5c686be5)
(br 69
(br 115
(pk 5 10 0x2ba8ffcb7701445debeaf19ca572e1e3b)
(br 105
(pk 6 11 0x17c9d76b36b0ba5b59cd0e5451979995e4ef0c1ff94965d761a8e7b8aaeb59cd3e776e25b3d7d9a5f40e5bb8d63957c3f4f944472802008b795c59b51cb7090f)
(pk 7 14 0x1ac9ab81d5b10e1b831de5172b1c574566b1737190f01c0ac9ab9ff8cb9501993735e172b83ce342bfbb9d4275fbf299477165f23f26da8e9f05fad5f251bf6fabb0b729f07522bf1bbc9c22f8dde965c6f428a32f557b5a1bb80384ae53eef15ab9743862baea7ed7d5b76fee01ca728ec88116b27eef7c5f28d)))
(br 153
(pk 7 15 0xbb10cb2056aabc8edce1025f8ad3934be988aefb2a3d669481c4cf2015b87d74f97e303ef2227a668d89b120c52263b3cb129fef3d3a8d1109ebeeee07dd4b871c7e2bb497ebde2159689afcbfd8fe8d2132efc6f1ae9f16abefb0fca2d031da24204f7be116e8ef9036925d7968798fa58303eb95ceb8911bbe54fbfa6f)
(br 102
(pk 5 14 0x193d1647302ae9f269d798ca10ed1c478cb91213c6f)
(br 204
(pk 6 16 0x5f0e3969fc4df056a84d395d421ad6069fbee7692fd78f2ea13eff8916bb6db8d0213f5de7b1f7c8e5)
(br 216
(pk 4 10 0x189735f62176942ef18166c7b1d87dac81)
(br 86
(pk 6 17 0x174018bda7281fb98edad0f77cfed93c0611c0cdc3d2dcf8c644c53eeb97bc79372fd5ea45f205af28ba629f0f233cb9b12ba189205ef2ce7772ddc2e62b991c3cca12cf85)
(br 110
(pk 4 6 0x8e52063b2d01e0685d6fdd)
(br 208
(pk 6 14 0x1c696d65f172f8bf32fb5a7d890617dbca3cb2b6c34bff416a7d2efe5bb8b4b6f2ba81f7501abb99a3f255dc360657c671d8bbc2e973e1e4fb5bc9d84f)
(pk 7 15 0xffb2b970fb1395c66538cba12d5296ef024fbeb48ef4fe245f2f30a2aebf94192c750d4f9445d5f892bfce5fe8adb9b8d7dbbd5d9e5f9f425badcb770377c37b4bee8d34add779a06cf0a3c69fbe0e52599e155c4628bd08dce7cb95caee69f59f1a583d2e1f38d5fcbfc15dcad75e1e65793b))))))))))))))
(br 190
(br 196
(pk 7 14 0x373cafbab752fb5a5771a3c64760f2e14848c8de10535bdf2eb2ac61312b10167938497c9c162b0a7ba62048994d7ef11e0af7be857ef40982cb450bf12bbe8458d73aff4d53f68fc17f1ae7bb3c1c13dff17b9584b5)
(br 187
(br 91
(pk 6 10 0x391123ed5779e85c1e5881e6b507f81ca356c64f6fad01e7f7ff7d3e2a15074b0db509)
(pk 7 17 0x624c4bbc6e35ad94601078e55b4fbd361fd2d7faffb120e07989c2c047f2fa7d5ce7fb74cde802075fe370fe01cf5d4b536241f690a5739663ca452cf2e17d8ee3d8d2ae73ca1c5f3dba8558ab67f91ead95b0af424a0ead9ea1c6e5183ce757cd1e9639a192774c489fea5da610857c2cfab6050f43856c2c78195048ea14f7ff1113fde6288a9bf))
(br 102
(pk 7 16 0x1e0daaea03a5985bca1cff510141d7e864b5f2043fcf078dd5c9d4fe10d7d0fee8f3c7ffb573d9d5cce422590594c87782efd5ff6a9ce1c67f8be1602053cbbd2f349d89079597c5cd4a41e2bae0fe0eb1cd7fe1102888ca4aefbf843f99390f31effcff619156242b15baad1cc2d7efbe302adc6d389d75d6ed9e12038022ecf857f6900c4eef39277d0ad)
(br 169
(pk 5 9 0x3ff2cbad89639abf258858267c2eb14bb48557)
(br 42
(br 133
(pk 4 9 0x21805851378cfa3ca4be8f0911)
(br 91
(pk 5 10 0x39cd273d2188822266b7d9eae5327090f4e6fad)
(pk 7 15 0xffca31c9b291106ca67f9ead2140538251ad37c4c7c9fe1c85117b1e17d0e0b5a4294cf84d56067f02cb4965c790aadbdd0e7f97cd473ab6262b214463de80b7c05bed52f0c7aad8a3292781cd0ba661e858f169bedb4727b71ffbdd812dbe17c1d1f853ff22f7077e5c96eca3b5dc39fe4e12397328d6ead9ed7)))
(br 133
(pk 5 11 0x5f7975bb22b6c05114bbf861e83e3d87e7d8f446d2c2c1b47b91109)
(pk 7 14 0xcc78723bdd02da4ba962242d3e6a4b5d973ff56c790393f71aaf95ce8f79f3ec5d81e3ff8587bdff5ba63e6d2147bf18de2dc4dfddf873fccf788e4c7efac8b93ae391b39c5bdf16214ff77ab808871173be6a169be2e510affc463c5f595a428dcf86cb407b3b86c0974eaef47fe26d51eb20f2fbaa3ce465df858721fec34781e6df5a2f9fe5aaecf27092b)))))))
(br 196
(br 122
(pk 4 9 0x10e14370d5ec8180a6b0ea1672077c89)
(br 87
(pk 6 15 0x13310b0955ce8794bb03c3badf7c1e8287d8240b03df351accd1c8a45b2adc1a7ed65de729dc62bae1e82bdd5d5e37be02298779d0e70d1b94d35497)
(br 133
(pk 2 2 0xba1)
(br 77
(pk 6 11 0x2fb0dee6a0e7181c6a0717ca51ae7b83ca5cc641a524319cbe2174b05dc6b35f2c7e5f77e94d8eae020bb296c7e7f4e06a27bbdc68794ae96bec7cc7d4972b)
(pk 7 16 0x16ee32eb2354d20b08e434a377ab60386e5ae7b83c34d46ce72b808ac16dfaf1582b6dc65789868acbbe5aeb2f40e43ca30081dcde21b5c36076a5c2ecb0968af021762456778af3d835e2520715b2d70f6bc0b2d15b54d)))))
(br 192
(br 187
(pk 6 11 0x5d7cb59e96789973d9c6becf010de0b0bac98a848aab9985088ff190bbd07fad2b05d0aac1cf456173496425efc4b2e1dd892db7)
(br 193
(pk 5 12 0x6d84e5b7d0b8db6979a754bbf0b958f4c7d165b7d560673e326b7)
(br 199
(pk 5 12 0x10aec7faf95cf538ad9e746c7d2cc567db8ea2ed1dd55f1f6dcccb4bf570122a5e5)
(pk 7 13 0x92eb8c95cf557354b42217653fc64f7342f6e171cef779150ede930b8ec17962aba0e42756a2a4ebb9ecca2e0214be560d13114d515bf03ff2ccc4c6db3dd728c58b0a01d5d9e5edc1711bedbbf0587f98ebb1fe5d7e33d0ac914297d66bc6aae4d7e9794425b334e2b97b709))))
(br 187
(pk 7 16 0x14967a7f91ed76470179ac7c4ee29039cf91ba3adc2b1b6a39789ed71356779f399cc64a424af19711cf4b45d083446bd2cffd1e14378f55e2b2d1b6a9f4b3b38c565a1daca8596d799e5c3ce34b35429f2d3fc846c182d29f2237c0d0afc8adbbbe517647014a4a8738adaf197177be2eba961eaee0f035a4b6ff915f7d0b6dc65a6f11cb7d81e89)
(br 193
(pk 7 16 0x30c7f97fd46c8f355df1f59ca65591b32aac98acb37f162ee24f47aca7d8fad31d862fafdd46e770f8bbb9778de226b978cca0cb13f8f4e357af0dc9afef81a38b25a223213ef81dd0b4b2f7287a45159ff8de4ba76da1)
(br 199
(pk 7 16 0x71e515422e1d8b29f8b43959e06db06fcb6f7c725891614e13e071ff7c5c76b24edb43949f1bd08a9395e26d52f8d1c0321c9df424226ea14f2221f743d0d43dcebdde7923abcfe578d9e590323f0363eb39a2e872d70988681f94b4388a7efa1bf)
(pk 7 17 0x2c5c87f9761e481b122ccd388e0e3fc27b15f22d1cfe45a668b5f8d9e5c5db3ef88f53ec03c6be5a476d9fe4e274b5f6dd910d5e13471fec4830721a36af5ff911bedb1c8737fc88df613eee1fcb92efc3f298edb38c34b23ff2d70ff38c658b27bedb470ff6696acb6ede3cca37cf807acf91143dfba03ef8d15e9752d7c17475f93e5570315ecbaafec61)))))))))))))))
(vacT 78))))))))
(vacT 144)))
(vacT 131))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, true)] (rootF 4) :=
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
(vacF 194)
(brp 78
(vacF 78)
(brp 80
(up (br 84
(br 100
(pk 7 12 0x1e6b1a2253a6e17116395055a263ea44885aa5e50536aabb1da8889c4584a844d63cbb391e222a37438cb2d95c0e5d2d1496ce310553b84cbcb839d4ba804b46e3c2313078d610b4a51ed5f42f5f9465ea3679c6cb52c98c862bdd2dab4e14e8755)
(br 102
(br 190
(pk 7 11 0x169e720e9aa8e73ca4a5a98d34e18a1c8c444921c38efd5524a4374846bfd38554f8ff4b06a90dd2a6d49aa1254b06aa28d5a6bb112e7d748463fa976dabfc92938e71548f99d4c749390ef49255fecffa623a462d4189188d9)
(pk 7 15 0x96a539c86104312622bba60d47cb3292708da7e45d8689ed7248709f95d52cb550c739caa012e13d9c1259e4c3e09f5ad711a955411a95148652ae9a88d54621e498897d33caea7e595c73888ff06a8059c7f50fcb84f227aa98ea87f21a119557e9fb4c9c231fe495ac91a925008688ee80e26236db3e9))
(br 90
(pk 6 18 0xe6ea4b1dc26b9202f6579d348ccb1b81d5dad0fc98eacb98b682baaf12509dc772db034f992af5d1a7d)
(br 97
(br 109
(pk 7 16 0x1aacca6d51a249e329f59aff8cf6a0f5df9cbd7ae8bc929f7103d66fa592ec1f95e7430dad46611b24b58cddc38c6ea16ad74f9c4a4b90cb7ceb2128d4fd83ca4b73c1aba7d9279dad2d65b486cf1b4f9b4c70c3843b292cf5d8d8b97a7)
(br 99
(pk 4 12 0xfe7159706acee34fa26875d35)
(br 98
(pk 7 18 0xa7c7a19af29d2d4fbe6272d9f5ac6402c62ba5b1a01135992d9f4f799ae7fce25e1aba11ef5dcfce9f6a6b3b2e09cbcb67d0d92fdcfad41eba1051f67a5d77ce715e74fad55f61aa321e9ab0d4c5363a0ff9c646bce5)
(pk 7 18 0x166676bc693524a7c8fb12d91a45cea5f38ce743d96d1f65303f3ced329f952c21583c65461ed7528afa8cf10695fb378a7f6d115daac9d3d0fcf971a20a3ec65f404feba19ddacbb188a794ed68477e709dc3fe7923407a826bc593e61cfae20b551e5b93f9eb83d0ff9e48d4f67cb8d16d7402fea2531f379d650fe4fa33cb3080bdad6f3b53aa0acccebbf743))))
(br 69
(br 83
(pk 6 11 0xaed3411788883e7083a6452cb8c92bc1e39c655b4f8981cb3412e2ff8b9cd4dada92d561aa186ed698bd708b5afb2de69aee3c411947873dbc9f7)
(br 101
(pk 7 14 0x7127b79c76ca7f4762f299ac772d0d3e10fc93dc38969f10b52f1b90476861b654eabc5ff4950ef3a4abdf42ba19f7a8f4b81bd50a711089e89c90b79ec7fa61cd4ea9b5273d67)
(pk 7 20 0x96c8649f488a0946013eab624a089c64a7d051f8057486371a6ea6365591abaf3a7cfa2f1bfa4ce261e13113533c386b5fbd1b8ca3d3ee24f621b9b4d04fbff89ec5e9203d7e320743d30b62f2c20a7f2b59f444d34f97af)))
(br 153
(pk 6 17 0xd54c015ab2da692e09f4d563839ed7191389f2b0c55b57daac76a47e12358f2e345e42b221c3e4e5e5379c6c8ae9a32c430d0b9957fdcd4c9da84ed4251e3d2991f7)
(br 83
(br 94
(pk 5 10 0x65c57f5e72882bb0ed611328ec6c6bb576d7d51420b5f511d32ccca466be7)
(pk 7 18 0x14e93deb0d549692526a3c56d322e6238cb9888ab1a114fb9a913565b19f77feb38576038c88a10f40e8f3885b1b5c5fa65c5d86507e7779d32e16c68d48aac089eab69f4d32d8cafc6d159619214914fb0bba2ed77a6c8a659ee7bc7e2b69905e98717e519a97646225c208ca593ea6cae6225f4de9af))
(pk 7 18 0x2b6078f11acc12340afce96cb8536531eb04910f026b83d221f75ccae869653a1a6e11996ea48885e6ee6a43b0d6341d4acdcd2cf41e319b86eae96e6654308c6f085dc53fb898a566377d))))))))
(br 90
(br 94
(pk 7 17 0x96cc653730f4c6e7445eef0f2c60d500d5e6494a68719f77aef038a97d92bb5ae80f7bf781c657483672bce5d6b05e5306a8c96a695d7a2a07b23d1bbbfa95dad74ac3a43acbdcaa2b31)
(br 102
(pk 7 14 0xb24fd3eb325a249ffb3aad14fa9bce988037d287c9f75f50704c355e5a21a9f06ee7299dbde7e61ce847fab946e9d4faba98841528f729d58ded5d93b25e63aecafe7fca7da0976aa24a24afa965e39c69aba4b0b55208afff66bf3839251a092b920930d57ae84eccf887e9dc39c83241250d58f4d276b3e930dea3fec63aff51b296795ff4ebce4e621d)
(br 108
(pk 7 14 0x55573dd8e37329b7cefb67a539948263aed565522bd363b794c748e71b8cabcee123cb73b8be929ab60fdf8725a7a3704b1a9d05a373e09cb1e8a48ff07c9c952525ea43a7c0e06554213ef46677da07954c7320731c0f9dce72b31a57f9b864c2e775fe9f31a1c243a6d159254fa11fef4dd01ef5746e8473839e5b4fa1616aaabaf)
(br 101
(br 156
(pk 5 8 0x12f99d522bd3de074f8650e494820777e3a49737d)
(br 178
(pk 6 13 0xbca65557039ac1372ca871075c91e40fe49f55e9cc872324d5ced73e633598e623d2f24db4a6633eb5d58fac75fd2ab5f5)
(pk 7 16 0x72f28432d16165e7d2bc4db728318bc262f6ff67a18fcc3fd67d72efea3349f93f10b4e87f481aad9e5e7d03e35e9dda5aafce23eed567f829733bbca1dacfa9890e66fc1914464b7a633ba1dacfa1219778ff67ba9de3fc767a0f2de1889c65b7acfa9895c9)))
(br 86
(pk 6 11 0xddde870381e872a81ccba877fa506c8aa51b4d1f81c6f75cc0ded64946565d4981d0662af)
(pk 7 16 0x39ca3d4f8dd0e3216c0f5392af0caea7e963fc871dbd0e87ab58c273105526b71b5fb8be4e28df44f41baafca7763ea6b5d7315b5ffef1db98c8ddc88726bae6aa394fa1d75cd48a4e53bb9b1d9609a1d8ea0948372955fa4ae6f724b630e90ec75df3107fdc7825fd754355319dd2c6de13fd93ffb4b1b9eebea27d1ff79df8ed92f))))))
(br 97
(br 100
(br 177
(pk 7 16 0xf2bb17fe74a35789869c888c83b6a9632733e5c3208bf6d4130846729f1d819b0fa56025cef933b3c988a1ea0bca4b508ab5197927e589a28234f9cad559a1c986a111479c1d3)
(br 87
(pk 6 13 0xd6963e9c9587434445a56645d32e1c15a3a9529d321dd59c2e6b3ead2b57df2b88a562bb60bf864d07473957b93bb5f95b16687724cd444d97e36a3)
(pk 7 11 0x260752c742939d1fb5027576853e5d9c3a8bb5d632fd82a5dd46cb4123bf5a8ceb518360d6ecf3588dd8ec2d28d0df67872597f9493048ea93bbaafdb55d84cd5d50488a9068454b38a5476a8d11dbe869c88c3e5)))
(br 92
(br 70
(pk 4 11 0xd11abe36f0fa5f9cb90d0e9a46f)
(pk 7 17 0x4d394320f593a9a4b80fe6322996c29ca7a86829dc4e474925b8b344d1921f00eaf04e50a65bc8d26ab34e27757e50fdf1a1483d5e352d2464af7a197cebebaaf1afd947ac74a4afc4ca34ee0e928d2da1573d2eb35e2b6a1ce5fc58d43e56c73df1ad7ee0272db5aeebd7ca4b8c8bd7564862ea77296a1a29d6291787a7231ad5cbaeb903abacabf87))
(br 98
(br 178
(pk 7 19 0x346c9d2e7422e33ad6606b36ab1d651a960476434b36a834879612e84ef4a991bdcd6fde781b51a66be45d858a2017a4d58764a82d8b73c3479b29655a6f49cdf17dac73acd5c5baec9b6abe7bce16d6a7e962e3d010f)
(br 186
(pk 7 16 0x13ab99c731a262311518ce9464707d08d6a0d7ec769a4b90c20f335008682ec09f798ece6026a6d0df1cdf4cec74443402b4998daf8ede4b4bef02062d7921939c5079e219f45d9c39a1b1fa4020d45b22ba7e012e225f4fde75a1700bce17cf5daea5a8c7f197d0f)
(pk 7 21 0xb7395d8c8d590a6e6f3aed6672356415f3bcac98e12c89b8965fb398055d46328a359aabadf6e3cb8b46d6e1db38535d97592dfe9ada70f77c08bcce65835652cb333c2d4b2025d74b7591d96ea66a36cbb581969fe3efba4be18d7d9e3faa6635f7936f1df9f98c86de1f17c1f9fd1eb831ff76cda8e3b1984ba71bc259cdfd7e9)))
(br 94
(br 178
(pk 5 10 0xc767ec4a32ea07ba9fb7abf01e7ab3daeabf232ca5afb5)
(br 186
(pk 7 20 0x82e93f64b6a3e62cf35f623575208a7fd42299aca1ef9779e1e6717c0f4ffd2b3cc44e472fd88c7f829ab2da69591188a8cd4d9cd64d4b236b3730335becf2fb289e9bef3a5a95d9e928938cc3b4166519353f414ee7d3f65a73cc47a81cc93f9f5bb339cc02aef7395d99f3c1e928d9ba4a3e6870cb9366a33ecedb7)
(pk 7 16 0x1b4a4199c130bfabb2f35889a99e3b42bb11ce8a454c74546cd5b5a25e3b45ea06ace6cc6f497bc8079a9b2f79088c88c261ef9d564cebf355d59823d4673a0d4bf68cbd2bf45530c82f79733684777fce1cca7d4ed0acafc5d5aaa42fedf499c257ecf07b7f9466a9ffa4fe67112fb9034c464d97a7)))
(br 72
(br 153
(pk 5 16 0x3553192e04d4df7152c1f43888c83cd728de43b19ea1)
(br 102
(pk 7 14 0x6d175f87fd84be4fa4ce43a8a1f425f20ec99c8881cbfc8c0f5b8d8ec0e23a77e1c43ddf599a88b99e5142094cfb7dcc474d380943a7d26e62e17e0fc83e37adca601f973173e8a612ab79feeca74ef95bdcc9dd14836444451b596ae90378cd0fe41bdd564254393b86ab449afc3b31)
(br 109
(pk 6 15 0x248d6bf6d1b1106b32cd26187392909a3ee5113f70e53761243c4f3f67f616f222e72529c874908d908831cbf63253450b35ac695feae1e5329d3)
(pk 7 15 0x7456e4ed7fabbaa019fb591ddf074239464b24e1c4ee16f5a1c4548d6b2e20b7804c96eda3601195fe991290f17606631db88debffccae3673ec76b22245391d53f2d5f6027744b78ec1dcac88a9328e230b13b94762f7c6fe6fa14915d48b5))))
(br 86
(br 138
(pk 7 17 0xaa3f730cee0bce413938b9e99ccb9e91074cce0717394df2fbd251b205327d2b2830e47bcfb1739e95f01f4c5ceeaa1fbf4e251733613f2637cc289303950aa8c4482130f0b9c0f0e0733f4a905cc9e9db85c1d11389041e72e65953b473be8fc0ebfeb212a1c4424720f292b)
(br 96
(pk 7 15 0x17fd1f68fc715fb5a496651932c9b4b237b8255fb595063b34fb234afcc4146bfe4baa4c5a47f7f9fc8c443c04affb924cc6da840e1531bdc0f762624c0e96b37c644c49dd290e8f48d80dd55bab8ddf02756dd879cfb292b94a4d941)
(br 124
(pk 0 0 0x0)
(br 68
(pk 6 17 0x3aa567e8e733fec746cfebf56c831e24ba8ba5ac846f955985567eee939bce96b26317656700728a94e97379d5ca93089b209c546152eaff52856715a019fa1174802cee61e23)
(br 52
(pk 6 15 0x9aa670bfd8d2ea9392ca63616a42aa30c74888ee8a878248ba49e67b4af820f61651932a6a22718f)
(br 156
(pk 6 14 0x144e6515223f8b38afdcc3c1441e4dccaae889c5467482b3891738f05e5525ce9f6bfe2483a2f47957308fb804ca0117b3df)
(pk 7 16 0x14b52088ce4542fbd30026b3553febfd48543c2aa30d15b8199d3f79b928c1ee90e94eecf6e4a335664ec78d1079311b0bffb18e8ac4f3fb79221fd47e0979c5f9b91171be018882417b82879df289ccd1031135be517bba473075c8ba26073f99d66410372237e3ce6a32eb987dff)))))))
(br 89
(br 153
(pk 4 9 0x1bf5746434d4f4563d1db88361)
(br 99
(pk 5 10 0x17731241dfb58ad744b9dc8216e100fc83b57eaeba876b0935)
(br 181
(pk 5 13 0x3d2249fcc1d5d4c4b45bd0e7ae2269b3aa1c5bc65746d5cb418173a09b3fa7)
(pk 7 17 0xaa1d7fc262875d2deae5685cc2a75f4917689a2e70388cdb500ce2a50776c87ae1b2dbf1e154398d20136bf04cd52885bd66e67247afb6b88d4b3f4914dafc12e91d4f50fe92281a2a452e425138b5da369afa48a6c5633a8ff984a72cc2fbe392e2fcdb0b04cfd00f3b85b1a9e88ce4d8350e2ab30985fb))))
(br 91
(br 70
(pk 6 14 0x46496818988e1d664e5bc7af71aafc68e78f0b79c8ed9c1bc4d7f88e48b32deb55c3caea3)
(br 81
(pk 6 12 0x17ebe4d228fb2ee348984d481a2325d44922d6ea269c17b3bd37d6976b944cf291763481c645b)
(br 166
(pk 6 12 0x673a4e5bd7f9cacc222623391da91e7674642daff57bfe1e7ec33da439cea713874e2915af6da71e51)
(br 161
(pk 5 10 0x1a08b1a43ce5666a0896f8f139140cd76e480c2d83eff)
(pk 7 15 0x1943913637163d7fca206aecee510ea1d646b06755a5e95ab308afb67be2771ca1d1247ab7e99ada6528b276cd66bcd3359d7a4fddbafc3596cfd706f8ce91ea9c275a963528acc51bfe4fd7697fd7f806f4c98706ae88c44b492bfc18ea9245a93a933844e41192672dbed0efd84423d41d08b4e4878520f2299f2a4d9cf)))))
(br 153
(br 77
(pk 6 18 0x3409dfff32e345f4c7cecf2a51195d6506c3ba4e6171a877ec5a388d5182a343c1aba07dac935f97e739fd48738e93f6e46403ee079491)
(br 189
(pk 6 14 0x7a221b5775733189aeae6f979c4d3792582b6969bce9b1ece914b95c6c44e8c5e4d22b92d4e139bdb0260771112f9e7b86e5)
(pk 7 19 0xb2ea5e459381e533b9702fbbfe9149d0fa61e4ba1eff9c0de87bebb69675c8e50fee7a0d04e7fbe5e2e450bf9cab3a15519e876440cbe874fd28c762e026d084423d5eeb2390d2706a69144547ea3288897bf02a4c2673ab80445097c9c76e4af1e5dc4bac745c43b95fe7a1a066a6d0e5)))
(br 181
(br 93
(br 166
(pk 5 8 0x15288c8529fa321227944709f554aaf1e1b783a517111888ca7)
(br 161
(pk 5 11 0xac912f99e992ca2273be49dbb76d03447aa1c199a7f05fb41a7)
(pk 7 17 0xecbb0e93a7fdb4a85b0f481f874a8bc112872ab4027a32d68b9296eb3f44d513cb7e6fb043ad13ae6ae544636f751056a70c622bfd5b6f39248931afa1c3a495f43a705bd6afb9dddbb6b890e321a228b39f5bf16bab9a5b16c38884de8a52456ccc695773b725b438db3f56888454a709)))
(br 99
(pk 7 14 0x74b582897f52a7f5041d104b854e62eb374df439fd1bc8a1a5143888fe06414fd2cadf97e3b114b96ed3a82d528bc5c9a55050e4cebb53882ba22ae95438684c3a150aa9a7118884a1)
(br 177
(pk 6 13 0xe636f7116f113836601f319111d89c78360e1c47a0a9853288ba09fd7e222fdd46f99444cfe231e67b302cffd988caa1)
(br 189
(pk 7 15 0x1eb99445fd57c45b6b308792eab30653099db9dd820934b5fb91116f248881c37e9050ee90a217a681faaed7c999b7f1e076cca8392a22cd417feb3092cf68f253074c0d7ea32db22970e796f9ea1c0d747a44d81e60c4a81c79b)
(pk 7 16 0x3683a2e1e7d637915752c99543a10540def0e327b242a5bc13119206eb7e073cdc5d217434952f8869228681f3438caff13748a9b6d04eb782fcc6574450ee909b319ee49e457503866ec9a067dbdd4b24f06bb2a7a110b67a26066cea3606977573bbbf8f)))))
(br 195
(br 155
(pk 6 14 0x1d350a9c8cb5bca3f0f2252bd40eb59ce799e8fde7bb2ca8930b713679fb59b9dd94da428a7ea52a5d9358d6ea309057d2eacd3185b114e5dacca5ce1)
(br 117
(pk 6 10 0xea0c362347e705395dd57a4075b9c5caa1c9e785c0392c0a59bdb3aa5995062452c2a4708632eea151726177a5c4752f7a5e765361738dbed)
(br 138
(pk 6 12 0x2a1d479acbdd54fc5cbb17273639dd93db8e5667ecb2eaa9da59113d0f3971a2bd50914869fb28a1c463f)
(br 115
(pk 5 7 0x21d1e1a422f73bb2cedc9c1b1a876d39dda3dfb)
(br 109
(pk 5 8 0x34a4bf1343a1098c88d92ec9d8d26d4649195fa1d5dfb)
(br 101
(pk 6 13 0x1241192a54b1ca9444245e85b6ecdb3d264a2f756ed676eae24936db3d0b68307234c95c9a7)
(br 143
(pk 3 5 0x2eafc652c1d)
(br 99
(pk 7 16 0x1b249ab2074b6b35a953f4b270745cbb7545c0ea2c9d76f38ba7eeaba4aa1c98721bd5945c962e1b0ed05d2e774b6b22a4e21ca2af3b3c9dd2920997495db542e960eacdfb5946870911)
(br 177
(pk 5 7 0x110e4bdc11fb59c2191fb7222120bd7fb35c1364fd5d93)
(pk 7 15 0xe45effc4c07755742eb25ea52a2ec909d392224baa5434c6960536cc09f35929567d20e88b357fdd86059ff36927edc78156bc352ddab888c3bb2639868cae81f0d1fa94473d466d132eafd246444ea93bb53215f83a1cf55926cf6d067311591712575cc557f76b747a58b9b1ad0e2ae51f88aff6825fb))))))))))
(br 188
(br 190
(pk 7 15 0x10e85d492db42ba3936b39d3ce32ba6f7b88c5f3aafbfbadcbaa328709acb99533afea697daee855d4df7613f925f28dac1ae9310b6d7ca9b6a7927ebb3d61607a08657de4e4858641e5f792177f241caed053b93193d5a849dcb2727ec46ba54b2515d3d0f055caca90ac384873be92828b191fb47b12e4d47048cf564da7)
(br 186
(pk 3 7 0x4ae9c8cbaa9651)
(br 138
(pk 5 9 0x957dd52ab27121c34f5e424d696d650ec49a9768ffc9b73)
(br 178
(pk 7 14 0x3a4a9336d98b292344cb2232a537623faae80dafe6485404578f52ad3c9bedc5911acd76be55b4155d67d75fb75f9ad8d38c80956e1abf0f5992378782715f895646f2a8fb873a84eba2326840e7f508681d2eecab9)
(pk 7 15 0x5f80f6061b59a093df21cd611382dfb7aba2c6a6d7f0e791b4ef71a3751e4f6f7cc35dafc6f2253ff397d8fc2541a24a129f95d057a8c94575e74b39214b539d7486c1ec92d1bbeeaa96edb71e0e6fb3af3a1f296635d6253eb)))))
(br 209
(br 145
(pk 6 12 0x2fbeb3328bd9fb4caea2f07af8b9b0b8d8b3065373ca7ec5e0fcd0e907b699fcc6c47762612bf022365e2e1eb35d84c341eea1d23c4d9e4107e5b7)
(br 171
(pk 7 18 0xfcadbe8fd2d0446b27b8f8a6cb866529bcf244795288470e8bb9da4be2f2ccf729a31bce5aea3799b9768da5fd794da988b7bfbe732a69b18c6f650745bd5b7124e43cdf75504aba5cc3a5cd04e79aa30ab9946fda3f0b49b8fa103bb44622a4bfd1f945d559898a9e879cc724d6f9e2f95113f60f59298709)
(br 189
(pk 7 16 0xe29f81a59cb5837932f7522c8ed6eb7c5c3a4a9c8069fbcf0ee2bf3f79e2d5f0918117b36f9b39ab8d9c9d59eb59a13678bdd51b4d5f4e604b59e689d4bc6f79d94ae5bf6f17e55a20e830f03cd5fb39dab3)
(br 77
(pk 6 13 0x6d150a834f5fb0688c1d0ae7b34b5462215593f6230e2d16ed193f6227a1e7207467dac88c45d54a7)
(br 161
(pk 7 11 0xa99524b22df0e2a0d4ed43f8b7a76040d663c1a43a0a3d7c1aca22d5d22735731aba50e8f00db5d59fa856655fb08899a8a8688c8719018d737ed8f80c05460bd93d9a9d666d063a33827a9db57fce010f)
(br 175
(pk 6 11 0xb8bc2f2d3441d75065f754ed45f59062e03acd752a634e3b522733dd4bc6f79c061d0f59916cf259683a2d3fdf522cdcaca1c9e5)
(pk 7 18 0x26819c805c38b31e05eb5161eeac3b2b59cb352c1df4fc5c23552c9a51170f47eb3036699ad79d4e5d03a9f8b8be9f8bf966a72a3c8df2476ca276743a529fc39ce78eab37d3f79c07750e97dd43ceb9d2cb3d9a191767afc585fa88a7bf)))))))
(br 138
(pk 5 8 0x446c222dcdbf52cf45cf64bc1bd9768da1e3f)
(br 178
(pk 6 14 0x1249b5a104db50b58cadcd318b8144a44e8bf96884fe694982523ea318ca1ce2e4f2eabf1a2c95318c89a64ab4bc8d09a8a1d0966ec59e576bf49db)
(br 186
(pk 6 15 0x7aba7572c750e0048a1d752cd8352d0ef3ed39b44a6b317945e5758eb58884c454a1ca5570f09)
(pk 7 17 0xd5e71a8854d8647b1e69fe2c8731a68a7b65db35b6f3db82a3cfcefc4709796dadc6c52723238a8888a82be7233cf5f34aefe5d2538f3eb52831bc59daf3899b4c66d5f8ca4a3844da14e52b72cbce24d979fcad263bb0bacb6966df6c249b0df16db4bb2f38324bf9791e0c971798d3a1c6f2dfcf81)))))))))))))))))
(br 83
(br 153
(br 87
(pk 6 13 0x3978b1d04f83df726c3c67dee96ae526b3b97111513e5dc40781d1c4d19039eb1d2fbf)
(pk 7 17 0xba0f78a1597b9ab1d14a5ab8aca307bdcd43500946574b0f4d2335ebf1378e3a5c36439c9586daa134efd0c5590c3d0e1fb29751da1b92fce7dde23519158d8d96c1aba6bd5b288d5de1e39ffdee399f1db89e71aa15db3a35c71aa297e27de5c624e473aeca3263613558ddbae97951081948b4ac6daae91))
(br 188
(br 102
(pk 7 18 0x1a65f5dbc89a7e3befb448b7e846c27e711c96245fef7fe4ee0f392677ed2cdf8bfde26464f62ccf88ebc3a5f1a08ef8a22888eca1d5e1d1dbaad4f2af35d60354a29fa1eadce9f0d117ceb3cc2fef8d84ae49f96d0e4ee1288c51ffbb25f4f63bdd511d913dbc89c3b509a59cdd2f)
(br 98
(pk 5 9 0x356bb54f276eff6c74119c8c9ea39cf3d9a8d4a6be5)
(br 142
(pk 6 13 0x13ded17da83c0db47f958ca459284dae82b3713b91a4e34ea5b1a52bb3e2fe3c26bfc3548a57e377edc853aa4fdb935510e46ec2c4a329f43)
(br 186
(pk 5 7 0x1febfb403966cbe8e5d82396baa357cf6078ff21f7734394b5)
(pk 7 16 0x53ae5096434de572fe3cba0f7fe6a230d7bd3ab324754255ff28a9191586db456bf9f07ac9deea9afb8efda41133aa478e9782094aeecba8b2eaeff7ae75f3bc9f6a6d74452b5f97856375d3dc3ca415d922bcadca5aafc3a575d13dbc8ed76c8cc3a18fe88c6ebac744383ffadac757e1d1da19c4365b)))))
(br 195
(br 133
(pk 6 8 0x12c650916b1bb18c5e05937689a1d35a590b6f9c6f2edad4c92bb0ea38d65c7a51c91ed91b8f)
(br 145
(pk 6 9 0xaf1b1580e52af15cb34de2870183aba024c260156ca92cae3223b457ee42bb358d293595099723)
(br 156
(pk 6 12 0xae96baaf3182b0e8ed0c9f910994a5abd762b63a12e2998d890de575056ffdef5cb88ed14bdc2bae965e1308cdeda1a28a9baa1311889795)
(br 166
(br 110
(pk 5 10 0x928f649ab299ca3c0f9fb55ba98ca79a2bda949c8bf027f15)
(br 120
(pk 5 9 0x36f536a9abc34517f4afc758c9f7be50164d350d57b88c7e7)
(pk 7 15 0x754c5e21d1964f18589a9b2ed1b0febbeaf1238d898c978845e6de40ebced3278101c466a3203b093163d723ed1b36b4d76325f9a5895ce5579a6b352636352f63146059345e9203cb1243a3bad82b5d259df2470678109e68ddb8b31aef0d71d4656216a52726b1d94e7c6abfca4e58de2323d8f21f95af)))
(br 175
(pk 6 12 0x675810cd760ef9dc2d88b9b92f09a1d2dcd4bc67d47a0725abdabc944611955d05fd5e76557d703bef9a358aaeab6b35596f0bda9562faecb6247)
(pk 7 17 0xf4d43bd4f55da49466ad6c74465e075a69f9510cc6f109a46f7bb11af0c7af0e837abc3b3e4b62b31190afee2a261d5df571055943b08f10d15ad946010ff248cea6317b5559b16678bbce45e28d0c3bd5e72b))))))
(br 91
(pk 6 12 0x31cb5677c7fb68b8752deb7370deee179a666755d5fa7545aee9aae45a581acd4a5a3beba696b1bf5175267738a696b52874bfcb567b422d6c74b59970f)
(br 109
(pk 5 10 0xd15b9a5d5de6e2f292bc5d5cefdf2556d7e1e428fd698ebb7bed)
(br 92
(pk 6 14 0x15e261ead81d244b9dc920697e71bc5e0f1b9b31c5ebbaeefc0f5790e37153629bf96c638dfe71bb880f1552932c516c7bf0a9e869cb5d787452e6ae743)
(br 98
(pk 6 12 0x3b176587e631901788365abb7a52262af10f15d8fd51b788d19ab358adcb8fff7358690c1e2a1d)
(br 95
(pk 4 9 0x31d2083c549bdcfe63df916a503ed)
(br 101
(pk 4 7 0xf5660ff6bbb5b9edf85c7fed)
(br 93
(pk 6 13 0x56d4a37181639fdea58a9b137894877b5f5652d1bea847c4efd433895d4a5f684de232433dbf)
(pk 7 19 0x2f95b41111b81c34ad950bbbde24105d4839ea1c5499cc0c6e23c0e7f02d24e903721bf88a95bc0d06b6010ad99b00e3d1f8dca4371b5dca6b6b3cd3ab9a48cd8b23dd96f770d6e5e94e3df8c7598dcd96aed09c57ef382de2f4b5dfaaecb508758c1713c7328ba959ed)))))))))))
(br 69
(br 98
(br 178
(pk 6 11 0x867d4f82d437ad43420add6169fb29ebb5439cd4021a545216f2989904054a061b9efb845ad177a1e144995d3)
(pk 7 16 0xb55681a1151da58d88fde46cb4a7a3e9bfac4b72322fb3fd272327a3d0ccb1edffe8f4ac8cdff25908419ebfaf2dbe959fb915aa1872ea8844f6b7c8e532e247201294f8a5ab3ccf84be96320d19424fee3b148890464042598af446f8c878a85226bb4107b58c9c86cfe997))
(br 110
(pk 7 15 0xda15f9a9e71b17afca436f252cd1c3c439b8f03c76d7947a5121a987a5a1e52f74e17afca5096bcec64786a1c16c96b47e6b3cce1e521229da1f5250d16f478b741012fd495d3)
(br 195
(br 133
(pk 6 13 0x4b424942496b09f499c9a7bc92bfeea86b599da69c263d326ec0cd313194e1cc9170ec793367a128d1e67170110c933d6dff924d7e9594b33bd)
(br 175
(pk 7 14 0x65576b353aaca98c542325d97a702476ca4eef0d6b3aaec8fc3aca03a975930c7d41d6aa4778cb9b2cb350d1557ad85a50bbcbfdc35ade8d1c9eb71ed6c4e86ec67ff1b67f52b3273bc5cbd76470bacf3de71bd3)
(br 181
(pk 6 14 0x8709f2e36ae383d41e3c86ad9d52412a41ac65b856b61bff916928fcceef275da58c8ef27eadb33db8e5dec687dc13ea1a33fbbd)
(pk 7 17 0x9039e75d4b27846c1b81d4a528d352940e12529a94b165195e3f1c8081c98744fc02a55900ea9aef763a2bde071b5d932f15c0e1d35937a248759ea533d767a8b4fc9818db6f0c3700c232cb38bc885772c9fa88f7264262f7bd95d1de5eca72f43427b179cf51bd6c7e9))))
(br 82
(br 101
(pk 6 14 0x3eb685e9dd949ac95d7ca524927a529c4ecb08485c7123f5294f79050e9dc64985d2d080fd424437ba64f949c50b386bf499cfa12711763)
(br 99
(pk 7 13 0xef1d86b590fa669a3f209f4094aa1c1c982b241a8f49bfd0e7d0c6d6929cc7fc941a418f9fa1798de933cb77e151733cd2105ac0f7e0233b521cfa96c75a515262bf7a7eba414fd4b63713d30e7673509)
(pk 7 14 0x2fde9c74c7bad744c44953651a512e6b77fa50407fd64d52d8053da9d03f6489e54f3be871e64917591aef359f096f2f377806af377e5f4b58a9f50c10d2fd29f592f38b58f499d1e964c0e6a54361c1d4bacbd5d778781cd677)))
(br 86
(pk 7 15 0x8f132b6bf0049df195ff03de9049460756dff804e4a8b31da1be57675d5b4137fc64cf47e43ef591506e8f5991fa75772d6988ae98d3437ca64ecfee09d47a4a5aff85bd44bf6b0125bf4cce76f007705de5ce49473805085bddf7f7c00b5fa58d2bf0b9f68e704925bfee4554836d724aa2bebece2167689d434386d515f1fe074389d8fddfee2a13038db3b5)
(br 96
(br 142
(pk 4 8 0x5201497fe3247e1ef715)
(br 190
(pk 6 13 0x760483c1def3d355f89ec39ce5858824f9377ac9b04aef03fda5daca58829effd29897d2ce59c677fe2debfd3e51ab6d4a82af0432634b4f616f1d)
(pk 7 16 0xff06fa5a1192b89afac83c24d477ac8940e1abe6a1d0efbe9f882be0f4ff0d0bceb3244f8e700bc100f27414793ba4f61d352a04b4100ab625726a7ab2ba321d43068c8bba9d0de2b93dd5c137c574d296c7048781a9d0ebce17eef417bc91093a08c7260e1d00a6254195f0ea18eff6437177aeb1e999c3b12f68da69ef7b8c95de9b46dae5)))
(br 102
(br 181
(br 161
(pk 5 9 0xdb1fee40e3ce6baa50349008e6ef0152c7a09dfab3ed9ed4a0f2093)
(br 203
(pk 6 11 0x5b89afd2508379377b3dfb9deba2651218797ece49106fd4aaeda6d7790d7e0d48120383c9afd165b1e02505ee1053fef7529321528bdfb6a7)
(pk 7 15 0x1058e29533db4586a9104861e8f7fe289c80e03d44cfb7fec517e9c9ff038748b7fe4e0f12a5b01d294abb99c1e5fbb270ffeff73dc4ffabfdbff52a0cc498bae22e2b9069d17218780feb4a07ffe0109827dc1c1578f21b1d5b52807a83882ef63e3fcce07bf14a82f703aff6edc4e37b9bbc4ef397ed)))
(br 153
(pk 6 15 0x4b9f297357f394cb90de90e49b3d8bee574d41d5cbccf1ee0f6e360f39c022fb6c5c7f97dfa1)
(br 46
(pk 5 10 0x1d053f5ee73da025592f1da0b59b0a7981c24be592f1e083df9dfaa747393)
(br 190
(pk 7 12 0x125fd6e712ba80ebee66d3696f1cfdfabfd8923f347b9303ae87455b68de8f97d4bf77ae81dd4feaebae6affbb7218a51a2c3a6191d3eef01fa09d57f9bf55f68828f0083c4cd92443b46d5ced5de6dae5dce8e581d5d0734491b1ce4c7fe8f27dfa0f03dfd9)
(pk 7 14 0x12267fa11df7d3f1feefd07df8be4d3f435cbb4fc7f8deafe759924b24fbba87fd3ac2cce8f825f57f20e4f67fe436bac35efd07ae9740e120928ff6a1a0713c0ff6af89c99b1fbb8b2a34fa08e70ff8b30b53a0ebabe4cc488756bb939fd79be5ff76e407ccc0ebeb21b7e1d2dde75f24abaf83d74b2d43a6e703f79d603355f3b392dc923b5f43d1b6868b74ffddbbc3)))))
(br 99
(pk 7 14 0x1693fddff3c14b726a032093aeeb01ca2ce6b17577ba3c51ef4f9074cd72d8ef03a1b589869decb85817f7afa19689b5b51448243d3da2120eb0d6999c679a5de176b138fbf0e4d53f15fbcd76a189974d7587286da272d84fa0abed0275ee86c61ba6672774f86a5b218e76bbf09)
(br 101
(br 153
(pk 5 12 0x2e2f726b7ca67f9e81c990c1aef299aa12709)
(br 181
(pk 6 15 0x43413977cf80f4fc94b1fea5038dd08482e2f59c942d642cd9f4e27cf60dae4fd5c2ebed6e22940ee49c78da2f1cb8b5f563)
(pk 7 14 0x17c653f5b945086f3507ab89edd6509443a048181e4f93d8c885a9fb195983c4fcabfb50c9f1c936d146072752b684a1d627d64f41f3b9464163a4efde96c4e0f5f77aedacb23fdaed2f211649eb9cbbd568673079ceba3c9dde10ec8189bbda9784f612fee56b63)))
(br 95
(pk 7 14 0x3beb8c90d3e27d30ed9cd40f1c7d2d653ad62f177372672638a4b1d574fa9d39248d10cd7581b89a09cd2834ef6321d6f4c2d726a26ce1220882e09cfd20d6721df834d42087abe9ed)
(br 93
(pk 7 15 0xa224afb2f7bc95aeba3ca56b09012afce5b4fa9d32a488621bbce335534824ae264ffdfe2754ea7ca753e26474d209572fa7dcd3973983abf5796f4c5fb6a1f9fcce8b4fd573a3dc44fb8ab636974fe9a09166739c5a415733c7e27d774cd8d)
(br 85
(pk 5 9 0x6ed60b9338c78731ed696d8e8e3deae0fe063b8f363713d341)
(br 81
(pk 5 13 0xb296af958e8ecbaa28f2fb995d0c5fde1ad639b8b59341)
(br 117
(pk 0 0 0x0)
(br 89
(pk 7 15 0x7f83af55c0dc812ef0d3705c6e5ac745fde2ff36b03638edc85d8eef9f8f0e22e82c721a701def0395ce2ef4363ac2ceaaf2da9d6b065d41d434f9b56e92f55c0e38c7afdadc8c763c6e37d20d67)
(pk 6 13 0xbb58983a76bf07388ceb2f48d25868126e051e65c5e3b1b83bbc2e929f4bbf8f21076cc9f1bb1d388e6ae862fef6b0d35c78be8fd696ca2e6435d071ce3d2c877fe941))))))))))))))))
(br 153
(br 190
(br 77
(pk 7 16 0x478074faae3dcdc9cc85a8d63d0fd9d77962cf4fee789ca3d8effe0f28c7b81d7672bb7e1cbf64bf79cd5087d39be4def0e6f935763cbf4e1a9def28d37e1cf4934d50d92a34d8d645917ef1ba7d2cd4ac7bb539cef5d4b011de6ff6bfca6d4fe51bdc02bb08a97cffd36fd48b4a4d4f71b2a4ebab15f91)
(br 91
(pk 7 17 0x778c9c8a307c781cf5ff9e27b0e21a774cd1fee09b165a3fc294dcd4390f6e36731e46f8ef39ae2e5311d31ab3dbdce5d52b9cad08bbcbb4f3cef0d403de72a477a90f7888d2445f83dee737c77df69a5f58f7d03729039e8020672463c5207117d7fe7fbecfdb0f5de5d643579e7721fb8a4e46de2fa22cf01ad69a7)
(br 196
(pk 5 11 0x84dde8756dc9a8737c5eb9cde84ec92cd7dc8728ca61)
(br 189
(pk 6 17 0x6c5dc819945c27a3c8f72ffde243439b65acf1b4f3ebaf203ea43cb570b88f1bcd2983efaeb3c9c9ad321d9d2293f9c224db277afbffc2887bff28eb95)
(br 203
(pk 6 15 0x546e3963a870b67a224fda41ca305e3c2a87eba879f6743fec5de5183cf4baf7d3268447b93d6d9de4fc390e2e367b1f7c45a94dbf)
(br 133
(pk 7 17 0xa5ffa5b789ca1e7c035738da74391c73bff0385d76f4acbbd14a8069dff94615219ec3e7b0a8cbc54c035f39527a9aea3aa53bed3268b22e4de29dffba8543c69bc7aa93d8f11)
(pk 7 15 0x5b727a1b8e743b5398a8deb6518f55b01186ae75d7a1eb2351fe032294bff438397d752d0ee41e0e6faecff27f71ee68c65de52725183ef93e04f743bd2ba3f271b1e87a1d774c9a1)))))))
(br 186
(br 94
(pk 6 13 0x1a8dc9a50e4e5180e7a2251df61aa7c6c46fbf6565f61a8dd317bdf7ec24048db97888db89656ba3611d30f1ebdec8e610d4f7dd5d740232519ee1ef12f91af)
(br 110
(pk 5 11 0xa4535e367214df1716a129af1b6aba174fa723b017b925316fdbafb)
(pk 7 18 0x42fe9cae83d0eef3a84c12133184bdeba6b7d0abd4ac8d4feb127f94c9d650fb80acf67728eb8d8d1f44dcab60dffdee577bac8c9475e2cbbda826f76aef9f23835c9df5b628f5de3d4b69dc6e7c3c3befbd5703bc404071eee565e29f35261a77acbdc738684abd486b5e4f097)))
(br 166
(br 196
(pk 7 11 0xefffcaf012777fe1b5b11ec7ae010e2747dee75c687bc47328d1f2c1eeafb9def1038560713ae166fd5c57de271ea423a6b3dcd0bcec706acbbca44df14e33cfda3c699e4fe22962a2856f161affbb5)
(br 114
(pk 5 7 0xae1353b1d77860dc5b4c9d1cb28b558d30593df781)
(br 87
(pk 6 14 0x1dac42a3b578ca3f9caf1528ce27257bd1aa769ab6589c43eb84eab68934d55c3e963d539f13fe51ab609578ac739aacbdc2b1a22a41d81c551dee52ae322957d301)
(pk 7 14 0xf39d6dc4429bcfa75cd45379588e25194d7e8e137958a3f521ea98c88f4685382abf4ebb68b1f55bc52c645fa669d8ea79d1a2bf1b0f8d509489f895caea367508d32b7ea6328a3506a2d384d6a1a8a350ac6e74be577a6a6887cb541e71af1917cd44cf54c891128ee2f31150f895b03b900fd03f0ffcee1f2be79f))))
(pk 4 12 0x3124e7bd7d3a69886889aa159))))
(br 102
(br 166
(pk 6 12 0x38a4d7eb4869cd9a92cf5ddff263ab91e234f83ca48a4c66bfb09531e7e714a0775261ae601530a41dee9f5da4ab938b18f2726232f11)
(pk 7 17 0x8ae72313c700ea493a97dc98d86c040ea48d84ab631c3b7f1e288090ea4936d523bc38807cdf62649de015d11b3c343a1e5f8a2490e8ed3e4db54c1bd8e1a3e8ffc488c97f7ce5d075e703c4b727d8fea47cc4733e11698afc1e3d5b0788c9de711f12f))
(br 92
(pk 7 15 0x7a0f4d2ef2908f1a325ce5de125cc69778bbc3efc522f7785cb43d67b42cc5ee63dcddef1118dc7a377377879b0dc1beb1a96f1193d0689a494d9bbcac5f624891907d2cbb88bf72d6710654cb874290ac6c76977c6691bdde27a1dca1bb943)
(br 100
(pk 5 12 0x4cdc53ab372012d13beaf1e96118dc120bda562b32622a4262e8f4b570d0f)
(br 94
(pk 6 12 0x463b7b85ff92acd5d5ce46f70f15c3f99d5c82211ab89d5f9cb9f5094ba392b5fa592c56bf2d5991849d4b76a919)
(br 93
(pk 7 16 0x264bd4fd13a96cc73cf255f5ae8eaa62ba565a091b0bc76923f809941296dd5495e9118e8ff69de96560108bbe4afdcca2a40755dcde88944b8982524afa5d1ad758e494e56bf1b1722ef3ea5ab8991845ace6e22b9d1e45aca20adc5571f05cca3e5c412bec90897f7)
(br 99
(br 175
(pk 5 13 0x5bcaf5a3f2889a597c07ae1ad6e56623115d2d)
(br 77
(pk 6 15 0x56eaaffa482b2deba3b0957fdc87212b1a491893d4b43b72232f18c46ba12affeb0d17068b95ba74e8d4a96faa3bcd04dcbaa1a236bbf0b7834c6cd2b175f91)
(pk 7 14 0x2e9de1a5b5b038b8bb7dd5de47aeb1d1f839323c4cfa51731dea0d2078f6bada3f2484a272efcad8ba3f2e9323fbf14ea3f2b1327fd3e69ac2b26f5094262f428fd7fde1ac64b23dcab86accaed61b24ea8ac4cba1f72e86b59398e2e0ebf2308d1fbaaef5d0d175f91)))
(pk 7 16 0xef034fd388ee3c3bc057ebed1f71e01f587263d6ef111974525375980f1eae59971a56069bab8fa7229d1d8379a756e480cff3ab761cce7da4ac755b1a5c92d6463fdc7bb94fd389ea882b8b9fbcb7afb59a3c3a1ba3df5ad4e8ec5e69))))))))))))))
(vacT 80)))))))))
(vacT 144)))
(vacT 131))
(vacT 130)))

set_option maxHeartbeats 0 in
theorem cube3 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, false), (196, true)] (rootF 4) :=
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
(vacF 194)
(brp 78
(vacF 78)
(brp 80
(vacF 80)
(brp 196
(up (br 188
(br 176
(pk 5 10 0x1b8f778d15abbadc76e22f8eda25e710f8734eaaae6bd5624a7eb)
(br 178
(br 88
(pk 7 13 0x34c47c3729791782a2c221bc9c877bb0bf68f574d486d33beb9e4d34343f722bd0d49687a732d7556cf5d9697a71b62f2059a6a33564b5735bb8ba5247eac3c42bbf5194493b90c0ebb0f77b1fd0ef65757b1931d7791f0fd5935ab65165b57b96abbb2d47)
(br 104
(pk 6 11 0xa5335ecbba93c760771fb2da71397e8794ef39b71480509c86a3e1b48a47ebabd7ef66887ebfa8e3bdf48f949eafbabe9eac1291f148388cf47aaaae3e9c46e1eab11f3d1bc7ad)
(pk 7 14 0x25272a86ae97143f23f0e04afa711f48fbc8beed9e1148b475da18db21babd6e266a356d67a1cfa7608e357eecd55f444eeaf68df0f3ca1ecad15c6a1c4c5e7d778862f3eb9579757db0b7f51f17b1a3135ab2b997fec3bc2d64ffb6527b1897dadb4566a86b67227b2be16b2ffc31397135af6ba728ff5)))
(br 184
(pk 5 13 0x763623a128ec771155c3b83bb27bc88a8647d5e8e8cff6f6d16b1fd433c17951)
(br 142
(br 186
(pk 4 7 0x1760139619f4066d3f)
(pk 7 16 0x52722f53cd11793d9ce796a3da2fa8bd95b6c64be5e9c09d1da2ce52db4ae62b6b461dd7de4e4bd6dcea754eb7bb868f5ce84fd53f4b1b51ac433d7dd24fd46cbe971e82c49d57fc8311d069ea9e079f5ce89c9420969cd3cbc2f68830169e2d394b03d11dddc53d1ef2720ba22f34418eef80c36f614fd15ec5e7251ca1f8dd1f1334b02c1b1f6eae8ddfaa9bb))
(br 206
(pk 7 13 0x164736a729d2c1f344e6876887c77a5a9e8fb8773be87b1768fb8719c9e3eb46e9786a8574026dd7ab13fab5d8d83e8a5fe623ae60951f6feaeefe4f0bd5cd42587bbd9cc1f5f73fe87b71)
(br 70
(pk 7 14 0x27e893bc761aa7b15697fa2ee5df3aeb2cd513092c7522a953d93b9fffe94aa784e97dd6d5ef23f5c2ba5aef544afb14ae52ff57d1c2ea7bab1129fa952c19d5140453c8f9dea791f7494fb35dcea2770b3dcfa572126b4e664504e8082f5474febbd447fddd575f7f46f3)
(br 210
(pk 6 13 0x1c5016473a946eaa1cfa322d0cddff6f9d57db6da36d50cfeb6d9e39f56dcb02750c6eef439f6f85fea8b4300fd7df47eb8aef6a0d3b14fdb4820b43f5fea87ba0fd77a5ae992f)
(br 182
(br 171
(pk 7 17 0x7a3703bbc3fddc0e12ea844f523bcc842953f517a82b27af88b95b6cfe6aa0a34aeac2d36d11d2f23e6547d8befdd021e1651ea47435a7ce3cef652eee72d1c11bddd596735fc78eb7fb9b3d5419b57c231b89baadb9623a3b032bc8e8689aed5c79a6da4552b292dd616daaa9)
(br 199
(pk 5 12 0x86947b19855c01e6db0d89ff587b64f21a50611d73527c2bedb2f8be59aabddc8acf)
(br 213
(pk 6 12 0x3999616d29e8f89c0d54528d1c7fc24fab47b6503ae6d4531f6d2702c8ad43aaca36258777abc6474b28c8bd5c62bfa7f703481e14396cf)
(br 108
(pk 5 8 0x2acab1b1bbfbd57f3bcab99a7efe84327de536a280eba8ff5)
(br 115
(pk 6 14 0x19c20f54391f3a5b4da15de471fd1d91fea89ab3aa718185de6db39d45e9d9447d7d06ee36f545)
(pk 7 18 0x3bcbeab1ba4f10402650a47c23a47f99445e1273ea88c064515874938182da60722b2d3c4eca068223ae1948647da6024f4f39a081ce6450b1e295b45e45a7886e61446aa32bbc240b1774d588173322a7ed7a8a4f8753c3dd0c6501a7a3affb0ab22ff5950ed543f47d9448ff5ba3f99))))))
(br 190
(br 124
(pk 2 3 0x10ebaef)
(br 114
(pk 5 8 0xc0b0fd12d3dcc8f3d2169816dbd4095f6fd70db646e1d3bb5)
(pk 7 15 0x145cf6aee8b4cdfd699fd4788a23a3f47d47ee9ce59fd3eb988e9451f747769a22b4dfd3fada4369dd82c3e8fd7f59ed4840faebb36a15da71e899f504004090773433ecb478521d4a465aa19d4e8b85d7fa45b6f1d1db5b21f52c4e8edd50234312ae884b52cd44a16fd351b89447fd7d8721c296ad5caa4c6ebbff4b7eaead543f1cd57d5570d5a7df)))
(br 94
(pk 7 14 0x45a393bac22b80bade849fae989c4e0b216a4734d083f8906db04f3543b4754598a96fe84363b07a2dcf0c0db4852d17fdbe4593915650916fea10fe780b393681b99b23a13a91ffb7630dd6b80c6e876795ebbb3c57fdbe5f2fd79d7a3035bb3db5aad)
(pk 6 15 0x3ab9cb754654f096afa7d4a56996e7aed09768e43ba8b44b7cef53c9efaa11e14fda8a2e6474e6e8c89d778bfd)))))))))))
(br 178
(br 181
(br 176
(pk 6 13 0x1d75aee5ecbf6e1e23b1c194cc95c52b81e896e8b2d2298e5ba263a99776891c1b8a862f420d1a1bc758bd7b266ae5322a159ad55)
(br 173
(pk 5 13 0x43485edbd61692293ed68de2f42a6179d954ae550f5dd7b)
(br 114
(pk 5 12 0x588538ca6a48fbf214f25b90f5efa94d0d7089655fea84a60c5371bca380cde2f)
(br 182
(pk 5 8 0x2f27ea45e3ab98e63ddca6ba1aa41e2947)
(br 190
(pk 5 10 0x6455dca7bc46ebbeb0a614a5d40c6eaf0864a776e3)
(br 169
(pk 4 7 0x9d740c0a06532cb4435357)
(pk 7 16 0x1d1ad37d162ea7e0fd65273d42293ed76b7099d50e372913d67629516e91b81226067a2feba56663a9be4e6b5f57accac3d68a4ba9c68f901d0c43105695ab1537d760cb4b0d75b69f866a696796b14cd1a91ac4f790f018ec46438193acc3c060f768e63a5aee06638721ab1b71308c37fa1363e56881878e93cb590c34ac12a7ad7)))))))
(br 90
(br 180
(pk 5 10 0x18e7fe8b7aef396b1768eb163b3c5ed63353c6d78a391633ab)
(br 114
(pk 5 7 0x7927858e523e9c8775ed142725a3a691992ca5141ac74bbdd7)
(br 176
(pk 6 13 0x2b9d4ea5e2b00abbd07bc431a4034feaf1578cb3d7e8198bc148a32af788f55f5eaef60cd5a984d1e06bd195d8cd1c57ab77bc7)
(br 127
(pk 7 13 0x7a0d393d11d34ac914a64c12616f778949047aba475dc6ded5e3d1e8d78ac9cedd58355e72b284a4238d5917d585ed697e3b41abb94d6e5aaf297898e8564660d13294539cf)
(br 182
(pk 6 13 0x52bc659ebb260144cbca79f41e0286625222f5ba055531e5875d7562aeff25a26101991464beaca6022b63bd2ad08d)
(br 197
(pk 5 8 0x1686a3de2650bd4d4f3d5dc965a61bc75853bfeedd964341bade35633)
(pk 7 16 0x266bfd5b03d3c655eb433ab12ba790cfaa4bb8059fe253cbf5331baac684c34180ce4f41ba2aee070cb055190cfcab6352c146b26a4430d7215e998cd4f5fead90d69cbd4e00e9e4c331b84c141f2d0aed56b2263d57632bfc1cbfdb6da22b2cb2156d2ce48abb4ef4bc78b1dacbb56144b5593ac5acb4cbd53c01c6ebac715b69059d6798f62b758d53)))))))
(br 176
(pk 7 17 0x156bb8194dac43638354cab4731ca69991c664518edbcef1768c8a53bd8a29a54826beea199171dd663a2e456b359a2d1914a6f434867790d5f7b1bc784cee9e2f699969d83b0790c655ef143ebb768a15f06534944bafa98bfd418657eed5456d4cea5a840da20bafb5ba3535ecb74719aab5)
(br 97
(br 184
(pk 6 12 0x1cb6c8e5ec1a3e9455da9b6154e1358bb6da23b795ecbaa6ec449b6bb392e1e06344ba1cf)
(br 155
(pk 6 13 0x261753c99b0baa7224d1b685dbf4f6694c9c86f20c74633b73c9381a2f531dc28a3a357a12fa8c1e9993bce69e51c89bb1141307eb0393dda12bdfcf)
(br 171
(pk 6 12 0x433ebc419914b79c869661e1178183565b6ba5d0489a2882ba840e53346330788d4876734f)
(br 173
(pk 6 11 0x2759298b8557426d4fdd508a68515b62f6a8709db4feeab71987817575945f259db3fa9)
(pk 7 16 0x13916d4da5ba24d1879c86a27e2b21aa4020353a7f5ce4024fc34460710da964ed4f55f08ab2bd91cbed8bfda8b7071a4d22b2f65120a59c8693bfb1190d7ea4ca1ebe0c146ff4eaebebd84f657b320710e1436e859a7e41bfecabaf6071da8ca4714283ed7b6a36cfaba154f0d239aa981bb4d41822a70a23b69356ff576a29dec0ebe1)))))
(br 104
(br 87
(pk 6 14 0x11ca6af0677d74eabb559354764ef6370dd0cef6dabd349733a32df6a477acef5f8505b218d2ac9d76c7391cdf02a38bab95eb61af4ea5327238fb5e2b098dc822b3dbeadad)
(br 155
(pk 5 10 0x58834faf1af336ff2ba71b4e27d748bd6657b6b468e34596fbfabffa86f5b)
(br 195
(pk 6 11 0x567b8d00aff033a86a91e21b5d754c5581bbeb8b94dac765fb7b1d45ebddd6b19f56b3f23b77a7)
(br 177
(pk 5 10 0xef5786bdcf4475d745711d5ac576be8e178baf6d65daf2b8bca76e89)
(br 182
(pk 6 14 0x5dd4371d024f09e448687198abd3482b6fc742ffebadd18e8b22d12ceb6d598e8315ceb54fd866c778af86d5ddca75c7d3b2773ea1170d75ef)
(pk 7 17 0x3bc34f479ab29c75dd74b15db1c662eb6a7e233f75c5e0a0cd743c16f079ce7ec6aec015f13063d2e58819d4fb7de21aa758345cc7170d06edac6baea981dc261e0613f1d5aa52b30d0985778ecb71b970262f870bdac2868eddf563347))))))
(pk 7 15 0xe58e7a2f5fe5706e39eaffd63d0d5753213d57650a42cb2bf9210357638bb95feade695cf45e065a17731e57aff02bdd5e2f2ca6d43b7f40a37015d8354956629703fe0122ffb5ef614ab9081a3d5dc6e413c77962f0250e1a337bef0b78251ed6efbf))))))
(br 176
(br 117
(pk 7 14 0x17b6d6b1e5c77b2694cb5a32156f79d7b6b6d1b06cbb5a8d0ebbe740c28971306cbb6f7abf02269685dd4145b9ea633be48e36bda706d3f43b6e759e5e6046f8c22af145e35b6d99d213bf23a9ddec0d97cee89684de76d689683051bc6bcbb8d096e78379d0be796a12f4555)
(br 190
(br 181
(pk 4 11 0x2aacc6ecf7f5dcb46c76e327)
(pk 7 15 0x718ea5b3115647ceb3e1ede20bac5cbb96d70bdf17755d71bef1b81b7598bc57c1bcea3fac4fcb6dca5662989fe74d96a7552f94cd79d4715685391d77746ea4ef6f5c314b6b828dd662698b7fb0f3c663f8199b3b23ecf272d422acb46ce50f68f9771fa3d132d1b9dafcabcf71eb13b4428d3c4626a50e53dd59d67f791f2d71d745))
(br 181
(pk 6 18 0xa00fa352b6f67914e0f529b8f5bbd0b1d5d7c7f598dc451be05772cdac9cdb1d7d0b3ef6d1)
(br 195
(br 210
(pk 3 6 0x16e4d3fb3c7f52ef)
(br 114
(pk 4 4 0xcf5595b189e5b4ff7b)
(pk 7 19 0x7e94d8e862af1b84c86f1193d578dca6f653c1418aed5647d463b1a32af3d7e6d8de05c113f5d8bd3ca6ab3d19ceb8fc969d5315d8157647d0e8f3a9e81eff00a7e537b270b87a8fbca9451948284dec3f798e32e47dd437810cbf97bcf7ec4e27eacf065ed16bb269383f49cc32752e7934ba981612d553a8c755b9898fd2e56cc747ef6233597b47ded7)))
(br 209
(br 193
(pk 4 10 0x2ac8f4393566b7f22e5b8ec8ff78de1be3)
(pk 7 17 0x5d8d94a1d775586c3c3b2394d5e7578898ca7e36abf28f8bb67ba82d66b70eb9d67afdd9496e535f05a7e6748f66e922c37c6474e5fc3876beb554bb0d94dc6bb555f05d5674eb15afb1da3157e45cbb735b83ca6ab9d5fc7826dbbcaae885ac313959a363f91fda94d1e8cd6857b6394cb7c95647c3ec31dc943f5d20fb451d77ced7))
(pk 7 16 0xab0502d762fe8b6db468aaeb9ff1c6059edbae476bb72f8523da2aa372ba665561adcab5be05b60b1d6dd349a78cb826abf2234382889d8760f5f78ba9483bbb0559ba8baa8dcea37734fd56530eeedc71e079481c06ea27317882a3e17ef6398ebe1051ff2eaad91c5cbbb0256d1fefaf7b))))))
(br 184
(br 166
(br 127
(pk 7 14 0x38d310b668aad3132db7e87de4a7496ab45c6562768946840b58b8fff00e355b4b3f89abd49f4671e89abdcd4a9dc626b3edd543c55e8efbb8db607c56ca7f746db1a29bc948cdb21588add1b6c6b8deb451496128071a2db9)
(br 99
(pk 6 11 0x467f3c59c39ce4e339262355110289bc8a27d52dec8273ccf1733c55e5522ccc5533c58670ee09f157888dc318f7bb5)
(pk 7 18 0xf478b92991d3d675983ce367814f62db671915ca12fb4c48eacc1f2c0d795288a33bf05e70db6213b79c4dbc1ff03faf1b796dccf9dec857b113d015509c149ae3135b7e2aa29cfcf434672547dacc67539b795522c62e31176f0c60431b314c47629fc2d5ac5ece50b8a9c4ec7da84f5b9864d1986e267ac3135c673267aaa1d24ec707ff9b56747)))
(pk 7 15 0x661fd3ee99abc614fdac333b0db6785b4ab6391d19131ba3e550d6ade2671b4519d3865a669aee3b11c38dc8fdd8d30a41119548f83fcee435abfd1d91ff1537b19c064700aee6f280abb39d6002f4466a3273ac6c6667d1))
(br 114
(br 117
(pk 6 12 0x21148bd0ed031b0ad0f7f86517dfae3d2b94956ae1b3540ef617baa2e51091140f2c25742bedb03c081a5d08142467b15ff46f7b0b8dafe54d67)
(br 190
(pk 7 14 0x4affb4c4445c5b01bea1c7312ba9b0cc0af7293904a98a1c5b170cbe8ac12ce0371aee00d59565fe0233424484ca564e5c61590dcc4c4d094c6fa114546ce33867b6c069e72e32eb25188d148f802eab280c0b228ce12a552413911e9d7)
(br 195
(pk 7 14 0xbb34fa94df4ea948045630c57b4625c4ff35d40cce19bd4fa98aef981e9e523e5283fb9a7a8ba90de510ee528bbff754868798b8c04dac323ec51911f338d83bd90a62e35904887aaa3528eb4f0c4042edadb67852cf0987292c26b4b6c0c28f552cf438086dec175ec62e359346bb91d7)
(br 127
(pk 7 17 0xb77549c6ab6989ea69616ae71328c022b069cb6a62346e333d6c63958082bada1fb6c36de9e3ea585d4a1a4369b6dc6be5669af91223da3ab391c31625648f9b59ebe862e1394511721c693ba62512d53d47a49ec9f5ba798ebbb1f6d5293e985c12baa87289c69e75d3013a956015dd8e3309e1763b461ac523f7b)
(br 152
(pk 7 16 0x122b7349453118f84bd4a6fa87d319ecf50ef7842310c6763df5243efa67b883cca51f34cc81993cfad35f09d01bddb605b0cc30355ac6169b1f6701bd8f49a872f6f707d8ff8df3cd398d8de475fc0867606f6fe88fe3a92040f4d64c0b6afaec6f63902ade47066f68fac99c67943bd121754a45158a1011597)
(pk 7 13 0x4a5cfa7554f3ee980969ee65d0e0da69a786f97213167fcba7731c666579d313bd3c6effdeece1759db011e5c89de9e437fe020d33afb0906ba431bfcf2ab0c58eb20c670c444e8c8eade515bd9c3111f20668fc76d3731284e869045643bda9))))))
(br 190
(br 166
(br 117
(pk 6 12 0x11fe27a220da3a61a5f8acb35c623c533ada22cd058efd5fee28ec1fe222892c54fb3ebaa2716f268d86f27b3fc59c3696ea8abe23ebaa6db3ccf67f168c44cf0c4ce22dbd145)
(br 127
(pk 6 16 0x11e7f08ee759e7f4e1949b3bbaafbaa6519f303db88e9e479fd9c4e67007aaf4e68f0941e16dc80fd4749cfa55e3ad147b2d3ce4e8d95b6727f11a945)
(br 195
(pk 5 13 0x8f6db43f191117b29f19fc46327a2272cf4e848f024aa51a1f1194251edb727aeacb)
(br 216
(pk 6 12 0x27edb0b667421c9fd768f6c38b12cfbcd93c1f36db4e1edf93d3f53c027d1911bd96e36e3cf53aed7b4d55)
(pk 7 17 0x1ce3ef87feea0126aabe8bb1b5b838554b5b83a68ac7f58c25ff9e37f10be7d7bf3039fd569e015d573a7bdd552de80e659c4403d89fc4cf405f128888e6f19fb0c9a7f11194e3994a7058367bcedd5400aa85b16e9d7e9e412f99d2de8ce64445ec9e9ef103904454c78cce60f3cc79e2bede4259633b3de538c878cee12afb3dc741ea7948dc5b28b9)))))
(br 106
(br 124
(pk 4 10 0x425a0b6373e83d9ef912456991f)
(br 169
(pk 6 15 0xadb2b8c4e84a2a9f7c50e47ca25f3625af99d5614fd8e687c320ba40b7cd0ea48f84986db0358b296a71a687671979a923f5c11fea8a4727225976806ce47c5fe68709bf)
(pk 7 16 0xf1dad602a3ce33d0f673c54f5dc663b19c7d43fa7bc5e734a7c3df06e140cbe78bef30e7953f74ccea2688dfad74f0a38ea08e6374bc743f4ce2d8278ea9e8fb039eb0b13f5b7c4f46ec2e5a3e6982a59ac6d5767f33f607355768abe1995d9ec7a8570cdd28f06687bf4f00f8d9c8901ff4fd47e756247d2d16ac090b615dd576d03c6ef119e1efad)))
(br 172
(br 209
(pk 7 18 0x12dc61dca6595ddd4a6595baee8f6416d3fa9ed65a3be50fe13c770a79e09ea6a2d9c312a87768dac7e80ee67369adaab459b70cb7442394cb4f9746ffd9c0a36d15598a4742fe1646f2aeee3211b1faf2ce33b46d1c319477da5a1f61b3f87f368b68c0a6a26e6ce766d3f89a5a55f2844f879e4b7185dcce6d641ff4d2d6dca33b6a2d5684a676cfcd)
(br 153
(br 99
(pk 5 6 0x4a11323d0e26147d1f61cb5969e219aa1f7)
(pk 7 16 0x9c1e1b4ce3c2da1d167fe8f4388687c42ac393d89a97cc563fa14bf147be975e25d7f47808bfca60e8707d21e1bffbfcfeaa2edd6ff19ffd5ba9f8807bfe3f10cfaba5356f4380871e1dfe1e123d43b6c78f33d43b35c105850de3d1b0a87425a0f133aa1aeba7fe058196ab89a71f55c1e26eae51b8bb56373fc7d3c31d7953df798eabd01f7))
(pk 5 13 0x2bfa3617eaefe55e6b3ffa379f799d55ccd8f2d7a2273ba03754fe232d37)))
(br 104
(pk 7 13 0x7f4451bf46c468cce26bf69dd8ae8e8debf84ba0f9c1429fed34c8aceab80d5e102a7fb6ff2cdcce6cd458199eecbdafb6bd3114e96b05da22b3acd84d88f934a6289f57b23e6f205c5f23ce7b528af9ed4a5ed040c5d5ba8fec74dac68d099eac22dd3a5ac1eae0bb6b610ceec748222a6aede6077f)
(br 181
(pk 7 16 0x6571b681f9b8adb458041be3841fd146f65e65887ab85edd24779873435edd2599f5543d76328dfcd5d48090b7cd8e9f63c6e82d666b3c0c6cf21eb35ecfe84a489e52c452687da15896210563fd68a3ad6811352dfd65359150f479acf19e0218a62512214575de519b76bb85176cd130ab3452e9b91f5)
(br 153
(pk 6 12 0x2b6877b90e8e1dfad5759acfb1087cd0e07ffcb3767f0a6d47f58cb5daea3850c3cf6bb2afbabbd)
(br 209
(pk 7 15 0x115e241cea93d8605e72c1fd145b6eaa2081d7b6b47faed1aba8b32cd573d84596b2af4a03ed55668f9d3f8aada15429488c46973612caf6013fadccd7508b2dac4ff91c2abed00a66c3ed97c68fd58da144caa7f8b30d3f5ec8a4d10d74b3ccfe6d165a79656b4fd647a415594a15d19591dd1f4e6b1123eba7fcf)
(pk 7 16 0x4e9ae281c02193584c9ea50de4edb8577643c4443f73ab4f5359fc46b2f711bb2b938da59ac25a7890c78eb43e574ff9e3588ae85118ddcd0abac90ebacae3432c5bf56b112d6571a16a31295b4865ac8ed7ecf177747d567351f33a260ed5d96d2b1dadb7193aed0bd45))))))))
(br 182
(br 204
(br 192
(pk 5 13 0x21033e8ced334cd18ade27d5981fd6c6aaed63bf2577f1a6d668ed27fbba5f5)
(br 108
(pk 7 15 0x558d85768d77ab7f4ab0302c6f1f6731f4cab338cc249f751f789a647de32db293f5cd95094d6c0ef7da66722b3a848139b2a1066cea889c48f97792783f25b117f11f34cd396c4517c84ef5)
(br 206
(pk 6 12 0x3348e369fb3ffa47c764b0713ed3d5e05b9ff6fb3832c75da3e672afaaf8cc23da1c9ecd678ee2f4cf734d5c87b5db12b4885f352f545)
(pk 7 15 0x2623713ec3baa333143f57b8c63e994f2a8cd563d29788dd9ceaf3be076cd45553f94f6b3fb980f65d3550119c8a7f4fc186e4423eadf8a9e22a43fa7ee984f1159ea9f5c329f5eeeaaaf888b534cd48f905d54b60d597d463a3619b2d3cfa07a0b8e89e7f70e1b9d598d3dcd9da653c3bb3a2240a10c5c3204188f847dee4111a34be88842ca2711144da7add))))
(br 108
(br 183
(pk 4 8 0x372288b3f595099c7563b3df19)
(br 197
(pk 4 6 0xdb2ec16ca32bb85527f5ed18c97)
(br 127
(pk 6 13 0x3460f5599d94eb7c452717faa1e60bb461883aebf88a2b19c8af5cc457f1c6fd7863b46a78acbaeebe0fc1cd1ecba29383d094d7ffbe44555afed91f)
(pk 7 14 0x1765327751d9e916d35f3396f2ada66756d7ee9a94f155fd2ea9b2862aa99c6e33c7c2e6abaebb444b2975e08aa36b49fde5b7c587493566db18a8ffb53aa677889f60db46b355092e8a6d7b9551ef28f9e4bbdf63e9f32e9391d1149d9445652ff669b46bb3f87fea88c44b8dbbb43df552eaac3d4995746e651762eb))))
(br 192
(br 122
(pk 4 9 0x3547a0a1dc0d1f2888cfa21944fb5b)
(br 117
(pk 6 9 0x1c60763eab259878faae1678334fdc6674233e7aa85c0dd5c63b399dbdd40d54570902d9d3f45)
(br 127
(pk 6 12 0x38ebe3f7b9ce3cb9b54a267d038ba5aad04bb918af1ceea53fdd1d288ceea9443de873ab42f4a57d89a1fbc51f)
(br 87
(pk 5 9 0x41a54feac73a54fda67a23d4553ea9e5cd347)
(br 183
(pk 3 6 0x9fb59fd2dc667)
(pk 7 17 0x294874c5c33a121aee43a633edf323e14d323e1734eb7877475c6733fb5f0bd1908ebaa47f990498a513228ca3ec511884291f31d171db28ad805e7a8babd0442c57f5b617985da60facc53da7d54aec988c442884aea5cdb05e3f11e7b5db4e17a32aa0388c45947526076daac458bac412eda6ca67199091b695419c28dd8ef6f03f195d9747))))))
(br 124
(pk 4 8 0xab1710ed3555d55c20645)
(br 122
(pk 7 16 0x5bb458176b02ca1a36e7a78888d941a16990267001127a3fe9f95594477fab60632d6c6c0d14e62191fad88a26d22bc6dd71d02b994abcfa0dcd4f473e3aca078fa2c53cfb8ed59fd98eb2bafbb381bcc5d57bb3955d4204d99d77ca330de9df)
(br 206
(br 195
(pk 6 13 0x35888cd677a91f1d82185fe91f97cc960cade76f4fd0fc76d423ecfc9e61b3c7647f981b1407ddfed5e2b4387aa7816ade8b2ed367b4643d291ffed7)
(pk 7 16 0x1ac0e555d8dc45481806abcc1624dce98105a1eaffb5c8f8b55cd0e0ffe8ec2f4f39804a51e9607ee2591c76dbc9af4427f02c289a9e42f55eacbe0a737fa3b092ee9e067b8f836dbc5c771647d9c4215abb9bd47cce1b7a7f56c7fa8aa5d7c6622e1529381636c7d3))
(br 110
(pk 4 6 0x1a129004a5548ad3)
(br 94
(br 90
(pk 5 11 0x3dd6aa5b1fb21558ad5d1d63bd788962aa0a3ca5e3cc5217aa9e37)
(br 117
(pk 5 10 0x19cf70519eff31ffac40d5dd556cf08476dc22bf1073f51b70f8a9)
(br 115
(pk 7 15 0x1a6abdbccd334d3143aaf3dc213e9aac8aca115979aaa3dad5fa8e938d770a8f337288f67abbe732aa3daeec4ec755abacc47b38e70b6aae7b073f35fa3daeedfb34cc50c473813ee55d70f329764ee3fe8e73155629eaf73670cda6629fddf47)
(pk 6 17 0x558dc07db6bbaade3090aac62df1ba3850832c0dba895e27d6399e9e1b8cd96f9157e5f054b6536fda4241104ff2d9b54f0543ee37d3e6063a6a7a1c6e5523))))
(br 98
(pk 5 10 0x12ccf8e9cc4faa9dfc4d70fc8f8734233f1293fa1fab9ee5)
(br 90
(pk 5 9 0x10594fbcde2e301c0eec0cb002aada82f1e606a7f5)
(br 38
(pk 7 17 0xe66df8e9d4ec1da39b78cc890275f362fcc0ef73a8bdd977b74f1162771bf0799d54a10a231d4e34f07a5a1d7ca7a1f8d76f55473477ba156db63721c2687eaa8f0a02aaa3d5deb384b1b1d98a7e0f30a231b60fc6c36aed7d69e0ef9b3a1d14421482237b9094abef7e6139eaef987aa8c7e71e651d88c4dee375229d66383d0ebbd7d3)
(br 164
(pk 7 12 0x2a8553f9acc48e9a7770a2be99085209561b097540b6a1f5ffbdda8e6fa14feabe208b9d3380595815535a3d3f0603869e4fc467d0ae274e2ea83fa799c24f29e0a67271190abbd4ff4cc6a8dbcc16d31979b140d16b673788ce99e773ea10a7f329f5e2a7d70dbc4fa9fbaad4d320cb51)
(pk 7 13 0x4c53d11ef7474ca4fd53eb6eb95c6dac471b19df03fd8158f9340c1600a1096729e0a33945d53ecb453c5d52163be9946d8f7f4c00a3aea9f58d52d20b32816d3be14fe653767d3fa08093fbf052d7c871b0083df4288c094b5f21d7d77d57aaa27b3388c262a8189ee31b88ef847fe9124f6d74f3dd56c75aa8b041a71d38efaaf371)))))))))))))
(br 166
(br 195
(br 127
(br 87
(pk 5 10 0x47fffa7f4ace9732d547fc3b9d3c6d1651af8cfe73a7ac76c31)
(pk 7 16 0x2a9f40effc4c7ae55ef10a7a3bee673978d5855cf3d2755b6d6234474565f6daaff634e5e23a5b6e282798980edbb12d565e3522701fcaab2784e762e37ec73db33b6bae389d8e5246518c952cf123a9a4fa26963f58e92f283b7baa35d5e39fa2e609ab15b8d7be7b1c314b68c3468ebc5ceb629db0ea85b551a672974b5))
(br 117
(pk 7 16 0x12db57f962ce5fe3696312666727d8fd8e725ba86bcaff37fb3d8fc1a7a07ea89dc6cf2e722d81346cf03b392c970b8c6278abccf4e53c330d331a367bcb38629bcc7d3aa3d62cbe222af719c58b6da9)
(pk 7 17 0xf3cffa5336d9b09461c8cbc43f51e3715a7653c44316b7270ab3651328d54da8b598dcc303feb729ac76f31e214f4c0c5c23100cb1540a1bbf75bc3759e5ee1aea16cca3b8cd58ed6d9b5e2db732c5542b541a2155e6b311ff53a9033458db9a7656d13b6d885237d79ec521604fecf02acc6e26ea8ad872c0253f5995b49716cf11a94d)))
(br 83
(br 117
(pk 5 9 0x22c57f1b2e1aad6247d86aba68ac6547f32cdb4361112955)
(br 87
(pk 6 12 0x14a2579638356e3fa952dad6625bb0fa229dce22578b5f18a797d4aa7b5ddb8f1d16c29f7d3f55e61b99dcca559b5aa88a93ad7)
(pk 7 16 0x1daaa9e53c3d566b74871855553c6ed6fd8685978c7dabc2accbf2627d0cc157cceab2f981fcce32b3556b58853a58e37be0232bc51dd434452d16e3117b4ce7f2667f6d598053fcaaa01667556b4d522699e13aac49a3a4fe33225081b95cd0956e9672ad7)))
(br 216
(br 179
(pk 5 9 0x39ad22755adc4a391cf3193d38a9d5c4eb4b2a16056ee2b555)
(br 171
(pk 6 12 0xca4d093d094c2056699aaa9e7f198e67211ccc2d949e8fe9d55ae2c6b53c819987727473a994af0b665475565b5826af96d63b31f52e511a9cd)
(br 187
(pk 5 10 0x5285b445aad3b6cb04dcd3d71b916ab8f22db5a227676a1b23eb)
(br 189
(pk 4 9 0x116c37522e9e6712e2c8e9fb45954fda01)
(pk 7 18 0x9fa7556b1cd544402e8d4f6b53029da367f47b61aab5a700a18b32abce4fe8413a2d4d94f5565b581165530d3fa15533b1d568b539a6d124f57aa9fc64ce9c6711bd470e4a40b3faa99e3c4e6d389f44ff293b699e1040c7fb54aab53690c58e28ffa16d3468e13b6e50fe9da317863991d3a1353895cec9e848f36b865554e672b94f55a71bc381)))))
(br 209
(br 124
(pk 4 8 0xf9626315eeb70d425f01556b)
(br 180
(pk 6 11 0x4584e3ba2ca6aa8453428b6a2953c3f9c96ed6eda0fd4eaa2991eced51cc733916794ec72b651f4a67f74d736eb)
(br 203
(pk 6 11 0xce8b0d8fd2992ca79d268a6bb134fd17661965ad51daa99cfea4a558b024d25157e526b913ac58e7bb1e2d4b5c27553389d361)
(br 185
(pk 7 15 0xf27f4e355fe631595cac8d73c0227654fcfe22a4b384346b327e64d0eebecf6b427fbb259aafab8fa8f7201b72baf829340fdf23fa94e1db02ce934ff1f4f1fc1df27afde59ebb5f67)
(pk 7 19 0x3bab794d0abb1c9c6aa799d764ed79f9467b179097cf6a13633c9c6d54ce67afb1cceb127ae5f675ac4d4f33ac58e8f6533eb8d93b90dd9db93147fd083e9fb1c6c9db4d1881339a3b74716eabc76d67a158e04da1fa75b54becf6d2902c2994705d1b3c78d652863eeec36c9eb14e6db34d)))))
(br 153
(br 117
(pk 6 12 0x11627c081c8b67916530481eba1675946f0c2755d77303a1b108e86bcd123aad7fa11a8f29754d)
(br 87
(pk 6 11 0x379a4a203be826877bee3c746e2d8ab7a03b28dae29ef1190dd4f63a3df5701144767b8dc4a17db8efe3a4e3716eecc75f5d8dc0e1bbc105b7d26a9)
(br 82
(pk 5 11 0x133d2fb3d1626af4b737495c6c8e969d8e37)
(pk 7 18 0x32df1ba12771916050d1903a59ea113f8aaddadc4e73ae1b6206879481f1c8b3fb3c2387ef19fd0fc64346d38caf40e37432c7aca070ac1e7fa0d21373039c6cf5f4bb757b8d72593e770ce6518c95ef1158e605bff3fdf425ffe22b3919550a42720f67e527ea9146cea101eb8d0ac9d09ba681e2957b3ce46d6e9684286469c78e370da709))))
(pk 6 14 0x6db3c0b5dadc8f7dbce75687e7f2ac0aab63f352225d9bdf3fa8b3fb020d29b357c535f6d81dd437038e75606dd9d2df3eb9b66ddbaec29be146e9a3b))))))
(br 186
(br 180
(pk 6 12 0x36dd36859e2283bdd9a70afb23ea7b8bfd1152d761dc19deda43bdf34c8b7d9768f9a74f0da167e250c459fd8e19df225f67eb)
(br 195
(pk 7 16 0x4b75ba262321a79c92c3e0d728ccf5778c2a7e2442699c8669fa6816cfea33c8f6787c57d58eaf6dd739ab781cb3add86c09e6d9eaed107ecb6f6a18312103158db3fa9fc8814c4f7b93ee14b6db50d81eb)
(br 142
(pk 5 10 0xdb1c9b117810366b3c69b0cd96a2c8e1968a5a2f02cf19df)
(br 181
(pk 7 20 0x23e9fdd27e6e2353dcfab3ce639554b275d23ff44e0f5f6bb90463ecf715815bf5275db1db55bf989d8e8e09d5bc257e0ac75df323a90340e375f27eac7624193f20938aa21dd4255ecffedf5a8606fd36cfba0dee4eacd6790568828e522091c1b1ef9119e077c6c22cf579fc6eec2752eb9a1fe89c4e1f624524e562d21ffb7c6763e8b96c7436dd7)
(br 90
(pk 5 11 0xba14666739577f54f2113ba89d2d5d644f5db3c665767b6d9d4f43)
(br 209
(pk 7 14 0x11d6b093add2db4be5a7f8b0b444c941f626bdd4fe873c089fc4bd4659e97765d96e5f99a1dc99d59c25ba101365dabb3c9c276d5db1f358131f3c1dd0a3ec2d2b420f89ebbb1c8dfa789d16c0b3cbb8caed9f0afc0abf57b3cff8967)
(pk 6 14 0x4746b703ecd99a7e0155eac7099a1d4b3d0ab8c9e2d6f83201e8d9e51a2d0e59032663f41a7a640652ae5b9a29578b7526656cf13ccf7519e1223a3b776dc2bf4367)))))))
(br 206
(br 142
(br 209
(pk 6 16 0x815aaeb71bf4c9a451a3c096e05936c43f4d3229d29c60577a37dc671d59a640bc4a57e01576758167afb8ce3ab53)
(br 181
(pk 7 16 0x19b76875aa7045a54d5b0556f2385aade6f811bf1cd1364eb14b026b48edbd76b5418b49c1388dbd6929a3ac0ad14f6683ffb5c0d03a9e23116de0c4ecd22add81570b49db78339b107607e716de456699ae0ad23460b62a5604de299157600be8db784e835f80f9eae0de2b9a4c95e2e431cc946f27da1a4e0adc1d4a0b6215c0b716de7048a72b109f683d9bc37a9e0747a99e074be3)
(pk 5 11 0x1c8de578bab08e3818449bd43b1b298de572694c0f3c9d6218a7e8ae3)))
(pk 6 13 0x6a9f815e2514d2129cd1d593c4fa42d34743b90a3d3f6de72b2872c2aa5a7031a88ce0b0ca68acf2b6f753c1434e48a233e8880920f305119c819f44e5e9f5))
(br 180
(pk 2 2 0x30255)
(br 172
(pk 6 13 0x6dea43a3c146e2d9edb3a868063b435d0d13a378368bc08ec0db67545b6c6dc59edbc0fb3d6edb23aedc1d31d48e53c761aec9a968b2d678bbba7b5633)
(pk 7 15 0x52199133f1cbc5813d5703351b45da228de9fab6363a31b9981afc76198e8d768127e1a0583570cdc5b788ae080ce46f08a5a523783a94067237d6c17a3b106e2dfaadeae9fe381f464503e6c6f29ac703a6cf))))))))))))))
(vacT 196))))))))))
(vacT 144)))
(vacT 131))
(vacT 130)))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

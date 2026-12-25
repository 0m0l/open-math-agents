import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2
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

private def cellTable : Nat := 0x1000a68002c1b46ce001790003880075c0009a001c86b9ad35ed640039a001c5000e8352d41aa69cd5b4c6c1a5800641a468cd8b450005f342d01b267e000dd000ba8005599c66cceb34679998002740010e000f86599532eca40036600090649918002e400220c7b1c6418d326c64000fe00196629898002a98861cc5b0d0007630ac24001c20011a60981800521805fe0013c5f97d306be1985ee00165000f4800149785de001ff000272eaba1765ce00065000e32e2b81725be0018a5b96d8006216c5acbcad5000b62d2b44001360013a599658004e16458cb3ac5000628004d16057cb0abd0004180074c000ccadab5000308001240005a0003c559558007d400428a9aa4551512aea815853caca9d000d08001a94c52ca6a9457149800654000e4a3a8d000bf28aa214850e0010a509418004fc002dc9fa7d0008b27a9e4002849da74501392ba9c17a4de0016b000c326a9a4002d2001ab000d6800844003b097a5d000f38007892c4ac96a550000f8000692849e001f249925252924000c600030489218006d12047c91a3c4c11d2628e13246e000c1000cf8002011845c8ca2c469152668a4002fa0012f000452228811243e0015c4390d226864002e200075000258000c90841e00047000dd80072c003c881a044110120a801063fc849fc428fd800588fc3ee0017b000521f27c0fa3de000ff000cd800610f43ce0007d000421e278400324779dc3c8ed1ea760f63ac859d50004f8004dc000f6001bc398e5800690e438c739c43a0e18003c4002606f9bc380dd8001bc001106d9b5000d780073c00072001ee358d5800750d434c6b9a4360d18001a0d033c6c99d000a019a664002b065994370c980051c0034600076318c518e624001586198500074182604002a60011e2f8bd17e5e0c82ec749744d8b98003cc00246001e1000ed800770b42cc5a9650002d162580b62bc5b95d0005d15a564002b6000b22a8a9156544001ce000a7000b0800158a428e001b0288a180010c000bc4f93c2809d14a4e0a626e000ca2689914e4c400146000da258958003409424e00183000dc8001509023e000962388d122464002e445915000498006a40011c4390d000c610a4208820c449042488112e4040019e000f41f87d8002d40012a0011c1e8790f63c07c1de000df0004680069c0008a00207000f80e238400416000261b86d0de36400446000501a86980009400424338cc1a0650d632400026001fc18861800014000302f8bc1805d0c62e07216c398b5000e08007085815c2c8ac1d0558005d85414c3a8a5000660a22807613c3f89d0005e8001e400338258941304980063c001302388d000c008a2204810e000af000b3082200420fe000a10006407a1e4001501d875000890721c03e0de000c3000778006dc0004419865001018007b0300bc1885d001048000d82c0ae0020d0002c0521402a09c1684d0001a8008002408e001eb000140421002207c1283d000ef8000a81c06e001fa068198000f81805c0e82d000df02a0a40033009825000368001701003e000b60380d0220603402c1a815000af8005100801e000d4018050120203600c268042e001

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, true)] (rootF 4) :=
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
(vacF 105)
(brp 99
(up (br 75
(br 77
(br 91
(pk 5 13 0x2f8aa06057d8838f53bc50127848e32e8a7c70723b0cb)
(br 145
(pk 6 10 0x79f90314baf101958904d3b1705950405f2694600d85dc54ab58148cbf0ff891f)
(br 109
(pk 6 14 0x14cfbab96715a7635531fe10b3939eb63a76e68fc1f0f1c5343426afc8e0e6f4b085e10aa5bb5a417e3f1eff351bea5)
(br 85
(br 162
(pk 6 11 0x31ecc702c7392c0e86f779118483a1a78173b71c744713d0c2b1fbc148d9e0f1db371ef9c7436553146f21d039db8f5b)
(pk 7 16 0x148d4449a876f97c4c8c74be281e507391818130709e9bb030e3ba58cdf23a0767c70e303298997ffd94652313c2d5f91ef4461ebedd834873e1734db7666771306e4f7ce11618903ca7948c0f0ba2b30ed81616f873288c2e103e385e17834b6ded3842f435bc0d4c8e7acf))
(br 151
(pk 5 14 0x1fe243d9ccf2066a4ee381f903afa1b8e371296566913dbb431d37c8cdf1)
(br 97
(br 162
(pk 6 15 0x2f2308e153cd70c3e5e85e854e87d2ed234b07ca0ad3b961f02edbb4f7958f7ca632a541ddf03bb03)
(br 83
(pk 4 7 0xbe1f2253034b0700a77be11fb3)
(br 81
(pk 4 7 0x1f35b333dbb2f4fa65d0f99f7d73)
(br 156
(pk 7 18 0x615f071cd477843bc8ed6610f8b613098fb5c5d07de74d75de42f491df11db5b99ac3f7a530314ce915be41cfb7d9e0af91e9f4bd3b550f9792f55352e1ac7cfa9d95d98b3d4a65d3ef86182a7)
(pk 7 14 0x23133e41d8acc732eb28c7170891848e08be7c0fc247123ddec13c2476b09f09977fc2e153e8cbf0d67735c263b2a7626a8e92902692f550baf39975d30b7de53e6b09aa74e19d2fbca5953b1197d517819488df736a60ac54b02f4aafde25d5530705557d4eef9552a05844f76cf)))))
(br 61
(pk 6 12 0x11812f071d010c7147c6e420a561a50ca6b32b1fe54e960351348be152eccd259ae399e4b5f33d4d732bed)
(br 82
(pk 7 13 0x155945d38ceb074e4bb3e39da96259e271c899e1c897b5f98ccfdb0107fa3b52e75a76b2f7686a52fd39787b4ecba391876602b32f534221af12fb94ced1853aca2eefcb0422e8ec35c3c2a737)
(pk 7 13 0x128bbf9349febf0c2e073ac0723bfc512ca9c734b3b4b3adda348d24c7b66076b37c9f47aed97c73ee0ec3777ac37c1fe4bacd4964f7f9a8d6f92f762a9b53f9028ecf13a1079749183df01e589a77a3a894c2396a25e1584fa53271db337)))))))))
(br 121
(pk 6 13 0xf4538e4c7e2b5e0f3231e8fe2086d8d51dc4d8aa958e9718e211b82ea68e43c3e1c2162955e63123aa4ab2ce4f31cf6c48682f1ce38fa7)
(br 91
(pk 7 19 0x4b43129d92cd6a2a60a243c3dcb12f11426cb369d81c65c77dce45331153b1b7712f4f9a866dbe17b7d44a72d0c49b4de03de9df29f34da87bb25a38694bf3a340a9d8cb777ca68d3f9b50d3bf11c75e533dc20f6e38f31ed4ec531f78dbd24d46efa8f48c4642a2b6a62bc1410b365873c69fc4d5)
(br 145
(pk 6 13 0x4c148c4cfea24e9a25ab85465ff22b121e35893a023abc864c2cd7d2465e5b88bd5cfe0589ac1c9c5017fc12d7695891f)
(br 89
(br 97
(pk 6 18 0xd45c6b66291197a36a8bd4dbb6786a47125e16cccf420735296ec749af091c05a948331bc24721a7735191354bc2bd3b32cc0cdc325e1508f827842a7)
(br 171
(pk 4 8 0x3482bf972c5d999e8d27)
(br 162
(pk 6 14 0x5fd1a8e13f2cb62c48fe05721685afbcbae157f432f02a62ef2ce0429f92cbc08c88c097a99bd5b27)
(pk 7 14 0x234747f0f4624e3a19a8927b30a6d43c6e67bee1b8fcb38b8959a3877ae7949de08ea90b964e9deafc70a88d9eb902854cfca5e5332ae6e385567123494cb38917466f2cc286a1e9d956704372cc6167b4cb0d28cb437b3031a245796240b2c08977171672c4a937939b))))
(br 81
(br 141
(pk 6 14 0x16a1df2985eda063a14c1c650c0daef96893a4a7c7523f0e96ba40a360f2c53076d14f8f7dbb3523d751)
(br 120
(pk 7 15 0xa2d7e5a5e35be0bef91de4b8d6bc9ad71d0d58eada35e6244f793585aa4bbd7585c417dfbcaeb216b905271ed2cd7792b0d75d445d790afe842f3dc1538d221198bbe4d25616195c5cd24615fc6b8b051e66bbe9cf95e4b79ac1e1e23e172d12ae3ce596918bf15d684472d2f571f4a8cc30b069cfa942bcacd23b3b)
(pk 7 16 0x1c74239acebe39ae5b11b9e70cf30ac4c4b921799bed8a50f7614cb378975cc64b5209ae3fb1af85abed623b14b27bc959b84e86473afb89d0c0d8df25afb1e90fed625aa8a1179aa89bc5a13bfbcebeed4c238dd39f989b48eaee38ba8dcc5f4f854b34569ca57369)))
(br 79
(br 97
(pk 7 19 0x21b0af5fe1455e94ef6a1de4e530b877839385fb8f91348ef2865c9ecc6bf4eca6aa1347859e5e9380233bc91c8c289e92d0574de72927ca4f6d7f0c137cbcb677666bf2936b3c7c9daf8a6cf091bb29496ab6f90b67bb0d7e8e184af4bd16db4d2d5b8eb4e14b4a4530907464eb0a6dca67a1)
(pk 7 14 0x276533c3e29171d598b6c3e72587c1e499f1a29aaaac4f664d33c3699e5ab603e4d4e24fe3a06ce34b31d55ab7e7424b0e2d3ceb9e50ba307ccf2d8fd5b860186e6bcd23a1896de6f468297a9542ce69c3ef38f3f1c559237a1b9a6e276e3816da2da183f481c6f43439567))
(br 162
(br 180
(pk 7 14 0x9db8eca37511a8b6e3a761c9a99e1f7cfbe551960df94fa15fc0555ca72c48ca18fef87f29673ae3f071bf2856d0269cda67b50fc556c2a081d813f90d05194efca6d052cc0d942a546f7cda1ca40e14a53bcb40935df1)
(br 97
(pk 7 22 0x17a8c0cee0e142e456aa464839ac2ed94ef8c2c14b0762575b115521a1594b4fe0719cd69e31c65fe36bd390a7ee53faba1538ce3e0f8bf0ac58ff023e37af27f2e6b860ce964fbe5e6aca5a7f0aef66368cb3c5aaa5333d48ff0aae9d33a4ab35994edb6277cae71c65591a722644cb4287ad812db4eef8cc2a712e8763863d6c5e181ddc3e1fe599cada94d)
(br 93
(pk 6 11 0xdae9aefb81cb238e3b6df02ea581c29791cde242b6097b58de9624ac0ba6b0715895c92c8cb912477fb3)
(br 160
(br 84
(pk 4 10 0x10d5b270365c443acbeb0e6a2e9)
(pk 7 15 0xde9ae38eb29adf36836cb4359a6b289da89fa41ac931d175c76d0223b3fee434b2de5e4e679bccab32ce3deebcba40bd73ead9dae3f8c97ab61f7ca8d33c0eb87ead8dccf36df0fbaef7af94fbdf1fd686dbfb73e471109cfeae5f66bc99feb19ead82ee368068cdae39bc6b5b2cd3867b6812f093f56ddc1d6b638e625c6bee6aca3aad93d1))
(br 110
(pk 7 17 0x23d9a7040fccf971a3ab909cbe5a6a189cd6639214294e0caa894b4e678ec6832e8f8e3036d8175e9a5b289b34e6785ca7ae3a5e5b04c68e9b9582a95aca4acf5b6caa24c89a693cd538e97d6c960ae350d3b026b66ca00f77c32599fb392c78711cd4646733c956cde0df1d0db6472f1791a599c7e2f1fd76d)
(pk 7 16 0x278b95d1b4ec7f1a052fcaa5e2e869a7414b012d0193c39791d1a86073de8ca1ab66382aa97f1ca296468dbcaef37890bbfcb405790a4b7ff1cdeca0a35b554d05e991d2c23a1829639033789652d90d2d795859c5b318231aba6f0f968e895c83526ca96a2253a348c2382ca862429bde77f))))))
(br 171
(br 97
(br 120
(pk 7 18 0xfe3fbb8c918905f2e6a4c66248fa55d3f8f66a19574b838277d8897aba275f95de409f49fcd4565515e1603f25e17093aba5b3e0a1c8f07bfcb57af588fe67c647f230f1bed8ff1ba7cb70b29fddce93397b5955f918cd54d67757455199af08f7c893f8acbe766552358a41cee3c4cfe638518eca644c3)
(pk 5 10 0x1fe2ee13094aa8d7f84a6760ec703835e938469daf89f57095776cf))
(pk 6 12 0x1adb45cdb49cdc259eb306d6bc2dd88ecf30b2bd32e44d99d308fc17448fe24253d9be93b2faf6ec487ba1af24647158d249fd8bb3278d))
(br 97
(pk 7 15 0x17d54fe5e0c88f0df3f8dedb2e4e1de5535368acbee69de13bee6d53b2f1bc0ca6a46bf0b7d561c4d2d04df468ad95aeb3a6aaca5a25a97ebf27b303277bd231b35a19b88df727a99a47dd1b293cd4ff546aaa1a87aac54eef94c6bbb00c6a2b396ce4eddef9a4952781aaffd7e1c29b2b6968552cf)
(br 174
(br 102
(pk 5 8 0x2cfce59c49b44e09664729126f09309ba8c3)
(br 92
(pk 4 14 0x4b7cc6a9a36ec4948fcb594d2a2cf)
(pk 7 16 0x36f34d62dace678377defb2f9c2ba521f7d55447ecf272d8d06e1eb37f8ba336be89d94da0e6de87cbbe5f338cb3c5c90e8fc6f01348de465ea2cf1505d5df36667bee02f764d13b29b45ccf245712cf15265e46e71ecc5157ae891b92d8cb5f259a554a989d2c5df286243733c4a99bc67890af4859a365964e1de2f54371271db776b9aef)))
(br 180
(br 93
(pk 5 7 0x5f0d43dac8d0f97c72f93bc4857ef5502cf)
(br 166
(pk 6 12 0xe96691bc0c744eb3815b48e5a9de96be6e28cb1965be40fde354aab90d1a6f525de9de259e4b3fbe57d5c5aca047e7f34f1eccbe866b4b348ef)
(pk 7 15 0x261da9bc1d9fc350ef076d031d079bf8e09da9bc753b35893f83aad8fe3d986b946b12a32a50c540e5bc65846fb6244bb62c2ae3b56577be35aea2cf3ce3a2d944de3f97d160ecdc53155a871ad738e3c4a8b3fee0a66f3facdc71d6ab46a1ae1b356c2a35aab3c1)))
(br 85
(pk 7 16 0xad5ffc66271d59a883cf6b3030f9436b55cc2d71c46f9bd3e4bc9bfd965d9934dc4765031abf4f8e3c2ab269ab677f8782337be3fd55e8e6365b3c3713b8f6652268e3598cf1e599499e174b387787142f65513deecf862725a1b3c9)
(br 93
(pk 6 11 0x235f035e4d64d1d3527178ce574bc780e2b0ba96ee01334b8d1ad2c6b4b2bffe38474b370a695103a897cd4dc073527b582ed5c2cf)
(br 101
(pk 5 9 0x1b4a6d6159b447535f370fc86063f131aa24767805a851b89b3)
(pk 7 14 0x505691fe1299733d312536a5076a3cf8454b3701d5c4df2984a18fca65f4f94d3c338ca1f4a93fc718669df9d0cca472f57170b3db414d6795397829b2ffd984f74d981ace079ed94cbff661f8e6796c13c14b1ba7ad8222f94759d36aaa35298fc4eff1c5cbc8c5f969de0e1e6a097df7cd33b04eb465a327f1fede255eaa889ddf2d555152cf8d))))))))))))))))
(br 77
(br 151
(br 180
(pk 5 8 0x7d8e4d61e473c707b1370f5a882846e7fcb3a35a183)
(br 159
(pk 6 12 0x663c0cdf27b058666bd20c683d3e1c0f35fb5e81c63935e83e709a5ff808e48dac19899ac7bfc26ff8d69)
(pk 7 15 0x1718e93eea1c9d447b2f059d46fb23af9c9c8d072fc59ee760e58b17f5655bb427cec58e2ba4a344f0ff64dfe1f7bd76aee237a894abbfc2fd8b769782c7b63c3298743a5253f38bdec7e752b1ef16b30922bd16cbe46d69d9f21e9dcf8470ec565e077f2db14421e6a27ceb845b35b523c557a4b998e1e426b571ee62d3d917abc7b9aabb0a8939d37)))
(br 145
(br 171
(br 87
(pk 5 9 0x69024d541c6dd82ed348049f50a6c7c80e16ae2abaedff)
(pk 7 19 0x665f15da248c332223a011bbbae64ec57c57689236e7066d176ceb6ec5f918aed12f63a98d0c100b4ef237d4bd5ffd0c62ee1d7314361b157395098949c6675da18eb99ed566dbb2419e16c58731e9a5b63123af410ccbabffa39f191769dc04cdb63a82332fa1b6f1d252aed365f3b03715dc1dee43ea7543588e8a3ed5fa80aba1bd227cbf5eedff896b))
(pk 6 12 0xbe46ff7988c90a4b0606f6732e42bf6fc9d8ea2744aba55c1e475cfa839e5440ec9ac5e261e171))
(br 85
(br 91
(pk 7 17 0x90f8d7dcb05d32e87365d73edba92d64bd45cd4f9091a0fa2f6470371d4cea429f5d639a85898d3cf1c8e895f2ff50335c2c968e7dc74081d5dd85289a80d452c971a71c3f340ba3d71d7c1c8e281c9e1)
(br 109
(pk 5 9 0x2ca63f5cc6ab9828d4761a76e3ace2e6e3a8f70d4c5d7183a1)
(br 159
(br 89
(pk 5 11 0x73d75a589e38fee16fe7c680a5f487ee6acc51cfc296156903258ef27)
(pk 7 15 0x7713574df9a4a65519a797dd24f2982cd857bf2c5614d3fe06308a95659dc0fbe2b02e7936ef03231f839c740c5ca1a6cd95843bd2ccb7c37e0d987728a646a32d7305f9cbe3f02a269298a60b2c885fee90fbf671a07e5195f28dc21df7c2726c2590bff666ce38cca3c33f2fdc46b373d7cb9ff6939eca328f4add601cabcf49945dd87))
(br 89
(pk 7 15 0x778fdd2071993d2a46dbd2cae73f678638c71ce3f11ef2db0197eff04b1431b4f037b1b6aa248cc69e06558ddb64e7686cc1fe533c653f42ebbb0fdcd32b57dc3765460fc48166d0ca53d4c5e066a0426463f15a573)
(br 162
(br 161
(pk 6 13 0x11fab281d5816866380b373eec06f60f9d8f647272e556c88eead0c4a3fe3b17e1ef66380919aa5495b8cefafc4f135995df)
(br 180
(pk 6 15 0xce25058f4310c1951366e78f6863ee5b3c4d943ef8528b9eca7eab2180ced9556c70b30b7daaa94c144a8663fdc0f1)
(br 97
(pk 5 10 0x31ce4462ec353912f24f1cde98f56196f50d9eb31b9de71c667899d8148f97efbe5303)
(br 160
(pk 5 8 0xe98eca066a4b024712b2fdc866a05bef3e4f81827ee0686cf95)
(br 110
(pk 6 15 0x8ec8e12f655d9b28128d96f63f02ea4712823e90af6abb365bd1662579bdc32a9548ecf2f6539efbe197e15416493d0d56cac7)
(pk 7 13 0x8ba4e5bc4a1ac3037f97edb092396743fb095bf274b8d0909e5768cf8d89cca0b23fae180b63809192995fe0785476251a0b5fb7b01008557fb552e417643dc301656d8f12ea4613894168edb659c98bc69a598b041ccf6db63fdcec025e9cd3ebdab))))))
(br 141
(br 161
(pk 7 12 0x216aad9cbc66042a129eca6ff1e354f8ad35e15aa1c8dc2b06abab37c53efbb01e74df216f9b93e143c6a9f0a07f274ea9cf62697503bb2f97a7d554ca86fce4d491238add93)
(br 73
(pk 7 15 0x2e4bc1ff3e18a67757425862784d46aa202be243c74e68fc9e06a6135e6c3f59031c9a9b87e8ff785336372f355de15816ee763ed854d0c86066cc29f4f2f50c3cdea8be3d3e5e2f9e40cbee9cab0a9)
(br 180
(pk 6 12 0x98fc0f9e197ec7479a82c6513151bc30e9a9243651a5944c247fdc74d410dc53fb85594d43ef83d7d2dd40b2e21fb12bca9cd1e437349ff)
(br 95
(pk 5 8 0x4fc20624573e101c34b13e70dc4ae4fb47)
(br 90
(pk 6 12 0xa6461519bec487b97453360dd5d3ea61b0a33c3f70d57d640c8d7bcd39ecabd0323c44a78a6067dcf6fb3327c3)
(pk 7 14 0x125ea1ab9f729b0978ac3d0bbedb13d8ba9f7351b2453f0cc27b3cf563ff0b29b591bdf14ca770a894b1baef10c0cbd948e592521b2a5e1626cb225d2ff0a6a62370adbbd056384cadbc4c3be086198e452a7f09640d4f9a033dee39cd8969fbc5ebe6ac45ebad5c50bd7dd30b2a3a5d6f9a429a92a4231296db57bf3b))))))
(pk 7 13 0x31fa4312751d8bb3e3aa891cf82c061449aafbd9e7070e81c8f3e967b23bcd586c3c8e93ba81de83d900f2cb97b1121f3b18eb9b0b6fcc26385285e90ef0d7091d2c4c8eac0c1c8b50be796b8582efc8c15df0a1c8b5e90314de6b9a763f79a0ef748c2273efbd3b4b4d88c2d5ee18b36ec4d56fb94da8c2c45615d6f8194fa43e5)))))))
(br 91
(br 90
(pk 6 11 0x3759db0bc75657c7b8e06a62f57b8e62336abf84370182b879ebe03ae38f7caed0d3e07843ca81ed2370330b5703e344d905dbe05853fbb)
(pk 7 17 0x13b3fdf74f9cda204e6854f8151fbd3bc217f3d4c7fa7c915e05f76a1b4d5ca6f6483bb4c2c1c39ec85c94f9a2fc1f8eea35a59a86ce9fde9d80f8bce2e10a6ebb4dc73d8fbe3dbcc0ac862846e6929cb71c86ac8f4f89a88e3bd9f40d47b5d49de1e9))
(br 89
(br 159
(pk 5 10 0x55076b32cd72dda34d32c063f0cfa565385)
(br 180
(pk 7 14 0x166679a4a659869e7d50a631e2b87b3994b1b34699e653f34ff833e7ba94c540fdea67b9e3f4225522c45eb5cdfe617ad0c7eeaca477f9b2ab2a762669356783a58bc4c6d6cc7eaa843bc1)
(br 156
(pk 7 17 0x470ac5232e47f840d3c48e06ce6af948591acd9a349c3f1323678c40c7f95648df7532542990b591fab997818ce62e1ae5c82ae657d42e63dfe462e260ec7e5cbae13a8ac698853d999e53e9)
(br 155
(pk 4 7 0x12260b283c4d784f117)
(br 160
(pk 5 11 0x54a4bcfb611f9a407a4462a06865e6cb31f9180bad974a1)
(br 120
(br 171
(pk 7 14 0x44466b242ece98fd21834ced8674c7eacf5270ec27593aa91f0e731975d59cc04c6ab8572275565127b3739b4cf6ce6d6138cd3e6b26ed1214f7792b012bf525cee9c31a057ac3c12f119785673aa67368bbab0d4c66e4463aed5473e500c6a1a4e0ef71c890d12943c5283a75e16385cf490d052f4ebeb88fa695e51753b591f57205f929783dd38418d3f)
(pk 6 11 0x598f8b11a9d6f614238fd261dc9d2d3c3d8f13fb03363d87e89577fe32eb39b12775862340bdb58fb77174693aacc7234b3f))
(pk 5 9 0x13c8c472a962f27f975f7134ec73c527a7cd8ce66a048e2ffb48ff658696ae73f)))))))
(br 109
(pk 7 15 0xbac73dade4d65d7f78d61e569d8aedcf1eeddeb39855c7b816b76f1c5c5739779b90b7dedb319fedb10b2cd2ef42215cc0cdbefae467de09487a9869ae6530ef0309aee388e6450c0d09c70f8df767e612986bc296f302fceed073fc29445d1439842ad6ed0ef014b37bb69)
(br 159
(br 81
(pk 5 9 0xbfcd0ac69cebcace62f854758fcd79d6ce69d73)
(br 73
(pk 6 13 0x612587df0261695195130376feaf3cfc36424457915acaa8fcff356119f48d5793a5cdcd7d03b5d55aec2c1c3c5e572fb359a89f4dfb3)
(br 177
(pk 5 11 0x19cc5373def7073ecd20eaa38c27bb5f65b3c23f)
(br 161
(pk 7 12 0xf34a99759cc8c4e059185376cfbe2540b280ae4569ecc61aa2ff98e4408b9555e439c5616cdcf4e277de93399aaf852f34b275acf2a71e794cf3579d7df4ca59a56eb329ab57ef3144bcbd3bb69)
(pk 7 13 0x6e1e1ce4616f92d55e67d69673298fd7332a5bcd7312cac7183b7d1d258cc8d722c82ff234b6569b314cd2154a55dbe0ab4a8b3d663a675ae79a19ff6c5aacd2b988d952c0b666781b094c7e779be7e7)))))
(br 81
(br 155
(pk 5 10 0x27195bf2fd57d465a61cd5dfe4d7cbe56473aacd7d7591c8647ae5c9d5cd2395e537)
(br 100
(pk 5 9 0x257a938b8ac7e15e20762b673276a235f4b0aeacf)
(br 80
(pk 6 19 0x7c11cbe4486a3ad85fcb1ea5263656a42ceb5d75972626259a42c3b222badcf3a99e42d5d737c7e571f9724b2220ecdcaea2beea96cf53)
(br 160
(pk 5 10 0xbc46843583b67b2979f964cf624f7c3573f297afba95a586ab206fb9b87)
(pk 7 18 0xbc8ece64dfebd35a193893511b164353b59673271f06c3e0b1d35e4a61aca7608ed4663e593516c54ec9dc3f3f52e43738b68e05b34ebb399ae5277d52cac1ae57c8b91846147cc717b5be53adef13a8f6ce684eaf92f32bdbcf6667ac8fc62865865f393d999ec4f61ef81bf3f5294ecc63acaae33cf9c2cf90eaee7df15f9ebe967fbb)))))
(br 87
(pk 7 15 0x1223494c8a731c8e2e0e172486447eae69c8e2ece60e3e08e092370bf23cd1a49d263a34dc1e581f23f9a347ba309d9d6ce6091b4ba9e71f8ce241f1f87363438091b5f9c0ef7ba39cf2a80e4a07e712a7e6eacf)
(br 162
(br 180
(pk 7 14 0x2a8ee53aa341ee94a9e73a0826083b14f623411a652aa39c6cdcf059d59dd2a6983bc47dd5abb02d0fccf37533cf75c1c9ac0397ee3ac5f48f00f9b1753598fde351cd9930b7c24678959c31298e061391c16b3f)
(br 95
(pk 6 13 0x5980ffd89d998e099e073a882530cf05cfbf0cbd2c1c818fa471fb38d0519a59194d7c0fce11c117bdb6c04bcac15235997a99b6477c4f256b)
(br 160
(pk 5 8 0x255d40c8cfb91df0875d668cb33595aa4b239d0750cead4d6f3e528a3e9)
(br 110
(br 200
(pk 6 10 0xabd22f1ffe76b1f3699c8e9fe6b1226bca679abf62cfb9307cd6fbbfc50e62dcf19e4899e433c951ed8797f994cf1f0ef945fee0b85e9233903f94cf46877b)
(br 102
(pk 5 8 0x62dd4751fb666b33cca63848dc71e267bd815c46e67f9dcf)
(br 195
(pk 7 15 0xc40b35a19f43f5e733ca5cf0d794cf0e12de7c496b9197ee2e57d21597262098beec73c808566799751a3f6b922e433ccba390ff48e379d1b8995f5cf02621fbe68c5c9189116362ef3a5496b946e219438f4aaccacc7cdcf37)
(pk 7 13 0x244a47439d8ac5b07232f75118e95624a7a42d87f392de70ac39357fd9e2dd4d5fb1679d8b4efa4d63c35fd8973ccac733c6799c33df727f9c9518cf3a8d99fe707c1c3f166e09f16f383cedf79ac0eea23b593d993db))))
(br 200
(pk 6 11 0x49585d2a1298e8b052f4303f582bbcf8f3de89e18396c4c863a031df3b5897eb7f8ffc49cd52c941618bc3cd51a962eff23397b)
(br 101
(pk 4 5 0x4b46938ab31d97cf8b)
(br 65
(pk 6 17 0x8cb9630346baa7603dfe26ca3bdc13189c4fbd2963a4bc69a371f31f44af35d2908d1b89952d1a06b967309f32397a56a98bcd9cc5)
(pk 7 15 0x1d463b29e60ed1a5c8ac916cbdd7163f4628d35aa045d5c025d5cca463fcc8e2b4a995791aa2052c5d5c12e29687e62b01952f4eb7b18897d9a93818087c8e5e0743ff4eb7b750ff1a98e4a4727c5ec3f44ed84340c9dedd5ac5))))))))
(br 177
(br 95
(pk 6 11 0x1bd984f13e6aba19ababdf3bfd9e7d2f0fa24ee09191d7c6e1b1b87ab9d7c5f6d9b4ec6e1e8d9f1a59a7)
(br 155
(pk 5 10 0xabda6aa3dbf13c44824356ff1c247e931aace6b337)
(br 195
(pk 7 17 0x145d95df2997955a81847843711db69d9c88d6d3c4ddf185940cdb483d0c8fbb08edabf0762b7ce384506f8854fb8182623c3e4578e117a44b3c07978ae9038df22ba71432385d0791e51188dff889434fb15bfcbc1a11f289767030c42e17d8f12252f1ee46ffdb1f1bb3)
(br 120
(pk 7 18 0x18381e2b7eca37c88f2312d323db1588c0f49fe1e5e28f915b6ee19c30ee863c8eae213273e1a23e90783c07e5eb2f9ce2818392fdddf4770805e9575a83dc1cbf55bef503f38771d140557a53c29f5239783e050f6b871371b)
(br 141
(pk 7 14 0x1fee3a6a369d8c48ee78af087e8add8170d70bcd456f9c23ec565ef9c3881b2f47863423c2868487eec1220ebdb62b1bbef12783aa3fc2afb8ac065e86910cc9e1cfde526c6b54264f9d80a1b2cfe107a7df75303ca6ffe781ef81ddb4856467dc0ec6c52f43efb1b1affed987777cfb8ea9842c1f0bce628d73fef30a908f0b773b69e9)
(pk 5 12 0x1d5b4c23ca5291b056fbe21d9cdb4c8d5cbe5e3a6a5cd529e1))))))
(br 180
(br 95
(pk 6 10 0x1212a047f3d959e653728a340ff86793b2d7be348360d9a899cdcfca7fb2a88a93c3)
(br 90
(pk 6 12 0x3cef7c281e22fb0b3c2f3c3bc1e86b98569019d9e39e91a58f3c78ea7c2fc83d7307309a59e1de0853696115)
(br 100
(pk 5 10 0x4fa76c47f8ce7c6c512ca4aaeb328188bf94ffde9d997ee04bad9cde6aeb1516acf)
(pk 7 14 0x35572394c243bc4c8b06afbf4e2155dbaca53b57be1f71eafcf613edfe1f43023d72c7de5b281e91e957539ef9128555f0df135167825a8e83d967c07df0ad5ed2aae9d818be79d0c4a34111a335cc79dc87feb35ec070f23bfc19f653fd5c3c661114afc94abc5dea311f3b1fb3))))
(br 155
(br 156
(pk 7 18 0x14ef29da1f5550247ab0b53fc3d3b5e958bac4b5095d6ae76229d95a19e7a5bf1ab7f5711f8beaa47c5f40f7f7e97f8d4fbbfef9e5bfc79a355fce6244f69d89fc5cf3d89deae7c53b73cad759d6bf48dfe25f57cc1b7349895bf22c8d1591c9cbdec5b06c99d84c15a899fb3)
(pk 6 10 0x121731ab978ac5e15b9d220f38ab8b7a193924317124317bbdc9cf80b893a3bf346bd82613fd89ab9b2456ea5f3b))
(br 156
(br 80
(pk 7 17 0x4b231c988d7e53b2160f35aa352b571db333c0b918de16de207ab9a64444f988eb79c8eb79fefc6eb07375baabaaae408b3def1d7898ef256098fa58e8acd5ff662191c8feeff1b6db0b3c36db0de1e7df0beb3f37ced877885ab87659af958a127e23b1f91e553)
(br 95
(pk 5 11 0x23b2978956663f9c9cb35f4b246167892712b16b8c3f1a1eccf244a265e63c3)
(br 90
(pk 7 13 0x312312d2e76a3a1de624e291e136c1d5e15a1a7c2fddb6366d91ddf0b3cca248c064ef612073b4f829d1a96ecc650e3efc49c24d6cc7c2e1d626b66249c3d7ef44bcbcba5f17865f97c6a63a7feef91d53)
(br 110
(pk 7 15 0x9d9d4a7299e33f6c277852a4c494c67ed83f4a6c259f35cba5bf69e161722dfe678e5f773d192cdb431746994739e433bcc3e38d0c97cf4612b8a35e6792373d2f9af62163c3de21de8667b97427f71958b598f0ef7721baf3c38d48c3bc53297d7)
(pk 6 13 0xa247416f1ca0a3aca5f758748c4a165c82be88c2ca98939dc74d4b9f226b92d5cbc0dd5f214ac5eae95230f133b)))))
(br 141
(br 96
(pk 5 10 0x7e8d2ae95136328fd5455453c1c07612bed83df6861f068a8d9dc4df)
(br 80
(pk 7 16 0x9eff55328128540d4fedb755fe0b7d44d8e42b9f13cc3873ba85642e1e1690caae040d854d7cd851758136d297f78ca977ce7e151524fbfd45952c8669234fa8b2a5a9853f)
(br 95
(pk 6 11 0x3844d9cc02ffe6a8a5aff9c49e714fdfb3491f9a5a98c28c77138696a2267c2af3c0d2d4473e1e134af9b8d)
(br 84
(pk 5 11 0x67cf4fd5031d0929df39e363331356975515fc22faa819b0a243ca69f2ff595)
(br 72
(pk 5 8 0xfca3a3da5af55c0cd86c1c75f68d4b29e1)
(br 78
(pk 5 9 0x468502c48d73e19bc231368dbe654b61350e9b7c6985b7a5fc87cdd5)
(br 90
(pk 7 20 0x718185fcf3b8548e25b6695ff91d4fa9aac280709aafaf46abe478894f0c2017f647611fa61021569535f371a39aae777dd95cf12661e02bff23a11a9cfc311a587cf981a5cec2d9cc523c2ab0e1cf0e4f0bccc9e8cbe4f0acae10f1f)
(pk 6 13 0x1f52adb516a1515997ee0abee460a872f488735d55df36730e3e55d5efbf3b165519f13f0d89b1abfc3d5cea1c56e7df))))))))
(br 96
(pk 6 12 0x2abe4798c56278d29f1edb2419af8f1fbabb8331e4e1c0ad3edfd583e16d892accc9866db057849af1d)
(br 101
(pk 4 5 0x8d1208255412ff9)
(br 186
(br 169
(pk 5 10 0x3c0e63becf62b285f923b8f64919e71711b3d768ba478b13)
(pk 7 15 0x185d203cbf27fd9ec9171a88eeafa5e1d8b093f0962fce076f93e48e2bd62e4602ea891fc8b94bd6f6c58bcd45614a415fe2fd2e99d229273b8f23130785020f7b8deccc5c4f98057ed9cdce3c299979dcd42526a8d25eea466fd1d64c49759863ac8ebbc838b561abed948efaaeca2ca473b91bc89ab052374d54eabcf9f9f1))
(br 195
(pk 7 14 0x622cd3482ae073aba1c60efa478a18a350ccbd7f9282949d6a27277c43534e3718162a8555bba1871e19a8894c49c8c2ff838f711efdeb3fcd49c7fe22bb97e31ca65d19d0db793833ca46238cef29d6484601a2ca47bc9b9f12193e7093f)
(pk 7 16 0x8daff1c225e70ad38fc354f62c1cee1df08d25fb63c8cdf999eb3fd7a3c8cbf1204b5789f7ce3f003e1c4bcb8db6c99192a773a411e0523c4cc483c936fdeb034ee35170fdb05ead95e6478bf38fd2379))))))))))))))))))))
(br 159
(br 91
(pk 7 16 0x1b42f79f34be957c9aa894453fa683839c2a5351026b64dbe701c5234c2aae7b935f729df07ebef0553f84a67faa02b55797dc39ca77cfbd2a239a7f530d30a94efd98d0dddf3ea894e59b7b40a5ad2e93d)
(br 81
(pk 7 14 0xf39a94dbb079616705baf76d23f896f6f3af9a54fa407140a89ca43bf777dcf29cb37829184e648c7aa62135dd8a63dfce0efae299a7a41f16b995d7dbb033f04f9aceb6a50542def6360e4d526ec5cb2e93aeb836ddf3c7f79a96bf2e53b690b7a7cd8f77f9dcfaa6a32c7ecf)
(br 87
(br 141
(pk 5 11 0x11a2fc5b1d0734c2a531e81d547ae79ab48d446140a34de3dfb)
(br 89
(pk 5 10 0x39dc2796c95e94eaefa6088da412b5ce3aaefa60ae45a696163914b2b)
(br 174
(pk 6 14 0x17c4a8fd5538e52c7bff41feec71a8a689cdd9f75d441144de8d7f659bb27cd79c4e0dcdfcd6eca634a6bfa3f773597c9dfd7ca9)
(pk 7 16 0x3d30ea25a27799d098c5856167b16d3a157fe918d63f7f635f2be2d2b9b38ae5df012927557f41c4c79bc075e4d63f2d4e962d1437df078b4eab9a40a349fcc0ffd770b65323294b1694a88b3a88eaba8d7f6585a054451fa35fd7725b54d1f66f56cd2febce8d169929e69f65cababe277d9dc4d6870e851fbce8d196bff))))
(br 177
(br 120
(br 82
(pk 6 11 0x17fc842d0243fef93b97cfc671a13bb92d94a6fb424689d7fa43f33fefa15dfcb65853d)
(pk 7 15 0x16cd22d4b012e49e3fc68efa7b4cdd9fa70725b1abe57c960e9f2696dfefa6fc5e4cd2dbfd7e74271d0233fb6fc6fa70816c12d1fa71415d4e2e11979c7e32a77f26bb835f91fd755435211d052fa416d949ab9be5a91bf85ae09cb4a71aaedf2f6527ba47f6a33522b9fc5c9fd347bcb3d))
(pk 7 13 0x4b7d79de990d2591813edf1f856f3a77b68fa5ed274af9a93c966c553a048ebb086b6af939ef779feea60c939f86d1facef381535f2583b7faf81055afd8da77639e5e3dd3b29d53d0d385e757472373))
(br 155
(pk 5 10 0xe6f3c3916d5159de60fde71eb08fbe49ea2050f3facef3b5b3)
(br 85
(br 102
(pk 7 15 0x73c5e04d23f79d9d784da25f99fc2f961d84c59fcf4c2adace1d5e55b1a67f2d7481d72703662716ce69cd53f53acf9437780ecd2a9c6e52f3b9fcd357ead8cfd9c3df70ef0e59877bef34a6df0e441c0c8ba049643562df3c3d52a7ebce2b8b6031b4f7df2690367bb)
(br 82
(pk 6 14 0x194fbb29bdf05eab327717af44c9d3c7206ca84397c93ffecc1e978738f7f49aadacea966d212a9ab3963380cee2d038d735942ab38425fbbd2d2aad854cf3d2585d53)
(br 162
(pk 7 13 0x5abc8d94269ee917f2c151e9a6c68ce572ef020766ca17cb2756cf5fd532cc9d94da0efeeecceb2ce156638ceec9e56cc74d0e193694d5b7711a460f675c770714e341d320ba4f74d9b2a9960dab176bd0f8d2396fbe7df)
(br 47
(pk 6 11 0xab94badbbcb31f94c9b44da7caa9b49abe95524b2efc3e7376ca02e7df25af9deccb3aa1c97fd)
(br 72
(pk 5 13 0x1f24d0360e4e5e0be41eceb95292333b31cd59ccf1948c781b3aa0a9674b2f53)
(pk 7 14 0x1879e6d28879792aaaa46de537cd32a8ffe687f3c69870daba5afb8553b17cbd354ce797d5518d17918d36ec3cf658a47ae794c5269854fb93d3837e78161551259bbea94c6e9c9627d51b818759f297d555d5b3f8f6c25303df4f2f97c6ba40e5edd81cd3f914d793fab646331a6774d0be7c1cebca162d2374d7ffb3))))))
(br 121
(pk 7 14 0x291a29acf5c9d0884421e390526dd87234fe33035e7c215ea42f02843d160cc3f74d7298ec7b9b1782a59fdec0229fd35dc56d6af21e692309fccd27f1f978f45ff07bbb89916273b8b38bf05d62c7c7202ae9a84ae051a2627a583e9ab427f321a3d46fd8b639ff2b)
(br 89
(pk 6 17 0x1a8cfd31bdcb418de98ac5b6afe5c9185ee78f4a91bee14078ce56de5a5f85665629eeea85f85bb0535b30ef6908cb5a45a7f35b34d1f7ca0b666929857a658fd5b)
(br 185
(pk 7 18 0xabe463f02c3f7e6158103ce65c9fc6a5ead8e36904344bc7bcbf3838c232096a5c68bc2ab6353cc52397cd0773fcb03e70a32c66f9ad9fc7f1a745e4627ceebc0e11f73fdf73dc5263539625c695918506c7b9b46994c0b97cf16cfb7c1b4b9977c8d441dbbc29614fbeea27d960637a40ba7e3efe7014a4be5f9df51a36d2cf)
(br 73
(pk 7 16 0x17dd3cf51c273c6ce640ad57deae82a1b39526bf73fa79a3b8f77ddcf616e95705df29cb0743fd3bd8e9d385fd673162dc27f036277d38f7085eddc3d8edf2fbd57058611bbe7f2d3bcd0751960ddef3575d2d56704b57792c6159d2cb47eee675ffbe43f5f4b7d2bb3)
(br 193
(pk 6 14 0xbc09529a4b7816da5aaa5ea546587b6fdbb6d0e1671c883b683e9a70d75e629f38382adb2f282bb15b77a5e179c4bc29e187291cbe91c6b3be95d1f8ada8853fcb2ff39db3)
(pk 7 14 0x5f5983e9fecca72cb3a955a8946b636b28da1de1f5395d67ab6f77c3f9f6f6064f61308cc2fc8c2061fa5f0aca56b3bea779ecc6d2709f2df064c727b087b8fb6af7fe7d4f67d2612cc2be82ebce67d503903657f7cd9b9e6ef56d95e6faf399e6d195b46d657d69dd87))))))))))))
(br 162
(br 180
(br 110
(br 112
(pk 6 12 0x1d40d88239b81e91e626d035516d0cb4c90df77f9b4bf2358b77934ce4a815723866a9f8364a6d29b15ea1ba8d667ed)
(br 96
(pk 6 11 0x73581fd6fb1284a88bee124d0ea22ed0778afdb6271944658733784455677074d044d1343e3662921615259bd5c96888fc0e5)
(br 182
(pk 6 10 0x18ac94c0c22cb4d36a86576139bdecd629b2c6cc02c1e58a62473d432ff07f3436394ca08ea888a7fc6e089b40d7)
(br 98
(pk 6 12 0x3b4ff2733b565d32ecced650a893b5959fd43b65bdbaacb2f98dc0e32da088e94d13476cb2820d32714d5d05b766152223701ca8b)
(br 91
(pk 5 11 0x6b6d319623c9a24e91e465ec447b406ed6a6d)
(br 106
(pk 5 15 0x1acf67d98e3f4d1d655e5f78c6ca6d33c1345ff4d996aabee67af29536e209d9d90e15)
(pk 7 15 0xf23fc85bb48894cca1d7623b076364d10b6e737b17fa55ecd604b17ff496cd6037498a5896bf0efefca76b29f56615640c92ed55cb3b72acc9764de2ccb75650af9864d5b549da3ee533cca550f4aebf3197956cb42a54d31be27dd0d88d312feeed62956783eccfb43191462dde254ef619e9534fef37815f79490b7dcd3077e66d02d9a56c87)))))))
(br 95
(pk 7 16 0x391b08ecd7cf17298d2d6659d52d03d553b8dd35719adda87cf2765ae7da188d56c4c90da89d06cc7267ffda69decc19c9e5040c7fb8cd70207952db4b2333d9355da355cb47253fd)
(br 120
(br 96
(pk 5 13 0x1b3b894fe950426776ef7da6989c98d940c7434c85bccc6445d2ed3fb28ecb)
(br 177
(pk 6 12 0xdda5227023a630c8cc098c77d316f03f39d54ed31381bd87b550e52ed2d0b886fc1c4c5ea04527f278d01da35394e2774d)
(br 195
(pk 7 13 0xb5aab6049c0dfd0f5bf036536239392c9c2ed817f4059abfbf77a7d93a36180a8bfa27027f296bfe4302bfa6f43624bf35a3ba2bf79821b277f90d3e0e25155bfb4d12c38cb6ae5716fa40f2a35fd39)
(br 186
(pk 6 11 0xfe5286ead4f58a3fa2a898d69947ac5653bbffabfa757f56d7053b9f627567de504537d8dfffaa9a815e89ae3ab4d)
(pk 7 16 0x1166321facb5a8740dd58bae351d03548d0157ea023afeb15aa246a6d7674a54372166bf1e46b8794885885bb47aaec534cfe6a2b60efb76d735ff07f9a7d6bb1355a07366899a8ad9e4641cfe6a269ceac0e0b3fc1d34ab0faec4ead83c6825e84a9a7fbfbee8d9)))))
(pk 6 14 0x148dcda7da7e8890db88922db511b9cf69f36a599e3d8eb5befae1fefe5abadb602d0d8fde636a6f15dfc2a0754a2e7aa8395fd))))
(br 95
(br 185
(br 120
(br 177
(pk 6 13 0xff0a36137d1d67f12ec6ca65a2b2f042b024e4a7f25a347aed2f0ffaeb8fe4ea44e3377)
(br 186
(pk 5 15 0x745c59122b4bb31ffaa9f64f772997850459052e885d18ff2ac79dfd7293bad)
(br 96
(pk 6 15 0x3a48ef50cee0d93c8cdeada1bfa3d27fb0da1facae3d277adfd76a1990676c3385f3f49c9bd756235f1d2f1e8f964ad93ed82bc59fc087351272686c7)
(pk 7 17 0x322bdeb16c3e2590b2e2d6de4eaabe475c4ea496379381bba887a9e1bc8d45dbd217572927515744e8d137ef22b656c90af304f35e5b7b12dfd3216d56fe93897685b7f7ed5b06f76bfb5db794997b0fd90f653fe938936c08b9b1fc5b2f024e7b299956c3e0deba89395b27cfd2686c7))))
(pk 6 11 0x1bde67d369443dfb36bef25a3b76897b031ba1d7293163722dbd1a1f76a1f3c5745b8d76a1d735fab4d0cd664fbd5df))
(br 81
(pk 6 11 0x13b29acb91793b2958b84e562eb20de9f299ee789be12b22f6b7dd4c051f59ae524ffd)
(br 110
(pk 5 11 0x2b9f0cca15cf33d0cb32f6532464696736b6d66b8754dacfbb287d649)
(br 160
(pk 6 10 0x3299e8ec6b2cc0b1ca49ce91a240c8898c8d0312cb5c9fee21c68f4495dcf551d031ee5e92cc9d45f7d9)
(br 82
(pk 6 12 0x1fd1bcfa24a29e0617328b8764e333297a8ba6533e172155cbc151bc8665ea24314e222ea2b4c6cb3b1388e3e4f6b15c66630a0a8d9)
(pk 7 13 0x468bf3d8205bfd5e472cb91a86469cbfa244324bc28fd7511fdff1fd0de6eabf0a633fd73fc251dde8b85b5766d1a6b4e3593c7a8d9171894363b287c06b8c4a34b4f3172f1f35bd83e6389425326b010a5e2f0d44bf0b9398d45976c170a0b6f51b2ee19aca9))))))
(br 110
(br 160
(br 112
(pk 5 9 0x1f70de257da1ebf316b0db1bbd379ad0fef11ac4ce47036d1191ddeb166d43ed)
(pk 7 19 0x7ddd4b267ba9e4da5e06ad86f1edd4d61db100ba6f444d6c634c560de9ac572019916d0cd7da3a358f63ac5acc9ca2fcda9c126f575da33d5d2e42aca245f45cf6a16216d7e5cd574bee37069bfecd88aaba6c8d7eff45bd60ecaeb83703960589784fda4794d7ef1ac1722bb22c9bc759f2d94909ccb28dccfed2f13818eacd6c4d036d523bbb44a5e11))
(br 185
(br 141
(pk 7 13 0x47624db339ad652c860e2b99c9fb8248e183ac9ad7a9623072e55dfb97e30d17e14d5d20a05facaa0e6bf796050cc9cf0440456f32190fd921a323b77119b4aa4a1d7fb0debd7d81c0e0f8e68ecd7b6157e8ecfa0b0a8cd9df6365a1bd1aed575bced02ec790e06ff4df6ceb8d1d76d93e993fc399ed548cbcb79dcbf25)
(br 96
(pk 6 11 0x35f93bcddb2c2d552412b626398ad838cbb65815c877d7ebd0e6bc19bc87307327267987d1a4bb48cef88b909022da75bce291957256b)
(br 177
(pk 6 18 0x2aa2f677aeb663a5bfc9746c8d16d7255577ab13b92dec5e3d697712731277b76871d6347565e72f76b39a92b626550768b0acbfd61d3e92d7)
(br 25
(pk 4 6 0x3e838eaf0b85deb37884f896712865b)
(pk 7 15 0x55bb65852f186bfead7aedc486965602cb6031902ad85f672b65eb103b3d587c8d1d02c947fbaa34d367302250f84b89b7dd90c87cadea536f29572786258fc8990fa1fac0a9ca55b3d61f7fd5ab81d9c02c283a33517e4ead928ad870a7712dbd2ca55c2da7fb0ee06b22d97e37139c93deb432b0ad7bd90d8873352716c96ad9ad90dbd92d5b26c7)))))
(br 200
(br 195
(pk 7 16 0xb20667ecd5dee377d9d763c8399097bbddaad99231e41eac1acc81b28d9a661b52b54598864228618c3b0e6c45feaa2e42f2fdcfb8fb99ca32a345cbe1af6cc6eff391ac39bd2333c940e07d4a09c0d22396225a2f97eead895dc244a566d603368f83e8c02edf7cab3358609ecccf1f592cdabee1483e5489b55b33eb)
(br 190
(pk 7 16 0x1eb1d0f8ad642d9ac1f35e5290445fa423e55933c38113b81c6b4f945fee33d9fae96222eca2f489cb18644d6bd12b3c67d90dbcc8b83d9d77fe31171956c9ebb1f4e7949dc8f7acf1b4ca5e715f799f94f2598b856b2a4ca32264cac5f70e576ca79770a65845720b97b9ec659cf137ac3411460b8d794ac5b61a267f8cf32244cf3c9addc1137)
(pk 6 11 0x3b48c069cee0e239897e1a0cbff699581c240b86bd36f27772f7fcb75d8627d654ef394ed36b3a40cde3fddce6b8a5475da0e5223bbd9)))
(br 195
(br 112
(pk 5 14 0x1b5f633f712cb1adb78ca3b05d031bd718169615878cfdd0cceed)
(br 178
(pk 6 14 0x5aaddaddeb8c226b0330b238576abb5c0f08af2e919c0da80a305b358180ec52e43d2e8ee1feb3fce53b4e2eed18ced192ebe5)
(br 177
(pk 6 15 0x45dce4eae462791a5e50319e86640c8f1bb291899607b4c36af350208a581b133864c6cc49b58e62ae948560eb6273b4fa34f179cda088a031fa0f76aba594d9)
(br 102
(pk 5 9 0x768b6244a46f4b1da866fb34e036d0718f8d3031bc1f1bc5766ffc411)
(br 182
(pk 6 19 0x616678e5b6d4a08b16328de8d31d399e52088b80667bee5ac8220b018e49797779fe6e657183e058b6ab64b1e33c4a4f36bfd5b0e1397bccda041d64cab608d7)
(br 179
(pk 7 17 0x194672f3699e366fd9b40e9c63adbfda8dc0c963226b941d5b1b81eefdb328ff174952e2dbca554c7299e08b5458c4da058f9b04e2eed6a1f159789d2f15707b3188f81e51917d8226d56ccf7d31036563fac6440c1c86c48c1f281e865bcc50cb91c7590cce9507b30ce06ca08eef390087f5fbfc488b7adad9)
(pk 7 21 0x7d38fb0fa7279a811e062e434615b1138f030869ff6252d1e533c1ca5f4d7218cf0f8f7f8707c4849caf4b26c12b3f613eb21d61ec74582c4eca1533c5ea733c783978ae1e1533ef46bf2e5eae24cf4bfb2cc951ed80f884cb03b1cdc25e6060e2f2731cb0ccf179399e4a97da3a7ec6c3eae060eda27aad5c9dff5b13dfef58daac4a11)))))))
(br 190
(br 182
(pk 6 12 0xde7d8c89c58640fee2505b03d9311bdda267664d6076607127de6bed03ca07190313b135d9874ca5111589c3b133dfe6bca28cf2a97bb41f76b3c2d83e5c5d7)
(br 178
(pk 6 12 0x6d7e1f0191c5bf163a0faf4e79e0f6a53681844481cc9294ce3e867166bae16c9c1a78bce5ccec1b9c3f295387314d61967abe5)
(br 184
(pk 6 12 0x1c3e7652148f822cf5989d917958eaec0e629ccbdf63eb3c1f19e723a6381e56ef3233cd81c64c594cf0a87ed36b18ccf3ab1b311b58ac5)
(br 104
(pk 6 10 0x6ecab3122898264a25940fb44ecc70f5b1a87c0c7961a01d624293b3c8dc4d86d980f299)
(br 111
(pk 6 13 0x124e262b5711fde27750ab1615b5f8be2f3a44cf2913895718dafd2cb92ffbfb44696fb0a9a83c87990a81a44cf0e1a65e27899bc74f3878cfe612c5733b02be7036b)
(pk 7 13 0x1b40c063eed476241c06d65eb166b626700cd788225235d711b8aaba4da1cc97a1c87c1cd68c35de838a3675bcd633992501c9893519571d11c6c8b355e95cbcb9c342571958641fb8b79c1cb75d82ab94a340b1d122731bb3f4c605bb449587f992e52b9b246aba6bf37949784a22094a91d7b562f1ff30e643aec98ae67617938ac6d8ed36bb3))))))
(pk 7 13 0x3a1988de064664561d262f15abf68ed2f2781a365810791e20940b23fda1988bb1c258de9c9da0e3f3b0bd3b068ce5e87d0c1c14d44f9c160f83d58749c4b67431cb1ebb0969cd5a66f2382b46cb25da0e66a379566a37eefc4558e71c89578bb43d9))))))
(br 160
(br 80
(pk 6 15 0x231f615628cfe5de24da09f424fb5c6e523ef3f922db6a2b550f37b6d3f9f423a5bdb163db5fdc0eba888b17efb922db1edf7d70351ed06ff77de9cf4cd6fbce80d491e5)
(br 90
(pk 7 17 0x6533eb8109de069acf7dc42ec6e8606cab37f6b8228c26b6df701d747790b90346b3353181b2aad98acd85996b810346efe01befcf2b98c8c0d9d90a8577f15e57f55b2f5e409d)
(br 85
(br 82
(pk 5 9 0x319b4ad939b635cf010449dcf0a83095eb29d7dc30baf66e7d9)
(pk 7 18 0x1010159c8ef31bbfb5caea206ee5ef62d013b9112fae0386ff9f1d0f3751b8ed7350dffe1764ff6229c129d03621295cc6042ac4150365180bf8923de86d10b02e3b4fa6bee799ec9fb678350242f9ea2fe46fb80b4351ed27ca2f1e52a3a368dc76b966e7d95209865eff33df700f3d449f2ab75d))
(br 84
(pk 4 8 0x2ca343f5e9ad651d1daada6b2af)
(br 87
(pk 5 11 0x6e04f4fcc76b9a8fbdc7a371daea2c58c1b0dd8eba8b1ff11c08eb58af85a7)
(pk 7 15 0x4756c9ded0eb810adbcddaf75d8a895c7bff5e5d585b6c3a6f6a2058de77f2bb4ed477270676c6c0979dd8e28825ac55b2f25d9796f324ef69a76a1b69bce0099aea263b6c9da833c379bfaad939dcc71382d343197ba98e8b7afee7cff1dc6e3a9de58156c9d36bbced60873f5c16a2516384d8d3fb2b5939d))))))
(br 84
(br 86
(pk 4 11 0x3cc74797583f6a7794b5fd2717acd751)
(br 82
(pk 6 14 0x6b9f0ce4d326fd3cc2eb6b4b35957916bd3238b41b2859c644f98facd7553a96bb50d30b2d9532d1)
(pk 7 21 0x7fd92fad885ab8d6377597251572cd235d50c0c85cf891ad9096b2e6b6b4339d651713f2d88352f9f62242cd32e568e98e5049aa68ebced7da13d89e90d1e315af38de4343c7aca74acab63d768965ae3b3b10b769f46f1ff8587cf9ac23fa75dd5fc1ead8cc37e51d0ea222426f52e4744b58d45e3e2f4f037b2daa2ef551a81aaab4b995)))
(br 184
(br 182
(pk 7 15 0x27a1805d55c5bc5d767db6cc597f64091f55d769a2787c0c1c5f86f70f8b6360795da0da5d11e97ab8a2e45f815af67db7e6fd1daef74f235dab4c4e042839e6961556b96bd86ab40ab8bd932558dee964f26bced67d8e44a36862bb323e12ae0603caa25a5eed0f079cbd8d67b2d13b61392ea065e3d074d0e73b)
(br 185
(pk 7 15 0xc69c5c6c2f1703d91f118936ada1d767dbfadbc6c5f97a580c39655b31966a1a77b31597516cfb95fa583efb16c1a97626db36d2c5d2ec4cdd107c641faec965e976ad95b273256e1bd836ddedb2f1f56eaeb85a6e444820ba59ed791d32bcc61275ae63552f4b360acc65e3eadd58fe938f8cedcec2e53b02631d4e36cb48fa9b69c09d4d97d76b)
(br 98
(pk 7 12 0x1cb6cf4cb2ea044a671f22c1f2f2e458b860a2611812f7b0fd1f1d1bf7e07d2cbdedacada1939a9d4bc7cdb593a2bb61a03acbf6ce41f1d352d14c83e654b037b2730944a5d762313df9b)
(br 119
(pk 6 15 0x4c143f698de059f4ed5ded8149474aba378ad971270085c5dab918603d5b236ef070b88169e87f607c523394b7b0e9b)
(br 210
(pk 5 11 0x63b6c2f62ebb3fa149c4978bf7b1f050ffd8bc053b580c4cbc29b)
(br 195
(pk 7 19 0xf35a1bec16d81a5ac81efb2782062b6d89f28713c726a5c23352e4e3e0c7034f2949e17462783e5068d978517a55da2eb40782db4e4f236de2e271f064414e1e4f6de0e0d1b2f0a5a272f2cd174bb0f2fd6f02fcb850762c8c48f83ff66d85d3c6f4b6a2556c4f6bab)
(pk 7 16 0x1913f41eb344f03eaca3637e4c0b430e02fb2f1b2e1a85263686720ce3756ed02c7c0e13992cd19c7c1f362f2cd4f43aec2ab2b51d2330d19d969979f0975a878d98ebb08d3b622634f0f131bab2d1589c513b59b787854bb5fb60f851bdd5940c6b0205d89f35af0a3e1c5e5cbf)))))))
(br 82
(br 85
(pk 7 15 0x17a2c5c10a5a5e98b63a1831c80ba0944bd6818e5ec6383a1a730bd445cef3e27adaa8910e7cc675430e59c54f36ceebd27c0bd8e4860cad8976a7a88bd0b0113d2639d848530b3a96c283bae38cae0efa48b3a69512a0d127aad965)
(br 98
(pk 7 17 0x9f00968525c58b4bd0df6febcc4a79a8b2bb57912aeb1c7e9bd8f6d635a34087e833a8b44bb853167b1681798fff8b58ec8dde6db5bd89a1a7598b650a953902893ebdb168d75e918cf6fe988850761f5e3b8bc7cf7f67d8ba8b0b3b44bfbb604ad33b4799f1e84895ac9a5293eeeb45e22d3b1e46bdb7fbb585f50265a6ff4f92ec855bbf4d)
(br 90
(pk 5 10 0xc44592762229eba43b8ab41791e921a3d3da72dc2c8b17)
(br 154
(pk 5 9 0x7fe163d1dc9bf60f3fe4448b17eca4c1375fb652384eb3b0b3d3ebf8479f1395)
(br 119
(pk 6 14 0x2c9b9cbbdf62d90dc4b32c1f12a75ab68601d85a64f636734fe2952d76ba85b56d0c4f2d43279f4eb4d04d649e5b651ecc44ff4eb2d4dc41)
(br 182
(pk 6 13 0x5b7f571af286245277681f8ec0d944a1c194edbfd30724ffb7f9160a056829fc95ec15da2416d64576ad4d)
(pk 7 13 0x23add2ae9858645f9ee542bb4458d1db16a53a69e05036549e9a31ff83d90bbe96223d4d6521a26ac93d8b21a2fd8d16080608574813538f3859afcb358c10f263153ceafb23bfa23bc45e9a74c7903ad8bc518c0c67b568ea7d2714feca1d84f2d068398a396dca87)))))))
(br 182
(br 185
(pk 6 12 0xd4dbc9e2bb47dcf9e98c0aed1b86e6fa81ae0a0a09d01176da7d0c57c2d3e458393fecfb3744486235c29af0d1ea7c9eb486ff128b9ec2e59ab544bf)
(br 200
(pk 6 13 0xfe95fb7eaa5a063a2a970cc0c65161459a2eb67c2f6fcb7175d825577abfa26fcb5445ec9ac35b51ac1ec87c2f140b257b)
(br 190
(pk 6 10 0x5d9474d6359a8f01abb0eced64d66448476a4e38c0deced2f355a0f8fffe444c617a4fc5edd689ac5)
(br 195
(pk 6 12 0xcad5fddaaa02dfff88e96249c1e4e61a4f07b2338217ec7fbf978fb2fc3410adfd73fc0ad054b07817f7442709f8bb6886e4fb2282a7c161793c08bbf25)
(pk 7 13 0x3e5e641cfebaa34be18ba7617278369f328ec3c28fa37116cb3fd1a369764278f35675430f22c5e7c4f223247272de1fabb2064cf561f9d89ce2e45b7e9f324f0f82fec02bc83964de0ff9c51a993ec0b655da7e738dc162b4c17bf25)))))
(br 185
(br 177
(pk 7 13 0xfa12ab6b346fc6c4a4c74be9b64f0fd52d389749c5e144fd76715b5e3646aa8b1b3853f81ad938defc574bd2c49f476b60ac2d2a0e9f6c07ea7f08c2f53f9e9f4749c092c8cbd164b5c5eaa04f62d55136fc0af24a466d9693d669b38111a0a5a767faeb6cc69f1)
(br 96
(pk 6 13 0xb2a2860a5834eb84d548d55fd91392861713fb36169d474b6bb16cfd7db3180e5a4c3d7f4f665bf10b1ebacfaf0c2c38b817068f385de412b7547a56e89198f1)
(br 195
(br 187
(pk 5 11 0x17a0a7f7f41bab5d19f6146de69762e097964bd682e049dbf2fbd432fd5b)
(pk 7 16 0x8d895731857f4142cbfaf32fcbb7e0817e5dbf5e828b571bff0c656d0cff5d181d9c170448513eefd4a56dda769718c2bfa1c9f377a1efebad154c78a58501aebc45bfc9e365bc5de63386dfe0ead98c2a34b00d13e7dd3050205ea5a20a255b4b7fad2f13a8a5ac872a2ada5a7efc883d7fb))
(br 183
(pk 6 13 0x31155c5d0cc5795b09f6cbd7aa38892d8adbfa0ec58a51042d198a04c75c5cdb17511689e0eb62eb9bb22de5118b2762e2ed6f26ad83a1888822e4b0a0eada1af9f)
(br 98
(pk 7 14 0x17498cfe1fd750b56657a865b3a9181117bf7d80c6e757d9396cdbdf75d55361e8509f6ad0163b201d8bf5026355d9cbc8b25d117f622f7e38bb78bb7faac71766a05bc88791c3478bb1f23bf3cd2ead9f)
(br 119
(pk 6 11 0x188b65a02e264b88f8380557788f92efc020592a58de6df7641b8083d5d6c3e860ffd82ad179f)
(pk 7 13 0x838b9780e1af418814e241ccaf6acb67f445a340d04278cc677eff0e2e7ffd9bf130bbb7fc2ad017d8fbc347226ff2e6c05f64ec764592e141cff3185c4bc0a2605fe632fd9c26d4ad9f7eb8eac5edfaba5edc627fd82c5e31aa92ea55f61c2ad9f)))))))
(br 200
(br 195
(pk 6 14 0x170d9b0c9cca7cd62f53e5c7c4ebd3583d9ff2352cbf7e0bad2f0b97859f3fcbf7e4a2f4d7feca968b1785233903)
(pk 7 12 0xff31a8b6c740cbc1c2f552e1e40cd42ad0781738b97a2e7c7f6ac1c4edf91c5b3e3e09c583b1c638b938986354b17e2ef44fc36d8b6bda35d845a54ddfe5c92a8d0f825ed112953e28798eff0e0a642d2382bacbd903aca2db7fe9a76b))
(br 195
(br 119
(pk 7 14 0x10d14960b5c6ca4b270d40d05bbf157fb070281fb6a55762782d7183b1c9f0aed650f0783f176a7c315fd30a11856da7789283fe2b2e9aafec7c2ef4f9fc54a8de9dab81b43153bc7528ba34e40ec0b2bed2c2f5a8791ba71029e0e3155c155c8dfce402fbc47c03eff79c3b02291e3658c43ad8698a31f6ad)
(br 104
(pk 6 10 0x3ff5f825e148d07431ebfb5c9f2e5935ed012f0a1ebfb5cfe972c9af6b7f562198c17f49)
(br 189
(pk 6 14 0x7c7a7655bfb040c1da5b6c7f47de1a199ce3e066a4593c111a548baa5c19c46f13c8fedfd0a1c637f8ad98e73b0d0476ff597cc6f0adfd72b64f32878faf)
(br 203
(pk 7 15 0x3ebd1b13c0c76d7465e0e1fdb138122c484765949e14bf57e0fb2839a93c78ceaff600f28387f6c081fee7395cfb4e0fb7793c15e9af670393b670f88c4852fdf8d84919cc305218fac879461e41f7e39ff)
(br 98
(pk 6 12 0x645fc4e6b0717318214dde0e6db58325978de468d7f49ce4042f48fe3903553fc0cc60d91dbe67d469386db3b7e5e08ca089fccbfd31f)
(pk 7 19 0xfadbfa55d1bc0598ebd7f9fe7d990f6fc6f139d931d0da86c7d940c131476594763d321af33e8f9ae23327825eed1f6866c8b7fa31b6022eb68bbd7e86ca7f468fa581a31ee169522cbea970ca1e2f0c6646144b3e328fed856d3d961b1c0c9f11812f0a9ff605db6b7f85e3c9e2f145cc5a939c846159712b64aff0535dbdf828ff0f9f27b7e0bb6c87))))))
(br 190
(br 177
(pk 5 8 0x2d6a14bdda12ab64e752d2f07f4c55319fda852ff3ed3)
(br 96
(pk 6 13 0x237529528cd2c88a548b0e4b4741fc5874b4491d5b2713bd33fe2ebb273ae1e18f1575e27572d0979c7d44d9ae907eb979f)
(br 119
(pk 5 9 0xe863937f9f75655de9b4c7e7c3786fc49ec8f3b778fa583af6bb)
(pk 7 14 0x1720dd731aa973fd620dd755352e7a8b95a373a72b918bba85dfd5496c44ad0b5a97abe2c7475aae9231a67f318ddfe3b653992cc581d718e1c0e5e8db1c0b2b91c5bc1c9d57647fa9785c2e5cd95b5d92ed94ea7515fe1e1cb2ea9519970bae541d8a637fd72a98d5d78c65e35c2c75fe32171d197f9286b5dfe2f8b0397bfac448fad9f))))
(br 213
(pk 6 14 0x192f1c867476068e4d8ea4e6a2e645b397990ce3ffe13d39c3c7d7a4a2f07ad83f0c2556c4a18ab1c971389d9c4be9bcec7)
(br 171
(pk 6 11 0x2796e2dbd5c3f4febb7ce550352bf1e5fef3971d3179ab0f0704c6aaf3ceced3182aadda472ebf4de7fe8380d79c2eef18de705d9)
(br 183
(pk 6 14 0x1f67dece0a0fd1e46c9e0416fef565178d972ac5d0c046e3a6eb93b273170dd71cc328612875c9cae5e2e8617624f3bed5bc6abd1b6287e7)
(pk 7 16 0xfe5b7685f5b625bc392733527ab6f38728ff63fcb7a5ab75d88b84a87271737b51309177f4e819909ec83ce55a64f3613fec8ed9c0691db38dbfd3985d5cc51d825e278aff3fc4cecfab4c074f1d9d93b7fab4c6ce496ac17324709d1d98ccfdab637e649401ae4f649e6d5a62386a5c3a5f5cc814326ebfd9bc32bd1b12f9d0c4e4f99430e0b))))))))))))))))
(br 171
(br 121
(br 97
(pk 6 16 0xea5cae60838b3becb4b9791c025cccea0ef397929e9aba14923b752acce76855aee5217159dabd8e0f29232f17aa74aa938d32d3baba632916aff3)
(br 82
(pk 5 10 0x14af3e5203555b65c0a533e2385b27b13ab9492abbfe2bff966ad04eb67ca5649)
(pk 7 17 0xff62deb6d83c94b98384e2891e149bbca4405d441d68648955605ff75199bae09cb345ff0f191990ebbb8388d25483ff34abb41d7cf8375cbc2cd77144bda765776948f4b809fa61fa3c1e3dc23ae54f31e3f364cb824652016ce393bbb47e466db75c6e0e0adbd5c8e523a410a692936aeff8f593d2af38519820ec60f069bd63ff4de64c28cced9)))
(br 95
(pk 7 14 0x1554be6d641e868c4f11998505f32b88cbcce34057ca6cd997cda17a3d99ba898e05e780a19489b35ccbeb3373fc5e16cd7333df70ad707c9a67b475e9a4bc2ff8792b599564cafd)
(br 179
(br 133
(pk 7 17 0x5a43711d7680206f6ea48b73ece19c914f9c8ff2d145c07beeabf5fe9f2d03bd60852443f1771306cb98c1c2b557c8387bbcec6aff2d3e995ec9abf51ad613fb78f2ddfb4c9a6449)
(br 145
(pk 7 17 0xba5cbc912ce2b0a7cc199dcd23d2ebe533b24475773fa3b9fc4ed1d6dbe57c1ef55e96ffd935835af550246675c35af2d02be0ec4531359209972faabb8f7121dcfb8a5410a09058b0a5e3deb9b)
(pk 7 15 0xc50c48c567fc1cff0721a68727d1bddaada59e4f92eb671b31ff1dd8b033b2e3fef6488c4bcec7b1e1bf79db3bb85c44cf9f7b8cc3daceb5c7619e6ea7d04c67868f71dc1a4ba7cba9dd1dcf869528a57713269c8391e7f6a0f43752d2cea71fbb3)))
(br 173
(br 145
(pk 5 15 0x57c39964f2dfa7ffcc7034e525e23b0d8bff5c5d73)
(br 180
(pk 5 12 0x4e7d8f75f358d8dcee31654efbdbb31aa8b3cda47)
(pk 7 17 0xa20f3d8901e37c3d8527b16b988e5eeaa5441289cbfcffebf68e89a7b19e34fb5cd1a25f47f1d0f2e4a56fc2fcf6c5fa65f46a6ae647583dad117a90bf0f7f97024a4f2399ab7e9f27cfe434b87bb8435e628d5945dd5fc8c4fde3665f234b9651b3285ea5e170d4f2be5eee461e37887bff1b2fdfd99b8b986dd549dcbd5ecc5c1e362e62f29bd5)))
(br 183
(br 120
(br 186
(pk 7 15 0x3a5655474136db0cd64c6241a5fa864e46244e08efc9da24d44fc35dc7df5615fa474314c58dafd13c1c1252e6bc36fe4b80aa27904d82d51b4c4a9e2686bf41c5c5ffac025cc6ed9d82eee26bf12cbed0cdb17123a7099964a5a45bc48517fb2e6c5b6e7788e8f)
(br 182
(pk 6 14 0x78d8b9b66458428781ebf7abf812f02c4dc3462d43c4ab873312f0f120de5223e4b848536622f7c1c3ec83ce43711e97430953c7449318b1ce23cff3b)
(pk 7 15 0x1b62fdeb12879d4485deb04b91abf86d971b3c8265c6fd7885faf1da4a6132286edc448f1b6df8dda8cc485cd86eb84c289070435038891e0a2b5f794889c2e093374c24a5722e608b8e4fe5e0ba893123eaddb88ae761fd3c624e7909df11771768975f6bf49fe45f835b63d2e3e4d25a4d7c2826875d5aa826c3ec52b6f1295107123c04ed9)))
(pk 5 10 0x2f5ccda4e30d5431201f0ae78bb50c4df4885cc2ef3b))
(br 145
(br 87
(pk 7 14 0xf91fc11d2d5f2f97cb49c99fc0d3e67fb40466091d637c9e69273192adf891993c1265513b4f067c045360ea349358ed265db79a40ec4bb4adf2275f5d60452911bd5f2df8174d72b85c17fff)
(br 82
(pk 6 13 0xa76334abe5b396bfc05895c6b3d63fe280a55f2444bc1f58a7be55ddcaffe2cf82bf9fe5f2f19856e75e457eb3e9df689)
(pk 7 14 0x15c562390926091c8963b09c5c252ae6c199e75c9e041c512ee2f62247bff07db179fe5e28909e28cdafc4bb949e67f8b5c1e7cbe4e0e6b0634a763d3fc080f9972d9c7a4ec8e7d072ac77367d04d3792623752ded552f2abf970bcb8d89119fc4bd83fbe4be22405d6b97cf84b59fedbc1c51dc1c5e5c66034ab184d7bcaef)))
(br 90
(br 156
(pk 6 19 0x7939a8acbcbe6a46249f11709d49226a4624fe0bc2e2c5918d8ee1173f8dbc78d68fee245e2e363b0c6bbb27bc84939fcb45e7609c4fe2e5e4ff7e5)
(br 120
(br 174
(pk 6 17 0x13bd979a478630229a5dcdb79cec058bcf474b837393594b9dccd7c9c484a905df277023d7dd49c4cedeb0cd785c41e03db389717b4a975f37e0613563aeeaf64af73)
(br 86
(pk 4 8 0x6a2764f814efa717989ec8f)
(br 87
(pk 6 10 0x159ddf21d730f56af8478970d247892a465c9e890baf12562e342e77fb13f98f169d)
(br 158
(pk 7 16 0x9f4e3329655f09776d0c4a1c9f2e0b8e71460d7acf9a76f01712ce7abe3abc03a1a524f88be478f99d2330247b3b16338d677355f27139111993adf55dc214838be30c0729c49c6762d0c3be386341dcc8e11217878b16129c4a6a14f5ec30ae64fd5e6fa2f3d46899517c7a9c13e16d633173be23b3b)
(pk 6 12 0xf4755e7c5cc9fd4279ff962d408faf38ebf8b830ae7d4b3be8f5aaf8bca9f28c65629e157c9)))))
(pk 6 11 0x7d198abdcf2308cccee254f9b1d4512377c04e791955f894d81fef85a4363c0f3ff3d3fbb)))
(br 80
(br 100
(pk 5 12 0x26af988923cf5754405fb5896d31e7a8b51ab0b2229f510b2aa53b11b139f64d947ef)
(br 141
(pk 5 8 0xad5c8fcf352ba9078d83e340567fd5fef3ef3b)
(br 120
(br 86
(pk 6 15 0x350cd0c6ebac52bafff1231b175a1a3a3d79c1c127c569dfc84881abc82b90d5f22624d7fefe035c2729c5e7f301cf6f304858f)
(br 88
(pk 7 17 0xeffcffdb3e48e045c390b1fe2fc4df25c4e48fd9ffb60e0d6a0993e2ae91c08a2b35297fc51fe9dac1ec1dffb50a561dbd5aa548c08e8aec893ab289622f9028dae3aa7da899ac143a54460476c8f6ca48f)
(br 82
(pk 6 12 0x5fb2756e74ec035afefa7779653fc92fbe4f69f75178d4a9fe0bdf35933acfbe8c2c9893a62fc889e87b7d91d7cd639a7c0be55c5)
(br 79
(pk 7 20 0x2c820ec69e16c443cfc97274ec1737dfe4e6a34d3b4f976bfbc886898cc06ded734f995297c2c4ff23c2c8a555a7dafdf25d3b754624a4282613199729c4b3abbe9f647268950ca7ce0beeaf93e972624a71311252bbc9e340a09d)
(br 76
(pk 6 13 0x1d5f2333083dbf07ab235cc5fbfcd633041fe9c1c985bd5d752633c4748e0bb6c819c4c9a6c916504858dc9)
(br 73
(pk 5 14 0xf90bf0916bf6fdfe2fc99d33589042eed13f91be203dd711d12091aef)
(br 94
(pk 6 14 0x3fc5f878b8cc021ed46646dce1312959d85f9da1e957db7ed4bbc8cc5da2890baac4833e14cf80a7ca4781ccf75637ff576b1d)
(pk 7 16 0x57545a81fa8e36a21d8fab37cbac74dda0ed85896a27c6eff0ec5c4a53b0bac983a78583469aeb1e0f0d31706cf85fab2674cd8ab17ebe4c2e3335279ac7fd89ce98b884e279a64446c7918508eb3f914fb5f83d9f4d958933d0ff2ceddfa6bac5fd921a8ed9492c853a09d4283b3ed7))))))))
(pk 5 11 0x7fb5fb6f51290b7e6d4eb5c7d1eb12b04c5cc564c3f5f85c4744df27))))
(br 120
(br 87
(br 79
(pk 6 15 0xc2d9cd736a068d1b5a30b23c41395930f3f9a5a8cc5fc49fe45f2d263304b8625628baf8cc0cc6ee23ade9aff6d72fa91d)
(br 174
(pk 6 17 0x17f176854a8909f1571247ee70bba61444f1055d7dd44714b99cb167712817561d498931ae60b6c285d5dd4e9ff82baa3588f3d2f82fcb1371d)
(br 158
(pk 6 11 0x95040a7a6beaf39ec660e177baa8a72baf3abb6ceea6449711d7112be46756de52467a3bf6098e82db5d61cdb3afa54c6b9)
(pk 7 17 0x2ba6f92e67dae60d1e6ac02ed30723cf98d7c24f74fdb04a1c4bb8bf1d0f7126e0dcb983499fc8c232e64f5637c7e4277c74c4b57c8cd27f1997df24633510babafb4b8275afb6dbe42404c5d69b22db267f5f2fa30a0991aceaba388484abed856ae434d2045230b44fd145cdcf42d278a535be4c49a5d759b6370b5d47b4358f428274db578dff))))
(br 89
(pk 7 16 0x1b6178683e9b6f21a06170a5e0594b912e702da857f1fc1a380498d0b5a833078cef2916bf17cfe75f54ec6aff2f04a86335cfa8a0ed62d02c2060a2566af2ca2bb4fe75f53fc7f141dacac2624bc2f04d4fe04c71a34d625725e0a75e1a18daed8501e46141c34c6db18da87293fcbc5c6a4c0a1dfe6a522f3e3bbfcd4a5acaf1)
(br 177
(pk 7 20 0x5dd8e4951cc4e17fc1466ddbe43d0c9eb980e3cd4bf7f81d8d581e9cecf9bf03d9c61268cf5f95d2e4fe951d46bec8c48cc7af9fe28344f0f5f2f18438dc57f8cddc5ea44e7b4686e86ee0b0ff318ec2e73fc53fc1cc67f068731eed46a14ac3703292fd9c2fc67268f79f3293b67fa7d73433ea35dce350a740b086ff97edd7)
(br 96
(pk 6 14 0x73af2f9127cf99fca7131ab98959858b8c62b798bde4631e52bc19a89712ae1719892bed1d)
(br 186
(br 190
(pk 7 18 0x5e4e1c75da1849d0dee7290ac277f15bcd0d4f16f09f175ee70792871d18696f650ed9fb5fe06d407656a11c3af1b263fda9784c6df6c3dcef31d3fcbf390747b83818f2d46cbd34ff6524ea17a6ffd717)
(br 97
(pk 7 14 0x6302362e5ee9bcef90b97dd6352f24625da6bdce2fc3cfe0247f38680e5ee99795d60ec9cbbd8df221a5defe2b768a79cf9bac8c1a65c9c8c4ff3868b45f30d469bcef3045d75978bbde66aed1246351e7fc345750d79809c634c18cfa868ae893bcd668a31892345df9ab)
(pk 7 17 0x5719c3c90b916ef05dc2ab37792f30158a7f59c4bcd397a684fe607f6122b8d757d79c278ec4978bdb35ebbca2eb17da76bfc7d135d139f7ec23872e126cbc95318d978bad3ceed6114943ea344bcdeb170936096b2979d)))
(br 195
(br 182
(pk 7 14 0x31024ed435370248ccf33cc6e1a9b8179c3ac4e2f389d44bfb4500371b1777b8df17d816ed12351ba71e073fb164eff096f35630e224243c6614a137b5f6043c66265cec8b0d377894482c1e5efb14bf)
(br 187
(pk 5 10 0x4341c791d7dda5a179c4d2ae8ccc59c27ae8115bcf128f9dda289)
(pk 7 15 0xf318d5d2933159fc4984f3318accd8b23894341591f12683c902e6a14578e11266029199e2475cc0bfb7d0289c40d47ce01c4569503cce4c691da1bd321a06644bd4486db7aef2c5f6824dbfc5c2e19c499848f07892fcbdb9f6706647fe13b65e2e1389fb6ec785cbeed6a24bf39)))
(br 204
(br 60
(pk 7 16 0x132f199b358b7ac0ba34816aae5e3308ed4164c13d8c5c0b57f0a25dc25d2f199731854a811e5f7dae643271aa392ebec2e83c50cc2af0bfadbf0686624289e084b1ab9b1a91857ac6de9e52c6951b2f0bd7db)
(pk 7 17 0x2f933f918b99342e834171fdae28d1d430d40816149eae0e33269add8723a2fed072fc4bb80ae62e5cc4a309ae6c2e5c8909172b573f97ed8b9319fc48c709389c94ee08f))
(pk 6 14 0x783c6c91fc5093307fbf9a50d6abe5c8b904a43545cef597aeb19b18c65faff11ab08b82fdabfdbf199785069582412f19ba918c5a878d978a19873172b25))))))))
(pk 7 13 0x137688f5fe23591df55cc428b9f5ed0f2b1d122373d44157c8da15f33e36a4633e6d158151fbc2973c8d44513cda694466151b7de07762f9d8d5f7a88d814ec79d49a7b610f11d18d2d46d0f1586c48ac3f9eaea46ae78db7659fffbcbc0e4f133bbecf))))))))))
(br 141
(br 81
(br 80
(pk 7 17 0xf33ac9b353da592afb9ab48fbbfcdd79532ef11cd5858b64b5342c6a6253be1c22d2f9e6a6d0c659adf372ef4ec221fed48b5ea1abbbb755f116a64aaeb0f7c8521a6d3ea4ff4b0a72cb90b7cd6ba88ae1529e7853f)
(br 95
(pk 5 10 0x5f6ecd64759477cf511cfaf2c0ddf235716e59699)
(br 110
(br 96
(pk 3 5 0x12ca41d5df7)
(br 84
(pk 6 11 0x5e7500c3cb132a4b0703298544a164b6ce0e640cf3e550c3c1fbb351a9ba2c195e193dff87b6c2958165d7)
(pk 7 14 0x1aca916775d625f3cb92d3542c9779318eab5f24587bee5c81122dcfbc958b4d67b2683221cc6e3393d34f7cf36ae8a3fc1d8990313c28dc566a0d9bc11db0acd46c0f10da9d931358c9aa199fef3e46342d791a878ce1cc864a928714c225e8f206534345fdfbb0088e5f742d679e2b2e40c06b22bfbc2d7)))
(pk 6 12 0x3c2a08a89b259b812bfdf75937e78cd2c2b5cf936975d7522989e0894819e7a94d369d82bbb0670319a1eed7a4f2f6a3cca53e064f9ac0c3a1af73c8c569))))
(br 95
(br 89
(pk 4 9 0x287aacb2391b280c08507a3656b59)
(br 180
(pk 6 11 0x289f7e7965cf120837cf7de6b43f910cd94b28e96d52aa8b29b8a2866c72527d36b28deb8aaa4378d121e4b59239691754aa890fe7b2df)
(br 73
(pk 6 13 0x4ef96b2862496a2fbc0c4be7a8e15de309b79e1a61ac9a94b5ce1b33a1f3c4df0f372f810f9d81e7daf8cb08dc329a866f9e115f9bf3c2b5c0d5)
(pk 7 17 0x7cab81554b7fb2929f1b88e7d4b36a1e10765a1ab92c9be4fbeeaa370f2989db09b243323cff22447db278193e3757532ba36af81f9f0b58053fe71213efaa93c8b5aadb7a8ac9cf250cd9650c4b6f09aff74d))))
(br 180
(br 110
(br 179
(pk 6 18 0x7cf3c1103b081ded950fefc4c52a42cf6ca526a1562d850d16ae6504259b6535ff5e8576700ffa1829ff6b2ab46a36d9c36256ceee250c2b541f3b)
(br 96
(pk 0 0 0x0)
(br 78
(pk 7 13 0x3ec94aa9a19b38dabc822279e07fce6b5651a838f1a81cd57a338f13646a1c9a8671f2a07b573d5d6d06ce9879b79f79120946f0a587ac84710d5fe458157044676d0f218377)
(pk 7 22 0x736d0f42c3d875e8c20ff729b68d842f9f2a35241b4b25a17f75739a847a4e7ad06d2a27eec635a18f61112774583fcde08a9acaf22df3eb8c3fe1e6101c9a773dc670ab9a1e8e5aca5c6062555b0fd8907de84c36a1b4d7e4ffece4aa98951be9033545aba903c2bd21669dc7b974384ac2c9a6c6b0ae106723ca561bd4339e0c2cd6163a1559241ebd5))))
(pk 7 24 0x3fbbb6c661cc3fbcc3a1e50a811b010361e3a08b0fde094855b346fcf02a0aaef3652371fe898fa5541f940c73c4aff040f3fa553bc85f3d5ea8dfee1b43fef2914f4aa8dc37a3f2a60b4679e2dab3f8bf79a7d5d23ff86d55ffe130b9ea25a2618f3ff07635e8ff615e98d45aa5454a6ca0f65032696d519457ef0a5f755e79f5d7e4aa082b3b69))
(br 87
(br 80
(pk 6 14 0x462b8aaa068dc27f3cd8384f4bf39ac1d36f802be1523c45b238e8f79e09be6e9f5303d1)
(pk 7 15 0x135a7c49182778f4a8549a0f69e7a888d45cd3795493637533fcfb35a386cffbd0f071bade23b3b9ac3bfc3a28b782c6c94bd1ac940cee095cdfb8bf47606777f9ba99fe12a6edbc948fe7258e55d8e79b471a3a9a037cf0aa38d0dcd788799c1e4df03cc59aff894e6b6712873ee1b7d81107fd36f99))
(br 80
(br 79
(pk 5 9 0x2be79f4510b52234d0f3fc6e52ca46a61b7cf0455cd8dc198394c6f89f48f0d5)
(br 83
(pk 5 10 0x1443543be6ed7e1a68855f36519d8a66a26b816f995a46d458a91d6f9fc0d5)
(br 89
(pk 5 13 0x1cf6a360aa79193b11a6b484606ea5de0894bfcdb29fc6ea673d2c11290a8f)
(br 101
(pk 6 12 0x1b3691c9e4b65c37c25fe7f1b4fa998b432d82994f3efc68320a674bbedfaaa68151)
(br 185
(pk 6 17 0x7dc8b3fa9b7e6d23f3c217cf0a8d44dc4bff394ed3e0a9db4843233ec8d4d2ec4c94db0a265f02d7844f13c1339a79e06a26c6a535f55237d)
(br 90
(pk 6 14 0x1a8516ef94c2a3ef7ca611022a7127c5337045d5f401eaef6077dd7ee536fcdd3e0634fb8193c2875e781a1fd82151b8cbcf1e089b)
(br 84
(pk 5 10 0x6d059565051b8d916cb7d7586ea6054d6f80d4d0b57)
(br 72
(pk 4 9 0x676136822ae0fca374b51)
(br 96
(pk 5 10 0x540442b889571172c4b11c393c6f08723637db0ffbdf51)
(pk 7 16 0x252fdcdef915f3c09a9f5440ec62c247fbf3c48d739e6cd6f8480d95fe9623be43d9c894d7f7c20d63cfdc643bff6c3ff9e2b42d4c73d15fb6c4bf703360954db6321e4da2c6d3e8564b03e7de4d422158a09472f903e7d7be6e00d95be04396513e7273d758163f3840d5c3c138d08a89b0188b076d92dcfff3106377c2a7cdcd7ef))))))))))
(br 89
(pk 7 16 0xbc0cf918bc0854d8c4216bc2a2a548c388d3c73da8545766bcbf72396118f0a82168c0c3d78540b11cf1eaec25747abf36033707a7d858ac2a39d4ea85e863fda8ace451aaa94cf814afff390a50d7cfbee469a53043150b5e044aa5f3d3c4672fb8bf114c19b4eda4278e91d5348dc9)
(br 179
(br 158
(pk 5 9 0x8d5e88d5bf9a6b476c436f91ee1bc5bfb8441cff0355dbee639467db)
(br 172
(pk 4 8 0x269840be5566c9cc9143)
(pk 7 19 0x6af9230e0ee9df88947df9e5aca0b8876a46866eab1b0bc3af43ecb7fdabee07f9659f558db49958491035ea184a0ee5d4760a57719d0c23bc2fa6448b7f8ce866b72e83bd862c4babf57ff7df6cdc644d67d0529adf73293fe6c2e4e6beeeedb370a8d9c87b966b4312e872fbe1650e26777c3589218a9d8e6f8ff439f2453b69259ac4a3409f414a40b49b4d)))
(br 185
(br 100
(pk 6 14 0x3ed5d516a072dee7a8ece2b13fe054efff0dafbff8ce59b3fc46ff929fc08ae8bf76b1cf51460de8d35f3df7be054c146eac361b5e296d149e466aa465328aa8d89067d3b)
(br 178
(pk 7 17 0x6b6123f3c2a18381bfcd5cd130abcf530a58bb57032f585cd37037893eca98d5dff150c9f7d44d826f846864fbe266c01b5a19adf022826fd59ed2230aae5853be49ec246e332307353d9284f1983d56b06a7d3b)
(br 186
(pk 4 8 0xbc6621af1b1980afcef2c0a993ea89)
(br 192
(pk 5 12 0x21894d624129a90f9ffe282475cd6122d91033e93cda7635a3)
(br 96
(pk 0 0 0x0)
(br 198
(pk 6 16 0x29289bffedb0a77d543671bf3cce4806e4dfe7a897853c91b7e4a33279b5580c61463327d503af91c56b)
(pk 7 21 0xbe2614f0853f8913773ff6cea868b09178dd18248c979a16f33808a9cb0e604e78731fe45f28de79d30212cdef9e7d7252ec4b231b8ce87cfe68e9297a2de67031f685a1aba9d9c1206a6ee06e85ff91818a6ce45a7df1bf0a8d2ec3ef1b99c08cf9e4848e90b964faa6c26ac1f54cd9a9fc481cf4eb6d3366b1a4a57073512da2fc281954fa14498d1df6b)))))))
(br 200
(pk 7 16 0x1f73572eaadeb3bdf511319956910f03a7797cbe0eeedb0887a89b806fb91d551066534a91d5511a8dac4569c33e353bb6db39161e1d178ccd253c33e3b8794c0faa699f48a902f476a2d40ffdb61532fdce7a8de898a15dbef6de2caae94a1833eed9cf61572e9dc3879b61e4591839bdf39)
(br 79
(pk 7 14 0x153ee065e03637a8623f936371f3cf3ee08cf81b487de5e9d2de7819b1dcdc241eb8362a5eaea4de311bca9fcda032790b7c81188446d948d9d6e78a1b49e5ad595cf0a9fc6d4a76d21f21555fe2ca6cd48eeac6aca1c4ab9ed4deae1)
(br 187
(br 101
(pk 4 7 0x11daf4fe9f1fca627840589db51)
(br 190
(pk 6 11 0x8d45cf153b1b551b8ea3dfe361b7ffc9a81c5be5314c309bdf0aa7eaa89a9f2a2281f7e77f7)
(pk 7 16 0x7bfcbd0f02e3588377ac66e7b506abc2a46e78a8d22c0545573e488ff23f936d21b230a77bf8413fe30a1bef9ec44af9a4d9442a5f3e5539e7d690f514fd76a617cbbfed45cd369f2ab58d4fea20e070a8da34f8500519ff5f954a7cf2fb7e367f29a7c2388e7a8ff94da7088d637c4fa98091dee1510546a8a76d2f7f7)))
(br 100
(pk 7 17 0x1e030eab044520e151587a760345be4d4146fefb67dc9e33aacbd0c622a5e1ad8a553bc7db7f9cd3bcfea286d7fc4ab5750abe76ccabdfb8a724b5f230677fbaa2d540a792fe4be5e72188a814f31fffb9bc208c557c0b5b1022520c07eef9533e5f72f144feae8de52d46df7aa88cbd0fe4a61bcdacaaa53fbe19f)
(br 90
(br 96
(pk 4 7 0x259dc4848791ed81c9e7702153fe1)
(pk 7 14 0x4f071b81810a8145636089b87fdc0e96069ac6e37b62bb430304714b17a58567c6e0226dac5e742ff3c3582a5ae6caeca060e7775159bfdd4c02be150ebd2783708a58344f5e8df6c73dad3e3303f70dcd8f9279ad2c6e6c27839d30a632e6ffdd180c1d5db69f198546b7353e1517f1866cbe9e1b82a1bd6f72e875e8d53c5950ccee033e53231bbfe1))
(br 110
(br 96
(pk 6 11 0x7838183ddc15430f63f713c6e0393e59b7b1972ae823f73be113c3c1c0f5c391b1b9ad7a651ff7db)
(br 84
(pk 5 10 0x13fedb430904ecf85ab819b3fdf636158a8ea19ac48a1b8f)
(br 78
(pk 6 15 0x250c150d0b026a2be7824730e72981a18443c4f0f46358e4ca27feb86d0f6b29a1b9743839366a00d1677431b94d5cd81159ab690d89a822291e1)
(pk 7 16 0xa68642e75eb29caac08abbd84b5efdc3999d566dfe12219b4d7cf045ed16233fc8b1be78e5dc253121109ae0fcd05d61dfee682384d6ae33b6bb8783cb9571f70e0d123673d5c48de23b601a6f35aba86c41cfa632b8447dcf6150f7ac9ee5d0e36ae0f6119557456378d717fe570fbddb01859cffe21107433e856540e86ca56aeab8c608b9e2bffbee56d7845))))
(pk 5 10 0x8ceeae24960547493391c0d8589b13c4be58a9)))))))))))))))
(br 111
(br 79
(br 80
(pk 6 15 0x1e9deb30baf1432edbc7b0e24a6f97c34c6cbb1989b45b141dbe14493b9e17b34ecac860e2ebf5c6afb85ef53b120ef361247274b7d43277e7aa10ffdaafb6c6df753)
(pk 7 16 0x30a1df0e9aba63bc9685290bb6f12af6662176337966141ca55e7c0932c2cc21d0effded4f391d0d84e9cf57071b52ded0c754c0f9f29bef00a957ddc72f6ab1581fa5e655ef50c3bc9ea9841c25a7f9ab9b67436af7f7))
(br 179
(br 95
(pk 1 1 0x23b)
(br 109
(pk 4 9 0x24d663ff077ded7a5e7)
(br 180
(pk 5 14 0x7299ae58943130ef16a7389877ebf0dfcf296a14cc6c5aa183b1b030efaa35d7)
(br 80
(pk 6 14 0x3c8e5fe36f6eadbbe0e1a8ebef7cfb8778ed51883a1df39c243126b52ae62ebcf0c47fcc6bec245b51d29570353)
(br 178
(pk 6 10 0x720ef1c6ddef6da6070e7081eff773092272f607ed06f0a177d76bd95abdf1dcc7075753)
(pk 7 17 0x3a8f44cbcd6d40c3fc4dab6c0dd6f970534f8b90dc47a29ede86d70859afc77844d0c3829cb75bea55c863be11d7522d5c0ce46a3a63b6c6f9e1bd88976ab8ef0964b169877cfb503014adde0ef6fbf089031b771ec3bc0dac6730343f0893581be87f17968674db017129fa7b9f5581ad45c3bf0819cd5))))))
(br 161
(pk 6 14 0x36837978f5d6b30b850c5c4da84ec6f1e532dc24703558bfdc467204c7b5031ab5814a5abb83d72625a467d171ac9973f70dec45cacc5a1f6df)
(br 81
(pk 6 16 0x2f74acc1d47bff9e630aab5129f4acda8b91f97accb37f36d72b9701c70f1754b2eaf7c1bd664ea6755735a594df2b)
(br 177
(pk 7 16 0x31c342d536b51f81954a6afbb019a9cae612cd711431b1d1eaebd298fc0fee21e16fc0d5c75b64e7f12dd8ef07f15b1c239aab33ef07899b70b57f8fc0ec6dd57a3f7fa9167fe3b5c62227fcc6ae52aadb1b53e908efa3a0b7d38df)
(br 169
(pk 6 12 0x73ca5471298a6b32e6535993af85b2e49bbc0ef36abb523b9f731f85c3bcbef9c9bb29af8fd7b)
(br 89
(pk 5 10 0x2f23bab10317abdcc61e6d51f8d5555f7653)
(br 193
(pk 7 17 0x18e1bc6f703c40b93299ab1dfe453984f8414dab995ce3c6f0bae7f7b51a89d296f5cba72615cd5c5c0ec535f5ce5d8b8dde7ee29b17dc6f75593833974a6c77b0638ce476ce065c8b6d932f4e5bf05c4d5ef9844cc6fde7ee6113573653488771e4e3f0957b98d5881d98a55c5f6c0fab3eabeeca73e613f9389c7806fb931d2faa97cb137b3b)
(pk 7 15 0x31c36de89b52727d545cd4e4b9af57d2ca7f717c99d14ca5449c5d7c6bfbe1417dc63dfe244a6be797739e72e9f6fcdad70853c2b98e7e16db76a24f5607e11b1226a24e2ec7fb85ecf1)))))))))
(br 177
(pk 7 16 0x143c1d8bceb98a7841953776fcae17e56c584ee156989dc8b7fdf0dab62fae4e0c8cff318d80a37febe53ea1af69f49fe4fe5f5c1c1d6c893fbe7feb97b107db09f135c21ab1157cfe3f1a97e25dd346a14b4b93f939d)
(br 182
(br 185
(pk 6 17 0x6ac5ec5e2e6a4a5f139aae37cbfad9c8e793f818bf44be42d77f40ef4bca61a97afb76a279c58e6214d52bf0e0f33e9de1)
(br 94
(pk 6 11 0xd44b1dfe0e2592cd6acc7ea267c27ae1e12ff3507bea3646a1e241d5deca22b2f1442d54563a7f121f3b)
(pk 7 16 0x13065712028e76fd6afb5037f4bdec175f1bdc0cbdedfd058d48e1e1685576fda87de8d94c3cabaf05064b0b9e55c4b1bec70d7a9797eaa8d8a131b24ea26350d937fdf552f1a9d2e06c0ca767a80d789ae641c2d15b502a162d9727f15bab163e1)))
(br 101
(pk 6 15 0x435137934cf7a05c99b4fb7e53432d1ee1e6a64485e4ced79dfd12de8c85e4c3e7627269722d9fc7b86ac6a4ea2352e511e7685514ec4fc85d543c4ae4fec7)
(br 185
(pk 7 15 0xc2250c4c3f93a3976d84968b84c2edb2389e7ea7c758ec8d45bb5fbbfb3fe5f2d9d8bd1956c1496af6064b85f112630aff266c079260698e7da9bf04d69162f67fc7f98edd9162ed5ec6f6700afd8bab31df20e873ec578db267f8d9791897b25)
(br 87
(pk 7 15 0x517c8a2b318984cbb6ca61ad587925b1e6bfa2439afd0d42abbfabf4f2f77a27fe575d48d7c79fe26aa1713ae1e641c141e165449d47bff17ae3d8f43dff8bd76264132e1419b)
(br 96
(pk 4 9 0x2f43f5bf270b97bb47a4e0e58789)
(br 80
(pk 6 14 0x3d98edcea25c3c9e5895727cac289fc48898aa8bdf050f7ff531145555e7fa8c5defda87ccf9a975731855f6d8d83)
(br 94
(pk 6 14 0xb91740b769193cb0a06c7b9160edb2f2c289357f95c0cbbc29ab77bd96c96530f2f0d8991cbd5eac0d8958977fcb461a9793f451a85d1818563899f)
(pk 7 15 0x3663af17cb456aadb2e5e8378ad1ab5540b76b6f5f3e0d973e94dec293cb04a039603546e321b76320fbf29cfaf9162e01a56ffc645d6af839e62b1727315b85ec2e60ec2b42d2596ef7673fc1f7f3e2f585685efb76f756131afe58f7135735faa9598e7c8b1763b5)))))))))))))))))
(vacT 99)))))))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, true)] (rootF 4) :=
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
(vacF 105)
(brp 99
(vacF 99)
(brp 96
(up (br 76
(br 82
(pk 6 12 0x1cba1f8346d2f4bb9955733707224bcb4daa237c2cf2ad550c6e559a47705547d5565372f66258155734ba8dfa130def22d1dcb60911554aa1)
(br 136
(pk 5 11 0xbacc25b87c725c13ab03516af7cbc7b6db1155293ab8bafd503efbeeaa1efdeafc7)
(br 78
(br 90
(pk 6 13 0xbd7c3f5f768f83f8e1c63a623a0f173d3706e3cbe642a25b787538f839d88dedbc7fdb275f4394ca3a3f32811fb6f073fe15f044859eae69)
(br 98
(pk 5 11 0xdd19a778545f6d09ba6eb980d336d2cbbea23de1567afd)
(br 162
(pk 6 13 0x48153fcfd4b3f83c7331123fbe03d2bf616523f15069fc629638cb4738c5fcb8bdc62fe1e658596bb98b58fe1e1ca6fed81c3fd28747efe25044325ee088fd94934a08e21ecf)
(pk 7 13 0x19895fdd6b7b9a57c85a2c07c0cbdf370bc3c66b8e6ebe8f9f21dc72f91e7c933fbb71194be34d9711d77372e05c85df3745d982f703361ec5a5be5de9de15258cd3bc2a054cb7e06334ef7cede859441c0d0a82cf))))
(br 84
(br 98
(pk 5 10 0x371b76ddf4205474bd94ca3aeee5d0bd950b9746fb66dc7e36c3129bbecf)
(pk 7 18 0x195f4a96979771c090f93970adfca03ce4152f26d5aeb7693d2a3719be516cf2ba5a0cd274696819d093f2cf9abaed07f65da6f0adaabffe9ac3c6f1fd9db03edcdbafbe121238dd43d0da579d989d2c875a6060ee384a19ac0c1dec0ef3af78ff6efe50da0cb3b6edb0e63b822bd2f4d2f71b49a088767a1))
(br 94
(pk 7 21 0x96265a09977d07956fa8b76c92a45b5944b4647a02263c45ce950f6e8c89504f449b5f16e5e8f00633ea5db6dd3a80edd8ba6b4cd64cb45a3d3224bc333afa198eb6e2ddcaf4757719d54aa8f680898d8baf4bcbe4a899a3e2a9d02a27d596dd2d7f8e2f36af97e54dbaca5b15f2efaa1b73ea8b8e6ecc10abeecf1ef)
(br 90
(br 100
(pk 4 8 0xf55283d36cf0ab8e2e0267e2295)
(br 141
(pk 6 15 0x6d54ab32cc9a5f88ba966963aafd2b6e0e08ab81625b0e8fd2c863707c27a656275b3214b1ff997c853caec6544f2f1b9ef)
(br 111
(br 155
(pk 4 8 0x6ee381f3771cdbeeae2e5715)
(br 190
(pk 6 18 0xb9e91c2cd74accbabb0d4ef2f1f878937198541f0913927bd63cdbd5cf5afaf787323f3f8f7a107b429de3338dcd1e9fc7bc7ec705d7cdd84d8427ac47bcb70a9baf58f6b)
(pk 7 15 0x31fa19b7596e8de4453bc7ef6849637acb74bcdc5e96bdec22f87b4a5f1756e9c63a31c27bc276de7f27978f21bce43592f3fbd81f881ebd8927f1fb313bcdfc71fc3c4979bb77cc154ef6dd2c1ce061f95659623c7e5b81bdd98ba105dba39c0c03ac0d71df7570a8be162c7c6e8f1ef62252d8b170be157373d)))
(pk 7 13 0x57c5c2e64dbbd420bdf1fb6e2c9cb175ed3cccd1e8e8f884092fa9b7027e3d0b63dc476a11e9d6385c1e84c5ba011f99aed3d751f0e9d6c8f58eee34a5b1c66227a955f6ddacbedbc1da501dbbcc552b1104bd2cf4b32bc7))))
(br 74
(pk 7 16 0x781eff5d51a247f6425f544d8f80e1ccfb3c9f45cb39a5f3b233164fa9c5d1684263f753586deb2ce2674f98f63d0a88347f3d3eaa20f6978e073ff5086642fbb709a47423dc3c458bb6e6c37c7096dcfef81f455d7d2c2a5736b1423decf)
(br 100
(pk 6 11 0xbe5d6cf36e1e03ce981f6f7169d98f8b24dab678cf153608c4db942bf707e1e25ddb998f32632097)
(br 141
(pk 7 15 0x1442a083c85ba81e66240d07e20d9994da01624f36bb83c9e471536ee91dc39823759ca2c4b71c6e6c2b5cb43fb2d3c40fdef811369dc975c1ccbb701e232a596c8b27b6e62113692cbdcbddcca5e4f044da1c6d5aafb6022775a0e2da6a1)
(br 120
(br 194
(pk 7 14 0x1eaafc2f7c431ed529782e96fcaed17cbcef94c70cb2bed86b7e5eddab7b04de3ab2ac7ac74d2adba6ebded8552d6c7a257dd584d2da3adf7b878ea76ddac2aecafbcd392f084206f97bba886dd2be3bb7e387f4ffa5421e216d971ee21603f31b7737)
(br 159
(pk 6 10 0x1fddb93a88f9b2f2d17cb6c8cc6c04b52dec0e9763c8e46cee3f4d1fd2d86d88aba7f469f411ddba1)
(br 177
(pk 6 10 0x7e2f03ee4b63d37e36b45edd2d0727772f9dc775f0e5f4e9a25870b74b7f6c2df1162db1d75dba1)
(br 66
(pk 7 17 0x66932f2e09c67cef879781fe55e3c970bd244f6e3dc44596dcff94b64b1286db848f825647f7c5ce556f62c978fa685cbd6a11b8db834bf7e032c96c79a89705f2bec8d177b26a1046e5e17132f5aee1717af866860d0f01acbd93508dc5fbf1952c6e3a7aa22f5aeec7)
(br 183
(pk 7 14 0x7501cb432d074668183b2cb120e8f74a86ee769ecfadb1ddba125d8731e43c1b37622ee390de134b65075a18aa972f4adee0634b6f7b27f5e32224e5e9a5a5b1b7c4c475b72d9c686f83c0f0e6df89ab26513a6caee11d4713308f56770f6cedc248e3d7d3fa01bd96e53e83e9a2d9f60662d2892d854a134db2841)
(br 58
(pk 5 14 0x313fb11260a38a35fd261e3f360b6cbc179b9ce6e1787822e841f2fed)
(br 195
(br 158
(pk 5 11 0x2762dd469b1bb97111ba0b6c72172dcfa4e0388fdbbe63e2f3751)
(pk 7 14 0x1f6bd2f993fab67d9946efa70f2be5e1c5ebc8385e3fca2dbb71156f6e843f2221796994affd65c026c7b9984824195e96c71bcc6efa1cadfb74e40ab94ac34c85ef46ef96a119966ed9440ceada946e8491087d8459be06f4fdcd18a5aac22394cbe65a86fb747a3ed6e33072d0fe7a2e5a8411f9977))
(br 162
(pk 7 14 0xb63b9390eb4c1c162c8bc998979914a09edc3c7e8163e620e70d036e47f7cbc854af30f11c1c3cb72f5fd96dfb265272389cf644c3deb04bc7eac362e397adbf18df05cee099a5e3f5d8eabe5ac47fb41f67e9699fa5ab346c12ad89d58663b1e61e7f2f1faecb6fed85eb5d49c7a799d304243e2b639ae32f6e49efba8795f04cce224bc1ab4d)
(pk 7 14 0x47653b4776e665a164e9abb88ffccfe5e47be0f171998bb86dd303f0d59c32624cbde12c7099f9989457c98fc756957c98fcd8b38f34aaafc8ea26601e4fa57cfe5d54a5be764694f48ea28d2d3faf35f2396e217695447e66668645c1c667f0f4c45732d2ff32679b75651a3df41157943e32a4479be0f8ab616de530b7f6cdf7737)))))))))
(br 190
(pk 7 19 0x73125c4c8b5709a58b9b036f978da4f1b0da261c7e0d573f9d2ae7073f991c0a96d9fa3648160deb7b8e76163f0fdb85b8e8cd1b960296528e996dd85ba711bde71f971e35ee1d2f0f7e7899616ee5e9670b96eb8596455d1ce3345b23b10e036274a5b6def4c70757575acb6fa1)
(br 162
(pk 6 13 0x7e8632070f0aac9dc15707324fe5979861761fa5b1f92f3db968de3bbd6335644337bf870fc5e4f9c3ee5c96db96dfc3c0e83ac9fe78df)
(pk 7 14 0x2ef0abce1f363925f492ef8074a7f070df3497d21eae33f02d835565a2a363a5bdf16e961506eb9164c6d1efcd3f80682ae3d3f5f6bc22f0ae4e77a5b0d0a9b1cafdcc310fbb8de5e3f3f81ce9ce5b5e8de3adbf084feeb982eee395cc4d177cbe9de129def6b9d737)))))))))))))
(br 176
(br 141
(pk 7 20 0x189b43c08df2d272eb84b4da1e565e13db35f23a3de72dd8d97833a1e11b6dbc65ee39def8ee6e8b0dd92e855587c546c6f7eb8ca1f838e5da3a4683bb5fdf32c2822070f0fb6beced0c83d587f11566e1e4b7c7bd44d3f70b7282a7e0888c5e6e251384963dfbb752589e1e373bedb76ca2f12dd91e1c4dd97b4d5)
(pk 7 16 0x1f706d6fc67193ba7d1d9ecbee9ba867ebcdbcc47d56d4a073913099685cb41eafee3baad166deab5e4b06b777c2dcb9685d7f6cf6ddae60e6b375736ecdd721891b5707738f121b0ae6252cf40f52b77546b071af76265b87bbef083cb73766d5436165bee7bc7))
(br 178
(br 141
(br 100
(pk 6 14 0xbe71c9e0edbd946555bb01e5b2dfc208a881c38e6c3e660e6da26b0da1f3371f0af825f0a088136a8b763355074d)
(br 119
(pk 4 10 0x1675c66c0d0f05da634b61)
(br 185
(pk 5 12 0x3a0eddac90cb046f97dc71ef6ecfc4c10b0cb2f71291d0c6e0f7cc81)
(br 190
(pk 7 17 0x5ea2e98e1f6deac334c70e197703e1c446118dc6f4aaec21c9dd88872d9bc63b720e471eec343784ee9e2ba4f1b1d5ecb3efc87193c221bc746ddafb62d7e072119c9edca30443db6f81b8c9b65b2df613f)
(pk 7 15 0x7bb8e86ae0854da3df9465196ec3e196ec6ea8a8df083f3fbe5c796fb12fef6e4bb0f197c9f5dc7353c6c6e390f3b9ee6d1dadaaea19f46eca06b91a4f62e3be4221b1c736cb03a1ede0d1dc1c2b540ff4b2c50bdc47ee3bd9911b23d587f081c876d1f9081c7d8f2de5dddf)))))
(br 182
(pk 7 18 0x10b8e966d02d7189685ac318797c5cd0a9563f36ae30f35898f63f368da1e9fd70f02d08576c9de0e98e1faa3f2e39a6baa1cc3e1fc70a0708190f42b8cc72dd7a4f0379e25a0e6f40cc7e681e5b6b01a1f31175537c26207ab22d54d60161e638713b6eb8c1c5de789ac7e876ef8be3948bd6aaab69)
(br 110
(br 190
(pk 7 15 0x6109e2f384cc739a63e2137d2d0e09d5aa87cb5acb27f36f574fb566384c6c2878fada696b8dbbcb7177b11c644c3d8e1189a7b1113d57cc8e0b71d6378d296eb9c622b2bdd2dbdc50e5bb13362f5607177fc4964e63bce367b058378b743c276e428fc9a396b5a1)
(br 104
(pk 5 13 0xe7b96dd191f8bae6186acf2cb743c26f3ce0e6b131fa73e81)
(br 79
(pk 6 14 0x2727fd9f45d71bda1e2dd0f7432af34c5cd2ec26e3ebc5daf586b0f1c4b108e7edeb2dee6f1c3e71c3e6ec21c02d0b9a02131b7ad085776c3e7)
(pk 7 18 0xbdedb81d850cde7d0ea59c6176e47e6b3721698e31fbd7bb42138b828e355864bdf77fda192f6e1f89ad5c6248bd63c817560b5f7617587d730efabc50c74c44de108b7329778973715cfe4c287ae7c70b2058fcdedb8142e384c2808fddf9cc46f01e3e118e1f310388bd61bc0b1c24f170e5b))))
(br 100
(pk 4 7 0x3ce2a3ebcfbb3764f0e059ac07150205d5)
(br 190
(pk 6 16 0x390f7aa8f13032b2c777878549d7a34a444b85ea8781eb98bf95538f84ef3ea221c6691c4707c46eac2eaed4a4e266d4faf416168dd70a8ce06b5ee8ac2a1)
(br 180
(pk 7 14 0x966d1502ae8042ae64d2d841e73cd0dac61ef5cc4c287bee37d8f6b0706c1e3342db341033f89f07b58d98e07b5d58215319fa8a13096aa94dc1e80db76d0af33f8aba41c35e225a5ea5d899fdb53e38e867a4e6b4f9f854235ba9fc2a7cb4deb86e421b90a22fb4b10839ac3ec46e06bf877d5)
(br 162
(pk 6 14 0x19138f53be188c169f0c73bdb419ddeafb91b5c755961e03552d5854368f79fda52f886dae1555695b96b)
(pk 7 15 0xd168e5e6f3e11b2dc5408982a143c1ef152ba0696e09b91573054b74b15ba5f70b5855966d15132dc0a9b70812dc4f778e68a89878b74b3fb7f85acf40b01a2b3f8c879b42872a98c566d1ef05ec35c6c42bf2731c9561f574ef551587a7f85cd5b971337))))))))
(br 141
(br 90
(br 100
(pk 3 7 0x195e0709b6ec11)
(br 180
(pk 6 15 0x7f128ddf1e96bcd672c59db9dd0d8412cc2bd415199681f904436ed2bafc83d760f1f032104711ef)
(br 162
(pk 4 9 0xca770f9692a3f070449eca5bb61d2f4d)
(br 185
(pk 4 13 0x12320af1c115f1baf16cb020e4f1ef23)
(pk 7 17 0x3ec27b71cf58cb88cdec783720e8aff0a7ace50f87de3663c8ce6b8ec22578cc1a194ef0f62cdc3a1ccf6ea6176fac7bf7e62cac2471fbaaf968c2d296854e822ebf2258ffc695231b9edc7062f81c20f1971ecc8c7c09199ac1b3235f0453cd984d6331b89e6b1e32a7878a83ef45a139dff90553c6e6c1e1d190715ba8540d5e3f2d1ef231fdb)))))
(br 100
(pk 7 17 0xc20894a89b49e5f1e2f9b12e3a3b0f1b8e1e6d59ca2af951dd89633ddaadec869ab342c0e0184d447cdae39b477857cf5ba4dac43e510f9b0aafeec9a082a470da5ee391374936891afa59562a6cbf5d0187dbb021f8ca87f650eba933926810f2b)
(br 185
(pk 7 19 0x990c4abde248b71d2c0875c72ac566e04574592eebd445142150570946cc6e7e06d0db55d3f8227d1dcf5c113efd8b4bc95640a10fb14ac350c33b9045b43274542d7d822857a0fbb06d8476581044fa9eb3055660ddb45bae05dc037a632ae93e58e9fdf)
(br 190
(br 74
(pk 5 15 0x88cd4245be436da0de2f93fa30f59df6ed447f36854fc045bb1bdf59d71ef)
(br 95
(pk 5 12 0x28b0acc76ae3358dc4cb651dbe328f7a1130f8793d458456b377)
(pk 7 18 0xb46e07c38cc6e39916ca1bd707c6e6c3d789edb81c65b4483f9bd887ca7d1b579941c17896528f21cc9c87c8c742787c8edb9683e22f070399378944f7d87ca475fc8c11ab3c64f0f92c399474c97b895dc694fe6b12a10c8a8dbbb1fc7c651d52c45deb85ebec64558b12b155a159842b3290f3aee3723a77326ec22112891b9b278ee37f945df)))
(br 110
(br 194
(pk 7 16 0x36f358351d8e9b53de3c21e329b411078355c546d8bd8f1b09b259b7c4111d1fa7d589e046e3c63f227206068dc9f1d80eaddc1b43056555dc77bed1b5949e5bc0d8aac4f77312508fb1dab036129328d9f3563dd865acc217cb8f2c6e861eb32f26cda722171c224b36d703dcdb2cb026d0c9b40e2efbb)
(br 74
(pk 5 11 0x3b10da855dc796046286251c89026f087b76b3)
(pk 7 19 0x2c890f25e15650327e26d259b40c62061e87eb0e0883608a78191c3e25ab04a1d2c0de0e6df5f738dd6f3936edcbec4a623eee0e8a81acb4a776dcc8aacd2e20e252bafb7f0445e83190a9f8770704964743077f08e796ddd21e0f881e5dda1013db8e6b2592c08dcdac26c1c2aee219c8187c4a841d1bc6e58226dddd7)))
(br 95
(pk 6 12 0xaf66cd624104e50ce887c0c3a65461f151be1047369df2a88d8257151b8f7eecdb83d0fca47052c2a23a8d946818ea1)
(br 82
(pk 4 10 0x56296c27d3db8e370365)
(br 74
(pk 4 11 0x8d78cd9f41fa8f413f894b)
(br 194
(pk 6 16 0x156a2011b93de3ab034d872c46eee76a3b71e5875359dde312c4782371d31abeec069c70df9224d3dc778dbb190304de111df2ed514b7b23)
(pk 7 15 0x3166513e33d874ddc706fc686330723b2965c27b2d7707c27edc4a3dc3c7849f571c643d441287e2b206aea27d9789edc6beb566c190f75f3511787d445e1f12f7563cf15155b8f88bb855b167d0aa2ea6bc2339303a89ec7978340b4c79076226c8f6c7e478c3d564c46edc1fd5dcdeec1))))))))))
(br 111
(br 83
(br 156
(pk 7 14 0x245d75c5d1da10f5505f757d66734eb16bc4e143dcd1e97a885cf78c7866f0bc3dac1f0c4ae617a83f5ccf7968b5095824b9784ab8eb18792ecc1f7c2ab9c4bb36dd7d86a848f6e7e62936d84b8785376f8061d0cde3d7f)
(br 177
(pk 7 24 0x13f8dd0f260fbb0860d2176c440c9efebdeb7bba4ae7ef3a11fd7bc43ba4f1f057dd79dd3b90f93d092b9859d2cbd66841c483345ddd275b08fbe9b6e3ae656ea0ffbb5db7b6e334e8690f2f1a43f76b9f1dd46cdca73bedd4eabdef39f76c39979ed0a90793b7642b99ef059c88def31a58f78ad730abeea5b376fa3ab47f3d)
(br 155
(pk 5 10 0xbc0b6e69159f7cc91e712cbcb585dace6fe687f57154ef0ab2527bc717)
(br 180
(pk 7 15 0x261fcd319fc1c04eedb0a8dbc61e7f422eb261d16dfc864eea779f165b71e6e84de31ec44ee841378cd8f83663750de31ef42e695f8e7e0a968dacc4ab8e30df98f4b32178cdbcf47d50a36ef3a883f1ca575b4886ab7daf79481c1596ea12cf1d2c2a07e6df)
(br 190
(pk 6 16 0x7a7c56aeb2be2e0fa5bc69763662c6f27262e557f01529068b8f9ec6778c3cfe0f77dd04e7f1f07df696ae72d8761b7c7e85cd)
(br 110
(pk 5 13 0xb3777ac7df64f05379f44c387b430c74520fcd)
(br 100
(pk 3 5 0x799842f0e3eabc7)
(pk 7 18 0xf7be8f52c6f0e0106aaf9a7b3f90863ba818cee3bc63d07098631bf8252fed640dba86f6843f85e2b258b5702cf7e6a3b70962fce3d1fb310cb4747a363fbdd99e71ef2d6e8f3f9969bc747bc703de38f796f858b3f9660fb71faa04d0d78d9ec3aaaeaf3811e8fd981399a5a165be12cdef8e17a40fd9b9a59f1cfc2b2cc9851259bf8fccd))))))))
(br 89
(br 156
(pk 7 17 0x6cb891fdf4d29a5aeb7b9a10daf7917830dd435c7374a1f0362beccaec25e7e1f777a40ca1bdb089ee80d663f5e6f36e3c2de7fdddd8517dcc429617c2b35735b4a212dd65d21f3616f2e490c5b9df0de4695b61de471af08df888f06c7eed731fd5)
(br 177
(pk 7 16 0x62dd3e91c0cfe10fd31307ddb528fefa063e87398e0fdc96e463fb1db031177748e5bb103ddd9a11fd663e98f733d33f818fb7359eec1ce06878e01b6db7b6e8442dbc7c31c0d08f771d7307e1042f483c0fdd31db7b10e703234223e3d530accc75ccfa067f08efa1ce6d6de63a111c85ba3e7e2ddba7d0131d56e6036ea1b6d09b)
(br 180
(br 90
(pk 5 9 0x2110d1259827e6e8db77074262047c8e3c426f09746db915021de9779)
(br 171
(pk 4 7 0x5778cbdc0c1f4577573dde0eb3)
(br 162
(pk 7 16 0xa8f033f89064b778db40cfe860205a189cf89ae3f969b53e444087872b9fd484b6ec4b707258109bec08da198e48639605fc639faf662dcdc88696c9778189dd36aeb090abfa1d73f04ee8feda6eb1432dcda0bb87bc5)
(pk 6 12 0x18498cc0d8f732036d29dd1779fc88b08de3dcfc545969411e1b29027f0f0f745acc16e3cfdeec2b385559fbb9847efb0f579f07))))
(br 190
(pk 7 13 0x3c72172f0be23f773fa7c4caa0e79be96f1f5dce5beade32cbcc484878556f27c3fc67d3ef7f1f1e9a5ab96f78cfba53f931e336aa8fd565c06fa6526c3f23258957d9a1e3d35e0f222461ca41a2e3ecb71e9763f1793db81e33af57179f06319b2ca5b7aeff668573)
(br 90
(pk 7 14 0x25f9b758d598b1d0c7e46378320e5c1f991ce06179117de94fb1913ddcc707431e3f2303b37b1652cd283eebd8962a33177b0b7a66f02079de4bdb96f840598f73e380f422517412b2170faec73b6f23d981bd8369f5e3f231d3896e62ee2dcefe63dc7c2616dd171cb8f731f)
(br 183
(pk 6 11 0xc586162cee320d5e23a369b774dcd6567c708e0ac98d5cc46c47e903593163577b421795ded0cb)
(br 171
(pk 7 14 0x1edc892cbe8b3bcd6f71c7f3ee11b37ccf66947b12098ec88e12afe60528295ed8b43f3238247b703ce9891ce5bc17c88f1e3ab2784f1e2c64131e21e98183b731b17fb31ba6dc2b305f0855fcfc2588b7aec2ff37d0131adedbc26873e1b3ea7f8f73)
(br 159
(pk 6 13 0x360e2587a167f1996f8478c6cb781978117bda1b3012f3f01145e50b0de7e2a0a06aac9e0a84c16fb73)
(pk 7 17 0x2f2e7707430301f725bc6778d5c9cd2ec5b83a7c671e4b781990cb6f4fbc7f612dd62040d37560ffb34ca1bd602e88bcd8d07596f7acc93c025e1f48730ba7cf5b668f245bec25f4b7b6f0b9c8fa2e0e1fb9320623318793c0cfb5bcd85e33bd62edbcd9a45aca95eb7d03324f079f7ec2eb7bb8aeb7c3b37b)))))))))
(br 90
(br 156
(pk 7 16 0x69456eaae5e188ea12ec286ae5e0e7182e64d67b3f81f2edb96f84c28675bb5cc9cf784b0b035f5a752f109ef2d27f38847bc2e42b48cde0d9643e368711611e03e5f329f0efc4fe24b9d2b21dedd1e07793892edd0f360ef5e0779d88778b7866f57f3)
(br 79
(pk 7 17 0xac31acd15adc66772e6349dee4e2b33acb72721638ddc0e738f13f8fec61edc776d318cbc4b4ab2bde33711bc62f6261872dc81637a1abeec12593feddef1c66dd0b011bd8eeef8bde650cffba844f308ca59bf8e076136e1e0e6fe6819d5e2db8ac0f3197b4a2712d36f45d03b71bcfbdb793df422108eca77af78779bf8fe7)
(pk 7 15 0x5f15f2735968784ba5881b74db1e15ba5baea88a7cbedd577f07f2ce297102cbe5fc476ac1d5ce32cdd4565f379ed68625c2bb63f3de3a51134afe190738c7bcee5a0acf80b071eafbb422709f36278adef5bc7)))
(br 156
(br 155
(pk 5 9 0x56c21f1337457dd0fb581a96bd7c1bbe8b)
(br 180
(pk 6 13 0x12db7bb9b1c809e9488d529f774db83f4b8a1826acf66238a1f984752c50c4dfd0df1bad2baacc1c222244f74b5ac63862907436944dfc5ef3f94937d0877d7)
(br 190
(br 174
(pk 6 13 0x5cb715d96e646755ee9b4c716fd428635f5598e848b0ac29fc4135d3e2e06f343093ee8f7ae9f374ddae6d1ee8b6b)
(br 177
(pk 6 13 0x598525bbe98e5b7c9d08294efdd42b32dae2c9f56677398f7c3d0a2c565714dd2710d72b87a2c42b39f11c9c7bc567fab3f)
(pk 7 18 0xab09f573ca102ed844cc842278ae33391600d2f7b091f43bf0f108b87d98513984664fe16f61aae65220c98f2d6a12f0f30aba907d2dd894a1328bbe2f1b35917b0425f1123e07c21eb8c4cae5f66142dc7c32263b0d1c992d2dd09787948984d177cbe2619750e1345ae3ab7725d9165a6d173f0783c8b2d27cd)))
(br 95
(pk 6 14 0x5e972cef387afeeacdec4c560798e3215c7035ecbbcddc3cd0917af8632e63a8a104975de1f0af66ff0c30fab25e843d7d662b13e14757977afe16b)
(br 102
(pk 2 2 0x4b57)
(br 82
(pk 3 5 0xc2f113115e5a3e97)
(br 85
(pk 7 13 0xbe775b8e70974f8be16cc723d9e2d0874dd25b1ef5de62ab07b2e8bbba06bc3c5593210fbe1c4f8791788977f344ef6e5b73688b275bbdb0c30fe6d1577c9974f92f6f36e9684bbfef)
(br 80
(pk 6 10 0x1e62d9f5a507ce41ef5d78a1bcf8417071ee45e207cb98b4a85ec07734c75593c37c425990eeafd70f)
(br 78
(pk 6 17 0x145b7c27b0c49b9a3296abc262f626f83b858cbbcb97eb8be1cd0cb977a2c24c62598f179919f4befa10f)
(br 175
(pk 6 18 0x17596e3caf4651d98e9f0773498be3d8ce6d1f1dc5cd7703e9fc5cd433916f7136944b7d6deea87b358d77973a9fcda5df5cf303414a62f3bac64bcef0f)
(pk 7 16 0x5b2ea2feea62bc2fc4424abb8e31978fa1f982e1fbabe3e87b9b6466b6e2dcc71665c8b55de9ac1c9f8659511ef121e0684035dc869ce8c4878f82e4224e9b1aefc459b6f8ecb72ef43070f8e41cb4ab32e276eee50cbefa843dfc2e32e9ce3dc3ef97838ab599757e685f8b761f984346687cb8529fc5793bcfe7341cd77977073364b2ff30f6d7b)))))))))))
(br 177
(br 190
(br 155
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 162
(br 182
(pk 6 11 0xbde6d1b7668925dd98b29ce64b4bdef853749c28acda7e6384e7ddd756e474a4da6396d7)
(pk 7 18 0x620ea713f54b3e97d709cf66b528e878c6bc4ed9b5c31ecd6206d9006c75bebce1ef4d88e98b6a92bde9e9b6f1d5eabfde1d2ceef077fdd039ba960eae3a5b291bc89a6b2dd571d25a97f1c65b7cdd08f7c23dd0fbeaf710c6471bddea2b0549f0f0aa91ef7fab07cc4a4499a3af38a06d3e2bba1b796c675eee9b4275d6dafbddd71ef559ba59c74da523defe2b3f))
(pk 1 1 0xf))))
(br 180
(br 162
(pk 7 15 0x2b9300cf9dd5633817b909744d3f5d8c31ef00b01b19fcf75c0aafd6293b88b3b8247b316e2dc5bb752edb723d58206631fc0cb7319f4636d29ae273ee50c750eb5e81bb9f85098fd6419f722dfec4dfcdc8fdbab24704318549c9bedf443f4d9d69655ee91c0e37c1fb69f40c742ad)
(pk 6 13 0x3b8cfef0a611f855ceeb9f16eb2ab5f73410b65b8fe6d1ee08f78cbe867067263dca51677ae0f83f0e75e9f7b9d567f1d34cf9f68b1fc7))
(br 162
(pk 7 18 0x5f021f2798a91b1c63f1ef10f11f84440fadf578b7233117b96f1f2def8f7fd9665bbf8ae7f5bee58b77a6965ec48cac2401d2a76176fb2f7a64f2f8474e5b825f663de96ddf592ecb72f98e3f6a56ea5a71ef7709c4a5b75114592cbcaf720fd8f496e7d3a486b13efadb96d)
(pk 7 15 0x2b91d78f3ba49de5e5bb687cfc3de6d31ce84e3e5deabdb804d26d1b4e5deb35bc012fdd5de0cd3adbd5f342f7a5b4a2b2d968f78aacc0b63de7f7bdb73fba566699f1ba6d1f7700a5ce0d74acd7cd26df4c20f99a31f6e3f8ad5df6e7c7))))
(br 180
(br 186
(pk 5 9 0x17b8a8384e0ba4c643513f42210fd984df66e5b6bd13373f6481a1d7)
(br 98
(pk 7 21 0x1b6e4bd2df6e7d0bd558eac8deeeda738b75e98e4df65b0db683627babde5ef6d3f18e6ebd8b748fac59991fef5487eb8d68974c6b30669dfba5bbd80baafb1e1a173436e7df31c63a2bc710f6edd09be968fe45b4287)
(br 171
(pk 3 4 0xf3266dc7)
(br 162
(br 169
(pk 5 12 0x3a13bf74b74ea23682cc704c61504cf6dc81129c4e0e6378dfdbac6f829b4c777)
(br 95
(pk 4 7 0x368e89b757c1982bf561b77)
(br 102
(pk 6 9 0x657a4b8e7b2ce09cc81873780cb778c4deb3a61b1d3f59dcd3c41a674f10c870eb8e5bb73eb7f)
(br 110
(pk 7 14 0xc97bb6efbf35ef31c3eaf7ceac6e5f63a63f4808d9eb059ec974cade480166fbde05d8c73ed9321c5b9ec9743df6124ba1efb1d34c0848e5ba32fb1e6ac1cb74c87c43c97b9f4743ab27b3e990b72d9b7270f28f57884fd6d8917aca4c8736e0ef182fe120617be205811bcfa0e1e36e5813e939b78b72c8991b36fe377)
(pk 6 11 0x169301c4fdbc6b709dc84b107db9dca2fe090742de99ff740f356e3e94c53bcc7f78115)))))
(pk 5 9 0xb73bfdeeee70a878efe709699dd6e1e79b08aafbce8b07)))))
(br 190
(br 193
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 162
(br 95
(pk 4 8 0x18f4abde177f5998e2fbe2b)
(br 186
(pk 6 11 0xc4744a5dab9fc9c5c37b81f0ebc1ecb927fae0b927f0fab0b9782c59ab872726318aee85)
(br 110
(br 104
(pk 3 6 0x9ac96e2427ba7d)
(br 161
(pk 7 13 0x3e9791c3e1e2de799f4b71fd645237b1f64748a73d5847222910de7d2f52f58f1ecb7b7214a37a3b5597bd39df4f264fb296383c7d2762649e3127f3291452c7770b647192ad29465398abaa50f4afc644f24f4893)
(br 84
(pk 0 0 0x0)
(br 201
(pk 6 13 0x6c4e72d9f6f42dd164c07ccd1b6e96dec2cbcdbc8ab8ce5b3edebec6c3d22279dc125cefbbe7)
(br 97
(br 88
(pk 5 9 0x25cfa51c6339eb6224fbc88698e8ee759d563a64ee27de846b38e8f97)
(pk 7 14 0x14fd1294b75ce116f63c7a65b879f47c9e08fd27d2dc7c9e942a3a193cd197912e0b734c973e94e93e8eedc1e4cb63ef7278d8f3a534a2be616e4794a4f19d63eb25bbd84716f4a9114465c96dd3cc3df47b0f8bde89cde9b1ce3ab1f7b7048f8e9f7b7f35e1a67d0e73a6db98cbc910d32f716eb22e2f24cae3f377))
(pk 6 13 0x3cc7774c98ebde5c3398e6c2db6e4e7d87c47ab2dc977be6b29cc0987d7b296ac9c3c1ddd7ddef489f4f6591d078eb6fe67d7f))))))
(br 102
(pk 0 0 0x0)
(br 115
(pk 7 17 0x11d9ed2ed79393bc3c8a57ec2ca40b149b48d78343adef2dd9fa7b1d258988c96e3756f187cc6eb2e05bf31d55acba97130fd7148b8991fa60a81ab2c4f5b4a799668cd9deb2c4068f1f18ba5663e4c623e05a5d87bb8bde9ab8bd587156d28cb7f7af58747c19a1d33b4ab2ea4d70f7f)
(pk 6 12 0x4c3e524f0e0f02eac74db9207c9194bb77138f30f9ff6e3a0d87c66eddb34ffa50987d719fc6cce5a4d717))))))
(pk 4 7 0x4e33ebe1e2e0f77))))
(br 155
(pk 6 13 0x1eb066e26709b2dff9969304d447e5a6f0d1c8ac43f36e90c9cf81506af4beaefa1351378262a1305f9c3fc7)
(br 174
(br 193
(pk 4 6 0xf392d31c9d206bcf84d2b3)
(br 159
(pk 3 4 0xc5a89b5e3)
(br 162
(pk 7 18 0x4a502461caf4b82e1f63ade18e48b6ee0b7248ef97cbd8e06ac26e3066f9812ddbb5c7e2329573b8986275d6c4f4cbc7918b80596ef3c587bd7ba6e817fb2dc3c9d191d39f11ba482c3ce274a47fb15718ab77396f8ea51ba48de1f4b793fd87f15c616e1ffb14c7f5df2f43ebeb33f31311e46378513b68da59970f9fa8c37b)
(pk 6 15 0xcfb9cb85d449a3b234fe2630d5c511d0980eb510fe9232931e23f0b979d3293181e091f48ff6e4318f19f05c8d3f8abbee10cb111f81e478976deae623f869f7b))))
(br 159
(pk 7 14 0xa8c8dd5de09a5917ba391d278ac1b844f8abfb6ebdb08644dd33785627fd8bedd59f0be9846f5917b0df4bf31855ef8f7edcda36b745f3e375eeada4397a4fb9b856661599f984b31f6906f291bddec7bb216f80e857cb3693e8ff6fe7)
(br 162
(br 195
(br 110
(br 182
(pk 5 11 0x12cbcdba5a4586ee44b0593b720e1ff593c152c489e4589172443c0fe7893fd82ad)
(br 183
(pk 5 9 0x219bc493a58643d0f1033b9ef462650c9e1e8b)
(br 194
(pk 6 16 0x11d6f30f43f5b66a7381b72099cedc9e42e5e4e96860b324f0c5b9463f2e4e24256eae05dfd8db91c93e8b3b6ebd23bcc4e26702e4f881995c6bdab)
(pk 7 14 0x271f0f00bb0a1fdde6e92f330d0f058199138385121fc4bccb97b74ca585b9f5912ded4a96173e96ff327fbc45bb758c3f590d1d824f5b729740b94a4e73186961bd65e697b905d8f26486249d2c4e2e8638f1fb07c0cfac4ce722b9d0fec3cb797873bd))))
(br 120
(br 169
(pk 5 8 0x4ea22e466deb84e4fdbb17f0acfc1e7f2dd88ac8cc66f)
(pk 7 16 0xfd78e40ec60e7ec0c1eb714b102f32ddf81c9d5cfa2e240d03f5964e9897981ee4fb17025e1e0b3202d44c6ab4fb7e5b8e42dcb67d2daf7a091c8e9d9030bdebee528253999cc4798ea56389de637b10f1f9868796f4b318e55c5ef49f0f4f77039173fe20f06fd85e7389dba515731bf8fc8fd60fa493d7b5674de7b91f))
(pk 7 14 0xb12ee7d9af32bacef5b10bdcb79de253ef5b1861b35b47ec6190d6e0bf4b7e7f391643a189dc885ce63e9f58f88b31c58c58b27d9a3ef5d58480b63a56a57addc627d79af7de153bb4a3f0f1cc95f84ede1a53cefd3e9c86b7873097762abbd)))
(br 183
(pk 6 11 0x2e863b8c8ee2f888be1ab96c5924747e7f52238268eef8112525f8d58263a27ce869f0977270584ad)
(pk 7 18 0x1dce5f11b9fb1c97b871badc990319c1c9ef1bb85ef3a6ddc4762e8f9bf7db6f79d5a60e7f3ce2d8187c1f6e15c33c6ae4e245e26f4774331ab9389fb9f05988905d00c1a4c36e3be6964724321c33e3f6f19ba3c8dd5f1e4c8ce45d93c0d1678ce47d8e9165af18b994bb1fbb8034e64fd60778eb4c4e3a2fc448cf3e2f812f29c40b1fab)))
(pk 6 13 0x74277c0d188157f303d5bb98af051267f2315e286392e12c41e0b9c74e9bb9889433bcfe10c4b899f277acb76fc1e72171e3e612dd7acc5e666bdab777b))))))))))))
(br 182
(br 180
(br 110
(pk 5 11 0x96d2d72d553f8db3ccfc4a85a50f7b7c8266d7196827d0fa84b3548b085ed2daf1)
(pk 7 15 0x12c475d6a850f7c712ea593d98d88b8e28e3b6ebbad5051bb7e63555a1b31b669fc0c888b6b87be814b76d39d0ca5ad08ab78d7e8b7f22648891134e71eef183d56c9f7aa9d30aa3c7559b1ec9ce5bc7421990efc18ddee6c7c849ac71a45a7b71c9ccdafd7d10d087dac1))
(br 159
(pk 7 15 0xf03ede0adb8ad447c3753ebf7bd787968115d507d8c98d087db759fe8a6deb2520a4eb44fab6e9f9f6f4d5d1f87e02bfe755fc331e025a37b752e8bd8bdf636047b88456067d5f16d71095e5d8f5cdd2815114b2be14a208f73f28b74fedf7f4d)
(br 177
(pk 7 16 0x4a796e61a5be10e60e7b3e53e9cec44a4793e2baf30a7fe473052b22cdcc4132ec97eb63ba373bac5f69d086e9ec496c7a27ad2742c29ce36030f9393c1fd63dcb74d1294911f2d1585b98f8949fc525a3fea2fdd1ec9ab2dd4e840cfbf5c6fb0abe5a37435c6eb1274bb423def45c6fb428bdb)
(br 183
(br 93
(pk 7 13 0x5fa693a7c8fca55ef86e887b6d9357d64bab819c4bab8f83e3a856884103b72141597370b9689ed8fc961466b8c9e422d0e7bd1b4d0e8965cdf0f5075f2bc4cd26d977357e8f)
(br 158
(pk 6 13 0x2fe23f7f547161e85295f5107c6e21364fea2e67eae32e3aa2fb6bf7b4288f90afe2ec8dbc708724f7b)
(br 110
(pk 6 11 0x1487c7c81f685592d3f836595b8b6d993a39a5c84b239c4259169855ee590e211c8aa7b2e1ca1b2592cfc8f99c437abb12a19fc5b7693813f)
(br 106
(pk 5 8 0xa5a5ef190b8a88bf5795536a2df89ed28d86673bc6150d9)
(pk 7 14 0x27e2963631145df23f2dee32063d13e4d7aae6e5e93c7a25431bd08753e2b1f8f55c5ed295e1489ef1ab839a942a21f23ebefd15c6ebd718bed8a2369761b3a846e4b0bf29bda57210adfd9ea049e851fba94af516903ac2db65f1127caad9610713c668dc25cff38b0b6c7e5c7caeb29659ea1d27c762eaa7b154e93f6c59638693d350ad)))))
(br 195
(br 158
(pk 6 12 0x1afc9df46ec21b864868cc293f994855b2246704f47c768f9f688aa36e6895fb67741b0485b745963bb54664f69)
(br 189
(pk 7 15 0x17b22f1e98dd92f19a096b74a27ebe2e3e0f8386e5c1e49c3e8491db734c8c8a7cb713cb544644fa084afe8a5bc9ec865b9035106717d1ffb0b9dafe87c0f7221db1b196fdcdbd)
(pk 7 15 0xb70341d455d7dba37589699512782ab815946fd9badb026fc95f77a137d0964b24341e9c62afd7c5173f82e2568c896822dc55f8cd7de0e4e26f99c41ff4a12c455f99ec9f7747d7c85d7e8ce7ddd0aed3756cf9e6157e24cd5916853718f74fa7e0dbec55f8a033edd1fd11f)))
(br 189
(br 190
(pk 6 10 0xdd083ebc511ffb00b9d917d9161e2e910eb12f5f51d81f5ea1175b5d86449ccb72f193d39ae3)
(br 185
(pk 5 8 0x338bdd554bdca27d19b88f8aa3e9768ed7b640bcf8f83e0ba0fb1be864498709a7ad)
(br 205
(pk 7 13 0x1f63f78cea4f8839d4c4178fcca42ef18fcf402c49bdd0fc75daeab4108b9b076fdd4c81b72250f37316eb72a20be7fa9b70a3d129f8b712ee547b4ea4275551f82a3642e22ec910cd05d59179f5a1b2c8cd9119a06641ce7f7f47e4f225bc8bb2441fb95103fb1f)
(pk 6 11 0x2f7a5b8981afb755d640319cfe97267f4f9f6d9a645e5a2af8f599c4f8cdbdde7ea171933711f))))
(br 190
(pk 6 12 0x1fd6ea113244071cd2bf17bbd60e372942488fa3af5d70f43d2f719336aaf16afd244ea5e2b2455c2befd819b88aaa0e637244af9fa3f555e27bf)
(br 185
(pk 7 18 0xa47a17c2f33a062f02527e2b5111770e218d7cbdd7aaba82d717afa900b33621457f2060a7e3d51ed097ca7c097c74d206ba12edc556c85eec23a48f49e0e57262e2bf6ac8e8f4fc5e362e0f3eb41e8ccefd8847e7f0b93dd4bcb4986cbe7c562124267f4f8927908cf10b8b53e17aa8b1fb7d)
(br 162
(pk 6 11 0x7a8d14829b5c7fd6e91de2059884f5eaa663f0566719a91ef6828178ecbec751d3261a9cef59d378c763b7daa828eb15927cfad)
(br 93
(pk 7 17 0x3e76e631e968bc8ad5d05ba3d3185261599317f122dd641ef8e8bc565a4ebe06b9b70729196e98c7a3aae33179f012d36e5bd57cdb8732dc6c6ea206be28fb0e777b8d8dc782b2efe3f1207999d078ac5e7c5e4e06be1)
(br 175
(pk 5 10 0x249c7982dd2d5f2f9676e9feae212c345bd73e56f75faa1415693fbf3aa23f)
(br 205
(pk 7 16 0x13e2e2b7a6aa4f8ad55d7131064e851598d798dff92fa91e87a7ea206d5413d5f29575718b7436dd7cea8b74c344d7d3e14651de2668e98eba9498c631ea88dfe43ac6f8047af98991fd5b20cd5eb2be2f5c65c375462663b0ad655474fc5eaeb205567d683de3fb)
(pk 7 12 0x756dc66aa9f0bcccb85ef8ac2f15970e6aa14175f3f884b16dc0dd432b77e2bfda7caa7f6fa7c29ba9cef18ce02c4a339319311554137646dc0998ac37643d245e28642a3b6dc86e21702b4cd)))))))))))))
(br 159
(br 194
(br 82
(pk 0 0 0x0)
(br 77
(pk 5 12 0x17dbf5534a5a8801d7047b9a7faa2f9367d57436aa7f7c9d)
(br 177
(pk 5 10 0x5f5efb05b275f593a6e9ed52a8f721360f1b275923690dacaac1)
(pk 7 16 0x19af5f01b9afeaca592cfeaf03316dd03dd9317c615f1ef7bd7c77869b1b7eea8a5af97d2ecd746eaba599d5036aa32b2f199a5ee91afaf7066a2c26ce41980fd8d82fd755b7796d2b652f7612ebaaecbd85b2f53fd2f8636ef2fdd0fef9f476b96f8d179ec3dbb5742f335497f62de4efb36467a178cd7558da6a1))))
(br 174
(br 77
(pk 5 12 0x1fd7c9f6fa89a457fe82ae944de6b01291ee967a222ae72334851d513f)
(pk 7 16 0x3d1466dd4ea20cfccdd5f0a037a7e6719ba48af9fd1e922296e2133d282dffd151a7d275f1f1fd35a8bc6299eb89d5c0d7dfd1eca84e2bd30325d35a5cf8274bbe843d452a336e9a5f3bb139197e5d506f7996ffe9f40c2821bd2a5a637c86409196850990aadf017cc6ffd1f9bcfa2178c4c18ed73e54a8d9))
(br 186
(pk 6 10 0x718cbd08bd131f4754757e84e3147ec75ba6b552f1e0e625d5c66bab2de4ea27b3387b1d0a5248becccfb1d2d2943bb)
(br 162
(br 180
(pk 6 14 0x3faadb7e5b647e318fcf4fa3ecff7dbf27513a2ddd4bb288f138fcdd378f474b6a9444cdd02d75d)
(pk 7 15 0x195a5eeab16f27077af7e3909d3c4f19f58673907fb2fabb7e5bc66f419d5c3fec324e195137aba273f01afbefac9ce27fad5bdf9fd7ad718f25eab7bfdc83e4b1e4c9eb9761e7af67daadbf1eb1ca5993d1eb0f9cee9f47e573a6e9f47e3aa496068a6864976adbd6338b26bc6c71ba977eb6b038673d067ae1e4e058388c09efad2ec3f950fc75693))
(pk 3 4 0xf61335826ed5)))))
(br 177
(br 174
(pk 7 14 0x5e0abf5c5bb6d85d503dbb56aa4eae8b0089dd62fb27827b24a2dd56bd7c4e46ddc41daec5ba7d0bd76cd4a31c67db6e8183a4985234bb1cc9eb92826d4a7bae5eab6dfad344fdb9563f12dd19a094b7335c3d7d4a1)
(br 190
(br 171
(pk 6 10 0x23949681496d9ae843f7419d7b7efb3a3f108788ec76e7f7d8f703fb50d0a4bd0a7cb57bf5)
(br 162
(br 101
(pk 5 10 0x10bb293fba9d5eb12948e626abb296e4647addab272d)
(pk 7 15 0x1ed1d8ce189b9e528abeaefa17e26dfa8fd5fd65f951e94821a1c67c55c7e627dea52255a559387fae45aacfc5e2dc39d1bdab25a7febb912d5d3d2718de99fcb6c8c652fa3e96929895df5787ee8f5d93e8ad9ffb567a82b748bc57cf59fc5e29ea542befd2d35593bcec57d481d719d6bb740e69744c9425dfad4d))
(pk 4 8 0xf5eddcfafa555c8b)))
(br 194
(pk 6 13 0x1ec1bb6694eea1b12795bab7db7237fba473720b175dd8c6f98c5faa37377fac324a26dfd717b11bd5a6a1)
(br 162
(br 180
(pk 6 11 0xef51f811eb74c6573faf81334ebda3a968a8d0f00bb19f51d5731fdafbe8b76cd6e84d34a71)
(pk 7 13 0x23b230f25431f85ee0e1fba55956b729272c8fb771f58152c0cb625fac4a86467a525bbf0f593eac9c8e538f69b35bbd8681765ee3ad72793cfa557c4e256baac9e7f72572d2f17f5375d43e7e2f754b273a5f2f03adc4be56f10a9503a5ad577d2c81627beb1d5f40ab46e97cb75f58ed727250bd8bafac4a32572b4fa94d))
(pk 6 14 0x29db9341c7d768e9336eae6e04d3df60d6ec2223325d22a56efe49f3e950f47b1cfcd747476bdb7286fb27f0d5099b8f)))))
(br 180
(br 186
(pk 5 12 0x1844fd22a551f9244a5f624451f559b67b137db7e6301af5f6319fc087d5bea1)
(br 162
(br 93
(pk 6 14 0x4d2cde20d3576258cb5a28273ab267b46df1d257a8f7ba31bea252957f04db96ed59969b1d5d1a08ed126f626e44d7196eef2ddf68dbd)
(br 183
(pk 7 18 0x7508ffd1afeba548e520fd47ba55d6a23edeb1378c8e95fea8839341051d26a880a2cc6f5af968394e25f2f820ea215fc6fc2a8b123948da57aaeb31af92a1b4af51f8e31ea8d914938f54429d0ff44a41de35506fad77f5340cfeaded)
(pk 6 16 0xaeae7289bc11df60edcff585df6eaae94ad896feeb0fdbab4be52bad55bb880fb6271478c4d2cd83c9177f65247d2f50c84fec8edf857f11cc5bff4c4cb4f6136e7ec1)))
(pk 6 13 0x570fbe42cfa95552a8256fc175e39f225bcc5ae6f19330a8998ca1827d86df6c5e61b7cbcd44cd234975f6fa086606a8f1f)))
(br 183
(br 93
(br 101
(pk 5 9 0x17cb852b64ebdea22e243fa7f0bb274d421b8b6add7)
(pk 7 19 0x712b6c592edb261b0c9799b6c2e9f278a8803d48d5d2dbf6e62408da53f931a62b6d97f931916242ab9b84f22eac6e3f09f718c83aca54adfd95ef46c1b4ec4bc7f5da7c518b9cd329050ea29531abacad17372fb2bde81874cd3035a05ec3f2b65c64c4fb93f818a01cb56d6814d42134bbe4b2c24d5bbe4fa892ab9f502c2be62b9b6d7cbafd348f))
(br 158
(pk 7 18 0x1e36e4ebb7567b51077f430d0e60689e9473f6f1b6d44a41ec82aafedc5c725e03d5e3ab21ade17ff55d1f8ebc62a894448ae361a39768e931285db776bad52129c71603af09fb13db04c4b6f151c23e17f0d4a542aa458937)
(br 190
(br 184
(pk 6 13 0x1b94f8982a7c4fd84eac147eea391daec6c3a3f7f4df8e498df68bc7f544ab897db92d2f78ceaad0d7648988727d1d8c971f)
(br 104
(pk 6 13 0x1f60d55575c6befe95b7f5d564a4ea110b15717d0d9251229f10af224cc4b85d7c67123d0d9bcb)
(br 171
(pk 6 14 0x18955787fbe5e3d1d51027ed3225eabe3d3f8a276d58abf897cbc49daed08ae521ee66af9f11cbe3c9955a1d63a192fbfd769f2a9597)
(pk 7 17 0x131ed5839384a3fa25f2e2ac1c9f11f81c9d8b9cbc8b290dd74a9d31755eabfd262379394baaa88b3ad5af1e9d28874ea9712cd00e26a9403acb88f5d2b7f4abac563737c2bf86de32548e6414653f7a53d44727644251133af90705d5626364d6fd083d96137))))
(br 194
(pk 5 10 0x620bd91ff686cc6a8284d207b2e1cd57da3685358573)
(br 156
(pk 7 15 0x2f167164d61c40697ce72e301b8b26cafc594e73c91d084a62d849a139f6acce73fa19c9bf32bf2662ea751f2f067ab27748f4e8297bd89cc6ea0697a6a107f7cb4bcd28de75441a764297f5ae246a9b28ba48dd42e8afc9a74f90ba100d26aa432bf0761b667c5e7b83ab21f43bf)
(br 162
(br 185
(pk 6 13 0x2f22644992eb6681ec1d6bded593d9c8645b349bc7bf0dff51faff4818f5e321a89fc5ceea512bf1e40dfd1d59dfa5dee4521554740a88287d68bcf86c6227b6190f720d)
(br 195
(pk 5 11 0x8795f2d1f99512fde864d9181c51fc6f17e23159ee7555a3f939112f1fdfed)
(pk 7 13 0xed0298d7d3ba6d4a17c725d5ffaeb5427ac86652ff4fe86cbf7e331e41f33d4279b0fd761e448e52eccf567534aeaada196ced3d2d17968de1f273b4a4b5e7eb567f3a31ac8cd0fa19390faade238c2e7c4cfe465c32df851e91cdfb52938f247ed098f9da2edfadab3b4c6a71)))
(pk 7 12 0x2ba7c1cab5fa753e4e8f47ea2665d733fac42573ab5519a89a5191fa88e9d5896be5563a4cbd9118fd44b9a88ccdfd913af791de361c498f1cf926682a1874989e4a3f066aaf11f97be2fd19d88ccc5d564e93026f5332e24289eaa433341360e3b5f7d22333098ac0baaf0b3ebe0d)))))))
(br 81
(br 171
(br 88
(pk 5 11 0x7f41721ea46fbd7cd389d476a83c297d08eaa89ae89aeaaa5247bf)
(br 119
(pk 5 8 0x43279f3188e1ef6c4f1420cc997570cceac44f6471a12b)
(br 95
(pk 5 17 0xb759d75c68cc8c0c6985f34321f5290f2a975908e862e950bd4d23bb7)
(br 101
(pk 7 14 0xd28f5d426db8946e49894678b6d971d4b43f42e2d09b71eaf909689aa6dc0cae86abd45eb67cbe43e7156145db75e2ac71aabe4bb6e528ef127033499a06457237ea1bc6252e144aba3b294d)
(br 89
(pk 4 7 0x39de981b720e727035ef23f359)
(br 83
(pk 5 12 0x18597af9697c4993e14cc48ab3a6371734d7d75a1095c5ae7d57dfd1e7d)
(br 93
(pk 5 12 0x2e42d29497bce9a3474ce329338b42a1a2b0b7128ac8e3379972f21268856f5)
(br 158
(pk 6 12 0x2e61c667f32909fab0a37f92179a5557a89e0d2aa2519de3ab17c59bb216e2543f3297b)
(br 186
(pk 5 11 0x14330a52aaaf5e2c5bc1c5d552bb62e3c5b6ead098b25ea10f518d1d890b893ad)
(br 100
(pk 2 3 0x189797)
(pk 7 16 0x501e456bc65ca7cc3e57bcc63351ab4e98e329f3338b72106991dd2c2eba5456462814666c84369a21f5990b50852374a55e77c85fe621372d62ab4d05bb228637f24f7e935cc136b9182ba48d89496d76842445251224f6cbf4131b6dae65fe52a53b7ea0f4d7e85ea74cc7a523aaca8bef4c8e84be5fcc04cb7628fa9ecbfc9f242aa6312157c9d6d9)))))))))))
(pk 7 19 0x26bd0ab98fefa8ba9b2d2383b7e0d86c65fd07158aa87f5173a8b778cded836f4bd48cda69ec3c7fd626cff7c31fe9fef8eba8c5d9b978d36f4b509793189afb6c9f12ada6ae61e0f0e15a8a583bd8663695574c56ae32385a24564cfe4b1bf5869e2dcaf5342af1132951c60ea2bd2d0346afbda17d43))
(br 171
(br 93
(br 173
(pk 6 14 0xc2c844a142f5b908cd1f9ed476e2b02b6d97515b8df92bec7b19bb6eadd4388ab1ef8a88cd1fa1a0fb986ec769f7542b9a689f3dd64a49)
(br 101
(pk 6 14 0x36ebf578cafb6d64b4b9ba84b2bedf9685122f619f4d09e9f19592e423acfa6fd85c85bb5d027cd793d7)
(br 158
(pk 6 13 0x516eba8264f1caf7debedb2e13799e7d5ba3f1e821782b7b984b896e67c0a7b34e28d042f7e77c79fcaf8fc11efd945f6379518def28b77e4c7cc6ebf5d)
(br 110
(pk 6 10 0x32b2c2c9e27262ba2db2489afdf7f98c932e15b61a54e38c67268c88b8ce4f56dbf983a1)
(br 186
(pk 6 14 0xea3f7dea266db2d2e14bc17330b57985824f117afd1774dcc49ba6e9dcf4fdaec677d82f88f44ed807a8e35765a33a6a1)
(br 95
(pk 4 8 0xb48ef3b75642a889)
(br 162
(pk 6 16 0x1bac5d46228c893f8bd760fb5c6dbd58e32389c9711e8add0202fe2725ec0ae3b6bf2505128ac7f230a2b7bf594445dc48ded5fec049894d)
(pk 7 15 0xb58b74985c60d5699308fd5fcb7e55c644b72d1eba5732b96a6af09a5e4ccb6c95047ea5a3773f7e4b82dc24f8817ed3c24fb7ea0807ab755a7564c62337db6cb85325919aea25746178e3db9698498ceb249b))))))))
(br 75
(br 97
(br 71
(pk 4 10 0x11c6f90add012f124615f238f0a3b2d)
(pk 7 14 0x4623425b8997dfdb70aa7ac2ecb4fe5cf187272f810bf25364172d0a5ef049979230a66240429589f24b73fd5c219c1dee0b6c2e105fbc4f12013bdcd91d536e22edef5cc9c07d3c28ecab67e4a478a42e523be35e9380fde78c49391851091df118f5cd7b560c89295e1556462d0217e416e5c099bf2e71a49c695fc2d2d5f3))
(br 101
(pk 6 11 0xa484aabfa5272f93f989d4450157afe1bde377cc71a894af93d709a7de65d6452a3b7)
(pk 7 19 0x210860d7a5ebda104d200c66ab05e6863dca449eaf23018d28782693185b2593f02939eacedca4d8559ebcc12923df846243ec8fc57540eb44ad91f87fb37cb44d74f4c8e17afd3487f990d244221aa4f9b09cd930b94ab98d68fe486db60e247d9309fd5e4c64763cfe26cd7774b2dbd1)))
(br 158
(pk 7 16 0x1479b112ab9b75b704f4ab511705e2cd945e63d0f47ea2dc9b751f35cc15ffb2f94a55736327c05bab6e24d98b6e3dfb13e071f31bfc812d1749f3e6ddc51a24c6db84682ddc4f57c7ef6516e9737529514ab6efed58dce998d7c76ba04fc5fd047e3a7a5f75f90b93baf9d5)
(br 88
(pk 5 10 0x2b55f5863d7ec74675f260a0b5d2311edd7c7ea22bbf6aa7462a5238abf8a1)
(br 156
(pk 6 15 0x3aa88e919b3a8a1b7a575ae3a5cc61734a55e1a14d89df0eba85c4b4561d48d7c9b6cbfc819c344a3f367b847b65a1457bf)
(br 110
(pk 6 14 0x1093cc4149e3ac4df9968b849e9b11df32d07320e319fccb498fc79a5ce84db3a609231cd7bcd8be95758e49e272a6da344a391fa90b89f9)
(br 86
(pk 4 7 0x510703717f41b51dd159496d7)
(br 94
(pk 5 9 0x7514644d1a24ebb75509e4da52dc45dbde4789e69fdba89397)
(br 90
(pk 4 7 0x42eaf7bc8d2b858852a3aeba5)
(br 70
(pk 7 14 0x4e238cde32446abb6e06f4e5ce55bcfa97333932acea4f1e91cdbc2c50c7a55c7a9adb2393053a12fe95a101a5e51adba89b07a6d46b8e9705d5ffac4058853d1d321b216336da3)
(pk 7 14 0x1e31992eac354464ea78efd269b719ee64c4e5b89c940dfd6dcd2f18a28e167f5b71f8a3162a55126825addee716a89e9edc7a616ea5a434a71ab1fd472df32eb5178dd316bfa75085599d44ea719312971739906762d73279325287a0bb320d5ef13e320aeb4691b6c76b97)))))))))))
(br 93
(br 162
(br 195
(pk 7 14 0x6eab9b603539c53f81816e42e7f0303eb32a20cf54a3d0f44a6c643c0a37ec17799912ab64f7db1515902b47de21bead5c5bbec95255add037a552878d85c9c9a0e3c9641ce5eb323edb647129fcbdedf)
(pk 7 14 0x2523971a730e458d988512462f56ef8e96997ad3e2f93e4a9e3239016747ff64f87ee4c40bbd09c5db353e64df9bf5ee338b756c37bf5748bb4f97c5fe9577cd44ff896ae3266fcbc6fd6dc8dc936d8db1bd4d))
(pk 5 12 0xf5f30d4a56fcc4bdd8685648916db32ad96e4c155d7c4c8b62df89bd0f0787ab))
(br 156
(pk 6 16 0xf6bf4489934d97cc555f25a3a130afcb834a5cd857e8759544ef8ed71e9908fb69f62265b5b098f5cc2585be2e424d365f5a277a0b49a10f0e15b73bf)
(br 173
(pk 5 9 0x3ca8edb721b25135e319f1133131ea3ab4dcbc7bf)
(br 181
(pk 7 14 0xdb78c73fd120abe1f949bc9c49fd5f1f9ec14f1d449391ff47e2dc4826c04f446635f3a973c64e2fe616e09e94e2123f5a05c40ba234aae27e9fef8b968f43fdf1e85512ddb3a7f40a5a55e6360f39070736fc720e4f88f434d693)
(pk 7 17 0x949e1e26db017e3369f56c0ce6c363a2dec5d8913d7f8b08ec4743f6b69f122e37b64d2fba9344b1526ebfa5b9b65ba58fd88b8523363a7a64feba8e44c9a4f0e01aae339164c9cc793d80bd319deb78cd8e86c26320ab8386c2637e69a53d77e1d1b7ac9e26172789d738f19b33895c2faad))))))))))))))))))
(vacT 96))))))))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, true)] (rootF 4) :=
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
(vacF 105)
(brp 99
(vacF 99)
(brp 96
(vacF 96)
(brp 121
(up (br 195
(br 183
(pk 7 16 0x96c4134bdc6db706dce42d7907327278b9eb142550127a7df65cc614191bf22c4c87273b81c9f76035f13ea9b0283b761b93284496ef9b9a6c8652cee5a2a9dcd237b2e903365fc7)
(br 189
(br 174
(pk 7 18 0xfb76934658aba4b6dde8961daf81140c896f734c894eebdae15549a5c8fef86485bb7fee9b9a4da609e496e77198496e6927e895916d3b221192f7126713826f6c8a19dbbb78184a1293c16ebb46697b899f1f)
(br 173
(pk 6 13 0x18937fdb92549e28c8eda171ec97853f76c6f74fa11f00d719f8057dfe0dc79bedd03dce86c89252cb8e07f7e48b76c62e07ecade0bd971f741fdb77)
(br 180
(pk 4 6 0x2c817692ce39483bb2edff)
(br 181
(pk 5 14 0x2ed3cb719087fc64b703e38c47f8c96e14adb9e91de609a4ff2de281d91f)
(br 184
(pk 5 13 0xb508c49a2e5e09697e461facdf748034bcbf6afd08a233bed80e2fc4adc93a1179f)
(pk 7 15 0x1b69f0adf8f50b741dcd1bab296846e3307e386455d2fff0c919ee0684f3e57230a5bfe84483cd9769385dc824bdcc67d0ed96e3778f7ff0976b7793b0d0bb90cd7b96fbf0bf0bfff072f8c8ae32fc7f9faf76e7b4947c324f09cce6440db627dc8bf65b64a5913ba3e056fcfffed4adcb9bc777))))))
(br 159
(br 182
(pk 6 11 0x10327421bdd87cfb19ad2cb6dcaa041dd9154b2aa0956f97284d2fe1b2f1787c9e05b759142dc7316e3e27faf0d7f856dd592f3fcbd493993f)
(br 166
(pk 5 15 0x1234bb076b3bcc0ec5b23f0c9b2f2d028a521adbc2ff6e5e5a7a1b1cc1ed7349697cb)
(pk 7 18 0x7d972323f2d2f6e8fa7d7a0a3c94968fcbf7e1fb74e4fb4f09dbbbbd39d2d7bbb2c9697a58b96e96978f93c152f767a842119d7372a51e45bf48a6f5b9a331699b38cd3e3e0a2ce19d7b6412d5f4e055fb2b786cf7a4f1efd96a73a5b74bcf7360dafa1258fb1cdb39b19139aab74bf77d72de8b)))
(br 87
(br 166
(pk 5 12 0xc8a31fd7318f718d48a4f3ae4e84ee7f010e6332de16993c5055fed)
(br 174
(pk 7 15 0x3747a520eebb12797c425ba3bae3d125737460116f5b8deb95d8a13b9915d1a56a9a563da11d51b9daaec7ac4a40c6664ee7e173b93da4014e7429cd2bf466370177192de4f1411a738e4ccb859f)
(pk 7 13 0x17c0d1ffac665f770cfb43d292f91deda7cef5cfe1e8907695aa3f13ca57d2a3f3bb181d9b7818a52f89c0db7876b38a5f15d1cc919725f0cb6f79cee85dd5052fc160bb1be471ef6a1)))
(pk 7 14 0x2140de62ce32e94a2e9682f48e30cdef9e2dc8b3a2e8b7c50c2e253e333dc330a62f3035d98bbd2bbdcbb9f8eedbde98189ae8240b72067a0b07e3d5a07f8dfbc84eb196d81ad9f018bd2eafd3a4b7db2796f6e451785fcdb7430b9eeff1a63315c0c9c53d3a55d1a6f3c7efed)))))
(br 183
(br 159
(pk 7 21 0x393c4f2695a10f0add7293f89ede2ba1749e87cb0fb6edb3afb4a28e83b1e8fca64bb4aaa9183bae84098e65bc9b5c7b9b39aad8ac7ea6c84c0cfbf260a9e53420730327937347b879bdb83c1b235f0fb217e561bdba145852bc84670f9f1b3ac878bf6ec9a845e1f3e726ec8408756aac1e40db978f762fc52828f4a4b4fcbc78c53f9e33f4d77)
(br 180
(pk 7 17 0x1a10f34a74cfe6dc29fc869395b5ef3fd70426ad853ff50f27d898d30a09e9b7054e78c4eb8aadbabd593d772a07a163c8760fdd55cff7d48388759b1323b72952f8843cf2dcb699357e86c9f537b20f1f3c61e0e91)
(br 161
(pk 4 7 0x3142b8c42f193cf59493f7efb29d9)
(br 189
(br 222
(pk 5 9 0x5b1916fc36136e7a991279b381a9ced9bf78b11a2bf23edd9)
(br 213
(pk 7 11 0x165dc7b8e47ad0efcc5a7884bc9e8b10848cd78cda66f7128f971a7ed81fb2375c60eedbc62f8978f1bf17ec90ded425b07c210fed32c96f2504b643f39f164d2528957af186e8b278bed9b)
(pk 7 14 0x74b7edb190f1b9269ddbfeb6478ec9646cb82893c6bf65dc2afcbc4cee3ef3d3b80b6d31caf72fc2f488bed8f1f09a26f8e5298aa8c8d85fdf0dbc645a7383b386c783c9df1603d9d0eb6fdb4cce1904d39f166cad8cb69effa92a2e3d239dc9edf8262e9cf8b366dce98ac3b0b8d9f166c361b4d6d33b8bfdff517bd464246e6c8fb66ce11768efa87d868ce9ce27edfde7ea1)))
(br 187
(pk 6 12 0x84fd7e93dd2315eed9797de1716bf47c755f1f1e117b604a65760593c8e11c52fcfb23eda709f8b1f94ddc1d0a3c875b69cee857eaf949b084f47d9)
(br 182
(pk 7 14 0x6943c08a27c52702db949d1589f2d291ebc67711f794f8db9027e190c9d2e158327710a840f1fba8b90b11f0185cfd2d883e6e7ea369a09624d86135b9d88fa7f685fa6cd32786424161e15085dbf05366fc98aba55733d4264bb29916364d424f2d823a1bea57a1feb884515b7e1dd9)
(br 158
(pk 1 1 0x2f)
(br 196
(pk 4 7 0xed29a1978db43278dc09b1f)
(br 171
(pk 7 14 0x27d08f5f78fc5a3f2e0abcabbef74e21d34968ac5e42244ff95293e1cdda844bc7e9e24f86e6c510922fbcfccd1b611df64d15b69c0aabd40d70160d31a13c64aa30764f1b8149ce093ea6cead9d55dad2ab9fef94d9)
(pk 7 16 0x3ab12dd7603270b3e055f4b060bd26e4f84fea13416db3197bece3389e2ff647266d9398b804eaa81d701635f2389f2a6c13a6f5138fd5c0cade83a9faed298d489abe5226823f57134c5def1f9d0794fe177b66436db1b64d22db95ea113be0a36db170b8db724fa80da7ea8449e87a3f132374bef1591e59bd9))))))))))
(br 81
(br 171
(br 87
(pk 7 12 0xf1e2aa3d03b3f972d23fcab199b086a8f04357d30abdcf42eaa2e59163e7d42b62bc9d33f9737c27eabeae8d3021d2dfae53f5e35faae2972631e6aebf7aafd5363f9509c5175547)
(pk 7 14 0x3a6f9a713f8a48cd27e3d1a4497b123d71d28d5b8bccc466316e26b8ac6779488aaaedb3f93b6ec43667d448db26ae75ca49c61b5f103551782e93d551a06dceb67cae2b07e5aaa4e7f62dbbb973ae6df7236f5fa69ba40d6f9f141469ae5de2e2f2b118af6e34c178ba1606b43cf43f7491d5d1a6f3c7ef))
(pk 7 15 0x3fcbd2df671dd2c4cff5ef51f8797c536df9e33fc7fe96f98f760a0ed0eb0bd5320487e94c6aa3f0b7c0a0baaa2e65e32780bdbea6c622b11abf5177e1778c1db1094db7f7a848e69))
(br 76
(br 69
(pk 6 11 0x10643c4fd37d45e449b3a78f7e0e4fe478b78cb7fb0649748f7c56dd372c88db23b95b6ef19e81e64a4e97bd2aadb746f5f5bc743)
(br 159
(pk 6 13 0x967d94dbf17bd626df8b29feeac1d084a82be535cd3a594979b07a0af8ac6fcbd0d58f729458644d17e593f4217e533fbcc134898797bb87edd259ead)
(br 87
(br 171
(pk 7 17 0xb9083cee441a2f25fef5fa07aad1d6bf448a52f7367a3f88f4a1efbc1e773f89bdf317eedc3dc0fab1ee249cd91cf4fe3f953abed898c75824db1232cfa503ceede119bdba548e6dcfc1cea3f7de247ec859fd5d23a9be694423c7efbc49d3e60ed7cea46dd132b545b91c4c6631be460ec7aaa84ac6978c951defa12541d8f63)
(pk 6 13 0x5ca48e1723930161cdb633bc66c0ef18bfdf89de30e62637bb725bfd88e36df8ce7505de9d4175de43cd91d54ffe6951f83df37))
(pk 5 11 0x34813d5745abe04fc2edb55af2561f8adba848ba5a52011e8fcbb4a525aaafbfcf1))))
(br 189
(br 187
(pk 7 14 0xd9cd5fb755d8b1f020cabaf38dec57b7cf5abb0462c7c8b01377aaa91cc847dbbd17bbfc8b27af6fece840ff8c1f4f816ff574efb6c59a57e8c8f04de302c978b421f5e86e0dd0d764e69fdb3667e8989e7c8b191bcff1b27302d3fb6dd8c6fabba8162d7e80dd67c7c91fb)
(br 181
(pk 7 18 0xea9614c35bf0f26ff37c89ddfe2e9ce1dd3db91bdd3999c8e4a91664b2330dc8161411fd94e965fc7032440f554281a796f377995f1701bbd91f03225b79391d1d87d0a7ec9b18ca495be94a1994bd73e14ea910a5b92dff55e39797e138775719644267cb72440c7eced83f3f82bedb4f85086f96aaf1c91dd84864b704d27f3a899f246fd)
(br 174
(br 87
(br 103
(pk 7 15 0x4d6d9d245cec2c989adb462313be690f15d082f18d2a34f87fad5478c127066ba5879b87af381198bddb75f03e9aba1e3e033e5f52ab2a135096f12c4d081322dc844c7c1ba16de692734fedbd6f18a3ba5afd0adbbd)
(pk 7 17 0x7c4c324d3b9704c7c6508328410c9d0f226d20dbc7c643b55f32be94d204511c3e34a0508b73c8fc1b9aaeb6fbe0b89bb915fa3dc7cce0f29f1980b764d6da103fa5269bd70c88e3e0ec5551fca8676ce05b6c3fe33c6049d8b2697dba3a6e6f04cd5fd769f5f1ff5826dfa3e422177376729603ec8ffbd6474607245816859103dbbd))
(pk 5 9 0x19d8b03029716bf40cbdc46d9c5c3c0ebbfbc2df8b275faf197b81899f))
(br 180
(pk 7 15 0x12ec052161d917bf7a6950fedca3df17b893fcc678d7b8eff746323b7e08d9fa9a55f03e3055f037b54697c6db0711c1dbf04077eba843c27c6f155c0ad6e8e4ad9dc08dff8db94baa5f25e2cc8b740ad421fc7)
(br 190
(pk 7 17 0x27238a3f8f72b1232e96f2dc7f886478d7b5dbd6264e77d3e07967e9962deb1327302ef867776704c91bedd16fb3aa9b92e8dd4201d7170c58fd0df34918bd7648a38e8dd11f8c429d91c4246b98df1dae8d9c7772073e3e31190315ffd54ff9f0a3c91a1079222e9f37d9fad9)
(br 173
(pk 7 15 0x849add2aafb7e6e8648dbf2927c4476feaa11bf43c70dd549748e9abf6c8555c8d91d22e97dd246062f641f5425687bbcd797e0b7eba88e4278c9a15e6670672b4d911bdcb7ae44f58775c8a68fdba525fd9c45f2f244bf190f391f)
(br 182
(pk 6 11 0x4afd0640db9c5acd0fc4fe60605aafde03b1f070cb7e9601df97e4f426ce5c0f7163e3ec97181bc55bfe1fc70188e371721b20fac9ff8e38eb23e5698ce4cc896e373f4d)
(br 184
(pk 6 11 0x9cdf91de327371eca14fafd5c6591c80d3101ad9ecb8e5f85fc6cb8e8c5e4a11781a3cae325d9f1f)
(br 171
(br 186
(pk 6 13 0x7ef32d3183375e916f3365c7ff5514b8ebc332d71cbc4fde217de241306c8cc1a2118edd3c912d1442c58f)
(br 78
(pk 6 12 0x1971c0a05885d799ae396930b9b3df235571cbce47b8b78c93abb245b9030b87b672355b20d38fbf)
(pk 7 15 0x421319ff2544c3db382196e6f85c4db396ebe520d13d7c0d8c6fd087d50bafb12382fc4c215c89b97b8ce063fd9d34ea475faaa1e6427a117fbfad307eaa1e5f935678e1b75e4711d5cc616cb8e4c647bb7e9102f8d92d71c4ee3991fe1cd557eb7365c7df85cf73fd8b6e42e4d2f7b2488343ebb)))
(pk 7 13 0xb71341d917bf2381db15e4c695f18dc4eff6dc2dfff645a27e9165f87f1d7e80afab8b91c6bf4743ac7adf832faba545fa9d57d48a438281da609df6eb9a2ba596f737ff7e570a9753eaa1e6e02a14b2f2d88ed0d5135bab478c9cf7e264eaab70fe399))))))))))
(br 159
(br 87
(br 174
(pk 7 18 0x214a8dd540a35ba691d0b74a83bb298b38851a03fe98b4cbbdd2bde0f9826dd8cbc6096c6eaa192dce85118fc2ba44c6ec9aa96eb7dfae06fddd734851f8dd3e26131eee78d7a953c63fbe967b8211dae653e9534a9)
(pk 7 16 0x118a3a0e64ea61d31d2dbccc2c3b29fb074fce335b3ab8a3ac605f305be2fddc192996d85ee8dbce98a521a3a967a273f0e8ce4d4b07edd8d0763a3763a648e5939a5cd530f8aed2a2c289c3b29fbff04d393d1a3af181f0b1e3b8ae8d0332464f6dc9c149e07cd2a3f1d18c3b0393c9c022947d2c74f50d5))
(br 89
(pk 7 17 0x1c501aa532f292a94c261e27d34977315789c7e5b92cb7ae1dc4cb7f3291f94da5424f852222fd8cd2d55bb78fe11ede324357781b6fcbc10f3305fa113eec52d1b84e2b740d504d775b9dbde07962dc145f816ec06a8edef21bf65b34a3b97bca47e150bfd5569a48c145b8ce4d17e84bde4348d2ea96cac16ed297547e5315c84b7033396cf4c5b29edfb7)
(br 127
(pk 5 9 0xde5bc633ff99e62d8b4bc53fbb8fe5aa4323cae2b6335c5bbde7f3dc1edcb9bb7)
(br 82
(pk 4 10 0x16e59cee3dc08eeceb1eeb55cedb938bc7bd5)
(pk 7 16 0x1bb191ee2fef78cd56c3354fef3156f811ffbf190cdddbbab85f5c66a68a09db7b9a261e2fc9b7bddc7b8533290cc0836bbc2af97bfd7302a15f7fedf5c2f6eafede0a1985dbebbb9febe5ea4fc5e691fab948b65de6ed5c2df7bde319a59c168ba6de7e0e2d8a6f1febfb78cd0f027f97c5bace6d5ce7e2ba137850528d59c669f8ed53ed54b7816e4b7b7)))))
(br 87
(br 174
(br 186
(pk 6 17 0x17e8b99ceeceb623378c773973b93bc608fcbf5a474ff3c6ff07a93cff278aaa052f9aa8f)
(br 190
(pk 6 19 0x1559fa33a3b5fa48812bce1acfd216238dd25248d71fdf1d348d3d4421bab72e5ee26bb2447b99131089cb7d7192445)
(br 180
(pk 5 15 0x95fbfe5b814a82e2cff12d76488cc3cf2010fc48f7af592a6cf7af5abd5)
(br 103
(pk 6 14 0xc2d082e96ee9f31e608bf4bbfc3b34930dde6c4500b4d6eaf72faf79d0b762dfe2955d8cd7a42770a059917a657ea954d25ebbaf8f)
(pk 7 21 0x17a519c9a2dc4a336719d2e75d64eb91749f1f305c4c4ee876098dc744d73d057277dba47e60ecfbc8c49ef48ff2dc86ba909890b712bf44fccb38debca88c3b90f993849e82be956317ec68e8294bdc6e3a7ac57a644e3a371e1d0259cfc043c8da4427762d7e8849a640ed2a3ea83f466abbec2648817d9a5357e838de608dddc5)))))
(br 83
(pk 6 13 0x2e427734bd4951ebef1d69410117aa25411d6311aab2a7729be3672fc67129ddbb6259c06a98d7c78ee1e420b)
(br 90
(pk 6 15 0x9f420596e46fbc7e5c49b781211e6e814f34a7f3485c3dd3d43b118148cf40fd17eadd3bd76dcc68405d5d2dbb747f983c08ffb7be07a87a91c4919fcdd1e3f5f95)
(br 181
(pk 6 12 0x2fd79f53cc131826055cbdf291d47adb2e24b387ca82e4f29be3310828e0f7572e4f13d8ceb7ca713fc1ec48e31eb5cb94857ae7cae3b96e47049cbf8b4a91)
(br 97
(pk 7 14 0x2be130cc0d325bbd63f2e62c64f1c5d13d8bcfd067ff27895e33c68babe7578d7c52bb91f5d7659d0817eabe85e30c6f1a1f597c942e52be63cfd2476cff57171d3fc5c13fc5d1cff3a8cc2fb3e2c4a47f39f05c7e5f9673a6dd5f0112df91fcc57eabe6eee17138becebe3c176e8eba87652476f3b164df3bd)
(pk 6 17 0x19bc62bb62d3e848c675c4e27ffafd144eff59c32dd81419f5ee23392b8cc849413eed7076ed7c98095d08bbb9bb7f010add573f00af7fce98569))))))
(br 97
(pk 6 11 0x748ad5d290f1acd2e533e6dd5d29fbd7a074673eae976dd5d8a7e976def43d29bc9f8089db4cbc7ebca453e520ceb3debeff3)
(pk 7 16 0x117010adbde73e249101694c6696de3dca51757829096e24d84217bcc56e745d9faa038aaaddfbcdbca41d5408b81ad17cd263489689c08cc5e7c5bdc093aabb8bfdedb949d0bd7d544fde7f16857f7a2e97972f43d55235f123a17efdb8fbd6e33215219de4fc6dc74a47a6624b456bf5d))))))))))
(vacT 121)))))))))))
(vacT 131))))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

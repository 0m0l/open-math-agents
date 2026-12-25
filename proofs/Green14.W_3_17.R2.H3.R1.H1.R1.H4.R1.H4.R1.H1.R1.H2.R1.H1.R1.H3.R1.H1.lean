import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1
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

private def cellTable : Nat := 0x4002ba001990006334ad24003420006e689a18005e9a067cd1b3d0009e33ace1a666e001230004e800784003c8cbb2d000fd8000c99464ccab2500034322c84000f2001e66398d8001f98c62cc7b14661898006118861e0017461985332c219a60e000cd00099302c04002b2000cb000cb2fabe17e5ee000f45e9792febc1825de0009b000462eaba40036cb9ae5000502e2b840015cb7add000a02dab6400346000a65a9698006d400120b3acd000e42cab240010cb1ac5000752c2b016857e000dc5795d2d6ae40019e0016f000048000395855e000350010b2aaaa15654e0021f001132a2a84004420021a5394d29ea615252e0001d00015292a4400456000385194528ea24004020008850941286a014a4fe000650010827a9e40006e0001a4e9392769c40005e000264d9358001440007c99a644d13126e9813e4be0020d000ec25a964000cc95a55001048007d12849c94a4d0000f8007b12448e001f9000112429012247c92a3c4b91d80010c000748da35000ea2328c4000e2000744591522e8a11c44e001dd000e82228840031487a1d0004221a8611242caca15000592128415a41e000a9000c020a82400286000bc40901206801063fcad9fc5d8fd80037c0014600083000eb1f27c4003607b9ec3e8f51f67a4003120019e3c8f11e678400226000f23b8ed1de764002da000db000b41d2740ea39e000f1000b880070c0041600048388e1800730e037e001e9000e91ba6e0de36e00057000e21b26c0da35c719ac390d5800648d434c729a4398d11d66840025e0018f000e019a6640036465994338c9800654001320007b000d618a620c630e0018c308c118e600c82fe0013b000cd8003a40037c5d9742f0b917a5c0be2de000d50008f16a5a40027200163000308007c8b02be001ca2b8ad800768ac2ac589550007c1525440017c5394c2c8a5166520b628c679443f0a18003bc002384f93d000a213a4e4002c200176268998002b40038c4b92d000358007889424e00077001098008109023e001fc2388d800174000a84591423089122444003dc4390c248858002c08420c4a90500098102400981fe0013f0005a0fa3e07e1ec4d8f5000558005f0781de001341d875800534002c8398e41d071800384002e600191000478006f40040e001f7001078000f06819c348cc1a8650d63240009e00046188610c6304001002f8bc1b05d0da2e06e16c378b5000a38004d85815c2c8ac1c0550f22a400356000630002d0a2284001482789c1484d8003004c12e0011a1284980067400116000941184508e224002a4218841204180034c00192001780f83d07e1e0400ee00053000f50721c4000bc1b86d000bf06a1a400170198650004f8001cc000b2000440b82d8008082c0ae0006d000ff0521402a09e001de0982505e1203008c18845000680421040016e001480781d8001f400376001a8068190360c4001240b82d000d202a0a01c04c0f825000ab8005ac0034e001cf000dc8001280c02c06814038098006b80801c0780c040050220203a00c2980428001

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, true), (75, false), (195, false), (193, false)] (rootF 4) :=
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
(vacF 193)
(up (br 179
(br 93
(br 181
(pk 7 24 0x1da686dc4ab5f23156765eae5dda5494de1c0652e39cb59abd4161d1ededcdea031a83d4a6eee733b6d20d764592ef172c3e373058edabcb7a9be2ab5df129d34de9639e99d3694d7f94cdc4d59b3d2a93517ee94ae4a553fe0b9f869d5554a6e6fd4dfd1)
(br 91
(pk 7 15 0xab63b38acba25241e6ec5f9574a4b1a516dd33ddb1d354c73ec72e1f494d53ac1f0edc1eded6791ebad0edd24462d5598a6ab349586a6d1bd30ea6e5d1320cf91b8b919ee561e7ae97b9a341e538738352d56f1fb3ef86d04d6441686aaa5c1970a79d24b9eba8eea5b87dd813b58ded32dd34a295f3c988e8d5de32b55ff)
(br 85
(pk 6 15 0x2d7d9e7253fe7f096f070a6cf2539e9da55ec6d0bfefb2fcfed453529aff0bbecbfc70346ee87db56436ba2fc94e253ff89478a355a717dd252cd)
(br 185
(pk 7 19 0x706c7181364f38ceb3cf44a793fd34ff8f4caa5fc60dae9e287390601d9cbdc525a74d6242b8b4e9a34de1c0f5b639b9e869729e3bb0a6e8937899be4910f5b13d2370a87d54ec3a94d7fab0deb6ace7a54ce773)
(br 109
(pk 6 16 0x3a774d894dbbec2b145af8acfc538b743b02253951e2d6fa4c70df1efbfbec2b1bb02253951e2d6fa7597c6f0e21d08f16d376317dbfb5)
(br 79
(pk 6 14 0x43a59b9234c6ac59bd6c5617e2b6e67c46b67ad884aa8872e126a33ab27e20b3c97630ca63f6b35ff7c0d9f06a73f12fef818351f2792e1a1ec5dfc7)
(br 199
(pk 7 15 0x1252dc1e718c5e11fdf31bec4e066703362efad9f696037515658f625328b74684b5009f905a15166e1bc6cf878aba2b6ab4e66f6c3789487c19b6fd203d4b5106fbaa3f3d84df1c1e2f74c164a716b50d5f673253d5523f154060752e0d88fce0db84c3bb39)
(br 180
(pk 6 13 0xbe369b87efe0f6f777eec7ce0307e7a1e1aff4cb8637cdc21c666dbe9203372f8d7ef8c630d31371fbfb83233680efd2fb)
(br 160
(pk 5 11 0x1b40397860b69dfdf606dfa4fe7b8e6b9a0f87)
(pk 7 14 0x2796fdc06c7352d9c1dfa4059f1e0f0efd6429e30387e7154aa3377f2c198bbc8d4aa593c8f22ccb877c5f1eeb56dbc63e72f839775339b43f254b10b9e2dee0d6c0bfbe4a70931ce5f5ec9103a607eed66adaeb9cf48374e5346bec5658ea50aa827e9bf752132fc0da60bbb02c975278b7e72db3dbc1ce9ebaff))))))))))
(br 199
(br 185
(br 153
(pk 4 9 0xa4ebb29293e3d44f53d4b6a2ef4b0f)
(br 105
(pk 6 13 0x339198881ded39d86e979cc49155f067aa5a092294eb67062c8aabf075e0c13368caac736edeac96d89c18ca53c3)
(pk 7 20 0x29ee878a8a7b1de253b83d39bcdda72b412e925537c7078bb83025dfb4e7ac692b767ba723838600d9eded39763752588681a123b8edc1e9dd05d98098754e8cc15545c36e0b599c8686740b834f869d0c4f2ee86eef7e1987ba82e36eeb60b3909492a392538ec4f8394551ea1984d50fa58f86c62d53453dbb)))
(br 197
(br 145
(pk 3 6 0x6c267639b8319)
(br 181
(pk 4 6 0x550da8b756ca72539)
(br 202
(pk 5 12 0x25b45c196c41bedc19b43e9609babbf2a9d35769cae939)
(br 180
(pk 7 15 0x1932aac7b06f70647ca0627bed2c8e2a2c3d0af1abb7b4e31bedd03491258f264f0f8ea1fbb04e9632e9c84cbd88646c0622567755464467b3e3b5da19fb8f1ecbfec2b3bdf6ea12f10c66acda5e3d88fe9)
(pk 7 16 0x9bac5561b7d9c81bd5263b00d57c18fb42eb1c267fec7e2a8e7d9791d8e3caa27aed150c7e6a3ee0e907b2ed0c27521362723a321ac591cf89c8eaf0f61f07dc1a1aa2f3bf2387d0a4f5a9398beee4a24fd94a4b3b1d8bacb)))))
(br 177
(br 196
(pk 4 7 0x3eeaa98680fdf3dc7b72f3d)
(br 203
(pk 6 10 0x1f69255b337534b07d547f7cbc19552b5f0b43daaa58d7eaf0db97d163457d66c486038fc12b72f3adfb3ad34edd7eae9)
(pk 7 13 0x75750d9e1991cfb372f1ee3f749f632b1d4c252a8fffc5f63b565e7329aada21f433d1fb167d8fce6ccbf590933eb337493cb165e1a2dcbc7ad90d33ee86e2b74f3df8daab7d97af896eaf97d98fe2037daf8fdb9cc0d1d8b8f53d665fae9)))
(br 153
(pk 7 14 0x6b5b52c613cf74b083a78c9ee57bc863dc1bdefb436888efb43f577525606c4eefbdf6eb94138dceafba62a08c712ae264792d081f8a87f2b22d46a5166f0a77de5375b74879ed142328b9f101b5c543f9413587c73353325)
(br 180
(br 202
(pk 5 15 0x7c9f371684fe402e9c8c9b439377f1d6a60b5f)
(br 104
(pk 6 14 0x923cfbc61a0339f3b8e8f69df6921a0b04e06770ddf947da1aac7e39bc7c69dd0f49d10da3c86963b55adba869)
(pk 7 16 0x6e1296361d42be1b9d247836d3ba0bc64f9c8ab128a4f9be38fb0beb1fc33949379caf673edc5c6dd1d7d9bbb468b269c16fb37c60ece56d0fec491e0763129fca13aace51416320c8f6f763a4369db8e87bfb1dcda73278551e7409618061e9269f1aac4e880dced10f42a7db00b86ddb69)))
(br 200
(br 120
(pk 6 14 0x21bb8ec3ec4da22db13cd4db48f22d259d899d2492d3b118ef77e4336d22567ac3f76b3ab9ac6616a34430f897ddd9c87767621a12738e14fa2ce46d48b30c1)
(pk 7 15 0x1a8399db4e32a6d129174216c982eccc3eca7a37ec62d387b7d9a28aaba77baba688593a9be3956d39d4ebedf937d6120b81da7ce869862189e937db597375321a96b69d959e3c6e54f7bf1d533f3f6be8e52bd91d4d7d05b4d136b9))
(br 105
(pk 6 11 0x1f68aea48a5b38fca4dd5052e12ab3c0937ce82c696e9a78449bf2aaeac7fbb61903dbb3c8c2c1ec61a476f1911d05204dcedd6d)
(br 190
(pk 7 19 0x1bc073cecb6c6cb8ca62d5bc9f37bebb86650b63db186be130875666e8aa6bf95a243c7efc553a1326fb1997b7da387ccf3a6e8a37a71a7b66d1cc74bde51edf6b313c1786dff292689b5c86ebe87398acdf6920e7f6be8609cdb9d25146d8b5639ccb)
(br 141
(pk 0 0 0x0)
(br 91
(pk 4 11 0x18f7b2e0744f3a9e62ab01c3)
(br 196
(pk 6 11 0x1040811385aa6ef2c1647be358a87975587b1b4d448651727c787eab70483ea8ccb1fc3)
(br 84
(pk 4 11 0xf096ef543e1eab04c31fdf4537)
(pk 7 17 0x19c4e3e23b42fb2163266aecb0368b9d3b768ab7ca7d831173b94edb83b6ebe6a844eb860c9bb5b3c7f0c2c1fa40c2740ef658dd5f05b3c55bf2f7e0da8b19747e2d29e2d7da1b504926b69030df198d50d1cbeb63e026cf1fafc99ba28c966fb5b096a6b1937151f9d23b7e5d3813426a8229a0e755df16f3a9eab77e1f69db926da4f)))))))))))))
(br 197
(br 177
(pk 4 8 0xb32ba44715f327dbfacd4b812f)
(br 183
(pk 7 12 0x6cba462abb1736b5d8ac25f7aaadaa6a2867a691a12b9305fd807ec97495fe197c36137f969a0faec74a8674a1af3d087b62e4d7cad882b50227ba9a1d621b2b7dd59a9c8fd7c52abf7daac60e1b3)
(br 180
(br 202
(pk 6 15 0x1b7f8e6194b1cc1327aec5f8ed32f4d05d2809ff11ba2d0f2f1d42cff69b49094918c9b5f76b399305fa9058b7191df)
(br 90
(pk 6 16 0x29b3b442f62d15f1e0dabb49a7fcbc0e871896ea127cd129ba5ffcb8bba647427e7a19491f97fd8fc8fff9b464bfb4e4bdcd)
(br 194
(pk 6 14 0x4d7604dd56c59167b9f5b2ec67b592ffe1929199329e30cc9fb0bb19ebeeac24e9ffed5f)
(pk 7 15 0x3d55923cafb673d2d926b7fcbcca2fc1dbbfca2fff97d28569067a328efb2e295d6bf715a1ecbdf72ca38b9f235b156322b58becf72fde3fa4ce09becbc081ab56465a26d2f4da52cd65f240f6abaa6d19be3c6ffe0b3ab98b9f7d8cffefb490bf6b05997d5efbf70d9ffea9a73a24dab3ed4a071f878d55b7d8b4bceff4da719358cb633f63f2f5f1f))))
(br 200
(br 145
(pk 3 6 0x192a8787b3b77e0b)
(br 202
(pk 5 9 0x1087df556a4f79729a5352edacf4e9a9f71f0374bae12a4c3b49a8f8d75cb)
(pk 7 18 0xbf6faaefd8b7686a091d0d7626ba1a84bd8d059e9490e97a0d23e2a7a67a29762fc7b1d0f5efb410ab750d8bed159d04750cd47e9490743cba909906824620cf7ed1dd43e4ee1e825e923b8dea67168cfbd73026735ba42f36ce2f6d2fc099ca6a097dd99d0c6d34199cc12f19c7aa87df7275cb)))
(br 190
(br 105
(pk 6 13 0x11c57f97e5233c47e39fca5e78c318868bc06f71f81c865e3e1f95de2f1e498839cbced6c1c610fd08fdc5fa12f1e1d0f099523fb)
(br 120
(pk 6 14 0x3a72851695459197becda1d439d7cbd245afed45eff8e338c1ba5e92becf3943acb61e725efbbb)
(pk 7 16 0x1fc3e89b3d147e1e38e200d97f87567977d51d313c80f9f2add85e750c359eb2d86d7d154c8ca7ea532315dffcbf178bee7f2b786ff3dc70f16f28bf5f1559e4f15fec72f3f97c3198bfece7c3cce3b423f82be460556aaf9f63b2ff7da39724cd5a5e1645435097d29ea29b5fea5470fc9)))
(br 185
(br 105
(pk 7 15 0x216237a5ae66793c77f347627af17ea041b664b27ea9186d568696c5d0d12cd573e1a67aac9a9343661bbc0e56476829aab67c62fc49a08eeadbfe17a0b3ef178f169553505159c1766feb63e0670c64fe3ab37f03fc82c5fa095)
(br 196
(pk 3 4 0x432f4d3d)
(br 217
(pk 4 8 0x20ba968427cbb57208f91c09c3)
(br 84
(pk 5 16 0x5993e73e35f8bf2cbbfb3fe473d768687b165c3e0bf15729decdbc37f87ca7dfc907cb)
(br 120
(pk 2 2 0x6c09df)
(br 100
(pk 5 14 0xca3b01995bc765d8d5632b1ff9a328a01aacab1b15df54c4ab725e671f)
(pk 7 17 0x17e026e7cbfaa862787855668267b7a9ff2f4d1bd4ff82c8e869ad53855fd34fe4f2f3f93e5cc559eccf8797ba18ff1b2f0e5893eb32f0d999fabfdd770a6653e8afff05878d1d76a1a39350cf53155ba84ed2bbcd13118d5f3f943b9d550279c74ec59d33a2acf03156f6df81fe7284b39a5e5f97)))))))
(pk 7 16 0x86fe4935316f16bfd2b613c19f5b1987cff48c86dfe13658bb339d6428609a69cca69afeb6738e2152c63d056dfd145a729b760cc543b77e2b9eed190f60f8862acf5b5cdca7530d6f61a2b761306b7bbb3b6b3e3fef978bf)))))))
(br 191
(br 196
(pk 7 14 0x7b8fc6e5cbc33f61db83ab24c0e845486d91b833dfe7daad7c597067db83481c65e0f66e7bbedea8a5e3cfe31377f93494695905c18acbd0d34646615909e91ff3fa11fba8787f0fbf208ad1c0bd0e3d62fd8e3c6c35ce671970708da68b6a88e87fcb)
(br 180
(br 91
(pk 5 10 0xdbb911d230f4d1a5e3727c3c45d6e0c5f8d2e1b236217e5f20317adb6b835fc6ab)
(br 189
(pk 5 10 0xeca2c0d26271169e1e9aff559ebe2f09b83)
(pk 7 15 0xf1758ee0d35bbf8fedd9e9f03c8e4f9ccda1cff2130f175a796fcefbc61c9d1ccda90246864d7c8718d07bf8ee5f2075f6353d082726c4360b5e1e970f988f4e91d08d0be4fd97c5e73706fbc6061b1ccbc8ccf36a38d3bbf05b72ad8becbc7a486d088e47eabeed21031a0f368de16fc848afbbad8e727b27a83e33b447fe491fb182603fb4fe5)))
(br 190
(pk 7 14 0xda5e5b5997ff706be7fefc5e332082bfd8ed3bed08797496a026826efb2e0bafb3d0c997c324d7fbf70637a19755b83097dbca4eb12682ee6d2f1b57c5a7c8fe292cebee0d0c0fae59f66e04df865f0190dab1e59788c470fd43e73)
(br 91
(pk 5 9 0x24650b368bf707fc0b69c5a4303455f3f27e573707fca2da77060b5f007b246bfff5b7)
(br 84
(pk 6 10 0x126473691ff0c87a28d2487aad9d158a080ecf2cfeaae0cbd0d7d2c7e0072fb3fd204348f2b7)
(br 189
(pk 6 11 0x18aa88e2a09b024326e0ffa297b0d80c9c16b60ed6d27fd16f81736cf635b2f74671b773a825ed64a43c1cb)
(br 200
(pk 4 8 0x318da1ed890afd9a097cb01169155afe5)
(br 217
(pk 6 15 0x7da097cb1d7a9f925aac7c16e0dbafeb3edc1bf20149e5238fb4b3f77067aaf92609d5e56e7da58f61ea270253b9fbbed4f311edd2dbc497c3)
(br 205
(pk 7 12 0x1d91a9ce8effa19fc16efef8b63bfeab410587cbe07a19db8a2bbb1cb6a077a70f8656e5ba0b0766e275bbe5fab861f9defc6a8675f933a2ada0ecff39d646a71d9d431aa1cb395f6d)
(pk 6 13 0x9a5e69c16fdc19f19481157060686412481c020595fed38c91a68d977038cb830343ca10dfcec656cda16b221bc37fd60f64f8fdbc87f91c6d45371b946d099ae0df))))))))))
(br 177
(br 109
(pk 7 14 0x14f6397b1da2549a6be0ed292a795a9804ea0fc0fd8a7b734f81535f2fbed254cdd76ea2f9db4efb49d6c41e1753747a7668e6533752070f94acf8b635f63a23593ea5438f1f94ba79638aa3ce91cf23fd1cccbea47a6e4f5db5ff)
(br 91
(pk 7 17 0xa91986c76e720654f7ba3405fd3c056d7b53192e923b485ea762d8ce40d88ee9c37090f8f27dbc7f7c52923a864f5323a529df1f8a5b30f9d4e9335d9e81aa66fc5fafd2e306d27808ab5bb4ffcbc2ad1ee2eafdfe2a7cd)
(br 211
(pk 7 12 0x1ea7a49d5ff383b6e137c8ea639138e6a54f26aa8cdd88effac5f752fc3b394d2fe32f8f838186e656d53d0e031ac7c323e73ec740c034c090f63b1f7e4a293b2abfdf532fa5)
(br 101
(pk 5 9 0xc8bdff5fa5bec48a99d758ce6d76d32fc01a94ba5b1dda9)
(br 141
(pk 0 0 0x0)
(br 157
(pk 5 8 0x3afe078d219dca8981cec4923fc8fd347606fb)
(pk 7 15 0x7e154ab47e2fc02afcdaff4df1e86bbe6d1e753adc3474750ded8d881db68bf69e948fff38871836dfca0e75afec72ede31cea1233b973d1eb5e66191b7b2f0321fb091cea2cdf80cdc670d1e6e3f01df0ee75f6d398da36af8ee663cf47535b97cce932d4b126d999e0e2be47fc329bfe2984a5efb27)))))))
(br 91
(br 180
(br 109
(pk 3 6 0xf5fc0217fcafd3)
(br 95
(pk 6 14 0x1fcbc0e1f024ee51ac6861255fab2eb42729881c7f3b946b1d317824bd1ce62f8e65f5909d887c3d123778dec6c4c6dcbc7e3181cb22d2fd3fef1)
(pk 7 17 0xa439fca3aaa41b1cb9541e182da76e725e32a4bba95b32a9164fa19dce3abfbc0e0a9cebdfe016dc7978f874f5da8e6e72d39661608312ebb77978fc059948d4fd453b3a5039752de12927abffc68070e8f1acf7959cbe6d2436212b3da9e3a1a92ed4e5d8b6214d54bb6e928a5d85808265ea537f8cb4e05fe703faa969efe3)))
(br 190
(pk 7 18 0x23948063f62c3d71675304aa7e5dfb161ec41e35cf8898d5656e9deeaf9b8dc0609dd1ff7e47865282b6270f20a9de1d1567a9b1861dc8f7a1aadc8cc6f39ad9b9ca18f8348d24f40e5b5f53493dde723ba9a9eab06d4f09ea45f80d281ea9cfaf9019194ce8a86ef1be96497fe3a398b22925cd5dd7914e455ba7)
(br 200
(pk 7 17 0xc5d4d244afc74623d8e716736ada088e07b05fd50fdeefcd5d8b9f74ab0cba48eebc73e27f7e1f6b1d0f81d56a6d70c163a34bd8edc4736bb50ea60cf3dbdaef94a8693a70eb6aada701adb9)
(br 109
(pk 6 11 0x2e867bb3d848766b75f1890cb90cefc3e65baf806710a2c66bf4a6e03727ba19afd2983fe1f75f7f2e5d9df93db8efdbbdef6fcd3)
(br 157
(pk 7 14 0x104b34717ee8de5f80d34e7f2af62f96fcffc0b98ded4f636f0d1bfe1f24591411ed4e27a7f2b59646effb70057b6054a60571656739f06ddc06cede5c33e133e336046981121b92025fdf07973ee99ef65c2fbc07decb839ac3)
(br 160
(pk 7 19 0x11824544cdf9ca1f6b053f97ab8aba0b76aecb87c1f17076b09f74166e19782f6d6bc622fe4bc411baab225eee29c4602e0826d6bebb2972bb9780f9f39f8627d8cf11fa1838c64cfa49e904ca736b9f49caa6947e23070f5c636ee2da796c6d49cabea4a8dfe1bf13cb9aedac5281f2b5a7c348c7e788b4f4bff87f1c8a867455a27a1f4e3a0b63a1cd)
(br 185
(br 95
(pk 5 12 0x178e8afc3517f25e29166c1b1ff313dc357e81cabb01bbc2fcbba73)
(br 90
(pk 5 13 0x37b1b4e6f03ddd718262e7da72ee8da36a45fff105d5e76a2cd5f)
(pk 7 22 0x87516b885f83f7b12e2ad2075b411655be32ed2e3302ade1e08b19bbf5f05aecba40bb47b09630c8211e0a1bbb917cbe9cab24599f7742e7e306691505357949dc5fb63a36b66784ddc8da71944f6d17ec6bec7cec0804cdaee4f5c5482c8e085faf9550f2877566ae7de5e5c746d7dee04fae62a2ce552c6da2fe4a6ff)))
(pk 5 10 0x36b4e1ed540112151682e17e0b156cfabb9f96e1a2ff))))))))
(br 95
(br 183
(pk 6 15 0x17f3bec1d4ea670a9f268a53cd926f5238bf53d14f5071029c4a4cf2fcf6944b3563880957e8b7b212fef8be93945f85fc5a52f86d7cd426fb183270be545abf057fdf2ad7719)
(br 185
(br 178
(pk 5 11 0x268da398ea6a1d51d4736e2749ca092811cdb538a6d272bb)
(br 196
(pk 3 5 0x1bb3e3bd63)
(pk 7 18 0xca70ccb9bcdc4e54b31b7d2174b6fce3b8bf524e37ba86076b9ba19a0b68126e2fcc51729cbb85fb79cc0e6cf59bac7bcacc62e48cb63d501645f8a77599f49ca6517ecea6521229cf2e7d2f18ca83ea27527aaf329dd8ef08e23b79deccbe3ff02e6f7813bc4f9d2cde83fd8e3417638e44f954ff071d7f638f9fcde858e477fac85684e45c6bd)))
(br 180
(br 189
(pk 6 12 0x52338d91a9ec8ff787eed6c7365ea4baa86d7b522b5269e292f3c5bffaa838363becc567a9a4afe3)
(br 196
(pk 5 11 0x451da95f192f0faa85fa7fcda1f2f312c99718f464da1b13a92f239b7f8d)
(pk 7 15 0xbca6eae866c629ae69ac6277847bc0e3f7570bd67fceae4181c7efb4743638bffc73097db1a7c74e47efb1d768fd1c2e68e854ff8d1d2afe538afa286c126f9d7dfcec3f53c5e0e3a8db691c8d9026eace3fdee9e9f66fca7fa42fd96d1b464664fe31b8fce979f65f8c7c7f3dc64fd9908ca99b46eb)))
(br 160
(pk 6 18 0x3b06ee7572f17fae32f6953973aa9752c7da97f752c52feeb2973dd6530cfe960e7da91acbdd3d167fa58d0fc0e7a3e294bfe865f76194ba9169eff32c32fc7)
(br 159
(pk 3 4 0x1bc33ec753)
(br 100
(pk 5 11 0x3f88e2d7f2f6a72ca3516b2b7aa9797d547e962d6ffe7b8e11dbe10c6fffd61f)
(br 190
(pk 7 16 0x10f28f920c3136a54d9e639b5b395f6792e358ab29b31d94f7a44ebe5facef2e2f5788ca6cca5d7ce42fa9b517ca78ff1a6f9613a990c24f93c4beaaf513efce7a4b3c59ede3f392f07)
(pk 7 16 0x2085f86aee1437f1df7c8b4d8ad03a90c40e868ea7d6fe33e53397f3be381a6319843e862d7d97b552de0d171f2bd89c67e4a2aef666126b3687b091986c63f212edaa91be09eacade5faa9714fb3ef72a9f7426a3bb78aaa971e2bb6f29f67def27fc6a299e2593ca28b4ca536f2c9e4f116b19962c9ff191a229ad289a18fdf))))))))
(br 187
(br 103
(br 180
(pk 6 15 0x18e0b14a5293a9ea6d6e82d6458d27f8dcca3696b675bcf58ffd99bcf4df8cfe162463a1c174a92c47f1122c5f8e696873ee0e22ad93)
(pk 7 19 0x6eea9d06946c73351a8054a94a5046e1e5837786b96c4de19555ea73704e7881caafc82c9e3b40d2b7d296520da54bc70ed4eb5d9aff0cafc9f774f6950d1cfe9297e4317b53c91038fea8687971d09553519e5c3564424f93f86ef1b8f96068be53c40ede371f4ba86a87069bbaba6b6c8a9a91ff92dfd88f8d4f45d4f23a9863954d2c9))
(br 101
(pk 5 9 0x322fce7d54c6c6e8a0fc737ec662a631a577)
(br 105
(pk 6 14 0xca6e92c105a4c1e1a9c569c420d95d4dc57ea63375b35be0f3a474e22bfc8d90cccc35fc5fa4fa98d0cd8ca3)
(br 99
(pk 7 19 0x17e529ddec4ec7fc1552ae2ab9401750cbcd83abecc5fafa18fc375e361e56528da4afb7ac88bf0924f5ede2fd647f84cbe05a48afb06767f3a3474bda82fc27ac2e1ede5f8e2f0c895f979ba49fce8dca0265e5f586e3f2e1f8f71f502d71721ba58fc6e160810eecc7f71f5390b8acfd72aed0e374a375b1552df13c119)
(pk 6 11 0x44c250e7f1a860add329d7ef0bdff0d2c97906f2920bff3dc70032cdd7c299b64be3613772393946a745f1ede7658db127)))))
(br 87
(br 153
(pk 6 16 0x3536820566eeb19b5b53d8e2fc36d4054a1b35925c46c36d5ee13becfb8a173736347f52e50b87bed4fd6c735f5)
(br 174
(br 84
(pk 5 16 0x1ea59b335071c4b3666afba79d95acb9e8176af666a153c90f8fc7a1f49de07)
(br 182
(pk 6 11 0x1b9d2e7a175b75aa79d69e2477113a481dfb84e0b7ab794e19d69eb1bd46e2b1b2e34ee505ac70a994f05cb7da2b5)
(br 196
(pk 6 13 0x17ecb9d4f3c971ab2e3038c65f8ad94b6fbb67ccad53a252dfa8da617c69729b5470db9f7db73d)
(br 112
(pk 7 15 0x533245711f9059cf3f8c75a825c6b7c179cf1138cf4af40e37f2417aa1227de3397391381d8dbd8bec63be533a9eb195a94a53aba533aa2a0bb4167adc5f45532e894053e77de7b78fa8d)
(pk 7 11 0x1f67e5b528f7be938cf4eb57b13adbedd228ea2b34f4b9d8c3b9cf2fbf513a9d8e9e92072e29e124dc999d1ef9cfbed25d4b82fcda2a980bd94205866545a249b93bf8c49ad9f354e6fe597dfb9fe277197fd46817bf9e754553637a83b5)))))
(br 156
(pk 6 12 0x3d4832e1253c6b13d76762baaed4385f936bf43e71edc33ba82c19f43c942b37bb16f3a9f4a1e6f7712e43cb6209155dadc26f86b7ba6f507)
(br 160
(pk 4 7 0x2f8cd9073beda7194db65043ed3eb)
(br 145
(pk 6 11 0x4b655b1596f058bf653704243cca07b63a1e5adb109271943ed56dbc5c43e2b9c78d)
(br 180
(pk 5 9 0x1b53438fc15a3dbd8c6d666b14cfdf3c38d9774a7b9)
(br 90
(pk 6 11 0x353a1e7213e8a82dee9c81eeaece716fdc0f43c98821f26f574e75cb3591c1ec37257514e4873911c7974e567ad9487de1bd3ba841316fcae9cd297)
(pk 7 17 0x11484653574da1e084e92c6f53918b6b75098b17f4c4844ae9a919b45059c9f6724e0f535b0d4d867dd0f9cba9543d6df672f592926738e24cdc3c1960a12c3ba865827748d7672ca8b06940a76fa5639e43ad3b1e739960e6e2a72e4b1))))))))
(br 189
(br 180
(pk 7 15 0x3ed34ce2043d6cc712e22d1d081ce06bfe7a6b667a996d66e99cdfffc607960694d3e29e5c7fd34a4ea1ecc68aa7fb11bd89bf7a86997fa69543d4f3eccb9789a6c372c365c52fc56d4c3b550d0fd98279ce6312aa287b9df74ffad97c929ad91aadf39)
(br 200
(pk 7 17 0x42734d666b61a625e8a115d55670f3b5b7522b1ad8775909cc747c498c1ec6341ec713662dd53a87c535bc607d667cf6f0f0d5d454d13dc589c9782784bce60cb19d145bce6fd154b12f0fdd0e7ca93d65b374a6ce1efb41de768f6414befc1ec27dd0fb3013d6cf3d828e5c5b85154a729a7aaa228f353d1f17921bf62272aef0fdf)
(br 190
(pk 7 14 0x2dd65ea72fb3ed9ce5890e7285eaa55fb30d5148e4676a6fbfe5ca60dc9840bfa9e703aece65978ff2ca684e695df87cbe48fe82eaf8e9799c4087adaf9da1a41faa84c1c54c02b60df9deb4a589e0918a6368326a5b33ec4ea58ba5e73)
(br 217
(pk 6 16 0x420b4d52455312275b29420ed67391bd4da2a9ada9e27a518aa84838a9ad89ef90c10ee753fb2f)
(br 100
(pk 5 14 0x1fd4d6c238a8dd329ff13df3387b9e991a6a1d15a75b39434a5f529eada11f2f)
(pk 7 14 0x14c0252e62504b6fba78875bc634a44e094567f60c5962522c8b4d6cdd3194fdffce407dec039d4f846fc25b123dec269a90953b6594e12254eca70909d369cca4cf84a59da1138ce6b6cb6de974c07fdf2aa11d7f0d5b63a1e5837b29d954fa684eff2e4b1b0ff279dd429b48d3ad94cea5ff439c4bce36c70da789d4b1452fa5))))))
(br 183
(br 207
(pk 7 18 0xce24df988ddf3a8a22e737ff902ca4c26ad5bce8a16a7bd45f3abd59e1313e948c87fb108dba6e2ebe1337f5fcac71f866437fbb06c261e46f5457db51d397f05a15f06e17903e873a99fe40f53d6f3a99bd41c8f5c999c6c43a2df21e96f63b9ecbfea27893164c5d1aa2ffa6ac23aac6e9435f02ff9c8fe2a50f4b81)
(pk 6 12 0x6cbf8c420f999e84f05a2bf2455f1b1d452f9ff8543c6c0b6974f4d44a15f2950ff1a06e19d6fd4cc2e8a1236cf6939d489d8875179349fb))
(br 185
(br 196
(pk 4 8 0x154ea731e9aa629cd397a090595)
(br 84
(pk 6 11 0x14f53549a73191ea60ed0d5a9e72a6f56c37db3dab9c502153e5156f45cb8b79edb53b30f86ff)
(br 217
(pk 7 17 0x19eb22723310343d348c831914733acd3e338f4391d669a9cb8276f5ba46f952513c66749ba1ecc1e2763b22ccde9439330c45f797d359f0c853658ce1e27626e56b754aaab1383f28ea1d20f1d0f23d28dd4ce0f70dac882e869de74d45a56c7c6f3eeeada9918053421d39c4e8709951bbd)
(br 105
(pk 6 11 0x30237a4cdae62781a6fd7b36ab21e092237e6bf37823a16ff1d2b934385cffb791c0e1fc0881ce20a1e22c3e690d9e57e2b13d0540a2db)
(pk 7 14 0x19c3a6f7107cab755491ce0d375f6fcec553889cf53c4dea724dec9341249b9ea089fff71233b5f0dff8ace4bd0d408eaa86ee2461b8f1ff7104e0af9db7e53502476f28e22b4dc3e5bf3ad1edf0c1aeb4e994ec67a75a6e78d509fe559233dd65fc204f525570e713e5)))))
(br 190
(br 217
(br 180
(pk 6 13 0xf44afc4263a3b0fbb47b93fb19c7b121d5636a7f901323ba34a62f8f3d84fbd98ca4bde7aea1892f)
(br 186
(pk 5 12 0xf5de6a1e35ab3174750ef51b1335dadcb5f37432f)
(br 192
(pk 6 15 0x2097a183b20c5a46abde6a1eebb59eb6078d237d83dcfbedd432f2e672f1b5dcb5f)
(pk 7 14 0x33d3c8c230fde96489bd2f3d253df6c09ab392d0ebe3d8d44978fe186f55e72446e914fd96c7b092f86922251b24526bb3b13cb8459a3670fc7a981bde5e86b74a9afc207ea6b9c26e8760460caa58177a84e4d4cb353625f9fdf813494ad89c911b606199d087efb37a545f7e3f14382753dd169b9b5b96a65ff9))))
(br 237
(pk 7 15 0x6503b51f878ab3b37bfe73953cbdf65c861d89ea7a4c57fbece4bfd4ca3f0f1e50efedecae7cb9f6876e373d1bd3c77b8677ddb63a1cb94ef97cbff9c8d1bdea728e6eff24ce6fcbe1dcf4cf9457a9cb797a9e275b960564d07399d389ba5b28f70f472f7f53d7cee9)
(br 105
(pk 7 14 0xac9a0e706deb12bec1e7db1d2c7e36130e721c8efb2fc093891d09bd586a3d56f896e9dfadc2070135d978f6046613cd47d4f1d2f2da0d761e3f478211f29bb3c5a4678b7ff3b)
(br 120
(pk 5 10 0x4e25f4e267745acf3e5bc365f1e5ea78b487dfac10e3ef6f57fcea7d35b)
(pk 7 15 0x86b6feca076a3f0f10eb67eecaa7ef37bc8e54f2f4e27a0f53e9e38626feacf2b6a7f3e5ed59fb2e05dbc37dbf9c97fa85df67885d0f33e37e275b177da9fcfb79f6f27dbf8b4dcf44f9a87bee9e3bdc2e0be5fe17b2a1c6d4f2e8e2fa3eb194bef2f89c6dfce4bf1c685f0ea67d97db0361341a2cbf59ac9)))))
(br 180
(br 201
(pk 5 10 0x6c8c87686cd0c3d8fcdcbcbe453d16a19b9dff23)
(br 217
(br 213
(pk 6 16 0x13874763c5a1dce3ec5ad8fe910f38ecf72a6877297a7ccea2c7e7a8e156b6e8ef3a693c148da8b7e2b692273bec2f56a68a49d997a6eb)
(pk 7 18 0x166871f7459bacc5a7dd34f41fd669addd909d43e2c00fda7c1ea6a79b2671e754d4f620268aa7d287fb3b0260f1953db91c516132dc9fd8550fddb7b1709e9b9d23d993cce3f1d432c598fef29473d54fec6813532b21b9df611e97da9f14523d4d950e0f03c33d931d498b79e8b27890caf))
(br 213
(pk 6 12 0x7da1e29da984f84c98c88e199e87c84766faf5f9ae29afd148fff3849ff434a9d589e5b3fb18943b161f2da390a2a4dfcbf5c9)
(pk 7 19 0x1bb1d24fb838bf81f0e0e3f636488048c3a368bae9ef50ddf3ec0229871d6bbb69a240a193502228f91e1c432fc2793a3646a7840adc9eb2287426ac86f3c915f2f881455b937fa4ed4522fdaf86efb8a857c688a3d4d887b26a56ffdd9d8a0738043275f7394221be764f2f))))
(br 200
(br 141
(pk 0 0 0x0)
(br 156
(pk 6 11 0x6ec7535f00edc7d0e4703cd6da9dd99ebb5275f62adf9171e55ba36a6dcbf58ce7ee11dace74b1c79ab790ea4d89)
(pk 7 18 0x5edadf9090f995ad205b24615a0fc67a3ea61333deffedd43b1cd6b32f1de128871c25045eb6c9cc5ae82c4aec5fdf8e848bca50f15075a382e6245b4cf8b2a58ba5e330eeb0cc6a1ed051d3e079d8b56c846375889981f5b1d0ebb27c84650e33aa196f414d18b16c735b306614d63891f9653093ad13ad9bf11ef6213ada1c1f4c5b99df)))
(br 160
(br 196
(pk 6 15 0x2acbe399d8cc30d1e2d1fa69ea989f2341630f99df634165ffc27d36abf8f1a63c4fc7b078ffbf)
(br 184
(pk 3 7 0x3b2f58050ec72f)
(br 186
(pk 5 12 0x44cbe3c4352693d2f1e3f29f8d0e43953f9e87f8e870a8cc307)
(pk 7 15 0x45f39f2f944f1b359ee27a975da76157e474f19306d7f9f3a03fcfc94c2aa602933a78ff1a05526a7b5dbfe1e163afe0b5d7f4515cbdf82b5d1f843191fc97b5f919d82f5bfcb00a7164b9e89f29e3fd0cbf1caa49a2afeb4d2ad2e9438756e577bf21a697fe453c8d568227a9bf27df7eee309b5478382cefde89))))
(br 145
(pk 7 12 0x1029c44eb62d0dd308c023323ef3c83b823e04b161b439cdf8ad97b096fa6271a152155526fc3ddd82cca531daac789862087c8f9d7104eaaefc573ae26b761ac22a5db5867c269c991ff)
(pk 7 15 0x1154f5c487102b6a60f8fdbc130f8b2da7c10286b6729aa6ff762ed4f1b0959bfadbd526996d0e36fe43a09e58b3b09183cd619d9ceb0fb0f4d457e2b7665b278fcba869f1d0cbf15bc58fc5356eed4cd63b43a988d4ff26f5b86efc1624e620b3e1395b21d4c37f07))))))))))))))))))
(br 93
(br 77
(br 91
(pk 7 15 0xbb1a876eccc89849ae2e3c88dfae22c9aeac8df4e1b8ffdf05671ffbecccd7041f9b4ea6dd595f1b9ec2a075b439554efa8b391b8833c9bcd437f1b81a5937e04bc8e7b2e56675f1bb3daf837f837fc4bbdc577d)
(br 151
(pk 5 8 0x41b3337874338317ece09ab235c35353de7b05)
(br 117
(pk 0 0 0x0)
(br 79
(br 89
(pk 5 18 0x86f828b23e45a751396fb3d3680dbf39069a87)
(pk 7 18 0xac5d38819b98c298d9e0bff4c07cb44f9155093643ed568ac2c8a80c5cf26ad7567186cf919a84617acc6241c02aae737e0f12b335c5996c7ccc342e6d44e1859666789e405de176ab4053bf74b32203ccde4cccf214ede59c61a62c592cf918792e6fd8d048da879c66fc345f583ff20ef807164b3e47539ee7f6a1791018b6bfac74836a35f52205e115b3df414d87))
(br 141
(pk 3 3 0x1bab213c1)
(br 159
(pk 3 3 0x5dbe99ed0557)
(br 174
(br 94
(pk 6 17 0xc6849138337d62fef8098152a7445b3356617066dce46a7d33d44ca7f429b69a7439c91be5341430afa89bb81ade79123566fada90dc689beef)
(pk 7 15 0xc73c9a889966998eeb6f8de59137dde0d629efa9e5df5813c5133dac817ecc73ad59f17f5fef356b37823ad73ede1b7cab8eb5cf86b7df6fcce118b439165f246fdcbfe442fdc1ada9293579cccd7be6e1450494e790ff9fa6789edd8a66eace72355cb267167ef97dfe26b957245c8964df95e3))
(br 67
(br 73
(pk 5 13 0x979c836314afc27e27c48e08eb7210b9983796ccfe72353f910d17)
(pk 7 19 0xcefb0ab767aa8a601ec1e5853b18adf63cf5bcf227391c200414ed568ae9ce46e8d54cd71714dc1e723636e0e9bb83cea7cbccc35f6fc452967963becbe738a38afb7e7722df289b835307154d43f386becad31c149c565999b812944df0d2e9e91c11b90c1c2fa1cb073c4978e790dccc56b189799bb061a86de1625))
(br 73
(pk 6 13 0xd57601298054f3d1779237d73e74152eff133d80d4badc15aaa132cce41c3319ebad53773301ce8d)
(br 145
(pk 7 16 0x70687ce552e6fc34e963f38935c6f90b3ec79dbe733638f3ca266337e170fdee7c5603bad44c5de4ced39196488b00a5175bb3bf1b1d131735ac80555539dbe65e67044637bb91d5353cb5c361)
(pk 7 16 0x14af65d8c7a1edf26f985a7751d6f90e70b4e5605a62901c20a6a92b7c8bf564561550e97521812959cc0ab687a6038787c8129d65b689154ebb58e0a7cb715969cda75371aa8d207d26a6e03276b0acdb0e1d0383dbcda775fd21f8aaed8efb25ba6a03270076f05dd0382daba84696f9d70c1)))))))))))
(br 79
(br 85
(pk 6 15 0x10599f37e750c4e34bf4c63baf65f86adb408d4838675f5f6fdc3abb03a1906fb677d3bbf735df26e62fd7b7dcd0b83bd32e7bfd0df40da67a0efb0fc739)
(br 95
(pk 6 14 0xfe3fd30a2b9d7d29af6277d0e9587c973d7d1e64eb1d177d6a2bbf70492fe3d67afa62bdd3677ee6a2bef90f90d5fc7)
(br 141
(pk 4 6 0xdce86925f4d9f8287)
(br 174
(pk 7 19 0xa7c65b236f9493c5f6bdd32f89ddc34f45705c5aeeb6ab06289e37755856a3d2457bfa6f492cf9dcf457122bdfd1f1109f15b09dfb857715da8380e18cea075b77a6d556788ae7a3dfa15cf46dd8de788fcdcef8c9f0d0bb1b5558a62fc5684a38c9f0d3a2b9ebeaae9758052efb15d56627914e299715d56d4b6788ae371c52a6d3269f117f0581d1)
(br 180
(pk 7 18 0x19eb682be4126bce49baf86d2a86955441841c155956be695d87050051e7a9143e720d5635cc5f727e97df43a84057c5f9f64a682d32f8bf6d21df88f3426d015f55c79a0c38bf7715f7c887551e4f80abe87846e381f59f1f9e4f3372ab10d3c9da5d61b86c385753189aeac86b5ba16483867d43b720a9c9a55fd1)
(br 155
(pk 5 9 0x2982ab4095dd4a533dfa9a55ad81d9d350d4f1cfa626bbecf21f0d13b5)
(br 185
(pk 7 19 0x10d05347aa8bdb1411b40953483559af9a9dd3719c5f86eb43874f25c51968717f3441a1e185f26bc3a19ee7a490f7c17e8763553cdf1389dd7f644e4a78308aefdc4a7551542f92c9fb8a73cb11fbb5d591b45717eb63428c175c8f5ba481861d059716a1db94e4afe890d552eecaa96ed2f9e6143c704286daa72c7b7906ab3d1b49155a1e4fd)
(pk 7 23 0x1f66f0e9a962717e66693a2b60f3c86b989da3b953b7cd3189ee276ab5662d77316d60bc94a2e46094716e6d71ed43335db18bd3d62c8b41658b18b18ba48b2517230478f935cee2d6a18a1c7ef1abc86bf71563f1c4135c82d6b3f2c3e2c84d518848ead07cb165884aaf730c4d72ebb44db40f3c56dbd762b48355b1c596212f8826ac31fdf))))))))
(br 81
(br 85
(pk 6 11 0x2882edb55bb332ab33be039ea6be85d7617a57d6eccdf7fc5b28bb5fcb81d243cf11a55b9)
(br 91
(pk 7 16 0x34f32b370f3cf4c8d3d99c8cd786722da99070cf21af33398bae59a3377694ce3e56cf26bdf1b7f85f55cf7d3bccfe94e1e87e9cf885b7cfe6ebef71b98ee7c18c09ed2afbfd3ab1242f9da7a55f899d717e03db9d304de63e4ba274b349a577d)
(br 151
(pk 4 7 0x2e6e869afa3a073d49a505)
(br 161
(pk 6 16 0x925f0770919da633cb73eea36e9df589bbec15b9d24571cb735df65c97d697d4a4620dd7d9c8d0fc4d7be6782c8f3c84d2c339074d)
(br 70
(pk 7 21 0x3ac478967501b4e0ac5fda8c58b8eaeb61bf9d01b1d6c73d3c8687bb2793517f241243738f5b73f2cf241e663adce7a79493e46679c34f5348344afb2b44353d24e47ad8dd6cf25d34f41c1f39c034459748806577d)
(pk 7 11 0xa4b7de3be8d59eda75335b706da0797038f9214d67b20f58dcefd35ab096eb9c8c83558797f855614418192c2b558510606792adc19b81c2fe97f9c18dc56bb7a1e2fe683e1e3d31763cf26787b5586068f955c2cfb3097f02f661309b95678ff0bbce3df))))))
(br 185
(br 95
(pk 6 11 0x63883464a744cb8deeb73fd1edd999a44be0a725391a4bf74b15df7582f4d7ce0d4ff9bc56be756ff23d78c420a916f95642f056e9)
(br 117
(pk 5 12 0x7f49053e9d4968ee60ba4bb42f1173545b730bf6e675a2e0f027705a65343a16d)
(br 99
(pk 6 13 0x1ba715f1d95387574e2f5567797cf9d16387be86b7458e6393745f8bec15b27135c084ef3dc3b1f3be81d227d82f55f6d)
(br 155
(pk 6 12 0x33cfe15bf86a11839b05813d59dc1ad8eda7110676fa6c0bdfe9a84eff453cec0bea6b737997e0f3d20cd4315bb)
(br 183
(pk 6 15 0xba5a1cf7cc74a26e1d79b72898ee69356373173737d1175acf45fe7862e9e95afbb4cf16c24902fadf5d15b70d339beacdcdc1a6d21a92c42f7ca8877c5fff)
(br 171
(pk 6 16 0x18a1c5d484b522462367dbe43538a798e7b1b3e7c5be55739960e22ca529ce403dac5dd28d6436963c1271445988bf638090fc45e703b19de1ef820d57bee0df6ac1eb7d246abcd)
(br 174
(pk 7 12 0xb8d4d492aadb3cacf46d5b74345e8bcd16ad80dce86da3d9a22a0690ee7b4d559cbf24bad53d564bde3d374b520ff468cd3e25b6f3d24b5fbee75b548a6be334b3a67972f936928ef1d3e2ce271b05f4511568e9b83c0eb)
(br 156
(pk 7 16 0xce96bf54ce46f3747635f3c33087759ea4eaebe1796c44baa8767d9867acab3a7abc4f763bad13e07b473aad89714beba1f4b5f0f67de56ed0b8eaf83c667eefac42e75abf56d70b94ef5f2b2a552abceadda2487369c184bceaa983317dea3de62e5655da24a3b0f8f55cf07)
(br 180
(br 176
(pk 3 6 0x63aab6a61a1f)
(br 172
(pk 5 8 0x21c79e3025167d56c704ab7d522fd88c4f2a744f5d)
(pk 7 17 0x149184a5ba6b0fbcdb8a58dadd3d338e6f36e2cd8dd35b72e34012906ab2e6e55d2d6eb108f8321dacddf549ae3153a2f5746f34296b9f5ddcce6ac6368aadd391255a6b450e1d874b639e971f669e9b6498cd11e312454f76983548717532ccdc6da40be89e21f75a2b4fdf7b19bb1744d2e1e52f4681a7aa73648412ee9ca4bc955f)))
(br 145
(pk 0 0 0x0)
(br 186
(pk 6 19 0x18c5556073d01d5a29de38d2abbb4266bceac34e52cc7cefbb99e646abc092c0f0337573a0ccedb9d50e66e6e9e4a929e6b3e9079e8d820d2ae6c9)
(br 192
(pk 5 14 0x1062b77d57681c3e68bf7063a1ae3d9acf3e2ec12e1ae0bb2d2451768d)
(br 189
(pk 6 14 0x3b699e62ab3370625acf898baf9c289e4ab58c09f1d16f913db732aaacf2d8ab3d8a5d99b3d72eea9)
(br 90
(pk 7 14 0x96e82ce40f5b3aa1c24448ee79d350f498e59bba33dbcd2c8d8dd4d531b3fbf830b9e96c5944c83254e1e470e129f3a1d35f97ad24d6eeaeca87067c73bcc8cb65c871ee9e8a71efd6ed)
(br 100
(pk 2 3 0x1341679)
(br 96
(pk 4 8 0x1eba1566b9ea9760974b)
(br 84
(pk 0 0 0x0)
(br 159
(pk 7 13 0x1714aaecf6f37d3dead4c823d113720b83a42e1ea79aef7d1054dc837067ca9d60f60d2371728eb7df51c1d9bb061268bd609048779a99529c958b10e4a782ebeb209ed1c4bef29cb)
(pk 7 14 0x53919658966d739fcf2b399f2acc67ee2b48367621f28262776bab30e70631410913b253b6e7379f13698fd960f6e33b6aad0eacbe8766b5f4fada7e304c6929b83168f32aaa6e19c12d9f110f9e5bea963add)))))))))))))))))))
(br 155
(br 84
(pk 7 22 0x17f040f3d3dd2ab6257d8b8d73812b334bbb12f3bf7067fa59920128266f4c6b25565ca67aab3c7adfe86f306324795767350f4d7912e67aa86568f1339ac91ea48affde6344178e21eead6e6275f090d84dcf907bc16e748ae279a05fd32e792ae1a78a6a187fa99c2e7767707041a242bcd29a6bea95f413bff07c307)
(br 70
(br 151
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 85
(pk 4 8 0xd16719ebe9f41ffb73)
(pk 7 20 0x564d72ae621476433551fbecb3679f259ab18d14dc1a97d66704f425f6f2310d357d92c56797dce5697cd54becee75a1398e0b5f9e27525397efa6a7a3835b3cdf13bec094d5df394cfaf4f115cd4ef24c6eb434573be661715f7c8b61a922bb555cc0b833e291fe6f7d863b8fd5417e7782121a33159bc5df4f45704e5f9222bbebbff3ec307))))
(br 177
(pk 6 12 0xec2b454f60b0215ac76c1ec67ac0957fcced3a6839057f163ca398cfef2ff162ca88878c35b4dbb338388ed34bf)
(br 191
(pk 3 7 0x2dff44efb02ab41)
(br 197
(pk 6 15 0xf5133e921644718ad212a6a1e4f115b0ddc11f4d43e0a1a456c047182123af129227a44aabd5d2b70a6ee62fc55bd5b3517e4ef3)
(pk 7 17 0xfa12273f34ad86a7afb092b46ab62b1f9ee314e763bb0b056d9570d3c43c222aeabfc8b063b0b16d0ff23b50f57d6d5733da84be8ae21a61ee7a7605e69a03c4ed6aae34e3dfda9fc3fe80bbefe277d77825313bea95b15c7d6fa6827715ffbcd34bf))))))
(br 85
(br 159
(pk 5 11 0xdcc3abb732ae7c4f1829167b6e318912ae07a5f608bf3e2cf656f3)
(br 151
(pk 0 0 0x0)
(br 156
(pk 5 9 0xfe75bc5ffe6edcc7fbe41be82c94e546bdba7)
(pk 7 16 0x1563728c1551b54c1b529c9127e917e7c608b74a982538445fe9e901ada9959519df42d0f67d3d2b67c5447d39ebadb7145929cda6a3c56aba532ac93d558489f182b6177d01d3230fb4c06da467c64aad54ac75c16c70d03bd10697d63bc4ee7c56dbff34e0e45b69b3cbbba92ae7899da2a496d7a755de5b3e255c5c791b69adb4eee0e271d3d5df))))
(br 180
(br 95
(pk 5 9 0x962ede246b2fa3c56dbdb4de27825b6f967a6834f4eeb33e3bed305953fdc1df)
(br 141
(pk 3 4 0xe0cd3beb6a1)
(br 174
(pk 7 13 0x5f768dafa6ef13d829b4852da7c57f387e754e3552fca6be3d1afb76533752ab3a1a1fbe29bacd66d537d3d3b97d4a7c345707016beda4a7318bafd34d37c118a48b805f5dc575bd1)
(br 181
(pk 7 15 0x7743bedf4dc6efba22733a9d25765db74b7dbe89e6a111c7bb7838f2546b935f6793f3eea8c43dd778b4efb08f58dbc3cc49174ac8683dd6845f45fb4e6d0ad3692235dce07a9e39b5cc4dc7a349a6d39f1edea783d30974eee8d2be259bbeba27f3)
(br 145
(pk 6 11 0x2759d475769cda0eab3387eeeb73eb15a61f1be91aeab2cfb8337d61f68c30dce92ef1e117e87aa3f)
(br 187
(pk 7 13 0xce9627750bea490e852d244917eb9264aed01cf6a41e75addadc17419e9ae00b4549be329aaa99366531565a9750d24481f539c83630bf528769c5a9d4ca924530e525f27ec7ce4708d)
(pk 7 15 0x85e66f0e2fc42f304e1d9c687ab8bfe0d0fd704f44165fb84e42f31afaacbef39a29a18fb9c2672fd89da67846becb8a6c755eb0be89b9b1e8b00a1db90e68869aefb13a1cbf07e7a167ddce192426ef33ad1438074f9ec3f1eaa8fd573ab5da35fad371d85cdd7308894fac1e7a2f77c18766e9abbd38341e2755c1e2e55d8c74568d37e0da7ce2fd6e9)))))))
(br 95
(br 73
(pk 5 9 0x52eb8b9f894869adf09d4f063efe4fb0b83a69a0bb7494ea533afed54be9ec1)
(pk 7 15 0x29e383845d4e583533299b6baad8f286232942d39a919df1ff63df4d0eae11ff0f9232efdd13be9620cf71df69843bf48da7c5a7527a2b59d275beb71543be3ff7c6f1f39cd4eea6ea7a37df922feb527afadc3e57c9e08845671b3ffbe31cd7fa2686754ba67a432f93afa2bb713ef9))
(br 145
(br 174
(pk 7 13 0xce638c5c0ba93f0743a7b646ab0fdda255d568d9c3183e9cfcd38bf4342f898c5d9d489fb4c63f31b22c359f5ef148fcdc371bc4c6ce8512b4eaa31bcbad4319f8c5a22756a18cb2ccc9f2fc09559d125862d167a678e3bb25b4411376227d6c70df25f82d4716d0ef83112b69f1821784173f437066fa7638377ef8ccf6a4feb0777)
(br 156
(pk 7 14 0x8717769bf1b4859fa725bb86b0be275370bf6aa8a6199bf2a92aa8e0cba5be217ed2cb1215330250128666fc1cb6773c4df8fc83ccc35ab039f23abe8b5c6784f8b4eed0a41cd5547a26b3e245b096ade3f79)
(br 90
(pk 5 9 0x2b4c45c465da481f17ac5a35bb69b50d391d2899ac3a99563)
(pk 7 18 0x1a90687155339f69cd73b89ca228ba811cf5329866cfc598b756b6a20f78d5bde58ec4c6ce7535a88c48948ce7d8c94a2e44d76e6d38c51363173a889773d74c672ea6756b0cdcf9ad1283bb87da8a8d6d5e608eb4a2bb21f198b750f8b65aac49045a0f310ad16adacfc4a138b4c6fdddcce3397ed62cbf7de2ac78be3d5))))
(br 160
(br 191
(pk 3 4 0x2baaf837d)
(br 141
(pk 2 2 0xfaab)
(br 174
(pk 6 11 0x33d819a09d6d55add2411eada998c68ae7445f74427dead8ae31b6a682e9dd87d5b6d6069aac417a745ab74eb)
(pk 7 17 0x6a4b1d57acc73ab86e88dcf45f6c7a2c07b1b47736b0974750ddb354fa40d75da3f4301e0cd13d1f84b1c6f91e3f3d4d53e900bb74e8728802fa6b0bb59184a6d2017d7429e0da700ba3441aae1ca9f52d76274392c70618ee7ac9f1e7aa7bb4c1))))
(br 190
(br 141
(pk 3 5 0x34eab7da14b)
(br 174
(pk 5 9 0xaa6a0386d2525db46fa5766b043ae5db44cc2e5648d5762f560d1b5d16bd)
(br 100
(pk 5 10 0xbe5b45683cf16fa58e2e00282daa2e5d355904d709792915353d1f)
(br 120
(pk 6 13 0x2fc7cb7ba18bedf4273da91fb7c27d52a7043ecc47b833ba8b6f84a26fa758da1f2dee8ff3c15aa5be1604f881f4b7b68a61bb7994c3d5)
(br 105
(pk 7 16 0xfb3c5573d5c3daa9d43e0dbe56cb0603df66a7aee9c6b3d038b87aec55573ec1f9f8302dc1e9f73ab218399a8d436f9ce62da7070e2af834286910343f9c2af787a88daab2ae51706554fd38ccc34ccc91d6fb741ea23b540e2446615aaa3ec73c9a9bc02c73c98b78876ce74d74efb570c1)
(pk 5 13 0xc78317e8742bb437dad820e1d8ab2b6eb9eb387bd6a2634676309c8c37de7b))))))
(pk 6 13 0x1f87dc19273d54fa87821a9fba6b156487598ffcc1f631dd8be8a6c437331fab2fbce0fc3fcf09cbce496dbdc1d5cf636bed592ed8ddea73ddc1bee0b78b69))))))))))))
(br 197
(br 177
(br 199
(br 145
(pk 3 5 0x8b5871357b3)
(br 185
(pk 5 12 0x3cc4f1a767ab79a5ba46ed0c5d4379809e69ef4922eb16cef3abb32f)
(br 190
(pk 6 12 0x5ed48eaaa1a4d5fd8fb4b4917f7b15c2e962fc04bb20c568bd2c42b0adaead2de68766032f)
(pk 7 19 0xb32fcb98b50d76d6aade157a4cbcccf553a3d550f233ed3d9066b4b1dd103323141f314a998bcce88ec5afeef3de1063ee112abb822d06bec8307b77ae3a9686cc641e330c840cc738afcd67db44c45c569128ad27b5bae7bf5a3a9a7655bb0fc1ff6aa8e1d0fde41e7a4de32aa62fb9252d672013ee8611b3ab2b))))
(br 189
(pk 3 5 0x4140aa56791df)
(br 185
(pk 5 12 0x1d58b5db4e3a2427b3f3086dec4352d244e0be6bf812f)
(br 211
(pk 6 11 0xfd0e32f32f029e6870113cf8af8f0027c422bb0a0e27f5dcd79935e72d1cfe821987e75e6bb43ba95)
(br 190
(pk 6 11 0xf34754f47e74140abe3c82f34710d7d491c45ad9576872a044b38bfbac1d293f62e2a9067202bb02a021e3ba5ad76b079c8e1)
(br 120
(pk 5 11 0x77336fce57e2d8b690ac7c80cc77eb639adfd56ed0e5f92f3)
(br 141
(pk 1 1 0xd1)
(br 161
(pk 4 7 0x176419192477e6ce27a1)
(br 196
(pk 6 12 0x798fc85234d42412b3d0f42aaafa1a388257252e15aaafe32f8566425086a0978f)
(pk 7 20 0x153f91dabbcc7c47682d391df2098f5fafaa959d007bfe19a180e7018ec2819aab5fc22ac3057cacbfa7688eb466d27f798f22c7e0a790d630f799d82553a23f993debf169589983baa1e3f41be15d98650aab094df0bf9a4a74a8885e74fb991562de683ac670a55c5d9e4f60e246d12a8c83f0f598667a1f84bc2b4ed12382a2cb309be4f))))))))))
(br 183
(br 185
(pk 7 17 0xbf099b66cd8849ee78c4ac8ee8c50a2a69e9dd61993e1d8a133219d79d9e78fbb4934221937404dd43b30f97d60c5bfc6f21e90187d0dd49391d1abe688b57ff99e3eb5ec8bf4386bcdd10e1f79ba92bf66ed24da2bffd88bffc295)
(br 199
(br 145
(pk 0 0 0x0)
(br 176
(pk 0 0 0x0)
(br 178
(pk 6 13 0xeb5f7aed91656e117e7d8b56c5326295cc22fa3705e6e9c96e1886792e1e6cb84bd707adef62b32b)
(pk 7 13 0x3d41651dbe9a882360a8a4143ce1f1dd24dd62fe581f057b3111c6b04c4d8c6adb21a8fd984a199cc5f6b319168ebb093ed147dbdd76aa71f3eef33eb97083ab9bbf03d272b6363d1fb9e8f3bf7d67c6b7f6621da2c16cc5edf641b18daacfd0c0b662d00ceed6876e12b))))
(br 117
(pk 6 12 0x679a9b039dff91c3c18bf118aac55a55c4f6129b8535e67f3a1dfe7a1a3aff57261248ffaecdb6857cc3adaf3053cddd08790c76d292ff56f3426d93b3092b)
(br 180
(br 176
(pk 5 15 0x6d63075bfe9a474223c99f9ebcd0c9f23)
(br 119
(pk 5 12 0x862d43874573dfd7da287394304750e85b4fe67c393)
(br 178
(pk 7 18 0x3ec14089b09f39cc179aacb673241687ca026748ff97d8a17d847eb5fe09bc36ccce09ab26d1b490ea19565dee2d208f0391ae620b56ada1af93c36070f23119304efb5cc220748f35f1a86ab0b5e6ec2f84589ebbfeb302d7d7634796f018db1799ce8813369d0567bcce4bf2f8bf04de690272865ed6d064d7685f1)
(br 161
(pk 0 0 0x0)
(br 151
(pk 0 0 0x0)
(br 205
(pk 7 16 0x24af8b485b534cf7f1d43b25fc6b9908880f827e86741a87fc63fe1e859d0c1c751d20c73e19dd6c583ce81f538b69516379e3fbbafd241e76ad357c9e01f4a8b3920e0826d67ed7ebeb67a2d4dbb)
(pk 6 15 0x1b41c340d670f14e7079ed59fc16b4384131b4c73cd94f832df368dad9fec9942b690f5b36c2738c045ff7d96847100a93d04c1e462ff3c8ee88e117f235dcd)))))))
(br 176
(pk 4 8 0x3162e7e1feca18391ff)
(br 178
(pk 6 15 0x1b2bb1697e930b3cf19c34110cf43577fcce0fbfd2275b0bdab258357e2ad67372709f4d436b708cc5fbcc29c9d)
(br 162
(pk 5 9 0x6333e786ffd2b6d635ebf15a08b49bed663131fda4de79f25)
(br 161
(pk 0 0 0x0)
(br 141
(pk 0 0 0x0)
(br 200
(pk 5 10 0x96f35edac620a3f7dc30fd9e0fc9a18d41c514111b5b1f5d91c246a0bd72e1)
(br 182
(pk 4 8 0x856dfdb2311f8d98a3ffe2d23df4d)
(br 142
(pk 4 8 0x3f9fc8f04261013a73ca66ab8af3)
(br 186
(pk 5 9 0x18c221ed2ccf1d899bf20e47fc361fef75c156e102af8f)
(br 194
(pk 4 7 0x22b640abb41ca0e2d23)
(br 198
(pk 6 14 0x866a0aab930984045882f67f1850152dab794b2e39343ffb22e437abcdf6123c1fc28e679b57c5a478b4d)
(pk 7 19 0xd61bbf2f8eb5adecb61b1dd7b16cb9384656f9312cf39e8a8476d40a93c608a1d7e0e0fc1765097e051a47fc2343fc486b0c229a2fccf2d86d2e4d16123fe136631a95f4d4317c5feca1b647feec1d8bf7e43403fc8f16127087bccfd8b09435f47))))))))))))))))
(br 191
(br 189
(pk 5 12 0x2ec0e15b79a69787a4f62bff62c556d35e614563648e14d566b646d62d67df)
(br 180
(br 196
(pk 5 10 0x787e35fcf39a6d2f08385f5a2be9b8c43fe541a2b049a1f9eaa975fed)
(pk 7 23 0x2a8eb1dda7a3f7f1ee6c5cee22a73050a196cc738bfe81f9592b95f60e898c5e75850ceeb32becd1fcbd45c1768e6dcde6862f1797cadc98ab670fffc12379fa80f285f0bcf59a2de7aab79cd2e168bd08f7937983f117ab979d468780c1a5728bd57e85f0a6bcf5c92f65e433a9bae58547f7c3b799fd046909567908f20bcd7c6f185))
(br 117
(pk 5 11 0x68bcd14152e797f9550eec625e6b90a2819dd56f34d06c0ceef32f55a6dd857d)
(br 190
(pk 7 17 0xbe22b3c29541b05ade584559e5c058454bd7eedf48ffa08821e2ae53973cabe0acf7d198bb8a86e4151135437d9788cbff98bd6e90a0908f168eb797fd02e6d9d45c2be0b67eb3fddcb)
(br 141
(pk 0 0 0x0)
(br 100
(pk 6 14 0xb83bfe5e1a9a33e1e2f19ff84aae14da047301ae7ceefcae22b97f87c3d6da83e0b7f2f7d4d6f3fbd46cfe13d6b72c1a8f63bcacf16a0df)
(br 199
(pk 5 11 0x917848aa3bbf17dd9a87c6f6b84df0d365af887598b08c95d)
(br 120
(pk 6 12 0xcebe1b4957e099d2636c6c4f5079dce62fb6ffa19433fb3c648d0c8b0c982f583f1c1404f591d8b414d31ffbb)
(pk 7 15 0xf845262f60b08b0f9a8fbc1472320d515076222d008cc045b180576343e133117dfc9b22a097f0b2388e3dc35160f4221b09dffa08a07faaa1b3d1c0defd90d09c61e1b32639c282fc9504cd268e2afc9fcef087b50f408b598dfe12c599559c66a5e1e045aac737e5fdcd4add85)))))))))
(br 189
(br 145
(pk 7 21 0xd6b66d0999d4158b07150209b44da45fa004ea5c144cdf4768a15ada2828998ef18f60fc69664f844b8f26af8eec031b7ded01350275dd5a020781a62a1b4353e85011da29d6ec7d03c0d3298edf5bd9cfa16cf150f838d7e7e2d6795bdc2b1762a168119429dec85de51552b68afa151c502b67ced8113d28d95d82df9356826c662dedac09e208acffba5a3)
(br 200
(br 176
(pk 3 4 0x425e9a4d533d2b)
(br 180
(pk 5 9 0xdaf317838782a6bec6e6bdd763534d798e40958bb3cf)
(pk 7 17 0xcf0cd0885da527786b1c3d8dcd40aeecc02eb95449482738d87eaab3637ab8488bbf3cc679e2f6037ae74d3d64978b384bcd90978d8ec8d0e9b4eb9621d88488e13d4d2cf59c97a9d2954f4e9a8963626641c55e4bfb0d25a101f3c354a5d1c96f31837d9d14ee60175d4a0ad36a294ee72cc725d7360d98e77da2d3384bc7c145edcde69b8b)))
(br 155
(pk 5 15 0xa6fb2a96a50f84f7eaa661889ec0d8152ded8df6986b7ba044e01fe5e9af3)
(br 180
(pk 6 17 0x1112f678be905836110597ff7680e1f559e5ce5b436afdcc5e67391f9727a6bcc6d677f1f8bdb6d34d79c931a6936abf9c9798c6d0ece1a3f79bf96e99cb6cb)
(br 185
(pk 6 17 0x19e4b1e91a2c29a248a4627bcc8a1e752313de72c4cfe06cc4b3179e7a6ee61ecb612f5a6ed022dcecc5752032a01dea7ac74ff9c8ca0bcf5753af)
(pk 7 12 0xcf155b42877d9154dda851c43ef23becbce46642b6c090a7b1fdc174cbc04771b2ff5fe19ff835ffd62a1c6c548c7304080446cedccdc348da463fc91f9c8dee9ce7cf1b9805491b696eee11b59e72266875cb))))))
(br 117
(br 180
(br 187
(pk 6 12 0x4712978fc3c0e19f7d0d76e643713b9b192e1d1dde866c56b440e3b91971f819fc54f27a3f178d3992f3)
(pk 7 16 0x394e1f169ee3f0afc02063fd50f8fc364c557f0d8409853b4a6c1bc3e104eae95c5941b840cfb9939f2f1da011dc247fc34e6487b9d40c913b9bc68defa2b694981c5c2ec46eac743d56170f860a9d92b3d1c3d84bd0c0e01eb6ae0f3d01bee643274be97730bc06a533a21ef49558ba50929026ad2a4ee6879af3))
(br 185
(br 187
(pk 6 14 0x86ffa27dcca1236e65efa1e2e25e0677499220cbbb9919fda221e14505d988ef6ff16e677244d9e97064bffc9)
(pk 7 17 0x2e23eb7374cb16ed02b734d4509a48470883f0ce69ac59e4d155beb734d7449253570ca29abfe5354585548890846182c6b8415b9a6f7e052132934d688cd246041b864c9bb98cd242ab243d1515bbdd1fb3391bcf708819dc3b009d19848c0bdc6acd68ff1d4976af))
(br 190
(pk 7 16 0x3e55ff3b58b0165d4beb79e83e7b77fd1c3c2387af0967eb00d24f58b55b919e19bfaf2379a1c164391d2da5201bfddc047ebd8ec7f27b6f3d465f49b053fd588737d20b3543460afa177f0545abb3148dd591f73055f781c3e949125ed560b5b22c3dc61)
(pk 6 12 0x7f4306a7cc45e861eef3545399e448063284bc03351b13e4836c7558773431f62ceef34d))))
(br 199
(br 145
(pk 4 6 0xf62b3107c06fb9953)
(br 185
(br 207
(pk 6 13 0x15d28620d279cb431d111d1ec14ba136bf6362125755da6b4d08bb50c7c1dfb55c8eeb8beaf)
(br 186
(pk 6 12 0x9ace8655838bf58a88b34c4bc791d22f0ae408be81391976fd31a97d0c4bd06acd3915768cc913514c4656e93963cb)
(pk 7 19 0x208a44cdf52d7acf3c5482e43da6bb414fae55ef3599ae5841d959a1bcd8b495d0db45adf43c415e0e46f3aa2bbc749fa637bcd05964b342a1af45b6f113d378fc718e6f6896e8a8544a0992b0fba7b798e83ee5d4ca77bebad705667b9e8a194bb5ba6537bf)))
(br 180
(br 141
(pk 4 9 0x1562f2abeddb8e5567a147822bf6d434b)
(br 143
(pk 3 7 0x474b27b4999434d)
(br 187
(pk 7 14 0x84c40ebc6f43038ae57dfc8fc75ab62d5ed17dc617b1bead5d8ac36f21b1c3fd422432f7dcb8099f71b3f29ecf4ca0a1209129b2445e75a20293037d67a4a422defa0a47ef5987ea8445abe4862fa7f77dfceb0d80c65f59e9078dddcb)
(br 203
(pk 7 15 0x271b6882be85c6d56ce3ac704a2d68adbeefc83cfb4082047a095f7f27de9024ab1acc025fb050d313eaf7679c2feb50cd81162fbab168fe12117b9162a3b543e21a5a2c71d3ee3e2f42238a5f7fd6864bfe87715750b1fd9f823d1a2751ec67b48411ec7093e5c2ffb4703d8f16a0cb04eec0f49fb3ad16d984cd)
(br 194
(pk 5 10 0x134b156a8b5323b445452923c2bf93d32ed)
(br 192
(pk 6 13 0x3dd4cfc97bea0ccb3dad8b747e0d3ce0b3c44ff1164bcaa6504eb3d8b1e1e40e2ca0c2fc95)
(br 120
(pk 6 11 0x108923c6c3692cf9e9ab748a7d75984979d485bca7f45a650d375815fa98738f1b4d41bb)
(br 100
(pk 6 13 0x55397c2d5c2243da2fdefb15cafa0f0be4c6406c6fb0eb26a11b7d0be2532ce2ac6e1315b2f04dda2b4d67dcce3bee9)
(br 210
(pk 6 11 0xa556622ab637d707562d5d55afc7b3ea6a18b6ccbc1f1daab49dbe949e4bd55db8e5da6a9fdc1)
(br 219
(pk 5 14 0x48f59ad979ea99f6e80c0eff64bba08b63bed4be8fc55735dc1)
(br 228
(pk 7 15 0xa04bb5027e178f751e97ad8b46c7c01fd98979cc5ea7f50c7b665998806cea557f6de865fac7afa865e7d0f9d432f031d433f20a7a3e93235818b817de8632a05ca7d962c3ed749d5679e03e3534c6141ed)
(pk 7 13 0x853474761a841456085c763f3d4b303330cf5fb37fd1d170f4d212f13a6aadebf687ac5e429a5e1f86edbb10c11d7a991519e547eb6d63f25ece3c2f1e0e2e178fbb330e9))))))))))))
(br 190
(pk 7 17 0x25bec3c23146dcf2353745ed6b319e7b87ef2446c130e9167ac791249aecd4bcdcb0fe4c22ed79c83d6cbe15375d1c1407b5bfb046cc6c7a419d4707afa4bb966a1e4f694b59e7bae863e0fe2c11e1a557b421d590c49a922b63748295)
(br 120
(br 187
(pk 6 12 0xd41b84fba28f9053e32212c58634ad9ceb532ec596c8c8a4c2f746454d7622e1294d158b091ff7e2f723797b6b98c2aa863f25)
(br 182
(pk 6 13 0x473582e81b5e8e1f32a6cf2f60398bbfdf099e19c8131975ce59e82865e4575e68c536104b3d66626b9794d34be0ef269c8b06ef2387d8b9325)
(pk 7 15 0x13429c2d554e9ca6e789374481eab0a6a19d3506d54d614d0a1aaa87adb786d6e9864a4286fac75b35323e0b4d47d06eca2c150cbc3d8cbf23b4f86a361fe7820f3a2482129a5e1484d5059f254704f838b)))
(pk 6 17 0xf2899fbec16784aac2868e0548f042614d1ff7e3b2f04f5dc159bbf2a9c649af54fa9de75419a4f39e5b13d76545f0cd47d8b45))))))
(br 185
(br 159
(br 176
(pk 5 9 0x476bde37964b3e4113362df9c6aa53b3fe1f)
(br 89
(pk 5 10 0x135c485fcd5d250f820090d58a9625d56516b161ebd6a8af5bfa8192f3)
(br 95
(pk 5 12 0xd5d94d5a6c1a4a431492904d5a583555025fa29345f55c42ccbc57d537b)
(br 174
(pk 6 14 0x15fac119a9a58b9564cc3e4620d5b29d1757e2998e3ea6ad2f5ec5ebda9c983efae382a6bdb57133098dec72416e20bae21f356c155d1)
(pk 7 14 0x8338d535d0e8a3450f04d7744574d704c5ad1212ba44b04b1d2dbcbcaeafa9e70d8b24a17987a1274aa72faa56228b4ed5857eaf3b31f1ae0138a474bcd0d2c1f4579c9aa2b53d61575515ad890de60bb31d5ea77b)))))
(br 171
(br 207
(pk 6 14 0x653baa75b08907b213cb9beaaff8634b2b588377f204eae9fcb981ecbdff5cd2552e9f6190758b414920b56872f93)
(br 215
(pk 7 15 0x1494beb3d5048a710323a4eefab6e8874bcee43cce31c37391d22dae2e81d64379573d0889f9c8e95c4ee553572f411eae9152ee5075e27b4ae2774e25ff7f849de97543cbd7143841cf48dba4e0e68a79922e87ab)
(br 119
(pk 6 11 0x752527b13cde2f102b67cad0f4339e920d5926ea33769569255a1d49af6624548eb1b7816ac398f32ac890ee797b932ab3c9ecdb67fcbe81)
(br 231
(pk 7 16 0x31b7d50f318c195f8ad716b4924a1e70cac66d71cf63a4b58df49dc678cb5727bcad79e4c8ff86bb88d76661a7a6f7e7f9b0333c644b32241e33d0f0146a1f7e71550f25b6ccb89714baa9211cda11233988e112375e8f20e089e460d2d0f8dfc52caace71e24073aea7238ae39cd705ab2f)
(pk 5 9 0x1cd264cf89e24d5f9b4d8129c57b7f4f756040ab29c53d933eb88189ec4f7f771cbfc1)))))
(br 174
(br 106
(pk 7 14 0x17fab6aac53488ca715b5c5595593c535505f539196f564bfe8d85a74bc0cc934710d7a5eb6141a8e90c8a9296f530d037d3d6f949b39f3b97be85ca099ad8580cea91697956cf4103a31deb)
(br 94
(pk 6 12 0x2b1182a94b2e17b6918c82b679e42918cbd4f809dec15597aa92302bd2f1a0551c59e2b0091856266cfde791e8d2a05196b2f431f)
(br 90
(pk 6 13 0x258750459d02a98180476edca46f4a0402754841320bca113ba90a3b232e169d41231deb2f)
(pk 7 14 0x14417d056567a626525289f5a2cbc854592813691a98f63b09f1d964ae48da2664652367a46faceab1dba41192a8553296b476615af828ed2fa5452c70a325e3fbc00409571a6da5e3eecf3a3adeda4f1dcdf9c4914ea6771640cdee7cee17285e16522063b23a41d9188967c6432a7662997e52385f95b48c53e390ce918ef597))))
(br 178
(pk 6 10 0x3f2f3520cccf6d5b79c33cc24f3098639097959868871979c3de56798f8240963f96785)
(br 176
(pk 3 4 0x4539233d)
(br 180
(pk 7 15 0xd836d5272e8c811411ae77de368198df658da834ba191f07eb624b13d5464176636bcc6836ef79ba4b43345568286f349de071cbcf1d51203ec426a850034b52e80e1ea52d240099f27d554e7deab6beaf)
(br 186
(pk 6 12 0x219f71923359ad04be920dd2090c173a4978f039e63421d04fa829f6f6b96ee33d39)
(pk 7 21 0x2f02e4672a5b497e6170a4275636f54b3b80d1979de78966d7da4b32e65d1944f79acce8032341aafb99198f3cf1f58fe6285eb343cf0c8ee9efc55198219411dd2f4163cc4f35c8dd3a8d831dcf13c76bc349f3d39471897a2a09c8117d23a0ba86f31d9c91acea9e904ceb))))))))
(br 190
(br 151
(pk 3 4 0x8a41d65dd)
(br 120
(br 100
(pk 5 10 0x6ad9551a87c987b84551f973848cac7dc246cf47056859eda2666a3e0b5aff)
(pk 7 19 0x1d2f14db56c767d2c19c82c911b535d887016dcf0af99ce8691bec2fe701973afafb7701f78b56ff8532ffd7d543c5163dfcfeaa1edb9cacaa5dc2722d158daf891a8de5835308999c9a8b73a1afbf8fb1663a9315303d66bb36c2425609e75fd61be91f23f36fa1e421e58b68fdbdff3909c97ebcf))
(br 187
(br 119
(pk 5 11 0x17b0e87b7989ae0e34c20f0b092c599c51cc56bea7f939)
(br 116
(pk 4 10 0x4e206936f7aa182ce4676f84550e95f)
(br 104
(pk 6 15 0x1a2bd9cba0b2115678cd7cbda1231bfe63a1a1c6c1685573971386c5343cad6bb035f2b0f1cfbf970fc9215f212f04c6c8c0e9)
(pk 7 15 0x869a09ae867dcbca62a87795818559e845efc9f7392b0590978cd0c4627aaa4d76ce1a81c8ea9c7173ebb0320a10ccbcc8ff087aac77aef1f8020991ff6cb5bb4744f43b94e57665c2bf3c8b66686791cc6d0f9cd78400e66461a67de6bba2d91c3f901c136cafa41b1e4c889e5c34f41fc2cf0bff2f2dd50f2b0fc9))))
(br 171
(br 100
(pk 6 12 0xab66125efb0a78e1b45b94e031b5cc551f87e0735015cc8aa57bed1c2c86a967a99eff1a8fdda8986c7e7f89bb5b3bc7afad6f2547a362a875b0f351f)
(br 105
(br 103
(pk 6 15 0x6f55951d87c3d9ef261a1e1d2c8f094167901638eb587ac1c1160cb9878b980a1d998ff407ba0b058e86553a2891f5f67d922e4c0ab5d931b059522a19aaaddff)
(pk 7 13 0x1f66bd166ad0e82956aa888bfeff4d5732ed5417fc48aad998fb902ed1735418d41e3f7617350395f922568fed5a5e07147b9b1eb79a8f53da30ec1e86aa7a1efec0eb22cbd94efec1f63146c62009b2ae5cd16cc1afdab2440637047d3d7d8ad58dff93))
(pk 7 13 0x6f2ef03926bd8de71a86b17d55926de3b23105fddfc04165ed1d5bec3a86fe0a6ce40bf65f23bce5cb6171b79698afc8d1317b1dbcf723b8856238829cc33e6cfb9c0c02cbe0bb41c51d665b49ff7dc5)))
(pk 7 16 0x19c6eb20b0cc2d332a97d1b5e3f439c9d023543db16fca99bc1ddd926b3656afade06d2677765ced3fe24b558b679e482fb6786ba2abad0d6a08b2f329e289a481e96f33893767d9e266a573004ceab6b765ffa386a8e5e1e1f81c3e91f0bb2e74c8e5c3ddf02f165daa09baefb7f475d87a1dcc543)))))
(br 180
(br 187
(br 119
(pk 6 14 0xd835ec2c8dfa67a8616032ffe508eb1396f02a334d57d5f94324fe86ce823d0f6f31aa769)
(br 203
(pk 5 10 0x157e464751bcc1946f541799c97af858bdf91f)
(br 172
(pk 6 11 0x67de7a05b5812971787b399c6ddf18861e5e4952dd4f2a7211f8a8ca181b94e1f0715f8d7fc0d26be0b52211536273b81c3d2d7f7b1)
(br 141
(pk 3 5 0x85f92f0123)
(br 201
(pk 5 14 0x52320b21ab6839c65491af99d04671ff11c25ef3)
(br 213
(pk 6 14 0xc93dbfba19da6a508b675bd3daf031950d0f5dfdc745a8695f46093940d8efeffc57e1a2752be8664bc73078feec2625a4bfbff24c25e02f3)
(pk 7 14 0x1abdc21d773dd781c54a685fcab763a2aa62203b7a9ebc629e56b122a78c0ebdb100c4ecebdcb0546cee670d1584bc3f29890f8e4af808e9fff5d11cd046dca7218197b5b84bdad80703d90f5e5c6b80c2d43fe310fcafcc59f5f99cc4f7928255e13a04cf73abe9)))))))
(br 151
(pk 4 5 0x3afc9e82c960a3b05c1)
(br 203
(br 159
(pk 3 5 0x7d98aa9d48b7f)
(br 145
(pk 0 0 0x0)
(br 100
(pk 5 10 0xbc7dca9c552b6087d458871fbdc4253f9780c99f65c6e10e6a83cb545a3)
(br 90
(pk 5 11 0xd80838c27f03eb30124c902935ccfc66143c123689d)
(br 205
(pk 6 13 0xab7d3f83fec3e3f43905fc04acd039c2b3dd4eafcacfd87ec251b1be8114aaffb884a025c7f7bb7b18d9fc065948b50ce9ca5a3)
(pk 7 15 0x3d3a070f15fbe8787c911b071230aab995fad82c6ddf97c10185458fb7db8aac434ade705909ee5efe375397b7aa92f67f29fe9921367d316bb07ebfcf408ec7a651ccaaac1505ff356c10985036b89e718b21f1fc2472c3385233a5e645dacc661233a8782673d2143e33f888becceebf6880105c23f439c9d35eac3380aac1c61439cd4597))))))
(br 207
(pk 6 18 0x1b5f87ddbea1caa26d3fe4c242e6efdd7a5f5563646f04dae6adaba54d719a0b26a30eda66918787eed0e0f5374e4a6dc15f)
(br 141
(pk 4 7 0xefdfdd75b232ac2d4196477f2f93)
(br 145
(pk 4 5 0x1f465f918cc9ddf743)
(br 119
(pk 6 14 0x4264850545a1d36482c5548b3888b2bfab43b397c9a0806489eb381f9e0853a154781dfc751e0cda4c7522aaa009ad5335458c87fa8bc2c8a9711e9709f73b7b)
(br 215
(br 171
(pk 7 13 0x135560d28715a3fc16759aa87b82e0d2f4378b50e94382ce6790712a10c7f94374956bf0887d6618f2ad9ceaa0cb34316a697843ce2d1ba4bf2a1c5e3d7fcf6ae0fc83fe979539317869e49a833106c16c7a6b6c6536affc3f845bd5f1853fe86fb41792a1eaab98b78c345a1fa6a59cfbf071bb)
(pk 5 12 0x4b25fab844797bd5fcaa4fbd5dfc22bb4711f6a994c558792255d1c6d9e95d8515))
(br 219
(pk 6 15 0x170f18e54ee538d9787303ca022c9ee81bb0aacde94cbc039ebed9eefd77fc730f5309c110fbc3fd2fb2f3aab839a7ced58a7ae87d1471d55688f539a7723)
(br 137
(pk 5 9 0x7f0d3b9226c62bd8ba7b10d3da9dc4b8fda9)
(br 205
(pk 7 19 0x5d91d2050e1e460f236b49a82a59cbc645c408b636bf67844d5a67b5ff5f3ff233ae53fceec4861990d4d0e1e1f6af662f7715e9b408bc0dce626bbaf40918a5fc3e77232ad997d026cce92a600f2b5b3cf43e81bda7b258fe1e639d7135cbe814d271d721d3da1aafd857f955896643cd7f672e0d7a46f79fdf647cf90ef326ae1)
(br 95
(pk 7 17 0x1eaa40e6558c36814d41230231b0d5cc730714f665f69a8349afc2bf39b5f989b41237d88e91914cde316dd9545a863f530d237da6eb0c666b224468f224c73c2492f01c354c55731cd7613)
(pk 7 18 0x1a150f86a1c3c2ad27b35c59f3c856a487155fec5643681ce5e643f153d55822ac781d7606a720cafd0e7fb0943e7f5f53b5b34a6fee6b5712f0ca33f7b1943e95589ccd020597a083c7e25cd0c3f2a0e70983f84d543f4d5cd19f0a09b0a09078fd0f4cbdfd91a68ab0597c2550584b4ef08aec83ab6b66a99dd9ce8d91c1a2ca6c607432f05eded6a3a9cd1b23f5)))))))))))))
(br 200
(br 141
(pk 3 4 0x41aa3f33eb)
(br 162
(pk 6 11 0x178a4bcc8ef1621a4e128b9844678c6f8419e2f3891a8f91c53147c9fddbc7ce71b13362cd40cfbe819158d6e4c4ea5897eb)
(br 145
(pk 0 0 0x0)
(br 120
(pk 7 16 0x1df8fe097ace14d0fb0ef04dc25aabb62c1f5ac15563a1e1199547f0c671faa97e7a9a6ada388723ef598907eb6bb5531850cd58b1f0de3b851413033b9183329a9550f05b7c39c6aaab3291b59fc69a3198c17dfc26f16a9cd0116ab091bed151c0f5535847e4eb)
(pk 6 15 0x434ad81e3e6a86a2a3aec1e8a3ec5b3d0c33d96123ef127a6a650088f5b83484b29f464899cd1f795)))))
(br 187
(pk 7 18 0x437f532321ca5661980918daf709fc3709c9832f79817b781c26deaa6f3a041915a163f7e59e3ad62de2e3f091987b00677244110b7a80698c1a900cf2e7d2c227abc552fb7b498637e402a0597440163037d49d31ed9e3441300be9a98816f568af7942edec6fa074d9e3312d88cad62a332edf0c7e416460e67fdf)
(br 120
(br 184
(pk 5 10 0x1a9f608c858effa69e64633260f815adf39)
(br 182
(pk 6 15 0xfcbec541430e4bd1d4c477f53747fce8ade1fceb5fa8b43e7a06989ca47f2c18cd55afc0c4e6c5e1b5c4e50fbcee1219ca3934d)
(br 186
(pk 6 14 0x2ee135454d1c83f0fe1d4c39cd4626d6d0e4d7c857b5b0d2a96ff07eb30941c6ce32220d3bdd1061d8ea4d464a5351467fad8d5fd15342afc9)
(pk 7 16 0xa41e130d54b7ff5d93e021adda3891faf34d04555f7bfbd277395b2dc9213a8739ce6c9b2314aed0e739c6d6c0ce743ba0735495b3228f263e94d9e1616f94bd48dfdc37c23323a683e4ce50d7dfea88c8efee89))))
(br 161
(pk 0 0 0x0)
(br 141
(pk 0 0 0x0)
(br 145
(pk 6 14 0xca2cc26ab15f48c099f42c6540bf20fc5235ec7b022a6bb8a7607d4c5c67f7522a238a990454c47bb6b8a46536f08a09d8d2db294d543e8584c2b2c1008cc1f2384c3)
(br 151
(pk 1 1 0x9)
(br 186
(pk 7 16 0xd5c4f7abff498c8efcc4669cf355b3fb7a90d451eaae7ad9a839dc7dc5dbd355b84a86b26266bb1ead9aefb790d09e93de414d1f9ae046b14bd1c62c544cc6690abfb8d1e55a28555b0465fd14fcbd541e3fc127a2c935c743)
(br 184
(pk 5 13 0x1f4fb48b16c336a8e5ed9502163bfe67cd0f15)
(br 178
(pk 7 15 0x14c6e09dc7d5222fc9f427bfde861916473417d5d9a9fddf465f6de7a1282306f220bfbec733ce720aaf4a3c27e576820b3fc08b44c24b6a4047f752cb7689964a576fb39a39e611a0f2ff09484e08866504fff4d51c0233)
(br 156
(pk 0 0 0x0)
(br 188
(pk 5 9 0x4247aa238671a6bf287f80e05faaeccf8d3508d2dbc9f5264733b28c891e2b5)
(br 198
(pk 5 11 0xa41d4c6a16fb2f2993ff8783c67a3faa19a1aa9ff0f3d668262457fd)
(pk 7 15 0x6f7dbe8137dc00b576c86c6692cf1cd4a4d5954cbfec214fd5b00c2c727c1c1913dc049f4d038d07d8df6a72cff221b5b599aa984beecb65b53017d770c70104da9e979346a35530184bde43c55bd9f75b55159effbc75e13ee8a09d16044d405d74d192ed132ecbf2ff1a8e07b0f526bb0101bec27704d341a8e13c135ffc3fbf)))))))))))))))))))))))
(br 177
(br 199
(br 189
(pk 7 15 0xeb0a686713d736f768050d55362511e67eaa1f113cee884e2a754e776a995c10e87dace5bf3aabcc5374e513a50f73b3c7ed6f320d490b6ba89af327236b2bb3062cfbcaa73aaeeaa98b6f8ea9a516b52af)
(br 185
(br 153
(pk 3 4 0x3b9c8ac391113dd)
(br 202
(pk 7 14 0x89805d4d490f88c1656861715a1b78568756bf947993a994758f40f273dca395af1c69cdd2c22879cafc15714eb99ee012bf9a3ac5a3a47916c5db3e51296fa9c861f2458f43cf7433100ae79d4ca6de467b134d03d804d53cd3e26074f56be4f)
(pk 7 16 0x1a7391d7235ecba4b110c5514ed3aacbbade375f1986f0c63bcaf287a2d6e47ac6e86556b638e3135c0a72ec6dd25348692df95ac0fb775f4e9675cdc330fe38177456dead7c9e37314b00d2e6a185a1aa6eb9447dd848e705cc79a76b7491cec58e657e038ebdcafe6b72ad88cac6866ad759e8e9)))
(br 145
(pk 6 15 0xb989167b804b3410ab67de9603324e0144d7754d6545a2408a9b4aa48b0097b2eed6e14ccdd96408ad09b48c7907660aaccc4da3c8f33863f)
(br 190
(br 109
(pk 6 12 0x74221f150398e7e1e05456aaba6f85db494dd87a4eeba4ebfb055763a87ae9768b9f162371da45cf76b43b3)
(pk 7 16 0x1f6c087dd6782d0c860d226a4587aaae67d89170a1e707b06e753370c73a99b9cf2c9443cea637432aa1e75311ed37bec0b8881e8a5be27d8da419f11a5e969f7985a31e5a4e723798b90acc16ed35a86ebd3acaa1e854a1bae5ef3bb))
(br 191
(pk 5 10 0x15cee276eb65f952cc77da182d6f67cad65696bb1703)
(br 180
(br 95
(pk 6 15 0x1bbec6efb8941562c36bf8bfb9cc223ba54cc708918b7287308a0a1a38f6ee4a59becbd769f2991aecaa4fda2ed08b69b3eb)
(br 120
(pk 4 9 0x3f6b1d4f804749edf9c3f5592f3)
(br 100
(pk 6 13 0xc71f152907cda4f3f0bc659c8e910b6bcd8bc77dc94116f1505e50caa82a72fbaa82f392a38894e6089391f686435daa65e9f0871cb44eb32f7991eb)
(pk 7 16 0x7e750c5dd16012f3710d5fb3dbed1bb5c8b5973b48cbd34c7f682190419cc8c7dda2fecf8250be25236b1087c8f250791d3ed6aa0bfbeb4de2e1d1fbdc17d6b19be70783cf64aed1527c0bc6cf766f058ddee4677494d347e1e87e8a9bcdf6ce627683f2b383935078e5216298fc5b097a394b5ba68bb5348c1edda5f78d))))
(pk 7 16 0xf41556fceb7494c6475956ede62a9b465a348ecf8beb1685c02ab20daddb0d241fe8a687bccbc1f6b16ba343120d9edc97a1e387a3f5d8f8ba1f7e0ebd55638fc7c5c66316d38a87dadd63bb50c5ca23f0314f585aeaa8fe5b7)))))))
(br 189
(br 153
(pk 0 0 0x0)
(br 174
(pk 6 13 0x2cef9d4298c5ceaad13bb8aa9f75104eaa67b9c280a943adf169e9d462787503008dabd95622efa959cec0bf62a8aaec2a2c91e3be75f1)
(br 145
(pk 4 7 0x7c566c4d70ac10923)
(pk 7 17 0x9a79bec1509082e72e3a840b9c0c39a089c06a50543246f0b4909d52425e4a00df3bdb7b189d4baab9cf3932cf305c09eaea7a984e87754831cf2c8de656da36aa854ad8152b91d493952c099ec8c3d151f93f054c57093e227cd391118d673e2f374af44847675c01524f8b659c9054e1ce46233ba239c08bdbfbcb15c83f30575))))
(br 95
(br 182
(pk 6 16 0x1fd66bb038bb7c09f70838cf456962b897c48c15cdfb1d94d7d4a823b841e897c738ff7d254a75d383e304f728aefb27)
(br 196
(pk 5 10 0x109c8f6a8f286aa5465c60ecdf2b1bd2fb1d0c358b3ca6e892c5f3ff)
(br 84
(pk 6 11 0x368291a6a18b3e2cdecec198e7ca1b5a75222aa320fe69d4bd0c3e6a94967ffe5d10fcb3e39df3f94e95252897)
(br 91
(br 183
(pk 5 12 0xae5fcaa52916a78f8bf2928bba7246472894f9aa511)
(pk 7 18 0x51378ad0c5c8e2239883038fd544e6206aa9b9889ff9be1e50fcea19fcbaa8aca790607436e270bb1111cc04d72f218caf8ea6e77f89cc45e275f398e85a5653f18b85ef88be26343650b98dd430fbb44fa4a2baa220498d273461b88b0239cd26a263e2274dca3ef494f23a9ba9188ea6a7918b9c958345d8efc1))
(pk 7 15 0x1bc37f9078ef9e82b3034a28871376d5f1d8833aaf8474e27ce2f89fff8c57170710a26962edf9cf46415f69b040471bfcfc5c8c28ff55232c967d08e77cde47430cfb7c8c81a862e237b5f0baf82b18e9da5911ff4c19531774fe8e2b431fba998f9df9c6f051591f3af8358ce854ea23fd4e0e5)))))
(br 89
(br 94
(pk 7 20 0xa5b5d53bfb8aedc7e0fdd8dfde92791369209d9f23d64187966b8e53469764f866470f8970d352595ee0b68b79d449e80b6e1bd2c5247aba0bad1e246b43848f965f1a3e2d72b0a535ba48f3d10dbd247892fcb2f8da51ba1850caf0def42af814bddf2c9257c8cbd0d3414de94ea1bf3ede674d3f237ba599c6ff)
(br 90
(pk 6 14 0x520a74b1d74e7c40ae56efb19fe720e6034a32b17052cea143d32a5f61f9d6b28c18738dceb382f98239ee33e2ce503e01511ed391a2641df3cc647e419e6157cf9)
(br 86
(pk 5 10 0xcccbc32be3ffe7f7231a705b03048dd7ecbb651f20a356f7ed9997854b2fa5b1)
(br 82
(pk 5 9 0x630c63bd13be5f17ef921faec29d18e2b5f63cecb)
(br 78
(pk 6 13 0x7a2b8f288fc8344df6a78ddfc461ea57a5e41843f69a6e5182c0a96ae92120ef20ef8445b4e7bd5bd79854b)
(br 74
(pk 6 15 0x1e963f3333732b1c792f7afc109a83bc83a4569bf2f94bbe49347e14f2966f244569bf2bb5cbc79559567992bb3a8d72f13f7ff)
(br 122
(pk 7 16 0x25b7a4bfc404a6e9265566f0cf919ae6d1fe219f6f7c55627c37c34f9e95f8252ca628265558650556e9ca4e9cf8a6e0455e7b195f488c457650b6f95af31249a5675a4757b8f7096f31bfa2799e6c4f3496e6755e6632b6a6bcecc575200b4ef33cdd39c097d283e82fb3abd)
(pk 6 14 0x26bcead94469a7214f04c0853fd8513deacd75f65638509106becac414ebca54a3dccafb582a7cbfca508daeffa269f3978cba43cb))))))))
(br 111
(br 190
(pk 6 11 0xab565f4c101309bc117bfa1e519d574d06ec281575fe082e9c49ab7c4a47ea7e7b23)
(br 180
(pk 6 13 0xa610aaaad91b38299531e87814174c777b4d1aad43558475e12e60b269d1287823cc953c3ad39827e75ef56078b82c55c38aac27dc8f3d9f1)
(pk 7 18 0xbb1c7e19f1967b20c667c22c61f7f121d9af2429fee6b9fbfbdeacee5335da9aaca78bbd90d9e636c0a73e1a752c66861d43d6199e891eaadd83c338cf415347cf8b729390974f238a9f12344aa6672b6ab8299531254cd4fcea77b0dd4f4bce479ec82a6a7a49254c4715acaf7093d0b5725)))
(br 191
(br 196
(pk 5 10 0x548d545a9628918b6f8f43cea159527c2fff4bfef8de614bf1303cdef9e89)
(br 84
(pk 6 12 0x179b91af828ea1f375f7b814573a845ad057c417a2f57fc7e6737e6d15de667a53b8085a2baacfe1ef7231b85dbffa0dfd1)
(br 155
(pk 5 10 0xfe197cac6b97a387bbfbaf689b7e715d57fc4155bcde89)
(br 120
(pk 0 0 0x0)
(br 180
(pk 5 9 0x48a4868d5cebcc57ca5e3779978ae460d2f16a494ff3d1a56b21df)
(br 190
(pk 6 12 0x7fbe3fb575ba52fd5492f0752ab5baaff6f1cc747f2f0c427fda52afd511004ae3dd25059ced5e504eb)
(pk 7 15 0xb4576bf4155a18543334556f34311ca17490d084a1dcb85e262d0fbd8425a78b066b804dc733b95c928f446e922d359bd3fcc92d62d00525af03574a7f426316eb17b1941c4659fefff4409fe86aef875bc5723a55f0dc8cc695057ca5925fa325)))))))
(br 183
(br 185
(pk 6 15 0x6e740f6e79be7a2ed0ec8b3ab58b3372ee97c14ddaffa4d58e9afce9e68854f5d73aed6ac19ab669fd9e86e56cfe1e6257eeb8059c5a2cdd1348e878d77f2e9257)
(br 141
(pk 2 2 0x374b)
(br 190
(pk 6 13 0x290f81f4c10aa9e6f561bd2523d4fce11c39bf9a5ba0abe11ba3f86bb28b3f8afeb)
(pk 7 16 0x6f5632df2a7918f11e2df8ae1fbf93e1a685f2cffca017f247ff1c558a793dd71976d3fd0de61f8dc57fdfd11342bcd255f194304cdb828a8fbb3f945345de7ac0fd17f76535f8aaae929e0282e83e1cbe43b7a963e7358fdfd35e60e675f08e78e9f23a56a4cb))))
(br 101
(br 196
(pk 5 9 0x5a1ea556038e74d7991cb319702edd4bd437f3ccae96f7)
(pk 7 15 0x10eb2352f328b13c00535e78c68ba1e8813244f4b17c752dcab4d53798b492ceab522e27d1e89e62d2313c3b798b68b53acac23799d1f9760556426068bd6a5d4639296f36b31eac36aacf34d11d1425d4d286e46119fc4548d73e865c57041011a865ceaf9cc0d58865fcd27440f4ae3ea50775ade2e1a978ef7))
(br 91
(br 180
(pk 6 14 0x1bdb51bccf302cba487f8e27a9196e004de69b41ee44f23823d0f934034bcd244823cb55acf2b6de37b68cd20e6a9752eb64b11b6f98e377689f34e8d2f)
(br 190
(pk 7 15 0x6e433fa987d7c7b01bca73d0fd2bdba18ef63bfaf8cd18750dbc0e1f4847433c5bc0e1f4871ce1d44c048ffb81ec33071115d9e6d8afcae49f30b9226e070f1e81d6ce54a1e0381)
(br 100
(pk 5 10 0x63979c8e59d37f8a7f95518ae5e3fdec034c3ef3a55f)
(pk 7 21 0x2e7f55477c7f047100b33750e864308b1a57c317f63a57b5f5327a35b15c46011ce6aae940944e0e0415ac728d2fee72333a4c4e6957bce52a0f98c0d2319e8894a2e266bb86c71fb73caf97882bb6e46772957bcffdee05a3d1174539c94a6ff07f1c27b1ce93b8ae122bdba0b768b51a9bce94c6a464dc7ebb65606f978d))))
(br 153
(pk 0 0 0x0)
(br 185
(pk 7 18 0x4252f9635b4b1272b1cf6f6eb819f72963b016d6bce0a463b95d34081ca10e5ddce7be601e60c40b7e3ba40d76705b33b300f9a137877f194d76b9ac09afce482e0be679a1d8edc77337f7bafa9ab)
(br 109
(br 190
(pk 5 9 0x1041dafc286248402cccdd0ecc6f85e6754b17f39)
(br 180
(pk 6 10 0x3cc160589e427635cdce64c102d0d8e1d89ebed7424d054306cca60a2a7493e6ed3cf5b1169359de6193cbce49342af89)
(pk 7 17 0xf319ace09826e14645a07aa9ddf029b8d72f8fbfe39e649357d9d04dc86022d093b25798fe8e5d0e37a091d7daee441bd0c2702d79a84657d9c9a3b3b9980690419af2157d9de6757430fbb076a6ce0fbb20c65e6142edf1d0ef7)))
(br 87
(pk 6 10 0x7f5d908e79ffbdf2308e48241cc4e95de6677983f8675ff29197c46aff5a1ef621cbe4667fde13728ad80b9)
(br 81
(pk 6 12 0x1c3e9550862d1f7caba315de635e6a99065275cda370da5d02aa6daeacf0eb49dff1241e934b6abf07df39148f173d2f8d160faf0e7)
(br 151
(pk 2 3 0x374905)
(br 159
(pk 0 0 0x0)
(br 77
(pk 6 12 0x6071a121a4abaa8ab8c35bc85bf462b48307ad9d6b2f9d554eb1ce5b8a618569d37e3e65b1c12f399837c16fc33011d48e72dbff381c4774c57)
(pk 7 18 0x1d5bb68388effe53a15a5a1c5f309bb025172d79cd72303165863dfd56f85910f894e84954e0fc3e09b4ea1ecdd71d73dc2259e87b3dc287998330fc5c69e9b7f8df886fe474810f75496d0e39c36855fd5c8d57fc4a258de14e7e7456b335585fca2db9cd73ba45753))))))))))))))))))
(br 189
(br 191
(br 117
(pk 5 8 0x1e6eb849ae0ba136921ec4e4604f4d82ff)
(br 180
(br 174
(pk 7 17 0x5f3b94f4fc8a8fc257d9e2dc604b662c901a5e75f7d54f7f75b6b7444f6be3f6c8b7384bb67a09b3da2278292020ab64ec1365159e1276462d2f362397859f67e30d0916d3c0e22df1b5b77035282a47b63b1951e2851d4b5f007b2a51b2e52af8db3f1d5)
(pk 7 18 0x2d86dea46728a925b960d1735c0d7e097b4520a695fb06c132375add70fb10f66988f60da68ed7b3d8abeb6247f73bef528fb6308ec974b32b587c7af0504e96eaf98c144e1d0f5b53f641e4f046d78475cc239d5bded120d7a68909c6d7cde36b72d8ec4635e0f120b9bbea271dadc167fbaa2f635b091739233ded))
(br 200
(pk 6 13 0x25803ce093136019cc16b619d8b775bb30f74a0f0b09660b090db15b412d8b5ca973c4b0fde6a2ebc854a462fda044fe355bc6b8fdf)
(br 155
(pk 6 16 0x32dedddfdf3c28a4111c27799db22709c57edf93f52a120adbd33b0217df96cbecfd0db605149cad4ee7d4cd812b53e7fef97fbcc4520bdffea13cd)
(br 100
(pk 6 11 0x269093ad978d74d1d98adbae5e734a318bbbbaeb65b637c35c6bb1c6fa9e3d6fa958e599e935523b4f046cbc4149df2f52926a52e6f3c719e9dff)
(br 207
(pk 5 10 0x22705157b0f97bcf3902d6ff99e1edd7397f2fa50473f557abb29da711e4c2d231152df)
(br 185
(pk 6 14 0xf673d5b01acf77675b2ee9a734f6ffbae3d75e28fe0bdefab407b2272328b1394d2f)
(br 145
(pk 7 13 0x627378db18a8d12f38da26ca25d71dd8ad86c91d645d782fcaaa1b61ac2517a91cb6cf822d6b437cb7dce426cb65b85a7c621c6266bbca8a22171592efb9c775b23e50a8683d8b4d5e559c61569cdc9ff)
(pk 6 11 0xd3a13b9c9382c745a3a6b9884e79098d536678e988b6ae31b21e4753375a7b65e37e3bad97310d82c5b9c37ecadbf26c178c426ea97a2ff)))))))))
(br 101
(br 185
(pk 7 14 0x6e7039e6846d4f18ea697ee60a9d623a516054ff908554ddac5ff64858e63b454ffbdcbcb8f7168ec73a4ce777aa6b4e4b138ae9aa588697a9c53b40b5af66151245025522ec5d2f7f392b0cf5937efa3f762d78cbc15892faa68a9ff17030ac3e96d3bb50bf9c97c9)
(br 180
(br 174
(pk 6 13 0xd612f5170b951d1a03e73d07e274b1a365eaa2f24a6bb153d233a3ad913c9a7cbb00d48b527648bac0269c5a9f7686d9e5eaa4f35bb44f2d8de9d57784e3)
(pk 7 15 0x3fc6fb671b3d2d0a7fb8da9f5c5235046e4a5ef70aefb671b3d14ba2b9ebdd3e392f6f3d3aa5ea4e07d21b2f9229a7b4982da7c6722f03120b479d411ea08fc5b251cf91c139058bc7d3e722d63f31c79e19fbc8efb018bba4f9c9514becb32fd6f31fa6938064181c3bbd6f1948f3d6779a49c89aaed))
(br 190
(pk 7 14 0xb4e5da67492333a99d96a7ec1e9b84e555e624cb6f5241fd8e89d9d154c6d9803233536cea63693e07a5e66eb5174e3b7d79bb04175246e9c90a2a9aa4b1e20c0c09c79ccb92c46a179241bb5785d88aab381d247409a35d8aa7d6cb9abb4aa17ed2a93f786deff)
(br 164
(pk 0 0 0x0)
(br 200
(pk 7 13 0x6385e69afb2ed886978c41bdef3aa24313603e72ec4ad8f82d365e074953079dce553a27586d59ba07490f35a2e71d35cf392f1fe2c9a5e270beabcd6d4c4b391c1)
(pk 7 14 0x31a4b386ad86bfd54bdb3df23b20d37e67a9b7379e33181c35073a2bdc63e7273f05ac66fcc4d96c3e49b9b3d0739c8e8fce74e8a1b3681dbd6c9f59ac7355fc48351f8b91bb9ed6fe0f72b69f))))))
(br 111
(br 180
(br 174
(pk 5 10 0x472f6d7e934d5424bdd1c769a98a27b4e53499523)
(pk 7 20 0x8718d9cf69394d5c414fc54c787e051ea67e272f71eabd594389d7b53771b9840d27f772a6873b0e8d5987b3b163b97814e63b3643cba9b5a7d1c7aa9a1cc571c6439ce73d02cf4ba499d1f3c62ce7acac709c062f6bc131d9ea7313c50577aa414652dcc16b6728710eee702dc4a50ecea6f24143d52a2353ed))
(br 200
(pk 7 15 0x25b7305ce03651fbbfb8280c9dbd6d8c1a2f249607eea8a0a7363fef48872f4d415b960a411980b9cf52483473730b56e16b20c7ea8b898a1f18731f9d637a9ce70b323baf262679d24bcf4e5d73c239a87e14d2fed)
(br 190
(pk 7 17 0x82d38e64ebd8b879fef48eba0a2ab39dea21e4dbe4735b34f048469e41582abeb4ba35b7367e51776af1fdcfc56c1738f8068aaaa49f2a8548e845b49593bb1cb9bcf21f0bcffce45202545754e1169c909ce7bfcb2d85d4c23b48cec5c2f4ff9cc9)
(pk 7 17 0x7e1ce630d49126a0d6c2d39ce7495b279248d3e420ad292e2d6384e73a497eb1dd6ff8c60e2b0949eee21e73b786a1a023bc7fc732f0d6e3596059ec4b2bfa64f61f003a660d4bceccc15cb2477d71ebad0b29ad988eee3fcbef6673522b3ff2f2722d20c7ca7880c5e987b157b6377411397fff53d6685))))
(br 117
(br 174
(pk 7 13 0x289d55604ab4a5c1aa349b2970d868261182971fb781c9a68a08d3e6c16ed5b6d295142e6cf48ae44c43649587e8a28ac89aa4aaba909448d81a5a4289d0f41c6cee56e454ba7537dd1)
(pk 7 17 0x5cd9d4141a775acd87d2a982935b9b4e720af32a76a982bccea6d39eb8d1d5ecdf9dd4b1cf2210ea517555c89b2f4a1f0f0382a49cb1269da720ba91b3943c5b31a06de68bbdd3949298f62561cc0d3dde4f9b038786e494c2bcc36f30d3cbb4e959c89))
(br 199
(br 145
(pk 6 12 0xa2aaa65cc6615efced28aa8f614554aa3336a9ef07cb1abcc12aa4a751b44e7ba27bc8e29aae7524f156cd995434f22a24b6b30919e96b09638f351f)
(br 185
(pk 6 15 0x1e2de276892eda90d0379e553b16d9967dda70ccb6f4482aa56d56cc4e4b3eed3866258ba18e20b183f50f0513af39)
(br 200
(br 176
(pk 2 3 0x50fa1)
(br 188
(pk 6 14 0x43ad945a47de154d72f317ddf2dd1093b18f3d18ea9ea6a983e1258f8dc9029e8c1ad90414ee90e878eef79d56bcf35)
(pk 7 16 0x1952c5d8c6c747e8a35ae6767cd65828ed316c20b54e1054d79b5c07cec99481f952c5db46ea95b1637c9351b17cf055e550d6b3533d8b2d93de6225b1b138f62f0f177d4b67631b31aae7958d41457df86b55e68e63671b3e9ab5c23e2f688d9373d6d0b3d304110fa680fce0a4ea56c6e106de60a9b54acab042f5b3ba49a938be791b1)))
(br 180
(pk 6 18 0x32ff735b2631ec82c743dad6d4d1b16af03e5a4a917623aa61e375804d382a693c5bd9821dde7a04c781c3fb838c9a8b398ee28a82a6a989291b552d8d93c167eed)
(pk 7 16 0x10b64a2c162791b3f5bcd343ca593beb39ad69de6a5eaa614b60b1cd4c1fd9529a8a12d49b84146b5cd1305531aeb662aeb1d451b75b645ac5ba82af1beab3ca614338dcb5b520aa61ee10be78aba91bb588e5343bad8db660d53791d344ddf552cd4289)))))
(br 187
(br 180
(br 145
(pk 4 5 0x5907365766ceb76e3)
(br 151
(pk 2 3 0x6d0473)
(br 95
(pk 6 14 0x45243e633bb2275515579ae1ac67bb3c3e46a63f928bd4c46775b2ffe1bac273b86fc636b7b2475e1f23ed)
(pk 7 15 0x31231b06a09ee1f35f782a073f6b16b648ff9787752a70e6c82d0ebd96441d4a9f29c6c525f0e3c2fe538d86ffbdc36d672fef54149519722aaa99b208aaa398a98347e7078ff06ab3cc7197cb18e1a5ea47bb5fc4b6f1ea5dacf7f0d470783c687c1c0b5b3fd0e7e1eaa548c82ed6c8069c9))))
(br 200
(pk 7 14 0xaa84c4d39795509cef667dd358d769df90b3ba6b1a43da2f1b23198cf0a2919f7059d1fa4a667227525e740dc2d72fb3148f5339ce138bb79cad8062e6c5e876f5b1baa352097af63c8f3d8d4b10b8fd05258c6abd8d98ddce36585a1f296f0f8b54c7df)
(br 105
(br 190
(pk 7 21 0x673d0f4b1b745e36b3497abff23511b241eb826fe27ba549f17eb7685113dd27c3deace0b76e78f55eb687394ece036ad7e46ea81d9ee361ea30566cf3f1fced56b1dcf8a0da1f7a5802876b5f9231f5f004d7455f04dac8366651b621ecd391a2afff3ff6c27f7ab798affd)
(pk 6 13 0x3797912be91fa9fc5adf9cce37556cd937ad99ede0fa7450a8bbea88b48cfee6fcafc6cca78adb78048ca3fc1f240eb28d9a08463cf15b6f1b630df))
(br 100
(pk 7 17 0x1bcd4ee0b0647d46c6b80f78d718eed1366f6f501e531b131fd216ca294406624f7c3113ff48133c3f67a2ff19dbffeb27c1eeac983cd4d651856c6c322cf3f7596226bda9afb16eb8db3cbdb15b962e4b73df8be870d76c20080c752efa6f97fd1c771d80c1edec72d798d0a264137ff3e8ed06cc5b85fd8cb2f1f)
(br 95
(pk 7 15 0x7cb5b7a35536b6650ded135465c6b288db8e27f71eeefcfb786e30345a5cc447b9736317953b6729116362d452893ffbe0bb7e729aae35b1bf3adbacb2f8bb3d82e79be377b13adb125af)
(br 153
(pk 3 7 0xa279689bf0f774b)
(br 104
(pk 6 9 0x679a84e0b1b6343a0eb06b2c9c6cd167a29458ffdf0a6466cb99d4d6c6c1bceaaebf9ccb75)
(br 202
(pk 6 12 0x53fe848bacd44717b6577653a289ca68a226a31b289f5c251be7f03f3afcb24dead6bed383d84557f9775)
(br 120
(pk 7 19 0x199bd5c3ebb27d9eca75915b35c60ddffc3c4e0b919aff44c4520421551d919b391cfa95fadafc10f5c653678129b2d70554dbb86c22aadfad89c53360b33d14444eab9c8a9fff260fe1ef7bb9bf75cdbe8f5821d1727cd82ffe72ab975)
(pk 7 15 0xa684db1c938782047b49f2324ca2015b35323fca6eb86fd9e645644775b1ee46d6f5451fef361ab65bf6f16a29da51176cbb8df9d93f94dff41afeefab636847aac89fa11b6fc0d7f7d15b3b5129b13f14d4df888dfa2c9e30d4fc9f67a29449ffdf))))))))))
(br 183
(br 159
(pk 4 8 0xa276b3cd72b605a2f305)
(br 207
(pk 6 13 0x19c56fe7252878afe23b26499ca1c054a24dd54b8133d05d743f98283fd9499a804245acf529182df)
(br 174
(br 77
(pk 6 15 0x318ba91e50b584c8ef8132fb5f9d4b3ac9859f3f058202df3ab57e4a39cbe752882c508cc1e04513a3a983d103f2e96deee27338b819442fc2c08ac9a9233a944c1a29b)
(pk 7 13 0x17e09443f0b9b098757c1bbca926bf4b9ccf09f3a1070252594da9415ea1b826b1fbd45f639adb6b364304263a7567944275337a82c11dca153a82b5359ee3e702c6e2867df00a0a95add177))
(pk 7 18 0x49af88b08ace7fbbcc7508a5d49394bd91d33fad7d39278ea7dda5b302846da34a88eef315c388ecf453976a1e4a0a4959eb77e09c8b65ad590e91cf4daf8fe28713d4a0abf9dac8a164c184f05bbafadc121c4ebed784be3f052a392fc1528ad173ecc4576bcc60ddd6ca2be0a6a24b63613826128203259adb7549cb1))))
(br 185
(br 141
(pk 3 7 0x4b635645eaa1c73)
(br 153
(pk 3 6 0x157d460c3c4e13)
(br 174
(pk 7 16 0x3609d4c20a5392d1de02a9e723070138476f515be2d82dc48c04c59848cebf7152e7aa919e557ee6d9df54c2478c133ed7e2d008dbbc2faf5531d81ec7ea7a68c9ecc7a24f031e7bdebda33d7da781)
(br 104
(pk 6 15 0x9a2b0b80d4a2915bcac46cf08419709775b74a6d9d61675576a61768cc553ce5baed7500f2d8d6c152548f8bd82cba482afa95b2a27)
(pk 7 15 0x6f13f9809ae27a6df61054d531ae5354f40191d2925662afc29a243646450d89dd3d775b5f4d08b6692ef0cd6d7c4bae3487b4b33c848cf2e5b53bcfbba545354f4457767adc2ed154d214d26b5c469a3456cdd71f1ae2a8776914d75513c76523b1245ebb3dd5b2b)))))
(br 180
(br 145
(pk 5 12 0xd13b3dac0993599bdafcf3ad9f8d541a19765da134f1aa8a65cf191f785154123)
(br 137
(pk 5 11 0x3191c477b97a93d0f18cafc043540d3018ec73)
(br 174
(pk 6 14 0xcf239d2988ea0476bb5cd3ed623b593fb227091951c3b13e1b7b122e98aa089cbd89d05dcbc29189e14d736ca7dac244e7f7773eaf93)
(br 192
(pk 7 14 0x134f708dfdfd5a2cf48164554b3a98de57dde0626b5ccabd4e490e5e74fee36d167a468e4bc6c3658bc035307bd20368ff70f5339cd0879b04e48cec4f0524a87366ab3c8c54d93d154fd997)
(pk 6 18 0x1484e36a735da297d8a36bc8c3a9a47256bb3173038909d888c125469349ef30d87a923152e0a03bb4bc0f2ee48d4cfbe394b383dc8d9af648e583b8af3050b)))))
(br 200
(br 145
(pk 6 12 0xaac5b3c8ca46d6c1e4ec646c4550f6c506cc3b80514e65539ee0b5323123ad6b16a2d56723de1f)
(br 176
(pk 4 9 0xcea66a7a1f0a2ef339)
(br 172
(pk 7 15 0x2ab1602fa6b94e6a1c8de704e8d67d43a7b3f7c692bd86d169216f39ce2408c1452f23bcd9cc6e6ccfaa5e67eebd8d43ecc353a36c6aa2784e7397b10271b6f75a0749960b3962472f75)
(pk 7 15 0xb6354d2d84fae59ad6e98262cd54b38d7582846d6471aa682eb6614f39189ce56c6c7efbd8e5a96214b3bee2c336cacdd5da082890b3ead391b45d63f23aec3f530f6b323ba970265829092cf50fc9670cc7b29ec10ccd678ce978bd1599c96710ef12291ec6b636dec65eb3597024671edf06584b53047acce4eba8e9ae27a69779a3d5))))
(br 190
(br 151
(pk 2 3 0x6ba0cb)
(br 155
(pk 6 12 0x517ba26499135ba6a404cabe76fa537d1529aaa294d7d555901ce07de0ec2df54c9fe5e1b3951347530fbea911cf4d526aa5b3d35bbfe5c57c1)
(br 153
(pk 4 5 0x5143a584c770f7f3b)
(pk 7 18 0x5160344c9c516b232e0b19cf7fba2d2a708ece42ea6da1c0264180a3bbf0f918f247ad4efc12122b3c54baa88c56eca7da0ec513c54ba7c7684ed8cf4c8da88de8b7f8098fd9df61013ccdb2abac428c1339cf19e856ce9ab44f23415153498b7fd984b27771da0aa8fc48d14763b9e2aa6155dff5176812c9ddc270eb32bb5ad49dd4edb1))))
(br 155
(br 159
(pk 1 1 0x3f1)
(br 151
(pk 0 0 0x0)
(br 181
(pk 6 13 0x3fb92c9edbedc54d9cf515a9dafcdf9dcfff7b6a47a6ca15f3d3be5494b27fe5e655652d7d9d4d137d2d89d4df465276bfce5bb097f8ab715ea47aa65f8147)
(br 153
(pk 1 1 0x3b)
(br 174
(br 211
(pk 4 7 0x1d81b94360ffbdfa6a59c01e527)
(br 100
(pk 5 9 0x676f0da68a3c5bd96f81a6fdcfe53c6f6a40b3d27)
(br 207
(pk 5 9 0xe93b882f7c48b3d423d731b2fda6a48af437ef53d9347)
(br 192
(pk 6 11 0x35152288ad4389ea26352c7d8ab880457782f7fdd6c59fc7a79dbcce01ff7ca0199c0397d5497)
(pk 7 17 0x7b3f4c55277b13a93d457dca64fce1137dbda90f54f18bff76f13a5e70beb74e103a0475ac7318b839e201eb3bf38fee27be6fa76cf548091406afd4e78967c5dafdf6f85ef79c074fd42f9ec98aef299e940a7f1c17cafd7bf5cefef4cf46e529af89c4b13e9b2ec8abea10c5afc3496035bc74cf681b3)))))
(pk 4 8 0xce09f3a9838d984ec4d709))))))
(br 145
(br 174
(pk 7 16 0x228d71df5cf87ef1231ad9e5137eca5c821b8ca044f15dca629b5970dff3e1a0b21ee98b5e4f1c6a6119e05c9a81c6a628c606ce8b9411139fff7114d8dfa4d144ef5773ab4f76313aa82fac4f148ffb822273fde0a7816bf6c99791c62edf1555262d009d85d5404d76a42718b80db)
(pk 7 17 0x5ad41e8a732278b1eae8b9c8c7f71b53050e2d533594469489d8b55b960c5dafee834c5ad4256de43ca087b2bb5ae388c5778d6c4d71683f13984c4847d62ddf54679aeb72d8e554516adef1f))
(pk 7 15 0x87470bd6d4fae2f278bea98e7aec4398c241aa8a3e0f209dce5159f3d6d3e23adb6479a4b38f1d4753cf1209598fd041334d4e4bc621f67c38b109cc10d89cdf8d043e76309c2c0b1091d875f39188f1a9849e62ddf91c47a05f48d4c92fd67a89d480e44596cf9fdca602099fb5983360b530adff))))))))))))))
(br 77
(br 91
(br 90
(pk 7 13 0x5515da5e898f43d133aca2e5edc82438b42ab5d6ba720b0b86d0fa76305b7bd628f5358fb4bcac3bae203ca0f5d1645c0cdf95905994e2e5f255f3d88942cbe4bd146fd5b8f5c62ba28d8b603b2bdc6c04b8da36d38574d69d59167ae2f822e0657fcde2aa646d3df)
(br 153
(pk 6 15 0x5db9bb82cdea785c1c0c6e606ff0423a1d50b938fe507fbe23b85ceff4309c4f745d9776e67570398c0c6c0f53bb81dc89ee5cac37e57e7b9e4bbafa847437f7701b7343b5)
(br 174
(pk 7 12 0xc6035ec4e361b05f3e861cfb6c107e6ecadfaf7a753be0eed3a9fcfb7209baa9aa9a286d6dd02cf8a0822e7f4f1375057e77e7db86bcfba8d445ee5c2e03435f0b80c0e170b5f1bf244a66fefa6b4f8f9f01646a69acf75929ed7de5f254e6f03dfe44534dc6ded7792b)
(pk 7 15 0x2aa28f8b4f5936489cadba438875b75cf9cd64ac67b861b2bfe7c1663559cfb1e9c162a517b8ab8c3da71734f0c161dd35e6ab7695a1aaf3feadc75773eec196c2b69dd71782a759030df9e43dd1d3ab8fcf599f6f9990e31aacf45dd43945dadc5bc6ab1b5a72303b7818165d0e563d407a73ce7b6b90ecf1faadf))))
(br 89
(br 151
(pk 2 2 0x1d05)
(br 153
(pk 5 10 0x18df357124628dd480e2c8f9820bf501c915c4063414d46e83)
(br 79
(pk 6 14 0x788ad1e3e40ebe1bf3bee0a6cb0d1e868342cc1de8a14def20dc593936a16f05cac59e46b3b3303)
(br 85
(pk 7 17 0x12ca4566e7d9b949a9d4a26f459cb5c10d3fdd2726f14a52c6ba1a8fe901ad82c6d2e1af829133732917ece7797da8fbca34356cc4a030723fe37e0352ab7d95636569628b7391559b83cd)
(br 109
(pk 7 15 0x37c29a1b9a54e1f853454e0ac174ac44a8b260f1d4315aaa0e273dcc7460cda9d0f4e639e43989eec1750780f05b8de2abb3ab64e169cd3878fcac6a1473e863c0edc6bc8bdd7c03b71f2eb4ea0ac7667cf3998377a6ba71e9a828ae0b78076f3d15d2366ef701dbefff)
(br 94
(pk 7 21 0x5f2eedf2d14f2720e77e74573eca0be7ee3e1a40689a589ac8d3c3453d6e0525f23de0e7231e2c8f984dd6d1339968a79ccc4882853a2696726e343792394ae681ae7d7d0c572b3a2644deaa995136bfc57)
(br 88
(pk 5 13 0x14a58d9e86b7cf608abbd8e7a2b4bfb722653d350a79019130f6e21e7019e46f33)
(br 82
(pk 4 7 0x152f380cfb37e348318e14f52ceef)
(br 76
(pk 3 4 0x366fc1d69788f)
(br 70
(pk 6 18 0x3abaf83b4e70079d95fe20a67657f882afc135ff7dd65c89f6e447ef17f2bec911a296f1a59122fbe7c1eac869bc287690ed23fede27933bed2fad)
(pk 7 17 0xdb917d81a06e7d7df61f4cc52035f2a6d53321814ebef13abacfa5a998f638f406ac967381b507fa29c8d670fca966fd7c573ca441a48a26a4a7eca6b2ccfa5f5a16433ebe5fde4605483a415c8ef6384252cbadce489e557)))))))))))
(br 151
(pk 5 12 0x1518e5c7e6c930387dec16876e15a1e084382f64b86fd46e9edae1a70a774ba58d05)
(br 99
(br 85
(br 79
(pk 5 17 0x770ecd831d4f703b2bb48e2b397c41459f3fc5d538171bbaf35b7df8246ab4d67b)
(br 153
(pk 6 13 0x37c4cce22c4f138b73ab4a22d033fdd9a905d833ab31f2012922ee470d0f3187e7958da9dd72a96d05)
(pk 7 19 0x49b39f8dc2254a3fc24f3d2e88e510fab2301835b7b2df3d6d5b770196d95bd7f383ba22d9f91bed4b6bf548ccaea9d38837cea7b2d2776d558faa7d3a77545c134e0de967a5b7c188b67b9a03c8ef8db7d237269d35567c46ede10526167aa7fe9f385)))
(br 187
(pk 6 14 0xe43a8bb1dd6e66222d26cf799b91533bdad9c8dcac3c40e429678e6749ca1e0e705a894f7fe070bb1e53f8d50eebc2d3af93790cdf2b1888fee441dc4a031a91533e7c26f912af)
(br 183
(pk 7 17 0x302870fd8d0f11614b3367b3dc57177e7027f53a22c15f8a25ab19ed66beb9b90ccf6bd97e4e9b8f4e959317be442f99d5ff06bb290247cf439b945089ce6040e351f80bb23dc5c56da9fe6e1e24e9773a9e35d81ab43c109388ba50e0ac0cd)
(br 181
(pk 7 16 0xb71160760484f8918ad34e4bdbc7c4fe9c47e0bbb3537834f246de3fff7ce42585b61e578d0e1f10a6e6f0666ecf6ae56122061a46e50f94018fdbf1b2af91a69c9f3711228744a7c48d81055c6ac4b3a3e55678b287b1d596f8451239ace9d4f165565be13e3fc35c2a73c3ceaad6cdc7ccaaca1cdc3ce959ce7)
(pk 6 14 0x28154a250f58f33565573ff438698d94ca15e331f3e6cb7b2c9ff13c2a341703b78ab185aa8b7384df2f8581)))))
(br 109
(br 174
(br 181
(pk 5 10 0x108e9e2dc0a5312ba8dd12b912b06dd53a949c20cc76ea3e24f95f8d9594cea96ef723)
(br 157
(pk 4 9 0x378ab18eef9ee7a3f1d70a4f)
(br 191
(pk 6 12 0xde65197913bb25cde058dce8af91d916fa9ea2a9a84491817f2212d15ce9eb1a9e5f6f07028af9980ec6beddf6f7)
(pk 7 15 0x62cdf7c5a5f6b2b00ecccf135ef859260b278e86a157c2b053d3b8c5de54f379ea9072fbc5ee5f173dc25d40fef816f4573af21523789ba9e35df62bde0905bd48ca48ac6def715e794eb072cdace9bafa9ede5c47810f2f57a076f05af8e9752eba7))))
(br 76
(pk 6 11 0x793a2e039a8ad37171bb1ba7dbce9c5f4d051715e19e5f6f881efb0abae367b8bb776085cf22dc7)
(br 181
(pk 7 19 0x1cf9d50e1ee550fe7c0fd3b5e9155e2e7c7c9e8ad3dc5da76ee94922f53743909ae07370575058f9f60f4569ad22f0babc83addf738804956baf09d0261398ecc6418ad553d449effa9e8b4a9c8456aa8f9084a2576aa8ef73150a81d8edc2a1ed7a4a4f29c4dc53e695f9e79f2e37335e90b2b)
(br 83
(pk 6 15 0x2db39375c163f438dff655cafdf5b98dba828789450e2b519adf17199f750c5c0fd37732ae21eab43dd694382afef085e8fc29e95f2f9b82c782bc74e216fbe9a2ef881d4f)
(pk 7 15 0x373676f0ad77eaac5e31251fa4f7335a54aaeb957732a93c7c1e87ba86aa6b2631d0d54e6356a8b9305ee63d791d01c50c3f7339957505373676f07f0e327cd68ec2d740b2a1a9e50f09d168ea1d0957505d3d21503afa1ca205a18b9eebef8b7)))))
(br 183
(br 161
(pk 6 16 0x632ff5ce8761769a8907b74d0755647b78ad161769a9b9ce72f8acd4da8a0f396e1b1aee0eb49dd7d0cdb5df61b4546c56a2dd76a2afc1)
(br 117
(pk 6 11 0x243d0a84afaccd4f5333f835bc59033ab5c8b5c7adc0a12cf15371d35233c548d69edffdd4790abd203de2c959b)
(br 213
(br 180
(pk 7 12 0x1ba9982c3dd12ff0537363f9b691dbebec6b3e3fdf79d4ce4ca79f726faa6604c9baea66b6fbce2373e0a1109362ecd95752998f716ade71b2309dccce6e00ffe2b73094d37c66c919641edcc22faeebf)
(pk 7 13 0x6382bae125293051e8289ce7d82d6cf276294cc5db7b5ebf3a9b1d4de066ea796c15acbe71d45ac60ad4750b67294f533259be707fe375b297da10535fe050182cbaff599b9b2a0fa1b58667f6427fb7323a6a185ed))
(br 95
(br 143
(pk 4 8 0x10d0afa998dfd5f653df6df057b)
(br 141
(pk 4 5 0x6e8afa174b28c167b)
(br 181
(pk 6 14 0x3ab5d6f769bc128b2c736a66be37868b395f6c6fa5f0721aca26a4fafba7ff3f8ab45c7c81d8ebb06ddd7e3aff4250ab779ae7)
(pk 7 15 0xd7453ace866e5b05605134529e05cafabb2fa28ae9d906f654fd66c9ea9e89f6ff14f3734863a2bfe25f61553ca2d6053dc6d132886b12a263654f51b6fa7ff0ea15335f8a533fed634fa7a6e21759ef55f8999eeea7089a80fae2505cccde32e31b6f7ba27b26bbecfacec5bd42b7d3752e807933aff5f2fb513d7))))
(br 101
(pk 7 13 0xe9b03b3a1bec2d84740ebd85b0ff012b55afac60720bef3e4a513fa2a0854dbb5b82b5d6b1cf207bdbd56cde0bd2ce6f59639b06dd418c7360720c3e0ba8466d9c0e175b1e7a9bb91168d86e7315da85344e32b)
(br 87
(pk 7 14 0x1fdf65f384503fa8aff5331961228a816ca93cf6bfe2d219a89cf7c2ec5594f7f9d37cefb1f63ad7ee6e7bff385dec7fbe8338805d9155bfe6efb7d7a8789e4204b6bd9e73ff0dc3d9f9e19c85e7b209064331bad639effce3d6384906f278b28d65d2c2779b)
(br 83
(pk 6 13 0x2f85af515769ba685bfc9a3646165f0f28a14deb8f57d79823a36be869a849a6abf044d23735115fb)
(br 143
(pk 4 8 0x2f9b455a4d895aad421e9b6303b55a16fb)
(br 141
(pk 0 0 0x0)
(br 85
(pk 6 14 0x28511f8ac10dc56b9f04a2c905060b21afb0545d04c3a59ec6f7c1ab6a4defb4131bc86950a22afb483ff0a95f9b)
(br 181
(pk 7 15 0x1129aad83beccac62cbc5bcf23d2b40ab545cf8d3cb1c848e57ef1284a569ba4151fd26a0f2ea452b3715a4d5dce1dcff42ace137c3afb03ab23af22d853778e72d9d5095db4ff)
(br 174
(pk 7 12 0xbe5f3dcba26c61522850a82baa5afef112a295f97cac9bec69f6c6fa5115790a5ee898b4ec986fcefb932af11b2199db6fd97dbe7b26511531cf52ca56f78a27bacc75b78e707)
(pk 7 15 0x6f905a196c5296ea1751582dda425b262175c16418ad369533058a0a94690f115d76af636f13383b75f21126794328e7966e12748dc576a5959f693450a2ec568b58e1be6a2426c9829cf744a57e6c8a137df748d)))))))))))))
(br 191
(br 117
(pk 6 10 0x498e60b6f05126064882957ca0dccffe07954f0ba6eb05f2b7a9ed65600b1457f91cb8f7297dd9b)
(br 143
(pk 3 7 0x962b84dd4f36fb)
(br 159
(pk 6 16 0xde96d6c7041a45f718b97ca4cd6033580cb9ba780b95bb06bd9981befa9142c069bcacf0a06bb06de7b814ebe733377135c53fd7ed7b)
(br 181
(pk 7 15 0x3b7db7499b2936e745836ea59b8247519d576af0da380e1a655d974b01f88bee28abdc0c03868a81a5892b03ea850a2a7af2dbed8e7959f0bdb8dacf5b6532b7d923f3e0e9581d9ce59e936fd90da3cb05093756e36faff994a2bb0336c1ab3cfb5df)
(br 213
(pk 7 15 0x9305ad8f56eedaffc543156e1bdd178cd0c5f203fe5c2f7dc32dd484de4a17b5b67938a3af94bc0d8aacb3e305aacc5674cfaa99c4bec0d2c17c97c51b932b26efb032e0bd0c989116bed7b67038a2f3613b99599cbc76777d8783be50ec3d97ddbeffbb6285)
(br 201
(pk 6 13 0xce6d457da4df54f3b508daf430fb8515a88689a5b5e77d972db3a1a78da846daccad65f7815e8d5f4ceb66bbebee13ea12f6d53c571ff39)
(br 229
(pk 6 9 0x5eefbed266b73efb1b09b8beb6ccceecefb84286b4aa0a60cd77dc21d62a11a9226d935febff)
(br 209
(pk 7 18 0xf753d13170bdf032f8d413ff9df5f61e8fbc61ac76f03893ec354255c402ce032e2d2b179d6eed1e8f449acba382af9f5260afb0eec91dee3ecbc29c892ec1349c2899d57ffc51957c0d4f2f8be06a7ff39c6107ea9301a15f5c4b875ba1ce425ebe2f1db9f7d030a9e914dc1320f1892b6d)
(br 217
(pk 6 15 0x961b7919ed8db2e380acf0a29b8050fc51b5e6e1257afcbb657d106ed43f7cf9f6face1dcaa845aac81beaf7dacd9f648a6ece96844eb2716709be2f057dc3)
(pk 7 13 0xeb3c32c1486f9b848365f0e2cbe542f8984f68037d5e43f61b67bdd7c7d7daf4312562ecdb2bebecbcbe1a5e5a1d6acebb7d1f6ce33e772bdcceac97c4c5db58b5f5f689c25e13e5e6a5094b3eb99d7b84a27951c5ec6a2e0b8d137dbec50bd9415bcd8ee0305bf0ec8acb56967d7caff))))))))))
(br 161
(br 83
(pk 4 9 0x28b9360416777dae252574d)
(pk 7 19 0x7d8d979128ab40eea96056ef17565d52cf2c7cf4af92d954ce97c6ae22e3bf65e4f03b8a27afd2cf04e44b0d08c6c6c26e865f49cae2da1b9267d8d19c348efbec4c34a6979c858ae37849b392f15c3caf974b37673915db5f61780a295f919bafc1772f9dc573a00958f26a79fecbea634bcbe424f67739c97918aedb7b))
(br 117
(pk 7 13 0xf8251640c29f9a9cd53a26ee03499bc462c81d20aea1704950f8fc4634ac933d5212651b0595c51b9d20d2b0d7722a7ec9dcf744ca7ae214e7bef5e1b0dc1e25f4ace61df2c994be85c56d)
(br 187
(br 180
(br 143
(pk 3 5 0xab0a99d4b)
(br 110
(pk 5 9 0x6f3d63ed2e2278e4ec95b25ef772233bfb5ae47598c2a71503)
(br 106
(pk 7 14 0x6bd272de35d4858f16f01a9be722789e4afcd70d2f1aff9e8a9ee5edcd54fc97a11207711fcfdda929642fde3f05a0c5edebe14d17589e227baaff2aa98a9e915497b6557f9b8907)
(pk 7 15 0x1be7a407943cf25e05935d4c0f2beafb914b0f3d67de0fcd806de6fed0fca963403059cbd57cd6fe96874a9e5e2f522e63778dc06ce96524f53d252f7d7b884797b78907))))
(br 110
(pk 7 16 0x1dc763b45576a61b1dcfb705e067767433775df82c08af81a967473975339e473e2ca190749e567c037f3d6514e0d67075c46eaae7dbcd5dc5b6708ff3d39bb89976c65d809ba263f9bf697103ebcfc880e04a1f21f8e7f3aed374980d3c435ed8edf9d715f19e6cd48317e3af6beeef7)
(br 200
(pk 6 12 0x38d4335d7e10dc3e944d78bdc8be370875715f1b854c485fc6faa7c2d70e81f18d2f961f48e084b3a1c2726e451f2f0b)
(br 145
(pk 6 12 0x17b4e211878d07c3008c13b3f12c7bfc27f860e418dd201878f23f12676be47d1e41f593e227d165663f0de7c3e85a4dfb9e227fe305f284ab8dfe866bef)
(pk 7 16 0xccdcf9ae2fde6a1e650f6f0701d4f0253594ffe46a644de8abac701cfc74bdca190c7b70bc0df549097a9930247609baac999efeeb9c0335d765e4259367d53673aef963c9946d790c24bce8e97b5378dbacb004bcfff3ab80f8e861eddee1576bfa12101e387e4183918b887bb18191a260ea7ff63b700f8e59c8d)))))
(br 181
(br 143
(pk 4 11 0xb38d133d847632df3d0353c5672fb)
(br 199
(br 145
(pk 5 10 0x333379ab9166679ce6b94dac6d12bb82cd5031a95)
(br 180
(pk 6 13 0x319fe53d0fc3e1e7b4852f47fb3089f2aaa19eaab997adbe87f9e99283e6c88bec16962a47bb769541dd542b9bb4f2245e72eb9d70567aced9b9d35a4f)
(pk 7 18 0x29e53c3fec54fa142f4d5d8b2fbeaa68414fb48a4bc0d3443ad6e4cd9f621a5d713dd37cf2c1f9dcf0da915094d2f0aed790f5a4d5f4bd959c2a396cfa6787ada1a428f5b8a46dd5b05e720c7ceb9e8b98e7a3e0b4b7223b18b36b1916f5384e4348e5f2dda6f25)))
(br 203
(pk 7 14 0x13e3d866cf158796fb8b3d4be8daf049cb36ee32b5b91c7f63b7d52be1b5d87c3628dfd917d95f42bdc251344a0f3afe1f879d5debfa43bfbe2e76fa5f13ac78b5f9e5ad8ff79e139)
(br 78
(br 94
(pk 6 14 0xc65735f419f7d4887efbeabe3d5f551eafa38b3fe944c2bf0d0a7c6de5e062d81b5c2fe344c0ddcc6fb4f)
(pk 7 15 0x6ca22ae457d0f4b532b779ae0a2866878b2fba4ee341b32e38b2fa41d2f10899b6328cd7d7da9bc8536e4d0a52578c48a99dd135b2efb6f106727c98d4c5df6568187bd2777222ae037dc74f00c6c366fd9657de440a74dd2c539a0a5e1e567224a79af78786a5f8e201beb1906f726c4fd43bb1b293a9cabc241df))
(br 182
(pk 7 12 0xd5cf43c177764243e0eff9d8a31b70eec9d5b2586587764dc25df85673a2d20ecd5c168ab6132e1da8b7f185d4eba4ceea47fce0349944be764255424c27b06eff3912849fc4a2ee09033bbe3a3aa65e729a6f2c7d6f7d81e139750ee76a77c8a9abefbe45ad)
(br 208
(pk 7 17 0x1782c157cc62e92bec1f213bcec29a14e0b94848e8a3a3d49c2ea92859f967acf371f1d4163a9d2382f647663550f9067a2465c9420cce5e0fbd2c4bb4ac51be5b0a23b6476ed05ff48c6eb45c37ff3dc60e20c7c899e96697902efb7ace4197d21649f038f9ca5c43ede96be511f8e0ff0944bcf5e7193e471f23fc23e319c93ef25c3c27ffa6cbbb)
(br 39
(pk 7 16 0xc6bb969a4b3505a2c0f6f86fbe80f157d9582cd5f7fa4ac806debf96d80ab749bc14dae2bc636f037da5beb90e8ac5248a9b2cd2ad010665f457b8c89d436cafe55ad6ad9cf5c3bafb3e50c1bedf545a6e79799fbca7805ea9455b93328ca418dc567a54f5b07b3441b18d9e62d2cea7add6a73a72bf810633d7d010a72f2de9aa78353690b)
(pk 6 11 0xfa42f0a9a0e3ee14d52b72501f097854dbb9610a683954ad44e5bab8a5f6cad42e29c591f201deb4a9e3f1c056397b53a5320c3ebbc653d694f3e59ca78ba94d3d0779))))))))
(br 201
(pk 7 15 0x1ea3a4bd14ee6b8efb9ae211168cd76e6fe9afba5f728ff7c591762d2552fb457d53c895f5713ebc8b245c595e3073f1599ab312a6be91d2770700b8e96382a51be8a3c35d3656a7a1643d6b793be665face315fe0ff79e52d8e0bf62b30dd69d5c138e79218fcf4121511799dec0a935ecde2b31de893162cb65134bff66a7e7)
(br 94
(pk 7 17 0x2b3e89e48853d37a93ded36514221fd726b60ea9a3e944d8c140612b169b2c147c8a9e58e473dcccd73382b7ad94df19cd7967915e37f27892fbf89e7b84a26b89d7290189723acc69689f3e46771a3aaf)
(br 103
(pk 7 15 0x3dc73a1e28943cf22c205da4376c9bf2095d52cf23d0a735c731d2fae0b48c6775847d944fb47a3e17750eb26245814563beb927493ff9bc359cd8bde79434b3a6f75a57cde74bdafba8f0cf361f5ec286d4d7b75149cdd77f2b07df2789)
(br 199
(pk 7 12 0x636f2f351703359135bb89dc265835cbdaeccb829bc3459a5d41f8186b36a78d96fb3ad3291b8a3ef199698d9497b5ced0513c6c367e2a1e341b6c81a58a878c636737e693c892b068487df)
(pk 7 15 0x8a34d77d5c58c3e560a07b9b65037d85d931b78b9958db2c58bd9bae1b7d963ed662dc647067c6c687c8cf257ac2f1bd6feea0d6f2f551543caf286cfb552bc60a3517bf2522507d94e0afb17d48287ffa6b3cf7651323294d2363c5f68d6463563929d404cafc248e9172b053623be6f1bc4554bdc5f5f64f))))))))))))))))
(br 111
(br 191
(br 180
(pk 7 15 0x8a0acf42031bd52b4c7da1991be9565efa550664795f6093cb61e3d46e57d2f63bb04feaab3187a9e7f6755c2eb82da71dad91c9eb0bc2408add60b65177eec7778a00f2aedf60a6aaf73)
(br 190
(pk 6 13 0x674e23a2d0f655e0a19c55d82733f9c9d0f6741eb8fb14730b32a0db1443c05828af5275657bb88097687cc180cd689e29b8e6b7b98d5bdd7ab)
(br 200
(pk 6 13 0xbd0bbf37364550fe9a84e865efb2c2f96b6cbb98dcd608dda7671aa4d5a093c5c2d3c43df43fcadf8e2acb37bb)
(pk 7 17 0x3c9cab99c83634b5f213e14e51153520c771a964e141e964342621e78a585bd99cee6331b3bc43246faa7b5c4edc32ce17d41ec60b56078879dbd8f2857d21aac7efaa7b70bda3e755bd4834b37c77b883107accea791a5e397096ab8157faa1558358aab75c67f97a68bdee492d8c055e1023227f55b03))))
(br 190
(br 183
(pk 7 19 0x2ac1526861ef950bd40aef4e28a2b43dd7e43b374393ab1d421f8c2779ceba4ff8f54567750a9e032accf4584f4508bafe761eaac5544c1c1a4377ad16a664e377729139dc1e776f178a86730e45288044ece870d6949b5b3c93dcc16108de9aff0b0cf0908b5b16feebd26ae8fca2920a2974e60db)
(br 181
(pk 7 18 0x20fd4074c1fae5426b406a79071695b5343815ea5c5eaa7291938df23b378bd64d6c2102f513a9a1d6ce738078089e6b5128ec3d895578693f15337439cd582e743e2a46a26a5323ed299d4fff)
(br 109
(pk 5 10 0x1e87aed3555c4f4c982a98e7d24f34949d8c189d4f73)
(pk 7 22 0x170f8ad4e7493545bd948a9910565d4543a5558ea7e720d964a1cd0fda0a0f455305cf43f3d2a791eb2f083492f2e960b7122938d43d4c735c44e09d48ed4f3b62c9a9e70b29e0324e91380f895131703e25516935ecbd8813ba40ba9c568b8409ccb074a4c2c4f9d4f732b2a7db1acd6d20aa789c0255dd227dcc764f))))
(br 180
(br 183
(pk 7 19 0xf7422b59dbe54fa48d0e3d576fe85159d4fa60bf253c0403e2fa91ac8b3d80cd77e6943ce22f6a7c2037a9c8a7d2e828558fe9eb840ee653d257684a1e0825fc92c2d726767719d0eee4e42f539056e605139dce608de4c2c3a1a4e2e62920ac7b6650199)
(br 201
(pk 7 14 0x5ed768a2a5e55c8c462b52c5cc59ac647f49dd4d6f189204aed7ac61e3f1a55a4b3c7e5610aa4cbc8a4753fe7f1523a9dd81e7b14dd6cec3b7247045c56c2a9e2a3b3723194393c12d935bae01239fada4cbd042a654f73)
(br 203
(pk 7 18 0x7aa9e978faeb576723c72b22f73f292545c74e4f71553d26dee646492ae5b3981775a1a1f49dc4e0a8739af79c079e55713d292a7d59ad844635ab7097a1cfaca4f8fd0f9e7dc3b8553c8ff8a5252309849f3ee3785fe7241a1eccb6ec12d919d938cd)
(br 155
(pk 4 7 0x5276dda6aadf54ca7d7)
(br 181
(pk 7 17 0x943a9f489cbd710ca9e2743a98a13b92307e15b294390f3887dcf5576b55b497a1ce6a624a126b59e95b537d2f840445a538a1c29eabb3a1e96b54d6ce7ae04bf81f77ec5c94261a5f50e760ed35572f3bb7c89d710b6b9d277ce435632a7b99fca7aeed192f4387cb69aa6ed392f438ca5c94b6a69f1531c83534397bb)
(br 199
(pk 7 16 0x1e2eb657ecf6030abd6e8f75343b60f3d59ed33ea6b632aab5aaea607b2d13a67dfc4e68b45955945ac77dc86037d53fc8c76c5aa77607faaf1f7667c3d912e57e6914f0815ba52d8b16e949174b25dd9788373e967912c5e30933b67d2272f195b1f125e9ee9633d23c066f77e978c0fd65d8bb300fe2aae734917ff13cb163455cee561)
(pk 6 13 0x1d8692d4a9e27235586eb0171f7647d754470254955aa957f3aea6c6fe79067c83138d7aed)))))))
(br 79
(pk 6 16 0x920a96144f4bf734b10fd4174d8113cca1d0996d99c0d45de623cb50a0d96ab7a9394d5627816274996013fd2d8b0b7a9d43a66eb617b7dcd14ca6a153ab24f337b)
(br 81
(pk 7 17 0x138ba480ab168e131dd30aab12c147bad259f23701a9051a0ec79e9060af54e2775b492e498ba59dd6c67fa6e9c29961775bff38322ffcbfd5561616f4eab930258b0a96649e2da99928a2bb534bc196ac752925f2f73)
(br 200
(br 199
(pk 5 12 0xd387cca129ce5277925b532f820f56c7ddf977a72f32c5a68aa0b7)
(pk 7 18 0x18c155603d1ddf9eef2d8f827523d8d354d6cbe59c919bc1219142a1d6c438ce75b97a70d58e12f4d69c7c90979dd4d6c29e9bc921c1df4f2cc719ea49065caaab37055e12f96726e2a86b66455c1557814d2110978f5b96ab37824f04eb6a6c708d4bf3c8534290ec76eab0b))
(br 199
(pk 6 19 0x527713ad8c70a0aaa4889add6295b31c69224a476775b434d4f81ebab686ab8fbbf05841bd71af1d1c9e99d38067efaadaaece41ba0b0fc7d95a71d9ea6aad4e0b7)
(br 201
(pk 6 13 0x192f396eb6a6051753c7749ab28a6e96a633fce73841510f2f190a3c4543d95bb39fd2ceae82eea7eaab)
(br 203
(pk 6 15 0x53d56d397ad85f8b1561123cdd93e72863165e148dad1c04a92ab13bd4a816db4e6469f3bf9791aaf029a0ee39fa85231d9c9d1571dc76739d0e33a70f43dbd5c1)
(pk 7 16 0x270553558f52f2bf3bada98543918ce3cee07c50091b7050ca1c16ac4eb72652b65b516a6150e73d7029eabb7a407148c144e35aff56b6a781012876f148cee084eb60ed6ceffd350c28352d0cebf8863c7e7a65b8dc5bce41dd96d3ed6872fa7))))))))))
(br 199
(br 181
(br 145
(pk 6 12 0x650f81b59e91f65513515a98f2cd49affc419ec8b23223651309a46cec524e89a3d51a95)
(br 180
(br 203
(pk 5 9 0x64eb3ed9ad2587db5a704979f7a436b6faa61)
(br 196
(pk 5 13 0x5c34fdb21d9b4e44613ee325b369c8ca6e9c0584642c769f9f1474b2f)
(pk 7 15 0x22c9f318a6061ae8aaaf788534e9f828493e6dd39e674729f4734e7418baeda5de516765e47111b49156453f5639f76fa50c890cd3cbfe9f44e3269eb25b369d720bb1d55e9ba21d75673cfc64fa9384bc2c5eb60b4217308c2ed3eea505b699f3492892c4b9e6eaa1d4222faab3ab42056eb2626fb21d43544bb4ee9)))
(br 200
(pk 6 13 0x550b2c587b5d84c2d399eaa461276364da3f11092319d6192f1adb2aa94bf59e8f4d6cd1a9d9b47c19d652325e1f6a2a7a73df8b99a87cb6a6d72ddaf34737)
(br 183
(pk 5 10 0x19eb6c59d239fbcc1e99752c3db96c06777d52140a373ad6cd)
(br 120
(pk 7 15 0x4d5e1a3fd66a6b746b747e3a9b9e6a76139b4dd6c75ac0f9e0a330c9ae4cd4df39c8bc75e6d6adb3d34151c3f3adec75da68194aad1fba0755cdab749a8f8d44eb6a43c2728b05bb86db4cf48ee4e12942a7054ea7bd4153b5a3ca6d88e1f42da031775b767eca26127631ce5f426ee33d20cd3423b2525139f535ba52c77d5)
(br 192
(pk 4 8 0x3aea5f4246faabc2fa460d950cd3553)
(br 171
(pk 3 7 0x176fc7657d5277)
(br 186
(pk 6 10 0xbc3ce9ac16c752934a0cef058533c3da26ed6bb9a0f639e9d358eb5d26f4a762f639d6d)
(br 160
(pk 5 9 0x1adf4a51989c2ee1284fefcc9565453df548a9ee89e30f11)
(pk 7 17 0xc19b59e9a2bb21a55bdf45ad1309e7baac3bec869efa2357d6fb9567b8a6b7591df88d1673a219155516caf3357d63b0066d573453d1319afde0e56dadd05e8aed8e5ef25b36bb4647a78878a8dab65501beb3b59d8dab63b44c2466322bbdd2d8facec5b58abab7bc3319efc510ba5243eaf0d1919a985))))))))))
(br 191
(br 117
(pk 7 16 0x430661a68188a8e7779bbf2f03eedab8e146559baed12e6e0b639781982970fa49bd575032ca29db828f51d8f250f1d1adda866f458a828cd14377537bf028f82c2ee4be94d10d97c828f8b2cf07cf4dea83df78b819ba1ba054f834e9cb45f4a879d7432f0539a52b)
(br 159
(pk 6 12 0xebb45686345566fb3a502dbaf65c2f1f1591e48bdc937af75726960a4b02d7bab0575745eaedc7)
(br 153
(pk 6 10 0x25897d3e86433456e2fac0a3ea562cc601d027dc24b680f2aee28eadaa6cde651b090fb1d5d17d2b)
(br 180
(pk 6 13 0x17b29e0385da16ba4605f1d561f634b3b145415b81454c75faa170f8672679bd94e62ba46c40b05799b4dc3587df57ce70d504eab84dc788e72e89)
(br 188
(pk 5 11 0x3bfca0b635d857d213285769bc33907d0dd219c8320b396d6f3ba4affd63cb)
(br 104
(pk 7 13 0xcafa2acb3a4e3ab163570da131539bae2249784bb3083c0cecdf529b82c323390b065acdddefc3a721e4e52a18a2ab0b3f648c661d6a4672d6d17d4301835332d24743dbe1d91f)
(pk 7 17 0x7265d35c2be0a2ac8343d627bf21177e0b03ef8c3efae9eb1c16647e5119b162a0adc3a9f708ba841f35be65350a1aba0ef9d134935daadbec237d61bcf96138b4ca8a6a2d44c6be9d39471f7780d4f233744ce9aa5c3b3)))))))
(br 185
(br 145
(pk 3 6 0x2a64daa6d6ed)
(br 153
(pk 7 17 0x297dcf6562dd358b46b1e1a0727f1caddf82c1e747c1f31c4fb82c57651a2aad6accadaf79063a2f6de2be505a4a598e9cf62c59c34b631ad4bab67f785a6cdb3e93110de489c87e5757619b5868de41bad61e1a224bc64713ee0b2b6d)
(br 202
(br 178
(pk 6 13 0xecd1ba909e6b47a571eac18b453ad87aebb46e9c3d0c3b4694d5bce681a775b75dacfd38a6ade6045f5d0fd3b1de4d430b)
(br 180
(pk 7 15 0x15479e9c80887b2ee87a6bb46ea46c8b5d0f4de7f1e9c1eeefd6b960b016a866d6cf4b27e18475479d59a7bb3ca67b906cf77ec5ba00d8b08bea5baa61ed6c7782d5296e8783e15d4e682e2bb4692d344f729c7305a186241bbf1dbcdd4d13c3f789)
(pk 6 14 0x15c0619a687baaefcf43b7413377eb6eb5993905ae87a190cee7a6bb74e0e73da7fa1113c7bac34a47662d10d3769c4f390fc69aed1f)))
(br 180
(br 188
(pk 5 12 0x150b665e6eb1dda727302bb4ec3ab6726d32d38ec78a4dbbd1a9d6de6d3c54d)
(pk 7 16 0x2282c3eed0b87332ed639ea29e6173d76b5a3bd382c4d1ea6b6e45f48c5ac796dc2b973059cbb45296d169dd339dceb4478061ecee97bd8c33318f995cfb1c1e22198eec796921fe47640ceb62c792c6dd6793954330fbccdad1768ca9a3620dcae72a5d3d3ae727307c16f305cf3695))
(br 186
(pk 6 12 0x32571dad9543d0eec22248e62b89aed2b672559e4f065b2ed16b7d6768ab586ee8a5d3990cae3ad3bb4ecee27e874062ba4fd5d832d3bab7494cd63815a7769db5b1)
(br 183
(pk 6 14 0xc1b64253e096c8b4ae638adba8621b72acf0e4ea3c3422c615c336b758875d733c5d1d6b4579a17ed)
(pk 7 19 0x3ccb8539e7528b16522b9ab9458b4b9a7dc3dbac5da798cb1d2d8b6b5d9545427c5535acbc30ccb639e945b8020aa6a9ec804328d2d3d9ab899b113dbcc4cc4937b46610d4adbcc4ba1bc57766844ab5b3fbf3ea482bbf52ed4d3ccdc8c5acf75dda19eb3b0a9d4f52d142c6d433780c9ec4ccb87adfbf7d63a4a5b9)))))))
(br 153
(br 159
(pk 3 4 0x158494f36138f)
(br 180
(pk 7 13 0x30d52418129293e15c4e13ac7c91ee6c5991e4a04c920dea3e006eea72bea5906e8687d1f928b4ea7a8ae25ac7ef0074be914145afa6b0529faca36b8991ad244faa1ea7b6ef07c2f18c6da01cae122dadf90f84b1b6d5d1)
(pk 7 13 0xc9dc76b621de2485260ab64221aa36764adb2c01b2d249652935370ba83a4f87a9cf752e3adc42da74fa64ab6c961d0fe315d943332dc4982cdc4f75db5d421961f9236df251b8ca590dc4ee928dc652f912fad8b)))
(br 187
(br 202
(pk 7 14 0x5b1b0dd3d71a9730913c4fbf8b59c99550647caaea99561b714554d5a097448b69dd4ed2983e23e51ec6362b0df14819a1afef239b212bf2dd61371d49edc8584f7409c8721a6e463d542d31fceb0a9eaa9d3ee245a8192957b452be65e64f2b)
(br 188
(pk 7 17 0x7542e865086ed7959e9768a8dc30c8b37d38196f9c6e1c946e2a7bdf9c8d51d24456775eaeed15de24dd4342be2f6e9ca4cdf0d7fe843ac7b3ce925d49fa58f2caa12d8b917a869945de6e218645a8b2f3af8ae4321cafacf49e9c88a1ae5eb2478e82c7aaa7402e484340f4e3152b)
(br 180
(pk 7 17 0xd3b19e613a02ceae61f07d1eb1d278a9d77a80465552c5a6b69dd798aa9b74300dca9349c8ae3a6e864e13af8ad68b3a4ec8f1ca25c60dde059bb912ec43d8eb5b1aec3e52e128091836cee94afa98ae52e954e8884c431fd72aa31d72c63aeba18f8ab1928dc8d54d74331ed)
(pk 7 18 0x854f648e1bae198a227b58e6e8ea11b0f6ebbe91d2c4d38ea1aed48fbbf6382c13d0dd198fdda2263eedaac594475dd28956e356b4986d26139cada9631b928ea8b11c87cc50ca47c8ee303ada9a4b7320736b196f279289e5137aa396b4328875bd82ce5484f3e5864a46ba5713b9ad2cf2d5da3f7352ac46e11fdf))))
(br 188
(br 154
(pk 3 4 0x44edaa9d)
(br 156
(pk 7 16 0x75b5db447d9454c856111d4f68a6b4e7540c949652abf1c534399c9adf52e153d35a7eb82bad99536ca6b4e332b1e158ab3b0a6d5338f4bde465525a90a7028abab536a91b136ed)
(br 180
(pk 7 17 0xe5da84687c42342c19743376a6a11a7faaa854cb13e178c5574330fa682be81f84eadd21996319e611459f775a9665d76b5c746995184a967534aa75349ed7660ca2a6bac7780f9cdb26f23d53cc24f838e535bc84e6f5373a3975a42bd9cfd63cb157289f7c1886c5848d35d695534edeb48f039b645a9bbcf20b84fb95)
(pk 7 17 0x672aa92a9c9f74ca9a680fb4ea794f5b9646a6e82d8e65b828678cc55dfef0f84915a58ecbbc3f54f3096d4c04551bdd05555ba5154c7d1ede36b68aa72e137751bd267a69dbba0a69d08f83ee49a8e009e7ba2dea936cba72efc3932bdfd0c8ab98adba9a3749354f1e5c9463832731daee963558f153cb2df))))
(br 104
(br 183
(pk 7 17 0x1add03919457c3a32ab8ae08a29d3aec8294405b7cb522bacca20a4e5f1d436cba82aec3b5b6ce2c75ac147e4b08e8eaeb64b055beb96ccbbf92e7bb4eb4352c1362c22fac601375f661373bac15da563abb35a3aab197995cee3b6c5c513bb20575b23764a6e5654966b41f6b2bcd39)
(br 171
(br 190
(pk 6 11 0x353c954562759c306a13d636a63567ad8d8bc9659ac334b359447859ac777d1fbc8944e6a541ba52d0cb637ad4dd)
(pk 7 19 0x929d7556f03d8c6d554cb0d078680f79e6f815b94caa5252f6479583d8cd44f3b3e75a27cb218ac3cd6cc2b9d9febc9403639aa91aa5c94a2b30af912facbe9281ed425638bcb0d15dabbf15e2dda6f5b5da190cd759513d4ede92beeb678054945d31ab2268dd21a97bc831f))
(pk 5 10 0x1fbc6e5bd996eaf82f5a18059c8f49d92335051f15)))
(br 202
(br 183
(pk 7 17 0x1d27af9ad16d65f376b393060ff2869d35b635b742571a844ea2b0152cd54f30709560fde6aa791a59bc3390b4e5ea75810f8aa26ed0ec5ad7b6657d3543373a90869bbb45a567257eb8d46a2d1f9658b25ba467215c55da3b6e87f9211527dda2782afb45ace4dddc3f051b0b26ac58d2f8c8ad4f4b866e5b72160505bf2520acf2bcd)
(br 171
(pk 7 14 0x1b22d3a317b22d9675d7c654dad2c1f056ae8663a5b1969586d7c133a965cd4cd5aea0ad257d2e252454585a15ee264ee364e0f358a6ea7efbbd2c5a2b21950b02dc5b56b079a8d47c5cf5d20f8fdd022d43c7ed66b2d1068f25651e87d8b0cc011744dd57fb45b650a54d6470b49ec59ac78b958d)
(pk 5 10 0x10ce43d43753e561aff56cd47c72865414caedbe15eb)))
(br 160
(pk 6 17 0x147177583e0aed860fa1e3863d6e9cad87d8ea6583e3f430b24d7c166beb8d64fbea97a87dd395f1d3d433066388a20f6b53d3e5732ed0aebe54beefa7)
(pk 7 19 0x3b5b535d9a8d4a56c64d4a8ec27e2c5769d1cce6a3f0a296c06a60a63ad80d4c1ea7b7e2e19605ad391f5828bb1b113f07e22d6c58f028d8ae32a62d198645a3f09a24b0f17b62bb91c87c5ae85d9ccf27e02461f98b840272469a2d2aed2b0abcdd47ba9018adf))))))))))
(br 191
(br 109
(br 80
(br 76
(pk 4 10 0x2d7d15c0dcae474af52ebe2d0fd1)
(pk 7 14 0x4d6f4355c57171a2c74ae93462c3eeb1c7e6421d2f99528b70a8cb3ce9a98e72d709e3f35df536481cf45d7d63b72ec2c11459e32846e9a9282de3cd439a2a4c55d121e415e8f20ede689ae3029cd576953e52e742ec70fb44ebe95c76a70f994baedf47ec66383b70ca365d8cebed29d7190a353aea0ae5c7e07636ef55f6bff))
(br 85
(pk 7 15 0x6b15678c8fc63bd168cb735c2e246d1a5051b9c415bd16b735e6834eea2b19e4609f5fe255c1bc61e8a2223657d32beaae3bd3b77469dda32de18360b9a378673e3b1cd0dd5f123d196331959bf1a85328b466f8d4eba83bcf8b2c7de5c0384fcf9d7a37f8c74bb706cbfbd576bff1e20b9bf15addd69e58df4d58e3cc39c5ff33)
(br 145
(pk 6 13 0x2e2bd9fcfabd87b450c8ff91f8bed28bdff0b0988ac0fe4b89d5c2c788b6f60f17a521bf8c77b5d5702d6b65356bc26ea5053986bfd0c5dfe2fa3c45b7b3b)
(br 100
(pk 7 15 0x1af94d7fa08d4484d83bc3d66608966cc9f1563fe7f3c8aff694157d35feea17633c5888d547e070bb5f3e2ac6dc7f1adeb18796806941214d47cfa36028f7f169fd1c623f8e054f95f422aa1f63e7cfe3f55374dd67d792b)
(br 154
(pk 2 2 0xf75)
(br 84
(pk 5 11 0xad0c6b87a115d6686fe417f472c81bd9847648ff8fcf43c538f9)
(br 155
(pk 2 2 0xd931)
(br 196
(pk 3 6 0x431f8be7ff3e793d)
(br 203
(pk 5 6 0x34594823b79af937ae25f28c14e477f11e593)
(pk 7 16 0x188a737eea19b81ea86fb33769c773c3c720b2b4a753795a0a31afc884255ec56b4462315cc37e8dff353d2f3e1bf7508acf2558615ff9fd0cf2cd4e7a26a73a6d4e7a572abfb1acd409d86cf91ce6598fd92cd04b3317f413d0f73e2aebdb9fcbb327ac039af26d1358ed54020ed545d90ad1c111d99c8b18affa50acedcad1437f7511))))))))))
(br 183
(br 181
(pk 7 15 0x7534e728e5d7df20d83774df513e8be99ce89cbb3675c293cfe21b08cd9abefa8edd705a2c6e64bb158ed6ccafe6b15813ae324f054d7d9337c91d34e4fe25644e7f15cc64d4fe9b76197fd17d030dcd8cada6b1ccf4b493701ff7da78335b0b9e78cec9b91df)
(br 117
(pk 7 15 0xea6cdcf445e605393e1bfd0de6b983b9b1937e5de6ebe84dfec08caaef330232f3c77d2782e6ca537433ae57d0fbb0d918c4a22d4d9274dc6e7286ea37f3d61b82eb3a532cf743d059b190b9e84e66947ffd0de7a21b1579973045d77424c064e2d098af30f67eb1e7264f06c0f15e60d88c9a94543eedf4516120b8af3d12b)
(br 207
(pk 6 15 0x8ff867fe85fe37de6eb9d02e2dece435dee4c6779bb4a37bc09e6d5b4a2f82e2b16bbb63a3584a2feb64f1b)
(br 137
(pk 7 16 0xca74d4052a3a83a9e01803acef73e338ad0252fa8dca1b0389c2bca6bacca6a6f94393194bbb1acd4652e4c9ffc35a26cade2bd97e7f9ca191332752c497d94743d2c9c1b329bfe44b89c069297b200cf277be920ac59d4b12c46a35fe2122d9b5ff2e961dffb1c7)
(br 101
(pk 7 12 0x1d67c99ad36bd9f4dc36ce2716befa8580c357d9300f5c2e1e3a1efed6be86f146d3889d76024525bebf915dcc1ec8b46c8b7cdfd817d4e2378e943a86bb7da559104c16728492373899)
(br 141
(pk 4 7 0x22809a711e89c7b32d69dc7a93be866a50b)
(br 174
(pk 7 14 0x1302a2d9aec3f136f552bab020294a4f5de77d931bd34a2468beabd8f5138584ff9591604be01a555dad1e9d37ca8109862f55ec6c260a0b7f20982956df0b8daeca53abf947b8e5f6a27e70da99bd4bb35ce27ac1b44bda113b5a3d1eb3caca21ecec577)
(br 104
(pk 6 11 0xd97a501908a85cddd729aa5be875e66eb98563b0c3dd7d92f9a8d89d6295d5f6b219d6b85da3a56ccce92960a6a09cab9ad991b5a3a277704fdcf)
(pk 7 13 0x931b1387d138d88d576b5d32517687e46e2bb50c16d6af9599e064b9e735d8b119abb16ee361431b89d2df4966a845594e49b162a22ed98432e93a2930de7420bd70c98c6e5829a86ee82d7c861bb89)))))))))
(br 181
(br 145
(pk 6 14 0x5b089a8caa519f03b86e56ff5d113b69ad32fd003b67ab5bb2279c5b06384ab3d91aa388f77591766d65376b7dd91b068e35751233b)
(br 174
(br 207
(pk 7 16 0x1c8b7ab91978da9e3bba63db1ba6919e86fd4f67f5fa07dc6eeb7b247ea376b365b3df3a264f39f05dbf5980cbed8c7175cdb5e5a50f7022f657647ca5654ffa46562f53c6c2cfd2bec4c8d6cd5d47aa782e6fab6d5f9f31cad6452f551f9d6b354793)
(br 119
(pk 5 11 0x124a26eacbb4dfb7c8ee4b3a3afbfab91ad78cd3d35d7)
(br 182
(pk 5 12 0x62767c8c656f08a5b44937ee5c4e191194d195abb76f4917cbc6b335d9)
(br 196
(pk 5 13 0x1ea69c9786ec727f64eab67a470d15ca794b)
(br 203
(pk 7 15 0x3a511b33c3ad2b5a08db7dc3a6ff2b90ee54b352704fea775c427ce52944a55fa26b13033eae5d9f0e91c4560c8db6f671b49638e81c396d3a898d9749cab3a50ce32365c4f95252cd64c322ac8d850322ed29a866962bcfd923)
(br 141
(pk 5 9 0x273d288d5c4f66ae5d259f4a49751b4dfbae5609f64ea5175d4a13b111)
(pk 7 19 0x3ae369b8ff64d6a94a21d27b36ac8ae2033c5bf1a4af4d2d9d4bd2da82ba50386675c64a277eb35e0bd8fbf5982b39dfd4c181beae08bb6fb966279a5b136cd8149d2945ad3aeb65e0dadb57a511350ad132a93694ebaa95b5735470bb027abe35994a0a226a2cceef73e6b43b4aac82bb8ee6b4ac0aa511357df67283701e52e6a369446a8eb3377dd342cbd4bc7)))))))
(br 180
(pk 7 15 0x1ee1e2ae8347e1e4fe380e3f1ef4a4618a6ba556f781e035e20dd15391d769cadf5c729f47ca9625b7cfa9cbab48a6d0f39377b934e4544fd13e268a98ae607231fef0e522dff73c3dc2aefd93dc8e220bb291c45bc0df4f576ee85e8e077d632710311e959ede1f3744faa52d9da4cc713a5849f77d5e724f)
(br 198
(pk 7 22 0x8e6e96ed29782825fabbba1abade8988e472a3a40b5fa6a26722dc4e96474a0a6b54395b5287dc7dcc89bd297748e0a545e9a0a6a6f2505c8ea9a8fc14e5d59e26979737ed)
(br 96
(pk 5 13 0xa574746a5e75a28e5c6b7576c739497d2f05354befc20d9c55f5d75)
(pk 7 17 0x28baef244e451d66a498d9b3ad6e587f1d6fa9641b72ab78c45cc556cead7235745ae945b1b2a7b87869eb70ea6aa32ca58a22e8286efa9374d414045ad94bdd4d5d3751027e500ba979fdf8756daddad5c0d76978dade53b35bb465cb3d760d0f35af53c6ce648495f9429abe806c7673903a4bea272c3b0d0f90f195efa72962a6b2547))))))
(br 117
(br 180
(pk 7 15 0x7f77f15e6054d1daee035c62bcc694a47746e6bbae2667567a7c54493d377f3b17e89f0d1dd71c736bcdf49e79988ad00634dc5d15e662528abcd3f95f43eecc77f2f0f1d4498b78b924f42e92347a2e9f36f3d65645e35245c549a39d28a2c73092456d4a0b8a02f3d1)
(br 190
(pk 6 12 0xd65c49a94bc26f0b9d6f7dfe528582ffd4b8e1f8a3fbb425b401ff0f82e2e8bcc378dc51543fc52ff438e1f437985)
(br 200
(pk 5 14 0x1914e0b1188f668997a48bf45f4dc6e3f4a77e150caa0a6e878ebb)
(br 91
(pk 6 9 0x3d3633fc3e8606a2c4576d5156785cc875222f90f8540ccbf29bfc19088aa6804bc3a5)
(pk 7 14 0x1951464361a7454640dfc80f5beff0d8fa182abfeca2794b8de2ffcf324346e061eff238dd3759b189ad765cde2d281b7a4900e2b6456cc3617628b9ffc0186ff42774d4704eab80e1bcc28fc8d86ff4323167d8b0d0f97a18181a6ef5fc193bae2372491219723ab4a139ae1ee6c0c3e77430bcd7985c7)))))
(br 159
(pk 7 15 0x3d0d3a731da76cf1cfcd81178ac25fcc47a958ba962819154cd8105270bc8d7b920aab92c56398735ec52983297d47355e2fd3cc16e51b639237e5df48c45799f705bfe311971e9b8ac5d4f7d639297ea5289cfa599689c246fd78a061b75f03ac799b8273735c6e4aae7e39455cb98e39daaa5efe451b3d6e4f6c082e7b959f4f51b9c46efc59f15e673d1)
(br 203
(br 205
(pk 7 16 0xb60a862a74b7fcdd7c12c69af662b75cdaf81594ebaf9c317b2bb0555ceec4174b3b9b35a33fe10ea7525360d9e1f338d960c658bae29e60ce4d66c67fc25f4a1587c6c8e49351b6cff6d7982e7a6c157c86554214bd7e94da75e7f9)
(br 145
(pk 5 8 0x2d665424c8ecde6289848d4516b33bbd8249f3c26d)
(br 211
(pk 5 14 0x4b433975d1c14a7af7e745bf236fe6d2fa5)
(pk 7 20 0x6316a27547f436e65e675cca731ff389d459ff1c476a2112c59ccbcc8ecee1423e7b5bf21a2a6e07754f76e970c0ec36e622d4b02f0d2ea944f4e5ac75f7398cc1a296ea1d17668e496d32227545429713656d7135a46c47a3610a234236354d96da26881163d92502b72c7dd132ed6991d9eaedbfc3fe54b636fc4e899fdac5ac689e8afa5))))
(br 155
(br 196
(pk 6 12 0x114fe3f86aa7574e20387c8fcba971cd41abbd72ff3cbd2f06e63961978f17cd4681dc9d98a9aff432f47)
(pk 7 19 0x3f2950a28ec18e115b327db28b6cbe6fced730fcdd148a36757a223d77fe0ca2b659e1952a26f7ff7e5e151e0f0266cd9a5452f79958ed1daf878ad54be1450bf65130fa50927c2a08b5515b5fbd228ec5405c51d9dc5469ae3d228d155f0ca7d73fe8e4b190ecc5131504e2da28ecb538d006f5b8e3a384f9e2b942aee2d88e3d8d8ee2fe7f87b5))
(br 201
(br 174
(pk 7 14 0x8a1aafb3dac64bb3faa94f45b3d2f8aa517b4759ae30c9088e3366cf133be3444e115e2a7b4a5f27c22e539aba94a0993daf94b8ceacf27c4cc54af28326dbe6a962d6f3a9e97a950fd0ce1f9399e946cb5383885927c558f67297da94abff4fa212af9993)
(pk 6 14 0x296135a5a38c9b8bcd47c6c91c3d0bea962bccbc559e56351916a2df188497ad8d77c5cbe565e3cdc19be2b529b951fc3))
(br 185
(br 196
(pk 5 12 0x8d52f62e1178c6bea8b49f3d392b17a39e4370f2f08acc8327eac315)
(br 210
(pk 7 16 0x6b851323768abcce465631af645a89e8d54200ceb94834b0da562e961f7dc6ed8abc1b3ad95d2f0faa91c24b1733ee4754743f58661f2b28bb45588a275ad8b1b7e87c1ee865cea93a2857ff18c5ceb90dac3dabe57d4961768a8da497d6ae1f3458e96850dad79effb3)
(br 84
(pk 6 12 0x7f516f3452f4f8237a5e4fe51a065ae10bb5affe2d43b30fa585cbd99a5868f3f83c1bff2be91b1)
(br 153
(pk 6 13 0x18a4b781d8c4fa3fd087a89deae92b3feedd1a043cfe270be887eb1f54f4735bea9fbc07ea87ebf576c5)
(pk 7 15 0x2b75ad1cfbe50562afcd576a58e86b13319baefdf7393d328adc7d85e60cb9f743c97ac543e34dd0da3666059e923a4cf866cf0a8eb1a7b5b5fcafb8e81a7a2f66f57433b944b19cff61fe1d3739431ede36d17f0d5d152cd10662b09f5689dd598abf99c7ec8e472efd0bce19b2fb84e1a2a7292139d87fe503cef2dbd7fe8e51b1)))))
(br 180
(br 151
(pk 1 1 0x47)
(br 196
(pk 6 11 0x12cd923ff0f05c0ece7bfc3d7e12f25b2b457cf21a3d22afb6b5ffc60a97d14bf91d91391b1)
(br 91
(pk 5 9 0x1daeb86c5c0c517f92c8bf2eba8b3dc0c6f75d7beac8fa98efc5)
(br 84
(pk 5 10 0x3f8fcdd0df43e3d40f14dcbc2fad7c68eafad62d2f4f832bec592bd0af86988f)
(pk 7 16 0x45745ece6b8e8aa489315fde2f27c7e2b0cfb8c6862f80c2628d16b3e13d59e7a0e2bfc2f5f67f5cfb89993e0dbaf143d8a84557d73fe8e3a722d04bfc24901327143cea5e74dc693f946e5e1e465c84bdbce81f159f28d8bb11d026247f4b775b0fd920c92beccfef036efb2077a87e5c7ac75cee62dece5f2935ed45c57aaffd)))))
(br 200
(pk 6 13 0x45de0c97c21d77f0e2c5a5efeaee59b8e46d1c35963e62c3ede12cb7c0f6ffabb12d8b1df617997c3)
(br 190
(pk 7 16 0xbc2b95af7a1919b97076a16d5e8a5df4dc3f8e425e6568aeccabb0d5ab709780bdc8cbff07f1219a9cefc2170387cd6298e171a9b9384ff930f02f9577fc3c1f8e3589bcb6be130c4c5e0a22b959ffcbc903cbd7e16f16ad8352f77ec4935997ecc247ac43adfd8e24362666e3e24d7c1cc27adf4bd6e1c59f515d77fcf96f3)
(br 210
(pk 7 17 0xf4e4bb03fc9462b0242eb946f8bc6af66bb3d3a5dfe4456ede437f664ff83775ff19e834dd9485fd8938bfbcfebe3726a748193c67a1fb221be5cbeaa8f590a4cbcdc48e4aa6a8abf0b44bd0c7c6abe1f3d7d1097a4d77f91bec91ffc580062ff556fda2af3)
(br 120
(pk 7 18 0x5e6479dc1ee8767785bc07b175e102ffc8f08c98d9e747c0e865e1e2fc5c9b504e322e1dc9c64e45d0dfbe7216219c6fa093bf62eb85a6e33fc271786fb7cbc2efa3bafa1e7f51f58cd4b4876424656c3be3038bb703d61b7f03b3909c96e38d6631277f2708d716721b5503ffbb)
(br 151
(pk 0 0 0x0)
(br 160
(pk 6 11 0x7f3b75aec863cbe3fe37d1f77e39aec3eebe8cfe1f169eec94466643b490389c36271ad4469dca1f8b86ddbec508c2881f2bec52f0f864358ff43c7)
(br 186
(pk 3 5 0x7dc7fd1343)
(br 198
(pk 5 7 0x49b46dfefa049cd644d7e2bf907b1b7b22caa132061)
(pk 7 16 0x191279456105ae44db95f4ec00cdc2f519c6356f0022ff91943948718dfe09c8e1194f15b6f15638436035ec8cec4637fb101a9022f94f11687b7b1c2d70ab0e11b7d44d143b7dc624190d7648dbc023bc9977d3d5644b677645a4f1ff0f18dd785ae1fa26fb8b002934319fe272362428a27bf)))))))))))))))))))
(br 183
(br 95
(br 185
(pk 7 16 0xec0884d1728656c193a84427fdf7d42e0ca2845f456e960c11fe57d15d85a3dd909ffe8b24793af527d605c0efea795d8cc8539e8ad6a79456dd0ae1dd2a07fb7c8ffd5a273dd4fd137810d988b86cf80ea78817aad8d9de73eb445ef9eab6c632bbad9b5f113689b5f2fb5ab65c1395d24a26eb78129195dbd5acc7395)
(br 181
(pk 7 20 0x18b2db4428b645f2967cd9b3c70d1b9e82bebb9e3fc3dfe723e52d17d3539794b0a3fce4465dda0e50b5cfca21ab9ef2f8d9231987ca3fce73c369b19670ebbd766a3d28bcff39372a291775353727cde3b7d353bada596f39ea8ba1b8ff193eb31bb16d11a3f8889cdca89f31a9e63122ab622e829594cd)
(br 159
(pk 4 5 0x2e06abf6046e938a57)
(br 155
(pk 6 11 0x850cfe6b4572a471d8cae458ad23fe4fe3a91cd43186ecae3b931950ff06b6df477d7cf239eaef7c5b0d158ec1c57527e4dc505c6cd7fe7)
(br 180
(pk 7 13 0x12e9bbfa4b39eace362cef09f465cfe63089f0931070b47445248a842d4968bed3cc448eb71bff9c9dc1c7f8c0ae47fe9688473fca63d62e2384540ba346e3aafa4a7c67ba3f9295)
(br 120
(pk 4 6 0x2de31cbfc967075745ad4f96f)
(br 100
(pk 4 6 0xbe7885f2ff1ca11f6f)
(br 190
(pk 6 15 0x27c442fd77d5d9aa4d7ff9fecc3a6aa227675f6221088b5d355f1267eb3ae9303b73f9ca1a1371d677abeb8e21446bf8889c1b5b75089d9d7cdd0d895)
(pk 7 14 0x436a173f2eb8a8b91889bcdf8da2070fcb4f1e7ff8c4227f16a1e7dae119a8b5aff8d32a264e5b119ddf943fe24fac5915b4f73d15c6367d7e3186b68ae2ecba2bffc2d11babe3e86065eb5ff5f43073457cab7)))))))))
(br 101
(br 181
(pk 6 15 0xfa6a327e3adc13c6456cb0709b8a556d17d75fc97bd449f2303749bba25d4864a7d0919495e6514dcf14be9f8cbccdc0c89a45c7ee444ee8777744275dbecd2b)
(br 185
(pk 7 14 0x12c3549ba69591eb14ea26ef374860c5717289df442dd6168aedc7a8db5c579836d68afa21dade75595ba29639b7d5582bbe993b8c1e88092bf36ebbf16aaca38131df73ff33c5a288ad347bccf324b62e2b83e2779a68acddac78382b8577be88ab7d75adb8b42bad8b43ceb4a48a479395)
(br 180
(pk 7 14 0x236459ba45cdc7e4b17523c7b8fc4e12c73473906341f9b8f7f3cb9f1792170ca91e9f076a479cf9e5e65767839152050ad8452484eeb25a9089b5246f643c92ab68b5cc468ff55a4a689c60d16d5dff37799f93e0dd2bb7d9295)
(pk 7 17 0xce8a7e0b5ea8bfc8c86cf591589adfd0c4bccc7497a9908d8d89bd4b1878e98e7b31158b8536490cfad6e8992845d62784f9287df40f17a5b457747e729305cae3aee78a4c0ffc3a86da08b55bcc6cabb5b8a5f556ea1949f9254cc7476cc24d8c4258efb9d57085a515581c74b8ea7ff80edc08c4e6d9dd394234117ddef33c9575))))
(br 185
(br 174
(br 94
(pk 5 8 0x192d8ce333d8e5ccf5fd1604511937ce4d28eb)
(br 211
(pk 6 10 0x345bfab5ec4e55af89d571ad24b9e99e2249278de7a92fc5f690df454a4c5a9234ae6b089d475513b)
(br 91
(pk 5 10 0x3d502d63a6e1f431d2e437b91995f08cce3)
(pk 7 14 0x63812b2b790d2c145bc67a1f43339e0b4277cbe2a19cf2e026be6dd4fabe192e7b247a0cd0af64f1ae2e13ef29196b236f6fcae09ef713b5a67df0eb3d09ad55cdfe32f85cf422c61313cbff48ceeac17cf35abe63db1d81ed6db348d829ad28888cb9f40876beee1d3d13acc86ee4305b7263b2790ce9475e7))))
(br 178
(pk 7 14 0x3abd58ac7cb3d0cab0567ef495f0eac6c08ae362ee9c81db9e435a1dd39268ae2d37159c845e8ada48f33775d57c699e173a9a2751a2774431e3eb610cb9d5d0fa4ec8332ccb81d8cac2ef2230f5b057ab20d35e6365d7c177b1)
(br 104
(pk 7 15 0xce850e0a1939432cdd7d928eb373aa2bcc671decbae6e569a1945688d71add13a8def3ea9962cc8c02e473d0e19944a4773556e7945ad0eea5c28ad991a09236e1908c77b2524e87928495baed)
(br 90
(pk 6 15 0x7d2cdc8a273ae2ce890e27b5a0f70fa4f26ff447c95d6dd5f14a5bad63a1feb9442412f2bf08f4e8da48761c3d91a2aef45e6be566b3af39aed)
(pk 7 16 0x65816edecf288143224a28acce14d799e40f93f0cf4e45a751147ceaf57989374d1e37b448c4e2d175b4b32cf01e5775ac6b99062e684ec86d93e066755cc9f67cb121e95cb98b89edca2d61b91d984ad8ddae2b3cadd)))))
(br 181
(br 159
(pk 6 18 0x28afeab6882df576871ae6e1736f0593b65131743a597c95fbcc146c069e2df4beae7ea0dbdbb55dad)
(br 161
(pk 5 12 0xf2bf1b3b826a2d56f308e2b4b9d2830e45bad36d3946755b28dd2544713ca5b476772b)
(br 196
(pk 7 15 0x3cf57ce4be6e05a97a931b2467a5927cd71ff872323c9f07b09cf3f8c84e466cc54ac6a7a1e422a564395e634512f8adb5663befc5b0ad7f64d6139768c9b848cc53fce472f5e4d92899d8c3e723e58d4e41f9d5952c05b26a72a2ed47)
(br 203
(br 151
(pk 0 0 0x0)
(pk 7 18 0x1a9b1d4f4150b3c760a9e9450b1c2a5dbfe74e41f82919aff42775b07e7689d271d320537369bd8c5c656c5109372b5d77e3a6efe3e3faae1fba8c9b8cc743cdd6e58e8fd6c3cdafe6e7748cf84de4a37024023b5b3bba859e0b204422525d7e3a723366560c18ca7ffd81369b9b397d0de75582b070a7374810f494250d2332675a583191ddf))
(br 91
(pk 6 12 0x1489cdc2c193f48db69dc466b4effce4144d6824dfaea2dd3975365251b2313e92b5a56775cc517f6a1dc3e4facc2e7bca9f9bdf)
(br 84
(pk 6 16 0x7eab19170faaebe5f6a36cf48d42395f4fa1f7232b39a9dca36c8ff8370b29cbebd)
(br 180
(pk 6 12 0x213a2a1e463d89f03b3d253715c6ed025b2fe2a3749cbc8760b3f8cc3a47a4222a238536ec8486ae961a727e33252da8b05a7d73)
(br 105
(pk 7 14 0xf6199fa2995d728e79e86bdb054f6d8ab4d691693840975353727ca4593e7aa2e927f4370f289d5cd77ca13b4264c6abf2512cff243226f9c6ddfae642fe223fc9b7e19bab682e6a22a933774f4ad06d7db56c6b628da2b65a4df41916fa7aa2ea4f848aba8e0f52445fd44dd26be1af2d7e4aed1452692af9b893b)
(pk 6 13 0x1baf8149ffe0cce4f549afb67f91de67444930761d8cd666d3bb247fcbe0b083d131b6512f67f9d276a3d0f3bf46e0b35a323b7dab)))))))))
(br 159
(pk 7 15 0x44a8a79a2bb4fe22b91407aea2c4555c5a1ef30b2cc37150ef322bccd77ab5a560affdda147f75dacf79a2beaec189bd584bb4ac2acf79bb72b1d763715516bdfd00f2b76aae4f14af2622ac8bf293fe7f497995c099e6b4d779cb)
(br 174
(br 205
(pk 7 16 0x16cdf5af9d4242b9b43eb33ae0a6bda0caafc28ad9cda91927af85a322b8dbb50d141b1a4fac3bb78cdd3ac2038b60e6d6a37b3cd4fe58ac6d168b67e2d9636ad95e33a10f39aeb2e3a570ae361b7d65cf1145777b30bb22cfbf2da19a855dea270a6d3736138eb4aedf46cef9c2ae14566f56324f06d2b050cf79a815e45ceec95)
(br 190
(pk 6 12 0x1d354536c09fc57cbeb67afa6a12c586dd1a89e2b4d22c5142120a8a6a28975f27c2c173a0a22fa6a3a4f14702bfd7)
(br 120
(pk 6 11 0x3d6d9a9194be94778df7df414be6e0a8ac71697fe85bb9d6834d4b40fd3bc3f3728eb922d93f4aed8e45159beb3507)
(br 180
(pk 7 18 0x546d27e95f0b50c7e77e8566638bb5b2da128a36866be0e4ff5c1b6b368eeceab84df187e5402ec8b4f7c62b664f98b0fca8d29052f9b764649f156b433707230f736ab038cb5919b5ea2a5c2c0ce505673d62c2611517caa10992636d37232fb189f0a0e15d48c98dbcf5ac1c8f44156f560289ef71397d18da0a7a756ca9a26d5f7737f9)
(br 110
(pk 6 15 0x2113ebe2adc573f2368443d91f8a9a8c93f7ed8845429bd9b5918173ce8144f6b2891ef)
(br 100
(pk 6 13 0x28ae8427c57e7cee0a843e2af4156536acdaefb52f8280abe7e7a55bc686ada0acf6b13c3d402f4576e0a9f070db78c9e24f8ee14f4dca4c46e3)
(br 210
(pk 7 15 0xae2a6ed6cf07427a6a055f353d1a0ab73533db21718dc8c6a466e3fbe5f4528838c5dfd92f9b89e512bd72f9b8076fbe7aab1ac9fbe0a7a029eb786fb3ec73caac8f3a9d54f408dabe120a19115c153f48b3bf9)
(br 90
(pk 5 9 0x29bb0aedd44d50c508728a83918f5c7bef8a0691644dbf67311df19d32dfd1)
(pk 7 14 0x2a276fc333f4542f7036f2c76acade2a4f865f90aaecfc9f42f764586b4abdf1d9e8ae8a1f4264fbf74564588af7f67c01def767a31b7bdecff23503803df09a29df18585055e9053c4ef8d7c7e2a13ec7482af8a83b702ce97cd5bd186ff1a2651770a5bd916461b5ab191bdef88db814dcf5bc8ceedf838df7cdce95f5)))))))))
(br 104
(br 141
(pk 0 0 0x0)
(br 178
(pk 6 13 0x21ddad9799a90ceaeeb18eb4dceaee828d491268719769d766f90aac345c6de65103da19fbd2b6f37778754c30287ef2183b18695836e4526ea2b0579)
(br 176
(pk 0 0 0x0)
(br 180
(pk 6 13 0x7ee452289cef7d8cbe8b9d569384b309ceea45e29b526ea6e0a368da3c6ca54e3e288f3dd)
(br 172
(pk 6 11 0x3e139dc6cf2d4a21dbe8b875d67b227be0ef647eb05864954ba24cee843dd77e1f054375)
(pk 7 19 0x7dbc5c93631b52176ee9440f6f1963a286967cf3ac1d6f5b92e2c39179d1464eb18dad89dbf586f36c9eb3ad7d92b18cc52e89960a512fb163228a06dde7d8e1a92be0fde491b5b96bb928290e0b5b5160aa2279487a482af891d368dafbbf5da1acc240e790dacf7eb751a878d65944147e1))))))
(br 90
(br 176
(pk 4 7 0xfd26c594ad8ae37d70939)
(pk 7 15 0xce6fc6b264b35a8113c5775b8b3635db179ec870135baf2607e6da52e4a524f6b2912eb0836f5a5837458375ab74bcd242353eb79ba876e32b34254279d515ac225174555d9d595ba4dff5c26f8a2d7e4c939282c6b4571dadf5ca2121452ab8d83b53355c6e4ad9bf5f15c0a92b5d98481f1525a287721b372979c51e655143f45d2b))
(br 180
(pk 6 10 0x16865e8bbb50e15568464a2d27dd0aa2854e4760eed6e52726b9ba18dc77378ae8e5e6320543b5c833703e3123f)
(br 176
(pk 3 7 0x35096662e6e7279)
(pk 7 16 0x328f37e7a1c1e6fdbe163172d8e9b36836b66484e73dbe4af35f43960ae3b36c9887ac2c72879eea6f2a0eeab8ec5729eb82e179851ac5a1f1ad15cda86ab0f8f7d74e47e510d6c7489c6c5c7cba3f289c956e2d9b5667944d56d44345d67562cf41610da8acf6458b5d01dbd8d24eac5bcc5acf4528865ac1b16d2fad7250dbabb2ce474e5b89)))))))))))
(br 181
(br 109
(br 207
(pk 7 14 0x359aea6873cb332cc59cd67a5d2179a687bbecfbf21ce9e476cd67a466439aea59988697abcd0ee8a453bcf2aba9c3df82c3375373ccdce90a949afaab9f8b3d23e0fb19d3e9c89b8091b5803486b98ef532337d9a50443e6a75d7f94d159eed0a47844a538e39a6e7354ea7d3767a1d547ccf7989e8a6ee934020b7691ff2b)
(br 105
(pk 7 14 0x1da27ba505b03340f9d1bdafea88b1d63b71fcd050cf7ba1c5cce610f4ad69f7b31fcd1988e74fe1e75bc8e5161ed705b5a562782e488282a56a2c158d76739b0aae0a2f43ceb70b9d623c73360671)
(br 180
(pk 7 12 0xfa6bc26e7274630f6e6bb7fa87931d10647e3a1c873a89ed11d37bcb8751bca1cd4c1ea7678e0b2c6f59fcfa1cf324fa9a0f53151cfd43c926a1cb9d1bd7cbd5e60a399d396ba3909f77d4d0479ace8afba11b79174ff938a950a98e6f30b)
(pk 7 15 0x23b58a9708f95f428d70a9ba8a54d7d55d4d0ed721da272c4397a3f3566662f22ce6b39c9e6eae873ef3537dc538c89e8adc0b391aa6be8526b73a3e07de9d138c246a602c67c8ec75326b3a9e52e6e42a64fa511d765987f1cd5f428f1353aca65f51726b382beef1994aeb8c91b7e02be91bd038b88e7a75f77baff))))
(br 91
(br 145
(pk 5 11 0x7bfa9a94402037d1388c788b9b9aa9b7faada90b6d)
(br 180
(br 95
(pk 6 14 0x14588a97d29cd2f31c8ef1004a60e2f4da79be7e89f791804695dabb53c155552d202dafafba691ff5b39)
(pk 7 17 0xf018a6d31e685d798cc4b327c7e872ee843d30f53d6c8cbbeef134dade5f959c7727c0763ae62684d716700919c8887ea5bb438be8b2ef34721cdca6de879ab6720b2f1a379bc559e7478b9a3ac8cd5b13cdb49f4028a463bb78040580c5232e3e805172919e2de5e0d2f7d2297e3779237b6add2528066ff))
(br 174
(br 190
(pk 6 13 0x3b944518a769a860dd288a27628099499f5db913c8c1ec2c0591b6bb46604f38a256d3baf7d)
(br 185
(pk 7 14 0x24c4c5c4d2e7aa45e469a067714d6cbb1de49070e9c84f388ca4df81d4d5953f78f246f11eaa79bf3a53116d773380cbede31bb3a91b13ae20dad89c22fb8182c6fd9e3576c91df7011f75308cdca0ee34d09a993518e93eb0eeea497fd)
(pk 6 12 0x179d638b8bd3548583e3afa5e9fefc2f761446dddf548049e46234d0bb1c0d48a8cc53cbd48ab6a6b7e7aa933a6e517bbad94c526818d)))
(br 96
(pk 5 14 0x6433396056c4f4579baed0ab82de6a7344e369272543e5e17ba728af37d75)
(br 90
(pk 5 11 0xe45179ba8134579845ba974bc8c3a736b04c75bc1654dd259a2fed)
(pk 7 19 0xed199bf499a4d5e2a0bcb8abcd1ddfa97502a8b8c3c645385ecfea875c46c357f59a8ab60cd666d656b13fcc6d6b13cbe9e06dd77dc04a79f7f308e0289c5753593e016e5c3644e733f175c2ade69b4eb48cfeaa7a68df923e675370de6d28af722636d2088ba2b714454ddd5f40dd1c8107eb8dd3144db8de1e201a51f9ce6d2138d2cd5b3923031f))))))
(br 101
(br 174
(pk 6 15 0x3bfd96bb175b35c69252979f71dda6a02353d634612cdd271fd357b806fa22cd3680f789f1fbc5246fdd5ba46a3503b1ecab2357be706d258a927)
(br 180
(pk 6 15 0x378a72dbc54165fb27a438f4aed0e8badd2c72689ec73f1d15193ba7c5db1df66c94bdee0c97cb639e8f483de2f920b211eb7818e87cd5ba45585e64f12672723)
(br 186
(pk 7 14 0x35c6b63d3adc7d13d2961e5e5db583c654979dcdfee3a52d8eb7213eec08ed34f7a50314b08a9a979b879ec9436077503c1607979c0a9e117854edcfa2713cbdae94f71ebac9)
(br 96
(pk 4 8 0x5e748c9227a42e46c5f48367)
(br 198
(pk 6 14 0x3b1f692fa50ecdc06a73429a5373b04cbca5372f036d79897ad765ca52f377b91864bc5c55c61ad6a66a5f2de6466f2505d4c2f32375)
(pk 7 16 0x1ee27a5e6ce27db9f71b9550bcd9cce4e1ff223d6c46fabb3777964d0b6244f4b3d2a3875dda86a3f03cb67c70d627798f5b04aabebb91cb379292c2e63f22f31391a392df58f9c0ba398a4a587a9b3c22395efc9646face5ef55216ea3a3692978073e80c489e93bf03906f37d2f13a9d74a1d799797527afa077563ef))))))
(br 95
(br 103
(pk 7 19 0x1425455ba52c22fa62d6e8ad28deead813d22e34722753aca383f355385da33755f1f7456e0a1d43bc08c82bd72be896c712ae2a66acbeef2986e2608909da527deef139fe15944a3662727708c4ddb4fad6bb35fe0a3e29ef0d173ea95b74de1ee756ffe7696d2b)
(br 157
(pk 7 12 0x14da22a1fe1274ec4dde47035bc47f89282c24675a93509b7588eca9a65ff7605f2b7ce38e6c6e05d45db34d647fe956c7d75ffb682affa81d3b43129bc34ebdc74491e5329354584d2affd2b)
(br 187
(br 180
(pk 7 12 0x164718d8a8ea189404db065e75ee0dc6dd6c19789231547e4e2223984cf48c9c0d0f8a81276e9b195f0fd4abe7f3a571994f5bcbc1e90cafb7fd3e9b87e92a957d6cde9192fbb)
(br 186
(pk 4 9 0xbe0ed26f9b9e9d7f8ddadd2f)
(br 89
(pk 4 9 0x7729a8750e54b1b0991afa9)
(br 162
(pk 6 9 0x36fa197d1bf3b2fa5ae94367afa0cdfdac669412a52adcaafe44c3c5234bea394ef4b75)
(pk 7 15 0x84ee31988bdb33cbddc898db1bc4362f97f854d4bc3dca2e898f7232cb1ff4b5331a0aa39a8f4a5c63d93fcbde47f1cddfaffa844a51fe5e4736076335e94b0fd14bd54275beef0dbd4556b35859e7646be6e1daec8c236facd47ffc751faf94abe76466a968efa33)))))
(br 87
(pk 6 11 0x6b8e28b86adf148cd70d45e291a44d80248826e42f3a2b0bb64ca57fdf62fa8ca099ac5232705)
(br 207
(pk 7 12 0x5535929441edda88d9d6e4b526b747b9b14eca26363bac2617516f9f15681c473bb21ef091d9f25769f4e892b1d5b296b040d55b360db5923719ac0d287af5399c4d5181655966754d61371fdf)
(br 119
(pk 0 0 0x0)
(br 143
(pk 3 4 0x1fcd6ca7335)
(br 182
(pk 5 9 0x2964d79d092f9ad13a4e10d85cdba944ef535b3884cd)
(pk 7 14 0x4d3615fab2f5bcd6ce2b6429a6b98934663dc0e565334d5c5784e7dd8145215288914a284ea7e2737453bc45744476a94458c33b7fc489157cbd71604548a36a4276c6e53aec0a8b11d2d79fd2d7c05a80d7a297aa38667e6a02619db4dff952c5f1c527e2e00f945f1c536ffbd02a56f489974735bb)))))))))
(br 105
(br 207
(br 203
(pk 5 13 0x6e3f3aa2928ad9e5916b159dab1292dbc7bffcebe360fc56aae71b3d5b3a9c4be1)
(br 174
(pk 7 16 0x1e80aec3a9a4dfab3932f1d2f0126ad9bdb6274a1d5454bd7147594ad66b5340fda317eaeaa199bcd7397be94b3577b2036ce6d77eebd5c36947eb99abb5adb2146cdac7e1f35bb47)
(br 145
(pk 4 6 0x1ab59e26fc91048abd53c56e25)
(br 180
(pk 6 11 0x244c70dcefb25528a5d900925cf43835da8767a383e3e687e8ae8f577e6b988f0ec51a0db32a8f9bc22748bdf9060705e37689)
(pk 7 13 0xf5673f121deb64d3adc75afc3ed644eabb46fdda6c3c31eb24886e72f35e1a5112bd47beb3ad80fa5d50f9b4a6f25338abad9761020f667b25512898372e7333fb0bb5d47504b334b52aae77d35c651b7525e77d0db13774c66e756c830832e67880fa8daf6d)))))
(br 137
(pk 4 6 0x14a0b1a57e1f88e140acf0b099d)
(br 57
(pk 6 12 0x5673373fa5e3176f15fb55a3c4836f1b634b3cbad894de2b4f49e28e81644df7288e8089ce624bdc244f946bef35f9ad6b35a4a6e2b2a4775af1f5)
(br 187
(pk 6 14 0x1eb79597c666fc3d6f099bf0b421e740094728fe2b1952b58d3c8371d2e104f4a96e86ad8456102a128c1a95ea4384f7e72f)
(br 67
(br 203
(pk 3 7 0x682d8e966b617d)
(br 103
(pk 5 11 0x127afd64434f2c74b35a5d8d72b3c9613acd684c8a6b7f8a54b35a52a254b35a1385d)
(pk 7 14 0x36424c4cafef70357cb1c4a1d7b989e212212867c97810eb71b359b9d3c9e273894752c902de1f87e53993c52262e74f21a27056c4cf71589c2f8f943dac924f71719f44ad7bc09c5381daca80e8e489bc1624ac9bbdde3ea6331c9096b81ebcf44d7a3591c7bf9ec4b14d70158673415ee899fcc1bd1cc3fd48aeaffd)))
(pk 5 13 0xeb1c3aab4a2782c1ae547c709d6491cf0878a4a39129bf14e96df34d7))))))
(br 89
(br 159
(pk 5 12 0x17848a5476797b5bf9ec93b941ba50562370f3c4c46f0fca632671)
(pk 7 20 0xca143cec21ccb6d5b3714a772a5ff5f0372879d2b0daf9d1277e106e4c544c44e957ce65bb82a34bce4089c979b878d153ee4f958dd9c57bf08e357cf554a50595fe749617dfc6e50f3cc2516e97b510aa9a8dddf2e3837cabe1c0451351adf439ba32fb7863bb98e02463ce5bcbe58d896d7f8cf2dd62f3))
(br 151
(pk 4 5 0x65388e9e80bfac748cd)
(br 85
(br 103
(pk 7 16 0x329a9d03dba49d8e9aa5b1c3519f631cc74aced22a57d1906f4a32fb841baa739a53b0d74a2afae4652ede60ccafa6a92eb5bc342c30667f995f434d46afbfd1c320f6e3e0f18ff87c3ceebf59102cc95b68ee0b197d0a3c86ab2deb6770c85df)
(br 159
(pk 5 12 0x1e85f24182f1ab291015de2c9d1f3952c6f13639c5f5bf)
(br 99
(pk 7 16 0x67cc18bd7c6d38dc4043d393b46fa18e6a7607a9f2b59a85c54e4fc205dc1fdf4b373dfbfcfa515f379c9fa38c6faca2ffcbc013defd98beaa7537fe5e3e32da0b21a1e120a0edee017569c867ee24794396dfa562e26f9413acd5d)
(pk 6 12 0xf2dea50caf73c7f82512ba4989b68dd18f10f7f8ae494af23aebb9f1958ffe49d83de9944dcf16500e3be1ba59dff14922b2566a070cc2c2fd))))
(br 119
(pk 4 5 0x673a5e323a0b196d)
(br 159
(pk 3 5 0x373b958e52eb)
(br 207
(pk 7 13 0x145bb918eb513d0e375e353a5e77b6245c892849b0f0a26d236fd9ffa99df1fcca848d7c9b1094376c3a87db8b266b99d594e20acbea9d3d0ded9dd9ffe503b561235f7f2fd9d687a5)
(br 103
(pk 6 13 0x17a5720abe0b488961f3122a1fe74db51fe996ce4da91533278055ffe2b05a446b593fcb31d1365394b470fbb438536f937f09b4531abb08aeb2873613)
(pk 7 17 0x7bdf0bdad8eda2797012c93c48526a532833e4cf87ea584be17fce9129aaf01489150e27d645c5257af8868b13d38b1c7e200d16ff1be96872facef0acc27dc4f3672ead5330c7565aad57e4e2c74397b69b05075fe0b159d44aead48a99ab26a6553317c743dc4048dbf)))))))))))))
(br 187
(br 151
(pk 5 10 0xc45456d604cb6533d14adaceca51b1b95a5fe4f502b3b2f552ddacf860b49)
(br 185
(br 101
(pk 7 13 0xfe3afcd02863b4d149708bd4c8a6ffd47ba5ef1f7f9c9bf438ddc75bcbc747778af8e2302926ebb7af7168654ca578ea58b46e15d9243a22245a56425effaf18b81843fb4dac5aa46c7784ec3d63fe74c61afb8e8eb3cfbb1ff1f7866496d66f14c6747a1efa2fac13770e7)
(br 99
(br 106
(pk 6 14 0x5f5421d9ce6913f1054e7b97e7811678a753a2e94bc82dbc2f961bde0b392b1c951572be8e7d57299295e3eae26403a25f68b3beef2f9dff)
(pk 7 19 0x10d091c6e6ceb2b5b7ae749392f194e8408ff107539aa7058560395dfd54b58eacc8e0d2b688ae5f0e06bfb3da9743d255610e6cf12540bd5486e513dac2664195b15d0e552065c1a2b9c9785511fe4f9ff58a97071713268939799c4f5c43fb597678af2b457faef5f0ac2b493ba1ea9b))
(br 103
(br 174
(pk 7 14 0xb25251536bf373be303b786402352c9ea7133122c5514e1335727b00822653b1ebf678eeb2e1916b79e44f865ea59e40e116f2c83ba632345648ca2e76fa36222d55f459a4e417741a22fb96175)
(br 180
(pk 6 13 0x3cf4ea28c7aa1a7589ad4cdcc7ae2a98b5e3a59d1d4706a28f6f43b31d0f039cb78161f8c494d2473679895)
(pk 7 19 0x155ec1567b5845f70fb8ba199fcba0cbbf9692fc9c87dbd9dc7b19c8ca87bd8058e365d2588013916cb638d84cf430ebea1c3d4cb63a18dc2ed37533b33d085834dde813d2d6c696730bb417bc177e5d1d3d3987c9ea985afc1d1b84e589beb344732a310e44a183d8c2ea33079e87974eabb768d3947)))
(br 95
(br 178
(pk 0 0 0x0)
(br 157
(pk 4 9 0x1abec677f944328af24ea757ffa1fd)
(br 106
(pk 6 11 0x7d4b52e994aa969366769d27f5ff0837d4b3f91eb74444b85a25e0dfed7e0476577ad7c6603bd57d08dbeef1d3fc91e9d3b98d50e847f86f7a5892b)
(br 102
(pk 7 17 0x3a47cabdf411e5750c34728f920ddefd886895a5ba24194b3e5afd7c661097ba2cafb17502e27768ad40af194395f54af9f91d9bb33d08ae99171cabf0b02ed2f1a43159d7f1dcbcb9186eb)
(pk 7 14 0x1afff990d8448eb709f7a4aa11f290665859ee8f7583bb29b856ff973f8ca65156cf4b83806a26cccf56cbc459b039d811ca7e459428a1a5c0e5601d8eb344c34baf10ff35c65feb67a5c7ca5c9)))))
(br 207
(pk 5 12 0x10e84b86ddd6d4833dbba49be344ceff43f5392f)
(br 119
(pk 5 11 0x147f9ff1c3d2c2bb13a7902b3bfdda328bea871b787f48993ee0b438c4d7850e9)
(br 105
(pk 6 14 0x3dbf8ae0afc9efae9143a4c0308df542c8e647605dfc8d1fca1cfba1dec4e0f3d42d7e1b9274ac1655f5)
(pk 7 15 0x3e7450bfa317f2bb84e3c0ca1d19ae770bdfc6c8cd7d1f52fbc05b1c8e008cff06959788cf4ae5dbc1c0651bd4ee6cf4bcbbc8870087f6782d78048c41a4add7ddfd56f47182b804d12ab649f151780bbe51abe3b185f5ff3f8f61394389f08cd7b30f15f7d5470440d1648f289ef41f558c5f0e2a4247acae48876393cb))))))))
(br 180
(br 99
(pk 7 14 0xd374b3d21f1a921befa5fd103cf7168a679405dd4fa8dca5f90723a15f32151f8ece869c89157e557f1b521a2d1f8c7af08ff250ceb5fb3cfe2641feb9c0d7690eb7dde3f1724096c1b95f61c663238c86af8fc1c3f0d5f2a061fb79dda2fa3ea99b44ca11bc61e8799688381a06774f)
(br 101
(pk 7 18 0x1eef148ec4e6c4f7d928b47ed607f116f52f3a326c5d9b20c47dba2340d373641be98978f8a87864ddf43e72418783836eea48c5c54bc06525e3f247776b7804faf71886a920cfbbc166ffe2f07127f3bb796e306ff4c7bbeba4aed13c2d078c81e583e48b9f40f58e80d2c6c7aeb13d99f3b906fb8c4e7)
(br 96
(pk 7 17 0x765fac5e4720d9d8c4606e8530a9e33a4713db2367e7a1f9c845854d7647ac4ffe5e62748e2352032e340b18c6c044e47fd0c3e5e63da6720cb6f51b52073b8c487e09c67a2e63622795)
(br 103
(br 188
(pk 6 13 0x37d23ad768d63be9bc901eddaf46be9b818d836590d883c854ca838dc6284e65e3)
(pk 7 14 0xe4541e720e319f89ed6c70cadeffe6b0fcca2ec7fe12f62743a98391c7feb89e548a3c87377f74fec71fb1bd4e658d0744f1b0e9686fe6cb78ba1c83550fd6421f250ddb2def5558d0d0fdb6617b86011b2e2a8789e4c02fb2c972497fccab627032986e3b1))
(br 95
(pk 7 14 0x2ac607c4469b8ea187d8defd704509ae1f176308f2b445d8d4dd1522a9bd1cfc27f251d697ba3b876a7eab6a50e307c9c1391c25e746eb0fec7eb4df28ae150890b5fae69619ef03bea49fc35bc0e3eff52c2a869c62423110f9bca40e92ec84e33f849897b18d4317ed)
(br 207
(pk 6 16 0x37a68706a135d0e6ddc1ede570086df5eb26069e2b67f2a4b19b8c4dc3d229307c5aff7c6cd70e81e1dfd1bebd69)
(br 137
(pk 2 3 0x1ea27a1)
(br 119
(pk 6 12 0x1252c37310f488e879881cdcab99a4c77c3f8a83d37b091635c2c54ea189edcfa9243c8303b7833eabe37a5bf189)
(pk 7 17 0x17e8846777a8d498ae6d7d2c3e1a284bc04d71de4cbafa5b13f9781e6eed1faf6349c6c6b97ef1186ddda2573121dae582b96454bc91cfa58f05deb760b9f9ef68d24950f8eebe97bc1c124266ddf190bf20b18869bbf9710cd784643e6f7cebd69)))))))))
(br 190
(br 120
(pk 7 15 0x1bc0eb6a6c7351d1b2fb78dc945ec6c079d24265e5f05d9bf8fc03b7a9ce36be256e11d2f6745cfddf53d8e8ea9e1c3e0b6272fedf9c7f9e0d6192be073a3a093bacdbe1534575cdf39ceb)
(br 103
(pk 6 12 0x75bc3554524a8e1f678f7760d8e870811c174c2350c0f6ed877d9976044b9ef694d3e6a27c9e2d09fe18eab0dfcb87b1)
(br 105
(pk 7 14 0x1e072884bf8936baf678b79b4985ea7dc2bf846f36bc5f1b85da2bf90b8ae5e0e7fd110cbd9e75ee2a2fa1ca2e0e131266d18186cbcab9226b88d766a27ff034bf7eb122f5232ccd4911f8bc451c5e3e0593c513fe1f8a365e2baafda09ffdbcdf81c1ebec73cec37c9fe198ad20ce8ed0fd)
(br 110
(pk 7 16 0x10c8dad150e725e15c3d8c8af914fcbb4d40578edde92bed7667691a48c8ff106071b496eee68979cafb5c4623124f2fe1c4dbbc982bf516ba6bd87b9a91a0d4c378eef4f0edaafe7bb3d7a99d746b8fa9086fea871dafa13d776fc59c242eb3dfca7acfb82285cfaf033b514bb1dd76f7fe15469f)
(pk 5 14 0x29efa6fffbd150398b5aa9787a18ff945ab6511f87df)))))
(br 200
(br 120
(pk 7 19 0xc6ce8bae2678be3c5d0ea5d70f6b6df0978d957199c3d9ec66b5ec3dd68ca9fd70f6a4bdd2a8fb1359d0f893d619b12f1b06c7c8e6fcfc7513439897991a62c3f0d62c6d763aed5f54e7638459175c645bd8b84654f5d98bc86471f2c6f57aa1a29625ece428ad95319c67d1ee8648f66430c54f1ba67eb392f21df1989)
(pk 6 12 0x877687d14758e86fa5e645e86160aba8763a297a1f7e0fa1aa8a8866454e6a45b5f8cc05c1d6612d49f0f8dc31f9bdf))
(br 120
(br 166
(pk 6 10 0x358f967497f19e27af43a1297f5b2f2152873643a1153aa9c7f42871b5e626bb3ef93)
(br 172
(pk 5 10 0x12478bb18d8d4ee0bfe123f0f89f4384f62ce3a8a0b123f93)
(br 182
(pk 7 14 0x3ffc6445fe87192f01926248c93019a9cbfafadb1c63922a1e4d0c7335ce423529bbff24f7908ca409b8fc916d8f4cbca63cb1b658b933b08884fff432fad87848cc3e5e9024222297dbea7ef07)
(pk 7 18 0x5d848074937f8ce9223603236714fde6e4f9dfac70bdd9a94dbc375fa6de1636effcfe0f6e72424fc989f116fc5909f437f908ce7078f93b8396e18334a1cc779a9d1f))))
(br 145
(br 186
(pk 5 10 0xfcd5fcfe6c21b6fa467dde42f116ffc65289a10f63b3)
(br 192
(pk 5 9 0x24647ecf1a8d8d46b77d77e4b31dc999164fff2cceb849ac23f67bf95)
(br 198
(pk 7 17 0x1094c7e068b81bd50bee51928e21ad6b8be8a416a26b08c918cafb4c64494d3f8c2e73ec70ec68be500331b2293a6fc89ddc173cad74d3e0ffc86fe3fcf21191e18e626df508cff3f87d9ef3e9b89ffede2d218f3fd995)
(br 207
(pk 6 11 0x1ac3424dd4d14a24f8fcf5735296beb8226aa6ec6ad6538ecc655db5fe5d74f9ac352316fabd216351b6fca63f1721366fd4c998feff)
(pk 7 14 0x48a81c6c870de9531b76a37d678c8fc2c6b1448dacbb18fcc6df8cd994dd70f66fca048c35f58cdf87bfca7c0323191eaa46e3351fdd82da57b357d37e0d7d3ea28f631b287184dfbb85ff215319678fc3badb591977d32be8dfbbe31fff22944647e19151fff35b1767bfbf)))))
(br 198
(pk 6 17 0x171f832a6a7f3f8d76863571fa1b1c1c5e34cea42c532f01807f20ba4584651c62f43071dd4d765f5fff09ecc8b6a90ce8f92a870ea199151f)
(br 186
(pk 5 13 0x1f58e9e46aa3eb5fe5b23247fcbc3cea185739002c689beff8a872f0f430715)
(br 161
(pk 1 1 0x15)
(br 178
(pk 3 5 0x3a3a5b01a7bd149)
(br 164
(pk 6 10 0x77ca3b80a923248185c6ff2a9f50387b970baa9647e1b75c3b5ba65e9fc71810593dad765d8b976761ec578a2f95ec62f173bfa8d)
(br 204
(pk 5 11 0x125afc2aad49c6ca64bd142f4f8ec7e93b26217bb918fcbff)
(br 201
(pk 5 10 0x5ed113cc6328c76ce45a432a7ea6b451dc9ff)
(pk 7 20 0x3b8c85309e0113aafe4bc7b4f9ab8b42353c799f00d95145eee1747cf89f8627cdfaab197a18382ecbd71b52c65f27f8a78bbe7ff3fc17d644b4af230f3fd37d3b1ace5765e2f76d22c7e45713e774cbe49acc64f83c5fe340576500d99ee465c7e5337e8a3f2c854e7a88c5db23f14e0e088fd25768a34462eb3aa5fff1c0d089d24a2b65778cc7073dff8b)))))))))))))))
(br 201
(br 101
(pk 7 15 0x149cb77aa68a62e93fe1e8aed29a4ca88a858e4a92ffb4a35b1df617a9bbb8a584dce7381fc3ad4a5e6e1f17b515928a636faa556259b466b31097f7d52e784e5d40d848c65f43e2a3ea984df190a949e1f69a18bb1e1ce2ed4ff3f2b)
(br 171
(br 103
(br 174
(pk 6 13 0x31aad1355c6fcbd87b14d4ed4de458d0fc9d8f281aeb4d6d2277d55ef1254a2af58d7de2067d4a279eb7e5d8577)
(pk 7 14 0x3783ba478f7330d81c2eefeb52973a8294cee6fc6a761dc793be8dcb63b18ea7573bbcb11a9dcf1316f096b11c545f0f1985f1555c047b4a128e2ae3b2bb32c88cf5e903cee2c8fe58da9173aef70fc6d154d7cd4a5ca3a8fcaceef615a94c424152c6c1e7aca6a1306f3d82bb938d))
(br 185
(pk 5 8 0x2b0d7abe015d59e6ffb58cf655d9b457dc615c249a2ba1ff453dab)
(br 190
(pk 7 15 0x1c1a80ff2cef849b0ef715f44a46df87715c14da9b5c21a9eb1fa1ddb6615d7811b8aed24f57ffc98de1e7a8e91e9381f9b498aeeebe24698a52a6960bf4511f9a8a2c7c8f1503ecfea4b11e891aaedbd9ea627848a9effab)
(br 200
(pk 5 8 0x530a97958d6760123be0a2f529a2a8a24473f)
(br 196
(pk 6 14 0x350a5c54f7b4f708e1a7e4632be0d315fed2b03ef8af163d1f86456abfe4f0d918ec558f7f232b13eb2f09318ad0f03cb)
(pk 7 18 0x3d4e5b115c5aefc8e168d2cfb50cbcfa1aa94d7d190b8b169441d9dc5b7c654df44ff0c9f86c4ea439bf8da9d570d73c8d8b04d99d8cf322d8b49ff11c258b236fc3ddefeb33c64fb4de831ab467718d212fe542ad88491cbcf478a7e8ecfe79120162f18fca5fd8b49af8fc37ac8c646949180526be870cc3171f952b))))))
(br 185
(pk 7 19 0x1327c54ea87290fa1d0cde68bf954853cb36ac9bac2a3b0d23b5b3d6c9e33d3e4d23b30f8379207a6378ec58683557bcab6f44de4558df2bea9cd6064de97d4df477539e2362c667d4d52d155b7e05651a5236578cb6069733e817d6337f94eea73ff011cad65bc7fc3e02d3558da97bda8a5b7aaf39)
(pk 6 17 0x114bb35113ed037284cd693ec5d34517b5f3509b78aa7159b26a0f17e8a94d18dd48d5aa6fa149e01cc4df852bff0fdfc57865e17f3))))
(br 203
(br 141
(pk 6 10 0x6fc4f4a473f9fd3e476b4c8fa7b4a3ed2b5a2ad15d6c468733a1c8cac6755c022b974b21cc5fdde4e12f)
(br 185
(br 153
(pk 0 0 0x0)
(br 174
(br 211
(pk 0 0 0x0)
(br 106
(pk 6 15 0xd8edad4b1632d1550ed4eacfa6b45a329c56d9cee463b0ee992632a7b3663ba1289d234d531d6bf553b125b1f)
(br 94
(pk 5 8 0xf5bd556caa1359e9d468ebaae776b5b1f)
(br 90
(pk 5 8 0x19cf58b19099a991b3e885723923a8ca4c21f)
(pk 7 14 0x2944c222a051523327e4222a74150a3da193113b3153b4c530ad8ae3e25ae2d1537413312b6cf3a951563292592695016b292f54c32ea5948ca3b326a59e8fef1d4ab196774d16549191dda232593458e425937013a2e6511914e4c4cc644dc6765ee3719463b8642a95368c4ecc26637cdb33aadb3ca97)))))
(br 180
(pk 7 16 0x23756d763ac62a75735720c336b5d84c191e741e765b1db9e846aa713362d3453c3e97982a5865e69687495f6bef0cbccdde8ea58b436be22626f8cc74b2a9ec22a25f98328dc8a714b62473774bd98ea6f5c398f58b84dc9af305492abe345baa8674fb909d96c831d899d9954ea3877cd0cd0c9d2b89)
(br 186
(pk 5 11 0x42862abe55679d4b215f6b891d798d0ea1f9b1da2ab5236c4dcaa86d96798eb)
(br 192
(pk 5 13 0xee143032e944ea36bf0bcc681e2b9d3d799456cc8bf0e790c1c4826690eb)
(br 198
(pk 7 19 0x5b62752606ea52dd46517d398aef35b32029cbbab61a29cd5f055b6254864d374319313ee550f5ca67b766385c60c241508f9de0d05376ae55a143115f2129765d98e8bf55267a76175215f3ae0aa5561962bfbd8e6e2d999675c58156fb22d289eeb)
(pk 7 17 0x1abb66587355a4dd3d16ea9d42a08cb9d52f7b1d9baee8b70a68a89fc89685d0f431e6e8cf4b52ea1d9855d7755b62217449eb5888ce3ee3aa4bbcba58c75a9ba34ceab3badb70553dad899a10654de6266e9bb1d2d0e4abb1f9750b16ea31d6cfefc423a91a26130ea9e82f9e6ee8ca46ed33b)))))))
(br 171
(br 190
(pk 6 14 0x35b39562ba905355f931b5b2add0ee6d7c1e6a96ce8675897c3d36ce963e3d2b1a4b3da66c91aad4f5d9800c9ad9b5251fe015e9b14e5df3a242eb8af)
(br 200
(pk 7 15 0xdf66559e2e494367959af3aad1d7cc42cdacb158339dd2fc5954d4b36b4b0515cbe4d7c7c5f1f1831a8b54e5a181a8dc72d23d62b76145828aeb667787d347d15d6cca6aaca655df0ed6d574eb1562c3e3ca2c02e89)
(br 196
(pk 7 16 0xd5c3d7c6aec40e3f2f632b62c5fc71f0935b5f8d7e326af7158543e6b563f752b78c2ff358c70aabfc0abed687b3064ad4f9f2e5f6b50942b1e8ffb07665e675f354d53c724cd41315ff191a1744cdfa9551694c3d4f0b4af181c15af8f0145ceed468271e25ff3cb)
(br 186
(pk 5 11 0xd60a2b9e98b2b18bfd5c98d7be17e94b350975c686d8bfbee7)
(br 188
(pk 6 13 0x1935f783991ca9458b1af4a56d9718965543d62a1aa6b6ab1e79be1647e804e6775b1d959d)
(pk 7 11 0x6cff665e01cf46ba95677ff2a157ca6895130f1aada9192a15350ad9df2f3fb5a272c688c2a326c7f43d9d5948ef3af837257c495feb6cdacbdfc6959f46bdf24091dd72309c1e34d7bfacbc23d6193ea9ce353108d58519c8c5b66b675ceefe2cc66b9798c573c0a19fe635655be5633))))))
(pk 6 11 0xa77b7acb05ac5cb1b95a3166cf1f8537861584a984fd3ce1abb7174b356a9462391a4c24577dff85ed1d4c6bf9fec5db2aaf))))
(br 185
(br 153
(pk 6 12 0x12ceacf0d21f587deb24032a9d9a965c49494063e3e413bb0726cdea6b20dd3d548fde11daf7a593e33dbdea6f247839764b28b17662a8add6b3ba7c14fdf90ed611768fe3)
(br 95
(br 178
(pk 5 12 0x3ed1437f5c669dc0a64866f92444cf28e6bb0890d76d6d6d3675f39)
(br 94
(pk 6 11 0x5647372137397a650ae65491b459c0af942d31f7d66ff049b8c77d84dce5e867f8f84e4d436e4dfeebeb)
(br 182
(pk 6 10 0x5529cd431d9c9b26cbd43b375c6e743e306b362074b4c9450e1534dfe1b4d0d7f24b3bd27)
(br 174
(pk 7 19 0x6f2458cdec6488c1a6889b7d5c54d7c2c99fbdb20d96433e1a1b76124e6a1e5134672fa8f4eebedeca3724854f380d06c2939536265c0b21176c90d0fbd17c735fb02328c6bf08b2cdd1)
(br 186
(pk 5 9 0x11337490cbd4d7315f1b1350d2377966424624dc0a9abe8bf42dbb189c88e3)
(pk 7 16 0x4519338ec8d3694b742295ba0a721dfcfa59ce35f3e9eb1d0f331d3d1976a19cb704f6b8b1cd87a966c4c26e864274ace5357dae6f0334b5b84f96315a68b204b1c51da6a1a1378ada48a9acfa229a29ce367fa1b27758832ca23ddc2721bd6e984dc3256c0a5ba34866f1208d14bbaed626e05c15db9576bf08d3975))))))
(br 99
(br 94
(pk 5 9 0xdc5b0a8709aa2a5b525f848dad81fe9af3)
(br 174
(pk 6 15 0xd99344c64330e5236899668598ad53ab726c0af8cbeb448f78cefa85372b79f5dc8da38c289d8534fba4c4ec0eb)
(br 178
(pk 5 9 0x233ee6e67ad9d86791f71a2ae68c5dde21cd67ad9f72b39)
(br 182
(pk 6 12 0x85e655c94d077e6675f68a4b10d4392ecc750f34b9350e43918688956fbe324a58698afef)
(br 190
(pk 5 10 0x7df352ea8b3ee7255af8759c372beef5d87c2ed)
(pk 7 16 0x620a671967973d50d7c8636c4252779b90bcc6d365862b6df666e2ad9e4c79583ecb130a68b7184e0f3bb7fd2304be98d2066adeab8a33bbcc84d1cf28b16a58970c91bcc686e69b8d13765f3524637ab167e79e3256e8154bad3ce4aacdc2b79f2ad54fae98ef2589bea7ddbfe9a27222bb5b1347add38c7c2e1bb47cd4ba729a9f))))))
(br 101
(br 196
(pk 5 10 0xdcade87be3a5a97d848536190a69e891539)
(pk 7 16 0xfad66e0b88867f2f38a2aa4d67b855db4a49ba5cd26a9768cc326b5a38768acda46edea5ad3659db247c169eedc19b10eeb524e377988f24536ffb2c494c5725ba3b768d2b0ae16b79e98cea59dd349925a2d62bd3fce48a45551122bfeb0c7252d23f4964b6c9889f5e7846b8a867d84f3c7397f77))
(br 171
(br 90
(pk 7 18 0x13d8ee686a9d2232eb787860c76244e52c0155c76e8a21b52e87a2ba845de14f48cb1c7c2d1b45d79c15d1a6b5c3d5ec91395b5db5879715d2c873a24c415dcbb653a9d33d20c187de9948c7d98771ec49c1f13addf1494c9baafa49957f1ff)
(br 174
(pk 6 14 0x24d8b1932ba113c8ca374a59666bc9de1de4c64b816a1d99d3ad17a5f64c2e673866f8c5bacf5fd61d5ea5af8f83e0e49b28caf94af9d6e7b3066256cd6c5adbebbe3)
(br 104
(pk 7 18 0x8a32b89382a4a59dc56877277d55e70eaec3e18452c6563e777492ec67d15d4aaceb1bad12175286eb8a56e5b9faa0e7917c6d71166cc3df4cf0f4b12b632d58d7191ba5f52dd09d2d7f59df781ec79c6dbc6f3b56374a48f90c15257cf2074b259b3ea2afadb59dc8a777d743f7804ef6bb7d967963e775)
(pk 7 17 0x138c957a57c5fc71b4b92c60ae8cee9a354e72920a77bcde1f3aefc91966753d051de8e753ce795636759299cd71f39ad9bcee91d1b9635cea3724977c526bef5f22beaf88aaf189))))
(br 141
(pk 4 9 0xcf61519430fbfe04eef54b)
(br 174
(br 182
(pk 4 9 0x7427b2861f9a935f19)
(br 211
(pk 4 10 0x1eea6ad7d4fe9ae272367)
(br 91
(pk 4 7 0x8e125480c4595c112389222ca034df9)
(pk 7 15 0x3650c37398a903e51e4faa4f2fb8d9f4ec795222f41ddc4fab67d7df39f43f8fbc14f3d025f3bcaee17cbf2acb7b3a9fab6539434faef8c2acab93a5f54de83de4d4eadf7786e7bbd0bd3070d86f7222d55e4d4ead71c60a75544c3ea434f21b3c718ae0d35d4df778572f242e6aa5579167962cec3ef45595d4cbe3cd23))))
(br 186
(pk 7 19 0x915caca5d3c809f7e30dcf9ee756e0515e73d78a5a48f3cc143b9c9ba241865252c15ae27786ee945da9a0289372a192beb9150ef30aa1daca2f39aed1a028f114adda2b341c2b093cd14decc349a8a929b90f2c966ae7dcdcadacde9635dc61b038789a32cf7d1d8f03b5d5b18558e4b1)
(br 192
(pk 6 11 0x320b48f4d16795af8c87ef3b6484d3a3caca23ded2a83b3c4892d9aede64b28ba75768d6b)
(br 180
(pk 7 18 0xaa1abd9aec55e6a6c5d7374b768463d9e5b67956b8625ef633788836a676d73743743574b9a0a86de0ee769ad145743c462c8389a8a772e96bfbc1e7775a07437993b1938950563252691455ba7c4d3a398447873434b0549de070dcc5d05c624964b27dd768d)
(br 207
(pk 5 13 0xaa33d994fdd897379229c52e974f5da9a0752e4ff9acd7cea5d575dda19eb)
(pk 7 16 0x1e68a96867ddf454193716a1d0dd715929d74feb0f296a424a5ae4f9f7cf7e5ac1353c958859c94f2d952930974acd0576888226267a28cd9b58645693719e320ab65cf30517ded70c5997525984a4d4f7a1cdefc37cd0286b71bc9ede68734decc3ee9c5d598450c158950659b4cbad9ef683ccf21a59ef2ea4acdd633))))))))))))
(br 190
(pk 7 16 0x1552d92a9ab1d0e4a0a2b17d0e3b558d83c83cfac2e3b8afbcd4a8d67478d8aedeabc58284c796520cd93dd0e6d79254b31d2c7d0d5462ce567a378f3d3562c6aa63b97aecc0dd6d9679fbb40144d6644cbb79eff)
(br 200
(pk 7 16 0x2cc310d192f231eebeb1fbb43aeb97cb15e2cbe2b2f05b2c5e3c2b3f0b476eeb550f6ed19828a80ac58a8aeccc4bd548a0a32d65e3cd66aeaf8f9665efa2cd786834a8fcac1a0d53366bcecce59d5f47)
(br 184
(pk 6 14 0xbb7d6f49170d71dbc3cf764fe1e29b50f1d8cc1f762963e73f80918eecef8c4bc3ac4d71d91a1ca61e34de1ed9475d97eb0785962b)
(br 176
(pk 7 14 0x7a2b0ec7e002ab6bfc76fa141df2ffbe5e2f022c7ffc765d1c365e3f08a9837ae32c6be653531cd5b25c225e16ecb30d4ca6bae15acff7cbc67ecb5a1c7e899715a4587e7ac61f8d5f2cc1162a143e33)
(br 182
(pk 7 15 0x1d71dcecf83c662718ddff9fc07d70985aaa873b2311873670d7f1987cfe77660477baed9032a62ec47b1978ccbe2f765dff2397cc548ee031f8ec8ebb2f3985a4743bc918d2b3f9abeb646448c438b5dc5cffbc43a99ccbc785c3c8f6466630c434e653c5a9cec3e5e3cf2a6ff7667067cd4732f1a8f2cd7e3b4811bffa39187dd)
(pk 6 12 0xd732be85eb8fe2ba18782b8d8d0fbb6c9f95978b32f05029fec97c14d48c0a57eb8191b6f2b9dcf428b54afff1f)))))))))))))))))))))))))
(vacT 123)))))
(vacT 131))))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

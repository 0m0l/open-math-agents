import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Kernel-checked compact-trail `reject4Fast` certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3`. -/
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3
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

private def cellTable : Nat := 0x40027600158709c1800311c06fe0011b0004f80070c0034e001c86e9b98000b400024dbb6c6e1b5800129b46ccddb65000cb800161b06bcd8b5c6f1ad37ad6400278d5b546f9a980045c0023a00138699a534ed24002f600186689a1346d0400286000806799d8003d19c66ccfb346a19980034400166000fe6599532eca40016e000766499180060400346002290000231ac6400042001f262989316c418e61e001bc619858004418460cc7b0464181800329805fe001125f97d326be4000ea001a9000fa800019785de001cc5d9758000a400048b9ae45d1712f2b84003ae0001a5b96d8007516c5acb7ad45e9698002b96859e00166599658005f40032a00188589618001ec00370afabd000cf8006915c56caeab4581592c6ac16455e000cf000378002715454e0007f000c12a2a815253caaa9c5594d2f6a619852e00145000a68005c94851ca4a8d0009a8006b40025ca1a850004b282a0400172001af000f48008013c4ee000384e93927a9c4000849ba6c4f93527e9a40028c99a645113128a984001be001770009825a9640012895a544b9298006ac0008a001de499258001792448c93a4500047242904001208fa3d000af23a8e4000e6001b1000308001891845c8ca2d0003522a8a11a44e000bc449112368812843c97a1d000668003a10c42e0015b000428006cc000a483a0d0003320a8210840c84a0500070800559003fc809fc428fd8003240014a000690001d8007b8f83de000563d8f58006840006c799e43d0f11f2784000f8779dc3e8ed1f6764001cc759d500055800520e839e000ad000388001340038a0001e388e11c6700e437e00190378dd1ca6e0e636c749b43f0d921a6c14a35e000c3000778001e4000da0017e348d11a6680d433e0015d000b219a660ce32c6a9950005f80012400316001e10006d8000c8c430c62984318c118e604003245f97d0004917a5e0c82ee0010b000581725c0ba2dc6496d000c6800638b42ce000a22c8b18005a4002f20016100018800190ac2ac56955000cc152540ae29c5794c2c0a58003c4002d6000a0288a1146500a427e00175000b880073c003b200015000db1324c400046002102589512e4a400022001f0248918007e4004184791c2408d1264609a22e001c0228891364440008e0022d0010410a4240040a0000820881106404003ba001c61f87d80080c004283d8f41f0790fe3c400002002061d8758007a8741ce001ed000e80e2380721bc3b8dd0000c8006e86c1ae0001d000ed0d23406a19e0003f000150ca32400068318c4198610da3008617c438bc2705d8004d85c16c4e8b50006e0b22c09e15c5a8ad0007680020c00134298a41505180058c002802789c1404d800264000aa0002f000200922440042e001f61184508e2240004e001e2108418006d0400fc2187d000df07a1e04a0ec258750002d800670380de000880d8350721a40027e000f80c8310661840011a001530004305a1602e0ac178541302980022c0014e001d3000288007ec0039411844090218007902007c1283c0981d80013c000780d835000910320c4000b80b82c0701504e0a400174098250008f80066c003080781d000b701a0601002c088150006a8002a4002d80380c020050120202800c2a80435801

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube0 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, true)] (rootF 4) :=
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
(vacF 121)
(brp 90
(vacF 90)
(brp 87
(up (br 145
(br 171
(br 101
(pk 7 14 0x1fbd28506e6150417271537d6ecd3438541a173ee428215df7114e86ee827e5586c84bcb77bb9a820bdb797c871cd37b0884f504b987e5fb7297104b9adf71fffca8ee65f338adad2d384bb77431c878c3bc741171506e61785c6bb672ed0e59d02bf87f9ad6765421a3e58ba0dcc2fa1a6f211b11)
(br 110
(br 97
(pk 7 14 0x62d9c671167efe2e1167e1b17af0b422fd23f093abea9d1f810b6845e772f8449205f5670b0eaba59c757fee108df6cfee94e8a809b685cc3386c34785e78e62f5e494775a6945afe3fa49a567751a2942469412fe1e700c56d80975a2dc0c7f75737f5f)
(pk 6 11 0x1e73f81396d9e22257339ce87fb6cfb90b73a7f5f0d751fdcc15bf845ce547567b9ee22d2d28adce74b64a722d))
(br 174
(pk 7 13 0x75f5c62d31d35a53e502ebba3ad20d5818fe8ea760794f969a9692ac5e8e42777d3bb7e15a938bdfed30d8de7175f55785735a1d86afe15b8c2e16b70ae53fc3610e4aed93fd41740d5357d5ab5a5ffd0fa835655dad2fed38f080a7dd6b80fa9255b8c8c2f31656448dbcb329568ed324f76fc00db2ac5c93abfd513fd7655c7859c34f528538ef9df534d345a5a6020b8f0f3)
(br 143
(pk 5 9 0xd8796a733db591fd91770db4cab00b7f0f69caa9ddede5f)
(br 102
(pk 5 9 0x6ac89d06faac608726ee10d32809a94346c869526abc946f0540bdc495779c9fddc7)
(br 190
(pk 7 17 0x113b17eb3b79c0fb709c72d5ac8ac27fa349abf8cf6ac56671eb6163fab563d6cb186d65ab0f2dfcb78765c5d7dee2dbf5ae1101b76cf77cbe7e2b26a0200fe58351e77d43604e0db3f290c78eeb21ce5f08868f7f8e0d3fff)
(br 198
(pk 7 14 0xaabeeff61bb7f8b793bbc5b850735a770d565fc606cf1e07487fb622ff5d8942e385506ea1fda2c5abb045a3d8dbce3fba0cb62dc2a7fb75d1715c2477ab3804251e057715b0ff6c4abb4d17f4b602672db3c463c394f4b7107499dfe4d4944ab45db1bc4638d)
(br 86
(pk 5 9 0x1bcce621b0210d6941c84fdddfc1231670add8cf5a404651783a74c2d67c3dd9d7d)
(br 104
(pk 6 11 0x797a95ab2b4d590c2cef6ad5e7564ed292721821fd753f81b61691f87fa5d1c1755eb2097f0d4ac3ad59df8787fcbed312c775bb)
(br 103
(pk 7 13 0x952b56b85d57b270fd0cd6abab209bb1a95ed7935cbe041bce44d5ff97c4a3cea98d1763c561558dfe5b013f2b4495dbfc9cbb9abf812b38bfc2d5f1aea57c56345dda6a02950f38829566a675cbece2dbd0b04a029a85ef380f326d6efc69bb2d2cfcbece0f15ca0350581128fe55a112ab4ba2942c7e85959382c0db11)
(pk 7 14 0x69a879eec150f4306a0f2d85abefe5b7fb3cfeb506ace62c84fd8b4c596adfc561a725d9681fedbfc5d691fc49d9c2b7634ce5b3bfc096dde35ffa0b825042ac9dedd868afd25795a42c9c9e4256fe0f3aa634bb1297603942d1af50acbb4d5fc345ddc41e417e77bd208b0b4971faff1a653f7f958b97a3)))))))))))
(br 102
(pk 6 16 0x30cc47ac67e32ddbfd4e7f3bb56eb6d41e13c16ee1479a79416c75eeab3eb713bb77bd9e77618ac282e7458cfe024db27f76d30539d67c7)
(br 101
(pk 6 14 0x642a0bdd063b8f41b2be732d6be8b8f96f743fb2b318c858edd177e1a08868541bbd9)
(br 103
(pk 7 16 0x4e8ae9fc78fe0ab31babf275a2dde4e81d4a0d5959c4a3ecf02c4a7a9fc2b4ef7d31fd95530cf76254e9e8974df93465dcfcac0a3c8dfe736407bf8caca696cffa6163ba6bf8fea9b274d74c67d2152d8afb60f64e054ecc6fecafd9e220a16b5d5659c4a7f87b2764535febc2485b6fe22cf2ba2b2caa6caea14674ec61fc4b769a8f8d)
(pk 7 15 0x3be74160376b72ec169db2ff07895fc2bd07aec91fed4bb5b3fa745d671fd64696a122d43f5b98d7dd9767ad87eda56a225953996ef5b02dde5d3b5efe0f2b0d4b6d5eb5115dee8bb3f8f3f19da6ff679fc7f5b538cb3c456507eaddd7b80b0d0692204f6c4905e06257ecf3e585cffa6256e202dfac6370fb21691292757be59233afa90e22cf75f4519fe9f)))))
(br 75
(br 77
(br 101
(pk 4 11 0x187a9778bb7f5a131e31cd8be1bd7)
(br 85
(pk 4 12 0xdd233f0b5e342ef7b23551bf5e7bd717)
(br 141
(pk 5 9 0x875b990b6b0ee66228aa9d0eadf4e2e759659fde1bb509f1bd7)
(br 120
(br 89
(pk 5 12 0x21c632425f0264590e8be03e1e1460b0eb53a3489abd1f188d8704f8c5db49e0bff73)
(pk 7 17 0x7367ed694a65929834a36bb96d0b6fd196cc46b99bc037a78ae4aa50bf5ca36d05dfa15c988b4aec2c91ae7ec38d87b22ed6b63712e849e7af05cc5f9bc6946266b43ba0786aed19cd9ac0e2c89adf18bb00e6bff1ba30adafdc65dcf1638d0bf1f0fc4c070f5dacbda3730de1321dc431b119cf))
(pk 6 17 0x36b9cd00d1d62cbadd9e22d18661149350adc37b5cfd8945b8d37b0f2eb2cf01d3c4598b09b29d250576b5196d2e344afdccde105fb6bd8dc68a41e3)))))
(br 101
(br 95
(pk 6 10 0xc5851d9bbbe056b1b3d5dedd132aada16e9bbde9b3a35cd0a5e2ee554f02b6ddf60d7208a62a6ddd6d55ba6f)
(br 160
(pk 6 13 0x1e296ea6aba02fec36ce17cbeaa5c6fc7eaebb854b3b7c6dff0b8dba9b54c47e9ae6c8429f)
(br 85
(pk 5 11 0x57fa9ad604c665fbbe733f4d3784f7741f535ae76ab742fc614b74df3b39ba9)
(br 119
(pk 3 5 0x3160954f1bd7)
(br 124
(pk 4 7 0x1eaa4f56377316b41df)
(br 93
(pk 3 4 0x2beef0d5)
(br 80
(pk 4 8 0x41153410e9e15fb998b4d5b86abd7)
(br 120
(br 76
(pk 5 7 0x1340a2f5d1b1aeba2ffe4d7364d27a0dc6f109)
(pk 7 17 0xb738d06eee6150d7ce342aeb58d84d2ee710be9c7df0e7a8279d35fa1730be837dc240ec6c074d2de9fae354ff8efeaa5cd85749efddd05ac6f6ffbe23b84fd7196d05c793a6aba2ed7b88491bc2f8704c6f13643faa9bf26bd9350e1779a836d2b4c2bba0813f6d39a4d30f6eb939da8ed6e116e177e39d))
(pk 5 12 0x875b3f06921cfe4da814043a3eb78bdaf1eb4d1da1)))))))))
(br 83
(br 141
(pk 5 14 0x1ac5db4376bcf0e6daf6287a115fad6f17e5bbd82dd36b75de132d)
(br 111
(pk 6 13 0x4d64644ae6daaa1493d6338f98c58bd96784dcc6fe33401328b2efde95bc45a11f46e76e1b)
(br 110
(pk 4 9 0x574e6f79c67ad1f85bbb3fd)
(br 102
(pk 5 9 0x1f9ddde054e1b07f9bba7cdd377bdd9f542a33a7a6ebdb182fa886fb)
(pk 7 18 0x2fe31b532c6f20cd2b27419715868b4a0dfc36316ebd85dfdad9baf4f9dc7e6f3bd4bd6e9dd6c4a7743ed52c47b8456ec855d1dfd9708c5fd8de563f3a0d170b4c4de15ae47dba42716b74061af6120cc5ba2bee3f0ffa1a2e367a43b75dd078b1a44cdd5dad446dd2ba2fa5178f8689f186ea97b41ed)))))
(br 141
(br 95
(pk 6 11 0xef73f45cc5ba2d926b1db16e677d55b9e95bf02b9aa8afd157df1168c8842bc7d3c798b648d82abf73f45f5b742c1)
(br 100
(pk 6 11 0x359ac4eb0feb747fadaa3b176415127ade87f443e90ceadeabd7210ac6d40359f546d07d13)
(br 110
(pk 6 16 0x1cd0e7e18ceb5af105818dd758c1b330c7e25a85d78ac974641b51b57bcf176c6a021d4bb4e37ad429195afb39d8dffa1b847d71f96843daa75cd55637b621fabd3a77bbd51b13)
(pk 7 16 0x1eb740a9d44436eee61fd6edd998fb691ebf41b747c2b3f5db761510d0dc7c2ed459430dcde3e6eddfd45dbbd099fa263bfa1edd3bbdc333659baee821bbf519d017dcfb9986a15162772a86d6f4ebd988a4cdbaf5e1375eb8a46e2e552b177eaa8d35b37e6ebd7148599))))
(br 120
(br 174
(br 102
(pk 4 10 0x1ebf496ebbb8c3614920b43f551)
(br 94
(pk 6 10 0x140afcbb69bfc136c56da3e6f268bbbb75e887d6ed7869db466f06ff7696cfc513)
(br 110
(pk 6 18 0x3b4c6eb51e3f2c2bf25f998d2f4d7ac87c0fb0b9de04a138b8d8fc5fad16d7c4c87f5b45600fef7410b487770ab1)
(br 198
(pk 4 6 0x248b43f873f9e9fe9ad3fab44e1)
(br 44
(pk 6 14 0x1a2da6c4f40c8705ccdfe37fb69758b60918c46a2b21d188f0cf56a75c87af855c6236273748c5631fce01b2e6715a3d4aa2c0cf61bccd18ddc76c5ba7719adc6ce65ddc9)
(pk 7 13 0x6f1306ecc459cbaf012f6dbe8dfac558ccabafe334c0e24c6128c5286ebe023f896bc78fab916adc0915b756f27d80f0db322b203a68594127ada3b77e3ae0950321c091968e4be72682bed640787d033bf1a487f45a27c6c330d6e41b5ade4be7118dd87765f0e2365511bb6843a7b6996fe2a50edd85062b10ef9cbf7))))))
(br 85
(br 72
(pk 4 9 0x5a1cf17eed6f4cc69)
(br 156
(pk 6 15 0xff48c62f5fac6e664e1e7add116b54bf82b7bee0790fe8ae6a905d7a6336e82c8cf8fe062e6c8ebd09fd77b38dd3401cfe370f3b9d7e98b4e63ba917bb)
(pk 7 13 0x2c6f9d04f42b58ce6c2bdaf6bee3b999873377f4479e16bdf87e234f413ae67e8f8d3d234ac63f7a5630d6ec91f2c6661a2b1017ce5be758c2a486fa8798466266cf7eee15adcc7c3f80e3ce6773bba9)))
(br 89
(br 166
(pk 7 17 0x130db5998dc4ff6cc6422377b588b06dae1331196fb3be633318b436166206fddae36716d528305ad61411bc4941b699b593d07d82df8fde8dc3718d530df715e2d1bd528c6e25fda7c41afd90e7fb6a92a50e1411512487f5c60b54d0f3)
(br 162
(pk 6 14 0x3d135fa166318c7e879935cd98c7ebe6b516d831de0d824578295068518c8fb5a0b9c91a52dfad70bb8b988dc5b85dd9efedbe9)
(pk 7 18 0x1713e0563e8dac7daa88647a598f2715bbdfcde15c5def59c2aa7c39ac6ce7c66a54f5103e13f3f9259424cc2f19cccfe4637abc5fe85db0cb6c43cc6b506b0929a082d06e67c06c5bedbda622b1303c4d523e04abad6663e94d98c56cb)))
(br 93
(br 143
(pk 2 2 0xeee3)
(br 171
(pk 6 19 0x2aba2e9a664387f0d3f15cd9e9a66eb85df4a8b41a31de175ffe91811dea8b770ba47eb76ed6a38d1a10a2e16ebe04c763171fbff78b452327fb24467c8506efe96d)
(pk 7 18 0x1e1ab614b68c7c47b481fdde91f0b535e0ff6e4a0c1d77ecc6fab3d63f5dfcc7be2afb68ae1211af48c9ba436fb8afb4c2edb16ccd9dfe43695a6b2f1af0ffbc441bfbc0b3ddc5f613fbaa5ed086f4654bd918fb8c2f908d1ba47761a3fa95f50b5d6a116d44f03c2d07dc7ccc842a2b0f6e8dde910fd60c7c27bf93ed521acb)))
(br 159
(pk 5 9 0x3d23e8ccdad762cb759fe3ec5cebda1bf3)
(br 119
(pk 4 6 0x1ccda466b6d37f88b407)
(br 95
(pk 6 11 0x77a6a11b80befafbcc3ff451f41934b41dfd6bd99643fafd6c9a5a6f19e76443fef0bba61458d2c5a09f809a6f69ad78d904fc47d13)
(br 171
(br 73
(pk 5 8 0x49f6bb41777e84410521c27bb8cb60b2bffe9b089e4a68fd)
(br 97
(br 72
(pk 4 7 0x3b8cddfdaeceece3e15)
(br 183
(pk 6 12 0xee3dedcc2998e5bb854f396b4023b67b26fe5ca506cce2f5e0ae69a4f7741348761e253790b59f)
(pk 7 12 0x1f87f6fad1ffb0de17597c6957e4460653a4245c847fa63396177fc7b21d767b5db37e8475e082c3e690883ec84f6ffc7e15efc69ca6ff17509ddd18b6ce698fbf4c174de70f3b5e5319476afb682415b57e53cc67f81b8b0b09c297f5e980bca02d4ae6842994cede944f497715f4ee61a0215f82efc360fb1b)))
(pk 2 2 0xe373)))
(br 156
(pk 7 17 0x1a7d2cf5abe77758c871534cbf407a79299cb1164911672e6ada30a0a1532c65ad81d341e222d86332d19d70a32ebfa6b517644eb61e094f58fb90febf127c452fb3c2e9215ebf21c7c68fc7e091f0f33f42c125dfdaec37a637e77779ddcd9ded4cb21c7c169be9687b05f4f4958c342bf67a6f3)
(br 102
(pk 4 12 0xcc46a72d5f7ceb186854967a6a1)
(pk 7 17 0x15e908d7c55f27a4ac6ee659356d2563f9c17155d34fa833fd94c5166bcef9c4586c62d1cd0a6b085a6ce15bb017d05de8dde9c469284eb929bbe1ebc4f4177c58eba4d7c5a95fac8cb813c56cfed29982f8a62c2a4abe13ebf3bd255f330a0fc57ce92d282452ff88369aff69412156636533234f1f09e93776341f468fc237702a52bf77297f160a031a7d2d)))))))))))
(br 89
(pk 6 12 0x5b14a10fddd298fb318cea50bd8cdea08da3037ec52844aa9da7b5360bfb57c6e1bbd65c59bf1fc16799)
(br 174
(pk 7 18 0x420a9a23590933f5dd4db98d4aaf12f8fc5195bf7684f497e7b3c455b332329c4f01ed5f8aebf323f252db2c4f1b86b8fadc10942ad918284998afa4d3d12bf07cb7fcba2fa07af8b7ebbfa41dcba373f183379b6a47333f4adc3)
(br 156
(br 85
(pk 5 13 0x68630f6673f8aefcfeedd39666a6dcce763)
(br 95
(pk 5 16 0x5b9a1ae145206b8a04bec88469c2fb2ec747ed43fb57f29ed897d5c8250bed8cf5)
(pk 7 16 0x5458d23e57fb2e91533fe797426c3499e28b491a65d58fc4577d2b1854cd9f5f00e52280be1eaf58de2cf149a67f09bbc97d6ea6f353639fb13576f682d31fc9f6a5b5d89b46b189eb1992e25679de6603abee6b184f381d5d469a3301dcc348d369c0fb1a9d8d4282f2e90fecbb65991877799607253fdcc073f977344b6bebf17632b186bc17312f7)))
(pk 7 17 0x42b7f1f339f880a848ed5073f0c4a410882386b2b901a28b14e5ade84650e8267ea6a9b05bd3d255f3fa34158cba162d9e0eb160e99330bebf20bd2ede2c3927fcc21b2119aff0fd818a7d4f0ab1822a264b1bd43af39fdf8a44be86d4656c6f6fb)))))))))
(br 151
(br 101
(pk 7 17 0x516c385ce43b645f8955cb56ff0d98a8aa47203d7d7d34698cf526351645b8bf21279ff8abe16522fcdf1c49f4f4d48a5d9fd52b2a751ee2cdd8b2b93714f9d07dd345d9fac8680e3e2d4c1)
(br 103
(br 156
(pk 7 17 0x7f4df66aceefe0ce6615df2433fa75737e7625bb1fcee33fcbf6ff06b4f5e02dcc288182d6abfdd38442bf078583d35e6764625b277734d47fb263a6044ffdc2529ebc22e6ff28feca6b22d3901b93d79f)
(br 79
(pk 5 11 0x13f2fbb90a6dc997eb69644829afabb9d84256c91541771c9ebf9a82b77bf4d75)
(br 68
(pk 5 12 0xf53c72dc5dfcc29294729a56c339854312ab2c0c5ee16c1)
(br 200
(pk 5 11 0xafe28d45a1b84cfc4150b712b15d923e9eee82775920a528b63)
(pk 7 18 0x87863fda8cac87327a17d4bb41b50beb2256e4e424d724576ef39a786d041e72d2fe6a176ffccfce63615d45ca10bebd2a227a0a8a19a909d42b71c8d8c85352d6a6a7765dc0b490d98e8d5df3f0d6ab32a0ce931cae18b4aed942fa56817d513b11a68eec85dbf1fc9c2babd20a1ef4f7a7af)))))
(br 156
(pk 7 16 0x58eedecfe67e8cb5e1121cef2ed47baa798fcd1c9185da9dff64220f2d2257f0ca7872274f0b7e758dab3fb3f70a3fa441e7f5919d315e2fbb329a9fdac6d5e53daec1e7b59122ff775ea920c9e0b62059222f0feba53c3ceefee9d1bf)
(br 159
(pk 4 11 0x7e2bdf95a03b3c7f0ddd1850f)
(br 104
(pk 6 16 0x1162d04ad450f73f4c4168adc506e6ea01390623eb6b0d080bed5b713969558d971f4c589c2bc33ad78045c1a7a57d77d7d7df95f4a8f6bd5ff9cafe270f58c2c1)
(br 95
(pk 5 13 0x165fe4316c21ab1bbfd20d46ae678918453c56fc72140a4f58dfa68fc1)
(pk 7 16 0x1760ceb22f7f97f1af191fac6f105a3f80c6479baf3fad2ff017d967643f184835db7106c45a0c4d4ff26366317aca7d7a30a0d879862f053b32c9efd36bfe8479e04e9a3aef1b2788ac3b58e17792506bb42fa86a3af3bc063489a5eb1a0ef142da6be57c86cf1588af2c967c456fd19c86ef46186d798da95e622e8b518d0789c2c1)))))))
(br 77
(br 81
(br 110
(pk 5 13 0xdc5391179bdb5c64385cfb6fc719fe95c95b6d537f9803ebc4e2c8c86b7e385bd7)
(pk 7 19 0x548a2c3637989df847c386c6ea97e3eda675894a9257313f301e3eb746a167e57132e47fcf37b7c058df73663a0c7b8e0c692372ba52bf21cdf1bc2dccc3bbc26372f6e8d6d16d2942dba1517b6fa6a83f30e73b954cfe395db44ea8b78ceba9e303f22b2038dd52137f86c4d1baee3b6b74044f556acc76e89d525))
(br 83
(br 161
(pk 5 12 0x24dc6b7a0a342e6f1190a21d060b23dd9ad1e1731766bf68c2b9b1aadf)
(br 73
(pk 4 10 0x43650600e7ad92e8c16df1b8547)
(br 141
(pk 3 7 0x15cee45cad5947)
(br 120
(pk 7 17 0x61df3dab9d488c7b5a895763e55a32b8981346571b82dce74b9ccad51119bddef610a32e27721feb0170d4f78fb6d5dbf420633f12fc2568c37f79353554a746f0b730b641f0adcfd8d29d1eaae13637896cc7)
(pk 6 14 0x1cd94f6b176494db493436370aa372250af62de282fd1cb8a572625b7312625f7ee76437b42fb0b8295c6305f01312a3af08a691c252e174a7658b7ea26f)))))
(br 101
(pk 7 21 0x28950448eda587f6284dbee32ea96183e2f6a1937b0c343e322ec39d32c0fac152ac85fc6434c3bd23febf0811c38d618dedf2138d0e1c4cb8d61a32c5d48b8de17057f9d03909961ad6e38f5485261768efdf0684c6568bda9e357980fc11bdff1d5229cc2ed10fc603fbb7a7d8de35c71c877fa0c7c8229ecbb6b9a1aa61f7debd9)
(br 102
(pk 7 16 0x78bbd9e7b3fd0e27129aa5a52502dd84da603bfded0b69710886d44b72077b1bc8e1b334154e7e187b935cd9653618bcd01b62d3a859f6a072b42d21ae3aca866f1972dae3dfd60940e12a43c35b9342625fb9f630ebd359e7dbe3c6bcdfb7bb3d97257a689b7e55df64b7627096cb8e763b6d5)
(br 89
(br 156
(pk 7 17 0xff5b12822c4295669c6598ffb512bfbf1f46371481e32253bc3dfccd765395a1e2b338efc4d465df1c2c9d191599ff82b01dfdb031934c648cd76258efc5b54c561f1c7c2de9f1aadf37d545434e97b5b46ff687f39677aded7e1e251f93)
(br 84
(pk 5 14 0x7b15b1603bf462954b7c2a4ddaf48a96d47c693)
(br 141
(pk 5 14 0x145abe3747033f0e7c663bbdb6103eaec76d850754c5b76830faa62e3)
(br 120
(br 174
(pk 7 21 0x8c6e2365a0e20cfebeef656d0855d0aaedfc5d95063e0b7f90e9375f6d1a4d5d7a329c2aaf2ac691fc6957ab638f4b0e2e9a2d84af7fb0e55c7419589976f1314d0b52b088fe23fed6126b6dbf99977b42b48d663988b4ffb)
(br 177
(pk 6 11 0x12ad66bff2b42b087dde431e7e4d465ff5230e2d5a8cc223471599bf05d197b6fb0fe2a837182c0b7ba7bb)
(br 166
(pk 6 13 0x21176d7cb1799a0c1f6459e75a806db97c5cd619e5f8eda0cf2fc7a14b4e2ba8be9aef65321c22a266b422d5fd8b8c2adb52474d1b91a0c37a9f1)
(pk 7 14 0xef4708c20b718dbad3541ccb1ac22a75a509989e860de96df6ef7f086fe018b8d6ef7f1195aa77f958031f6c558d22ac4e94941eb3e0599e7182cceda9dfc2ae171a0cf88daea6472b0f97f48fea7011563e2b84cc6b7fc307ec7a416ef2ac5ded1ed13))))
(pk 7 15 0x66dafc854da4c94c6632ae234a4c7c93152539d438781e0bacbf808bccdf8fc2a840199bf8377e654da4d4c6277ce9322c5384ccc5c648b426292fd0e3fad8b5a33a5fd74b299a9ebca71361cb5a91b460bd5e1353b2f8baca78c3ad8a8c9fa5d8446a9937a76fb)))))
(br 161
(pk 7 21 0x5e4580efd091f0c640df86b933975e2ae9f8ae31ec52349ad878c378fb3f21c3c6a9b82075d769a93dad06bdbe37e1a6844df0b640fef6b6f89c75496c3c3c46999d743af16df238de33862b7e03c4d1b5a10d36f8ea8f67f7e828e3f548996c2bdb49bebef17f1483c6322e45a94a6b4626bb08c5b093d04288dffb358b6a6ab7d8bd7)
(br 177
(br 91
(pk 0 0 0x0)
(br 95
(pk 6 16 0x5d8fbd23bdfb8e7427894a2c14bf6ab99a2a9a67f2eff1931849e07426d066bbd5ec598a4df85f618b4c9e3d977f851a5dc9bf1f3784f3daed08ffbc7ca2c2b1136feb)
(br 120
(pk 7 15 0x176828572e31f77895fef49082d35779f87ea4d62d24a0dfa2ffb1a47793decfca984e19ae03b1af03431a78782cde098def61e3ecbbfdf8102c2a245ee9eec84162b3f8d58bc2efba771cea303d07d884568217db7dde27a542a082c1f4f760313cb9253134e82ac94e1c3a9d3a7e1487bf5e3482b7c5a466f12c7)
(pk 7 18 0x1522e3eff2699868fd4d8046998fea6ccc031f43533bd0a1d192a32c38a1de8dfd3fb0fc7fed1ae40b8633fc3fb5caa45824a9ed069dc73a230a2312fa55877e5e251a6f1462308ae5de25145c70ef7f21d0453f27bd22962df1bce0d19a3d4bfed1cd37eb))))
(br 120
(br 103
(pk 5 8 0x326c26ff12828b278c6a8b6b0ac6f6b09b1b94d)
(br 110
(pk 5 11 0xb91698701c6d31099d72e03c2df126bedf3761eb)
(br 98
(pk 7 19 0x99704dc68ca96f8943780a9dfc26323c03db0921744c6415ac5a7c977a141a096a7aa08108d6bbfd0e9a56744d517d2aad4ebbdfc081a4a79fd0435089837cd1ba088eb21620bac3da5fd9f2dbeaf099de46376fd39adbfe22513a8c352a4f41618dc13ef6f8a9be9529c254adae2c5a07bb)
(pk 7 14 0x9ad6952b4c56cb7ec31d63d80c4b352bdadb55f02cbb173afe0637a55add6d61c5cb61118dc1666ff0cab432ef1bef8b80947a1f497130f480fbb08de74ff171765c4f5adf1994df84378ddacd6fe2b1e0b98863a515bf8b611bce93ad662df1b8de3e70ad48de07bb7b83))))
(br 111
(br 156
(pk 7 16 0x2d9de11ba44a1e2c76d18711a391c5d4ea6dae98af465d99c53a1b6a260c14bec3d3d87465e4d7bc8eda220992bf01ef62562d3df988dd0e5aa689415afa48293c3cfc4a323d5a7ff1cc5e95370620b0c52371446ef08a695fc5bf3fd4e11b607)
(pk 7 19 0xc31764308c121d97db443b4b0e3a638e7fabf4c428ead57bd5de8c0c63488d6d48d6c475333153af87441d37fdabbd4efcc450d341460d15f989791d4e2f311102f62d5eef7e15bfa61131dbec4a5ce31495a93177b4182943854ad32cc5c625856c3c41e36d1408ab43665c7b90113a4a7a9d5f7e82da3f14c4bfb13))
(pk 0 0 0x0))))))))))
(br 79
(br 156
(br 155
(pk 6 10 0x4734eaf4dd3f9eab1f326b571c628e28d580f7632d33faa5f8c8dd84c499bad4fe32310dcffe91e99e988bc163503eb)
(br 80
(pk 7 16 0x3d15ef1f4ae82622743db495ebd040e315b33575073c51b480ecf148e0ccb1e861fa1e763701daed8a1b55be5d21ae11e75dea988d457ed943cdd11a8bd97dabcc78d549bd72b8ca0ef52e997631968261c6b981a648c0e3d62dba762ed67ae6ef03919ce0ea9ba930fdf3d6fe7bf)
(br 85
(pk 7 18 0xcf3a8bde9a755be82024cd0e7f8beda088711a879ea627ceb6fe47c6a1d54e7856bd8ec2b1bff91c77a6efaf2deb54d5143a99cafb609188b542c4941cf7a471bb7d526277b7debb95cec07aa1afcc54caedd1bcb53a8ff9ea62974cf54d5ded16762303b7c5b3b01c22fdb3b7baf2f54d567bf17)
(br 141
(pk 2 3 0x1de8edd)
(br 120
(br 159
(pk 4 7 0xf88c2c2b987c2ab476ff)
(br 193
(pk 6 10 0x16d9d09c9d7aef7f8ada62eda6fddd1d7877d66231e61fb523d37f8d675af235a9963a6361c77e91bf9d2f)
(br 111
(pk 4 8 0x698f967cbb746b1bd7e6204fd86cd)
(br 195
(pk 4 6 0x68ef75ee3adf7997229cdba73130aad)
(pk 7 16 0x34595ace9a119d97969ac58ddabd30fe76bb33b57e87afcc4f6bb3b2b59d35a66454fab9d32228b7a0a47fed364e1a2383f49910bcb7abd1be987ecfff3518bdef05d6e1e62379e75ddfc122b58b677e5c91bbddc3c1033abbace956c72e6c60ae634464e87a69db98b858a7f61a2ee386bbf30587cd4831ba46762e17e91a6570b7a74b8ad6881b16b93b61fd13)))))
(pk 7 13 0x574c423b4e92e206c59760733c6435d258bf02f77098818dede0c3fed413a77fe23e4730e4384df9edff6da63f46122ceb5a621798b4ebc2c6f4faee5f6cfc7fef230395e03aa454baa530073158fd2f64db6923cf16cbb3c317f84cbb3f694bb045))))))
(br 89
(br 155
(pk 5 11 0xec1ab2855fedaecbbe67ad617c27c3bdb7f171f17bd431921555a9)
(br 159
(pk 6 14 0x16acc6871f331957759cdfe0d35361fd816038d6bb7e348b6a7d685792ff227da446576d2663ecb41c029aff7362a3540aeac2e6e315)
(br 80
(pk 7 21 0x16e1017842fac5725074d05c5725071ba6b2ca84792de5aba8387d202b738e2e43850724cd074d9daf108d2838ddaebcc4bc8eda4690f6b174d02e2436b30e31c36cc41f07215702e2430aedc2839f0d7d6db46831307a0e9ddfaa3265adee3)
(br 120
(br 162
(br 195
(pk 5 8 0x2b493abf7709e93ef335d8c3e3ff5ae1)
(pk 7 17 0x1acea67cbe5691daeb8998bbf58dccae2606d251df8fdcfbbd29a23dd8ad0666e63e126cfc47673f4899c33a113b56fc1b5a88b8656bc7e2bbbb03af42d63eb1c36d5b59ac4d36486692fdfe9b8718b3b64597dacfab575e0362d2efd5d334dc3f5a65fa3f1cd3bfe956aebc468534673b13623319d5637eaeae4b984d67f2547f136b86499db))
(br 171
(pk 7 15 0xd4b6c84fcab7a5df69036fee772432ba4a621d3b98cca7f1fd97b8c8bfcedb29cb7d68d90d181787ad0bb3b9ab9dd24cce73a7347490b421b5b2188eee2e1b7e3f3bd35acafeef6fad32fd054aeefd08fddcced86cea2e43d61fd5a6447f3ab22adb6e62ffe4761c8ecc665fa2f2315a95179c7efa403a657d25eb56d3ac85074d15c19f)
(pk 5 8 0x1fa0e363b191a5f1886d076725436f56aeec4aa74046ef649f)))
(pk 5 15 0x6f2f82fdabf9162f53a48f999243f6a2f31a98cd9632df)))))
(br 155
(pk 7 15 0x7f11cb42b987ae55a2e4d476eb9f761de96b34a4d6573cc64d4272f2b8e98fee71c14fda683174220dff2b98bfad2daec7c2acb1fbbbe7730a3fd03cf58e2e269fe45f38b96c5c7c2efffa5b5d87b99ebc63b753b869769d1f463a986755ca081f5bd7a9)
(br 120
(br 159
(pk 6 14 0x7e147b7341c09d6cdb90fc2ac6c44d572305dc86f8b28b11a6f880efd8ad53e66ee3059180372c598b5c205233742e378b16ff0c0d5747d181b7228070fd7044e8fa32d)
(br 193
(pk 5 10 0x12610592735b75047b86febc4157da4f4b182ccc2b2505ba6e9996b2ceedd75)
(br 195
(br 171
(br 55
(pk 6 11 0x614a4afb0c297fd942eba878cded0d74f64a810181692828be9ae33a99684f826d35ab16d71)
(pk 7 15 0xf62d312ac4122d17cdd42929a14f99342956d5884f727ffecc3fd2a45b57294691362d6d789b971cbe3748b4d41dc9f1ab4d7a4ab663e58c8b3271f6707d29a13ffb121718c598abced97d35990ad85ae9a61369ab9ffeb7d08d35fe5a1036b5cab40fabbe8ae16b0f776583dac61eae3ecd94ab91ec16837358fd5cff8575))
(br 81
(pk 5 10 0x7fbbda6d5a6fa3fc99ae830a1f8761986efae3ebbeb)
(pk 7 17 0x269f87d35947e92e69b86c41e3e437f81fff59d2cf38e9654d7395af269ff5ed63e0326a6ee1a69fe5d9694d95af1fa0f5f5a4ab5bb9fb2cb6b5c661f672ddaf2a4d6e99d6cb614fd9b23a6ef1ccbbafd3d58c9d34fd6bb31516b5d9e999fad0fa4ac66765d71193b3cfeb75a531613d6366f1e6b685dcaf58c56276118a2c2a162ad10f5a66ae868f852d)))
(br 81
(br 174
(pk 6 13 0xec1d9a507edbfcc3385f34dbae6573389927dbf7ce0137eef1fd8b8ddbe563323b74ae374edfea70b13b60ff6c57e93f3223b3f0efd1314c3ae5dd861993f0eeeb97189eb)
(br 65
(pk 4 9 0x138edf6e8c8dc8e7fb744c6ead174d)
(pk 7 15 0x2d325f8d247339abd247ef58d0614014d4edde3fcec7f86eff7b935062d868aef87ac39c7177e3e1edddf135a172f8ee730d881c73bb4ad5879f3881fa7a4d5a487834f37ce207e86fb3d6d229674b2f86b8dbeae76261a7adfbe59ac28982d86df135fe331e4e9aa6e4586ef5e0efed0529061f346bf649ffc9a833f43e5f136ffb87)))
(br 73
(pk 6 13 0x3bc643637da5726d2b93b177a0f1b8bbd61c7d9619d3486c4286cdf55bd96c16ee3bd1a3857762ad1deae2fcb87edd5cabb0973dd1fd239188eb89e83b7ef65fb8d2cb13)
(br 72
(pk 7 16 0x2757602ee92213f77571306f7633be15c26df317e31848706c2a6b316f2c9e9ab191bf61a099c9213e5c3e922e17577716c4599bbb751fd98991d3136f9f388b17d622fa4d785dda9708b7717475a80929bf8d3472f2e75ec3b09924389b7dffa3f0f6e8f861fb8fb751fd130b)
(br 174
(br 171
(br 180
(pk 4 8 0x5dfe67c3fa5712efad34ad3573184563b)
(br 201
(pk 4 7 0x3d8b95dde76c88bcbb9)
(br 101
(pk 5 11 0x84f727ee63f7cb736530eb6ca2e2f3b7e9fd12becb7a569b56df3b41c091fe3)
(pk 7 15 0x16caf5ad05d1f0e969e5f6f95f726ac836077210321917f296dc7a67630e3b7e7f95fec1d21766b41a9fc52d9fbd2831c164d06adfe74e35619376b779da684ee6206765b64da0c9ad33b170ce84e036dcc8e673b17f977205d0e969e5f32fb2202d9ef382efd6ccff2cff4f8711d05082c632183736af2b7fadf41458b90bbb4c7e1577eb7d579db1))))
(pk 7 14 0x14576d5987a942ead4915dde623173f4515c45433fa573b41771598a9ed83b5b8be0be069257bb1587a9e2e3188d42b31eb032e9a66e6dd2bc1bf3d17230b95cad7e3fd874a9ffd2b6d4761fe5a437e95a57c8db84822e92f4998c3fafc189792ee3f18e11f374fd360f58faa8a3ed26e9f3561bbb213f416afddf))
(br 180
(pk 7 14 0xba17783d0854195dcfb8174bb751e5422c427f7f87470ad585c4283d4bcc9a874e9a545e71ff44d22fa682d7a6b970488c3f28f868fc7c2c185cad3d2b5dd875e621b0eb1bb766e85f4f690c86e0e8ef77cef11971f37cad1b1a5f19c5d69731f0da16941b4d6474ce6830a87adf42bff13)
(br 171
(br 97
(br 36
(pk 6 11 0x2cff6cd3d5a696dcfea731eed6ef380918d06e795a6206c59d8928596db99f54d056d85473b176fdc85bd657777e00c5e1058fccbec8e98b87)
(br 55
(pk 6 13 0x87da496d0535068404f99716715c7d2a334a99ebc169c0d406fe7b33cefe6720a6a0d09fae22e41df38d043f914903e0d247d3c92870577333489b)
(pk 7 17 0x3b9dc36650d827b605f5bd4a7b253697ea316063fdad42769eac8e57198a2bbba1ca17d3731033b03edb98eb82c8762cc5c914850657575bae61cfb917f56ac289a2a6766d334cb14a65fc9b0dc73b3da10f0a5dbf722105b9908a8337cbdc9f)))
(pk 6 15 0x1ec37936ff575c9181fac282d72474e16c7b9f72391b13d247ee427ee6ef3571b7d5c38ea6831fde7600d6d8be5f5ad779561b7b62cec8d911796d6eee6f9772ad))
(br 162
(br 189
(br 97
(pk 7 13 0x1de9ad7f0ecaece5a5fe19f271746777a101171fca5d86cff7f694fa819a9345c43a729c5f2ca8619b8e919d25cf7a6a9ad5e9817a77e9a803ee870e49733eab6ef8506d58938694ab914b6831690ec5d1535abd3399fae45cb5c874f2a057e574d49417724c2aee1fad)
(pk 6 12 0x24b995c6b31674d69ae4c9d1972e4c45cae9aa2f49d85c2e2b477eb1a11731c6e2a0caee7dcef539dd074d53bc5de94ab92edd3195))
(pk 5 8 0xc95d913fc36d33feb4c8d7108dffe29a57312e4d03465fa36442f72ad))
(pk 5 9 0xee8e2e23dd95a6ac5cf86ebc43fa83c7d885fd)))))))))))
(br 141
(pk 5 7 0x6b3f42c4163f6e8fb3cc4543f4bb6a1d99b135c173e3)
(br 159
(pk 6 17 0x73492b8fc6e0a5be75721e65d4194d7515d268353685dc3c8cc53434f8dd5fda8ea8330cccfc5e66595e1f040e7189b6ac401d36d50934c45ee3b3a517f0de209b4d75cf)
(br 81
(pk 5 10 0x3c670c67e06da8bf3c5201293e8bfd21a7eef6c5)
(br 65
(pk 5 11 0x17772b892cf14cc5d348d4da1ccf2bbd821a45deabc45a3963cf0df3)
(pk 7 17 0x1ab78fa9b0499a68fc3ca6dfc9ec47fbf00c26a72e248b5cf58e1bc8a0ebc3f66830d46798bd3e868a48ddcfd0e19c9af87043361f318a4a2fe79783fb141e7bd5b069f4837b9e870182e8741573697fb0ef1310b490ec0d8793e83493a5dcef09d098a0c43fb9f6a29f50a661917fc1da535a64d463f53645f4d573156971799)))))))))
(br 81
(br 159
(pk 6 16 0x30ec6ae6830d85a5763765e6cf7ceefc658c6e718ddf990f398bcfdb5c6eecf14b78f85029956b759e7358c2edc3022f99f81c975bd7)
(br 161
(br 110
(pk 7 20 0x2c61adf164ce835db99fea70f1edbf86cfe9abeade1aee34985edf07bfd6ea8c8fa117db8bfe9d6aeeb7e475b7c5e93f612ebbeb58d54de3d2248e9b18beab7fd8d71ea7861b35b7d86178ed861b6ffa1ae937fe22c637f5545e56196f86f591792947627e85bd7)
(br 162
(pk 6 11 0x14572f18edd0f18f35323ebbc0a99bd8f87cc1ddda6a23dda6b46a6ee2cc4e7f378adf87a5871e7feb5f734a1ac4ebb771598b7cec4e37b9b4a2b7f63187f56e3e2d493f83)
(pk 7 20 0xf5494d1bf9a7b0eb1b591c6899dc6444d6b5e37826c3d6fe578773b33539dcbdf8791dba030d13b619179f3bbbc76a72b5be9a8f8d6cc71de97235cc4c36ce011bc6edf1fb23d590df75b8034a5771a63ddd507ee6b3763e1f0f8587edc4eabd749f18491f30eb91ac31bb7c7986df7e6647bb10e0eab8d6f15)))
(br 162
(br 141
(pk 5 14 0x2895fa6130276956727777aed5fadc436fb262f3a773b)
(br 120
(br 88
(pk 6 14 0x65491fa486c6e8e3e913d3f1f0bd5eef697985f3d005464a0f1c7c374ed946f61faefe69e430ffd13ddf1ed8fd535cd8cdd6601bb6d2fafdcc861ba4d8c5)
(br 76
(pk 5 14 0x6718ed861b39fdb563338bffd41c0517ea491adb41d6354fc4dc4ac6454d)
(br 82
(pk 6 12 0xa2378c6671ee66772b695066e9ab667e2cfb3456efcc29d2c4ed35769d2449677cef1bb3b97db06978b5fa92839f8ac645)
(br 110
(pk 5 10 0x3d39d2ae9e8fefc6ea990c17c5506e61819bc69599d192b)
(pk 7 16 0xbb62c516ef3afad1d8740c31987322c35bb4a5b695deff1dbb25f387fe96e69a9e680bcd82adc4fd6f3a64ea749d29ab09f25296e5df6449af438e57356cbe3569ef9cff6998c9e02378bcef77984e8ecfea7af7eb673140dfe63f7b804e66dc5de275de6f7e1eee3278a6b71778cb0e1eef663b74acda7e156b337783)))))
(pk 7 15 0x26b711fb758b151613689d44fd6f08d7159f56e2e5bca437ae5e8ebbd2b94fe2fc30ea721ecaa6fc3629da15d26a6ddc7a6e1b74c91db886bd20c6041ab786d5358df9edb3686c6d7f99fb6ca5dc5)))
(br 141
(pk 7 15 0x2c7e9986ade376320d788be95dfa0edd77b8c2dc261559bb7e2cddd4c7e56b1c701d762db5f3fa574e3758c50dc34f43554f115143cab7e58c2c82eee399d53d4d5de3b0d4143a1e576d499bc6d788ae39d927beb93aef1deef3)
(br 156
(br 120
(br 158
(pk 5 8 0x34ca1a9e9d244f9e0c1e14914739d4c2cc9c6edd2b)
(br 102
(pk 5 11 0x4f1b81374ce9ad30982bbd93fbb32859d1256edc4163c29fa7456b1c7)
(br 86
(pk 3 6 0x1416b183d5dfeef)
(br 82
(pk 7 14 0x2d699a3fa3b1723eb02c9eeeda3f0fafb225bb7f8bb9a6b7e0b6d1ddadf82d67d0afe3bb5c719c9febbdb47ce6777fa16ff1309e1fc07561407efe9ea6b30c79d6553658effd3)
(br 94
(pk 7 14 0xe1efa8aef2dbbd3638dc1e32fad5b68080ece7f07f1677fc01b67ab68b9ff4ebc7f0123851eda5ca68ddb598c5f77647f592df783fcebf19c783cfe877cfe898eb54e3bf4addd)
(pk 7 19 0x2dadc176feb71c5c5ac37ff89ff6f25f38fe5607f2b8efa87aa643c9144dbb1fd0e2bee15aa60fe56c4ea98cbd8e2fa45b591954fd22b3706bf109aa76df93c871a3f8eb8badeec56dadd77ef))))))
(pk 7 17 0x23e43bea3c3d2bb9b0fc473f1618114ef06c9929cd27b4daf4ef0246a8303c2928cd8e4b74939a0a861fdda8e61d1c55261b7606ba3ffb222bbbf19c221300ef1770997db))
(br 110
(pk 4 7 0x392570d0bc61e4b13d7837dfd6b)
(br 158
(pk 5 11 0x7332adcec76e99161df3adb8fd6d097dc65e7a4cc6b59ba0b83)
(br 101
(pk 4 8 0x3bb5a0c8efdbae61aff)
(br 95
(pk 5 7 0xdfa6acc4f5efd070ffefe827b13b575fe85db)
(br 68
(pk 6 15 0x26a79defad8d530d7cee3490929ab90a956a2254f58c3639df8cdd6b77b8fd1e19fb86db)
(br 200
(pk 6 12 0x30e2519c727777f85bf7b2777bb3561b2b5fe9b6e8d405ee2b1999cb71821c7b2bfedf71cfb9d739607d2ecf45ab1ae4ffdc4bbad61eddf383)
(pk 7 13 0x30e2533f4353ae36b3bdb2dadc3c4d0fe7ba0dad96f57dc4b5c43fd6b701fcdae52b0e0b77897d3743b5b0f77897deeff3d1ebf4dca6625597fb98a7b6e67ad776253564312bfd6916c782d3ba52de9d1ac7af))))))))))))
(br 83
(br 157
(pk 6 18 0x3f47f6b61521b0ba93f6b6fe03db9ed6d8ade3e7b54828b1beca68bac6c76821edc37d85cb6c5fb98a90b3c7c505ca2d8b57316e7c625)
(br 161
(br 110
(pk 4 15 0x5d2b6c382417e988bd07aada55293236b)
(br 112
(pk 1 1 0x19)
(br 160
(pk 2 3 0x1d5bc6f)
(br 80
(pk 6 14 0x7f49fa9f9892a4372da4c798fed9cc5e427e62dd6bdf39d48d37675a83b7c68d6f17a7b8b84691bdbe627eab8d6f)
(pk 7 15 0x42314209575fc7c343f8bc344c22951fc047f018525dc58d5347b96d28799e87ff5aed477b1a12a549832162deb58df6471b48598d90d9fc47acd7067dbe0fb5ef803cd1b82d5e6352472357b58d1a4a9e606fb6b1f2f254c5522f6b23b377545aa0ea9255adbe7caf1a6dd539a0ea93ddf438aaf9cff2adc1e3)))))
(br 102
(br 156
(pk 6 14 0x3d07613dd5b8ffb9ba1e161b55ad260ec4a7bb9aa15271c5dee8dd943d6edf05754282a08af31c72ab58d498a815beaa29da4aad7ed2ea0e93b182a68d7)
(br 155
(pk 4 8 0x8e9d6d5954d54117)
(br 195
(pk 6 11 0xa1e9dcab79bbb5901826b283aa6bcb1be775a1aa9a4b8cd372023bbebc4c47e26a941f6d5)
(br 80
(pk 6 15 0x374dd136f8b78e62ddda43facb2fb6f826f36f6374dbbb90375e4aa689b7c567c2e15c97cec62c36a30dcced549b5b8cd616a418eed56b49ed)
(br 159
(pk 4 9 0x15656b7c37bb55ac28dd9adf1ded)
(pk 7 16 0x2ecec7ab216d2bb9956354e8d47b9565dcb346b5ec59dcd3723fda5cb68f45022aa5dbb0f7e82d6dddf05013bb396cbba9a7e8316e9b24567f1ca9a0e928ebb4db18dd7a26bdb915bbebe49ba9b632bc2135a34dceeb22ef172b8daa0ec35fa0effb0f7eb7c2d4775f25b4567bc70bb995c684eee161a59416df159fc7aad62abbae7d71b58a939d))))))
(br 156
(br 94
(pk 6 13 0x1dc5ea9596519083ad5fbfb747e14240aff68fc6dd964f4c45179d1f02b7786b6a6b5fc3c4edd5)
(br 82
(pk 5 11 0xee65fab731aa0a25d65709b67dbea64b90a095dc2bf86d58e93)
(br 110
(pk 4 11 0x1ff5a322aedaeff17741c56d66214a0a3)
(pk 7 21 0xf56c6e45826aa1c4a2b4bbdc5d96e2d2bb0f7f9243864eff243190f530ae9d80f5b6d18f624dbbd599d1160884bfc73d9596d53471a0ed87115dacab8277c56ebbb2c6aa90f5b465d92eb6f8b24e8241b6dfc3c56438597a2eff26eea8c8838ac521f764a2a269762d6c35d54c5bef45a29dafc1ed3cdbf3a751b595dbe29477eb7062dd06257f6d5b931f))))
(br 162
(br 110
(pk 5 11 0x6b2c98bd776b15a4dfcf5076b1a3db5a933e2d)
(br 93
(pk 5 12 0xdac4ec58256c82b7d6fd1b7c627126d6d1bbcae32df8563012ae8d23f57d)
(br 120
(br 82
(pk 5 12 0x24358b6b0bf88adbb0b6bb8f5baf1860c69)
(br 86
(pk 6 14 0xaef1169ab6d51979c49b158dd3fc0ccb7f846e43e9135b4369e746428283a4b74e5bb80cf4ae7c69)
(pk 7 19 0x368f6eef026a90f825522e4652fdbbc4c3abcd2495edb75b4576582318d256edfd21ea161ebc84ce38b2e5d8b4aede2d6ae0ba48da8ae1b08a6b5956544ecbb2d34efedafc7a577a63b58b495d8b7e003778bd5337c5ba7f088e2d62c5d089b5aa4156b2b9f99686cdd8d2d92522eb4b762c5afc1f8c69201dba0868b4698edd6d2b77)))
(pk 6 13 0x9af509975b4200ccb2dd0efe538dcf8458d8ca61f65521b1a8cae5c9f8114af89762dbe570ded))))
(br 159
(pk 7 16 0x166e4ad62c429d0a0709eb925341b54ed962d882a82336e02ed4cb0ddaec854eebbf12b465a0ea2c40f849b851d4c3e842b8751b74e85aadf084feaa319048ec6c1568c4c29965a6d3238757)
(br 141
(pk 7 15 0xb73141d8b778bb74491f05bbedc5add0ac5c29ded26b0dbdb90dc2bdda16851dbd6e989aee4d6f76c10aeef1bed234ae4aad7b4aa3282b7b7454b91ecb0aef4cb41d6f05245701870e3d85acef7a3cda2b15ba87)
(br 101
(pk 6 15 0x5586c785187777f0b6c2e0965590515bb10b690dbd6b54d6c87b74141853e416b4214690ed)
(br 68
(pk 4 12 0xf4c42a0b5bb8ac78b5066b2eb7)
(br 89
(pk 7 11 0x2b5b1b491859f2da74b6250d5645caf6b3ead3d27ea355749d4a970768c4a563fa0e9a57546a2f25ac0671bd38b210f0942b64ee301a763b5a09feb48e2b1ce2f53b5e59aec5db04a437f274fcd15)
(br 73
(pk 4 7 0x175dc214f53ce56846db09fb690b8b)
(br 177
(pk 4 7 0xab16b4fe9d0dd88d2ada8ed67c3ff45)
(pk 7 16 0x255561a8fe988ac62c884d929b6b74365d2aeb68282ce5b6a1a352393c868d7ad32fd7f29c4a0e96a5653d6ec473a7bde5c6ad1ce58542997e9f1890b8d251c8cd8a565eb4cbf45bf455b68bf5a1cb65f31f7529e978eeca3e9c822b76016ff6d764a13ce1318f009a5f2ada5af1b1088e39cb0a997eb59f092163eefe8a030851b10a41918630d0be8bb5e2cad)))))))))))))
(br 102
(br 80
(br 156
(pk 7 17 0x1baa71655e75a8df5964e18e3827bb76037d88d7d54fcda9d3c1a8f8ac79bef4ba0bdde2bf455126d07ef17e1e7976fd05262807bbd3d63af5484eec7c1ba4eeda6b71724d633fe184f592986b184ff67afc7c0392eb6fed097cfe377db28d5fb15b2c7aa931ea4dfc52a82d3a4c940acec0a43bf65f5b4af5526d625c30d79d)
(br 174
(pk 7 18 0xda6c24f00db6d71f68365dd249ef7431bbe1d5a88c41326b8d334fe383f7baf8e57c324b0c135a8daf19ac37fa3cac27895fd6aa4c7f54d45522ee32b427ac4a03683d795eec567b71aa75a0c35ccc41d3b8e4c5)
(br 155
(pk 4 7 0x7eddf56335d4adeef)
(br 110
(pk 6 15 0x15aec660d55477be13549886b8d6551d98ef84fc46fe1bd2b64e0aebc696b9554e787b55c3ef788561354bddd9886bbf2a61ae83ab81d8b8acfcdc3f0dc7043d95a793)
(br 111
(pk 5 12 0x144ca6fe34a08feef1a506dc86c82f08a27519a5149a0e18b98752e30f)
(br 112
(pk 0 0 0x0)
(br 120
(br 166
(pk 6 14 0x1be7eb559336e83a4769a956ad646626dff4f667e237437d8c657ac85e9e2dc9eddafdff367d41567ff775074713430dc43f1a9)
(pk 7 20 0xd98aa7751cca836fd395ea991dba1a6ac26c17c37dd28435eda56f1dbadbde23b16fc031b52537d4d4fdd6aa646a6ea183c9cd33d6684bc5a8fe17535d2d7ca8ddef2b375e2c33746efd435abf6bdde861b8834d44da8aa6696d4ab13d0ebc63144353c17c8692691065a7d0637886bcd90e157f6472b90c3426d7c72bb7fc44199e948627b690c4dbfe9f))
(pk 0 0 0x0))))))))
(br 91
(pk 5 11 0x13ab78bbbd5c57a545d65ab67fbf4c421aa5ed5cc4ec5)
(br 156
(br 136
(pk 4 11 0x1b53b2475943c5b92d8dfe8e9a1285c3)
(br 82
(pk 5 9 0x1de01c5ddcc377ef17eb41cdaeef4bb2a71c5e3f1bf715fbaa1bbd3bb6909eb25)
(br 85
(pk 7 14 0x3ea3b3e715b3c283525b45657f63e2bdbfea0e0eebdbfa6a977dd866b57721caefd94162b9daa01c05264901c3d045d65c87b7c767f01abf5c9ebdf88ac3b7fa8859dab1c49fa7f25)
(br 94
(pk 5 11 0xee8e047c67faa9b3186bbc13c0ddb3cfe9d1f438af2d5)
(br 88
(pk 5 8 0x1fa39dee4761efcd835f5df5449f554c49507)
(br 103
(pk 6 12 0x7ff4334fbb538fbd828f17f7eb95d33b54131f4e83d267fac9417229ced57a568341)
(pk 7 18 0x3fc4a376f815c9288ef9243eb0992fd3805fd5a78ddb57214eef1bb965ec89f9985920bccea777bfc4c7e212f98a1ea8693dacb7404527e7ce51f61d6354fda7ce6d490afd94348fab6a496784db3b6d4ff590884c87aadf7f01aa75fc13a76ac7bd5bea143fad3b2eda6131fd3a132ec2f5b5497d)))))))
(br 174
(br 136
(pk 2 2 0x5b85)
(br 110
(pk 6 14 0x1860ebdd3aaef8abe8988ef5e2c4e57aa7b552bc5f1ac8715fb5d7ea97187b3b6356bc371c13d0d67fed53eb64b1ab8c08f61590f6b95d1d86f9c3a43a793)
(br 155
(pk 2 2 0x2a5ab)
(br 111
(pk 4 13 0x2ed2a1bcbe83f50aa6a91709b8cad)
(pk 7 17 0x7b08ad442b3178657f60ededbfab01f748451476ad2b0b0fd885a7ab511bb0ab89c921653280fab3dbfc69653b179ed46d40856a28e0abaf4f66837e7b493f0ce03d798e186d1cdac315c693b6fac89b356fabc872407d5dd8daff8410c96197acca9fd4fedbe42860f390e0c9209ad4f6134721c16839586efeaa9aa93)))))
(br 155
(pk 5 8 0x93d41eb18ad073f8eff17335656e49adc27adb4f5a9)
(br 195
(br 120
(br 166
(pk 6 16 0x339a4f7783cf97636d2c69b2a69d3b8f567fe8d333bbfcdfb54883f9b2182fc47cbf55226989cb41ea2c4ca9177b9ba19d2a17d77a1f613b51dc86bfd54e18579feadefd67d9)
(pk 7 13 0xfd25095e34cafa004fe8bd7a4bbc31dd0aee2eef1eb7f686108e97fbbcef72cdd0aef33924911643a0cd26f399b2972c5b756116b74d77845bbc4c6ef63f44c54935ba84067a690ed085daff6255de254fc3eb8eadffe89e983492eb7d0f73756ef6d45f3bf4dd689d9))
(pk 6 12 0x2cb298a52ac33bd3417d5361a78baa435dc6131ee78b9a6a35e7a34a0d6354d7604fc22ea45))
(br 110
(br 159
(pk 4 6 0x556b04e90deb55c331)
(br 180
(pk 5 11 0x6976830d083775e7f54cbb7a34aa79e15deaa6349b86c09fa0f5fb)
(br 111
(pk 5 13 0xae2ec30743d06b186b5e3bac79ff5104373de8d27f41a66b9edd8b99905ffb)
(br 120
(pk 5 10 0xf569f63e6603527df884f3c7b5e570d7e5784deeec63dceb4ee137bbb4181)
(br 185
(pk 4 8 0x6790d2a93c3311f90d5c2b9bed)
(pk 7 15 0xef3e1e027e678e87c3d0cef410795c2a57f5f760ac1b158a6e7d36962767f7317782933f45c33f5fbba0ed19b3c5cef7720dd99ccd7c3f6069f59a09060c5c7c673ad7e923e3a05d69f63e047b0ea88780a0caa19df9e0ac53e863779f9060c3c072720fb86a3dfa92ef33c748667c183fea571a8ef261e7a639f77f5))))))
(br 111
(pk 6 15 0x211070ee486cadc349f90e291f3835655a5fe69b2a68468a7869424be28fa85df6e4d2695c3afff50a556f644f41c317f6e30f)
(br 120
(br 166
(pk 7 17 0x3d6d6e80be34fa9a95173ebbe48769aef1a87dd7804edd6ffa951ebbda95bfba6e99c95ba1872c0435b4198e96e86ee5b435df5fe8584dfa9f993eafd2bf713089ddde372dac3a93d80aa63777b8de6c3318789faa9ee54c23bee893e8985da8b96df40ec127eef6d1367faa9661fa6fa57ef644958ebc2e6de49f898b1aa6efaf1a435e6fdc7)
(br 69
(pk 7 19 0x1ea67510d8cf911bad66aef03fd1b8af0c2bda23dbbd6553ad56436541a3bfea9a1ba505f491580c9a26faef11590d348fd354437161a49e1aaeee41cda6d9577f6059f61d487dbacf51df)
(br 103
(pk 5 13 0x84cedd533f3bcad633bd862b04f9a83a4958696febbebcef349ebff6df)
(br 182
(pk 6 10 0x7addaf021dcd7faef15c0626a910fab21ea75aaa4f87e34fa09ee8ec1deeed2b94ed2accafb)
(pk 7 14 0x19edd09aa47a86559d80610b3c6933b913d6b80fd3e774200dcb3d77b0d53927ac354d5c690d234dd3f644f6137469494dfaa886aa61a534fd9d8fd895a93f10fa7dde0d00dde843ffa05f85539234a0c57eed4086cf43a4fa574d1f7f8986ffa37619fa6e5ee661df75441a7567ecec6921cbeb46fba7)))))
(pk 0 0 0x0))))))))))
(br 156
(br 91
(pk 3 5 0x20ec32914cb)
(br 92
(pk 6 15 0x46250b8f84bf5519218d51dba698d5886bf774185cb70abf7741db2b99e3e25c3d6da0b)
(br 80
(br 136
(pk 5 12 0x10e094947f44a0ff4efbe203db14078748b04996fe12377956c4d44ab1f88d7e576d)
(br 112
(pk 5 8 0x1fc641b659e1ea4fb21281eecbb049fc4a3c081fadad310ebb09a75874f6c4637179f)
(br 98
(br 110
(pk 5 12 0x1e98bae5716d86933a2f58cb1897c7b11b6323d6bfb16cfd608b9751f8a09de5629)
(br 174
(pk 6 11 0xd661c27a94c5536f97118075951d623622b61bf877ba2ca6bfa38ac4392ed39351d6545ff59ad88c70fd8cb7b11c56ef3b6b6501eadb)
(pk 7 18 0x14e1ab2629a9106a27b7505f38caa8bc6445e0777894ff761e1e377e88702fbc4c7da789eef05ff9d18f6abe8245c3ec63698878251a8ac62592048b3182ff8d3cba04b2efb763758821e4ba929eaadff638ef4d6bd528edfc33d86841cb4a446a0c644769117bb61d514b755cf69aaeb2994cecf12fa4979fc0d01ccea98ae4865fa925761a1eadb)))
(br 95
(pk 0 0 0x0)
(br 88
(pk 6 16 0xf4c4ae910ef21d57797e875f38a45f58630a77d633d1da0e622f2b82efe0383f87563f1f407d31d714dd8ca65eaac889ebb609745f4eb558d57df1159e22b6fb1cf19)
(pk 7 16 0x4598a38532eaba57b7478c8feb09d3bc3198afd14856c424aaf8be715fa639e274ac45811af7cb24bd2110ff1f4f133e499b108fe257bc7bfd252b13a4a3b1013e29770f5db19853a75de1d3fcba779fc4cd30ea75de7faff6d9879e8c502baa6b5515e78a45008b584fd238ed862b63545b76302916dab8171bc73118b0caf6c3f5c1))))))
(br 82
(br 155
(pk 4 7 0x2ecdac3778f8509eb)
(br 112
(pk 0 0 0x0)
(br 94
(pk 5 9 0x296cff1c5bee2fe9de7faca39962e1fe89d5)
(br 95
(pk 5 12 0x19c44d439ecceb0d714803eb1f8ad25bfe82e8d0d71ba0e286e575b831f)
(br 85
(pk 5 12 0x176ee33563b591d5321f3d05e8a1458b41525dfd317e57)
(pk 7 14 0x1de23b3f691dfda1c1bbea2f2e3e61c6c1d683816fc5fcd5b85d6187b6d5bf1fdab5c8fe77ffc39df5df67735898c3f8b99bf658987fa61dde3bfd1456838dc6848807eddefaa6a1ea0e33edb48a7b0f0afd9c1f94048afbbbd93bf83b645debcee19cededad130df4dbe246cdd8c5be9a363d5))))))
(br 101
(pk 7 20 0x495bd6ee65a3c18095748ef453ba6db1faa0bb7d2776b0cbabea4a1c191f6d0f5b3116081234bd2d6148b8a3e82aee18320bea3d68a283c9aadf188e8d1876d3e20921c0d9ac9b2bab71c5be1db480dc9b5b048ecc8bfe759c519d5b7f8f2465c190e2cc71715875452dd317e93)
(br 136
(pk 6 10 0x3f897b98a39e2da03bb97218d864baf4f8b6c91408d52f3a30a964dd9240117f69d34c56f6c2bf)
(br 84
(pk 7 21 0x3d2026eed4eae94f6fd5b9cb29d6e8e32b54f2ba09f9c72e6bf2dade4cc4c0c52f996f11a069870d4f0b2038bdae1ddf7624dadbfda3e3f771ba485d88a450c43e2350f31cf6d15ee18143df92eb)
(br 88
(br 98
(pk 7 14 0x230be805f75ce5c9330c62bf616952913db6a7127d4fbb3d976cfaf54ee84917ad53cebb77d9b5de47764904e1c4a2d58d53dde257f0a197ea69fd54924bb6ddeec658eb93ccb2a9185f93ec42754be2ed16de5aaf5adf574567f8eb)
(pk 7 15 0x1ec52627a594cdac6a5c073fdb16d27de7bb8ef09db67a1c15db02bf63e28bae05223c7d1598b5db3cde7f5ada83d534c52eeb2da63be16b9eb633fe7f114bbeb1d09775db6f9adbf749ad548d4d7b5f3d741073fdb1f26bbea291d532dba93770b))
(br 112
(pk 6 17 0x30e87f5dd18339752487f69d5d8135780e3f80e3fd2e2206c5e1c17ccb3976e9ac6a14f24e5997649a6f3a8a9ecdded12bf36b4c3c8708b6d5bd3bba3db01287c3)
(br 98
(br 110
(pk 6 17 0x9935c17cd65e77ad7b04d51fe2d6ffa2a988b5edbfef7d764aa6438ac678b419c9eb4877bf5b6ae183adaef8c94629)
(br 85
(pk 6 14 0x23b2e989d6987845fa03d7b45b3ed92467c76e889eb3ccc0415ce80c5f7719c5e5ae5a7aff6230f72487f58b6ac07af6f95e2a643d7b7cec07d31754ddd5)
(br 155
(pk 4 5 0xa75aed58a4ca290e8f)
(br 95
(pk 7 14 0x196eb56bebd9f38b47f6720f4e281adc97cc5806cabc5df626bc4eed90713d76b3eed5184f35e709b492ef9622d8b5b80e55098655527d88c266729deecdd976a74bab692fe313a7aaa4aeed7dd66229)
(br 120
(br 103
(pk 6 14 0x76f613fddd8f56ef7245a0b778174e2de8b56bb9d1ec1211922db6fe0f7b5d8b7287fbb5b024fe667fb233b245a4bce74c68caf59089dface13a1034a549f76edf2b)
(br 154
(pk 7 13 0x24eca0105abf29b3c096b332304da6c921f0fe8cfaf098e5ab4236e4ebb969ba2b13cc9cad06afef9cce49c04c59de13315b85daebbd7a33b1915dadcc518bb9d6566ee2b2f04dac22bb252893ec876adfe9d46eececa2ba7)
(pk 7 13 0x242c1746ee0b0488ddc16fe040141804a94c4cd3cb2d30129dde32d706910d58264b277f1fd8ce8053a64e0884cb4e45fccc83330c6499da7354a83098ccb773bf7d93a02ca7f54bbcd621c169d77b56a9bfb0e6981c7487798c98cef7f0bcc489dea8c178ec0eeff4f11fedea677d5b38f96ce1322702dbaefaba7bb)))
(pk 7 14 0x2698fb0f574b7f396c6294a4a661c3cc56e9715b9fc40d96c5865db09b4bae589ea718a5d32d35ec8e974cb7b3c529a52af2c40c1231c5935cb187ae8254ec6ab6ff245387abab69a629e3392c6aee87))))))
(br 94
(pk 7 15 0x3c1e562ec28c9fc247c0aa60266b3cfe3f95ba3bc768befe3d0f3fa6f73d144c020bafecf68b11179dcac7f3368bd306e56b380876fe77ca333fbbb2db85666079d05d0884c5a23b70bb6dd5)
(br 95
(pk 5 11 0x21e5d14eb1dfd2ab69168efe731158bdb41c5)
(pk 7 19 0xab76234f3114b7cb76b7b26e1b7debe714988f73c55f45a2f6cae8d2ee2e8c5439989edd01d9243a38a758bbba0e0cfc64d5142967be59884db4d251c7f47ee1e04921c4d2ea759cff5d337bf51ddc5b6553f060f552b034be3190ed610ebbaafe2515b7c5fb8f8f056fe116f876c8b0c4be81b8d22523f114fa3b9a56f0f58be9)))))))))))))
(br 174
(br 91
(pk 0 0 0x0)
(br 92
(pk 6 13 0x20bf425b3f86c7cb6c7d8630a4f689342663e65b45586e30bb0d1e9c31376192eb)
(br 136
(pk 2 2 0x5b85)
(br 94
(pk 7 18 0x77dd0a4214656581382b688b6ea3daefad9ab0a2b51172acf64836b51d81416e8f535ab017fc20bbdc2d979fc5c77eaadc63dd2aec7da71c2f2dfc04422feff88d1c76cf6e0fede5b56d3015b9222db7d14559fd345d5a275f543a93)
(br 110
(br 112
(pk 0 0 0x0)
(br 182
(pk 6 16 0xddeda90925e9595761bdf60aff4c19032d2856c83b4f60c41fba089b7c79b84939fd048704c37defea8ce3b01c5db4ae7f3dad5be7fd6e3626198bd463597b7d6a3ba9)
(br 84
(pk 6 13 0x1e91f591687c5b1cf1315c8fb6aceb2382f6af6da7fac5a63be13718e337a92c8ba3)
(pk 7 19 0x316f843f4f48e24db161fb0ac4caf55c60b4fb2b84d44cf5aaa1c03fe63492bdad0b0fd3e3e8b44915622bfdda57412376b2b55fd80f56d83d1717988eeba73a58609f115d520ef65554fc457be6f9d715bc48c4c1d2b80e29526166377d561b7fdf88ac2e43a31571bf02f3a1158562603d5ee556ba9))))
(br 84
(pk 7 18 0x61a38ae83e312a4eb159acc58d5a3d51db758b19df23317537662cc3b56ae8ace5d7993be715f74716ad9aeabe98adc0be1fd5147afd6df196efb0136f9771eb1dadec36eabbf01d7f4adaf2ba38ed9d09c1dadd1d9fd80f544a83b616f68960d5d931f)
(br 159
(pk 6 12 0xf65baca6ba32ba8b74da596589426436a1250a37ef4a4edf5875dc6b56fd4d880ca1e1331beb12fd4590db8c6e56b2ebc6a0975aa9f)
(br 74
(pk 6 18 0x6e86d3f59eb5b4ad5bb0a0c86b88c461add87176e9899c599cb77f6df02e9d986ad6d09b7c073c4b9d6ad94e912f86325356cccf486d87651346da43dbc2494a86cc60ebc69aa93)
(br 98
(br 141
(pk 6 11 0x356d3bb510dd50dd456f0dea6c6a93da7798fb0a956a0dd5316e8a8ee2eda5747bb0da8887161d6293c3)
(br 162
(br 120
(br 101
(pk 5 9 0x84760242b1c2ef18476ce47173d23dbbc70e6a504daa9cd4a2e76fec3)
(br 86
(pk 6 14 0x4330da52fac4e2bb25099b6dbd7b16b213d0fab22a2d3c45a79b53998c8ee67ce391f45c45795a9edd1d82ddd5bc2efab51)
(br 80
(pk 5 8 0xb692848e27be76ead7d0ff98df3e19a956dde4f6ea3c9bb)
(pk 7 16 0x18b3fde206eec5c70e169cb515d8cb0ed60ba75d1c5a318a06955aebb4d6bd96cc6a5466b3960474e9f177812b7ddabf4c3a4aba3b0c60b43740d7486313d27c4651822a2d70db85e3b6ad4588122d219386077099d78b63b3846592d396d65a8132945acba07b426b96b588dcb35ae9198bce31976c0ca2d52b22b517851e4917cad169fe76cb7f))))
(pk 6 11 0xc4636eee1793186d6c115951191ee5f51191b3d955bda61d455319153322f950a94646c17f376c541b0ce1119c361121c5c5472fed7f16d1b033319a7))
(pk 7 15 0x33a10b6ee77ebfc4ad2bf8cdad562e5712ad765db2929885da569d38ff3fdde46cdb55c5abf45cbcad0b95625513b1a53fc95d996d38f5e0ecb65e584b4be8b9fe5e585f4b6edd57)))
(br 112
(pk 5 10 0x46b52b56e33439eacadcff0ad866677dc625)
(br 104
(pk 5 12 0x5db5baae545bd21751dbb5e556e8b8cfb6fc20b8bc4aff6ebdd56fade545b15b83)
(br 86
(pk 7 15 0xdf71eb0fe2eff511fdab2b8ed45de95f625aa330cc86322dab6e7a576bf192017f8f95a66af1783b19f4adf603b7f74aa926f2c64aecc61d5a896541164321ea98895fc3adf6a96fd615b)
(br 106
(br 141
(pk 5 11 0x95f18f6ee37786c5ea9de51d6041db5657c3dd)
(br 162
(pk 7 14 0x255ab0264d715c59871fdfeeffab563fbbedd78922aef8e621f377c5645d5cdd0aed0b91c3324722b57f0fff5336d959a0c6da676c47176d33117d5d9291af0f8babfa6dc6eab91de8138ec5c2eafe96d021f3fa439895a5e6e990cd905f5e7f5bb70c8e8b71e580a6b7752daeb)
(pk 6 12 0x4a2d5b779ab77a54ddbb36da84d0932e637fdb8bab856aac04ce25172d9dd7ad23dddd31fc5c4aca12eebbc37a5176d5db168b9ba2dd26cb76d6e80b5646ffaf2f)))
(pk 0 0 0x0))))))))))))))
(br 120
(br 101
(br 171
(br 88
(pk 5 11 0x65ddb2aa71de96e849bb5ae1c765dc16ebf21d085)
(br 95
(pk 3 5 0x108dd842fa59ff)
(pk 7 15 0x10f2a4f6ea0b5a0c2541a90deede141f388526885dde921cd7fa0e0ab553bff26f0e5cf492f48550565723f1c295d175ac2eece5a8b93dadba32d064185379d916ecad746597f47e83433526ad64f6e857be920fddfc5b7a4d2d45989fc27a483a1fb9723f0f21fd718fa7849ddc61e2797254fc096ebdc22e017b5bee15fc4ac7673b)))
(br 154
(pk 6 11 0x890727f52a4ac2eece7a85df28fc08fa56f8b75dd0bf82ed255942a82eeaf6bb7)
(br 98
(pk 7 14 0x54a3a9c8429ce959698dd1c0be1fd4191e9c950ca6b910223e1d0456710c195da710a3e1c57f0b4b2a1c38d24a10a832169814a9d9242e1fb3d05fdaa53c43db812b2df54f8a0869e1fd54b8c76357655f1d9c377d17af02a9f6505343ba96f8d2085c3bb)
(br 166
(pk 6 12 0x170a25614d473cda093c6d795e3b7afaef806a484cb6ebea072a4b49dd1cf4542ce472a5ee19a856d49a8e54a6c36e5490b8c3428105db7daa4ab71c14d268ad9)
(br 177
(pk 6 12 0x1523b8ff6ca9a49d09edbe20d0a6fb6fda9ecfe9affa7af1276554bba6b8c8e954d841e84683c84683c3493e5fb902da11e0abd354d41a177f6df3b)
(pk 7 17 0x1ab0124e14df2e0a15511f1a1faf6d09ae181548ec7cc3b0d5e1f82628e83bb8ee32c32e3b20c77a2a1f6ce0f20a0e0a2f4e3bf6869a6eb0c87774d71a38cb7a0122aff2b55335e2efec04f63e95018aff6762a5dfd9ba559fb58454c915fc57b8dbe3506843746a0c4d4890dde10befd2a44235b7d809d814318d053e07d3))))))
(br 68
(br 86
(pk 5 9 0x37410d97ea2613ceb84fb6eeb15866f1f45)
(br 110
(pk 6 17 0x7b013306abac0ccedfa037db6c0d8b5808794bb5d6db5d3eb5a398b7c5fb91dddb4c316bbdd91f0354e08df8e56177a7ab6c4e0d176d33bb75aa9bd27741c0d0719f7e2a9)
(pk 7 18 0x2eceb5e2c58f863657a70d8713c7a6495c7f665986b1a0e9a7a576122beee330eef0ae397263ddc619c5d63ee92d76e2620bb9dd9d941be90afa0a8ad2506dcc519dd5d158f86b5d485687)))
(br 177
(br 166
(br 80
(pk 6 12 0x1ec3bfc4f19ab7f6912184c3bdad9fedbe353d04234d09eb6f851b85fbd1cc9c26df677e26eba9)
(br 190
(pk 6 12 0x163c4a9eb5eef7e190fe0eb33f6df3d416b7b14077e8a2e9a3f0baccc146fb48905ed35be24d7bf095aff6918e0ffd806b182c24fe1e2272e47058266f7)
(pk 7 14 0x3b108b42bce9cc6f56984fcf0aee829a0a821eee5fec23ee16a443060584c53dc73d71a384c8c1604cc7ab7c8c179e0a9593fb09826df3b1ea5e6ff78cbf1ac5e2d197e0ddffa6ff18e14a8c161768cab1bf0fee7a331e0908577a919e018c808660abfdaa40b427eaf13117fd778067b5e32763145f09abc072fb767)))
(br 182
(pk 7 14 0x7b1f83217d47f81ed54e42465f8b0bbda6a0399dfe951f2548c2e8ce265e1fa7af08758bd939f0ff3d55e74d61f67b8eee6d41bba08a0332736a6a4d4f52f77fb32c843c7d2a7bff01fea4254bd8ba3470d7721da6d4716bfd200d27)
(br 190
(pk 7 15 0x3d6534a89e09c698dd475bbe2c0d7741fb38c1fd16c9d2a4d7ca77f4a0f163c16018eece1eb386fb4d71ebbfd80c668efc524e37c78fe4932a37e3fec41fb6fbffb87c923fedbf1c8e7782ccc9577e79ffa2e49c5af)
(br 162
(pk 7 16 0x12af44ae945648b45993922d16da2b019fe92cf11db8acbe10b99aba118bd89d8b4d58dfa7bb90c3f213fb6ebc582b8406ee67b2d7f9b054867e0c0bc03c9b1d98e945615bf0572a2f6aebc7fee28fc2bd2922277f8bc3c7fd4758e09090c1bba09714a28fb459085773d4ecb18b428cff1f44a9eaef1786ddb504679c6fa511eac06ee5e33f5)
(pk 6 13 0x71f9b05bbd484c25faa38f48dac4c647a95c58175b458ac062f19cf08dac4dbe151dfe23b5128bebc151e09f)))))
(br 180
(br 110
(pk 7 12 0x2b5785cfea98be3231773d77c9c1f6baa42776177ebbddc268e3c574e7e4777418c4ac5da1318e2e3462fc87681697ed168348f8bbfbec33b3c33a51ebd4e7f76413e321df0c645b05e90a44c7daa4a98981)
(br 162
(br 86
(pk 6 14 0x26aee2f6e62935ecf1681109773bbf9872e044db5ec589b6afe749f5f8f9dd9e927a622dd5893644f08dd24524570aa603)
(br 74
(pk 3 5 0x1fd8b951977)
(pk 7 19 0xbbb7618b4f71609f5ec5aefc43632753a68bdfe95aff45ac3312e62c6b7a12af1716a56ed4efefc3f32dbaaf488c56e281b2bf6ef7bb1960d9757818415f98c9e9a2ea968b619069c5afe81ed02f9ea382faf4db7153e2eda2dbcb62da59218d951d0435a6a0553dbba67feb5690c609e9beeb1353c52d7c7bb7e1f3f5dc234d29cb776506b3c3cb2d265c95dbbc203)))
(br 166
(pk 7 16 0x718aff5bb08d5bf1e5a9df3aa667b2d07dcf5ab0da78fd06ee3f04329539d222dc619f686b8d2b5e161f008debc771c38f2b58f1ac7e2c7c629a0ce2e3dd2a071dd198dbbf83ce6bb74182d2bb4d64abf8da907f16d71ee4f131e8136df5baa90b1784d7c6421f1ddce34702d06daa90f09bbc2ce03)
(pk 7 13 0xd63626bb586d484c158be980c42c9cce0b2ac4fea03758d906eee313472ac669c1fbbeb1b316e8fea21b52172b4ce2632041a7521387587bba177fb56f6bd9f0ca80189abcbc02d2b9e922b860c156984e38c9f))))
(br 162
(br 86
(br 110
(pk 4 8 0x5aefee78ad076d41)
(br 158
(pk 3 4 0xaf16a19e92b)
(pk 7 17 0x14e47e95a1e629233ad090c1e44efa89f637a47d4cfe9eb6bbd5d172f1915c38b1ad3533b734a8221c21e67e8bb4aa48ae1411b9e91a17e11dbab53ce7a4f1ea461b85e901513b0cedac3b74d2ca8ac8e11b8469ed2a17e5e0c9d051aba559fd3c6ed2ac6a2fde9a7af00abcfedd0220334cb3d266aee9524ef2b8406153316122e897c24d953175fdff7)))
(br 200
(br 182
(pk 6 10 0xd1f3685c7eddba33c74a4b77bcb76e8f9b5ba1b765e9abbc2127bcaf3bbb3fd187deeec42351da0e83b4cf1bb4aff0dc76f56acbc5)
(br 110
(pk 7 16 0x916956bab8889fe5a5dcbd9c267a4a719d23e2efa608b56ff09bf9fecc2d2bb09fada0ba6e76773f8fed599b1569e95aa22ec2eaba9267e85d5a3b1d21a6d5fb76d2978b69ad33f476ee2b4126be4f5e4102f0275ae17423e95b6d0717411515c5f15e118e252c71db1061a38dc55a57704b3847c7dcf)
(pk 7 22 0x9a80da4dba68bbbda6f6bd521368b654d40ec4edaa59eaf3877b458bc76ce7fb6281db6ef705a26af15f6d35df2c1db576de6d24bf4d690ff6e7ab7476f523762b0449add0d24759b74c56133e134ff6c2e2f3648d030b8acf4ac6488eeddbb247fea5ba6854cb1702a65db69648f87cadba7a4e586bf50792a98ba1397762b1f1a823f99c507b8f)))
(br 110
(pk 7 19 0x7a45a52187e91d395f46e82ee5e41a73f8845c6e7fac15deb7c4bc26ee7f189fc76ee13cf010bdffb8b022f3c371c3fad7427619992a91678fb4a67a1f8bbfa2e19ccc86eff45c58d9a6b9dff2c2fde9cff0d9fc2e82c9fb9d81561877a4c76d9ecebb1763a74da5f1f477facf69576fddc76d597d78f48b4fc36da0e8257989ded)
(br 82
(pk 7 12 0x374d6b316122e026dab7e8beb1a660495e14e38c606ddc93d7f8b9ea39ee7b38cdba867f1baef5e043b24c65e6d21dd7a446d6b678259c5fb8ef5e6bc596e3f8dd886623d3121b162f6f5d048adbb261)
(br 74
(pk 5 14 0x1dea7cf8e3b17416e94e3b7e124fd4f1e56dccdb47f1753f705a3b196ec2eedb8b)
(br 104
(pk 6 12 0x32742a9aa2cb8242d579cb09ec34a547af6582ecaa9adb6b318c8ba8f040f4722c122fe9bb)
(br 84
(pk 5 11 0x2a4f9ebd8b3d538f4c3ad753dd8d17af62c1231bf)
(br 88
(pk 7 12 0x41dcb3329de9f8a562c3aec8bf7d4332316bfa74d71f064feb4b45a8188d5971135e3834ebc267f1d7c5f5ab4bf922bfd168c99a11d8a998c21f878bb40c31815d6b993e21879aefd6eb80462d5e7f19645b7d7e629e1728522334f77d7c7bb)
(br 98
(pk 7 16 0xc88246476ce913f92631db162f6d1d723f9c6d62fd618ae9993cbc5a8e25e79318bdb722336e47279fdb45fbd9c23c354b59f3b31922cb046dd17aed7b1724929e5b8fe24d45c2e9a9232456ec3faedb758bc926b6ac76d28bb92268f163034764e7f92156daf0e5b162d18d9d385dbabb6d539183117676d2fc5a391d3509e9ab4b24bb6d781)
(pk 7 14 0x244d290c134db76e9f3167fd78b9ba3e2643fa8176df4d78102acb6c8d9e0205d68ba07b4cd35bb0ab548a87f5bbb7d6bc04ec1fe6a2ac6347bb4924b3c43f48cf893e8b6d6468fbcb4919c5fb707c5e818637cede74d51da559afe91b7c5979119))))))))))
(br 154
(br 89
(pk 7 14 0x3e1abf9aed721020fa76d082c9d3ce03128feca7e8c1fe4bd30a9c3cffd7719ebeb4ef34afaad71e1db22fe7a91db43e54622d1d9572941162d02d0e8c77b169e7b90b423b5294253179162d4795f59c1787e55de663bb84540068f5d12e3addda2cf6546753bf1fa1773f917d5ea768b42030bff)
(br 201
(pk 5 10 0x3fc6bb97788ccc066b257a476ee234d1697b1)
(br 93
(pk 7 16 0x34ccbcfeff128fd94fe87ad199ff49b1cb7719d6ba69fdab3319c672a1e9aef2af2fdc8e592918cc54063575c5ac2eb2f83a45aeced319c4445979797ee4ff4a9287f7e668ebc3b91ca50a896bd9653b16ff1fa334a02ef653bdabaf213369406230f4a5169eace5e15fa42fef9e3bb49b1285f482f48adb5ba0f3fb56dbdc06af233b)
(br 97
(br 72
(pk 5 13 0xe58f9985612ba3fc8c2245b4ce586f68f854cc8e33817facd7af)
(pk 7 14 0x1f653fb693c2f12bae82ee15a677a09cb770bd69086a08577d26c4f0d1680b75bf2dcb2165538f91a393d04547a45a0b8768fe09368bce02eb597b9dc0abfbfc1390e280c4f6d413fdd687858041eff5aece05bfbf016422b72f4c701e2b727e1af4809c458630158cfeb5db42c87148e1506df8b486cecb5a02ae25e173c013f86d95a7b5d6f7af))
(pk 3 5 0x771dcec7bfcff2d)))))
(br 110
(pk 6 12 0xb31471a604edb77e86f5203c342fd6b15a08b47a3d0e7898a954ebdf8c37a1f90eefe89aa4c31b97d78c9da63ecf5498d79250751678980c1d8b8062d13fa81)
(br 182
(br 200
(pk 6 15 0xcaeedd19c4c0e904e6742709d481662f45db299fd516b6ea698898673fa273151a937c68f1b4c20f136fb6952236b1341ccbb7026a969b27860c956b8e7c21133ff5)
(pk 7 16 0xbb62d4e232ed9e3f09ea4cf007f6ec7c1e431fa71d99fba214abf8fc73d778ddcb768f350fa8528f2d44bb672eccf0bfcb4b3da50b83a6ecec338baec78fd389aa41f4332e9bb8671da68b8f2ecf956ff132faf))
(br 190
(pk 7 16 0x11c7c2e3e1eef7a6adaf76bc1ff5330fed5d7a08f7ba88687ff535dd45bb5c5c61fc68ac5df57a411a546faa3acd586d47b8fabbddb38154915bd2fe678f5e15d170dca77fadd80c787f8e83336b3eff13)
(br 158
(pk 7 13 0x2a78c2acff5e15bea4abf92ad5bff1626df374cc201b3f89fa470859e8a926bbeacb0ca80bf5938bd6ba0c4c04fd23875657e942bde84dfe11102c5daa5bf087ad215d301805d7bf8dc64b7196cbeb3dac7ad76e2b0189a0c7)
(br 166
(br 171
(pk 7 14 0x17879afe71fdab2ac7786fdf9c7f2ac7ff9c7adebc3b0062acfe3fbf04e473300ed70ff343388be686a38ffafa3f8069afaa549e3cb623f878bdb8e90fd251e090c2f1eb5dbd7c22a0d3b8bbf00f2ad0f7a57d11b1af45f1ea93e8b7d43fd7c767)
(pk 6 12 0x6e83695197e8b9dd0b680c764aee8b77aff1ebc1dbf6edae0f3f9270063baf5aff50cb6e86e9a839976ecf7f30c370f46da0f62ce6b233f8da9))
(pk 5 13 0x1fc875f52670fe255a44c4a8989a9567f134a99c4b5e1126bfd40319))))))))))))
(br 111
(br 155
(pk 4 10 0x8d271b85310f419fb74c330f2c1)
(br 180
(br 171
(pk 5 10 0x4f4614ae950dbfc0f2ad068cae152a1b7fc1)
(br 110
(pk 6 17 0xe71149ed762943837ecfb6d0f7786d5d5246b961988319ff53c704eea907c10e81bdcc5efb087f6ff9e38da67895ecb3e0875ebf)
(br 100
(pk 5 12 0x5795df9b4c3098dba7eca976def9d0a1cc31b95d656f1f036b27f6f83521d)
(br 98
(br 166
(pk 6 12 0x26b7d52930d05cc593d78bd6534095750436a519044daf62c43adca95dd07db7c01d18c390ea2950bbefd1b3d1d49ed)
(pk 7 19 0x189d3f0e1beadd5217a98b7c3aa62e094382f5ea98215f0487f74c65a0cd31f662d261064fc3a685d5effebbadc19f56e04ee65b7c353527530368c61d453dbbea1c57a6fab782624d7aa2ff4aadcc6cfbda31382fa098b49a6a9fc4c4345ae1a5c11596f8c4e870e1b5ec5a4fd31da6e99f62a21c355c4662ee212ecf6fadcae6542c5dea6a71d))
(pk 7 15 0xf95d9edd4d154106c2ef4e59965ba6a4c121aef32e108b7a9aa6d0e1bb1f68c14a6b7435c4d257d61e1c08bc386b2dfc36b7186f437875b81113eefb87682ea946376edbe67fb87b8f4032576759c3c154fdedb7a9b0b9eb6a1e17783)))))
(br 162
(br 110
(pk 7 13 0x6d8241313a55fe8f6d89055c699704993682fb1ada391b13686d455cb21491a1e9c0887c4c42f3fb69986b7ecbf117d6cfe3e570954ccf0c843447fe47950bc828469084b7ccf0f3c1fe4b3e9ca72900c64ffd)
(br 160
(pk 7 15 0x1dcc7c5e921150ff4d347e856349d92bed618fd4dbbb0c03726b3e8bc23c49febb98bf6eed24c7e4f6eed77830f1c3aa5fae535ba2acb068ba0ceb93d6f4d7715dfa1c1d32d263f4986c11b22fb42b6e24e0d633f69c1)
(br 84
(pk 6 12 0x30f4e69826d87bb8ba9b31830fbb8bb6a9b4d31439eabc5eb7177e1e2fdde9d2601a48d)
(br 190
(pk 5 11 0xb6ee2edaa6d34c4ccaf29b49db777e14adf6b831bb8d)
(br 195
(pk 7 13 0x16f4d17536ee1731843c3517c45f00db4942784da930637a9835b4cf4980c37628be655789a6906048bf650e3ffc4b2b7116c3ed6533248d5ae310ab2c66877e3c46e22e68afb61a1fe8f54d4364661aadd3)
(pk 7 16 0x62a6dfccf9a3c6127a9b0fc39721553617c22c3c17f1854dfd449c1a9bb78684f0abc6db37714dc18080ddb98a9b32e141c9619df3d6f3349d4cd30d867a4c55e924cad65017a46d17e13153649f733b72deeeda66629e9a87))))))
(pk 4 5 0x1c67e0196e3201a35b))))
(pk 5 13 0x1c615ddc64762e0409c3b1fedb450f5f16fd060b0fdd33))))))))))))))
(vacT 87)))))))))))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube1 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, true)] (rootF 4) :=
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
(vacF 121)
(brp 90
(up (br 76
(br 82
(br 162
(pk 7 14 0x1efae47379455c7215cdc7de487040e283a129412780d4cedb7d9e571ca0d3eb06da98742bac542666400b69dd939c0939b4778872d6ea5bdaa939cc40639d98390133b22f39e9cf1315d2a9334ba38d5)
(pk 7 15 0x31a87fdb1359a733d12dab2966792cc8388388b8cd75748e81e7b052cf96eda0f394121c94148a1ee711dad9ee30d812e919c14c168fb40db10e87c998729a6b04e9edbca24156491259937d500b51f46e5ea733c45b6a252c646d470355c666856fdf16fb4ae2bb6a69bcda33bee3550369bb4aee3b7a1a9))
(br 84
(br 162
(pk 7 15 0x58e03d19975266c1ec58e5d55c393123196392354ecaa76bd1787cea1a7e3223051499368a46429f978a64d4520182997915c52f4377951aa9502626d4451ea14cecd7127d14a0cfde428f368527204d9cae5551d6e29d4ec9b452461acf057f53ac1b95dadb5442b9f9b84c72a2154a6d19048bc72b786f8ba9878bbe43)
(pk 7 15 0xb62e4e8af479ae8b9d428f16bbc8947853e6d048e43c14ae096d7515d876e0a37beb9f5238f58ac341614cae147a9d79d93bca27458508c785a708ddee31e8ef22e19d067fd2ac0b4b64f20b0ada0cdbfcc78d1db8b70e21a7c653adaaf53543e0fc731aa05859d3f051c9fb58a7680daa3d1c167ee3f4034ddc67b1c2d53e6442ce9f8a55d6fdf))
(br 136
(pk 4 8 0xb3a7e25d4b12e75356c282a75e6be6f)
(br 171
(br 98
(pk 6 10 0x7a4b12c34ea2eb75f0bc6f7192d529e53a75524a3d973a99d1edcf2336c595d531dfb0f47df)
(br 88
(pk 6 13 0x269e8b5ce1c99ba8ac5b8e43b123ed2b875afac88c43bae1b1071524c534a48f5ff6039738a4bb63e2e6f0f408a3f5dd67bdf37c6fa9)
(br 93
(pk 7 16 0x2d7794e8a71f642f7b5984f78cf83cb15c7752740fb287eaa2b6ce0a65c3941d6c5ccbda258e545b55c0242d6eaef43d0e792dc170bd872aea3525921c8d5d7193c4a4246da5b251cdb8b7a3db9d45deb8ccce37a2e1e721cd4c2b5f36949dedaf4cc2f21cba5eb07e756f0f7bdf)
(br 141
(pk 5 11 0x1f4707d3a931c6d473fe851ce571f548fec524ebd8553b3)
(br 111
(br 89
(pk 7 15 0x7c3fdf2d17cbcfb4be9ee179170f90fb4f26623fb1716350d9f51bd8d4081b3ed2bc99e7a30796cde79a9635174b0b8dea6d52b7929eac820dcf0bd3d6df964584546aaba4267522dfaf26f39)
(pk 7 16 0x39fd2bbcb8ccccf33179b4de92a94d25894a44df552b9574554d462cc1d359b12fd53673b8c6f2e7ada41ad5ced4f181db4905fed3acc5c46e30e716db38f83ebb2e8251bc254392c5710f735d124baae31bcbccd5df5535f3d7fa3ac8bc7b6d070f7937a69356ce757eaaa44a0fef751ce39d1aa8de7b5d16ccd3b547c9637abaeb96ba139c1266aeaa6be5739))
(br 81
(pk 6 16 0x3e3d243d8aede4a0e150a67094fb9c4dcf79b2477957268e4018fb6a4c771fa4d1c9796e873db3)
(br 103
(pk 5 11 0x5b04dc959b70a8516a0e9d03a6db3cac1523096dd64b6562d679f)
(pk 7 17 0xfa10b168adec1f738f205a54eaa45667a95ab07dce5587fd8bc36e3fc458947667170ac21e4e23314432949c42e7918171b738cc2abc440a94d7490ed2a590a48cebd8baf8afa5321dc63359d28491b37e8f28708a754e15ece71d742549cf6e7a73956395b153e5102cebadd0ea939d9d5c18193dcfedb7941c8d52011f25db816a3739ced))))))))
(br 100
(pk 6 12 0xe6d0ab800d56a9b273e6e7385946573e722ac64911e0e4eab967d7f5854a2464862b4b7ae35f90e8cbf479d0fdf)
(br 94
(pk 7 11 0x10799b7a1162231f4e82f9b21a6ea04bc871a6cf8e4665b9c0f8ab4b1d8c8138139aea2167414e55ea40a7de878c99a100bd32c3c7a523a326f5bc471f7b54cce14a431ca8bd156f9ddf)
(br 78
(br 98
(pk 5 10 0x17d4d3796b9073a853aeda17d6c2e9fec05ff6378a56f0fdf)
(br 141
(pk 6 12 0x5b99a9b6792c1af63cc75873fada2a0e2a83744f886adf07023bdeb6ce93b08cddbade96ae02ff540fd90d3af275c557cc7d7)
(pk 7 15 0x862fb5bc6f0f83c29af4df724578387500c37dade339e7aa70bfddb03de56ceb89eae6f4b2a494294d5aecf5b0ae4f37ada58958846f25e33084b13d445573157de9356e19d0d36792d3408f503197b56de4847c2878dcd36d39b61bc9722df15babd4d5)))
(br 98
(br 141
(pk 6 14 0x23850317d8a5e4974401143736c732e746fa980acbadf1ccd8de077dadfeb163914b4238749115b7d974a9b5be74540aefb4f149679f12e1bb58d06b57d380fb5bc567570f)
(pk 7 14 0x2f1e598b850be299d45d257312eda9e0bc345327bae28d95ae61d44bc568bcc5b544ccc9d6dcaf93ed9ec46336e7b2df6ef217e7b3b6869d6a4f54d9d4b61c5e53c7517af80529229d5b11bd79f76e6f078673a1da95b25))
(br 159
(pk 7 16 0x20e4a68ab4e96b3c7232cce73868113586afdc9e4b786273b55d795370db81b79daea439e4d75c9fadeb8dc6f991bd6b87361a3eb9423941c5b57c4df14815adb6a988a6686febbca7834e6c1f4273755ac52ab00ece963c417ce43e145296b793ab7f97ae2a575ac9a79a9beac6adf3e7539bb757)
(br 141
(br 101
(pk 7 17 0x377a1f5423bcd56d4f2af88ee0e0f5336f5b545e273fb5bc378f3ae2fae147da749e1e3bf5cf4ab59ab5e0a721e478537bea85de558c9b46f33ce80512da1a52b790d2c2eae8521ed60f1c55d3abdc9b7)
(pk 7 16 0x2c7495bd4d817a6619553d8caac75379e0dd81ceade960d7b0de1b258a3c3e65a9b170b52fc8f255999e4f4e7b70cd36da672675ec2c206991492d5544519d1bd545be9d47b550aa9a8eb1bed0ddce2a878a436f6c33379511bebb73913a33de9bbcfb04f66e9c6f1e4721b6dbc5f5caa370eb596f1521bda887b1))
(br 156
(br 111
(br 87
(pk 6 13 0x11c55bdb670e536cfb02434ea3e0f8f9e0a397ec738667e350527ce96c9e9d03fdaf8fe9a9b)
(br 60
(pk 6 12 0x3ea71794ef47c352cf24a20e3d3c0e92d645e04ca74577a3ae5e0a8db65b006d70f6797bca0e074555f3ae894e95dd450ffb683948fbced)
(pk 7 16 0xabd9ba9c52b614bfc8c9e095b3fc8c6952faa878a42ffe464f2f14cb5cf66ed327d911a6b0c7d5f30e256e0d31aad73aec0c3a153e2ed341d36cc70b83546c852148f51592327fac446297a153c8f8b8553629ed1b52c725b93ee94d57)))
(pk 7 12 0x1e55c6ecf4d0dc3ef20fd586a8d93d0f791113cf3e2aec4112ae0f271f45c1af8888d58fa4c72b8e5b43f36cba8c0fd1c95ccf57a6a3e1f1293893ec87e74023e154ea6ba71c3e8dce0efd2f))
(br 111
(br 89
(pk 6 11 0x1c8a7b2073e612f3e6668b74bfb4831ce5cea39d45533ad78a06e75d36ca2114494461d2b0bd5381b2721fe6365127ceb9f5400c3ce58199)
(pk 7 19 0x3e192259e5e299d42ef4ea4236cb687246329a75739871b872c648647eb6941d89d1c17f6e4cd8a67a091f5368ee73a95dd71ea02843d74a4bcd99e3d1464535d284bcb22f6d330b3e8a65714669c924617fa9ae7292ca0eb65702cd5b2e29b7aba6cba973b4aae74f1128ea71902998cfa5e298af33675f586397383e67e8352347635f))
(br 81
(pk 6 12 0xa75a6898e1bab8eba52fa26e795ccdb68e4a77f8b7db24933cb74586564f13aafdb15b3c722b9c39c6fea0eaf8ad9988393ae4f57fd2f)
(pk 7 16 0xb70d79171b8ae87693acf6d39b2b8ce9d6d2b8895a02b1c4fbbd6e974ce031c2b64cd08bd8828ad6c845ccd06b76eda5b27add5c43e8b8345dce24f57336d1107aa54ebcd67855d0303087e396e56145739b23319ecd71a5b6394d5b454676b9196e19d2d851b85b1c2d278af68b635b49eafa6e7))))))))))))))
(br 78
(br 92
(pk 7 17 0x2f9227d3a2ef25741edc93ee5b8bb4cb74bb675cfc3d1b919fb38f33791faf8aeb6814d3f1f1e5d55d494d331faf8eab7771c9fced48ae41806121c429314dda3a8bb6a6992be296d77b53315fa70dadb2994cccbff63d4263b6d1de37aba967ee357770b7d629316715bb8b8fdf)
(br 162
(br 111
(br 82
(pk 5 10 0xa8b1d7b5c019ea89bdfe5bde754596ed721d3946a1bd22ee3b813349ff926e72b99)
(br 98
(pk 6 15 0x6f2bb45a799a4c1bd3c1266ce33b218a799ed12f3a7e577196ee1ce9e65bbed57cccbc7505f1ca4a4cccf6be15321bc9e8365c594388a20965f455276a7a3757c5)
(br 180
(pk 6 14 0x291e6d2438a8a9d063c0ade9a775b82ef57a7cc5074d0723d5d18292311dbbbc2b7ed29d93a24c50e7857c68fa1165938d439f81b796378a40f51ee9ada8383852a8b1a4e45)
(br 152
(pk 4 8 0xd33934e98a0e574d)
(br 95
(pk 6 14 0x79017d39d8b39315c9d4a5dc7747240a52b9772b8066275b6170517a350a90c46430aa6c482dc9d53c6593c49606ce2e3944a76d9dc5c72658119b7)
(br 101
(pk 5 11 0x249060bea2154f5b8f96de433b2db01474e1bd95456e92833239181a7cd)
(br 93
(pk 5 11 0x5c806afb0c2787fd79a7427a99add18842a681619977)
(pk 7 14 0xc9d659477b61e347cb757d86f2eef5268fc481aa4abea8b32c7119da613595bc121f04868a42e1a1747f287ecfb4e3b90c29b5c68ce1486fa3f4e2835be395b8a4772e75a378d029a641e932d8ad670dee3908b590e2336e75c7cfa8c9dcba68fbd0a1b5f0181eaf8a42957c691f2f1cfab93fd4524293957c0f9327a486d47b997533))))))))
(pk 6 13 0x2e75a350aab88639d5cc4f2371dd13ca10195273989ca0e286e39da3361339c6f1490cc73cfcccb521868bc031993))
(br 101
(br 98
(pk 5 9 0x3aeb7df1954eb0ab627b0debb7d4e9d0a6f)
(br 171
(pk 7 19 0xc0c2a65f91f0f4d0d718670d838631f0abd314d4632ce72aeda4bba10e56c7c2ada75078458aa4ab5142167a73bb9dce7daa3a61f436e58dc6b78b605b69d021e5b935552b55bd3d6e650ab61a2af6bbadc7c1e6f54a5bbf58aadaef02556d393cbb850d6d4bdf)
(br 136
(pk 4 9 0x1c8f84bb61e0f4f53bbc7d6e6f)
(br 156
(pk 6 12 0x1cdb7c967d42b7d9d6e30e0e9af5cd36f85ac794736676355b81e658d4d7a7954fe4010b175030ace83deba745d362427addaeaad70f059f3fd127fad7448ba9f5db)
(pk 7 19 0xf220f96a5f7f8ce73629e42f9968b69e2462d0a721a16f9dc3490f2dd2c7c73ac06d3d6e2d54a27c8f8aa65f90b2de34558416eeb7b1ab687837d685e5524361d7c9008f2ee8555472a4ad4c850f078f4163ed4155ba0e22af1b2199544ced6436d9d19c35b4aeb68240eb7a94b06fe47d6f778785368dfc5ace42e298f2aba0f1509b7d2753fd7df)))))
(br 98
(pk 7 16 0x1be61bd70d714e5b537ce6c6b33849d4e6ea40954e6cc864120bdb8e4ebadbe4916fa9a124ba34e2f5c526f1b56e4eefa0faede666f95381b1aa4c51126711769a74bd071a6896701c35d952c2981871771bc2d51bdb)
(br 136
(pk 6 14 0xeb33a1e3e4ebcbbb6db84aea15786720fbcdbbbd6c1e4ab50ad357c5b9d414eac9fadb61fdc0b6c7d2472b5059d4d62da6f)
(br 171
(br 141
(pk 5 9 0x10a6a07c7b68a86d4daaa39c53363e679d19392e4c73c633eaabab514e5)
(br 111
(br 95
(pk 6 10 0x11f0dea92ae756f09fe98adddc313a85ff58ce737db0658158d6540fd18aad6f0f974b)
(br 93
(pk 6 13 0x3e093fc5de6bea21e3346331c8d2d9d75ca8b38b746955c894ca9d5bc7d2d46a4ef3bc9ea3ebb9bc5b79f4549239d3)
(pk 7 17 0x8357c3d2e868b95f4dc0c7d2402a52aa4f67b61e3eaf88fc9bfd549eb8d347ccae3770e36c67244a0794e2faf22537aa5d42e975e86878de66727942a977008f854a6f422954bb87e77eac6aa242751bddd26f36d07b7288799c8c736f)))
(pk 5 13 0x3b836f2e377ff0f07c34127541b6a78de0963d3ebe7386712f7933633615d3848fd)))
(br 154
(pk 6 11 0xee8979232dcb705f4fbb9ceb98846afa8fb6b986b73aa8d03069ff40d6bed0a59e14ff8b96eef14c98aeb)
(br 174
(pk 7 16 0x126f22d1da88b792c2e5595b2a1efa69beb5cdf5bf5ed16eb3accdb5345a156b22e0b9925b6944bfd33431defc27a3bf5c0aa4d477d52370b35b6a4d6e7515b7c6fee0e5375829bcf20bdf10bdd7246eeef5d88376227bb9a6f2ce62dc594cc4323619f1ceb16bd70dc760bdfe3)
(br 156
(pk 7 20 0x1e0fdff48ca71f3bc9e258e4cf0902408b8f8f0f8a9a6c6a155a85a2ff39c12da6047c94df4f27393c2bb540f59deafbc8a41fbf260f190b119be9658e69ad6e69849d4e6c0f7)
(br 141
(pk 7 17 0xb792de545c615dc1a3c511b42320b21814e58f5bdc6420b21848acea7942433aaae079e175106de4241ea2e583de5450adc56cd8b416e33938d6f79920441a2ecf2ad12963c1727e8860f1f5bc0b5121c0dc7ee79eadef32475c2b334b054eb82d46e4cd9cb100d99b147b2b8c87efae1ba0e92b792debbbed)
(pk 6 16 0x7d86b7790a85b44b1d564536ab5c86f2151c87853310c8d86842879f0faab9c5e5dedcd3a5e5a6147f6eb)))))))))))
(br 82
(br 162
(br 93
(pk 7 14 0xdf724f26b99b0db45318a5049ea9b0cc3665d24f7b5f1ebfee96d516d2c3379df64bc338ed4409ad1c779e67be5c99b32ed22d1bc1454ccb223ac8bd24d2eb96de45466372d209d730334adccf3c5302a2d42ce0a86ecdd923b9ac9bc47b6928239d3f13c8dea6a8cd6f166a874675942f2cbac9a82ae0a847247da57d3020beb99)
(br 101
(pk 5 10 0xe71cedf3787120809d884e92d3f204e0e79031bdbe391525e7599)
(br 91
(pk 3 3 0x10fa4999)
(br 159
(pk 4 8 0xda0ddb9d47ccd4d935079eb)
(br 84
(pk 6 15 0x14f28532871b31deba99b32b6871470a33ac1426297a43df498da284cde6f8edfeda935be9b1ad26da43156fee6ff3)
(br 160
(pk 6 12 0x5119d44510eb550d9237e1651bc6e290e85391b5f536f90d3aeb931536d51d7356f)
(br 120
(pk 7 14 0x11ccd085052452e8e719e5b7e82bbd1cb4e62e83f888764ef241ced7731cf2d614cfd77cf136101aebb36af99bc7d1b9c866e7c336b3d6ccc13c86879c76b336d738cfc6dc34a38286b9aa2ebeef278d639de44cf189598f6e6b39c2abfb45b152ea4f775)
(pk 7 14 0x1a044a998a6738e81d9a7539d65ea431d49f51639c915b6d37bb852664fc3014e6b3fd39d6db6d70687106db4e7663fc530bd9ee737945dce727d9a71863e2f1dacc0fd1e80a4dd76d39df))))))))
(br 159
(br 120
(pk 4 9 0x1e535c62f00c340eb73)
(br 141
(pk 6 12 0x1e146e77c3198cb6dbeb0786cda670533366d328db71c58b40eb74b571f05a855f334b0ac315fd7620fe3)
(pk 7 14 0x391d5360b3c1c8573d89d64373ce94db2ae15c863f8b67e18f26e430f0dd36cb3d89dcab7f87a10e493bb98d7c1e9e36f90f32874abe7c6c2b9f24fc99bbe1dba5867f21a930ea696f0f1ca09d5653729904fafdb87f0d64cd9d494594b094ea336fe3)))
(br 156
(br 101
(pk 7 19 0x33a6aa2c6b25dc3a140a0a699448ca9af90a655b3c8087fba6b709a241d5bff07d94b1deb70c6b29615244f85d1c729282e602c52a204fe5121d0e977bea321ada96eea71fdf271)
(br 80
(pk 6 13 0x11ed89463039f4cd8e878ada24425fa8e73d7c48db9f0f51c6f4f6ea80fb3fd476b1d147632daabbe05d34350adf3e4f05aaf3)
(br 158
(pk 6 14 0x15f06e25173375c24e976e1e9963d2c4b5f0d41ae143c1e1aecf04910025e3a8248d39a615ce6d6b411b9044e9a7df271)
(br 93
(pk 7 16 0x359b732db996c56d8e37014d7478164e48beaa76350ea89ea09e43d2c66a21aeaa2eb21dba44a26591ed747b69cfd6171b8f3ea39cdb899e1e7ef83c4d40b2b999d50286ba8fa8ec35360359fd4b12b699ebd3)
(br 141
(pk 6 15 0x58ef2a13e7b4c6526a6c2f9178e059ce2d01a3a29928874cc642e9a24f31fd1122e1683ed)
(pk 7 17 0x680f7f817944b3dd40573bcba8983ec86c71ce33b4cc0d2eab207980973021ae17db0e8090217791e3367a88a6d289b6731ae7961b98533514dd314c0c625f41299fa75f2072eba886b923eb9a08a0a0d7f6d83bb41eb605ceab96e29754478153adc76d734fae9261401b62f770a25131d4291c3a94f3d86da0a25d37373eb))))))
(br 141
(br 100
(pk 4 9 0x2de8243059dc652c76930f55)
(br 95
(pk 4 7 0x126eec6a66281d39c7f5e555)
(br 101
(pk 6 14 0x3d75bf90e804e13433551339e71ab4a3d709f355b84a8f90d321d2ad2c861e46c3a1486faa58ff3)
(br 93
(pk 6 12 0x11dafc853d428eb7a186664f9e43d4554287d6f0f0d55d68e793b28b36472388e1e7896aa8e430f1f13)
(pk 7 18 0x3eee65543c661555dc3f0c5bd5729b886de47d479879c9de9b2a90c017e52f2aa9e544161e75550dc0f3c1b513c8c82c2aa878b45321f13a9e4642aa87a882d516cd8cf1a9c96f1f0f199207a8eb1f83e8a2f4163e2ea6db8854114a8b45dad2fcbb83ead76e150b9e5bc6c86963fcc3ab98d2f72850ad549c732bb87a4fd7)))))
(pk 7 13 0x3cb9816f2e794f29036573751d5099b731a504cfd03933e508b24e55b3cbc08cdedbba48218c2ff02a7328065580468b8fb23386c8655aa66b04a386851affd81aa602caf9dddd455869e85a485676db6e7)))))
(br 159
(br 176
(pk 7 14 0x195cfc809b8fbbabb6a4c022b99b9a11c8f806b5b206fc8756a2f12ba8cdb5cdfeca4b3291811ce4abe7c23129f7fbc92e10ae7dfe7fb399e1876dc314b0a95595ae7eb)
(br 101
(br 151
(pk 6 11 0x3f2bfc0ef61fa57d9d80724e9ace254fb98ede56bbfd2cee71d791bc879c9d2a7afb0f7e49c97641e03857b1d89a87d92c6fb291)
(br 81
(pk 5 9 0x4e9bbc87bb86e1b618e4fdc67930ee31a2ad3501d25e70ccb6eb)
(br 89
(pk 7 15 0x1080f32b502328efcbf0dd3a85fe96ce21f21fcdad5d05bd24ddcc37e4255d6bdf1e40da540a6bbb395342efceab5fb1a557bc84392d287a6a59edce8355ac4b839f12c04ad2ac363ffcd53cbba1e6ae8429bceab5fb007645be569b9fc304baadf37ccf91e42465f377fa5abb866f)
(br 156
(pk 6 12 0x28d237ae0a47070fd3b6452736d1faadf7afe407c1c242bbbfdb4161a06bb9bef96867377faa8927f55ad4df9359ce569fc3)
(br 73
(pk 6 15 0x2de54508261b4e8f2d44b5b23b2580ece39c53d04ce15790545427cca18d247c93854235b4723d95a058a728faaa1053909211a0ca4f9435d6ddf)
(br 185
(pk 6 11 0x654b410d773389d37424ef903815370f4233b9f9b903c080a577303f124dc8e61b8b5c9eb6469716b9674111a178ae5076d5)
(br 175
(pk 7 14 0x1c894dd707586f3ac5a875f2c0814087b7e13bd74f41024b7e9f73ca744ead71f0a9b87ebb90fb68374d6de0214938f8d7187c94eaae42acfb9bfdb4167325309b5ceb14bd7f283d9)
(br 205
(pk 4 9 0x790dcab790dd56fabdfe07)
(br 200
(pk 6 11 0xf824266983ddd5fed6b9fe3fd1a535ca56d41fd2a124e71dc893a534ad5b21f5bc67552aa3515bf4c0e1943c529571d9d60399)
(pk 7 13 0x1be43358f22ffb37c747e26d901c3eab3935bef5f683ff3adeeba3281c6a95a2c16da153d7249ec8d35b988266db5eb86be98a84150f7398783dcdadeb8a8485aca487bdc828dc407370d746e6e31f6d5c893a54339fe33d6ad9b5))))))))))
(br 91
(pk 2 3 0x560b4b)
(br 95
(pk 7 16 0xb58b0dbfe120d3afca263e40aa30d4977148e5be3d872658e21aef524df38d21517a7bc96f3cad435c5e473a3159f7fe082034ea319f6d288d8b04db7f298fdcf4aa203da92c2adff096a32e71f672376eb94d1e4367b1f0ddac986b8512baeb)
(br 89
(br 81
(pk 4 8 0xff0da8bb990d7d6e3)
(br 155
(pk 4 7 0x30ea98e465dcdc5bc6f5f39bbe1eb)
(br 156
(pk 5 14 0x3c8f87472ff6536273ff0f5aaa5893790d7d67369ac37e0b35f7)
(br 177
(pk 6 16 0x7903e2643c9d353302b7e2e244e6284721e66643e842c7ed4a4b1f4239519d77465bdec6e279f9cc4ce7e1770df9eb39b)
(br 151
(pk 0 0 0x0)
(br 93
(pk 6 11 0x47c6239b3a6537fb58edbe261bb58fb8c2aff4b313bfccdbe842c1ba36b42231bb7c6a547c60b7d50a5b3bb95d41bdf3)
(pk 7 16 0x1f84dc60b7900b8c16847f44f66587f88dd8b6707b167e566632bfdf92deccc1684733a1b8cc878b12d3a3984f83e1e7e260d9273f016734a7e867456e720c6e9d2167ee24e7455bd85d0eb3c86134e99c39aa2d6a6b41aaab9c556b78935bc6c3ace967c4a6d2857d2c6675ed559bf3139e56f436b46e12fb29b4a360d76533910c721b8e46be183fff9bbeb)))))))
(br 81
(pk 7 18 0x4c7da61b1bbbb4a1b9f8fcc435ed457905e01bd5c637791c6a6dddec6e01ff85487045231140f0af51b98b8c699035c6e9d54c9ef2079ceb5a07b514e33d41b777971e447ab8de40e648293720d3fdf8785267b50dccb8d4d9c7dd9b2d73ebe0d8fa6b3d05dc1bae56a83cce731143d7fc3665339ea1d5699c312eb)
(br 87
(pk 7 14 0x5a9d331cabe2b05857dc073be181f739b5f0861cbb8d99d7c5214a6d3f0c57c6e72090ce25b78538df3a1013e1e07b9154ccf62e187a8990ce73c293b825cccf0d544a5bee43f13aceb)
(br 77
(pk 7 15 0x19e29230584a8e21ae14c3ad72376232229d74d862dfec51ae42b455a75a6c4fbfc5bd973da707582df53afa8ebdf0077feb5cc22de30c53a8c4ab161b1ba4de6fd87eb5bc16f6981ebfaf7df81b5c86bbfc3e85fe1a1afc61f0d8229d60bc302d7c35c21a8dbc3ee4130551c338f7f3cad5912f3)
(br 85
(pk 7 18 0x7946e30ae6df0e8428c9d14bc85ff11dae430d751036def2e69e71918c92c32cab5dcdfe376b758cb770ae7540e794d0ebfc35ddc3d4dc8656ebb93ba139abe1508f9c76a06f746a225b168677b5bac10c2446a394d6b75b9b1cf07f5b7ce69631cf1d86f72119dd73adbe071dce9bc049cd86a17746df2d)
(br 93
(br 102
(pk 5 9 0xe39a7367e92af86954f50d0e85416e333df)
(br 179
(pk 6 12 0x10a35c8b28d73ac0dd1a56ab595eca6df03978b7927b203904c80c23d310a36bb36a6b2e48c5a7e6eb5a3cb4b13a8dbeee14ec04abef22fd684edfcf)
(pk 7 18 0x1ecb045ee2667ea2790f71a12d0913aa8b5a913e505f39b7b77332e4f869b851fa6a74cdfe433ff4d247c2941825ee142a347ccecae758663ba5927b90a9b8b77c7e0b7b4213c528c9503b2a03e2c94ebfaf3c2b35f91f0a6f)))
(pk 4 6 0x85dcb4e6e31f3d8cf1d03d7f5cd)))))))))))
(br 176
(br 106
(pk 0 0 0x0)
(br 141
(br 100
(pk 6 14 0x3cbd73f4ea88274f9f89c9a882dded479170278e574e90ccceccf4e90ebdcc0bbcda24656ff39526961d)
(br 178
(pk 6 12 0x19dacae7e62178e0c6a77ae2df42f6be628d176f33ca430039e67174484bcf4484f98acbf5)
(br 175
(pk 7 16 0x16130c82d12fada867282749bc3e585913fa197a896ad445e3e55bc1715bc9e34b4a295360272a254ed59bcceaf570e605ab8e6215266626398bab848815bc5c27e826fc115bfd7331b120795f557ebf243)
(br 102
(pk 4 9 0x363f3a06f536b09bbe795c876f)
(br 198
(pk 5 14 0x9ade140c3ce298eee76660b7a5724e89905d13b1cecf52b93a2618d6f147aea79d43)
(pk 7 18 0x4c6f3d51dacfbb821a8c9fa02c43698ee75464f69af7114527e5b4165d22e0b5aa8fb6e0ba4dafc8fd360ea059ed693f2fc2895a3abf7aeb7e524fe55ddc3b2b944168aa56b2b81290ec163aabb5a4cde646b0273e4d764e2395c273afc4322c1b6b2e5a8261b9d2459c2e670990c63056fd6b41624ed6a701058d8fdbc50f849fa62d73a2b3))))))
(pk 7 15 0x22779bf5cc752f02932bcf9626d31744909c3f1ada575b813c84cae89b5d2ed912130e9e9d7732f144734be48b4d07057f6d6a33fe1e46e145d1b295e09f36b985247944a0f50ae97d180f05127ec804e7349bfc46137fd034aa5f27fa26dad4027ef22ce80681cf698b826027eff30f3c7451f5a87e28f896741d32e7)))
(br 136
(br 87
(pk 5 10 0x53b38e532dbfd344a5e9aad43fa65ace8174c7d5fc3)
(br 174
(pk 5 11 0xb2f2a703fe64dfeb684eca1f7fd94b12d81ad8ab5)
(pk 7 15 0x5b8ea0ae431461496b61f5b7f8785ebe12cfaddb9e53eba26025f45ebe4f1d5bd30464b1e2eb5d35bca007cb04915abb8503a2eee151bbd344c39c13e4f0d0aee96ffb25b0889eb6f4b5d6b4357fd747a3ade704a7c292d355bb5c27851db5aff2f028f93c76c83a7e1100d354883d6496797e9ab79473ca824fb589)))
(br 171
(br 156
(br 111
(br 87
(pk 7 16 0x27414b6aa1599e9ea3551a3f2ee6734d779fa715f49730d5dc3c527b088082daf6c061986a30a1494526ff4db7eb9bb81a45a6d7cbc1fc3a76d414fb5917da5b3aeaaafe985eaa5bb6a6aaa76d87b9ad53c27e5325)
(br 199
(pk 7 15 0x1f0f909d2c2e531d7c875a665368b4d475f21d64db4c351ed55dc534e49c1af6056a1e44bfddef7cd700bc879275a91cf8a24e0f8fb5d30f8ed9398c4512d6a1d5b07a7abe16ba11b13ce98749e16c8393aaa997ed26e63a8e9ccf8d2f)
(br 64
(pk 5 13 0x16c030f4ebc8043bb42f538ba249386781b63a9d0f07d55ab3b993a5541db730f15)
(br 177
(pk 6 13 0x2a8c9e09f0a49c11fb7382ee388292f8a4f6a7117d1ccda319c4adac4eaa0705dea257113a8dbf9)
(pk 7 19 0xb68c2aaa887ccc5214eaab870b99b9a81c92a9cc29d557c91add7c7a63ed26e61d173a82941f4cccb49bbdb1a251ea34d4b6965b0186f3db0b4e029a94ec9b01b9ff9fe931fb5a1d7ced69894de43a3e336d795b8fa3094fd15a61a825811ff4755bed15e719c0bf0ff34d45b79f56f3a892d8f8e9789414b818be697e9d40a24793b6b5d)))))
(br 95
(pk 5 9 0x23394492c2ef4cdb035b15ce4cb14c4614aee7)
(br 87
(pk 7 15 0x16971c998f83c4e90a00938ad54e9d4f05f303dd48d9c014f4e9f8e2753ddd5c33732270f3db878f69d8e2f4f7ce14e6162715b050bd3f41e663e5b3987bab571c156fd0b87a4e11db12e99ed1c2bd6be5b2d815aa6a23f657158d)
(pk 7 16 0x7c0f4e8fba9971c8c5a1f4e996475f5b268e48e9c5c343e7326bd4ea1a04938056a3f938f2aef6ee8f4f642d0598979a6620f8e1f81f29d238543ccc2d7dde79b71cb19abecd9e466c4a287834c518a65e089c17e47c08c9dcc4e93f4ef767d))))
(br 93
(br 155
(pk 5 10 0x46358f17ca9d0a600a5caff1f1e5fe052a76549dd30f87b5dcfa2be1d3e9ea5e17db)
(br 145
(pk 6 17 0x3ce61a8647cf5b233303e0e1a7a8acfd9e0087979e3e3bc8158e393f71956b647e99a1046f5576d0ce8ae5f28afb30f19ae91421ba4cc29d7dea32f05c2a1a8d9)
(br 173
(pk 7 17 0x3bc345d64bdb44317ef822ff679cff1f679dbe0315f779950677c24abbd086b57272d4aaf2541ad5ceafd2f1962edf23d38bf68af8f2d94c23eb3754213848e45fe9ea568727a66d5f41c5a39019e97d5462747dbecb56d41ebf57fb5b6f8bd53b)
(br 97
(br 115
(pk 5 10 0x41b38699873945e0e424344fca2f04f09d67e3cb4b470599d5)
(br 185
(pk 5 7 0x2be57c5f56790a6ca621ade951d2c47ca2f95)
(br 75
(pk 6 11 0x7bc80a69e66e37942dfaf8938cc5ae6e34a643e41a67a54b1e56d0b8da54b77bd88d5)
(pk 7 15 0x6b4d129cad7d05de2d198bac853779acce55ab4d0d695f1407c76b410c0e3b58aa0d3dbe06adf11ab727910f9a3a7472c66df65afbbc661a09b604a486c11990b586998532f109fb27900dbcadf0f0d6d54b04b7e662daaa21fc60f04f6bca850642df735e54f9c6d73ad2d5b5))))
(br 179
(pk 6 15 0x5e8e57c12c589e2a5b93d2589c4da301ddb7d424950eee91f940f0afa8ed6a3ea78f645c1e299950b6f32745c833ce54aa1f63e3b5b57aadf)
(br 115
(pk 7 12 0x54f93d6cccb2346619f927d92df289b3c9076b57f1615affb2cb6e5d2839f95a3cb2d2395d067e11d0cabca2089b3fc63c029d3319a75fe1e26de596650a657db429b8d36dc3f792f010495db46d2ff65a1e5b681649c3d06ca06c9cd5)
(br 185
(pk 5 11 0xb215f9a3d0bc92f299674ca84e15b667ef82a75ed6c4bdf7357)
(br 195
(pk 4 7 0x15f278ba55641f555d)
(br 75
(pk 3 7 0x53196bbb8d2dbeef)
(pk 7 18 0x1ad9e23d90a649d9e031350149126dce3b580f19f748f774a0f937abca0f49e39ee109eb71dde34077355be773aedc4da45b1d9e42e6f2390f6791cb4572f94f2dc4f287583c1eca1ad67c7b21767efa58026dcea2d8f54ccabac5b946b66affed0ab679ad652dbe0f422f7265e61f0fff5babc6255c612e3e7b7cab1343daf2a0d09f4e884fedaa29b5))))))))))
(br 101
(br 145
(pk 6 12 0xb2e600a890c7394cb64ff67f2856c02394d0d078e2e6b65b09b4486cfde72bb994ab32f9b2ea0f24b9c5350bbdb0d0ae7)
(br 87
(pk 6 17 0x61db4c93d116fc7771fbbb8d6c7517027b9d1372aa6927d3dcca9b98daa0fb9bb85ab6a0275bbb9b360ea1b1c5dcc2d53b3986c21fef9495507491ced)
(br 69
(pk 4 8 0x426c6d4efa9eb987a8bc87e7456d)
(br 75
(br 95
(pk 5 9 0x13d074177aaef5a88354ec053c0c842dbeee8283d54b)
(br 175
(pk 6 14 0x3e5930fcd74d7298925c2ac0a88499632cf5c6b22d492e62d4426dc17e5a526a1e6790b89b44b9a6c1c01809ca62e3643df)
(pk 7 18 0x2e3e7701882a71c452ef65196a8908a88a72e234d449e5d47fd73ca174488cf3eeb51b27a460a7a47871e5a8a0e9e120bb9c412753ae150717544b5dc04d17784397a82a29a856cab3ca8d90baa21735104c49ea1e006e636a2433df62ef8df10bbe56f88a13a6d5593b0b9eaf2845b3f1c84dd253a25ada521a8d93ca1dfe3)))
(br 81
(pk 7 15 0x59679c3a403aab52dad624897906b5eaef02ae3d917aaaeff9be6d2392bdb49f86dcf7cadaa23bbbfea8a5cdaed7220979cab8e3d911cd56f86b982ac78e5cdbf542c537237c2991fd59aaef3b0414f1cfb55be2d73779563ed)
(pk 7 16 0x2a395b96e82ee0316c0a75e47cab5b8432eda1a26ea80e2b70f176d0d827c3e8965f2d28050ddc1a671f1ea1752b9495836d013c8053518507144c1b681ca34782eef2b77a80fdd957473f21e1e40adeb50a2e1225ee28e1ada36550f338c3ae506adbb69f2de9d431fa08ed0fbdf))))))
(br 95
(br 155
(pk 4 7 0x2d8fdad96e6754779)
(br 179
(pk 6 14 0xe75917e9a25073bcea29addcf429d475c0c344f0d7e83b9c06a27dbfb23f4114ea87def7c3f1a45bec7271)
(br 145
(pk 0 0 0x0)
(br 89
(pk 7 14 0x6f0ee7298cf6d5bfcb6827e8febbb591804ab7b1ca0d073f7373d508f3b261fb5fa8f548d2c23fa47556f146aeb11eaffd9073c282eee68e839d5bf54ecb7a38939f80d5b5)
(br 69
(pk 6 10 0x2085422a23610d464c72282f51010ec999a58cc5e3f121cfb39905ccea2d4ebdc9c7)
(pk 7 14 0x414ea339c022f34dceb23f278e45f5dc06c1d60b1f968535c94e150d0573a5d25d4166c336d5e98b4e7b2affb555d32aa8cc16a273954fcb4674f3a0bc8951c58ab73c98a6d42f1cfbdf13b26f62934ad37b1485f638a26689593d77d6b8ef57c9e8e27c15bf5dc824f7f9cfaea8890fc79355b575))))))
(br 155
(pk 7 14 0xfbfc3c4e31cfc290eb3367fa75add402d091f8cfffdb80f9a7e9d7392f98ba4b8799996be0f91704340f9a7e15ce1f6542666559279d1296335319ce7342675f22f9e45a7969a7385d57c221e12cd87dd7d01afa4649d09c05b9c374ab5c0c7eba87e3db)
(br 173
(br 145
(pk 5 6 0x57d0998446620ad8a71dd41b1c9ff6c1b7fadc242431c8ae7)
(br 100
(pk 5 13 0x3eead62e4685e43e779cface53ab6e639c18e4fd6c5bca05643fd10bcfa3bdf)
(br 180
(pk 6 11 0xa202673f01fff0dc7751691816721df3093a11521830a1f169c9f83e3d3ae72bed5)
(br 185
(pk 5 11 0x2d9e56dd45b1c84e42156ccc16e701ad8e66156dd4156de447d6fd5)
(br 195
(pk 6 13 0x833339d67d773f06c22bce764517fd3d55f2b5dd0a312742b6173aa1775ceb35b9aed58cc5a9ab9cf2d5d9195ab571b62ef21e939e61199cb41197da631362e8bf2bed505df)
(br 75
(pk 6 15 0xf2739ea6bba33b9dd0eb35b982e927b214cb23eff01b2277a6abc01b692cf38fbfc8c06c8b9c2287daa51df)
(pk 7 16 0x3f1cac8393f62c228feef8c8e1c2f0bb9ac26b3ce03b9645d45b1dbe0e5fe955c91d72ff01e5f64465f01c3ae51c7dcc0aff4a8068f97d0997d7391af8cfbc1e16e71ff72ef21d9f6a991420b471ffaee00a7486a6d04b95e175659504698f22390b87394cc064ba82b2029d79331fabeeb78a3)))))))
(br 174
(br 100
(pk 6 14 0xd65d21d4cd0a6a5e8e2b2dee921aadcf2806acd6b97b4a02695ae10526d2aae3e95a5e7dce5a8ec5bc72a2892d39fddf)
(br 145
(pk 5 7 0x9a29887cbbb36738757a85576c3d737399bff67)
(br 104
(pk 4 11 0xb05d0b9c1ab3d5655bd26e6df)
(br 110
(pk 6 17 0x79337b47218fefa6fad62aaba49ccdbfe978f7accdb8a3abf08cded44fd1fc43dd5f52e8ade22d3a9fb9b7d1dce37fd0b056368921bd95c5ce2f479323)
(br 98
(pk 6 11 0x32b59566539d4f6deea82aa3a8fa37e5ef7c7b330bbd99a373aadf2f107467519b9dbe76b5)
(br 94
(pk 5 7 0x212195689471cf7dfe733c979974be8ab4621f5a573d5)
(br 180
(pk 4 7 0x6c1572ad286e153d5)
(br 185
(pk 4 8 0x73236e22e737519809097b4ae76fd5)
(br 92
(pk 3 3 0x5e793d1bdf)
(pk 7 15 0x842f2666a20b8abdcd0a1893f3123df2a7651690e381b644cdade1539d4874af60faadcc6573c8adbdbac709615697d472af585d245b7151394d0cc4a9f33ba75b99accdd421738be9a2a6675d9b19a6b7c5cb7d2f10dbceb5cad69507159e95b4e2e2b45c1a6d9f56ac5e545a4ff4bdcf542f334702e558fe54dd6838b683a68e72f8b42d2f1753b9eaa3))))))))))
(br 111
(br 60
(pk 0 0 0x0)
(br 120
(br 89
(pk 7 14 0x1f88286ee4b012acff29edfee73cba90ad7108aa9d1c3c1e427374e508debfdee13ab9cf9e4f6fff5dd09e5d441cbd6a7d9cccf5de49da50f07996739d638b57a92d2b17db8a8d9)
(br 77
(pk 7 12 0x38d0cea09593f05c037bec3dc634f54ef27b665d330b8f85ded3446eff54e1a3f71956037487e502f136f3c67945ff434287d982213e10cb9e43fd079f854ab01ba729ce7b735f)
(br 65
(pk 5 10 0x1e73e5490ab23f1dd4b61e1f2f332be2e1e4f2d9f73905de1e6767d)
(br 81
(pk 6 14 0xeff4343e085debcbe7af96cab4f773e757c34cc05f549418577718fb9c559ce1e0f45ff414b500c4d9cf1dddc62ac5c3cfd9)
(pk 7 13 0x13dcef28239d0468e72adf534ab74e1e2acb96c6e5004ab21e50b64b61e2cb03f60d41e14374a0b6d3c06afc3da4d8359b82ce6604d79b226e0c245e1e7c848e27bc8b88b33422a1e793f015b0fba7281f8733665f022f2d853367dcf5f)))))
(pk 7 14 0x1fa1054afa906fa86c45d3c73e66b6240cce2f92061a2f0fc1998a5ce2db968266cb61e66033271f17332fca0d0e8ff7780a0e9d6f1ecfa2be1a90de83e0245a24376eb2175941db8c1390cce761cbd0cd0a43429753d5bce75c8bbc8f96f0ebc99b8333b220c69279ceb3e8cdfbb8affb0978290db368c7382aeb9ed7d0466fce45)))
(br 141
(pk 7 18 0x2b3ce5811ce3cb396afa09f0faa02ea2426a362d0d453081f239815bc510c5fea661d4b2de1fc69305636cf00c1106c5ac599f0e1f07f0e7e93b3624da51b16b9d44089f1d1594298441606a273813c9f1da866d9a40d062ff601b4b06d3952edf981f215ec4496bd9e805ed52aa25e78f0e7c0a96aa3439bd0a07c874864495527873e224efdbac7)
(br 97
(br 81
(pk 6 13 0x7ef20a87fb23b9a0ccc0a9fc733ca2f0bdcce5b36054f4133793ae0baf8a6e31c6830b5f0bc2c9ee72d8bc8ee72d56dc667974a42703ecfca2a7e6a572e3d9)
(br 75
(pk 7 14 0x5b99994ce66fd18720b84f2666533b63cb61c1f61fcc2960599a13aec583ecc1b6585352dcb0f7961731105b97b299c27ce67feebe1576c94c436c9fec22e714c6caa53f1e3fe2f86cf2c0c7c2f0f790b77a59ce7b79111ccccbce7af8a0d3324e337b7362714e67973673de505c3a5)
(pk 7 14 0x20ccfd8b6f68cbdcd096cf76ff5086467fec34db027b7310ada0c86e64f2fb73e497b4a61466461e8e14cb0b20dcd091d0857ea0214b70a6617a5053428317330a1570b8c3f66672714d09b661d1cb70f470ae5f170a833f5f)))
(br 103
(pk 7 16 0xe63e1f152a64e2b656ee0105816f6561abcf3f4d7bca879825f16a57dbfd9cd5289ab797d67139665509fb703f4595f3f0ab1c434169a2ad3deda51e1dbda9c7c7e1b1fe655adb5629bce50095660686b60ef2aa6921aee17d8fb9c02e0e2b21aac6533e7bfcab1ef29383b79caf649606f7725cbd9388ec05e69cc9de4fd975)
(pk 7 14 0x1749fe2f17c363d97049999dfa177168b63ef3941e5eff435f078accb7742e59956cccff3e852c0fa58b416ee85870bb6e1388bf1a10d39dc4432533fd9808b82a770abfcb99fb3fcf52d8748b916ce2b055bfd5f84bc56f67c3f43ec719767bd9f2d036be170b0afc25e7c5672e7))))))))))))
(br 174
(br 94
(br 141
(br 142
(pk 3 5 0x3031592c3ab5)
(br 93
(pk 4 8 0x127732590cab15c6e55b9a11f2181)
(br 101
(pk 5 14 0x258c8080273272e6e37ae4bf961bcec0c65d44ce51da2a10cb9b6ad509f2c956861d)
(pk 7 17 0x12c7726eee605821f021fb70b8de146e96928638089cbf273a10e8df26a28e19b79cc0cc8df4e2f0a94e32da720c8fa264c6e3aa2286f47055c9b36d1b99ccd8afe58752c0da9c6ae5496d3448ec9a3a8da83637f305a84e51c8933696835419e18bda70a38505475139eca9d0fd))))
(pk 6 9 0x1945eb637198fb98662e2b99796f2b109c544e52534151ccffdcec87275e76a96d91ac9963ee6e7))
(br 104
(pk 7 18 0x1bc618beb5528bfed7d9ed94741206f5feaa9a5976b51557b4316f554d71eb42ae0530d95d87ed1817f7ac56756fb6bd771a166c20d6d1a3a12da55090ed2dbab0f5fb2aef87b4356dadeaee72120ef9d0867d721ef9beda6f05e3bd90e4c53d8155cddeb938a6f3216f879d46a7cb01d95bedbadcce62945536d651d21b1)
(br 100
(pk 6 12 0x66b51d1d8f59ade8526d61d321b3d75a9f3c9d47c3a0ff9b7410ed9c4b855c6b652bbd75be11f43)
(br 93
(br 180
(pk 5 9 0x1be37d2bedfa112a9e2d3da547f7c8deb8de290f3)
(br 92
(pk 5 11 0x153cd39f53233171f61a14ab6acfb0d61d4b01076549399df73)
(br 106
(pk 5 12 0xbd0c656caa4634eb7ae10ccde4938f874772a791c96bdbd7df)
(pk 7 17 0x1374582b9b45a185ed176b88c7d81abee68e2a66199b4cd6e299789bb46e677a3e67675aba79655d249c696061a55c06fe55fe58b5448c691e72783f1c54cc29ecb7ff510f2b3ff74a88f38547c49b70aa093d5c0c665bf1d3d175aa66f35b6b2b982fae433c8aeb7bd7793202991be395d6f219d81330174b80eca76d6661d21a8a596f0de3fe527df))))
(br 87
(br 92
(pk 5 12 0x3246b6a73314e4f193aad5f8f9bc6b331bade64afbee64e225)
(br 156
(pk 7 13 0x7e4f2d93cad94cc23c98a3b55df24ccc00b54afd1db3d77b0c5d63e0beb8b755be3e15ebab803bbc7726469a5705d6550a93b6925503b433aa1526df1552617d8969c9c5ebf3)
(br 141
(pk 7 19 0x3d471b908fb5a3a1bd9656b4ce3e155aa386c6e2c9a88e4fc14c37b730a86040e8dd8726a3eb926760af5d6f42ae06d07931caa817437269e75114557d1dbf2545a37498ec0ed)
(pk 7 14 0x9e924818fc7732d92ae6394d5baf5984296c86461b16b308cad418e42a95931a493429575c0bbfd47d7ea9a4c345bf23f56465576b9a792a0e9da32a21bb9c544e423568446cb564464fdcc08cb5508a56ddb8957fa69eabc8f4cb88d1cf9d4cdcebe34be2eb))))
(br 75
(br 101
(pk 7 12 0x2b45d126d7954d0685ebd9112ef2e5452d3c17d6e62d0640ae4cb47cfa85ebef86191825ce9d6a77a5eb35d537912da3780da2688ff977eff89edcdfe511941737781be6558b99d2c8983ef9f51db7d44e64ba7271b2138d56b75b7)
(br 106
(pk 5 11 0xaf90cebabd6c369ae7accc0d8cb599850b50c3bebd7df)
(br 110
(pk 6 14 0xff64e3b21ad7173d3357fd8696d41aa60457cebeb6fcee61ee8aa61b1f24e3b21b9efa7a6919b46f7b1f792185507d7)
(pk 7 19 0x1b8bd1599fb1e41bcbde74bc9187e9eefd3087beff231bc4d9e7286b437ed0cae93bc9e1d37ba9becfd11a9b06f25b7fc9be367bb7041182acecafd72348157f4db69eedfa1bdd53c6e122300e97466f21887be7551f4dfdb2414d89d3595be6f99bc90fdaf8cc1bbd9bd1bfceb87ac12bdeb113456a4e2251dbdaaad721bfd6ff5ebf3))))
(br 164
(pk 7 15 0xf1593315a2e90a6c323af0502932f64759645dec5592d65545e101b53abdcd2b2696170ba5bdb9aab584acc70ce551c9ea7552549ea7557b1551217d42e2a296517b1f2df45901950da9c529c0beaceb5707cb4eaef08b0c64db9b688abe4bf7d7df)
(br 106
(pk 6 16 0x19c5c25474e5eb0c336e79afa8b997b22b5064cef76e3dc98f6c354ccc5a8e643e8ed344bddaabc93ca8e85cec19174b0a3912fc42ee6f1168f8e6aab8471df157d47d7df)
(br 180
(pk 7 15 0x3d77b8e3789569b567c4abea3754cbc3e23b4749727bee612c3eb792e4d577ca2da1d3da8ef86a3fddeb5d45bfec6e3f735aeff51952fd66b0dc3af4f6c9c05f9ecce04e3febef954d6170e8dfebd76d1fdf4df9c79b038fb4d93a25ecf36377b3b931417a27da3)
(br 92
(pk 7 17 0x339ea81874939764e02f2372f460e96b42a5eca7cb1780e052c12a25a68dcc5eff510a875de4fb2590bd659d6b49173a715d44faa9d94ae3ce64698726f2b453619fe1d694cb9804f4e6644bbdfe6708beab799b3ecf6653b0eb69e845229535a114ad615473e0fc5edc9e39f282ae3d07237b98499c5d5c49c54cd265bebf21d4bdf)
(br 102
(pk 7 12 0xa2f3ca5956892712818714199b5aa7fe0154625ee3ef9d85eaa6693791d9ac7f7c6f155ae238a793378f92c72294eff4a964ffdeb2711d073be4d3f61a0aa6296e82154e4f06f7d2c1141098fd727157)
(br 101
(br 115
(pk 4 8 0xb6ce17cab71f02eb741a7b2c88ffb)
(br 89
(pk 6 11 0xecab7b11264b8ff93d9be64963eaeeb0558bb7d34258b6baaea3db56df324b329dd9271)
(pk 7 18 0x6d3275c7c14deaa19aeeb032043a64586677ef5d3c3ef5d6f82338ba58f237417b2eef6d0cdbcce379def9540660ef45d6f44a6a378f8553fc95601448ed748deef7fbf941bfca686717f2d6fc9c4aa7ea987f7c57ae37d6f1bd263bd7836464513f2cf6893787637d93682e67f2761d1fdff1)))
(br 115
(pk 6 18 0x790048e40f964e151782ef0beb0cb76e024726db74ba4ff428bd90b7f960d512dbfe0eae9d3931f2d93c3a14dc1956a24327791f1ba9cde568a65e36fa375b8f99d94d61fb)
(br 111
(pk 7 14 0xcd932f99ac8cdb7a5f2b4bc1496172d92c2b3bf24c129bb425db879d642fa3d5569db0a2a6f0d8940deca55b7fc999913c55be885ceab2663e338dc7dbe96b79ec53d85da251d0f366617d6197a4d1ed7)
(br 141
(pk 7 18 0x158564f7fe8a725f9597b8e392ac0b4fc989e0b80e7e65123ef675ccf2666286d481bd9327994b5bc742a666284496b72ae4cf6096b3533ae64f3ec6f2eaa288dfe72c73b075e5441927fa8e7b339d81ff69e3dad6969d733c98e8a0bc7089263aa2ca038f36caa31c3b121b4bf5c1686d6e5de5947d5544028fbd7324b931d5bd57d15)
(pk 4 8 0xf7ea8837b2c72ac7ecad733))))))))))))))))
(br 156
(br 80
(br 98
(pk 7 16 0x7334f5bfc654ecf1b46434f4ea829ab38775aab995f0eb7d5d017f5aa8e22b1232682284d491d6aa23670ed3c182bcf4e4887114a447498bebfb0532c25cba48aa95f0e2a97c544ebb61acea1a8763a6bd8f)
(br 102
(pk 6 11 0x3db7d5f048dcf61d35b7c735f04a08e20b02fbd8550b749f0e2f61a82c687aafa5bd86eb0fd54f271)
(br 101
(pk 5 9 0x1a9d540c94fb16c17d04a75aa8a0b3d76b4106ed7552d4d9f)
(br 93
(pk 6 12 0x15f1eddf64971cb62d9d59f1d06da3888d6ab29acf19258d27eb0cbd8a21befafbe35aa8a4f23a0bd7279f16debfb5ae6f9f1a230bd3)
(br 87
(pk 6 15 0x7c4a1416ab7c5791c22c58e9d467dac893b7a667895a67d3469db1f0faa19ed6ef1d0f15577fd1ec5d6758ced)
(br 95
(pk 5 9 0x7a8eef553eb61a64b05f12c9869fd61725a245bbd4fa3)
(br 92
(pk 5 8 0x12e89125d412464cf878b6d34d7b0f938edf)
(br 91
(pk 4 6 0x499edd715bbc51de2c7)
(pk 7 16 0x7b16c6e77d98eea462a99116d93c17dba718b44b4c2db4b593ea3d868ba9cbda644bfda6976cf65b448b86b3d81d743c565591d0569bdaaa69261a7b0be48835a7410f3e0baadb0bbddb854d0d0522b2adaa895d4b77a83a6a090593894364cfc7d61818a329332a9d2c14965318cb3d440a4b1d51a70dcb4e43307d065ac525aac7df)))))))))
(br 111
(br 84
(br 158
(pk 6 14 0x26d3b4c6e025936da72eca246ed3f21405f227f2159c33fa01b989429b338fa96d3449eaf725263c25b3b9855726b0c28b8dc71)
(br 154
(pk 6 12 0x1f3e54ba4494bb8f74c6769c497a9c1b97a9d9e89143f1481188bf3d121ee7a26ba00c3ceb5c2beaa06891bfe5732ed4b)
(pk 7 19 0xb2c31bf9461e14e9a24698cbfd1a3a4df52e6534decc408f56e052c32a3258536fa9bf4b20d20595f50640beaa767c1fa89aeadfc84f6f98b26c256e0f2efd9c1640fff9652bba94e571a1246fe829f24fcf0a512cfca3d4fcca259193a4a33aa81e981224476446b72253de8a6dff657da250ea125719fede4eb867fd7ca74718a32bb7d12a2345)))
(br 180
(pk 7 16 0xcf7b6725817d42cb39bfdcae77931c92c0beaf503a62f73df381d378381ada1ef652489c8a0746e2a5057abba8aba5e738f534a56eee93b3cc33b98aeb9c1ddca5f51f94673ffba68539838834910e22f6fb2a6d3b9fb0af57e0dc09d2dbeb20bd2c1e7a8e7f6df671ec987d924c93b7ce77b39bd55f2a5974ca6af59488ce2fa67c53a443a4d404f5e6374f)
(br 158
(pk 7 16 0x713301d871746f21112a2406a488ebc9ce254495dd712e83567d92cc48cf7b2f672ca26a894e61ba3379c5e274d383885e17fa0fc39747594ae961ea3746570e895236e03a5bcee696257b39bd46ed31e730f0a035a723bd65d1d0b8ddee522522df2391895cf5f)
(br 169
(pk 7 12 0x12f30d2a8e6253a9271ef797c954f518b85e0061bfeca96abf2c236c751907ac8cf1eb7943b1cf21dda7b65597e0fe6f537d642edf5977128e8c8a3f00d342ad91ad725bfc7973ca4885b25b1d57)
(br 179
(br 95
(pk 5 10 0x1ce57088674cf48c0e29c223ac9abfdd90f57f9d5070898fb73b73d19730adf4b)
(br 175
(pk 7 17 0x6fb28f5b0e91e7b4d72015cc786919787917851be98f0d5be0427ade5317b7d5e3afa82f3aff2dbf4e3031eb6a6ccdcc1ea70ebfcbe8335c1fccccf266dcaf803e42991f51e230ff5be1d13c12674de7ae40dc34bc0beaa75ad5b038646e676ec40d737f8a407d357)
(br 177
(pk 7 14 0x329a2732a20423558e0ea0992055fc8152879e5d0b88681140c89fdd3bf5cb999eef3f141ef2e6d4a57310d0b93606e7aa13aa851ef646044d46e73bffdd3978237fbf1b92615ebec0724e91)
(br 200
(pk 6 11 0x7bfc5bca7aa31ce28c9ccbdbe08d9174be0535b683b29e4f518549c1dd13a8c9088f01c299d3)
(pk 7 15 0x565088111e65be2d9911a5f4d409967abc3a0ed3e50c956d8aacb4efcb706e6e7174853f466fc7e3d7eee3549b12633ec819243471732f0cc38b98b95de59b0a45d55d4f6be32797e299e2fbfec5b1e40bf2b8123c2f1d14b9853fd545c3b5ff4f5157d657516c22fdb022979e6f2249dae07d3)))))
(br 173
(pk 7 14 0x194c6e2e24dde6a4b28a6aaa51038b9d6d810395b02afa2f6658b64b02658dd263a8f4ff2396a2f7cc29e5cc66c911e7312b28e866dffeaa8cacab988c7b857e7b73517f8c87599cc4a5b17656fbf0b9529983d6ccd84a320773825e629f2475f)
(br 175
(pk 6 15 0x1489fb5feb733f2930f1863cf535f38dd1a9c291bb0e13ac96c2b30a4f2838bc32d52ff9af84f1552bbbea54aa6c3a8ecb863c2f30723afeb0d40edb98dcf)
(pk 7 17 0xe6b82ae9af2f3bc388a4644595be1eaa2ff7b1422339e2507b26c5c34751c8fd5daa57fb26c34c8ef4eff330ef0912e397c8786a306667c9eaa8f170d66c0ba4c077a647a8a6bbee429ccb3df86978461af69cf6a6dde93f3b5cc3abbe7bbcff790f7389d71d7ef393f140f46377792d9))))))))
(br 141
(br 101
(pk 6 17 0x9a99f21e003f204911db2ad4318783dfe9996243c8a9afba71f0036a3b15b4778b4ece33a88c864dc3c743d01fc9e80e896ac9aa4eab943ba605a9b32191adaa74b)
(br 95
(pk 6 14 0x838ae4c05370b5ec71d51f7643e3d24d98aeee69a9b87e3e987aee01e98ace051d890a3ed9177a264dccec41e4da6894b55)
(br 91
(pk 6 14 0x6321d79b778af2e64b658e1e1e3ec66c743c5e890799b39d44445398c844b38a3aa70d654bf41263af257ea09f)
(br 93
(pk 4 10 0x1e15ed64cc5a4f1bfa510ec7)
(pk 7 19 0x1d2246e24e896878a03c27c8bc5a1d02703a2b3363c0973173c6434cd1219e2999b1e67952c3214b033f7ce16c98a4fb555028accd8699b28ca58cc64aa33e5974c0e87b2a5aa8cd93cc4858c3bbccf329eadde5a0eac9b878aaa1be9b9c3712da7cc1da9b7aa2d5876652cb31255d3ca0061c4f5de334ef22fb1f19eef190b8ce18ec525b28ec7)))))
(br 87
(pk 7 15 0x46e6da57475b87a6a77991190d77c739b14e526d3c56b6ef39b92221f82c7d181ed5a9ce65648bb85f63f1c05f4e2a5f61fe2ef047ec17e38c99db83f8f250666143d220b271f40aefef6d92d8f88ce6c7d37d0ebdd5c1a4882d94299399da2d35af1fb982c296d9c44e6c7e396d270f868505bd02d95eededd3)
(br 173
(pk 7 15 0x5a1e794628a6f31f571fed268683d6dab8e0587fa2e334d77078fbc937d268b5e4fc538f65d43d6d51232f3c9d45c347216c9e91bf023e0f7b052f11d938124f64727f6a0f1f1c8b8dc370f574889c5ebc9196c6eae26aa3dcbd64cc73f2ee2e1c43dfe511fb853f7a05024b5b23e50b51792386ab88b1)
(br 179
(pk 7 14 0x23c97777b3d5e39f894ed585f24088f3d89e4ef1f792469cf2ee0b32796aebc7fbd0f233d758e111be7d944811d38548b98addd1de7d87bf1e489dab6289b60f236d1bbb9abaf4b)
(br 169
(pk 5 11 0x7c9623bc8e45dee51f5b1788f35e493d975)
(br 177
(pk 7 15 0xe6de5fefc7c168dcc28ff3f6062879ed9e661e8fd1cda9c79494f5bbba6fb1f5703ef2561a2d8ef4da8c4df63ea2ae140b0f2bb6919c844e2bf61eeefc07f30d1f8e39611470ff73d880d324fddfd9ec0a29e5f1db0e736ad4e239e3f1c0b79731c853f1f570e71c2fb1a079f810c6c9d4e77bffd81675c3f3fd75)
(pk 5 9 0xff5b0f236d1bbb9cddd2067a3d44aeb62203f5795e2a7af)))))))))
(br 141
(br 83
(br 75
(pk 5 11 0x1c63eb77311671bc86a58b8efc58ea72b2738b92dad5c0b4726e2b5ed31)
(br 77
(pk 6 16 0x1861b421767a250b8ebea225c1066be82a286790ad61560721ac9e625442a5ab85c6ec410c2f302609c75fd772738afeb855bbc52c5f90b870dc45a8ed)
(br 95
(pk 4 10 0x7b2586cae3e6e73a0ed621d5)
(br 93
(pk 4 6 0xcbbec9443a9612d5dde86cf)
(br 91
(pk 5 11 0xcf018659e53a513e4ecda4b5092c5c591e4442a5ad7162d57)
(pk 7 17 0x1e4ea4484b449971e57b1d5124b14ec860d2093a99e327606a8f8748ea2a6d25b48f8dc3dccafa3bd91cf99e1b0f7961a279a8dbeb3cbb855538e496f590f0eb5bf1f8d8143c083555adfda83e1ee62b58b6080b8ed47ce50d5a874c878cbe4343d5ea23614860da279a5ab8558e1eee855dad72e7))))))
(br 77
(br 101
(pk 7 15 0x4b190ca9fca1069270c86853f21a590bc8e77fdeeb9ebb6b0e370b2893aa0e37323f95cfc87f89ea24af3ea2430faa7964d85595cc55152ac3ed4cb442c3eaae61e71aa8ca8ae5ec7f0c3e022c1)
(br 91
(pk 5 12 0x10d2d89cb499d5b46e5e7307c571a16d51b51139a166fd)
(br 95
(pk 6 11 0xd60e86d1267ec3742a982a890a4e71d41d76a6b654b733d0588b144abe58b7d1bd519d1)
(br 87
(pk 4 13 0x2d52af615545d730a88a5cc6ee3)
(br 93
(pk 5 11 0x1d0f2f510a213e8ddc7726b3343078fb8d4799afd82d0941c510ded9e159b)
(br 97
(br 81
(pk 4 7 0x38c6ee5824890db8d9b05f4ee34351)
(pk 7 19 0x65051b2ac173dec2ec3259864b4489b718e83d95ec4b17897ceb8689b0db8d0d445a8631bbad2ad57285036ab9428d177b1f32b4d12f6ab819ac75c4d94c62d1d2de1e1d0a370b0b45266931d761c53eb6f7b4314cc39cb1babea283e20592cd611593ae4b1361f531b3c0ebadd684160daa8f874646908a0512551af3b58eb8d082ee466c3b030db8d0cf2f7459b))
(pk 6 18 0x89afbbdea4349bcaa9f0da8ade32a1bca8f181141a188b0dbcf37b05308dde450359589d655f00916d30da58f09379cf0da5bda8912a22a19b97491718ebf)))))))
(br 79
(br 95
(pk 5 12 0x7a820592c3aa8b158f9ea8c1b593657355)
(br 162
(pk 5 9 0x2b452b50e836d344eb07513e988518fe5ae0bd7)
(pk 7 16 0x7ef21eeee6087c67d6ef2ee1ee7860e83c7eab99e455eb0e99a58d33387a09f7910d2d9f5e41813b030252a55a25547c5f587dab422f1d05a8dafa0a296d30394654b39c3255813b9abc52760b6b21dbc936b71aaabd9ec321b4cf9ac76b5359f1d8e07f3f5cd307b4d0c1e32663a42cd8ec6e550f1bbbdab1)))
(br 80
(br 101
(pk 6 12 0x15d1715bc2c1dcc86aa1cd741d50a7cef19b7b992e08847fd9ed52fbbd6f2afcfae16f89089942a0b5d96987434c83bf2b7a5aabf)
(br 93
(pk 5 12 0x96d7e43a3eaa47258756fcf2191fd9ec3b7b0b1fd7730b5ebbf)
(br 91
(pk 6 9 0xc0dd47de84f606eaf5b4c8a3ea380b3f49dd5531cd7750d1f0b7888efa2da8f684ce5029152741a0bcb28f)
(br 98
(pk 5 11 0x117973751683beb68f64899caaa1e790ae64b0f5aaaeb)
(br 95
(pk 5 15 0x6ea9a16b16823e96f890da882ed64c894b7355)
(br 87
(pk 5 8 0x12a75023e8dcea6477dca8adcea9a9ea899cf)
(br 81
(pk 6 14 0x14422b7ac8cb36298b73934105341d9e930d3448bb2c1f61173553b2ae443a2de2aadac7)
(br 73
(pk 5 9 0x961ecdaa9cb49a08dc5be0bdaa843827c2de67290decbc7)
(pk 7 16 0xf25bcc9edcd26c0ee439dd29e5d29361c162986595873962b1ade72a5e2c24794b3d99f10096b147b28ca382d085290334d2765423b6a0fb98f21d51547a8a3ade937b7383e882e67c3c79cf0d90d2c2c94db5a5c743e4cc3a65266549a1f6109f1da8806679314aa9263c16f76b6e2179552182bdade0ab7e06873c551ea2e707d41d9b)))))))))
(br 75
(br 93
(pk 5 9 0x773215f90cae1bfae0dfc8748696155cc5334b779cbcf)
(br 87
(pk 6 12 0x1d7c5929addcc5f5998a386358f00e3a4359779721d67f73c2de646feb8ccc7ad6345770f557e0dc4be291af9c1687d7)
(br 91
(pk 5 10 0x788a8b98430df333a58b81687965693bd8ae37343e944f60b5ad37218fed)
(br 95
(pk 5 8 0xae672507398682e081bfbec14b5530dbf55)
(br 81
(pk 4 8 0x15c6f20b219ce8a09250482b77eef57)
(br 101
(pk 7 14 0xca1e0ca27c8743ddcb90c007cbbd52e7bcc3cb735a82c521ed612a2f7242dfc65dcc52145aeea30433a27c855a88925f914b8c713c8cbe5ad2c260e25b9bbc127a71aa8c84d13cadef6d60db8d12b70983bf)
(pk 7 16 0x1443a734f05398f194b38e0896d310a54319bca8db8bae41417d8d6fa8772bd8f42e3050c8a6171d1012558b8f191f5119c563e33c7a4e2b8d0da85ccf15c6e754e64f39692f2821625b8c1692b555410f2d03f599855bded0fd)))))))
(br 81
(br 95
(pk 6 12 0xa9a0c981b37448a4cde988a0744504f42cb2d34486c1f116720bf14c6d466373f0df36555)
(br 91
(pk 6 17 0x7b01b9aef24319173f771f1ec678637ac98dde4571bbc81d4da2e3bd0076ad121b15dd2765)
(br 89
(pk 4 12 0x8612e289644365957317bf21eee9333)
(br 93
(pk 5 11 0x8e04fc5eef7b64c807d81d3b17ae73c558e66ef43)
(br 116
(pk 2 2 0x1955)
(br 87
(pk 5 9 0x29c533ddcaf6acaaa4995c52362ab2724ecaef02b93e24c3452322fb)
(pk 7 15 0x24c15e5460c93b2912448dc36f6d3320dc6452b7c1dccaafc5573138a203ec3d72bea6554867615d442fb55651fd32a8a995d44cfb0afe72acc485c2e86c06a2e9699555eb91065cc51d8e0dd12a20b068a59c33c4554fc27d14113ee0874223e2aac7b51cfc87a4c16a386c163f276bc67b2b87b8ce5aaf7)))))))
(br 89
(br 95
(pk 5 10 0x1cf65126ba21bf6515bd0428fb73a2553d76a4b7355)
(br 162
(pk 4 7 0x1d8e70d97574566693)
(br 93
(pk 5 17 0x3b0cb9c74abbc0521222c5794c99956e69667f2b50e878f96f43)
(br 180
(pk 6 10 0x19513e82cfdc6aaee358d8ae17f6248e566b29b79e81ed7e9260b8e36191d2a87ab9f)
(pk 7 15 0x96aa8900b7aa2d7e729929b396420be62eaf288bfad632aaeb498f0eede0419a14bcf191d35ade32668619bce790d04d62190b9c08cf5e821f54f9e4cf44d534ab787b58cbe4ca58748610cf51bb9d50f3e93fa9cc968401536b7b5a27c992ac12c6df52b4760464455e00884a272f9321f643a42861943d08e241c25cea9f57)))))
(br 91
(br 95
(pk 5 10 0x168176ae6110fbea54dcc5cfd04ae4167f6088b6d45)
(pk 7 17 0x1930c361a3ee61114113ea3b0739dabc05dea2ce7fec571ab9e595ccab1f21b3c83a8ab8dc5ec41ba3888bc448ae84cb4a2ff3952c1ce2ff61b449442232cf168bce71a3e05bed04c4223eaece18972b16d4cf39e4c7383169ccbd8732a4c2997182b1b8a84f3952c05c5a139c44323ef685882306d7d))
(br 84
(pk 7 20 0x793daaa946e84f45af0c1e55aab4d4417d8fb1009736a567a245c352f58fb8c6767a6b5cfcbd8f3ec961ee373a3e82c3daa14c758fade937b430ab025997b44fe7290c7c167ba31c933f17bdb8d57d2d36951da7b6d5c8862e3cfdcc0d6d1773f119c3307472d2191e88aaa36bd8544b3b99f57)
(br 180
(br 100
(pk 4 10 0x1eaae1d4f3d93359f0587a177)
(br 95
(pk 5 10 0x12c76a2570156f2d93a9947580b51f4ae22620aa98a3e88bb947598bf55)
(pk 7 15 0x2ea8b2585686ea6111f0d15541d513d808f1fd60aa6cfd940a47a58f8517d612ccf9e9569a24d66b4b3f1b1cf1c4416aa1067b9d1c6e93a155168a72c2fd055a26aadef615440807168b8c8751255a1554b009cb417587aabf5703c5aa6ddd0bde7a546e25b4dec0955fb1)))
(br 198
(pk 7 14 0x25544cfa71d95c19935541d9e24fd9266554aaa73f1dac7b1f14ab6d19f4af64cf49a882db4aa76556d022aef96b83abc48aa159f120ecf5b25aa7430cecf011723a4c06d619a55b512432be62b28e8606d794cd27c874a22d0ce1a07d2a68facaaf54ed61d639e538b50cb78dd1202f32655af4b)
(br 101
(pk 6 14 0x1fc31157835027aa1ada227c868f83ea852abdb395768ee0e0402323382d04a8f9321d2af2a598673bdf305c1699cae7e43ab79e45c37d8505ae7e4287f8bf)
(br 93
(pk 6 12 0x1548607e0eab6b9c91e7290d2c51f465f31c6551f45ed6966b0f0a3a59058ec22ce6bf79e0d5a58773da643ca3e939e43dec2b6b5bf)
(br 95
(pk 5 11 0x1532d3f41c660ddf3c9998bd4ccfb656b55)
(br 87
(pk 6 12 0x495514bba4d1c08d50aa219718e955c6ce2abf65d304417ce95161ecfa3982fce06c534a3955ffbe25524fd2d01a2fb65553b)
(br 73
(pk 4 9 0x154536f6d315f92a9f02bf49259749c7)
(pk 7 19 0x1cdec1eb78f8cbdc93b828f3499489a27b43551f0c92d94755f1f0c0f2d2b0dcb14e5d6931e0d321434ac3ca6685473ca26428e994e6ca3211a21fe203506ca2e047f5bc5c6e7540f330b559544c3f68649850bf47732aac705e19e54417e927ed960eb8a4b6555792aa27c70c72c2b0cf61273654319bc9e688782fc7d2b)))))))))))))))))
(br 111
(br 95
(br 87
(pk 7 18 0x9a0d8d23fcbe83217d292b8ca0755efdcd9406d4656c52abeaa69e0a2916fd4f213844523772ee190ba65148c9fad8555f5d4779eaff674a92a4a8da8d79e9ea222e08d9b7)
(br 186
(pk 7 11 0xf4124fb6af0d225654e17fa1b039aff513a68c11a89c8a6ef2114cdb51915e8dcc5e951186d1284c90c32573ae44a36a047cfe864530d02a8ecb988c7a8ba329a750da70e84706020a8eb9dabf)
(pk 7 14 0x8d6b85d21bfc5c2e95af4489a4f337eae5dcc48398a8845136e5e0d1186bf7f9e64c7a7a8a0e86bf13de64f032891a5d2e452890c544e4cddbbd5de124d3452f754a77a687c647486f4af2a0e505351940ccdff8ab49b389a8d4469e6c7c74af4e2bbd21a8adcc59f85526b915dec111dba114ddf0649add9d9)))
(br 87
(br 102
(pk 1 1 0xd)
(br 173
(pk 7 15 0x7e3ba318c1b27031868c4631a48109e459348c25de0c171c8a6d9f8a662d80a0d3ddc0f9752452024f3215862b46dd47c0b9985197fa541397d91f449a4a6dce19727247770a32c4eea475f)
(br 164
(pk 5 13 0x1700b71477a9a4f67ad86998cc72568f8b2a774991d9)
(br 177
(pk 6 15 0x494d8e2a6b7a78e452ee340056f2be069eeea9bf093fd340417bf0f0132ea1fbb848fd55d60ccc2dd1d2a32f5772e25f33825ec27f86e668cf9dc5)
(br 110
(pk 5 14 0x20cccc0d063a3a9c8370f468fae4cde066786777aea1b88b38e73cb7bf)
(pk 7 15 0x16ef4cdb88bacf3d43d5e85d9579b00cccea4d0111327a1f22c3e668bf5e84e569dc1a66b7b754f56e6417f75366656bd2e47396a6c12a21b24ca1757c1ade04b2813339c524645e66b7dbbf069980bea831f20e4bb856bf5bccba892a9a0c5d3ddc0d7e655d9c65f08fa118a69d99267caa340196f32ea069d64c7502ca5b834c91bfb51b))))))
(br 180
(br 106
(pk 5 9 0x7f8ca244980abdea5e118a526ee73b77ad909af547941f9573191d)
(br 186
(pk 6 14 0xf48e3920abeee323479049128a533838f9b34d06f4366986d18ce1755ecf4a86c3aaba71e6dea44e443605f8a56f73)
(br 177
(pk 7 12 0xa2c4e957e3eb7a4c3f49bbd3ade34237e930d00c7c05cea63d2bbf24ca71ba57d82557b6eee1fa9b49c1779276e31ee1e29b9c18ea0167c1b9bd06727c0c4647831c4521f45f5030e87b3c721c988a6345)
(pk 6 14 0xcf1895fba880a24696f0b5324d25e6c04347115a14059e69bfcce8977012f061ea1a1d14065c809f0e4ae1af7985c374a926ff9030fa542c1fa7e2a637b835ef32f))))
(br 177
(br 110
(pk 6 16 0x9174fa71f179aa50e2018bea64711c55e504912e23ba99b0258b38127dcddc4ff60c0b8f829a279aa06ef4e1e8bed2874639e391a7a297784f4391bb9d38cb3)
(br 104
(pk 4 7 0x2121b77330e1a5727aa99b75)
(br 89
(pk 6 12 0x85ea2f2395c38d38e5b710a9fe37539265e38a3009d6f7ea711d783132a74ac18bc0a12e0795ccd8bd94cba9eb373)
(br 84
(pk 6 12 0x4c186b290fd793d17c48ff3d545d4e5c73d4d03880b385d3e1f4d498780c5e2baa631ca345c2e1a728c46f4ae0168bff3d018699)
(pk 7 17 0xeb87bd27884ef5317a8c52663ee626a1d0f0caa6c5331a980afa62fd1384a78a47eea852625d5bf2a1497d469999034cd8648e3b9bd42eb78c98a38dceae6eb8577a1a8c653526e69e030b81be98b71174632930c918e7bc7cf4ea232699498648c534f1f73831489a8c642319371694655cc53dfe533a7)))))
(br 173
(pk 7 21 0xf509c65120505397e8e508713f1a4d0548c1d7fc1fa755367c42347c8d88ffc9c44f4be9af50e80ccc65f503190f3ae462e9a37779a95128bf8bf5721a9513ffeb690cd77773c35789557fac5cd72b4532f3c8046e1ea20dab44d886895b512f2d70f1f01994cf4ad1bdb57d3836f22f0bcba9c0e8bc875e1c8258a2591f51e5)
(br 178
(pk 7 16 0x6501006662dcb99bd1495b123e3728945eabf74a0e9ace2b58abcbc173d672b4bc0d45effafa7029f9b4232bfa77d44a970d481813219dbce7ad78c80611bffd186cf72e6b9e8895fb5cbc5)
(br 164
(pk 6 13 0x1e405a945d9e1769517ddc8c2a4cbc1a91deb3d17c3485e86dd2088b86d38f99434af0ab3d6e1772f0273307cad15a2997a24595)
(br 169
(pk 6 13 0x3cb3995aeff010b61b47b5d443cf5018f5514d2b9906de4790244e9ab7990c80879e6d70d80d5b9455957316f2a32be46d2ff9ced72be955b99c221ce1bfdea5e3d45)
(br 110
(pk 6 11 0x1fa680abe9d440f421c4031fff2e50bd4afbd3fb5cccc30b8dffcc3b5cc37aae544532f)
(br 200
(pk 6 13 0x15a2e9a2357aa8a70a76d5e3289d9e237a879e95a1a114a9ae6b7dae232d73d6e90a607296b8cbe8dd0e9419eef5732f)
(pk 7 17 0x44e7a95aff515b85ca29a04abefd5a0f79ba4412443d0814d0ebe45ddcee48817e64a21157918cd39e6c22476be53fd9ea2328a646a2a4d974aa85329ed703376be534632374dd2bfe40cff24dfe6654312eca6665119a88a6a4d8c655f9ffdc661a38b986526b60d51ba612f)))))))))))
(br 87
(br 173
(pk 6 12 0x3d46e2b772e435ec31f3a491f882d7c9fe9e876ad426acf553d78b4a9b2995dc369d08b6cc721730d8053ddd5c84362d5b27bb87e8caf68428e156d5c7c7d1f95)
(br 95
(pk 5 14 0x2d8ec5e427e4f0d15adcaeee1472424f3f5381b2770a846c27a341c342ada167)
(br 101
(pk 6 14 0x4f39b17775396c44760fa4cd3f510142e61472ef644ad7bb8d8fc042a1770542eeaf4adb67)
(br 177
(pk 7 18 0xac426578a13ae3704b9ee254caee638345d2c0c7d34072a4c70a844327ca99fa07c2aa980b9a790c571c2babb90b9924ea2b73627337e17d783ee6f553810859e027dce39fbb99cadb89a4da7017e775bc25c2b39)
(pk 7 14 0x11906fc2a48cb8426b06e6c3456b70f8fc6a4c72dd1c3d6dcfb853325616719e9a95786b7198693dcfd4301b1b9db3bbd2a73430f279a2cf56e240edc2dcb0ddc0d9030249859c9036450a6a1c711)))))
(br 81
(br 104
(pk 3 5 0x20e929e2d3f)
(br 101
(pk 7 18 0x4d4f4490da6f2e639b44ae48919d6a43f72220fbb4895380ad594ec47f74fc405b912fbd6d8e66dcc5a92013f1cb716df105f41135739428d3af6420eca7b1322d586d95122488ac8fbcc7b7)
(br 95
(pk 4 10 0x659a9fcd870cab31c559717cfe8b55f33)
(pk 7 14 0x7933218ec5e66c51fe4316c8891e437a5ca24f7226456b512f4efe59eb562b0c83dccec83914d5c80b396f4f289a927e3de46ef43552e8bff01ee61b474599ee7943d7cd9cdbcbdaf1ea04ec15fe1539e79d2421c2708e78aee6cc723b4c658f644901418e372d91f3d9c86d314ccd88094d5795f723cd878cd933bfd1276268559c8689c8c733b7))))
(br 93
(br 173
(pk 5 11 0xb8f882ae7e2ee6ef067315ce611f85667742790f177afc7dcc372339014ae5)
(br 180
(pk 6 14 0xfd9e24d89af36c0d0404918f94284f0aa4bf0f83119fa486faee4abfc8f6eef8404da8c180bf1f398fc77720c5089cb6167)
(br 179
(pk 7 15 0x29dd2fb3d2a5687944761f2af2719d29aa5729ea0ccc8e2a10e6dab74be89c3d35af32a1694088eee474ed29eb9e195de7be28c2a270f77337f6405ff1b87fa1138accc3dfa319b987857711c3642165a3da5e0b8e21a5bb3c5af5cc34297dae1936c38e3c43355c5ef4441f41a78b45ee6148ee75f330d25d791f730a833323cf3f15)
(br 177
(pk 7 17 0x421e470a47571d716fa86691c8d3542caee471de973c33deaf31db42ea183c8d45b46eee5e0fb690d463850f0d7aef0457730a0f23f4e49a99210652b0978738ea2daff171bb79dea761704e48a5755287b29220307e94e74e04a257048b6c180891ca922b46151387bb99bf1e8daff28ad1b985330d031e7a8b986c715)
(pk 4 9 0x1a635b8ee6ef94cc1e5e3b)))))
(pk 7 13 0x16973962b337e0499c205a92892e2b7e3e87711cd8fa6a11c8e6d35447173089247fa253c2bf4d09570b50a6ed0ddcc4d736089cde1c25b4ccf2846ee6662917c224389f47acd95cd08d))))))))))))))))
(vacT 90))))))))))))
(vacT 131))))

set_option maxHeartbeats 0 in
theorem cube2 : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, false), (144, false), (123, false), (153, false), (117, false), (105, false), (99, false), (96, false), (121, false), (90, false), (87, false), (136, true)] (rootF 4) :=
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
(vacF 121)
(brp 90
(vacF 90)
(brp 87
(vacF 87)
(brp 136
(up (br 156
(br 180
(pk 7 15 0x3e71fc2bb43a3f90eaf99602e94c777e9278261825b891adb747ee62448cb046921fd6e2624a3c1521c3a5d8691dee28e61e93bb32809c2f3871650d0bc9415db76ff8215f90483b454a4f6bf4f4e904fe00df5fabe5d1475953a91)
(br 190
(pk 6 16 0x730039d567bdd855f964fe254887421c5e194c8703e89b292d1bfed8131d1fd9c5a56c4496b204c3a1125db3f8351e8bdb0e9fd66bc09effbc8fbcda74234bbf3ad9fa445)
(br 200
(br 194
(pk 5 7 0x1bb653f8fea9af1282a7a2f5d25d0aa24bc5)
(pk 7 17 0x12dba44b4cfedd0b6b8ee977e58bd65e6c9ae250b7649c77b9ae89594b17a682b99fb189ae974b5c09c56db67729b1eda44bbdb0279a9a6132c9e8be98f9fc144cee9aa9b1faf7d478280e967a4d7259138ced35dbb8b8f95f77147896f3603aec1397b981105763c11594d4fe4b939e41a877bb258f12c965d34c511e8db6bc25918f035f203f522493baade5))
(br 85
(pk 7 16 0x1e6d03a24088f0827f41f2d75261de6135d763de64928d31e4149f31a6ee891e8cda960f04e5e2387f0386eea4b44928f1515d2fb677313e7150fe1acc6151de62836fa1f6c507844ca072ddba59949593814788d434cbccc4aef9db4550e790f5b0a0756c3ebd3c152733684ef4e72e87f4492abaeb63)
(br 80
(br 82
(pk 5 9 0x1e897cc278686a488cb62b7256d0dc1eaefa624b49ade5d)
(pk 7 17 0x598d68fa4cb49761d5b7e24e438923f2efa2cd748741932ed26b21d09bf2f25d411763f2ea3aba82ca9ada6cbb1f1960a4d27de6b719489f98feca9addbf079f8fe6a8725091651791a0adbf7fa9bda3f5b6d1a7ceb6077d175b25bae3f24e16fd1d6e25e572252d3a0f87fac4e8eff3f92d8f887f54aba3a1f312f25d7c5))
(br 110
(pk 7 16 0x1fc75762255d2bf98e8fb69ffc5dc58c098fbd2438d58fc7d770d165ed8f4fc0ff8ddcdddd5b89795c3f1adab1a592e90e779192ed9b689fb1176e63e7f548e889277fdd4bc975f)
(br 95
(pk 5 10 0x49aa526edf9223fca1f4396eff12d8c4b49db)
(pk 7 16 0x44e1320b28f94528c4ff79c35e3656c497ceca3cfde267b715d6ed31c989b865a4c7d5efa8273e744e6726a62d3370389332d1ad7904dfdb80e978badf4e5bbb28f3c5fc1226be1f8f5907971fdc44bb24688d68f3f625e3d471eb70d7711386a35af2fcf4b4a0b983afc2edf8e8fa443e93a6a7be648177ea6d07d3d8d6b711fa9b575d47f6e3f1a26a04f77dd9b25))))))))
(br 84
(pk 6 11 0xad0f2ac2ba324e9ae3732eed53b6425235aaa6651ca4c79fdb837e6af8db776a9d7975)
(pk 7 14 0x1fa4dbb0df524c7d1ad1cba9b88dd26420d43ab5d5f94db415c6f36446b7eab5c5795c3577ca074b2dcad61a4d6b8ff7514963eacae3375aeff03979cca6cab7f96973796584cb73a97ce8fd3aa24ee4e0a1f6b43fad7bb0faf7cb3102c248ff88d6b8f9a10fb91187f49927b79dd87db8369a1bbfc91143c4a0f1b84adac8dad7f81c03b6dbba89e71f324e55d9b5))))
(vacT 136))))))))))))))
(vacT 131))))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)

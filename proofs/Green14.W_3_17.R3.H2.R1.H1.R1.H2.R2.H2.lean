import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for Green14.W_3_17.R3.H2.R1.H1.R1.H2.R2.H2.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H2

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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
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
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 279 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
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


set_option maxHeartbeats 0 in
theorem closedS : ClosedP 6 [(133, false), (129, false)] (rootF 6) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(pb 4
(up (k 0 0 0x0))
(pb 5
(vacF 133)
(up (br 127
(k 6 27 0x1a92eeb78bb30a6e4ca99726e11cb38f333e23c5289913e2b45593d0ee136ad867abe19a304c712e2545797b)
(br 163
(br 118
(k 2 1 0x6794b)
(br 203
(k 4 6 0x469eab68d539e55cb8977)
(br 82
(k 7 35 0x604628f12f63cc498d11c2284b32f66145785f2b62b45e8f333a304cd0789573149d1de2ac1ec8e96a14236cc99bb16ac78a68f16b42e4ab96244436d711572a49d879abe1b6c88a6ace2ae46870a7a29c5b8cb2a625c648bf)
(br 175
(k 2 2 0x34ca58cd)
(br 101
(k 5 16 0x891ea5e54b25e22c2daa599e4f4b997130663cc899512e36434cc5)
(br 169
(k 3 4 0xf52ae24cde897)
(br 123
(br 199
(k 5 15 0xb097918a5346a8f10bcb92d18b2b261c25686993a2345e56f3765ec508a9)
(br 185
(k 3 3 0xa12ea6d8bf)
(br 91
(k 7 27 0x3e9b256cbe87f19b5ec7085cb021b6c88b30d92de5f879b4e3b212eb091234c28c87070b0254b765bcd595b18266c2b8f312e2a46a9811a6594be8ef6645ed6d0a315e688ea9262b2468f6959392754b0ae23aa4a88f0a30892ac23cd30a92546a89d2d41cd059911264ec579591de304549c911e274598b911a4c85f86c99e34639ebd95e0dc18c5311e5b4b89831662646d8952135fc9b05cb163549f)
(br 200
(k 7 31 0xa312eae8d526c224ab93a1a2578c5b522dab2855cd35fcca8b6b5a392c28479222ae4087855d284384950f16e43d8ab93e4bcc18518e13bc798518e12ac6044f95711a548b2ae22fe5bc6b58b1a277cdd99f3067ec5657d1812a4305ab25e224da9c332a6649e971372bd8f915d2c223a449711f22aecdaea1f2564ad0d32c45846986f29a23478b661b25ed77)
(br 184
(k 6 23 0x27d935745997b3762dec0aee3324a86d95a1e22bcc50e12fcdc96118135a5e82accd3cc5dd951a62c4335650f52fa55c70af22b2e187ab664bcb38f9)
(br 84
(k 7 41 0x59cab8f794b2fa56dc1604ec9a533e7ec519eb3ba35ee79ab15e60cb38ec9815dc3bc9d16d1ec23cbf1373341a4ec8d19c2bd89b9a33a233c951e6ae86c97970c69db31576e4568ae8ae99e694568d31226d53d15d19e3345f98218b604abade093534d10e12ee6645a8ef204474a698a182534d38f326e4692f1f2654ba8b1)
(br 95
(k 7 26 0x53428cc098314d2bd5d19e6a95d19a6b46097b1de4d8c08c15f45684095625c354318519de4e85fcc193611cbb877ac27ecda8972fa5bc55b0a16a3046c8a124cb384d9772c2598699e62de675950d507f574b08b31824ec778ab376b68678d31deba84d84dda51aa224428b9364598ef27c302ae92a06326c354b9142234a6b661b22f5b916214667cf9)
(k 9 47 0x9b19a1aa488f91b26dce786c85caea19a27d9f3143e4470ef20c5b5671c15343359511218a708f135e3447981f5811e25688e8892ce5dc5e9b7316be86c84d97ace8d8b561f21de5e8892d43847797d15a2d5830f60d326c6299d1f26ac438852f2654498ef22c2baac8f523436c8e8f5255572fe3bcc28631066cc4495b18a6747c85c9b23ccbb8670be2543d88130671cd588d2ce654279990ef27c488f11162d43793a16a6047c8db1b227c408851c31b64e9770be654d58bc91a3c4d986f36e3cca68ad2643846d9421c227c7796d4ec0f133c7a89f52c5088d12658879a5e1b2384778609222bad796708b1e69d8e1aae3c4689ab2bc36c798ef4dc73c674c09e61de69af613a5d4578951c270c58847aae2b4419953061ecbb97b142b781cccd16a11e3b26ecaf1e21cd5d2ce2043bc5797a1deba877869def11e7455d067114b08a10bd2443bd751023c4475670f34bc6a54d0ef1cd8b0f10cd604ad0cf1e6c18668992c45746693a2b24685a8ef1e6304930709de3cc8718125433c564cd27cca8788f35dc5e4db1121aa36caca765582b4398de21c4799f16a20c2d93b37270c3d893102284788b111633e4f8af25c2bab085eb561720f6b7977604608c0b3e6d4ce85a8cf5f42d46caf21b22f5370ae9a6254851752b42f423cd32743cc971e233e2bc9907aa9a978ac91a09b34c6295d5940feae96517a36cac9772ac5e4c089b12a6d4ce8ae93a2acba97d1a64dd7b0e115e264978b2bce5ec4697933e25c4a89d1e2cc8789621a517a7b42997b314b693710e33c418b53367dc4b8f11ea4f826cd91e236c439ab13e5087887c9b2499952cc694e08cf0c54dce386f33a0ccca85f10a23acc98b18b27cc19652da0ee459b72de4bc4487b09f19e5785d4b93e4d68d115d2049d87091a2ac384ef0ef24c568364e128436c9713b3cc34ccf84f9663ccd595b276bd8911623c4a3))))))))
(k 6 35 0x55d8116624c408953ba324d48c12ea64cd289d3723343d92f13e2d4e38d134e60cd585f27a7a93b2ee284b998f12e3ccb8995))))))))
(br 118
(k 9 51 0x1750668b93d5391521eabc8b0b0661455d712d634ecf97d0cd58c3145ca9a1443488531a2aec0a9a6844b99109a6744893913e66cc19bf14e2acec8ad3aa2544092f352654bb93d3823cc5887f1574d4534773c44e433d350cd584b99711165ac79b262f22ea9c96339e3ccd29c70e63bcc28bf35260cb597d2e24449e8789611a2bbade2e230c33c5b56333a5e49c9971535c452d9f1395f447a1e2da3b9832ee1e43d8f312a5ac428d11de2fc6db322da3c47a85e8ef27ab1b0e05f2e45d46e5634e430d793024bcb88d126a6583d4cd14b272cc9795943345f4b084318a67c568d2152498f539e184b688930a5c497891156444b187729a7087a85cd4d18a7547799f35a584ca8952e2184888b8996b187a9c2c487894d296214b289c9de58ccc8429461c2d49913125e49e97d0ee3cd7b1390f5604604bc97a6745b5731631e23858730a0cd3525fcfe98f12e4f5392deb286893d2223c5990cd1c23d5a11530f12be9cb221e21e2bcb3e1e257d7b1535c47994d3125ac52c9362c6342249e9571227b45c8cd332654469872ea7896526a3846594216353452ccb2f264c6097b3166a4ca93d2ca648aba6e161382668f529a4bc5896b1923cc4d4cb27418e24c4da1e2fcb28db26419a32cbd87f55d3b)
(br 78
(br 100
(k 6 29 0x2849e9590961cc519672b62eca98c50cd52c5e8c712a2943b8669b2444b993532a2d4ab8669d14ec55cb923a4dc7c8f3)
(br 99
(k 9 43 0x3343f87b9361de4186709123c43c971160f6518bf16a0ae508772f21d4378990d96249e8c11a63549785dc97a968e887afa0f6474930bf1b45dca5aae11d3dc97957534474ab92a3125580be7b84609e258bf0e24f8604978b936a5f4b38bf2ae8e8992a4474b118b2fa2d4508ad10a1c43f8ef05733e6d8c095215a4c9910cd634ce86697e302b39170bf55c4bd730a35bc4595f16232d6310f25e1464085288e1246589717e45c338990f32a4568831561d43687112a29c5a97d16223c9b8c10de57c6a96606e19a6a9760a91ee6698915919a8795709f6cc43c991632ecea8b331a59c6a92f2f2144d59376543de17a6caee146668a514e64cc89d9356634bc89938659c698b3a3a10f3548eafa1e64992f29a4dc264a911d61c4a8b50c09ee5c86a9420f73544d9373022b266956386218a69775cc8b8314f727c2e48e96205626d57157654af18921e5bc5a8c12fa6349b91d0d92ccda97919657c529952ea664675972ae2ec97ad6142272699861869a89c8cd54c35511)
(br 91
(k 9 51 0xec99713d27658cc484723456d8d0cd2a4575810e209a448669162763e86caea30ab08f740e22cb307630a539e710a11c468bf1de1844ec8f16156c2fc990192a49a8ae09a2e5ed1c320436c518911723d82767ab123bc5f8611126c4429750e21723998d306304c395f1024b82b8f30bd28c5f10f1e634c4688f24c276c284d30c29c5656f18530cad8bf3e43dcce9630d962457cb313930c675750c329c62cf926a24c799360b31b622cd99792be43d3929436c3e41f55d3dc879b11266fc9a987312634b395f5cc43c69afa2765582f96711e1a64389dac63b83e49b11e5a82d4f52763e4ad0ac9f22049d98a2761ee9e8f91323c87aa220f52cc365813de65c3dcc51521b25bc810c317c1eab79f22ac308cb91a23c888ad26a5f4ec8b517a3bca10698d918a2fc5097335e2cc9d8a510e9c8f332c3cc059a13ce13cc68bf37e5e445c214dc11a2048b95d4e48798910f3bc7c97d31a6ac548a13864dcaf0578568a71962a4e387d4e4d32ec0c116a9c9862f4bb8ef1362b4408c51667543c9111524dcb98571421ec9d92a0f733660c8b9df18222c469bf2de4dc9a9813ce254ad9cb2fa2ec4c9c31262d4488ab1967b4af9752ceae8469a6b58578bb93b3d225cbf97d15e26cb18812c26ad5d09a2b4d995f16a2fc09a7a9862eed28cd13d59c629731661dc25ccb1f25e49b99535412a77a3a11d21e684f715d564da97913215ee088b3622e6b393b3662b4549971961dc889172be2849b93514a30d4d15d17d19a5990f0c556c3d5750ca1e456887a9a3cc8e8bf13b28c334a90474879b27b8972ea2fcb90db4442e45f0f72ce5786d92a166498cb07322c43cc3077a72cb88797f2945a93726a3e49f1392c45352f)
(br 95
(k 8 54 0x7bafa56c24cabac2ac9b321e1a734d6312e20cc193522e63c3397711223c5088118236c23c355c308f4e41f98d22e4d42397f3021fc4ec9321e36c618be9f21b66086db06444549362fa5a8bf9571a68e82046f1a622cad8c30d3194c68b530620cc48610ea13c4a8732224f4508430da2248b88f26a304568479261e6be90f28c0d9564f721e598798ef2142f623d592fa2b2699692ae4d5750f71665d45a97d1e64f9aa3ccbe82f15a6344c9f312678c5a99b23a1bc60d632e645c889951166d4c78beaae584239790f36643cc8535e5bcb384315277c4188f2ea304618b31a64d47cad61e64dc3788318f55c459a73825cc5987f222284428db35623cc089904d30c4f8a31524d54d09ea1ea988e8f31f25ac870a132c58469abe1a65c81f24089b0be5ac339631066a85715a22cb7937312264488a92ea2e45091735621caf98116a24cbb069aae588879731e6604429752a64e49a8cd2ac978a5)
(br 199
(k 9 46 0x272789721f25a8ad07bafa5199b1612643bc7518768c584d910a2bed089126e386bf87b95b5dc4dd7337e122408e1af628425ca99661ea4ed932d616158d6f1dd126784de9e510a7549b99b2ee684cc89b36e6fc629b31ee6d4bd9d962c23c698d92d67444297b1324dc468cb2a456d8313b1a65386a9621624ec54d9d16662cd28ef26e6684f595356334b089135e60cd198b31a744d0977142c289b95e19611a5ed392945f46288d3ba60cb993b162354d78a12f65acd39373ea294e29b13227444c9cf18b685970b4ac61b69e93b14a794ec8f714223cc98af6242947895730a4ecc595f306a69110674d92765bcf504daa6699891de62c7c8af29a5857904e56955c16cf714a58416d770ef28c55c53af62a6c5847922196c98878c60b64a88517a60c32caf1662c43dd4d16a4f81ee6c96755c664d30f54f4588af0a71eea68cd1de69cc58b36043d4334c589316260c2d9c316a4ed392ac56c519e62ae9a8534d94bc26e2ceb198930a23c4d9732fea98b7af22ac4f89cb163dcb58af33e684c09a532e1d4bd8f330644497aea34234d1d)
(br 101
(k 8 39 0x1b26a99f1e61e62cc971b67a834cd556436c8794e1b6c8857857a1eca9351161de628a5a22136498acac2534314c48db1a6b18ac9421b660855946668d918a0044d82715a3043e99b2fa6ccad82d22e5e4d79a72ee4bc559350db28c539861ea3cc57972186296c4b0214b3c44f4f527c43c6997615b43c58d4d5cc186b196a2c69d89a87a95258c1b84d3222ec5688d1b65f4498a33922bca686a98a304ac8a12c25bc69aae1aa43c6996221e45caf8b78f1356a5857ac65f46984f9261b62b24fb022b6cf8338db754d392f2ae4d45d8b52222c5750699e22c45090e03d56f34cb1a725e85848886107e2ad0f5ac2bcaf90f1e65291d)
(br 97
(k 9 45 0xa14e48b8af916764268451b63bc69935135182568ab89724c2b44b93223415a7887912a304a906d9deb986a8879e25d85ed0f5dc14e6093d2761f42e94d0926244b9370da15c3c98509a4389c8a92ac1aa4a8ad2bc1b22a50f126134bb86d9762bc9f0870291b2174f50d32644696a23c78800812364459690525e4d32f64dc9d88313e1145387b0922b4468990ce2846d9772e62aea69721b23c55b0791de4887783c96a2e5110b18a913d624675592ee7a91135e2ac7795d1a1535811570a22ba8798a0d35a46c8788711572a4a98931424b8b490e26ab389eaee316448ac9222a65586cab611e5789c89233ac093709a445951392aeb0858d972de7a8193022645499f0961b5391dd2ec3049c9166bc234910f625c55877af6284bb89f1065cc538671b24ec9b95b2c2134628d52f41b69c8f11222bc888d93121f41f48896a222628479161debd8878f12e422c878791e2438731532ac1e2ab8ef6043c45711158423d5b176534b989f28c6ac5dd5313965cb78789462723e84d34a5ec9d8d91533164f84e469ad2c683c8d9176b99af15a2b26288795e1a64b878ace1e245843ab6272c094d0ac95eb08ab152444cd157136614284548490522641e9a52f624cc488308e5fcd1b2e1f43bcc533222436d7d15621c3987a9765849a8578f256c6148f15a2d44f93b2e65dcf90db1f245c4585c93e2f4179771462bc43c4d09b0b44ed4d0c55bc558c126a1c4be8bb11e234448ef1222d4888cd2941461465e93733e694c898d3866d4cc8db33629c54dab0a35cc5d84896a11ec49610d36046057d4e4ea95709a21e3c4a50bb27c55d7b1392bcd78adace2ae2bca926a445751671571735350f5ac5343c4d32c44e47a94d1b6244559812d63e4b307a9b29791d)
(br 88
(k 5 14 0x21e668f327628cef1a64744743e9720dac49351422cc7c8a5)
(br 136
(k 5 15 0x354574d33544d8ad0f627c5188519a5d4bb95b1022e4f5)
(br 94
(k 9 44 0x6754b2c60f72bd771594d43f8e184f4f55657d0ef2c6ca9170b7ab258cca8d569c1bd7b3b22d2c386148f55c34c7cb022de3546057d2ea6548b8450843049a9395e4565610db1de9d86d97610f36c7996127666c43935204296c588f0d6654e49391e65f44b8f9336584c093560c36c6aa6e179354be93b26e21eb193510e45887ae61a63a67c8d52f2234bd8cd32a5d4c08f359c3d4b393b26e45c2896110e5d44b88b3366543f8a32ae604931b20d534c4b82346ca72668f9276af8b18d51de26a489321764f83e4ef1b65e44c97313e66caf93529c1ac830ef1a68e859d3921e334b089f23aad877a5e0c615957356478798ca29c3d5b10f75848b88e92a1ea2e8af8ce35e4489c9321ea1fc8b13925c65d7f03223a4888795e0c6e39631635ecc19812ee5cc9789f2764dc308830f63e46c9720af1b21a6bf89bade4d44ed673dc62c1912e45c36c870db26436c6cb0632eb988b0912ec15eacaea1b24f95f1264bc5590f3141725bcf51b23143d56313d4748b86c91d26abb84e4b1a961b2ce8f95e457c6d94e3b24f8bb0df9b29b86d95626a3e57d1264bc6a9732765983ccdb197334bc9632de1b44895b26a25c7a8f927622cab8bb23a2acbe94a10f3bc578cd1a66549a84d8f52043e4890ef17c43d5f3225cc57cbe91d27658c9baae0f736ca717d26a458698860f93d4bb043cd323a478a72643bc9310627ca90f326e4f4699351f24bd6b0f506d9592c64799715718c5bc8b16359c419c709b2cc3d8932fa9c8d589332ec58698608cd674ab1852645a5b512e3543e5b13a619c4097714a5cc5389f18a4749b92f2d65846caa61b24e487858d392fa6f4d32d40464743bd3b19a65c3598113b1fc4188797226a9e88792e10cb395f09629cdb2a617cb596f1665ec978f30f7354a1)
(br 82
(k 7 27 0xa7276628b913b4f4478f50d94744745c8cd55c36865cf73043dcc494d30abe8878ca2c67887bade1ee9786691d1824b9531de29a272798cd2bc4585f0a921e1f4af97612e5649e8f514e5e477a6a1ee3785792619a558b5)
(br 90
(k 6 24 0x4caa65ecb087b1726f4bc9770933cc6a93b2b643c2647c91d2a64ecab10f5ac2cca10f912eaf90496339a25c5396b26e5748e95b276468779025cc4f9570879a65d935)
(br 186
(k 7 22 0x764f71de3dccd1ea2ceb99b62a46086db023c497893056b0261d8915f55c1b69c9a62b258c508935f42e44dcbe8c131a2a43a8f31a61b47c9b6cb96f0f714b34c509760ae982314d3137334ab0d303c9e66caf60db52c5bcd3474b5935)
(br 202
(k 8 26 0x36c9c90f26a18a6986f27a17f3dc4688b21e5c85d8f92f64d477b2216934cb31375ac43d891262ae3546353b1de578789321696744e5892be54cbd9973aa6c82ed3b166b38354cd13d364ce8f12ee61cc68933e26c4ea8f3704276b489c99a5bcbd8a7166264c18f327a5486d95f3322bc698f31de5eccb8711425649aaf20b936c7986999a2ad811b25f4db1de54c3798931643cbd8832ce4f42e4ad1e22ac4998110a3cc578711664d49f037ad28e92f)
(br 79
(k 8 35 0x15e7789b84a86a95e268a70da204308990e23042388d25e2ac8793b314428a90a96043d55f139296568c4ab61aa52d7d0579b226e6297203898a3cca693706d124db152584ad91e1b22f8d98f909a3347aaae0964ec558b92be6442398126e70c799390be25c7889165c8e8ee35443c6929a5843388114e29abf8891664dc5182b0c51f43194b12e18a488af09d9724a8608ca17cc088508e3c49795f2ec3bc93043d5710f2a4568952fe64cdb0cd52c2386b22e25ccd8f310a2645389115e18c9793d0ea624af9673023c4870ef22ca9935)
(br 169
(k 5 9 0x2ccf50d92e443cd51d943d391e26344591d2ac7c977)
(br 192
(k 6 16 0xc6abe4f44599f2fa4ec3d43e47aafe58ca69ee3c48e83e4d35bc3657b0f51e25586995e3bc21c558ef3343bd2f)
(br 81
(k 7 19 0x4ec3e421eacb3a6984c96f3643e49a9971361393e4d355c469373dc6c90f0b9264c191732e5cc788ab2dead85c97f0f2634eb85c9323349799739e2b4a690f58c34c558c11b24a83e4b9182498ab8b31563bd1d13521e5d881)
(br 89
(k 7 28 0x1b63cc6a8f10f71a13c49c99a37ea699b0d310f3545791e1aabe84f4879eac386a9421aa15e789761e24a86c9524dc34c6c90a19a559350d52b45dc668f91162ec3798215eb082bcf71e222c509bd2fa59c5d93521e5c86a92615e67c49a3a1b29783c54d5cc1f2499221a6b593b)
(br 196
(k 7 24 0x19718a1ee32e6c8c54e4ec8f121e23a4ecd50f319736c8706d9ea4c83c4f35bc3646d0d35ec3d48b0d31344ed8d07c9a63c4878c52ec17cab3dc6985f2c662c37937042134228af22e3e49c8d926a21c338f36744ed6110f1a63cd6b25e27677973)
(k 9 43 0xbb8f91b25c8af13b1a66a9171e243c9d95e6ac1e95b0ae1642e8530ce2144c93d26a5bc810ac9e63e48baf60f3362628b9346724428992be43c6da9a0c52bc7c9175ac0d52bcc52ba4d4879172441aa67c4d86b03225c4898a34c5dd7f12669c4c85927a6d4b786d47443c36cd565c45c5f09d98a2e42885732e5bc3d8750c51e65ed1d2542544d86d86da3a62b1a23a2047113520c1f25c99d31a24436c7f26a4488785c9a64584ecdb0f72762e4bb8992d643cc695ec585d8f90de2244195f38e11c388912d622cc597b2de6748b8f510f354789823bc4e41f24da961743d88b08a1f42b9cb10a59c4a96112619c9b8832d643c3c8bb06a98a5788129a3cc2f9564bc2ec578f31165bc2f92f0993c46cae626e4ec578f517617c34c6d91e2ae3bd6b0d51d42ba6a91a2eeaf8850f72e42ed7310622c34d0f10f1a62ec6295621e3bc574bb5345dc570d53c49794e0ef23a3d4db0574d93ccaf0c12ec3bc5712e1de3a8931162543e86c972534979421b645cb78af1e63e49c93d276364bb89ca6a11a5584d88e1c47788125ec28698af23a1aa7c86990f2e44c93d0fe3cc9798b2e6568878db08d1f2698698be3cca687f1b2584354af1021ec9791d6442ae9d93734e1fc4b8a721e1de34d1d15722c43d730f64bc4084d29a2bc788912d61a65589321c5a47a93b1de2be4dd390e23cc489171e225cc88ad0db2043cd610be5ecb598b1b20631e67795e1e6b785dae606c8693dcdb29c43c40956156458a5a5e6687a91d0ea1fc53843116724e189727a734f487a93b3e4c182e58b234bd98513926a3d4a134a664b796b0be4dc3d49911d2045787b3225347886d91d1726c92f0ab0d34e44099a5486990f06c99721e6d8f327a07c2b9c35fc4884f0f51b266866b2221eb0835b5e45c4598331610eb797b0f917cb584bb8e204204ef33a4dc9d92f2e63c59b)))))))))))))))))))))
(br 142
(br 184
(k 6 47 0x1c23d4a92e66b4be89514e604449851422d4b097b3666d4cb8bb1a6654d49932d62dc5598f34e62cb496f15a6745e9891f22cc55d590b92ba6096725e2c45296d27a5dcba8f3)
(br 186
(k 6 32 0x18b34c62d6f1522d4b286c8d3624575831462ecc386daee6b4b0867b66296538b08cd294bc8a131e204978d68d35ec588af1de5cccf8b73226545f96b)
(br 82
(k 4 5 0x6c96f15e4bc564668b79b2ab8b9)
(br 89
(k 7 33 0x1cd3643d9650f21c4798db0f35f4608bb9b338e558bf8cd2b434c950c49725084f4af3561c46c8db2fe2858d0ab2de4bc4bc8f0375dcb38c5356c5823cab19e18c978b49726acac90e1c2408b10af264386b48b1b025e85796f11a74cb38a91324286d8e15845fc31cd910a4986c93e2ed4b1ab306cf86cae62f69b8c4b2217313662c478bb535791375ac3645e8f31825f98f)
(br 200
(k 5 19 0xf362d7f14633cb998316e165365872ce234cc8ab33e3044a8bb1a65f4b696f)
(br 199
(k 5 19 0x5a4b4af2cc89311a384b58953aa614b39cf02d99ab08a68dda6ec0851b3e1aa5886cade34c5097b)
(br 119
(k 5 19 0x2ac4d99309a18c224bf302063664af17a24cb289933e34c5197d3426acbf959)
(br 95
(k 7 38 0xae8e1364244d535a09c5a86aafa13e538af0de5cc304b90d96ac3e43507e1cf4eca132a2fec486c8c09cf26c3daee1725fd6b0a91c2da8e7b4e10a565b714d1425f5af17f146c189719a18e314bb0f93124a8ae9a6234b3819a70b2655834d5d59455d6f0d32dc9e8f3)
(k 9 44 0x2f93e33c5ecb6b0a5dc9d85ecd92bc6148f1c32c22358d16315e2356f0a5aceec85656f22c36c890c52de70ce99af3561b2da98511a634ec9b3276c18564b09b64ec8718d2ba694d5b4e0d35bc5d92e1aa55c6cae618a5a4665af26ec38aeb5a26eca821d5d11a5b4ca9b52feb586988f24c5646996f2ba5b59f03aad2354699ad5f43545856f2fe27ccf93231a24459cbd96b2deb4899126234449971ea2face92a19d34cb516933a9e8b69c219a3846ca5e0ab9a62459d1c25344f8639b25acb99632ba1c2b396127612ad799f25ec08628d310e2e47094d2c427c4c97f0322546097b3ba17a629831762966996b2e61c45894d26e29c5a4af16774436c8136a4bcca9522ae16d55cdb1654ec6a8af1c2568c089b9c24f4a10364f31a636cc98a932e5643894d34e284b79b52c21ea34d8112e16ab182a4f51b65d86797f36a5843897d09f2d45d9c326c5b4bf9af30ad885791a2de17657857afe5387a87a97218a4d88d13229c338bb2de56443b4a3b64bc9352c9b82a54d67c4ddc705d9bf534a319f15e134b688d3023853b19f5ac5a4ad2e6c48d89a6b4ade5fc7c9850b632e2a57d366264b28b29362dec386a8e2204b08470d23144f85490a1345b4bd1872da5f47ab1a17a384890a91c26686c8d330e6bc5eaf616a5746691a17a594b10f53023845e95a15d624a1069aca364c116f16d31c459975642fe678932ca5bd830ac98e5bcd68875dd4b08f1426ac4f89b34e5f4e092f16a24cbd8b125c3cd9f26e2deb58a6946142b98bba76c581769d94d2daae89bb0226ebf8628e22ba508799161e64c8beae62d2c29b737266c7c8bd386654d389b97d624b585d8f3332bd8a6b6a62c575590af29c534ab20725c5659d25e2b45896f2c234d7904fa7633cb08b511a2f4609811a65644c8c70bb284b7)))))))))
(br 80
(br 94
(k 6 27 0x67a723349d87a8fe19eb38b916531cdb25e63c498244bc9de6a84dc9d9de5f8f30a52ba1b65c90f31426a77ade0cd2e5710d52d43bcb11661594e47aaa62c63046a93218eaf8608db2f6354c319232c458f9)
(br 190
(k 7 36 0x31c6d8cf5e45758113965c1ec9db1619e6089cb3a4f44ecc0ab61c2b987795758c55d7115d156bd86db422aec891117617233c9f16b15a1b66047a9521b42f27a9e25cc9eb121de5b89cab21ab1726d822d992ba7098a13926a788db5d44e46d9f219eb28970c11e24f4d50b7a72724bd9832e6644ba91135a3e4ce9671722ccc593d3123cc558d563c5952f16354c2ecc08a926a1fd5f15730c4e478b2a19e1aaaba9a1724eccb)
(br 100
(k 6 26 0x5799927a30c628cb2de2aedf95b2d60f553587156304385b312619a5186925e6acca8ad32e2949a8bb17226a3d575)
(br 93
(k 7 32 0x673d457ccf18e654cb88b29616a30d632b21b24d867ade27a5287a99a1e2bd83dccd31431c5196f18a36c990f1204978bf1f217233c2e4c51f24687a8db1893dc4daca19e5782769c90f32226cd932c569110cd2c458c468b111e36c6697b12a2fc889652b21a4978c51024ec63a9a1353c4c48ad19624c978b115e2d462ae21b24285f8f11524ecab0f91b62acb7)
(br 75
(k 7 27 0xd536c9d8ad1e22cc294cd09b2bc57c779021b6548788d52964f87886d9e621e77b2a534889710f516ecb89cb1e21c4985c54d25e444cd8a73462bc528b512a2dcba878a6e28c6084d0db56cc30354f112a3044f986134498af1f2ab86a86a9e24ecab88793e4bccb2546a8cd16a19a6281b94612a30877132294538668c65c45f8af10a1544d88f1f21a43f8c12e44e47c86aa9a574ac8ef54c2de4e4779e2304569ab31a55c5498e14658935)
(br 90
(k 8 46 0x2a631c31d5f18921c1ecf71de1cc3c8912ee5ecd98f31752946042c69ea1e3bcc30cd1c2ec8669121ee1e21f426a72bc831c15cf73842683f83c952af9d93263bc930c317e54c3d91e1771861ec5f9bf38aae9371ee1e6599b30f26e42d1733023cc4487b8f24f4778ea27acb8878f760cb585ed791ee3bc810cd63c2ba9c98a21e7946293d2c42a66cb0e0f243d710f12b4978f90bcae69a851a761391ea6193b0d95dcb18679ee31d570ef1861dea587a8d91de1f4932ae1574dc7b0c318e3b88718a3e4568b13063cc9b09c99a22c678bf2764f8b79372dc14a66854a7a4eccb0cf13d2964f83655730c43d6b1795c47c86795a26e5b98f25e578618ad146764b58f50b274422cf710a2c42c58b0c24bc438ef16e27c7c99729632c7993b1e2294628b92641debb9631860c33349b2761e45b9571f232c58aca12221e6c9821c22ae3c49b1de2244c8b718e2ba3c89135438511)
(br 84
(k 9 49 0x3c94b58cbb9a7177614439ed13630cd18adade27658d9933e59d810f16e46244e58132cee8a5abe302b987a9e6336d986593e4bc7b58f1f254c6f43694b0ba30267989196bc833cf17647648d0a70498f1574951ea63c8f0ae9c2c88ae90a2f2ca89eae22e25e4e890221e2cc798430f24dd6b10f1b2704bc98719630eaf88b0ee7242d8711f221cca96731e6e44994b39a3c46796336627c48aae2c613ea589b0f236c48b2e11e77811ec0a72734ad08d276312b18f51867247c9393b21c4569ab0f22dc7799531e4bc4795e21e1375749c9b252c4d8f11e64d57b0734ae999385813927a4f689eabe034a99c12f2302c89b3179654b88619e21b2bd8c6ae67743888113d2fcab8a991e7642ac59ad62ba778f313e2b45798e1722b5750c31572e48794b3144ec7898217b43c9c9372e21ee9d8a9b2a6e4cd1832b64f5111890e1604bc8f512223c54c9b2ae28c628b310218c55826c6199e1a4469e24ed4d)
(br 91
(k 8 50 0x302ad8624cf21ec0a7a444b98873a279cd589913d2bc9daba18421ed5bde10a4e433165276bc870b6609aec8893921ee3d98513529431cef386276c68879793b26a9370e18fa4ec9b86227a1222ccf72542b21ed3965c3549d93522245c645672f25cc779c33b24ddb113d23c0d53655d2fc354269822b609a9d93731436431d390c13545297331a2147793518a4dc9f06da7243c8d05647d364f906ca724dcc30c0a72af87d4b318220487ad64bc0af575635344e4778365591f4609ab30e745751621de534cb13d2b44f571)
(br 68
(k 8 31 0x5511a2f6ac8390ef54ca689310e29c5193531e1744c8e11aa19e1e257b121aa588c49375c4354798ef5943d470ab63e428c5288f2b21e49e9351c22a6a697b0cd3547c9370ee56c9d9862be1166186c93e5ec4c8b11f25946aaae14d3c4304d926a3847b8c1aea45c28d4b0f721c2345b1e61843f8852763e440b2e2a63847c94d1593bc619b61393c46c9891aa3847c99627243c6c97b0879b2c48a52e24bca68db1e62c4af97e19a2eaac9712b42b2244b993736259cc698f162534b28a515e678db1c24ecab1571de57cb28e165430511)
(br 76
(k 8 41 0x30cc31e2638c33846a9162962f29cb2e2be4d809cadac6658a68f561c36d9327627658d570878c33b21bcc726ebb8a6b1e186bf9651f21a432ca318d4bc4ecf322214e3dcaf90f29a3c58106198e55c9e8951ee24831cc327c354631391fc4386110f1361e69c8f11ea30c3c54d2bc3d43dd392ac32c708f72ca18c7c8d56441c26191e2ba3dd35061234364c6b2a1ee2bc6c94d1e23cc2c8f905227c439651662349a8ef2143c4b913d15d085604d913e3cc439653826cc779350d2764b588f14a4bca68d51b65f85187929a30c5388d32a4d4478f913e4bc778870d22acc50c51373d47c8ef1e22b6468b9304588ad)
(br 101
(k 8 41 0x10f1e2392598af07f1ec6292f1b45992f3121f4c989b26ac189c94d5e43c4610e12f2538692221e2518b115d1e2565532ca3bc1deac854cb34e49eb0a15f384931812be43d730b11c2c885989319e4d57504321e5f8a995927c3646ad391e2c6878878a9a56ca998615e54ca6b1e19a29a788e12341e25788b186634c889317e2144d95f3ce63cd596313e36d57036559334b28611724f47992f1aaca8b78f113958cad1631864f4778a73322cc628c28cd1e24bcaca965d4799352b654c5f99332ad3857cf14ec36478ad613e33c871951e22d6ac9561de4e4a69532943c4c10669e2b88f9)
(br 81
(k 8 33 0x6daa6624950e165ca584f22e1ec4599530a3e43292f1862727886289b3647986d8c35d436d710c30ad1e47d0cf1c215a2b9662725882caa99de73c15e87ab26687b8f119a25e6c9022ca2c46c9772142057b0d95343c53b04bcd938430cc50f10ba4d94d19a5c8618c11723e4589260e14e47b8af1721de668b1199186534d596322e9e85955d1b23e8589024bc535112e21ee55d7b0f73125c4c08f161c0fa4d466a7222e4d9661c230c3e9351e65c45892615321e709595e43cc679595d41f4b295937e1dc2a8f70b620c428b315e4447992f1262045953d6543c4ad0f1304c70e119a32e459951025947998712a314c192f0f224cc788738e5c46d8ad9ee2ba9b89aa7a1b65c860ce11dc9d94d2f63e4ab09526e2043dd3d13618a3689e90f60c43d730ca18443c7510a3ca9a8931c363c43d790f71a46088f0d93e436487aae3124d4b90e126e9d86caf65c4ba92f29a3ccbf)
(br 77
(br 193
(k 6 25 0x7b8af13ea599e594cb8db1794dc5c8354db3147989baf645c338cf8af61c3552f162272c8877a9a57c8893d2d65c45f98f)
(br 87
(k 7 35 0x11a67ccc9890ce2b4c986f52c52d7f30e314332ac9aa342788594cf55c3126789e3e41ee9bb2a26ec885c8d22aef388896531a1a44dd571b4478bf2d62ba55d3b0b94d4386c48ad21e3c49a91715623c5f9952d61847ca7a0b3354638bd99a3e866ae20bf3bc9b8f617e5892f13b21ea689d9393cc11633c9d94d55d8f)
(k 9 38 0x33436cc313d2e458cc50db172318ac9651b64687b8d9362124789022ea3847796566443c7baee21eb591105364422d7913d186ae8488ea1ee1fc458f221e3647313d1b63c47790a09d9ee7096b1e23bcab067a9a4d52f0d924c5e4535595c49b9de3c43b9630d25e4378ad26a19e6193b22e2ae458668e62ba289111355c44d4b92d64bc36d3d1262447c8ac95d364c10b890f33436cef1b22769e989116534788930b64bd870ef5ec4d43dccd0551b6af856b121b2bd8f91821d49d8c32cc36c11a609e230c3c55708b654304693921d422c3198a1e236c8115953457cb30f556c30ce12761e25349d9563e44998921c36c9b93b03893e21eb18db364a68f92be5f8534a50ea14a3882b9661dc9a86c8854f436c490b3244418528f245c364c33122b4779711822ca3c4ab0c524c19aac93e444c715d1375646c9890750a6b18ae92619a4f4c4b327a4625710eeababc836cc11a43648111a25e4589bad63025f866aca0aa31cacb2a3143bd110cd1b23365e4c555c5dc7789b97ebd84dcc099a4d47088b21c4dc6d8ab4ec7c8ab9cf2e2c7b2665cc71663dcbf85297e684604852f22b43998710e4bc7c9110c752cad93b0d96243dc708ba1b23787b8c61f25583d8ee1de4686c9261e2a6870ae219a3d4610f11d49a8691723387886399a244ca84515a6345c93d0f1624af9111863e49798f29a6a8568669561de4f837116144ce84f90a3c42ba668ad17424c61abe2a6c78ccaae30ea6824cc319ab186c9b60ef334bd8c61ee378871391d415a369021561ee668e60ae9eeac91a0e6384ac8d91265dcc39b130265cc492f65429a638c32943093b0559ee3d8618aa3e4334d52225c4348fa0cd3c4b115b2ba5ecf3)))
(br 177
(k 8 31 0x1de1e2a699e2729b9671b61863c85b2ee1ec4e56f2d6204318ad2762143f8639ee1790f7564b28af4e49d9b90f1534b314d312b89e9604ae9b137254c878612e23c46a94d3ca2b49d9112d6594c999931e6353d1f20f73845f9b93323049d84a93d15d21e534c730cab92635a1867090f302ad81de7895b30d7b0f71b6c186790f13d36e5bcc498b2ea36cc31de1e29cb2e2721aa5996213d302788e11ee9782ccc1a723dc778c516214cad99332e4bca698d11e3c54b)
(k 9 40 0xcf26a2de66866b920cf3849bb061b2c393b1aa6343cc2bcd95ec4d49f0f12b43656b13d2c4429652a65d4c792f29a1165655f09a99933d0f2b623c7782446684725e3c4cf1e63bcad85797e272c88c4b1a1e2bc8610f74ec3bd652221594e57311161c5358f26e54c4d5750e121c7c956564e10f21ee5c8b3a1e44433d650bf2b23cd6f1595cc2727bb1a31a43d6b15921c4f4a509da72bc89a8aa45c3c479ce12d64ec8b0f124c5adc90f167cba8799624bc3bd530e114cd59871f263c6cb261e63bd9713b1b26246a94d139384365593145ccac98127621e27cd91de21e568879aa444315890d96445757918d1dc3146f26a3e4c794d17e6d83344b31e534409970f117c5885faee3bc798588da5942785f8fe1844bc792ea61c6c87898a2ba9d870abe19e4789b8a99b26d8629f25386d90f06a95e19ac08851de558624e119c2ad7b0f70cc272ac85798130eae97319a54cc89664bc3ccc09395e456db313d1b6cb8bc93d13d6258d12f23c58843ce124c43c77aca10f1de66aea1593349f0f321eaf887ad62b2a6870a2219a568365813c4c70364e198a1ea7087aaf2184d585517e6247c8af1352cc498951722a69e93b079ab2bd8708f121eaf86390f65d396544d45645656f27a57c3bd751532b43b8ab0e12e4588db14a5e5390ae93d4e57b159314888afb1e06daa624cb99972f64f43ea72365650578f138663c5c9791269c91a1346a8b2a9a32eb5878ab63e49793b30c0e15749a97230c4d4a710f2bcc88bf13919c43c632d618a5e58f1265ec4896f29a19933cf10d529a2d89c8d519a45861aea0cd36cad1624455713514d565710cd0d51562e4419910c60c4b9866aba6c4c084b06e13ca98cf36c354f10569e26186194e1ea88855ccd5c436d3d2d619ab7857a2e10f30c8b0d508b3c4a5abe1b63dc950b93e43c4931b21565f89a96631cc1)))))))))))))))
(br 186
(br 181
(k 3 2 0x789de9a8d3)
(br 198
(k 7 36 0x2b55362cb39850621b4c199a2d4ce84d0aa774c78b7176684498cb14a9c8c726e3c4478853426145a8bf0f12946196f15e2c4ce8b4b322accd31e6c4c88b75dc56d731b958c7c92f2ae5e4b087aada4442b49b8c36243d57d0db1ea4dc3d4f315e63c888f967cb8935)
(br 182
(k 7 36 0x1693c4b199e57cc298318a6246696155ccf59cb798515e2c43d4a939a5645296132c3d87798e6942fea5b262b24d5971632c2d389a9835ec5b828ccd1a65e8acaee1991c13c54b2c2d0843d8b3321e4ed967196204b18773126d8c4b0e0f6335810cd4bcc89112e62fcca98f0db19d55cc333e3e436cf3)
(br 154
(k 3 3 0x2b4db43c7c8f7)
(br 184
(k 3 3 0xa955c78953)
(br 202
(k 8 51 0x693d5a317e2cc5388914664cfd8930bd3642249f16e18e64dd114a3142f4f91933ccb085689363c3d59120376426ea9b166e414aac90f73c1e252ae62b66cd9915f1e256c28cef37a774c89996ac45cb7b362b66757b0f92c2664599af3265e4bb1372bc63d691591f2cf8d398b13e5fcb997b34626e3d5c110e754529bb386744d597931e2ecc899f65c564cb99b60c2b6b79a72f24dcccb023166cd870d92a62c67797b32e66cc8aee1b22a8acb4a08f2be7a9793328346c8f73065485c8f0b1674cdd9a518e61cdc98f0ca1a954dd1322704bc8bb1ee1545798326e3c4ccb921ea2de30d5933e3bcd79a915e5a4b09796845a4629771b619cc09991665e43bd9f0f12ec204551f230cc88a51522bccb2fa9c9572ce32497989)
(br 97
(k 7 40 0x3d4d5b5663cc89993a2244fa9890ea314568f13662e45fac656c7c8ac98b5bc658564ef5dc66d7b13e5cc364a510f36c624b098b5e443c7cb462f23144d9761de2be78b3e17a24c788d931c2ecb10d32bc34c32d0f2dc34c778b0a1e2bc659370d22e5810f90ef5657d0f92a654a7255c9784d)
(br 171
(k 5 17 0x5955926e584364c51e25a43657732263c498bf1623e4b391114b5ec3c563)
(br 207
(k 6 28 0x798db2be3d4314a90f29c98711e2b4d69673165ec578678f71e6788879de6444e5890d92d462d6925e34c888c931e2c47c97d)
(br 87
(k 7 27 0x66aee2f46396119e5ecb2a9616534c78ade2f6548c1b862c6b3852d5d62434d7d2222de3bcb70acaded185d8b096f565a10f107b2ac5889b32c1b2c597d2eec3867a5e2fc1ea334b49e22b4c932213e9b8c48ef1f2b998f)
(br 190
(k 6 32 0x1633d58b0f660c5bd9b34a2d2ce8afb4e2dc4f8bf18e314409a32fe584798a52b25ccd786d31e4bc8899134261cbb8f92f62b254d39)
(br 196
(k 6 32 0x18b2ce56c8b8ef15b5dc5947110f36c3d4a918b734d09853921d42b67a959604c88bf57416aae95931cd999705d9b236836ad22cadc89cae61eac78a998a2d2c38b125e2947c911)
(k 9 50 0x1b23c44f97716a22c799cd39229cac86d2c25bc5e9a510f3bcc185992e0ad4e4a515968c19a6db0e19edc887b266443c59b07899ac59370f51365d8f914b1ea7b86d8f728c3c45c8f731c3165bc9b8b319e27c58d7911e2d4c39b91f29c87a96913e779ab2dc3dc7896225e17aa59562fc2b23bd0f1b66485c8f12ba79cc386b39a28c1b8733661dc8b86f14a724d797f34e584de9c32c62b2af95b0c660c5b93717e2ac7c8ad1622ecc8869356bd88781bb3654cd98f316a154ee9b10ee1ccb09b913636d652f225cb08ad32611c358530f228c3b8a730256c3bd9b3623cc5d9b530a65cd5afe2feb486d15b61c5bcf122e2c2af8245390ab2d4f91f9156bd8750f12c43d59117e2c2d08b198e10f594ad9b930e6d4bc9850ea2c43c8a718e5b9a5192698ac8f315f02297a43cd326e7a84f9e21927792f1f217243c6795a64457d6117e2c4529260ee54cbd9792c634eaf8a513e4bcc89a134a0fc54d7716eb38ad8f721e5fcd08adb666d4558f11591a45a8c934e2c4b48acaa66b4978f92ce2fcc3ae61c32de6c9ab14a0f716abb9632de6698716359c574b1ae619aaf84089a6c45d8b10e21e4608529e22c64997917e4bc5ddad2a63bc568c91f26286adb90cd3225a4639b221c56c3bdd13dc7887bae61e65f834aba2146792f19254911025cd92ba29d5f1a658c568ef1db272bc8c0ae62963d587064aee5d89c96216957d851392a45b8bf0778f14e4bb8d92ba2dc5497330a61cc19cb386b78b0a5e3e4c88a534e6585c8ef07aaa65942dd9719726e6289c996668a590f7e452caeb021723b8316b2ade614bf9a626ed8866b2234633abf9ef3b6b48699262debc8ae8cf2a65a5670b4b72548878ef2fe34d7b0852f6978f9222cc8d598b2c268ccc88133a74c7c8d918a2fc659c31a343cbb95f1c35bd8f)))))))))))))
(br 93
(br 95
(k 6 32 0x7c98d2ba334498d33763443354d22233cca92f2de4dc658a310a3249a9713122a49c9811622945a8c710e1fcaf8d9)
(br 99
(k 6 24 0x1575b4c319a22cca8bea7214a4b87f09c99a4f86c94e19a5986cade1aa6589c9322b4589651b6214888ab26a2f4ac8b7)
(br 82
(k 7 44 0x3645c83d9461ea2e86126a1549d8c90f2654c99572d630c468c113b27cbb8a69124bc7c8b1ac227a5349d8f9116224ca9732c2b68ab8b55c422c9716121ec385b4ab99eb787a92229c26c990f95ec43cb71892c433caf2222042bd590812f44287899a1723e43e94d1e262878956172568cb)
(br 77
(k 9 48 0xd26793938e4ec8b8b688f19a57c6087b8cf5e4a584d26e444245590d21fc9f18719657867a6a489e2b49bf30213ce98cd26e20cda89739e43c3f8932ca4449c8d3312c984ec8d11e1f823cbf84727c890f70f11b2c383d12e20cdb9352fa1cc9b99560c5689d869a2e57da70cf2f219e5c8ad0feb18669a738e57cef93d1aab5834c9e9aa5e813e30579296604b295926a2b43389119a7baf61e245c11ebc9721324f97d137354c484792211455d6b17d5643c4ad08329c8896517a6186a8bd32a365610f113234c6c98a0d515b5ecf712e26433cd920421e3e8890cd2045e9651065849b9830e6648f917911e57cd393d1324d4619891961fc9b9612761a65e86d06d4e4878f92c404093533c9baae43cf15c427c5a46c8c917a5f4ca94d2b243cbd9872225c45883ca76ce8c11864a87c8d319e2ae9d87c91e548488c1179164229930ca6e454843d9323c3f8bfab25f41fc4793219e3097110f26e6487b8ce1a69a87aa964444e4bf97a1aa3349c9372225683dc9f1e419e4f95e25c27c64ccf18c2725e84b89f1a4cc8d90fe624579652761cc889120d24ec7a96260c314af9350fe15e698c3254364af9023e46b0648b10da654499e236434cd51521a64c8810ce27c8896b2765982045499e2f47b9870f223c7c97d2ca564a3157296594e08bd1f211e698d90f91fc418cb0d329c364970cb11e5885fcf760c3dcb312a4d4b896a19a5b52f10f1161a67a84593e2545a93b2b62046292f0d32cc888bd2b2584b28f921c61474d5715952c3c5392d65ec4a9710be58cc895b0ee2a43f93d14613e1986b027c408f9172d495ebf8c485723c8b89c9864d4438b326e19a97865a1ebb8b097d2da2549b96e1f236485)
(br 90
(k 8 41 0x296498f111a1e25b46c9392e43587b9625ec5b8811aa4bc6686995615d57d371892723987890f192354ab9860f15a434d3927a568468b728c2b43d49312a1ec689370f260c279a30b91dcb597727630c589220fe30c3548d25c27223464977181594b589cabe7a9631962dc3c8f921c1aa7b89c9a6538852222da2cebb96b2fa172bcac2b68d31526fc8797717778c34c2d0937244e5b930e29c4b8d1302634488ad0ce1ec5e878afa10224d792e65ec429370f2584979111aa3e4b587327659808f3d4c08ad31a9c8f72d65f4d31aa25c588c91564449915f1574ec664c327c2ae789653725a4b99793664bc235895c427c978992e262935)
(br 89
(k 8 35 0x1e21aa334ac95e36cca9651f23642e2469a6214af87b88725c6547b8f9204205a70f526abe84b8db1aab183e4f51e24442787b13e48832cf11b25192f047a96214489350ba19e6985712e4587a8d52c5ad2c22143e97f1ad654c085515f59443d710d52fac487baee1eedf86a8da61c4887a93e1ee2b86294610a588ac9021b2a692f2224a8a58f511a2f49a8d125e0a44287bab23e4488a3222568296204d53c47b89f1b64bced8418f157c7c89129c4e458cb78d92fa2dec18b1abe5dcbf98722e29c4f8db2727a8668521aab292f0ba214b08f932a31488b1a1aa3c45c8b119228c4f911264162788b911a2049799131a11c5686d32a33c459112a45647b8a92da1ea6a8f95cc162355631b24bc428af24c0c6578f91026acb2833152444b897312e654b19390ce4bc43d5f0fe27c64af627a2f56b0f74dc3c53b)
(br 83
(k 8 31 0x1a23dc2b85f1b62b4e196d29a60ca598738e6cc3449c9c92c2314b59952e21ea7cabe32497856a1e1e24e43f8872e22dc628c10da6142c9610ca4bc5694d254364bd0d34449d87b8d31b65fcc198d222304e483f1f25ecc381eb224ec3b9120db23c7887c9864eca90c11ee3343e85bcd32be47959186364364c51524449114d21e3dc9c8db0fe4bd7315d29a21cd999525e564a588d22e5844493b1223e42b5390d361c3f95e08d26eab93b0db4e49786da961b64387f27c0ba5c99d29a2b44689f27a344488af21434c34c910f521caf91619a21e4bcd532c3c481)
(br 81
(k 6 37 0x46b125a43f91e1345bd631355cc9c9d327a5f43187b0ca3245c8951521e2d796113b1a221e6198a1ee408b7af61e24c862af21dc43c8515a3e45b9112b25945892f1962f43c4d9)
(br 79
(k 8 37 0xcc93d3145c9e2332b8878a6e07645899222102b08a69351b15a4650f15e4be8d4b5e26a9c82e4f162418a7888e1e23b8f90fe1f26c87c89d8c13c55f0c513523c93135604344cf0f70da43c6c8878fa314a91651e25dc3dd4d27233ce388b65c1a2354f718a4884ec7a8d919aab86d06d57ca68af18a3e4c30a91b223c5f0f71f25b86695d0c19a255ccc9e243cb89953023e49a93d272bd8678db05c9e29d91129a24c619591b21f23f87bb022dc950cd10f31433cf11f22aeb08970cd60436836b1219a2f86292a27a318b6aca1348886b22e244a68af13d22caf8cb21c3349a93b12e344b125e0cf3c46589c8ee3e4be981126a587b97a1ee43c85)
(br 88
(k 6 39 0x5e4cf08d1fc9e9e2444b98cb0c324cc19a92d669cb085358d624b287b12e2ac9c8cd17a2146488121e1b43c93725e1ccbd8990b93545b977276344548f9)
(br 75
(k 7 20 0xd31e2654428db19a2ac265c713b5ec43cc52c22046c8b797f21e1ac4395e1a63dc7c96e1e22f44e4f70d543c3dcc524434c3b9b926e5349bade3344d45f18a22d572ca1aaac83d0c125443cbd0f15c43349110636c5b8f930c2041fd0f32443d2f)
(br 76
(k 7 33 0x1aa68982564b097f1b611e488f92720f40f155c8f1225c8afa6e1b66757318d11a5b4ca98103a0f4418f959411a34c9c91e1c84a8d515c1e23548f24c10e4d446847b1a186279e2a6822e3691e3e5790db1fc3d48522207f254d906c9a25488102455d3d49c97a1ee4e49b96e1f26584a8c310f214888bd1aa2f83d4d51b60fe6c8cb1f43c4234d50db2f46895a0953c46a9924bc3dcc5)
(br 66
(k 6 24 0x3e47c9a67a89baae2445bd692d61b6a685592645c3dc3722226a9d87d0f65846788b17a5946c89c9962046492f)
(br 171
(k 8 32 0xf51a6276788d509c9862a4af08f3343f84399e1b633c6a86a95ec68699b21b627654b6a2da2b29aad62725643fac611e1a4bbb9e2da43cb19a50ba4d46c93b1ee2554d03fa764d4ac97305e26ab58ac92a6d42a54d19a58c8891a0d92bc5691615e4d53703d8ac8ee468c3272bd8be8f90d33544d5372f40d2788cd13b6846d8f957c1f2cc8af1372f58714d2f24dc629691f2b882a4c31f21a6b79631393141a4550a97743e4910f15acac8cd11616c6a999222364a5b2e15a2726989c9b6314af94d2ba3656505790f30cad87c9b2498788f92042b4549112d256cb5895116204ca89aae261c364f918d5ccd186dabe5dcbd8d526e448689651023e4cb0698b199e7887891e4dc459111645e43c4bcb865c49a9593ba3e4bd9390f53643445f0f132c3648b0f96049bb3a1f25b4668459ee4d465ac215243cc9)
(k 9 42 0x34eb396d0b7ab2479170ad272be87a9e22ce4d58308f15acb860b3a122c88789392b2675790b9154979770db3442e4ac868ad2a68788db3141563e46d9ea67d870db0ee3e4bf86d08e60c1dc231a24d4dc9c72fa1f46292f16456c9eb2a2962963487aa72c4819e78ace296dd8acb460b6cb99135271cd583533a21c2a8c50f61fc9787d1a25349507c9aa4e44e4c395a1821b83e9061643f9a72f6b18594af5843e4d913d272364b70ab4dcb58ad85356743d732761a21ea5585cda32e42bcc52c2276b68c6bba6acb19170ab1eaa582e4f55fc4ec3548b95ebc8698ae0d35bcbf89dada2c89d94b2da1c89dab6156c186994b69c34c4ed6d1742ac69b0e15e1ea7baca0d13dd7710f36c6c87a8b69225baba15a15a8786a9e2af82bcb929a2da26e60abab89110f51aa2443d43e5391a23156f2c24dc978d92f43544ec568d25cccf85b98227246868aee17aca9611b619c4e443cf130c4ec5697216e4ed4d0f15c4668550b91a22fa3c4d32bc6242da698d12d68787b594575111b24bc7c91215e6649e9912e26941c88730e164be93919d29a2bc9517d2f46256b0ab1ec1ed7b0bd1dcbc8244788cd2da564be8593d4c386738e1ec8b2c24dc2f55f2e64bc6a8551f236415a9c96e4443553b17c276788bd1f2408608f10f14f43e54b15f36c9787f19e3644e5370c371c2bd730ba2965e8c51391e29d881222548688b91e22f41527896352cc90d31aa5343056d2ca06a564911176ac355971591f43e5830b24dc2b5630f52dc889c732a33e9d89c9864bc4dc5b93b56c3c46894b1f233ca916d16eb986a97a05799e5c8d515435478abe1e2408354b91a26c86c8b726ab082a4f11b26485b98a4982bc548d152c6699926a3049e99d2b25acc396522e4ecc88bd2e2204ca86730221cb09390b23e4cb)))))))))))))))
(br 82
(br 94
(k 5 22 0xf936cf721e4d47a96d0de5bc488cf18a2bc4f8b50f734419e31d4b3bca98879561ee97866ae2324658c3)
(br 101
(k 6 32 0x4d9613029e8a9136302a688910a70870b222725f86d92e1527981a53928c4f8c319d3e49a85491a0b6be88715a5b4b88b1192304a993b2f22d4688ef)
(br 77
(k 9 37 0x9c9863bccf2b23846c858d0f57c4e48514b27c3d45b16d2e4ea86d8fa13b3048d0c111e2e4ea9950ba5dc3e92f0b6385810f118256824cf76243046c93b0b645c3188710a4dc4689f0ef1fcab9161723bc1e4c5192398548d91e24085c8ab9821866c82b8e6338788b0ac6b886493926e26e7889bb1a1bc2a96b0f724c6189f276598398619825385c83e99e3bc364c50c116c648f125e5ac46b261920b33144ecc132e29cc584fa967b8ef2e264497b0e10f3844e55f0be5e46799313928c3dc8f26a17438855322324be85c9e25c430d6d1de27c568c131c324c88af96630c6296b27655cb697115a23431af60f533cb1087986324534f10c331c4792e1b288887937222364b50b518a26e5993b12f28c1659508d6444e4ad0ca1664789d9862c4388c11923bcb88a92226681b25198d25e4ecf719a2d4bd8971dec189c8cf18254c889561b20c68f55356343c4f8c31de5c45a8c12da5ac7c9372f2444b70931523bc9e89921e2e4888891922cc978c329a60c558f92fc5f4f3)
(br 95
(k 6 40 0x63aae584e791707e67cb19c317229c6d86d9026b456d7910e33c5b86d90a276599b31a25b4b895f1121a48889f25e25c618b10a32d4bd89c8a9334a994d19216a778f3)
(k 9 56 0x1ea3dc31aa686c9ea4d4a59724e4b799f3321eec187891e25ec381bc41a963187baf6296d583f8d21ea488a6932654bbb0229ab984e4f52144e4790e24dcb5966139364a70c71eecb86c8d11ea2f8ef2b63e443c2d49c9ea5585995317d4e4adb1e1e22d4b103690f1466793932a5acad85527a1643e93721c0f758428d63535d513e16a4e4b70789ea3855f09ca1e0f13654d30c25e3654d0344979eea58a70ee0bc4385319e144c39370221043289508e224c99952e66d4c78932d6214b68811de708b11f26643c4c32bc3449c85854d384b698a3cc624e886316362ce486b1395bc57d371816fc438519225dc58d533322ac2c87111223c068853aa5cc348ef3265b49a9951f2344364af18a1b261857afaac854c1e261a1e6c85bab2664ea9870b23447099364426ab68364f7534b9af24449d8ac82d4f51795b4b098619ede87b90f384fa8eab2a272bb867a961993453b0c618a4387a94e1fcc38f955c31c798628879a22545b9862ac888b12f21e43f92e2c219e9c94d0c23bc428692f62dc9d8591e618aac8a59573448d187087b025853d137634278c698a64c439992f265c4f93b2ae23443cab13d23c364a71de4d4b689718634414eabafa6d836abc862afa7087895e4f44b8f92b44e4564d10c32c25b4c398b1562dc638973065e49b8990b26749e9b616e6c911162608a6826a619e226a4685910a2c4578ad2be1b4bc8a70e23143c9593ea3e44599333a5dcbd96f55c70ae215e14ea68a9a721395bd591e62b2b696b16f1594e5770b1a725648b12e1395649f0518f154d9518d3069b86cb2e2f643d910c556c4e48f10f63c564ab27618e38478aae2725683dd592da57cc10a69b2618b11372a42a487ae20f28899a276296a69791e6384c9)))))
(br 90
(br 94
(k 7 33 0x16f1565f468ad269c1b26aaf22764984daae1e6c78b492259c4e4b310e2a416d316b295d2c6344f534c4c9350f521e618519372fa4d49c89c9362764e5692aeb08879961af3d4bb90f57c3d29d93731e4bc5895f19665cda96737a2a4e29b92f24d4688cf13b55d6b2f2bc9ea5a4ae9c32fa9c8811f2364b99370f6354b78992da56c5f9bd2d627c5392f1a225c6596126aa986189331c345111532aeb88c9)
(br 87
(k 8 36 0x2727aaba2feb0a961deb28a5ad20f73cd872221815b4bd87b1e625c9cb1245c6c86c8f3314358779a20e158c910c12543dcb107b9624497317e2729d89c9f24dc35470aae196c787c94b4d42e424ce131c15d2cce11b24c83067b93b02a13cc78b12722b46a89da7a708ef1b22247c88b07d32c7991726c1ea7983dcf33341664d8d952c9f08799a3446293b26e4d4709920ef26c5a53d2f25bc568d112a0d91ecb31e6b587093b2721ea678b125e5cc9b8c70cf1e66698f1f2224ab1570d563cc487092a5ac488c715a27c5f9b32ca3e4779862763648796e1c21f2abae227226aab89aa963145b8f31a23e4d3)
(br 171
(k 7 29 0x364c5372574f715a1b2879791e2c087c9615b452d690d9334de8cf9021263d93b0c31b234ccb0f71e232ca713926a1f26193718a364a9870953335c10f51864886186191e4d8788f530e304458d32c416334cf5594bb84ecc096732621c468cd2ee58cb784790a2eea99c2594b48c12be32c5897e1e24b82644b9e22fc9f15313619e7898e17e18e6190f3542fcb48d321eb59110c326e5dc888cd18258c7aae20953c43c58718e34cc9)
(br 184
(k 7 39 0x1ea56c5f8c70afaa656ccebb2604ad99d0c23042e8b334cb58791364bc4082d30e3845fa1e1ecb2844a6e27c58834cf5196724598f12b61c45b8c72221ec4f97b32434d8f0c96ccdc841ad2694568f92ee334bc8c512e344b98f3)
(br 97
(k 8 48 0x2dec482a4b19ea3855f4e46acae93d3d46cac668c4e58d029224549b700e6bc418231563149b8cb12ea988796e12ebd8588971363b887b722becf8b499f2caad8468e1584384bf034cb288f1829ea72c08b292209754ccd1812cc43cc70e11ea6e4d28a30ae5ec559790f156cad10f2f22fc65aee19e3349f1814bc56cb1ae62ba58c3115d6f42ee7a89a4d419e9eada01722c7789f162244638d94441b27a82d0921546292f12a3c4b18a3172384bc97b166648789aa5ac7c93b)
(br 136
(k 6 30 0x2e55d1922245bd5316260cc38b712a6ccd59973521ec468d51821de62444aca5dcc789f1021c2668b18cf2ccb996b17e614628d9)
(br 181
(k 6 42 0xb0965276276c09c33ce204625691062765f8469522765399b0d51ec4ec4096e2b6e286a982244beaba2cae08d2b321cc384c715a314688cd13b3ccb995325e324c19b51625e4c78f932e57c659b9)
(br 95
(k 6 32 0x878e8af22542f82d2fa4d4c197316659cf71e618e668429522244ed6d5744d42112e21c608629de2764f8d110f54c3dcb10d957c4e5691f24bcd98cb)
(br 79
(k 3 3 0x399b221e7a93b)
(br 99
(k 4 7 0x798b91a6708f719ec085caee2c6b2973)
(br 77
(k 7 37 0xb6aa61f2b29a61a6c09c31e674cda96134a214b4a092ee45c979350ce56cab16e4ec9b8a9ac62964d4c91e22a63ccb30f309eabe43cd31564d49d93715a56ca99721a6cf856c7ab025957d0ad87a9c23bd391e63658f137156c187989d98a6583854b1ea5b4a995f14b26a878ef1b95a4648649e229ccf8b119665c7caf20fa272669061721f2559821de4b89d93733e3c4d5)
(br 75
(k 5 16 0x5586a9663256316e4eccb06486732c830cb304344872f227abe8adb1e1224c8771f254c58935)
(br 76
(k 6 34 0xb322e54c7c88d21e5943d4399565ec3d4a90478ab3d5970f52b4385610f922427ac59e61c230a9e8f315ac788518a0ab3d4b72e6204bb9352762c44187b25e4dc7885f13b354384d90d33242dccb)
(br 91
(k 5 20 0x2c4539652d22346a89d9de4d4428779261ea3cd5f1392b43d8cb062146608f91924bc68937)
(br 74
(k 8 39 0x62d3914b6042e5650f9224675690f517270d5f0331f2398788f92ca4886995356c28c43c933042c61f2499ea3c4c199b25e3442f95f59c0ab595391821cc548f918b3c48791a5cc1fd7b0b914eb0851906156798709622ca628b9a6a4ec679ea614569a51462342486b09e1cc4882d2f619eb4857306584419371e64d4b393b25e5cc6088921e3023d4f12cc2cd77078a7222c4296108f1dc5892f21e56c628a91c43025a4c489115a694519353866349d97710615c7c8f34e43d4f11a24bcbdb1e1e23dc7993b162cf87c9cd0d35747993b25e20c4494b15a59c688c11e22d81b8379812ca1e62b99e3e43c8d13643cc2ba7b8f31e2598ab2d26f4bd8ad16256c8110f3243247b)
(br 72
(k 7 38 0x2042d9563c4cd98f2be1c21ccb308f134418f31a2214cf86990e3e4156c49ee1ee33d5b16558c568668392a416875055a723e434cf71e22a6214b31e61c23c85324c2ca7bb060cf0a2344e89ea3e4890ef5dc334708932c45a46690f1f2188165392d22a4668851c46a9612e62965cd350f911a608688f63149b93b)
(br 96
(k 5 20 0x144cf1f22e4688d92f65cc9d9370215743b8c92ee1d4b08c51aa2c49a88d)
(br 86
(k 5 17 0xcf1aa59434cab06aacabd8891921e24e4bb8669aab481b4d31663987b18a3cc6897326a3e49b93b)
(k 9 47 0x1f46599e2a4b3867842154f10a21c43b8751ee1ac6c8e10f261c7c8519a62964bcae8d33063e479917152478678b11b2b28708b958411e4f50f32414c7317d5cc4e5370a35dcbd9351aa4ec4e43329c8f10c256cd198d36e3ccbf9a522e764c3b125dce381b4c99d53b261cce8f309a32d896042e4ae88938a1343c8853727b92f1f2312b487a902192418ae8e125e5a57d1397ac3bc730f560c629611aa1025a4d1022cd31f27a8d159421444af65cc9b9352765587b34c658791ee17cd2878b3e604be9c925e3e43d56908768c32e6590a674e69731de1b4c687c8cf23c23c7c9121dec187b9a21f29a8f327610e52cab0e171c22e5cc1999e4bc7793b62c21e558f325e358658ab20c1a61c22b97232d6111710f3bcb6aca25e9b84e4c59a63987088919e0cc979170ba22c9d9690e61a2788f31344ec7098a0cf52c699922c43d89d8e13549317f0b69c2c497d13960462855879594235611625ec5b4770f52144e5790f760c6a87b13932c1cc891063247c8f326a5dcb993b26e53870862ca333c428892ca34c2785509a3541e4a70e15dc54c6784d112214b28d508c52cc58421e21027090e1e6b386c8d56342ee9cb660f2b486a8379c211a7891e0d323ca90709651265fcbd9bf25e5dc87a96c085c8e10e124c6aafa0f2384bf88905a3e46496910a02221d651aa3c40dccf08724ce39611025ece18f32ac3347a86495d2a4708851f25ec699a2272398708e23124e5372e64d49d9661622a616154cd318a5dc56ca92fa3e46ca7208158d8b13929cde8a9ada4d49d8f326e4bc7b8d1192354bdb1e0d33d421e549c21346a9b3087b025387b1e62c454ccd0f15a435438487ac6f58a58cd614734bc9920f35e55b0c908f61cd7ace272628ad96d584385770399b2418369f22ee2a57b10f3449a97326e4ed5f)))))))))))))))))))
(br 84
(br 87
(k 9 43 0x18625e788f90d13dc449870c226c3f8789962e434c8d08f2c431d110c32c6b483e9021891863e8ad33c5a430d796545a46795d0e12e56d14d2d24f56b10f07930c5b4bdaae26e9cae62fa3d443cc3172654978f90f12b5710469c21629e94d2ad6f6253d2721e459d7d1d72fab1991136764c697913918c3848f14e61c535370f76bcb88619de5ac765771022344f5112e6654588f962c31a658e10ad3446c99511e458598ef0d130c59c5cb2a2c44088f18e498878468ad33c558689de5ccbd96b2fa3e45891111e1c58306c878aae4d4c4a9a4dccc9392ee23c77b1e29a4e4b70369b23bc9f03bd4d30c9798b2962548888f18e6fc5387f1023dc4d89f26a628f30ef27234432d574ec43c765392ae2e4658ad1a63e45391732a21cb68f325e25e6397e16d33cc10d326e204cc83c55726e6189f32a2c4c18e1276304679920c33647797a1f238434d5d1de21c384ab12231688867b2a1c2444990ab1ec3e8f31922dc9d8bd13e428ca8631722ac468b12e222c8b88717a5bcab98f1862dc888cf1a6324cd)
(br 70
(k 8 34 0x9c9c28786d9ee11c5192f26a3cc9d9950d64dc2ac799e21ee2acd108b27c0d32e5671a2668bc8b586d8b25c88714e1b4851ee6890f1b6172319cd12a54c3f92f1de6a4c89370d62b4539951022649e8f90ee4b83dc54cd32e4b896f1e624ca69a70fe1b4518770866249a93d1e26347c9371de4786cc384c31f2b3922085296b193727271c519cd3aa4f46699e27243c3d4ab10a27aca83c91621e67971322272ae8b6ae6254978709264dc569352d62726193b2cc1ea9e93b2dc3cc7889da72334b109c97230c978a99c22726689f3da3cc5b9370f153454d5d15d10a5e53b0cd2044f59513963c1eeaead633cc8b1629a2ee5b55727a4d49d89c8d1214bf0b932a4e4b88ababa5cc4896b25e4dc9d9b51f25e8214b92a628c788b39862b4bd8771663e4c10931722d2a693d1824bd11)
(br 94
(k 7 42 0x6302d8fe3b8f719a3591e3925f59706b59c34cab0309a633591211102449a50ef1ec5a466967156224e69ed31633cb69a96543dcf31532eead8669065ec4f4b708157c272a992e19e498c099524436c488973b25ec5b8f334a24c993d209b5dc378f30ce265830930d663cb7a6a4445e466ae21ea16f23d5322c2967790f29c334bf087b2e54cc30b91867c87aa6e27c978e68cd1e66c887ad61866286d9392fa3bd3b0db2764284f4d32c4334c9)
(br 136
(k 6 24 0xe12ee54c32d9b5743b9af1162d226d4d0c92ee60cc28891169e8c106b3444b84794e2dc5344b9862fc2acb318335624caf877332214cf25e29a6c87a93e2c462995)
(br 96
(k 7 33 0x29632c5753d19e60cd59632be5ec3f9732b61dc9b96b1f23146d84e4c31eaab89e94e2721567a8b95e45e48317e1531a27a9660cd2ac3995b3065c4b593525e4f46d8f918a478b116e0f11f22dcf524c4d4c70778d13d4598b72544e43e4f52143c4c90689ea4c8ae95726e5e4c58990c665c9a8f127a5fd3b)
(br 88
(k 6 23 0x658f558cb987890e28c9b8c735e4d47d14d334cd2ae7b4dc8f333e3bce687310e5ecc487527a9c8264cb3143358b0c32449d87090a272498679023244f4bf)
(br 73
(k 8 43 0x47a9a1b22e9cd26a196519b12e45b5993da69436832916634238b495a21e3dc7f0a35cc43c7b25e3bc4bc479e22042b5371223cc9d86b06f1163e42d93b26e5acb310f166418708ef08a3c4790e134443c990f12766285c8e618a4b8789532763645383dada4f4598973163e49789dab6618364c327c56c9e96d1533c46cb2a2ba302cd93b09530c4595f26e2721fccc94b0f2154c387326e4d8973822442ba29ab19863e43c98a2724faae0d343cab8ad19e4dccc8ef1c2694c913918a3c44b8f330232c688cf2765581e92f26a3cc5588f10a324678f926e5b88788518a364cb8978f71533844c84f1de5e461ac619e65461ad221e65d6b1892a65a4ccae61dc3c47f16320454c62ab61c21187126e55c54c8f0cb9c266c5b98532a10ac695b21e9c8629221de648ab1e627cc7)
(br 79
(k 7 37 0x87b027a9390c53dc519c91061ac9b8b8b5e3bc5f877b1a3e41e2b38f226e102788f95e430c990d919a4d86d86198a538b3a7a0db4eca9b1217ebd84d9222a63dd8b10f16c17e3342c8d262c5385b23c978ae90f0f956c9e8f12ac1de628cd26e21ec5b060d9574f31572762ac850793245f4878a30be6549797f2dc3b87799e1e2af89ca961864e4c7)
(br 85
(k 7 35 0x1e4c909b32c799d91f263c3d97b30a5b49796915b2ba52ccd0cb10f23c7c9c70f64bc5f0f760c32c6988728c1b4744cd24415c950e122419287a9a07d43c610b3079324750e119a2144a916192788659a2196b58698cd372638604b58cb12e8794d16f10cc30c31744e57326e3149d86688521e5f8cf)
(br 91
(k 6 26 0x14d5356713956c5355f322316bc87ab0a6545687aad21725f81ecbb9ea438bcad63bc79830d4d334254b1b1a21eb686b1a24ec4ecb791e196678a6a5e3249b8f9)
(br 102
(k 5 14 0x2debba72709b233c348a31a623c438a98bbb2e5b4f50a9a1e6183d53922c4e53b0f725c534c9)
(br 100
(k 7 35 0x34d692ba5dc409b91065cc688951666649a9710fe4bcd498727a6442b468853b2e10e319770fe12acc96b2ae8781fcf159c3646992e26ae883127899712e344c79ea478788b360c39a87ab61466d87798a3e4ca8f326e2fc6793b)
(br 195
(k 7 45 0xafb0228cd29b93122ccec9853824f4e10992542cdaf2965ec7c87bafe2b6cc9831cd1ea538a9b224dc778879a2272c784e47b932b7858d537b41ee4cace1de43d6d1392247b5950c710f65c9bb1a102b884c91614e5685c8409ea478a6a5e1f22727aad20ad34c9112e1ac3e4c51e618f3dd3b0c521eb58f1)
(br 99
(k 7 25 0x2be17d58caea7259c7b8c595366c10a1fce12aeb78bc86197958d5b1632043dd6b09b384c691714e6d5810f26ccb58d126a4dd7713d6545e4c5ae209e97e26cc899526e29cf72cc978970ab986788ad1792ba32cb9ada0ef30d6915323c628f3)
(k 9 38 0x10e1ea339a658c9d8f930c7b86526e01e9a65c8ad22c2ce7a9ab26e1f429c77ae2448364a710ecc8458c61b62d869af6077a72618ee3cc22d5b0f32043f8204a68d91e2458d332c21e328f126e2049902ae9aada4ecc31de6286c8872762b4b69370863e46d8d11ee418458709a63cc7a92216f21c7baee14e32c9c87c9ee3c43bc9910211c3688312a5ec569690fe5dc488730d64283d470996978538459a636cc286d08e56c4392f2d26347897b1223cc4c86b18a1dc4187312a07d1c24e4568d136a694f396f3264f43b9962643d9c758c7ca961ee2143dc0dd392d24386cb3256c5a49eada3bc55c8909e27a3f887a96634358990c33443688325e186628cb0cb20443cf10c3244214658c31373c4cf1e64eca31391ee0d92142b5375e4384d105c94d2da5ec43af2408b5b826acb88ef1e657c9787798a5f83c49a87d0d9174c083d1062546d8bf1162641c8f930c4087f25c56c678789960c66293d13b07a2b4b913b21c3dd6b0cb5c41eecb98d122604ca99133216c459cf2f657c4b8cb1ea1942e4e126a52d5713b0f12be628539ea4a878aee1e24dc2d89531a4f47915718b4e4ad8472f63e46593d1723387314b4bc798364c59723c43c49925e20c408730d64284e4e12e232caf92f1e65f9367b90f1e211cc89792da32c32c8307b074f686d25e3e4385530f126429c7a9022a6b9833ce122c605950e167c6183c5811f2438c52f625c384628f21e2c68618e13443c4ad0e10e13dd3707c97233c5390a1ea27a65ae21c25f8f32d64ecb30f50d310a3d49e9ed3720a47c93b2e45f87b9e62bedf869ad62ba9b83db2e0f64d86b05ca76629830b91fc2ba55c7a99736c810bf10c34d6f1162443445f8c52641eaab93d0449c2598ee3bc328f11392a66787892e4bc8f)))))))))))))))
(br 87
(br 91
(k 8 61 0x1652d6334099eb39677cd9855b0673c109d132a70cd19911164ecf70916243126c92619a448311394d43b82f09e20c8b86a99e6bc4e56716b5cc37e7b9e60f63f97d04dab2608aeb1a1aa4a83cd595bc0220fa4d8ef3dc8d0b921443dbb0a69b2d588707d264b88d10234f7574879463e41721e53919a6984ed392b443d6d0d921e4e57916b32436487887356534cb0359b23546983721e32c970f72c42ba4ecf721e26c9f0f521e5acc30cf4dc58d2f)
(br 199
(k 8 37 0x8b12ab1a6a5b45a54d1aa4ec5bcd935e19ebf89aad65944593717e19e7b8b587b91e70c9b167614255871771655f468b3a2ce5bc4599d2145a49b935182b88364e11a61e2b6af22da5e4b29bb0a63149f11127222ebc8813227acbf98135e27d7b17b26e5b4d29672764d4c91690d534c9355c6adad1852e238451b0635a7243a8692fa28c4d87111170cc29811322545f9662c63dd2f0bd9812fa3d4449ee5e8b49de1ee5e4f91674f42da78b1262c798ab)
(br 79
(k 8 32 0x3055952cd50c5364e188b33e604588913dc878d10cd1a22f4354f32cc43cad0ef28c43c470d14bc7a877a6e1e67c8c48ef162315390d12149a8ac8acace26a7a87f3125c4bc8ad32a224368d933c4eca592606c9eeae98126a654b89b31623e4c49b5126214be8d10d633cb690f25eb98b99c310f0d13c54b32c52ca687f1b226c4493d39621c388f51394dc2f84e53b624978a6ae62764988519e4d4be9791f22b4b89956343c45b47a99e4d5570d52ce4ec3c54b1a2364bd8c52e64dc34559324364798a31822149a9370c53c4c698e3023bc9b82f25e364c3)
(br 77
(k 9 45 0x6b43c97f0e13bc0c29d91e2c24f56b26a5344985dc6546311e7baae4dcf392f1e218223cf50608d6c38973020612f4cd04a98ac483283491e448608709de1d44498b0f255c4a91a034a964e4e12fa534b68d52cc18c608ab1e25c89d9f21563c5c31160bdaaedf93d0c16cc6f0e1027334b10ef45c23431c6aaca3147c98d162334369a605dcd53dd3b3cc3c4354cd182568778789a65acc08951e679c3086910f58c9d87aafa2d64f59f0bd5e43389d8911dc8b93722221e5189bb2a26e3bc49b321a6218244c56242f499069922638638cd20c24c8d10f2b43ccb107b55cb89351f4638f36fc779c339e65431d5708625c4198912237ea686a8aa1d4c688d0ce16cbe9172da2b44c9871ea2c4698f119a2727acb93ce43c52d2f1124dc6089d9f20fca7177060aba172669e24ecb892f26a4dc798699c26487887f13914e628471f23cccb0f51b2384608629591725b5791391c41f5810632b4314cd31a26e2f4c097d15a4d4788cd1614e4589171ac1c41b87d2241b2668952b22e46a966172314589922ae6fd951570c659435856afeb884a92f2d65b4ab1e667811a7099a45cca91127a2ccab89525e5a42cccf1a6276b28a713222c5e8f31f24283346a8ad1f24e4ca8613824ecc49351461e26c9ee2e41f89a8668f75749c9792e27dce08ad0a65645c99e11e33cc507529a4e4bf13b1e23bd7d0b49de648724ef1668b833d3932c61d6b26e3cd83)
(br 70
(k 9 39 0xf30fa1b4429671aa34c5843e87729c889711d927234d911395e44ec799660d5574bf1650f135557070962238668d52ae5e89c8449e222c6107ba723784d066ade2966a96122e22c9dab21e63846a98d1de3c5950d304b384878872c659c889732e26b45c9952ae3545e98a1e2979370b4911334acad627243c43d6b0926182f5392b41a69c9261a643c2fc7995630cab9370f128c58d8d15a444ca99125e21411d85166489c243c23d591562fc3288308722c58caeb0e1723387b88a2443cca710f70c3c4488de0fa498b49462148b91127a0b3594d31c36541a66aaae0c54e4539696344f4c30f32243846989a5c4b592f26ecc8e18f12d64dc7993b1ee2fca69830c2272658619164bc449951460fa589320c32ac5e86d1622153514b1224e45c8b12225ccb29591c3184575d91124dc9796b15a5c5890ab8d3384f90e11ee60cce88126e3cc3ccf125427a134488f90f128cef30427265865ac25946a8e1ad25ac5955710f2ae3cd7307b99aac8658da27a614409461eec884493963445c3148b2ac3dc3c4f51024bc798e15c41af334b32ae29a1b8bd0525948516318d2ae9caf22b2ca8ad0ab4dc3c4950f1304cf)
(br 86
(k 7 29 0x519469c8c61ec8f14e4d4c687b8d22e43bc7d14b24c359a312e2449e89519e12225cd313727a3bc18aaca725dcc30ef19e4489b877ad24e49a93d3063859103dce14e4990a6a1eb589a85bcb2a72ac8f16543c452cd32ca26443cc332a182628932e66449b96b222c589c959192c4829cd35c43dd3b0b33e43c4f3)
(br 76
(k 8 41 0x878f1139134b188b1392ae498358ee2d6c29a30c35cc3c54b10f25c3c46f0ef2fc34cf90891e2b78f713911e558478c21224e44d4bd0f164c60ace12a4dc788d51a42047890e1e243c43cd50d352cb19b367c4d4358f160c3847f0b328c1c2558f727228c6c8709666449baee0ab1346a9961224d4789721b2354b08ab0de21c5c9351f436478b2a17a428788e10789aa608cb1652156d0d94441aa6c8d32ca214439952d62acb68b91f2bc82f53927a588c08608d91e22c4308bf18e4a8d50d3244ee87f10a6643856d04ab02c293706d5e421eaead62bae1995222c68788b926e4ecc90d904d3c45f8a708b1fc3c4610f12543242115d23cdc97310e5acbe93727630c8b9391723e458b121ea1e25e55d276364708f71461c24a8384d92fc354810d55f44ecab0f762c4b88510e2c48b8b92daa68ac8f53cc5b52f)
(br 68
(k 7 21 0x559567b8c1276444b896f26e55c6492f27a1353c4cf13b312618668a321e6c87aaca3e44d53917a0c31a2b28692ae334278a71661b27c97d0ab2c455d6b1ad654368bf0d1384d3069a721b2b28ef3cc1fc19e5994e29a558c32b255c6c8e11f24eccb)
(br 101
(k 6 21 0x16233c3848507e6cc558d32fa45c5f46691621eb286994d21c4bd7132a56468855ace0ea2c58906494eb5853a761b27c8c3)
(br 83
(k 8 22 0x1aa2c47887b99a2b23e96d1392b25b4cf0e14bc3547797a2fe3bd0f0668f152c878cf0d51946991711ea6887ae217a30479870ab2bc858ad611e5ac565391e24bcf79263e42ca678789a63547caae21e21eab8878695646256d0796644e56512e24c3c47b0955c49797917a3e4c33c4b593533233cbd9911025bc41983312344628f32b24dc709921c23bc6296d0b35acc489a9595dc28c7f0b361c43dad3262d67992f5cc3149c8cd0ca5f8c68e11e227266b2a0f33dd3b)
(br 75
(k 5 7 0xef18a788f917a2deac9a617d5bc9b9860c33c4364f955c43cc9)
(br 69
(k 7 23 0xd52cc878a30f12ac314c11de1728b88526e07b18ac48ab4e44e45caf21ea3647d0b9182668878cd5ac1e66a97a29a1c258d4b35e3bc8b979272c389c9f21ee9d87b87b96622e5192f2fc2b2678669665946a8ef1ac6ac9a8c0a726186090f19a4e4b10e110f30d57)
(k 9 49 0x1e23d4bd04a734d299130e5f4dc84f3ce70c9a9dd0da314789a618e408789a21a23c583165364609370e10c724c6a8f12cc3c45e9391b21e224cc51ec2b277868ad23e42e4d920c3dc6a8f133c384c914b27217a7b8cf67c4e5730ef08670ccf8931a61ee23cc39f227a3d8c71e2324679461ea244344bd1e2324368c119e4385bc95386354499a335635a9b8c51e26186a8358c75dcb28b91f218e7baae1a6344604731265cc9a9d734664c629df392194564630d523cd98c11725f4344ab10f70c4e4d0ad2095384df9a3222d689cb0645c438c92fc26a2fe7792270c708f16545745e9652145bc2f4f92ee5f46497319e354d69c32fe20cca96117e3bcc38f73cc564878f318a5f458d575ac43c365391e26cc595571a6214b598130a4d4619951f2bc87a8c913d384b10d35c49786a86aaee5acb887898a084618851c25945f8f33023e497979162b68604d93065cc5dcc518158c3bc349852c231cb3917272b484a89121c308b499e34c3d56510a1f2b69110b15e45756b0c3774ca97125e3cd8d0d91a63bc628f906a92ac686cb722b29b823c9328c4f5850951aa3bc389b520c254c30912ac9a84a8ca1226889c90e5c4384b1ada5cc43d6b2f25f4978ae9e232458b121aa31c2cd611892b262862495674d1879ae61e2438c4b1a0913557b0ca20ce08d12d65a488878b0223c588c92e221ec891726e1aaab840afa0d2b696510f1ea2c4c30d31e2bc84a8c512229678b161e2558708b12141573dcd92fc30cef5341e26187b9561de3e8f91575b45fd8b2f21dc4093d172139364f30d91565e849b0e214438b33862c464a760d34e443ca31e21eea696725e3843bc7d1c92725b4b126e1563c58308f1c22fc599ad222628564f75c41675a4a6962c686ab2a1e6b59730f74ec34d570bf5ec534c31b233ccd)))))))))))))
(br 77
(br 193
(k 7 39 0x1e25850ba033160c117ac599e1e4bb9b71de18a1221bac6bf8c588e0ef58d9f16131258c930ef64c6fc5f3a6166365793ee13e539d90609de9d87799323c2c29c94616e378cf93b156c38bbb027b83f1960f73bc16d9f1624d4970cf1b23c4364b33665dc7c89f38e0f251a5e0bd2726944496d1de24c388b914e2ccf72fc8b8694ad97d3225845e8b71f2605634dc58c52cef5ec5a4b098d2f24d58f0aea7279878abe0d95fd6b)
(br 89
(k 9 46 0x69604c49532ee1c49e82d92a0c61f84f31a21e4788b13767c1ec6718d0ee43866b221b233c3c8711461dc850b91b2788a593d5b49a97d10f5c42ca5c8672b23e57910f26413270a5e26e4f84f89930426e6695a1e25884783dd632a66d8d92f436c2e4cf1b2384364b0b1a2b26286caf21b24297132222c8b9370cf5943652f0c14d59910f19e57c979372dc0f534cf13243641ee6c99e4987a9862fe45c3e55f26e2c43b92f25c1a68797d2e25a40d85716e21c478b10fa45cb087130224c52c7b99e3e461824cf730ea68793d625c979372ac384584878cf07924c3a8678fe304d91a63146496531c26e6799b18e61c3159f17ab583c50f1263144c8c92e266c318790ce1b65e8c094d3649b96b41e5dc7c8ab30e3049789f26a1727b9bf12ec7876cf726e5ac468972ca2ac3383f3667fcc795f2a63e4bf0bf9ee70cb59c70caa1eb18bf26a67ccc8551825f49b8a31161ccaf86f09e3c45883f9923e49c9ff31e27c61af629a888b09aa2727993b)
(br 99
(k 8 37 0xd921e61cc698516d3c47b8d50da10a5686caee11c268a310f1e26581d50f1969783146a9b213461b123bc2e477aca1e23dcb28ef0ce11c2686d0c325e3e8d524c2e48b8a72fc1721ec488d33dc6c8932f462c9a8cd2ca4bc6d8e15c4334979691e230cab58c979950ca5a4da99114d62cac89799633c29ab1b2e21eaf8d6b865f4c498507e19e2f8709564d4479712da27acc89792627ab585c8aa25c618c91aa4dcb706c9692fa1c4c8847116324b884d2ca53461b161b62047d1aa0be594a31562dc315570ef2f4568bf0da4a82146589c96e2daaf99a1b26185c97a36c9f05911633c9e8c52f28883c48517a354c1)
(br 95
(k 7 42 0x15b276584b28bf92613ec698907e45cd69b316e366bb8cf2c62c23558f0cd1e6c089c92e21c328711692547c86c99d2ee2dc399690e2194a68473a6518ab88f30cb68699b6146878ab8f954c34cb11922e48887b90f214b882f4d933e36c8793511e5b4d99711e6634b596929a1cc4f8b131e6646a8971922e5790951b23e4c10608dabe8354f72ac3345e8d331e2c4a69b33bc9785c8b111eaf8cb)
(br 91
(k 7 37 0xe12f2879ee5944b96d112ad8ef1a333c8b88b055a72cb83dc911d4df8a710f57c2765c96120c1125c8d562421e6c9320f24ec43cd9222bd8878c599a2f46298927665c65ad63323b8c326a10f2e49d9462c44e4ad0e121eb889cafa19927a5c8364b943cbe93e0ef3dc6a98b2764986a8679464a8b493d4bc314c91f212e9b8f3)
(br 81
(k 8 44 0x4d17a6797d3d42c4770c25fc6d8f90ba3dc3a86d8f22c6a682c94e1b6c39612ba4ec7087895932a594a68ad4dc34c4ecc10dc2fa9d89c9c262811e5e937186384589871b629cd08f93d43a857276c589d9611622a87086525434c708f56641ea479571624487b89a8f53c57108f444272588a598a594308a706e154449112e2c482b8f10ad1826d8629c25c85c861982385770db1c225ccc8f92042e52f0a58ad90f2f456aa6534b8961172444658c526e4eccd13717209a32867b1219ec794d106224c38810ee5dc97879332634669b227631436cd91ec13b164c11b22c45c8c52643d456ccd0da4dcc48f91ee3143b8ad1c20c133cd910261c23c4dcf72f43852f05e9a6304990cf1fc55d1112e1ec9d9771ac4bc1225cb162b4469710d61347899d2143bc8793b1b23987b9e60d93c40ae7892a6482e4d30f91fd7b)
(br 88
(k 6 22 0x5356952c9e90f18a264499772f63e49a89713534c7086a8d31963144b8e129a668698d51025dc9d8f91c25c8668e64443c46ab1221e4d458cc50f15b47093d5c434ca590f3244ecf3)
(br 96
(k 9 44 0x2f42ac7c9a67a8bf9aa5dc6186333e2d67884f62c43c550d52e46d86191a1dc1a47f2c21b69d89dab62766c82d98a2be5b4b5b1e4dc1863349f27625cb58d911619e5e96155c3bc618f12764dcab96b3621c43184f3220ad7b04b9593d49b93b1862764dd571391f2c7843d695ac57469b5a31eb08d90ab2b65649d887b7ebd878abe0bd6747f0d517a458c51ac43ca98cf26e3c452c9b93e0fc3d55b2be5ac288b91f2276b089d98a2763b82a8fe22c870ef33e3c4c396d2ee2f4b093b17756c9b86daae4287aa221f265834ccf1b24ec7888d15930cb58550f12e4888f95e43bc1f2699ea5846186933e3645c86da7611ec79110db55c4dd5f0b932c78b0217a2ba674d50da1c43290f35a6c4b69812b65ecb0861af21e445c2cb326346587c98a3c488ac617a7443d57b2ee58ca58449aa1c4e08cb2f25b4c0999222634278f126e2e57d17d19a4ec2797f2b61de65d5310621c5c88d03a18c4597b196314389371e25ac7c95a1ee3c43643c8d62761ac9115a32c9b97718a3e4a701e235a7227d8b1ee302a587ab0e56cbb8788fe67c8885b17255c468ac98a4a8558f11b226a878c54bc52c234bd0359deae89f0c267cb5963302244af84f9b213c2a87a8d51b25387f1590bd4ec850d932c979111723149913915645c618a72be63cb590f0c32544f8630f132c889611b22e42547895a55c468c526e4ec9307a8ef2ac4787a932234334c509e156338bf8de57c2b5630b92242ac470c625c4ec9112633a4a81bcd35ec6c834cab29c9796b1164447301359d276789792ba1ea5e9922ae5a4b186134a186ad9612f61ccc387f3822341644a9725e4658c52ee3e45692f0f733571)
(br 201
(k 8 37 0x20908f2e46a96d0ae1cc648f126e3cc9d8eb92e3aad3843cb960407e5e8ce13c55c8b13b6243646d19617a364648a59e2625790b597232c7096936667427957132154339990e622c648d53125b47886d58c23c9b9a71aa3c59f0788972e49d8e117a4397d1390d32f46795a1ea1c23c4c910f1165c87895a6243697d25458c9d8e11223ccb597d26e444c50f114b3649f296cb95718b2e43087b93929c4b99b14b61c648571c2316788b2b024ec62dd319d58c2ae6c55365465d911162a6e49611b23146599f26e69c888f32d66684ed6913b384b697913269cc48f91e658c888891b2c685e4b9157335710bd06dada66887b1235432cab1e64ecc386593b3bc48aee2d213e66d3933e4dc7798912e5c47c8d539e6b4b18cea7ac785a4cf18943c9aa5e15622d7b)
(br 72
(k 8 37 0x27aa995b3d44c9352f61ec6a8d90ee69c7996b15b5742544798f584538879861393d46922238430c5c9262a6c89372760d523c3d4b92b24dcbd82322224c40847276385570e617230c7093b17a6285e96d2b23cc269810e635470abe0d92e43287318a26e779910f61b2ce86c9aa31678ac60954e47b8f331e4bcb590f27611a29cc51323bc88b121112ad8d0f13024e4c48d90a619c4a97b1863bc4b8710f61a436991132384c684d1061949b93b0f24443987d67c2043d4cf1c269c4ed590812e44c8690629a505a735049592fe0643087134cbd0d56243c4950ab25c9a9111e6568a6869ab211e5c89515954c334e10ef6643984f0bd1fc3d4690ee56c889571326348b8a70f61544f93b2144dc7b9f25dc1569c9532f62149e86a9325ac9a8e11f2364cf8a71e6534c68693122c66297727618c4089f26e4bd87)
(br 73
(k 5 19 0x1726c8c51f2354799a6234238f717a1062f48109a23c568ef0c627c9b93b)
(k 9 35 0x1e35a44dd391c243ccd2fa3c44e430cf12ae1dcbb94e0cd43cc91591862a8b69e61e2c489dac24446582b47b9aabc8699323e41a6538d537a3c47b9b21b61167884799a3cc658812ee444c493b1c22f42f4d90cd1ec43c891321026a8f92e42f44798b0e1354448992fe63c279912fa1acca96d1e65ac43d9d18621e539354bc34c618408fe11a5c8492ee134c08871de67ca68472b613c3885d0c24442d8670da2b45e92a0c34e49d83dcbd0f12b56309e5ac64861a1e3843646599a0fe3349b8f315abb870a5e0d92e46983d0da254550f31e2be86689d9aab686c932444c515f19e32c22cf106d3642767887ba1e6285e9320f24a85e9864d4798f927c0ba5e4b914e3345e8c59e6444b593b1111923355d13510f62d8f0cb1ec2e4990c59b2bb8c593e192ce8568b92221b4950ae9722f557214354314338d52e44e5650f16043096d19a172574f30f12144e5371021ec319772224ec9789f5ec1ee4e47895a272d09893021e2be93d1e6794ae9910b2276ce878932272b2862b5219aca862ac21eebb83090a1544a8f9222364b188963443c4297925e2249b89f33a33a3f83c55721e66ae210221e4b88b0fe4f49b9a6704ae9b332e1ea34c78ada5946a8831123e49b89da7a5c844878ada644ca87730ae48709354bc2bab693d1123e5630788c32e57b0699ee43d6b08d6242386b0510811ac6287d0ba56c238493226243088713e19c3cc5b25454c698cd5c42249cafa18ac681f4d92642764dcf51f236830cd919ac091108b3224ec3392f2f65dc7b8c5a72428619de135990d508f36c4a8c90971b23c4c52da1349d8810da634ce8ef08d3342b49f26e19a2b57725e1ec319111cc2fa9c8c399a2b24b9611172dab28c50c92f4c0870aee1e2c484ba5e3543149f0c59a6bd861cad9814e4bdb1e1e279866ad61c24489909c9ea2f45692a0f134cc30e129a889372763e4ab))))))))))))
(br 91
(br 181
(k 6 30 0xb331a334679971f24bcbe9c32e24d4779e32de59cc49731a2314f70ef30c588cb2f26643b8bd0be2b47993b)
(br 155
(k 3 5 0x538e11e661c3a979)
(br 151
(k 3 3 0x1aa62ccc8e1)
(br 79
(k 7 41 0x29a5ec3150f0c60fac486ca7a2fe4b8ad96776ce48710f72242388331a2fcce97126a21e608b1132254478c69222147786dabe0f719a3998e1393dcad0f544436c7717a07ab0e664d917c3d57d14e276498be8a322c65887b2e3247c8c3)
(br 97
(k 6 26 0x77a1e9e8910ee2c4c695b2f22fc24cd51635343659515a3142d2a699a2c65bc4d0c759c354970f52341c287aee21e658a6ada3443bca6ae24ec364f9)
(k 9 52 0x254469a63cc43cf71b66f4669992b60d32c2af8c72b24b99b36e2fc60c5946a9a53627bcc284712eb188d3421ac5f99d0855a41cdbf33256c2f47098a12e7784ab461de9a8d13363cc9dafe45c3849d8d5182334399b11a236d7706f16343cdf8971061ace78ad9a62fc778cf11a5189c828cf75fc5f9bf366614699c91aa535790399a6539de2245388f0c2704bc87333a6445958b09169cdf9952fe254cd9b92b61942e4bf0db4d45943d15d1acf698505728c458931a25344b9c316334c5dcf511a4c8c093b0cca1eb19771e66e4ca86698e4444c979634334708ef12e28c7a8f32764387799215934e31d392b44ec8793d35e45c448c91a26142389116662cb988f1163cc778d319e5585fd4d5c418e628c11aabe83bc9ea7276cc388105ca7a4685ed593643bcab1c24d4d88c734a0d9384559951913344689526a5a5770e11ec334bf0e12b46755b1395f434d7913d6142b27a8e135458dc313d634595730ef172888d1192314b8ade31a5749d89db02b680464ec7d1a6595d32223d43144d1aa2c681c9714e6cc558ae8e61aac2870b722724688715d2545348f31a2227797d2e25b456935192c482f666c438c5aeeb795b22e724c39913126fcd698d0f224cbf93530611e5686996357cbea721b26a8ad98a3246896d1b630aa685c94d5c49d97965c31629ca308f25c154c72da13436cad13b7242b5b33125c43dcce92a0fa3b84ab1a0ee2e49913b20c4f43508e2c6498ce97e5f45fd4d0db354648d11563bc5f1632761ea3865c9813321c26687096f5ec56d8726a1e4499732762765fa725c4be82f67aa726085faee2c64edb113b35459433ccd534ca89c94d15d5dd8d07bafe61c5688d32a6cc6786cade354c516f2c6cb8564d357c6489d9a22b24396d59c1ec5e50f13233c2f887b123bc468d12da6347997732c32477935196204628609794e4b10871c22b4f9))))))
(br 88
(k 9 43 0x2723847a87aad25dc21c3dd772ac2ac708f5634334bd8d31c2ce8535632ee358b485eac6bc8c6afa1ee58c789263e43d4bb9793043846698a0ef1ea519351c21664987b0e126a54cab2c23cc385771795341bd7b62c58cb48b1a72b98788f72b63cca98e62723c4498c51f25ec709771ea534c30bc9693d45e97a32c4888531645ce19bf09e4f4b30f169cd086d2be61c449771c23147c8810e658460565126b684f50f29ac889ea224dc9d87b90f30a08433cf1102674389110f61ac9d96518a3545e97711eab82e4e115a6149d8f11aa4c82d266a963842ccbd0a5b029c8c51f24dc3689c86d55c355771023cc9d94e29a2eea595727c3bc334e10c31c2bb8d50e15e4558b19262649a85a4cd5b4798c113e444c706d16333c43c5997b186708618e134c5e91129a4a80fe5c86f34c638ab986204598f926a4b83f9352725b49d8b995319670b121725a4bc95f2c232c408bd13e0b9334599653522aca9a1e4dc4b89ab121a69eae21025e43c56926a5844f95b2f662463860ae63e4888712ca254bb8c526e4ec7993d32455c698d498358c888e12c26243c4c92764dcc98ab5ac3dc3f9372be27a6386310a2e49d97e1863ccd1)
(br 79
(k 9 49 0x54c59cf50d533e6587899d2723e8b3ae61de4e58f19d71c3346b0cb31e675c31396542e478b021eabe8b6ac24dc88877a762da3c422cd555c3d46093b57c1ea6089e1ea1825c9371e218c458e61ee2ae78855b3a4b8558730ba1fc478779b6538678e20fa33c930ab244296bb84b9ea2caac9111264ec9b9c30e25989d90f1665343bd592544eca695332a214acaf21de1ee36cf51aa4449b93b10f63c3dc9362c272879532961fc6d9372f257cc9b123e42cc609b2678d132e32eb6859afe1a2b29370cbbb2d88aeabe3542058326a25ca98ef13b1dc2786d0fa1574ecac91e0409727bb861ec2cc788e62761b27b8de0cb52ca70a6ada23d0f0f71e22ba9db1622c334ab06693723467b1a2da978ac926296d697d159624388878f131633c4b9a535a5684ed5d2fa54cdc99533a634539892966b45592a4442ee66ae22b2665791f26284e4ab0cc9e25c8b315a3cca58c50ef244990ef1e6364bd0779e21de679920f359c5dc799ad31a4bcd926e4ecab95f19222c2f98f5ec354778f31f255cbf153068a6aab887abe5dc4e57b05e1aaad9892f21aa4c8a9b161a25986094e2ae489110ee59425cbd0c156497867a6e2546d8d91f2134a68c530c19a7b8f131211cbc89525e2ac6095326a30cc7)
(br 85
(k 9 50 0x79a720dc9822e56917a0fa5a5390871a25189a9392d2c69a11f21e2355890a71eebd8879391e24b84789706e344d287b1f2634a985706719643ace3663f8acab614b355831355c4ca8518d51ee5fc3e9712f259c8b97b0ee3e49e8b30aebb87893926a568634f11924a8b29390574f45e8952f21f43db022a617281d391e242832c599e25dc8d0699390e27893561430a5c9b63ccf50f9184978214b938462881181087afe5bd593222140c89732e134c39b115a1b459487ada1ee308609460f51fc8b1d76948b8f105f5dc5858318a0d32cc62af603236c789b115a605951021e26897125e3244e4e133462c204c699a36c688daacaa68648f52de3051113919a0b49952f6b29351a42b5890fa6040f49514e6846755b16f3ccf52c21a2c686690a60c3454d13d1de3c8429323e40dc398ef10e344ad95d304bb92f39eb288337a14c448950fa6943697b0f125c168750f22645398d18281ca688532a2dea98570f62fe7c8688ce16ce392f2c21c4c19771e65986a8ef444334e11024881a6a9a1e1e29ead610e384ac8d132a5e4b39390fe65c2cc77b164bc9306098b3326745e85bd65182644cd18a694be8974e4889713123167c89ab8e21ec09b116970cc18f325e5ac6897b09c9b67b94d63c0c49655bca686991a54c409b339675c478db22e69c34cc8ace272c79b72fac5848a6a26a6884784b1c46cd7114b20c23c93306096609ea1352348508127a518ae9de0cd0be21444a723046898f29a5c4f995a21e648428b34445b42f8c15e443c9ea5e1ea52d5b16f5ac4447f06d1dc658c533c33c3dd6f5cc5ec56cdb31a9b8c085e99a3c4c7043d6f34cbd8c707728cb089c97a21e4c887b3225c34c950b363c3c44d0bd71c6056d1f2654488d515d444b993718a32cbb8c925e5ac688ac99a5346247896519679c7c8872baad9862729d82f57713931e9d96908636c888871122cc688c31923cc679b31f232cbf)
(br 95
(k 8 56 0x28cd910a6e4219a33265fc3097b322224c68d13dc8793d3845e9351e634c4789db6210f5854d069946b289b88a44426a9b92629a7787b8b35a428c9b94d54c2767c92e1ee43c69b1e36c328d513719a5686288217c4e4ae9992226043f93510a63c2cd6f14d54c7c95b08264ccaace2babe84e406cb79770de4448b98d3f679cdf96623c254211a210cc98453565342a8b7a1e36c208650a334c6a8612fa4d42f885384c70e16cc1c20d9244f721e1ac8886c90a18a364470be2f4b297d28c6daae26eb886a9820d33641a6569ee5347caf23241c24781b88f25c608f91465c8239960b98cd0e6599ee3cd6b0f729a2cc798f92de30d6d0ef10234c354c30ce4449e8850736044486517a3cc5c8cb18e3246d94e4bc29c628f315a1a624cb98852cd5f0779a62e47c8f30cd53487)
(br 99
(k 9 48 0x36d372de272bc849b261d436d7326a54cd99170a99b21e55f0e155c1b270b2a18abe8c0b0e23c2d66990a22ca714d3243f99f2b658c78821e539e2b6853aee1a64e47b8c526a704c38751a233c24c3b9220ea458651061fcbe96d1e2388539025c458d2f17a59457c4c9e62e22be62ad2186594ef19a1e2364b195725c268498da11c5741ecf7322154c286caf21946d84f32a5f4c38ef21e2149e94b09b9c21eca597d3ae45cb903e972408970a70fa4189c91e3c43c56d25e5c4b296917a3cc3bc5e99a324a30e1172888618971c236c8890f19a118214d32220d330c4a8f14e4ad0f11463bc2f4a715a5ac9e8d132c5c4b1856986384668d519e4bc2aace093384af97914e30c3997b0813c43dcf30a71eebb84bcac95f3846789e8e23449b8230f130c9a9912f2b785bc379173665e445ac63f8498c303dce1364956344e4bb8d55cc21e9e9ad3366e4b385126e71cb99b32ee5e4628f1654be829cf154c3c47b8230e124c87b0e186b486a9a61c258c7b94b2f654c658d31e22e499015c6f30e3c56f25e32c79946126b689a90a0aeb88c916325cb588f15a192b29112cc1113bc5e98636cc1)
(br 89
(br 157
(k 2 1 0x4797b)
(br 97
(k 5 20 0xf51a23144897317a334b88672ba1cccc9b937a4e4c09351b6384b58f9)
(br 181
(k 3 5 0x9a8e12ee214668c1)
(br 199
(k 6 32 0x146354f130e57cb79cd33228ccd9b134a1acbf87918263433d0f3d46a9a65c4628b19ee3247c87126a1ee708a6b021a6bd8f325e4dc68977)
(br 73
(k 5 23 0x3b90f0773dce11ee214b29691fc438712fa264628a709e6349b8971923e4978d515a2f46088f)
(br 72
(k 7 39 0x3449c8b90f31fccf069604df9830ee65462446b4e1e6ac92f1892244a9350f75cc3e87a89cb023a8530f65ecc38791f2272708731320d93c44f1394dc254384d90f134cb28852d2296c695937e1ccc38530f612c4c87909e4bc9b8f954c1b26687b1e63881724d44a99e58cf50fe1cc7091e1b23e49702e86934cc39912c22644b8a310e5b49a88d2f43846698a1e2384ad0e12be3c57706c9ea60911)
(k 9 45 0x10a192518ae9e21a6b18ecad21533d4db0d96143886796322c3c4d50d525c798b798a15921ccb1395f4535370d69a6325650971e254c70877102614658f32c63e55f0648fe57c3c47b94ec38788f75c462d2f04d43f9ea43cf11ee3847c9655b41b225cd31e65f4628d52f56f22e4d4ec9c30ee312b193912e12e2388787e69c2295f0ce3e43dd2f0cd13c345710f6304be98330e1cc6d8a6a6e1c4534e10db6fc6ab3e1ee1ee798a58a367cf19b90de3847c93926ebd821ccd0f61ea5ec8d2fa6f41cc852f21dcc48c527a4dd8d15921e3dc29d6f0f758c4099922e78c3c8732c2314459371aa3cc45c539e21ec43cc925e1e2c485e8e23848f0f10bd3d47b87899a3849b8c92da5c4be92f1aa345950678bd34a5b4bd8cb312698979c24d4be8f10e214e60b022c6354c19d710f62caf98114d644439713126546287519254c3892f59c29602d8b1b62f4c192f0f61ea798f93d625e43846b2225e7b87b98230ecc937196d985385396f3dc788d52e23249790f26e5ed770d3444139384a317a21ebd96d26a3047c8c93664bd7301fccf36442833d634f43848b34a6843c83c8f60f67b8788c913c34d991aa0d91927a94e1929b832a9c86934d650c94d4b889eb065cc0f67ba9a2723dd770e107b9c2ae98a3e421e6a8399c2c68604f521e3687b92e1e2324b091e0f21bc7104b9921bd7b1e61ea1927896321c5ed7d0f52f43cd2f0f519236cc10b917a4691125436c698238db234628b90ae0873342c8c513c4186c8e24bc3cc7f0bd604398752221f4649372a61187b8d521e3ccc096117210f2e4851024dc196a9ae610f3654d0b9272365650879e2649110d52f46292f0f71c4990789ea1a61197f1aa65410a69abe1e24a96d0e25646898134a32c4591112e5cc4c88d26a4bc6097b2e22f47993727a3e4ad)))))))
(br 189
(k 7 33 0xd334c8b5e4a74e45c98d2b4d68699aa4444e53d06889130c6498215a34d710e161c3bd730dc9ea3559d10f12e41861ab660c27269ace21e58c7f09a1aa5e8851f22de7b89e88e6bc272788d11ee61cc18cd316214889890f65cccd9d70fe1865e9461864e4688f922ecf86247aa727987a8cd1aa13ccb86f0a3384b39af33667d4b1394dc4e53b0a75dc4092f)
(br 94
(k 8 45 0x2a6489a636cd687d1e607d21e0dc8f3343164b847b5e63cd89112d221c3dd6d2e41de9c8da11eaf84534e084d28d511219e364a70f51824980fa519b6365730db1b2d98c091e0e5393062543086b2fe5cc408712be69cee9c31e61946893d0be67c4682134a3543bd3710a5696b1a55f46755b1a514629c9cac226a9d86c9061813d4609850da22c3599131e444ca8d92b6674b09b31b64c8c91393e49784aae21ec29ccb1390da0d35a4c15e42b24b8ad27658ca98f91b21c4c88c92f24bcbe9711825b436ace1b618f334f75dc3cc488a71de33c9790f3145741222b48791e0853919a4dc9d92f2ee5c44b96b2c23e46895b172364c3)
(br 76
(k 8 38 0x13918a0ee789810be61c5c8ef16117224cdc97d26e4ec4b85ca7a60877b2a0ba608f914b3c4b694e1f2c98231de5847998f18a0f42f85c92644430587052534979732764dd8b1576bc4f43ccf159c305630c11b6cf8ab916182248798f918130c174ef0f613c2f9732761fcc688325e444708d926e5dcb192211c0d13649c9863c434cc11ac2680da7a9825343d85709b8d9384a698a2e42e4789224bc799462ba3047890a196408ae8f11de28c3444d0d32e4c90c51721e6788c913d354ad)
(br 81
(k 9 47 0xc11ee1d49e86f26a1943e4951c216d03d344d095b36a5bc2b9dd2ca19453ad2564244b6b2a4f4dc89c92a1e23b89ebee1eac287892e5f4d79371393647c92f30c07d2ca6691e1ccee97f2fa1dcb989727a5b49a8710da194b092f17c1391f4ac91abc8f30b190f0fe12c3c9833bc7b8669c25cc4592f38e24c4b9a512a1863993d29a31a9b83c9e25c47c8f32b44e54d4d5572721d43889726e1949e86d09a36c2b89130c3455b0cf16c9789c8db52c5657d30625e7b9870ef5fcb99611391f4288e10ee1354e4ad1b23e47989522452cb296d362634ca95316f43c3c49b8d921ebf86c92e30acf86cb062ded08c50f724c79861b4a1e2be89cb1e1cc9a8a9ae653497854cc31ee564708d91f23cd790cd61c43ca9ae2126b0b160689e2629791ea0c23c4ad6244f4aea221820ef1b6608f130c5e55b0e160c52c9caca0953059d29a1f410e7a92f33430511060a1eb8878b12186ae8f30c3365810ef1b6384c79891f23cc4898726e364979970c5382624cb9eebb8b48d913936d3b0679e2344cb0db0c130c36ca718a56ce09832e64442e87aafe5e44f51710f52cb486510632c34c609ed0be32c2b90e27ac28d10c12b4a688b8c52b678865c5fcd336d650618aab8878ada24463cf312e4bc668f92e436c364f10c326e4eccd1ec2b45b4f72b65bc978f117133cce86b11a1ec850469ee27232cb91e24083c9631b24d4608f91b611c268550e630cbb99519a4dc3d93b1e6384c9)
(br 187
(k 3 5 0x1e2668f72761ee6c891)
(br 204
(k 8 39 0x7c93b0d115931424c6889123c888acac261c3289cb224ecb9834cb92764584886b304272478c12243dd6b0f74dc9794e1a614b1b67a9531e6344c38c891a584bf8c514b24c978f929c4e4e10a770c1484712f5ccb59372224ed8b0c696529cce96d222bc89b93b60c0f11f44b8d52e57d0608d129c66ae2b49713865641f4f126a6943687b0ee3e44b85734e4bcb98d126e19c3f9572d6234be8f307b3161a69c9864ecca8649724449509a12613d34c9c8abaca3ccd99892e2754b09112761fc6d94e5cc659870c15e497b0213b19a564488f92e47096b2d24bc3590a11e4ed5b15316131a5b49d94e56c7996b25e2146a88912a4f4ce8bcb16c786993527acf84e4c51f2272c5ac66bc43c52cf72ca1e69c8c51f220d67)
(br 206
(k 7 44 0xc15641e47d1122be788364d36446894d1916ac16ccf1965b42b84499a0c162dd335a19ab887b1b63dc272618f11ea4892f0f165c36415c6cab2e68698c5234c1830d5961434c7bad62961269e96b25e4d4659b732e774a68f92aec68c99392aec7865a220e63c47f061a725a5950c514b3258916d19162d870cd1823c58126e1ee1cd7309720c1e246af22ca3e42c90a1f23148b08b2047993b)
(br 184
(k 6 31 0x10f34c6d87b19a69caf93727a12e7b85caca68c5a4890c325443c850b092eb38e1b1a08b55d9510f61c43d9f35a32a25c3450f32430d7310218a6598908d6bc978e11e631abc8f9)
(br 83
(k 9 45 0x91564a685b372a994b3623549e8b90b264ca68db62cb09a70f55fc8b8ab98a1126c8f906d09c986608895f4c1834cf10b94e4d2b1e1e23dc6a93d306774c78d90c32da878d126a5358d16f21e384d294d11a3c45690a1f2c487b9e61de8892f0db06891e36c7b8e11e655c369d13727a92f1612143bd1131245c2e4d910f24c7cb022b230c770c51b22b49a8c11f212687af229a3dc3449aaaeb593705c95734c688f72963cc8792e09122e6990f0d63bc3698d10f1a224cad0709a63e4a681b2243e4850c31f4c194b1e64dc979111cc3bc4b868a1e3d87b4314d943c7b9b929606e3187ab2660c2c9812fa18649843c629a63989e8ad21c34d890c119c788570f61e246878b0a0f22f8971122143b91125e3cc9b8629f255c950f711230d3b0730c14d44685b2fe63c098f93263549b96b0c617c4293b0ae3cc3d8cf5cc25c8790617223c628d52d64dcc197f0aa6342c8852221dc6893b1124d4789812e65f4b687b1064bcbc8f36540c534d0f2ae344c90488b93d41ea9c99a6143990f15a254364e1066982c88b68f21ec9d88326e5cc978f922c3646d848a7227260887b1e6343688d1e21b66692f0d3314b993761c21c5f49e9b61cc458f1112254608fe1b64081a4ad18a4eccb)
(k 8 49 0xd34e478b0a32c7b8c51264d46099310e814d38cf3b22de688c90698cf52c879630c324d8b0fa2de3169cb1e272ca8b69122724288116f6b430c66afe21e9e89ab062d2b584b94d12622d3708b366b984d5590d15a4b289c8ae5ccca96330a204659ad6445a43c5395f497866a220c3126654c29de36c9b8f16045a49cb0e1de3d48894d2341ee9c89c9de3c4950c919a3f83c4c3222488f31f21e60cd344ae9632c26988bb0a15a4a9112e615ab288325e60c3d93b1aa1aa7b8810fe19a304db08f186678c51f25c81ea9a963276354409852b43c4c90aa1aaae84ba9a6a4b09950e25647caf22b21e6534ad19233c7cb1219a0b6688f918a324878b23d63048784a8ca4bc3f9b21924ec4a93d2da5e4e1)))))))))))))))))))))))))))))))))
(pb 4
(up (k 0 0 0x0))
(pb 5
(vacF 133)
(up (k 0 0 0x0)))))
(pb 3
(pb 4
(pb 5
(vacF 133)
(up (br 93
(br 90
(k 9 58 0xed57cbd9c336e64cde9c92c21ec549413125cc6e8b295f59cd3a8672c5b4ad26a2143e8d51a92c27b82055f6ec3749315f4c4d98b7b3e1ea78898b824dcda91321e2723344e4bd3761daba889acaad93b1412ea634538b71427a4b29372c23348fac62de31c5bcb0a826b5850ed1ea3dc5e8c515226c498b93da72c529892be67c5688d1e269ce087b91230a4c96d2e64dc3e9355c4584ad96d1855942adcb0cd224bd9bf3322745283db822ca4d849b1a2dc594f71635c4da9932e6624788699654c48990f14e2b49b9a726a265810dd1da43caf95b60c3547b86eac24dc2f95f272c782f49d83c91f5056719a44ccb0b2a86584b1ad60b1ada6e8ed0fe57c6697126e29c98afe1aa27234c3fab6bc8ba95b18e1dc7b93e1312b67a87a8ba92a21c5b97130259c4e9d5122284e098950cc293b2e6214b0ad22823544d54325c3dc43ced2ea5184e5413fc3547889711e27cb10f70d522e56d6534430a44d6337e6bcc785ca624dcc68971262ac1a9931465d4ea9b527260c7f88f11a3348783cac2604bc97b2be4d4b489f0fa2c468afa2ce4ec879750f11da23454a82694af9cd0ed3024ed7923e282b28cd08b079504d30f1344162b7b7a2e2c98698cb162d68a0ad2634d793116e3547b96133c2a433d791ba3344b91707a34c4c88d1ee57c3dd3111e47cd68b12d2604c68a12f62544f9352ca5f8658339ea25cea93112631c3d4f11ee2144c89b15a3fc3998713a1f43d8d504a5e4b497b19a604df87927660c9a8d113e2fc5090f30a2549b8b18f7594b3)
(br 81
(br 161
(k 4 6 0x1592d23c4618ad0fe1ea5a59f)
(br 180
(k 6 38 0xc512ab19faa09bf2f22cc438f72622dcc689f0b35746ad0f18964489887b063266245899123e1a878aea18ab086697229c594c71fe2fc4887915a24c658d12f65dcac8c113631a46937)
(br 88
(k 6 27 0x7ea725c4fd5044f93738e1446688d306304898a51a226c6598d15a21cbb9bf1fe64c204b32622dcbd82e88d1023fd59)
(br 199
(k 7 37 0x2f47a8cf0cf26ce89851822cc4e87723e2545297730eb19df36e70c7b8ab30627c2ce7698919eb09793020dd58cba8c15943c47bb7e34a668b088f8f72cab191a2c6284a71752c61daad92e1fa5958d0f53445957b0cf4d47f937)
(br 79
(k 7 32 0x1592febdace5b4c49ba2766d86112226a4e9610ce26a6786e91225cbc899166ae89aab613a8b8ed0b2af65647b9ea1da3d47eb022b64dd7508799f36c7f05f16e31cb08a91e42f4678c61da5c87e8ed2fc186b390e4c4658ff)
(k 9 46 0x1a2b3a766183d57d192614dca820db56caeb1226a6384390f5cc2ba3f9db2c64c8c3b8eb39632b621ced8b90d229c1b8ed0ca2a4558712148f9131e233c58d930cf24c30e7891a1da56d7b13519e3c82ba695353c55915d1a219e9c9412b44d4ad8c75dc2ba6299626a9b84688734a44c3387d1e24dc6799315a22431ced0f55f46884917a0febd87914e32c3d5593745f445d356441969a9fe0f536c658ad9631635fcc388fafa2c6598b1b2212228858cf5264bb8a70ce124448ad50433c8d10f3dc36cb91565ecac8d11025e47f9355b43b47e9631ea5643446323e15b4d4f11262b443cdd0ce4dc658ff27433c4e4c31fe3dc6589530429c7b4c50955ecdc9910be6c43f8631662e4448c910e2b49888519e32c56c63ada6a4cd16311e33c6687f1822646886911f30c8797b2fe4d421ea0b0e3d4d89855c43d4ac84a94118a61c1689d3be0d4668c10cf43c58d6d2b26e9b10f24d4b708bab6166b18c526e1da4786298225c4a8a08fe1da7f8618d21ee4e876af221e5b91f26c3b4ad8a91665c4648f11264c44d8990fe5f47f8f51964dc678aeb125b5810f12fa19a344b88ad332604348993da2764dd352f233cc49c532a12ab997f2faae8c72621baa08cb2dac68d48dd1b637eadb062b22fa33d6329424cb68cb18a3fce093111e5e45c89b1425f44c91731a47c528bda6a5f82c67697f42630cc68a730e43c4d99d5049a937159304c18a097e5ecbb86599aba8a093b2ee31c3f487ace2acbd9870cf30c33c8f0f219e4689d89b3fc9b8d12b247d610f72ce13b574b1b0e282f78970fd30c3f5771592343d5131635b443c9db1230e44c3c98d36a505710439fac18ae939186bd8b90ae9fa6089daf21fa5f8679362dac887e9963fcba88f22e4c565))))))
(br 92
(k 9 47 0xc395d0870542b5672626ccd69b93621aa2764d9a91b622d631351ea47831a6e304668ae87eab6be8ae8fd19c30c47cf50bc4d47a94e1fa34c3f4ed25c56cb691f1fa254505736442c65055d362c986a84096f3b4cb10f0915bd8306a92a33440aee1fa56c890ed14111ab69b11415f44b93730632c991392c63f4669c93765fcc993112a1e4ba9ad3864dc87b1e2de36c234f51ec32c7e93e0b19411826a9ee2b676ac21393f5650b09ee5783128f93126e6a89f272bd8574ed1a63dd810768cb5047b8d32cc43cae8a08f51ee6d9422b629c558af33e4d43d88936225c4c8ad38a63c899312821aab69391f43346596f1427f83dcb099f3126a96313e3fca08c32da5d45047f102b58284db06daba5ed3b2ea44c6a98f35a34d5f0cb3122247b91f1fe27643c7aa82b881fa7b97b354575411635b5691412945a46487aade4d434c21ccfadeaf8b4965624354930db63c4ec7b8af33ec187a8ed5ac26cb097169c34cb09521fa528ad382a184d44894336cb48fd2743dc2449a9b6588ad8adabe43c669a213532cc7)
(br 104
(k 9 41 0x7b59d5d2862ac286b39792f6b789d8ae0aeacebd94327c26eaeb121aa21c6726ebd89bade5ccfb855116794d48d32862f6c4b3e2724eca199f69c4dcb99435ac26e9a9430f4d98628ac8f14d4b2abe1a950cb9ae22ca21c2faee26a26ab793727636c249c9342664d49773122acaf86708a15c634f55fc2ce5bdcb36a5ccb89436443dc488ae92a57c559260b34ec6356558c594ca8cfa72d8829d5d39643c2f95f2de644bf91361c3147aafa2a4684ae96521e2b2bdab621e3c46d9b52c624c9c9022723dcbd8c92d60489ee9aa766ac6e9893ee1c4d98f50f156c5bd4312a2042293a2b250c564d31661aab980c93a2bab589dafe2ba6790f102304c88ae92658cd9ad21734e4648d52d22cc4b8b5ac6644b797f1526c4af95b2146842f45b13543c5b84f8666acb886707a29ce58cf30e12434d5b0bd57450c6797f2bc5986915f5a45bcd51522d26496b1025f4b1ada2f610e36d5b26e2cc5386db1a1e267b1e0763c4cb13b1ba5f8658f72c43dcc713718a34ac39ab362704be9fe1d7152594ac9bab08674674dd2f21ccee89d574b98a91e23fcb78c72860f7354af93561c6097119a2ac5895b2fe5f45998f18a5b4ad)
(br 88
(k 8 41 0x3c450cf515a3540f98f22660c9b89f2fe43c2b4a0ab61ea4d87a90a5dc3c53b0f564cb58f7061cf550c9d8a0a2622cbd89b2ee2ee7b8bbb263047896b26e6d4ea87919eb482f29c9fa26d8517f3f4e987abc64dcc79873526c43f4c916d25c3c8990ca6645298d3065dcad9652d64ecd7a824e4c2ac621c4d4648853263dcb18912e221c9896d36a1e45b9891364080d97e15b3d4504f10f24dccc87d36a6b4c68b71823349aafa03d88f12e20c529db17ea09fa33ce299d04a4e4de8cd3aa1e4c290f13e2729a96616f3dc4e4cf2bc26c6a8ad1370fe50cf537a6bc2546d8f52cc8f89b87f58c408bf564504a91591412866d86da6a27c9c8a914a2cc408cd2742b64d4a09e25b45647b9ab4e4a191a041a7258cf132c1967a9352722a4528bf0fe4987b8c907a1e44893123e154b598d2ee44cb88a91664dce09d516e0ccc990f2c65f4a08cb13e3341dd59126638ff)
(br 79
(k 9 49 0x59cf73869daba56c3f8b390f5849b8a09daa095b1da2f4988f118e2be3088d2e22ba3c89315d324da8c2b4a5dc59d8313b5e4c88afaea2b6e9861a6e05f56c5eada2ee73d9509526c73cf716758457c5d55b2142f26aa6a27653b0e1ee56cc10d595b2ee5fc4b87f26223c5f9c14ec9a8c76044ecaf95b1ea3b4b093231a2ee9d8c60dd1673dd5d2dc2ee7b9a35643f4cb1771695645853b2fe5e48b8ed30e624988f564c3dc276ae9593924d8acaee1fc3dcab08e23cdd8bf19630e6683eb0630eb388f9855b4c89b92fa2d22ce9daca31443cc385655d4dcc11412841aa59cc193710e78ce393533e5fcc096d574ddb1226a43cc31812daad86a9375d4bc9311da3d56b0bc9e243ccc97714e3d4c2863060a6a36a3c48f9a1375390e631c3049aa6e2ceb58374f5724c487b92a0463c4319b92ca2dc7ab0e0f73749bb066442f44ecd52644dcbf0aeab2b884d5395d4be9610bd3b49886a9fa6c57b09daba5ec768bf9395649b96613233c2199f04630c608cd386564bb9ff3621362f86eb066244381ba4d87d354952fa0c9375651655c4ba86aaf20fa5e48b0951fa5587b8cf2843f4c50795a43d83dc9b24c4d4891ea19e18d5b0cf272488970a14c43f8789965783dc76ada2b69d84596e5f49b8f50f71b64886aa6a2cc658c70cb19a234bd17d3f49d07897a33456cdd1aa5ac608c9262274e08fd29419e9d86ea721fa3b4db3724c43098d11f5d44689a94a3d4a917519a19a5ecfa8ddb121fcbb8793561943f55f2c224c4489b22e274638cf1962c2878bf11656cb68a92fa704dd1664d4769022ca3d4b48f71675d4af98131a4d58f1650ac9b6b49351365ec768af31e21c598a91baa18ff)
(br 89
(k 8 37 0x1da2820cd6f1956e4fd39e4d4c096919a45c5bcf51821e4e191f36cac86a9e22827f8f70b091a4d4cf10f0429da7e93b2b24087e95d2b22c6d59a623e3b47a99d2b24ec498c119c0fe6046089d1dab793b1fe4d8b293b1eeb587689daba6147a9593761e4bb8d35c4584ba8811412de3b55d6242041167a91e254578bf2ca6ec8f9853066fcb59731e26343c93b1fe67487b1e1a64d47ba6e0f54e417e1ea69ac6a0876b0623e4b89331e3fcc489d2d61e49b94210f1aa1cc1b62b9eaa0975189142768b3ad64d4c18af182334d58931fec385dc46a765486a8c538231a7a8629613b49a937152274a503b41dab39aa704c290f4ed5d1ea3dcb09752da63cff8fd122294989871525946287a9a6bd8355653220fe1a4f519e4ecc488b1526144999d1a543c215bd0812b459c7a8bf2643b4f131a7047f87913ad88354ac9e23dcc70d535663c5bcdb27660cd39611da24d43)
(br 180
(k 9 53 0x1fa6a8853b670cee96b1226ac618bf942ae867d9d1eaad87eb621eaaf8ae95e1311fa7dd6f50c50d790ac9ee34caeaee2b42deb2b222ba3f58905707117a568893c447ca0ac62be282432cf8ad3aa58cc28632265dc50db715e6f4f526e35a7545085538a1c50896b32a594c2ab2282c485955f34a664289221eec897330643cbf95b5d42be5dd7531221c3d9b32c6142574bab0a5ccac88d3065bc87ace22c7e9a536e64c349e93622bc189a13aa1ea5695d312116ca8970c62446496b382614bc85721e6989b0d358c43c7d2b61ea438acb221223247f3062148991724c67c7a8f119d5bc5957510a44cc895f2fe4dcd89632b643cd9af62b22f6b29e936e6fcea87938e6cc499313125e4c29bd2e62b4c683c8f1574cf1632763dd8f02f47e8a722e4dcc18ad5043cac657cc997b1ee144c68cd1bf2f6ac95d2f2be87b8fd1261f4c489115a1e44697719a1eabe8850be9fa334a12745ecca8973da1fac689307a422c39793ca24457c793222bec18bbb2610e5793103a0cc8797f31e6acb986aaba18763cbf9d558c1b6af9636242b4cf2fa192ad8aeb0ab687b8a19633125dc4995f3f4c704ecdb31e26c6196310a538791433144898958436c9d86aaba284c104d88d2d645cbd98935a3041e83519a564bc8cf15a31cb19aa21c6e4c52fc3347a9961b657c5f44aab2504b18baab62b2bd89bb8260c50d870cea82c787e94e33e1a8710c931461d733da5fc8795d18231cc49911961fa3c5850f22fd7116314e584b996f26260c3885732a13c8795b36a14ec28730fa2866684513a5b4c49c120456cbe98f3262867a96d2bac08ff)
(br 161
(k 8 39 0x186af8d31b6f68dd18626450975302372d586acf51eee182f8ae08736cc91da356bdade2bed993b1835dc142afbae192789b53aa07b356ba9d767c36dc11d72be0c3594dd5643f46e87899f5bc57ced16e5dcdd98e06aade18e648619b6b28ed2b2ca8ba82da7a8dd5bd652c2c489a89aab2585a70c0b3e3dc3188b10a1cc5b89b0a23c4c4836d5f382b788d37664c5797b2ee564c19d52766acb2af22ca5ec5959312e1e46e58322e61cd08dfada5dc789b337670c769a716556434d5f1b375c5953b59c6ad019e72f62bcf697934e59cde8792c2704768dd5c43566e86e9926ecd98793866f4cf8632766d4ac89937e25c4689cada69cc48af12275cbc8b738226c789352040ae7a82f9b65ecdc9c108b67c9d8f163c5e4b39592c24e8b09890d31bab795218e3dc930fd1ee2043f8f12ee6dcc79410c63b4e09615ac1ea5647b99315e624a09bd10a698fd1da374ad)
(br 87
(k 9 45 0xa0a827b8a095a2144b8710c626c5ed5914e132508653861734dd93396794c48adafeae8bf1925d427678af209a9aa44cf114e214448c11562fc498b712e45c3d9221fac08a515b59419eb293510a5047e9ea1fa33e4e5592822dc6098d30e31a0c55655d2f25ed930d325c5658136229456d8917e5956f07f10e3d4448c1142604d990f1594ec4d91e13928278823d372267aafa06aab21425ed8d5bcbc9bb3126ccd590f35a4ecd78bf1925d5910f51fa504498a08f6282c69b516e6644b9812f23346087d1aa2b27b8bf5b43c44d9352de214d987f2ea6c4a085eafa2841e46915b2ea1eebfb121fa3549d92e2fac89ad1392821a56517b2b2c9856d6f19eb685095917e5b58d16f295850fd1e21f4c49870e21ecb68bf11e2b67aae22de565831351aa3d4b69b304670c7e90f22e2195eda92826045ed8913b7dc504e18bd8e623c6a8e8b123349dab61851a6ad99f372754e997361c26a9c94a272d88adaea1427449d8f52f6ca8678d35e42f4c916f5c4354c109560c3baac991372304c08a519a70c7eb260f134c5e92627622cd997eb387e8649aa24c3085911e294488c12e6264594cf2ea25cbc9b32b230d6113b0dd504ef97d0952822b5670956545059f38e6e44997307b8954ed871355c43547b0fd26e628cfab62b2dd830ca092ac49b11592c2504669e526a2ad0f1352144dc6991e1fa5f85eb062b226eb79832446059114a159574ad8cd32aba86794217ab6887af23248b8ac9eab586a87aa2e6587b83c55d354574bd27425433d3917e5d47b96b35e274e19c10cb334c6b1e1412b62fc508931565ec1689b3026249baba33c7a8d32a43dc4d53b1fa2fc429654c4408ff)
(br 182
(k 8 39 0x5dc3b46e8f1624624cb13625c638b18ad44cd0ade58d8f2c23dc6e97a13959c3f58f32c59cae9855dc408768f531eba8469850c567d7d0d0ab63d4c988167432cb788f0990db3b58f23ef285687a8fe47c670ad19f56c899561ea58c47c2057532d890ed18f2b42f48f1ba47cce9756443b47a9850ed6f455b7208f58ca715d2c65bc58c87aea4d8225635c432c8f96333ab986d9131633dcc75045d4b396f1eac18478cf5ec6b46189d2ee5755917506385932c8fa825f87e8f533e1f46258330e31c6589b2ba58c5b97d1022fc2898f57c7f8e0810eac97a788439da2fc2889d1ee9a8698db196bc8548f52be59cbd97330e33ae0b1a06d9eaad8b0ade57cbc8a0ac66247f9715943d4114bd1da3f4b18b71ee31ccd11f11f5d44c87fae62746287691a58c7aad611a2fe5bc5bd7316eae99d23e5dcdf87930a5ad3103caca3fcc4b022fa6246184592647c5498f2ca634c1)
(br 72
(k 9 51 0xf12dc770f12f4bf8af8db33c7a44f0cf10c3143b97f25c33c6d86dafe148679521ea3c4350a96643f4871852825cc7a9391a632889a6e1a63d45e83510e10e328b73323089c8ad5e42dda513b2c6c98568568a12f42f4a917c18a6a8629521b65e90a0db2f46a8ad0ad21c4ec5b0a10a4178470f120c3289d95634ae384f26e3182be7e8f536c7b1931da2dc679162be21eb7b0615a15d2854163417a7a8b71dabb847c5b98a2887a93526e5dc7888b2726c43288f15a3e88b88724c2c6a08933066b498b1e3fc45c9d95b16e354cb1412ce63cc39bf0ed5dccc9a51961fa988ff12643cce95f06a6b4c185116e6344e5791e2c885b93523457446867a72504d28511563c82155d1893b4468ff11e0d43e9320fd4c4c7851332194c695d2242fe5756331e45c878d32f222c1a9a3322794469b33626743f55f1fe538614a09b93f43f58d39a21ec88aeb261b6558adb1e1ea3e9771631eab78afb06144458931fe4c44a87911a33c65aca1392827e8bd0fd2dc448ab1fe1aa789350f22645699314e4dc4298d11a528af830a629b62f4fd1321e48f8cb58456c5baf628232c788db20444c9a836d395e4c185f2c21f4558a711a5ec7f8812745744a8adaca4d49d97912e3fc3198313a5845b9361da254398db31c2f44c4b998933e284fd3dc21cb19411ed2c65cd751a63dd6b17f1da3dcdc9f5262634659171166081241a90a3043dcd52fc1734d59d2ce6ec329af0f6274cc89d98a26ab786ab220f6508db19d56c8b85e92a2baf28b73ba2fcb088714a1fc4088518258c7f91f19659559)
(br 178
(k 8 36 0x5051356cca9e519e2340fd285875fc6b4a0ae61faea87b916254204aeaf61fa264a089739624c9a88b10e1c41ba7eabab38adb7a2ee5059306e8cc9eeaeb1a26a56dcd0ae95b2ce4c49a9ed366754c29bd2f62253b362b8858d5b2f66358f03346eab69c9bd31a5296115b5d41fa5043caba21c5296137222c4d8cd29c142878f760c2ac6a963282b587e8a12765f87e89a94156cc70b89613f4b3ade08f58c328a0ab62c6c69cd35a64c43db53c23343493526257d910cd1ea44c5f9960bd12a9c9b133264c1d98d3226b4dc97534a584b5b020d54ed890ad9fa6f4d68c2aba10aba84c98e5ac458952624d44d88d19a1e4e69613143d43d53b34a31cdb9172ea204649913aa32cad8c53765846196b5644d417eb39870ca734f29311362c6af97f19e9d8c53043f45746da76bc8ff)
(br 176
(k 7 36 0x64a761fa5e96f2722744b8a93ca4dc5f9ab13b33465aba294c79912266cc1967eaea14abe85f49d9753f56707e9da6182fe9d9522f44789b0cb674458b719a47c9b8510924e4d689718e6288f95b604bc83255d30447cadaf61ee6987e91a3127f8504891ba6783e8c52645046e8f2276af959)
(br 101
(k 7 25 0x2ba3f43f4ed23e2fc9a89d07e8f55056f10215d504850c126c56ccd0cf1aa448ae88fade33571163272c08bb8b79da3547e9355d45d43fd5d1ea5385b83ca825087e97563c59c9d9755ac1aaad91326ac88a0b1a1130ed5d541294226a0887ace674d5b261aa2fabbab21a64ed79)
(br 199
(k 6 36 0x3b4ba9393ae7f4b889935221c458ad58c6e93b30a25cbf91f10a674da99331a1f4559fa43cbc98126e57cb58cd11a5ec7f935)
(br 77
(k 8 38 0x15d1aa2d89db3a5d4f535257d7f12a2728b9b91a63b4a08fd10f25c8f9b33621eab19d32622825ed910baab2be835559276e789b89da8258c8f871182b8835535262528699593144d44e47e8b74dc93047d3b3322dd5d5e416f67447d7f5758710f13711e5757b56c504ba89bab239e564f715f2764989d9411dac98ac8d558c5edad0d55e443ca0942282be8972e2c28a907891f3546e8ed32a6388994113a3d4bd95b6244e45295960447cbf0791da3245e8fe276c18ff)
(br 75
(k 7 38 0x5b9a703668cc08350ca3f85b3b63dc989ad2ba43c3b86485719a58c628550c21944c879284538b1abe4dc7888797f36275c8b9b330e1fa4c83cae26243384c83e4dcb18771e2618be87932658c9b8450ce45cc08f12742dc1a98e14e5058d0a11ee5f87b91615d354618870db2fc89139282528ad8fd22ebc8ad8539fa2dc3f8c53044ecad91a0f736d590fd19a5e47b9632b24087b95a2ea8f8668ae84aac6a095938e6986a8c724c314ff)
(br 73
(k 8 26 0x43cf71632b6ba86990f59c5747bb0221eac8ac8fd64c504ac9773562245e98e1da34d7904aa825647ab1a0549ea699322ba12a6e8fa1923b47e8f62763b4570569594eca0869b12644de9b10c656c7e85eaea18d5d4f50c5214338c12f26a8f134cac8630fe3243d8308d2226b886a91356c4286aabe2265b87bb625e42b48734a3823f4ad95219e3e8439561fa2849917c3b456cc726a4dc4c84911e2142e8c12625e45e8fd27450421d592944e4a08f760c504628d322e604db9591425f8ff)
(br 66
(k 7 34 0x17a4ec5391f1a67e8674dd5ec3755b2261e4478c55743f4ed0d34d47a9b13666e4c095f06a2b6bc85b9822b4668ad8d52826781ee7ea827f4d995f1822dcee8f517a6c45047a82d2624dc9a98a0d43c97b0fa6044693215d4ecad8793024dcbc88b15a304bd8cd2d6b88adaea11ac88a508b0f73544ed0f5642fca08a09b63b4504cf2f229436d592041fcff)
(br 78
(k 7 26 0x5f45b9ee2d8c519221e5e84dcf75ec3c45750f2f63185e93218a229b11fa0870fd284db56c2826d8fa0ae9bac29352622f4ec9c11ea5489a95a10f2826e8ed5ac43c478cd0fd47c8b05e8b65f49a85d36223c7e8ed0ca21cad8ab19a2f8354f72fc1fac487eab6638a095929450431cbeab2c88a08a52b26b4508c926a408638768f510f4ecdb5e43c47e93519ac08ff)
(br 76
(k 8 39 0x5130a3088933e59c128453621f4639b326a57cc08352b208c678ad1351e434d6b03d30ac897d15d6ac1ea325631fc505890cf282528ed0678db3d55b11f2fc5dc6386d9fa18ca09892845041955d1da31c504792265ac3e87a942564c507a92a2b83c5410255f4574beab21aa2087a8f61c45f85d0f217e558beb6231476857332624398a92343541fccf0504cf2f4a118a18c5f8ed15257c2e8c714a458629351921a67e95d2dc3c4618bd1aa29cac9821e229c47cd32044d4ff)
(br 68
(k 7 22 0x1ba58c3c4a092ab39992824dc8997f26a154bd88f2b630c669aa0fd58ca10bfb225acd884515a694d99395d44ecad8f5382548a08b71aa374a506aa6a2fa354619631ba2f6ba9eaac87e97526a4086a93516e1b67e9822765f8ff)
(br 96
(k 6 20 0x1794e5895649519e56c5f8558113145c531054ac6b985eb062e659cadaee2f656d7f1876055d13943c29dff0c55f4314ad0ff6d426aacaea1ee529b1)
(br 69
(k 7 25 0x3143d86731a644308832ac34cad19a1ee5385394a16e5d49a98e18a388fd0ad19e7a8fd30c3d8ed28219e87867af20ca408bc94a19e3e9310c629c4d4c728433c638a09a62dcbc98d1a53ddab0dd13534c678f55c430cad8d314ac08a0b261a631c67b121ba34ca917e0e215d21e9d8f26a8ff)
(br 70
(k 7 22 0x22e509ba34d9534a31a4e4f526226a0fe9d94e1daa09b1163282be89a91f26229c6a97d6640fe4ab121022b24d4951e433ca91350c9254873062761cb34ab78c3564b1941644574a08cd15d2faacae21ea1e24d46992a3886a97e16e34cac8988fe628539fe0fd374a5)
(k 9 41 0xa093b5f4669891a61e28f88311f144dc86716e3dc678cf9ea0db504c93664c456db102d8a915a7e8f52be6b49ab0a0f523da50fd0beab65748f8fe4dcbb8cd1ee6c57f15d3544080db69d3b1e230a5e8669ee6943e8349aa282648af952282988a0afeae9b90f23d4950bf9672beae9952fa1eab7b0613b262ae963063a82c4ae219d3f43f4f52b676c1a8cf0ad9dafa8adb2a6a4669b12e257c56d8926aba8ce91f0d9a728795f1355d4704ab05d0ec3382f89e1ee21c6510f76c57c830ba9fa388a0ade1fa228baa6e3c4678ad0f26c46a8c616f2fe57d5d29c0a12f46995b0fd324288d534a374c2a826b4789356441773d47eab6bc8674fd156644284f5276c9817a618c9152694bc9c118a34cbfaba0caba98311331cbe9b92de5c4988a71eabd81ba548ca942704679bb18e34ce29392621fc36d353465fcbe9712f25bd5d6341e27b9410479ee33c6697d0fe34d6730619e9a87e98e6c4dc9791835bcba9915ac3f49a97e1352b66d8cf3766c4dc9372de34cc99833222bac497534a4c4b58f116e31c7bb0219a7f86a95d06aa6e6557519e21e6189a90f2eeb38c50db31c354dd0ae9babe89daf226a408bf0f556c7fab21774e43d4ad8314ad9830766d8dd2f464ac6282ce8ba8122ea1a8bf13b5acc095f2f63347f93503f9eaac94a0c91ea618c70c74dcbf86d8ed18e538631c72ac5f9089ee60c56d9110f14ab88639395bc56df70c316f56c6ab0e276b586190e2b2ba86aaf21aa6785dd5b2a436c6aa622eed586a9591eac98638ae9c92ea16c3e99339e60ced8dfb3e7846cdb90ce4dcd38ed3ae5dc5697103e4ec619d53f46a8f10f2614b5a8218e7f87546395b5043b579624505b10bd2ba21e3fd3b2f66946693563573)))))))))))))))))))))))))))
(br 87
(br 180
(br 127
(k 0 0 0x0)
(br 96
(k 6 41 0x3cd590c52fc598d10cf4c424d6d30223cb384d23e5e42095b192594328cd2fe7945188716e5f4448ad0fe32c50885574a190f366094d88b116a5d4c78c3)
(br 184
(k 6 45 0x15a5d4688b334ce786f2ae63cc487b30224c5b895262634c898b3362e4bb86d30a27c589ea7fc458f72e61c4a19872ca3cc9d8691027b4ae8c721e2fc3c8cb)
(br 101
(k 5 21 0xd53f49d881384ab8b52ea1648993112e27c5c8d11e25646787d2ca2c45bcf5)
(br 192
(k 5 26 0x50cd32ee7a8b7226754c787b2c26343c98b3262549d89d306644c2869ab26245c8f321e31c4f965)
(br 99
(k 6 36 0xd330a3f4f59d52ee584d58c316e61c1e4d293a3f43a8ab3062f4618f116e2b44f87d19e1c55d5045a9793661aa669312ca5ec385431721fc448c29425d4408d11462c4be91f)
(br 95
(k 7 40 0x504878bbbaa59c2cd3b3161664289dae6276bd870b86166ac89dab60d64589b93b2f65bca39593aa19cc308b29c504b68912746484d09518a5e84db067955d0b327673cb79c32f645c489596143f4b90c51e611c318910f324c9886b19245cab0c29eed987995b25c8f8c2b1e1fc438ca9122da588c294230a5a8b99411fab285a94128c635750f73444097d)
(br 176
(k 6 29 0xc59c72da24cd53dcbd84699e1aa5e88998324459c269861c2699e5574518893fa6cc4084dd3b0c25bd851576443dd430cf2145a8c2a3e2e6c787b9a26c4ba97d)
(br 186
(k 7 45 0xc92ae5e9990f2144988933fa20c5a9c51562542f4c311214755c973ba6542da55cd32e43326490a0de799df2ca0e25b5590bc97b2ae7a8a31121fce194109e3dc4fa861573cc7b0ad6243d4ab8e61868f8678d32b2594b714219e588a08fd5ac2cd831431fac59f530e26e47cb38fd6342f25fcc19eaad85e8ad1fabe8750d220487985)
(br 200
(k 6 37 0x356ceada24cc986934260cc49b12ce66ce99b53be7544e9952f66dcbf89526261cc591f0b2284c296b31a76c9d9dd28643c788e1)
(k 9 49 0xab2cd7b67419d5719d1a4989d912e3c4cd9b914e61ce39d33165e4dd93b0c93dc3f8a3112284c69b32ca2e4275433cc282ce9433562244898b31a3cc5c8a121e2aead8a092a594d30f521c55c7ba6e344674268790ea66cd58192262acda83f5430aeb3ab39c317355d9f21e74c67478a761ea5189db1a34a504950f525c504a38a3af250cbd17b56c1e5b915d276c5878a6e0d12ba19c538972e65dc5689551cad93b26ebf8b79772b6c389b9a532a254910f1224508a0aca61862c7b9aa43c5951f1fa498498f70913aa8984123e2acfe88704228cd29b32864c4da9730b23443e8d69ea26e5c8a12cac486297b2ae334d59ad0fd2b244c5c9a63d45e53b1312745058d3121167b9d52e61aa49a0b3be47cd9889ada50c878d164c09b282244c68ad2767b9aa3165c87a9a611717d431262846291315943c428f32dc2826e4358f715d2dc6648b3422ba3c5890c91fac987b8f362c4987d15d244574d10932f4d50d519c3dd371562245187f0d22848f88527c1a27a8569c25a85687a5ad1a21346685b466b3a56c34d670fa6ac4f8632825e4245131ee226558709a2ae8385ad624384b71312b65c8d2b66276b29e53542f4b516532424c6890e276878a11466782cc4dcf72fe2e4898f3122344bd8b7ab279450aba47c7a9b913734aca8b7b362d4bc87f286b58ca8b38f7254810f56c45bc878f738667c458b331a2ded28812f21041295926e3c43487f10e28c5091f3726b4d99313622d4ee8fd15d5b58502f5c31fa56c28d4134c7087930e2049d98b0c21c2c29130fa274274d10d25743689f17259479afa2ca3d4c29133ba2145f4cf1e65880bd1a622cf78932b67a88910e3dd9d3120f4308499221fad897f2e66ecca8f113e2742c4d10b66ac5199936e284c9a8e4ec9b8449c21a43d585102254b596531a62d8f0799aa2f6b28d110a6c4c29371427548f98f2fa4ec4990f33e56d83)))))))))))
(br 194
(br 184
(k 0 0 0x0)
(br 152
(k 3 2 0x2daa09fa5fda5)
(br 181
(k 7 43 0x4d9411326a99e3c44dc789862b2f68a0b120da479f50dd2fcad8d48dd31c564d307b9aa6489dbba282b289db2a1e248870cc73cc27470bca30e5996f0ad2e45bc7f0c71e2be8ca9526e45658110f21c7e88995932c7f8aeb066c4528b526a5e4565750c91ba43d6d162644c78f5)
(br 188
(k 5 25 0x7ea729a9c313a5945c96113e354e298335e62cc98b731e6cc7f8b131a094ba9ad18e3dc5dd59)
(br 84
(k 6 33 0x272504be85b0e2604cd8651321fec59ab05a59c438ca98623c4089316627cc787f9962266987517264c678f317d4d44e4a52ea2c47898d)
(k 9 54 0x4dd7b354e132645c418691223ea788ac9fe7746388f16627d5d15d5d467c9b3ca70c5657f1e674c3749c8e7a82b383c50f1672826e93b56c4ec698f721c3cce795b13b5ec359cd0f762cd5b062823551f0d315d564a09320ad4e5b31392b6dc89d9fa6c44d59135a2764dc9c99318e71cad8cf1fe1fe4c9b332244cba9590c23cd611591fa4089d86ea82658b51392945d45ed5b3d41eab38dd1fa60ce59a1386354648f72e671ccc98b35a634c08ff15d5fcc996138ab680fcd31ea4b83d47b8951fe385415bc2641bcd51fa6ccbf83141a0f147c618fd2545a8cf1023d4ba8baae66e43f5911fe64cd693514ac486e91739a754899d138631ca08f315b5bc9b8b398b64c5b47997f0d6b0831d0f24c7b87885fa82734e296d2de4786292e196428ae9921aa5e8ac93b26c26d1f09117a4389ab026c4d68b51613f43747e93e2944d4993663d4c88812743f4ba96f2c4704b786932634c488599e25fc4ed0f41633cde9c90857743549735a27cbd959272204128f5302294dc9b116a734574fd0fd1925fcc99ad2b24d56d1416ccc8b2a1c11ba2ce709993863d45a99137225c5389b31a5fcb78691026c4528b11fe64d411fa1ee3f4c99773222d4558b13761fc4ba764d4d69b361c2765644599938662c3d84932a6acdd1925bc568851660f46589913633c564f114a4d4ba8f30fd3d44e49715d634505931620c737583056ace25ce699526ed687e8cf27c5a9911fe5089a9412c2c786e8f32da2b6618ff0dd3d4b7aca09b2de7b85956f60c33ce788b3da3f5670fd6ac564c332226e3f49336230631d8902827baeeaea1e1fa658b790e1ee478b3a261fa699b326a5d45049714a2047986e9ea2d45896e15a4ec23cf71fa272644f52e4374ad8ff18e34c7896f2825947999112e2e4598b131e6ccd695926a3d57d))))))
(br 176
(br 75
(k 3 6 0x1573ccb38fd57487861)
(br 186
(k 5 14 0xbd9e61367e8b52ca2148798f396644c095b36629459cc5)
(k 9 58 0x1264d9e6084338e117a3146b4c30f74dc6886a90a2fec98d598e1baf686294128e55ccf0bd9e62f270ace1fa3ccd30d11c2c7831cb69fac88b888d0c5334b38d330e44c68846b125e43f5432ee5ac45d8336231cc79b3272ca82155d2ae31c48977156064e286726e6246087d1a2184c798d28c384468a736664cf68ab27228cb887d22e184b58d118a146c79131e64784882f4e11646497921e5acb393711a4ec6896a1fa448384fd0b247c4793b1821f4688cf22660c873546e82f1a51c4f48732f61f44697f3420fce29b53866542489114e5c434d372d61fc898611413cc0a32fc379a62cc67113214375ed0c121c384890f71573843387f0fa3cc8b8490c244c930c31a6694d10e11fa5e8898f364c3449bb060f7694b599521e2ac79861226638bd9372d6694898f361c62cb2859a8e4ec248c39e643c9b16a50cd998f3224a86993b1c326c878cf2ce44cd896518e61c59c7e93b2cab58bf96f276c682f55d5c41fa709861c23f4891656441dc8f0b29aa3089daf2226bd93711a6cc799432dc04ac325bd9534a4e4b69bac087e87eaba33ccaafa1a511a5fcca8ca98651c59d5723e30651c4888d23e64cc5b5621cf284d0ca1249c9ed146ae87eafa1aa8984a8c5344c08709121363087e97a6ccc894331e2145a93a13728e7743d9ee2fc3f9ab14621c9c9813ca30cbe88f16647c699652864c831ca0aca4dcff1391e644c7f87eb2251c8fab617e1bab391f2f2324678611462647f87eae244ccb16d1c23ccbc879b16234618d311e47cc794319e2f47f95216f3fc468be9fa2f4708d29525289b97f28e2f4638fd0ab2e244cc188d1265dc239472ce6acc098b3221a45185a97a654669ba166688c30d53244e4a50f35e430852952274324c511221c3f4cb23e63c32cff2b64f8d695d12a4086196f2aeac84ec8f8bd2e6504488a318e5f43d98126e32cad8d1574b9)))
(br 163
(br 82
(k 2 2 0x3f4d2975)
(br 81
(k 6 40 0x1c4608fd10a5047b87099e18ab387d0e12dc338788c21c24d8891221fa5684a91e6044eaba2e43749903c92a408508d21fa368538e63cc599913625d43d94326260c5a9731625e4c78d1)
(br 84
(k 5 22 0x374d355d752f262c5b89139260c7b9ea12a988bf11626cbf8b10f63044f8b319e2e4574d1)
(br 104
(k 5 11 0x574d35f42f8ad16e55cd50dd2747b983384c89b116a2c45c8c1)
(br 88
(k 3 4 0x33cf516e3cc254e1)
(br 96
(k 4 10 0x1b49355c6e8c311e2cc5c91f1221ba7e8b5)
(br 75
(k 7 36 0x3cc698ca92a2cc5c86134a664c483cd5d1fa488ac9320e2418788d218c3d8930fd21c3d5b116f44c9d87996e2fc574f716f60c1e2698f564c3f57d14215655cbe8fd2043c4a09d513629c29cf3126694558f763c55c7e8abab22cc308712242ae7aae21ee2d87995d2743d4adae62d4c089f)
(br 85
(k 7 49 0x1ad7b1fa628850fe34c695d307f7d4439d90f764c5fd5b0e217c3a8652e23c4be85fb1245c899753062eac08629262def688b93a1f47a4f30f31362849107b1fa4486a9321ba6787b98350445cc9574408f51776e44ecb907f1ee4f869a3e6449894336263c5a973)
(br 74
(k 7 41 0x17a44cab98913634aac88f10e1c49d8491067b4c197123e22cc09751022442fd7f0a73c455c6e89130c64c9d1573cc3cc4e8daae8f515d2e4172798fa1e63f49d9ed13a60c3cce12b21b4fa8b9136628ab8ababa5986e9422b2a18b509b4c43549f31e5ccc89b3)
(br 92
(k 4 4 0xba97aae83dade2ae3f971)
(br 73
(k 4 7 0x5d47e9ee3cc488354bd55c5b8b5)
(br 78
(k 6 42 0x59aba29cd69c90f326c575950911f4318ad0ca1fcd791f276764be8891425cca18850d2664648fd1e2264184dd16e0dd55c9f31e1665f98109f302c4862b2621c989b13662045a991)
(br 90
(k 6 32 0x17a3c46e8b30de6eca0a0118a1c4d6993382284e28991ee16d34c898b359c9b87ab1623e3999914e26c3a8e10f63265b98317e354d28f3)
(k 9 52 0xbd96646b3a22c898ab9e61fa228b79ea1c2724b71e21d4389710459ba2ba1ea248670c255cf699b07a76cec8f10be468a61413d42c8e62e262cbfb4a1712359908d19434cd32ae564cf87b38a734598610ee6645b8f334a2047ab3a1d432869ae2504d791326c3f4bdc161a53ccb68fd1e23e87ab7233efa83f56726e1ac408b3b3e419310e69aa3cc694f55e455cbc9cf4ec47ccf957226226bf99b56c3547b8c52263cc4c91f28234a66c3d4cd95d59ce7ada3c43e91e0ad061234789a50c62dc3f9f528247c2f971575890b39ea4382982f1a52cc798fd1571aa5c4d69ea11a6e8ae96e6e4cc9895dc564cd8e5acea18234668f1226abb1e336574fa8c59c21a67e8bf1d321c33d3737250c9898f3324eca094e0bd1e66a8f11ed1b4dc9992ee624439ab0fe63ca18630fa2cc4d9130f62dc988811133d43f4f724422eaeb063122f44287889155c6949931e56cdd9d516ec8839848ade3f57316d0f1574c48693066647e8f706690218d772621163f4870f32fc3f54117163c2da7a9bb3e682c398b32f675c6491f262b385ecd32dc5c4b7b225cd7502dc7e9aa33634ce13ba6fc784f30dd21cc1869a825dc3a9750e26ac4091f5747898f0fd664489890f3194e49432e682cc893164c55db1078aae754ae87eaea7143f57f32a1f47b98934a6643989b16e1ec694990da2fcd88e12623cd7d0ceada214c9803ece9aaae8690f61bc418733123f43c5313061fab39b10cf664a093728663c408ba96e4f866878ada72ce089932223470b662ea0c3374788f7226ae869a625043e8bf0c2264598f32866cca10ba9ea674c89790fa5fc5b9b30e63247087893e1ecd598b2ee23cd28b33623cd811412265dc3d49b11e16e2aeba9861a6ad8b6b82694388b30f22824687e8e62fc488e10f63cc89))))))))))))))
(br 91
(k 9 43 0x27650c508d118609a5acbd87f3d45ad6d0f76e42849c91e5e43ddb10f72d45bc69b020d6276ae93614159c810d294130cae91218abe87b94a186574ff0f53cc6546396f38409b354f7282e08799412b44edc313b33c5ec679c328289861851aee7b4408cd262879b309aaba5b4569b3132304e788706975cc69931e61ba4f8bd1392341a64699e1c24d8b7b2a10ebe96b19270c30d3b15d5e433c5e922354dd90f5640953543d9dd574bd9d53863244c989276276518bd0ff27c5649b10a5e4d89431023f4c08b519a294989b33563cc9d09b1ea3f4d99b116a3cc975ccc68d52fa6c4438a30de6f4528b53425e4bb9b919a28470ce10c33f4648d11826ece598136625c9890f102624799ab26a4ed7f13516f565910c32823ccbd8c130225c668b51fa1ba61d3b21e5b49889b5c45047e8bd1aa26d750f52765045e4fd32c374a08d12a41369d97736270c9a8773221344b81b0567044582f15a59cd58d31963cc3d8c50fe604bf9721aa5045bcf518624cc38c13125d4dd8d112e44cb89b32f260c9d8ff4dc564b1)
(br 112
(br 90
(k 6 38 0x16d2ce6a44298b3aa324e389b21e2cc399952fe31eb998d356b68a12766c4bc9cd19571535326272668fa93550c5b4f715b3443f4ab1ba21e335a516b6d4c49ad3062344a941)
(br 199
(k 6 33 0x16d4e4b79393da15a6a8a92d679444aae2aebf86b1fe6bc509733a224cca9ad35662cc19a526e50c678b115643cc99cd4d44a941)
(br 82
(k 6 26 0x28c58a6a2cc3f4450a364c4e89c95607e32cc510a15a799870b1334e282939a374359892862547f8cf3a22346a941)
(br 88
(k 6 20 0x16d79d5726e50d35030d572f43cab20253f4428d3302634a10c697a1b4e688b0fe26c953fa744dd8f33725047b98911a334149ad)
(br 193
(k 7 32 0x3fcb789a93b34a5b5591361aadc8a08d2624e3863ab66555b0f769464a0b3266bcea98d0ca214dd9d30c6764e69b961c59c9dad66c44e5811356a4c8856d395e49b89aafa2ba82c87b162b6d98da9bb2b25e4b69b13820a46a98d21e6b4d49915ec5bdab23e0f6a186b)
(br 161
(k 5 22 0xf72b224c518c59166acc99af0d526c66941312234b591f12a284359cd1ba3fcd68ab)
(br 188
(k 7 26 0xc94ecb795b37a55cb687eafa62c1aa628c361c4ecab8fd2346c4dc90226a6991f1a511a6787b9ad6ac3ea469b974431cff13521cb584ecd56342ba2ccbe9ab4ecac8ff19e5089c95215d4ec67b0226aca8288c50ea28cd991f2e66d4688d32dac4991)
(br 80
(k 8 38 0x3aab222e6287e92a234299873926ecd980719a1fa6e87998e139186ab93b59c55c6e9872763cc3d04aab2b58be93b2b232456af62b21864a88f11621c6e987366234b39d56642ceb78f3166324e286330e6ac878ee1fa4eca708d26c3f422d6f2ac3cd930c53fc18a9a99e19e3cc8523e2b22ba6288532c2b29a9a63c21ba9c8fd0771ac3a97d2b27445f53b09b43c8f9b911aad8679350da342214ad60411e568d31952558d0c56243dc634fd50419355d596442b2ae8bf116214891912a43f465)
(br 143
(k 0 0 0x0)
(br 84
(k 5 18 0xab92ab395d4d4be87914e344668ff12633c6e8ab0dd282c59d9382624658f3)
(k 9 48 0x2ba564913ae34a5dcab1fe2ba7987f8fd0ac278630ea2fed087f0f31dc30c8318e2feb38878f30923dc8704a98a3989d9d719c5645cd3b2deb58798ab19ac38a08b6282564d30650bd6ac8f0cd1c32fded17f2b2598b58d3372ab8c90d28c5b56309a124c1a49a848a821fc439ad3b24e46ada53cac68ae99e7043f481362095504b69a56244d43f541316764e698d272244d2865382ca84a87b0cd2ce55cc30f21fa408f30fd244d887eb1233ca30d52ae1ac34d4112221cbd9b330e23cd59d93626249d8f3372734e088164c5643c8d510a504699930ee324c48711022447994e18a2545e887a8218aad830b2a17a49875382204328710c73241bd8726c374334a7136634559960da1924786590e5fce186e9464ec7b89b173276c58f318b22c3cd8731a7443f4b30ce9aa31541135244684ac8cd3aa61c7b9ed3564a9b113b26e16d892b4324668bd34a194b6b0216659cac8913ae7d4ca8a738e4dc3a9b308675474d870fe24c4e50f3626243b86932655c3749a93632c314c91462b2ad87bb9a1aad586e99a21c7e98106b12a428498871590f23587f10a18cab0952f46c4810ab992ec8b68ca4e81e44e8651a15b4dc9992de6cc798c71a66acc995b33a6c53519e3757d0fd13a2b46696d2823cc658cf382764d883cafa4487e8bd2fe26ad09d33d66a44585307a43c4a8cb1a2382c684a9266ec9d9930d2725018b3bae3aedb8ab39a302c38290d66b4d298b3627b4c48dd3565046697d19e28d91019d7b1165bcca8cf1fa0b47b8a30c51cc4dc251677d4c9833cc56ac77c750a716c2685590a2ce3b849b0e19a59d5b0cf1566988314118a4ecab8670f67d46e9872da1d4389361aa1446291723c13734cd503a5b4334cf14e5986289579443c538d30e21b48b8cf2da1dcd598d05a55c9116f1a655cf30f327456cb79fe1563147f90e17a6257d0bd2255d0852043f4628dd2b43f4c90ca6448d)))))))))))
(br 199
(k 9 59 0x2de7a8b3ace3c46ab3a724409b32d66343e8b50d3112588b299a2ca4a85885b2a45b48b0d576c3c4d10cd65477daf0cd5ec5bc6a95a272528b2b0210e5bc8f06b5dc59cc10f11e64f845b722845b57906361c3cc690f511e538a1b76ab8645653f43d89c8ad2ca26a598ca9a2294d885312a2eeb88b119a29c548812f22e4479811427b8354f743c34d130f11ea3f46a93132c55819a2b4369c518a678bd4e45886890e0d34d4970b1724334a90f116c3491716f3245bd710cb2f2458798cf7943c412b821a2478649fa1e64a8a50d31e6b587b0b12ca6a90f302ad8798f51563dc930699e624cad97e0519964c47e8c519a604899c7376b686b17e43c498ab1122949c8bd1524e8ff0bd1fe55ca18fd1ee3c46a9ba2dea083e8d34dc162788d54ec07a56cf11371e27a87aaca19e24cb39bb0d256d952623fc5589d31a5057d0a32f63444f8d50f7595a50408f10752f46acf53b62944f87a916286cc87aaf222487878afa1623d88f0cf3dc899950d328c6bccd55cda9933762fc499371fe504559a5272ba869b1613926ab78f32ca75c9d9373165f5731752e22726046a9755b44ed31139594d28951fe62cb59732822ad7f0931b53cc688dd6b450d83)
(br 92
(k 7 46 0xae867a8203f1354e4cf0ea4086a92a7a99108725c1146105e32c8b87311327233cb316f6b43f5891c1284755411672649b98b2ba6983cc7e9a64e4ad0cd1aa3cca70dc88d3d4a90f52c4574bf1354c432d8315724c26aaba762ba4f87e8ab2823d4f70c897a26a50d650f53ccad91227655c7b09d86955d1e5351ee5047d1391eabe825c679eac085993518a5b4c10fd43c5187b9a23fc6389d)
(br 101
(k 9 42 0x9aab63c9c10fe27cc49a51923f48f84b2ee1fa588bf11217eca82d95626a5059135a6041aa2c444a6a2fd5919a2ee67c87a762b643c8f92e19a1aaac93b19b2deb28b118e47c9b1351571e4334b13022fc8b97f1822b2b7ad61fa1e258afa0dd324678b11121a4a30a31e234c5890e26a56cc08d2ab24ec4f9b12ca2aed59912ee2ac5f86a98e5f4178a123e2c46090f2646644d5572762b4b515d1ea15a504dd157166698b5262335710cf1a6565790d50972d46cd3b2fe28c4d4ae975162b988fb5670cd28a9282c68698d51621e29a8cd93b26cdc86e9522aeba8b9aee146338b50f670c3085b2825385f9991ba25ca094a2823f4811351ea688a09fe1025747e8c9322184c08d9b122b419e5bd571a6b89770b129c4e4ac93b5cc3c5790a725c5bc3f0dd2943c5310b11574ecd50b996d55d6b1356ac5dd410d52b2bab262b2374898c310631c489ab1460fcd99392fa09c1e87992e3fc688a719a2fa4d88914219a988b50d12fcbc9890d121c5f4a5157264308811621fcc08349524e85bc87a824ed83)
(br 77
(br 75
(k 5 27 0x1352fa5746497909e2a4a08b134c7e8c10c644c9b8bf1ee64c7f8a121e1ecc197f1162d49d85b)
(br 84
(k 4 8 0x9a89f1621ec4e91f0cd62ca08fd)
(br 88
(k 5 15 0x20469aae9a93921e3fc8f8290f74c49d8c117e3cca1941)
(br 193
(k 4 8 0xf7574d52621acad93b23e5d4574ff)
(br 95
(k 5 23 0x4dd351322d49896d04e4e4be8a3126324d988f1661ac594ff1a62b6a097523e2844090f)
(br 64
(k 5 25 0x279352ca75c5193734ca086693e22c3a8990f31b4ae8630bd1a43d89d1ee4ec3e8ff18e43cc48fd)
(br 52
(k 7 33 0x1e23dcbf83893226a1c43c87a1e22c86388a1ba1f9750dd2b43cc8f262214c38730dd3fc4a8b31355e45091f1fa16623e4a9a61aab6867b023ae26e4ed5d62c565430c715d33c9c82509a0f49b9791faca8e08f36442cc2acf33221ac9d09d5f4704610fd5044d4a3)
(br 61
(k 5 13 0x1431ba7b84f8b33cc7a9392fa2245090f1261ac518ff)
(k 9 43 0x9a867afa28c1aa31c429bf1a65940e8236755d19156c5743d07e4c84295d2443d4c50833341a65e8a322431c7116a2fe60844d351ea70ce49a12e25f4ca98d14629c5a9e62ca33ebe98731ad98ce8a31e73dc4d55d32a182628cd3ca3cd6d0799355745190f1821a66e8fd113504ad13b6b41163045ecb6932244148430566544286e9061562f87123e11a3786a95a678d29e61ba3f90f045276b283346b6445ec87ab61eabe87992a0f230866d3511a122b29a61a651869912ac86a93b1ee304c88dd23e1ac7316d26a595810f34dcbf9890da45cc69b135a134d51ba19c3ccad0d8922218ab9461ba3cca719a262c88ab32a1843a9811fa1cc4a98713243c3891f2763184ecd51a6654d998936208c645c335a1469b8673022541f87112243c3f8cd1821d46388916a1cc7e8f72825981f91718e4784e4f526a34c334b30fe1e4c08c10dd1824c9870e647c3594116a3f44790f18e508594cf1467f83cc7a9652da28c879a51ba3fd5935a47ca099233e3dc9a8669391e2ac8a31fe5acc99410c6315431c127226e1ee9daba30eb28468ea2cac887b92a2ba1329cb2a32a3dcc882b0c218c8b922322518bd93b3963f4e39dd386bf831a67ab2b68b513b43c4ddd70f16044ed7d1436ccd88ff191624a0b161593544289b9a14ec55c650a209c3788d30245c3a9950c62548f8f318a2b4478730be324be98b16a2ccd68fd1ea4989a93b2ae5b48f8250ea22ec39430c24e43f8a32e23f4ca89a8d51fa6987ab1615734d650f15f44e4789420fd55db30f10e6324ad98e6043c4b521e3fd790c7166654c09390c21bc31c711122845a9311221fc5386d1fe6247e8a32fa10c8791f0d62f49d0a719b0aca6eab8f533c7e9950d50cf2443895a0f54dcc3ab616f50d6d0c215733d7f06119e6687a94364c3551f16f286c585956f504505390f12d43f581157286d987891243c7f97d14228d75)))))))))
(br 84
(k 7 30 0x1ea6256d2725744d55b1e60a73d46891e1ba4e8e692a0ee628ae95626a508ab94313abc89a9392eabe89aa761793d53113562c52868afe22c3f89f0d30bd4d4cf09c96d10a64cb593711e43c4591f142624e09ed226334bcaae375910c51e63d4913061a25887997e1fea08fd)
(br 75
(k 8 42 0x1e63f4628930ce7a86d2ba0fc125ab1351a449836b163cc2784a9fa4dcd30f52ac3d5132763dc324618f7344c183cd1717a3dc1f8c61e61bcb1024c259ea314398991e66990e1ec23e4a86936629cd69831564ec3e95b3221644c9812721ea3589aa26344308f715ac487b95d15a30cac8692b63c41664391a4ec4c8ab112ca8618eb9aabf90f0d51e64f8798aba2e4785e8fd21e504a501e8f23dc324f32743442f4468993d47e89d20410e698f32b62744487ab1a7045391315a3144e4f126e574cd03145695b4d4d31fa43d7d0898bd18aab8933a66249d8f710660cd294121e3f4a18891025f46891f64c4d47e9421a22d855cf51ee19a798a723e18cc988122c3dc799821a25a829c8b9aa5f8ff)
(br 86
(k 8 43 0x2b22ba33c5a8bd0d35d4be89f182314c186d4e433d3b159276b597126212a5754108d0da3346087f22c5f8429fe1a47982d4f312a2f4604c31664e49ba6a10a3d8a51a10d2324f2834a6e2b24a8dc98656c128f137a3748f98735a6acc590f26217b5753b32a19e08d264ca8bf4ecb6b121894d5b313b1e63a89d95724cd89831350f3565750f345c3247a8bd9e21ecc198b126254268bd23e374b693e1e256c56cc713e22cc998332a4ec6cc955043c4a08f72742f2b796d2ea75478983356624d887b2b66ccf68253b224c4f90f1ba1d5029bd32a194348bf3166b44e931282c88ad96a334d512a194488673865c4bc8812721fcde8de91a2247e8b510a6ac6689a8f64ecc8893312386518a711664d570d23dc4f8a51422e22f4dd2825ac7f98335a30431a8601ea866187a99e56c4a8ff21c4d4d1)
(br 95
(k 8 41 0xdd4ecdb8ab18e1e6a09b1372694c193932a1ac5e8d11353fc2ae798dd5bc43c0c94e09d9e65ccda96d1564c4c162429c6e859aae56cac8ff2642de47c539b72fe56c35aaee185ecff2264c48b0d10fd5748909d9e64786e49d9e64887e89da6a33811e1ad5d3547fa6e1a23745e89d2825287996a2de3fca093730c508688791324dc7eafa2822de7e88d5c41e62f55d1fa315793661e6315750c91fc3f58114123e43c3593111e4dc619a61fa35a6190e1fa58881)
(br 105
(br 135
(k 0 0 0x0)
(br 88
(k 2 1 0x5f4bd)
(br 104
(k 5 20 0x2725185e91e4dc5658b12631c3246d06d29c59864b26314bc8b52ba18c3488522e62430c91)
(br 197
(k 6 17 0x3ee504565431465ac754598a34dd018acb361fac88ac97b59c35eac9262cecf8aeb56356be9b1095286c081bd6f2d459589)
(br 181
(k 6 21 0x66d676fc5d5410f556c3d4c30be1fa50889095374575a509aaae4989b99b6045bd770bbaae5b595067aae6056507a9371e6ab9710ca45cdd96538e204c0b1230e4dcb6af626abe8ae99a5e45a943)
(k 9 42 0xbb8618dd1e6354648c52f65b5653ae336678bbbee724898a738270c2f4224479ea3cd590670cf4c47e8c618a1ba7882491221c6f0fd10e4c42547e88f1ac2784787e284d88733564c8bbb4a0d536a5986a92a31c378f33425d498b321fa3d47105b5595bcab0599391423cc7eaaeae8264f51aa3f46eb2a0d21fa2f4f51430f316c258ab234a30e1ace254a18abaea2cac8b0e17555cacaf21aa0d2a188d13229c4786d139194169950f521c264750e26cc5588914230c7e9221e22ae7a8f30fd2545d4bd0aca86558890f528c850ba8b299a9c8f30bd2269a8798cf13c55dc10e6aae3182695716633d6d0c91cc8b81e8de0c228c3f90e166488992ba31c388225653821bc559fa29c3490216f564bba6e2ba3c489a820c52f4342ac9ea5946e9ed34a2ac4dc4f3764c4ae8a1af21e2448a323e1fab687a9e626ed99415c418a5654303677c7257730e6ec4c9a919b28cd69710a1286d595d079ab25c46fd5d64c21dd707f33c388ab09e37459d411594dc096df86299ed98bab62694bdb3e1e25d47e8f52da2cc679412ee2cac88ab35a5c4d28c8a6e286bc8816245d4439af18d04aa86618c93262ace69890f5264429a530e5e5650f570421dd722e44c9b8359220125d4a104b67c5384f13733c6a87518e3cc9a96a11a336ae8fd1e60c54d4f534a2ac988b52f25657d2ce6e8f52ca2ce7e86785e2eecd8690ca2eac89bd1e75b40384c9467141085e90a3121487a96a19e1f84ab2a3cc744ab8da0f2c084f0c71cc5d53707f17c26e67c952341ea5e90e0f2e0831c951fa5b48905a92a3f4a10f520431c4099213718e628fd17a0ac8f86b23c3d44a8bd33426aab8b55f42045e9b316a624b297b5c4704b7ab226a4dd7956c4d4648711e6244a198d0c25947e8c99ea29c93))))))
(br 64
(k 6 30 0x2ce5e8711126b49d90f1fe2d47987b0fe9a8630a71ee468cd14244c638b12f27886d0d23f4b29312ea1e4a0895)
(br 80
(k 6 29 0xb28ff11231cc30c5574439430c216cc990f0c728cc187f0c618a4d45a9a13026441098910e1564f8991821b43146922667851a8226a7b89a962366328ae90a1fe4a821d5d324799792625d45989d)
(br 192
(k 6 30 0x3887f32a5ace18791924ec7f8950fa5fcd695931633c4297507218cae9372264d41c43d4c92ccbc88f2623cc4e8b1)
(br 186
(k 6 29 0x5046695d03ceb68bd55c61a6a2545e8633ba5bc3c87bab29aaba26ead8429922de528753262c487833da5286625410f12d4669aa26a5748707a98a518558b31fc56d3932a1ee7e862ae20b155cdd8f35f47f889)
(br 71
(k 7 28 0x3a689a6a1eeae8b7a6e19acf89bb663442646b15724c4dcb6b2a1eec482355d5045a9aa0c62484e8b33f45643dd6521e24c319931e6c887b88d23e62c989171663c4799410ee1ac7e92a1a258831c7997b1826295956c4dcae9562863dc8505ea6ab885ea721ea5183490e1fcbe8ff)
(br 73
(k 7 27 0x7d374cf17a2d4468879561864a8898cf21e5ddab0c35f41ee9aa6e1e6438389323f43cd830dd08d286788f31843cc1cc9baae19e8786b1faad8850f318c2b29a8fd21e50cb30dd26a2d4618599310b27e94365443c7b8fd3262cc7997d27426aab9651e6c885b4c999b34a56c368ab3547eaf212a33c598fe0fe3758b07f3fc7a8b1)
(br 100
(k 7 42 0x4d55d1ee72c2f875392274218ccab2654c8883372304d98cd3423443d4a73625c45bc9d9ba2f4374a31132d41667990a1fc09f1a29aaae678ab95d5e45bc8787f19e6458b0a7146375930cf1e23cc870fd2def28ab95d2e61cc7b8a50be6c4609b907a2765e8a719a5ac4e9a516a3f46eafe2de5589a8f52b25b4d2ab6286c1868b5a0d15746a8cd1ba44d370a32c419eae8a3504594ff)
(br 90
(k 7 23 0x344dd0d53c4bc89c956654488f30d49aad68528c32243c4ad8f35f42b69a8ff1623d4a187f2745f47e87f2641a26793b5c414e224278c113219c2f95b1ee6791a2b6a09370d162c1eeb396d1e61e29dad6788fd2f262cc39cf0e62444e8ff07a6b4b78453665ac6a8ab11a18a79b2616d5c47916f2e2c1895)
(br 78
(k 7 37 0x899e51954d47a88b8f21664f87aa3e43c5389a8be3dc2d8633061f460cf30ee1ba638fd062ada3d54103c56d2deab89ab2a2acc384350c26a61b561ba3283785f1e6504ad9950c62f45587326431c890c34c4342564f30f33d4a092a0ceaae6a94a6c41e47eafa12a1e262b121e6c98468a512a4d4a31392ba4eccd0d695d2cc8f8a70d64c48b8a536214e6290a0c53747e89921c3f8b1)
(br 81
(k 7 33 0x6b46091a1820ca688fa788f71063fc639770e61824486d132644a08618c5594334850234dd1322aca099e3c8468c50612649a8fe18e224753060d130c3c8ff61c3b8c59412541ea6ea8615933c4c8851fe6c4910f54c45f411a67a6a1443c9661ea588878c11653d4fd0d211a79979)
(br 76
(k 8 32 0x30cdd0dd2543f8f30fa29c30c6a8e208d1fa618f3634d2878ae226ad887ea821fa564bd93556c4eca08dd1e626ad99312b66c430d3934a29c3f9711e42cebd837539564609cd362644d9891396c585ed39166bb8184dd0dd3d4d99393562143f85b0f61f4c59711123dc798a71cc7f993046ada3f4ab0ff0dd29c3d3f4bd93532272cd89a13660f49c9a53561fcc59313a62de798851123fcb8977326c383f457541375950618ab5742266a9669b830cdd1fa1e4870c12b20ea3d4dd0c34dd7d0fd1ba5284e5591ee3cd430fd1663cd8303c9e6318b1)
(br 83
(k 5 21 0x19c2d99e468632da21c234431fa4ec428f70f7226458893122c4489833261353549d9e6226a087f)
(k 9 59 0x34ab78d891a1baae86e90e19ac8848b2a1861e86d0ce1664283f56d362c68aeaf211a44c5654327212c3d8ff1941866e9120cf374711ab5dcb988987b5595bdff09f31c166679e61661142cd3b1ba3085bcb318e34ad596b3663fc7e83d09f30c89b9617926a634ffaba39650d6f70c224b78f31cc244d28f29e2644438752761cc6686532a70c3f9c91fe374a50f51353446e9133ae5acc493138643cca9ab1aa1ee9d91f0b35dc7e9b162c4d427c3555911af29ff2762767f8088dd66472caeb121e26649d8ff2944d57932218c4ecf308570c4d5b12ee5acd28fd392bf99305fcf69eb2ee74d6f276ac8b799e3f43184893b574ab0f313931d830cf0fd5bc6887ba6a3d479afa26a4ec7998334a3fcff87f1b150d870b9af62144ed1314a5f4319350229ea595593060ac7988756c33c248850c71c47e8f35c46e9352de6ecd68073ea62cac96d1ea47c1a4851ee1b41197d0fe1ec55c711fa26a5291a6e42944b0f35dc0d555cb591a318468ce1e24d42687b2f23fc870a535ac68bfb4a1ea2766a8dd0f433c388a50fc134730ea2b23589ab627243284ecd524445d8707f166a186a8dd56c2948309109a63846ae260c5c46eb221aa3749f08b14a4481e64598ac98a18cf2ac19e9a95d184988f21862865597f2766247a8f30752cc3544d0dd276ad8aebaa20c314bd32a3343d43c9a11ba134ac91a43c26a638ce0f3734650d53f4375710b31ea9885995b18c1fa6e9120f34d4598f16447948710a1fc9507898a14c688951fa2ae4ecb303555d4d4ad922156c983dcb318c3f5890d516662c4a9d71594eca50c55e4d5861aee1ba4385990a26a44855cd5644398ff3069b85985e88f9224dce286392a4ecb99393c47a9431fea084d49c8f10dd3f4c30b61f455867a6e22650d9308d5b43f53b0d12863d9410c619ec58558fe214bc93131260c7b8f30952445f0559aa3ccb1))))))))))))))))))))))))))))
(br 80
(br 180
(br 121
(k 4 9 0x5f4d32ee234569d531e624c289f)
(br 127
(k 0 0 0x0)
(br 135
(k 6 33 0xaeacaa095f3026e48f99515d55c499a13362b4c797b2d67dc5388d2ee5e45c93117e31ccb96f2ce274608b313e5d4a988b)
(br 101
(k 4 9 0x276ae8b513b614b297514e2fc4f88b)
(br 112
(k 3 5 0x15d54d852f66341e943)
(br 90
(k 3 3 0x21c5d12a5e8f1)
(br 120
(k 6 40 0x146cd95314e13c4b95f3c617c3298716b5dc2b9f542a654df889106634389892fe45c488ad8c32b42f53b3821bccc81c53b234398752de1b43e89d0f62144a89f)
(br 78
(k 5 13 0x1088ea51c21d572a67e83d1563044095f18e334c8959)
(br 62
(k 5 20 0x2765d425c9f2fa1e4ac9131221fac595336656cc795f0fd58c5c9c131231c8f8cf)
(br 95
(k 4 12 0xa09890e227c3d95f2fe2dc1e9831822aeba963)
(k 9 59 0x28c4d96f51ca98a0aca6fc399b629c5f5c722616f5958b06512a6646116f60c36d871f11620ca2c5312241b658b1a316254a9aee19f5d4b298b33219adf9130755dc449bb366618e687112a408286669b6ca85d4bd2fa47c670db2142f56b1655cc23e7aab618f50563085d975d4a39a12265f4bc9670ae56cb1abe163336ba9e52fa6085d44c56f3f4af99520c47c478b2ade3d828cfd1022542c8c50cd63c0d651c989ea28cbd0cd30cad8891825cc309562b651dc116510e4c4b38833425e43357d0e664ddd0fd1ad5f5810fd1631922fa3d4db1fcb31431473d5910cd2fa3f4b90e08fd0fd1fcdc9ea2ac398c118a204cc9dd10a5b8b18ba8e09eaa3afe2ca282cf8c5b2aae87eb0a12e17a4a92616536e7a94337e5ccc19933162ac5c91f2ba6153b0f715728ca18c12ea37828c2ea6d95d30a6985f1725cc5986f102634309653225fc64cb1a767e8f762430cc89e91852c4335c12fe6dc3dcab1661d44991723e1bca99952c61945c98110a1c4c488a0ab94306e4b8c52f43984bb326542b85b09e21c3f4a716330cdd8beb7e2de3d55f3162cac087935a16357c1d0fd1c43f5890a611e6091f0fd2dc6555d0b76f4335c10c12ac5c88530a1e8ba84499d64cb792216f23cc286f2b6312af98e18a154b297d3824ec389915641860cd2f57551d7b0be84bb0a2ac6197a9b84d0308912f4ad0cd18f126314ad8872f43347f16f15c704ab11f074538853321c42899531213c398b30b2458bd8c3a3e1a6af8629561cc4987b0ae6544595b37e2e4315991924dc71591312144e0847d9361455c6692a17ac085e8ea2ea37885162ea8a98c318a1c4be965282704c68910bd2b49d8b107a2145b98933c22ca09470e2324ad9791262b4d09c13aa59cc6828a6e54c8d1c30fd51c5e49d9ee50c2f98b2a647c1155f14e5043f4c316531c488b717233cad9852b22149f)))))))))))
(br 75
(br 127
(k 0 0 0x0)
(br 90
(k 3 3 0x15f17e5bd35)
(br 92
(k 6 26 0x3d0c23cc58cf519a1ea50d650ed2644a93b3cdc35046191717e5f42b89916658c669134e41e69cb0a19a2d8308f60c2378c10cd27c2de9a8fa31c5890f10a2745b8a5)
(br 99
(k 7 43 0xcf98a4e45bd5334232c4d84f3121924c89135a9a8b70fd50c325d31532aecb8a711226ab98cfb2619254d951461934e50f0c90faa08a08c560c16e26a5e98532a7eb1a17a3146f0a9a6a4e87e95306e4a8649020e23249f36c458cf8b62b4229591664dc8f9632263342f4f1)
(br 79
(k 7 47 0x6db561bc334890aa20c3987d0ca1663c866b0e72c2f97d38e4ec3f565326634588990f61dc81c6b14763ce08bc8f54e44a8670cb74c8faae1fac28931e660c3f5413161527b8498ab8ab8ca2a6399b63dc9d98f2ca2249c98206b26a7697e19a458669e232e705430f12b44c4bd0f55649b8b7)
(br 62
(k 7 38 0xa532c2f55314633ecb85f2269a8f31ea56c9d941054aea574b2b122de276c0b0e2ba4ed8b3060bea38790bd29444ca709aaae5757d1532ae51d430fd1ec2a6ab98928e1e42fabe40ab18c48c48a717c6095764c3b4a09651466243c86f25417a135355641e44d4bd0bd5649909528230eb2b1e1ea58c398952dcdb0ed2741ecb29412145e4f126e4e48f8ad)
(br 69
(k 6 23 0x8f9fa17c668a910244cb1878a72564b199a264218612fe20c9d889a6a618328c51e269c548612ca10ccb1662b2c294110a1e67b8a70cb2fc3349d175294878b1)
(br 86
(k 6 27 0xa9aae7686f0b658c2a8830d613caf87a9921924293727623c5f9831ee51c54d5921e1ec5289d0e62dc588cd)
(br 91
(k 6 28 0x2be11e3f48743c698acabe18a3d96705b0c62f8710ae2c42f48793a21ec18bc8f20c334d8714631ab19b6146a18504bd2a4ca8af9921ea26c850d32fc504cb12647c9b8f3)
(br 66
(k 7 34 0xf54d4598bf0ee614db1da166a98b29065f87130e4ec7b85308a1541e85f11210ccf9431ea1b49b14716c56ca0a1e47c282648bf2942c4990bf32cac8768f658c5943b8f557c538650b126a5743885b10e0dc3f4bf13529c21c9926247ca18f126e51cac87892a628fa86d9da488768cd27414e2c4a188f2ca0dc43d8b36c6f07e97e308c1)
(br 78
(k 5 25 0xbcb12ae88114e2ccc99130ee63cca94112a134254c118a26a648cd28e65cdb0f55649b8aba8617c78893)
(br 88
(k 7 36 0xc9314fd0f71d423cbd06a2dec59c91351eaad85e8de2041ee8796728c8985e5354ec1c4b309cacac783365eaf243c2b98f67c334204791ec3d58304d1ee34c3f91307a1c4990bca6a4e4598a3326be87e8ad98f4e4598c9276c287ab122ca3dc310f51942cc950c92fce087e8b7aa6a08a995751c17a7aab26d8f326e282b188707f2fa28cf1)
(br 172
(k 6 30 0x5d56550c9a9833165ccad8898b64dc1b6ababe28eeb98513758c1326998a146146619e21e6315951376f43cc5d0f13041867892226a378710db57430d3b09a1e2a983d93b43c4983dd352945f8cb)
(br 55
(k 8 38 0xbd0ca57c4c8fd4e443d3b0fe2ae538abb2e6b458d4108f2a47987302a9522f830d792c6a985195766c30c18c5f21c4ec4385f1ac3cd130bd14656c3d4652c61fc658870f512439b221793f4608a20c30ac3987aac61c43a861aa64d8899662c618a389970a20bc2a88f0b61845998d3026b43493b15c366ba9631575f458c5b04921c798511661ac6096563c1465e89a9824c828d4133a5f49db160f315c4d47b2821e63b84931e3d445054a821dc5d57931e63479b069a93b0c32a49c82f0d62c6c791319631e2d99135a604c196510e1a4c68f316617ccb88933a5044c845654db1311667880fcbd19c07e17a5484936c2290232228ce0a860bd54ca09433dc55d1f26e51c498a5)
(br 161
(k 6 27 0xa0aca6d89957cc328e18157ccaaa618c418628ae26a7889cb3628c5e4b2b1e1fa53853b665cc21c5b2762dec587e8e633e3c51f0f524c57dc111f2cc66da70f660c79989)
(br 178
(k 7 28 0x8b88f16f204af96f2727e9412ba65cbf87935a0d29d8f30d31fa644cd14129c2f58315d64c26a7eaf235ac297310f28c56ca0b1e276c58bc9913a263c598c954c0bea98733dc3f5890732be60cb798b1861c45f8c5352609b618b2f47b86709e204599ad0bd1ee2be669b654c9514147c62563)
(br 61
(k 7 33 0xa39531ea0b65d4ed15d5e436c7110f71cca9c110644caf89a90263c648a755ca09630f094710232ca962419a768fd13c55c7a96f2ba6346598915d19aca97514e1c5390ed15d18a43c549fa488be8f51cd3b4b18c21527984d8ee14e7b87b8c51da4c87e9351ee518f127647c49937)
(br 76
(k 5 13 0x54cc51922baa094717d3d49b8572c63b4658e49e23cc314c1)
(br 59
(k 6 24 0xbd096618f534cc48951da2ae6282b0f73aea088917f28c6550f14108a17d53306312366a9b1e3125058d36c54c5b18921e5981fcbd4dc5f5631133c48f89310f1e41c4a9)
(br 196
(k 7 28 0x895751da43d3557436c950fd1445fd870c56b4c28768d6262af97d0a32be34cb9a8e0ed2c63d4c09b64789cb1e28ec1876a820cb3b4b30696742f8348a39da5f854d3519611e3694a26a3b4a0b1a2fa574a3a7614a798a99ee204c8937)
(k 9 44 0x2a63c4d30a91b62e867c8989b3ae6d91e2a63383a86d1063886d96f0e2768768ab99f0fe224db1eeca82194e1da0be618e61da518898b6226319c716f62c4dcb30c13cc2727aa8211319aabae61e654c788ed32c2b69cb6660c51d3b3b66e47689a936784358633a273d530e626aca9c935a664574c93a656c788a70ce71ccf98b33a32cc19412624eccba1e24c3d43d4ed47c3d49a855cd4ade47d530f5504504c515365c5059d14760cc593b26ec9851cabaea574f19c10649869a8699962de228518b624c7989a94e4ec599832a61fa4e51f15b43c810cd0f50cd28c8f1e21faa98cf8b60fe398c594e3cc5993b2e613530c7699f28275c9da1e1da8f8ae88a26acb8668c51e41742f4db18430cc115d26ac192a13513543c64aa657472531276654a08b79ea3cccb9372fac286d8cb0fe1e37fd6f39e4dc798791672ded38cd0a265cca8bc9ea15747ca70ed1c45d57d306c68ba8ba9eab18ba9d7076a6a4c55338232e628930d361c4e55b1351dace898b0a62c6153b0ed5f45d56319213b4c4f50c8aaea3887ace60d5f0658619b6ab9410db45c43ca30712cc43c6716f5f4c188794e6149d963039854c7f3f4db30455c6854118c3d4a9887b0a07e53a721968f858cc31eaaf85193b16c08e6db260e6358a39ee27228c9d9630ed654a086db6619c69d9f05e75c9891f61c192618f71ea30aaf81b2c660c175b331a16c3f54114719acb8530ce13c51d1f1824ec950669867889a9e64dd7f0bd0cb30c34c6191e58c3f541146204338c11ee24cbf0f70ed58cbe9351352faad8a9982282ce88bafe2fa599471311da5e4be94755c5d55f1e6c788789b1da4e46498530618c7a8f70c351c438f30a99eea089326e3c4a5)))))))))))))))))))))
(br 76
(br 163
(k 5 23 0x12a31440937306604a0aba3cc72ced1124c45886d3222b43e87a8f12f4528b313e54c608b5)
(br 161
(k 6 24 0x5eb527e85e9ea28cbd8269862d4628f30f36543c8ab19920428dab0a52cd650f32b42cd02b82724768ff2d661c788b9)
(br 90
(k 6 31 0x7e9171fa9c93115a314b197d2261b49b8b29ee7a8c71e610a9d8a50f627c5989b1624d4878f117a3b47f8bf1822e4c18cb)
(br 118
(k 3 5 0x8b4d4498fd3121e4a3)
(br 101
(k 4 14 0x1a65e8b11663245c8bf16e65c3e8db18a3fc98965)
(br 127
(k 0 0 0x0)
(br 92
(k 4 6 0xb292a9a95339243cae8fd)
(br 95
(k 5 12 0x1a85697a744599910c158cdb34c2f8a32765fc468ab)
(br 86
(k 4 5 0x7887e9eac29a61629a8c5)
(br 81
(k 7 34 0x3d4dd2b29a9e21573d57d1fa13c3889a99226a3b88fb0e6543f5410c91d4254571394dc3c69a85d22ebf87b0d318c374b70f517355cae90e1ba428ac8d32c43c5310aa09e2627b82d9fa204429b61e2504648789162c46501097b2f4638fa08111631cdd12ac4834cbd1e2374649372f6c786d8c92f61ac3295b26a1fc468b11cc324324fd1ea558678f71fa374c11e60329fa6d8dd17a4dcab9593140ea4a86d13531479)
(k 9 40 0xc32f5351263744d475062c6ea727e8cf59419e6eaf60c359424cf126e4c4be9ea07e9ba2f4c71e24185946181b4c334c2e8450ca5e87515620c3498f2621cc6eb2217a1b6608de1ba2b844d65182c48678f12ca6143f4a71ea07f6159731215c2690e0d329c419732627043784d11e24cb12761ec2ae65d3521e744c7861aca5fc30d1f13557c5293b31215c278730f61bc7e8ab0f52c43c4c116531c3c5310dd1c48b06e9a61fc9b8f71351313d4618fd22c398ab0f52c4418698ae21e1e86f0f6468539371e254c2288314a47c9d97f3861bc458571562c4630fd0e61b6608b105f5353c48b18e59834d7d1821eab28adaa63f4184db0ae1bc278c73920c736c478930b67548f97b31e11432a0d3ae3dd850f60c11e25e9662b2e7878b121b63186e95617d3c47a9623361b4638211641ee56d350e25fc9b95f57444d3113b60c2c4750e609a60cc926c33c2a8610ca1cc7a87e8c136c9f15d2761ea64b2a17a3d4439370ae654b98ab12a30c539592265fc679830f6114468c92766286d88d0da7989523c5ccab14e5dc4388b09a4dcb58671061eca986b0ae1d44693b126114c19132fe2cc5886f23e27c1a8cf0fd2ca7a86530a3cd410528269faa09810aa4d45993111e1c42f4f507f21c2f46b0b39a6af8c2b061ee4d97f33a314374c1063a6aac86e8ae3cc2f4798dd22e468a993927c3cc89a6e5ec588294f74ecb7069cdb3f49a8c51e63d47890a0595413f467d350fd192ad87e8e21362586189a0e6378788ea282be89f0c34dc3c4a70fd2ac5657b0dd22c29d77137282c48bdb361e22b83a9621e2ab8a0a6226a1a98e2149d88d10e24c3298f1e63d45f0f11ea5946786394a43c9a84d10a21c3185511e2ac989411e61943744a8f51e6628812762cc790aea6a141374c70c72f47d)))))))))))
(br 101
(br 172
(k 6 34 0x33c639cd2fe2ac788d3199614c6887b265bc3149dba20d33c5910f121e61453966186648ae8ca30a34d7513b60c8f88f96e272be9792c6146348ff2b6594528639e61825f99f0f627c308cd)
(k 9 50 0x37644c989672e630ad6867b3e1f4bf87b0fd4ec3188123e63ccb9b62d4608f11262b4338708b31363c4790b530c4389891334c4ecbfaee1fa668bc86d9fa32830a569c25f86113b2ae6b4259771a64287e90f1bac89830a99fa34d750d31ba5d443a82063afa504e10c2528ab99119e798b906526a2a615ce6aea768504609fa34c5049d3244ec44d352826546e88118633d651fe0bfa6a4e4e08550b2ab89d9fa1daba8ae9921dabb9ad34e2eab189d9ba2ee58cca9fb19b22cc69bf06645c4999f32e5cc768b1b125d4d693134e1957d0cf1b6384a90145574d59109a93b1a47d0ed18454c1fc5a9fa2fe769352eac28ae9631753b54108726a69854ca09fa5d49a93121433d8f0878f12f217f5d4ed4d46e8fd1a626ac889cafa1a6c78428fa2aec68810c2ce82f539262669830a09c23c4c708505ea6a7697e10f36d651fe51858cc513544c7e8bcb2226a375670c226ac0887b0a2ceb586990a23e528879927245fc87aea2ea668abb3a22e21c8faee17a43d650c7087575831fec982d91317f56c21eae9463345bd652ea3fc19edc98f322675930a32beb98639416345c837913294618f31663b45f87b2ac0e13b43b48713530c384a517522d5735a1ec878dd0caaba9d84584e5db4d59728231e5d43b59522665c9dac62ba505851131ba3b43f4db324374610dd19a698699e61da1774ed5d60c36c51aca3fca70811a61b654c788cf21e5d53905a58c2e9410bd59428cc90cf1943c48907b1c2cf827a621c2528b908a2d4798cd1fe588315412d62242a9812be5e45753b0a0a1e4281ab1a26a388c919d0cc5047b14e2825f8bf9362c43e97536618a988610db5942a4c3172294798ff16a33cb7135177182878a98612f2638b72b62e49f))
(br 92
(k 8 39 0x2ea549da3f4668451ee4ecb587a89aaf2bb87baf61b6be85d476aa6318f30baaa61daae8fd6243b4b196707a3ccc11352fe5193b156324be83d19a1e4c78f52c64c4ed1fab989a8518ed95d262ab93b1fa768de1fa3127aabe1a63f4bf0305533b48315d51c26a7a8ed13543c670bd1da4983d4ed0934e43b4a321e57c5586f0e62547b93b1822fc8b07690f5749c91a0878bd0deab9da4f84d47b83d12a314f51fa2a89a8fd2dc4d543095175334c88732be0aab79f52c644ce69d53125745382ea7a8c322658cbcaae6d8ab8fd5f450cb72e627c9d8bf2623056513517526a43c9d88d26e2447a9da3d87694a1da1269c96a079a6a6d89a9163e89a8fd21436cb10a99a658cd98a5272594ae90f5041823f463d853b49d0ae86716e28cd69e6638ff)
(br 95
(k 9 53 0xc50f717b55cad8c915d805350aba765e47bb326e4574adb46724ea87684e49daba9aaee04a9aaba6043684911210c499313aa2dc339db0fe7d4399361c234c870ed3041da9ab1226e4eccd1372761faad97b0e2382bf9950927148f9312e62dc6689b9dabe8ab82498a214f791f34e2dc179cf10f30498ade6cc5e58f1351da55843d3562c3dd83030d351a6ab96618a3b5ad0519daa3828ced0479467d47e90a3ddab06990f1162acc189a97aae92229434d5f322051a6a768c15d4272574e69b32624dd571a6c68989750b37844e4f0b025bc4591f07123c1bc87135122c6876bda2ea234670f76243b4ab36660c649ad3161da9d9b931e1a6af88116e1a65e99114a304951fe17a2aebe8a723e57c2f9a731e76c98830a8e60cd998b2fe5cc3b53b0a2294379ad1022ac4d44b0923243d8c110a6d86d8529c2302558f719a034af83715218436cbd10229c8f8c1366324d588b1fe4c4c190f35a6386a4ba86190f3b55728e2f4450cd13728e458c727c60455ced1fa2f43d8769865e4b7887aea2f24f91f16e3fcbfad60e134c1c2ae99e4ec63a8228247c249d531a34c18aae9fa63c7f95f6140bd3f5412ae3165d58f1fe2049887098e10ac293b58c67c5e87687b2f2ab8baa825ac9d9831ee1574d50087a334d68b728e4c44a8c12d436cc29c126a27c318b313522c2293b102324428ff0db33c468ab2c41773666045e95a22c628450ca614c699932a324b98950f256c1888714a31ce11fe36c4fab205993534d39282114bd8932d65f43c8b50ce33c7b8c312a5fc9d8a311a3356505590f34e57c3798f23e29c4094716e5641593b36c9d)
(br 79
(k 9 42 0x5747693510f1ee1bac89b61ee564911754c44d4528f21fa3b4650ed60c3b57713518a33c0f2389863b58b0c51da3c5790fa1573d444cc526a2447e97a21e3b46e8db1e6538aea8e26aa18628bd1da1da328f31ea4dca395618217a9a85e4f736c268830ae2a41144598a1b63986e8f219e5689a93956c2f47d1472ac3b5831e650cbb90e0cf18e6d8ab17a5dc619871da57c2f08d0c54d47a96b27667c329310fa2f48b8ad1e619cbd97d28e182308ea09d9fa7b93705e50c798789da3143c87d1ea3b8ba9312ba4d4798a70ea1dc249020f10f29a96a2ba3b4cb9591ea56c8bb0a2ea21e3153530a3747a94717a3b49509a8a528e7e8f51da6487a8ed5057927650c1ba3b9ee4d4b58a73065f4bb8932f6734c295908a234459170ca25489861262504678f512256c7986716a2f5650798ed4d4558fd30661c498a711a73c6e9651135ece397713162ca0887b0a272408ba9921ba56878a8e50c5ab1e1371592ea618cd98aab8db179594648a715631a4a96b30e4ec36cf32826157f10f1da1eeab8f32620ac3c8ad2ca3187b15d1da22c6e9650c9614c89870f21ea2f8ad2821ee7e9432622d43d8a70de428788910cd1025ec4687115a1a42294112660ce0a1e50cc487513b304768b528e5981824ecf71866d8f31ea3245e96e17a27243c789c13345688b16a588ff)
(br 91
(br 163
(k 4 10 0xa99813f4564f523e57c599912765cc54d31)
(br 86
(k 6 31 0x1352ccbdaf23d434cfd2ea1bc4389115f1ba564610d32eab18898c62ea678aca6e31c7993b3125f45a87aa8216a3e8a516215943c5885f5fc58c9c8dd2342146e8f61c23d49b2621e47f8c5)
(br 190
(k 5 15 0xf72fe7e97536680cc283f9eaa08468f5564272acaf61fa6099d1623fc79935)
(br 70
(k 6 33 0xbd15c518732ba6e93b3062ac3483f87a684e0842b222725993738657c5bd351675e4594348552264dca091e2728782f5651f43747114a6245889b0fd3044e8912623147f8f3)
(br 88
(k 3 3 0x709b67e8f5)
(br 90
(k 5 15 0x26ab2b0a9c9410bd5d47f8ba9a92f270470a862869d9373062943749b2f630479931)
(br 161
(k 6 35 0x6346d9cb386294f687b3666b4038ff3826549d96b12630c39837262624279410ae1c44d89d182324638b7995374518791e62de62885)
(br 84
(k 6 31 0xc911217c199950b628cc987bafe47cde8c354c3c96f39259cc89b91820a34d57526e60c4ed6b0f5214388429ba2baa0861af63fc678f3)
(k 9 36 0x2a61fcc71863d49d98b0ae91f2828796728c3d4648e226a3c83f4e12442748515d0c75bcc50f09eedd87e953302c983dcb79fa1fa654dd0e226a4287e98a3d4dcaee12231c679132826ec598c95944d447cfd3525e4e29b906626c3588560c50418ab29794e59719715d374bb8731534d43d8791262cc648c227244c61891294595b31fe18a594bc8c93666e44d9c1064dcf4e58509da72e19130e25646785190a282cb9c913a3fd630fd0fd375371931395e42548533ac883f4e126a1fa9bad62821ea629971536444291313630c3c91f31a1ac3d595396ba8878bd0f5184ce8c34c42763742c6639fa6d885304135384ac8c506a4c4c757c3d4f31811b3594898b1967316bb87e99d24c2cab185e28256477ca305e45c8711f2b22985656f382d18a0b221413f4ae9c1262cc8708dd6544d46757711f594498873be1ba3c8372262f87e87eaba6184c565165564910f52b2774f38a3376254d981505e45c54dc30f247cab1315ac3f5971cb0e597a4c4f52baba8b7a6e2ee3863f5752ceaf89a8dd3040a33d4708913ca47c988c2aba06cbd10a1c2b59130a6304ce8c332abc8ae8e23ccd316f16f2ea1ac3ca820d24d4c5aca1ba785772262eacb82ccc71f477d791531535dca31416344d5370c731428c408f60fa4e8aea762ba6085d55d60c2ba384c0ac665d7f10f24cd999d10f1c23d463abe2cb018ff1e6d587f93b0c13dce09911fabd8b28609ba2a625454da73ba68cb3aba4c49b99d30623ea086eb225d44dd7b1fe3cd8917a614eb88f1133141989b32670c699a30faae900999594505970b7aa6d58a99822de26ae0b022bac48b2ace165505bb16f2c652836d3b6743dca093b0ee304c48c55dc9b8a0b222a63d5751851ea1ee7e9910db5945956717f2943c8713121ea6284ed35304dd9b90619faba99d26ebc83f4b2aa6d98bcbaa1a659c6397557c2c6ae97960cbd8f31fe4c587)))))))))
(br 178
(br 127
(k 2 2 0x2725189b)
(br 89
(k 7 37 0x3f9462c6cb9350f28791f36c3d4cf11a5dc65469b6618536c3f0f74c43d55912a44c286668ce17ad78a19595ec36cab0c899a664450a31f4498518f607b36c519221fa2827aafa0408fe6796a2f2604b79132fa6649a9592ea4583e9433aa4d4c290a1fa60855ad621e9d82b8de1c479846b1231c528c3)
(br 191
(k 7 30 0x9c8669ee43a6a7a86e9ee5cc8f99130261c1258d12a2acbb87eb161ec359460f5315890fd30455c7b87eaf22ad0390f1821cc4094e3165049d9595f42827e86f1821ac9ab1e07f3f47b98f6ac3f48d0ce0debd8a0a2e19aaf81ee5199e4586796a33a988f3)
(br 90
(k 6 37 0xecaf650c288892c61c4204dd2822c6499ed0896542f57930a5ac0932f481084418449362d6c38a1b1a29cfb87d0e62c4988a53125f49d9730de45c3d8c53d4638f3)
(br 96
(k 6 29 0x43cb79531dd7348b8cd139154b586e936316b18cebda26abc86d912312538638dd564be87e8ca24c54ccf11a63cbd88b2b6114628850c73cc4a931)
(br 196
(k 5 16 0x9aaea7a8dd17b2acb990f2763dc5287d0cf0fd314c70dd50c3758d19960458c63b0612a30991)
(br 97
(k 7 34 0x21c6d97a7a9350bd314388c594366455d5922611e4a87eb2a2c4bc9a630e5186e89a4ec2767eac6302234b1865226804ec973276314ba97933c3757b15361419eab8fd56c4ec59d3919ebe8bcbaa23e378a51e5146648648dd1464d43398e26233a9aad61faa086d9412a65e4519355744ec5754126a5e50f0024bbade504b59ea55823cbd2b628c91)
(br 175
(k 6 40 0x18d1fa61c3486ccdb5d41586389a3c24888310a1c43e8930c615c338951ba272bea0d0baaf2b184094a1bcbb98310e286b995b13543c43d670f52344e4cf1754c459d7b3ee2aeae88b0f64ec89985)
(k 9 55 0xc88db0fd1ea538dd0e5a86558699265047355b0a99fa638f31cb16f50c50d970fd56c61c7eace1bcb99171e631d9d0db60c29ca19350db3f46eb020553f4c89311220aace8f36541b6a197730259cc382b28224ceeb1618e5bcc99d541a6b4dd959282c28a993b28255cb38cf57410e67afa14e24455d351fa6143d55b0ab9fa8787ab2a1f44185e8a71fa668ac91a1eac893b126f68a09571ba16f644c29b64c4c188511a5649d99514a5acfb9732ba20c89ac60f331cc39e133a56cdb87d11a20cc09391265ccc19773161bc4e4dd27650caeb561ec23ec79570fd2c63d43ba9cb1e5645591f36c8987e8e61ac3f55d0fd1f421c8d2ee31c3f4dd0f623e55d4303aa1e2047b8b122e5d4850f53cca3028d8f23e6d8730f21ec388930812acca83991a17a2d83d53533c3f5d50bd0fc54c450cf4ec1c47b88143c13928cdb6142c6518fa1ea55c4f0ab374564154fd0e6628204bd19e3784c4559ea3380d6322ab97a7a9221ee528505911ee638d495b1ba6155d0c723ec183dcab21455cf326c2f58f3ba164b39132b25d44c5fd0a30a44c46732a75cc28989226acdb83710e184f50fd7842887e8ba2725388311a5dc4e57d41a1ec3787d0bd43c56448aba19a2b84f1263cc398c78b123e234f289335613c3c90f25455d3b14a31c388c28cd2ba6e867a8232a374c7b0618e3f46ead60e237431d431355757314161c36c7e95d0c2244799356643f49dac6c683146b2625645f4629ba5d4a08852b658c278732e65747e8b121e4585585e9d935a1eade99d22e9c84f2b220c55cc71352043c87d0e615c988450fd57410f3f4db66455c3d2d61eac2898ac619c324850f624c36c6794e2ba388f31592342f4ae9131fa4589aafa18e52879aee2ae9daf21436a46793514e61cbc8731625d45e563316564c2a0121e3ccb98aba764c57b)))))))))
(br 90
(k 9 44 0x11328d751e21fa439372c66fccb91f3d266c7b9a932629c5d4f5262135624cb9c706a64caf9391ea58ce085122629c59aae1a63a833d751c24289a8f167c4d47b15372454d172760793b47897956c6154114a1e2bd87698237464cab85497556c7b979262be81c27eafa214505172c44c4a095f0e1282b397d0baa7230aa0ab61c2b98ba9532f2ab88b9412441c29c9351da248769755fc0f454ccf5ac55c76854b0e385930baaa6d6869cfd1bc3dc7688a11e34c7518214678870a76146282698fd16c57c709063364ed7b0871e2272519661523d8c294e374bd0bca6a0242e96332662c8f8c539224cca8852621ccb59bd35a3b4eb917185504ba9361754d45191f06a26cc997b31e4c54317d0b1166ba8572c63f4c39770f650c4d8792623e85e5351ba3145888f096734a18452747f81815bc5bd5f5e4629950a256d351ba47c1a9631fe26ca084531c2b69a87b3cc50d831570d350c7995b1ba668ab8fd0e647c628a71da57cbd9731461bc3a8b114a20c4997d1e2a385053139a55cbd87699a51c95)
(br 127
(k 3 3 0xcf31cad941)
(br 194
(br 199
(k 6 34 0x5d478aea9c99f2d67c4e89c73d262ce789d14e1ec1e4db32a5fc8b9833ca324d49b72c6724c88ed1e6374e599d12a4c4a097d)
(br 83
(k 6 27 0x1591ee5dcc69c912223c388ed3aa47c33cbd1ea64436d7515365c4ed7b1633243dd9d30621eaf86290a34c5657d0254dd5754105bd3521e5e9621867e8f3)
(k 9 40 0x2a65641cd350bab42bf9a30cf4dc21eacab62fed585fc705ab54d8708f86daea878cf2bacd88798713b5fd9d1c27e8aeb9a4d443d7511f2b2715b3087bea1a6e6b3a2a6c984e5531744d5c715d4c5ed0b3aea5e5970b121e4d47b8d367c2f256d3540a1d4bf85fcfd575bf19f5ec0ed54d0f15958cc906d9464c4788f618a3847e93a2ba4d595078a6a3029c86499b08a2e8a9b262c6ca8aea621e4398570f623c610e6ab23b5d507ea3e26a564e12e612cbf9950c23b498aee07b18a64cc92ee384788451624287e9395d4ea9930da68cdf8453d266cce90f16245c3c88b34cbf8ed262574e28628f63c4ad0f129434d6b15d3cc65d411530db3f44eced1ea5cc3d956282282709ad60c5dc4e4baaa63244e97f3261a6ae9a933e62cc19371e65aca08ed2f6b7856cc09733c664ce09872ee1747a87b1e66b4709990aa9a93b2f64c48f96313a3f5911632b2be8e6979069ade9a8cfaea4dc4ed97197644ea8f32fa60ca097b2a42ea56cdb3925acf497f13a4dc7887eb222b6cf8b5b2e272b183f5634ec2ea9aab22b2bd851afa0fa97a9a8f527675ce09630ca114a09621a67984e5353dcc18a526c4e4ba9410755743dc9b10f7443f53113958cc18a0b225f45753b15d6745d57b09518452b1213134cae8ed276af87e836c9c9895e426ca323e254dd96b1666549893754ca09c93aa6dcc98f72c65ec679c7189574c1887ab22b47997d31c18e618618fd26e5187e95612a548b79362b47a85d366774d68cf1da3c456d7d1672fa43ce79ab58ccb8adaf6282b59810952fa1a6628c70d32f6e796b19264ca9ab22825dc8514a2763d55f0fd644dd057d753566fcbbaa64dc59ce12f27444d56f13767ce396323e5ec989e92762ea7e834cfd5744d4dcb82272574708f5162875a90e15041145e9ba3cd8d)))
(br 83
(k 9 43 0x15d1fa3343d5410f74ec5d47e9da19e879356e4c097d2ee4dc488f13823d4368709a63dc1e8f32f2c68698f32e62f27bb4660c55c9a8b9afac78ae90f2fa4eca08cd23c54c3babaac643cd9b1612a468a515d2ac55c5e5352facb87087e99a4ec670bfaba5d4c79175ec2baab878afe5bcbc8f51395f4c198d14ace8ab8fd1465fd471571c23d49a8ed1635cc3d8769635fc385910e16043845f0e14ec55862a1e294c18f70c2c48788ba99a3e8648549da1a6398518f61e4c190f272174558f114a4087e87aa6a588698be8d33141eccd56428cae89aaa62a6ba8708f1314448709021fa5043391f04e16c598ea2ea1e96f0519b6504cb86711a4dcbb8e11e254883025a6a384930c526aac89a8e12821f947156294bd17515336ce09792fa19c3f4be95263c8b86696221ec487d14a60c4097332e5fc9d8830f62ea768bd57c1a66287092a19e5590f0be2c418a9aab20732cd7f0c599e479410ed58c4087b94a0f72cc6297a0ed33d3b0d357c3d9161b61cc878cd2741a61f57519a2949c9592760988d26798a60813cc50ce3f4369311e20fa4dc9d05d184c48b318258c648a323e1c2a08cd06133c7998e19d38a4a96305a3b49d88d2fa4e4ea983322174d99971261b66795f31e43cc09591926e4338bd1822be7a9ba0db4d428ce137e4ecc799513a60c468f32b2505430a30662ee3344e89515c59869a1e5ec9d87f1ee72c6e844ce123460d4108d1ec5288116217c85)
(br 81
(br 161
(k 5 19 0x9d23c9a8ed5d4dfaae54cc587b2e61f4378aca3e374c1947282234558fd)
(br 66
(k 7 25 0x9aababc97515d6a4988cd54c33dc72765eccf99d3ca3cc67a6a51ca998b05e1bcc891f32e1cc328ab31e3c45e4f523438e2b92a32e36d6313a27254c569773744d4a397b2ee0bc9b93b26217c468f62a61162ba6d8ae17c33cad18178c3d86293a0f6668dd23e60cb190e1ea3f4b11a91954ed4105485d4d47d)
(br 110
(k 6 33 0x7e9590f617a4389d07b4dc3f5ab32662c16987226334468ab21e54c4dd771413241e4a91ea204c18f730232a3b49b91f2542e84698277455d9731e2b4c898d)
(br 99
(k 7 35 0x1572b626c0791735a0cc2d97b2fa6ac9895305b33c8983f59f254c48a98e215c278ab4d4caaa655cd59e50a24dce798935a5d41bc751575ec3b895066564178910ae71c2c8551522ac9898a2cc67d630e6334649832822b47991f)
(br 172
(k 6 30 0xab97a34c2acf10e6a7258869b361a6d38653be254479791822e6675750e63cc3d8690c12ea6d8cb97532634c1dd732f26287a9bf6641927a8ad1c2c88388d35dcbd9832b69a9472c647c6697d)
(br 85
(k 5 11 0x1facb9c736c9d8cf10f30c56d830ed3347a8c7af623ea3973)
(br 74
(k 7 33 0x37e218f71ab30c8f8651927155d0c31cc4d58f15212630c38995634f18ba9165cc7997f0c91fcc18478c22724eccd09aaea274a089a8c22483799751c1b6384ba98ac48324f51da4ecab9473c216c3187313c1fc628cd1ec5757b0d32343387a9e20de324388d32760dea094709e6243c96614132ec79471c29b8788fa18f36cc1)
(br 100
(k 7 26 0xabaa6d397f15d276c98628aa184e49a12263341a99132e5eca09630ba304a38504438c13926442e9df34256d5328e55c799972c61ea9b8a9b725ed750cf20c1b6ae93a10ec18ba94163c0fd36c7f18a3d47b0aba6a5891f)
(br 23
(k 8 35 0x2ba2a6ba85b1660c23b89a8921a6bd8bab1e1f430d7d0fd1ecbd0e22742a630c2b3844d4184f51c22a84ed5d62c2c45703f9c22784e4f50b11861287d16673c879630c247c3f91a39aca8733065dc2727a99a504c4876a8e3ccf51fced3ea194e491f022334b19b905a63ccb8cf9fa1ea5757d0679da4c5750bd5ec54d470c30db15c249630dc0dcdc8e611f5741b8e4b122887093a2ae3d8ae8f11dc5743d87690e3c8698663aa4e4b9a821ea43c5504d1a6798a086f23ec19773142e6ba9472fa55c54c58a6a11aca8f30db1d42c476b121b6408770c52823997764c2a69a9410fe3f5370e116330c7a91f262184c984799ac38334c51865d4c1)
(k 9 38 0xbc95d62d530fd624479b90c215c8b89d32a312be8ae9ad30c3f4aba6e65c2f58707535acd8768ad1e45cc3c87501259854cbd15455cb38d5aa61e43290210f5746984a21e384511ea35a55d8f3921672f266c458d355cd69622b65f59123e58c43cb99573266ac19878b1e80ccd99701a58c289672fa1547999f2f6674588618ad2ba15cb987d33a654cb97b4e47a91f262ba87685760c1fc7e90f1862747693b2e65fc67cf11393d49891f5dc10e3f8e11cc3d54106551c4d4ab8708ed5fc9d8aeac61134ecc4a1e28ec58b9aa62a655c5932e2ae44d7b15763c5882d1ea2ba58d790fd4dc3b44d4631533d4c991f26251c7e89cace2c456c9ca1e17a4dd4133665d750c4aba28230cfd1ea63cbd88d1821fa9d81a1cf0fe01c2e8298ea1e4d699328e6ac3b89b0920dcdb16227658cc11cc6545f58f18f43c5e8a91542fa33eae9b64e834c724e111f2f28787eac624c58d8b0b22349b89d2f644c35aba2889b8ab9ea1fcdc9631da6b49d85526251c7e8f35dc43ccfb0662854c9a8f53de22c569770d60dcc5afe5d49d97b11a4dcc185b31e2cc408f112619c7991f28e1f4418f60c11faae876aea2baa98ba8fa2c43f4ad0ce20c4e937306634c787b166384cd))))))))))
(br 89
(k 8 36 0x10f2ae548ba99a3c47999d28e5ec5fd3b09a8ed5d4a39e92763ccdf9ad382c88ae8ad1c2c48c58ae9c2499831351c2c7851d753b6cb85491a116be887aee2f23dd6b0c89c29b8a39621b61533d46daea5f4ae89a8a65ec279370cf3848998b16751cc490f34c3c45486990a388a995d58c1227a8ed50443c7a89a89aa1e698ea1fa1269a8e13125743c4ed0e12c4ce97d3065ec799730de30ccb93b2ac08536cc59775d476a860568912f66cce69c270410a4d91310e5e44899e5d4498693be36cde9731e61ed3528e5f4878c3276334cc89ca861c4b186f5640feba9350cd43cdf8aeb061eab58398c22c49b8f110f22ca384b31e1a45597b1da4ec7986f0f224c504c31352343887aab2624954d4ae913316674ab8792fe334879d33065ecbe9412d62de9b9d731e12ccb82f3124c4575631e219c8b8c31263cc9d8ed61c3349d055ca99b69a9590db30cc101c4fd3069a9412c63c4c7)
(br 99
(k 9 38 0xce8f118679430aba63438859ce13f459c3b9ee33adc845302186ca8cf07126e6e9b309d65c2ee62afa06156583061aaed582d97d2948f889a6250c574c90fd30264cc199708a664f28ab2fa634898792620b6bb9375d408a5dcbd1c215c6eb221fa2e632ac099335665cdb15b5ec54cf28f75d4be870aae60c3f4930c32ac4d4672d6286ac91f08a33c9b8f15e43ae9c862aa65d42a9832d67043155905d3c42f4cf09d3248f845112254989622ea26ace9673262242b9832fa5e4458b126226ab986f13a36c3846eb2a704228cf14a4085dcfd2ea70c5d5930c21cc3845704512cf68a1ad62264589a9022eebd84f1131542ac671623c4988cf0b79b65289aafa47c9b89d1351b644c589923e8ba85d4713f41d49d08a7a4e38309ee73c498abb2a2ae628a999b50c44cc90dd17a4091f3064d869cfd0dd2f4ba91f5041eeae87eaf26344d4a513523cbb9ad30659cdd98123e4c4a0991286c48174dd33456870843d415d4cb8c11361846eac610220cf3)
(br 88
(k 7 42 0x314788cf4d459c3c9ee134dd887112698029021753f47506d15a3297f2e60b4cc863c8b1143e8a52623d43f4cd0f551c9d91f09ba6a56cac9315f43d44d4d319a4687b13520c4d4850cf6ac3c48f1351bcc48710879b64e89a8c324c34cba92a262b18678d3324a08f3)
(br 77
(k 9 40 0x1395f4ae8ad93b13b5fd9b26e724e789a91626a56847c8d3dc4d4671531ea3e8878e22a65e53117d65c54d8b11f1b622c388ad18c34d4708993b5746d90a11a7986989a8f344c7b89d0ea69c8f8ed35a226a989cb2e76cc58610ed1f49895f32651ce78e16242a65f57963c2f45757d2fe3b47885495d5e5810aea263c436cf718251cc58de0c5575410c0afa1f476862a1eb1844c69a6a36c9c8bd2c673cd698b23e3d49883cd5d51c4e5970cd5ec3a85e9ee1523dd410ed1ea504855d4156314db0ea504468e60ad1f48b4bd0f22baa987ab32416d49c91536b4f29950ad18c4d49d126384cd99739e1eaf487ab8e2bac58a98e163c3348d0ed3cc36c732c65046eb1a26a3b4a08dd39e1cc389171e6384468f51865287b834cc317a2b4cb9933165ac2d99b5d48f88511a5ec398f31da505430ba9134d4e38ed1534c430d9931610ea19059c763ccb8899261bc1b69ab0e2fa9d8151351fc5d59313773c4e8f7312384cd9472c6336a08668a2214799ad1ba7a439b22336c1b3a2b43488d32a114f48890b78ad34cf532e144de9832f61a62b5753323348f89d96f5f42de5ea8e1ee268cc9ba3362f655d352fa374c508f39a47c30b9e116bf8708e21ee3187a93a1f43987a8bd3221cc7b9b619a5284d59d322428384bd3a25e43087d32e5d50f0f556c734ba8f728657c4689d2b6244629822ea3745297958c79ab21814d46094333665c30c510c35ec54d7f15321e278ed3d22a63e846975644419310fd2743196328e504304a090f12623c730fd47c528aca7660c798dd32413a8794127660c8b9371e650ca384b11a56cc78ab23e1cc4297d1ea5ec7b)
(br 100
(k 7 39 0x2ac5e87ba6e59c989c90aa24c389971526987aafe174d091f2e663c9d9832263046694715d26e4c49aaea1ea678f30f52343346092a1a617aac93b0ba5ec678453323cc468952e651ce49ed19a6b5910e11f4b1858cf51c2a08a09da2f25745593a0f51b6ba9dd3d26b47699b23e274a087d0c6724c789311a70d4309a9b63d8a09ba1b6418a5)
(br 85
(k 8 44 0x2b4c984b18265c3a8a3b1645d530cf36c5e4811752943c46f0bd5ac628f330667cbd99d0439ea5d44d4f11e6bb867a762725754137e19a254629ba2b256cae8aca766057d26a348210f51d4ca9c70a615c3782f0ca1dc4584533262c528a938a47c309170cd36c9894737e5f41ea7ea821f4c193b2fe374398f30e22f8314f50c16049d881322c489a93a27207a3c53526251ca08fd10f21c4193b0ea244bf8a50de184608dd13a2a43998619a5bca09772ea7685d5352b63b45f54128ec786788d17ab9857cac8730ae3cc3c5352f63f57550c5647b)
(br 78
(k 4 13 0x1ab4d4be88112658c89aae564788dd286504608f5)
(br 61
(k 4 5 0xa195f26a1242a4504952628791f)
(br 66
(k 3 3 0x1c269916678db)
(br 74
(k 7 39 0x431c223c7aaea65423ce11396e43855902f98618cc9b3a1e41fc6d1754dc2f4673325accb83f461aeac883f4f513c2f4ae98a0c323c8b0963dc2e87e8f52ea4984d4933c411e7a91a1fa3885eb1e0931751c2ae9913f5411950f530d7b0c1624549a61f430cdd054a1ebf87e8a915c504ed0dd1bc528f3)
(br 206
(k 9 50 0x812341222246697a3d259c8109a6198b1671b43f830c8115c69dcf0bd1b6ae8bb8c619e21c5b0be9eacb9e30a2286c485e8ba12c8b8dd1e605d2f47a92607a97a744d39df0b25acf498b28672cf189ca6e4787912645d029ed35a61c6e9c964417a619c239ee287aa620f526a5e539286384259c730e3cc49b362de322ac8c551c30c4f02053555cb787926e73ce0b1e6987a94a4ec378830259862f2d595b1061bc678930dd3c439a1e1e2574ed1794d4f48893ce45c219e33d42385b10614c335ad0f22724d4770a26243e8632e624cae9310b7ab2a393b09e2946085715a3f421d5f1133b434d0f1ba3846245657d31651ccb98a21e186698e6186378409e61a6c784e44d55730d4322c4e49a869aea2ceae861af21a6d68f4a622eac898b30637445d770479a6c386db1e51c3e8f76642f4438cd06933cc38f70de3843f8630b63cc6d85f5c166cd58acab61fa9d9891bac0843c0f522c8733c6d986bf8ac8799ea3f4ef85328622c2f98b19a73ccb8e10ad19b3d4cf13570ce28c09b61f4b993b1ba1ea5657d0e61e47685714a20cbfb260e11fa43cc31350e14e4be84b22e604a39a622e79861afe28ea1af619a0ad1c23f4d322c6d852a1e0ad1ba5f42891665c39b8619abf862b1264c36c9110f2aebc869b0e22ebb8488de63c7b93165457541)
(br 161
(k 6 31 0x10e5dd7537e6199b1c25643f99708f24ca39990f572411eb7b2a2b28f8ba89363c3f4cfa821c4b59a618c3e883312294d98ed0de374468f3)
(br 121
(k 3 3 0xc11a6ab8f7)
(br 109
(k 8 44 0x19115209e56d5d51cdc84d21c2ceae85eb02bc91e44c0d65eb22366228298ae0b23882788617c2a65eb2626aca9991752043f45b0afa8e5482242d97a708ca8c60c6304f717d272c585e8fe272b19970df9393d5410713128f84b34c1b4668a90ea3845d13520c3058f2e617abf8ed2761da528d98f50e12826999e18617530cbe9d30ba56c38a6a60ccb85d4f508a635410c163c17c6314147cb997f1da4ec52b0e19e378628f518251c4096327664466ab22ba6e87d)
(k 9 46 0x2b2ae9c33fa6e40e97a1fa569ad2e656cc78f507eaba298d58f540670cf499b8043c57f332644ac95d2ae59ccb85708a654bf9ad0a25cccd98911a0d4389c12de9a848b8663d8d17913577d93069a6abe8791ba724a387a8478ad3c434ca931443d631894c4a098309c95926a5e8c30a21c4c499509e15cae82e8ea11efa85e89a26aad9413323f42585e8da0bee186f2fe1e487aea04987f3d4d31ba64c478c21ba2a4731971ba8b862869986664c09910c35d430d890f7714ca98332e5ccbf9310de4ec3846322ec38a509a8f723e5ccc793b38643cf13041264eccf2827687b8a920c3047d0ba861cf50da51c0493123cca96b13954c258c121e45cc788d34ce095d22620c6e8ed3340565753d47084f0e6184b591e12c8796334c41870b1226a3f49899735a334a38c671c11e61b025fc51d1f2e663c8b8788de4ec528c11ba1f4574ed5ec33c608aeab619ec5889a62182cc9a939258c128550f2374a39913661a63d57d0c33f42a669aea0f534d4107a99e7b87e8ed2ce6689a869aea315ab0bd17533c44cc13665e5930bea6acb81ba2499ebf85e8cf1411e2ba8c163c282678f72bee282f4cf04386934cc30d343c33ce10cf0ae2e8568e16547b93b04a3758108f11699eba8dd08f3043f9c51fa3dc3185d23e63d7b09a91a2722b6ac97d30ca088166c43c55c5749a8911accf1fa1e255cd6863332644ca85936643c7084d21c1c45308f1c22b84b2821fc3c8f71da4ec4085e11699e37480c49a262b48711e3847bb1208f33c608de0813d4510cf2943c48f8870d3384768e61f48b)))))))))))))))))))))))))))))
(br 95
(br 180
(k 8 44 0x33a314b994122e214bd99137659cc597f21e27c5995f17255c1c27b89d15a2ccf72ce5e9790fe1c4329313b656c188851e636c17aa098e356c18913862ae51c634b0a826986993b2c2504488c713a4c56b0638933858905e90f4ecb59612b6314189891923f4384d32b2bd8558f31b65c8639a2049a8e6a93b3042767096757c2546dbca12a26aba19a22cbb8ab1825acaf8ad09a62cad90f0e612ecc8b95d45d4dd9b131e7549daca28e332b69622ca3157d1a52763f4cb1b528e2c5710e12d432ca304f89551d8116d58c2551f1a52b232c5a98f3865e4af9633025ecb293b614408ff)
(br 92
(k 8 34 0xd53b4698f713b6ccc083456d65428e3cd5d26e2f47692a28e47cb39395d423443c9b0c623e4a93e1a6378b68cb5cc4c4a9089a6a2548b16733e2ae9dad615221c4b86f3561b446abe15217a8783f4cb25c6493730c19a9c861a7632d6307ba761e669b161da1fa5a9472ba1e6ba8953ea3dcb791f2ee26571034d353cc850d52ea5284d4f359455ca395d2441ec7f0879ee558adb0a1ee5882acf714aa08ff027ccb2f2768c32c6294689461966b4799411412f4c727c4c9b11266bc479ab1520f4d297b3164c45684d0e6234d689121e51c368791ee214458b130a1fca096319a4e82ad3b1e65b8878f32da18c1e9a728e2dc6497f31e30caf9633624ecdb)
(br 75
(k 9 41 0xc91324c4ae94730234cd696723e10c0f26995a1924d8f70691793b4a08ad26e47c398d32a42a5890f762c6253b0c715260862cfd21e45cb38f759418e7046a97a23e4c9673562a44c42f1264dc7b93b2242f47b86d9e631c609222fe21e3dca70fd2945690a1524686a8a558c43c7b8f33066046387b35629468d352761c4549852b6624b186a98219ab286086e3249b92a0ab9520c4db12a4ec489650f23dc7987990a2764d4990992245691e1792ae7e8f331669cd698505731c8f89322e58c9b9471ee2346693a21e0d67b8f32dc26e4eced28e56c69abe056cdb2f276cfd55cb186d92a62c8b8baa8e1fa4785e92211e4696511234c9b8b71266189d93519533481055d5b0c351cc68953b459cf326e4ec359411ee4f8624b693510aab8f712231cb198515a24c36cd32cc3f45e8652fa4ec8f88711a30cb10cb112264608fd26a2cc4789f21e604af88d18530cd69712621aa3cd471524ecb28b116e2545e46b1ee5a87b89c9631674d4cb18e0f25991311a594538b10d62a4318c11a62dc8b07ea822faa39951a601f504529b33164c4b89471a64c9891ab5944a85996215c3c8510e22b46086990a4dc4587306224c5a88d13e4d45b93b19a628574cb139312b18a50f23245b87313e43cc193b18a518196214b51ee9a9a20f7354589612da4e44387f30236cad96319a1a65e94756458cff)
(br 81
(br 178
(k 5 21 0x3126947e9590b53fc3fd8f22e282408cb18631cc89570d31572d5352ea2ac988910d25e4478b3)
(br 186
(k 6 30 0x8795b11e26c3a2a388555cc49853b46099e1822482909b324639832ee25444c2f9810c226cd299a2ae294cb26e4c47e8f70ca244ac8b71561ec398ff)
(br 82
(k 5 15 0x55c688ad4e46498b2822726156316e51c6091f262334678ff)
(br 172
(k 6 32 0x7099212a4d4628ff1352c65689aaae2cea387bbb2184668dd5fc569471a66ecb19d934a70416b2a13926a6298e1944789d2e23cc384b31221755d19627c344690c526a558649821fe8f9612f2644be95b)
(br 101
(k 6 28 0xae9352822743b4b535226ac887eac2276c689a9925c466876a3e2c647d831396ace29a516326c3f49aaf22ae4ed313122642a49f15b31c6089a9a2244558ff)
(br 196
(k 6 26 0x2547e8710b55b46084096e6343f49b0ed194255bb2fe2ccc184a98e63c988499e66047f8d127611a34c7698b16e9a86053928e5586e85749330c4d93b2643447e8f7274234698fd24438591)
(br 76
(k 5 16 0x3526c799da2549b9411fa1e66986449330c598b18d22744ecff1822ac63891)
(br 77
(k 7 39 0x13910a1e6548d2b026344a9610a919c51d8f13b13c2f8478d671c2546519a26a308891a5204224708816542f27043faae649851ad58c51d8b1631baa08709221e6324388890c2204c598535a2c8ad9473f43f48306296d33d1f0f34c455c55d350ca1648f84f26e6144798b1fa56c6319b13555d910f726ac187b8e617a2446e8c931c3743498226a374b70c5274248ff)
(k 9 55 0x33a24c5e59b2f611a30c650ce18a28b3a43c8997b1fa77c3385d34e21eb3aee0bd30c5923e3344d5370fd1bc4dc6119d336144669d10820bebd9370ce18455c371570bc5707e9c22a44d46990acc9cf35a17955c4d5733564dc669674ec575a507090f19aae8920fd26a618ababa5dd8113527631843c798d3204e28111fa6045491f2f26c5951351372d48911f1cf59d611671a633cb30cd1263749f0e113b186768f30bee38798e61e626e9d8b32f23f4f7067d574d4d107baba18a9a8f313e3b4270c526a3b4448a70e61bcd899938a6b4f78ab98626a7993b0f727c7eafe13526eab97313b18abb97b1666c4d38d35c46dc0f35b4ed2ee51c8981136e2e2688d355d8f0e12e20b69da33557215911351e651d83043d3518a9db1627651d311353040e23b5573024ec5986113e304574cf13510a28876b2215d5f4890f33444d47b97a19e8f9310bd10a249832e234817a628fd26a34a768f315259c55c7b8bd3243b45d14760c55c6289217abf8b895a26a47d811824c55d1352cc2346931e6e45a9912544ec499cf19e0dc9a90f2dc47c6e8fd2c233ce78f6b5a6048798f17a2cc2f9792fe324688c12622dcc198b2dab1822d0f2c6174ee86713e5f43499539a7d45b89a93b56c384fd6141a6b698511f6543f4791a11fa2c8b3ae217ade9c12fa1c21245491645c409990f721e9d8c5912272c785c59f1fa5a9310e10e6478b198b3324dc5b88fa76d2858ced19443c9f0ed2ccc883491f60c47d471636c479a8212a344628fd19a4e84a8b517a356c793738662cc19631636945b9852f234c3cd411fac68b393728260c2b56d3fc59c8f83253555cc098d070a825e89d0d317c345791575c4988c11fe6380e64d4f72821bc6897f36e5b4adaba282638c308f51cab0f30d32344e98b16e3fc988c308d3f491)))))))))
(br 178
(k 8 36 0xd334cc70c72941fa469820c127c650608e2b987b9a229c58843d5d5e43cc3155d73436cab0f3254d88b7ae22ded28b98c10f75657f0b326a4ec8b16f6443cc60895116344873661faba8354fd316564bc86508a4ecbd14118e3cd7d0fd6043dc7996a2762ceb6860b6623eb78b730a5ccc198b1624c4db9752c2644d28ab62426a6dd571a26ccc083d332294bd93134a5cd8f1411353f55b16f1fa65855cf718f18a18ce99cf16256d411164ed6313b13531cc913b334324654db30c2dc6eabe226408ff)
(br 172
(k 8 43 0x17aab9aa37429c952da51ccd9993665ecad97134c178871a24ecb98ab0d5324268db10f31c6cc6eace1a65b84a8921a25296110f5fc34cbc95d18e26e458b72f6664409c9366194ad8a512a654234c31b6124ec96109a144a393b10e488574f7304694294f332c4ec4589b10e43cbb8a50c717aae93208f1e659c438c309636cdf8b72fe22c5eaba4f87bac62ba58c59c709bac286a8931161aa6e96115a1e6c898518e254ad96719610c3f9b330236ce695f18658c9d05e9aa5986e98a1a60a27baea079384599791962dc6497512a5ccb123e32a7f97d)
(br 186
(k 8 33 0xf726e19e9a94110f5cc3dc3dd352f411c7693e2ae4d5a330a21ec18ae90f62c2ba3b5571e65cd7b16f26e59caead62aeb185a90f30c34c4d4c32a443c2a4878cd30d710668930cf2f43891f2e6574b1aaec088f90f5f49c8458bd0ad30cb38678e22443f8932e66047e9a72c6ad8cb08f8b334cdb1562ae4dca38f3294698d558c2f8a726e1fa988ab15b26c4f8cd1023ccbb9133662cc4893519526eab84dd575ac3cd7b1575e419676b5a604c71350a95cc658659162de7b9816245b4879312ba51c9c88b1566b46598215b4d4a39412c410a1c4529aa2a426eaea8e5b824cc732433c5a8cd102614329ef1221fc5287b15a59c649132ee24c428b12fe58cd68b72b632c9cabe2de1aa4dc6daae4e43357f634334ff)
(br 82
(k 6 35 0xb88b88bd58d4116b16ab085eaee3344f8871563246e98b1961635047696110e665671631ba6acc33ae2545689110a61410e708dd47c5f48d2be7e8c09575e41c2ab89a272408b72763fc798c10e1344a38cf)
(br 192
(k 8 54 0xb8ab61ccc683138e5ccd79d336268ce885f0923fcd384d14e2dc388cb0b26ccb896a3dc3f9312761c2ae87693247cc589aaf21c2ce98335a5dc6e96109f0fd3b5470c13243dc21cdd1a65f45a98d1354e44d5b30c956cdc97965429c7e96219d5b5910b69472d45b5392c256d890bc96a34d5f06090f3b5cd16d32ab18276b39ba4d4951391eec28bf9476945b49a95d28e60caf97139a1826497d1e6704db0f726a5e46d9371e656c5886d2be5dc9d06132a59cb88d4a622cc8f97935a1445596116257cd2985192638a396f1854e5ab)
(br 88
(k 6 30 0xe133a1042698b2620a4488d516d61450470afa224599ad15a2fe4e53517f344558ab99e2b69d8abae22045046aa8e1313dc6509cb56498258f747c3dcc911a3cc7f895)
(br 73
(k 9 37 0xbd56c5a8a71da3043049b0e11fc2b4693060e26381455d24433c7ba6215a7983cc7b95a374810c72823f4488451aa4c455d350d35742d47b9950e64d9611e61c4348c114e344d6ada14e3449d93113b136b08ad2545743ccd30e13f49ab0a12a2825a86106a1ee5398335657c3889c95a23c619320cf1964dc34c8f1a26153963c50476b2255ca08dd26e3f4b534a31cd587f35a4c4b08f32ba0f49d8f70cf26cce8691aa254c88611e443c898c296a244609662c63dd8b0ae91f2b469ced182254575d70f75cc5049db2a31ccc9911ef2765985a9a21e6c79b12c257cc198b59c43c1e4c712a2725a89116662c1796711630c5693e0bd5044c8c110a6489c8d31ba6b4c198b2621e41b89b1c229c64941276318ae86aada1169a89f15a0d444c798e618ab395f2fa204598c30c72d42345a97a1963f88790e1e64893a2ba34c55cc11862d5710f70609eeb59561373f45991f13a0f23053b26a5b86987b8ae90aab89513a2cc9d8c91a260c5b9412cea38ff)
(br 78
(k 8 34 0x9a8bd276244b188f2ce304598a92721ba3f4db0ab9fa3055b16d734688b698a362798bb89a97a638a08dd1fc18a8f86a8dd55c4d4650dd1fcd88a0a62c481aab6aae344a089db0ac887987ba6262c4f9412c61c4398c704d91642879ace2f82a42a4f75747985ea6a4a83963ccf72ce9d8aeaaebc8b69352041faababe1523f44295a2763869a86e90a1824599616d1fa6d9351a232c870d51ba3dccd079889916704a08bd3dc7696751c5749a95711a584688f719a634bd9853121842494723ebe86884d0ed2f4b50b52827f822d3b1e63fc6686e8be59c9b9b32be6446097926a51cb7)
(br 79
(k 7 27 0x1aa7b862a1e5041faab96a1aa9a83755d4ec4eca099108f51c9506960c55c7b94163c688d29e657c55c6acbd31c26a769961e648859cc793b14eab9b64d4cb1e644ce386b2d65c48f8bd18650460c7996a3446489bb1e7244893b2fa51cbf95f56c36c36d3961443cb70c316a598ff)
(br 77
(k 9 38 0x166a38f734a374bd2761ee488ab1023b46d86e9522ae3889d9822da3151f16d28e9885fd5d50455d9903b5375c5cf060a8e0f29ab722f24d5b313b1ee31423ea39fa4d4768c11e6c586553b58c4ec76b0a1524d49d85599a304d38f326ead84686295d66c3f963282392b087089220c55c672b61c4988890e62045587b1ee3ccdcafa0bf90acf91f1c94d44d5392266b4a093b2d466c8f88f8962f43684d35a6382f5350fd504429950855e4288bcac219a5388d156282c588f12212aa38490e21ccb18c11ba30867c5391f22623cb59791aa1ee59aae504b198b0c24c4c297135a4ec4ec7b9b518a9a8f316a205890ed0610ab3dc4288d1822cce488799e6644898d2d6b689ca6a36aca85bdad73c9d8f33ae276c2876a622558f13509aafe428b51e6374608cd32d9b1aa234d197b0f623c4887f26e3dcda8e13625e4cc9a518e744a096135a6243986ab9e3744e44931635ab189528e6159117b14156c63d4760c31cbf8852b61ba69abe182654226e091f19a54854af223e56ca0b222642a46116362cc187ba8e23e3dc950f72cc7995f18c1faa396e2fe30cb198b31e32c359c11ba314608d53242f4ff)
(br 91
(k 6 32 0x574b1973262674b39b931230c8f93b19a204e18712f67041e87ba8e2f6354cf26e2d4be87b9323fc628698be18abc8f31a257c60935)
(br 76
(k 7 23 0x698f31aa1ee599a50f61b67687b9160854d4ae8bd244244810f76143dc768dd2b63ccc70db17a1c4458be18e5588b33e4d4b191323e5dd572822826e97f26251c9d8f702cc2698aab982be843d5d2fa6945e84a90a59c7bac2282624488dd0be5a8558ed57c2d49d8c2a7247c5394132c2ac6599230c4d4ff)
(br 83
(k 7 19 0x11f3349baae4d410e668dd4ec3544ed5d28218a9bb322dab187e935282be88993b614614ab89ba6a344cc97b2765f591048a763f5790d31356455f0be9fa1ee9ab1e276c586e8d29aa6088f9ad19a5a84397360c22d471fe26a31cdb)
(br 163
(k 5 24 0x7eb4a24423ca916659cbc8812e2304dd91f574798ed36260c3f4b52e6644c78d119236c2d57d)
(br 96
(k 4 11 0xb33cc438ed1163f4658c71922acd68ff)
(br 72
(k 6 24 0xc515d38456a72625350bd50434c4b1350a4678aea761e4d68ae9aa0bc248d11412cc408511371ee1ee9a96a2aeaf85485a9fa4ec7984b32c3dcab1572ba638ff)
(k 9 42 0x334e095b1ee22d5d2724c43841c5392823cd6d3520bc9b9b10679ba3259d0cd1672a45f0dd12c47ca0b1611a374bd0f3124688669aa0cd43cab039b1234cdb0ab6b423e3dca931e34c689ab6941aaab93b26e62c42867372694d88f32cc3f4a09570c5177654798db2a4e696d36263d6109d9eec180db5c56f3ae76c9c9b74d466b2213b23e3b55d1fa3549ab0a27221e9d84935a0bcf69670ad6744ecb33226dc56d851a260cb7870a6a6acc49410dd1c46d9b131e3cd730c32b636c38254966624378ab0bd5049d8f31aa6757f069a6a33c7b88310f3b46e82f0926ac79afa26a34c768ab5e455d5f0ab17b47ce384a8ab2a4c19792fa1c247cb31356cc644f331c654574769911a256c638668d22f49513b2824dcd695a3ccd88d2ae20bd1645f1351aa12cd698b362584d98731ac4e49a902322f68aeb0618e124db03cb2230c36da74c42b49dabe282178548db1e65acaf9913666c4c586f276bf8355352b65058f0db5f426a654a92ac8911f0a934c47cc71ee63c6a8bd9666c4af83caae1ba2b46dafa345630bb99f38217734d8b1415bc3dc89ae61bab89ad0cd0bc6d8491e631c2a45053b2ac354d1332276335a911f28223e69b4e26ec488b8cd60d5d0db6442b49aada19a4ed7f0cd4c44d41c53b59c55d790a0adac78cd9396e44ec6aac6276af8ab8f35f4272a0b0ac68a09fe11613b1e63fc894d46a8ed15633ccb04099e2b42a447d412761869a82f0a263c2193143c4d4988be2aebc866d572242346133a11ac6867a6e60cd68492ee34c26a4ed5d23e3742892a0db1a633cb88d247cd288f262674309833221ecb9b120fd47c409b30c24c4ca876ae61ec479b11662b49ab0a2aeaf8669413245749a90612c328cb1a23cc7f8ab21c2f4e282b90a2b42b48fae21c2505850d36942f4898be22655c310fd5842147305e3ccaf845996124d69891574ec2884b1a225431d311fe354b5)))))))))))))))))))))
(br 127
(k 8 41 0x1651dac99411462b2b199f143314575711436245657d1655ec196b19522b4bc98e1595bcab14329408f99e638cd3b5750c512a5645498b26250c91064539186638ed2ea33cbd1393444786e8aca720c2a193e1dac7833eb99b11167695921418e519970c6214bd96516e33c6697212658450d596042865bcb1a723b4bab0626a1562554357c0cb63d6d2ba3748f90e1733b57f1392de1c2b1b0a1612c651b0e16550d6b0952ca3844e98338215a558d1165334628c92fa6acc29732f25655b08f92a28caf89f2d65945c9d726c59c618619da358bd8cf1673b48d0cb1413b45b9b1356294479793229d8a0a6e5a458897)
(br 79
(br 163
(k 8 36 0xa31b61466191f0e21dc4c8852261467683b4f119262878b121863986e8db2543dc6307e9ee3746298208b3d4b10d51b66447b8f55e41ea2e45e89555c5893a302af81dcc11861ac588b925c4ec458c91ee25c36cf50f12c4a088d1724c4a915d12e2a43d9592441faab92616115aba959294334679312c244c499bf175214b487f2761cc4e8972d43dcae9a21fa1e43047e9ba314548b51bc575830aeafe36da50399b6b383baee19e44d8b0ba9ee62ccb815986598788fd0bd5744b8910e62744587eb5e2145486f2ee5585986dad25b8a7)
(br 101
(k 9 48 0x30c21a1e3a24587892267c374d50ed6241e63c92eab8abac21faa09a50ab93b65cd589364c1fc3550f5dc2aecf85b0ed30c9d9611326942ae76aee518d285b1465e8878cd29c14e6287ea6a1e45187694a26a4086332e14a5e93a1ba1e44586d92e26aba9611aa26cd78a75fc272294beaae4ecd69a52d65c57907e8cd55c799412c40a66aad20879b65e4fd10247caf97f226b28ba83ca6a3cd59135036cc53b46e9865dc5e89b19a584a995f2b25e4c08a5322594b48b156c47c3f50f2a6c285e9a21914d41c4f115926ab68b6af26bc2ce9a9af5f433c89b262e42a47698a2b6b486293629cba9ea2e23b49a9531ba6ecbb8d123e33e3ccb086f1ba63889ad61aa31cb134a5d431d6930a30c678a72b62a6a085e23e1aa3f50f60d5d2fa13a9a86297a174b89d337644c3c4c9a760e21583e86626ac88510c51d433831113224988771b92e457c612f212425c910c626a3c91f2c22942f460aca20cb4836c973f4b589aaee0fe146569021ba33daf0a3116ba89b14e2c4870439771b94ecdd8770521e24e8cd35e144cc8a50b2244548db14e3044c4c51535e46e96122619aae9692ca26aba8458ed26d57306504d298521454c3f50f2ac2763c4878fd1225e45c89a8f21b6624d192e0aec68b11355ac44c9313957cf795308b26c4d4a51aa7443b5772ca13b56ccd55c54d6910f29cd689a99d32e194d797d2ee43d752c212e7991f30a2acd2983282c7833c9d90f2a632274c970fa1b64e854ced2f44d5751132e44187b2f257c6a86a9a2182d78a9ad259458887aee47d57165184cf8dd0fd5045385a53b60c3f56b0dd26c374a5157584d298532433c144ed90e45cdf8a9aba15a3c8bb93a1e248887ab203c118a51aa594338ed92e15a68825dc330cc296b2c25a415d3b2827ecd79831e6694558a7126598b7)
(br 91
(k 6 36 0x15d6247e8599aa1e44597b2f2564d296b126166468639024c44ec5999265c3dd691622e456832e9d9ee4d83f4db2943dd750db24426a6d9522d443c9718a45ca195f1e62d21526e9ea30c9b877)
(br 75
(k 9 41 0x3c4268990ee2f436ced1aa1b6589830ed1ac54cab0d5614355410d22eab287e957214c88bcab217c41943165192344618fd2721dc3f495322244f50f563417a7a9121ea7b8b50398f747c43d97226564d28691ea598cf8a31ea1fcca97d2a69b87b9721354ec7a9e61572fa9c86da621a2ae8548fd2249b88fabe17c194770f73724a89a83ba72c88ed4e4ae95323e4dcd19f32e22d48b95f262272588f1624b486290a6b43f47baca6144d47b8ed1866a836cf523e5f4cf95b276594988d56541ee598c35844ecf30ed1665c8ab8f62ae5a49dab22acc19a5282bf81bc6a9132cc1ad0f14a2e4638f203592a47c7e8b918a4dca1815b3e7ac0ed5f05e15c4287f0ee2a43344b55c2d8f72343f49d97f2863b43b9871ee2ae76c239873d48f8b964c504ad86b1664d4a98530db3b48f87b28617c3dd3763c1662b66686955c588f73124ecac91f15231d810f51e630e3b6ac94336c618cb98a3b58b1810c73cc7b95a2262ae619161573cc63)
(br 89
(k 9 50 0x9c866c9ab2e66cf69e90fe77c7997909650cb3bb6b69131135d4bbaae1da26a798db5741a24093a286b483c5910ea335d304d26a36d8d044ccf2d246977244c386095d4ec344670ed26a1dcb493b1132727996a13b21eab889afe238988f130c3629d9435ec1b628d571e6378b693513b3f4b10a999e2ba9d9771862745c88910a1ecb48b11fa5e8186ba99e3346894a69421e9d93534a634448990d22449c88d1695745e8513de5ecbb931186b286482899a1bc950b913919e87b0a1fa066afe51a761fae187eb2a26a5e91737e1e6bb8379da3366ac448c130cd69a5262614b49755f43cc8797f276c583dcf51925d48b94323e5a4bb97d2ba1ee30cbd5642147693b11a33c79ac22f655ca99aa0962ee19e1cd5343cab0b2b3a3dcc78692ee3d5410ed1e6c183f49daae9b80accd0d644c678f30e6254c18770fd264569432f6354a08b5122274d28c31e44d479ad60e60cd33cf71864d86787b8f516c93)
(br 49
(k 7 26 0x898f71ea2ce45843946182c484db9e30272cb108e136b287699a5a455d311571ea34822d5715d4e55f0289c728c2b0bd1e233876a821a28f851961226c58879ba2ba3cc790c51fc1827b95626214eabafe1ee5c86fcab88f28c238549362acad)
(br 199
(k 8 42 0x3b46d8f72a636c2a4f53823443cc7ba6a1aac887897a1b658ada5fc9d8b68f517f3b57d3be2a636d650db57c4ec8788e1ec498fd226ab89a8f15c4c5941087a7267cb8931282ba84ec798cd2ea24ca9aaeb58a095b2e2374ab3061fa4a86e8a995743c1acdb0db3cca710f2821b66e8fd2762356106d89b54c5897f0f63f43c87d12a57c468d50c270c4e8b919a62cb89ad33a2acad9611a25049d9921ee36dc709b15355c87ad211f26ca0965276c38344f507b9a264d354dc4e4878d523e4ec3497d1826b4b889c90e272688dd15662c5384728257cad15717d4ec98975226bd8768f71b657c7e8dd6145d46d8fd694bb943)
(br 191
(k 9 55 0x5699e19eae823e4388b3145748930cd59133927146e53103e16c3753b0dd6344ed790f54dc2894618a3989ab222763747f0ee2b24d8bd8c13dc22c8107b936314990519ba3783b4a31d4b0860aca1ec3d47b9e60f73c5810f75d4314db0f215d28c5e9721ee7e8b68c338e47c4d5310cf2643147f35e7449b8fd0f6244399770f26045c9612ca2767985caea44c3458d0de26cb516526a3143b97b22e2f49b8bc8db4ec3f8fd1363cc3e8b5262c386193b68c3a25646d98a3d6b389daf26344d5b93226bc22d1f1eb65468c732c2276bd8fd2626acbb9133be11c9b91730ec986e8f12ea17c4ed372f23d45a99f2ee44c7e8810f2428518314a330c7e9772264c4ba8f12b4374628db1e21ba3f8772744d46d96226e0f52f46198922c6e93b16256c6d9aa1da36c950359461fc628dd2762f44d99112a5e4d09752c256c608ed2ee2743d9921ee4ec76843b8e53aae1b6a08ab941276b48bd95626e54c4c45c9b6c58ac8cf57c4dda5)
(br 66
(k 8 38 0x54cc59132761aa3cd5904d992ae8798ee6944d55b112374226ae851aea2385e8689223083c4c51a22a43c8d21ea5289c88fabac28cd08b1eecc8a98ce2728b81248b57c375650ab98a3cc489b61ea36d6908f952398334c53f42b44d4db1413f4b10f717a14a7e89111a1441486f0f2224b596916a345611351b66643d83b0e61bc8b9872c25acd29592be22c55cf12d24c47eb021fa2c49506691624ca709a99e2c43b49513b3145a88d3265ac568f52ac3dc59c8f10e36c3348b16a24455969162374c10ed1eec18988f51ba1eeae9852c245c7695f2b619c558475ecbb822c4d4f3146aba6e18a2a6548ab2c2604768c114a6945395f27433e1627b8c155d43)
(br 104
(k 8 35 0xc73cd591ba3343986f1167a8c50f55f435430c529ea4e87a8ea29c3d59108d26a5c8c993b5ac43da51354dc1869c95213955ca191f102565790f31aa29c2f8b918626ab688119aae86a8dd1242cea1b061eec587a8c72721ec438a93262e4799370ca43c8faee26a2ae798789eab887aabe1061e6498cd1ea30c951350dd3d469049aba5b45b4a35a444c28c129ea1e24e9693243d411a5184733c528dd12a50c3a87b30661c378a71925a46697a2da2a43c47a97d4e43996b2ee3544e8cd2be60c6491f2d25a8628304cf16a31c4395b15211d352b4334b496218e55961)
(br 88
(k 6 31 0x1fa348f5334548ba8c528c5e8912f660cb58b50de57c1929a9e24dc638a711322c1ea78ab61ea4d58b15626ac28ad0cf4e4354519721b64e8950f5504bb8518a921c498f3)
(br 90
(k 7 47 0x16717a50c44d5b3b25ace89af21e79c498f713a26d5732a5c4988c934a6b4a0878aa62862ae67aea1dc1baa18622829b820575132325610cf14426ca50cf4ec1dc55cad4d444c9113919a5c84e56d0a55d4488fd304694d50a317a26c2f4fd34a5f49d8f564c47c4d50f2ac5d58b0a918a604b88f55e433c7e94e2263543f5396143d89c9850c35c4408872b628c62aca2764e44dcf53cc3d46e92a60c56d69)
(br 78
(k 7 30 0xf23143d57d19274c3dd590c51dc288a72d61ea558639e61aac89690cd6043cd5b0f56944d4769721eaa08324c55849b89a9023224a87b87e98ec2828cf519a2a45c96922c1029c9a52c250456d8529443c8f8629ea32e9d87a88e2fa5489a94a26a4a863b1a2c2d2863b0a1e6408ab0be5ec568231165ac9b97764c1fa7a91a21e7882b420cf13747a87d2d2498574c31a53b4bd)
(br 74
(k 8 28 0x136988dd282614b282b47cd29372761ee488f50ee26a192a19462823d55b06e946334c51e62ae3d4a18a19ee14a63b3e23e34a7b9432623249c8f330447c3b865172324c895b1ea3f9590ab9aa374f10b9186314558c912250cb295926a3d4bd07e9b63d4628a35a437447cd526a3dc3f9690d62ba354711823d4ad030c6e8acb26a99692724dc479671021bcc72ca2e4308f31463d4930fd2d2154324db3562f454c9906607c3797714618a47c9115d0be47cb0ab633ebd86eab23cc0bc6117223e9d86ea72276c58f50ee3e86089a8dd43c768912b23cc5690e0fd43c8d)
(br 72
(k 7 29 0x7e9726a8f50b61ea3f4c50d5674d796b0fd2942e430cc50bc43ca99616b4355590f11aa4683c4c562c3dcad8c760c55c6d8d25dc3553707a9e2af851a861b63c4af9e90ce5847e98334a14cb597726e50c248890c25647b90e1533b46a88e1fc3b46d95219e1a4ad9650fe3d57b0c763443cc110f16531cab0f71aa0d6ae8638f528c5c8ed15221cbd03cd5d35569)
(br 82
(k 7 36 0x3147b8769b63348996b55c5d53134a62cc19772be22c5385e53554c305590b2224664c70cd1e44ed61135234335431351ea564930cd20431c7b0cd2b43787a9ba1fa332224dd18a33c3086d0aa5e4798f55942a45e8db08316733cac982224338ad0f25848715f1e2314878dd3242c26d9720c14d4ac89aaea6a85c86ea1e3f5850f11ea37541)
(br 92
(k 7 33 0x43c7a99f0ed264c48f355c5b4f70be60c638ad3165dc7e8ab2f65ac9d98517a1fa6a8c10a09da4d57d0ed0c931c60abe1ea23e3d4a318a45c7e96b2ee5ec7993b1bc354510c518e3d47b0ae9ee3cc9d97d0ee604608fd5a42fa7b8d559433450cd522c355370f31aa1ea7b91a18235493)
(br 76
(k 8 35 0xc719e54c769366642c87d0a20e26e87698a3d45487b1531826d854d6d4c43554110f6944ec398f53cc2a46db2a0c12826d9921ee43ca70d50d5375432ee18e5586d8f56043dca98d29dab08458f311f31c9d88d0ee5845eaca17a3d46d89898a1b6b29770dd5ec375430ea18636cd50f150455b2e1b64dc9c8c51863d476b1618b1ee6d8a72be3b4d29372b63cc468f517ac388f87a9521aa458f21524d4798419ea152368891ee204a30d50751b6354c760c3d4b28639aa2b66d9411e62acb087713928d910ac98e4e585)
(br 83
(k 6 24 0x6389899a669390cd5eced32e2a43366190e6947e9430f22b2c2866aee4ecc19410ee5a4b28f51133dc18e548c536c1b647cc71fc178f3)
(br 84
(k 7 35 0xdd304db19e17c43c9a97a1ea618ba95d614b587a8f21ee3f57d1395ec3748917547c4d43d48798a9d8679352041927a8ed1844ed830c35dc2ae9c93b5842b69cb4a18e1954115b18e10d5f0db1d4324374f12eac58789e60fd36c2f4c51eabc8628db1fa3d5310db2a63d430887ab65581366d8c555c4e4dd50c18a2ae639ba1e4309310ea3cc6f0a098e18e628f62ae3dc8b0ed1ba498ba8c31dc3d48d)
(br 109
(k 5 29 0xf313cbe99730e584891751c4c8859382654c297934a1ec158790ee324a09892b21ccad9351aa1f4378c5)
(br 194
(k 4 10 0x2b46a8792be5ec9d87730e3d4798c5)
(br 67
(k 7 42 0x1da1da6e95a4d47a851992124ba8448fa60418a298fe75c4d5df03b11c54d770d645cb595f08a68cd79130c219e4d88b55c4d5790cf4dc28c3f8f21464087b10f1cc3b5a52821ba7b86e8ea1da7e8baa8618ab08518c15945b5690f73ccc18ab)
(k 9 39 0x19e355750ed28c6e89caf6272be86e91f1aaac8898569361ba5193717c57c9a8d51391eebd9ad0f64c59d1351aa9d82b43291226a51b221122c84d4691826287e87d1da3d5a506a9863d4988de182b0864889654288c919a6289311219cf69910ea1fc989b105d154608518ed2b29a8518ae3f4b095304d3548d10f07d31c468e60f12b44dcdd2044ecbe87f08a174af9ad2ba54cc099532217c2c86198a1f5990c70dd28c3f4cd1351fc4d47a8ba0c42c84505e694b08930fa3dc7904d5395ecb896b1922a6ba98105e3d4ab0604f52ea668d550c28c564f10bd3543c46a9823f4b897d2865857907b8f5354b69435a42b418678a261ba3d4ca9312d21842f97528c37481322694b094362426ab68519ea1e27b9ad13b13b355990f62727e82b4cd15c31c668b270c1fa608e20cd55d6b13519938626ad4a6eae8304d50769aa3caf21974ecab0ed4c43d46185e1aa4d47a8e61cd2726193550c374304ad6243546eac22764e5a507a99a2887a93b16d575690bd0e226a60b922ba4d42ab2a0ed4d5816343743c4f50c93143e9a52fa3dc3f8c12765849a9692f24dd7716915956d830d50c337459cf50ad3147e85e9dac584d50f1463b87a83c4ae99e87a821461823346e8c531ccc85191a204bc9691753d43d5813164ec3f87726ac387b8629ba4e43f4c1312b28334d515a3b4639e606aa6a678f52ce74c8f8a31353b43b45e8c93146fc87b16272ba87511f146a98c893559433c62b2a26eb48b69536ac3d5411590dd4ed6102349b305890c769431dc908f98e3c88fb06146a18519fa1e6304730cf2042727b90f2ac4d45eb0e143335310f30dd2ad770ed1dd93))))))))))))))))))))))))
(br 92
(br 194
(k 8 25 0x1aa2825bcf51da2c22a6ae96d58c4e4ae9755e45e59713b67cb883d4d34d4be8a0ade2b43997112a6a4898a93227a97d1394d49b93b07aa72b1ab61924d44a8b71a63f4c715d18e4e58310f15b276b189914a584be8731e61da5044caba2dc3d93728c56ca09632bab28b18cf2da2cc1eea9ade5fc505a52f25848798b33e3cc988b28fd5744098118eb487989c9ee504b10f75fcf50cb3b46255d14e63c9b8ad1161545a8733623f44b89312a2c4428b72d21462f93a2a6322b793116e6bcc595d57c5bd7b)
(br 81
(k 9 48 0x3b5350bd23e698f71fa3cc1a66198f13a65ce7ab6272bd9831575f42886da761394d4951391a6d289a8fd57447c16a9c9865dcd695d0c3694b8866a76254288911e61ec3e85e98e25c4e98331416a3f4c31e620c76b1221e344930ed23e3f44489d31e344c98ad1266fc3e98310a18c47cb51a66587a8f32c41b6324334b5106ab8b1a1e574d295b15a25c7e89310a3dc67cd32f63f8478c48cd5fc9d97317a20c8783db1e1e6688f70c62c4c59161754e49a8f315a694bd94a0ed54cc113926a47cb18fd595754160a4489951021cc289a735a71c54d6313116c63ca990e1fa4e89534a67c63d5b2e26c43b5892ba2aebe8149160c312a6da7621e36c830f55942ae7689729454c6996362c3b49a96a1da568624db3dc3d4850489da608f30ed5ec4ecb10b160c9b15d51c3f4b704ec973b4638c13161f43688311623e69832a1e3dc7e97b1e64c865ced1533d4799472e62c4619563b671c629cb3da30c30cbbb3e344499b714a2c4419732725944a8c131227426aab97141663cd89ed6447e9f535a2ac5b87312e4c4a386db4aa185d50f14a6c420cc19ea2763d59307f1d4bb8aeae66fce29310b2196638ae92a27655841b2a3264b8ad16a3cc428f71262c65c423d9f34c20c99286272b291296d1f45894716ea0843854c3154131276a1e2263349716a6447987e92a16a4c8a099218cab9430db31255876af651c7b9d50f234c5b96510ab085e8c31b631e4b88316a33e668b2b9a644c197f2fa56cb989d0e64ec6886d9965ec9885110251c639610fa304ae90f5a41ea63ca995d34d37)
(br 88
(k 6 34 0x2f47e869ada264289c10da5043e9670ca58cea93110e30c6793b2fa1b64a9350f725c9b87a91657c688a512656c6589d11a31c9c8f3)
(br 178
(k 8 36 0x3d4b793939a3cc50cb734a2f29a8c11a55745fc7e95d6545fc98ad61e6354409355dc36d8315d0f73f58b0fd5cc4d4354fd5b41826a9262a63dcab0d326a5bd870812d434ccb0a19131566998b27654c9705bc3f98f50cb39a6286409832e644cb189a8954ecbfaf61fa4d5f50d30b54d4bd9cd2c65a47eb020d52546d87aadac4817a5bcd6a865a4d319e61c9d9315c40b534cf536219a3dc4992e694c486aaba688352ba8972722348993b1065ccc18cf1a22d4499a52f632cb39eaaf87a8fd5f455d6109a9a657cd29532fe3065d4bbac6ad8ad8972946c42c8950aa644b89e91962d26a8612ba5b5410950b721cba9692265f4b18d11b6618c7)
(br 180
(k 8 44 0x2ae5bc469a62da50d8f2ae17abbaea0b25b9130e61aab383992271c2cdab1b32ae2ac9711761c5b5951a228659d5f0f724c57cbe99316a1e47988b2262bec7b4a1536d4951c14dc3d96b3062ce5049b96b2ee6dc62afe2da36cda97f0db5f48b8cf2eec48c996d5cc2eaa9b161aa59c6d89b92a19a5aac60d15b4bcab61a65f48f9eb37e2dc179412a633c558db1a212eb198628e143355752fa56caf8a71864dcc9af613712abab227a8cb0f34ec3e8c126243c2f46d8972f62b434cf33aa344488cb28230cafaba15a5d47e9912861d4a98db5c41746d8bd12a4dcbd9d53061ecbb913322c085e8fd274408c7)
(br 101
(k 7 33 0xb321c498551e617aa98d31326940de47cb990ec48c12ee10eba9ad37e574d89d737667cc796b3724ecbe9770c65e4489daca8850973241fc31ced5041da4389919218c9d98f1fa58c9d04e9fa5b48b9712c61746494131226489ac209715d5d55730c2ea769b934a6f48b9350ba274598a910a604648c30c6504a50cd35444caf96e1da2be63b0618a2949a9b61a2354cf1911e65590f)
(br 91
(k 7 29 0x1ee272354fd21e0be9d9630d358ca387b9aa2b48799770d410fd2823b83ddc308d3f4870f75ac3f4c10b1a82d887e91334c418ab38a6fcc393b30221cde9d53d57d1b15c425d370d31fab085b4fd1e4628a51e631c3cca3af61475ec7e9361353f55f167362694afa861ec6189d)
(br 77
(k 9 36 0x1391fa19e7690f0ed5046b5952620cd3b455cd511a1eecdaba1ea9d87a86d9eec389c8fd2ba3b48794116a5387a8fd5c45f445c791522345d069aae43c4ed5d1813f41f8f326e448768ababa60866cf508b3f44686526e20c558c12ba48854d5718c3cc898ae9aa3b48795a08f10f54cdb1cc5d4668d50ba63c5698b0ee2447b861aba4b86a87eaa625c7a9410db2443dcc10bd69410e76a8e17a43d8b11f15d51c7baf61ea9d9660bd116b68911391faae93221e0e6698fd0fd6243f47b9565ac3f53b0ed20c34cad2c225c5a8c12f63f834c56aea264398fd19a62c8b9312f620c4693b21e4086a87ba822d47997b11a1faae8ad30243c850d52941393d55704290e2f5754d4244ab85d1fa3b471ccd0db2143f4a71414ec2a4698e61da568ab1ee3ccbd9890c62942cc7992e1fab08c11063087a8cd1aa34a6d8f72c23b54310f28e2c66d9351e61da3549714a5ec44c8d10618cc908fb12262c887991a2827a93b1574d436c7993764c244c11412c6dc8644bd6042ba6699213536d0f07f5ec4195b16a10e6192a16134cae95321e4984e57526a43ceb8a518a2646089112e12e6a84bb92234898c5ac24c43193b3625ecae97d09922d5f0571da4d49d0b32c6c18528971ec1e44a93528260c3d963131334599370bd3f4c7)
(br 85
(k 7 43 0x10e584c99d335e5e49b9913621dad291336e78ce397d32e7549897138262454d5f0fd36ac38b691a282ca87692628ec196b26a4eccf8768cd1ee1fa69aba1eabd86d8b78db2f64dc4994134d5b13b0db34cc10f52be4b85b4cd1b6a18f306dada1fac486d9ee3ccb096b2ba4ec9bb0219a44c7b8ed1e6568b690f30c1134e4f5344b987b)
(br 73
(k 7 28 0xed282354d2b2a6255d0f723456c184329dab687e9b118c2ae76ae21ee598598ae157574d1043a1e3d57d0f51da3cd8716308b3b46a8b332251cb087a9223c8ae9632825b44ab1621e33c5eb261e63b47d0f53243d4798c31da1fa28887a8219e5b48d0ed5843dd470f55f43dc370f762c4c8a50fa1063187e9522f83d51f50c3d4879531da4b8b5868986398898b19eaaf864844ca90be678fe1532f4618619dac087b0ed31cc189d)
(br 75
(k 8 32 0x1ea2de1ccd510e44cbf8a918a17cb193b2a63b44e49a8ed2e229cea986262d88768f35f43dd0f07aa6a5b4ae87d13a54c878ed6241473d4d31eecf9aa574c48ad11658c9d89d16a43cb899322e2a49a8a72fa54c898ed1dc3dc8301c74e56f3d4d356c2ea698b513a3042e88514e33445abe23e3dccf8c316a1649c9953625c4be91714e204ad8a910e44ca1a821751134d4649a63f85e94123e1ee488f3186354d895f2a6584768b52644d4a50c31921dc2e87f31e2b47b9536042da768f616cc18c7)
(k 9 35 0x3b47e8bd43c5985998e166204f71163cca386287a9dac49b12623f4a90b31fa3d4c30ed1e62e85a91f7147545105ea72d68d50ca2c62f495069ada3b42e8c75041eeb6b4a1da19e36c898f35d56119111a1ec2e94134a194b090a21e9d8b3854a825841e8ab9861f4a38cd1fa354328d1302ae86d8b50b3b2244cd89eaaf8468d51b66448f9927a8ed1525fc629732e2174c187b9b61ec3d4f314762cd285aa8221e505b113928243c9887d0f26e4799812a6cb8b68b51fa3cc5055d2143348987e9eebb8a3af622e1ee598e630c54cc706da8e354d10ed1b654d350b69ee4d422c768fd21c8987eaba07a3f4878f71e434c730d330c3f98318e488ae8f74ec36c9a98f2bea194e07b1e61dc7a9525c49a88988d34c2a49a9b12623f4c316d5ac36cc48f558c1b68f98e28efa9ad0a95044d476aee16d33c798db5843d4d15f43020f25e53523c9b9390a9ada4d4a09811526788b8e633e4a8d12620953555d03c91e334fd2e64ec3e87b10e43c7683b5670d51b4c38952e64dc4893b1fa5f43295d26229c3d8d130c6395a032a6aab93b08d5744ec630db1fc29c9dafa1da568ae90a1b6af9821b63cca09611aa2141798f2c643c7e8f50cf22cc1ab60ed22c6a8db21e3dc7e94a0da1ea9a8649fa5dc504ad07a15b3d44a9aa33e4d49b9312b63cc628c707ac381e8c31943cc3ccc71aa539b1147272bd85b4f50ae5749890f1165047f1532ce44d5f0d89ead282046383d5b4b5a861f42cc8d0f620cb98a51da0735b4b509a9b62f93b06d9ea17c0a86514e50c618f718e4885a97d34a30cc115d10e1ee598a09b629c4887d0fe1748990a1920da76ac21923558326421e6d8638a53b4a08b50c93349d))))))))))))
(br 91
(br 77
(k 8 38 0x3f4669831ee1c2ac97f30e29c5698915d4ec31c910854d41ba6398626a64861cc75e431c710dd21c378a09ea3cc9b83dcfd26a3d4418c922e4dcdf8c70ee5d4c191f33a3cca31971ee22e6e863b0e4dc9302f4e128c3dcdb3061dc9a9371ac54c4d47a94623e6384a99a312c09370fd21e17c3791207a4d4a50cd0de4789db0e13543cbd0633247988f9264e84d479ab254cc107aade16cd19db0910b6b19350c20fc6283733a28c5698114a32ca99371e622c648a0a1e31c970dd2a63d4b510f09758c7b9590975c4608cd1925885049c9ee0ea1aca32c2314798b116624c8b82307e4dc5688f23e2c64b93116a1dc8d11f2ba3f430d8718ebd831d953825a4d98a70d62641f8c330e75ca9877192314438c122e2c4498f3146385430f50c75755f2deb49ea5d411b3a2acf39d530268c479af0f5244388ad13219e609d13122c45bc7316a2ba9d87923e0fca195f32e294629b32a61dc648c31263cd47)
(br 75
(k 8 35 0x2cc598733162942faa6254fd1e63d45bcd898d2bab18a98fd2c6575850fd0fd32c7b8f21c436c6483d26454cad1351fabe87a8cb2262ac7b1521eac48ac9632c4334a08fd1aa54c3987114a2263e8a90f6624588ac8ba1aa56862cd32ac36c798f260c6b07a9a63cc8d08f88734c2fa8e2820f26a8fd28e2b4588c914a2349d0acac647ca316913b3f4c105bd6927274c119891a260c4187b16223c1b8a33926cc9d96d3024d4b39ea0fe62c418c10f66da861aa344930731ea1565188332a644c08b11c55b45bd852d25f4ba91312675cd999d30631cc48f3286c382cc7b9873f5610d31aa9b83096310e594e88b126a6147e9872ba22c898c112659ca991f18eaf83f4518d530a4d4ac89322622cf50a358cc3054d0f16f5744c8c12b26d8c731428cb5)
(br 81
(k 9 44 0x4d447cbf8cf4ece195315321ecb9b115331c3141dcd321e13c3898d5041ea4ab121ea1faa98c52441faa09521413724c43f97d0f65dcc51e624c4486b1a6604249591e4cb8f7504ca85fcdfa82b3891306224419130d31ac169df31a5f4ce84592a2fe9d87a8d26043a9350f25642b8f31824c8385cf2721eaac8791225e49ab2219e15234cb89ea20c3629c9661ba4a8c52623cc8d1392b2504b11652b20a29a97d1cf5049894a10f254315651413d441898b221dc639791e6304688b12b24d4c90cf17d3d47987ea1eba82a6b198a31c1a4c1163644528b126222c798891ea2346693a0b2a8260c4e9750e6b196a0f536c8793b2fa3444e5590db1c2ae89884e276bc87ea6a6fcce8c130c62c54d730c2a825e88786e9ee645650b3186bb861ba6112b68c714160c4ec5f1833344988311a30ace8649ea3ccba9671a64c587062aba43c6895613b3744ed7f10f60cc688d1e617c609170d274cdf8d318e24c599e517a59c8f9752f256467ac209d8f262975153614648f511f244608ab16a0a734ccf1a2b486789c9752c2ac8c7186bd83245f1b637461a8615d26a6797b4dc34d47)
(br 163
(k 7 39 0xd31ba3f4439752035f454cf68fe1a6389813122fa4c8cea6e2da42861ace0dcc987d5bc5a4cf16f254d98c9a2660c2eeb6b162b23ddaf32e12a549cb2fe7a8255691868f8a09062743cc5f0e11e45a47e98b5cc0cd30c2d9af12233c6e8b497a1cc4a8d138e6995f2621ec6a99932e1eec587923e20cb089d30617cb508fb264987a9621aa3f4c10d52946293b)
(br 191
(k 7 37 0x43c6e87ea826cc7a848ad61ba4c88d3be2c443c9534a594374c109c9ee668aeb121ba6885cd415c42d66eaee5f4ce87a86e982324468d55644e46795a1165a8488b55a443c54cd55d43745f16f6ac204678ee1c23795f15932c384c30fd3149b8f32f62ca5653b)
(br 70
(k 8 41 0x2de574b98408349a64a86e8aa12a2e86aada214268730dd272568b7a8614334ca70f76243d4564815e454c43cf72dac386e8f51a24988986a9eeb487a8ee21e54ca1a82166c1834d3928250c254b1ade344b499319a1f4419732765ad670f71c41a21cc8b95a0d1374811bc1a2354f52440fe0dc608c934c398ad23c12a1ba1564797a44c6785690a1a2354912d245c2b87134c1cc2b0fd1dc3e9731064ec5f11709897a7a85e8aa4c84d4f52a41ba6988f2626244893522e438aea6e1a75642a49b9babe8624f527221c4a8772f6264548732fa5a82b4dd1e43747b05a92a3f4879352da6aca0913152344c314a5843d4f30f7274588c5)
(br 78
(k 7 34 0x37453931196ae8a90e144c5747b90a4d45bcc913b23c1226a97a2821aa3855d3163245eac622c1eeb693565c5757914126ac889d8c75f41baa097929427657d3556417a7b90e14e384cd070aba334d983d3861c4569890fe58c4399723e244ea9593225f56906499d14e1acc39892625bd5d5ec1c28f95f59c32c98b022d4276668879fa6183dcaca6a589430dd23e5a45a9ea16f574c10709861c264ccb17c9b8f3)
(br 76
(k 8 40 0x43c4e44d59754c4d436cfd57457cab0712bec38aead658cb2a82167019cb116254df96b35618ec18ab0bd7bcc095f31643c9a99d34ab789a8698513d5431963cc3cc8798a28647c7aab21e62cc9a88534a594eb95f32644c8787d1fabb8694349a62a4639912440a26990f23c18e3dcc386b36662c449a7116a09910ea674bb93b12620cc68cb0cb2a4a19391e6ca84eca19ba3c8a98798dd0ccc90be8fd3d457c552ba3ccad02104f21c6e8731875f4c19e939e4d4da869b120f4428c52765cc8f83b12a1d4609170f220c488c715632c798a521e5a87b8d32be1ea2a8911353f4878ae22610250cd35ec29c1bac683f03e5f43a857356694db8a70d26ec3896b26a7a95922643cc316516f614a1ac20c71411dcdd17c504798fd4dc43cb1)
(br 96
(k 5 17 0x3f4954e4254852f65aca187b96a57c488c526e22c898cf152294618f3)
(br 90
(k 7 27 0x1aa5d4548dd2e2b691f36e58c6787916f59487a821eabe8e10f70793f4ad17517ac087eb4a2eaaf87a8cf5e4385351353440a73d5393349d8f51862ac4d4ad18e15639866bce1d43c87b11f1dcf487d31264c3f9675bc538e150c3f4ba891112355690e13142debaa6e226c186e9355ec0f7594dd5843d4f3)
(br 155
(k 6 37 0xdd1ea39eba89340677c559c11162de118c70e63cc54cc5b02382674873660815d4cb935396b896136a5e4598acafa3143c85eae61ecc487995230c378a527660c2cc7d10661c5897b)
(br 88
(k 5 19 0xfd3929a86595a2549d8d115247cb49812da3345057110221c648678d53d4be8f3)
(br 72
(k 7 50 0x4a902a99ea2b4ea9bf35e68cd98a732a5ac2b9830e61c4c491331a3844c59930a47d411653565dd350d324c1353d4bd1c2bc8a09061eeb487aae62a62b4a51ad694504b18fa2266587b18e58428270aba2d6ce89a9a23cc2f43d56f1a259c14591366a187a96f2ba73cb98a510260c318930ae22c8987d34aaf89aaf64ec0a2c8ab213c0f52f4ba8c719e3443d2a43f4c30d51e43ccc5)
(br 74
(k 9 49 0x2d9972be80c7b8593027b4ee9a50ea50c9a9310a66bcd31920ac1685114a674384cd1fc3d87a9521e49d8698f5262b58574ad1923745d1752822ea9a93b286144930791fa334baad211f34c898f517ac98538931ea30c570cd1523e8ae8c29ba355891750dd1faa093527650c34ca921443ca08f52de1f4384690f621e2d8630ae2945a5430de21e5989e2824ecb98a51ea17316d5f23e1ea44c5f0f6558504fd0cd4ecee87eb0a60429c5d13b1345756b286644648a536657cc4ac211231c3750f05d5a4ae9895940cca085e8cd2ea429131524d40cc2d0ba0f63a8b48d21a62789316f59c418ad31230c5290e15a1aaae9a21fa6ccd285114a2acee99d31265c278cd2be4d49d863a862ba68844cf759444c7b8c60f72ac870f51242cc638fa1fa375930492148b0b31a62ba708f51523883dd3b0d33d57b05ea72272ae8eeaca4ec418ab0f65ccb097714a1e43e84d0e2614349750ae31d590499fa4d45e9590925c4989750de1dc27965314214f3)
(k 9 34 0xd154cf50c93f4335631b91929d844b0615622d730f75ac574e10c96544e46f0bba76be81ea354893343c96b634d58539391ba44cbe8ee1ee324830891ecc4850cbd11644cb19392fa374c6a8217a224b89b539a63489a6a31c1ac4288924c3884d053a6a1667a97d0e2694b09891a232e9d9432f65483d5411c24d423c498873f4ce864ab2282b883cb1a60c6255f2f62829db0a26a1b67e96930c1aa9a8e11351ea648ac9ba2ea5987d33a5ec6186393950c3f5690cd4ec5ec6eae211f384870f218ebe9412b408b4e43c8dd2825685306e18e4d4a911f2826d8acafa152b088f9a218ebd9711134ec31d5f2ca21ca1ace3cc31cc521eb98aeb02584ee99738675cb199526263458cf53666243d55f1752c6c18b1ada282b386dad21ba6697d34a30c29ca99355944c4a0ad617a6899d1690c70f2afa863123353b13b5ec3d4f318ac389a85e9353f4b899d34a5f49883f4c7504ba87098a18ec489aa861c43f4a711e5ec568f31863d4a5)))))))))))))))
(br 194
(br 78
(k 9 32 0x4e4d28d52624eca097d13556456432d5b2acea87baba3cc10a7e9352fa14e2c89310f2ac9b9891323cc36c730ad2c6ae9461ee3b43dc976043f4788f726a6485e8c9186146659af3aa6c4c697d3663ccac99112eb08b789d9fa5f4a094a15326a878d508a5bc4c8f50fd25cc5504c199f2b625c4789a98a22c6b56715d2f4bc937366654504ae9926044d4a51621dac88ad9ab58c23ea08ed1e64dd6b2fa564574898f35a428cad31c6449d9531ee3c45897d3aa29c5998d1163cce6937262504ae95214630c4e4c72c232430c9b3aa4dc2a6709973665acbb9dd22e0f4c38d5226564a08a705a62887b1a10f32d8f0fd62c5f4a53742ce7256d30e62cc89970e644cd298d33a6ccb18f2a760f54ed7d14a2c45b4fd26a3c42da87ab223e3f581047aa6c78674c75ac9bb260f52b2b189a96d07a374be98331247cc757c312ae88f18a1025e83855d5a44c4adb222a64e5810e1324af857da50dd5058d0db2b659c8709d95d354971696b44c5b31532c425cf515f65c1e9591e64d47892a2a64d44d53916d374989a51ee5044b95f2fa5a8b78fd0f53757b)
(br 180
(k 7 22 0x34c569371b61956dcfd33a0db3f55d2b21533f4e1087ab654c811532763f56b1530a99fa6aac22b61313555d15b63dc10f5098b1ea9ada2623f456d4165c3f4a0afa0e633c7e96a13b574c89b12da3855f0fd0fd574c696d6945cc3d4ae8c5226634659b12f257cd6aa667d6f0951fa2b4798911e25644dcb131c36c3855333e5fcd29596044ed7b)
(br 178
(k 8 31 0x264dd31a5e4de8a51564eca095d13b2b6bd9830db1633d4c51631b934c6d931282cb8a095931c4e4cb8f57145e47a9961ea3f57d17d4d42c47a97f7345749cb122ba5edd11e61fa4d4be9416b4504649b91ea6359d2e22f258c4e47e9b956cbe97b33a6bc538f3282d88b995b1aa4c4c688536e60c7994163c375611631633d4654fd3326fc618b1b0e3ccc595d2d660cbb96133a5ecbe9135bc0fd54cdf98733233c6e9b739e5f4b09132ee63cc4adec895f)
(br 199
(k 8 53 0xb79631ea3f45d5a311f2de2deb3b7a2dee29cb1417641eaa0bca21ebb8299ee16f4d4c9173366d38a516328c9b8babaa7a4505d10b52824a87e935704755c732a2dad49712763aa5b4b1971262c38e49b31464c45d56312a5c49d96b32a4dc58d8770c3b4b68cb3422549894129c708b1afe13943d9b16d17156c789316046c4878d5382dd832d752724dca089c941625ad1a9175504c08baa6ac987a8599ee28cc385f23e2726d9a9139754e58bab6a71cb893b26255862476aea1a64a88f39664ce09a92e2324709b52624dceabba1913f5610a99fa504dd0baada5047e9393ca276b0b1a16134ca0b5e13543ca09730f1262ea9a93ba4dcb7b16336276a0b4a0fd5bc9ab7e2ea0ae9ca213161a4b89bd352214b58ed27682c3c9973aa47cb09311e2bc8879b33aa73c6e98d38e78ce08e135224c479672fe6ecc596357c3dd831351393f4bc9bf2ee66c69b3e26a5e5b70fd674be8f3)
(br 176
(k 7 25 0x3b49d8c4b0625ce493718b5bcd983ca723564ec3f4a337447c5757f2dec686cc70a3ec3832cfd1b661cba9a5272c0854cfd16f504a5065a762b68fbaa0fd13b3755d6542827693b33c4ecf315b192bd81e4c508faba7eafa1fac887e96a282624d09b52d65c46d5873266ccc18c92fa354b1ada0dd3dc50567264af959)
(br 75
(k 8 31 0x1735749d9630899b6575530d566cca8618d316336c9db122e6b88878c49a65cc5d13b2a6c986a84a9da36cc715315361dab09a97a3f434d3927628c498d214e5bd8310f2763d4a90a31414e43dd671164ecb88f15fc3f4768519ea4ec871412764e5970d593b43cb78c71ea24da707baba3f49c8ed2b44e49d8768f74d47a8f132e4dcd6b0217f4ec9c9355f45bc8954127615d4c5630fd4e43b5d50fd1dabe87a91626a3d4d309da1e549962ba79838eada1e34cc993926a3d4b896f2fa29d9d0f50d558caeab22a62c6768a99ee69ccb8beab224c5051f0de354568f31e24dca51392a61aa7b9410d3564b11a713531c6255d26e2de698acafa276c399d306af8a998b1324e4b38a9996604bc99b34e6acc198716d574d299d2be15d3dd5916f3cc7ab1a1aa28cb5)
(br 81
(k 9 37 0x2da5053130e7aab643c9aafe13143dd517569c4e4e9b022c6f189cb8a2ea58cf71c964c505950fd2942fe9c9871c264c398c70a2294e2b1a4ec4e498af221e1fabab360bd4d49d9d13b2894c49b7386654d08272ee384cd9c562c58d8337e272276b1b3e2765049ab4a4dcbe85d56d1fa694505d913b44c4ed891a64e41fa9d9395f42a862b9a4dcca8f75743125d50f26a21ec999138e65cc18e134a26eb1b9e10f36c8f8f617514156da515a65c9a9891e24a81e2c49b9382714d69dd3625cd4114a65cc998b1fa2b69d97d0f63dd9d15b1a6bd8698f71ea254cf9a514a1ecc886d8ca5dc708639cd314b197d56443c56d6317f4dc5993b2f26fcc597b13556458ca51754c45ed9d39e2f67b97d1132faae8a083f9923985d50f17558cae90a1fa0e2be99b14a5d49a9592625b4d899335a73cc59816942fa9c937191504c710f23e3d88fb064d8725c12766947e99532660c3b5891392c61eca90ba0c52147315d6745fcc48fd25462cb1b2e2723f5990f773c744649a52c66385fcc518e65c9b139644704b6b022eebd84ece110a5b4de8cf18e54ccc99356410a67a6e0595758d0fd294dd0f52dab887e8c49da4d4ba89d8ae9dabf89db2e12a194911396b43b5911392c4ac8708f12e63487bb0610f54d8b08f64c43ca51354dc3d97b1ea5c4ab0d32821a69c89c95b58c505a50f62826e93b26e5f4c197b37e1ccb51412fe4c44a99d31664c5598915d33c658ed2f64ec2bab6ab219e505a516365c5fd871631fa3b5910f51632fa314cf30c2558d0fd29419e5ea6a1b658cb11632d45b5712644e4f3)
(br 191
(k 6 26 0x564f52e69a9312821faae8cb9813b42a4691411c265c9a98a2b2c18b1b622dab887bb3e18ace843c9aaa6c489aa6e5ecd28cb14156c3dd770ae9dabe8d0abe4ec799ab)
(br 190
(k 6 33 0x67c56a0d35e4c4ec97931665cd99633925ecb598332626c538b326e3dc7a87aab232e9d8b515957cb88ac962282d89b91e66b4ce935)
(br 201
(k 7 30 0x8787b9eaa993b1da272cd91f28218e62454cc493b3b4694d33565e455aba2e65adbf087a822acc0975356282a993561c565831635c433c9b38e29c3d48b99643c10e65bd21ea58865c162dad48e12ba5e445cab163634d88dd30ea98a9b7e5cc3759f2263ccc198b26e6956f05d2ea1aaac8ed39e65cd69dd2e22c4d99313562729a8f56744ed7b)
(br 90
(k 7 26 0x26a898ba9ea26a7091f16f3dc3f53115b65c87aa6504498899ea21e5984cb0e3dcb5ace1ee4d59b1311e23b4b59b1126ca88f93962c226a99362deaf8a0b3e754db831d3958c5057109caea4c4951393cc9d89c9632ded29832f62823f4dd)
(br 77
(k 8 39 0x11f26a8f95f2621fa4a8873d40287a91e4dc5acd3b027444d4631410fd3d5b511323ee383f4f538e3145696d366282ea9b526e358769411ea5389a8f52cc504e10b6aa6505c1139282ca8899413544e4a0b7e1754d47eb1a26a4e5790db302ae8a0b4a3741394d4db62c4e4aeb362824d5d70b5a826b4bcb3a23e2a47a91735e7ac9898d3166cccb96310a57cd688f36a61cc899b3ae5c4c093567c4d53b16f2c67b8adaf61aa4d458cf11ea5ec9d8f7564384bc93726218ea08dd1ee52843cf11353dc5497b1924c4b694114a588b7b062de32cf3)
(br 76
(k 7 34 0x2a65bc3f4bd0f523c678a0b221ea4887eb52282ce8a0b2e3cc3198110a282598ae94e26ec69b326a60c67d5919d33e3dc5390e19e354988911fa3d5d505e91f15a9c9626c4b88ad91f2621e5069b11aa56563135163565a50f526a6ec9babe1593d49a8a097a374c515d35633cd88c31625c46d864a6a6587a88f8c75657b078ab25288f9673b45053b)
(br 195
(k 7 36 0x4d4ba8fd13956c328833020d3384ad1753d44c4a09ee282e383c4d4aead38a0b7623eeb87e96213943dcd15b4dc5059f0f74ec5d434d3529c0d370541276ce8698e17544d498941166734a513b1753d44ec9323e67cd8b1a0f52eaad9ab26e3dcb7b4a26e4eca09ba2eacb84e4bd6cc59cb58a72f2b18a08fd6541351faa98a75d59109a9265045e5bf322374559956b4504b5ada1ea7981794d58154d5f0adababd971)
(br 202
(k 6 35 0x3d47b9b939260cd484999e18e4888b3a22b659dd515329c799370ca7344e59116d65c54d8b1412cc44dbd0f523cd98ed1394ecb18a9ad62b6bd9ad26a2764d5591532b2c08a51355e4b89b1)
(k 9 46 0x69a1e0ed3554126e6fc30dc3137754565b32723d4324fd10f08baceb79ab3d26d4df9c71c2c88f30c715ac18d594165c5659d10f56c34cdb1591ea5889c8aea82644d498930670d9f0f70fd1532727a9a631ccb89c977674e88bb99775423c7aa6e0915bd7307760c799560f7244cb8ba9fa3d47099f2de3cd8b10f0b79ea698e133e5747685b2b63248710f11f5bccf9ab32e3b4575315e43f49aae22b65644d4931ea54ccb15d1ee204768588f72ac7a83f4d30c331d6f15d1dae2858b3a2de2c59f0f5754bc863a6ecc832d752622dea0b621fa4e4bc9412626c4e39713aa3b4d99733566743555d16f4dc7987ab3ec687e95938644cd78c333e3c4ae86d98e3d4734ed6042724991f262504c48f31593d467db31535c43d5a90f612641999079634b99833863b4658db10e2c5c14d4912f4db8708be18e2e8290a621c348c507a18cbc937366106678510ca1535bc439563cc2628792617ae087bbae26a5d59710f0d55659d0f775447d990cf1ea4082b55360421e6796f1ea5885bd756c46acac91367c47cfd07095a2c44395916f3d55b15b0f5504a99961ea21e788e10e63cc9895d0f12cc851755c48b1eb2b22eab79a92da6c43d4acab65cc60cdb10e18e658ed21eb188783dd750855b4c499939632435ade47c3d5311636dc3849515362cc199b1e6504624e486d9daae99d1fa53876876b3e1cc5756f19f3dcd584d1923f5a509ba6a186788c526258c798cb1ea3b4a094a1ea3f4769bf0cb1a66d9d7159574c591f34a60cb399f57c3f47a84d59b564c4af64ec2deba855af22ea3d5390e16245d46398a26eb589b9da60cb891f07b9fa989b733621ed2867b3e4ec4ec950ed0ca33d5d1770d293b5750f504574f315d5eca90cf15230c6d8a99563d22556f18329c7688715d43c2ada913963412aacaf62bae88a099209babaad9596743c59116f60433cacb4a282b58acabe2ee9d971362294dd))))))))))))))))
(br 178
(br 175
(k 8 53 0x1ea354b8ade3aecb85d09e1e41acc90ae20476d8f1755a429ccf169664fa85eb3a18c50c7e9562d2488d493223ec397716f30ec582f4fd3142f46789b0c2664b68692d215c628d5192468a18b5344234b492e1bab086ebaa19ad58930a72c46057915732cd30db5fc6647eb121eaf59130899b69d86dbee1b63349c8b5294235a52e62a6ad8baa1e21eb389a9390fa344bc93135a62cb38ab3465ccc696934a5bd7d1431673749a98e1573d57b0c51ba608ab8dd0dd6ecb39352142ac8b0ab5743d583)
(br 97
(k 8 38 0x30e5d46a9bb3c65e4b597735e5c46d826a7a9125a48997a699ab0f52d43f4c51392cc34d671a55645645ab1612a529875bcb9869afa504c486eac256c25d7f0a732c4993b030a72374bb8db0c69eab798958c2e26a56f0bd254bf96b262625810d32821029a8a714a678a19353561d47e86eace23ec397316f62c36d311575f4bb85a9922b6a08c8b7612e5285a96632c9d97f34a0f4b18b1264374699a204baae276c394147ccd93535619c4e46e96333c34d310c39a6c596128c06aa861cc4b9413d65f49a85734cc88993ca4ec658b122e2ccb997f37629c459593d4ab13b75447c504db31c23c9108f30455cd99970e65c46e93b2826950f0db2ce28c4888f2d25d4bc88b5745bc37557276276d7869b765e5009810f2754b19ab10662cd68952862de5589aaee43cb89871222c4379731665f4ba95d192584988c12d231d7b)
(br 196
(k 7 37 0x3b644d571ee33a3dd991b95fcbd9932e217c3ccb896a1e6c387a99605d4e5b306a9ee53844cd326cea858ab61fc4090f1131626d8ab1131fab48cc9a91faba8ad8f730e32dbb07ea725bc879695f42267998e286c58ba93158c56d8309a91a3146d92a2763541c4db2d2ae85587a80e9fa2d44aa72204b89170f550cdd0bf98f18743d5b2ea50da52c22c625cd88952d25d4be9a564407a7a97f15d1ea33c7e9ba2cead8972d258581)
(br 96
(k 7 33 0x43d3b2863dc46843aea2947986f22e17f36c650d55cc3ccc5087a76be89ab1e31c4eda52ee1e66887ba721aa4a82ac799ee5a83ccd55ec31c798fd17a3345294e11731e7e8b55c42866dac20fd36ca30b7ada0d634d4332643cb395d3565fc47d3b3a65ac5a9ba2de458345350c916a798a7162224cf13958c5fc55ccf56c13b3f4a99b658c6e99614335569)
(br 81
(k 9 39 0x58d532d2184a085eab611e2f8711355c4c89d533265442917067bb617f3f5633065cc63d710574c43088316947ccc99536c47c7309d9ea35a635392c65a4d113936e1e4c88fd31ae38b487eac6c58b497d2f258cc6ab22c664cab9532b25b49a9921b62e67e8d157417f505632766fc3f5950975b4529d5316564c6b4a06f19e63c8f8f336c52b021a2448ab93b2b217cb49a52ea60ca99730f64c4cd0c193561c4ba0732e302ad88738e204b388331a1fab691f15d3446789daae4c4ac88919a63d0f18b1e654c3c82ae679a69a9411fa4ecbf95d21e45866cab9a6bd8648f35dc3d48f8a0b1a1a6bd92a1e66385e9590794e4628d30c5504449ba0d65cc374f53326943987ab165644d55d0dd13c43d3b22e3cc3d4c518e1b6272c79fa2ba1027eb2a1e62b83d46110a3cc690f32824ec7eb2211f36c9ab06192282b69350fd314d293111a45c7998b5fc3f47a8f30d2224419630ce74c58d1f25c234a08dd63417a6d92217a3d4b10c08dd1067a8f322c3f4358970aa4d4a50f513b3757b2641a66d8c721e33cab0798cf2c65fc3b89b0ae5d4c69ad31654d390f34ec7e8899814d4b9879953282598c926225c3998314a43cb505397a3744c95712a5e56117f21e55c314dd2c2664eb88b322344ae9592ce45ce999316a44c5cc6299e5dc8f9311562946399623e3244e4c787b3165a4db3062d45597b2ce6ac988dd2e631d43)
(br 76
(k 9 34 0x1a53aa988b32f4a098717b1fab1867b6e0469ea59b321aaae85e87a1e662c9315d163214dd0f507a2c4ae8dd0f72f4a70d528230eae9561a53747aae21ea3f4b38bd21e628504f51161b4bd85f18e24c988830f537481089b0ead93b0b19b622e5646d9a656c638f325c3dc698f31a53d46787e98a1342e87f07606a3d41e97a214b388985725c574ab0bd3749d95b3243542ccbd122324c995b22e31d7713904a91f3d5531ba1ea67887b161925587e8dd21454c972ba4ecd295b2f63ccbbb0207bb22699530f5504d28c51e62ac2155b1395ec23d430bd1f436df72e636250c971413749885f63c54c649390649a66d87311e24462895126504ae97323e5dcad8d789158c5883dc7a88126cdd21c2cc2e8dd0fe4ec7942e92e094558b794362c1349b0556442445985521c645812b22e26c59d0f57344ed7b2b64e59509113514332a7e95931c79b060c21ea47cb30f52546395d16d58c4d47aae21a6bb89a8ba1eab585e9ba26259d8f0d497a3758111f30e374b1b7617a1845981933c564588cf0ae8fd354bb89131c2eb323cc374ac9435ec6ec9c94326263da516f0b13d46e9561ea1ee3b88d60c3cc59b2ac6850cdd1d736cb889b22e33c988f50d663c9d88718a3cc36c3dd8f10e4b94a19e0f5302634d78812f4129a61b6598b115b5cc31436cd318e3cc9715d62c559a51ed60c98959276be855ca09433d4c69d527643cbb8850973245284ab261fc62869b7660c3dcc715361c204730db6043f43d0c556c34d7b16f5742f8dd6ac2f417a9c9ea254e683d11a31cca9ed31a1cc5b4f30ea156be84da6a7dc488a50be18eb993b3064c48785987917a6a8b112e5a86a8b50f71664bafe1662d41f4f30d3574cb13b1ab50d61)
(br 213
(k 8 38 0x34cf509736c628f33d25ccb494128617a7e87b26a6d8d532a282b484bb8a1eea18ab89e2d479862d39634df9661fa31455c7b97a528b49731b362dc70fd31a39664cbd2f25cd711631a63547984f3241d4b88e636658c9c9af0e65c4d6afe2ae322bfa7607b92e7a8d121e668668d331634455d9135abe83165bcfd504bfb4a14a3f49aab626a5bc3f97d1a64e4a189318a504d69a53165cc8986a8f332cadb3a1a65fc35469b1edd85e8ba8a0ae22aeb79c72265cc419b90f66ecee9bf14a19a399ea4ec3157f10a24c1f95b0e24a865cc78c52e61cc679b631e79baa0fd43c3dd7f11363d8708f13933cbe90f31656d7b0d51e6bb8c787e8599eaa98cf2ee1a4c391312632cadb020b7a1e2ea6295725cc087b9a6634449911262d465ac22c619a3998e2864ec3d8db37450c3f4db1ba234c3b062ae5fd5d)
(br 199
(k 8 29 0x4e43549c9fa50c9a8dd4e4b394338e54cd796115376c2d4539ba36ac587a99658cd31395e4286b79992dac883753926ac08a9931286286b79636dc4d47a8c899350c6e9561ea316b190f11a76c9893519a44c2d9bb2a6374c5272baaa6262c89ea35aa198b2e658c675411350f54e5bb30616af482a8e23d22c58d0b6374295812c243dcd1571ba50c6d8c92fe60cc88cb2c6688374d33222acba9bb3062727b8cf39a4c4658d126aea8b38db3766b42798b28224cc8834d913dcb18c53aa5844290f2542aef685a9ea4d57d0ab11f3d42c4cf56c2862de9aaae56cf310f2a61b69c87ba82136355610b53746693123e56c79b0e2ea55c5dcf722656d7b03f4d328656c6e9b644c6787a4d3154ea98311a334988952f64d46898d1e633a7bb4a1313d569)
(br 110
(k 6 17 0x698cf16336c358f533c6d9d51631a4528c72f45bccab4a18e1b67eb2223431c21cbd1ee55834cbd18ec084d8ab2b2ad852996282ae8a0afe31424cc9)
(br 200
(k 8 29 0xa0b5a4d56f0d3286c98f6b025a42a672cbd3daba8bb86d8fe61d990db0a0b268fbae5643f4cd16f282ce836ccd294282334fd23e294ce83d4d3234ac869226da836d0f27680cf696911f505dd0989ea65845c8f9ea4589a9e633aca8784648529222c4f519a678da9312b25b43cd432ac74c4d4d30d333c1948d2e632c459b53aa774529b313543cdd9952ee7b49dae21ea43c679a219ead862c9da1e1fa50d6f143604d69951e633ce6b4a19a19a3f4db1a2be855cf535256c499ad2e6604429693967b4ca96328243c7992a1b64ec7b93111a5accb9713da5a4dd9632fa62cd291f2827344a8cf5fc0f23ccd50db3f4ad9632ee654b498e17a1bc6a87935a74cc39e119656d61)
(br 82
(k 7 20 0x7e9ee25c5e8c92b256c3f43dc9b31c25c7f0d55dc1b67e996272bc8328ab9ea4086889b21c22e5fc7a9833f4c50c716a3f57d0fd1aab187a9711e6ca89c89760436c3c97d2e2668bf8bf9025c48b9770e2224be9810fa56d61)
(br 176
(k 5 17 0x2fe355413ea1a4b393b3c26cc659710a21b6ab97d2b654c5a88d)
(br 190
(k 6 26 0x16f2ae4e4e390f0da754d18ab2ba1ea3f4c53065a4cb98d35a4c4bb869b2662c6693b07a99abf855cf53443cd7b16f26a63959)
(br 101
(k 5 23 0x2626984d98e17cce863b46262e98b4bb66ecb59673665e4688345352825a8931564ecbb95b21e75c6791f)
(br 191
(k 5 12 0x3349dbae1bc9722e3ccb488799e6d88d2f60be33cd10d52d43f55b)
(k 9 34 0x31609726a5049c8873c2d696220445c50c9daae282b396f1796a45bc3d4f75ac5a4bc88d574354930874c42ea4d9c71dc4197a19b5e56d0f75cc10f62cbab2e55cbc8810db366b196d66436c5745d56f2ce6dc498f334cc90f4b2e55c8792a2ea6c454cfd13b574ab96d33436c314bd31c5bc7e90f18e75cea9b32766ec8f95d2ae32e5757929c1c48f8899b619a878abaf223eea88b36a5746a4f33762824d4cf0db31c59d731264ed711b92de12a9c8f33ee5c4639752e6574b187f0b7a86649690cf4ed7b0c59ea5a425cd519e31cb188fbaa6885897526aad82e63b88d2bab7864d4322ec59b33aa6ecad96d1a23cc5a57b3ae5e49d87a99e558a195b03bb9ab787ea724eda50bd13604d9ee1cc8fbae6d8b19ea2cead8d107ba1e669132d645c5b56f2f63cd870c596326a2d2b79b624c4697b1e6c18674fd0db5743387aad633a269d10f56a43f5b115d6ec205b934a1fab689dac61eec197527222c574f30f75ec3f57919d734448cf05592a5cc3393b2723cc678cbada39a459632e261c688c53346385c4fd75433d5b65417555cf328231c988fd1693541ea7b8951924c44397a11333d790ab43c55d871411ee254628d12e2b1879b061e64b95b2d42f51f1fa6b4b39cb35e3ccc39b644c3d4cf31643c33d990f37bc26aab8cd6fc3ccc73062d2b59630654e42625e96a26a4a8a1b4a5ec7d4678f322c325cd0f556c3f5951315744993b6045cc4c5431432b28f8ce9fa226b687a9cd2e233ce8bca08f2627a91f2b24a8784d68f35bd8b1a90f53343fad619ebd8668b50e23f5951971315b5d70b495747dbb0fd12e638a9ac62b2c19870bd21ea08c59415746e46a93b3ca6546391f28657443cb696a5c5670f51b67358116f276604ae98721e344d6b4ac68334599ea5049c8da8ee282439872c6272bc87b8f62726298322e7dc419733aa44cb393521e4ec3995d302214ad8ac95d3cd77))))))))))))))))
(br 101
(br 81
(br 180
(k 4 11 0x5fd750fe878e119e6246098d2b234463957)
(br 99
(k 4 5 0x768b10d3504294baa1e4d450553)
(br 85
(k 2 2 0x3849a8d3)
(br 193
(k 4 9 0xed25c4d91f1623447090f11f21ec4935)
(br 82
(k 5 16 0x264ed1c24ec5d5350fd654bb8850fd2d44d5591a2272608cd13a6fc568dd)
(br 77
(k 8 35 0xaeb36ab867a6a2c6138788b234c54dfb3a62a6cb86d8f1124244349823d243c69b7e0d355c9d8ba13b574250aea76ce8ae8522ff05843d41276e38879750cc63ca093b08143d5b0f520c4d4ba869af282c4eda56442a48911333a6e8648910b218a60935144314ae8812f2674459a52e221e198831574d45c5310c51442b591097164309171a6c48a983c5317a4c48428a26fcd3864885674448251a673d059c71ba6958119b2a6574b1b1a1630ca9e2374cf3d448ab21a63b46d862ac643c3a8651861848f9321924d436cc51ea4e869869ae2374b513911f30ccd0ed28234cc890f584314bc8ed3221c444891152634c498f22e1bcd3862ac6708ab89aaa61c4418c935a17cac88939e19cc887ea621faa08b523e334b1)
(br 78
(k 6 22 0x651fc384c51da1926e8648692143e88faa62ae3389ab0210ec685b0fd2cc4188f96a184314cd087a6a3f5310dd3d4c788795d1ba635410cd1c258917)
(br 176
(k 6 21 0xba9fa43c2c9571673845dd951a6304448cd0ed2ae56cb50b51dac48898b52ea25ca90fd64456d790692642d467302634ac8d1)
(br 100
(k 6 24 0x2ba5fc1ea6793158c8785dd57282708589676742c4a08c8ac6ad87a9ba5e46093b16320c58c7a92e3c4baace34c4b82f0aa10c5385d35656cc99790a2264c08c11067048f8c22ae4ed590e130c2c4d1)
(k 9 40 0x7e8bd0bd5742c48531a3843c4810c78f52a6aba6a34c30487b021ea3b469aea1a630c87b3a1b61ba458a214107d2f4c51821b89a8aa13b55c2055d6fc43cd397531e3b83c5352ba504715751a647c708ce2c634c87878aea305590b10dd2042a8d331a56c2c4e10bc44c1a46990e17a428811c2674cc88fafa18a2898d2b20cc1a59f05e154b98772b62d834cf11c247d9106f0dd2042045892615311c5b1351549898d1a62b8ae90f1ba34c7082f15d205890fd1a6162788ed23ebc87a8dd2b23349d8c245c3c454ced0813823c56322e34c708dd0f130c2a878b221623398131a0a09da568dd574308f20ba21cb18811a63846e9592241021a49a95a5d4bc98f06234c5c4cd22eca83c8713125d49a917182d28898dd2fa30c5f53107d19c3b96309e184ea9a50e1102a09950a215ccc871312644c098d0cf22c449170f22c87a838aba1bab19710c550429c5b0dd19c315a52623344d47a91245c4c4550db6348f878aea1ba608d32a455cb19951da3d4830cd0d359cdf99b30274c339913326c4c69973ea43c5893510f304505a511364c2ae7690f5d429cc307521e4485e91f20cacaee32a19e768e110678cd38a937e47c7e8db15358c66c8789a9629d84d4872c6ac9a50f55041067898259833cf10fd4e43e83315356c4e4650aa6fce3887bc667c388cdaba21e55c1755364c43d770a76743c4b30ed1443c4671bd21ec4878b1a65469878a3e102cc8ab9354ec694c10a099e418678c219e3d4a90bd5649113521e65454979106694568b134431430ca92ba1da4299119a45c1fd530c366c1bc59126344c99591820cc30d3521e3f46992e19e22415355c810ce17cc69da12630c5e9fa124199171a62c4c990f0109da9a8be9414ec3b43b48526a1f4588b321e3c88b9a25a8788b196a374c489a9021ea5485a8ea18433c330bd2c63759113520c1fc9711345c6991f0f15744d59334a1a65754121e30c99))))))))))
(br 180
(k 6 28 0xabade6aaba2baa996b3122a6438a09a66ccc08933aa276af8adb2e2a6c78af8f558c1e5713222a6ba89daf219abe8cf0cf2d431cb1153304574811735646891f)
(br 77
(k 9 40 0x55c879750ee2b6568b191224c5d45489337e144708fe2baaf8710a96bc43cab16321e3d844d4131c43c9dad62ae56d350cd2b6cc8d791f6342a6c78cd2fa1e2c6a620a71eaab952374989d12e26f50f1536bc4c4710c2664408670a222455d750cf16c1fabaac26fcc68e113b3549a89a956bf81fa6d952384698c72c21858913122636c12e6d95b2c2549db0c233c6e91f3242da9a898aea44c9cb221fa1ea4d4a91c234c6399b0c56244991f3b6354b099715abc86d97f3cc22c639320711da57cc79171aa635c31ea64c1fc8311618c4988110a47c28879156264569db0b633c7986a9e234c91078a6a2ea76861ac624cd28912c2264558cd18e34c798dd3041b631d3516d2f26b4b19cd35273c6197131a224d1989272a999f13264c6790f32e5f47089317956c9d91f2c2374d2b020f566442891112704549c72c24ec3e8dd0ae23ecf8430f608754d63066aeaad9a53b664cd694108b3cc31c930dd264b50379fa2c22e8c8aa62faad89caf26fceb8b0a761c443d351322b45d4d50871c24d58919e26a6087696a19a79885126374a50a53261ea548ab1c234c3b4b50bca1eb08991aa2624496b1221b634a7698e2763d4cd13b3759507f1ea17c4585498664c5590f1574d469cfd0ab09c25d8f0c313c1e4898f11dc44c3a92223e18ebc902276b586e8c612e4387e939117504bc89105b63c9aab60ad4d4ca97934a3f455b021fa3c4159923043d49a96a18a3d49ab12262654611311167989a94a18e4993a2be1bc31d6f60c18a56d352ba5e423e62afe324678c130658d5907e9b660c5285a9e23d4b1)
(br 78
(k 8 35 0x8b186264799992b2654bc8611a2144328f11ea989e25494108a314ae87907a45c4c8c71da354388f30d52a65692e13531d6b0f318c282638a09fa54cab10f1fa26a63b061fa1e4689993066c45590a1da3f4708f31ea18c45c158f22acb30e11351534c49d8ce21e4082c8f2102488639fa5046294e15757ca090f1da3f577070a1e152354c18d121e4bb1210a3b4878fd2fab0836c78aae37463977604166ac86aa26498628f33043f4768f31066042e8ab2c62f46e8e13242725657d1025ac799313122b6b086d8f5504a50a0a26314b508b0db31ce28f50cd354b111f19a65456d5f1aa794d68c916d59ca99351625dc489811e624c89b1e2ce2c63442e8510d2164c791714a6b4971b62ce798ab0c660cb08b112229c2587719a6941f87918a1847089d9ba50487)
(br 76
(k 8 39 0x2a6ab913624c68813de5f4d196b33676cad99f282b791f0d55646d8a90b5152798d3b6a1a644c6e93b122674ac88f94eca8afb4a0a24c4d58893a216a2a4971b6bf86a8d31b62bab19922a618d5bcb18db59cbf91f282c88539822260f329cd35dc57c25d1324c44c3b59f2ac34c57d671b66d4d29d10d3504bb8d53ce6fc498ab36e6ac8fb1e1523b45584b94e36c8505a9a61e46d8750c62a46091f2cc18c8fb261661e4cf13543c3b431c87ab61e6acb061573d4c310f0b334c3e8c71e6588b194a1da5b561)
(br 202
(k 9 43 0x22c4e4152b79b634c971a2354574be99a6ec3344e55326a5288791f24c262abad637425d3b0c710ebb85bc8792e3346e93b2625acc0b1e1535b454d412ba18ebb8c319224c34c8729c644ae8a0aea33c9a89aa76d689d95b1861a6a98872ac5046b53b35e24cc686f1752d45291319e2a4688dd2d62eab3ac22a62ce47d630cf2a6e78b8bea6bc3b4933a6106df97d1ba294e39b91575ccd296b2ee334c09611132ac9db2647cf118e354318592823f4d789336e65cf09bd3a25acec8d31e66046e93b2ba1843d4a90cf71cdd9911c22aeeb9a50ad16aad8ae9561aab0843aee6fc3b4a5624504c79731355bcdd9b92ee24c989bd16f644294c7b3e372d889c8ed31e65d751562bac086e9412ce15a458f156c31d6b19ece8b19c332e604c48630ee2dacf9752626bc499733565ac4396f60c2ae438ab9b63d6ae86db9e1fadb89ab024e4d28cd07692eb096b0cf56c4d4a50b192ec18631e6344dd8e13220fd25c798f11ba50444d912a455c9d9973767448b8f32b6604b5b3e5dc4d4c8898ada3749d977376385890871b658ccf9a530656c9c9610c62a4c98cd1e65dd750972ad7f0699ea58c6a8dd14aac85bd532c630ccd8d114a2ae569771aa26a9d89cb4a10ec199733a2765598135a564b0af21da25c1667e8a91e63d4ab8650c63448f8cf0d52acdb1a656491)
(br 82
(k 6 19 0x31d351395f454ce113167c67870a1e0c74d55b34a0e158c538b522618c6a95350443c678ed20c4c44b87e9b6504870b1ab6c1859cba9fab081aaba92e648ad9532ac3d4dd1ab2ea6687e90a05131d59)
(br 97
(k 7 27 0x3c4432a425aae2ccb19af37e47c704599da12610dab0ed1dc3c45988e1632a48315756cb58bab3e33c438e10ed19e3f44391637429c4495a2ce334498c51223748990f37623e648898dd19e3d47934a6b45496a0f525c76a8221e588ab)
(br 75
(k 8 36 0x226648f558c4999934a43c7e93b15710ce9862aba1ea3f4610ca1b63543caf20c92cc710b324429d8f11319c4d47b1532a4152b195d60c54d5b0f31dac986d9022c6ac88b049aae438549a21e62267a87f34c21cb18f505b3555f33e1b62f444c891022cc768d11223045497f3b64ecab15f2b218e55c64a2621c668a91a243cad0e4aae58c1e59f13947c388c51412a4504ab2c2304af9595f450458ca927617cc884395a34c689932a6184b086995643c6ab1211f0cd54ced087504c189aab64ec58cc93ae262624b08892ceaf87d1822ac87877152354b5)
(k 9 35 0x11358cc99ad19e4e55310f5051f27221487898b02334edaea09894e6990e1da6089c9ba4ec1575d49314e68c608cd32616355d732e2be87453933619155d892e25d59d10f14e308258c11da16c831e60a755ca087aac676ce388319e43c7e8f35bc31c44c699732c65399f1ba5f4da8f323e43c7aaee2724ec9a8539635dd790ad34431d830d321e31c70ab21822d5a50dd0dd2b4708c50fe5f42b5793522f2428baae26646786e8c7304798b19a22f224daf0c767c2b5890935ac22c63ace18ec189ab0220d5d0439a61e22d43c9bf1aa66ced91615a428833ae24c6793b13543c24c69ad621ec19661a643c708c70f55bc43c6105162444d8110f0fc79867aba1eadf85906e12634d8f08716ce387ab666946e8b899a0ba24d930ed47cc1b561da1e4678d121e1ec6e8aba761da37469b3219e798262baaae33c9db3a1e61283c93510c1a67aab210e2f55d08997a308439062bec185b19a694709020b243c21ca73246d8638fd21e3749d89dafa0fe385890e12043666390647c43c7e96a19e648ab97d63cc18a9aea192309a50fd504a91350c21623b98f16f57c60981135564ba8c91aa33c9d9830e143c21c9d9cf302ae87699a26a258db2a6ad8788fd1352c4668b790e2ea408652f25c4c48b516f1aa7a8acafa0ad26263b063cc29d8f1f3326b98ed27633cab05f50f10f66d572ea3d429ced0876243b59f15d12c5bcf3192694a08ab1b65dd7f1390b7a264587096720c878372c61649d840aba162548db1fa26a2c4ae8ed2761ea548db29c226a98cf0f557c8f963276c68a990f11f21e4990a23e3b46790f1b6598458cf14e2d87698216ad28d58cf0d305b22ca71b63287e9560e143c6dafe0f2182878d363c36c639a21fa3d46993b1841ea2d6598fd34c558e11da4385490f2b64ed830bd1aa3c4798872fe33c6095b5649111f19a59c43cc1152624698a9abe2a6bc89d96a276649811a256561))))))))))
(br 75
(br 191
(br 86
(k 1 0 0xd5)
(br 201
(k 3 2 0x18f43c3ddd7)
(br 90
(k 5 29 0xf326e669ad14656cd287b2721fc5590f2824ec9a87731e60c409da1e64a87d3125e42d8a72d21bc688f7)
(br 121
(k 4 6 0x9d9b61a258aae354458f7)
(br 199
(k 5 21 0x354ab9532b61fab48b1ae6356c09710d651cf38f70a60dc6ada30f716c8f88d1e222c9b935)
(k 9 49 0x9ca1e2c6b190f2aebe8ab99a75c505830f521ec582fb7a13cb88bea6a19ac38a0a762de55c87bc62824e81bd7d13b5059534e336575c507ea82428db8fd324356abbd62fa2aeb3963316cc8575636944e47eb222e266d970fd276b482f5e527662d611575e455d8d13b19b55cd987334ed18769821a128e3b4cbaaea98b79566d8a994747c2faab8bea6a51c2f9a5346584eb9a71565c4c395d19154d890c523475ca39ee3c49b8789390a6254cc97333a79cd59ad2d262cee93733e574608f728e0f4359631561b4e48cd34a47cd113b0f70b33c53507a51c668230f75d48f9372c6ac86895926a2763d48b88933e2f4fd31607355c7bace1924ec688b8a6acc855dc317a1bc9c87a6341fc488a32de1b69a8ca1a22787a868986d587e83d6240de6d87f07a734368c919a4e8db84ecdb2ea7aad21fa51cc10db27675d870db1695d4952c632e6249d9d75041cc6b10e2348f9372c41ee599160cd18218243c4d9b65a4b0aae58ca087b09b3c4688eb8c61e2ac9830b64dc558f72766a85e4ed09c9623d429d472a66d843cd547c3545716978c2048d1571ec36d590813c46e4b190f392694a995d34430c7eb162c69b8a99561ea2d87691660cb3abe0bd076aba5497333a2144c87a8e487f55ca3112304b09e734a182b489caea67c58cd507d0bc45c4736c6886a9e21aa4589db06276669593ae1aaa385857d47ca98ab14143c2d95f56c3d436e9a8abaf24ec54d412c26944e8ab9da0e626a62afa65cb182b94e2a6304991aa564db1e222c2c4be9a21fa274850f526a5c47bb1222e30ca31351aa37837a6e0f14d44a91a47ca50674afaae1a4379d136e6d4bc99f2ce56cae8c115b2ae6b476a1e58cdb23e6ac1a46199723e5983cac20a554d8d1912741dcae86f654644991ab2da28e7a96216c3048b1ee1eeac8b1b124dc789a52d24ed81))))))
(br 90
(k 6 42 0x16d1e6186a38ab21e294649b12e24ec47c9dac2166338b38fe2744dc5d0ca1f4324953162b4378933a25e4c199331250c38891132304588850d64c49a98f04299a6a8f70f55a4a0877)
(br 82
(k 8 45 0xed1467e9792ea16c5d4d536a21ed29e30fd6243f44f05b19c6098b1e564c26d5313920455c4d10e74c798ed1891c7272cd9e30ae69ced9935f4c18f728e1eaac87b85b29cdb0ed3c48f9370de24c1e25e8619ea6884e57563c5d4be8ed6542b69a9170ae31c289950f2324559d71e654c4393115330c6a8f11da314c793a2fa29ca3a821791eaba8f732e1da6aac61aa3cc8b0d12b429c9887eaea668ab8ab9910d6694d398332658c8f98b2262ac3c9431ee43c9c9675d4f489d312b082453513a58428cfd2144d48d)
(br 88
(k 9 44 0x51c67c1fcdb3f4478c126c3253b0b375ce391309e3c42faae2b48f85987f3dc57cab21e1ee0ae63ccd8953a250d571e26a487aa626a1ee7a9ab1821b41fcf116d5a46ac8f3a22b48f8352766244cb020f55b42ccf719a4e8899472ea1eea99ab0f51cccb8a393a61c2b8a3a7662c788ad3065cc8fb260fe09551c8b8a707a7e8f71223c48f8ad22617c319060c9226e187321e3d83248f21e05e69ab62d21aaab8d321eac83254717d3c4598cd21e1ec8f95b18254c418621ee9b85e8f71fa9c81cc3790f2b661c5394309e34c4a8990da274599392e624428ebea767e8c11e26182ea668851067dcee85708e1ac3d8793d46187b8fe56c898ab21e254a986d2722b49b91f37234c650f70f73d455d5f09e1eac588fa1e1b62f89a8ca0d43d58d1564ec34d7d0c51ea6188790a1a41ea6d92a12a3d95926e2749c8e20b69ea5f43987b13a4ec14e5ead2254db20455c93036cbd3dc6984a9924ed4102e9fa3dc55d5304f3c4a90c523426c6299321c31e3348f28e564c687ea1e5186a89d9462a5630ab9aa4584d4f73443249a93731c5bcf3)
(br 86
(k 8 42 0x26cbd44ccf99708922c6c58b15761c3285e87a1aad58899321ea3983499a116ca9411e61355d49519f69c4dc62d356345bcc68cd2626aceb99f58c634519574e41ee504f513528ca38a722668ccf85710a1e4399ab32a1947992217a1fc9322e1c4a98988f72c64dca095b1e62546288b12669d5d0c597a254fd34c3cc8f98e0644d52a6699e24e55f0cd94113615c2787331a61cab9353d46295f1e2be9733021e6c485e4f531251c669522a63d90f18226259ced0d53444393b)
(br 78
(k 9 41 0x17a355971ea2a4358cd19751c5e53b2ba2ae21c668490861442a43d18215874d0f62c3d4228f607a4c87a8e26c47143d4992ba3f57d02b9fa5f5690c13562e851cd50863c87a8134d52cc4391716c5b4aeac60a6628b787ea6a16c39863332234ca8992be3543c5691164dcac9a756c1ea6d97d5041246a8a70e658c5f0b31ea50c229d127647c62b0626a47c278991fa408688c511ab083dc7e9572cc3c96909b21c6290a1412f4304599aa314770d524c29c5e99221e30c628f51a25586d8c50562ac2d8cd226564a184d2d2204c71573cc1ea0c543c504f52f4538ab36d930ab9531aa51caf8a3ab61eab19b617cc69371e222c6493b12647ca188d26ac7855cf51822ac769630cd6545b5430be4dc789612b25a5810a9ab6654378993a262cb3822b2214454d69192584428712822c68785f0c61cc9d85716621e55834a9a9dac68aba861eaac8770733dc9b88d1e224c8f8fe2be2ba3dd351e24a8b099f272574409792ce3b436d9135a50436cc70f564c4589da1e182a988795647c2f9a53063c454cf711a24c2ae6d90e60589)
(br 76
(k 8 33 0x22636ca70f519c29d931561a64998b23e4ec29cf70a09b623dab0c5134315670a72146ac6d838a2659824cb314e8786a86a9662b8ab99f2be31c1eca92a61cc9b86911a44c768b62a61b69a94128ecb81acb31a91fa625ed15624c8791f2824ec9bb220331352a4db1e2634d596717431c7ccd587336ccfb061da4ec7987697a1e26199f35644dd30ed1eaad86a959059a827aac61e6b08ab8a0b3e2ac1eab1ab63123d9d126e47cca8c5b3654c2f9611e64ed8f1131863cc59c9a95716663c3d96331a1f43895b32a3ccdb1da60c8786d1e215c4991f26e564b0afa0de186574da85f21e674e69a527631cb187336c3c9610f51ec328673a256ccf8691da14e60b023361592cc359aa2a48b0730bd34c2cc7a8ed0f6629632c24382ccd32c65f41fc6f11260c488651063ccda99f1da21c8f90f20430c2c6c78b334ca3)
(br 199
(k 9 42 0x3544d55326cd58790ae654a199f11f14736ca310f1a6504a915310e17ced15729c4993b043a6abe81826986db3e28d470a60ae7b90f31a1aaa9ad22a62cd3701daba94336d532fa558b386db361369aae22aec386dae62a650cd39b571c51d8b06ccba9ea6998b35678cbe96715243c9aabe16d2bea38a33a25c4cd85b48f3dda50d32f4b499732a184348f134e1d44488d0ed354c693b14112c5d446bb21eaf185b22e4795f10e334e889323e5cc458a921e3042f55358c0ed36d5332ac082a4f50c11ee6a8ed62427250cdb1ee4d4355533443d42112f4be98a6d8698ab3545059530216c458d126e744b98933b64eca993556c54c6a851cf714134d750ed5c43b5c70d5714c69373521b6be876ab61ac3b4a30bd58c5c47698b33a71ceb8452d256d953aa146a18d111a1e4c493b5841ea75c3d5ab31a774cf99716f58c3555716357c879952a61b61c859b321c455ced0791a66283b4d562436ca910f3043b4c90f11669aaea4ec6895b11a4a843c7aac66ac68989286674b39731463d84ecdb2b657d8316916755cf3)
(br 201
(k 7 31 0x7695723e75cd3ade18c36ca72c65e86990e1e475ca3b2e0d247c4f0d514ebc8318e22c6b98f30ae382314a92ce2825186a9821aa31d0f0d53440bd36c32a8255d7d1571b651cba8f7272a984091f1ee3a29a8f5624354226b79ea5ccab1591ea4989a95d147674cb9b12fa15c79893272136ab88b94622eb3891152624b091a18b67c438f56041ea6d91f60c5bc66cf523e12dab09b23e3d4eb95761c43d3b)
(br 72
(k 8 44 0x4dc61856d6d28e24c5595333a574c690f50454c61aae4ecbc95f5d59d26ce397322e1eaab8671532ac3c51f0e670c2d8a30a09eaf19ad26e62ca39790ae29cb1989276c89952c21ab152a08c49467686189e1562826d8a31264ec878d62ce23e7a8ed23428c698a21753c47a82ac7a9632ce699b66a8558bd1f4344a396334a674b089b163354f19ee11a608644d51572ba2f8a323e134d89633664ed690a321e3447b8688c52a4788f621e2ccafb062d223ea09570b22049a9130fe5bc4dd530a31ec57c693125cc3e8732760bc2d8870e215c498353566544690f2ce2a4538ba0d51e247ced27226a698d12865a41e91331c304f30f51e221e7695f1aa5bc3687e8c12540fd1d4db2a44085f1ee2ac2e8f31942cc6387f10e7648f9472c245c4ecc51865a4b195b2ce2b6518c11e6ac88f93b09b35479)
(br 104
(k 7 23 0x14e7897a204d31ee22e29d6915f54c314c10f14ec16d9512647c2cc61a1e0d53dd5d1e60f54d59f10f56c4d45e92a1e643cab10f60c5bc7b97d2b63ccc188133e2a4d399a23e1ee878c92ba60ca396926e1b4288f3156518ae95758c63961)
(br 196
(k 6 29 0x953c4a91661fd5735a6a4f09412ba1528f8ab34a4ec2a50f13b69c4986d93b28c3b56113b21e1a4b68f16741526d90e2761da7aafa1da1b654b021464ed830d52340d2ab9e61e2c88609ee18a2c881)
(br 81
(k 7 33 0x8f88121e2241ea9c99a19aa985988b9863489a86967447d732d214e4289d8851743e88f97a22e608d291f2c61cc3e8c710269cb48f51bc3b4a086f2343d47686998a6b4c59a52d24ec789735e447d431171ac45c6311f1b67b86d8b61ea1928fab20f547c770619b63c42f9130a61cc9d8a71ee1bd4710f0d33d46395609b3b46d90e28e1b67eac223ec187a9261ec79937)
(br 213
(k 8 37 0x34c879faa0b2a2a4e98c10ee1da58d7d0c35743ddcf34a2c6b48beac215344d470db1aa1a4710fd22e2a45b0c91da358ba93928e26acab021ee6548d14721ec5869a864ecb30a92aeeb8898db1392628789a9aa674d293b5e41ea8fb1a1e4750fd214224668d25cc459b70e6354654950fd5843347b91a272e799d15751c6657934a4ec548a3935604d18a38f562c605690ca50d911131ee55d870b360c3145498e1a647c4796132e3042d8898fe43d5b1411741bd370b318e798698f567c498a98389eaaf836cf51ec1dc5f)
(br 96
(k 7 31 0x10e7b8b31b63a8788de17acb97134e14e3286aa7627643c9c9131da45ca1956075355791572143dd370f71a66a4668fe10acf87895d1a436c788ba1e254844cf11da4683f8d321ead87b8c356421e3dcb35cc5d42becf90f355691690f17057d13513b36cc50db60c3b5630bd2261fa4a98e24c31c699160fe214f3)
(br 74
(k 8 35 0x11e2ac8f9b32864d41eaab8ea114158558b62aeda86d8fe4ecb188b33667c3b4a916362c4eda70db18e878548a09a6ad8af8429fab088f866952438638c21927b875cf523e574538ed19a0fa7b83516f5a45754726e2de47d8b15b58c1943909a9921145536a4ec36d0f0a723c618c52f42728f9432762867bb060873c4ae86a98e30c3f953112ac8768f526a1a49b87d10e60ccc87b09b43c1d4450a71e42f55709e16c3385391e1bc2b87106a5a4810f159c3f4408f118e2a43484497a34ac08078f21b67b875d872ac50d6915d60c3d5590aca1ec58b7a8e4ec9b9662ae1361e2598850f2694699371927b4a38a09ea1ea3c56917369d7505b62c584f714158cf19c70855649d98335ac88325690f557c9a9d13527143e86d0f230eeb98321e4e451d8b34e58c3f9411352a4f195b18a3dc9d95365c3c42e269a6a59c548670ba3147691a2de55cf3)
(br 84
(k 6 23 0xa988796f43c628ed54c0ca34b2a2be9d87e91262cc199736c36cab1663c48f8f72824dc3d4d30f51da4683d9163cc3b893)
(br 98
(k 5 16 0x1a6b19661664682b23e22c6186d97a2763c50f0fa5f42346199a1b6b98598e660c2d8c7)
(br 56
(k 4 13 0x26c3f9750aa24cac8ab3724dcc09131e6598a7)
(br 99
(k 5 12 0x1da36ccd2f49b08a449412ce654bc86f12644c59857)
(br 207
(k 7 44 0x61c5bd473ae192c598708a6a4c886a91a154429c93a2634ea8f126e2eaae88ba6a2ded38ababe1169d8469592eabe9130811dc1a579192186c097a1a63c864b2a1ec9b0b7a8e75c351574e4c18ed06b58c58c830ab1f43245709e1b64d4ac9b52d28797312659c7985b)
(k 9 43 0x44cba9393aeab8f728e11f325790abadae38bab6e16965d592760bd5e45bd4128eae8cdbc6b49130c6745039e328222c239cd35a134a98451ee2cc37b162ea438b78b79eed284395756c34cd8b4e28e26eaf95906e2b22f8870ce1f4bc9b32724ecad9532ac76854c431168787696d2bab18b78ae8af97a6aac22a6282354db0db324f586911644c9a8cb9e21e42b83aa44ad2559b715b69c7690f2762e8599635cc32454d6f1dc54c2f4c91da3aeed9131d762c2f5d30f51a4d39372b62aece8cd39e17ae086da1e20c29c9c93536a3f4879162ae3d55908b6dc26e7aad25cc2de8b9cd3d276c7b9c13a6694c58a9a826dc3b98734e4dcb996621e2f57910f58c55d3b64421cf186f0565a4334d53162ded389cac21ac2783f2e615c3e8f716f51ca193b59c1926a9413621dcbc93b15f4d4e093921e1bc3288b186cc86a8f70b99926d9371731dc989390de194459a73624ec879792263b49a8690b330d950ab8852f429c7d1ec26e618e6286286ba95926a1f4559c91ee2de3b854c894dc3dc87b4a1aab082f4cd61c36c5d15369c22d730bd6a4bc87313758c3f5412761e23355d1431eeb38570f6144cab1a19a26ac898b0f71ac1e48b36e1863785990e0790ee6986b19c5bcab0f761c3247308919a328acab60ee3f8d3ac62da228b1b2e22e10a66a7216d34d411026c457c9aa2616323e69935272b397327643c3d4ed0f6174b087d234498d48cd0fd0bd3d4d32e61ecb39630cd5643d4730ed22c4d5b70794dc5d55b13958461cab1631f4e69a532e6d47b830cbd19a8787eaba2ceb493b0f510aca8936042deb18b360c276768f721e4e49a93730659cac866d571ee13cdc86d35272cb69c522e69cae9c7392634359b331661c9c9b51394d43b94136e59cb08a734c36cb4af21cc32abaac61023c8935f458c5595322666c36cb196621c7891f0e62349b89b11624c3d8b61ee334f3))))))))))))))))))))))
(br 81
(br 77
(br 193
(k 1 0 0x11f)
(br 172
(k 7 41 0x5fcbd93b2e2264fa9059921c45287d28677c70dcd06f36c8f8a998674cb489ab162aee789ab361b68787ab2e19e2887b8e61a64a87b0ad14a764e117b20b33ab6b220b33849d19b28664dc72c62764dcdd08f286638bdb4a32e374878f7162608cd8f53cc4d55b1371babe87aaf21eea3961)
(br 88
(k 6 23 0x1929a89aaea2ae67d7d0f27a883316c885688319c36c7738e2941282916982c1fc8f8e61ea7b8224f523434c9d90e1a63347ea863843f4510e150436c9d0d32d4a38f3)
(br 82
(k 6 29 0x66cadafa324a99351e21eec486d9861ee4583f92a6543249d05720c3146b0c95842a4810bd4dc3b498af619e6391317d384384ad0fd3341ee9a90a1b64d54316a51c468dd)
(br 200
(k 8 39 0x9a9752720ce4a9951412cc174850523243259937e2aebc8cca6e2da468b69320ee798bca762f27a47aafa12a4ecf497137a634c99cb2f26659d0c933430c8918f23e5fc248f62c6d68ba8a0ac6c5876b1208d33451029384276b1c161ea54dc717573c4eca0b4a1663981fcab97d4e49d8c93826d4e79315ec5049a89504e4dc679c70f6638b683fa6a54d430639394d4be93a17a50cab97b1ee1e49b89d0d27a44c8f33124ed6103f9ea5f4dd13736a5fc4aad21715b547)
(br 99
(k 5 15 0x26a699e2b89351e4be9a52c26b447d410f72cc55d430e15a49b91315a1ec254dd)
(br 161
(k 6 27 0xc48c33d2224408951821cc278a70a22644588d16aab96134a1fae397b28e2da708cf8db3b455c8327669c3d8dd)
(br 100
(k 7 18 0x504cd57444d353622ae31ea0aea1e634c204c367443c798e611f3b467ac207b4d4798491444d43cd5d2641945a98228e418e39634dc1fc7991f25436c54cb69ea2d4898f31064c5692f61ea254c58730924d48d153186164bd93716a3f4b493a2ae43cdd)
(br 76
(k 7 30 0x3f5312da7a8aea6a26a3687884e2823b8570c12cc3187a8920f733c6b17f2543dd370db336c683dccf5ec19c6d9ba1632f4813021faa98988be0f554c9db161fa695470c51d456ca08f21b61fc8f97b26e15cc48f31ecb08898a91ba3c4c098d0be4c4e999d326584c591f0f6ca86e8e61a65a8c3)
(br 61
(k 5 21 0x23e43c7e8f31c23d436c811122444693715a1cc428b52f651c7b9131063342a4dd)
(br 110
(k 5 12 0x2da408c10f21ea314a090a2d4c69992a61dc34c950db27451c71)
(br 65
(k 5 29 0xfa5e88116a15c4585b0ee82ce39e90f2654398951c2214cd89d0ea5a44697b11f2b46696128e3cc548fd)
(br 59
(k 6 21 0xd31ea1e43e9b6a090a064bc98a186788708f15a414869c161cc56c951934dc1b6c08ba21ee38628c62fe4ec278730be44ce384951c1e56107090e2883ccd33041d43c93a1c25a97b)
(br 176
(k 5 23 0x5753b3b4609d333a154df98733654cab861b1251c5e85b2262d47b9372d2274798d3)
(k 9 43 0x13b505b55d48f8c64ec31a821986d4c365473dd306319c4edbf17516c73de726a3dcbc8a08922243dc8d0c339eab8429353843d4469132ea4e47d1e613b5059315d66c5fcab89a91a3dce784934e6643e9d13625c4c98388c358c449ad7a469444d572eacb87a95737e19c9d9660fd4ec5d55b5ec5f43d53b3344d49d94163427267901b3e334c795b4dc1b67ab1611f33c989131862826d8e110f37ec38abb3635a3c88fab665d530f1175244448711e65ec3d5955a436c73056844b1ea093b1b10a93d49c8f75f45fcb6af62263dc66b0e2a63387316d124c693771c29c628ed26e0cc7885e99a4a85055b10f0db61c70aa61e24a87ab160f55f5630fd5a43982a4653341e4892f63f82ae878fd4e43c5351163cce7889a764c4308c593b2cc43d9b18b4dc149790db1dad2878b525a455c8d32e25444d7f1ee3842347362454c61d8b19a224bf84a99f65c4e55b0db4ec7e9950bd2cc3d5691750a47097b1ee3cc399c734a6258110f1cd55c2f8550d62b4cc86131a5ecc48710e61643187d1e647c988890ed3349b98f12a64cc08f10b63dc2e93a11e11e698f31ee1fc3cd412626245389d0fa1cc7896a1fa052ba8b51661b669a8e27634c2358f0f74d41d89a8921ea4d4378ed0cc238468857a45b49a89e2ae56d7d1ad1ee8f87ba8214121430c7936c43c708cd2746b47b94766467c899951ee334e28aa2aeba86192a2b6282cd8fe2b6574789351ead286d8cd4c43985ed5b30ed38ae97534ec689b96921e3f4398951b65e4c6861a6ab88708ed1b66d4d69470e6c4870869312c084695b13a448a3b16ce8334ba98a1227e8b52d21643891331a3cc4e8ab8348b526ebaa6a2889a86507e8d2be86309a26a4689db363dc19e76af61da59846b2e7a44e5c717d1543348915362c1ee788921eed287115d2449b86d9e61e24a86693a276b487328e2d4c1)))))))))))))))
(br 180
(k 7 39 0x1171a536c59a1f30e2d54319a4c4c7b265e9e21b66695315a2d4b98b693733c8989b8fd61c4c47893730c3a9f53ba6957515907955cc38cf6fc34c8d30678c3357d0f1282ad8a1af62a65ec9bb021ec3c57f08d282604bc99133a74cd88cf1b61bc7b9872b64dc989560f133d891411ccb085ecf14ec1bc81143384ae86d97d2ea194dc95343c504f30bda7668869a8e302608c7)
(br 90
(br 74
(k 3 5 0x3cc669315d48f961)
(br 57
(k 3 6 0x23c8f9431564c43b8dd)
(br 193
(k 0 0 0x0)
(br 163
(k 3 3 0x8d33c708dd)
(k 9 50 0xf523e58ced63c4d430cbd16454d970d314415cb30c30cce389ab3e1d43844935a3f41a665d755045b48d15716d3d5890f52ae2eacdafa26a23ebe867262634c499535a1daba85f1eab981ea67aae504651391c2654d69b52ea62432931096bb83fa6e11f3b49897d1a6b8854d396fc26a5c4389e23e81c2429da2da7a9712fa1c29b870b1a1dae387087d19c5b5891fa5dc2fafe1c252876852a2634c3e91223e3853b0f52ea4c4b885990a2248fb0e1ec4e8b197d2ea54ccd08b858ced0a922e9a99e34cc530e1443382f0be2045288913a2f4c087b2a643d5b0f51e27143c59f2262a6504be9da1c254d350f52943b48927611e34c70ab60aa2da698ca1ec5b0a913926a5387a8ca06d4e4351355fc2627a8e20bc33c408b22b63e8beb8e1a6b88c909aafa9d85397a2743b58d19f5dcd693713161c3d8a52821c27e8ba0bd3d4649370ea5cc249c72264ec878a50fd4d47889d0fa22c5387b0a23b4988850be5c44485d1dc33c58ced33667c5e9890be1948302dae4aae6787698a4c84e45488114e43c4e85397ab688319a1f4dd08507a5574d4e11ea6f4d68c91ee1ec3d48932e47c6e8bc81a71c9b833d7335a35a42a821929d9710ed4c43e8f113126e3f478865334ad1391633b4ba9b92e6764e997d3ca734e38a999a19e4c8772ee77cc090f1c23dc5893715717a9a8a993561c55d790f73f45d5310fa6fc9d8a564c07eaeaa08f758c4c8cd69421e47d750ed18664c589a90be54c7e88f3ca73434cc921e1da3f4bd1c2664e38a50fa1ec7b98123e754bc9a558c669bf62c2ae9c8ab9866247e931276bd8a98c993947c30c6691f0fecfa860ad3b43e8fd30419ead89da1e5581e219e46a6a324e38a722647cda89d15a30466aae58c3d9a22da33e5e4be87d31a304dd9c734e6943289d26e29d392ea11ac983dd3b5c4559ad28262c589e62da5d4669950ba6244c9c517519e6295b182344ea8ab1a63cd61)))))
(br 161
(k 7 51 0x11f16d17530c639a22b45dcc510e654d589108162447d970f12748b8510c62546087d30276c258a51da2b26688318e1b6588e58de22cbd91e70d570f554c55cacb221ba4c89ab4e2f63d8bb96610e3b5c714e1a23988fa8e3f45587eac21c3565a53061dab885e9813840db67d572c21ecdb8dd3ce65ce39ab34ac7869b1611e9d941)
(br 82
(k 8 38 0x17a2c5751ee7a99e58c769e22c6bb89a9321643d4890aa254399312f236c2a636cc51863c88115326a638438f61dc4d458906162c099515a3f4272368ad1fa2f4679c217a3d47e8692a621c3c5931062249d1591dad28708ba9e254c2f470b4a804f185d18e6345687893205543dc738a66cde9cf33a2742c9bf12a6549d977306152ada820f32b433d7528264818d1e6ab99e9a8c92c646847cfd5841a42b4b897755c36d7521431c4e50f276558ba99a2726e947)
(br 176
(k 8 41 0x3844698a2f4c399d2b671cdf97718e1446681fd5d19e56cd896d324898ba9671943f5833222763c8e7aae31e61dd526e51c7b8314b690a694a38f726e56cce8548fa1e4c18c718f2f4dd17935a5d4c18caa76e28ba95717a418ab93b5ec214890fd32ac0854cc52641a46188d3042ee628590da2f49d0dd34c3b4670c19415cca388f97a1862cd3b32255cbd8c13024dcc792a17534a4ab1a18a5fc4ed0f2ac574e29572f631ca998726e1644a96d106c489d9a22ae79959)
(br 85
(k 6 27 0xc31ee3349d8878ad5e443861ae662c56ccf135634989973226c45cca9aea2ee9b8f30cf27630d7f13b0dd54d9315b63c314be9621c326a2655d1e647d590c791e4ecd115b3d431e9caf615b36d830d351c31c7b)
(br 102
(k 8 42 0xfd2763848786796629cc39ed0a236ce99b919265c4e57d16d5c4308b69122da4087ab162baa39b115a17c3c467cb698a74c408c91ea1eabe9b165430c5993a0f10ca7a8dd30e7b4be8d128ec785f4f52a4c18325572c62aea9aea0c33d5370d12fa17c9b977326272c588b0751b4328850c95742aeb6b2e304baab20fd5d4b6b020ca13734cf10fd43c6e88d0a23386897d1523844e8590ba324a39372ea4c5910cf1c21ea468f320c55ca99591754dc9d9472f407f2b25d5391da3746d9ea4c49db1a2ba65cac88d07f374950f121e5b4b997f13758cc3879aead28648bd31c4ecb10db21e30c7b)
(br 186
(k 9 35 0x15d3155305f55c329310d326a568f331a272be898ae22aecb80ae67a6aad8314f114e65ccd82f0a23cc6998e0dac88f7078a6a588aea8e3f43147a9394dc152ab93926250454d8f1ee3f49b91328eb981a6628ad3c43cc65305735050f33e1facb98d0fd6c44ddd52f25c4d48f70fd64443d7d30277c6093133a3cc3dd3528ec58568789da2c47e97918276cc89df2fa674ca9c526e3cccd98126a51d930439df1ea45ce293731e644b99d31b6a9833ddd1a6a089ab3a56c34cc318e648b395318e4c4138a707ea824e58f00d55c336abb3a0fe3b47e95765c34c64b5213954cc58c360455cc9afa51c2447aab61ea1ea69a6e192034338fd2fa3043785f0c11949b9473ea56c56a0b5cc0374d4f11ee4297a28e3d4b887a94756da516360c18b4d4cf33e1ea5754115a69455d970c560c3369a8f356c2c654ccf64c36ccba8e091574fd13544c9bafe0b131450423cd39b6cf8a711f62c5999331e44c98b0e1393d47681e4ed31444861afe2c6ad93731a2b4798a999213c184931353c4899890fa3049510f15758c7e8a930661c899062c619e9caf609a8f23d4c51fa3cc638e610631c55cc519243c7b1571fa2a69c83fa6abb85e8c998a0cc5987512a58ce9867ba26f4bb9b52e2224608c734a56c56c9b8752eecf90f30632634cb190f65ca39f50a25f4bd87b0f747d59)
(br 74
(k 7 33 0x1714d4538db0fe5c4d59e513b37436cb99a52b61f57f135344275dd0dd1945048308f564789310aba1e698f357426aae8792b419236d3534a6e58107b51c36d1f17f5ec43c8f8dd276504268c32f619c368f326430cc102b4ed2f629cc31e246823e23ea0aba6397b2622b49db0617f4d49d8609e61faa08ad2cc4d4688e108f9b66eb122e23c49888d65c5c476b222fe5c4f50879a63cd8f)
(br 99
(k 6 27 0xa9b36be93511f5044d49d34a2263b83bb8e3dc47d830c52c4c889aaf22ae4d5771574dc3f58d0f626abd8891132b43f4c31026041a678870a82374bd06791f2ee62ab20cf55c830cf32455c5f)
(br 96
(k 7 35 0x2ba9d90f33665cc39c911262cac9ad2e62765985e8b320cc09b914e1d4c18d89970a25649b97310656c478752aea98769b62a63b876aee9a87b9321b664833cf12c43b5a50db30c1862b4d111a3149d0d11cc43c9da3e1347e8788d358ca38dd)
(br 198
(k 8 36 0xd31995643c8b131269cdb9c33066a4399732a6654d68ed1fa74ce79812624dcc584a4597a43c0f2ceafe322769372f219e3b4c4af65dc3c5dd0bd1a6c381571ee489e25e9c93221b5a915333ec79b10f55f43b4ae96719d644be9a75c43c469b020f1344831530cf2fa5b4aeaae4c4bc9ad05e63d731b12e26246993221e3d8568ee14e3d4b98ad21e588733063f41e45e9b605340a1ec498b13447993a9a8be8ed0da60ced89130e62ce1a3e0aa1e4e10a22b24dc7699115236c3993b374565a517d58ca09e5)
(br 192
(k 7 25 0xcd9134d49c93b15d65455d7d1134dc21e598e61c2e38499631c266c9cb161b6cf854ccf9ea4dc2b4e130ce689a95335a3f4d59cf39265c9db2215a17aae97d5641ecf30db60c2cc6991f5dc47c9d1d12a61a6bb93b13a3cc5b5ad63c6e87a9636245b55b1636942cd47)
(br 200
(k 9 43 0x37a26229cc38593726a4288931e62b618955cd39cb1eecb9734e44c8a0ac67943b4688590a2175950db1cc4d4b19921b67eada2c6709b530627216218c53971186685575e45e4c9a7628256cc187347c6b57f36e6c414e2b47a8e13526d4398ed38e7a4db97f2f2714dcaae58cb8afa13555c9d9310e65fcc98fd5ec2a69cb160b6a2d4d5571da0342f49913b324ef9ad39e7a464d710c3274d398317d71cc587313936c6c4dba62047ab69ab0e26ada8e10a23f4a0b3a26a3c53716d1a60cf2cd572c647c448be8aa2b64e8750ee43c398489b62c6ca88f99260c4e5970bd385591870f52b6b6b4a0f30678aa704799a6ab9891893b44e87b085384e398b32e60cb191f26236cd69a52a6505d31591391fab687eafa144709a528243c4eb3230c6997b0de6ac1897101a0b42787b1b669ccb9833d273cd695336a624f299531615b0e9bd0f22a47e8c936e74cd88732fe664ac89d30e694f53742ae9c86730e1bac489d13b344f488932e2c4d89b71e63b4d28733065fce893735a144cc9591923cac99532e243c709b539ef6947)
(br 193
(k 5 25 0xf70fa4ecb396305763c3d85f19264c408f53ee438a73165644d4b122e0dc5048fb0e224bc9470ce65cdb)
(br 78
(k 6 32 0x4295d314324bd2a6504359892b2234a38652b658c28270b2a47c9886739a2247a88f90f34456c830cfa6a21cf10c34dc29c264c537447cb18be1a210e619160d123c930648ed36d8f0f12c41c2618dd2b447d7b)
(br 76
(k 9 41 0x1392ba3f487a8274417dbf0ce0d30666fd412763b89c8851843c87bb3a1eea389caae4dc575130d31ac084751220db1ea629860e23153502f4b897d3d54137e674a3b1e2fa5749a83b17462cb19da1ee30d590a90c2468469595ec0d69a87d14147c6d10f0a71fc379352f63d85f4f50ee4d4488ed22c314f30fd0fd314b108b1a63bedb97d0c230cd299321e3c4bd8750f651cd88f74c41fab68a9a6a6c4be879064aa66289a8492c43b4750469eaac87b26e51cb308714e1ecbf87f5dc3364ed572fe43cd2867ac619c3d8b10c23f43a88f9ee17c3d4539861dc3f8ae0a709c29c7a9a663c6e88d1da3ccad93733e15cbd917186c387a9350c52a43f4dd0da1ec1ea629864dc7b85f06d2c430b121a633c43c8f94e61c3a8f11ee19c3c4b30cf1b434d470db2144d5590a914e3f89a91a0f533d7b26e14e3085f0cf15c33c7d1a41da9a885336564d29871223cccf95b2ee1a4a39370ee2ce26a6d85f26e56cbd20c3748906706737473)
(br 110
(k 7 35 0x58c878aeae610e9d9d309a11ad29b907f1ec2f4770a2174cb9370bd5f47a8f70f563cec85eb0e17c309b13120873b47a8771fa548811a20f12147a83b95263cd290f362ca86d82c8bd2142b94e0a9214730bd19c418ae9390da5683c89d85ea72ae90f3ba56c3b85d28e1cc574ad564314878c35dc2b489)
(br 172
(k 7 37 0x17b4e57f2e2664f39d332e21cb98711065e43e88f15a9a8551e61ec4486796271c3d4930c30c31a69a8f32f2244d387d1572c44497b1061ed9f0ee2ae574399c72cc1a65eb7a16670d0f17b21ebb87510895a764f68831a62f4e107098a1e47a8911126d8aba3e69443d5b0735f4a3963)
(br 65
(k 6 22 0x139384ae8f14d47687aac66c43c8679161a2be9871fa1b643c3288b14e33ecd9412265e8cf9521eae38a0b4a11f33d890bd23e3d836cc91d42f459a6e51c3b977)
(br 68
(k 3 3 0x1411da10a568fd)
(br 195
(k 7 27 0x44cd31b61fa47c87ac62c626a698ca22633870b8e2ce499971413b479834c5891e272688f167c23d37045d390a7504d32b42c43448576458c6884d50f36c70b1208f14e6d88fa76c98c789c9a6bd8913147e91305e226648b114e1dc268688f52b4e28b1853aae244bd11370cd381c53556cdb89a95b6948b8a926e5ecb99861ee171504c499b2fa6d8c326ebf8ca93b2c6c5867d574c42ba9a8f513536d53)
(br 94
(k 8 38 0x13934c1a59b05e19c8f9cf1c23dc1a2ae91a0fa2f84e57d2fe064d0ada3f4d3869b8e18a1a6adaee1a62e87a5391fa2dae3b2e1c23a9ad15d54c9b8195392f65882c53911a73cbf89caf6794d697323e3f4db9a726e54d8f1352ba3b4d8ae20ed54d8b0cf29c4d4ae9921eaa087889b8ed3d5630d34c42e2b38b18492f64d4ed1624ec9b9b72ba6c47090a1391bd33a788568c21f4f51353b4575cf13926a234851354ec33caeaf62ceb98478ea26a988fd1c229d9319315d3c4988850ca3b8708f61a23b5a5064a6a2c4c797d08f1da548a71411f4db17b26a11a04a789ea11e3dd771cd2b619c1791324c54d8b2762c661870af2282548348129ea3084386f0c616c768b314c3d4708ea1ea988708f11dc3dda50ad2822e8438f61ea6d89a817ab6588aea6e2aeec9b12442c547)
(br 201
(k 8 34 0x29c6fcae98a2da9c98b1c24ec2a664aee0ba59d6316d33a4087097727658947372135314aeafa11f29c878cf1392f254ced2b416258cdb27671c548ee14133c55ced1b61c14d57d0db4ec3b4770ed1b6df8511fa184bb9471c26e439b1211334d7b15d11f70cc787ab921cdcf0f526a439970be67887b36384d8862afa4ec178cd94e1d42c45491a6ac7b8ad1796e4bb9310e66fca38fd0ee3cc898372f6bf8a0868aae5fc398f73fe5dcd88fd33a73c359130ea4c50b8f315a62c4997b31e51c3bae614158da509a99e9b837212d67314989531021d43b86b0be0dc289c534a184d59bf26e3dc5391328e3f4569161c22c467)
(k 9 46 0x2824e49d90f0f24c44ed9b19f7a5670ad1f44ec8539e0cf55d7b3566b4a38709fa7347b8149132cc8b49d88535a45c8f90e2b6a987b0f31c2bb88f8f582c28ebdb8a07743c59d9f23e1788982267699e8791f1eab987eb8e33e575a70e3aae4ec7e91f2f63d498afe0898f133c9d98a17c3d9471fa184489c71ee0bc408ba1ea3cc67ca399e82c429b905e71cd39b12725dc3a87d1fa226b993b2823281ee78a6a34cd69470f31b43d91f1c2664a98672ee43cd10fd29c067aae34c708774d4a08a71860cc3a9cd0aa51cd387b23e5f4c51fa288548f50e22aebc99914e794499a735a3f45753b0f630c479cd38a1daa08bdab66e4d8913324126688e6276384575350c92823289ca3e51c5fc329da1f457466d791e4d887e88126a29c7b93128e1757d36c1a22a69aaae36cd399b2f66dc4d4788d12f644cad8f523e704989411fa7d57d2ee6b444d4765c734788db0d16744d55d35a26a429a738e47c4ed772a651c5b5411fab883ccf70d367d3707ea7210a6797135a3d45b49c95258817c548f311a9a9d913b674ca8cfa6e1d43c4911161f466ddb2f644cdc9790ee384db87991316282ce39b53862aecf87a9ee392ca9172fe194d085126e9c8a70f636cb98b6aa61ea8f8fd2826b4a393163c23e4dc5fcdb0935cd5d62c10e7e9f51161643d5891390f2708610e61fa878468f56645f470af63728f8dc8a21893d4f11021b638597167654164a739a1ea898f70be9ea2a4d30f52c464842c0276454cbe8f73b61bc61a0739e7546495d2f617c879793be774cb91f62c9b9773623456308b97f5745047aac618abe862989124e7856d5d67447d771635c458c8b3164dccb97b1a251da5))))))))))))))))))))))))))
(br 77
(br 88
(k 9 44 0xde97d63cd332e9a878ade1cc5d5b10f61e2cc93b11f384bf9b90d35e43c44f19aab8ab1914c4334166559ea0ce7888b982b488f89b9ee1a64594e0f163c36cf51941a6ab8fd0be1ece68a731e64c3997f3123842793b3325e498878ad2c084dd595bcee98f18229cd499b4d4668fd1355f46e5890db1ec5598b35a4c49d8369595a4c19996341c2ab96917a36c7e9061a6618c78709fa8781f4b30f1564288fd4e407b1fa205571c29a8f511ea9855cf108f63c7a87d39a47cdc99710629c408cd2fa624a39690f65fc9898357c3d46694a04f34c710fd1860c555ccf0e24c4384cd1ea5487a8f71fa5a4950992a66f4b68750a67f42b9ad08a1ec389892f244c568c52ea3d434cab28e4ec3046511e2944093119a5a4c188321c1a6254899c21fc6a96a1572da5c5352623c47a95f06da1e528a98f55a45bd170db204c1b0e1b62043c9930db43c5a93a0d34d4488c51b13d43a8b530e1ec9887311e1c44a89d306468a99392b2b185d50f33a28e67a820d336c4d45688b33c618430962d44c88722e254b487b0e21fa6088d0f558c34c7310f5fc3f5471aa334c09832b226a4789d14aad878895182564398d524c798c9)
(br 193
(k 6 26 0x3dc768eba868f9813725649a8dd26e304ea99715957c4c57d1752be5755b1415a44297f10e63ca388d1e64ec7a86f)
(br 172
(br 177
(k 4 6 0x1a6574b49972b66445f557)
(br 173
(k 5 23 0x17b28e65c479bd3825843187d3c613c498a538e5fc4e8c12763ccc097d1ba2444dcc7)
(k 9 50 0x1ad1cb19b1e25c4f54d470867aea2aea38710e65a47986788b04d5b334cb335451ca9b4e166a1833c2b4d52f59f14726a5a4ba85165c19e5e8004cf354911350b335464d5322e55826a7942291245ccb9a62444c85109e1c4db0334f533c6d8e10e213cb887f10eaf8354cd66426a15a6a9ee36ce096b2a64ec55afe08f8fe6992a1171126694e17a184d996d1b665c9c87f22e5a4268ad14e254438cd10647ca39432be60845abd85eb167a4399c118271c8f8db08f0dc5388709e65c2897128645ccc9952be3343d44a8ad22e65c8d34c9d97f132384c50f11c226a3362385e9aa5d43cc9533245cd30c651c9d87b9b61ee2da69b2e1352f4850bd0d2338678ee15aca86988a13c45c7115d1cc4c8be0ab33c71d6f07e14c5ec5f0bd57c264151757646d46734e36cd08752862ae43845b2a65c289b90ab2eab49ea3843c46aaba10253843a2e66422c4f1b324422c7109910e4a9a62ba5984d2765fc609860d555ca99db3163048f8f71ea2549d9261ec0ae1e53508997ac88c115631a49859346144409711b61c26294319a5a4c70ba9ea5ec8f9b32d61344c8c70f7366a18870f5286c69390e209c9e2ae9822ba628f30db4ec3fb4a1e217b55c8f95f2866a8b7b163cc3986ab82384de8510733142f4db3222aebf87b13531ccb995366bc86d89a98e64c7898b27455c7346199d1aa5a44a86a94e2643887f3d433c5e9b662c5c45ea3e134288ba8bd17455cc10aba6aae8630fa6f43d8e12765fc4e8f33245fc55c9d9c23c50f14715f574e897134a74cf39a73467accb9b913a5acca8c718a5ec498e119243cc89432766e82baa988b32e2b433ce12f69a8c70a250cde93b0c33044e9932fe654a386999f334e68f70d2374b491f6043846087a9e22744d42ccc72866a8ab98a334a391f1ba5281848b2da6ccd391f0bd11a668f12721b4bc89d1c21cc3f87b14a304878c71e6be961)))
(br 73
(k 8 29 0x9d9573dc1ea69aea1174d59d34a102b087b9562ea4a83b5752766744aaba1a644cc507a97534c8517519e3b58f0e10e158cb30f55a444ca994328258cbc93b2d23f42b4e11ba3d4429aa19e7b8dd2fa43c709a61a65848996a09b9ee438ce19ec78618a245c34887b8e1a6558990e2294768be0c718134ce78f55d55f19321e182768699fa488438608c744d5b0f72263d8354f727419e6a9130456547a9532b645c2e8ab2c21d48f89514e1e47686714a2d44e8c3286468769131ea64834c6192ac58428c59ee2cd470950d53dcf3078aea21e698dd16a62c9b9392fa2b47a8f31da20473)
(br 89
(k 9 37 0x6795343cb189941671cb59bf1eea08750db1e43d8e10f12822b4cb84f34e5ac76899186a18a0b2a1a62887094a08534cb50ed1cc43c3d4549a63dccd0f705134c2b58967450c9aaf609a90f66d5707350c4a9872d665cb1869a8230cce84f0e22d4709370cd3b4c910f26a4e4c386997a2549b96b32e75c988e12ac3d454d35153504c493723436c5a8cd274385a527613534c5487337a5d44e4b1935624d297b0f62726693135a1a63886696a2ac2ac3b4cd27436dbf1395e57d10f10f54d8b0f73cc1daab8a097a21e384c92fa274468f3186334d298b276276b1aba2ae0d2ba97d2fe2d4ce8ab3124ecbd99134a574c089d1c244c79ad21921c2699890f22ea528990aa2743b4b51e618a46869226b08468c913a2447996934a4ec5a9821da156668c912a654798994165f4bd87696f2343b4671715e4505a50f72445287696a1da278730f61eec48711823844e9a72c24ecc595d186a3866c54c8995733c298cd9b61243886715a58cd30c62944a97f282274648731864ec798b51823b43e9aa13147cbe95d2822645590f2d244cc7)
(br 90
(k 8 39 0x5eadaa99611c25f4cf83a8e16543c4771222625d48f99238218e3d89e27209e698ba1ee3d4490f72643b4ad1820f5324b0ae2382ad8788de1ea4e8a9a6e37430cc50f75e41127a86d2622647b91f1da438a18699eac483248f1ee3846ab1e18e2823d97129c3548509b88755d350668fd34c22cf72346b47b8baac251c3d57d0e16242ac990ab294b18f11dac98a99172be51c64b160f63d4730234bd3d470ad21aa3747d0431babf82447685d31e3dcb0aea4a87aa76152214f3)
(br 82
(k 7 27 0xdb54d9337e19ec488790e19a338b893262c1566daf22b41e4f70de384798bd8f60f70f26d8e6272b18c08619393f5610cd6945d447ccd50c31c709920db5d49da822c258c3188f0e63246093119a1bc788713ae3cca195327457c7e90a26a5848f9aa1ea6e87b8ab51c4d48d)
(br 192
(k 8 43 0x26a4e4f555c55d7511e6188f99226a4e4bd0cd61c4c5712d617a5687e8d22da4c87954cd7844d3566c43d9710f14e2881a6b6abe43e0b13519ae382acdb1cc5d47b0fd1134d4c713510f55d7f0fd1754d4951354dc336ab9c739261cd49991561fa70daf3a25c4da997346254bf9ad0a24dc87b3e08998621d570c722c349d126e14431cab0fe1743e8850e664ccc97f35a1e2879392f23f4e6b3a0db3d47e87b1b93344ab1a1e2c48ab869a866e84c4d7aeaca8b78a9ada1f4e08893927089a9532eac58c48a197a7b866af62eab193b0c12ea2bea390f35a74c559a33164eccb89d9e24e4708dd5f43d4b698918222619ebaa8ead8ba86b5753b5610851893d49a8f12763dc3d5952fe58c2db4a0f65f4c89950f2324b8ad21a61da788e12fe2ea4288b28e44c7b9692c25ec1ec993125f4384e0ab6374b19cd57418e2a66da6a254c78f12743dcf3)
(br 78
(k 7 32 0x23eae9aa2a454ccaa6a3d4574f71355ec1aa334c717c3147a87eafab182d2ae9350a254cc70aa2e8638c56243344dcd55843743e8c51dc30c4f0f72b4a3850cd51353f4c90ab98e30861afe0b63dc6288b21c47c618771c4324810dd1fa3dc7690a18a1fa9a8c930417a2ac2ad9543c6309cac25046e8ad33e664a39d539a4c4b492a16336c6f03191f312204a91ee1eca38e618a5f58f1353c4468f3)
(br 99
(k 8 26 0x6696118aaba6e286d287b141704878a08ad56c385891352a49884a8fd0ab4d498b2265cb88ab9ba26a6957d0bd1526d81545497ab68be8d298a2b4cdaf222e5e4d289b94e144d68a911f2ac7b9220f7574b08ab07e56c5f4db2da4c82ae5eaea44c6e8d50e6264c91530db3dca19a52b617a769820f72acd28349b93e24a8c909a56c56cad2264dc6e88f2fa3886491f19d5049c97b2d679c268c511e18abc8a926e5f4898dd19aca829c5695b1793c55723e43cbd95f19e5d5690baabe47d63)
(br 100
(k 7 35 0x645472f22ded09691575d43d53104a2af0585eb4a0dc2b4710a218a53844d572641fa5689e2ea504950cd47c2eab4b161865055d061a6a548479412ae3989a91a05e9b67e91343c71c4dd5731647cd898f1e2694288cf226b18ba9135ec3347b10f5843346308d3cc608479aa1f430ced07b4ec36cdd)
(br 96
(k 8 29 0x4d421eab9da17f354f709a1e24a8769b626a26a7bb1e2a663d8b15d51c1bcaf9ba0656946eac234a56d6326a3c58f0f15e4374fd35261cc98712ea28f058a9ac65841aa5eb4a2a6b586eae2092afada0ab3f47b88d087a6abab121b616d3548f8a71567b87f08d584d893214e47c3c4ebaeaa187690f11a4887693b22e0fa53895144334898890de62c9885e9ee51c234ed1575d4d6afa08d33c3c55328e2ac9d8dd18c36c768a39532ac549060d534cf3064c950fa6d95d5a44d4ad0d314e4ec73)
(br 201
(k 9 46 0x62c6799b3e671c5a51311f774539393aa20cb69df3ae1dc7898d3667245d5b543ce08570ee7a4288a73721f4b8a1726e7cc419391163c4469d738e374d798b54c33c7aad618acc854cbe9ea308669da2ea9a99706d9aa19e4691f26251ccb8611351b62348710a1b6b88a71061e44d5531536543f4571e6ab89a9470cf5749c867aa619e3085e8a615c288651e6664ca8830f229c910574249b64d4b585b16d21c54ca92fa18417c43a6e5e86eac2664419132761e4ca8571e622c768ce1cc55c5056d17565cc5ac62a67a47086936a5a4e896128e32eba9a539e504b1b2208d3d46a9b132e29ce88d8aa658c2a4c51561a62d9610fd6542b8631e61cc990e21c21e63d4a911a278669131c22ba6a8549ba1ccca8f11fa19c3e86307522c7695a1b65d4338830b25c4cd9a532a574d49310a262cb088d1ee2058907a97a31ea987aaae4d454d3702b9a6d2862b2a18cd393b1616243747d1da3c4988f361c1ba7b88f95333c6a87b95a16c7a87891621e7e8f316d5a43993130ebf87b8be88b1fa1c4bf9356d43c4871612a44ed9b0ad62422c671a5654cc8cdae214439af20c53343dcab97135a73c5584f34c7a869ad22a4cc87a9fa18ac489ab9269c98867ada152ba8798ce1ccb08ed5ec674ae9470d3584ca8991523b4279cf26e62c458ad2f6624388f31ba4a8b795708763c5a547336694d3869ac218aca85114e2ea4a85e93213c334ad1da20c3187d2763c42b87131222c3997b11a37543)
(br 57
(k 4 7 0x1566993219a5697932263430877)
(br 74
(k 7 33 0x26a4c4a39611eeba876a82314ae8790c321ed28ae9c220c9d866cda9a6b587a96116c30c7b0d30f530cd50a918a6e834cc323ebd83d4db34a3757f15d19a468654d50cd2be754ca90f5d49d8c511ab48708afad2cb8a0ac626a47c2acd51ba264539e214e314b18a91e23dd89054c7f34c2acc356c2a4710d99a63f4af93921e4d4bd88d132384ad96139e3b58f0c31c22269d9571413b46e89e0a93dc7d0d33cc31463)
(br 76
(k 7 41 0x36d390f15c4e78152d610ce887bb36694c58810ba1fca08850826d41155d11f58c3d95314e19e36ca90f71e28798905e85f28254cf537436ced10f1f44187909e2a62da6e9410fa354ad07bada30d430bd1e22826e8912ba664af94710e3f4459370fa12c9d97f0be3b4a990f56c3dcab10f1d430c9a8ed11aca81ea5e8a90ee124db1564ec9b8dd0fa47caf94326a21e768ad3143dc630c3584314f3)
(br 161
(k 7 38 0x3862d34a262af97a6bc51d972d666ce387abd2624798513221e4b09790ee1ea9a83c98a6645ad7b079724279951352a4d310623411aab9611e27b830cd32b42f4dd04196932257c709b663ce48f33121ec278510f22ac2d97b1162b4468f11864893b0fa1c4318ed)
(k 9 60 0x156078849234e788155c1ea36ad219abf829a722f2e890f0d3116ba8b4b0e36ae483f0c25b5169126bcbc8190b661cc697f0524c42f96b32e75cad93b2e23c42a9c9082114e897507e3385d10a10c3e8ed1391e2a08a38fe2be4ecd6ac628ec58898cd54c3c50593528e5048f9c91415d45e57d2c6ae83f436cd5334408850fe155e90810fe18442b361121026687a8fe3c47697931a58c70847a1e4d5a504299e15d21c379ee5fc7695321ee38448fd11a21d610f52ea214a990f2d6184339131c21aaae8a9a6a5fc9d87d1da5583d48109a4e42e8451aa1022c95338e584c687d1dc4183f834cf522c4297f3743c46d9350d23184594e5e8458f20ed2ad950d30679163c8879c230c1e48f08a664ca87088f5f437876879154385a50db14434d470f15e422c6331258434cfd0db1dcc50c51ec22c5d4b099154c8f97d1c267c308fd18618623c670dd62c39a1b4d351c30d3b07f2c614e584d361c43cab0cd5ec34da50d319e988b09ee18a22c315a50b657c3e9632c23858908f0fa314770c519a318628f623e4eccaa8220ca9066d0f1a4468fd1863362e8428a218ab098708714eeb869a6e0652a4630851ac29dcf06f5ec2358b31a10ace84390f6b430c450a9184c88f70965a4448d507719c4793b1061ec4089e1d72ea584b197a1e2bc87688e5ac4d58d2fe6943c4770c61f49b95f1aa19c45866d573dc5058b19b08e4dc9c9412627a4b095f35ace8571352264684d4f75ec5d47e8ed51c3c4d6ad26649d85e8699faae9890a219454c6d98611630ca70f720c278618f61e4ca9221aa388898668f751ca987f3d2744b593745a1023c57d0f5654708830ca4ec3dc78aba2ba3dd890f718633ca921e31e4e4ae9d12ea62c87a6a0f528e69ae221ea087890a21e76821e6797abc89a90e0fe54cdc9b121e644a09392fa6e8898989ee3886a8fa1ec3195a1a62a4558ed0ed2b4f3))))))))))))))))))
(br 78
(k 9 38 0x15a23e5995919a1644687d0c61dcd28a90fe24d0f1ea1827b87b9e63743295b0c52acdd55d7d3666449890f35a5041b9950b2344c18ed1b624c3b4a91356940fe9a97b332634ca9b328636d592be2b224cab19a638ae93518a6488f8d122e5049b95b135156638be0ab3dc47c458fd30c628c918e5e8ab91f276c986e8b693b354768f510f18e458a0b621aac8856b2618e3dd890c73242a4b10c61946096958c1667bafe1862f49b8ed13b36c36cb68323f436d412fa37447cc50c51e4354cd02d9b67a858cc764c18e5991632431cf3055adaa194729c1575a45e8fd3544690f27617a5757d272b085646d98e4ec7995d19230466b0211331c7a8f309aaae3d4769666b42e9473262acc19a516d58c344bd11357c5b5310f5624b49611625a86186898e3e25a9610c6504c98db19a5a4589020f72fa1b65f4bd18e5e5350552f2a987d0d526430c799c93a27744c9d93d273cc18c76ac5f4c115b2ded286390f33e2ac799022aea18b51796242a5d509364c36c60b0258ce69311ba34ab087a9d5504504bc8f571418a2f5573243f4ed19a47ca394a17a0c555c7989317a23c3b5350c54c457d630bd6ac15261b1626a384ad09898ec186310f2cc30d7f13b6242f4c109aae8ae8ca282a398116a3f4a19911ea2c48f8f12541c27b83046a9ee6db1e0ed0d112a2d46284197a879311fa36c5398614ea0845ad24dc565472863d4374539ee1eec087731e1f447ca519714e2d8f30c6156c987f1624383f4799661a23dc6285f1ba2b44993143cd896933e22c85)
(br 82
(k 8 37 0x1e21e23b87e9ea26a4991f3aa2a43d4c310f2ac3c53b0af99e3442c8550da44c3c9832d42d58113504399e7897a2723daac9c204ecd533cba8fa18e5689a97a50c55cb510f6fc33d9b3062dec38abaf6226d598f1593848f97764c3d5c50db0c31eaacb4a07897a9a98a18e43d5b0fd65455d470cf34a7687899a344708db1ee1fac4878aea2642e8ad18263d3530644ce298b26e67c798ed0bd334335950c347c33d931ea4c4559a528e5657d17d15b06297aba9473b46a8f319e6242cce15845f49899f0ba264c48c11b62c2c6895316664c38b0a1e5acc19a732663cb799734a57ce08d11aa54cacac619d4d47e8e12c21e25690a26a0f34d4b31862b4628ab12254c8b9311aa3b48d0e116a2a42ccfd15656c618f311a344d285ea7658ca391f19a314b099218e2e66743c845a1e47d751ea385410c71994e4dd)
(br 76
(br 176
(k 4 13 0x43cb393b0da51c7b86e9a6604c19912867543c8b5)
(br 90
(k 8 37 0xcf4d43f5411b42c9390a944c9a8ed5b42264393516c6383c8be1babb876a7662c0f29aafe11ec387b0f13543dc61a861da1e821cd30dd14c498b308a61c3b55326e4ecda83d2fe43c3d8c71aa1a86987917d3d48d03d2fa4d445856926c986e8d528639833cd31924d45d14117d17a6985719221c7f03d4b31261fd573cc30cf28aba6a448788d52441ba3544698b1e62256d2143dda509130444c798b18f3226768dd0a93f43b5a539a1ecc506995708b0a65997d1121cc629ea56c799bb36e694c98ed51c34c59cf557c44cab0c760c4a8b1)
(br 192
(k 8 35 0x7a8a734c2f93b1da19534cb3061966458b599b63c30cab14727214eaeb1617a3259d0d317ac987ba6e186bd99f0ed624112788dd28657c9a83499e56834c8b1521a6b591f34e7a9391fa794988695b49d9b51566644a99330e4dca1b22156654374f71ea19e45afe11e0ba9cab61da36cc10ed744798b69356941ec575530c91e261ab21ba15a9aaee0ed15a9a9370ad2f4af9a53125f434cb331c312b689558c3d49ab0607b96f51d6d1923cc768beabe254a19317340cf3c4d311e47ca38ab39a58c389392b65fc4a9ab1e61f49d89318e304b1)
(br 88
(k 7 28 0xf51570fd34c3d5412feb886d1aa244a991f18218a9c8598f71ea50434c8d11f4c46099f2f61a65e878a722a4ad8c307a1ea62ada3153508a754da9633ca774d887d21e3049b87f0c617ccf9392142b46a885326505430d31943147a88531a1fc328f11ec5bc7a9561a631c34c6185112231c9d8c126e50cb318a58d590db2b24a822cf551c29c7a90e1aa498f3)
(br 89
(k 8 34 0x3243687310e26a6089a8d262c3e87e98a21e6797f2e66c4be87e9412a433c6a8ab3166343e97f2e665c8b8c515c2a5a50c95ec21460ab21aa9b8548e24ec768c31e608d1133c46a93734c608c504a62c3a8ab21e18b26a679ee3b47991619e1e26a8f30789aa4595a1ea1ee9a9891da1ecca84d4d354c4d4a70db1d42d98b0f51f4b986d982276b58d50f75ec4a9b734a2ac9b8f363c5b46d8ac9aa5ad430beaae1444697f32a694a089532e6c4d993b0fa3ccae8ed18659d4708f9e21415bcf51865c4629430ea4e4cb87890e18adb86ab0e1cc51c628d536c2a57f0d52bab18649026c43f57d0d88c534ca397729c34da50f11f479069072c6b3d4c49470e215c409a63b40d2699b6144608ab3621e4568752441aaab8f31da6387a8798679e26ac429aa498788f30a72a583)
(br 193
(k 5 18 0x5b4be8bd12658c9d84d10a63cb39773562b4798f510e3c4bd937)
(br 172
(k 7 30 0x1922b45e99515645c459eaee97a0aa458619566544687312a18c3891e09333c6f0c93cc3d55b32e15d3259910e43cd31352443c57f16f5f429d6313914ed288509a08b3d4c505e895574879821f41a6539b626a3cc558253a25c4b19770f630caf8890879aa644af8790ba1fca71ba314c7)
(k 9 49 0x11318e55c6da261accd86532615c31c8f2ee164e988126e6c4a713517444c9caf618e378b8b2e1ea3185391357c36cc51131eab18bd93533ec58bd9391f4bf889ae611f2ae66cc724c574cca8e0f73d57d11a1ec2ae3d4d31355c4c89c328e6c4be91759c5045f1da1da1a6538f126e5dc3b83991f11357c3598b26e1d4930f517c33c8d0f530c1da499561a62b4630d32b6bd86189518aa395212612a7a9e61521524991f0cf5cc23cc32fe57dab06d8a912a12a2b46934c3eb1e0811525046e9a61526190e1aa4d4e8887b761e43585d0ca66cc98f31564dc3543499e21c4686328e5f4d58f520c18662a7616734c4395715233c1ba6998a1fa47c498ed31c3158f0f30bc319160dd3d47887a91e2ba3b83d15d654379390f53cc4d44933a25433cdb08b12c3d8891063b42f86788998a6382f08f18c31c7d0da08a6a89a0dd0f710221c6a95ab686e93536c53895362504559d32d6a189a87b9aa07936ca71da1f419e499562a64e4b885d0fe135d11e679431d3731e5f443b1a15b5bcb19b10c55f476993356634a1845a1e1343dc936940ee678db0d329c59d7b102114c886d0ce2244185f0f65dcd88549ee1f4850c304596f5c41ac5304e1fc7e99d30e0f4a093b1aa574878c523c6487a92609891e548820c222c5489358c23c618960bc2f8a088d15a1fc630a926a4089aa863b430ca09b61ee24c890fa20c3d86d98e26a4a84d4db1ba3547a94e0fad48678c70ad34c4697b0f53c45749556c56c9d88b1da50da50a7214bd08f9564ec679633626a417a7b91f29c798254a721c36d430a71e6c682a9061dabe84d11626ab38c33041ea2b48f0f12826a4aea2614e638b3926654c694323e21419e7a9ee3f418e5399136c14e638ea1262887b0ad2ac29cc127630c91))))))))
(br 90
(br 74
(k 6 24 0x4c58b4e4b495b18a43cda9471fa3b463876a3e2724d4b495b18a2a47e8b31da5582f46f58c4e4988c32d24986986a1392f4770f358434d8911a1f46e93b0f5192a08e1)
(br 110
(k 5 19 0xa931c7e926286558768c32fac58899aa134d28850f729cb083b5435c43dd7f17a43c3d53b1824dc68983)
(br 180
(k 6 22 0x2865d45d4b31fa30c788910f16245f4d10f56343dd7f1632aead87ea76186c38751c214e5b4b390257c3d4bd2c231c6a8c1)
(br 193
(k 3 2 0x15657c2cd61)
(br 176
(k 6 23 0x10a668a09ee2ea678d5175244a389c97a5985d316194368669a61ee3b4ab0629c26255f1473122f85c4c71f4608d12b644c7993b)
(br 85
(k 6 24 0x2f46997a67ada7a8cb9661eadb93738e4d4b99411753dc2f498b26272162709263262cd8b0f72ea10e384936243d47b91a2da2c4af9953266bcc599726ebd84682f4d354d472e22b6be89a9a210e43d7f1733ccda93b)
(br 89
(k 8 33 0x26a1da33c3c4871a6a98538c31bc5b48d14326a3b4ad1355ec3843dcf51e2c48709532263dc750f119a69cbb9c718ecb8538d31865e87b83b4cf55c930899da34d8f1b334418631c70aae1eec7b0e13163c8f96f5ac19e30d355c42eaa9ac62861c29ab1626aba973362714f49bf3824c5530ea7ccd585691a1c24d579135344bd9872d65c43c8732ee1c2c4afe69419e9c9753825c4da8cd5f42aeba97d4dc5c4c58298f758cb98698e12f48fa821ea4d4f30b78ed34eb69412ce6945b58b1a230d4718226a3f4499aa1314d53b)
(k 9 39 0x3b455d353c4708aba26334698699ea6b56d38e1da2a656d6d58c4dc30c69a7247d7d0d32a6b8844cf51eea08699410ed43d8b0de9c21758d07a9021dce13321c4ba85136a4dcc59312e243cc31da1c249aee1fa3d43113726a0cd1c26999e3f58f0c318ab98adb4a2a62e249b260c395a5c4ba93518a698ed50c2264d4379a65383d4c31fa50cb88f720c4d47d03d916798678f50e66b4c59434ec14e3cccf07e9a6498e107a9a6324770f363c5051f2761ec5b0d30ed3d41536ccd329c2ae6188b2b456c830f53dc2b5430ed5c423c671e2186668a088b47c38434ccf16c30d3b0e11ec34c7f0f13cc3e90e0ce33c3a8731135d43847b3766b44ec67b2a164c387f0ba694c787d32616c8b8f526e144648f71e6bf84e4f527664cdd9a50fa3f4c398d0f616cd397133631cc597314e63c56d771ee3826499f35a5fc8f86188b50d7b0499ea3dc3c49a95215a4586994e17d1c2698ba08f30d430a73cc3cc498e61ec30c830f31f48d07994e34c7e9aa19a4d470853a766883b49307689b99a568f13d45886994e1f4798504f526aad85684a14ed284d4d318e6882c57576435487a763f4890ad0c319eab84b0b26d4788d1067aae538698a72bed699915764c3a8932761f4ad9a50f63846a8568cf3b5470c71a61a6438c33043b43f4d31413846a9351261da3849a9e90f23547895a26a4e57b0d51e61ee53a860733b47e9122ea3b5470c31e64189a8fa18a3d87998e2ea5cc2b445304224d1276488ba89319e3047887d1064ec6a8fd23e50cb88c71865e8798a70ae5c423c9a89305729c8b8de9355d44ddad3166943d4b3abe23e3f54721e5ac4e5631825c43cc458fd0de694469d92d651d411124c46a8bd34c116abae61ec4187d1e24ec85))))))))
(br 88
(k 9 43 0x14e7886a9315d43e87b1a2384898708f11ea2ae3f48b31211ecf8c508b5fc664c10d35c43c56b0a91c434cc90f534498ada21e468878d3182be89aab64ec1ee7aad21aa166788f524c34c708ca1923c467b260cf23c3dca71866d84d4e10d33c48f99f182144bd8cd4e419e34c5e9663725387d38e5dc5dc7bbc61742f48f0871acc18ab8bd5ac3c55f33e18abf91f05e9a6548d689a9e2c48354f724c34c7eb321ea4687aab62729b87b0a91e2618c1056a2e328ccad24ec9107a9e26a42e9771aa44c709e126aab8c8ade7f4f48510f56644e62d1825cc668c7b761ee6d9e505cd3555dc13065acb89315b43dc87b8e33a1fa87b161c44d4788d52d6272ce9c13d24c57f15f2ea66c9c8d52d65c49886996f50df526e21e44d9f0db226c9836b122f29d8788f560411e9a91a126384baafa19a68833c459eab4b1a18a17a26230cb315a9a8a992679c3f55f0c34dc36cc91a244cad98e2ea17a9a8c50e124cb59711521ee458b99e233c669931862ea7a89caf61266487ba8e18633c8f1351eabf86990e1c2328d111a4ec4d57d2ac54c7a88794e1ea6d9020cf2cc7a8328bc97a6987b1b64ec5c4810f5664de8710f5324304c30ad3443245698e1ea34cd396b1566f4c59797740be678ad1ea439431791ea4dc4886d67c38455cd327262cc197f276628345571aa4989bab618e2ac619ad1ea64c498ab9a62eec08751b61b4449b53eaba94723e6e4b4822d6d33436d7d5644e49893b1c2b18698a921e634be93b19ea0834cf10bd36c688788d321e0d43a887504b493b192234328a91c24a8f3)
(br 89
(br 99
(k 6 25 0x54c61a6a71c4d5672c2b78cf15344c1b8bab4e6b454d6311324cc3889a1e69426a6aab227250d832e206a9e24a8e16243b57d0932de5584c4ed126a08f30d519a34c709435dc15a3c92226e33d69)
(br 74
(k 8 29 0x3567baa63040ccd30ed0f2bb8b79aa2261e4a71c24ec5659713b58cbd19a21eac97b0de4ec538f30fa60cbf90226a1443c92219a50cd29592763f5950f10d32f46910f1ee33a7aa822ee30247a6e2ea3c434c8f9aa3b4ad0428ed1e2ba87895a1a66a869ab23349d9ad26e6fc709ed6443dc458709a6734408e22ea244628c11b633434cd51da3cd8f0d32ba20d8915311f574c09171c22b4d99891525cc9b87b1e611c388c51925eca18ed276558ae8912ee6046493b09e20c559731915ed470478bd1e66a8e127658cc78ed23419224434aea20470845ade50d691871b63dc409751da3ccbd93b2d6b08378f715c334204db1c261893)
(br 72
(k 8 39 0x7a85684399e78856a821166287a90a1e2278708ea1ee298a70e2ab9bf3d26b4c59530ea1c41691709e664bc8fd1a247870a6e2a43d8f304394134d5d0d361c3d49ab4a3b41ee78a1e0f733c8310f4ec58d830e60bd3f4ae8ed32e6c4278f32765cca199d36c19e384f71b6558344f130c22678af61672aeb68ed51c1b6698a21da38428ac21a660862cbd2de50c8f9c727658cbb96b1267a43d8d10e621569078aae1a4428f33ea1142b9832f644c279790e22acf09732763043a8db0e669462ab22d22b479)
(k 9 49 0x4e434c8f939634f121cdb40e6041484b33a72c344ad35e1eebd86f27274c8b8691c2634448569aa1ea6791355cc1847c6d8d119e355570de6c4db96751c3c4708d562426aa999b0923848996728eae8b7b160709fa7bae66941433d4ba9b733276c8b8310b2384d297b30274c3f55d34c34cdb0ad20cc59730f61f43888121eb483841581599a1d48f1b61ea54869896338334850ce2885698218933c5ed473165dcc38512625a487afa2ee54d6307e8d534c6697a0cf355370be8ad3d45e98d50447cb494111a5ec3c9a532a344679bf38e6745b4f50b499a575471cb50c2049ab1221ecb8a3b0628ebe87a9524dcb995613554c2a4fd0668c954cd3a1e6acbb97b26e5a4d298928e384379415fc2a619a56889aae0fe3982f17d13c4d57906e2a64397b2ce6987b9522d2a18832fe60cd291f2e61aa60ad61c23543846a86929c678a95841b69a867a82768a08d519e9d86089a95258cc5971322584cd9ab3021d4cb9a5262504b98790fd36cc31e60cf3d47e85697a0e13dc7e94326e5587aa826943f55d23e11a9d9631061cc768549862a63b50f2c215a1e6538ab99e59cd510f0d534cc122c33c3d48b0cf1528792619a3ba3985691613c448ae82514e14ec686d0f61d4db9dd08a3848d0ad2142991f0ad21c1b8511b626a559a51755a455d372761aa4d4a3b3235a54d710e23160e2788e15e41aa668a39a643d972c227647c2346a99abf9830708ab3357309a0bcade1eabd9a66280ee45a6a59c9dad61753d48f8cd175354799732fe5ac3898d2c24dd770d51b66085d4f560430493065d3543cc30ad2eabe849a8658d59))))
(br 172
(br 96
(k 5 19 0x2ee34cb498b23e1fcbf8c929c568898d33749d8569865f46696330259ca18db)
(br 176
(k 0 0 0x0)
(br 190
(k 6 38 0x34cc8812b26374125a54021ec8b8731b67843e9b32ee774c093b19d57c605990d16ec3dc933060e2bd98b34e276b1856b1a57458d752b6102b38d2af21b49c97f1c243c798c7)
(br 177
(k 3 5 0x2449b8ae95a4ec87957)
(br 99
(k 6 27 0x24cae9131352547095b2f66cccb9831bb1e4bc9a50ea43cca9aa1443f85913536c4e4dd19319e2ac5698a2ae268348ad2ea654b395b39a694bd8591e65e5811735a48f8cd)
(k 9 44 0xf50f31ea1928b95333ce28f70d23ccdeada08d3d56717b57c2ad9908d694cb8890de21cf698d0d126a51cd38872ce618bdab60d13d56b2d2698d510660cb993b1673da574710d310f30c09a9573d48f30cad22c1562b48b9ea5ac9b93b2b643c2c9b51c26f4a1b2210f22c4d08b0708da3dc3f864c6b0be44c3090f1a25c4ab08991eb587aab60c2d2847ace0b48b8370e121c344cd336154cb9a620c354cf10a186538c92f433e5bce188b2f6156da9a50ce334379530e213c879c710e699d527615c419733065a455d471e665cad8dd23e4a89a8a187ba3e54cee9a726ec5a050d321cdb87116916f2b439b2643c3a8b790f33669ccf82b08a6b44a87526e57c4297a0feae8ab95d31a224b58f379447ca1b6633a2559530666426a40b9a0a75b42b93531633c6a9920a195aabbea0618d5334ab69426a5e94327263447d6934ad18ceab62de47c678c32da272bd9470f11e429d57135874878752b67d4afb2e5cd7510f1ec0ab17555d9f0f56649c86887f6345a4ababe6942548b0f21cc2dac99b70e6cb8690cf2ae6195b0359c2704af95b2e21c50f15721cd324c17a15a789aa17a7b8f310e4882aec989ab1a644d29a7376734cd97123e56cb39972f662c3991736643c389a61573d470986134a1af20cf11247cbbaae12a3d45e9a109a20c899392f6694ca8690569ea44a112f25d47985137a9a8dd0dd1ecb4b022262f222cc31e6bf84590f1e617a898fa0d33d423cd51a2186254a710660c1ea61aae0acad96709a1f4b993b0f613c3990f36c37e5e4cf91f31622650c3c87f38ebd917069734345670a20dc1a27a91a1ea3557717b56c5ed3907a91e158538ad24c4387aabe2ba2359908565c4e45eb4a23e29c9111f2545d46899a698559ba4ecb997f0fa384c5))))))
(br 72
(k 9 56 0xa9aa66acd39970e23dcb585d23e549a911651cca84b05a1848b829135354799990a66b4f49412ba384178751fa43c8f03f8b18fd34e8f9a649845ae64ec398ed1060708d3314871a2354a191f1b64dc179870a66187d02e8d344c6d8699163dca70ad0a98f52a48face384c8a1d22626a6a8654a70ee6d8aea7609aaa687ae61a6a186996f28ed6855cae9a617869b1a1864185d08f3dd890ab94133e5dce38e10bd5742b98905e0dc399990b221c268fd28647c689a61a24d4c30a614118689b0e0c32b48932a3cc1e28998a15a3e8ed2fe36d9d0f113b1673155d07b8f15d49a99310a3843f8d12f49510f0ad34c7884d4ba91e4a97f0fa3cd5b0a95840c6ade479a6344b98ed2d64c4418204f73265688d19e19e10cc32ac26a4e4af8c555c9d9471fa50cca85e92a13b43c4784519e6187ba3e276b087b956bd836ca91a65cc468f51eed289c88d0ed29c618db3c215a499821861a6628f52722242f99114408b34cc50d329c9d97309e144d597f1061f4168810ea694268453261746d8fd2c2384498f71e43c4558f61a61566d8f319e22c00656ace6b46891311324c2b4b08612f455c688a73dc6098e0f12f46899110e1ea898cf1b61e41e92f56d2864c43d8753dc59cc718618e70881276305690344ab1ee638f312659c17a5595a3d583)
(br 85
(br 193
(k 5 21 0x2825dc7b9134164c4539930db50cc596919a214be8871ea3ccbf868a76234c7947)
(k 9 58 0xfd0cf0dd2048d08b2b43d977312604608409120f562cc787aa82754da9bb2f26ccb885903a4c4f988b2d243cf48c51c22a6668baa722eec08cead61ea9a8878f110f2b489b2629c374538789eac686a8fd26a3087d2765fc3d97a1b68b854c8f33a6bcae84738244caf9371c26dce197f1ba4ec989351aa3143996b0f645cc90db20c3f451cf52fe1ec3b8e111a2249b9352763743e98925418b2f4dfaa64ecbfb0e11628e6687e97521c4191707099a4a8788e165434d350f5324bf8c11ba19a9d9860b62543c50f106184448e10f6234a90629ea57ca989a9eecb8988a0aba57cc087aa6a5e4ce93b28e2a46e93717cb697a2b47b9db3c674cde9cd19e214ea997386254d99bb3ba4dceb9bf35a2343c53917550447db72e262c1eb01b1e66434ca911f3845bcdd1755fc4e59534a73cce9c73266d4f499f0d32a61e4d69c138e604f49b10ea2ea7ead2164c493b2fac885e87ea3e315610cf12a5acbb9891950761bc9a87f36ccb9b91822b4ed02147887f5d4ca9793ca64cc79b10961cc109c30ae6344584a9127a4db9c126a7a8cf95204a9926695a304c486111a354c88e11ba71ccb8a72c2a1850cd328e0dabe8cf9ba304d111f1fa3d45dd471391aaba867a6e2a43f4c11534d43e867a7615a76ab62de06e47931286704e19933cc3d46784397a2ea4a85f10f57c3e9611a215c468730f2314548ed38e56c6e913276498c98cf12ab9865cc3a3e44cce8aeb122a6b883dd9d1dab581fd1f1a6272dd8572d23a8baabe33447d9115360433e4aa860f75d4768db19a5ac9b969226ca8cfb260cd18a5e96f5dc3dc668f623e22d790f31ba548a0afa344c7078aee5743f8dd28657c619c70e617c9a9e31524e462854a765843dd0f0d32ea51c39ab626a314c108d1f44dca1ad6116c09891da1ec7997315b31c5744a9a26357b))
(br 176
(k 8 35 0x5d445aea629bf38e5dcf08d50816b4325e50d50fd31cd89c331ad2830ca72f4b58d6af61aa43d690db35a5ec47cd357c29c6a982152bf83dcd524c29c7d2761da7989b91a1c23b47986f18e898768a90853544698d5e4254384c533a5a440b121bad787e8a928e6c4bf8ed2be5ecb48f3276c58628d36ac4ec639131e6c184e4a71a668826876aea34cf08493d25ac469ad1e64dcbf947312c88628dd59c31408f314db1a63cca911a5a4df9791a2be84a887aeac08304fd0fd2a58f)
(br 83
(k 9 44 0x768f12557515333454c36d575746e863ada23e6886387b66c36c34cc31ac50d970c61ba4087a906152e086e95d1864984a8699431da6190e44c3d431cc3135254d29412ba47844cc71264d45d1131f43d4cf26e0dd1a65495d0cd152b98f50f66287b8f114143d8b0c50d32546a843ca921c6e9a51ee50cc0b120669a61bc3b8f70d336c31d1331a5cc879930fa18e4984a8c51ee438e0b2e76d5734a33c419416743d45cc7e97534a4a9911a250d6915309243cc4973106174c98fd28631c6e8f70f63b434e6a8c324c1d42a4930de2d8898cd18c44d410cd34431ccf0fd1266284990e1f4ad13507e8ea2b4d31aa3dc850419b624c4793715a2143296910e3c43186b1a233c186a19523147a98b2f43243d5352861cc372a99c26fce19711433142b47b1aa1fa9b87b8d362c47c7ab3614424d73175286ce840ad20c534c851351aa68889aee10ad49a55e426eab866cc54d434d9d34e68c5d57713761cd69a51a2334ae9792625a4c5afa08633c7b8734ec4e48993b12a4dcbe9352825e48f83f4c91027b87d18a3b43d9432341aa6a5571ba21c19e9baea3147e91f06a8fd34d432f214434c850fd5a430d7315362c272bab02302b1863b4a1f49d9821b62764e47e87ba6aab87ea82694b985eb1a2fa5bd8b13550c608ed0f6c78638668c72b4c48710de314225732f26943dca92864ec4287d1da43c788871822625e88315d1c2468fe13518616f44d5d135286baaae2ea43c9a90608d43ced1431ecc09a50c35f4c5a072d221467860a761f48faf60cf55c399690fe3d49d9e61b63c44788115d0ea54879aee694bd8bd864ad268854d912549b8baa862dec58c114324d4713119a43c9dafe18e26a5e84099e10e669430cf62c34ca90f647c6e8fd2fe4ec8b0f521e5fd83)
(br 99
(k 6 20 0x1863c46e92a768cf1520bc375810f123e3747b0cf1aac48510bd152a089aafa6943e8f31260ed24c8f8fd314c18678dd2266d8b38fd5a4374e1)
(br 62
(k 1 0 0xad)
(br 109
(k 5 28 0x1eacd95d2be18c309973227a4d28cf1921ecad9131e64ecb194111213c8f8ed0fe3844a8733020793b4c3)
(br 193
(k 0 0 0x0)
(br 61
(k 4 7 0x2b4689528791f28e374a0881)
(br 37
(k 6 30 0x1869c8e11ea3f8c10f26fc6e85732e6443388525430d3513518cb988932a63cc98832b64ecbf8872fa5047687b99e3cc628d1)
(br 210
(k 4 6 0x11e43c678c31fa1a662941)
(br 74
(k 7 28 0xd12a50f1822724d4a096923e1c46687b93535467c9ab021eacc8a993528e58ca09c36443547a8568cd5d42885922e70cc0997282c686693563c4d4389021aa5a55b05e24c630ca6d4879a13aa2044298f22651c8f9632b63c4a08711243d43c95d3f41b8870c3624d32761aa6e9a9047926798c5)
(br 192
(k 6 21 0x1ba5d4989793d4305351ea4986908915d44c6e9521ead68ab8c60fe389c30dd15c7683c49321c30c730f2334ad8618e110a4ecbc9313363b48b13519ebf95a1eab489c93b3cc3d517)
(k 9 45 0xcf089a6a06351c989710be5689a97554c15cfd1754dc54d8b0ad634262548de22c3983787326a2e8a396d65c2aea38a90e65d57d0f11923a866b326a422c89a821573245306e699ea282ae8ed0f11ee87822ca93141a662885352224d19972c66649b883322ad8678e162417a7aad22b62f4d522e15a334d10a20bc38854982478459e601e4c308f634cc9ea0dc7087aad211ecb9a90a61e2c99c705e45c608dd1aa5acc49a63cd430569752fa1cccb98b2f630c7e9352ba4dcd313b31431513135226688384ad08f5d58d0a99a630dab02a1162f434cf11242a4ca97503423c89b8a1441787a8ad286cd9891820fd2f458ccf18243c9b847986d68709e65a41ee699aa19eb9af204d45e8668bd2a5572a6634dc97d2be624458b6ac62a6d695b1a27a917157384a08c105e8b67e90f1ba354b49a6c780c92de7a8469132f42f4f11355f451dd509e574d331a3043988318a154879891aa45c8f08f504b993b1ba3cc7680f22ae47c8130c30cbd1ee699160c14d4d167426a3d4c69913926c4fb95a2da349171165f4e28370693147989da2630c5754716326a3b5750f3186226568ae19e3dd890c918639834d6757c3247ab3a1a6ad85e9fa1866082f0e128e3f48f9432b63b43288b1241167a87719e58c988571021741483d106234ef9e92e643ce393b2ce67489ad2112324789aa49859ce110f226679632623f4234cd0f75d42d85328657c3185d1121023f8f30f50ba4c4709a607aaae698ed23c1e4768699eac68548d31821910da69aea1a63393b0e15fc37456b1a1864188d19a1846897a26a3d45683b0a20dcb18fd35a334339730fe71ccb8c10e65fc7690a11e3dccb96f1ba1c41f99b3d22346694721e33c568ed63c0f323cb787999e2b4a91130ec33c5732e144e396327620c7e8752e61ccbf8ed64c4d59d0cf2ea3287090f47c4d44905e5a487)))))))))))))))))))))))))))))))))))))
(pb 5
(vacF 133)
(up (br 127
(k 6 35 0x9d9a25a4ae9af12a5d43e86934274ccd19608d2eccf1e62c4be8a72823bc4d8ce98e18ed1873af265ccd8689830e72c5890cd29439cb19421a2734b1b1e1a258c870b1306c98c7b221ce21cb1b0a15ec58a3)
(br 90
(br 163
(k 8 46 0xcd55c3348d0b35dcb08598d325430da319f614a98aeade2ea5bd890952ae2facc9815ec5f4d799b1e239d670699ee33c788cd2a4d38e49611eedc87b8fd63c2bc7b96f62c24ca70f70f715e2cd5d34e5c4ba9532de20c9b2e64440f7384389770baae87d10e334c79a72a62cc498a93165bc418a72f45d45dd5764c4c8788bd10626c3e8cf3243d8f50e71a6234508f12c42aeae9a21c22bc679813cc2ea78867aba628ab8b69fa4e82f4b0aae4b82f4c33043c4ba9611365282fc0b46899aab8f527c33e79b062763347bb5a0bc95e738f72dc3159716f19e55860869aae2dc559aa18a39c7e8b332e65812a699d71e2ab9852ceaf84ed812de17cb08853267c941)
(br 79
(k 7 45 0xb31e69c8f726a74c4791a1fcbc8a130a2b41e67b93630e6486792a1ee3a8344f15f4ba87bb061aab287909b1a25c8ab8e658426cc113b3f42c47989b10e1b44b8c135a0cd2bccf3141994d4cf272304a50cf29c4d473b021fa4e47a8b110e26e67b120d51a27bb1627656cab1570f7574518790fe3248898127413608668aaecb833cd12a43349e8ab2f4354bf15d2dca995f09b31ca08344f143c3d46690f1aa5d4a08a9136618f9)
(br 87
(br 85
(k 6 31 0x3326144e8cd30232c4989934c9e9750c233c5850f1e2ad98b1ee70cb89b52d6634c99af2e61c23d5413062b63e8a09aa30e9d897)
(br 96
(k 3 3 0x32c4d8fd0cb0a139cc3)
(br 106
(k 4 9 0x1374ecab9ee3cc5c8f90e634c68941)
(br 75
(k 3 4 0xe71364f47c8c3)
(br 197
(k 6 20 0xe139d5d1e25c479ae2194ec8b726e5f53b1ee2766687b8e72f4e591116d19e664de8e763c3dcb7ae6272764b29734d4574d114a3e44e4e48f93d4d9983)
(br 102
(k 5 19 0xae8b5aae7b98f2ee2545088114a43c568b718a7087d1165c4ba8629e260c658d1)
(br 104
(k 5 15 0x2b4d33844e8b73325c49d98d35e31c659350e1574788c5)
(k 9 45 0x3e85991e1d478cc799910221e439690fa754e284d122508f126a1422c5730ab9eab687a9261e26045995a1eab886390f1843d4850e71c26284f4e130eae8ab95d29c11734d3d0b13d49b0b11ab1c27e93d4ec384c79a526a3c41ccf535e5f4598a72e221eb594161443c3d4309a64e89c8d33ca0a4b48ada7a2c43088b2f61cc6b4c526a1fa9d9112d62faae8b195d6145b8698772d6c3859b4a1ce4d8f294e46939384a095721e39c4f47301921c2489c8c2166c79110fd234b8887906102518ada6a11a1696910a24c14261aba3c42cd3b18529c5747895a2ea6289d93a28239c7d1364a8324c30f13662447a99e2aeae8f1ab60e64989eb7e2bae291117a2dc574a0b0a10f2e261b022765397313b5ec3f56f10f5ac3249d15761c6a565136bf85995d31e3c4499852822ba538639362825b9752ca4dcb49712222da7ab1a16755cb99b92ee31c8887a9ab504b285ea76c987096b0b327ac789b27627ac6ac22722c63d4dcace4f4d299326e5d4539d511a0e1254ae8c534c449351e216f3c4cf12631e878739366d4282ad93b5e41a6ad8d2aba3c5850e131c56d7313d6bc4f5611392764f46110f5c443d6513a44589073a7233c78850a6a27a648c72c22f4990bb96d3269e8ab95b59c5187ea6a5cc5688318e4ec43d4113a22c3e9721860f12c4baaae302878fd1721e4b287b2ee5843a91713a4444d8b718e6585049a93d13a224538990f2634b089b43c6d0f52ae32c53893142794d79b50b7384f90e70e7574b39352f66642cc8d163214c78a717d11637a7390f11aad843cc312abf859ad61865187385992a2782490f18467cbf9ad2dab98cb2ea444b29692e2264628811f24ecbf05518e3c4ae9613cc2ae638a31620a63083d35e43c359412de1b423c8d0cf2e44e9750fa264b89652d221cc38f31ea3e45b9ee16633c3987d17e3cca50878bf39d83))))))))
(br 78
(k 7 35 0x2aeb197a618a738a795392ba4d4b58f71e66987b2ee43c7887c8d31e6628699812ac3cd830d12042ac970ea2c4888b199221e3e9610d33043d4cb0c31fa3dcc18c118a4ec8796e2fc574789870f23e4738f33541423f4bd1f2af87994a1e639c2f93d2a658c3145e91a18a5687b1621d49a8c92fe0ac3e8971823c45296b2ee5cc39ccb1022ac5991121e3f8c7)
(br 80
(br 75
(k 2 1 0x6a8f7)
(br 96
(k 2 1 0x528d5)
(br 101
(k 3 2 0x1e233435563)
(br 98
(k 3 4 0x1ce57579384698f9)
(br 91
(k 6 18 0x1745e8c082d34d3921e574254614adb025f89b9022825e87a93660ce114a4446a83f4a34ecb88e717d17a5fc4d8811ee4ec9a8b12ba5d8f9)
(br 93
(k 5 25 0x55caf8933122b4bb8a737a45cc28a93d47e93b2ba5cc428c714a43c4d9111024d47c8e7)
(br 95
(k 6 25 0xa49e8c355c879772c631d5d1632aebc89c9b3124c189cb122c63dd730ab87eafa9c98d66458d530ad1e628c8522213958c588490e66cc4da822ba4e4810a309e7bd3b384b29752d25c46a8e7)
(k 9 44 0x2bac0a7a186ab88505a1bc3ccad0f62b6878c5af22aeb987bb325acec89eb0a316bf8c9aa62ae7a8f1069afa1756306198ebb87e8f550434c55c8783d30cb90b199e2c461ad21e239cab9022ba162af9532ae5387387399e1ce4297718e3c4b487118618e1e2678e72043847a8de3023dd891570b443d410cf2b4799662eeb886996359433e6996315f2cc4897f1722a4569d10de3c58715b2ae54c678b317d57cc79650c2224219870fe1e23d4799621acb49752e229c3d94120c3ccaf8cd19e52839cc34ec888f90ababa6a8168f314e0de5987d0cd3c455cc098b294419352761a63997b0f62b4b28f92223545b30601598e12cc311220c408912ee70cba9692e2184a09650fa5cc5387e9663dcbf98f0f6354888a51e63e49d8ea1f21ce7e95f26a3546390f0f660c9918119f0d363ca0ac65d4b8969132714b28a72223cc2c69c9ea0f158cf716355c2cd351f22a6574739571fa2b43a8732fe43c9a9111f2c989e8f73025f4bc9111ce3cc39d4162c3d4a50f33549d98324c3e42f25f4e290f4e4c086f1061f443c493326345397f1f23dcab8ababa05733d731e321421cb30c320430d7b2ee4447984099a60ce10ab9ee9d8b790f1cc3e5750f32643d9711e25189c8c32a6334e395f2d66f41895d18143c54d572765c42a9652ea1c2739691631cc3847d1221993849318e4447887b8b13540d67090f222528878de60c7c9361812823f4449af2fa5ecb49872f21bc3f97f33e68c10a7243c1fcb10fa33e738f7061aceab8c5a6a1ce33c611060c2599770c331c184990e120431d730f660c1ea55cd333413957c6796f1321ec589732ee614c197d27a3dcf559431c618b3aae3355d0739c29d8a71693543f473ae2294bd))))))))
(br 124
(k 6 33 0x2aa7239a7a96938e2dec58ad9565fc5296b14e2043e97130625cda8bb31230caf89b2e639ca997737a5e49d8cb182314568d5)
(br 94
(k 9 43 0x15f59cd316d3dc3dc7aac61663d4a312612a1e9ad30a6d41b58b0d327aa08bc88791e4ed5b08127ab087baee1794e55309b18633c2195f1265bcbc95b1520f440abad386d0ea6c4879b91624d4b096b10a334c08b30b139c58c9915d5f49d87d2ee204a0b0e0d61a6738c32a643c890beac657cb590f2ec4d4c90d32be1bc679352d65b81362643f4913d4c59410c29c935276204da97f0f65dc7b8c912628c87aca60c0c34e44395f19e5ecc093d30e6d4ab9ea28c54aea20c33ccb10f1ee3d4d116d1eeb984886195f2c224c59953372184b598322220cb985b326214e1111574688cb276324504892ea2ecab0d11ce5387d44e585384de86995b5743382316d54c30d5f1661ce54c951675ccec89ead621ebb86d132224408a71ab2ae7b9830a311a254aba760c29a69c9b31a2a08cf2ca32cba97e16316d4e4498b72e629cbb87d0da60c558a30c32a46889119e7a8f75a42fc39cf55c46088789b17e584d98c118657c589aa15b18655c8b95f21e4d9532222c45396510a324a09ab2e62dc449af1965d4b88c119e2644089531c31c3594a2ba39c97)
(br 136
(k 0 0 0x0)
(br 96
(k 5 18 0x2e47399e31c6a98b0ca25c489652fe2e45b9690f25848b89530caf8a3)
(br 82
(k 6 31 0xf74d42d83126e4ec33c43d3930e5187bb2e2b62c95f1022c42cccd0f52ac33c66ae21eabd88796e2be14c790f729cba8730b330c3c58b06b2724d96530632c4b8bb27a2c26a8f3)
(br 106
(k 5 16 0x709572763c45b85bad227666879aee57cc79170f12cc4ecab3062fc61941)
(br 99
(k 6 35 0xb1a7a34c12659b1a1354f5850c30a40b6ab90210a459931575bc6487119e272488b114e1e6c389eb122aeb590f15754c23c7b95327a4d8cd384788699a22b43cd690e13143cd7113d2dc5ccab2825944c8cb)
(br 75
(k 5 16 0xbf9968797b2a65046887a99261c3f98b1461dc5b9812c63cc2fcf7)
(br 95
(k 7 40 0xd69d8bc9e626c438430e609ce497f27a2ce87842b021365b83fb0a126c4847a6e2aee08c322e3f424c8b3061e6b589e8d327659830d571e64ec2f8650ce4dc4d8490e222c951775bc34c4d55726e26ce09622aeaf8b6aa6314a08bc9633124e4c196f3022c4bf9171021ec629532da30cab90f26a57d7315b59434571176264b48cb2ea2da2ece7)
(br 93
(k 7 34 0xaf9ea788b1a761846483d0622dca08811722142ae619fa39c25473afe2deb289c8da61c1ce7e9412dab88b196d5cc1664e4cf33439c790c328c33eaf96f2e25f4b58a95ecc18ae9ee1e287887aee1963d8ab14e0f533c7b9a218639c9b0c19ce62961)
(br 77
(k 7 25 0xf539cab89eab627abf9992a6708850f65dcb29751e64ec3cc709173242c47098a1ea4ece099a2de22eb18cd3d653843cd32c64c89d8f52ac39ccb0cd2dc27a5944585310a324b88a72b65e4ba96918a16c6589934d5f0f760c418f1)
(br 91
(k 7 38 0x58caf8cf0e10b48b83b9866d4548ab2f660410e7aab61eebc8830f61e4b08352d65c4ae93518119e3dc930ea204bb97f2e64ec4eca09790f51faa988936a65c499df39e1e4618730fd1a2b39461861887b8fa32487879b061e6ba87999639c43cc5)
(k 9 43 0x2fa39cdf89caae1b44496922e2c62553927a614f52ba272cf87b9526a4449ab33c3d47d15d3cc34d6b0f55fc55cf12762c643cab9920f54e49b9a32d6574879352c22a6b498b27ab789d8ab9eeb985753d1ce53834d635d443c33d632c20c4b586138a2a4b99351ee694be8f32ba4ec3d4f162421e19f27a709a673b021c71ce24cd31d455c64af613d2de192ba9850da43cb49a6af87b2ee1ea4ecb49571572babe89eada19e5482996612a23d7b1355e43f57313d26e4ed5f0f5192ba82cc879c2b08298ea27a1d49d8f160428d7730c1e2519cd12a5cc39c7a96f2ae4dc1496b2a61b46e57926a584d32be3cd5b16f16d27657d6726e1165687a9463dcc08f32eeb884e49e8a926e3dcbd9812fa56cd39b316367caf8c92d65c4605350b1a72ab9a64ec4087d2ee5ccba8f161c5685d19256c3f5892f264cc38431ce6c45a58114e6e468c499672b661d5f22e1ecbe9ea3dcae97710a1f4408752c24d4368f32765fcc690f5944ec7b8549ea5880d4a09610a24ec699b70b61fc9b88522e694e71715a4c78488f60f4c385d12a28c16728d39384af861aca64cb78a91e629cc509ea1e21e7e9750ab9663c4569ee2c45395f20c5dc2827887a9a61ce87833d8f2e45f56f2e621eb08d78f365cc597759cd29530f11eeb493718a3245a4b10f15c4af8b3aca29cd10f760c1a64288107a96d34c8d1e63dc27ab698b276324a995f0e63f5650fd10258858b021c23d823c6791a6197713d43c34c61ac266845861a1e21ec7878ade27a5386bd0f2a41467898a03521c589a2276b09772be334c18f332c3c4255652f6614254789461665f45c9fa1a66487a8da1ce408458c91ce3c89e8c92b443ca90c961c3a8cca6a314b08f30f33dcbb9832640d9ab654cd313264d3926a584ae8f30fa1d4649771025d4658b69e22a6504d115b5ec6287e9535cc7b878a7660cab))))))))))))))))))
(br 93
(br 124
(k 5 19 0xb48db3dd85152604429ea5dca09b52e628cbf8811363b45687f196624628e7)
(br 82
(k 9 39 0x3043c4468873921ccb1122594504c92c230c5388b060b1a654d521e5641e257c8b8c355c7e9832b261c3087f14243c9b10f2722c84d8f12042b2abaf65dc33c1fcdb1ee43cbb8b12b221ccd03f8f52c41fa5099a3545043f9221426489c9722ee55866ac25ec5f13b10f30cac98a159284c70f130a17c878bf19a4e9ee43c334f10761f45b57330622c4e9772f61eaac8878f135443c1846d9ee3c5870ed584c287a8ed0fa4f41f4f15c41da5092e19a4084b87330e5944d8fe1ee3d84e4f15e430c6a9593143b4a30f1186ad8bf0fd2ea3d4c910f504c48c727c186628f528231c3dc9b21e54830ccf21e564931891420b355c7a9aa5783546056334678a9a44436c8785d1921a49d89b13e28c1d935166274458912de4f4bc9612f6534548c52ee3dcbd0cf17e3b43249f13a234b58bd0762b45389b1160f43c9752be4d4ac8ab21e304b78af2f65dc888c7172534850cd1aa5c49d99627631a57d6311a5acb78912ee274bd88b10e1e44d9111962bca69372e22a4b7)
(br 77
(k 9 49 0x272172ab8b7aca18c888990f52c4738595571cec98d18abb3ae38b78f207130c5892e276c2866afe1a6c38730549fa648589391eedf8678f720455cad855d6b5d4bf98737e2ae6691169455c409c71124d4bf99d1172443c4b13521e2c09ad2ca44430ce71521dac387b8cd65455c6593216558c9327ac889c95719a1f89a8f70ed3f49f056d414e5a716f0cd55c58af607a9e27b8c35343dc4eccf3266fc399a333261d890549a62ae73aba2761e27a8ed35a5fcad8bd37e61cc49a7172af83b4cd43c3c432c5090f3344ec619cebb96105ea9a09e9a93b27209f4e55f2825dc349a70d31e43355d2c22a4878712cc43c339771ce5e4579410c91da0f5632fe64cc38888fa1b44f5890a9574a69bf2c22cc588f727425c5059d1da39cae89d12619e409891725843d4b115230c3c9771921c4a690f2224a8b197e0c0aae56caf8b32c61cebd97d4e4878633be32c3e89313e204bb9173324449d8bf2c25c4bc97f15b325590bf0c3334ac98a26e4ecc387f2ca2cc388612f658c5489510a26430c931ee284ae8bd0775dc588b912e34c888bf15e6085f8cb19ac1819a6798930a644a68f53c45f8b128c29a6587899e214c717b2b2668c10d229c1149907a17c5f9d30f16444ec951261264e84ab5a2b233d3d09527a12a5a55717abb84ab662b4564b6a9a0bd99a578f55fc13e264d897b674458cd17a488cc9357942eeae90613b5e5633dc8b89db4e19eaf82b95725c58d8930a0695e583222276b0847972324a08c507e56c638c31663b4738cb32a6a86382d98230cb7)
(br 79
(k 9 60 0x7e8f10cd574c285caf219ac184a8ca5f455d693be72435e6a91e1fa2547b17b1724c8ab94e43c255590c930eb086698219a31829cf7104248ac92e04e4387b9221ee3f49c90f19a21c5f0f519a238648e22fc25c690cd5c4574ab02f99a4287ea2e15d334c2860b1a0ae2493d0fd6544687b8465f4318452f65dc4487b0f245c7888f1561c4488671325086d9023b41ee46a9a27aba82766d9fa43cc50ed21e2e48b0e199f362c390f26eaf8338539825d44589d1125845c8992fa4dcac84ea9a618b48fd28c03c91a7b8b93ca22cc290f17e6aad61e23d55b2221ee574af96537660ca68473465ec368c314643c3196b2ea56c889171e239cac93d2ee4d5810738f52766a8c324c3dc788a11566f44ecc114618c649751661466184735e6787e8cd12a564b493921e5dcad97b29a1826a87e8e2588498f71aa3b4de9d326e5ecae847ab608e2f8129162f63dd6929a1ee4b8788926e4d198735e186668c52b25944a9831b65845c95f1562fc87885162444d1111142638688f72f43dc3d535272272878cd1021a43387b10a24c2f8b105222c7e8a11a20b355cac9cb2e661c5098a142619812ea578468fd21e2766097117e3b457c872ca6b4ac98303e534508c52ea28c9e8c732c34430cdb1423d4b395b29a5b8788ed07921e24c679862bcbd91116e2f4a90f715b39c658a129a3d5890229fa276679c32fa61c3346d1461cc6285890a11ab28338ab99a6d8769722ac4ec8b0cb29c5f56127a2ae5e8a90f26245b90f10f5ecb581198e53410e628cf2bc499591fc43d41)
(br 80
(k 9 63 0x2b233c174b137e5e41b871029304564390f1574cc861b0a1eee383c5570f419e7891a1e22c67eab61e24891111716c58d650f761c5946107760c33d6b19f5ec304b708d21457c630cd5cc3dd7f15739c5186783f4f558c7f13b13945c1b45682f06e618af8e60db3344892a16c389c71462dc888ae0e61e2468e70f52c4b308b33e09c9ea6999e39c3c57f04699a4a9830f15ac334610d32145191119c58c3c4f52b228c3f8b31ee4f57d1632be0692c6af9a622c888611ce4b8738d329c22436cad91e1b62b8f105d1861a8ac8cd64c10c6515f5ec1fdbf05d2543dc2e8ee19e1781a661916254df9872f20e43f56b2b23dc670c31541e2618371c42d8619461ce539990e72b2488568bd1841b4850e610a5b91117c5fcaf95b072184cc9c72e639c7b03f99a2ae678f71f416211e7b9873b222cc29593d4608a33324c830c30d592ca1fab198513261c5b9112ba45cd35bc33c6d95207ead2669651ee1dcbe979152264c28b327a6b4ac87b1d75ec73885222ca833cf1624162698e72fe5e42d8b32e65bc309853122445391113222c548a30f65c87a83f99a3c855cad95d08a1e4ac8cd0c32345891e17c608f11ce28c3396b2224e8888cf0cf334ac8f72bc13d3f4b287b10a6f4b799a4087e8b71624445e9260f534c5487e97a2e46ccdb162274e89c72ac16e6d89543c658bf2ee15f58ced0ed17e1866d8791a643cac98a1b64e44298d08a1e4548b91326bcb998336e6fcb899319e5bc3e88d3424f4c29a32d6674559d11da1a62349e8b93dc87a821863d43b5630c320439cb33061ec55d7535a0db3d5412ee21e578668d311a588b19721dab787ab0a21e4e84512a17aac8bf0fd31443c9319e2a4659922c62c451937156504628bf17aa682be6687f18a3256316e564c7)
(br 98
(k 7 36 0xf11a22ae278990fa334d68c11ce1675f4599a715264c648992f614e9aa1e2ac2ce4e8d15dc0cd43cc3126518879aa60c659112ba39cf111a34c4a9c31672ac56d890e75c45dc9115245cd68b1a8221e9a8771633549b86d0e75d4429111822f4b0983196578788d12fe4449b8d35ac3c4579c72fa34c658b9222b786689913b39d6518e2c65b8bf028c668e75a4aeaaea6959)
(br 101
(k 7 38 0x7f19aab99f172604d19af2b66155f19f34c3d5410ad2c457d8319f0dc34c930b1264d391715f1dabc9892222fc7387a95733c6e473aca3548795913b0cd3c46a9111ce43cac8791924e87e96f21eb085f8b95741dab195937e274648b12825e4cc98914e4087887a9fa4ecaf0ed28c5642c4f55345bcb70ed31c3f4a9)
(br 96
(k 8 33 0x2e44d4774f736c768618fd2a43b4912c221455c66a1e1eebb89a9aa1fa1a8768f72ee558689631b61b6478ab0fe45c970ad0b925c738a92542ac76b3a19a4ecbb8e72cc55cb287eaeeb78b289eada4d4d696b1ee5dd7522211e0fe568cf156244878f717e5885e4d30b91aa5785c8d53dc5f4d15644ec5e85b05e9866897b0ee24c36c669722443f8bf166594ac91128cf11aa344c398314611c7390f19a11a5e8b10e72ccbd89d8b918c4d5750cd66433436d6316c36c5c8c22763f46aaf20ee3885892a21e3dc7eae61ee30c68ab20ee2e56f0952a4428ab2224e87e87ea761a25798d08e3c42f4c31622a4990af2b22fcc908316d1f43dcb308723c4ed792fa0d24b8618ce19a9c9650f22e45689103d2645587f116444428a91462fca707f2de57cb7)
(br 78
(k 8 49 0x7eb8255c871576fd6736e664de9870ad2be4b83b55f4dc1e268b3a2b6ca856af23dc3f454a822aec987bb0629c1ee248769a2b783dc5f5fc55d6b0a09b63b45b0d35ec1a6af8c617a5786dae61e2f28768fa1b6b08792ee1733dcd50d51b65986d90a1fa3dcb90f11da1e830cf12ea36d5d22212a354e70f71b65187899228255d0f13b2fc2ce39cc31b640858cc3146674d19355343dcc70c30ad4e4cc88310225c9d8850f660c879771465fc5c8c915f22c5f9612223b434cb133434cae8811da2c46d9410bf43c8895621e2be36d390f73345887929a31cb08a3102324b70f71393d45c87a99a7844dd5b1391f4b09810589a6584951d15d437e7a986186b19110f75cc4082f9562fc4dd3b1631cebb8ae992186bc95f14631d59)
(br 87
(k 8 40 0x1372b4e76a4d32ca4a86aa7a276d6878afa1e2c2839d573de5f4ca9ad5cc574970fd2e46348716d6e419a7a8fe1993d4669713025ccb5ade50461c5c8d51b92b55b0f119a39c7b8d52d25c49e85964439c7b3065d4888788d56246347e9b95e43dc679262c6166ab879324254598d523c33c8115d15d3c440a9a0f630d0f07a9ee43c668910ee4dc7eaee1eeb0839cd31aa3dc5e87ba1e538878d32c43c46996934439c7e90f1ee5b85393919a3dd591870738fd157324d33d48790a1ea2f443cd12ac32a3c4f52a43dcbf)
(br 91
(k 5 25 0x1b912264488ad0f629c3b8a9312614bc98d4e4f52fe20c878879aa204638792ee324888e7)
(br 84
(k 5 12 0x31230c589411921fc392588c33f436cbf0d31e46387baee1a687911)
(br 88
(k 7 44 0x8d334b3186254df873172214888679ce6b4d38bfab62ae335a315b5ccde9851021e248867b261eaa089c8ca1392b4f708b9a338a64c459df35e6fcb29bd0e661c4b84f55ca095b1722643c87a8c32348f08f1e2254c90c91ec12e254569ea388ad95f60c26a7aad61e25186d8b92ac3345cac22c6c48930f117a6384d4f55bcbd836ccd1cea68bf0b9354ac90f0af9aabb8d1)
(k 9 37 0x3e88b889244b93b46a93730c788af8ba21c319410fe1aa4695a1aa10c3506258434c5910f0f75e4ba8acafe2fca706a8ed0be61ade1ce1ee6dae60fd19a34c3548d0fe568630b2584738350fa29c3b5353526942454d2b243c950768b936c539021ea1b46695d33c29ab68b7aae6fc7393b0e7564334790db60cb597b28214e43cd50e2598574d51721721a85cb4a12a3e87b8f11ec23c4a94e1aa598354f518c3dcb18be2ae4e47e8b21aac887eaca1aaa090f2b21b63f9611021fa429320892b439cf118d2ccb59853060ba68cd6b222146444f4fd6545f8991575d44d57334a11e539a71635bcc497928243cac8715c430d7b0be5acc99a517e3b44f5750f756421c6192e5cc4084899e669a326a67cc48ae9325f43b9411ce56cdeb3a1ee204738fd5dc2cc23469aae43c408bf26e68c388ad1633b46f5b112a6bcb080d261aaec6811eb1986a6887ad660c30ca69595ec11a7b90f35443d7d10f5c41a678aba1eab28b6aee6884b8f11da3541eab794e1a6354b88ed27a4c8bf26a5e4c49412b643c3d4e70eecc82443f4db27a67473b3e6e4e396b1a60b934c6aabe11a87847aee1e2c09730f75bcbab0e21e55c7b9710b36742cdc70e75dc39d870ed1e4cc856b022545f8fd24c888ae8990ee444b38ab92e504499611aa39c5f89a89343c61d7719e5346888792a564c90d33662dec99b70d561c6885b0db21c7694121e24c3dc7eaee21e1f5c70fd324a69112ac3f45c87e99a444c70ad2d239c538c921e5844095d0a71fa618932f20da4c8ad90a0879a69c92208b43d6f0739fa3dc688ab21e469770f73547046198e19aa685387e9322545999d29a2ac689af192a097a1b631a9c89a8f755c5bc7eaba11e4b87b0c643c36d870c32f43dcab09331c3b57b09a91abc9610935d430d4d302214b283d4db1fc888770fd2e443c7917e564a3))))))))))))))
(br 96
(br 163
(k 8 43 0x3f46988d3dc64850aae1e2dc8bf2c21b662861afa15e4c8738f165cc1866b1e1b6529573362f6cf8c59b634c3b99917d5fcc19c318a444ba95b2be54c5689d574528850633243bcc31164d8ab94e1ee354b713b2f6354ab088aba26ca31af5cc3dd670698fd19aab8ab9aa2dcb906a9de1b6c589319230c5b9832ce3f5b10ef14659cbe83f4ef5b4509711162556f0648d53347399313a2e4cb98f26e6bc5688714a5f4c086a956bb81a67b8db5743a8f114a2fcaf88b2222544697310a2e4b38b71261e2579b52a455ccb07889b5b4508992b2294c78f71aa60c9e9b117259c558b717e4b8ab8e72cc2bc7b8f11a629cb78b336e6bcd888b326254da97b1aa2345f9592c4332668f134419ab78f7244584738852f66ec368cf0ca284d89932e66bc6a9b51b6768f9)
(br 87
(k 8 36 0x15730cac8f733e10cc987f30e2143b8ae96f3bc17a0c66a8970ee779361863793916d1863345699e276565830f15f4488598fd3144d443cc334437643cd286f26e3440c8413525bc4c98d0e63248897330e6a85ed3b3c4ab0679eeb184a90f0e63f4bf10f19ec083449a8ef5747e95928c1aa788e72c4558a30a31c4309793965f4b387518a6ac618c92e64dcba9c30ee1fc4888510e24cb19391a222d5d2dc3bc7347795721eac98e0a32ea1fd571fa528618e71fa3355b1370518ab0565cc6497d33d3b3163bd8f19615a3bc7e9521ee5c8f9)
(br 99
(k 6 32 0x17a9e878a6a4dc4e5590ef2b2ce86d93a2b24a87e95326c3b4930fd1344f44f0cf29436cc90b7ab225428937172b285c92e15236d731372ac55cd516e1724f8abaee1e2688aca220d13c4b318a16c3f86110a32c7b8bf)
(br 183
(k 8 28 0x2da788ef1652845a466986878c956454cb698a61c1fa7787899ebf8509522ae3b56716726ebc8ce878aaec683f4334cb3bcab9b15dc5b4564c35cc584619690fd5dc3b92a15f2b29c96526ebd98308719e5d4c789514a3c4549ee1da5f8788d89ee55c768452da294399673062fca997335427aac85e95930cabb4a1fa1fa788de139284cd98d1961a45897f32e6bcb59731061c4528c90f2354768ab9e29a8d28cb09b986ac8d50e25ac4c8632e260c378cf1594d4d11f22b232cb9059ada2c6768ef2b2be83624d99a354429632dc3bd11)
(br 82
(k 7 39 0x1b6142878509ee2850f10f3dc2d8830e660c9b0f76a43789313b3c48b89a9a219a344a90788db4ed9322207633c851375dc1ee9d90f61c22e6791a1a23b56109b1460ec569921e2594b092a037a727890f31426e619161fa1e27baf20ed3346d93a1e230ca7066a1e2ae78af616d4d5590689ee5c8ab90f32c3b4bf1391263dcab0d1272488878789366a86a96e1467c8ef)
(br 77
(k 9 51 0x3dc9d8991e23f41c15f48f0b11156d13b6b42f4bebb62ae2ae478aa0fd2f4bf97d57421ecead60fe1f85e84591e4f89d8e20cd1359908732c3b4a915a2b23f4bf9421dad38acaa61964ed8d18d08b1da5096d21eb183bd3b2b245c238d316c55c78d9d3245fc34d5f2cc27a878aead658c7e95362c1ee9d816625c8f2c5631a676cc58ef2a65ac9bb1e33e196878512ba4dce98ad8b158c598469ee2762d887ab218c3b4772744dc1a6b19597244f9571c94d427c5b0ee2cc7baea15932c769562b235a9d8ed2c60d63169d9621b64c836d3b27c2c57d0db1c44ec670f72c63b89d9632743bd3513b2acba85653943c5644764c3dc788ef2b24a89d8f70d632c58c7bb165384ed8b2be1b6abac21b64d4b08ab1a63242d9992ea272878fd5e458c9d8fd1de56c5b58f3b65acafaca1da2c4b68ef0b313e3353b61c2d68795331a4dcb298712a58c335570c334c9106da7633e334f71cc26477aee139564ab84dcc334d7b18b2ba36c3dd3b0ef594a99770c932c398699161dc574769221924a8a926a5e4348992b2428ae9632b212e3f53b2ee5ecb298a1fa1863dcef2dc1a63dc5b95f1966697e21e0ad3dcdb2e430c5dd6311a2b5110cf1da4984dc17eab8db1772ac24c9d16229c5b850b4e61d3b36a1b6284b915d58c4b89e8de63cf708e22c5991118a0fc649531da56caf8c33543c43bcbf9751662a4498951e216c9b9eec18f9)
(br 100
(k 5 18 0xd31863bc2f476a1e4445dcb18ed2843b97935a2da9a89316132c5b8ae9572767389519e2fcc1959)
(br 91
(k 6 17 0x19abb97f36c6991157cd88c3a76272b389d9424dc57cac8d558c458c50e756c1fa5cafa21eb589d99e1ee498f9)
(br 84
(k 7 30 0x5e4cf196b38d10ad276c589d91e1de398b18ed2841bd7b0ee21e30cb11393143b46309e88743c9f1322761a66694e272ba86d90f1fc43cab038a1ebb8768f12cc4e58304f9b62c4f70f10cb1e29da6a1de334951f23362767c89c9da5c82c4f11fa34c930b92fc42911)
(br 190
(k 6 38 0x1a64988b13543c43d5f15734c4ed9b2c269cd19b712a6b4e997337e5dcad9630ed2b65198b13b5743457b2ea4dcc315d29c5f8c5156184c980e66999d4e5593062765647f15915f43cef13b32ec68f907c9a67b987)
(br 80
(k 8 39 0x878ef4e49d95f30c5987f2e629ca98cd356184b58d51e23b41bc87ac634e5d45756332c4d4b1b261fa4ec878ed634276bdb462c6c38879562ae1393350f5dc43d831f213d15768cd69bf2762b25599a5dc3f4a70e24d4378a31f21dc3a9ee276bc8dc9771da4ed8f13b1da5f85593b21e3b4564db3143b49d9112143dc619b91fa3b48b8a31163e4b91110a34ec9b9a32b22e4334f715b196bb8788ed2144d4ae95621e629791f2b888787e98612a5e9321de5643f53b17a3b46595b1f239c4593e1da4e49d85fcc31aaac8bf146498878f71e21a66698f0b92644ed8d15a19a3b4fd17e1724287b95927c97)
(br 81
(k 7 40 0x372c7a7219ec095d26e5cc45c970d34d443c9f06d95a3884f9c55fc1447f1b9314488ef08f1da3bc58aee21e55ca70f11fa38aa99b91de5dd930a72763c8b3ac22763bd651c51a6c386d8d31de3a8ab8f1276bc8b69775d43bc950ef2763b84f8ef5ec36cb30c31de4c833cf124c24c77977276c589db062ae3986995626eac8f91ee0863e4344ed2e45f911)
(br 187
(k 5 24 0xf732e57ca98ed31e58c4d4d50f76e44f56b30626abc9932ba29c399371f261c6295b2221dc3893b)
(k 9 41 0xd31de344ae97b12e1a630cb92d65e4629a50f72765588796621eaf9ab2b61163dcfd1f23c47695a55ca998b0932f49d89d9e2674889731aa1ee558b4b9a15644472cbd6942764f4972e6276ceb5227657d8109719a308dc88d1724ec55aca19a7e85587bb16b08788aca6a3029e93b2f6598f90cd0db2e4789111fa3e59f0c30d32cc558ef3164f4389c11fa5884d5575c459caf8aca1ed384ed575ad6d157181564559a718a334c993b32c2da6693b2fc4e4ad9671f22fc59d3d1663b4629372d63c47e971222ba8768c32761ee6046daae5e48897b1cecc84f53533a5947e9692c21dcbc8d11f23dcc58ef2220db3dc45a7627aa9845a6e2aed29ad6343f47b937196c1855cfd0cd43c5c92a0d321e3bc7b99a54cb989526e594bab1e0ed4e42ad3b1e25d477b0e1b63348786192e1b65c91110f594488d517e3e41726d9ee2724f58313b1eeb98678d55742446190f66425c7b8f125436d5958c3e43f448a761566183297a4c87889d9fa3668789eaa61dccc87f32661c7c98f1ee2145f85850f1a65d45699a196e993712a0f934c30c9721e3dcae95b58c3dc87856c6697a4f4349c539a264e396b2a6605971aa24c8b97f2be1c43e8ad1664445887733258c9dab20e72e4c50628b936c65b061da30cac93b2ac9d0ed2763dc7c9632ea2b434cf10ab5cc4a98322232c3886986992e272688cd22232c7c96b30c30c335692f43149d97e538778779fa1fa8787e97254c3bcc30c35ec5981cecb9795b4f10bd0c33c4a70b324c4dd6b0b91de6e4688bd11a6649a8c20b93dc4e55f0ac1aa3bcf71cc65c2cd595fc2e4878b3a76c5887b0619a2a63dd595d426aab8cd3067689e8aba76c78264db22230c950e710f3b46d95d3861cc850931e239c8b07ea1e2ae769751c419aab8cfa1ec387e9373142ac6dab63e49f))))))))))))))
(br 124
(k 8 57 0xd10b31a25b42f4f29752744c84294624c9a9ea2ea56cabaf66bc3456517e3ccb089e8911464d4b08552ea384c309d6347b868b720f51563dc4285b0fe5fcc99871261dcbd157224a90ef1c225c618bf29c5b4e709d5f456c9eb12152da8810e1384d19ea64c148893324d4bd97d35a2bc3d55b0bd6e43bde90f525cd49612ca21425d871e639cca97f16e18c6d98936a2042a85131a2649b2e60bd384c88b735a5d5810f21865d47b96217e368abaee2ae204a53062ae9d8a99633022c6ad84f16325cee8de89a37ad686d0ae1cccc9870f21bcc193b2ca36c2a98926a2c45298d13e5fc579732ee204429951e639ca116d1b6744b1b3e1c2658688db0fe74c2f8a7122568b198a9c97909dad25c9711da51c3e8d5)
(br 78
(br 85
(k 8 56 0x17b11a5f46a953366174308790f61cc799890ae45cc68ad1e22cc2f55f0fa6c4ea96b126584b993b0f133abb99538e32c7e94110e5fc3c4ed06a97a5e4b68f743c604af989116634598f72ee4ed8f0639eecc89d98f18e4dcbf0f75344eca9b0e1e64289f0cb2a464c8793910e3f4c38953025d4c594d60c408db0bd21e5288784a9865886d8af51c3d45788d1521aa45cd30f154c7688b14615f4e4b10ed2726187698e142a399a1b62f45495d13e43c7789b89b9eaac8ad28e5346a8bf3aa2cc4993b1e631cd10cd1fa5649d94717e264a68d5362628a09593245b511)
(br 172
(br 82
(k 3 2 0xab9a243d39)
(br 177
(k 4 7 0x1993547a93b2c2244bc8c3)
(br 98
(k 3 3 0x15b186ce957)
(br 101
(k 4 8 0xe73350f0a13ccbc8b31b6354a98c3)
(k 9 62 0x6a9ea669b333e3cc39c8710a402308778f6145089f142e7cce89a73c21dca986d3966945b5572e615cd187397245c2ccdb0d52641eac590f2dc43c810db31c3bcbf37a2da2e634d393166bc9a8aba9ac889c8f50e24f48b8f31025682f5392c4335612b62f643c5f9172ba244ad88737a214c984d95e2e49b8f31cebf9110778779b63ccf70bd39d810d50f534c8797f6145ec87b0607a8e734d393ea6bc3357f0bd1cec087d26a45c888c72e63cd970f70e24d41166fcbd1622fc5b86f2f6698b315e6ec5695b0f269415cc722e4444c9460b92ce878f52fe4a83d4799aa39c409376643547a9260b735477a762223549c9171463ccc09850f72e5950b917333417cf52ba77c36d7f1323965b8b6b9a19afa85c8fa25ce999514e44436d3b0669534e5973ca2cc56887b161ea498ab98e254cc94d77436c598f31ea2e47393e0879de1c44c82f1ce1ce5899f0ce6953916f4dc53869bba1decc8ad32a444409730d331c4d4d513e2dcb5869972146ef8bdab624cb09af29a19abf87a8711aa68c4f95b39654ca685308e4b8588fa2cc9d9861ce34c7b9d10f25ec9a9f532a665750bd0db3347a8b11023cc778912ce1bc5ba8e1aabc83bd3d2a61745c9e12ce5843b8950fe6bcfb9752f639ca38a715a3ccad9bb26e2147a8b32f2444c0aee1396745ec4a9ea4d4258610b624c6a8813be574e49752b61dc5c96126e22cb997713e754bf98328e4ecc297929a1fc5f8852ce6bc5991157c3827b8954223bc5796f34624c4595f1662dc7a84b98e2baa69f53323cc3e97915a51c9d95b2eebe81a6618630460fc2688711620cea9af16459caf26a272be8299622fade8298e725c6745b0532cc3bc9f1e61e664d5d13760c33a55cd368c3dc668af2144d57f09ab665c829ac21a6bd89bad62b46749334211a9d89b90f25443d7722231c6a84dcf557c34c73aa656ca68c8a8e688a685cd57574ad8af93d334c9)))))
(br 98
(k 8 53 0x531e2504a39661e29d941272164408348e214c59d690f622c4b869ab62764c887ae627ccb8a71412942fc9d8f10b25d57b0fd2a42827e89a9a65e8688fd1de51887b120db43ccb06aaae32c5eade0b23c43bd0f5dc5ec1786d9fa0c9d31412eab586656d27243ca098b2a651c6591a1fa34d6115715334d5f0f10bf43cb595f2de3544694726c28c5f8d52849b85a4f1534c3157254d884a8bb9a23f4698bd17e585630b19b63f8788ba1393bc9d99a14139c850cd64c36c66b0e1fa3358322209b5b46d9721fa19a519672dc638f3)
(br 99
(k 6 27 0x1a6618cd14e1c43c99512a1bc6a94d2ba19a7b87e8a215c5b86690a29a3dcaf10f29a6487b8cd2846889f0c324c3b85ca224d4598f3)
(br 91
(k 7 29 0x62ccd5b45789517e5843e9a530227d392225f4c68779866bc528e72761ee878b129a31215e54c5187eade7aac608558c2789f21e1e4b08b31023bcc18a931a3cc930fd1cebd873aee10f3bd6b0284f75745e42d9366a8e988151c334c9)
(br 82
(k 7 34 0x11e2ccd995f136614b09862f42c67b92e43c1a28799a2f23c87b90a21e438668be5344e4770ed32c1fa1c468881366534ed2fc1da68af621ec487e96218736c588f7604344878c29fa5c8878fd4f436c7d0cb24c30c789921e22cc5f8de1a2778ab86128e25c8b9371de4e4af22219a6a8f3)
(br 81
(k 9 49 0x7b9726d89111a34454c571de5dc768f119251c8794d26a7894d2ba3b4ea9850ea32c509c709e6acd28511de3f49e87926e29cbc8572ea5cc58c6d9921fa5c8b1ac22c64a9472ee4449d98613b11a3bc5097a0db3f4c31e251cbb8f315e4446f0d11da5f855cf11e636c76865a1ec6832cbd2765bc778789530d32bca08a0b0a584bf8db27a4dcc30489863257510f5342bcbf28e44479b2237a2725783dcf52e45f8ed0f50fe7eb120ef1a651c659a2504bc93527a614ba97d22262458d0f1eecc8698f513917a619776045b47a8b92763dc3695d1e62fca394d15e1de689112b43dc8796310f234768fd14e4444d8e62ae1de688f62ae11c4a9830b612c4398926e45c8898710a154b09d3316504248830a22e4c995319243ca68ed06f2bc6d93e0c926c5c8f31a63bc4890f2c43b43dc788579a67a93b2cc1a25fcb198f38e61c3497733e62c7787b1e6788f70c332434cbd1da4f45087f3063f57b0cb1f46741de9e97a3b42146939e694c397326e36c7145eb2e5345dd6315a2e43e8b113915743c810af2cc3b4ab94d5ec6949530260c88857a761deb08c91e651ccd)
(br 102
(k 8 37 0x32cc38950db1e6598ed1532a4bd9170d534c19c409991392a4b589f0d35749d869a8e61830d6d2c64f5752223dcf538232c3dca110a2daee8a919f6bc5397b13e2cc229a50c25ccb58950f74dc55d4d0f758c3dd8315d51c30c831024ec7697a1b61daab8d31861ee4fb0227617c619571da58d610f10bd34c7989f56c3c4c90db1e63b4ae9372c651c9d9721e63b44e4ef0bd4ecad8952e64446495f2fc51ca693b1e63c48796227a55cc786a9ee32d7709b1de4e44e4d322234443c6a97a2ae30cad8f35ac344779472d64458b0a91a25887b94726e4e5910879de3f8648d35d43bcaea9a1de4085e8ef604af)
(br 100
(k 6 27 0x1fa68a1e21e738a127656c3f4af0d134c5acef0879e2ae8354f11deb7887b0a6187e93b0fa588b193b5842bd930d9a1ec58578ee15e3f8cea22136c38ae90a1742d8bd10f2e44a8f3)
(k 9 49 0xed78cd112a36c3c5950d1244186ab9261a232c8b16f214285ab0d168c9b9af0ee174b58b30ad5d4344a70db67436c9b27a152c086891a5e43443c4d32c42c54734a1b61a254b320de2ae6889b2ea5e4b7afe2c63d49d89b102bd9771ee44459c7b9aa584778f31750d50fe3dd3b14734d5d09c963344344db1aa5d4a98ed62c4e458c1e8f52b4768d561436c889172de3cc664d513d4ec7e8ed0fac38778d10f334d930db2c64f4738d31de26cce8a72ea44458a1e2c60f15b55726aa68ae8fd60c1ce7e9612de504458b39da1fa5487a9a221eb597f09564c34c63ce733ec38be8a90f41fa7a86708a1841e8851ce509112e65dc588af13d3cc3e94d3064eca395d0f50a955cf719f14739cb18f321e3b4aeaf65c8688444ed5b458cb91aa16d3bd3b1ce5f830c3b4cb10e64c348f33022c4549e25d439cfd1b654cc388b0ed2e45389d97e62ca08ab96733a21cc591130a5050f0b91fc5a54d27c1ea43cc30f5272b18ad90f0d358c2088d1de4b8ba8ad8291cb3d53926e71cb1aae2a612eab96361c58d7b0309a64887e810e9c8c323c468910c23b4db97b3d4b78a9a7a2a6778d615236d7307a9b6419e51635843bc7692621e408778a91ce2649b9a13025ec3d08d3961844b97f31e5ec9a9811ce24c238ef16c0c336c9a96f4e43086f17e1343388d08a3b4498812fe5cc1e93d196744bd8ef21e50830cdb21e5ec778e25ac24c58c972cc50454c1ea6dac69c9ed139244738450ce104bf8bf2c23b4168933ba4d49e83d1065cc3d8811de43c9501b6b193d1ce66cc097b34d3921ec998306d88f55d3b09a93934c779a32c25fcc29813421ec2288130624c8793d17e22cbd9a73164ec4b9ee04336ca70f51de254c59632bc39c4e4f71de2d23bcaf34425c54a8e53434c5c981276ae89d90a21e1fc5497927cbb836cabad243ca3941354bd))))))))))
(br 87
(br 106
(k 8 46 0x11e5b49e8b193b55c23cf70f15e458ca11a11a1675590ae9eebb8bb8b18533dd6f0d099a43c70b220f71de66b2a1c25646f09e93b3c499078aae3dc970cf1ee5b827a879e24983c5570a64f487b260cd21e4dc4daba558488e762453478b0a1661e29a93d13b59c4b9113562dab289dae65bc5e57b13b63c4f56313b2dc3146f1571b443c78b22344c4b3221ec185bd5732c254668f72940c319a7893755d5b0ae9ee34d470e72f421e789620953626a4f1332344bc9ea17e7985ac798bd2ca2444daba5ca9a4ec33d473122644b9670e271cbc87514a654d78ad2c22e45356510f5b4245bb10f5ccd589d94d2deb486322e2f4688c3306324599111a639cc89b909a2c4b19b31ea314c789326ec5941)
(br 79
(k 7 36 0x1ee324c39792ce08c238b32fa4d4c49c318a39c87887a72344a08911ea2945316626ca69171222c47e97b30e1bc4c8a10da2f4bb9df0f622c4b87303499e4a9af2ca1e45491121e345570c524c1de87ab20a3af6778c088d55c9b9860388952fe678bf8f528c569e2344ac86d17a25c3c8931521cd5b0c51a24f4a087f30243cb90cf16243c7a94132c344c7)
(br 82
(k 8 53 0x43cab8f50d628c254cf12a624c789126a64c3b85510e5190f19614c5485f95622c328b12f69c87eb0215656430a765ac33e7e9c316d3024487356ce68558531625e43593b1465fd911e22da6886594e0e128c6595a1593dd830c711a2848f063966c382ad392dca68308f719e2ac369932f629c3998338261c688b70ca2b65488f142724c694d0b72b44599a16233cc38fd18e1622c90f3065645494d0531ec4692618e21c6046393b5dcc78a71124d4da877326534329572f40b1564f762c344469864442ae7e8f1196648668f10d61e4619613145047b846ab29e8538951f43449c981142614690d15c44b8468cb51c3d5752ca1e2798ef)
(br 104
(k 8 41 0xa734d592de6c4d58c796326ead8b4a820da389c30b4ada568789161a6cf8ac9650e2b08a0b422b69d8931593822b4349a126a6cc9d93709e24d8b29a3dc0a2d29910d33bc7a8832f645c9d8409e2518348cd1de4ec7b96f1a528270b2a2ae3d470ad62ca3bc62ce764c56c6189c9a621e5f991112584c986122ec482ccf71e2c187b84a9e2be8184599c2314a688b2a41e24498e21e29a43cc526e31cd286710f564b29912d65bc449613262f4cf09d99a2a5711411ea534669171e24ed870a094621e778f52fe33c9a9af1ce588c18cd1ea5349d9171e25858d0e10d359c45d5b2ee584c193b12e659110d31ea1667b9720f108928c9baae6488789a95a3dc678cb18e2c44458d26431a43cac93734cb78cf1ee5b8778519ee34c3150f30e2a4be98d13250488b3232a3c4ac89c8cf43cab0690d357547)
(br 85
(k 8 56 0x658fd2fe234b387f17a1a43d88736a196564810c75b43f57d0cb2b6d9861b160f65b8879591942849116d1faca85091660c4e4ef2f2644e10fd1c48b9652d25d44e4f31593143842553d62438541189196548ad937282b9879866a7a272a0b0e1a62fc930d33725c865465ab63dc79b1e1c23f48905f9ee9d8b493b70c1fa7b96f1025642dccd0ef30c658f351c8884d8c516e19ca099e1f44c84eccd0cd34cf11591d412a7e8850cd2a4488292e622cc99911266bc678cb2ea2047b8ef1323c4f50bf1de644a39890ee2844c87d2ea1d44498f2b624c659172221445c8b791e1e4678f11e628e4894118443ca394132433a6047b8f3152aea9a2b23346192e13b574ce861d3b3343e8971e2184498aea9a654c78992225d58d)
(br 172
(k 9 42 0xab90f13764c334f71363bc798faad62f6b78c596b2e63ccb11a116743c5892a15734dd10d35d43dd632223162ae7ecc293734c7996b33e5342c4f733c1fb34d3914e2ae9b9bd0fa734b588333e3cca6b7631643c4dd6f1675ccd798605f8a33dcb78f3385770e121e5ec6ccc9845b165ec598f34e44b87d07939cb58b129ae08166ce8ef2ae7bbbe18621e709572c65d45e98e36a136878f319a3dc684b314622c62c912e44e443cce96330a64c8d6a41e48789b9393dcb694d1e672c4b93510f30c3e8ef22e21eb596f063a7233c9169411a30c568e71429c89b21e5b85acef26e55cb18f712239c70b2226abc8604539c209eb59633261eec59652d24dc798ef2de3d4bc9755fc43c3bc7b96905b9c2409912f61c26190f4e43a97510f1a4b58f32ceca84a88797abe82f4bb8950cf674298c71621a5391ea4985f4a690f385830d29774e55b061a72244b799615d43c73b861e539c2f4f52ba4c8b797d1e662826c7b8b335e3cc9b98130a60c658852c6224234d30f7644e297b34a1f430a724d4be86f1262647397538644448b3219a33ce1a760ef1e65d4d6aba33d470ef3243dd71)
(br 101
(k 9 56 0x1390da8b385956cab935342709fa33e9d8bcaba2f2348438b335e26c698f12b421e568c214134d691de0ad3c45898a18a5b4548fa27233c548ad60455c61ae225c1fa5886527a2047b19129c315750a72de1fc1f9ab1462b4c987d1ea25cba9692e24443088b1de66864d6f51c56cfd3ae225673426548b9b53a6604df9fb36e64c9a87887a154ae9ab1363bcb59a905e29c3099133a27ab08152ada72bc9af3325a4d28c50fa2dea3853a762bac68d2aea25c889716243d4384cf96d0ea1bcd29ad28e1de58cc55bd73040ade51cb71410cd4e49a99135e09c5395721e64cc70234fd1632c4598c51922246793d15a709723864f4b78f115229cbc9910e1314698b1a823245b97317231c4f49a95713b5045b962444115170c21f4b49711de51cba9fb2843d45495b14143c598ef60c6043c55731a2dc538f55343bd650b7ab64f4e18c084918e324c88451de508971b919a4d8a73666bc285570cd0fe0f8831812ae449650e153428477a8e444ba8812d25c48b8b92765f8c18779815bc4e57d35e43c4e5730cd64c282b796629cc889aaae30655d3b0c21f4b29692e23c4889750e151d771992643d4f3)
(br 91
(k 8 49 0x1e48794137e0b4f69a12d645c9a8618893ba39d5d16f1a42b57b0fd69449873afe5f430863276664428c92ea5cc779710e71c25bd6d31a27ab09790c59412c6282ca99937213d604c73f4308932e65ac9d98d386585670d326434c3489e9ce1ecbd0c722c34c73b222deb486991a18e3d49b0d325c2222d27a973276584c889130ca929a3cc574f710f1f4c186994d2de4dc7e9c93325d4d68ceab65cc56d3b0e159c589913344eca698a1ee26c4c99938610a508ad2764dc379af1221c2698611e625c5489351c6cca095d21e204cf)
(br 163
(k 8 48 0x17e794c33826bc299750e2744e597922e1dc438ad3a634cc0aba22cd99b931e3c43e96116229a2c4f71611ee324739de19a2c2618d362c3dc154c938a29d851571ce598699321ee6785d5571ee17a589261fa0bf3855d5f456c2cd571a626c5887b2a42a43dcad624157334f11626285fcc35cc1427bb221e24ecbb9af0ee4f4f69c1222204a68832fa2ccde87d39624cc497f1165e43795b33e33c4ece76b438428cfd3325d5830d31ee21cb796d192534b09d716633e5fcc088b39d67026ce711221ce11ee2c4a686111633cb897219a5d4589ea1ee28c698f53925ccd789930a59cc89bb2ea6559316d2f65344598315a79941)
(br 197
(k 8 35 0x3c55d18a2ba7096719a19e7b89db962f2585bf09daba59cb6b1217b4ecb296339618ad28ef7548885ed3b1dece86793227258cb11636445746696f5cc58d950fd3d43153513d60cd98234c39833854d03cb3a58cd09831ce5ecdc9792d23bc9a83f4c34ec798f529a282c89d5132444534b12ea6cca15acb893735a284d897509e1f46296333a5947784314621c5956122233c444a932a282b9887a6a3cca69b91ea6cc5891712660cc903f4e119eb19bd33e5347887b306334888f31925c4d999933a6ec9b93b1cec7833a799691e25f4e39112ea2e4599db09539c629832e228cd69372e6222b796713224c3897f57577)
(br 102
(k 8 35 0x10229a5989caca1ea5e8a71bf2a4568bf06b1ec5a48b0873cc778604e15742f4950ef29a5bce484d33e2a49b8699e2618b196d0b1384888f317ab585947bac630e704a6ada1e2c08ad972d48ab856dcf30c6c5ad694192708a6ada594c716314663cd58b11e23bcadae61ea5b57516d5c42aeb28b164c11a1529c9a63bc55ce12d6444e29812e6cc87e81a6b1a1e2fc5eca31363cc219a930e2f4b6a9a5d4b285ea723bd910508b343c235392bad08b18b1aba55cad869adab085754d26e0b4c98a112a684b88f31c26287895b3be5c4bf85b1924f47e88738a2f43996512e18cc89871e629cbd87b1ad2fc77a761ee27677b06468bf14e3f45e9a90c26c4b198118e2766190f10f56c5b4798fa1eeb287797364cbf877a6e6e41e8f105eb5eba99132a3024ed5715b63c5c9110ef2c41865f95b18e0fc889952c2b38b7ae21ee3cd691ea31577)
(br 80
(k 9 55 0x7395d2ae5f4bd86f0522e4538be85a2fa714253b22bac2879102312b18ae9122faca98f3727e8aba1e708f31ee15b4e5791631c2428abb260d33845b1891ee27aad90f1a62148894661c0fd2fd5719eb98b39ad1ee6e4e685b30e1ad990695a458d6504560cb89751e21c26287e9631ee5ec5c86330e5945f8b34ec2349d8f11394f45759d2d24dcc796536660cba8f330a444c3b1a0f72b643c3f4750a660c428f3146709062721e69d93d062aae69962034cfd2fa7089c97e635635042c63a8569ee09e628738b32fc9b15b2ba64c3f8630b6114598532e24ec2797d31e5945397526e3c443cb197e3dcab96911e2144d8b92221e43487890f1e62a4ce8b93148b0d331a55cc48f164405486b30cfd14e5bc4d87a9024ece10fe114bf98f3222149b9652e25d4319113062e4b48f71663cc788f60e64c87095d21e2c62a93b0e128cc19930a32e4678f308a2c4c90d32c6204971de1623d54d058d812f25f55b26a64cae8451922a4428a732216334d571222243f88b1ee14659842b1a5d44d9652e25a4888991e65342c4f131c2c439ccf1f431c61)
(br 187
(k 8 35 0x8930cc339d572826d462870a1e18cc78ef2761f42d8adace1c25bcf09dd31e75c499672825fc5189e2aeef8b389cab66ccc79575ec56c5756f21e1c2ab87d222264951575c44ec58b0e2de6b4a70e74dc59c9dad22ce7a89c8c216243cab9e21675049d93d36a2c42d8793be14c19cf53323143f86331e2e49b8830c229c5e55713661c42ac621e276ae9571deb589e8a364c1e29c8b3146c18f30ae97e1acc79b31620de67cb9aae3bc60d6f0811945cc7918f5ec21efab0218e1a43f2d62bace8833266642f5871ea21c2985b1e60f22c9ee14e1fa6186b30a59cce8c7282c68ce93b17e1c29a8f12221847785b32628c9c9832ce1a47993727a5c4b4b2217e55d650c51ea50575)
(br 98
(k 7 52 0xbfacebd9bf3a2754cc9bb0b270c2994111a0f45e83c9412444e46d35a2ea8789cb2a16c319110ee1263d9892c26bc2c5b734a29c4ed651392fc518ef2d64dca689dac61fcc78574c33841664ec539ce4b8698f121433ca90f11c2b7828cf1254c9870b0e0cf3c4d099904e4d4bd95d0f61bc4996d0c629cb09651525ac468e126c504c70a72e4c18f3)
(br 206
(k 7 37 0xbd2f66e49d95b1171cec78df9660f510c9315b6ec3086990a4f4f19af0fd5744f56b13b3bca68618b39c248856d0f504325650409fa2da6493b5cc5043f4c322c1627092a13b1ea7eae21fa638a71671623e89d87a96755d9315d3dc21e3d4bd33c5bccf94d14d5f4b89a52d6504dc9993022fc7793d1163dc3d8c71c259434b221393d57513b0993d5950c929ac1887b1219ec68f3)
(br 196
(k 7 28 0x13934c9c98f504c69e534a708e716664c4b95d0b7a72c08878c218eb887aaca3ccc18b19ee3bc5056135e1fa9d87d15b2ba5a4d59752ca3ccd99351621f4639711e21842c93b33c5cc9d9832725d4df9a935e39c77b221eaa6911)
(k 9 45 0x16d26a67cdc8930b2734878f70fe584c88f51e61e4574b699f1266989d90a15d27270ac61842ccb39fa214518611c51ac418530f643ce19c24ec4d4f7116204888f30b23bd8f16717e58cc79cd3e6644e78792dab98d08f55a4112619321ea4b8c7aca534574f11171ea2cc39cbd19f574b099e0fe43cae87eac65946794d32455c34c3dcad93d3229c8c919e574bd18f3c47994d69418563c9d9353f41153913922c4b8692fa60455cad92a2b6b289eac23dc77887a9a3cd951792ba584b1849966504b49950b35bcb28ef0bd23c7b8f35ac3bc30cfd11e3e83bc878d30bd58cfd5c40f558c9d9fa385991390c35ac3c58f27629a588a6a825a44e4ae9461fa2987b967164505951855843e9712ca4444cb1a16f2b6504d593d29a34c539911af63c779c221eb48bea761fcb88f11e63dc254cf0fa5482724689c9ce5942147b2e25ac4c8411061844493d2f42fcc90aa1cc33c5e9620f74e47884722c4b8f31de5343844f4d35744d45692a19e3e86058f29a664888ef43c34c58b1a1623d4a926c704569572e219ebe9ab3a65ac4c878b4a21eca83f0cf4f4645a930a6642c58d2f611e9a8972e619ec08699523bc59d5d0f56bc798f7116c984e4f52ae4d47b8f3222ba838423c329fa18c2797b1a1324cf96b21e584518a70f56344e46929a5a4778f134c4f55d0fa2041cd3b116444798f761c2723f4b394d122644604b3384ab8679e26382c467a7210a649650b31bc5387a92e1d4ca83d539254d2873aea06d39cbf10f184a09711461a65687b0fd31c3f48b2e61629d828cbf3dc34c59ad63cc3f433ce726a4ec3d96b0ca2b45192253434ca09521f4b903f56129a58cad90f38583)))))))))))))))))
(br 115
(k 8 42 0xc087a9e24588b91a6a46487a93626443dab0fe1aa5c8ef2e22724f4a694110a5e878b4a3b4408699a271c2149c9b62b622c488b329a38587069966cc8ab97b29c34c879621eabf9730fa0f167c3f49c8a69922f4ed97328e32cf521e21ea986b3a63bc970cc9a628e2cea995706d4d44287f31e624b09995b455d875d433e0a72a69c9d334ca39eac981664b88d55c348d31da10e1e8a738e0ad34cdb14126436da50fd2e45d44b97a1a6b0848aca282b486d8d3624694a09cd5c425d730b61fcc788532661ca698a1ea284ad0ef2c4e6a0335e694e395b3225ec7355d10f2cd393823244c947126344b897d3321cc279a30da534bc89733e3146aab232e0b91de43cfd5758b087aba26a4b9591e2324a092a08b03f92ebf8bd14e5ecf39d305e13ca395d2c2694fd4ec21e788bd1b64f88796e2fcc1977)
(br 80
(br 100
(k 7 40 0x57c878a0b1e5fc408990a66dc3d56f09b2d246869ab61ec56cc33925dc768cb1725cd6310f33e2e4e49a12f25a5570fa0662f27098e11430c7a9620a906257d632fc628334e4ac652870af64ec276c392e2ea4f8951de2ae5943853d26a3ca0f53b0ea5a4de8452f62545c8c55746a8f32b233ca394d)
(br 92
(k 9 51 0x3dc4d86339e72430c3cb022724a854c93152c484988a26a538e78a92a6ca9833721472ba54aea20c30c8788d2dc1fc34c7b9eabd82a415cfd36658c28879604bf0790da1a61dca91166e453975102444b9b0e30211a7a8f728e5589a8430e61e43d48d6843d5710a911a1e440bda28e22c678de15d4e4bc97d2e26e47b94733ed689c8be91a1b42d0709fa2a4b30c09fa6587b9875dc3d49902e9fa3e84f45e8f74e4b108b1ec798c527621e7685e8fd16724c2b89903d144b888b07f1b47686daea60c3f5951675dc3e8b32220ed1fc2b9961dab985e865ac615c7697e02a538bf93519423c4e4f5154798f71712baab85f8d316662c4c9851dabd8174fd2c4dc85f83bade24c5397b1cc3027ea8e31432d3b28c3727e957196314850c5564528ae9392f643c7e8bf1da6683693d1732ae7e8db19630c2cc8b1e627ae88878aa33cd585cd772a434c54b2a0fd5dc853725d4b8865d81326272ab99518a5acb98adb125c4dc9750be43d6319a444c70f71ea4ecb19892ee294610c49ee1e6ae89e9fa2049d87d0de5ccbb8bf18e32c628aca1eb4855ced272488334f732a214ad9533a25c4658c512222cbd9353723f565061cbd0fe9c93b0b62043d87d1661bc5297121e5647b9472ba2dc4292e1b64f8be90f5041eeb489135434d4d)
(br 99
(k 9 38 0x564aeb023dc6a8b3870a7a1c2acaee25c166ac9162b4335b30d5294c88c0a9a1847889e94d2ba55c2ae5cc65911644aeb1a204adac61e2534ab8bb9faca86055d0ab534789521e23347b861ab25dd6906bcdb21e668d31eeb283f4cd2eeba8c08812ee1e2b18618f20ae6587e9b6116308779563dc26e61aca1fa3bc788aa1e25983dd5d354564992224d821e5e9593845283d15a1542b8d51e26cc3c54d22226eb287f0d53dc58d750795a44b86110a3cd8507e9864d4799752d2654229a129a2b4779770d35657d07e9c259c32d0f1ee5949e9350e135430c77ad2146be899222cc81c2b197a354ca8a51393dcc896b2ca444dc8552d27444b8613563229a9751e6534789595e41de43cae8db3662bab187790a356b983face2a6558559162a654858afa38e29c4889b2b27444499130a3555f1733225988105728c8894d384bf2c63792227a7e8ac94a2acc39953ca2e6be854c3517d56cdcaf21ee4085291614a2a8a98bf1d43dca909c97a2a4558cb3cab38a98b617e5999119e7094d1aa1844b9112d2114b29751e61aa789261ee0c33f47ba7a564549775c43029e95330a5e4678712f63c4b98612e2594798f72223bcb494d15ac489e8bd1535cc659953662accc8f72b25ac4d89110a30e5bd670c08bd5bca319124c308ad1de444ba9712d225ca696519e3cc6a96e2ee384ac98a07b85fb5643c479df27a73cdc9c2b18d55045649f)
(br 91
(k 8 39 0x1525044896f0cf26c4e41867e9ea3025e85f4f75cc3dcab0f72041bcaeaf63bc2a634cbd61c88830cfd4ec2b66996f17d4f55f09daba59d6b0ae9ee59c5595b17abb9ee30c3e8f50fd62c2d8ef3ca7243988f1567549b97b1a60d33f4856641ee33ca326c3bc3bcdb60c2c6b7b221eeac9c21fa1a65ea8e1464ec698d997e3c8384a932cb883d4699fab28564f71a6b48ac91a272ba8f30810a99fa699621462a4bd8ab1845eca50a08db28e5e92e21e6287a93e1dea68d5)
(br 98
(k 6 34 0x2b261cc796f3aaab8fd376724d79871a663c102789361fcb29832de1ec65ac62ea34c930fd2fc8883f4d32f43f499066ac65483f4972944f8ae9aa5ecd68ed29a0ed6250f156146bb87e93b50462ce10594d35bcf3)
(br 75
(k 8 49 0xacaca5e9a64ec598e0b921eed386db8619a5385715757c2f59f0aa6643c98d2f6144398f313b2ae5881d4e58f710e9cac61c4788ed0f71ec3347d0ab99a458aea8e2761eca91392763b4bf0594d32f49d87b28e574770ed10eca87b8bf2942ca4e4bd2764c87e92644414cab9aa1aac486f29a2c68786d8cbab2a981d4dc9951b69c93b0f117ab186d9662645298b0de53426c6da1e51c34d5d12609355cd506a9da48888aa619aac9860f155c7a95921e4f8ae8768c3334879591393bc8b9890e25347896f0ce22c888f30db2fc811c32b258ccb0db16234c7795329a43c8890a1de43d41)
(br 84
(k 9 51 0x16619a43c478432e264cd199f1de54ccf2ee2f24d49e9631574ec43dbf10f1b4e19cf0ca5f42a8772b62cc2987126e116679863223b4931631d436c59ad21daba97b1e6276788708598d23dc308cf09a174c48710ee0f43a8932d667c369dd2e243c9a9752fa3c4bc888aba18624d6334c1de618fd1ee2c6878f129c2cc853c4458451a63dc1c2568d21ee328610651641fc790cf16c7783c53b0fa3687b8870863f58f0fd2f2c9858d8f62c3dda30ad57c21c8330e5ec488788e21da478879562aeba86793b1fa56c55c160f71da678c31fa3b8788d306119ee38f765c33c6f0c61e23b4930c30c33346710f1463d821cc30de1dcad9792d24dc7897d5dc34c7887d2ea3a8598e615a2a8851e660c889362de33c878f70f11ea699112d2c28668669672c667cd1891392ab8bbaa619e19c3cab626a58c8b09b194302709561eec787b91e1da408d99a6392428712e22c66d8ef2223cc3344d84f0be9d95f2ea5a4bf0cd1fa5fc419ef10a54c3d9770de5bcab8f11ea6ccc79972be24c619913b23bcc2a8e1a619a17e5e46d9632a6704c185b3127e9871a63cc574c3384b88f121e3b458d75372644c79c92226547aba20fd63cb985528e64cc39751eea081fa66d7d55ca984da822a6c588116f1ee2fc76aea13954ccd1695ac9e854cd31dc3d4a9b463bc56cc0833aaeae835b062ba4dd7115d1863f4b892633c1ec7ea7616343c384d31eaaf8768518c3385770a0ac610c678409863e8698ef2ea3dcae8c32ac1c2cd87f3065dc878ed1de18653af603d9773927baba2ac9ea8e0f29c2e09770f661c878cd3a25048d2f407f2de2048797d11651887aae708612d23bc499a708b54c5042d90a74443d350e12acb885508a4446793b2ea51c384d31e23cccb0e88ef4ecad9412ee3b4c593d15733c8793e0ed05f9530c313670b22b19891e21b6bc89f2d21d4c1885282234558ef43d4d)
(br 204
(k 9 41 0x51afeac87e8d55a43f5711da1a6ba8abb461fa5d55b0c2214778f31752ac5650f15913b16b3dcdc9c2354a09711da5d5730d351c3358307790f564c199f356184d196b10a3ccb793b2d24f49b9952b6504b88ed2ea45d770d364c504698fd614614698b321ec49110b39fa21eb193b10a166698cf2d229479996bb9732766ccc68b30e26144982922e2646595b1aa51cdc9ab1633f4a08870875a49e8f326a5c4ba8779a61a6c48611b6444bf0ef0ab02d9fa244559635746985fa1e7097127a2c6768779e2264c293530e625810d519a0cd564ba8acae22a6de985156634b596928e504c365c55c5bd593ea5acb18bf1965ccc19772ea4444c8712e24ecc08a52b62ee234fd0cf2043359326a7f4c2989282b285d53933e43c779471c2c787b8ae8ef3349f09d9c22ea234c19c105a2fd390ee5c4e483f4d34f44c9111713b49a98528227c6a9471e6c88769572b262c6a8ef28e44470af62c655c778cf19635428d7f0cf63c3f85f90a11ac89852d6156cb9470d562c355830d561c888991413b43089f26e2949d8f1326594bd9712ea204b4af21671469c9473664ec4499132661d7d)
(br 79
(k 6 44 0x26a594b998739617c3c95d27a1ecc58ab13d51cba87130a5e4be9832d619c2386311a5ecac8d522245c5e94d2ee54caf86697e3b419a5dd3b27261c26ce89aa7786da1e1e261887ab61ea4987ab12504658f3)
(br 160
(k 7 47 0x1631360fc9e96937e2648b8a719667c488db0de2ca7d4879896b4bea721241e97f3421869d87d36e4f4598cb3721943994668c5a5cf0be9fa4a8c9b3a179384bf0f72ac272beaee19d385730ab1b6ba87089cb822a8698c27444eced09521434c450f72042de7aae20e158d8d17d33cc287e97d6546a8ef29a3cc52947)
(br 101
(k 8 33 0x13927655c7886f1aa6547694d1b60ae9a69c94d2761ec6a86f1da3c5632d232e8b834d0f5642769a8aeae2164851591de1e2bcb261a61e263d53146498b1b06116538ef1dac098f2fa5a4b29671b61e43d94d1e25e43782f30629c2b97116c1da9e93b29a564810a6ac64ed730f151c4e49a95d2ca24cb499b37e60ca68db10243c9d8d528e564b307699aba82ba9cac654cbc94726a45cb29692765c4778a70ef5d4acaee09c9a6b19590e15744286f31a5dc8899310229c768db0f65c4b29691aa534a393b6141e25749ea1ed387e93b14d43c610a3ab25d4ab0fd294678f3)
(br 95
(k 9 42 0xaf8b79461bc4a9c267559356234b29532ee6cc6a98d18d58c57451b0613d604ee9352ce54cb2b2230228c6699d1aa57cd78c615d27a6688a44417a3bc3c946b9830d810fe6cc0dd771a758cb995f2226ac3858d159254879832ca24c379662b23bc85132272798ae8d56247684e4b19a656455cf75e44f434d0f1843858f09b99a58cd98b1a7a63cab9670fe57c799535a455cbb8750360d4b39cd3760bcb48991e615c3087307e58c4289527a13cc497335e6cc3558f1de9d84f4458ef0ae59cb48613121d4ef95b2221de214951660b4b29a63ccb997708a4ec9a90e0bd1fa9cafa17b0ef1572f2699faaea8e1633463b44d99a6ad4d1352b237ab18d531a59c3b57715b534be88913251c7993b6541aa5655d1165cca39b327655817a7b99a3bca50cf2ee2f2699912ae57c459852c6ba84e4598d088a4f4c495b06a6545298f3843793530a5e4ba95328e21c7694d20443c334fd5c455c30d392c41813f44299f28e4f4448a7384db)
(br 83
(k 8 46 0x12a534f52cc7e8c8b1e1c288869859a1e19aafb020871c4b18f10f430c670f11d40ee678fd16c4c8b194a2b24984c89365c354b191e0732545f0c31fa3c87e8a31ecb286694d3bc30222ce11ea5585590a0f133d730fd5e4604c7b262a66d87a887966604cdb0e1bcc185998f1e265c7783d3dc19a9c8fd09555cb10ef1634e452afa1e226e234cd5c43c43d49bae22acbd9591de6e4be8750e21bc489bf29a44443cd52ba5fcbc9831ee6f569027aaf95734d632b25f4388752223b4c395d1eeba81fa448b191a22c4288f1065cc3d85b1561cc5299a1c4379352fa5e41b9872223b47b8da1ea3f5850ab99a116558872e62941e86d0fa43c888ed1e24d47f0a30ef43cae86f14a0fc9a95f1863f4bd1e63025358910f0f5091164b310a2ac9c8c20fd3dc810ef4ec3c5470c32ea56577)
(br 81
(br 60
(k 4 10 0xfd38430cb11661cc3e9712765dcb4899)
(br 97
(k 8 29 0x2a66353926a43cab94d1ad334c58534e10cd6044487508b15c329222a619a459575fc10e55d631f42f4445630e16055d087ac63d87eae61ea26d751351de9b83f4f559443cb28779eab88488b786da1e66ab21ea1fab195929a1f44097526e5cc299711da6dce19bb0ce3c4770cf1de1124e5590db56dbf1391bf3f43b8572e65f43e8812ea56c6d85e8ea3b4888990f619aa692a1633846f07eac639887823ce1335771732ea23c3b9562ee55d470cfb7e1fab18ef5ec5fc788cf0fd22d3b)
(k 9 51 0x26a2b26695d0ac962c0878b8e11e36c2b48b62c3d456d9d19d55cc0b420cd2f46116361c3029e8adb0a6b477b1e4447987b84921e1de8b8359fa59c4e5355941165e89c9de4f44d55d0d43d45745319412478ae61593dc70afe0cf614550ad0b13f42e86121455ca990f3724dcac9111817f4b18f32babc82b4db302674e39111e23bd8d3061b63f57d1635c41626da761163847d0cd2b23d54d1da0cd3c4708712e23b49d9660a69a65e83d1d43dc6d8b122e3c4778f322253476902acbd266834b02166d081485d19cb88f305371c2043137660c2cc568f308b1fd8b19f1661a866a760fd334550478522cc4f06d18c14c710cf20c1b4458670bc116598b61c22ae588ad1ac3f478afe2b648858a1e5342058708b0f4328850ad22e219112e6184334ed0ea2b8df87099e16636d8f05e5bc5bcef04918cc69732fe0fe4d4570fd20456d7d135154279111e63b4a68851e21b86693d2ba4443d43d1c22043e85509e5f47694d31a1b47b93b1e63c4428572543d44e4bd1da3f46f0cd0fd26a5685a4cd564b897d0be3bcc09650ea4447986f6541fa5e9321ee19e7093b24c05310e698cf38477854d8b3d45753b29a3b4ab0cd0f13bc4f4fd21e6145995d222ba8194669731026d8f61fa2cc36c249b911619ca687b2f4379831261944c8951564ec4087d1dc2de3c4cd31e1de7e9571eebd823c879c233c7b8ed6240fd384b7aba565470a38aa39977)))
(br 187
(k 3 5 0x16643cba8af9da3cccd)
(br 66
(k 7 40 0x33c588588f718143c4a9562e8b10fd2043b85b05a5e4fe9350e21d44487930260c3d96b37e55c8b85d4cd1b44583726e5ecb30c21530da204c699a1483d8b31f443d710f71deb29110559ee9d8384d3614334f328e0d319e709812ca2048893d0c267cba96957419c4789b1661dc9a98533e5e41b87d1da5d4b293b61c276669652944c86f)
(br 85
(k 7 37 0x17b3bd812f21e4c29533ae5f4e104951cc197f3125c421c778f71e64a99108f3543dd6922e3026786a97b1fa624b30b31473dcdb13963c4dcc0b0e1e62f57515920463d8d2221de19cad9971c25e4c08cf1661ee448ad1166341debd98630e4987b8ea1b4bf87d1321ec409891e67a8acae619a5287e8b116624c678f322e63c879870b6634a39951dc30e709c7306a68ae8c21bc2b4779e230e9d8ed)
(br 77
(br 106
(k 2 1 0x3c55d)
(br 163
(k 3 3 0x564f71861ed5d)
(br 193
(k 1 0 0x91)
(br 57
(k 5 16 0x2c4cd1626986155ce39950de18c4085b0fa2448893b1da5e438477)
(br 61
(k 3 4 0x1b6768e10db3dccd)
(br 82
(k 3 4 0x3dcdb1c21c2ac8ef)
(br 64
(k 6 22 0x58cf710616cc399510f384778633dcad9113464ec45995564bd97d30a5e4378ed29a624349350ee1c44c8f3)
(br 196
(k 4 10 0x1a6788f50ea61c48861222594798f7)
(br 166
(k 4 11 0x1e2878db2a662cb29950cf71c288831ea3bccd)
(k 9 50 0x1a64f581384b59d10f7574d38391b61a48787aae23c45745a53958c5742ebba33a54d8f09ba170726fcb5b0255c9a9a72ba54c61ab61a74e478b0a27238aab86997a11c9a9dd37e56cc2abe1631b455036a720ba3c88a44426a478aeaae444ad8ad2342f46d9061862c42c5390cf3c47707ba721ea78af208b55d3b13d0794e4788e22ba4e433cf15f43bc4e4f518b3f462d630f556c4dd710bd1a44dd792fa6343f53b0bd1dc3885eb0a1fa2c53559422c3dc450c32f4bc8692fa5c4c29353426fc9d8770e2bf82f44798d33c2f47f0ee55c7b9790a64ec2a879222488334879161fc30c9114433c04b594d3174334db10e1fa3f89bae21ee9d84f1595e43c8570a25fcbe8f10aa20c244772226343709a95aca83bcd31ee0ae3faf60f733c488b19e231822c6b1b6614c697106e0694e4ad02d0d22b55d0f230c22cfd15943c19a6999526e1e4b59f3116235650c30fe3881b8c64ecbd966272114c599321e1ea7b8afaae4d4bd995222ba803723ccd36ce38668ae5fc468ef2762cd8703297a1c4bd83290e0c4278510aa634ca87907f1dcaf91121e5f4788c221e1e22ca669ee36cbe9870d23e8272668ef22e5e8678b88ae598830a615a4387e8fa19aad867aea19e318551e21e4888b61a621c6d8fd18156cce9d73e66141b5570e25fccf8669ad1227b89ead61deb883dd574ec2f42e86e1ee318389e21b6418e198f22214c790514d4334789711f455c289595e41a65e8b61e2be822cc36548b88b8c35ec0ca5e8c219aba98765c2ca1eebd84f57b3f4c698526a11c5684d0860963690f1711c4574551c714cbe97934c488f138633e6042b8b621ec7821ac61e2418358ee1a43bc7930e1ee598438c2153384778690e2184e185511e1dc488fe2ae30d5b0cd5fc33459b2a19a3e85eb264ec3191119c5646f0138652f4788b11663a87b867cef0c3384d322e1e4930d30fd2f4990f73cc334ed))))))))))
(br 195
(k 6 28 0x16f2a645c669733a24dcc787d2fe4446d8f329a09e2583f8be17a58c2b837126534788f30a64443b91e68c1bcb19a7222c683f4cd6544c83f94a0f3334811575d41fc8338e3bc7693b)
(br 64
(k 5 21 0x15d1e23f422d713063b444445aea29ac79852fa5e43c5690db59436cb10de1dc3889331264c79935)
(br 201
(k 7 37 0xcf0dab3a1e58c7e95733e69c5ac771632b48f0c245c2587090f24c4dd710e7abaa397a272be8571e244424cb11e61e24c85eaf60fd245c708f13c116588f36343858932a4ec28e3f49c85734c7989533e2c4709893421dc6a99509e614bc97d0ea1c4c184b36c398790fa20c528ed)
(br 94
(k 8 45 0x1b636812421a722729b91e004cd91734e044258b10c60b4d30fe1fa384b78950b618cae84358c11a2eab29a67b89ead65fcc18358f763cb999a2b46a8750e21dc9a833c4f4c30c626a67cef2ea5a4c78ab9ea11eb188d0966986d24430ca518f1866ccc88f52a64f46aa8e70c34c678668873dc33c632c65d4219160be8669c26195d1de2b45885d2f25d4a38d51ee6998f5ec3d8b98d510e1ecdc9470d3244b313226a22c610ef1835754d1391813847a96311e2943d85329a6e4ef9711624989e9da19a3e866a7621e4186f)
(k 9 46 0x18d0439a63c47a85d0b670c3f8708f6c08458d35ec6348d10f3bc55d470d365c3c57f034b0243c76b162ae564770f53021ec4199728e68c219171da22c6303f99a166a69b61f45651110f1e2b98698569663a9831a315a3d48791162451c574f127226a4e4db5e40cd21cd31b61e43a87b39e60cce947086c78568590f6308789324ec378f30b31356344d55737e17c3d8fd0ca3544c93b0de1d4bd81bccf23cf70ef116244a513928e166368f15f409ca1eac9472b6534592ae5f4528ad6541fc4783d2b62b4bd84791a1bc7989d8a99a6ae9dd32a6241897d5a443c458568ef2ba444a39172b23ccd35c419a3d4249bb09a3cc369710c6698f7222174334610f514cc787b03d4d321c6a9661d44c87794a5e4be84f58131ac884e47e9a63dc1b4610ea2647985b05e114fe8633765e4be98f0a645c3db461b61646a9631e6634af98331e65dd50e22e63bc7f0ee4d4c486f29ab287e98d0aea721743f8ad0fa63cbd9693721ec798d25f4188a526a3b43a86f0ee1c4c49115d44e4234439fa1aa788789ee51c9db0a1c222cfd604679c22cc43d9706a1b4bd9671531fcd197128e5f43c856cfd07a3a9a61246a83f8f62ae418630de5cc8898f0ba15c3387d14a4ec768679e21c27b87baca1393d4598d50fe3dd8906f1a62d83f5391dc1e443cd518438469a9a139334879de2647992a30235a234418a53065346d2e64d41b4f12ea26eb89850f16242b47516359427261af6186ad9111ea1393341a6ab9163f43d9ee1c44c86509e9b64783892a4ec6a8f328e1bcb10f115a5c47b8f30368c30f2699621fa598612ea3b493)))))))))))))))))))))))
(br 82
(br 121
(k 3 3 0x1223449d95b)
(br 106
(k 3 2 0xf155c3849b)
(br 101
(k 7 44 0x2b87b384c716e16c9aace2b42695f35615459c932f226424cb19362b643cd58b933a63c409620ad0b958c409fa154850639da674d58990ba36c589b731ec6851b060b6e486385e1573f4b316329c43c8b39a0f26288792221ec98970e132456c879562724688793e1c24386390f1612ae57d6718a26c4388b334335472763bc3bd5919e3447a94d)
(br 136
(k 4 9 0x6289b58d3d3162cc4888d30e5dccd)
(br 119
(k 2 2 0x384ba8d1)
(br 85
(k 6 32 0x935f4a08bf12263c63ca31536243dd8b2ea654348bbb222e44b9c32f630c4595b19e234788c54e47a8d138e21c26d3b28e534b28c9)
(br 178
(k 5 15 0x9f27257c8789f3f49b98d14e2763dc9718a6645199a0ee638d13122e45f94d)
(br 91
(k 6 25 0x21e6789721eb187aaea1e4c09590fd2442a66d99a30eb79710cf56c33c8b0e11c43b86d98e1411b69c8cf5e422cc510f27c468c32f64dca394d)
(br 99
(k 8 33 0x2be5cc3566d95f136b197519e4d458c6f2f61c25985e92a17e56d8109a6249e8678ab94626c229670aa6ace69752e264c649350a92c49305c89b166604bd80d09a9c99114e57cda9af0aa64c64aee07f3dd593ca5f8930de134c3861376564ef90f35e2ccd585539a33cba97127a0a4c4b32504ab8db0524d4fd0da704309bb30e43c1a84d39a33cd588f3126dcc987bb024f58d0db2b4384910fd31426c879163c4a68565992e24f41e89533419a788db27c36c970f118643cd1)
(br 189
(k 6 28 0x7b9a243c28d3916756ca38ab8f21643786330616c9e8b926a2c42f87a9c261c4f9590fe214bc98f2ea45c64877)
(br 195
(k 7 41 0x879632c25ccd79dd15a614ce98d33232418f4edbf3349e9d313b56c58d530c91dc4c8b092e3660fdab0fa2c6c5815d6365cba866cf7366bc847a2e37ed38d59d137e0dc3b9d527659c68abe31e57ca729a6d8689756243f4c511a244bb88b2de24c378f1)
(k 9 44 0x3dc1662b4349ee68cd395f2a662c329970a656c9e9171da9c90f1fa0f523ca09a22ccaf88337e66ca996b34e0fc4c87b0ee5e4398ad06e788fd26e1e44a98618a345610c560c33d850879e2c0855c9d88130645c8798127a9c8db2fc2a43f43f8f528cbd19151c57c6187e98a1e5750f129c344a389caea1e42fc7f0db43c3c46f25c36c4888d5642c6618d1534214535c115f1e29d8e29615c4b58abade67cc19471716046044d10f2a460d5b1715d43dd590692549e8b38518ca344bd10f2ea21eb1b161c229c23cfd65c214348f12b43c49d93d2c630d990f121e6299a0852763f4a333a2347a8c0b165d43c87e98a1ea43cf108b2b4c18568db564a6836c8518a54c3dcbd33419e78abe0c31fa6d8b19ee4b86d8c511662ccb83f15a29caf9712b2534599751d437e8781e9ee22e6188b07e57c3f94d1663c43788d19c33c6190f19a30a428673065d49e9353161bc46961154234628e621e19e7b8b619d10a3e8bd21e4186187a9eea38709264d8789751a229cd187d157664459790ad116618bf2d660c25d5b2824f46284589343c43d5f31619e8b87ba9a19aac8bd27c214b190f11e30c5387d11a254499471e2344ac94d0fd2f4c90eabc2102ab95907e3446698b35e43c5656f0ad166c68651ea51c788668f25c42988714e27c628c92b61a4cb95f2ea1dc2d95322e21e76aee0973dc59957116344fc8953924d4e798131657c3d89f2a623461851ab26e4a387eb5e734a697119231433d752e458c4b8b181b94612e4d8530fd16c309951722aebe93737e45cb58731923b45391e67413958cdb5d4b0833d3913b3f58b0fd2ea5644b9e31a24f85e8cf2ea60c5393b3363b4a9af22eab785691a11ed78329221467888787099e6284ecc521ecc8568bd24c334789165dca3b261860bf3dcc29812ea5e4c988d33256cb08531da29c458c339e54cb895f2de5dcc68c512e3456313d43d89))))))))))))
(br 98
(k 9 56 0x1a6a093508b4ec539472ea2ead2859b326ec1a24b8a0a1e34ca903a9a6399ad2ba18622c87afe11636c7b17f1bb335531570bd34c3b84f1c44ec698ae99a5683c92a17a22c5493b2641de698cb14763ccc93b1472723f4a086d17aba87797e74ca313b09da7219a87b2e1cc4a9b11322b4a389db32344df8bf35a69cae8d32449a93b5fc568b7afa2ea538adb8e16cdb9b12c26bc4a9d3132234ea8bd2ce5a4649a73ae6b4df8ef16f63ca39532823457326e2ae3f44ed9713b754278cfa82186399ad26a2ae879d92a60d32ba754c36f4d883993b1facc84e4fd21eb487f0b62149b98f36e584d79735e443cae97f38e5856b0ab9864ec69af60fd1961a437a8e5043b8ad2fa5c49a93b1de26ab09d913b2eab496b19b5ec505671356fcde8953626b44cb2a1575a54d0cc96965433c9dafa21e1f8a68ee11643ca70f6186478be92a1fad789bae219ad284299235aaf866b4e1fa699530cb2aeba8be97f5acb08b49b72d65d41ecaba76c7830cfd2fc63cb990f7544ec55cfd21ebc8a68cd5744c86190f27234c9710f1573b57b0fd1a65e8658ed5bd630a0ade54cd08fd21e534bd8bf62428c878b9ac6c586d95d26e5ac4dc4593b334a99470f1505930cd1691163255727c34c34d0f0a23b6539cf11a1244f9530a61ec2799735a51c7e87d1962a655c6989938e1eca313b1e49b94d028ccf0973444787b22e1dc539373526b47e8d33c5630f163c4ed8b0ba1864a85b0d31cc3f88516264c930a6a1e5b8879aa2ae43ca09612f64d4c98d52b6324d889b2d2534c79752deb28879472f654ca69732ac344878d517a19aba9471364dc5b9655dc0db2149d97d2ea7e8c91e23bd870fd11729a6696f60c28e4eced2e45349b8b92ee27c6886f16e5c4b28ef2fa1c43a89926a354698bd1265045f98e2fa24461ca699a7086697b564196b286597279911)
(br 84
(br 79
(k 6 25 0x1b6ab9963d49b93d28251c5f93b30207955cae9750fe6548788729a7b8791daab9532ee60caf9751fa5044d9472ba5c86192224c8b85593b33c1e46dab62ba24cf30ee1265b88518e4443b4bd)
(br 92
(k 8 34 0xda93521c5a4b339a1e65748d15d62cdc98116e25c88846926724ba95f117624b88ad8e1254445630ad21ea98ed0f63f443c43cfd32c9d81cd572763cc7ea8e1b6384385533124ec318c4a8e24c5746512e1d4598ed22260cbd8cd122694e887b1fa32c9b07eb124ec3dcf510f54c3d9560bd43cae8fd12e2dc538ad2d25ecba89128e6187baee2a6624624184ad34c5b9d12ee1022a9a52e65844b8950ad1ea618d122e1ec768fd19a3cc3847aa9a0f231ecd90621e1e4b30ad1faa39111391fa22ccb0f74eca30fd13d5f4698f712e5347998910a4446696931c58c334d329a51c2343c86129a4d45591e1b63cc652d211a4598908f4ec2f53d0ed444bf0d316919623ce39af12e1e4598d143d41)
(br 101
(k 8 43 0x43d7911d392fcdd8530ba5ac649c926a36c4487708b1647a87d14e2b65dd531576441f53d18f2cc2a8931de2dce119e4ec7885b9a22ce22c3850f0fd5e561059a1eaf8aba8e2de28287b0633e3d45398316c43c9705e9fa57c3f4b335e4eca38a73341ea5193b0cf19cab09a9faba83667090f58ccf8f134c0bd384890fd56c4e57915655c665350cd6cc24ca71a22b44b8552e25d4488f11324446996931c5d49a887b3e21ea087ab1e3c4c18aba8e4ec9b0c49c22c6668f510a60c4d8ab1a2a68f3)
(br 136
(k 5 17 0xb6986b18ed136694c58b4b1e2dc5596f2e2344c49831622cccc977)
(br 99
(k 7 59 0x2725e4e2a053da724ae9cd3766345593730a694d19bd3561f42191716e64c2999719e704d39c704630c3b8bb9365ac1e5812e25ecc484d9ab1debe8adabe1b6c38bc9622645749107e8f24794d0c93343bd6912e282698f327a24c2a85b077163504678571a61c47989129c2f46995a10a24cb32ea162788d1)
(br 104
(k 6 29 0x8f19e5bc7684f282624c58950ba06a708ef2be2a6ae97721e1664287a96e3ccb08769532766687b93b1a6bd83855d60c23c61ab62765f8ae8cf1da57d4d10f1ea588ae8f151c19eb390f32443cab)
(br 187
(k 7 50 0x21e768d28790d24ecf732a1744186127a43d7d08a194e78893026cc1185333217a3bc618850ea244ca96126a54c9b35e2e64ecab15365c43c7eb2210f2ad7b1672546447e9661862a98b39a3d4e10ae8ef2fd830b0a8e4e4a985513265c4298930a4d4b996363c9b8710598ed58c87a821deb88b3ab645c3d4c90c324c28ca716357c59c878ee61c2d8f31e25d4b4993)
(br 196
(k 6 30 0x3c4dc9e13862dcc888b31e58cc69b30ca16cc193d2b44ba762e68787d36e2c4a69692a63d42ba1947895a6985cccf276c9870b0e5d4bd96f)
(br 91
(k 5 16 0x2f50f1ee1ea698698ee59ccc98129a32479869aba17e43cb798629a30d7b0cd276558b38c921e46947)
(br 89
(k 6 25 0x162b0aa6698b3abe20d391e22767e87b97e336d2866a9a1a63a87baf61ea4c8679923cc1c27baba2c6c18c307743cba8ab10f24c5754713b2144ed41)
(br 73
(k 7 53 0xf12ba29ae493d16963c5e5db08a2f2f384322e204ef87baae234299610ce4d4369a332e6acb895b0a34dc34c8f06a164d283713b26c5e4bf94e2765ccc0b2621e2d8b3b3257c5c58b2ea3d4575870a31fc665471412ac254571471cc3c8f30f52c443cc918b3f430c8310f1ecc1897)
(k 9 48 0x795392a67a93b0fa1fcad9412e2724b094d3323ba74cb193715a7883f8793f43d8ed13506997a9ca1e1fa26c950f56bc3847a9af22c25467ae61ee43c830bd21e3d4ab28e3cc4ec276cd97a734b98830ce2547e9692a62acc19711e26bc398792c63ccccaba0469ea698f11e6584b495d2763b43e87f32a694910b10915758d07e9ee34cae84d88f1a61e87311a3cc58d731920abb361a6c79733924f4449d328e708fd2c6254388990ca324399462e63b436cfd65451cae95b10e0fc9e98d26ac187ead6276559710fd664e387bb6627611cef16354c3f55f163534b497e5190f1a626aae89a91a2c46bc7919158459d950a373c6ac4f1e9302d19971791cc34d8d0aa0f23e8388ae26ad293d2d23bc4c8f51672542f467b1621ed3887ad61fa3b87a8b22d2a68530795c49b8c92763c455c6787b2fe6d4f998d29a0f64889db2a1f43b8c59ea3bc2deabaa6316c289d99273cb08c0aba3669e8b1ae2254e494126c1c22f50f20c34c879561a662c4ecab936cc9470bd10f55c9d94e27243c70947224c30d5af21eeb194d11e62c17aae96132e3dcd31632543dc7f0ab9fa768f33325c4c18b18fd4ec34d5b0bd5a4398f10b39e22c4b49921f57b0bd0649a664cbd9631e27aaea0f74ec0f27e87b3325d5571472ac3b95f19b3b41b56f0aa254c697b0f5244ca87d2a616c3dc8d29a43c7892e1fa2e6b189cada2beba98735e5ec709812e25ac9d9613063dc55c224bd5742ba5e8c921e2e86fc87ace3dcbf0a3186408f31610bd1ea7ba9a1533d479ab61573dc4b9832e65ec2f96751c21e479621ea11eaf90f2ac23c678f729a154768ef0b6316879471e65749b08f1623f43f4c315f4ec4588317e244b094729c4ec558d3664cd))))))))))))
(br 91
(br 163
(k 3 6 0x5ec7e8db1aa5f465893)
(br 106
(k 4 8 0x5e88b1224449d8db2b64d55d)
(br 204
(k 7 33 0x54c7a8f32b25bcfd2b23dca313b694c28aeb022bab88aeb0619ac38ac88d26c6fd6b0fd1e6bb85998e2ba3f47d0d15fc4ecc30cf1a2ad8688f55a4c48ac8d15eca085f9922c6658ae93e166878689261c29a97d2222643b979)
(br 79
(k 5 22 0x17b38643cbf85f13654c588a71966688b0fe28ccb9412be444618c92b61e6638f5)
(k 9 41 0x1350c73f43d5910b95a43d4d11415f45bdc10fd60479879aba1c23c8a090f6741ee4891a5fc2b47baee5345bc7b843a1e102a693d15637e60d5d13d1e6bb8c333459466855ae630a7a85c9ee102a6842aba1b6ce87aaea3cc9a87b90f5dc43c8d61c1fa5c89b99a5fcb994d2ea615a50f30f73d43cd735ec1533d4ac9c31e65ec589894e4a095d0ac91e878c329a1a649b1604488129a15687aca6686991a614bd87b1861f4bb8604e14d43ccb11de3584597316632c32d671a21a64997e1963d4c906d9fa3cc7aae221e594639670e22cc3444e4cd3d417c7d17e3dc3dcf329a34aae89cafa0f7334a68910ea3c8638cd5dc6488d25431a66a221ee54cfd2c20c44a8cf3963dc3d5650f55a43d5750e1564d18590879c2ae8499395e43d5710cd5ac2adc71395f4d307f30e9b834b022ded287110f20422d4d0f62821ee7a94d2ba4887bae61962b4c72f62fa0c5770fd23436ca71de5e87e87e97a5ec34c88922222639320f533477a760e134c7a8b1afe1b634cab0e161c4e4710ab1cc2ccbf1a556c0f475045ad26947d1e65f42c69c8d35043d49903710e61c830d16241de5f4799ee335770db0b3334c717f17a5dc770f31a23d4b10b695b22e704599890b66997b2f21c4588750a21dc58c830cd2fcbe88b29a3587988b8f33d48d0669a643cc30a08f50c35ccfd3245945c8f21c288879a765182f6ac9ee57c7e9b12b66341fa7a91a6945f87927619a589410f2ade3dd6329a1b687815f4e4ad9ea0dc5f9a65c8b19961b63ccb189126e2e48b8fa1b658c7b0f31b6bc8b1b1231c3f46d986444a98c925c43c17e778b4aba20c4ed873dca995b26a0fc31c8b3121c11ea7b95d2b428c878d62ca1bc5599d25422d3710f322a688789e1ee36cb317b15431d7d13b1e44c89d96219e648639961163dc43d632de3249713b30c31c770564cd2d67b93b30645c6491a1c231d5f2220c931c930cd3cc9b)))))
(br 79
(k 9 44 0x9e8a71deb68679e23b4358ab8a69627a98519f25c3c57d0e25043b97926a31eb6936418f12c25e43d8cb08e1cc2d86f0ea25cae96b33674d574ec499a517e2ca31c9c8879da5c87e95d51c2aeceb8e28e1cce39662642cc459a21e23cc3bcf52348888787aab24ecbd04d99f32e156789ee3bcb593b2f225ca08f35fc51cb39371a23cd8307ea7625cb48a30e26745e94d28e1bc538b31322c45f89311a344950769575d5770f562451c8793d57c5d49e9411562cc5c8a70e21e26389917151c335770e65cc43cdb2b2344c30ed2ae16930c559713457b0788ab2ae584a08ad12a59cd797312e1544984d09e3d431c613dc6d8f33542ae21cbb879b3e7b95327a594c19932fa65c6586799f31c3c4c30f75ec17e4e4f763cc49410cf43c30c7a9261e29a859af21223b9116642645b5751753d4889612ca2e46a8ef17a4ecac983282648778ab9c705997f3dc9b36c26cbb8d531c26a5ccf759c18eab94d1e2244b597f2f65d49e911282694bb8ef17acf87b92e2766bcaf94d34666cc997f2a63243bd0f65c31d7910f2cec187a90f74c5dd6161c28e2e4334f51db344879b622cb58910de2ba788d52ee1de5e85992645c6194113b61ca98ed1923ccc797b2be53488b163325ec878bd29a5049d8f330e5655b)
(br 95
(br 136
(k 2 1 0x14d4f491)
(br 100
(k 4 11 0xed4f4bc8bd3f417a65a8229c5894d19e4d4a38db)
(br 204
(k 5 14 0x2763543cca31da16632cfd2e221e5397d2d2276778db1324d4ba979)
(br 184
(k 4 7 0x15726a43c558db1ee2644ecf3)
(br 157
(k 6 25 0xce99f5749e8d526e29cb296b31a344b19ab0cd55cf688d2f4dc99105e51c9e8cf26e73cbd8b90ae1ccc68631a251860ce15044e57313925c3bcb115d6244c9b3)
(br 202
(k 6 28 0xed1465f4b686514e3bc408c712e5e4c49750e161425cb927a36ca08cb0cd282b387b98153471cab0cb1264d9690ef5943dcf308d51c4c8d5)
(br 85
(k 6 35 0xcd1aaae88b1723f4f996730651c5187137263cdd9692822727797315d5348b8cf1863b42f95b2be54ce18cb10e3cc689b310f1deba8db)
(br 76
(k 4 8 0xf31de1acd995729a22c768d5)
(br 83
(k 5 13 0x3349b2f46888b3066cc6d96316225c408f328e1fa574ad)
(br 74
(k 7 26 0x54ce1535632ba56c2cd9d0b33541eeaeaee1a6ac8ae8852b21843a88d1cc7993d16b2ce2cc930ed1fabe83b4b1a7240879ad212658876aea1a63f4db0d321c354499360ce9fa36c698871e66453950459c2eec08d52e67ba8e16658d890f725cb28ef)
(br 210
(k 7 42 0xed574b69593420f4e484136a214768cd3221c2318ad9475cc234a08be60c6794d2f4505b33021fabe870b1a1da328512c21cc2b97512e3cc4e458cfd1da1fc930bd31cc496905746697a519de1e46a84d9b60ea504b91960f735a51cd195f5dcc086ab3a2eecd9691de6443dc35557196604504ef139644bda1134233c768815b42cd6b09b6cc2e48731a624c197508136c4b8491e64d4acaf207f245af)
(k 9 40 0x17a36ec2ac63441775047bac6cf8451895745b5a13dc6995d1a24dc34c8f0f2114b592657c3dc61b9a1eec188107ea826389eaf6146398f32b22721e5811630bd3b47999f352564bd95f0c631d9129a08d2f4a695d2e66accd07b9fad989a89a95a534ae851ab2734d995f162ab9650f325c6a84e4f35a419676aea1534e47e9de322564c797b13934c3849a9412ca564b9ada282d88610574acaee34cbd2143858129a3cc15ccd06199aba8668c61e64089cabe08c4b8453663b59d0cd2ba1de1c2b794632c768f32e60dc6894136657ccf16910225c66b8e13933a3b4389c119d234bd2ba1e4799b32d22e4b287e8cd3bc17a6685e91e44815ccd71c384779621cc23cc70bd1deaf8478ed2b224cb49653a25fc388232c224444876a9a2c4aeaae3549b03f53904755c1a9c734c5e4469573a6774c09690e626c2e9df37271cd49832b24dcd593533a5198938225ca697508a594d98f327a33c6895b5f415a7e99118e6ec798ed1a2354a68798ad1fa3bccd1671623555f0ef1e630d6512e26cbab1a19f34c8798f29a2e42b69c95d0461fae686b55cb49c7366634b29891aa33cc88d1102564bf9733063ccdb9b60b90ad604448b11966cce98852c2244469af2ee7e8811aa504798cf322344b39731daa38568610ef224ba85e9b65fcc298328224c23c7138e6bcdb9ab12232cb38731da0d64b8352d2624c683bcb19fa5d4a695728e194b1102344bb9731e64386981ad3939e1eeae9c72f245c4097f2be4d43d831aee30cb98cf3066ccc097a24c5dc732ea5348796518e1e44b8850c336c7996928e354b3))))))))))))
(br 94
(br 106
(k 6 28 0x1c926d5d0ab22c889e52c26ac5753b0e154c43d9718632cc1877b1e5ccb38832ee57cd78b32b66e47a83d322668b1)
(br 99
(k 7 25 0x1390815e4b69fa215910cd244e48cb0fd584dd97127a1923e94d1ee2726754107e99a186bcaea1ee19a77aca0c23246991210f5dc619650ce6fcdd94d19eb385b5392ee1c4458852c459c649412c65f4950b1a72d786187eaba32c6494d38e22c669562da34c7b8fd28271cd59652e25dc6496f2f261c33563172b4877932024ada7e8699de2acbb88b29a3dcad)
(br 100
(k 6 31 0x5a4a350434d5d2be2a6e48ab19f1466b4f2b3a1ec1797126a2c619a6daea6bc28c930d326436d8304329cbb8ed2fe3bc5050f07aaaebd8952b25349e8bba763446787d)
(br 83
(k 6 23 0x163504ac859aba55c4197d2f65bc36c7794d11a518c30db1fa43d750ef64c2ac4d4fd5e443ccb3f47795d21e684f199b2d65bc498cb32e17cbc94d09755c5cad21ee32d770fd1c4a9865a8e1ee458cf)
(br 76
(k 6 30 0x519fa2b4f51861a64983519154c1c47f0d61ec3d4b10f55ec5b5711472cc4a89ca820ad63c1a8d130a54ca395d56c2f93b0b797b3f49db0e09c9fa7a90f58c25c832c2214bb87d19622ca68ed)
(br 81
(k 9 45 0x19d58ca9ace5647787a95362c4f5c735231ec08184c8a72bc8b49591decf876b421fab887eb060dc58d7315b6fc54cc5b0e21ebf87790a2ea3d89c8f50f65cc712f65843e8f70879ee3b55712621e3dcd11595743dd3b1c22ae3f57d04e4fd0e1334779a65cc3d97f09720421cab0e24ec7f0c31fa4ec36cf70fd5d5a510f0e134cc79162ce3b44e57934a5c4c18e12fa4eccb0c32c661d7704893b3dd47032abaa687a87b9de254d296128e67833cf71261faad87b9621fad4869871184b88c592a6443f44399a1fa428471025cc3f8cb0c319e32ce790f58c3283bc0361c3d4970d111e568709161ee3e866aee1faa393b0f64448d0cd17f3f4878ed2765987a87e9866446889c8e2ab266870ace186499750ca5cc4b8a9b1e1de605470e158c599572763b48887b0fa5346b0db21e162b195b1164f461d9f1390bc36c952e2272ce9b530611e11e56ace1361bc7f16f73c34c850ad24c36d730439a64b8709da1ee4082acd332c3d43b4a9a72ba8baaee1613dcd10879ee5c89d96609134ccf0709a62143a8cb1862543690f33a56cd09a515a2483f487a723294d0fa51d4107f2de2e43f50f156234ab93d2b2584bb94d11633cbd9350d651c83)
(br 187
(k 3 3 0xb3334ba8ed)
(br 188
(k 6 26 0xb12ea1c26d8ba9363dc58cb6aae0f54e58f17532c1ea9c935302c884dd5728254cb2b3a2c6b083a8856e443cabb3e1574e57d2e25ec122aea8e698b18db0ef2449710660c3e8812763b4ac94d)
(br 73
(k 5 21 0xc09c2344f717257cd59222a67e8810912c43f5c129a51c59d570f530c9d86996325c768830f632c5987d)
(k 9 54 0xfd0ab0b292e7a8fd062584d586d18771c5c8810f61a659cf730621e21d5b1c75cc3b8668970913846d9861ee1724bb4a1a6458e38c219a418b98e23b43ea724ec61c76aae156a69470468912acb4aba0973d49cafa0db25c4e4ef0c23b59f06988d2ba4bac611e679a69c9c26846d9850966f4c386307e724889b130221432841172584139712d61ec8b98f2c62c42de54caf88d15363cd29c14e43dda1175574704c28276a4de8bab0e21eee8708f675c2729eaf61dee1836c7b9533966c4cd3d43d5710cd5fc4dd6b0c6c58698d21a69a89c81b37a3d44b8c212e3a8ed19719723cfd16911aad87eb061871ea3847ba724d4b88c31622da7e87088f56c384a9b1e1563f56b07099aaf8410d22041f9831da3584e4d31bc25c4e48f1dc0b934cd895b2c665c588c333e9c99e1daa68c595908f43c5a5633261a67b8770c65341744283331e45c4a86310211c309b12c6584a697f0ee6795b0822e47698324458d3b1395f430c3f491276704710d30fd1ee3589722c2d26d9531863b47d0668cf3dd470488b58db11a478e134c8787b0fd72cda8810d31943356318f5343c269b0e1c2ae87eafa4ec5c8478db25c34d7b0d31fa3086d90a584bf8711daab8469064d87e8d308d38432842a761a65c8b49221ea6e5470a39eaba8878244d34e59109130c5948b0d35c42c67e95b28e6847089cab25b4e397127aa98830fa3b4a695a0fd34a16c6d8ce8da2341a8f716d3bc9e9b52c20cf0da56ace698c5b0a60cb88b7ad619d36c852765fcb98810ca1ec688b91630b19ea6986d9fa4b94d0fa3b44194735ea087e87a99f34c7693b28e33c779961223d4be8bf88f3344a8cf1b66f4e49810ce5d406e7b8ac93d2a61ee559ea1f43d8812e6694df95d5a45754d1860cd3dd0f07ead2c18851da15a21458456a7230c4098335e6fcbf9731a2674a68cb2d625d4110f20c2447127651cb3))))))))))
(br 92
(k 9 55 0x316598c593651c399b135e0d2c0867ac61942543518b724b096b1ad2c4c38ae9564ecc195b08f5ec34ca694e1a2a98990ad61426c830871223b846afe1ecbb91709daba6a868b7219eaf8810f54d436c7d1921aa878fd0605673f4e115f1b6b99110799a62b4559961aa3f4648cb2b623c931393722c63dc7e922c48384fd0f5324dc8ad0d52446d9595e434a699b90f243c7e9110eaba8a69573b44f43f47b07e9c259d770c92c46896507d5a4c48992226381567a9b934c3f4cb21e1da49879ae6162ba8879921a2569470d555c3cc7d18e1ec3f9532fe4449706d9a627a1ea698993f46589130c1621e56f16936c879730fa5dcbf8e10796943d89909721e648699260931a67e89130c0fd24d0f2de34c4e4bbaaecf864869a72334568fe4443dd3b28e2ba43cb494d276734568db32ca30ed2ba4dc9d9bb21e5fcc793537a62c3a8cf3722baa387e95a2acd28b1b062fe5bd5b0fa4f4ac91129a26a7a9752d25946d8d15f41ee25c618ad1e67a8ed5043cc694db1da1f4558c319228e4eccb21e504c49790f54d571)
(br 76
(k 8 40 0x2720d26aaae3b43d4fd0fd36c33c58ab651cb08698f75347b9aa34cca97f3064f4a398b07a1842d94d28267c2e8ed67451cafb0a204354950fa1ee778f32b20ad34d5d06a986d287a8768f7344a30d51a25587f0b1a723dcb883d2823bc7e99f2b61fc9eb320a30b19ea698ab1de7e99203427eaae649ea2c59309d93928e694a095f0871bc349bf2cc798ef2ba5943e9971262acc195933e534850a316224cc707b946bb876869aae31ca68d532c32c3c49343c8883c4b16043dc192599a63cc3e8d52ba43c3499f30260ca69111de2c587)
(br 89
(br 106
(k 5 19 0x4d4668b13c49baae4ec4993d2ca5646d8710de60ca08f331651c7a89b)
(br 172
(k 5 20 0x3346695f3d4d30c966cd39a65695312a694418970ab43c4986f1965f4bb8c71e64449d8c3)
(br 163
(k 5 18 0x1c71e226cae9ee54ce098b35a504be9892ee1a6648cb2be1bc618f3)
(br 204
(k 7 28 0xbf8cd2722eeab89eaba6fc61866a1e4dc3d4788c31dc3f58516d5e4186344f562cb5867a7619ad785a48799a34c9c92a2e6bd89da6a2a63d4ab10f60c30c9d8668cf3d4ae8732deb287ab122ba2ca9cb021a63787b9e624c8897d)
(br 77
(k 7 27 0xa99e23f47b93736dc13343b4e10cd2c5570b11a42c4670ea1ee3d84b8de1ee3989bb7e19a2554d0c90de1a6dfaf62ca878b29861653dc7ead619a5b4708f12ac798b6aba37e9d8ba89caa6d38afb065dc254c710f24c19d11)
(br 81
(k 7 32 0x2ae55d6d16219e568ed3d455ccd157694be89ab021dab0870a6e0a9b1678afe2fe55cc90cd25c58cab8851e22448b8ed3121f4c09c561c1e2b1a9a0f558cab94d3124a819e669b6b286049c8f13d47716343cdf8b18f75dc384788f21ee3d8a0b062aebd8f307e9c22155d0f71cc1967ea7619e63911)
(k 9 39 0x1572be30d9b15f6056f03c986879b70b62deb18c6a822c69b8534f559455c7105699e3847b8db2ca4089b96f302b8871c3c5632b4879611841ea4e4b11d42727a96562426aab94d27a4dcb29752ba43d7d1411fa5746390f2cac28f30ed1eabb8468ad0cd384698db2c21b657cbb94e1e2389711624dc798c7344116b190f1854e5a716d18e224669921da2b4a69610ea1fc878b699a5dc5057526e1b6b28ab90f5c42b43a9921eee38f36542da678789a219aae8c930a624a08f32ea5c4b49731861e6b2ad61712b4648f524c3b5830244cf3dc3350f35a5049e9852e2624244932ca36d7f1b50e11571a56306916cbb8a69025e4c2836afa5a44e5892ca1626d8678ee19a569751575c4c18931925cc76865a1e3cd8f1390879a6ab89e9373dc639651e65d57b01cd393d44dd570a75ec5bd35356674ba98329a3b4638c7aee24cb99bf21e3ccae97f61c2ae3d46394e534879813125c4378f30ee4e449b4a1173c434ca99ea3b40e67a9161ee3e8790fd614bf8c2ad65e4b88caa6a1dadf8d7a6e1eec18b4ac211eb29771776044e54107a9a6bd8711261bcae8f318e428b28932f65a4679c33063c4648c30d33d4b59560e13341e48d1021eca697b1da27a8789cb121c2559352c25043d4c92ba5dc388f318e2c46189325458cb984e47b95f58c649ea24d8b2224ec3b458ca70a755c19676b562ca688750c219cdb8b18f51fc5346695a1a63d58b0d371c34c6f0f50f536c6b07e9b6398618ee2de14d7f0f11fac3861a6e26aae853a7621e2d8699610f21f4b2af60f534c2c4f118c388769262ba43cab3061ea7b8f318e44497)))))))
(br 99
(k 6 19 0x55c7893d2b27044d939139594c08498e11aa588f30a715635e9e87995a6687e8b119a4b8668d359ca315658ca695d2fa5a45e4a72e23b42d8b395a3c459d7516725c354931e66586589334424511)
(br 81
(br 100
(k 7 37 0x36ca090f22e214559351655743d4552c2282b98b9afe1ea588c7a6e5ec36d3b29a51c688ad3446682510a64cb99870c61d43c9472f212c3f96105e1cc709db2ca71cde84f2ba5fcbb93b1b615465aae1b63d84d49d9e26789d92a444ac8f3)
(k 9 49 0x1e2789cf3c64782a647ada668b8a6e1e2db8345396741fc9717d53458c688f743c2b623cad6042c425c7b95a22ec092219e43d651de1ee1534e455d812ca504b1a0b3d47e8ef5bc5bc45cdb1cc334610a68cf10f15a27aca965335671de428ce8f60c78cf59cb8ac63b44e56f1de1de87b121622725349d97d344778851263dc5907b9021c4162abb3a43c7788526c23c459633261843f8731b63f43c5bb2761fa4d8f729c2ae6994d5ec384698cf32a1844190f2cac288bb062c643c674fd1b63dcb897b5fc59c778fd0ef33453ae633a3d455cb399aba86693d2821fc779ad26e7d4a69810de614e98fd0d156c308abafa18c43cce9362ae8b8abaf629a409891da1ec399832fe5cdbf0f11a63c8698cd71cb0834c30c1fd533f56316d2e6878f73025ed8b034c7099a9c8f756434cf328e27645c789351a21e24eccd2a65bcdf9732b2594778851e65d43f8830f23dd5d0cd2ae24424c6ac478d11a47688d0e65687e8de21e2b48b0f526c3f4812c21743a8668ce12617866a9a19a4286686a1fa4187a8b219ec78668c251c9d8ae9ee1f43f8791e63c49508114e33c7b87b0de2d863c459ee5d4e197b0f21fc778b78ad3d4619472ac5bc78823cc334c770234669c23bcb097128e1d44a98b26a2ac9b9592ca1dcc30f2bb86183f90f59c69836cc325c36cab05e3bc4993b15d33ccb0679962ae56ce789b1fa4dc7784697134c205651b602e4b870b021e2388488de624ac90f2825f4499861843c8f726a1dc428f30fecc8678b11a614158ccb156604ab94d28e1e21a55d0cf1842ae61af61a6ca87b8b14ec3c47b0cb5dccc9592e23b4b2af20d31fa3d47b8ef29a3c4488f32de588ab2826242d8770f25dd87032ccd27a3169d95927261b4a1c234d11))
(br 187
(k 3 6 0x11130ccd1da5e464987)
(br 204
(k 6 34 0x10f1fa33c418610ca1c44895d30e60ca39c1116624bd8ef10a1b4c086f0ef4d4674698659ea5583b4d124c25c770cd0f132cb39aa4ec16f4e58b58c302565575fc34c36cf56bc11a669e62ba51cf70ef444cf979)
(br 210
(k 6 29 0x13527a4444286f31e1ec3f96126e5049d9bd1221dc6d8a6956156c1866ab2186c09ab15d3dccf9af08e3ccc488b8ef32cbc939)
(br 207
(k 8 40 0x34d570cf43c2b493032cb134d790b1624c193b1ee19e2b4db08f0cd2b49708118427666b2a10f2b57f09a95abe8478815a42b4779921de10f1ee9e95a564a094d6143c55738235ab18812fa5a4c193d0e258869abe1961e9890f61ee5fc970cd1cc32c8907e272c286110a2ae64878a9a3bc8786992626a6a9360f21a666897126324ac90f1e21aa3dc9b06a5349504b9fa0973f4a095a1b69b90f5c412a724218cf2b4605711aa5654710f2c6c584b8ab9c2354778f75cc3842c4d321e32cd109b0d312e5d55711a24ca39350cb22c5b1e61dd3dc6790f0cf6041c2c09a60ea22d751e6ae8668db09715734cb161c3d4ed0d35ec33511)
(br 100
(k 6 28 0x1632ae37aa393735e4d443d952d6102b78669c23bc30d5d0f561430d7f0975cc25d830c991e3342b49728eb3845cd35ec43ccf16321ec58ab8a74ec57c8310f2ac8884b8f524c43c9510f344ac8f3)
(br 195
(k 7 51 0xab89b10666cd497503a1c4468552c211c7e9672c43f93d1261b64095b12a684b598319d63c24dfd14d2ae56cc9ba66ac2c4bfb8214d2c63dcdb1aa4b8568e10fc34d6f0db5f4c28879175c423c49b5e15a3845b0d34d4584558fa1c2ca9a70ef5cc3dd3b0d31bcc48f30ab5743b8abaf23b4a0911)
(k 9 43 0x3dc57cb119e5b434c915a43a87d34e9c9b11e22049a89cafe1ec8b8830ab1632c49735e26a57d811da56c3bd0f0d316933c93067962c283349e9b6c1877ad6058aca3c4708f733cb090f0f63b468ade16243d7d10f276b883f4b121ec4821e6695b36d7315f0cf43c6d89732c1ee3d44e5812c49d8ed2fe184c18732cabc87096953432c368b13cc6a86583dccd21e34c399c92a65347095a19abf865b3a0d44ec590e15f55d0334f53165847995934c3b50f1ee1dc499892f2614ae9415d415666af611232cca86694e5d44f57b0e21b43d96108f2ca3b8acb02204419732e23b44896b2ba56ca684d8fa1fa2c4970971fa43c930668ad12269a6e1c2bc86586e12a6a83348b87092a344b09410f125cbe8890da655392ba2f69b96b1aa71c3e8912e63b4a68812ac25d7f2766182b4cd44430c67a8e1860a722233cd32761864891711664c3f8ed2b430cb892620422cb68b117134c9b16731ead868a8e11e29cac88b5f436d73056acebf8b395910e4b869b7608f34c334c30e2584e197f376204e68611aa574be87914e2c64b869b4671cad8931e226cd49471da4a82b5375d419a588f73b659c2683f102344a39732fa5d4565710d57f45d4930b61b64295d35e3b59d01634e48f34cad27619a7b866b1e19a2d83d8c226ce696128e56cb69c910f11a6e5c122219e3b9730ad24ce18b3b2619e3f8350b25f44b8d52d212a3446ab3aca843c8f0b134c21e589865cc30c688b2584ae95b2fe15aba9bb1263b5ab1af0870d525c9d8db2ea33d6732c30cb79ab28e1865389b33a594278f70b663c3d883376204ae9c73b616730cd48812b24b87d2ea4ec769112febd840878aba5c4b28d55e557)))))))))))))))))))))))))))))))
(up (k 0 0 0x0)))))

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H2

open OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2.H2 := by
  intro c hl hr h0 e133 e129 hne hav
  exact useF (by decide) closedS (by simp [e133, e129]) hl (hl.trans hr.symm) h0 hne (not_goal hav)

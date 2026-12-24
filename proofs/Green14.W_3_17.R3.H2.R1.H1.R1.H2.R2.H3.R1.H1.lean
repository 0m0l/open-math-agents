import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for Green14.W_3_17.R3.H2.R1.H1.R1.H2.R2.H3.R1.H1.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1_H1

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
theorem closedS : ClosedP 6 [(133, false), (129, true), (132, false)] (rootF 6) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(pb 4
(vacF 132)
(pb 5
(vacF 133)
(up (br 90
(br 104
(br 88
(k 7 43 0x19f4ec8b8da7988131a4e425adaa09571923e49b8951ce6a4578368b71ce4cc1a9c522e7941488505e32425b7a15ebb86b8de1aed787aa361aed69b11aa1465e9192e657c6689d14e2be6986b98e13b5f5711415acbd87aaa61ea4987aade27252866a3e2ac6590f)
(br 85
(k 3 4 0x1412fa33c9c93b)
(br 100
(k 5 13 0x4b8af0af28c5c85e8b23148d86593a34c2f49523257c8f9a9)
(br 115
(k 6 25 0x5ec628629162dc438ad10a1444484909d16e518970b72bc5c86298361c33c590b329c0ad8f2e65bc4995321e694a08d3)
(br 106
(k 6 34 0x1ae294bd80a4bb8f10a21ed992829d91a12e1555d0a52dc295bd092276c59732fe5844488b26e5ec5c9ee1aead9191662ba578cb15a1cc8795318e1bcb791f)
(br 86
(k 4 14 0xcd4ecf31ee55c8795f23632c9c8a32225ec4e953)
(br 87
(k 4 7 0x1ea3c5690da2e46b82513aa093b)
(br 135
(k 0 0 0x0)
(br 96
(k 4 6 0x2f4788b735c1e29d96128c8f8d3)
(br 92
(k 7 37 0x2fa59ada1a6309b906d2145740f03e1dc3dc232662724e8638f633e8f9b30bf5dc34c652e22bab58b6ae611ebd88f94e1875b48c862141272b69520cf59c8b08d2ca254128852e64b8ae8b219ede87caae2761c879afe11a658abade1e6528a3222334a995f)
(k 9 54 0x13b1ea0f359c2b69d9413ceb187bb16282328493467942c82d0f728cd08c1ac220434cbd2ca2ce58d871671ed6d15d4dd1715210e2a96135263cdb9d738672cd58f738274c9b8350f647cf68f91a6734d7b2e282b885856764c08d57451a76c685b8ad9462885753b2245b4599616cc2fc5756d5dc5757b15b5cc47c5b8ee17e5386b98a0f7574cd0cd1ee888aeafe276af8234b68c7a6e6c4f391f2e64e4519e6245550aeace554ad8cd2222f45f916054a767b89713b2ce2a4e695f3c469aae1e62dc599b53266acc28bf06257c7b89c8f705e62cdb859326214398b1916aa87992e272b9879af647ca0879aee29c5e8f92225282f4ad8aeb0a2b6b19613da64c8d97730665d3b12e0bcb999b26e694699192823e45058d14e19eab8ae8cd1b4464770249ae8881755d3142dc6b97b14622cb995f5542440fcd31cc0be669524a8b29690a72c22944ba824e428cf33626acc29a32ee62c34cc391b356ad86b8cf23e2fc9515b2722dc2919f2b6258c4afe1167c8aba6e2aec68e0abe5cc4ed7b157314635552225757d066ad22aaab9672ba14a888a71115dc235a50f746c8b87b0f52f45a59b15716e29cc515d3e456d7f1a647d6b17719a31ab3aa619e6381227997e3c4c3a6627606b5b434d7d10646c5da821f23b91726e1e22c8789464642f4b306257c58d8d09155c4ec970f75fc3c5530f35dcaa93318e444ae8c524c23c35c3d55734c35c591120644b8812fe4dc529d72be1e6d08afb625cc35d6b15f5dc3cde507109455d7b2aa4cc154f70f30c4de87998a4448c8a70ee31c8b8bf9193c4a993a2ae62c9987056d31658d41222b789d8548915a4a09a932e3e4458a72f61247898718a45c8f8d32722f47518b19a2f45285f92e28ccb)))))))))))
(br 115
(br 189
(k 7 33 0x3263242ba7656c178991765bcc498b2a61744b85b13934c9e8ab8b73542ec7f1672fa798a11994dcdb8ae93e276518578a338ec1828c9dada60c6a8a12ea6ecb895b2de54cc485d5543145f8b125455c9eb0e276cb8629ad29c2b65fae61928798f)
(br 185
(k 6 26 0xbb0f65d97e628cf2ce634588c13624445b97934e624be8f930a54d3116d1cc5fdad15e2aaad8adac24e41166293a26ac08d5)
(br 183
(k 6 33 0xae98a34c5d96d5d44e81996660c308a315e71c358b70ee6a4a0899b16282679691331ccd58baab6262b3867b02584c29ad15b4f45c49a967336282d69815e4282ad9ad27a43c399af54c5049893d6246a987)
(br 199
(k 8 48 0xf628c4b9bd15e74c508b933675c309f33627643a9112e2614be9b71323cc649bb2aa794bbab615735a1ec9b5046b495181354bf9ab015d615b4f19972829e85b4a333c1224d84f10268cb09b71463e45998535e6d50697701e6ccd697f386694d59bd28265c69b121a626ce09e739a2049a9b5372694f29af1426c44a8b321e784629a919e65cb08c1192605a732627aa997515a63462c9339e19e458a70c517e9b8bf98930a184c68c136e79cbe89738e0bc539d7306604c99cb3f41ed33)
(br 106
(k 7 38 0x13235c5bb0e2c25f89ea6e13e59d7739e7941987317a2242cec494227ac69b53965fc788b11329d82f17f324265c134230435cb31336dc8784ed5b332a09b301ed9f5b456aae04faba9d87f25c2ae9db260f64ecb4b2e05f574b0937022184579b11425044caaa24c69953)
(br 79
(k 8 37 0x5d56d55ccb84ec555fc35ca313226e5880d09db2e389c735a2dc282cf8bf10e25461d7f56c1e4910b9304304e18ad99ec0829d571cc888609415547c8398c51d41ae4d97a17e12c9a8730fa1648885b1832546291a07d19e9d88722c3cc3f53b2bc2bc678399923c4469b539e6dcb88fd3a6c285045f9ae39ebaac215e2fe9da7a17f4ec3995b0fe604971c32ae3046491139612c5898538e25c28c770af5fcef98728245cd18b30bf1cc1788b1764dc538fd2745dc4d89db3e15b4ed7f32ec58ae99f2aa304459611555d59305f9ae0b635c952aa3e44791732626c9b9316244ec9989d27a4dc6295a08b176ab926262a990f)
(br 72
(k 9 40 0x304b48bf17a17a4a8b110e34c888850b372c4ec8f19e1ad66c33d6722c6797e272b39cd0921ec2a9613060bc798bb12a57488aca3061fa3c99726434c890511163069d8698ea5082fc811e26cc9a8952b43c45f87893a2e85d8ae95b1672dc5da764d5870f10fe4446513717e3084ec95052264e58f113b2c443977366224509811663b8988c51c723cd484f0963c43c8990f12348b98715b2ca458850a61848887726a1d45f1773062c59306797e538d68bb2b64984a8bfa724ccd293516c4d46785f91a2744c8bc962398428fd12a13a5e8d33261ec3b90f0b323c2d91115a1cc9b0fd30e3043b8d318726a4a9720aab064a8cf1624d58b0cf0bf2ce61c458b12d2ad90f1e2c2834c7e89d1169c9e13166644a9853962649b8589e217eaba8218a094bf8a712626c3b86109e134379991421745b99336e5a4aa8711e2164c387b26e444698628d7254988b16242ae789351a62fccb82c932c68ab93154c0e26293525c2bcf9)
(br 78
(k 7 33 0x2dc64a1e23ccd93b2ba6b89c98a62c5fd53064afe4b84093b4f4498f918711e6985c93b254538ab966184254891f24d8c33aa734c286d1725fcd997d312634e98712663144a8930c221c538b32bc2ea51aaa2641f29d90f304314168c311a2e4498fd1665f8788b92848884d8579a61829db0203d9ae1685916e61c598950b61d4d093d1762043889714e54c5197a27645937)
(br 94
(k 7 33 0xb123c5d49b1572ccc28adb16176c39cb2ba2341ec9713b4cc1f9371ab32434c3916718434c590b62ce4a8adac20c92bd770ad8862ec59afe0a133ca3057819182b6a7a11e0fe33d3b2142ccf90cf09b17f56c4dcd31f2ba86792a2e84d8c154c272508d31364585789b2dc06126ca083f5d4578989fa254bf15d2a6262c093219e43ca7)
(k 9 44 0x1e46289da6260c6990f3f64ccde97910e1fab389db8e10eb68ad8ea2da19e9d91e2fe1d4a30d7146b08ad97f2dad389d90a1a64489b9920adaea3f8f911260460aee1864e435d3b135305b309513b2daad96213b2ce4f47eab634c189370c32fcb70f927a4ed850f92c2a089b9312fe28c388771925e4b09b30d32b44ec751e20de2d89e902504c286d2644f4ad88f1995fc7893310a224678b22ea23c5f9c7222704b098130a1443b9a716270cd69ab27a6944c9371f22dca08d363435cba869adac489894e18656c55d4126e60c4a98d2c273c9e88f24c604d595b0bb1fc970c919e3988797564c34c6055b06f2dcbf8b12825dc2edb31263e4398a712e5844ecfd61c23c56ccf05b1ab0f29d9864dc4b82f19218a3d8abafe5e4399af051a76c38931f234c878a765c4eccc86bb8a73c4b9e73562c4648733524c4c99892823e4bf8c51665d4bc9bb35e29cc197762c0b6a765745d98a1542f8591f26247887b34e2b43b93730c66cd309996d65c78ab621e2549713b2dc55d9310f14c30d8b282162518618b661c3f85d14e4f4b0916169262c595b0c35dd5317521e54c9e8b93261a6c189912626e4389bb020d31ae1b575306ab8c197529c162ab9532c275cf393d22c1c48796612a1423688b222276588a316e6043094127a1cc7c97e4d85f96d1f205e628519265e4308432c2504c98590c926c28c850bf22454c8794e18a324970851a622cbb069aba54c990f96244c535142aa8518c53960527889c9622b6b082c49b26e264651390bc2cc5195a2662185f26a019314575312fc888c49421a6146649721a6308b29555d41ae9db1a19228cd98f11824486990e2762cc4c88d18a6787c8f15043149713b64c2ba2b65f98a458bb94e13b13ca09831a62243c98714e1845f88f15a6149513124c33c69b0226a35c618d34f4af))))))))))
(br 66
(k 8 47 0x5a29c3dc8d0a724cb99610522823ccb90d32b43d440a721e23683dc5d192518538f35fc174a50fa2ea4f87895209e9e22c6d6985172679661ee19a47b064d4126468b32369d851912064aa6698cd06e558a08549924d86693b3141927aa6e1393cc7918e1ea3d83d4c915b3c47b93b11e3344d8ab0da5788baf60cf27227cc28f72d67a93b1123146589b2c220c5297326a31d5f0449ea3244197f12a27c629371ee1b46391f262584389852e62949c9352c42c47889da6a27c6285115220465969172508504f32a65f8b88f136a1b4af8a91022ac9d9e12c27d45189f14a3dcbc932262878f90ea27aae82caaa5dc4b93317a46460911)
(br 81
(k 9 60 0x2bc3dcb309aaae2369daae2e9b13562fad69b534a30e9e8b6a822aed48cf8ee19e3ccaf13b2cc66c0f13b6cc7249ab1a1814e4b3b060bac2846a2e2648c88f939584ef8ad98313a0cf4e4b71eebf87a9422aec99ae1e644856cf132c46c438f72764b85fc47aae9987a84d56d3c53113b1831793dd5709c8beb389cafe2ce4c82eaca26ac09190d74f43c5931121e4325e3196ae845c798e79ea57400cb39773dc4c97f35c8d8a12c222e4d91f0adac2a08648f22da4b889266c786943b899162714ed83911a5dceb84b10e63ce79353061748b8970cf574a080f1ee2ccc696123277c9887535d89027646c5d3c43b8f533e47c9998117d56c9c8791322c29e9ae1923a8cb1120f2509520ba5848d8f72ca03cd9837166134d597f39e4ccdb95715b2a4288af2324c4ae87531e25c5d9352fc0feb38c122e734ba8c91352c42748daae1aeb882f0f10e430c970aa2a44ec79133584658b31764645f8991426b4c504d91f2ba4c4ab8c69521926089d9751529e83d45d6041e4628812bc3dcc792e6b9192542d21e2ae99305a6b4289b732e4cc155571764c43f88733e45cd718a2fc5485f2ea668ad8f53f45d45f98909d27cd884b26a2844ccc52ba4f42d89e982464c38fd39e25c47aa60da174668f70cd315730b10b69622e89ca3e0ba9a85f31a27c1c48d30a5cc4a86d2822dcc08991523cc288a51663dc8b15713554caeade0c130c574cf0a954c45a1e26a2bc629260ba2627a8871ee30456caf1bc56c26cf32a63243699b10e2cc4a85ba76272bc8ada6a16e5089911927a0e44caba334988ae96960422e7a8f233e4d55711b25c5d8f70f730c30d0f1ec174668c52ea54c5289d2fa2ec3b9392ca45c4c94118646d550c927230cb915d1ee2765b955262204c2a221623d46595618a538f926e2f4bd8ad)
(br 64
(br 86
(k 0 0 0x0)
(br 124
(k 0 0 0x0)
(br 189
(k 0 0 0x0)
(br 155
(k 0 0 0x0)
(br 92
(k 3 5 0x4f55b0e64d4ab941)
(br 136
(k 3 3 0x1e6aaab630c6a55f)
(br 170
(k 5 21 0x1b87b1063dc598a506a2844b89d0e62ecb289916e32cbe8bd2be4d4a0939)
(br 85
(k 3 3 0xa08cb15f4ec6ecf5)
(br 73
(k 5 16 0xf73d4ab91b17656c9a861942464638639221cc578a91e6236538c5)
(br 183
(k 6 26 0x8d1662a5631cd56c149970ca2dcab85991e174c39a118e284669b309154c2b67a8a12544d47aabe1424f5690cb1164c4a7232314bc8f3)
(br 94
(k 6 20 0x7b85916e47c2dc7b19619a2583dd752ce244fc95357c2745b942048ab63dd5f2364a90f0f74cc694990b72bc5d5310b35a4ae8bb1754d463919)
(br 61
(k 7 28 0xaf88f23c7a9352328b8912ba22e5d86d0f525cbc87918e6ccab93b2c23dc23cf311720c2c58f13117532e7993e1e65987993b2626689ea1e11f25c0bccd13a2ccc909a9e62829d8b31923083e93d13a3669c93b2c25fc4786d14a1c48f8f72bc1b499)
(br 69
(k 7 40 0x618464783f1e60c48f8210fa2dc2995f23221c449a307a1c42d8390915fc168d19322be329b3062962a987aaea07ecb84c8da5e4dc8a5052abe50866ae610e4ed350589424f86289f10e398389521422c50f15d2a69889e95329c57cf7)
(br 21
(k 6 20 0xf757c6694232c548c59221eac382848f63c3f97f07e1425286119218e504b18872cc4f4730c510e63c598cb0b43344f89dab65788c9315e41667a85d94246462953254334f3)
(br 78
(k 6 21 0x15b3d465a7a092a086131e2343b8ae9061c42fa7a97e2ba4f4530c3192a983f9532940e27897f18a2955f18e0953ccb321e1eaab8be9323dc3dcbb)
(br 76
(k 6 29 0x1ea4c51f176b198b2fe054174b30651acb982eaae2ceb888915e6941c82d0fe27a658f31921eebc8a08ea60cbb9331520f54f46d3c4628a5)
(br 83
(k 2 1 0x32cf5)
(br 169
(k 5 17 0x967a8e24e4c395d13d13d3d4a109f2443247f1121e24a8790cf23c7e8c512e2fc9997f)
(k 9 42 0x45c8f9e32822dab39e24f4d7ac627c5085895b13d36678abe09156d7f02c9e23dc798962dabc833cf131c28519167059d6327278a7a6659306d1d43ccbf0f51e45fc5dac21e24e4c511913e6ccafb065cc4e447d415dc3c5310f14d426a59ccf2721e4bf8bf232504b091755c27ab68f50b24d46288d2ca1e2488c709e16cd083f10e0d6244bf13e5843cccd0f24c45d1351ea3cd8f0b299a262508a505a2fa55c509ea1ea4685d1394d4bf8c72e660cbb8f731e5843c83f0963cc4fb2e0b71393ccd71cc5d458ccf43c3cc8d80b47d19a5dca111a314334bf15b63c0c9833561e4488cb57435c798a90d727c2c93509265cb09190e63082e8f336e6643355710e0a42855d0f727c988af9571c43a8b685a11a2582e8911cc58d0f0f74d4b9983232314bb8bf0f2598ad8f32be2dce9a0135e55cfc98f2ea75459d170f33d48c8c52c22ce55d6b0b362cae8c713b15d3cccd0f35dc1ea9e8e6176335311191e43d5730f360c2ed0f0f719a2f99761c24407278ac60a43986b2ae2cc7b87a935284ae89a8da1d410e4f8c226ac989da321e65f8aeaee21eb089cabe19a3c8788f32a43d51b20c294508a9262184ae8732242dc79832cf356c8789114a20d331751e218a4f85499a6486295f0ba0bc3797534245c2d866a620e4be83f9ea1945b89cae60cc5f9970f51e21ae9a9062be3981c90e2be2987a8ee06420d410f518a58859b064cc16e79aee2243c8798cd3244e4c32324a86189f1762cc2c6599222a49883d0c51222ec950cd1842444f8951525f463b2618e0dc41b1e0e2b988d85247c9a84f8b36f42824f85a1ea3284794a7e865847c8d0362549a97513e61cc787a8961fc509ae4c46493b09f1ae5986ba3218a3c8799ee142448659862b6bf87894a1ee3a87aa660b33ccbf2f223c1cdb315b5cc5746d10e57827d650f757c878532366643dc528c260cc387f13b162574c917e31497)))))))))))))))))))
(br 187
(br 126
(k 0 0 0x0)
(br 155
(k 3 5 0x5545c98b1862fec0953)
(br 135
(k 4 9 0x618d52a659c1c83318a5b4548cd)
(br 169
(k 6 31 0x639750f25845f9b517a21c4cdb713155c628c127261c62d5f2e65543555d1674641fd3506e16ce78ab15a5ecb791114e24c5c8f9)
(k 9 57 0x3ddfd35cd884dac21867c9632d62bab28ae86e1f25d9b90f768456d9f3262b6c397d2361cc2d87b90e2948c8a93ee5c4448b30c713b17f35cf742e7f44491715221cb08352f275cad9631f2ab8b695b3cc2edb336a16ea08ab98f2c25fcb198736e5f47c97110e2a4a09195a48886a9ad1dc2b658cd69ae6486bcb0aae5049515b65c33eaeb0a29c15d3dd6d2e4234798f11f23565998d18346c439710ee254539932d2664379b936e464cb8a52d66145a4adb3e2daa08c72fa2a4eb97f2226d58907b8f3354e798d40260c528730b62ccc28771e22c4a08a097a3245d91f36664cb896132e594c089510e6d4be8a92225fd670d7afe58d750f71422dab39852223243b8b15ec1e65788889b3066b8930762cc4485715b21c4a8b728247c539751525f4529b52fec58ad95732c0d6ada5ec26d8b3545b8a12322ccb398918e704e99972fe7b86a9e63242ddb514e47cb88551322a4659d52fa294ba877282aa899ae60790d526c648b3af66e4eb9b52ca376ab83cbde2dad09b72e264cb19811575fc574b733e0c93cd553a6172c184d9120bb244bd17b2842dc9515b2a455cb1133294555970f130c192578f11cc5386f2329d99a0bf1ae5fcc38872fa276c58a12e270c35d691ab6046a5a72f62f6b389d9626e46adc118b2ccd99ee45c5a5610ee7dc1fcb48833e407f1ae26d5d3dcb90359ee2e452a360d73522e4c39633dc5a4f9302c48ae8f12ae4a8b38d761455ca92ea5cc6598332e56c638b9992af813eae9553ccab89d97e6286185fcf13dc4a99719a26aaa8b7222988ab856d63504f50951ea09f6b4bd2d26dcab878b061e43d5610f15fc276798bf3143cc8d9524d46089d8ee31c8b879b022765c9554e457c4493319a7a4b597b31e4648b9cd3062daab95b13a2dcb98bdb0a24c50491141794d98aea227040f82f19665c6386f17247cbf8c90ee1229a95a2d25556f0504c319a63cf72aa3ccab)))))
(br 155
(k 9 58 0xb2b2e22cc99a50d65842e479af23563b83d58124cc38ae91a306d3858d5f1573d56913d35e705890f55f455d710f568459917163312a08b189b38250469b0a2ae4f4aea721a357c9507a97e7058f0ad9ea55d9909b14241874d636ec2f2798e6166578ad96321c2f4c2a7a68cd697b1326a4d99dd3fe72c60d3915b63c8b8ad3326dc64caf0f56342f9af34cdd86a99a1a6ae87530e2cc8c9bf2f24ed8b0f318656ca092e276464bdb362ba624c98830ea24ca09d11165e4c59dd37e6cc888730aa6dce796f2fa6843b89d3aa5c44c9393821368b887332254ad89755424ca718d0a12fa614539bb3666fcf318657cb70f313a37820d5f2d2684b78fa1895e4798cd3166bc509bb23225c418ad0f61fc5b8b315e1dca098332e4f82bcc334656c4f8af93a60c379a52326141a8f31666fcbc9e50fe63c58d573c415e7b8bf16e6ec598f31bd5553513d2ae316619792aa548b189d35a574c29870de5bc5b9355fc4647b8d31863c4b10cd27a5282fc78ac625d5304d8b91862bc8c8b334220c5897f3dc3796f11656ca98b73046bc2e9a52c23ccbdaea1833d4548bd0d35544f9921363c4a998e5cc62d311532626042bd3b2ac2f45093135a16c4589115661456cbf2c2604785393f4998c5)
(br 74
(br 170
(k 5 20 0x266648c52ea31c5999a799411f224cbd89d38a25c9a89f1862f4be931)
(br 85
(k 6 32 0x24d5f19e264c19a913a2cc4d9a51eec598f14e6040dc4cb7671ce596b21e3248c9350c22bcae8c71623143b91b13d2827893b)
(br 136
(k 3 4 0xc293d1e627aad8c1)
(br 189
(k 5 25 0x3965eabe3e49a9a932e45cc3877192464538f733655cc78b118e3148d96f1662bc9895d)
(br 96
(k 6 37 0x4c93d57cab9610d72c42f49d2662ae488698f20b0a6aabb2e276b4878ace17a4b88b21e2bc8c8fd18a5bc448332e64e43998322e47cad8f914e2b4649531722fc4c493)
(br 92
(k 6 35 0x56cf54f4ab82d15e2443084f5690f23dcb58af504c787a8b635a368c9b065d462d530fd2246388306a26c4e87e99a2c67c87d2e65742b89713e4cc9a91918a4ec988c9)
(br 124
(k 3 3 0xcf9ea11a5e953)
(br 86
(k 5 29 0x1ea56c9c88934655c258fd1392648798727a45c6389d0c257ce69352ba1948c8af16663cc08911ee334d3)
(br 98
(k 4 9 0x5f4618f25a45089917e30d3b1534c4ab891)
(br 68
(k 7 42 0xd621c619313ba5acc38ad95e1542358d0a222c2644699e0f6398d6b12165234770991b4bf8ea96245cf50f53cc8c8c726a4ec2bc789661e26480b4bd2366049d10619ab985995225c2343f06a43cae85709899e5387e8f24cc5f961)
(br 169
(k 6 30 0x588459173366998b2b62624597a27a468b10d75fc3c49b13957c2b66997e2624184695214c4f4e69322c25a5a13d42d298aae2ea3c49f0f129c2d65e8b6282594c90c31ae3c86ba1e31c4b9732324ccae935)
(br 102
(k 5 21 0x19b1ee284b08c3372794e290f26647c3c9170ad9a6798651ad2a4649312ae46463975)
(k 9 51 0x4ca7272cc08b123e774c28fd11b1526048f8d35f45a5a10b10c4bab26694af8910cf20c32846aca3ccd08b38799aec4856d172ea194cc8c260456d970910d435dcd15f6345046d0b614cc58510e624ce287b3c42d667a620f133c2b8831ae244b28532ea5fc5ad5f55c15f624619af4f4ab91f3ca2447e8a92825089cae63762ec69b0622e0aa7991f2824d88d9410f334c24cf163c3c4bf8baab61686795f22eae81d8d726230c498a105a1aeae8830fe1eaba8a0ae626c3d85b3060bc488549e6598508c59ae2c48b8a912665cad9394d43cc9a92e1e66391907aa761e6a09922ce34cc797f36657cee9313ca4ecea95719224c7e9730c2464b08c71664e8c08504c5ac60fead89d0c22b655c189a11ee5acb49813f2b089b0b60b4b169c97557c5f48d1062ae3dc7d2fe2724b8b13d457c3518e4d45f5312325cc6487ba76574bd0f51e2538478ab8699892fe5855b31e3f4ee9750e614c34ca126225c3684ea761e634ca931a276774c2abe7a97323231cae9352fc56c4d5574cc30a5d93143c20c7983d4d6a7a504b598109b6eccc8c33364d4276264f15744689d9921ea57c7315f55c5753118e6b8930f510e5d89c8f11e64b90f1574cc132cf9fa5cc8c93e05b9e2174e29d1382884d49310fe6045986191e6bcd98872ae193244bd1ee3121ec4cac21f42d9170da634549ea3cc3c45baba25c4c4adae61e253848a362b6bf85e9364cc8795f13a4585a41f4f127a2845885144229cb997f38a60c5f9613126846a5172660e42d8730da6348f82d136274619853022a4649ea3cc9aade0459e2714d798d2c4598611222f4168651932643d4870699eab085892619e6385895b27434ca70b12845f91909930c505730d323c369b326657815f4f4b09ed34cab9e50da4e4fc9d515e5cd692ba464489b913e5d49a8c714e2742b9333023f479)))))))))))))
(br 170
(k 8 57 0x5b4bf1e65fd3b2d631ce89c126a0de6087bb16136d090f22e276af89d8ee47c3343516359c376b1b561cc4ec612b64641789a9662ba2f4798ae98625ccb8510da584d8879ac631ab290f079a7663d6913b2ec8b95b35cb984d4ae8713558905a49b1e63e4afa764d46091f2242fc6b95f372334458af32e1bd1b09119a6787c8d712e1ae58c9b23e5b8244cd18257cd0baa07a3345518d26a5283cc024c15749d0f32ac9c86a9a632c5743ccd7444334798bd14a1dc999112366dc87066a7635db304d5994ec3b99b15e5a48c8af95739e6b9a115d2c6c48c495f21c58cafaf614a2a89a9767044e8c719647cea9391a65cca10bd1e630d710d73144d49989131e9884ec9b32435d750b4a765d4c68a521e5cc989bd36270463830d6333c9c8cb0e63e4448930ee25c4588319247c5587b22e5ec8d95f2224d4a90b68f93dd410f331a4c469afa1573556f0f9264a98a7)
(br 100
(k 8 37 0x1862a45b98f26234ee59ae17105d6144f965352b6a820c3334b30aba767e8890f534c2a4b3b5a0b15a51f18e19a3c44cc9b54c3f4678b35bcb98b69531fa6844c5693ea60ccc9a50c2774799335d42ea6b8ea1664987895a2da4c4998ad43c1e24c5754d44ec59ccd2a63f426c89196724d68c70f2ae831cb10ea3542822eaea5749705490e4c83e8fd0af21cc111b2ce1a66697a26a2e27a97213510e355532ac3ccc5858ac627c9d879ace265610b89ae1669dabe1632c42c8f32763f44f93a0cd3c4a72321e64eccfaf62c6154798fd34a27cc5)
(br 78
(br 136
(k 3 6 0x574698c12ae1f44f8a5)
(br 98
(k 2 1 0x798d3)
(br 92
(k 3 3 0x2723cc6b93b)
(br 126
(k 5 22 0x5e9812da30a2e9ab30e634c48512f662ce083f1312644991f1662acaf97d19663c59c79)
(br 135
(k 3 5 0x35ada6b8a14f49c887)
(br 183
(k 4 11 0x5747894113155c309830ba1fca993317a163504f5)
(br 86
(k 5 24 0x13d3dc1b4f130e27c3b8f939a4cc0e9172feae878aae56c7a91f2a65d443939196504be8c1)
(br 68
(k 6 19 0x1573c47a8ae8d328420cbf15f5845388715e63c7991f28227a30d392a61f255cb1879196ba8770f129463931)
(br 83
(k 0 0 0x0)
(br 87
(k 8 38 0x22e4e430c7aa8239a489190d528225c598f903e24cf29dd1675d58f3862b64e5871416245046d3262c6b5878a762c67b88cb5e4d4bd870c61c6b9e22f43ba7a59c8c97522e3e4638931a64e55d0751861f22dce598333e2cd3b12e46cd997b1f40971643c8c74f4ba9dd092764bc8213723d4be8bf16647c9c9b30da5086a93529459c698ad9ea4ec498b3366584d591f1fc35c8d87aa72794ba9ab26a464c393b68431e9d9872824d4bd9dd2f22c4ba8a51263d48f9e5272c68788b126a31c619960831eeae8b32721fc9f2625056302756c118adb866945756b2c22b6c383d0ea1dcf282513915434cb10b1634464ae98b30e17856d6d5f44ed3512627c6591f12e5ec219b31861cc3693114a4683dc788bd1f25f4e097923e64c2f4b35757f2012ce56d330f521c55973)
(br 67
(k 6 22 0x4e4ab89e2f48b8f30c355c5291f0c09eaad87aaea1365e47f0f16245d541139284d70d732c5b89e9751e2a984f8fa0da3c87a8ee1ea2f4a99f21e6458ab)
(br 186
(k 6 29 0x3024e4bd3d42a8f13ea17acc9352622feab8389661666587a8f36343cc8b13d1dc35d610f71e6bd89c8fa1412c4a51851e44f45eaba27a8c93318e1e2608f90f317a4989e8a09e2c48ab)
(br 169
(k 4 9 0x2c63d4e19b14f4d589f2f61ae99931)
(br 160
(k 2 2 0x4e4c28f9)
(br 101
(k 4 7 0x9e9ae25c63a72354ab8c1)
(br 85
(k 2 1 0x4ed5d)
(br 196
(k 7 40 0x15d27a63c379e509a70ce286d354698f522e764e09b7372754ee89f3ae2c48d8ad9e21a69c858d815ec5b49eb0a1ea998c293d65c27ac08f9264d287889dababc8169665cc1aeae93938a5cce088b1f2bf82fe6a88d4ed612fa27252846cd731cd9931)
(br 99
(k 5 18 0x31e55caf96730a1e43789f2361c43b9b305a4cc2895b35c98973)
(br 60
(k 6 20 0xb12c26b88f9aa1862da6baba1ae4f86189c9ae998ae89b5e42843ccae9ae41b662c43f98f1067748d91f2725ec2d85f092184598f91f427a6a91f2725286a93d2dcb9931)
(br 79
(k 6 24 0x30c598589811e68b98108d63c4195f1325f4b084d0fe75c8c8bd5744e5790c165c8f93307baba20cb087f38246cadaae6b89daf622c5e45997616e98973)
(br 197
(k 8 35 0x13b584d089da7264c63c9d82360430e6b8f78842babfb366dc45d8515f75c5fc3506a88d17a754db9ae3d47cb322fe3feaf95b16c1aa9e97f18422ead83c460a7a2f55d0eab389e89117c11e6a9261ead7827aae91eb58cc96b0460042f87d1f26e50c88b09263cea9ff15f58ca115d0b42be6b85f2641eeae8f32cc4e446d3b5f456d7916d77466457d3b5ec4e4b19ff4026bcc987d232284309dd12e6f4cc99b36e5ecb59352fa635971394cc35db319917a5283fb7647cb9931)
(k 9 39 0x16717e4647542dc4886ba7a788f9306b689d9621eab084d5570775756b0c3276bd87504ec35dc117a45d6d132585570bf31e9e86b9e619f35c8b8c356c3cd7b0d747c7a8e68d74e58102f55b57c4e55719f77447c73161684354f305e22c7c98d2f65ac8c91b08da7a3cd673a66bce0b2e0d727a788711f21ea4c8f71166c46d045aba1ee368ae97a3e4c106d1e23048d9b106f47c4597b2720c47c8bd22e3d48308f17e0aa4b81dd3b1b155c9b11647c7a86187a9ae9c87b84897e1c44d8be1f247c2f9bb1324e4bd875116418920798772be3c58135c604f529457435d57272bc83dd570ba5ac7c8488555743e4f30f91ea3ccb09850ac264730711d43b91f2cc1369d8f523e2cc9c9260e0aae25c2f97931e46cdd91f37a13ccd99935c55c4ed8156caeafa1ae3d43e5390b33c43d4b71e63362fc7cab60bf66c8fafe0aa5b42107ba7a1e84888f32e15c0780905226cec8478e2584bd8211395fc8f8921222cc2f0bf10c1f24c92e132574511170713dc7704c9aebe86b8ea1aedc89e8e617ebc86b8621f21aa41982276498c215d15d35c135353dcad8f50f92c42d06a96656c3f9ee1dc13d5b17610c35d831060f43285b0a61249b06f5ec4d5970b108cee91b09a0d47048d94a1aacc84d8c322c3c4970c21624982d0d747c2f8b71f24e4be8251ea3e85f85f9ae2ccc38bb13b2f47a97b34e1ec7c8b730a6ac309394cc1e90422c8ada6a57d3d0b1124999c500a1443d82d0da5e44187b9662fc5e8599f22baee8bb22e2b6cb9b313b55c8f8f50d74e44ec5f8f522ca10f127698973))))))))))))))))))))))
(br 87
(br 185
(k 2 2 0xb256cf1)
(br 85
(k 2 1 0xd53ccd3)
(br 79
(k 6 34 0x4cc67838ab60841680315b50456c9b2fa10c7a8ad9322b64189daf22b60bcb12222b63f9930d78652222dc3f84b32646d3b5ec3d4bd0f73044ccb915b5d44f51718e24c7c8c514a4c47e91f13d4e487887)
(br 67
(k 3 4 0x2ba4d4539e21e62855b)
(br 153
(k 4 12 0xb396b3d65ec5b8ad91a5fc398a519a4e4598f5)
(br 92
(k 6 25 0x1411ee3e45f8310ca6e4504a11829e9411962b4399c11064d858cf724c4b87b916282bc8799b31a6bd88914e1667a9352ea47c9897d18a3f487939)
(br 98
(k 3 4 0xbf0f22c4d74e4458c3)
(br 135
(k 4 11 0xb72ba19aad97b1826ccc18ad0e226c52939)
(br 80
(k 6 21 0x3eb023355b2ba3c49aa8262c58d5b186282c6888af62cec18a511933462d7f07f1ccbe8b317e29d3b23e1f29c82953d136b787ab661a6368fd)
(br 83
(k 2 1 0x7a8f1)
(br 136
(k 3 2 0x17a3cc304d5)
(k 9 56 0x3c43b8a08cf4f46191758c2c53907e0b2df8930592ccb08c72321d42c4bd23e1e635cbf0f1184164792626347c8a09aa27a4e47c8bd17ec089c8bd1f245c9899304a6fcb88b30f35d4c092e2ea59cf71173049a84d4b336259cf19c10ca1accc9652f27c4595810866248c87330e16e4c86aac21447c8ad89d9ee4d8bf1a631c61869ae230e45c7c92e1ae5e89cafa47cba9311faae89c878a823e4ae85f8cf4ec23d7515d23e59847d6364c47d611262ba9889b1fc27a598b18cb09b354b891f26a4e4ba9b31e6789161e61623dcf10f21f47c9121351a61846391723e70ce69b909a6cc8c9a10520743f95b13b2dcd513b3c4ad0478b13d4ae8c114a1ee6a8bf1f22f4d987f30226c4198338661c8f935262b7ace58cea83d3ae0fcf298136e6251287d19e3dcc58698d66d42f5e115d5e5039a11f21aecc8679fa19efd87a9864642c53b02c9ae398b315b6e449845d9f26c59d6111f22cb583c4f55bc574ad16363459c2f55b1163f4bf09b16e4b822c1498d39a12c7b91ab886b93b4c43e435cbd5d404dab6584e29bf2ce38edd9e12326b8930f76841d5c32075e465ada1622cd890c691a9c8ad116196184cf15d5ac7c96f06b1f2698789fa1ae4ed712ea17a98b1e2de0d56043e95d1fac7aca2da63c5b56138e25c4d9e53025bd9309b0fe2f4db97115a4c4c713b2d62b4bc8fd196196ad9820ad33c890219363d47e87d1666dc678c11062dcc49bb1164c43cd3b3561a6b58c711264cb896f23ec38b0b66b48798f72762fcb79b313b26cba9b914a2f47a93515b4e47c91f1fa2257f0f52ba2ba469410f71fc398a085e1eae787d0862b4d98b311633c3087a9325bc448c313d5d4bf97d31a2769a8a518e4c48f8c12723684ec309ee2f4b78f5166bd811aae9e61ac068c30866cc8c9173962fcda91b0426247888917a1367a8bd85a2b4234adb5a3f42cccf15b22cc998d0bd5d48f931196294cd))))))))))))
(br 135
(k 6 28 0x15f32caf89e98662ca989b2ae5ac8f98358c1369e8b7952b68712621764387f058ccf4f4609713020a4b59352a623c8b09b262498c52e62c62c6354c325c2c57913127c5385b55d2b499832d3d4e41aab69560bb31d7b)
(br 79
(br 124
(k 3 4 0x31661a6a5045b803)
(br 86
(k 5 28 0xde388991e228479879ab600c179a12e61fc499e5354a997523e4e4a088714e25c8887b18e4c454983)
(br 85
(k 4 12 0x3547b8f514e2a4419b723e504c18f307bada5c933)
(br 98
(k 3 3 0x4d4b11e64e4f1)
(br 185
(k 3 3 0x13133c7b8cd)
(br 84
(k 6 23 0x3cc553dc6194116e1dc8b85b93d54c4c91f0bd2a66953117517a9a8ab97513b56d5f1af17a9c88892e6b88b14e27a5d8fd2f624c3d8b9)
(br 189
(k 6 32 0x166afaca66cc496b132ae95712e172509e50f31ec4ec8314a2f2cc8bcb7275c398ccb0645c2cd8f13d2c4019a132e6ec639c123e56c99953)
(br 92
(k 6 37 0x35d33354d718266cb8a0133e22cdb9831762444c8130be25c888f335a5fc5f8f534265c7e879ab69d9390f65d4e091f26a5f4529532622a646541)
(br 83
(k 1 0 0x93)
(br 126
(k 3 3 0x164f519a5d4b3)
(br 76
(k 6 21 0x13b38aaf86653d56c2cd83171584998bf8b155cbc86b8f62fa3f84881d1e41666a9762365b8b897e2ae989110ab9223d4bd15b2726389898347ca0953)
(br 93
(k 6 25 0x1aa6a9664d43f9651265f4528b107baae56c9b23e2aea0879b062ae6393910e5d455d310a15c48886697a1ec998b709b5843dcbf)
(k 9 56 0xd781ce39112fe13461c4d47956c21c2d1872fec687baf25f4018a51620bc4ed390d75d45e85b9ea1ee3f86ba2e266c988d9395048f84d44899e2c4459df0c26f43dd7f0ae46c35dc12d24e45091723e2da669753ae444a0aae1ae1422fd3b27a56cc100ad570f71fcd711e1f4289ad30a584bf9c312264c468970d617c8893330e3b835cef98b13b28435c872f27b8f530e03c83e65cfe85f354830832c49c8b5aea1ae8f87888f3ce45d5b0f105f9aa41b1e1ee23eae84f0fe21c2fc5725c02d284f71ea5b91106a9ee30abe06b26aadb0631e7b98703e12cc19a90866d41f9b93aa7dc9e86d2ca1dc55d1933e9d8a12e27041eeae93d09a9a9db06aab6c58c39e61eec28c79350b155c3dcbf3fa1e2c28c387e6e4eb96934a0b4cb8b493d3341497117a3d4dab0202da7665cf29aa0b65e8ea0d755d930bfa76c48ab93d17e4183c8c118455d1704f13b3dc5e94a0f526ab697f6343dc8717909ead239aab9a5386624c18cd32e20c8d8abafe236529ee12c308b122e27a7a83290e2fcedabe1873cd3902f53b574ab95b22c35cab91b2724ec730bf0528f2618cd17c3169ca3e2be2baad8b12f276ce091f31a65cc998923619f5b4afaaebe8ab89eabe21c258772b62e27a84d0e66148f9db272b084f4bf8c322e75cb097d2be6b460ab6ba8ad93913d27655d5f10e302eb91f1fc0feb68d55043cd1126c16d27a5045e9860d4c786123247c7985d10660cd51ea498184f694109b4ec9e8f52fe2daad9393127ec399171391854ed5f23e6dc27aaf96e6b87b93d4444981f1164cc7b16d0e20f75b55717a68c498b705a6b48d94127263816d23c4d9ae1ac0491123660ceb9933826f4998732f231c3c9412d22fcb896b19aab8f54c411b45c5e8cf5b4c39b7262355530284cd55c7b861d5f2ea0e27ba7a624db9111e6504b3)))))))))))))
(br 153
(k 7 45 0x4b96100674ce0899352684178f307bad6ab97f10e9d87b9622ae4b99316e62ceb9a73c61ccd69a930a0bc3055b2ea54cd719a366e58ad13b6ac56c8b0bc9532b66ab121aa55d870d530e5d85f8f324c2b49a9722dabd8a716631c65856c59a76c78888ee15b3ccc50f73e431e9d8f65cc54c62a623f45596f)
(br 98
(k 6 32 0x35a574bf93919a33d5b2ba1c45697b0be13c6591f18e5cc5d9353c431cbf1a6162508b914e24c888971565bc1795318246c988f9)
(br 96
(k 8 45 0x17d35a4f46782b3826cc5293513b65c639ae2ba5088bb161cc0e9ab09b04b8ee7b96707206f26cbd18e45c3991b57c1783586796257d5b0064d526d610508c71ee184ad9aeb589d93d60c354890ab9812f4912e615f354b30cf26a2c456dab1c960c7b82f0c24441c9af22e2dc5e889122584cb99f2e65ad7f06793d166ae8c72ae21c8b9832221124c89714a584bc8b10e65f4b88512b60d44c42f24c4ec6b8871623c857cc32fe2fe37af615f0e20b4d734c35c78a3e10e59c56c9b31ea985a53d0c33167b9315d423eb196d4e43c4ab026d3b354b91630afac655cf726259c3cade19e458284cf32c2ba368d71625f8ae9f23f4538ad)
(br 76
(br 189
(k 6 38 0x1cb2c65e4b0aba2beab9c5142352ee93516262c3558f2de5f45e86f34245c8897332e47c5b8a93822acbf9992b66ec9c83cd393d47e9710ba294a9931)
(br 169
(k 6 29 0xb298513d4e4ae8b92fe6fc559ab2de2f458c9b2c21e45f8f926a2b48889718e47cbc9c32ae5ccd095b13d35450531)
(br 136
(k 1 0 0x15d)
(br 57
(k 7 48 0x4e42358137a61cdd9d53660fcdb9995943f5410c245c3d8b1306624f889b4f41695713903a438af9062728f8aebc21dd1ea9ebca272b08a09524d43c8f913d3542cc9d8ea0d34f42c8c31f22d87a8cf24c3e458af21f23d47e9421ae1ae678be5cc21c970f92b41aa58d8131c30d6f0488b24d43d0872e43d4ab1674c41e4a5)
(br 88
(k 6 26 0x6955f2827548d8a09e655c9a93923e5e47e8d308b9e2c189a98e142b987b92e4c4388791262acb08bf0d72f46a8f9)
(br 183
(k 5 23 0x1cf504619e2b193117e2e432d5734226cc087b3062ac3c9e914a4648f96126a3e4504d5)
(br 171
(k 6 27 0x1fa5e88d1f21a6be87c9527345693538645ce487aac22e44589a9aa1e22c89aaba1ae11a7b9616943dd7f12e0f263811a6a8bf97a7b936056a767babe2821e49a97f136c383c87e97ead87e8bd24c35573)
(br 185
(k 1 0 0xd5)
(br 59
(k 6 22 0x2c257c8f96b0d3574c095b069a72df8789061f2508a513b1ae3f84189317c1aa9e9361ae30ea098e2ba9882ccf160c5747c8f52e41f27a8d71741644d8791f25b8b09560ab0fe9e92e13d57ccb)
(br 152
(k 3 3 0x1fa5749a97f)
(br 75
(k 4 12 0x15d354c79e22f4459171663e4448b915a2ac2a4f5)
(br 80
(k 6 14 0x4649a84d53d5745c87c86d174354ad0568b94f4b305cac66385753d634d9b0258c3a97930663c419d13365ac79b2e47ca08fd)
(k 9 33 0x6b8f50d75ac6a878abe59d8528262457caeb1ab18574555f435d350d51e44656107f18f1a6ae9352be47cda8753125847cb023f41ae3549daba1355755f64c63c504f70fe2c6afb4a19e3546b9721ae3dc8fafe15b26c9a8fd27657c7cb061fabc87890e2726047e9521ee52826c3ccf54f44645d26a1e42be7a8ca27a5288b0d52e47c8d315d5e4a08da0f54f460d631a632c3c44590e1e47c8d493b4e46cc56d636943d4b19852cecc82be32d6326a9eb2613d56cc796b1e6cb89eb6e27a5489db7647c4f5410f72946ec789fa5e58b06598d3d43f4b90d326cc78a526a31c5b0a0a3e26a9d95a1f25749d961163276e7858c8b2ce3dd5f07b2e43f47536e20c8f8a52cc0b95743d5994f47e9350be2948906a89e1ea3dc9c917076174bc88b02e2c8a0a3e20c528b30b94d4354790f12dc45cc70d50d4549261e6136ae9560adabe5fcd71ee5747e9352f41aeae8d51e614133caf8f758c4d55b0f52b464dbb067916bf87b912116e184ed3d26c26c7a926282b087998e28235cb91392f48f8a095d2ac0b94ed009eebc8a09817441747bb1ac38b38a0b1e63446d5f0d51662fd5d18106b8aaae869a7210cbe8a50be2785f4f51412f47c8d52ba594490c6aba56c2fdc30b459c1e2af89eace47b262ba3028c8f136e1ae9c8ca34a624a095d6642ce789fa2828f8c0a6a19f276382789b358c2e8a91662b6e18e2b1a22eb08fd0fe17c9b1412764d44598b34a1e63f8fd1f23542b89d99ebc8a093907bb9e788529aa498122aea7a1faa087aa7256c5291f0eac3834c8d0b33cc7c8af9aac18b095d2b61aaaf98717a4185995d282184c18190fe10cb08bf1fa11a1691231a3f44998331e6dcc99b338614a7bafe33e1ae3f9b718665846d8f13d11e7b91716b59ce18a92f26dcd991f2823f4658f62763c4a095a1aa35c54a010be16c388ad2e25fcc39b726a47c4d5990c22ccd99411fa294790d52ac6b)))))))))))))
(br 80
(br 126
(k 3 3 0x5fa824e4164c3)
(br 73
(k 7 40 0x2ba3c4ad85d3ce1a6b888c8c20be1a86d15214c4d9790ae1dc0d53c53b57c3543f8f911656c1787722e64cd09c52f2755891415d433cafafa4443547511913d34cb90d51ea57d830c325c2f47a97e1aa3c47323e17a9c8b18bd54c3e45111f29c504b30b91e26393114a282ab8294599aa9a8a089b1bc2f4a98f121c31caf8b920c354b1)
(br 189
(k 6 28 0x17958d5d336704379b337e68c7c8833322c4dd8f52a631ccb87a88356cb99710f55f458d5709c8f923e7a9522b64d46d2de29c52931)
(br 92
(k 4 7 0xbf354cd2be9e8f52824d498939)
(br 77
(k 8 40 0x2762c45a456d3d1eaaf8d322e2be9c83ca6a3024649713d0ea3e4789b530a70c4f58d26a1dc9cb1213d57d9307911758cbb0d31846246a9395e41eecf87ab1e04d4f4d321c2762ed5f2ccb4abe12c8b9cb35a7049c8f305a224e980f31a21cc9979106744dd8613364d47cb2e176d98618d50914ec5f15d47c6ecad87aaeaa084f55f1bb58cc386f0a21e47c91f2ba4e4c29895f44e4598bd1ee272a094a0a09866b9522c6504c71410f7574ad9750a22cc669172c61cc6393955c334504d55bc354789162763e49a95a14135ccb0c59ea2c45b95737e56d53078aba54d310b11632f511)
(k 9 45 0xbd116ae97a6a9ee17aaf9110fa1448b87330a154c78f309dabe4586b90e0b23a8af9521a6c39b30f554c4645a466abe61c8d9b332e54d8d18f236638ae9890f63344587536654c888a917a4186195b3026257d4f45742dcf70b44647baf22fe464aeaae1866587994a3e454d3123e30e276c58f331256cbc9530bd65d35022d3b3547895a16219e7a8d53661625f87a9162ce6195717d5e42fd7f1750b4a991f0d34c431c5115a2482dc9a9633c5731192762c6a98458bd13cab8699623e48b9792ea2ba9a89a85a6ecb98378f35fc33c7f2221351e66795b21c30c4b0d52fc23c613060d31ec510f15f434c790d52946591f07d14a988730ea35812415448a7a6b4d32762b435cd5312a085e8c30bd236698ad1e24d43c4b118e5ccae8754e41e66a88b1f2224569532ae4c4548b11ea4b87894e14155c798678d617a4897f0be20c6585b0c26243cc8b1415e45291f26a1ea9c9310bd5741c4970f22768897315a3e45f8a72ec1aa9e8d9b0207235478a763161e26a93d4d43c4a513d1f29c8528f960c1ea699315d43545113113135d7d0d51d45f45e82e9e24d44c5571f2574590af9e214a6a9830a23583ccd70f3164970ad334290f12ae624d69850f156ca998b23e5cc2a8f32fa1ee9a869a2217aae8752621e2458528e614a538512823e4448ad1b41e29e8529aa1eacd836b5a1eaee8368c280c0282d23e55c8897910e3e48c8788fa2b4355350d51aeae8c4a621f20e23548b5fc2dc7a8a510e4489e8590fa4d4910d52221aa588921ea0b13547a86d4ec988512824446b0ab8313547c92e12e5489893d54cb98a71dc0714ed5f13955c4ed3515226a9889aae61d4888f323e2326254115d2aeb78a70d525cb3))))))
(br 83
(k 5 24 0x468b11227a8730ee5fcbe8cb0915749899e2949a8b90f91742c4f327625c3a9112f61fc4d8bb)
(br 75
(k 8 49 0xbd2821bc8d9192fe16217aadabe11aab99910e2ae3a9a123e2ae9a9ae32c56c9cabe624de8513461c42599b44e294c09193269e9570be3cca086519621c9a9220a92826b86aaaec68618ad93d2366b9b73266fcba8910fa4d4ab8a91dc244a096607735414859cf123648aba072354a091f2725f4b885b2ea2a4ab87715d3cd870798c3abe9e9572826384386a8872c49d8e60f75748d8bd30e0767a9063129897315d4443824daf60433cc388d52fc30c890599862c43d8cb26a55c468ae0bf30c8b0b124c2cc6b95d1262244597245c3dc58d413e43dc2f53b2dc3c4b193154c17e278b72b47e8ab)
(br 85
(k 7 50 0x2da3c55d3f661ce79993961ee4985c9063e4cb87338274c9c9172626e4d98f515f34c3c4b4aa605d664650f62a65b8fd0f14d40baaf8f15c41f29cac21e2ba8574b91842ec5ba220f13dd7915321c5486a9361aa658699621eabe8788ea19edb91f09e87954cbea820c32823dce59c716e6d53d2a624c9d97f0be664dd9812ba4d4308832fa2ec9897a27657d83069aa659cc78b333265c7e9752e22a4c198134a5f4db93b5ec335730d531c528f3)
(br 189
(k 7 36 0x4788d1365e44ed8b1873e41a9170c263c26cb35743dc9aaae35af289e97a19ae089a94a382588ab95f5844ed993422aeb7863b2e6a8c69ea0619e2b1ab61eab889e95211b3d55315b26abe866cf55d48f87985b97a9c87985e3f4b9931)
(br 92
(k 7 37 0xb381364ecf719e5bc1ec7d07f2b4488bf0da6aaba06d4f55b13d2a456cf92e61aebc86a85e166658c72250ad3e54109319e50457cad1dc1aab1b821f27a87a8d712650488ae218f3d42a53d0fe33d7d1aeae95f1366c4e99b32c66d5008cd2d66e45495b36e5f4bf9c132e734de8cb2de45cc197322231d570d5294a9869aea47c1fd390cd3f49a931)
(br 73
(k 8 35 0x369ea3c47b83d48f57c8f8fd15f16411f174d32f44f4698ada3e4d87b8cf5fc15a4688b1fa6ac3dd5d1dc17e7a8bd15f1e42f079ace34c8f86217e2be7ab821864f57d0d79120d4d296117e2b4ae91f0621f47c8bd5c44ed3507ba826b43e85103647c7e9391e2704dd95d63c26c4ece89ea1365eb0e08f9861ee378770b26a8ea2c256c1e55d27223e63c7d1e24d4bf97d0a23f4c58755e423c5f88930e5c42897d1fa1ece08bf9f263c5e84786a47c9c88b14c0d4af8f520c2b43c8f72762b679b060f92fa7a8bd5d415b3d4f917a4380fe3555f4f4a09711f25d4c19610521844183510e4e4e391723e2f45f9661e252819e7244483b8f29d9eeab8788f92a42445ea2210e3d53106791e1e45f8f954c35455cbf11e5884f55f2325d4b897d2ce1fc3782f0c261c598bd16e584ad9112a633cc7)
(br 77
(br 126
(k 3 4 0x66912614c7971)
(br 136
(k 4 5 0xab95f5753d1864c45bd5b)
(br 152
(k 3 3 0xf534ca98f1)
(br 191
(k 6 31 0xb73dcb10b22f47b8c095d66478cb0ae26cccd879a2e376e19a31876142c5753421e2a98a90e24d44d5570f32bec983f88d67cd715a22c3cd790b72f22f861b821664487ba3e0bf3d53915b2f2b78f9)
(br 86
(k 5 13 0x1aa5b49d97919647c419970f71a6ab9410fe54c7c8f5)
(br 82
(k 6 25 0x55c9a9ae58d5f31e54c2c4bf15232c308bc9e62828f88d0bf1529c87898e0f42c56f0f117c3a8871661865e87303f22c448f9)
(br 91
(k 6 24 0x30c1648b93557c8f2826b8589ee3163c88bafa47c3d5390cb1ee458c709d9eebc8833762fca98bd0f723e4486104f21c7c8f3)
(br 65
(k 4 9 0x1e2504588f50b12f45d8870c23ccd7)
(br 48
(k 5 20 0x4f4291ae0891bc912ba5f45d9170ea1f42bab69e66349a8479f21dc78919312144398c7)
(br 183
(k 6 28 0x1121ee59563166618f309261cd994135456cf51629e86ab061ea3b8f919647cbc9a12324d4c08bcaa6282ab97d1521d43cd75)
(br 89
(k 5 17 0xd51e61ec438752723e48f94118e1cc3f857d8b3864d5850715c41863cafa5d43b8a9)
(br 68
(k 4 10 0x46c7c8c31e6354ae8f107e31c5f8bb)
(br 102
(k 6 32 0x1ee4f4f71ea478bb0b13cccb88b15b2bee08798be7142c4ccb122bac68aeb26236b882b98e17ad981b0e62fc619530a221cdd87f15345cba86995217aab83e9961aed691f)
(br 99
(k 4 6 0x14135c3dd3d17e54c65873)
(br 47
(k 4 9 0xd31961943b91f1f221c27a9c97a1e65f953)
(k 9 43 0x3e41655b1862764e4b191b05a6a40d81f36a32c7c8bf57c0daaf9ad362594de8f33360a4d19a1376c68a08fe27a0f335c9157411a7885f87891eaf8cb1f206c0f8f33765d82c53947c2be38a6a1a64584f585061a7aaf8bd64c2bab4858b824e4adaae0f530ce587f38a3ccda9bd2ca6b4c498d2ba3e5611570f163c5051f17e3e59907b86987bac647a7a50435d83023cd54f55b15d0b4162ad9e61ae0e9c30f91225f836b763761bc7f0f755c1626b86197eb083e4b10f63289c858ad23e51f1190913c47cb321227b93b046094fba1b2c21222185d1ec5b4f29c10b40d9b5376574d08390a23e45d87ca3e154355650ca64c490f90da2f4750af9ae1fc7d0d34d434c8b1ac0f630c5f87f1f24887e1ae2be7b8f30b69aeae87a93b68456d990b0abaab9351e42beab82fc79ab69e9170d74e4658aba6a15d2fc6195f58435c9d95b3325d835cbf0fc8fb0208f2b6af91f2ae2bab09bb27632c771410da2f49d85d3765846598f1162fc7995b05d1e47c90e1ae3c435c6d2ae1dc9d8e61ee2f435c510f73cc3f8f91966ecc999711610c6186baae47c4391716c60cd89392321f2a08a095d58c2c58916516c3e4731631543a8c7b262bac283a916362eb8abb2e0ea3c4870f52ba3c83f1693cc56cc7b360ee6f5610772824e5990f3282658e0a6abc83d46191758cc09c517e4ecab9a10b60fc459792ba1d4dd91f26a5843f8c68e23025e8f95c41e29eaa61853c42c479352272c0869bca0fce98f72f27d4799192ae4d45f87b97a22cae8393126647caea02fd415a4c19cb03e5c4d196139e64ce89893ae714c59813b21b4e69850ae32c55c8babe634d69ae1eaa988bab62be3b91f2721ec458730aa4d42d8f30f21867c95218131e614d693d1e25d4d18f30f156cb105b0c32826f4d72a41867a8622ae9a85e88d0cacc8730591ee3c88b0e68f52c49d8cb1dc165892ba3e57d))))))))))))))))
(br 174
(k 7 40 0x27635c0391a2b4f10ad5bc164570cf1e6c389ab4a45cb88464911ae6642b9bd38e67c0f91763c33e070711941e42d0ad22488823cb19a1354f70cd31c2ccd317e19a4ecb70b35e43cc9e8be4c47c8458da0cf26a56aae15f10e6b8f94e4b091f2e61e6ad898b0630a7e8312fa2f4ba953)
(br 176
(k 8 50 0x1967a9cf30e55d6d32e45cc99d72d62d6af9cb0aa5c4c585491a6848f98d3126ac5b98527232c8c84889e31c888f30c70f52a55b0f31861c82353d162a9857c5d1523b8334f50b463c798962824e47311f1ec4ec2914116cd71712ea2885f9161d43ccf91120592445e9aa0cb1ae3dcbd167614799661aa2363dc916a43cd3509c9ea4ec3d59705a464639112e254c459351f2355790ad917244c295335217c8f9351f23cd7f1412ae57c6aade2367e973)
(br 185
(k 3 6 0x4d47a93110e3dc798cd)
(br 89
(k 7 38 0x16d2b45485118603ce787b0767341491f2321cc8b9fb3561eeb78bf05ab18789414ec2958313b6fc3c58105d6b433d890f53cc638791f235411934d4161c3c4cd0d51d43f4354cd1f24c4369713726f445afe6141e261957116594639ab1062fc244bd0ea354bc91b05a47cc4abe1ee57c6a98f10647cb897f27661cd09891fa31cd59ad34e614e398b0f266c5696f1f29a911)
(br 94
(k 7 51 0x3d8b1356356bc854ad60fcda8698360e4e589c90636e368b18fa6f4d095332e2a61e82f13b61454c5b22e62c244cf23e2eaa08b70ba1842aea093d3dc2c47bb0e1ea168488966a41484f153294184750d727ac086dc6993935c0f83907a1b44e43f30e184528f70ea16d8f16d0d3244244f759454d6f13b4c421cf903daa655c8914131c505190488de458b2a6a3f4bf8d5)
(br 154
(k 6 46 0x31e6a99f37670cbf87f3f65c40f85b26217c30cc75b4be9d90a26946588722e64ceb9833424e43995b55ca988b2de3f4699852f20b43c87535a2dcde82e95a2fc7c8f3)
(br 210
(k 8 43 0x6b4b88b4abe9cb1e46a0d27657d5b34211a448478cd1625f86687a35ade848b5227a186af87aab61f8469175ac3d43913d2fa13d23435d412a5f106589c9ae549711126bd890f30d717e47c9c962c186b87a91e368c28be952ba856c33daf2358713d09108b0c4f119a2882c83d952dc8b48c3a7ac0827a78952bf8668fd16c3c57918f17c11a5497f22e5c60915b1873d5992620fd2825b49c95f3ae22c8d55c1e40a87891a46c8308f05935c4b157272e287898e464328548ea1e219a7a85a17e148aba222827c8d5)
(br 190
(k 7 33 0x30aab9631695b455d9919962433cf30ccadabc8afb021e6168548f22ae368afb0a68c57c78ab614ab287ab5237a3a878afe0b2c79ae1eab78659fa39232c3115f60c65d1f02e9e29887a93122c638ad1a61a65f86ba722827c911)
(k 9 44 0x3c8a923c3d47b8c32943987a97e0cb294638a21e2b7878916224568751aa4447c87c8cf19a3f4910d50f13d4a0b0a68435c334f10f505d295411120ba7bb121ead18f30f31ae3345d4a5152ad8cf941262c183c422d5719a1aead99e35467d8516d1443987b1126acd09a73061d43c8fd1f21ae5fa76152354528ad2ae31abc95b3ce47c7e95305a45c8d9111f234cd098357c3cc61d3d1ee4c4d098935a0b4d58fd1f245cb795f1a6c08528799e29c8788548f335c7c8fd5fc1ea549850f261c798a0ad20842a4bfaa61244491f0964e47c88b2de1ec3e4d51fa34d9905b85947d1222a46a8f70c355cdd86a8e2124699620b48f83d35c2a4cb272302cc8612fe0e41f8f90d519a5d47994a1f22956f0d515230c798be0f519a6b8f123231c9d8a91cc5c4528c29e2258478ea1e63d48b0789ea448798a91ee2d8478da2c88b95b119504798893021d43d5391f21162fc79a760c71f2548cd232d68458c71e6c3835ca51aacc86b8cd54c33c6aade14a3cc5b0f344435d310a92b4bfb1e2ca185504f50f32947c8d50589ae16822c8f61c3c46a91223658db70d70a423c6d15a1ea6686a8789ea3356f0a519a35599056a7a5ac2b4369e6c0847d6319a604cf91b6ec0da5c4c28d52c5790d715a9d879afe1ae7b8b4a224c58b16916961458cf10698ad9e6478c30f332c3d9972a41ae588489e2b2865ade12c5a4678f10ea72c2491b23216c2f0a513c1fd7f0438bb3c56333caf9190d74ec7b9870f10b432c528b611e108479171ec4f56b08612c698750be5fc2a4438ba14a2886b89e2fe3c91f1dc35c6181d1cc294710a914a449a10fd6a4464294bb1b42a5390d3196c782a4d70f30da7a84d2fc1b45283927257c2585f11232c218a91e646c831170a93c4528892de17cbf8cd2763f4ab8f726246421b061623d42d91b086464af8f322c2c42913d1e66a85495a1e64f5111313e48d)))))))))))))))))))))))))))))))))))
(br 77
(br 85
(br 153
(k 7 38 0x3065dc17e3358f1355fd8f2fe12c4787b3522649b8f35744b8c51262c4788ac96d534a99aa306988ad3262045484eb223e44184456f32c08f644cd1842a66690a17e87987033af643c2e8a91ee63854d7b11e6a4ca96f3da2e48897f15a6149a9872e2ba8a690e1ee5b8659fa29c3b939)
(br 121
(k 2 2 0x19aac977)
(br 87
(k 6 42 0x275bf31e7ecc49d313223cc889d8e7ba65b4c48950e67b8b919a70c588c393e31a9a8fd0ce2149886115243c238c538e06c1196f0de192788c70cd3b46591f3965d48b94d1ea76ca0939)
(br 160
(k 3 4 0x1692de4e487977)
(br 73
(k 6 34 0x15d17e6ec4c9bd2b270cf390f11e184ca8730ce2cce58852223e4bf953172324628ed2aa294638a71521729c88f9fa5d4a6931)
(br 88
(k 7 32 0x1fa6d9ee3bc6993131e624c68bf1865e4c2ad26f4ba8a694e1de888f913a19a36d530d50d33344b89d1322544085914e30c508253623dc9d96f2ea5f488b2e1b65c88d8cd2344ecf116932ce7878a7229a564c50d55dc5653521e47c3bc87)
(br 101
(k 6 24 0x1392de4d4ae8669312743d88d0ed3c4e38b78bf24462d3d17728436cc515f3543d5db13125c62c4330627a28498ab23763b8acb462bea689c94a29ac090f)
(br 187
(k 6 47 0x2aa4dc3d8b32c22bac5979386362cc848b522c27c89932e6146353522e76c0d8ad12a0fc3796f18e644ca9ff1723b4d52a62d25487716e61c7a86aab22765386398a214ba8fd23e2942d2a9a6243c9c887)
(br 67
(k 6 29 0x16926e4e45c9712ba39e74d3b13965cbc97516f5544ecc11926544e4b2ab26f4989991fa32e36d5316f2be3de9b9353bc4f47dc47a765691f21e21e538cbb760bf2a66d94a153334f10879b6418b7)
(br 79
(k 8 62 0x1e4d51f2244d085b386644e698d11e66436c7330a15acb9710cd6242f8632fa2ba2e8fd1594c42442e8b207ce799507d2345c9171da11b30e18ce99c303e124cd2baa98bf88d1dc276609de2a6ed88b91b58419930cc12245749907b99a4187b9021d45a457cdb2a409a6d8771841fa668991724647c8bf1861f83388e19a0fc5f92a16d3547698e17f3347f09e9b64c5751971ee31c779e213b56416cf516d3b4549191de2f4c90cd2cc5d4ac98a16512a4dd5f2a61fd4d079152348b4a3e0bd3dc314db15a31d35036d3d2766693121465c7b0c799a3b43f45c9ea46c378630f61cc2d8f10fe3148f89129c27657cf70fe2043a8a913131cba8c50cd1ec5994d23e1dc4c88523245c3086926aaa8608c74e436d0f)
(br 78
(k 7 34 0x3ddb1236af88d9de34c7a8a726245cba88318e61cdd86aa6e664be8668d354c3c51f32a3b474d390c71dc18e6696e3f41f25645baba624db0db20427a6a94a1810f29c95209246cc18cd1da6486d8d565c4dd4d15f43c3e4c5)
(br 83
(k 5 14 0x1ee2de69adeaeaa62f65f91b2763c45299a17e3c4c10db20c5a51f0f643c5b8ef)
(br 166
(k 6 30 0x18f62c62cf73e620c5b97918e6ecbe983102694e39812b26546d98f3dc778c918e694309f540e2fceb87b362214c69c52ca7ccdd95315a2dc8b8ed4dc8f8c53526149a95d)
(br 135
(k 2 1 0xa98ed)
(br 98
(k 5 21 0xcd4c5531aa5bcc48d32ca5f45688d3461245c8f135a5d49a8788f910a2645f87326eae8590d261c59559)
(k 9 45 0xd50ce11e6d8f50be1d48b9953765fccb87e8618b49de6092e2aa7686093d1fa56825d3b1da554ddbde1eeed8af83611e5c8618f554c1bc9d9321da4a8810b217a304769654c43d8c19591f2236574d53622ba9d87bafe6244084d0f6234569171da4c48c82b24411e6087e9de3b4988f55bc2b212ea997a4443d8d51742e47307b8609de1bd3b26276cca860aa645c3d8f5272262768950be1642e87332ec685c8fd1de1fa6d8d51fc1de9c8db1aa5bcb89651024c49a8ed6441727a93b2cc2727a8609b64c57503f9b64281fa2f55d2b231ea998936c3991b16616c889193220fc2185f132234cc96f0b22044a8910f655415cef18417219cae96508e3f41f96f086609312fc1aa609061a636c9b98915a6c4ba98f03e444989bb0db3b44dc57d8b54c1749d8c31faae87689111b54cbf0bfa763b4ae89e931276c7b321ee2fc54cdb37630cc398f06c2be4ed8b5843b4bf87f1cc3b47a90a11962c564bf0fa124ae91a2a62cc3555d2de1d8376699ee3b47b16907f62c6d97f17b60c399ad15a73c9d87b2ea5859702b9b6594610192ba11e6d95318c2fc950bf20c2fc2da6a9ee1fc2f9650c25655515d30e3c27b90226e54d953341da3e5530b62ccc38771063f4ca8c33022543d8971aa8f81fd532de4f44c49e9422ccc3876a3e1869a8989321749c98e0608db4ecf71fa2ea3f42d99a31c4c96e18e1f26a89da723d4a50bf0c72623f8df92e63c13154d6965c54d6f2c260c31c950ea1fa9a8b723e294c909d861d3b182b491b10265d5f0b6a7aa98850c245cb88c92fa5d4ca8a52f260c9c9e217f62c4f56d07e19a9d82507b9eae98410cd6344ec5d13d5bc5558311b18462c952f220c34c6918225c8f8d6a620f2d18699221da4c97d0f61f42d8c70ed2cc54d111533245e4c31313f44eca9a6a464c08f11de1dca9))))))))))))))))
(br 96
(br 87
(k 9 50 0xc62aa4984713e45cd50931f2228b48cd17b18cb08388da08c228652f43bcc9078af60f88b8b725c3a25e8c21ae674831592f632478b7e27635c598c93a219c5f8271260945d9594cc931ae1eec78b30d633e5f85984a0d6649b504611cb19db22e19c78981266565770b711a184498e626e4cd6f13b1225644f8bd5e408aaa89d9f2ca8669421e25dc4ed5522e2845b8613964449b8de2aabe85e9953b41655a4b699a69413e77af61b5710ef22c22cc09620bf354aa8ed56c0615753b2f671c3bd372b63c4ca82516245c4596f4d43bc890f72e42aa669521771e4b197b26e10c5099f11e1cc588ed1e224c309172225c4448a92b622cb78b90d5324be8b72644d4ae8951ee22c58d371dc2b2605375d408c5dced0fa23cb288b302254b786f16e45cb19751622a4788f74c43bc5e864ab27e87795d2142fcc50ed1ae51858cd72366387796332c878769552ba1b42c4f72b29c81dc9aab68f87794e063334ad)
(br 83
(k 8 54 0xcb9332ea1da5491109221443aa655cf289d26e3dc8c8513621de698769555dc3bd3b13d2eec18a98d35946ecac9750063c49e9b11a65884cd596043b5170511e24cc9d8a98c32f55d0d317a4ec6111634d312765dc189d131a15c3389d1126047e93d39a184889871761cc318a90da2c44588522e0ec8c9a52ae4dc9501acb793d334ef5843bca3131276584c19952ca2749991714a28d8f13d0d33c45f883236584318bb58c3bc910d32b44b8772f247c349350ed27a65877afa1de4ed39159264498c518e1c47c8b9)
(br 92
(k 8 41 0x2ae8cada194ca81914a21c3097d35a5844c97f0e08f71324788d376b196f36a1aaac8cb26a2c24ec6d8c32de1325daba13e4183b4699b64d5310c706c354aea661f265d530c328c2ea54d3547c58c7ba7210e3dc970219b6568b19310e634c1e97f19a44447d5d0a53dc4693a1f23b48f8154db58c988cb2a43348f8d51460fc658992a61cc5edad11a4e46389d08f9aa2341b899574890d52625d49aaee1b628cb70cd27a4d43b93b26e7e84f4f724c4e50f0d52443e4850f718e6a49e9392324a8b3)
(br 66
(k 8 59 0x34c658a534e0ecf19e739643c2582527a5fc43c9d2363dcb196511e262d68ceb8e794c3865b1619234c553462a6bc8768da1c4cf9a52322542887d16660c4dc87abe36c9a8af8db1669d89d8b30d354c32d770ef5fcb19870cb4648b95757455c658b303243cbc9760d636c69ab62ae4ec4aac227634823c4e9cb0e6778989a6166878a111258cdd81b11645cad8bb2aeaa86696947c4ec990db0db5d4c50baa664ec4a9cb09e76cbb87934661cd293d2be23c5d96118a0f44f91703611c529631161c4bc91f1424d4348b31324dc7891b2dc4ec770d325c2dc910a531c5493909f3e449959)
(br 82
(br 143
(k 6 27 0x1da9a9f22ae7b86a9761ee4b87bb2a7345549534e1ee5e83995365c2697113528417aadb1e262568cb18d23422e7c98a2dc56d6315f2a6c589cab226ab78a9af6324668fd)
(br 73
(k 6 38 0xaa9aa0ec0a66a91a5e4c39d718e1dcd381b13a1ae9e87d1332ae3784f9062ec1f8ab92a0de58c4f0789aa4c8d1a6e2da308a92ea1aea986aab221c355110c72f44f5170c34c44f4ed13d46c27c731fa2b46490f)
(br 76
(k 6 27 0x13d35d391e22f6ac89ea6a1aa9985fb2a17e548950d51bc4ecab8956348895306f4c4518af90627ab786d9163bc2d86b9963244c50f0872b67e89c8831765bc2d8c91aeaa87896e1cc4c4c5)
(br 79
(k 7 27 0xcb9330bf4ecba88322e4dc3dd590ef22c3b87b8e26043bcb113756c628768e61ae4a89dabe0da3253506fc4dd8f2762b8beb060aebf9fa3dcdb27a1ee2f478a721da35c4ecfd1e2c387796e0da2545b4f12a636cc39592b6074cb8832f245c334451163b4d50cb0da4f46d9371554ccf90cd1961da618c912a43cb295927a0d67b9760ae184319870a64cc628bd0574c4c7)
(k 9 43 0xdca6256c56d530aa6548c8989064442d91b072134c38f111a35c4dcf717557c27a7e9711e2b28372ab9b6bc820cb19b643c772ee3241e4879830c2674419111925e4de85b23246c3788d1ae314e29655543f487ab226e778aa8779521ee6ba661863926ba720d756cc71311ae2ee9993932c0740c26d8da568618bf13143c7798f0b61bc6587915a45c9e87b9e222ead8c51060f73c55f4d4196a99372c657c8c86922e56c789570ee31cbc9651623dd6f0cd01b86d1ac999770f2154cb99f0db1dc6396f2f2ab878906332d48c923246c334ef3162c426876ab654cac93d18a654d506518e16c9e86dafa2c469d8313d28c4edc50d768c315b12f2464c086aa66266b89371067348d8cb15a5bcf91530ef33458cd71573dc2c4790cb28c46ca98a32be9e82fcd74e41aeaf8ee1b60e5590d74d457c5b19243c3356f15a3c48706715358c2fd7f2de4cc8d86f2ee2349e87d30e62cbe8f10b64e47c87718e3983c8ed1de21c8c9552f21b4d187711a57c32d6f15a11e998d526a3e41bd390b620c7887322c09e7c86b8fa3144e46b0bf55c788c72b21fa6d96f21e17e648aaa222b4950870f930c3e84dc975d47e93107d2543bc37af219ab78832fe22c638c92f42766b830c8f58c35c878ee0fa30d3107d5fc69d790f91e4628618d61da3393310e54c788c099a18e0c27baee1b665c9a8512be4587691a1ee888aa9de26236c458ef20c3bc6d8835642fc334cb2c6b786d8e627a564aa9aa324a10d71de36c7c8c390625c0e90f0db5543c4710f927456c870ef4c44e4419ee1aa43d5f0cd5bc4c4bd18e5b83143dc6d11b10e7c97e4cc35ca90aa2f4568b70ee1f42dcc31e222c518fd19243cbb)))))
(br 86
(k 8 42 0xb11fa3bd3b2b6274548e498b32e56d632ea54c0f8ed0ef43c10e34c8f0fa0f4d389d04a5d46190f4c44ec349532b634c76b0e0db56c7891604d36c36a7203c8c355cdb35a7b45d53d2b63c57d0a921e3bd9507ea761fa5f5311da9a91716d09f1fa6dafe13e34c769953924e44397f2bec187698d2fa4d4bc9951a61dc9d8c91842c4508c90f71f4768f11cc2b66d9460ed4dc64866abe4187e8c60d64a85886997f4c48792e13e6583dd350421ee988a994220c3996347c1243198e0a309a1624f9b61244e88318e61c3187312e7c8698ed5bc1e25898a1a6598bb0ed4cc3b57715d23449891)
(br 79
(br 93
(k 6 38 0x9a8ed27657d3533e76c889652c2b69710c646c5b478a661da9e8769f20c33dc770d5654988368c2262458cb0ed5e40829d845264334a10f1254264870bf314115870d25f49c8a912643cba8fd23e2dc58919)
(br 73
(k 7 48 0xab93b3dc4ed5f15747c3ddcb0862fec789a98e13cc083f08e75c0b8b323256c564950469595744aa7a6a83797e3146359506718c4ec9aaf20f2465110f92c4354731062b68d9712fa1dc9b89b93b1ae228fd21e45c988510d22a43093919254c76975)
(br 135
(k 4 14 0x4c4ad9772c261cd19972ae1dcbc88b16231438939)
(br 89
(k 7 34 0x9b933334ef22e594379cb1e21eeab87b96261c355350f10fc4c83892219a6b4ed0f111c8dada0948d86d0964d4c68bdb167fcde86a96266c308731426ec4799517e2648b9111da11c43a7a13d4dd7513d2ba7e8768ee1aa7c97d23e1a462939)
(br 48
(k 6 30 0x7688f0c936c54917302444324492ca4f43493517a46c2895b12a16c12a469ae2642dcf10db11abe8778db22c4cc6b9960d73351f0d73e405a6ba721ae3886b98e106bc877)
(br 143
(k 5 12 0xda76ab235cd5316654658b11525d4628d699a2627e8b7)
(br 101
(k 4 7 0x35d554cc9c8992b21ae9e8c7)
(br 156
(k 4 8 0x8d81d3dc5891712a4dcc6891)
(br 199
(k 7 31 0xbd89e9d8710d51da6d8d72a62a6d69750674cc555611715e43bc8b0d21525c4b108d3143b4bdb0e2f64dd5f06a9ee4cc6296108e3f434aee1ee35caf97746c5844655d1aec58cc95d2444dd5b0d70d5232b69f21aa3f4628f92b64a83dcd71de21d350f92365e821d5f2e27fcbf83f30e5849a95311665c348a92ea2f4889951da9e83dd3b2ee65c9a9752ae2d8988d71f256d650f727a46d7d06f3c44c4c7)
(br 99
(k 3 6 0x2846d8d718a4c47e933)
(br 190
(k 4 5 0x8f3dc4384a9fa222998ed)
(br 124
(k 6 37 0x56cae9aa61c5b847372744b09cb0a264c418a137a554b282532e5ece09951164dc9a9331b6254da9713022a4ba89910e46c588c5)
(br 188
(k 5 21 0x9a953354ac98130e2dc188a92625d46d8832c26c4239170a13f43bcbd1313b4ad971)
(k 9 50 0x1574dc4ed7f18b12c318bb8de73c1b67baca74c4c4788db54c3f450b2e2f647877b061fa2347113b35c1aa9dabe0f71e21946b1fa19c1488f19211a508a226e35d8705b15d3dcb70ef21c11a77ae2192de83bcfd0de5893b5fcbb8fd34a61cc199b05205caf9c116200c6486303a2549897137a21c1f86189e72cab84b0e235cbd0d51de35c98a6a19a1ae2baa9afe1eebb89dabe2d2ab8890aa21c6daaa0d72761315ed770e6144f708d3c45645eb5272c2dcb107e21cf188f13b61c5dd8b13b35aaf89d9b654c3c5651fab683558d2ba7dc1284b0a272cd487311e1121c4bf0de00c6653704554cc382b1372dc4649a84b2a6af8ac8aa1861f84f0c617a4a8fd16248854ccd2aa16e5eaea2fe4dc0e9b931a6c4e99b5162594258aeb160969a83f15d2dc3bd310e62ba6d9fd1fa21c55d770ef1423c4b4b2e1f35a5a516d2bac3878b5a17ab89756042be4dc4ec715741c46317f66c35d870da694362ae97a1deb885f84a26efe86190e316a99751b63f4634b117b65d3d1572aa57c4783f2e264c438fd2a68d80ad9704a074ed84b1121942185b09e57c1f91b3262f4439061aa3f4470d245c4cc4cd571c71b613d5327a6b4de8632ea244348bd23661ced04a9b63c4c508d11e35c55c6b9971eeb88468a11ccde87799f21c4c46335a46cc386a96e1128887b85b20c114910fd6043487ea6a4f48bb2a2ba3b44657f2be46c5b8c51b62c45b4bf56c2b25f8ae8ac8bf5fcf71fa3b43b4c510646cad93d5843dc9e98330e18c418b70de54cb086aa666340e99522e444b88b10d221c989371121de5f8db08e55435d5b1fa314769320ed55cd29653b65d4e59d70d261c588ababe1daad93d2362f48b0c51862626d8bd35a68c8b95f30e1de9d93d26a2648d8d71e25481348d12256c6b8832362841586910e5dcba8470a160c8b8b732a5849886d9da31477))))))))))))))
(br 74
(k 9 36 0x3541f2af85e86b3dcfe83f0d358434c470f91e4cd89ab2a2641e8de32a5f9310f13f4272cb97f32a8f835cf954c8785fab21e22fc8b0d717e9986aade618b32de0f4234571622743358127a1b430d9739646c2cd7f13d61c355951e20de3c8990aa1845f9390c6778654d71b646c7e8f92663bcb79190f211a2f43920c3c44d45e997056664998c331613abe9952a65a4d70bd1aa778fd2b243d770571311ae5884493a5bc359390b60f47347c2d88339a5a4329372de4c4bb97d07e22cba861342664aa9950722646d89d2324e4ac8ef21e3b83dcb11e2264a90d71de5186b8b12764c48783931411c6d8f90f935c3dc1eaaa3bc3546b96612e8f8550d74c44c88798a1deba8b12dc35c5e89d1624e4ad86d0b72ec1ae379a626a8f9530795642f5191461dc8b9310aa574598fd21e314912a6784ba887352684e584b2c21661c8bd1a67786b0e264c228439861dc354b109d1cc4c8a921e35cad8471b62ec8f9572c628c499921de35c988c52361cc4898e19713c5f96f33e2c4778d719756511)
(br 72
(k 9 53 0xb1b06af8c313755472c2b3362ee998f289b98658c99ab2266418aeb5204515ccdb2e13a15c3693735275430c8908a348228f90da3987913b1aec389e8af9ae6985fc9d4e4224cc95d77434c3e4d711c1b42dc4e95d13c9c8a20ae2256504d04515c970291ee5884ed7f15d57cc388f26e5941c8792f69a85e8bf93d2ee77ac22224f4e59b10e626e7b963332134419a7236b78278778d330c1d0f70b12aa2b84d33e65cd48790725bcc59612ca25d8f0669ee25c1bcd718c4d4aa87caba5a4cc879154444388f90f22fc5e8890fc664575695e43546996312c0c67cb2a1f227a669372be5dc259793966c4b1aa617e16e618588f92b2584cf9ae4985f97f162ad88d8479ae63833430d3316e63cef4c41a6779661aa4c89ca2e19a18ced0af9ee1ee9a99f1326543293916234c0e9bb17e20d57030ced334a305f9de35ccb09313a2dc588c71961344186727254c998b32ee6a44b9652de2648b95b2623b4518ee2be11a5f893106584bf8478fa654888173761ee4c84b26e5bc8b83f1da3344486326232c519332322ccbb0699fd04a5e97f0ca1440487915d57c3547708f2ec34d1b08d5845f86d1592c44f49a9372c2a9877a721f21f877b0e3fa2388c8bd55c2f458a620aa5985e9da2ba1665e9323fa498518ed162ad87783a1662c49706f18c6b06996225cfd0519863b4b18bd1762c4574b716634c8b0c31da34c3b55f2ee58d0f09a99b18e33254d8b35cad8ed21e5ecae8a316e3347e8cb1168f8c5)
(br 101
(k 7 34 0x55cb785fb2e794878bb33e4f4b191f12e45caf9a534659426661a6a27ac089eac22be4cd590c323ead85f91f0c3284511312c41b698af21debb8b08a99312b2508c626256d7d13d60c36d390ed2642ec7718a31c18cd711f1b63b4f9)
(br 76
(k 8 44 0x1e23e48f1fa1f235cbf0f946c35c5eb3209a1943911b2c63187b8db15935d831572bec683c882074bc8450d75fc15c8b0db21c285bb07d2be9c87eb2a32a2356108d1861fa319121e2a993113b1aa768ae86daaeaa8478b61da6486aade139564988873bc575110d705b57c830b117f4ec769311ae0e4aa8c927211e598ee03f23c779311cc2f46107c9b656c6b8d51bc4c45fcfd1ae5486b93143c3e46a8ed2aa8f8b895d31418a6b8b097a3e4bd8ef0ee2a4889532de16c638ed26ebb8778bf2c216c4598f18a3b4a99372de21c87a660bf3f4b70fd1da1bca3)
(br 84
(k 8 42 0x78b7eab9866b4e8abe0d6bf86187e78c2199f37627a7791b22e3f45fc6b83591ead82c4108de3c4631692b655d530790fd3bc7c95b65c1de619fd1f20da348790e40d63bcc311ecc846c6f22c1fabf8e61165f86193b09d72454d611534f454d5b0ed1de0e89d8c33e43bca321c3bc3790616221cb3077afe45c9897908e744328a308f336b191b07e2843495330e2a86b8ef11e2fd950cd1de9987695306d1de5e97f18430c3e9920795fc5f95f1da45c648f94d44f4aa93113d58d0f1712a62c43bcd35bc21c7b8a99de2c2af97b34656c8b8379e22667caee0f91e22625e9ae4985e89331c0ca6b8af9862d2588730c62cca99770f231cbd8a321e46c77a7210f08f2f4d72ec34c878ee0d75fc1f9831311845f8b30e6154c087712e3242d96f2d23b47e97b19a31d1f07c9ae31c6d91117e25cc5)
(br 69
(k 8 32 0x62a2e7e8f91da5bc2c46d13a11e334628b62a630818c32b2ec986d9461245bc6d8de11e284af95d32ac084ecef5644ec830fd1462fc768871de35866866a7aba83553b5e42dc77b0e18616c9704927661c4b8fd1dc65c698db4c45bc77a6a1e22b66dafa0aeac26d8bf8525e84786a97e2dc4f44917a5d8b191b17662cac9661a71dab79532b63c4588c52d25d4c38bd4cc2b63b4b19fa3143e95f22e5bc5d8b32b246c8895d106594218d511aab836d352fe25cad84916675c78a3e18617a69a721533b43e97f2c64c50f)
(br 80
(br 156
(k 6 29 0x1b67c9772743e4bb2f21f2ca93716620c3b8c723612ca99332b666cbd88d0e624c8b8619e231436cbf0db6b44490f19b3bc3e479)
(k 9 56 0x6d3bc8722e60c6a89b88e10e299e333e77ccd9a71b67945749d0c325c3bc21d5318cbc8711532763484bb4235c36d1917f1f46843eabe2d2575a315d2e2168dd8f704babe9d84b1ae2d8778db2bec38b893b13b6643ea7a2623bd3505f99a3bc510318bd4c56f077ade58cc38632ae2f6648972fe1de9a87b97e12cbc872d7b54c8bab22f61ae668bf2be5655b0ef08d2fc4b83390e45cbc9872cc35cb48b786ba76cb9591923bca3046a764f42f5310b1aa6438d71e22f6598c22764c4df877ab2be87689b9aa1fa6d9532b611e0adc908f14460c6a8d22c6ab859b0e17a308338e228cbe8870acabe6b96f15b1aabc86aa6a3784d4630db58cde9793de16cd185530e3c43695b2fa4f47b8970d51bc6b8e61464f430d311594d4ad8f117b60c76aea0ed3346b84d46f35408a7690e18c518731e43dc274378873869d96f0c212c519b92ea18c324fd2225e46b9191bf26eac8972b65f4c3a66137564ab97f17e28c2fd310d546c9997935a56c768bf8d51b357cdc98d26e5e4c39a33065645fa762d20c6ac9de18439b0232e3547695706f1e4389a70d25e4c39530e61eeb191726a18c6b8379e22ae7e877a362c61ad7f1e35f4adaee0ef17a4d4d52663f46b96e09e2a66d90617e19c3784793b57c4184b2b654c4386b236114768d324c30c469633a2144e48830f26b44b8db0b61aa378712fa4c4439752a65c43695b22e2767686d8873f45986aade1b6308631922dc998a32ee3b80c66da6a3349e9771691146ab2a0fa604af8c186916e4b97d18165ca997718121c4683b48f6548d8a31064ccb79f22764c42a8cd0da57c3b9593141dc7c8bd0bd3b46487d16e224bb066cd74d4d696316e25cad95947c126ac85fac65dcb88c53464dc448fd2223bc9891b31c4c42b266a7a56c5d876a6635d0f))
(br 143
(k 7 24 0x153262cd8ba98664cf71fa56c3b55f0f725cc78cd0d71eec589c9f22a61b67bad21532f4e09691aa3347e9621b6186768f92d21cc6ab2a1f23b5710fd31e654c19872ee3e455d9f2beb197b07ca725a4518cd3141866b8bf0b62ec6a96e1353dcd889731a5942490f19a5ecd396916e63cac95d2e23f43b4f96042ae9a9b121e1347e8b719269cca8a30e619a789661e215c5b98e2625656f)
(br 98
(k 6 19 0x1763f45886d8961e26b8d30cba62a984683a1a65995f0f14d455d750db15326a58a724cc63834c6a9624980eab243cb7911)
(br 156
(k 6 44 0x5a43683d12613c55c3691e5d40c97a2aec69a932a6b4cc8a32f25fc36c5107e2cc2b87318e46c999bb06d56c3e43926e78cbb81d0f92fc2099b2f654c8b8891e243c31ced1811b63dc831cf26e77879)
(br 135
(k 6 23 0x54d5528c9eab258cd298f0ef1b6af86199231c348712fa1da5f8c59a64d4988b795955c36d790f12ec4b8389ae24cbb877)
(br 93
(k 8 41 0xd73dd5f3663b43f4cd1920d25f8d30d72da2086a8ab9ee2285f8c306c1d93c55d2745a4b88fd0321a4bd8ed0f26d44e9371945b44ed5d2b6bc87b95f5843c43f0f75541ae9d9553e434c5f8c36fc8b8114499aa5e461ab217ecc87e89dad22dabd86bab21663c83e0773dc57c4ecf723cd98fd2f23259307691e3349b861ab2b78668550cd2f45b4690bd564dc83dc8d444de9791661c81b455da92ba674d515f1f4b88c92b21141f9612f221c7e8bd1f2b285ed3b1cd15735d5f1da3f40f96f61c0b11dcac9aebe811c7c8b32fd770acade58cbc95d17e17a55d5f1174dc30d9907d5941dd7f0599eeb097707e3e41cb021ae2f476aea0ee3e423cd72dc35c5fa660498b13dcbf0cd3b4630cd1aa0631949d1fa5fc1c99d2ee5943eb2a11e2fc890d70d713c830f11da2dcac8891844cc7cb760bd3b4a308b8c33b531)
(br 187
(k 7 42 0xbf3bdfd37220cd09b315766435c733525644d58122e63c888789920fc239370873063585bb5a19a3787bac246c7fd7f18358cc38d88cd5bc6359715917aa9877aea19a21ced03257b15567ccd26e3b46105b97e9985fafa04d35c5b8f124c4d5951531ee5bc9b8f11613b41489326a1c434ae217a35c4dcef28c65c768e9aa67e843ab60f7354f90d731c35c77)
(br 59
(k 6 25 0xfd34c5993a0de6fd7f1315bc2195b2a62be4381d07a18c888ef07e3065b85b98e16eaa8258721846489a8b32b64b8779465c476933)
(br 81
(k 5 20 0xef15d6f3621e4c398f0c63e4ca93b2365fc15c9716e3dc334d71062fc1da66966166648c7)
(br 91
(k 7 21 0x5753b15f5ec9b8dd90645c4787eab61662f5630bd5d44ccaeaa62c415d234cd2664dc7891b0d2b887b90e19a2dabfb2a35c16c998610c65c4418f73e43dc35cc3a662c5351551531aa32ac595f26e2c47b9de4d47cade1e2be8618d724c354c7)
(br 99
(k 2 2 0xc65f8b3)
(br 202
(k 5 12 0x34cef1aa35c3b4f92b618c3f4db1061f2a987bb5a61c224f1)
(br 48
(k 6 31 0xed32e67c4b8db0652741d97f08d4f48d84d352324af9192b61669d8668a21dac08468e61ee2fd330c65e4be8710870b618caa8d335c35c999f21ae2a85e8d324c19a5f9061da78879)
(br 89
(k 7 29 0x34caeaaa668f71ae2ae7887bb92154288618f21da4386a92e26e8b97916257c55d8107baaedd8afb4e1a6c386b85658c7c91b16d27658c2deae8f160cd98b79695941deae92e276588fd22e9e86bafa26e4ecce8691aa08a379872ca21c1f97d376ac87647c855574239bb2aa1143dd310cd3b4115113ba162bc85e8d31f2be8b7a2e2ae8d899ab23f49d1351335549eaea0bf35c93)
(br 120
(k 4 6 0x6f2f2276778e48c65d441897)
(br 57
(k 5 18 0x6d8d71f27e9331da5e48883d2ea324b78cd0f718cbf0f21fa3e8699de1fa1f849b3216c3f571)
(k 9 37 0x26e5e9b6ffb765d48daa60748b8ed2fe1da5f8c91311929a8ab97f0bf3b53b0ac95719c269172ea325a11570b14f45a49baf632423d6322e6b4a98acaea46d5f0bd1b645c64b0e08d0ef21c890bf1de4e85fb02232ba8328d22dec391708d5fc725e50ef7f43547d0aeae83bc6f1693dc768ab98b1da9a92e1aa31e778e4aba0deab93522e3b4648bf0ae46c0eb320cfaba6649d35a162c09756343bc7b8564cb96f16f54cf1ad21f4bd1dab884b8cf91b1da25c888dc8d24e876b0e11c3e835ad212eb2869ae219ac683389757c3bc3b0cd15c9d87e08934c1497f0872742347d06f3544b9573063248b98731e11c7697516c1bc2c47b97e46cc985b30e2f6af8152a662c3e8ef18c392af89e9de4ec30ced5f419aa993b2ae21cc198d26a1c430c970c3604239872fa68cd49712ea1a4c7a6615f36c830abb1e2fc2c49e8bd2ae34cc1abe20cbf9ae06b26226e4d4d33765fcc398f396778db0db69431917106324be8471ae55c768720cd1ee35cbf1865c43e8a21d52c6c58fd0c33bcb78832aeb087797f1a61a434d8f2a64d4af8ed0d719a5f85fb7619a3bd8d064969334334bf65c3bc768ae0d23763bc9891a1c85fafa1ae2885f96958433234ccd6b412e618d75d41b63549d1ae41844935094335655543364b96530e54c9a97f1ae2348d91123234cae9330b620caf8d556c06d2fd3b0b6604f18c31e3554dd86aaca1440e9310b12241c88726e65c998ed0715f4b886b9065fc8d91707e56ca98c91fa5d49313d1aa20c5881f53d27458d973726f4699532aa5d45d57d26a4cc8d8392de7c80cd5a4c33bcad97d0d26048889327a5846b86d9aa4d47c8f219a1b636899a6a35c604f91262245513b2ae674b699731e754ba95531a15430d9910e3e45555b16d54c1f9310bf3f43545f87a0e46485d47d3b42c51b03e49d2fc118ed20cb7874cd33bc35c790bd5c579))))))))))))))))))))))))))))))
(br 82
(br 106
(k 7 48 0x2b26ed3b26e06d5b55531206cb7879ab6166c58b68de26ea684493a0b2418565c157c62d531622b45b8c923213e9a8953321c4334c70cd0e4318651061a48b9b331e0f44dc6f0c356ccb8ed0e60fcc189755cc49bd16e2b4b188b3166542f8f32a6284479e2162bc8d8a3e11e47c4fa821e27786686696e60caa8ad26e5bc5098f16631c33a6623658d8514d26412ac198a3e4658b9)
(br 119
(k 6 38 0x1955ed595d4c38a99961312a45d1335fc418b890a2b2c19811833025e89f1331cc2a5890ed284339653d2664bb9c11ee4f44f51b1163cc5695f3344cd3b30a4d47a87722225cbc941)
(br 183
(k 6 33 0x1e2b695516d4c45983f10f5ec58c9893a10a4f4bb1635fc8d89eb1268c4a9831375345dd5f133604cd19f1968f830c8f62cbe8e4a821dc388990d23e47a97930a61c568b9)
(br 92
(k 6 38 0x18e6d89ca3e7249e82b0a65fc4c88f1373148b9e71393f49886dae22622d85d2ca1067b88514129c4991116e4ec5089c9e63e4599351922348d8bb266464ac8b1)
(br 86
(k 6 39 0x2a65044b9fa56cd19852f23d4519872ca1ea589350e61c47c89510e17a7b84fa7619abf83b13957c2845b0f74644987f16646c4c8bb2665dc3788d1923cca68f1)
(br 66
(k 6 44 0x9883b39e78c269d3362ab93327a2ccaf9751e6174b298b03a3d43688f1e2534c28970ee264bc87d23e504458712721a47c8a695219a4c4bd17946c4993516e5547b919)
(br 136
(k 6 37 0x54d9d21e62c5981f32a1cc4a98331213e9d88f157154af8c50f3234c683297a1da268830f32846485d11629c3ccf7162669192f21dcaa89730a5945b959)
(br 70
(k 7 37 0x1dad88f321e284aa8bf0b22844e9da3f23685d2ca1345b9870fa17c228516343c54d11b4f42553512e1dc58c669625f48f879a72176498799ee17e23c7b95f21ec28f506191253941116272266989961e23485f4d713e7c8598e63f438959)
(br 69
(k 6 29 0x13d31a14caf87a89d3b4449551ee1da418f90a11fc8c8a707f0e63c866a3631aa685e92a23e2a4368b1504186478ee196438629461964c8478de18a30c5b16e1b68784f9e22ec59933)
(br 93
(k 5 18 0x4e45e85f98a43cc68ed09d9e25b85f13e18617e6595f3342c4710cd5644487b93213ebd8c926e3cc1f4fd)
(br 83
(k 7 60 0xcd4eca981d03282c2a9d50d65641c9fd38269ce385923e4e4658611ea1924b84fb161f42e93d306276b2864b2a1929a89c8a224c348768ee6144e5790fd5f4274368de1fa40863b0e17ac08870fd5043348311f16c2aa9d9375dc58d4d1311c46e51b1373dc18a669532c436cf90ed624798991313c462d0f2661cc5b919)
(br 153
(k 6 22 0xc55d4c91e6534ac9810c2284534cd0f72f43ccabaaa1928789908f1e67683cb1e0793b4c705b08a3cd7b0c71ec4e4aa9311ee7c8878ed32c5b46588f2623c4399830da1acbf87f17c9b8fd)
(br 89
(k 5 24 0x3345f98917a62c8d9750ea4f43c4f52821e249846cf1282648c52323dc534f30d23e47e89f26e5645b939)
(br 57
(k 6 30 0x4f4988f31464ec9d98a1c4338652822242a85921e1524ecc90c93341e864abe13b3b5551321fa3e87698e6d8b18de18a31d772320cd3f43a8c72843f44f8ee13b2a4f90ed534334f712646c2d8f1)
(br 166
(k 5 22 0x13d3b44f4db1e63246288126e24c7a8772f22dcc28973525f48f8cb2b24649a941)
(br 73
(k 5 9 0x588fe6290f0652541e65490e17a9e86397e27cca959)
(br 91
(k 4 8 0x18e58c3c90f10f3c48d8639f221ec68cd)
(br 88
(k 7 31 0xc91dc2e8f913b62cbe9830de1b41485530e3624d4c52f64dc3144648f0fe7e878b1206d3c4628a21fa4e42d10e0c535c9f04b9ae4a87b8fd4c43c5810790da508618a9316634bd8a108a54c9b99a3cc28c9c86b8c933450ab21b64c5850f54f42fccb0a09fa5650f)
(br 196
(k 6 26 0x18d3c266aaa57c3f5650d7262b69710cd7242a4832f20ed4e4cb0a2272799831394f435c60ccd4ec3c5190ed2644f4c8b4619ac0862afa61443d350e25047b8f5)
(br 68
(k 7 39 0x9e81926e0a4c091f3b4658f92722a6ad8f50619b65084c5551c4554750db27a4e4830f946c4c461b2a18632c5b08f99a1b8ab91b37247ccf9a333656c9caee1b6c189907699a5187d06d8c33353b0fd1a427466ab22f69a85ea8218627c510cd5942765e9410fa2e898b0e19a5ec6f0cb3cc2f5190f3324788f7)
(k 9 49 0xc51ae17e5e91b34e05c158f54e47e85f3a2064329971fc54d5f0d7174e685f98f2b257cbe98358c2fcaf8c73a2665a307f0a335c6b15f4dc46c13a3b4db2a48f0a30ed25c32d5f1643a6b18810ed1e58b11f0ae69caf99f15363c9a97b0d6c9876b0a26ab885b23208135d3d06186397a174db1c430c25c1c4f92f43f8ce1fa25c768ee1864c46b8cb2be1e47cb0206b35d8705e8fe1746f08d9fa508c58d709e3e4509554ec1ae518fd5941429e9312761ec2f4a30561ae27898b321e447d870d70b418c5b302272ac8afa6e15cca8772ca1748c93520c19c6b8ed26232c991311da314519595dc2aa549190f232c5090e1da2ea3b4f910213c3793707a1dce186ba762aed18290cb69c23d8733a2daaa86d9322841c9952ca4643c85750428c4e86598e0c33b4a91ae5648c8aa03f97a18a769fa878438bf1753d4c90a90fd324aa99b3165dc4385510261c9b9830d713c6293b2b21bc3b93e0db0d29885d13e2886383d1ae55412ced0a64d4408bd0b24f42e98b0c67149b86732a46c379830a25044198130a61c358872ca0b44f9191924a8be818cbf1964dc418950ce1342e8993860fcbd91f26a675552b217c4f85114213cb88c93cc146b69711863ccf10769fa146788baa6a5943b53715760cbb8988ba2543c45b0fd32c3d48793e1449c95518b3e41493d2361bcbe8a10d21b4479811e6c6835ca932662cc397713e23cf187c9421b69d84b26e5c4b28991467b8b69371634f4ad89e8989da5084d13d2544c5551313c48d8a99556345ed5f01f97e37856d5527430c5fa7618e67c5b13d32c27d8306720c3b48715b564649191ae1867b86d937186b2846d3d0bf4ec9b9460d754c9b98d31660cd398121e32d770db19232c878c71e22e8bb8318f6798b195547ccd)))))))))))))))))))))
(br 92
(br 153
(k 6 33 0x15e6d4e9a0b34a6c4cb84710e2ec1c88312a66aea3cc469832c262c7b9591370af3dd5d10a29c4c8ad2fa5e45b89321e2cc58939)
(br 106
(k 7 49 0x1cc7aa7655c9b8a12be1cc5e81b3ca5bcd881f07e6843f99a46c329952c24646484487f13ec597716e0aec28950f32cc1fcaf0598aa588669061a42bc75126314658ac9ce0f65683f8ee0da2fd790f32765fc448b731e9a83f92e3b48f94113230c7c953)
(br 73
(k 6 33 0x729b898aae4f4a984c9865045687336a6c47a843ac64645f9111f22f430cab9531ea4881c8c30bf3257f0e729c2ecc58c9204af87a95217a7b89e87f46c564631812dc9d8ed0a62cc4f8c7)
(br 89
(k 4 9 0xe75d473aae4ec4f8cd1ee31c548c3)
(br 87
(k 6 31 0x81315695c49c9625745f9ce264c79811f25bc7a83d45926e9e87aac60c539c9508928c4c4610f33348d8ad13d2de7687723e27a658659162d2a089d93e18a5b873a1e2a4638f7)
(br 99
(k 6 31 0x2724dc58cc30fd4c430d8114676861ade262d186db0a1b63b89892a19a2d8baaee1fa9a89118a4f44f4f70f928458c850f934c4e5650f75744f45eab21da64862a321f25b851a3625c5d899)
(br 91
(k 4 6 0x519b63348788d05f3244f497)
(br 123
(k 7 40 0x6193e1e4ee9750be4f44396d1a61f21fc458632be4e8ab9521f2448799061f2774b6a622ae3343915f74c1dc3cafe1f22c58518f28c4c45487f29c4e48515919aca84787a1ea1b847939262b28bcac214ec48509862541751f0c7ac6a09b61625d8b18f52342f4618b61f25f91b2ee2444b899)
(br 80
(k 9 56 0xfd5ec799853f23b434d69055334ee85ea7a1a63f46107f194565191394d40eab493962c0db5fc7f64c4e4a9b1226a4dd710fd57421aae56cb19cf0e670c0d9bb34e62ce69190a23b4b8873b1e3348899335a1da9e8652fe744c4b0613955d950c4a7210c7e8c5186408a99f218634c36c7991e154989522ae39c6687b3129d89c8cd152116334810e71862c8d0ae20862fc238f2342c29bb0ca1e6bf8cfb5a06c9d88a17a17a54ca91861c8ad8698fe58c3293b1dc1b63142c827116154c9aae318698bd1ea4886288b07f3349f0370371162b8430bd34c34d8537613e28d8b26213e334391221ce3181b2a613e3997f0cac389c8bdac655c3b53b08f64c3b9d12b230cc28912baaf84f9061a6334bb0f31a630c670f30d339c971312b26586d9310db3b50f09f16c4c43b49d2761842fc6330e16c7986593e1d4c90e7a7219a9e88131627c458cb222704e89ad1f25741c91910618c338c91ce1ea3355927607f3b4abac613e57c458ee1da2d8a316243c7990e0e73f4990b499a39c3b97d2ba2767989d0e74e42a8990f332c9a8f91221e64f91a0db4e4669632b23ccaea3e23e3f436c8f15d21c9e9831762fc39c8d1961b68c866ba21fab887e9321ce3387392e1e61c840abe22c888f91522449d90a2763cc184e75dc2341a476a6e54cb493d0ed58c39cf904e9ce8c89915d2d2af8989621da4587eafa1e6c39853122a56f0ed13a11a9ca820914e4ac96f2824c51b)
(br 84
(k 7 44 0x3daf64dce78ad372614b08ad9ad2f254cf51b9174cb8d30a63ccdb3a27f47c8adb46724735350794ec27cba8ba8f255d4107056336c9aae217e20447b2a1b622e7689d3027249d95f26a18d8b07f1a655c1b90a0438f29c94126e4ecd69632e22245f9862ec1f23f99616c45c4388b10a3ccbf88f28c47c3f92a4641da1fc793141da4f99a3024e50f0ee1964b91b0ed5bc23d3d2622447e977)
(br 141
(k 4 5 0x9ea72769412b21864f895)
(br 79
(k 5 22 0x66aae57cad87b302704ed23e6b420cf326a4e4c294117a564ae91911a5e4738f9)
(br 160
(k 5 15 0x1b6cf8c330e4ed3908b93ab19572325c49893d1f25bcbb8c9)
(br 48
(k 7 29 0x6da624e48f95d2a64e836d1f21e6a43999a26a1d43b53920c39c5f92a25c791a620c9b98517e0ce4a8368ea3f83ccdb0b68da479120e7204551391020ea5e95a27a1b698b122ba1b62748f1ec3346c4bd1043345a5375c42ae4eaf20bd6e45a4e72624285e8aba623d4768cb2a6b78bc9350e7274c90c913d3344c4bf30abf89b93111e6249c8812ec39c66a7627a54c54cf557c39d7707eafa254992323e433491)
(k 9 49 0x15c628f51026041e87e93218c889b522e72c45ab21ea4a91f0723b41a6315395b43989c94e10f34d873622724487395335a6c4c497d4c43a883061d592625e45f89719629ceb91734c459221767983b53958c2c27390f0d34e44c9631da6e453b0a46426e699530c556cd89631161e64c91f10218cc0911312ae843d311ea21c4a95a1a618a79b1e1963d4a30f51852b254c7917a574e39890a2254628d336c39c7a8bb5fc255771631ea4d4449921ce9d830cac97534d5f1f211e6997911262cc98412ea0f422a7233e3f93b2c22541a6c1aba1ce6286da3e444798738b60fd23c8b0c790e3d48f8be12a22c9eb0e1cc47c7707398abf87392218a47cb19815bc5bc6315d1fac487a906097564ad96343c23cbb08b21e3ccb19fd3b433e7a83d2ba3cc4488715d604398530ee4f4c288b0591948f9462ba18c56cf50fe47c670fd2c49888b8c53e423434cbd30a624ca8f926aa9862b721a65682facf9833b4699b934e2244887721e3cc9e9961da4c5770fd0c65b46591f39e684cb8b115a444dc9870ea0041e9a52766543988926260cc785512e3b4c915d2b654ccb96112243c5693b2ee6255f0f30e7315192743d44dd6934a68c7989b9a156c5386755355c3cd870c52ec1dab4abe3fa4dd830f327ac086d58b0caca8768c916c4f57f2c21ea4f5890ed28c3b49eada5dc2fd3b0f51e64e87e95a11aae8910ed20c3b51f2326687e8c52d2334448191062fc3291f15313a9c8ac8fd65c564670ea22cda84d4db3d4334dab1e1b6334744f528c47c6308707f39c7b0f32b45a47389bababc853b621e617e6dac62a63d4970c52643cc739221ea3cd710669b66584c8c957c17eb790f0fe265310bf5dc39d3b0db3e485)))))))))))))))
(br 83
(br 73
(k 5 18 0xd317e2a68f91b31e4ec5e88316e27c2e8872226045493d18e3dc54cf5)
(br 153
(k 6 28 0xc396d0de316b79f310e2f4369bb3b663c54d973064ec5d4af32627c3f8a91fa2b465c8530231c518b79226247b88b)
(br 99
(k 6 44 0x77c7893710225c3a8ad0b65e4c297d13a5d4d38a33a64d4cd87138e624878993023f4a09da34c36cc31ee1dcb7887aba19a5d9612b24e45791b1de26e65d7718f0c62ecc39223e42e93d)
(br 102
(k 9 50 0x10397e2f4ed0b61f42a98313a3c42f8ce1ec81c3d9cf3bc3f4630699dec985a4ef4ec2fc3794617a308768fe0f6d38b48d32ba1849b8b2a762a43d87d302464519c71ee2e91113b0791bcdb0d68ef4c49d9711ee444b28db63c54c4694d3525647a91134e604d09650f655d610bd22c1e23d88d3148d17e1da5185d3b636cdd85b326154b093d30271cb29ff37e4ecae9a10c66a4ce99731e22c279832323f4788610fe14462b122d23bcb194d34e46c5495d1a63dcc08bf2444c47a8a30fa3bc36c154f51fcb10d32142b2b486493155c36c61a6e18cc09ad15357436d8322e0ce4a8888a21eca68ab962184438779160ef14cf10bd214214c51c31fc9f07e8de1ec4f8852de3bcad0339da5345188534e3c4c198147c4dc1944de0b2fc518630f66248c8f116276c2f98b236594ac91118a47d158219ee65c56aee2d236c7b888aae2b442859326574778c09375bcbb93d20c1946b57f13b62cae9fb1de65c318f72c274c5e91f61c1da5f8e60c627cbb13d31236c628a91fa564d695d236554bb9191a665876a1e2f655443ced2b21dac98b12c634caf11f17b27646ced83f04e5344f56f30e214574f73bcb7)
(br 91
(k 3 4 0x21e9b9924ec7b84f)
(br 65
(k 5 23 0x554ba95d1bf3f4bf15747c8791b1322b4c38911ee3e47984f1e22bc7796f2ee4e44293d)
(br 187
(k 6 29 0x3369c8e3aba56439cc317f16c1327e92a1862bddb13710a264888732443f58d0c53c432cc595a276388b105727cc3865b1e2fea984f0af47c7a83b8ce65c21d1b16f3bc564611ee2a4c0963)
(br 57
(k 6 40 0x16f2bc989711da1a4c49553e671c1b86d5fc8889130e2245194d10a2647884f0c22a4c08ad2365048f93d1ee3e42d8ef3b643ca989f0ce1e2b18f5)
(br 79
(k 6 30 0x3164c4569530cb3b44582d21e1448c9111e6184248e72ca5744694d0ba13c4a9591de5547c8bd3020bf192738952ec8d8f7)
(br 157
(k 7 37 0x18b6fca087e96239ce59931413e458c6118f70c4287eba63f4e72826c4bc98512a64cb18f3274324af0b113c1ce6d8860fe17e739161fa3259b0fd1ce4c873b121993f56504e97e3258d0e769c3d462c578511927dce761c36cad0c3132324bb1630e73b58116906f1dc910fd1ec58c57aba09d5fc2b8771161a41d84319230e36871234fd82fc7e9cecb8aea7a3162d8871933bc8d8f7)
(k 9 51 0x1fa6d83f9da1a67889892a282be85486e1964c876b12144458f911a3dc36cb108d17436c6d045ad22d27697a4445bca31ce3cc4dcb4ab21ee47c47cfd59447d391310f1274798f91324e47ab3a1ee2547995916228c6d8aba7239c4c51b15413a988a91192f4e39ad1f24e48898917639c8911f26e23ea993979c3b4588a30c936c8d8f32b239d931630c91ac8f8b61574c48f86f1e24b8738649b674c7d16906593a5a4f55845bc1f4f107ead26db2e1da36c738b24f45bc7e8f32b25ec7b9111594f473b161311835e46ed6313962c4e5a70c96842f85e95a272c296919369455d710a22d2b09b65bc55d7d16923428c9915347c4e4f917616c1b91b1ee6248c8f31e2bf83d4d324408fa721540a9d336c1899d34a2ecb2afe1dab78bf0fd2de519110f12345f45d0bfa62b4898ae21da28c5b17f2b2c5898b122ae694b296360c5bc989f226a8c8788a22c64c4991e66288d88fafe674249a730a164738f73965bc6991127a3e4ca98931a154799650b6264488f123258460cacaf21cec5b021ce13955ca306e674d099539665c4882326e4c4ac9712362647b8bd9e6aa85b46f17e3161ee78a6222c5f47f0ba584aa8f923632cd39b12c622423417ce717e3e43393a6043c53d0c56243258d0d3244c19111e6ae82a698898ac66d8a9afe12a9c865b762a6e388f8b2262c09193ce3c44888d26a64caa9651315bc738c1aba4447b8d31e64f42db1e1122a46489890e154b78410cb2643b85e86e654e388fac22cac0878a6a1b69c98d17646c289193124447c95512216cae93d0fd1f42c857146192468e71843d4ae86995a5644e91133a5545e8f71b6428ae8629e21b6bf87893211a7b854b020d33c4b10588593c49b8e7614d487b8f563c3cc4eab20cb5a4bd2aaa68789312de39d870cb0f14c4ac8314812b2a9a1e1631e69897f1352c6ac95e1a62b4ef)))))))))))
(br 99
(br 87
(k 7 27 0x355632b64dcba99531a34c8b8c91fa19a768b290a1eec38779123144c83dc7b3c41eca90d52544f46a8d727c35ca30b71dcae9de3e45489516e46cf19a930a6c4c499334e43c7b98130e7ecca98d1fa6ed770f75042fca08f74e42824f4d71325c4c489f1022a49a9872663c44a92619a3bcad)
(br 73
(k 7 46 0x9d27261c319b531219cbe9e72be18457c30aaa1221f87329a1542784e8f21dc2be619e21e2a983c4d56443c49f15b65c3dc7b0a15d454881112254879172224dc648ef16e46c9884eb2a1222549898a236598850a23f476933)
(br 76
(k 6 29 0xf126e57c548912824e45e93102b9ae5d8324d718c2b5771061e2878a09311925f86b93963c4e45d2362627789cac21aaaa89c9960c2449331461fa628659da2145b911)
(br 79
(k 7 20 0x7683dd1f334ae8f10d52b49c8cc8a11e2618cb5d43985d2c24e4ae8d715a9986da1e1ae54d3d0c315a32c668bf26eaf89c9331b6ac83894d2b23c4618a20989ee6695d29a8884a89b9aa17eac9330a9204bb0f10a1244b70ed23655430d333244cc4cc5fa624f4508f91224283326da625645b90f10f30cfd)
(br 91
(k 6 19 0xcb57c9b8618d55bc4dcb7a66137334b7aee4d42747111b5e436ca10751b63355b0c32ec3b8f918a21e8f86694625ca0939)
(br 80
(k 7 31 0x1332ee57ccd1862d27ca7a17a9887790227ac089895a55cbe84e9754d4205950a228c3345e9922ae5983f93353458d8907d1dea087c8e645c8f90f13d1313bcfd0636343bc6ba72122ad8770fd3141ae619313c436c850279352f4bb)
(br 66
(k 5 28 0x266649552c21de59879222594488d31312fc389852f25043a95b2363dc628572be2ec7c88f27a36cac8a9)
(k 9 40 0x1aa3a85ea62334ce85d1ae18c2f4bb0ae19a8d88f88f0fe5bc778bdabe56c9a9371765486d9311ae3b87b9311ae354779350ba46cceb0a1ee3f5790d31ae5f81867b8ad335110c31aeb08192549da3c42f4951ae3dc8d8ef2ba0a43bb3229a15229a2ed314dc9a9415544d4a69372b62540fd4c47b58cae8baa8215330cc08ea1fa318988e21a68d8cea7a262d1898b0e1dabe866b122dab08309761da3b85d1ae4e8a98b6ab61dcb786ba823bc9b94626234d310ed58c6a9193ae68cc985b0465f4b891b2be618450ae35c5f8668bf18cc48988a3594324610cd0e4325110635842c87f14426e4f44799a57ca68f10ba2624b8d70fd584bc9110989063c4f716d2fc61c9b9de19a3f51b26a1dc8103c8a94c44b97d2de46cb291121e5547795f26a34c6b9961353024c4c6952354f90ed2c63c46ba721ee35c669371395548889734661c7786bb0a4c4658bb2363e46ab2a1373bcb699d16f65c8b9712ea5f4d19932c246caf8210ba61c2a98111755cad8d71aa2ed590bd26a4c436cfd0ad334c509e99a4dc9c85e95264c4b85115a5e43b47526a15f5ed5d13118ca08bc8813c43546b9311f227430b0a0bf2f5191630bd35c2fd3163c27a56b121da3b86a8aa0c65181d4c307543c518816541ee3349e99d2623db1a0cd2f58718a488618478ba9de3dd3126a10251993098adac489ab2a1443983f2ca1f44b85b22e1e4416668c619a6583b56950410f2f44dcef4c4fd0911fa3a8a095f56c8d898b0e19a1ed8d1f21de9c8ac8ba3c45d93d2245746a87b1871daba8471e23dc30d573321c43397d26a74cd48d70bf2ec4b87534e6149c85e9966245d55b0ee5847c97915a3153306b8ef2be56c8b96d55456c6a8a92c643c6b8ef54c8d8f90ee68ca09390d1a62658bc9fa2b4204c55dc1aa9b94d27a58c8f89d0e24d43b98912e1d4a08f917e61c8b8fd14634c6b91b12257c7b8bb18a4e4b3))))))))
(br 98
(br 78
(k 9 51 0x3542e85fa726b8c31fabf91f0f316c7c87e8fa2ba3cd8303e9ae1689b87ca72ba80f8e61f2565930c31cec58b196e07eafe9d8d35ec3e435d5915d1047e89714c1f237b0e1422a83c85d23c35c4f0d709e7b43997516e25cc39b122e3e4b1b2e1f258c35d5d5841fc1fc431760c42d89509e5842a9870a6644398b712e1bc168a90f41a6deb121f22763e57f1923f42a4551396444785f9661f2c99d504f70c3985b17f3544d4d316e584ba995135684c4ada1e62ec6317b2ae3f58f0c31e623c5f08c89623c2983d0c62ecc38f316e3548b13b04b5745115927658cc88bb09e0f412cd511f23c9b86ba2e22ec487eac26c4c79c316e578578db1a6428b184b4c42ae9c9371aa4ec619951fa6c4b191f23223c6992216e2cc2dcaf12e214c48a11163e4549b12ae3b85b93b3c436c5b9192b21ac5d93131206cbd98f06f1ec488aea6e18c458fd15e2fca306f1ae0d65745d8012c21646aab216c618f131665c649b106b61cab8cd9462fa8c8430bf22c14c850d71cc5b81ace725c14279ac60d35553111f64c3b91a26a3f50f0d51f23f4b698f15d2ae988f10db2ee5186b8e761c3c491159234428acaaaa98c18f92b6644ba9b121e1ae2a4bf4cc3c4cb05ece7574b1a9a0ab97b564c3262b788b93114623e6988b36258c4b8b71aa2a4ad2220d716e47cf307b36ccd0368953c466a361f23355f)
(br 166
(k 6 21 0x574b687894634c5f9691921647384897b2d228cab893564be86696236c6f4b49521da5e87393125439d610e76a4204aeac657c8d899)
(br 87
(k 8 58 0x1591172f21ed392cabfa6e428f3036154da8d32c21bcc385313724c8b9351371fac8803139234027564c1aba1283cd5b08c11e229791ec23dd11422aa6a8ef8d510c276b49d31445fc4edc10f6d685f9792dac48ac92e2f6e48c3ae263ce709e3b410a9d87b3120b4b313b1771fa2488f31e72c3d8d74c42b21ec459912c25c4d69173f46b88d6542441ecb697911607c5d8d64f8e88bb9fa63d7513b0f635c7336247c3164ecd758c0f26b9f23c402b0ed1ed3b3cccd0ed444254a909bab261c7899219a4dc5089b92a5b83cc9cab2276c79ad2664c4d889526a354b123626e2dc7e8d55bc3cc7c85f02e0841381b0322dc23d330f925c5659106b1cc3f8bc8da584428b32223b48d8a11926c4548fd1165bc770cd32c45c768491f2574b291f28c5690f)
(br 66
(k 7 36 0x27658c4b9591b61ce5b8911a61a634845b1618cd89550f61163356f13b39e1556d0cd1a62cd8f0ea1dacb91f21e262a9873aee19a56879a221da4c89d97a19ab091b0ed2a47c827cbb4e42f4930bd28c34d5f13132c32d33)
(br 101
(k 6 20 0x4587f1ae3e4665772222447986ba720fe518b711f25c6648d19f13ec191b0d31dc272b6abe11f4e5630a35bc5d959)
(br 183
(k 6 26 0x3f4788f326657c7687330661cd298b2aa444ed2da58c4cd530d62b4b285930e6a4c59a32b24644a8632c257c8f9a13346a91b16e2a4518f9)
(br 81
(k 6 25 0x7d56c9993b11e3e411e6bb1e3c89cba22f29a82d09e15cca80c9161bc5d86199a2ae56d3715d2444dd5908f46c3b4bf0791924684ed392ae3c49986b0ee16c4891b2ee1ccb295a23e5e8b3)
(br 84
(k 8 43 0x2b6555bd19a54ce29d1072284ca87b1a61533f4589c54c42f5191920de4c4df8f91cc3f49d9391242a66db5a46c174cf9ae3c43f46692a35a4c46b85899a3183c47692e1b6478aa26e2d2ad93168c2764b8d71642d8508cd1a64c42f4d71e21cd990ed24433434d6d3cc3e42c4f30f91e26b8d32a6c3855cfd3121e6aa861b2a3c57d09d9165d4c385f2c230c8c8c90459fa3e53127c4ecaba6a1e28783b49f19a2f43498927225c7c8f32b42f46685eafa9988d95719a2f49b879afabb855c4a95335c7708b1da43c5e8c34441da7c8a99fa4c81e56d1da57c888a1232324618ad07e654d899921e3f43d93723617c478bd24c5d8b3)
(k 9 52 0x15a4b8369a62fec38e4ae20c45987d13b60c1c86da322763183f11a6ec4e47b0b63b4d889d92a58c1b63f8ed3342c4568e61023344a92227639cd70e71b6ca9110ad3cc35c2c4d311f25d591310ed2b459b5a21e4e45997e3063f4c90d735467c4b8cd16619aacaba1a630e768d56643349c8752ae2f847cd319a1e869aaa0db2a6b186d92e1e2bc86691a1b6568d526a4442c47716643c348c92aa5b84b86aa3e36c6986b8fe43c1e8ed2aa0fe4dccd1641626b8cd1fa9985b8f32fe30e4b9550f65e41c86923e0f4649b11da4d46a9710b71aeaeac21ae2ae7e8ad32a3c4a99350f14e57509a8d33c4930492ea06d2c4d31925e85888f8ad16266aee13b0d71e45e8ba554b18ed0864ccc18d510f23434c2492261c6188f10f0c630c6b99a1ce5b866a3e2ea888ad2ec19a9d873aa664cba99726a62cc18451e62769c85921e1a63b8a988b18c5e855cb117a4b86b8d31d430c9caaa17e88879aee4cc5d86688b2342ec931aa2443cc2c4cd5641646985f99a5dcaa8d71443cc589390d75fc1649715a22c998d52ee2447315916c2eca98f12dc55c228f10b68f8c928439c22cbf16e6fc3b81f1861a49a8f11752543547f15565c3545fac2144c590f222376a98751b61ccc785f9b12f25887995a1768f86a99219a598599571ec2ed3917a4f855c509ae2fa9d8bb09e2b45b85d4bf3346dabe0ae9ce55cbb0fa2dc878b11b62b43798f2be324b89110d3354769320c95fc768d546c2ec5989f17a4dc7691f2362c4f9)))))))))
(br 87
(br 135
(k 3 3 0x64962738ef)
(br 79
(k 8 50 0x5741187b12a0de5987529a2763bc2b0be14d334533961664988d0861334ecb713b4c44ed910f371c63ddb32a1ee40877a6e13b564589ce5f428478af23f4348890aca764dc469cb03f2ec2f893322724e395b09e648ae8f34444c5170788e7a7aaeb0a18f33488ae217112a2347e9db26e6697939646c8b8bb5844ec2081fcef3cc610d72f662435d5b0d5254d48610ee11ab686ab6217c498b726a2ecc285d92276c35d3311b644989172f25f5990d70d52447e9321ce42826608ce19e11ee6049884116e214ef334a68d512256c4c86908e5e86a8c91ae4cc3086d3024444a89129a72c5dd1b22e76c589953be71c7a899322584428692f25f58d0ada6eba8f911b3b410a2f42f8632622345d8670aa254b288132a6245b99a3cca68891daaa8aa94d1774dcc98712a42766a9c903e08cbf8999925344a9710ee5e47c876ab6568ad91626a4cccb0469ae9c86593547c3545b8fd10a32d41)
(br 101
(k 6 26 0x10c7696f4f41a6c799a2dc6491f366634429110d229a9886ba66644505750cd192aa8771cb1eaac8a0a2e4d42c5772722b418c264ed28c13cef)
(br 69
(k 5 14 0xa699aac878ab658ce5806d5d1b45e9aa184428fd2625d45491f)
(br 81
(k 6 29 0xd68dab6d896939cb797b1124c499839d6931a5d4e58f12367688d9ea2ca39d4d0cd1b42767397a17a4d51709d4dc2f85e8f33bc39c992fa1ce5686ba821ae4a8998ee47c378911f21a47b939)
(br 143
(k 5 23 0x5e4698b13825747ea7258c2f53519221456931166634c89b32aa64ce19811da3dc2c4cd)
(br 86
(k 6 34 0x324669aa1ac738d329a3b44889513245cc99792625c4cd1925f4ed89338e7b4338833764dc8c9351762344c8612e23b4c98bd1fa7ac3595b4ccca9911ea27aa08812ea3e49c8a9)
(br 156
(k 7 37 0x34c2664d47167cf08b690220cb284688a6040f89aafa6b9910f725c2388f11b1eeb18a91331a42c6369662664d47d0d32541fcb1a7a2ee58cf28953825fd5d0951d44486993d2b6504419cb30e5dd750bb45c4c8fd10a4dc5b97a5ec778ed)
(br 76
(k 6 28 0x10c7e9350bb57434d9d3161ecbe97108225417d951662825e8789ce3c27c8bcac2096aa87ea664c44286116e1dc2fcc9102444768a9)
(br 89
(k 7 33 0x17b15d22261cdf8970e6c18799762348d8932de1de4e84089323c6b4f50aa1fa284798931ae324751595e44dcf70c95043c49da6a0ef352669f339e61ced97708e2fc5d8812ea35c119c33761aa378f54cc4b1da71ca68231ea58c7b86697a1ee3cc852ea5f4b288f08e0aceb9871762b2499c339645ca08751fa34c7384e1023c4999ad2222246913b3e40fe9b8932440fe9e8ee2f62fca9)
(br 84
(k 6 19 0x17a4f5631ad3d46693126e3bc142554cd4cc325952ee1de4dc7ca76065334888756247884992a1555dced10a4d43b8fd)
(br 170
(k 8 42 0x488d71e62764dccd08645c574e716911a4a9b909b9eeb18ed3925343358d1c90e72449308d13a398668669372747f0ef1921b5d10e72142f656c9b99a5847b077aba8d86a87b31e7446bb6a26e1aab4931714724d68d512246c5d9170de72cea93526ed084e8816cc2744891e0c239d8904dd693343dc912dc4c4bb93510a7148b8e73267cce587f366584d696323246d6f03d83c9aa5bcbb800ac66686d16e5085ec8131235c8b8191927d49a8952c21a4229ed38a774489932f2444498e73a26b5910e70da4497d19d31a6256517756473d711371aa276ad8aeac63267687f1695c40ddb910619a5b91717f4d4575a10cd6cc324931695e44496f2b25948d97d664624d697722e5349a97d08a25c739110ea5e4499cf2fe254488692364c4b299d32272c255c16546b473aea1374d4d31691dc7c941)
(br 80
(k 8 34 0x2de56d3b0eaae8d71ea2c45a4408fd58c56cbf15d31e1dcb18d75fc3343553d2762f8589c51b437eaea620c962d8d15b07b565771595d42f6acb0a2c63543355d232c086b8de2b603a9ea1aabdab69eb1218f5a4ac9bf35aca864a6a27663cad8f52ea4d4c3877176998789595e426e56d5d2c64f458d691021dd4d0aca768d8534648d727a668c2162324b70699922b27390a17e2c46913b0da534989da3e41e45f8f724413aa6866a765bc429952e25dc78b225f439d41)
(br 68
(k 7 34 0x8f6553104e6b42b2ada762dc12c450cd6245749d1e65845ec9da661a6238668de13b1ceaeb1a29ac88ad9595dc39c830ad9a63684e8ef38e4d4ca8a6a66bf8799372b61583bccd2fc35a3d9331e21242090a1cf56ced0c599a2c5630bd13a488698ea26211a699761e6c984ecc924c34c4aa82262348bd8b73dc888f9)
(br 102
(k 8 43 0x1daad94d15917a6a9110796043bcf14f4778fd04b4dc7684186e144c384703e0b4c583d08a1bc358630d31cc788b22f656c76a761021e5990be19d4cc610b7ac60fa35d691de63d6506108d5343f03e9e64ec8c8f11ee20c7f1596545647790a1a63c44f4ef1dab88236ada7a3c4208f732a2689d96f6843bc4ecc09632c5890b795b5a4c09d71fa2fcb8825a6e34c3f8798da478a687926e3c47b86b976204c088f312ae835c42aba23236b1a06f62c262bd91b534ca8779023b4d084d1064ccb7971644312b498136a6445d89e9a629a77861366564ca89daca2156113b30e15d4ec588c6c98ac9611aeba8769372da46cc98f715d3ccc89175dc574124a696f3cc3e82b0ce58c8b8f73320f63f8a6a7a3d4478b1199644685cb2366245848107b3c4ca8caaea4e84cc468f24a82f95b1775a44a99130245cba9651ea58cb893739646cb7)
(k 9 42 0x15d13b5ec2d2122aeb3e6d4319b93025c4c4ac60f7574779595dc3784ed5d63c354ae8a20ee5a4451776fc63cf15a4e59e303e73c258771172ec595ad15d6a4f09772f277c4f5352325bcb89593825f4bdab65d47e82343e8b710674c8d9fa5ecc9035922ca8ae93d4440d69e89d1a53125b498aba5d43984e9fabf8648f9184282255636441ee39c4dcef1e64c42896f176ae8fd0fd254354632fa654c88730465d4a087e9925f8615632de3d4738ef38a4d4e19df35a276bc9112ea654c99bf2fe5ec5747bb16184be991634574bd9372d21ae9a8ef2221845a4c95343ccb48fd1691fabc86132646c778772ea5bc7b9b5322654b88f926e5656100275a4e70e2ac8f532485056cbd8f21635649109118739c4ecef26a0f4b79112f55d0d507c1e44937206c989c11ea3f42887eafa1de2c4950911843b8852ea644399411b45745f8d713b5ec489022ee26ead8f113d62c6997b15d27ab78789ea6d456d750aeafeb08b4b662bac99891995043c57d15b534c898d0f558cca8588ee1622a83bcbd1f42c478ae22d27c83f4b104e2fc889b307e3e4bf9762b65fcc5a6a1924287e8da13b2d27385fa6e3d4810bf3dc308fe29a3dcb48ef2de4dc3d86b99261c429712ea644409310ee184be8f94cc3f4ed))))))))))))))))
(br 101
(k 9 42 0x5f8d50ed2ea31e6d8b72743c5352222fa2755d16f19f2ba4eab213a2fcac93d0f23ccc69192225f4b286f2e26045b89118416e7ea1e26230cef0f11fa9982fcfd0c19ae5a4439e2bb88f98f1ae3cc2a98931a60cae90f1e29c84f47f1a635c770ed5542dd950b71a64c8589f21ea17e7693d1aa35c879761e21b6ba8d30b64f4ad0d71ea1fab786f306306988392d25342c48b3321848882f97a46c1b8971122deb88274f1164489191833bc3d4bb0d7594468991f21aeae8272aa5645f9463024cc9882b9fa07f4c48fac61aecb9710f334c8d8451223bc3b53d09d5645755516f2ec7c879a72508c78bd27c56c56c30d5532e54c569ad1a6336c8ade27a338d71b643c2dea9b26266c6843d3d6544ccbb306069a7ab78bf58c4f47798f5945a4cf99521e4cc3f93127c1ae99aae2de555610b7aa64ccab8ab976604c18ad346ba855d692de35c78a3e1ae2a658d31236bb99a1fa2625b55713d56c3c47e9422624f45f17923ecb836d1f6144f5611316544f5810bd43c3e4798aa1ea9a86d83f8bf13e7e8f922417e7aa721ea4c86695a18d2c5770f95545196f13d3bc3bd331334445d8772a42ea2a456ced9ae9e89e9a64d4878ef1a327254ca691122e3549d13d61435c6189f1deae86a9631dc3c43e87726a3b4b08bb1f2b88c193532ebc87a93223e5f8e88cd2841de9e8a15bc5a4a6b0239e284b1aae26a704b1aee0ef3355915b32435c66aaa46d5f27d3d2745187f3ba6d4c599734673c2a8a1326724ba87b0d24d436cbd21e3bcae86694d4cc64456963142b882fd5d25c4c4751312eac28325315543cc7aaf2584b28669335dc3355f0ad1dc7c8bca7227a789190af9de5b89915256485)
(br 84
(br 66
(k 5 27 0x9d8bd26a61c4788b0aa46c4c9392ee4ccaa95f1f21dc5993d22223e7690f122464a68f714617a778f1)
(br 93
(k 4 9 0xc32f44c94d0f7284878f135c568c9)
(br 59
(k 4 7 0x6988f0f628c1bc7d13e22c324ad)
(br 187
(k 7 42 0xb697acc98319b4cc5559731667c8b8bfab657c56d850f516cb88453ae272c68aa99a03ed68aba622d246c2d93107e4cd871392be3e553039045334950cd4441ee66b2a0c2518730b4aaa7682c4cd31a61d890bf4dc17a3f8a331e47d7b06e3fe55c7aa171ee0dcc39a33325043897b2665986b53913955d8118932e4c87a8f94d42c4f121e26e2f8fd0f62363dcef0a99deb78ad)
(br 73
(k 6 28 0xf52beba94d35a46c1b53926e504aa8369224c4bd15a2643c857d7515a6481c4c34ec30d3308f0ba4082d9061312f47f0d74442f49f07f2cc4f47332a3b47e90f)
(br 153
(k 6 29 0x6253b2b60fccf8751575d4c78e7aa65bc4586721e30e76859912111334c313b6146249526a2622ccb78b114630d370f717530c7b0618f73bc5f18725c17ab4b321de7e87b9e21865685ea722fe7c899)
(br 183
(k 6 24 0x2f47786f16d3b43356116d1ea3a8778fa1de408ab9fa142535852f20fd11e9eaa6262aa854cef28c2fc7f23e186a0877afe19ac38991e631241858a6a1e67c863)
(br 100
(k 7 25 0xdb3f4fd5d4bf1de34c35a7aa3e1a64ec5a4ef17c5b4798fd1de3c48113b19a4dd610a0a76308a693723e5b4ab8fd2b64ed7b0fd2ea2d87e95318c2546b93715436c2bb0e19919c7e93735a5343d8bd0fd3bc9f0f51a64ec3f47d13135c654989de2748f8f314156c56d4d2844ecab9661e23f53516315b4ed5f0669ae5185e91b2765c4389572c24d44a88313e2ccad95f5544c830d3b2a67686d93543c3cd11)
(br 204
(k 9 52 0x2b88710c3e45d39e76c56d7b02b1f2cf850b26076c59171a326a4f88fb821043b45b3be0db1daf185d2f6be81c4bf1ae5f47b87d2f247c9a85b2e262d8f1550f20bae68b20fd4f5fd0cd0bd36d1913b272e887c95325c01f30d5760415b27d7f7243345a55332e16ce498b1841865e97d19a0a8328e617e1f26b91f26a5f4269df32662c2c87d07a16c630ed2d28d86694618654da705e9fa6b4c09a32ea69cbe8baa6a17abda62262c38b48cd2442d230c54d391ee604309753f64d4bd1f21cc339a30f227c5189127646c2a65ea3e3d8b69392ea17a3dd3d08f16c2b9a50e61e49a98122e6986b9a52322fc488d323ea083d4ed39e18c8d98736675ce89b50ba3369d9411414c42b8730f227c209193023dd8506689f1f261b1a12e27c334bf6545b474cf727a705111312ae3d45a53b26e11c509390911f43f53d0ae1e4399353026547b8590b61241c8a30f668c8899330e4181da5f91f33469b121da2fc950ed15454ca08cba624d49c841116244c499512a5548885513e8785fccd1ee61c9d89d1064e49e9de13b3b4f30ed19a5d43d88f0fa5ec2f53909f61c4e98135a2c65ecdd97f22e9e85ea321cc3dca309d9ea58d850d716c4e5350f23ccc499531a2542b8552223bd831392627247b91b1a64c86b97b34e4f48c8991ee598f1)
(br 89
(k 4 9 0x119534cd0b130c769571e234c4c8fd)
(br 76
(k 5 18 0x35c989710bd3d478987102154aa94d15a2448d85e9f23b42fa5e9a63bc2d911)
(br 135
(k 4 12 0xcd2b616caa8a30aa5e44589f12e34c6b8f1)
(br 154
(k 6 27 0x55cbd35cbc8f92a62f6c08e9b467f454d850aa2ae4385b12a6243b5550d728c55d9539220ceb93d29a4649b87ea623ccb88f1)
(br 74
(k 5 13 0x3c9fa334bf0152c4568ef30e28c6994107a4642e8f1)
(br 120
(k 1 0 0xd7)
(br 202
(k 5 24 0xc3334ab89d3355529a27ced0b2504988550ca61c228911f2614c58ef1ee16c8c91b1a635c28c97)
(br 126
(k 7 38 0x1cc630862823f9832b6014d391931a6b41e9812762a69c86189d1da5043d4492845ec811530f50ce5f91e0434c44127a1f423c3f99a3022fc890c791ec98c7ac22a663d8b0bd2fec389c8ed0de5044787f17c2c47319f28c5fcad08f1ecdb08c99a3b49f0ed624334832362448f8ef)
(br 78
(k 7 36 0xe09aead8bdaa6224619e30ba3dc5f59f2ae1423981e4f97a430d8d0c49b630c7b13d22c3d4b69755e48f87d13d5042727b8493b2aa89e98d20c3dc4107f186fe8a990e3cc17a3388f8f6174610db1ea3b4750a0aea98919137534334988f34444e4668be0e21fc478b62322a8a997f2624f4c095f3a2714c785b0be5f49d9c1119195850db1da568ef)
(br 79
(k 7 27 0x3353d67cab88f22e19c35c410ed5e41e43f0656941c4733123cc5d49baaa11b5a54d12247c29a6da620f25887ba821573d5530b117ac382e8aa19a8c89e99b186778334b12326b42d8989de46c8913d162162ba8f61573347f)
(br 47
(k 7 33 0x8919c478f73a20ec4586519a60c8f9411194ec23c470715fc3bc478fe17e2e8349412a6a68bd8bf18c3bc1246f11e174668f61de30d8901c4690841c8610925343d9192042723687f0ba4ec1f87b1f25686196d302704569bd4443343d9191ee5182b4ed15415a76869634334730ed46c3d47c85930a5e4be86f30e4ec348f73d225cc0a620d33345b0bd99a4e447aae17a0fe6690626233491)
(br 72
(k 6 34 0xf52c41d47b0cd4643f9dd17e0741c8890820f40ec610f955458c7ca8267ceb9932f64dc4097a30c2be334c397a4e4c093d3bc3345b07797e4187cb1219ac689d8bd1de54d1113d2b4334a30aa22c798ed)
(br 61
(k 6 23 0x5b4c355c4dd4d33637ea98478cd0fc208bc8aa3cc2e8890cd55415c77a622725e5bb2b62be3f8b1ac21de1fc9c83fab6bf83c9461de3a867cdb29a8f86da821de9d883)
(br 166
(k 6 25 0x3bc9b989106b4820d634c421de90b1b02d685b183284388c187e1b63091f0722d2a985e8ed25c1dab68ea27a408618a9ad2568abab61da348b6a82614e8979)
(k 9 48 0x33668cbf3966b82f45d5fc888ed32606cc583c8ce2aee986db2e1622b87d0bf1ae222338f722e4b88d8db16211e4b91734c3e47a8c08f55d43e47d1371b42b9ed2223b57d0572b63b423ccd67c1a63487174434c3dc1521c814669a50b497a129750e427a6b8cd2a6208d990627634c8918b22c5a51f05d2a6988f306bb3621c699111166c44491f2be46ca9aaa08f9eaa993b0f427a6b98b1a617a668a9a622f6d28790e615cc09111e61049d87e0651e658b1209e97e4c4bd1553b468ccd1311f4c999f04a47cc306bb1e20c30ccd1124dca30d72764c4bd93d0651ac399933063343e8810ae604c48f30f228c478c217e0ca58830cbf3b58d07b97a8c8cb87b88135c8b91f35a64ca98b106730c51931232a082d2a997a26ec897d3024ec9e8f715b5045fc410f228c988730ae3ccc498d3a2464888e09dac288c93b1f223ecf84b8d30da7a9310f7334c48f33a26b447ca311f5fca98479da6358708f12e5fc4388318d54cc295b15745c2fa7a8f20d2318669161ee519890ea2bec88698e617a3dd0688931a644bd8390365b49e86b34e0f4c283f60c30d550ba504335190b144430847cc33b4798b21ea30c4b9190ba1d4334ed1540d65e88f0fe2d83d4d31061a6668419da5689d81756d2faab99b19154c8f9850b196d2f4d6a8215f56cab8d30bd2c4d68593766446195321c3b46b4f75545049dbae1412ae54cbd1da7a479c7d13b5845d5813ae64c9bb1e17a3d5dd15b1b666c7a8713ba6049bc0a1ea35a9d9162727049b8ed7443dc7a99b3c665c9b9817b425c698388c21e8f30f51da6949b87961c2f4830aa1b63b4ad0d716c35c5e9371065187a87d6342f5312e21eac49195e406f3d55b0fe164449bb1463b46681fd6354c464e0aae276888f30a319aaa876b120713b58d13b74441847a3e1da1f44e53b5043dd310c3154399422aa5b4334f52764f4ef))))))))))))))))))))))))
(br 79
(br 169
(k 8 47 0xd717e4f4419bf2ea144ed8c90d71cc8c8492ba236779852c20d52fd91098942f38778bd62c66c618ef3f43bd550bf9deac845891154185111b61fc33465d8f2c43350f199116144128813122c4e393d3f643c7e9f31332345a4db2366143b9610c2c997915b0ef21e5091b16c5d55f0f11b63d8750db1de4385f92a1c44c86d95a1333c4af8fd61c22c6d9772144c4878d729a5b4388472f209c568bf11e1ec6d9551421d4b708b1e26b4aa85116e8f8e726a4e4a0893)
(br 86
(k 6 29 0x2ba56c9b9d32660dac8826b420f20e89b83e2da208fd0fd4f41f89b9021b624877b2a1de4287790e16e648951063226244384532674ccb81f16e6b53113d5d430d1b2ee1aa5991f21e6687f)
(br 59
(k 6 46 0xb12da5e4f116e39c2ecb1282624ca9771e63d4339221fcd508a3f47c8632724c48886910236c3085f0f61444187510a1342e88726643caa81f1da1fa649750e61bc4c8ef)
(br 136
(k 6 33 0x13b5a4db1862445f9770be144de89b9aa56cb899511a1b62da6ab320fc57c8b16d59436cb715b6246046aa7a464cd0ea1b6428890e243c7786913239caa8c9)
(br 186
(k 5 25 0x58aae56c9e8ed2ee554564bd0d247c1290f2f26b4b69410e26149a9392364cc7385895f35c7c875)
(br 175
(k 8 41 0xbd874c6b09e9d81f29a0fc4388b96e668a691623ced862cf746c0921acf72ec5749907799a4ec5f0c089e5fcc5a6e5f43dd710f16144ec9bac218b3dd970f126ebc8690bf20c62d1f1023e49c862440a6e6db1646c3dc9127a1e27786683e754cb97d0bf5942fc9516e0fc3c49929a60425878a6a11c479852c22cc4388123e5e46b8691f24dc9c9861e24e48dab60d52f65c4409ee4d49b95929aaa8244d71fc46c6d87b96e3d8788f507e554309db0fe1ecad91b26e3bc9c9262d236c850d73247690f)
(br 135
(k 2 1 0x668e7)
(br 143
(k 4 7 0x1e272cca98b1f236c6b8cd)
(br 109
(k 5 28 0x13b15d570d61046a99935a184cd85f31273cad8f309a574ca8ed10e0e4aa9610ce324c98450fe2542dcc3)
(br 156
(k 2 1 0x8d8b1)
(br 124
(k 0 0 0x0)
(br 65
(k 6 33 0x11646c22d870bf35cab80f31213c9e98f0da1a42fc8730a4d435c450d51bc03c9522e3b47e8e72f20e4498710ea5044c9930f65845e87f)
(br 52
(k 0 0 0x0)
(br 170
(k 6 29 0x1e6bd9ee0f2c185b91e7dc3186490a1fc44a761e65d9db0be464c99972661425ed570c321c55c8b22e668aca9a56c738750e2264a08ed)
(br 66
(k 4 7 0x1da3dcc988b09255cad8e7)
(br 203
(k 6 31 0xed1e2ad8f73b66c4ef9933a61e26b96d3ee2b69d9b539621cb09cf262634ea98f12616d335572f23bca08991921fc7e8e7)
(br 73
(k 5 29 0x1ae2ecf11422fcb087f1ea1b4bc8b10d6504298750f639cac9aa63c479890de1cc779c132a3b464895)
(br 118
(k 4 8 0xcd2ee55ca08bf1fa3bcc38e7)
(br 58
(k 2 2 0x186ae88b)
(br 69
(k 4 6 0x55cae8f30fe9d8264f156c2c4e7)
(br 64
(k 5 28 0xad93308e4c4c888731e6b4e588f1ea6694d2ae4648b9352825e4388992fa17c158a13264dcbd8e7)
(br 160
(k 3 2 0x77aae324bb)
(br 100
(k 5 14 0x2ed3b1aacc9871ae6146645d8fd5b4c997923219a3f87126a264114e7)
(br 190
(k 0 0 0x0)
(br 126
(k 1 0 0xc3)
(br 176
(k 3 4 0x3dcbb93713761ccd)
(k 9 57 0x5a40f73c48c9aaab8b28ac9874ec4dd5715d4d4989175ec594004abaf66e42f5810d5794675d53a62cac1861c9114c0047f17b62c2ae66b822bad094d6a46a9ae2b30d86bc2218c299b942e7f4fb9d508e76cd696513d5ecd08bfb1600c3284326264ccf9fb0f14d4c187f0823cc5fcef29a1aae09175b45741aab699a1665d87f1593cc988599373bc5fc3f11946c61d815dc26e1eeab8c33549a9d322e64c6b91e1572fe74ce09173524c42085d14229ac38ef17b4dccd18f7445b5770f15946fcf335a29a3bd333960bb5647f0954d59106721c3c47102ee7797b174cd11e19c6109d89db0e5348b9651ae3d4c884109a0fc8d85f8a155ccd0ef64c35d310c619a3f88f26a21c389590ca184510bb39c2ae35d9927a2549999331670cc887ba6e133334ef13b6b45ed4d0f71763f9bd0bb7042fc7122e4d47386110ec684f4a69373347b0229760865f8ef07c16635c8d9573347317f2ee4dc8b8e71e62ecb709b96502361cc98508de13c239bd0826441f9cb236186ab8630f71fc16cb733455c1f03a0da328d715d26e4883bc229121fc5305d4c43d44d0c21aa3d91709e9226a40ea1939216c318ef22e5943286f0da104289910f663d350bb1c44a87310e39c5516929a0bd3dd5717e1c44a8e716e4c4276668fe2ae9a9620ba27a6a9830f6134a68488e639c5b8bfb961868d86110e4c4c89176243c5850619221144f4c38d70f363c5dd1922e6684f3c213461cb126e1fc7386697a19a3d86110ead855d4d2ca254e59cf3124f455d5b30e0ce1f8732364ec55c4f0891142ec7130a63c3cc610cd45c738870f64c45f03dc4ccf52ec599e22c4990ab99a2aeed8cc8aa2aec1873095134114651576d43dc7b32667c5fcb719f66cd89f70f71e619c77b0e1aa0f9d337a6248b93d11b27a45c9b99b31e1fc3dab62aebb88b8c24c4e093510e39cc28996541426b99522e56c45c790ce4dd710c29e22c579)))))))))))))))))))))))))))
(br 102
(br 143
(k 6 43 0xf53d5693127fc30883082324e79a73261f4c68730db254535a11535643d4b69fa316eb87a90a6a42d96515a6b45ed772fe35cae8f733e6942a8b32ea2ec798aeb0e60c788b721e2bac08b1)
(br 202
(k 9 33 0x17b33eb199d1b126eab87690a64d8135a684418d710a3cc88861192774a108d21c595d31873f4665b51463bc1dec396f1da17c8b9812c66d4b6ad214d4f5891572dac68b782fab22fc418d714276caba6630e5a4ab9890fe74d971a32ae4dd6109d2664f4b19612b661c3f91b1ae6c5530b32364ec3e85510616c7e8632da1669999708661cb0b1e2da34cad0c3a665bcd69992ae3b4d29893961068d89bac62cc5698131eba8ab8b31421e24dd531de46c799872c6bb84dd9913758c3bc873122d2da8bdaae1243bcd313b3622dda116354cc899d0f32143b5172362d2bb8c689d65c3dcd75545fcc784095a6d8cb8adaa65fce299338e19cc099d10e584c79ad166444d18bb31235cc39571a65dd0f0bb18b5a4998f732246c4cca32ae5dc3d98716e2aebf842ac26946c4b31995543243dcef5942cc6193d1243b58115a1da888bf9b61555dd8f11735c1429e9c543d710aca6e5dc3d8f32de2cc73cbf93d3625356313d58456c4dd5563c35d930d33f4ce86b8f755c5dc7b9874cc1025fb2e1deba85195a36d83)
(br 86
(k 8 34 0x1ac379a63f86a9622620e9931535c47e87e9926845c5832362ba5b53b05d0d530c5b07f56c3086a8db1625b857dc126254cb78b7276c887a8a9b162c69db2e2fe1aa9b9170b34ec308fd19224488aae1e63dcc3a6626655d7503e8c21484f4ef12a36c3f811966124ba8b132e3d41493a0c9574ad9572de1de50877aa646c8107256362ce986da761429891b1bf45c7e8c90b656c489332fe54d8f0b70c93bc6990a2a665cb281f26246c1c87f22e604c485b12a3cc46d6f16656c8886b21c3243088711e1b68885d2ea3f43bc810fc2dc830d31de878478d504336c358c62a62ccabaee0c65d85987f0c34cca3)
(br 91
(k 9 35 0x5bc2aac18f71e220488aba4f44cd3b13b13b5fd7b0f72664196523626e4ed5f15f65c57cf517b1ee1cc419890f659461c8111e554798d71376656909eaba1e62fe9daaa57c8b830a222aaa69653526656d01b98726e7786aade4f4b29712b24567a85fad21ae4795f39676cf9aa62a65bc9b8f317aba835c7a9aa2ee79ab60c31e4488bd3f427a6a96d26e1ee998832b6704a991117a20420cf322c22cb793331a2fcdd8f52361167e84eb122662f9612ca56c9b917222254c081f1064386a9ae4f49884d3b618cb495f0612f4ac89518b5ec6192221c23c7b10629ab781f0aa3247e81b2ea45cb885f1164dd63079ade1ec4591113330c2b9461066d854cef0de444458af98627aba93715336c4cc9d396354b19621de5bcbb8f51332de46d5315321c3bc2d8f305a4a874d3311a4e87791e13b3bd3d08e2445988b0613c42f46dabe11eac95b22258c8b81b2140d762d532c674cd19890f656c43883222604af84f56336d0f0d51ee30c9b88919217cbb)
(br 187
(k 8 40 0xad95715513b3cd5d12a6d4bf3b61643e8552b21a16355f0f646478812a5f95f1926a9192b66183b59928c5557518346c57d930ed13b274ba9de27635d611555bc55cb11573f44cd5309d9ae4dc76b160bf5a43b56319b4cc645830b620c3ccae9762768c85908e1f42a8f13264443d55f0bf56c6eda10b1aa67e86319f5bcac85553b55c695a9346584c58aa8ef3dc5887b236bd83bd372c2276adb02244ef10a78cbd8ed12a7fcbf85f3661b4ba87b146154339612c665c3b5372de3d4a995b1576042fcc4b462a67e8592361f4c59931e216c0fb1e1aa55c5e95930207c2fcc31ae2c6aa98f18d5bc565fb35276cba8a31bf0ac60dc30bb46c4ed331ee598c1937332236778af9aeb286bb0e1da5550f)
(br 81
(k 7 37 0x1b6624b49750c61cc289ad29a72c3bd5d0da1b6459110f62141bc769222628d846aca174c18611e62540f93b2fe324c78005572d222cba91135a5948b8fd27a534c0879a6e112ae89103e46cbf1372b21f48c8fd3a62c4d498127ab082a8a69623f88309d17e6648c9ae2ae4c46c49d1ae5343bd9743c35c7e8bd61c3b4158ef26e5985f8c908730cbb)
(br 135
(k 6 21 0x9e9925d49eada57cb19310c587b3bd550b197e2e898ae22c6cc869ab627ad18aa8c7abe68d970ef61c54c58aca2b62fccb89eab2c083bcb358458d110ed2ec6b957)
(br 78
(k 9 46 0xd5574469dd29a34c57c3bd5d1e655d590bd22e2e8d708d322b08aebfe2de988788c2092648ed37616127a1eeababab68444bd13d254830c32663bc8718113b5b4989d73c6584355b10f345cde859b0e6e4254871da7b4c88f51064458d0b31ae2ec7d0ed2043242fd3b2f63b4d8b321596643cc9baba15f4f58f15d5842f4950f34448b89ea9a1ae2186b8fa20c55c870bf3b44dd8916f3243b4811db6ed631171992ae574d72de564bd8890fa30cc99110c21947687b16f3bc15c4ccef67d7f08115d2cc4a8e602b2241ac8d045284f1963262184888ed33e7041bc731062042999308621c7987d22c3cc5d8c91de2ae5f86497a22c4093d07c19c2f42f47b5745ec6b0598dec58293ae64c209171021f43293107b6247885510e3f97b644c59312be4442888b26613c0f84310e64cc78c92fe45c07c451da29ab698d08f19c1bd8714d1de2e8830e6184788551e62ec6658910217e3f899ac227a8d8be13b5b44656305dac6508cd99216658d8f09a1de4196f08d1844a8618951ec3bd5f06f7b43bc8708b1663987783e2ba2182ae6aa66d08779020b35fc7f15d46c2a8ab9a631e3e8af9ae45cac94d2c2aa855d991375749989bab261c78aa60c09ea5f8ed1862242f46191e27a458478e617ac58c190e54c0f87d0f65648c95f2365843fab60fa2b2c085511a34ca98ef27a46caf84ab1a3c4c396165c2ccae8f31552044a87b2140f26446ed630e620c648009da5f8ed9de31856c5097a58830d332c623cc998730665c888f30852cc5858d18918c5d87d2be2aead98116235cd191b17b4f5750baac6674ae88108656c319553a65fc6b858b121620e9a53620641d81f0825b43e8790ed54ca68af8c2254428f30e619cb083f106324db)
(br 74
(k 8 35 0xe69889bad246c9e85a4bd1ac1bc8bb161aa1e8af8ae1542445eaae0ce3e88da3221c316b4ac20876648da7613b1e46d07b91a594613260fe21d9f08d9663dcac86521430c8b0793c44dcf30d52621fc215652f630cbb0f11e64ec72c61976c68618f74cc57c6986761c88861d3b1aa6b84084896657c8897531e17c21b120f71fc5f86f0b61ee5e9971222046b9530619da34c6b95922e534308551167f446d610e6204cbaae2f63e8888bd2148c85d9e20f27e86bb0eb18698bb1e61e6aa8c323254c8d88b0c31e55b0890672ec354f30451764286d0f23186b8fd1763dc830d3232324db)
(br 65
(k 5 16 0xbb56c5e91b10257476abe2363d8f10bb5bc2d84690a0bd1bd871330c6778999551de4f476ac214239855)
(br 170
(k 9 37 0x2623b5630cec18f337ebd89dbfe1dab891907e23658cbb1374cc3dc8b0699ee5ed570d51661ec731570a13bc1b08f07b2f47f0c31762a830d7b2ae58cc918917634d9311b17a55da11571166248707ba6e58d6f05d9a1354779711223183245d85129a1b45eb922241f0bd13b30cc498d17b34c8b87d65c4ec5a56d0fe2dad694d1bb1971b58d0bd32458d6f13b64c66cb4ae20413bccb8aa2f6784d99830e67d4c6a6633ac48c6b4207d9109d97f1de55d990ef46ca69173766f47b87f2041da9d87b9de65d610872f658d591bb2764ccc78a6ac673ce89b93626f4b091b31a4642087f2ae5b46a840919245ed15726e625750ba8b197abd9893a67bc1893315d31e5bcbf91b3a672ced9892667785529a634f396154c0894dd6939a332a991729a2d2ab836b1a30d651531aa2ae192aea765b4acabe1e622e276768492ecbd9652be244a691b56c23c508799a6134eb95f0861f4b08910c626e5d90a17a1427995f1a66b85fcbd0fe63c0c4ed0f2464db)
(br 66
(k 6 18 0x3b5572625eaa63dc798bf95358c54d652321de7889eabe2ae5753b0769765ecbf95356c3dd330ef61c1e62f47691a54d8b09d8f21ec9b9115842f45d9222a6ac8db)
(br 186
(k 7 22 0x5fdbb55ce4b169e99130217aaea170ed74c2848c97e31664c8895f2323262eaa66b42deaca6617a6b4acb0e1de8d82c5535b44f5a107e26e5d82853d6241e2a999733e57cc091b0b60fcc19ae1e62666b8bf5845bc57d3d2cc5fcab99731e2fd31)
(br 89
(k 8 40 0xd34dc4f0f666c1aa27ac62b27559915f2c6f38a68fd71c665bf16919c3bc7d13d6248b83123616c5eda13fe5b46b87baae1de57d3b11b1cf58ccc89a26e57c811633b40de779631ee399bb0d72ae5bc35d5f2ba6b47b8c5a6e5357f0790f51b42ecae8521e62683e2be324464648b630845d5f61c4f4768798ed2345e8779021fc3983796247862d5f26e30e9d81488707c3bc811873b47e8c495f1842c5710f70dacd87986f1da478abb322aeddb1e08a3b46a8d34441ec6a8ef09e21c7b9860de9984086a8ba234439570c23b45e9160d72ec1bc6b8e619c3f84d0f64ccde9c91a630c3f19b2766644c56d2361aabf9d717b30c1a622b161aab18bb22e276174870b162427677ae20524585bc5d74c3bc2b1020526b91159434266d3d276574618ed15d55c99876a6e17ac38698e617a309222b258c3e8d70ef61cb88813fe3b430c9baae0814f55f2ca46d61)
(br 176
(k 5 18 0x10257c464b108130c30c769126242885f2a646c6495d08d1e47e8ef2ca55cc68bb)
(br 93
(k 8 26 0x1b32c64ec7b9570479622453719207d23d3109b9d357d931fa26235d7f0bf664dd8798871fc2442455f0d7574ccb1202933e08c5891e0523f8aa26e57c7687997e0ae3f87d1921e4a10f31ea17a6a89893730c8907b9375a48d83f2322fcb69630b1284df9b319255c5b531342b78af93b3362fc1b04490e2f85f8f715f4f4988892de3181e823c8d17ee483e0d7284768890ed624610619421547e99335a2445e8d71e62c4810d54cc23c34cf31da3f587)
(br 31
(k 6 23 0x913bc30c7b13135c1d91108216c2986b8fa64c0d637b0278c0f85f91923c6d99b33e21c458779371fc324630779aa2e933)
(br 178
(k 8 29 0x1312a65ec5f31654d991992d2ae87d382204bd22e18c57cdb08d15c2f42fcef1b65fc8d81f0b6204c90c30bf332698649b672cd683d37660c3bd7f22e15d71157634164589633526b4189b90b646cc6a9a16334c5f9992bac78ccada1faad834c4895b2f48bb0e13d57c7b9991a9634d713718621c459173c434cb78e61ae30c6d98f624989592c4c39bb21907ac78413266b4bf8630e61e26b8f70fa16c1c85f03d114cc95d03e1849d8bf6041de9e877912234ec87d30661cac89111618c0f8a20fd08a64c56d9d5a4b69811121444387bae20fe6486311a5bc0f8c31e46051106b2e26b4f3)
(br 196
(k 7 32 0x5c4ef1aa11e6d99f0e645cc797f27656c3dcd70511ee0c8e487791a0f8b88be1de1c86d8c6186488f308d2e25f83783a1e2284675712044ec2c4779862fc2e90e44434c6d93727617e9e9bf1de3c47f14d26e17e9e9da14d1a6b48f768c54c27aa9986cc87ba661aa3aaa6b4a0bf0c69d8d757421c7b95f16c3b461)
(br 198
(k 7 31 0x6ab5a3bcb10c367cb78290d363cbf84687a2de288d69921a66b8778be11e2be6b8c635ad08a6b521aa324bf22e0c92fcbfb3235a2fc2846d66c5349ea221ae3bc6d8b7aa653478911574534f30a9bba3f4cf8f75b419c19cb103a18c9d87d1b6224dd8d73021b48b9111e61748704ed5f1b45f8591de134d085f1e23f8b494d2767687794d19212425843aa62d83bd5d2a63b50698135a5348c98324435455d5d162998999536c454c61)
(br 195
(k 6 25 0x35d990da6053d0ce55cad8f122e17a9b8afaa657463cfd1c907c57c5b0d71cc4f451262162b797f0c23242f4ef0ef3cc998ed)
(br 153
(k 4 8 0x1de26eb495d2fcf71da3f4b88d7)
(br 48
(k 6 27 0x1b51b2ba2a6af8648822be9d8cc8621ae2184719b21cb197a2047e89b8c911ac986b83e0b2458888ae11a398889e616c3f45108723c788550f24643e981)
(br 45
(k 6 23 0x19226e9b999116b798656ccf84722e78c57c3791e0d31bcad9221fc45c5d0f760c66dbb06f5fc21c810f735c34d8f1e61cc2b863)
(br 57
(k 5 14 0x7f5fc54d5f2de2fc228910db2042f8c09da664d0840aba2a6778f1)
(br 42
(k 7 24 0x46d3b2c4ab87f021b82b1877ba62c62e8b1ada1ded486d8bfb1e988a695b2a64f4d70db0861bc8b0779621887b8c61922f85889a1b66a82933202a1744086d306134cc90e306704b8a222de4ecf306aac6ae86a89d8ced08ed)
(br 47
(k 8 39 0x22c5f88f30c6d86d8c63161246f03d73c22c4688a0d6768e0b5a2620e8448621dad8898832067235830fd1042fc010ed4440de699221b63bc31b260bf3c62847681937276cc197a43848b5201b36cb78ef2042fcc90459120f88b8bf10e3c827850a7a6eca995d56c174d09310c621d8113d1de1229883d3162887a8c31aad2819ca12ba56c7248f122114dd8f62a6192768db1ee1d8458d517e2b87bafe19137a354bd0d326e3d8fe0da3863388b3c45349e8fd1eeb684f4c346c3bcf3)
(k 9 36 0x55c27ac7aa635c2c4db22e5fc3bc7f0d36b45fd5b15707f67ced91706f5fca981b58c35a3bd8f0f75fccd9a73c61146b81f39267d990bf9fa324779022a62c434cef3960ae4083d39e0c4d49171921de788b493b1a65656d35a5fcad91b57c09e9b8d8aa61862b82bab645c7887bac62a62e8370fa5fcd68815bc26eb48b498f2c4ad88db5a3c54d0468f12d26b8c610e1243f98f08245cab864a363f4319713065bc2e89eaa66b4cdb422a608d55ccb9625fc6b5811e23bc8d9160c6112468d51025f8588b48f2464cb96f27a888648451de102619da29a56ce996f1aa3dc5649ba7a464322a6ac66b435421ced46c2ae7e97b4ec0ba5e84d68419ca686d1191644648b06208e1285105242ad691b11410c7d0bf8ce534459190923c49d8571624685f9911692343b46760c4c41b4db2fe31821d5715956c30d6331e72c675830a2714d68a9a364ec2fc630facb88d8a69b62d27e84d08a07b36c392045fcc7861adec98699922326b835469a7a58c5bd4d08b2fc288f9b7e18c188811ae17a649cb39e444c18b1ba254c3dd7f1da56c8d9ad57c2dea994d30264c3284d35a0c4e59cf3c6684459d333618c788d51ee1f45a53b3bca10671165fcb78bf1de7985a49baa62c646d5913b3dc2f5930ef60c46c2c53d2c665cf49dd22e54c789831814455f16926ea683dcac97a535570c58d516415cd8b3217a1d878ab63cc2e9930626843c91a232664650bd18c3cc810ef3f458ca69da4897a30c6487f07d064439d33760fe36d531830ec8b8bdaae262bf8229c9664354410db18c1865087f22c5656f2321532856313727ad28b1b521162fcee8a21632256d03e16330c7905d1aa55dfd131534192684e59862b85eab60c92f48109e9428882fca135c204f103197a1149108d3cd5d))))))))))))))))))))))))))))
(br 153
(k 7 41 0x831e65a4bf0bf254911e214cac8bd1f2cf99107c97a9c84e97f18c2fe4e95d1e24086a87b8ae4b83c49515b4e43f0f51ee3c5970f72643224a94d62c5fc7c8bf1e62ecb715722c35d9314d69cbd8cf8d761c2b69caea1e25d5532621772fcc905d97e4384e93932e674a98f11326a4be9811f21549891112a3086498728c2ccad0f65c412288b1e6543dc599de1ea9b8bf8ee3163d56f1fa2147690f)
(br 66
(k 6 19 0x6d8569a62629c9312749e9532de5d436cb71325e86d9460fd324bf0ae2764984eaee13aa689d97643c4891b)
(br 100
(k 8 37 0x23e2dc9d06b0c339c768f30be5186191215ac186bac61ae3089319734c3f8450fd1465d44086123260cbb0bb46c5fd3b11f1e228c9907f1de2b235d0f0f561c31687af61cc2e8951764c48d87e88a28255d3b2c434c6d90f1e235d710b10c224c8d8b49ae4ed8f2221a616e4e85b0f160cad8ed21e5dc8d91f0d32ecacabe1572824ec5b91b3e27e8f558413b5747993a504b48732365349b96f12a57cb19312fc2fc2ed3107f3bd551b64c43f53b5741b8970b61cc5b8ac9aa6ccc18bf9e62623a98715a1844ecd707d63c34d5f23e504dc97132a65cc89ad2363b4aa8b12d22623f4acac63d4a116f23e2ba184ba95f12a554b097716e35cd893a1ea5197a1a63f439cd51ae5dc5b8a31863ccb3)
(br 81
(k 7 46 0xc30fe0ce06d2f48b4e43b4550be2724c98d0b273c1855d0d709c2c5a511f5ec2f44930617a7b8a0aaa16cca8952622495d23e3dcc893d0fd3d4e98830c354c338790792543e8551f26345b98732e35c2f87732a4e84b87a962b08ada6e1dac48264bd0e4798bb0a2464469770d6534488890ae31e43c3f9e2276598ef0e65bc5f91b)
(br 170
(k 8 47 0x1c512655ce88bf8452d248a72194cd9b3082794eb8870962ba4e822aca56c1f9170bf39c5a42844e44b274db0e75ec1f4b69595f41226b8b69b6cc834c9d07cb88b48b49aeba84eaa64448d8ed1c91352444598f2be36c7c9aa1ae56d0f050a762fa5b5393bc1ce5099132e46c6995f0823e4250b68bf9de4e8db23e46c768f205b2d26a96e137274245392542ba39ccc91f2f272cd8953244bd9bd1f234d8d1355bc39c7c8ed4c416ee09535044e4990793cc2746d8ee154ca94d)
(br 202
(k 6 29 0xd72fe2cc7395723e2ae4b9170956945a59d1576443558f1196c4254891de15aa98ab942184be93510e43cbc975262204f11fa1a69c971)
(br 183
(k 9 49 0x1532ae2c45047896d244c09e51ea664c49174f49a9910a155c5b55319d1ec8f95b09d5648c98f1532c4d513526e5657916926a3184f4f12543bcb18ba3f4574e70e605c3f878a62204ba80c8d893112a4d4e89ad396488589fa2645687eb2e1ea4598109d82c354cfb3611ad49a716947c535650d556cb897d31e504b189eaea204318b72325e898a220f53325d42ba1731e16c2a87727a1e4f491930217cb29172c67e89a9e243834d6926226e7e95d2c6c1877830cef574ad8aeac615ccb8b1312464c098d1165d43995f1f21422c5692222047386316e2ecbf1690ef3f56118b2d226eaeaee1633c4488fd0f139c3d96110e5d4274c32cc3dcbd9350a1122704c88b30ae922b198654ccb86317e1b8788379ea224d89750f63dc9e98d0f21443b8730ae4644791f0ea584889632be3e4cc9811843dc5f8f51de2dabc91f5fc1bc3bca113d2b4f89810591d4685a709d3e42747b2221e2a997f22e0fcd484132e5dcd28950912dc3bd8702e63cc18992321cc5887f2b618c7391f06e174b096517a3e8af95743c60ced0f1142418f3)
(br 187
(k 9 61 0x9d664ae8650826a4ce9b33267ecb28830653542beae9425c42891912a504018573ae5a48d87935c60c8f9e21e25b4bc95f37e604318511421ac1497138275c3c4feb065043889523264d0b9cf1ce3e4b10a09aa47ccc9ad37a66ddb05fcf723e4eb1e1ea3c4c18f91020fc7386f2825981fcf730669ce79b3326504c78a12b22a8588789aa0f846cb11dc39cad15b3cc5056306f08d0932ec8c9ae4c9b50ad9ae58cafb0a28235c2d96e1ee2724e95923663d610f123e5fcc793962463c63d575ec62473a6e1352be66ca09ae4ed8715d159274ef0ab99f2743e55d2b2be835cad9e23984e84eada58cc296516635caca221ee564a09371322b4c291135a6a4b298f13b5ed8b1390b71f258aea2ba5b4b489539e57c1ee48b162dc3f9b522207cc99631ce272228c226a2d239ccc91f1ea5644ecb0ada73cb29872be6b9891e64dc779712222dcbd98535a3e4c58ad2ea505910d509c962354a0959275970f11761e6588e70dc2c44e8ab9e22848709daba3ccb198107e1f4575d70b15e45698b32639c8d89dafe6d42ba57cc09d94ed8915d3bc2751105a4bd9aa7bb1e5c4de86110e5d4be9ad32e4dc9cb1a0bf35c78aa616e3c50f0e74c47e8ed)
(br 176
(k 8 43 0x1ea5b49d97d08a58cea8fd30224c2d95f27a2ec7c97b2747e93d3ce6849d86f34624cc08892e26145993530639d8b08f9fa4a86d8824448c87d1ee1ea3f47c8489eeb488f90612e5b9b52f42a8f30f2354a683f56935a5d4889853027242057d12a6a45b8bb0c261cda9192e25344ec910911e42ecf35749b8302b487b8fd5fcd095f13b6b441841aa66d4bd0aa3cc3b8b72221e46a85e9f22feac94d5e43f46055d6240b13dcd746c4e4a08b71e62c4990a08c326e699833bc04eb06ae97b36264cd51ce2ba5d91f112c6817a4e9b67690f)
(br 91
(k 8 42 0x9d02c5853761744a9e22364ec25ca15747c9411666a86b97a31633abf95b32ebd97d0f12babc873a6e488d72da5e4be9973666443c57b31a534cc9172824dcdd81f1120de73aca13a3dc739260f72447d03616957c3e4619175745089511218cbf9bf26e5d85ec379e2a991f13b1ae0bd35c912fa1343a8891162fc28a6a162255390770972fe6158b17f3125097928276ce588f3bc5746b9060bd274810bd4c46d825cf53f40fa4ea220f72842f889176309711690fd2f5750f53cc2446d8f112a4c4b886110254cc89971e62ccad10e26436d0f)
(br 93
(k 9 49 0x6d2ba2c64c91b2fe1624b9e526a0c425c951663cc8b9e21147c9aa06d4e4bd37647c3dd410bfab65048fb320189aa2f53d26a70cdd91f1e60a4a089564411e3368f9ee57423c990fe25cbd8b333246cdd96328245d5713927630c8907891f24423c9937645c3f87a1e2be81e2ab96256cc299907a1a4aeaf21a62c4ae9422fe17aaf9a50fc3d43c4d526e1aa2c450af211ead8f908225ca086187e5687b95f00f1dc630590f32544c86a8ae0f43cd4d11f5fc1c85687e4d426456aba1aa5999917a3e42288907c1ae1f4b15c435d7507ba725b48c9750ce56cbe917162ac868c2c55f1175748f3863cc3388ba3e2723d5590f75ec1a6af91f25c46442e6aa3ebf88fb320d51e6ae93d0f43d4458ba1aa2282c47ba3e4a88f88f0f127a6ba9a0bd16c1f06ba72dd858aea22e34c8908cb3ea08788b162434c3b88b06c2ba9d95a18c9d0f113d0f35744b8bd0c64644491b3665a4d517c3dc2c42c4930992f45689722e4785f0f72cc17c1b3761a6448ab8ce22e4a82f83e18cbf8f360c3c53109d1e25049c89927a418cc95d13a1dc81055c711325a4bd106534799190aa634dd98907a0967888115a43824cd70c621c4093b0fa3084f48f3f4354e7044aba2ba4e91f10e3f4ba81f0c6254bf0789ae878b49da15f27511)
(br 135
(k 6 34 0x3c41f3f447cd310e634bc98f3a654cb18448ce1164c847cfd1842f5870f124439d8b39667c2f55b0d723436d7b1632fc498550e61e4359892be15c888771663bc274ed)
(br 89
(k 8 45 0x699a67789dafe664e99e326a39c57cd717f55c0a44a8f35945fc39055d630a66a95d1743bd9b15f0ac8b86197e5c41ce34cd55a434d7d13d114734750c3564988f91224e413a6b8d50d73dcbd1570f10debd87b046024fe96906e2347985d2ca2447d05e9224c8811162be1e29d879b6a1e2b29711695e4c48aeb1a13ac8963116204159173f64e47f0f730634c770bd2ae3c5750378993545a4b123c264aba822625a4618e9a724ec254619e25d4be8f313225c3b85510222c3f09c93a3dc6105b1ae55c2791b1ce3dc2447f0ee4c4930d50934ecad0d51ae3c4a0a3e1ea46c779fa1fa43873d3b4443c4ed)
(br 195
(k 7 44 0x97274cf8db3366a4a09790d36f47e8504f51412847c9a70c68f8704d31ae5d5650fd2544ed370361ea35c48afe06f34c270f71fa4087a8fd2da5e4c8a6a0fd34cab9262feb88bfb6a35478c35cf91fa5fd5d0fd1a656811e699eabd8275c915a3547c83e0d33d55309d13b67c35d7f39c1229c8fd264354ef0d317b3bd3109c93a7686b9060f72754d2f42b8550f21cc7987731a1f4174f1)
(br 74
(k 8 44 0xfd09a8fd3d40f619cd335d692441bc4e85a169225ed18b5fc57d1b09d24c5a448a622823186b8b607f3f4830820e43f4328d25e86d95a35a2b84e9ce1b47998d31214417a4e9da1ccb28791aa5345a44887957439c8d15f2a65947b8e70f55046a99b2ba30ca68bf3bc1ae4c4574912747e9020ba5d42d98138e62c779cb38a4ec34c4e9311eebd84e8fd58c505a90fd20c58dad0f95f44e51b1313023bca9aba144398791e6624c688d2cacc91118f1632446d8f73da5346b95d0d75f4af8aeaca444398570a2724468390f21b47998931a3e46113b1aa8c8698aa1863b85e93217a3e8f1)
(br 204
(k 9 44 0x2ba9b8d51f26c4a09653ae69430a1fab697e504e19572b2488bead213a40854d8f62c605312220fe309930d53bc7b82e8a98aeaae4e4be8810ca62cc99312747b96909d1849b8ef5fc5f47e8bea722d24e4604fd2627e4d98ab90e184769111025086055b76c3dd931533bc4ed971971eec589daca46d791531aa6148c9cb18f4ec2357d346604c99c92224f47797f645a755d8f33e2342b9d52ca75cd49a5326104449b531645ca083f57d5e4ec88730a5643f5310d34dc888c7ad22b255dfb1fb18563048942c4824cd35c455c5e4699fa69477aea1862889c95d2f2684da9190d56047f57d0fd122464fb9d53226ccc09937244ed3711b4c40f87e8b62c61ea7eb8217a768511351224089d9393e4c59752225c4b487d3123bd8315d0bf31e5e4fd1b63bcbf9321ee1ea3dcbf99132e18c7693a3f456db117d58c2829c8fd63c289b531216cb89812625a51f0d70912fc790911fa234ac8c2b2247ccd86da621aaef831bae15c39d8333e5f42f4ceb82444c49bd2ca27240847cdb1fc2fcf90a2464b888dad22643c8ef1eebd82f24ec9c9410c221c9d2625f8ef26e16c7e9061632d26848f9cf2858d09d154398ae9e61dc3bcf1)
(br 78
(k 9 47 0x3dcbf9173c41fc4131e39c2e9830921c4ac86308a64c8d8f92f614136c50819322114339b126a162af8db1fa509410589fa2e87ebca19c2fe508f555c6149aaf21fa34d3723654c6fc56cd31f2bd8284f524c504ac88a9c86b9572a62c67a8a99f221c1f137282008218f518c2a6c58a11fa2f636d3d2242fc8315f1124f4a987eaae75414d350fd24c3d5370c606d930d316d5fc3588d1394d49e9531ee57c8b0892c65f4a086334a5b43d17f1424d47e9535d42fc3d44482d1f2504ba9534061ae3386319f4f48d88b08a20c1e9934e46107117b34c5b0891fa55c3f08d1a65045653d3ae224458633aa784c988326e23ca997b24430c58cfd17c284ed1351a6209192f43dcbf8db624798619aa2727781e4bf3021ae1f26a9533622257f069194785631375ec0c86a8d0b366c4b193737a705a51a51813dc7788213b66cb18d72be9c85e9170bd97a5092e0f96f4ecbca1594dc9d9395e43166a8c61222c6234d522c0fe9d9532dac48b1861b025b58d050a762886ba321de1deacafa1121de488c22fa2aebc86d1de4387c8389aeba8778aa12e684f11a53cd5d15b27a5ec6d91b28221c4485b1da5646c4bd1de4dc2ea9a04f30c588e711618cee9f92a61624699304e2241f8610de2ba4888bb2e15c2885f0f23e4208ed10e504c491923624c778450aa3cc2d9d529a13b0de5e9fa3c48107786a97a9da220bf1f23dc6d8b1b2e1b6cd9750db2c4ea9d72a61427e86daf65e8510f522479879082154319811da2a66a8369e2624c694d0b68f8788889aa2b2778fa2ba2c4449753022ba2c44488d5fcbe84922e15c3c8931f2694c498d29a3c47b8f322217cc29b11de988438e491f5749d8452225fc408ed2b44c477)
(k 9 43 0x4f46a86196208b3c47e85f11a46d3b0db1a6b183f04f56334d5b0d51f42c57f06e6748f85910211a6b8730fe3cc2e9830c220cc7857112564768bf0308b11a30c31793d44497e2f677877b1e45cd307f112ae85fa3e31e2d93b236204fd08957c8893d1f246430c574f92824644f4f51fa0d357cf709c9ea8f87ba6a03f3bd930c62049d87b8d755c568469ce17e458ad8be26a2789ea22488af8db17b3067eafe26a1b47d1063b46a94d2f43dc1ea6193134c58cc5aa61ea33827a54cd32ae7aab60b2c48ed0f546c2b58d0de15c7393b0c33544187e87baeabf89c9ae3e42289a95d1e23f43e4ad2442fcf30910f14c48d0f71fa3c51f0d31ae1aa5e8792ea2d81d4569e22c44391f2622a854cd30f54dc8d8d75c48887b8d307a9a65f86f1ae3085f8ba9fa3185c47b9e24c4368b123e46c4385f1da3b81bcf11f42f45f9ea6b4c793922e6987d3121fa4c85881217e308630ee2b4e191f072114c28551e63e48d8d70b6744768699ce4ecc686f27a2348c8915041ea5e83f9fa408989de16239835cf11eaa68244f73a265cad9a13763cc1c8553ae54c4394d2f24444e4e71aa35ae0919564a10f113731e67cb89353462b4ae91929a46c7b87aabe3c4574d70d21543b9171e655c35caf96215c2b4e705895ac69110f20f130cd50913e4d307f1de2fd3b0b11cc3dc7d05f9aebf8631023b493))))))))))))))))))))))))))))))
(br 92
(br 84
(br 126
(k 5 23 0x10667aae11e5f98915a6f4b791f2e6754ba89f0f24dc998a33a2284bc98326a244538af)
(br 87
(k 5 23 0x19e768699ea35c5e89f1ee1da6393312e1a63d96f26e304b981b99a2226593510a272bd85ea623145590f)
(br 85
(k 6 41 0x186b4a7a7a8a32e660c659c11373444e5cf07f6c45289334a1dc4b8b6b8e27c3d4f723e1f4bc8c12325f4308bb2d64cc2fd77282174628f326a33c988b321e604079282768c14f53b)
(br 135
(k 5 21 0x1632f65856d139604ab8a718a28cc1897392284b89952d62cc499331835dc9a89d)
(br 104
(k 7 43 0x2c6deb2a11ac787b10e6d436a0534ab49610d362c16c9718e4443a8ababe316b98adafe5dcdd8b0a3e0d459ce098b18e834bf89cb12024e7a012e6444dc9b12be21d7d13b7243d49316d2942d2ad8f51ee3b5851574cc6c5af0d32cc6b8ad8f52742da9c90a1953b4c4ae20ca56cb4af61ead696b1691eaa987aade2a62ee9d99a2a624c6d8d714a51834d3932c3cd19)
(br 183
(k 5 18 0x2b6a0ac657d612ea334f50fa54c3d55723e4c465977146214b988314a3149a933)
(br 153
(k 3 3 0xf718a18e768f3)
(br 187
(k 5 26 0x2f53b15b3049a9193065fc3986b946214d6895262314c498b2a60dc5397b1ea2b4b987b16e2ea66937)
(br 70
(k 7 41 0xed5b49d8cd0cd1fc3b5af0f31943b87b3061da5088fad6244e487696619a4e45690e20c335732fe5c4538b38f519aab8f92222725b87a9ee2aef29190ad25ce887d1ae23e46c7a97a018d6d33c6b8455a4df9821da4f8a50609ae4e87a93932c4e55317d4d498885)
(br 66
(k 5 17 0x4dcdb2722045191f0f22f4628c118e174529351e65049d931)
(br 78
(k 8 42 0x3e435d41272639575d43281b07522c58c60ad67241953d08b1fc3b49514119c3e84188b61c8c88cac21da4b8a08bf30c2947708b5fc538b707f19f5058b03f9ae2f8adaf614a47c550a08c33561b4bf8a74e47b13d17d4e43c85957c19b7a4e093d36c6087b1e61544b91917a4f87c99b13e62d3716613d66ccd1d5382335891392f26543e5412ae3cc2a9c941a334e89111da5089c8be9ae6944b9d92f21fcc498b16e63d0893d26e2f4598f34d416736d750fa22c6b91f3625ac4398b0c63348c98754c18e1fcd72764983b5352fa4dce698b2823045e8b73061b6508a09f217c8c87712e2ccc78f75cc4e4a98f96142c67ca62186658c5)
(br 98
(k 4 10 0x13b2a630c519831354dced19a6b46b8f3)
(br 89
(k 2 2 0x2aeaf8d3)
(br 82
(k 5 19 0x13758c988c33a22ae58d410f2ba86d9414e44598b0b22f25f4f527624c3b89707932c678f3)
(br 73
(k 3 5 0xb620cd72622b4624ed)
(br 154
(k 3 4 0x17517a9c8a13b4678f3)
(br 74
(k 7 28 0x4f4cf55c34c7b1862dc8c84795a69479876876aeaa085b83519a44834ccf0da1e5871751d44eca0b0a1da4885a56354c06e65ced0ed1fc56a723462dc175570b665c8c8ad1e66957f0db19f504ab86520c3ccbe8cf5cc0f230cba9b654c7d0bf28c3343a98e1c13d51f0cf1dc988669822d26b897)
(k 9 50 0xdc47cbb16335c668b0a76b48b1bfa47858d9f6142eccfb7617e0ddb701ba8245879b7e272e88fe91b73c3e4b70ed2760146b8fe3121dac38e61da3a8799616cce187c98e7242c8651410ca22c8883124431cc313d3724ecb09ea0c79061e5636bc3b46696322e47cbaad63dc22c9d89c8cd23e35c678458f2ad91b35eaf8504d78bd18e47a6e2b61e4a0b160912043c85b8cf22c550ed1175045053b1ea2d24ed5f13b20c204bb0f54e48f8553a230ca113b0b69daa08670d357cfe9bf0ca284cb9b305b63cd78f72e22446baf2050a7a45891306bf82fc679da34ca70db0bd1633b5415cc6244f55b3065b461af619a3b47a93965418eba9b90db1eab48b4ada33c8c91f1aea993113906730c18e6d9f235c989cf22e5ecb89d119a47ca98989535d4b58568ed276a08745392da50498ae6465570ed1dc4f44f59f09b9b6ab9b70b75fcc786714e33e638698a6464798c7a821dc1e4698ba6542847d12218e4dccd0f34c4b593b1ec2369c8a10b231c1c8a70fa14c9d8d70ba4c41f25691f1ea32830d5b62c5b8f30ed5044e4a0aa61061747f0db18621c3b4a12621cca08f317e2f45b9ad22c3b8418ed18c335190db2da504e993135a465731950aba72cf8b099a71c7b0ed5ac3b4910799da5d93e1ee35c2f4b725c1fc7a879a7254c3b95717633ccb0f718e23e7a87b91e5ccdf98906e61cc18a72f62dce88310791942dc5522217e2e83c8fe14cca84099a2448c87a9e61a67c83c9195fc9b879a620793b56b0ed4ec3d4cb0ed0bf4ec989572324f47a9060ba1ea768f927c0ba768fa1f25d86592e1dc8908cad2445029752d619c0b97d382834e89bf2e27f4ee83736a6b4b99bd34a7346398b1a6224bf9172f62a69c8c316123e4593711f29c3286d93b27c34d3112e1dc5b8cb1ae608c78f32fe3dca085515a1b64f8c30619ea8f8910ee2da2e89718e3048c93117e35ca3))))))))))))))))))
(br 160
(k 8 49 0x2043f88f87ab3a488d71b12c64e8d6b0e2c6e0840b9611a3685846bada51a6e274699171ce4ece18d292a2cce585514e2c2518a13821ce36bd22c66187b85e93a58859cb75dc614c385bb3e284d4937386704e59893cad186b5635d433eb6b2631cda91b0d69e61ea5a59d32c274b1afa0cb1ee698e718ec783f88d1e42c62dcf52945b5730f71ea4f8698f512a5687b8fa2b6878ab0c721e768234d354c734ceaae9c919192354b89311f24f4b596f)
(br 87
(br 185
(k 5 15 0x5397b3146498b1ee31c5590f1825c44d4d5262334d6963)
(br 83
(k 3 3 0x1ce2ece75643ccf5)
(br 85
(k 4 8 0x1e6b38b49aa4ec3f9aa4dd5d1a247c8787b)
(br 100
(k 6 40 0x66aba2c2b498b0e64dc509953066a4439930bd28c568439da44414c751262fc4c8610ee9d96b0fd33c56dbd16108cb183721e47c659ad1aa5d4b78d31a246cc78f5)
(br 78
(k 6 38 0x1592763f47986317a5e45f97f0a658cb598932a6e4509af31e2767c8508c2272ba89f0d728c62d0f0ca3724391f19646c4e4f515a1f298869ade12a34d371ee444314cd0f5344334ed)
(br 69
(k 5 14 0x564468b73355d26a3047e89aa723444293114647cba90f)
(br 122
(k 5 20 0xc498112279a7211ab893313e28cde8811325d42da9c9da3e4be9793823dc569351622b62f4fd)
(k 9 56 0x1fa3763cc58a724f45f8cf1da17e6a876b126e43544cced1627440c88904622e698b73342446785965458c3353b5c408aae8fd2c6b58228ed2f48d8f916127a608768d54d41e66988b9da438e18834c44e47c98e09c962cf8acafe9b83cd5926e5fc4f8f964c1145e93308d354bd8b73dcadab23f45f9113c61a44dca140e6dcd98acaf664c2fc830ee142e89b90ed604575310d580c4dd650b10f65b9950ed5c4266acad26d456d890d56143b4c72c243c0ac76ace1dab589a9321aa5e876ac61627c86b9ee2248d8875dc304314fd30a5940d8bd0fe1a48788919a2767686092626a3b56b0c121c588299a61da4c869a721e65b8c72363dc7c92a0c5564438d519a6ac4797130a4c42449539658cb587f23631c4988938e34c5089917a4dc768f91ee598254588fd39c5e8ed1f24c4c496b1eeba86a4831ce60c1b53d0f92f4ba84797e1ae9888722e5f4879191fa31c9bb5e574f32e264ce58a113e19ce191b17a6d4119d135218ae78c737a704d999530a594c09af2fa1944c8871a62767e9b90f34d446d770d72c42c4aea721da4b8799122cc878879ce4cc354f72624dcbab1e0e73b4264d507f334ad16717a5b4589eb2661aa668ed0bb3dd6f0c5043922ae8d32660d33cd391fa1ce76869af61da5082053b3343b47c8f32cc3e479aea1eeb790f2624dd8b0e719a518668b718e46c7c9af3061dcb898526a33c22881166264878872fa1ec5e9391463b46113b11956cdc8d31f23b4d10bf1e627cb08bd1622845657d35e62c8d8c72d66ccc48992de2ccdc8cf31e1627c8fd10e3b45190f1eebc8bb8f31ae354878590ed314cb0991a624cb39793762cc7989b8791f456449aee1669984a9a21a2418bcb626bc4ed311935c47c97537212a6089d95a17a308c731e08c6596b2362fc7b8cd2c628c851671a234c568a322e4d51f))))))))
(br 78
(br 88
(k 6 47 0xf3344bd8f71a621c5991f18e284b993522e63c419892a658c3d90f07b36c284690026e40c9190f257c498a316e5ac6591b0fa294569d538222cb78f513e0a455cc90d13347c931)
(br 104
(k 7 51 0x15733e5fd3906a2b433a151326c4b1873af61ce4285eb0e45cd08698f615455cdb2de4dcb9869b16182b584e4d75dc35c4babe13934c7718929c88846baa1e64591b0510c3234f503d8f32341ecd72fe59c010b78cade89c832085694bd99d2fa784bb98935eca82889cafa4a86da1e2be4dcf90f532c59ced0f9184624c71373243cca51392cc5191913954cdc8cd)
(br 122
(k 8 53 0x6d87b2ce14cbc9bb3561b47b8d2b3e2dce8a722724685d37a60c309530bd61c59cc1b1e236dc89aad61b65388522e3b49d8671e633419a5eaea1b6bf89a83c91ab78469322b43a261ae62ce2727e9963824f5b1095382c487e8a131e62cd79d12de4d5850cd12e624468fd26e5fc3b42b0db19a3c96f2762b47f08b15334c768ee26a3b49d9850da3f48302ea6a1b66594610e1fc930cd04d4794e46187536c9f0f30cb3b4910db294615331f25dc5997d)
(br 70
(k 7 48 0x5658b0fe23c3dc310f720c23c9c98227c304930f75ac3b85dafe2c22447515b1cc30db312e47cb188f8f6266798b70a261cd72f61e49b87998a272598d89ab43c2a8574c52b22e85b53d106584b18b31ee19c8fb121ae4f5192e61c926a2f4608c535d3119f3f433e7eb2a1591e669ade15b3f439c8721439d530c632c8d8c29da1871fa3c9ab07a1d4698f326a154b09920aa34ca70cf9ae47cbd99a1fa458a5)
(br 82
(k 4 7 0x6b933304878cb1da2727e8c5)
(br 102
(k 4 8 0x26e698ae98a32a3f88326646476953)
(br 100
(k 6 26 0x18a9a99d73cb0a766f4d58d715d54c54c5fb2a7388c8ea31c658f31da2bab78879a62b460cba95b2de43cb98d726a2246999f222b68a9ace47cb591b2c64c4c795f)
(br 196
(k 5 15 0xd8aba26ad2a7657cf91da5ecea8a70a154cb79953724447b931)
(br 202
(k 7 41 0x2f2584f91daba87e8ba1daea83e8870ee4b86d8c61ae2f8618ce0b739d330f97d45f47e8bb0ee584878c70c621c7694634ae887ea621a6c584b95929c29cb31312aea987e8c51ec5649d89db5e19c2f9ab07a43cb19f5262734598bf31e54c830fd224564699162143e4768ca1ceb987e8fe1a6b38d29221dab787c9322fa5687ead61ae3e5771962fa7987ca3626a4e56d0c13dcd887ca7a4443f585)
(br 194
(k 6 43 0x6b8d31ee2b6879872f27e4d88b72ee63c3193313e25c4c8c723658cd795f12620c5396b1222767c87caa61ae8c8511762b4988879fa2da464850e75cc17a6b9663023dc8b1751e4dc96f1963cc32ced)
(br 123
(k 5 18 0xdb36d5f16624cbf860a3e63c5f9b70c65ec4b8850f25dc25cb6a763cc5b9b9)
(br 63
(k 7 39 0x5ea2e7c86d8a634c4887c8ba2ceb09af08316c2086332e25ca983e8f22724c89523631c4291f21e4647e8ed14e1aeb183b469a7258cad8c51f21e839d5b27646c9309a9b65f43a9d14c4264be8d35ac56873ae61ae59859cf94cc26a7e85f1226589c93b13e0a46295b27a2dc878fd22c2b673ade2769b9b9)
(k 9 44 0x6e460afa174fd12262c518610ea3b45649a8fd372b681da1dcc136c4a8ca1ce3385b4ed14c2da769162da7c9ab35e39aa9873935464182ac8cf9f23cc39d3928436c39b0e05b9a6738be1ce1daab9535bc39c8309c986998699661a64b8799961664dd3d1536c418e5f8cb58c182ac865ac654c3e53d18a4c89c89c9424cc318832f2774299752de272d88a9ac262c4597323e3b4598a31964c5670db0fd56c9993d16e17c7684d4652bab686dac60ca53889159464dc8f916627cbd10f1b92a66d8988ed2fc8f85f1e6bf847d3926e4d58f09f17e3cc4d4f913518ac188b0f23b4315612fe6c4db8b327a58cd399b3722b45391912e3f49985f1221ecc7a761833b56b13b1da60c7e9630ae4649e87b2de244598951a63155f09a9dabb862a3619f30e65c69ab65fc4781dd7d1421d4d999755c8c8510db1834ec9c95922e63c2dcae97ac08ad8e6276d885f93b1a6b3856c9525c4ed930abafa2845e88f3fa5b430d1939a59cc99793622dcd59d535e63d751af62c2f47ca7a10e25c670990e711cd995922e21c8c93d12e276b39062765983d9351395dd0f09d95d55d5f1593024edb90b313b36c3d8a31862983d8db372a983e55d1614f56b13b1e62f447ac62ba3c8609574c46591b35c0d2aae9a9ae3cc2fc833aa6ac9e85d16d104b389c96e2d6c58990b727a2f8ab8ca0fc4b86090e0f6299b10ae9f29d89d8f21ae598ad1574c4889372c61573e47391f34c5e87c91f54c56d0f1353f48d8632be22c769260a1564ce9a10f228cdc8b99fa63c9d8bf2a6264659332365acaf977262428698c51b616c638be8fa2724f4dd8be1ae39c9709528c35d7713b18c4285e8f32aeb186391218e33831c951b621c519571dc36d7f1d51424f45118b17a53873ade17a2550f15b54c3e5b917d1e6b586d9162a6989730d720c14c7913b46c568ed23e32c3d)))))))))))))
(br 100
(k 6 36 0x13555c9d88530a6ac1d90f35a54c34cc50855dc3a96f1565cc4c89d946254574a10a12fcb3854ced58c5a4c30e71a65689a8f517eb586798e2946a91b23e2da988d119636c798d7)
(br 81
(k 8 37 0x1755b4db13139c8889916e244c49872ca35cc286b9f2164ae898b062b2598629e62c4244bd2363dc3dc3dd5913935d3d0c50f94c58f18f11e0c2768a1232272bf8fd4ec1b4734ed3d41eaad88d97a25ce78392e23e4988b30566c4c49932a65748c8a11323dc4a8a52ae3147f09c94a0f262a6e1963d46b97e1ce2949306d8f53b42c4e72b436c2f91f29c3143ccb717e1da3f8d723e4645699a1962720ed26a9c8c15b4db18a1b6508b32223cc499331624dc5b95d15a3e4489191ee0fe5f9161755645a5311223dc9d8b12ba3cc9b91917e4ccab055a722f49a8e718a428738cd1163d43e4ab5bc3cc5b90f23e2ccd1)
(br 79
(k 9 48 0x4d4768e723218c3b46508d1da11ca111f5dc99876af245cb89823cc9c97d10e1da7a8fd0bb32c36d8f0f51aa4b9b63dc4b8299f20241897326618c438cb30a17c0e85d08a4e47a8810fa1948f8891263cc2c9771da4184f45b9823b56b06d8791ee4cc8d9826b87e9395d43b47eaa62b2575008ae9425e49986096e6ec399172ee1f47993905e17ca99cf1ea3f4be98f12e47cbaaf61ee5387698e2a64dc5b4db2765753116227239cbd02ec8f3043c87d23220c4b86131e54c8f8fd1da1826b87ea6231c7c8bd2542b26d8d50ed31c7b08d9f25c4a98a71164cc468ed1ea12a7e94a1b62fcac95b2628784f4c10ed194739192664ec7b9831f23545888d1260c7304972b41ea9c8ed1fa39c7f09518e12210cc11fa3b4878c30c125c36c6b9f2628bd87a89b8595748d83917e25448abe2f6ad83e8d7284116468ce26ecb8ed1371aeab8298f526e2e87688b26e65cc5b1e1b6c18da9820fe5d8609962f6ca85b87f1966f42ed5d2ae35d6b0b70fe4485657b4cc2348705d9ee5b57715a1ae6386d9374c427a31cdb0feba8b488a1753b5530ed1ec1751905da622beb69fa16e4dc2dcf51e63f4b117b2a6464b093311b3f4b6ae61b64eca70ed1b662876a1e1da8f99a06aad2c38972663e40acbe9591f21ccc113d5d40c2738f221c2853917a30c334d709d9824985d95947c4cd0f11b1fc4f4f72cc059234d50c33b4565770be26a418871962c4234f523e5e43b53917a3f44b8c50ed4c45dcf31594cc59876a1e1ecab)
(br 80
(br 66
(k 6 29 0x3f4fd5c47999a4687a88a5ac8c88caba1ea9d9790f37443358f2223047c8558f52443f51f0cd0f95749897921e3f5630f91b6af84e4f52dc314970fd31c574750fd6144dd331061e665860aee3dc598a5)
(br 115
(k 6 17 0x9b8f6ac8aca721829d822b2a20c4693d0fd21c4087e8d31764b887af619e5986ab122b6a985d47f5dc36c5d97e18a4c58f)
(k 9 42 0x18a58cc397d31630cac88319e609b92f247c2e8790c53cc368bd15b1769c83cd3929436c7cae62044e47b0c15bc3547f07d5c4314ed1392bec2876aa61a67a848b122c430c3c9fa0f220c7986a9a61064a8650a20e4bf9bb08d8da338338f6182398768f51fc5a41e6c0abab18888ed3144ec62b121e63e876aee2baa987e8cda6e4c4b18c12ee6b48cade2623f4cb86ab02575570b191a1fcd69022a6314de91927a3f4b11531da998148812ee4cc6098165434c23c6b97620c299530e64cc7e8aa26eb98c723e6688c93d2723047e98915654c34c9c8fd3d44647e8c1266328608fd1353b5d103db12204618fd6542dc798609da3f57f1390ed305730ed5bc58cf930aba899a1e0c358c2acf31fa6149c89921e658698f71fa3d45755737a2764656b07e9eac485eaa62d255d952620d524c3e97108a464790fd1dc68d6f2e626e3d5590af99e4187e8ae8b25587eb0a0ae3987eaf22ba9a87b96219e6289a94a18a3f4810db1ec4c51f2fa1824c87e8c54e426a769961c157458d890531ec7b9192fa7985fa6643c8b0ed19a2acbb9332762ec3f4769261fac487b8b21da3d87b99e31c174f30d519a3dc47c7b1fa488a995926257ccb0fd5f435476b0a2ba236528fd1dc3d47e8f72b25e4658590ca2443d8f330aca8528fd2dc3047ea721823b47e9321da878c23123f44f4cf2ba1ae9c88faf6294b98c318e3e46093321e4dcb306299a47cb987d0fd3b43b491176204598a518e2f44c8ae8f620cb78f918243cbb93329c2f4464cd0afa76c48c30e63d44f5530ed29c498b723e5e4d697d2721ea4e4fd0fd1dc3b5771391fac2831e4f4d35a4ac8c31da5587e94a17e3b53307ead240852ae61a65890f21c26a5e8d72ba3cc35d3905946c3f4990fd20417e7eaa61aa1ecb71390fe5989a8d55ccb887eb120c13557f0609aa9d87e8da314538b118e43c97)))
(br 89
(k 7 30 0x15917a9e93513555c7b97b17b344879b9232614348c307b39c39d773124c41a4798973122c473a763e43b4c11631e6bf8738f24cc39cd70c10a71ee6993b1da1daab8d13343cc624f510f39cd50e726a0e74e5595cc3b49a9692ce18e619312ee4cc629892e66c48d8f75bc2b2798f72ae30cc7a6e1354e4a5)
(br 82
(k 6 31 0x2ea3dc9a97319e0d4559531da5647a98b12e3146585d1621643d9311a23822666b91a43c2624b8c5266254fd1311ae6e5891b96145f47eaf226a5387eade2f4428f3)
(br 85
(k 8 45 0x181584e08bd5a4c28db17e254c198738e1224789914e1dc5d8873963e45a4c49ea1a69c8ac9fa272354c30cd16e40821d5d3725687eafa30e3f43f9da2d22c29caa60d5564a9ade0c323c9709bab279861a3e2a6575351590ed54d31054d3d1f27a95d15d1da9d93136e25c799352fac783d55315f5644d4c35d447c9c8cf1ea3f4b111b2a647c2c8c12b236c4c9961392ca3047c9b65bcb58fd2622f48516f2a63b47eae62a64e45a53b5e42627698a1ea3cc76a662b26c46b5312ea3dc3053b5dc2a676a1e1a63cc5e91b2de3b47b)
(br 83
(k 7 32 0x3d48f9ee3b48b15a244b99791e619aae86991b5ec19a7ab1223e3f88d8e6236b79190639da3e8c313d5ac3b46da6a1e63f47b0cf4ec54d7f1ce0b631c970db1e639c4b88b17a2348c9352762645b98a1eebb84dccd1894ec23d532de39c3349112e31cb59352ee1ce5e89918455c23cdb10e0f4d79111da46cb5863ade3349d93d2ec25c768629e63dc7aafa1ce998f90689ce47c4b9821a63350f)
(br 102
(k 8 52 0x34c1aaac97f0ca3dc428311a26bcae8f32dc46da506a2ec6b86d0699ee5885749d8bd2dc3f9675ac4dc95604b68bb0ce64c2586339673cb796b1ae1f4ee88510235aba8d136a574d49a1336744d29bb2fec380dcb75842286fc2d85f2dc5d91a1ae15a9e8db2ea0d49b9c13061146985f2de17468b1217611a5b8f61590b20dc4ed8933a234b765473415a798f72c57115d1ae4dd311674cc11a478ad55c2c58f07aa76bb89b98e16e6286ba321aa0dcc10f55cc2f4cb056ad25cd531fa43c7691f)
(br 98
(k 6 16 0x6d8ed1e64ec4588d3625dcb98c31762e65644a88516e744588cb1a64b8234b71621fc4ba6e0a99fa4b88d5c425458ade1aaaf8f9)
(br 66
(k 6 30 0x328f55648f9352ba1e656869b1e20c34d570e754c1cc5ba1e10eaf87ead61ea3c87a9963dc888bd0fa46c2ec3d4ad36c3d5b91f20f758cc1099182b887c8811ceba8ab93b4c42f4c70d15dc34533)
(br 186
(k 5 15 0x1313f43a8f70c15645e89b8e73b44d47392e2727a8679391da2c87ead61da998639ae5dc798f9)
(br 73
(k 7 26 0xfd3f4ed182354ae8609ae6ec3a82c93215a738738974dc3045e98b0d33f4acaf21822647e8a61fa2a87683b9821887e8f70c121c7d0ed4c43d43f4ed1a2be85b833cf531e46cb08432d657c5e9fa4c4298ed2543546b8bd1ea614c09a52f262498856b1e9986a8d71ce0c49b9812fa54c5e9315dc35cc705f9aa3b4f30971fa3b47a9571e439c2e91f12e1e63b4791aa3d8ae95b15b2faac96343c3d4b1)
(k 9 49 0x3d91e7a8cf3262041586317e73cd796f13946c658738ea5fc67d1f0fa34a768b396935e55c5a5e10e75ec4097f32a0f467c5b1575e4c197608d9393d4c362443caf96f15c3d4678ad61c4e476b6212eb9816e1b49517e6153958c3d4830d30f233c610b4ada58db9058c33d8b4e4d363c39c61a6e1695648d8ad31632cb69cd31e47c3a87d2e620cb196f12a2656502c5693426043e97b4f57107b1da9884884a9a66886898e1761e4768b73cc34463aee1ce998699ee19e8c85d8f330e56cb687992e62ca98795740bd4e5591ea18ead96327a3457d1671ea5f45a58b16524479ad609758ce6873b72236b89652ba5acc49bf34e564e19bb2ee2fc3c87307614ccb8bd16e62c9b8f52f23cc9a9812f61ec8c98f262694319832663dd3b02d8e7244d703097a7c87993b27a1f4bb8d73166a84d4990ed2b4db04a8c30fd55c8f0db43c344693061da5f8768f23dc23cd313b5ecdd83534a15c694d50c60dc2989a96725c2fc7e9bb05657cbe8cf0d2344bc8f75642dd1f0b75ac3465655d2365fc4b9710ea4cc0c8d113d21c7693916e4c89aae61daa988fac61da6385f8f723e36c258cf08a5ac339791da1ee4cac20fd2dc6d8b195a2644390f1844ec7baee16d39c698d11633dd6f0d7a763dc6d8d363c0aa4699618355c9d8db18e1d4b586d16e264bb90f1ee9887b89919f2dcd701791e0ac6188d1a20d4c58f726613b574d51355643e4b72721a2af8768ca11e4b97f2ee54cb9a6e6083f836cd31064c89c8ad23434d850624444d49c97a15326247b0e1a62645b0db1a43b56315f584304350fd204dc87d05d9da2aeaf8c98524b84386d932ac87689c89107a1cc1c8630be20ca9931264590ed0ed1964c8ae11f304d10c389934c5e87b2d62b43e9b11a232cb68971225b8cda663e46a95d2322ba798aeade1a2878489ee2c48b))))))))))))))))))
(br 100
(br 78
(br 104
(k 6 38 0x498565ecc68634ed5d26e6ccaf8bb30e58c768a923e2c4558a708a094d2858b1e6e4cb85d1962b4c891b18e36cd89611a6654878f315750457ca5)
(br 175
(k 6 26 0x9d8f11da5b46297912e6143f98f10254ca693514a16330cdb0cd58430cb70fd32cad8aca1e19a5e8771772766b89ab06276c3911)
(br 82
(k 6 41 0x1de1dc35c9323217c309733060ec2d89710e1648b98f2aa4dc5797b1323ccac98530e7048f96317636c30cfd18e1964488fa9a2ac334a70cd5bc4289997a2ea8d87e8d729a2fd410629e22348f95728c4ec75)
(br 81
(k 8 40 0x3b46b8f110e176c18cd0ea6148c8bb9e61ceb786bb221e2b988cace1da4c83b4cb65c27d3b1791fc2ec7b0e72243cca716d36c39d870d71dc428bd15631c7e8738f121e2f4539611565d47e95e1860c27389a9b65687ea3616d3c439d5d1062623d8bb0c20944c85d2aa31c39cf30e72342f8d72363c88d93326214cb10ad9ae61435d3b14e5cc8f96f2365ec66b1e1fa4ed410cd1ae4a87e93b073adaae8cd26217c8f9412362ecb70730f35743b87b14e464cb91b2e62647e8bf266554c50db4dc39d11)
(br 88
(k 6 33 0xaf3c4ad87d0f16c4b09732de7f42490f18646c778789ce2ec558cd1b63f404a788510f67f4c5a7631c4d47e95a062168c794d1a555dc526e19abd9111aa29a4a878b0a1963347eab21fa8f8a1)
(br 94
(k 6 43 0xaf2ee74cd19dd3a25fc9993b37a2a4118a10af20c4b8bf0ce21e4f899b0e614558812e662c4c8ed2b612cbc8bb0ea4d462c73d3b39c8f8c519622e6b898aae58c6d9411593f449911)
(br 80
(k 7 30 0x1354c4334e4aba794a9aba2ba5d50f236ac8ad30e55c30c3bc874ec30d7907b39c39c930ed2623a861ac61a63084392e19a41866ab60d339cd70ed1dc39cbb07799910246ccd13b39c9a8ed2ea2ac6586695221c3cc531756543a83fac62c6878771ae5786586192a21cb71371de30c8d98e2625d49d9570a232cc51372624eca68d738a58cbf9b343a644c793533a635850c336c4d51f1fa1ce3cd41)
(k 9 50 0xe72feae9ab09614cd19372b60ee21c259e65cc448608f336c30c60aae1aec7839d592cea683f92e7c44d5b913165cca91f1da23e7e8cdac618c59c6a8b210e3d873b2646c548534a932e114c98d531e78873ade1e2698618e72ec2dc8516d2667445fc891733cce48851961dcd598d2aa154439b126234cca91b1da29a7891f37258c59d0f13318418ae18fd27c3f4a913b2bab08b3b265787395d1ae3c5870db17e1cea98d72624dca6b221862ae6b8bf5045643cc5b8f135c5d0d31e639d110d731c43c3c5572822827e93315724c3cc6987d5ac30d6f0ef31c5d87995d2bc4dc2e94113121c3aaaa18239ced13146d750769861e26a8e715e262a686da3e1e6a08548ee1b6698988e72223bcb791b052464289a104a6089898e1743095a1b1354c68ad1023c42aa9990e36ca09562b223498963157574799870bb4cc5753b0d31848f8739821da39cf10c31da55898b1e2a62e8c729c1fa778d30d529a579773066ecad8c70e754cab91b3623b4aa879a624dc5489d9b62b23b89d8c21b66085d31e47cb18999e2bd839c870f156c7789d865ab235cc69931266ac4f9752365bc559192225846395e47cb19410d729a548799b61ce5d89894e3f48317b26634cb08a9b1a1ce87873aae1a635861ae617316d670d71dc31861b0a19cb18ed1520f63ccdb0c32ec4c4ad0ed46c35c5d0f15043467798e2624184fa32186558ca8f1644428e2a221cea692a15d112778531ae17c3296d3e2714e49b91da2ba4a99114e2aa5489bae6464276aeac2262ba8bf93b2aa4dd591372b2555950632a6c38ba84a8af1d529d331ae6548d98f0c218c2585d62c2b26bab614e1fc9bb321ae18c538c32de46c608b71e2b1871cbf2142a460a1e1a15746b9673465bc6a9610c2654ad987096464f89592daa68584a755c11a3d89f21e37e53b0610f2a4ab0ef10a5686b8a734a2a4ab97534c464408592ec31d1f22236ccd))))))))
(br 82
(k 9 36 0x17e3c42c8ef0ef564ad95f1423cc998b1ace1b6619771592644991f15f35c2fcf50a7126c587898a1e22ae4ecfd26e62c798d525c29c6689bab25b43e8f323e3149891a135314568bf1e65bc9b9461373f4878d76144dc2a898aea334b78ef1e61eca915303e98629d5719e26aba86da6e4cc4c4a90f124c518669ae1fa6387797a0fd1e22a98a47c9f066aea19a9d8ad2543d44d53b19a4c436d6d35643c99854cd73063d453ad610a28c4ed835ec5e4553ca3bc54d670bdada1d816d3362c4dc5b4989375c5630fd47c3f5851350f535ca90d52ce2642c87d2ec3bc9a9752544d4a11535bc79b1a1593348d9b731e4c4519373625d4c597b0f12548c98518a6acb78ad15247c7990f2cc2ae9a95f14e43ccb09d8cf2ec878972da2f45185196647cc596f3621ae549852325dc6a8ef5041e24ec6299e25cbc878ace4641d8a935624c5d4bf1de4cc3bcd59862a68f8bab0a262659771aa02d26a58c335530ee788c518e30cd70fd2842c631cdb2645bcba9bd2222a44b9ab19657cd899d23ec58ba8f5346634568a330a62d411e6c88638a0ab626eac95e2ca15eb69a219a4ec3cd332ac3348d9712e65b4a997711224cc888d176444658750b656c6295714657c8f82d3d22f4619351a235ca089bac6aa88d8cd0ad56c504af31619a558990b22fc8c91f176284659591e658cd48a70f22f458c951b63154d)
(br 81
(k 9 43 0x19a574788abb220a74cd8b100a6ac1898ad26143f5790cb2bab383d5352ec6c462d352325991111b1ea5b8738f60f54d56f0673ccba88f9351e6aa8a989a887aee608561fa1ae60ac22324287a8d71e4266668c1232bd88f88f9da35cc317b17b23666a9a1ae6387e85e9824986093207f3347e8f11321e4d499102b5341da3cb0e464125591262dc45c5b9ae1da658f521e5d4af11b0679ea17666aae4645b98b2ba3cc39d550592648f83c55d2363f4af30a236a689895d5ec6188d98e19a165610cd36d8d0ed2fd9f306714ac8f50e738ac38a9b221663387eaf23c6c79610c32bc3c5ad1695943f832aea19a3f45d2221fa4c94d2361ce4ecb70f1614ae8738b35ec35c7b12631c8c8db17a4f8aa8ed1e2534619560a70f555d3b2f6614998e72de588768fd2c2554738c70aa3cc5e9191422ae598a717e36d4111f0fd1e2658d71dc1fa57a6e1da6886b9332624d4b78b30ba5ec9b8d110a6283327a9ae3b46793129a1ae315870f31dac689d8db5ec3f47b1821b63b427c29cbf2c21fd3b33436c8528223e3b4bd26e5485b53115b4ec4ed3514e1ce99873aee2763d89da322329b8b3098a6a5b48caae22d0f662c4baa655d7510f182588678989cec387a8ba2ae5b46daf631c33c9b99a3142bcd12b43cc5498709e584d09a90e22641690f3a26b4b78b713b3443b4f12ea2b42367698629a26a9d8795945ec6b0cd27c2dc7726e39c334c12b21d435d5d0ba26a6291917a50495)
(br 79
(br 87
(k 7 33 0x2624ecf09591621627398709e46c6b95b1e23d4334ac96953446c8713b62c2b246cef1ea5349897a232678789561de554589a130e6443b91b11a654b08871fa3d46797163429a3d4cd2a43345f0cf1824c8bb94d3b42622cccd1126184dd555d427640867962628208b11122ccbc91135a21ccf9c72e632cc88f522e594618ed2ea5356d0ef1375345b4d52b45649318f43c534ada821da6391f)
(br 98
(k 2 2 0x24cba8d7)
(br 175
(k 6 28 0xf562c2317e4dc2b96d26a19a5485991b0bb1b6359860db61c970c361461c8db1e236c18b6aa6186bc88daaa1ec5b87f0f52d272d750cf3065e8669751fabb89dab619a6389319615926a7a9ae2ea8791f)
(br 85
(k 6 24 0x2d2564b69191e25744388d9da1b6e189734a1594dd970f62ee6589bb064d431d551551aa9989d95d1dac390f0f5504334bd1355344a91f)
(br 84
(k 7 36 0x5e4389ea46ca985fa62704b68ef13569432d8b2d66b45a5552662dc5e9772b62ea6b8630ba0993d4ad88111a15c3387b25c8794123e6146383d9da1b66783c8ed2ec7886782e99a588b68b4b1aa684d4a110e4ec9890a1623b893)
(k 9 50 0xc31ea5faae5a48795d37a1fc539ad3ca68c388851e23bcba8cf0f167c5dd3b1755941de669530ed3f43fa6e17620c5f0cd56c4cd1915361c2fcc70659ea6d8e70c135c3bc599370ef4ec418cb0fe68cad87e97619ac3860a6a1c4574db21e39c6b8c72843c5790bf30e4dcaa8e72a632cb704cd7730e29c8891b2765e4d19170c14d4650d7124125370be43c6397a3323bc6a93519e2626d8639ae1ae73821cc12f43b57930632cd690f65c3f43b5311e24c8668d50db4dc679ad0db54cb98599da1dee99610c14d426e669532141869ab861fa67d751535dc54c5dad619a2f866b4a0f53bcbd23230e5b9830bb2765ace29831ea6943b9790e24d4539872321fc299994cc36c3b4cd266cb88cab61e26b89d8c61824c8e75fcc284ecef26e20c60cb72ae2ea5f8b098635c2ea33b2e26eae87126a31c4c8db14e464878e71964082fe5c459ad609e4ec3faf667c8d99a36c7a90f26a0c136d871ae236ad89b8be39c6586362c1aa6191b18e5742048526235c7892e26a36d1f0fd0aeb0673c99877b0e67cba957326444cd0be1c4878cb0bf25c2fc8c9b626a8f8c763c61c55cf12c22854113519a5e41826d8ef4ec6a85f08346c4b9310cb1fca08e711a2dc8f8bd30a31cad0d6a6621c5e9591864dc6da9a1fa11b4ec43cb72662ecab99a534354c71ae3d88d8a726e26e339872ea33c568bb2ae0fe8c85d30a0ce3c45e8bf106ae85db0621c2cc398671ec8783d933534389350ee0ef3342d8b715330c5698239c1acd714d47c6d8c72824a8738f124c36c598c112e354d691f0db4dc4655b0cd04e5c5691352dc39cbb1191fa5086687d2da3d8669ad1b65381fc779933357b0679e2a68ac95329a3c58b0fd50463866a1e24c4a911196614b1))))))
(br 85
(k 8 31 0x1fa3d4d30f22242be534999ea548789825543347eada0b11e4810b125c34cd10d5162565830cb1aa1da608f10e22c468aee1fa3c49994e19a3d499860ac231cb98d12f43c4c50f119a1e24a95a0d30c3664f52ba5dc628f31a2b283d5312ba3bc688d559c54c608a946c284548f11829d86d82fc98ad27a85b0db5b432c6aaee6944dd9918a5ac5ad670a74cc3d48927626e68b1e1ea4dc878971693bd8705f8b72a41b66692a1b65d88918e29c9a91f2ba344830f3152308788fd0fd3d4990d3262498789552da0f4c39110c21da60899aba2f45b9590a92761e4c991130e574639593348f90f2bc27634c8f9551da31cb79735a4ae99e2d24ec3f4f5504282a98bf9535643356d1535accb876aee2d2af87eb522be335831412b454c6782b90e498aaa6631575)
(br 80
(k 9 58 0xdc8baa620f6bb8992f217e6086310a174c79b334639c658d72361b6ae9630cd3cc2a446c5f98636c6b87f4ec1ed7f0c319a4dc9d91b10ac58669770fe3d4b193b16c32c668c21965e8334f360c4dc58d3b26a6b48d9661571de1aaae90f1ce34cb35ec644aa89dac6e5839c7b2be2fcbb0cd16663830d3113b3d46b8f325c30c7795d3225bc3896322239c6997b26617430c7b0d32cc1cd830f525c25c610bf234638f31320a46a95a12a2aa4396e23266ca98e71b6678a99750574c43d4fd6142c65bc6b8892d22c68d99a4cd4d0db19ac3821ccd2d28f82d8ef0cf4ec9a9191ce1ce7e95d0fd36c33436ca91fc4d5850871b63f57913207134c678b30f64643f9792e6338338ea11a17e668c22625754d0631ce9981b6a98bb335870e711b3bccbaee25c3f51f0ef31c3f4811963cca7555e5574e385f0c62b640876ac664c56c0916362c354ad1326cc5748938a7442c6bbae21c43a87f04646c7e83d412194154e70752aa988c194e3deb7866963754b99791336b4658f512e43cc88d31332622c6aea9a0ed1fa669761a66b8a6b0a1ea9a899aea61c8f8cf18e2dcaf0a70cd1fcaf8d518217ccf95b0a721c4b8d715510e2ba5a54d07b2a4b189dae235cc38a71ce5781eccd0a9114a98d732e234b195f0ac4d51f0d732c4c49a99e15e5d8b720c3063bc7695226aba9771aa1ecaa8c71e647c1492610e2bc598b7126234768a91e63bc3f86092e1ea4a94d1dc35c0aead8db3d43f53b262a085f87793b23615e999311b635caf879ac65346085f8c3574665570555d436ca990a2aa8c8b7a1e31ccd23e1c49a8771ce32cf28b712e24d59053aa65348787d18e3f4798bb16e24c7397923e2fcc295b19633c9d8d72323549a9412c42f4c5)
(br 84
(k 9 40 0x35ace1a2568db1353f4af87a8fa2ec79858c8d4ec3d5770fd1843f47f0ad31c9987a94126e768798cb2042e8cf065aa65b4ad8791b66b82ec3e90e55cd293535e2646b97a0f557c5bca71dec387a8c68b71e22ec8c96d2e6618d730a6e4d295b2be4d4998f31daba8344f52d23b4b389a9fa43c9daf60cb30c588f51ae598588d11ae3bc7a8c30be1ec9b9870f24cc8f8cb1a64c4af0f526235c4c95f372162998bd12a1b69ba9a1da345550bf08da7633e998f52da3f40387f39e7785d1b633c6b82346b19e798678de8f6578468d72059b3763323c85b39a774de9ad15759c5557534e3f48b8452322045b9733a63d46791b2cc266356a99de5b56f0bd96636c5b9732d63cc2db063863cccc9172de5d49b9bd3065dc5791b17ac5867b4611a5887791b3463cc579a60f68789986d96d5a4b1a9a2aa54ca68d33066b45e96d23635d5f1552623bc8796b2362f81f56d05bad257d3b21e3f55b10f12a3f46987f2b414e2dc8d16266c8d9992da35c34d8f1b620c5795f1fac385d47b1b66391f3342cc15c8712a10e56878a9a11a589192be4d4878c12ae3f4930971e21b63d8b10fd24c9b8ad23e5dcb785d12a214c5)
(br 104
(k 4 9 0x35c952a61ec4194d34a57c9b8a7)
(br 98
(k 6 28 0x5695d39c6b95e58c6784f34615cb793726232c5391f1e643c1e6b3a9a15e2fc58aee6545e85b2ea0c34ec779ad01215cab91b06a2f4ba9732f216cb595f17e5bca98cb1a6ac9550ba2549a8db)
(br 170
(k 9 57 0x23229c4aa761ec5d9cb3e2814ac85b0ae6e4575990ef20c59cbd13364423489376332a9877b3e1346acb719946c8c8ccae60a73bd750a764ccd0bf55c29c710bb33c304a99a61752f5bd1cf58c5849708d9991821cc3f9de638b38be35c5ec71caf326798578b49de304b1aca0ccbd64cc951822bcb998b2da67c8b88719e17e5e97119d6543f879906194c7a152225e48c9933961dab19dd0e235cab9750be6f469ad61992ba5a4678a9ada694255330fe64cba898b5a5ccb3861ac62a6699610b71342548d999096584cf98e12a6b9192ae66b1a1cb3bcb199926e2e8396cc8d326e12c599ab0fe0a43097307621cc997519e0ac5e9de3b4639192ae6f46b85d0b435c45046ca72763b4309730fe174ba98f31673c679de58cab9831a63cc73b2e0cf1a62622b99a42855cd68d69772bc8d2ca46cba95d2042bc608579aead83bd5d2ea3a8ab9630ef0c4dea9a0ed3355f0ed1dc3b4cb15347c565351b618635c990ac9ce49941)
(br 186
(k 7 26 0x2f4498c10932b434c970f563c3046d9d52544dc5b8c217ab086d98e10eae9191e631654ccd0cd2dec3873aee12a334ed18b1969989a87a8bd0ca29cfd614334bf099aa64d47698b5ec3f4a999f2de1ec418f319ab387687ea6a1d4d59673065dc7996926625d7f0739fa176ac95e19a30c57ab615b334bd8db12e1d45fabe1b6334d7)
(br 175
(k 7 42 0x29a599ad0b664cce85906a17cbf8abb060e2ac85717624c3d48314d19ad29a10cd3b46ad610ef65c2b5670cd5c4119530f525c564b39322ce21cbf19746c254810cd26ab68264699fa6d8b38cd63c2363b4cd2f4c385753b33c2fc67cad2ce36cc1ab6186254acb0a2ba4d5791ab32c5751f21e0f54ecd7)
(br 74
(k 9 40 0x5f94d1a6096619110ad304ab8cf21e64cca8572c62c6b984dccd35a5ecb389ba9a3cd591370e730c16c8354c3a8698bb16e0fe9d95314e6948c9111ec4ec5fab61ea4c83d8f32363c4c71b61591666694d14d29c350b31de1de19cc12f4334699630fa33cd595b18e67c6d9191cec78b39ae2ae3c4ed1350d35351f0768b7334778c10e635ca682dd4d6ac8d8db232bf8538db1f746c2d8cf35639cc78b4a664ec2591f35e4d4d298311918eab8d79ae1d47690f65c55c5b829cd354c9b85397636c738ed276465870d31832a6609631e63b4c391f0be46c679651ce564879355843bc7698b29a29a1acc586339e59cd69b92ae7157b1332f45ed771537443b4f30d72f6ac8c39636545351b11133c4dd610bb2fc6351f19d6942665ed594ec60c9926a39c6d9196440ef2dccd1a64ecb198b1321c4878c1077966438bb1b656488993232428788d725c2a6b38ba1821ce618ee30630493076ad26354109a9ea30cb1073ace50585)
(k 9 42 0x2d62823f55759c9998318f4ec2c461ab61fa418439da21e2c57f2321a69a8b795b6ac354c70ef4dc43c9d95e1dec38788fd0f61ea5896f0fe264ca97f23eb18579675ec39c77b4a10e2bc778c20af304bf0bf15e31c6994e0870b32c4f12c64ed85076b22182738cf15e56cc19772d26142e8c721eb085f85685b4f1354af1061ecc78cf26a4c55d0ae9de9d8c32c21665d859ae22a6bb89db3e68c4ec830a76141d99b0b60d4b996b2f21842b90f0b355c5f9fa174cb8cb10a46c8f95b39658c639311373d467ab209357429c24c870cb17ccb9cb5644dcb70cf174e187aa821a6c7877afe056bd87a88a31c8796323e3b45f97a0fe59c568810a733c76a9a0ea3047a87f07a6549885b0be46c6995d2325842e8992b209a5f8cf17a6b8438b13cc17e4b8c30c329c9b88530e63c878d72626d81a65847b176ae91b2c633c879113265cc2f8631da5a42f43bd5d26663cc196137a2bc5d99515d4ecac9991fa4dca715711b2d674d53266304585590e612c2b90f0522288d86791a2ec57853a764cd870b787f3bc20cac98f2bd770789692eeb88f515e588788b32043bc9d95a68c4dc46cef1694ccc714d2768c8bb95939e64cc58c316243cc396d1a60b476b3e0fe6d8aea3e0ef574c7877a9a34d670f51e25747690a0b2664cf98b2326848791b22e6a8ae9e656c3ccc994d35ccd))))))))))))))
(br 78
(br 115
(br 66
(k 6 39 0x2ba344139cb1fa1e4238a30ca6144f89911e3e4d59af08a18477887362634448b131e2b4a08ed29a2dc3e8f10ea2846990f2de4f488883)
(br 87
(k 9 65 0x3d91a654c38411de0b22283d15514407c5f08118c3f44704e60ceb87311e166499cb1fb6ac7885521e2aa4a825b8a2f2e189d95b4dc56db113b3542542ec2932a6dcd88ef3864dceb8632e6c483f559644354970499951ad9316730e4dc231591794e4d899117e164f38fd12611cc49930aa1c4b98ef21e3f82595526e0ac499893066ac8b97336e6bcd89bd62c574ad95536e5f4c89ed5843c5811951d43381bd3b2b408a1bd593265843f84304643c9f0ca11a418788fa13e3c42a87b2b22b4610aeab67c8788fd5bc4cc9b96753430c9d8d76145649904b04b2043d90f0d31846a8652f4a08ed0f117e5743389cb2232a3d8930b22b4a6983132688574bf27227d8d08d12a6ac498732dc4e435c8d2c4574ac935312504bd8b31de5bca69370bd4ec618811f29e8ad8adaba6c48787335609cc18bd1a2154128673166442b4fd13e2dc345a530e11a4c8acb8e184788953863b49e8aa9aa634588b392664c4ed371595cc554f3302534b7afe1755644c9ab3961a6204d12242f43d97f27a2245694d0c21d42a8511da3e4a098d1426c47890f06b3c261cc68ed1f21643a9b12822b4d129c2eeadb1e1a63bc9d90e07b3bc2a86314e5bc768aca6e51911)
(br 160
(k 3 3 0x1e2539fa35443cd3)
(br 199
(k 6 34 0x2ce4f4369790c25fcb09df2a6316c484140625c4e4b110f19c4a9a7362284f99cf36e70cc6993166464c198729a2b6c09753226cc27cdb)
(br 185
(k 6 38 0x1a2b68b698a1fa4c8870d23bc3d9113aa6ac8c87e8c55d44e4650c52845b4b709c97b5647916d614344a312a64cb798b15926eae8f0a9a266b38ad0db6bc305791350f27c8d5b021a27689cb125dc5d8bbb1a6c4f98f1)
(br 183
(k 7 53 0xb34163bce788b31615434c950ca6bc448753f62042d99307b29cbb8ad9a274cdb9ef10e2cea98a696e26aaa9b30e265cd399505a2c45698930a4445198d1e272cf98aea7a0c5564bf9895d45d5610916ac314bb0991f4d88f91da19cc8981)
(br 86
(k 6 29 0x2fe3449caae464779772765f4d88bb30cc09370d121e51878b0a18c4189319f34c3b91117d4f44b87f3062545fcd513e184c394d)
(br 83
(k 6 39 0x4e45f99b5fd570fa464288a130a1462fc5726e2fef59cb2ba3042798d30ccb88bb123ccc58873626046999311e2ec3150f13e61c28c62b0620c3f88b29a3c49e897)
(br 65
(k 7 50 0x13b69cac8911026cc3f9b106f0c2c085e9461ccca9f31f336c124650be232bd8453564dc3a9752fc59d611ab6442c8890d72644a87b0b611c788550b6aea6446d93e2ce9e84f89935e4ec2bb0e1a24586315d1a219c229cb39a2c4d29813ce7784f9261ae5084f92e1ae3e8b0a9a44435d9315d54c4d50f0d51e47e8ed)
(br 195
(k 7 30 0x314598e59a262897126162698f305b2dc4ec910d3284d589db624644d4498c51e25d8b30990c25848b89d91e518cf90f344d3856d6d0d56058913b6344ecadaee2eac58bf8232b23c59102b1ccd709f22c6c46319f5ec55d531de3b47e94d)
(br 169
(k 5 21 0x1b656c9e8ad9ae1825b4fd31a3b4c499310f3c430dcb18b4dc6a82b13e6acbb87f1a63bcd894d)
(br 166
(k 3 4 0x2da6b9672f656d5d)
(br 200
(k 8 41 0x55c30c8f2aa10ecb88b1a361416628cc310ebe8e18bf17c245b10871664b887976326d38fbb061ae4f9374e43f43e4689353a669ceab9eca8f30b6a72788458db2fe5b8689551dc4dc6b9a62da1667e9b133ef389b858976499110b6b325fcaa8d32b2bc82f53b1845e99d30c488ef332154888ed1e6834e89e94227543b89310e28c599833ce1844b9c930a734698f91fa5084ec779a244834c2dcd72f5810fd1864a87e9555d434434d5563459cbdb1213b5b4d53964f4c59ab)
(br 79
(k 6 25 0x4793b17f22c23c399b630613236d5b28c28d930db21c28c5f9622ae354bb0d71e43c5850ce13b3049704a9ae28cbd0bf5ec4ecb317f62c72cef15d4dc564fd1810f6498ed21e2249e917)
(br 75
(k 6 33 0xdb1f55b30622c7693d0da16c6a85f1124444683f1321045e8610ba2dc30c5b8f61b67e85b8f227603c6b1e61a24988715901e30cbb0b086b2f42d8fe0fe3b86313d34c77917)
(br 60
(k 6 39 0x4697f2ae3e4b687105e1643981b07f0ec1fc5089616eb08f10b762c3e8d3035ab25989db0626e55c38aea18c5e4bf98b35634c930ee174879b10d73544ed850ce64cc093d08d2c43146a8bf2ec888a310e184448ed)
(br 193
(k 6 27 0xce2c4ab8d156ccb8874e4d899b232146244bf8bb33e9d8cb9592769e8adaea18c574b69a6276c58ddb26166bd8ab99f60465cdb13b5f4778ed39645c9b8fd)
(br 186
(k 7 36 0xbf96d4cc5f87f12a0fe5e8751622ae439ab23234ced87311e45cd722264c4d58b0be97735d550bb982392ad8c213d36c4987b65c21e804d728c2daabb961422fd371cb142c286bb1a26abc847b121825dc3890f1a6664d198d2aad88588c51a617cc48612f278828d5922c1ec698c52cc34c891373bc7e8ed)
(br 196
(k 7 50 0xef1fc4988b146194bf9113725f87b12a2dabe8aab2e1863989db962aa119c736637ac58553ce45c4cd351bd6542d90f1552766d86ac8d142ea89c9122aae989d8a32ec43cb30c62ceb089aa323f443cf109169428c8709daba3c48bb0a2b6eb9931a62c4db8aeaf62c2c08789da4dc3393d)
(br 194
(k 7 31 0x26e5fcb39cf1162ceb0878ba61a6149b33723f434c7e9b61b635d8b15b21c4ec998d365c34c61176272878788b6276e885f8d510ebb86a9261767c8ac96628c2b2cf8beaba1ae879cf3e633e4989b8ce1d44a9ab34262ce59d12c236cd11776bc574be88d6c40d76e56764c266adb2a1a2c68ed)
(k 9 45 0x8d03b0d65757d2322dac686311717a3f8be96e3bc4887997f2720ce4388a0b236ced1aa1ae5d85b8a3142878ae8c516e3547d08f176c9843899afa1fc5bb4607f5fdd708d224888be89a88a4ec7715b0ef26e4cd9f6ac4ecbb8d5afe3982ec4ec6b59c3b8159464dcb309d96730c6ad7f2ae56c5d85da1e18c244b713945c3b87f0ba3549baf617e17e6d8a13f4356488c217d12c5757f0ea18c2a8bb0ce64c458d5ac26345744086d1a423dd71461948886a8ee2fa3088910e3e4688ed255673d656c5f4bfb4645ceb97b0ce17e56c4b1c11d4d79d315b2ceb09f70c369c5b5d117b1843bc890fa71c315773e64445ddab0fd1aebc90f0479165b8d592a3b43185f8a336c5e4f31aa64d9705753b35c3bcd10c61a2458890db69467d7b32617735cb707f314768671fa4dce490f6c417ebf86711e6ac5dcd59de24421cf31bb64c2fd7b0d56343085b21e1f443cbb0c61542fcb722210e3b8458e62f8be86d8bd9229d85185e1dc5985b0c664c778952c243dcb0b7146266598611de4dc7688b3ae2b2489d31995e4328b69f22662e8630bf17c1dcbb1397cc3f4873261fa564a10fd1fc5ecf309159c30dd50688fd55d8d15b6ac0d14e462b3e3f43f8f326e3bd770d12244edb1167584304950ef3559506bab22b29a93734c36c1b634d5928430c5986d96e34c8c9ae12a23219d5d1665f49cb1a1ae34c5b9396c42fca30d72ed81051a722dc779e217a15d56c9d9ae9e81fd6d16e234cb88731a464d89611762b28789c902344bd9931424445649a8a15e49e8fd13934c4ecef1396acb10d1b1a5fcca9993be73ce98991862042f87b0219766286335e254328d10de2662da629162b6e582d8c31ace38ac8ce176d888787f21c314d310f2da2786bb020de59823a6e186478fd1da3bc3999324c3bcbf85983bd3b4cd671a645ccb8fd2ee2c58b)))))))))))))))))))))
(br 96
(br 73
(k 9 63 0x1664f42455f32e2643e8a50a234478d3905e1ae238450414ccfb84f95719c27cbb0d11cc2be1150e9d534e6ad6d7741e82786f25ceb8cf95f58c705b90415dc8b84306d13d0de7c8432fc272b6a3e2769b86b95756c124c509cb1a754d891f1764ccbbb2a1972fc789461aa63828cd72dc30c950951462fc6a91712e508788c60b61bc2184f23e1ae4a9a61762fcd88711aa31c8d8a30fa45c319192c44286a8f913e25c2091718a1a48f8a30c52356115b15b59d530b11f2bc86b8c716646c5f91f11a4e5590b107a2547893d2a6284a90f708f5ac30cf117e5648713716d4ec8b2221467687b8491d527c8884d2ba1a410497086154438a9142254bc91f11656ca986310a3148b8b72b234d5505d8ab9f23c45b9ae2b6a987c98e2b6b08970a12f44cd551da13c4591126e28cacaea359ae8c81b3ee064de9b933e69cf19951a20bc1f88c85a7ac9c8f1042114bb8b12b63164b84313231c4645115f34c4f43d0551e2548c50d728c574a11611a44f4410f95f42ae47b2e32a4a8bf8fa272105790c60a327c3788e2144ec5e90e2aeba8adaa60bd4ec4b97f3c64e55509e2728f87ca2e22c9b9332363b58f0a10de25c999790820bcb187cac211c339752a65dc8f84312a0fa62837aaa21c3e4d30d35640d91b26e18c518b709e4447688b18e3b89e9631468787b8f11624643387d2be09aaa82f0ee31c508950a225c2391f1575d431d530f713c345590c64dc8891721e3b4830618f735d310ed2b4558fd)
(br 86
(k 6 28 0x1423c47697d3b4af8a303a5749c84aaa6439190cd3bc3b49aab62224b89ab422623b53b0cd2cc3348308ca6a148778e22be638bf9f2262319332ee16d4e4d10ed1dc3086992219a428c5)
(br 85
(k 7 31 0xf75743387ba661aaac9930cd1dec0866b061de34861af21de5b8ae9b6166428a30ed61ccb85992e1b6be9952621dc538fd0a70af986779a62664f50f0f947c3c49993d5d44dcb111b2ba4f4cb0779aa344c7051ab26549d8f127a5d4348c73024d4e591f1f25cc9b91714254c6d8cb4e4334c5)
(br 81
(k 8 34 0x584789b116159c6d84c4ef17aae8668beaba2889bb4a29c7b98713160c1bc9aafe1a2ca865b020de8d89908f4ec4a8658ea2623b46db1e1b655d7915347c37e7793b1b632d390ef2cc344770f12769e85996e2c4276234f72b654cd70db314276688cb2fc0d69d9770561b6ae98116211c8b9371165e43b8a117a1f43791b0c62545b91f16654c768379864645396f2e67c83e46d9ae30c3f4a12de6382dcd70db254879552b217a7788318e584bd8fd17e224b78a70cd3b575)
(br 83
(k 6 36 0x2ee4dc3c53127632eba8a10d2276ae9790ea1b43897d0c22dc3191717e2769c85b9a61e245877a7a14234d630ac9862f5610d32324cc9115926434cc70ed63c45d3512e1dc4191f1fa32c628f9)
(br 80
(k 8 38 0x15b1b6254244b717f6645f8b19fa0bf4ec8b1192342353115f0dab785ad576541bc7e8922ea6289ab7227acb9331de27626a7baaa1b688898aa62aa8789cae606a8de1de229662fc9c86d5dc36c630db31c18cad89891e3c4830479ae3f4788b717e5d8669753b467c6b8ed2ce4e47793b1aa3147c95d11b24478af21de54c9b8d721e4e4ad86317616e6d88318a22d5916f27a124418ed1fa63c598bf2be56477afa06b16656c4f48b30cb18ed08b2fc30c7697621e9c8632fa2547e84198e3383a99635658cbd9593ba15c248c51522249b95516e54c56477afe4ccca9171165cc8895b1da32c5f90f1fa63c3158325c43c488970912dc598fd2e65bcbe9772663b8618be8f91da55d5f0d366c5f85f92e3bc235312222c6a98aa9630ed55d6f1395cc32d770cd08656c670ef20c58d0f1331ee36c22d0f56426e698ee438988bd2ee714b585112257c769632a6564564d52f631466a3e0db21c85)
(br 186
(k 7 31 0x334988d334225cbe9cd1621448c9a52be4e4b09370988cd26677ab26c44e5630ef2dc32cbb15912e34cb30cd6045746dafe12a3353d078986ad830cd31b43b5770c331c3b8ae9551e21dcac9172ae4c49997f17e6b88898a1792ae6946759512e54c25561302064629ae2b69998b0d76342557f10a3b4b988b2f65bcf9)
(br 99
(k 6 29 0x796b2725643a9673564f46191908656c3dcad97e3bc988d12224dca997312e3f45b84b94a31465876a662143196f)
(br 74
(k 7 32 0xef1a625c5f8699661ae3e9172fe6346d8bb0913e47886d96e1195753d0d356c34c6a9121815849a8aa0ea548778f12c417e779161773356f0bf1e23e51f0ef54c878cca621f2629110c31625dca991b2f619c5987313e60c629875643027c8f71e24c48c8da2b2244789312ee54c998ee1e2428fd)
(br 68
(k 7 32 0x4f45753d2ae6a99a4c4488651da32c7e8779a62dadc80e8fa0f42fca911b0cd574688ed2c2a98b093333287868822aa65842506693d27c3991b09f1669d9311fa2a87e8309165b8689611fa45cbd89127a60ccfb2a1aa5d898a3e0ef5fc1e90f17e2dca98cb32a3f4b1ab21ee21c990f156c3b4db0910d53dc36ca921e27c698bb554244770c31da2b26892e2aa574850ed1b62ec658f11a62a49e95322e1f539)
(br 79
(k 9 46 0x1b60db4d4479863bc318789162baac8998561ee8d85f90e26a548851b12c45e842ab6152b0877b0e1b6c783c4c35dca98b08ef3b43b5730bf3f436c328bd1ae3bcae9960cd1de3e4a9b1a17a36c7caba1967e91708d5848308c8db08e45cd71de2dc5d8b69f22145e8551fa266658c20f720c768fd1325ac788ef11612e23cc31bc2f6ab89b93b08a5f55d18a2642389710a5e45d8cb1625647e96609735c6288d1e266c3c5331622dc598cb4e4334ae8ef4445f4c688b0e22ecc18db3764d4e998b166654c98a910a45c7e95332e6c456ccb4f4234d73dcc38613f674c5ed8323612c208bf22e6e42f48317613c5897910e2943198f2e625cc999713222c5497d18a4e4b087b82b32e6d87790a4443e55b1963b4a98fd57c54cae8fd1aa4e47c8b9aee334ac8b747c35cd88470b33c42948310e47ca986522e264bb8cb16e554549331de4c4768ee2ae4e50f0bcaae65cad9c312e1a456db913d2949b9171525ccaf9612fa60c308631162b6ca86aab247c20c5f91b2ba2dcdb0b32ec60c4f4db4e4658fd1da1de8886b95f2ee2dc8b84723e3b8b695d4c581)
(br 101
(k 5 20 0x10e768f11b646c4199f13325caf9390521a6b18989396043c53d13213333461aba1da4c5791661dc6b8c5)
(br 65
(k 7 38 0x7b9ae5f8cd1616c4be8ef1d55741bc610bb4cc294a90f921c23c5508f61c23c471e21f42ae2b966026a76b18ef26435c3b4d51525749eb0217e334ae89118c355111375cc1ae7caf216d1ae9d8cd1da3bc549970ed1b478aee14a3a8238a525c3e4850ee43c8b9310368f135c4b84711a1b67b888a623348b9622ae65cb1a3e0e23bc8f8ed2f42ba4c4ad97e35c56cf954c2cc574f711647ca99951b6ac84cccd32eb78fd)
(br 143
(k 5 23 0x9735c9c97e65c2a8bd30634c354f10abb065987c9a25cc2b2abac662c43cb731e5ec6696718a5bca98fd)
(br 126
(k 2 1 0x314db)
(br 88
(k 6 29 0x1b6b1b825e45e9332321f4bb96b2b67c8d50c31667b88b8561e2d597309762c88859a7a3bc2fec0ab22665b86baa618c4290f116334b7931)
(k 9 40 0x5282d0d34d4618c50fa1a6778abafe1dac38750b69aec08528c61163b4910c54dc3dc9bade1de878f109118f334aaab613936c77aa61de3b9bb0d72a63353d02d933222554bb0bf25d5d0619de0fa7c8db1ee5f498877aaa5b87b87797eb9830d3d122276778ed07799aaa822a7226eb997d12e1dc879663022e65757d1da5549908d14a428de2fc5293505a12cd08ab9761f48c91b16d64c555d303eb1ed19a70bb13c8b8991351aeb586d8561f2c18b1b621f2b787790a186ae8768ee1de5b8b18abade9b82455d4f430ca995d14431e26e5faaec0836d5d3023b55b0bf5cc870c32761866b97b096094be90f2fe5bc428db16f58c3bced26e1de4b8aea622724c8a51392a455d811315cc3b55b0ef18cbd1392ae78c4e4f2b82056489b12f608ca7ad8ac665cbe8c797d183575810d71b63b8488c63a204ac09321225286698a19ab788516d54c4dd7317b56c4e50f57c5fcaa8ae9de4e45ed0f2fa306af95b0c209e4ccbb0bf4d41a45d90a1e2c08768e25bc3355326e18c629970eebb86186d94a22c489110d362cbf9870d52cc6c55313d5ac30d7b2622624e4bd0d50829986aade262b98ed1b11b94c4c088b1de3b4b996f222be83e58127254c3e9551e2ad8d888a0821dd7716d1da24827aadb024c8488d318c4e4e0a1e262628da17e152378afa6a54c54c20ace1e2f499d10a1e28d86ab46294b982d2b64443c55d0c35dc30d6f06d70423cbd18a3e459af21862767782648d116ae8db0c1aaaaf86d90a1f45d9870d725c8b85e8253e4276ae96e11a57d3d17754c30d731332ceb789ca1e1ae36c699172ee3b89e8ed56c62ac21a5774689991ae584bc9552fe17a9c8b5ae61a6a988d8f721c3bd7d0ee12c3555714a1865d9172b6214e19630fa5dc878c512e36d59)))))))))))))))))
(br 98
(br 76
(k 7 44 0x1391ae2f6618db1f232a3e55b0d31f26ad6b1392f6bf8468d57542d851b165cca986dcc329c5f5570a31c53e45d03da764c46f0f30414e56306ba728f835d390d52349f0591222887989160c1e66bb0e05730c8b0aa43c3bcfd1671b6398632321dc5986d96e122af87c8289ae3547d0be9ae5489c8d70d73e4a5052ab23bcae9610e62348b8571aa2dc5995b23247c1a95525c3cc7c95a186558519315bc3bccb13153442911)
(br 66
(k 4 11 0x34caaaba3bc2f88b13e3c4b199a54c5b8db)
(br 126
(k 6 30 0x1592a66acaf95b362694b08c4a76284ba93730645c294bf0a528c2ac9f0d361c4985b97a17c5798f2de4ccbb91923e174638ef)
(br 94
(k 6 42 0x5fa76ac8fe5644c46f11e63caf81f1f23564a91f30e31cb09532eaae9830f927c1ec9d9395e43197336228c8786895625c548b305929c1c4810ba29454d63096276ab8b6ab62ec6d88b2224646594d)
(br 176
(k 7 34 0x174beaa655d6d0f35ec2097332e7245985512a5ac4f91b16e3541fd551de09aac87cb12144638ae99a2ea4e44695956c5f40f4a9654334b68c4a6ac38ab0c33124dce28d5122794b689dab65646895e0cd3cccb0db0af1f4971392b6af8acade4448794d)
(br 109
(k 7 54 0xd08f24c42188b36e7f4bc99d23659d571a6164249e11c95f48b9d734e1aec7898b1674cc49833562dc4e55b16d654cb8148552b4d89a526e61c168d109cab629cc19d32be34ccbac618c2b4ad95f2ba9d89892a32c3e854ba22fa288a99aa2723cc9f15d10429454995554655591633346254d189444878ab)
(br 172
(k 6 26 0x5fc258d70d75dcb786aaa628c3bd750d758c3558332a3324e4a50cd29c2fe77af21e65757d16365c8f89cab61de4f8a98d319a2bc4d599272534538ab14632c9897d3ca4689ba2e186af95723225c8d911)
(br 85
(k 4 10 0x4c4c30a733468879aee28c9c95f0a34ec4f8f9)
(br 175
(k 5 19 0x4a8f910f5b42944f97e1044597b15a13c2a8ef18e5349b89d99a2cc4ec6aaaa32cb7911)
(br 81
(k 7 38 0x27679b3e7caae124bc8af30e1e43d88f8fa6ccc98798fe1448b8cd15b54c2a91b35c1a24691769433a7c92a236344c70289ae4643eaaa13b3cd7b26e1bc4dd6f0c65cc1ec799de16e5988d9571a23b8669160f33bc9b93b29c5683bd315342ecbb8792f2878358ef2b615c8d9190f265911)
(k 9 53 0x1e65facecfa76ae91b11b4e46889c8da1a24786304f2ec4e5b309caaa1689c89caaacb9170d54d424d8f0c347c3c4d321e272d88bb92a1aa5989da62272db9730d70bf5b466aae19ab782dd5d2aaa982766b976c98c7953276c386682fd9f5b4bd983316464879732de2ba6aac61a62545b8d517e4d48b04787997e1bd5d4dc3ba668aa1e22ba7995a13926616c5d90f35c77aea232272122788bb16618c3d8812de5cc16ace1e65b555372bc8669551aa5e4c389dada55c8783bd9f4e423c8b1315d5a51391aa63843c4a9ae3b83bc7cada4d44a834a1e18c2c85d23e1dc3f8c734e60cbc85131e35479b222b61f26192e1e22725f89316e31c45cb315322c1ed7926e17e4b91926a47c3b90f176354a511b12a1b50a98922e12a9a9fb06d23c5987314230c2788108d2dc3d834d553bc4ed7b1a243c1181aeb68f234cd99af34a07cdb9ab22e4d4e39fb2f21fc8c9b12c6c585f92e1aa3199313312ac38ad16d37a3b8aaa621546ec9999a2aa8f86a98e2aaba8bab221de529732de4dcaf222176334618ad063ada4990f2a43342a6d0aba4dc549c50b256c4b9570cd1a2b699d26a1dc4a8c714a46cbc8495343cc1a65493916d62c62d6334664cc385112e46cd713163c3cd7b1315bc9d90f1de14a6893711615488afa19a31c4993b2f630c4e53316d24458d1f2de4c43e5931552ecc39a530668c17e7caae1e2879111111e645899ae62ae5985b8ee1a62a57912e3545694d65430c334ef17e3cc3bd3b29c2aa6a83bcb71a630cd197323645c539570b26693932c4ec4eccd0434e4272ae92a11a2486aaf611a3f86aa6e0523d89caf22bc319191965cc5754d116444548970ee43c5695318e2ec5393e29a4d43ea4999530655c4b8b72fa1b47ca760f29c8a71191aa5287c952444b793705a4c47d)))))))))))
(br 73
(br 81
(k 7 40 0x564ef1e29d8d7232ae9d313956c2fd970f96542a6378561aeab88c97623c8b94105f8d715e3bca088b2359f0ef4dc0f53e4ae84f2363b43d8af0b67947899522e504d163c3a94d0852b435c950d25e47e87723e4d43e89f2621543c87f10e5d45098127a31c878b7)
(br 62
(k 7 55 0xc35745d95f132d78530ae694c187308611c4b91f0be56c378778ee0d42bd5516246ccb9370fe2dc2c4911192b42ec4181234a249aa0e263848ab21ee1662c4f10122dc569420f135d8f0f154c2948b1353d431c6315d2ac695611554442893132a5047e86510e45c7697d1f24e440975)
(br 186
(k 6 28 0xb11ee5542be9c9ea564a993535c7791b1353f42a42294a1442a8690ee624c68731e655c8787909aa1e788ed32a464888ad)
(br 126
(k 4 10 0x1592f4b586133e63c8d87ab0655c55917)
(br 202
(k 6 24 0x1572b5391662c6a6835d4d604355791022aeea86aa6618d2dd971de272a98699f21da8786989227c2cd8f2c20922bc7697e1daaa879ab2152638ac8bf2ac88931)
(br 82
(k 7 56 0x1351bd570b623ce691918b7543c4510ea214c39830ba63c2b9371065f44c8530ca45ccc8611ea3ccad82f32e18c768588f326a5f89f17d3e415eb59350ce2f868aaa0d135c598b21a23b4730aa162ac8b58ee46c17e688f10c317e16d5f25c1666a9760d135c350fe2b217e3f97a17aa986898e22c5585f90e4449e82c4d743c77931)
(br 99
(k 6 28 0xee3cd591de2ceb196d2aa2048b8ad87c9a29c8d58a22fa4e58f0c325c8885e93e186a0919162644318a916e2aca993110a154878ed)
(br 136
(k 4 11 0x15740ade92234450a764cc2bcd3232264988f3)
(br 172
(k 8 47 0x77ace4dc70d5f0c31cc66c4319f34c8d9dd15f0f74e5a5167142ea86b96b55c4c8344c326a5e48d95719435d930c32ae4789d89cb36c183bcc319c35c971d1336cb8d295e11e0d13bcbd6445ad1f0779aa1e5872c61deb086a8ee0352f4799621aa2845996320cbb85e8d507a534418792ec428550691864387792a17adc85122e26631622ce597a57cb091b23e144b1899a6a2ccf50e29862ec79aaa0f23bcb702cc8d1e4478772724f8aba3213e3cc698c356c70cab13943c98953)
(br 94
(k 7 46 0xa13bccf9b12c6ae848b0234a4e5351321de8c99715d62c1ee9db0e2769b87c90e18c9983d0ef5dc5745d04ecef0da488489aa584c98a155411a9d8f7104dc8389811942cc5788c9f24183d91b1e155d9113b0824b83553b2ae18c3297d2c225d790d70714e4bb19f122ad8779020b65dcaf9ea2ee1eeae8872dc70cc58b69a6a083bc7127c2daae9161de3d55317d1a65743d88b47c354ab0f70fe548ab8f92c454ced10a133354951374c4a690f)
(br 170
(k 6 41 0xd08d113b244d51e6794cb863316464354d32c258c9b8870d21a24c84896e5e43cd913aa194dc8689565f4ad8a93b21444094122e43c7684d091284a69312a61544a885)
(br 84
(k 4 9 0xf135c9985313e20c3f8ef15a0323d4d1)
(br 204
(k 7 53 0x13d07f4f49a86b39e2fc378831e62ecbb9ab1664ccd889aaae13ead89d8ee0f735d8f019122458469a2356d29aa1a2318952c61ae6989abba134234653ca4655d23e035245390953d4438ed28216d2826c4cb8f71da30cf12fe47cd098b26abc878b22119574c08a126a4f58313d1575b50f087aba674550f11a23bc9915d1a2a98ae8af2ac5b4811575f43d4852621449b917)
(k 9 49 0x6b89e8d73dc438b12ee15d3dc770f54cc2c46b0d33e42495737610e2c46f0b114c4e456cf12bc1225b88f0de18c458ef06212c3b84926621cab9421ea2bd410af15d2b44391b386344998850924dc2e8ef5356d1ee4e49e85f0c22dc8b89923278c8d9b93626141557d0d54dc5b57715764ccd8f92821245784516d27aae85885521cdd89caf221428b3a0aeada3bc7a848ac61ec8d86d3544c85d2c225c7c93910a5048b8492fa194438589331dc318f21624f42d9a13ae1e4c094137a1542f8a12f221c8c8971326eca699b0ee3bc8303cca15742a919282184a686b10621c350d51ee34c7f0af63c7681aab6a7655cb09b11a11e4be8970d22763f86895e0ba568e3a7a144329172f23b44cdb90ef1da438b1a9a15aa084596e1ae228990c62c246cf52322145897e15a2826a86baba3455305b5572c6266bf85d2721a6bc88d90e302bb9e22a64dcbe88dabec286192e1847687a97e36264d8931e3e4799411391fc4e4ab906282428998ef162185611811ea5787a8921ea1ab222ba4d4af8b129a46447871458a72b68b18b10bb3dc219d320c4287b8ce0da4b83ccd7154245a10f546c57c4916d65c4648714d3bc3d49cafa0d5574991ab2bab082bcf10b150591078962bc8588ee276318588fe1ae1ea6ab020bf1ac8b0af2bac583c4b12dc2dc5b27a3b5a509eaba0da5f9832ae63c3087526e61c9c8bb0f12bc604492fa3dcb091b22e24417e489a22147a9410f31dc186574d522c1ea6a95a3b4b30ae8d72822c4bf23654cab8b31063b44b8279762bc779021e22b63dc792a64f43b8490b71fc578b11164dc7a87aa3617e418619761227c8650d25f42888122e5047693927c2826a8f51861ea688ab8be21c409970c622c5b95329a8f8ae8d31ae56c266619768782bcc28b135c7798b09e46c3b8f53223e44090f06a464a68d32a65049504a9e2988ae8d30a12fc35553119344ab))))))))))))))
(br 86
(k 9 45 0x26a3f45b47a9312fa5044c49504798621ccaace08730d8b07d63c3f47730e264559b6131644d591b13262c2a8833825f45f495312c087aa7626a998f31e21412a5851355bc61c6597f284614613b457cd51223dc18678aba26226a9c95e13b5746d96e2ba599190b312a3cc354f734c12c6a93131c1dc2ba3d4c354c409de034cf130d5d15261c9c84931e5d443917042644319530ba1a4c48bf26a3e47e8ae8fe2053d27c789b72de264c99cd38a5f4c28ab30e634579a333e56c3684d12e2dcae9970fe3bc9e98f2ee57c998630ba1843b88730631c574d543c3bc5b4d51daa68578d30db21c999772141244087d0ba2448c8d52c45341e61429e9773ba2ac5d9874ec258d32c645c8781f0d51748c8bb8f154c639d92e65355d1191a6ab8a6b221e6438db13d65445c175812a45753104512af48f509b8baba8778f12a6408778692143cd1f0f12c4cd07912a1b6c688caba3bd11077a76464a68b1aa61e2a0876b060d6558358beac6bb8f915357c3cc7710a4dc4b91f1662c4d11812ae12436c4e5352ba244778c7166658b119a3444654d0ef4f4a3)
(br 83
(k 9 49 0xf508a6040f4e097f06b0f66197a2ec428f31f247c7b85534e61c6585f849344479110eeaa93112e504b69730be294d099d1322342799310665cb588f2de72cf391f30ea985e8813160b4cb86734e684179c133a604689872de4a83f4ed5dc234689461525049ab0a2bc6384d5390feac8512ba1595ecbf9533bc64457a662b2598b18f512e444c08630fe3c8688f53c45650f11117a4f89d8f51f43b4aea9a1e68c87aa7a07b9a223cc314a5644c4bd1576643bc63d5d4ec3b5951332a48b8b095d4dcc3830caaa66ba89995d14228c5291920c2a49d8bb2e660ca698f12a1a4e998b2c23dc6591921e5d5630308a3534ae95760454c5ea7a0c630298a221e23bc8b07f09f20c30ca10ae60cc38d12ba6d8788db29a8f99a1e23b4ac83b53b2ba4dc9e9591ee47c88865a666687a9e63e4a08690fe4886d8639de32ca09372662dab795d1e23f43c87d1e6558668f127626e76878932204319830ea25c3889f0d13dc4185d2821de988ab0a91da43c3087aab228d3923e1fc4288b1fa4d47c9751e63983bc4590f16628c9d89eade2143f8ab23e1f4888731ea2fcb1977334b70cd1b663c7c95d0da17c5588b0ee554658c716665c3489b96e4449e8ef21e3ccd3)
(br 80
(br 66
(k 5 9 0x17536caf8b727a1bc9d8a32722aa4642a8769de36ccd)
(br 172
(k 8 42 0x9995f13720d374ecb39de0bf30d3d13322c31d810bf72cbf86688d53431cb309618667c8713b35c334b79e62fec186ab8645d5d08d58c3bde517b26ebb8bb8d52f623266aae266665910d519a8786655765c4f4c088d3d44cdb91cd5d45d5550f356c3b8b113d11a1b655cf52ea5ecae8611561f4a99550ce1144493318e18e7790f22e9c8704f52ba46430cd525c33417c6b21e18c2a88b1b6518a995d1de1863dcd52dc2724795d33645c989192223cc418772de2dc5194d26631c338bf21e5d80c26b8f50bd5dc4484512265d3919a8f8ae888a62534c095f1e63024c4c327a6586b8f50bd3bcc89772664648896f23e32c9891729a1557d07713916e778f30f319a3d8f0af2794449310a27745889899619ac88bdb0a5dc3697d23e56c438a31022ec6b9172ea43c7a95e133334439672ea55c6590f14645c5d9dd22253595)
(br 99
(k 6 24 0xa998129a554b98b338a43c9a888aae2ec2ec9723e1de3a9950ef4cc9b8af9561e6ad8a6afa26a3b85e96e5047e8a3)
(br 101
(k 7 48 0x4c4b79cb36e79ccf843336644c190f15e2cca69350fa68cbc86523e56c889170c63b4459c90b134cab97332e1d4c291b16e36c7e8d514d15ec09630bd3029e85e92e1fabe8518db5045048c95619aca87e8cd15e3cca913d57c3c539)
(br 156
(k 6 33 0xfd57cf514154cab97d12a2eac08c0a7a5dc27a699221eeae8168db0a64189e9621ea5197a1ea5587711a6543c9890aa1cc798451e22bcc695526643c7787d)
(br 160
(k 6 34 0x6e5573d5535d4db38a1d4c385f1062acb796b2e63543e93b32a1dc798551461148c8f7122534bb985166152c68f92aa2346b91f)
(br 175
(k 7 27 0xa697f574b189eb22322aa86d97509135478af215d4ec9a97f22c2767c8f163c5ed530b7aba21c21cc32341667b9631f254c9e99162c3b57d1355cc3d48108c93b27a444ec99a3e476b120ee4f44ecdb2fab381eeb393d17aae96e3f4306aeb0a0832ee669533bc2cc4685f3aa5bca98ef1a65587695765c1da668fd1e208d5758b16e17cbe98530e63c5999146c4f4b10f547c8795b)
(k 9 54 0x17e9d91a35c8887d12a334bdaba34cb7a0d0ea2c69e86915d46d0c9e53b261cdc9b32326842765dc4493330e63c77abac08789351dec28b1baa2c6a69aa1e27689d9f2163355530d99862764cc7b87d1e617ccd22c4f50f0fab321de3cd5d08d004878554c42766a88cb024d47caae2321865b8ef25c1ec3546b82b1e658cb32a60f42f95b12e22c389852ae45c7c86ba6a4185993b1dc1247688d21e1da358710ce1bc3bc8311219a3c85d1f261c3b95306a12c1f26a8ed2fc46d930bf1d42d85ba6a66c4593730a25cab8c61aa58d7313d15326e55c4885d3ba3cc3499a4cc88977312c883c54d2c411aae8669ae5185189517e1a4c09773ba68cc2b2e1de408f50b110f4d476aea2763dcaa96317e7e41898f10e20c519d521e4c43184b2e65aca9975366204ab99122e4dc4596f1ea3b4cb8d31f21249aaf21533e4db055cf723c7895530e16c308b73762ccbf88b15e4cc7c98512e5e4b98631021f4b78910ce17c7688321e5dcbb0668c31dab19f932661c7b9172ae3e49a9732a621c6d8f52f2774bb8a32ea29ac2b2a2ba2ba668f747c26a7a93b3f463c6d0fe9da5ecb98551de34c8791b0a69e6174889730c65bd311b63d47e98538a4f48f9352a44d49eafa1a11994c4cd1522bac084b22e3d45753d1815cc5755b13d1aa3bc6315d5f4458ed0d327a6d89997b2dc346ae9191ae488236bb9191ea6692a066952aa93d302c8837a6baba9a89db0a2627e87e9352ba464888ef1aabc8988d32c6878be89720c35c8793d22e2dc7a9190b75bcbb0cd232234a31352c42ba98a3e1813bd4d2f44c48d87b9e515d3bc76a7636c335531753d468d971fa1dc5899523e43cab))))))))
(br 102
(br 202
(k 8 47 0x2669d97722e4f45b8d709a754f89c50ba27cb58a30525b4248d50a2734c99610d112aa98811550bf3cd991613d4c387b8c326e584cf86ab625355719908d1aa5ed576842dd111552a66bc2c8d532cce8429572fe13458d6d3a663c2482d1ae354db855d675846591727a444c3b2e2dac886b8ef2ee7347a86b96ec089bae626e3bd751cb08a14acb8f72ee4f5a30bdaaa4f458cc30c355c659772e654c8d9112c25d55b0688af13eb68b717e1144a97627a5dcaa8d53328787886ed994f4879a6099aea46d53276558c78ab21e6d86b96d1534f4c713d2766046a8c733a5548794d322ac91f)
(br 175
(k 8 49 0x3dc488ef1e29d84b1da0f43187337e70cd091b34a137635555ec3dd8f0862ce2f89e8768cec58b190e21431e7b97a2c6dc83c4d51daab85db262dab78f50ef58431e6a8951f40969db022aeb98bb93d2bac188db2e1ee5747f0f516322e9e9a60d5234b09912eeac8778b69e2604a50ef2042c669b0e1a26d863c9d8f75743555722e2f45fd811a26b88d96b1ae3b4c70bd2c43d55313d3021fc8c97718f26eaa8d73a254ca91372b25dcc49191aeba83dd5d2ac684d196732c12ab195943c8f95b)
(br 143
(k 4 7 0x469da5ec5590f3163d43b4f3)
(br 62
(k 7 56 0x584379aa3ccaa86118e61cb99172de4dcbba0d092276d294d3ca56404aba7747699933e0fe878768791cc3b46507a11c3188319610c489312226e4b18870aa1e24083dc95332554ee93b2ee5ccbf9172624dcb7088a9a548f50c7152ab83c4d756c1966a8ed65c114db09614d2dc76aa6186458ae87b96e36cab15d13d35ca311121435d751763fa3dc9b8b322e4c4ab8b72de54c2889133a5641484b11628c788ab222354b1)
(br 81
(k 7 31 0x186634bb95d0ae91a989c53062625e84090a724cc85ed774dc3b55b14d2547a8b38b69eab08b72360ed6644a96116667cc49932ba60c5e8492322bcd2a761e6c38aea7a1e6ac8618ed31c254ae9590ed1ec5b8bd1a43bc9bb021a2588c0865aae64c7f10f1da464658b117a5d871c5b917166799ae1da3c45784716623c009190ca564cf82d32e1a4ad8f53322c4d298326e4f47995d1767d4c09115d44dc5e9192ac43cdb)
(br 84
(k 7 39 0x1169d87aa6e1cc3284d22e4c43484514a3dc3d8359e636c3c85b08d2c436cc70aa26eb989db0e1993456f2321164ec479de266e298331617e35c7a96e1e61b6a99960a5554618f316e32c3c917162598b189f10e32cbb95b2bc8d8bb9372b6c08950f338a7d4d295b0d21fc4a8c32ae584a99630f336c769372aaa682cd3133659cc58cb2d635c4a91b1de2bcd30bda369e87a8769752a6999562de2da769992c24f50f)
(br 87
(k 7 32 0x2ee12a464d54cc2ba248792346c53d17729459cf52b66646985d44cd672e677a1e1a2464ab0ccaea4089893b27a43c8cac61de7888796e2328baee4ccb984726e23cb08653722f4ac9190f71bc2a88714a444408b1b2621434d7522e08a4195b16e3d4c68951fc6649b8d11861865591b2b6214c997731a61cc71991da2f49d82c8cb3543bc952b645c378ab1ea2948d8c727c18e798599e243c5e8f5236344d708f196344b1)
(br 88
(k 4 10 0xba9572fe56c46d771112624088d2763c45b8d5)
(br 186
(k 6 27 0x1372f621ea995731e62cacaa64dc4a9a5306744c396f0ef5fc258692b655c39863116604d1a6626ebb8b08bb95331643ccb9d3306779da1da4cc5e9661de2aa408951e2574d28f53ba68cc09c96243b4ab19927a5ad8d)
(br 203
(k 7 27 0x2765f89533e06a85ab1b322665b9c10f51e4c198722e35c7985ed575642951b117382c08214988d755ce0b46177664abab6302658f115318946d3d05bb1a5b4690cb16e3c46b9022a64ec5857b2da2f4ac9a32ae60cc793d3366057f18f36c32c998d731e64cb098d12a61c798db27c254aa93d2b25590f)
(br 82
(k 6 24 0x1554eca69a21da554c4b321745e85f8bd54c2047919927c55d8722e1de534bb9894dcac87898d35c634b709bb3263865ab63323bc8db02332344ab17621e9e8228f11da3ccd504497a348db)
(br 99
(k 6 18 0xbd2da43c54c98aba2148b987236262b18550d167c6e4c384138243c58d372a6154559174f420c810ef0ef5dd8f08527c6d8799ae232ab95b)
(br 79
(k 8 45 0x2aa6aaba17ac8899baa01c4780b2c27b4c991b15d55c9b876a22137266778fe1113cd8f0ef19430c470f310c2587799645c7a87a937564318ab87697a458ac8888ef574b9b321772764687320c55c5dd3717c16ebf8f60b20fc5fc230b339e1ac5b03a7b423861892194c898f0be46c258cb26218c4191722264c3f8ed70408b3bd3b3821ec238430fe3d4318cb19c2dc8c83faba3c4c891b0e66243d9c154c2dc9db0e0f71533bd5d26e9e83dccc9de428598aa1554eca69590be64ca99871a446423cb756c2fc87046aae4085994d1ea2541ee999e62f48b9533266b8a695327a8784f44b1ee2fc2488529a21c618810b3464bb03cc795747b82330e64c4a8812ac43cdb)
(br 192
(k 7 32 0x27ab699918f4ec70d67167684e986136e7e4c396f2c26e4694ae86aa6658d591763327a869aae0f29886a8b735c1aa7883db326445d15729ab986195921c2244aa112b210cc786110e194b098d15458c5d8bf17a4186b96732c5fc5756731e704c39571e22ec7a97318c0d49e94d624565770788f52549d9e122263c5eab62fe1a6ac9560ef534ed0c791232cdb)
(br 109
(k 3 3 0x2f69b9ea16ebf98f)
(br 173
(k 5 20 0xbf16e254e286708f61c1fd553165fcbd8f50bb55c5dd0f1162c65e8458f13b43d51b2b2464b0973)
(br 185
(k 4 10 0x10a4c5ab5344c5372ee3d43455330e3ccb191b)
(br 176
(k 7 36 0x468834ed5d34a114e58469834f42f8d08f22ceee8853da5fc8889b9a653431e9dada2225dce790e29ad98bba36045234bb18d16e6b830cef64c17e7b95613d574d2996232c890f1da6dcc38b68f755c7a8aeaa66e4ac881)
(br 63
(k 7 29 0x4ecb19b739a7b4d29ab3ae29a9b86aafe17ecf8bfa666ccc89b90523b43b4810209e66b85b8d32544dc870aea761949b94d2f42fc5749baaa07e2285f07a5bc4399137243c658f12222ad770f145c59ccc9372fe35c438292ee1a48b8bbac6ac8f515531a5747788711e4443d4b754c2242ac81214354408ae9a643c6b8f155c2ac768ef1533c593)
(br 91
(k 7 27 0x624f730c398f312a6644cdab396694574988955fc8b93716d5bcb183d9962d66249d90e276c88cf89d9e661cd702fd3b5757702b86aba6778deafea985e97604a912998aa17a7a8ef5748c94d07e1ec4a8513ae21c889553227b4dc91719618c3bd1b2ee54c348f356417f1aa3c9de5dd0f0cc9de254811371ea5588785dcf33bc85)
(br 64
(k 3 3 0x1ae3b47b8ef)
(br 42
(k 5 18 0x2c64dcaa9dd0ca3d41842b27645ca69191631bc574ef2a61da4a8632224c41145f)
(br 52
(k 6 31 0x452cc2c98f2364643d9c12fe61cef574218d716d43cec9bd29a58c6245d0791242fc6304b32cdc9911ea214a99591a63425e8ab)
(k 9 51 0x19f2255537a734e9b1260c2d9d713758c8c9c10f25355d0ba34cab91726216d5ecb79310d563ce99ef38e75cc18d36840de3c93714411a9d88b19c3546306f17cd985f90e1e221827677b625e9ed02d444dc8ed0889dd5ec5e9191a62da77b323323c4599632543dc779c713b6ecfd85936e46cdc8413662548b9633a660c889311da3c4e18bb0f65bd7708c8bd30c7985d10634d9308d17b3bc8dafe163534b6b0e0d310e468bd35c30ca699615d5350f18f13b5ecdd8789de19470c5f163694e38aeb0e2c6658ae9162c6b78630f321c58dcd1112c66184115d6f43c4ccafe386c989da6e2222688892a6ccdc9174f4166798cb11643cab8891da428d895d08a58c8b9dd2ae53488877a321de6a8d308d4c4354769b70ce2baee9ed386276d5833b0e6cc5556f306714e08eeaf63bd9914d17e17e3cc831044dc7794d2c63c48d8be16d3546994d2c6d289b9ab29b0686a89a262534cb0c30d5244ec9992229e81da4497e318aa94d43c34c8c92a133344d708d2158d05108f1ee55d5d0ed664175c708f09c338b38461a2308d387a1aa4183c90e11e2089d9e610e234478ca17ec18d322e266465370d51343556306f16422c5f17710c5ecf119943cc38a690f4f42348508f16c318d71cc10a55c8cb323c4889dd3620b4658d32365349887697a29a4a8aaade1a68793d30e625910c396f376599830f715c1596316363ccf90f27a32c2897f10a5dc5dc459dd21c1e8631ae3cd8b0f71332aa4393d2765582d9ea11959cc39c30c643c2f89526e5fc458430d33d4894cc93d1ec888511063cc4dd913725548b88515632cbb87aac6ac83b5630d51a6ab9b129a74c8c91b26e57423d8b32661c6b88787b0b61843181f36655ce09890a222cdc873106084b185712a1143c917236214a698d1564dc872223c553))))))))))))))))))))))))
(br 104
(br 136
(k 2 1 0x784c3)
(br 66
(k 6 36 0x4cd410942487b2be61cbf8f909e1bc3984b15e04e519371022cc67c4515b62c3c5e515b6c4b585faa625477857aaa6848c94d22e5bcac8bd16243c6395d)
(br 109
(k 6 30 0x7a8a92be1523e4a08f329433e69b161ea408408ee1525882c46d114ce97d1a66ccac8bd33eaf8be95221c1dc9daaa0b6ca9d51da276bd9a106d644b98beb1654c6a99d08a50440ada1ea5599729a32c878a3)
(br 99
(k 3 4 0x19677a7256c768f3)
(br 203
(k 8 46 0x13304aaa9ed35655cbe85b0863c4559b705eace779c53726f49b9833b22dab99b13ae15735caaac269c4dd9321e47c3da6187bafa2c5593ca2b2e083c5673824dcbeb0a2ae3c4c48ef66c37aacaa621e3b4798589de47cc59b135e3c49b991306584a999b0ef73c2827a956bb8ad98f30a54c8f88fab2ca82ac5913235c528f12ae66ca085736e60c268f30f50d43bcb12a651a7245c2fc5dcbd34e45c2595f3162c4b991f2b2b182bb0e1412f4619952c655c2a58330e2b22590f1e6154518b125430d6b03d9ea28c788af9f22a67791f5fc2ac3bcbf33e5fc7996135e6f4b596331e61c254d31ee55cc585516243c8faf62dab7861baa1968c8d5)
(br 176
(k 6 29 0x17b5647a8ed2a632cc39570f563487869ac65ac47d8f15f35c5dd8305e922228c295245c7c877b2a22e3ccb12822fe574ab90f37257c76917152b689c95956c554d516775469589091684b794d)
(br 169
(k 5 26 0x2b2bd97a32cc498f34e6bcb98490f52fca09571523e4769e11415b4b795d2be4dc589ab29a6c4b191f)
(br 105
(k 6 31 0x30c4c91f2c621c2584f33e07cb794d1de794d893722e6543dcf11e62ba55c8b0e61eabd84e4bd62c3d4ab0ee1e23e4af16d2ce5046188f9ea25c5495f3723c4ac955356ad82acbd2cc30d6b0f532c5890f)
(br 87
(k 6 40 0x7b2ba3c4564953421e21388913b124005d705925ce58aeb1e2b21098315d6c43544511e21c118770c33b4d296f30e5349b8bb2c647ca09171ea6545886f1521526b8b30963e44655b)
(br 101
(k 6 29 0x999de25c279bd0025bc249191672baaa96b362272b183bd396543bc630f160c564610f120c2e8770aa2ec5891723e2943bcf31522cc5054d)
(br 200
(k 7 44 0x518870a3864f68f30c610cd78bb3721debf9c5157634d883d9b17942fdbd23e43c30c799522bed28d1b2a2beb18b6b560f55dc6bb1e1ea248768ee11a28cac9661ea9b8beae62b22945490f2ac844b10c691aa08166b68911daaa97d37ac489d84b97ac181dcaa9de4a8619e29c8798ed61c1aeac97f0c22a5851572be7c9192d65bc6a94d)
(k 9 52 0xbf3ea56cf69833565f5390f1504cd9550aa6dc998ab9aa469190f345c5b56b37675c46457c912ae1ae2c85117a2240c8f108d704eb9b15741e65d89c95f2fc5e9170aa2085f8a522c25d930f517a6c58715b47c4e4574f15ec664ad9552642fc6311f1ea7690f18f11b2fc449b72ee73cc9863119112ae88c8aa6e44587b0b6164c38473a643c8f8bd28c17aad87baaa43d8b09d97657c77046a722ba5f4c31e6272b19992f618cdc9d532643c8b8771aaac88c85d8c323c1ae2948d2fc878af9da2044486316d17e7a8c1a3e6e4465590ee4387b8f52322488c8f5254de811a6197e2724185d23672cc78951592be4785b3aa4644cca317b3d43b9b930e60c4b8ed1e277816cf51da5f4b59b922e61c4a87736662ce991f1e217a23cef10c72ce88f138a1d4d8955282794de97b157464768492b2d096f0a09b1234779622ae3c47683792e004d598f14662c62d1f37a6dcad84b2f63547999f2660572ba5f9de23e6ac6ba1e2b23dd872d61831bcde8f31e2254acac62da564430c62b2624d896217e574bb88daae2ec4c97b08647c4b8f330e2543196b21e58c58b1a684b7afe1e63c4779413560d44b8770c33b42497b31e2fc2fc5e8de6844a8d508647c588f92de18c450afada3d4a09591395743c4831416243085d31e1dcb59a12323ccc19872362c57317f1de09755c79d5b4e463d550ef564dc8950923548b96b2de47d950f52b22b23dd5d4dc272528f53ca46cca87b8f155c4a8aab620644c9872de4dcc784931621e55cadaf6464ea95f1623bca91372baa68468e5aba35c5f55b26e31e2c8950921dc5644516658c8c88cbaa5cc3d5b913765435cb122e1844ecd52be2a47886ba1e2bee88ad94a6bc8f96b31a152a096f16353476b0a2b212243d550c3574ab))))))))))))
(br 81
(k 5 15 0x4e46d8f316e2cc5597318e1541969c9da2fc779552ba5bc3f495)
(br 202
(k 6 30 0x3d58521e35ccb83d581254c68852a62ac8b973312294bc8872ee3bcee9390ca5649899d23e14aaa9612fa31c7e975)
(br 136
(k 6 42 0x15ecf98f2ce5543e9b13025bc8c8c719654c30d7f11661cef15321cb18bb1e66e4be99116265c9b8652e656cab8db0ba264988850aa204c694d26657c528ed)
(br 170
(k 7 48 0x1e55d37a5dc2291b2de37a276b69de64cf587f0fa204189972fe60cdc97d3225cc8b95b10e36c7987b36662c55ccb07b9865985d0d520c3b8c70811e630cb18e4a722a45297d1a621c4c9ae06d9ee234bd504744951354c44c5d523214135c4a93111e3b575020922c4869aa605fc793bc5993712a6a96e0bf1a61bc8f9ae2ccb193314a54d590db214a6855)
(br 174
(k 9 57 0x24477ba62dcaf87332662c3a84909666cd18d18f32cc3cd171de1444c8778b330c2cd770b32243bd6f0da1f2999dd31e266a68b1877a76bd8778619664f9570910622ecc181f2de764c295b38223c5b8b30960f44b94d21e10cbd88908f1e43497e47cb987783c84b59d790410311c5610228bc986b6b4a17e2cc79a6e08e3bc630d71225e8d31990191223cc3880cada2245e9d13b274c8d973694b385d27a1845ddcd08d5fc3cd630ef5e43bdbd30270c2290f23e1a55905f9221de599166a8664f70fe2f6ac83d17a15cbf96f11643c4b94d26611a9b89dac217ac1844b1e15e418f90ee1745d9171e62dcb991f2ac3e4564ef4e42447790e0993bc6506ba7aa98488ef7944cc9a8cc9de8c8778c08c088b4ecf118655c7b9192543dcb38430d725c7983d11e10f4f4af0b322cb791f33e12c1e49511f1fc5b94d2e6386ac8bfa6e1664189db1e186ad861812764b08f90c254cee9630c63e846c791ae1de63cbd31c6045b4ef1332bc3b85d13e5dc8b8c72ae47cc495b36258c5d96131e3cccb0b38f9604ac8ef5f42fc3ccd736c3e4a98bea6a2ecc09c123e98844aea12a40885)
(br 99
(k 5 22 0x7e9b635c2fcf72b62443f5591863bc3c87d312634428550a23cc3b8b329a2dc8c8d5)
(br 172
(k 7 50 0x3d4990e21ec448f705f04f65c7b91e2f6f28a52fa9c89da62104129d52e64dc1ae6193d5842e80f16e2f61b67eaa61145cc7e9961ae5f4b306b91a578750d71ea588cf93e071234910b32ac59c328fd2542250f13918643c46d533bc2c4a993920c4d57917d16d4e4d28815d44297a26a614510811e44d5f518b11b3d57708daae58cd090f5bc2c25ea660f23b94d1e61f48c8d5)
(br 109
(br 166
(k 0 0 0x0)
(br 106
(k 0 0 0x0)
(br 59
(k 1 0 0xb7)
(br 40
(k 3 4 0x9d9865d49a985)
(br 62
(k 1 0 0xfd)
(br 198
(k 4 8 0x428f53b44386108a2248785d)
(br 196
(k 3 3 0x5f5631ea5493d)
(k 9 44 0x988f55049caea704e38750823e462c6ad8330a70c419b908267cadafa35caf8ad953316744fca6a0532c53d2fa7a98527a17e6195f33e74455d9723e3e41a9c308a35c9919f26a3b47310a2622aeadb462ae5f4bcbca1391daba87a15433ea095f2fa55da509cafa63ccb9e534e754429533a21393f58507a47de30ed3cc7b8abb8a17919f4e55b27a282ba9d10ed3e44f599183644989570fd54c5d4a9b2e7943b4f310a4d47bada0a93d447cc305658c5e55b0ae0d69b89c9e62a6f489cb8e2a6c7830b06236398769f221e3d8f70c6154d2ae62fa4e5a109c9ea2ae9898b3c635c7b93d6742a64f4b195b17d67cdd8f49cb5ccd09c5058a724c84c90a4dce398f3065f8593161ec7b91f0aa674798635fc32c6b8b60bd27aba9312724a8ba8ba9ae59ce495b19b3f4be8c7b562624a8f330a46c7b9a10b64f5810e09ab2b6479a705520c2f48708313c3b5992e63cc2b8851410f4d08810b607c9e90f2ec3d47e8769f23cc7b8954ec1963d430c47d5323cf185310616c2fc2b2b625443da50927e4c087aafe104f29c50c65e8791414ec2a8f90ae1cc7993d1763dc891410879fab69753367948d8abb3e1969a89eb4216254cabaf2186e189c8ed0f430c530fd196c78af93212e4589a8a91326989c95f60455c224fd4ec3d48517927ad1845afe5cc7985764c11e58cbf858abe54c299eac3858cad97e5043f58f18157c6ad730c7ac66591f0fd5b46ade50bd16c5d4790fd7344e4a0b0a2ce74d5317f1fac58ab95371413b2fcf51cc63d371321ea6986bb0e0ab9627e981254d088921eb08cb9af15f55c3081625f9fa4e55307e9eae08619a617ed182a4f960c5f44ab16302254c78f612ec38beb42162ce898a3e2c663d9b11f16c3d59f13143c2a8f70de3cd7b098aa65580bf504bd3f42d82d07a6042b8551f21e4b98f32fe4d48f9bf0bd14c6b90f0bf1ccb70588c30964ec6b8953d49f))))))))
(br 93
(k 8 52 0xc29812c4ada6a6acd39bd312104c99792825dc355632fe0fa9c81f15e3ccf10d5254674488c20dabe87a9523e4248549411a65e87a8bd5d409a9aa7a84307607c1e89523e78ade3f42f46a9163b455c25cd732c5d53110a1da2f44a88f8af354831850ae4d460d39152186b78852623cc5f0b693555c58c69a725d48b8cb0aa2949e8850fa62479b3227a50445d392be784b78c32d672cea94d26a3f4b70fd1ee2642c8cb18625c8f87e96e1dac488530e3e4799bb0d312e9c97516c0cb1ea1f24197a9c8f11fa1dc3e8af0fd3b4870ed1ea25c6a8c61ea1da468991063e4f283d1e6634c48970f24646a94d58415b23d5718666cd19872625345b830d6f355330951662f22ccd55ec2c4df85f0ca6f4438610b3355370d52fc3d41329c8873ca4645783d2f49d9120d73550f1312ac3dc658c327a4f8788ed20432d73)
(k 9 48 0x1412722dab096d3f4bf3021ecdf8ef0bd8ca9e9871567a88508a47c4e4ed2f43bcf7065ab65789a8ef4dc224950ab8cb504b3266156bb84894a1449d97f0f23c4798773126342a87313e464588ce8ccada1eac293507baae5e58113b63c3d4bbab61deb9859afe1de32d8907f2bc4d5dd15f2acd291f1da254799aa1ee464bf8ef2364f44a8a91f41866755b31622c558f330e46ca99f216226eab95b3022bcd293d272634fa9351e24648b8771e61d476aea26a5d4df89f26254c5f9391da878a99412043d4264ed11e4dd7d06989bb022acb98972a66187d14a45c449e913e4ccad8ed5343547e95720c26a0da2da4685b12e14cc898b2fa4d44093312a7e44d4be9cf08a61cd095f3266cc5888f9a6ab86183e07f56d3d3ca9c899ad60f95d55309111abf8a088266c988b72f4289890e6634a69190ee1e42bc3b85d13e7887a9e628214a3dcc335427a30cc083d31e3cd390dea72b18588924c48b8a52325ac2c5750bd5f43c55732c272ab96310279cbb8f328209ec789e8b125c2c4710f35f41f91f0b61aa4a8368c212455d331ee2fcba99911b30a5e8c59f24c42dcaf94130e5488f9a62bcb311b3025d4b18973421144c9930b132c9d87bb1e236ab82fd395fc398d5966196cd85489116c3d4b70ee1533d48d0a23cc2a8791aa624b594d232635610b309f2ea588af2be17c1e9413261943d98f1063cc1289111e45cc391f2c62dc4f48d8b65847c8952a61243088110e4e47d0d527a282b687f43cd7)))))))))))))))))))
(br 102
(br 84
(br 85
(k 7 38 0x60c9988354d6d2ce22c479cb2d62f4554a11ea714578a316d30659ce7a9a68c535bd30e244ed0ca2dc6d8999fa122118b119666454d311ee14d5a4d30bf6045d47697757c8d88d8d336e5c4d88691425d4a98c10f66d4ca9991465fc5787f31a2c4878b497e294c0a7a186162554db15e9d8768c333c8f919)
(br 82
(k 8 36 0x5997e7041e5bd0f63bd3b2de43c1144ccb34c48b99716e2667b99f0fe61c6d8170a9a669b8b6abe17ed193d0ef31e46c9e98e18e36c9e8bf2de5cc5bac62aa1dec68370b661c5190f0c6714418d11221da999cd2544c58108316e21c21cbf56c624aa8ef0c758cadaee2ee19e378ba1533bcb108335c17a779961662dc999771b656c6388b18a61c58d7514632c779e61335549b8c73a24c45e87baee114c08b11553147e85f19627caf076b0236c6b91918a3448d95b2aa57c9b8b1b12a691f)
(br 79
(k 8 31 0x99a6e54cef13736c3b5a311e6b4c18f30f75344ccab8ed604284c70db61c3f8999ae0b654c9b8db2dc3cc458f71ae4883bd8b1ae5556115746c6787793326e4648d85eaae9d8c39370ce35c6087aa76ad8a9838276ad2ada7a1733bca98d722e204a69770ed28c3195b18f26e4ed3d0ba60c1e4f30fe438538ef196284ad8f61e61965c5330fe4f4c486d14e3bc3bd77146224608779162324387984a1de248cf22e1ec489732f6588c193b157534b88c127a262a99772d62fc5187f2b64ccad0ed2da5d4ab8c3a766b4c09c710e304679733a22c44f4d70fe244638cb39e5dcad955236af8a993d43c2aab491b19e4f4c09cf22243c589610d25dc8b98719635c9d89bab65781e6aaad22aeba8ed0f62bca696d3146951f)
(br 187
(k 7 47 0x618ef0025f85d1de412579f515f6b4409613ba3d47e9192ce624de8430b4aae6445794228d3b32e5bc639531834cc26619cc32dec58baab624456d990aa9426297315a1ea5b8d5a1e2d2328b130e46c3d45e90f4c4318f719645c8f8a999f35c6645789541a5cc638ad2d65fcc598736a2ccc88f7262634d78ef18a7986095b68c55d81)
(br 87
(k 8 34 0x2daa697309ead27a9cb3266b4e78988d36044f4670f30f2654c6b1e196318d106185a5a71ed7b4dc1844d08b254888b590e5c41eab49553062f55b13146c58c9bb321963b47f23211b624d708d61c3cccf23c778c33261ee439710a162cfd8670e62b63c8ad8c6332d79c31a22dc9b81b92a16d58ca7169464d383db0661c568453024f48da760a130cc71672b62de999871a24ec2697102a204bf97326e22c8796218632ca695b3142c656d372663127aaea12a7e91f)
(br 143
(k 2 2 0x17aa68f3)
(br 121
(k 7 43 0x63cb1ad269ce79cb09a254d79d110e65cd6834c4ecbf554d99a722e6bc6d99133671476b1a0c4234550fa08b2358b13720cdb96116319c36d871ea2d6c184516d244c98a6af668cb88b486708e77c3e9cf1063d4b097f0fe5ed5b0691e42dca6b0231a588c708f1ec314535870621f4c99cf17e584c19461634ecb30cf1b6ba8a687b2b4534cb14d5cc6056f)
(br 107
(k 6 31 0x37e54c34d5729a70cc6919312174aa8d11026ecd18a10b656c9986d8fe5fc3e98119e16e5986d98e43c6289532a45c658a3)
(br 81
(k 7 22 0x33dbf5ec8d85f9da2369e876ab616d62581091302634ada9a0b236d8706b34460461d6d58417a6d88120c15c56b0644436ca693721e4cc5d0db4644c4c50cf1b63f43d4bf15a9d8b795718a534b10e59de59846c8d2f62445996e2624f4c708d9de4cccb)
(br 70
(k 9 42 0xc5b1a1de3d4a9ad222e58c5faf62aa8c8554a70cf3bc7d11b2c61167a87b1543b44ed5511c1ec6791e10e58c7a95359c2f43d53d0dcc183bd3b5ac1de9d88daa6b683798d18d3d5310b1aaa345a50c111e1249d8438b60ac538fd08a75cd39930aa67c30a6611e408478bf15c3b4b188b33e418aa9b737660c6887a9060569996627a27a77a1e1ea3569db4631a54d7316d262c3861ada9d8810a159cd88473b61dacb97b3261a6c391939624446d5f1ee704c18bd22e43c419532d65bc2f97339a67c9993155c27a2fcc59da20c5e97326633cb0ab60bf29c479ad2362047e87b2c22cc30c8b2b663c7908b19e4cc2f88117a3189d9550891dea990f2665b8418d30c32cc6895731e6583d81f4b30ce768fe2c646cc99572e654cd195b0be19c3186d0f634c2a8f71965ec3c9330622e82f42f48d96d3c60fc0088f34e63ccf9871967741c85716656ce89ad262699eaa689893d1ea4ec418599fa588598a112a694c19b111e4f511)
(br 65
(k 6 20 0xd6a98a721e6d8ef0db1cc4387ead616e3f8cdb462d61b656abe08a66d3b0db0d6ad86d9821de5342486b1161b67b96207b2dc950b194e4ed570bf24415a6d9421de336b199614d3bcb3)
(br 153
(k 6 24 0x618bf10e688a997a4586193b284488f712a4dc7a861ab60f23b4b307931c6283f9961ea6c4c68c5312244b10cb60cd1981061b56a68a695a21122c6085555c1869d95344431987)
(k 9 54 0x36a65c568572de6f424a092323bd3d1611bc5bdc502a744df80f12a1ecdd8bf15363c56c54d69654d68e293b2d2b689e96164454d110ef0da7b819c9d9a34f59313b3a6ab89d98a1de2fcab9371ee36d7f13b2a663ca71690ef4ec5d18f0ed58cc716f19e3185fc69861942aba620cf2b6a9a1e0c75c44edb905b5fc7f43d95363c8d9d139e1b4d68a9aea5bcb091921e57d5506991223c9e8a9b161841b9ab32665ccd86197e444d38b798e17e36d9513d43c4083dabe59cad99f346bd83dd315cc1a6c88769422c2b493d33e2b43e9190ef68c408c72b627a879110c65cc910cd8f6c18508cf07b3143bcbf18e5ccad8ad1fc336b4836d3b55c5bcba95f5544ecb1af613d54d8f1555ac63877a6260c54c6d8bf1ee4647785d5fc55c7699568c2fc6d9536b44c57321ec689d8b6aaa4f4ad87692a1fcb9845b1621e0e4b998218c98b4a1b52fc9b8d32226bcdb9b13aa5ccbd8f71ad4c42e9630f7262aa8768fe236b089898a236284ada760d356da30bf31c3b50f34ac485f847a7a58c5e9a32ae4448c96d0ef6946391b2b65542e9ad18a5cc445315343b4ad888b126547b9570cdaae9d8abae22229b87e93b26265ce698d37643d8b13b0ed56c7b8f226eb987695b5ac15c7f18e0d2569191de2b64dc77abe1a655d7513b1da2eb02057d552853b2de5d49e87aa9a154d28f718e5b4478408f243c535310c34644dcad22e60c699662a64ec59d4d2be43c5b57b08160c4ed912e627ab593142227aba88c95f5c44658d15355c54cc70d3694b087961c5d45d5951696642f55f31a17ad69551952c69b87b8ba1fc2aa77a761eeb987aab6444b707f18a2d27793b0db57c318779533d44dc8cae618aad88131243cb10fd0bd3bc5a4aa98d54cca86d8ef5342e9ad2226588c88c9894ecd1)))))))))))))
(br 86
(br 143
(k 3 2 0xaeaa66d8f1)
(br 87
(k 6 33 0x4cc5ed3b26e22cc98b4ada9d96d0f619cd881911e22cb1965222c4868ae20d643863b0e26ec18c114629a44850b9a6e4ca8a50d51423cc87ab60a6aba6ab1e3f4ba9912e63d4539311110d2698cf)
(br 202
(k 6 23 0x3549b93337a5d4e08c714a32c9e9191823c45c47a9de2acbb88b93b3445fc9e9e62765c4ab9422d27a4d68852ae6989ea223dc5982053d0b74dd4d)
(br 187
(k 5 16 0x495b1ee54c7989f31e1a2628cb21e31c7e9873225d498957)
(br 83
(k 5 11 0x3c4d11fa33c3493d21e3bc3bd330f73223bc7aa761fc5fd11)
(br 186
(k 6 32 0x58caf8b33466fcc39b33060a4cf98117b65cab8bf156684519c923643cde9732fe574b385d1de3cc20452ada4c41b6a998a4cc4cdad)
(br 79
(k 7 43 0x1c327a6e48c82d3264dc2fcfd1571ac3dc8118b74ceb89b9895fc1ee9daf60c22389db0672430e3dd3b644d491735a174888a31ea2daa68e08be32c2ba6da623cc594778f13144c4631375cc5cc7b11b19ea988c91656c276af93736e32cad8bf35a444b99531aa5b82853b1aacb83554d2a613c3cc6919655c7e82d14a5c4358814cc2fc988ef1ea55c5595b232262a992a2621e2598b71fc4647898e0db61d0f)
(br 74
(k 7 23 0x4f53763d4d1e259cf295d26207f445570f50c32ae6d8f30f73c53b06b0f14c49eaa62622ba9d9561aad081e4691244446990a1b65748108919e438a3078aba54cef1312be1e23dcd531c8782ce9d9de9988c97f29a57c9b9531de688c1)
(br 81
(k 6 18 0x29a56c659811e2344aea323ccc89931866e4cb8a51ea3c53b0cf2cc3d83bc2f99e4c499afe2365f8688d655c8887f)
(br 67
(k 7 36 0x63cd4aba3dc832ca644db9cf0c6214dc9a93bc798e0a9a32c0f9c922e1fa988b1a6e2c47a95311b5bc0e84895365c2c48b0ef29465cf116f344b985b868aa64ed330851e65587e88121e3dc6b17e1fc3444ecfd0ce54c7aab61e21a557)
(k 9 42 0x4f4b69a631c419b52fe6a48caba5ccd999713d6241142d03a4dcd69cd09a6e44c4b68ba262ab879a763f42846a9ad2c433caeaa61fa1fcf50a119e1e43d88b1ee3ccc79832043d44c4d32326582ac369aa5f85345085d2366a4eb82d03a4dc8c8fd2ca18c639b130617d5d1a665c65847aa63d4409de1694c4ab8789694ecc508106927a678348d3102b491932e6e47a83fa2261c6a9532de5cda10cf36263458d6916d0cf10261d3b1ad36c619191a654ca69730f14c55d00e8f61b640b062a64f57f0811aaab9121ee1eeae9833520b4888e19de2fc704b13041e2af86f0a133c2e84534e5acd596f31256c3f89d9e60ba4dcef1693d458c78821a76c7877ae61dedd87783a176c1845afe2323d41b6aea76558cb1112765988897eb88224679fa26e699a91662da639192623c4276679de1de6587797e4285fca9a6e1e29e96d1bd6b454cab8d22cce487453d5343bc7f0ef18c26e408ef1564185896959c4dd73137174c096b17b2ae3c53b0d332c205111ad1027989b9aac883bc78a761de2629ba9a2e2b584088c8d32446903c97633c3dc8881232834c911861026d97117c2a6408a6922bd8a997129ac888b89160c2d23c4b39021e878ae62b64c4b78cf5fc2ba788fe15d4eca997e07b17cab021a766a87881d0cf0d35a4911aa6a58d0a9ad21b6b18779166a42887f17edc8ad8ae8910749eb0215627a56c7b9311e2408f3196cb96e2da2c47893114d3bd0f15b2a655c3588539243c9898931a1743f89122e2acb78f31e2354a50378b70ab31cc69a75345f9e50c673422d672b61acab9192e2314659a932e43c2f8b6aa6214c893726216631d8f14a3f4608bb2229982595b32e46cc19a137663c778ab0b7ada3bd4d2ae54c8b8cb1a643cd1)))))))))))
(br 83
(br 153
(k 7 42 0x1ee3048796f31e2145b872cb10aa6c4aaaea2b25d43498d0f415e609752541425e89d8f2c98bf96f6241a4c513b244465a915317a5284ab2a0de4ec7307b60c1ed731755c454cf114d1ee2f5810c61ea276608ae2c2308bd9467ec30cc70c373cef1164449b9872ee17c658ab1761747e957)
(br 87
(k 6 29 0x5d8c530c5a4ef18e6248b9cf1ee31eae8f119e17a458bbb021dac19872e617c3bcfd08a26ea68f52b228c6991116243c6591f)
(br 101
(k 5 13 0x1ea6b478b3235ab8851a7a5747e9552321a4cb83c5531562c90f)
(br 143
(k 5 29 0x29ab18830e669c559c115330cd69770fa5fc5b8b334a5645295d1fa28cba90f30661c438bb162304c08f7)
(br 85
(k 6 30 0xae96f34c7687a8ba63cdc96110e1ec349372222f46097717ea98678c2604d29191ee344598b11fa2f655476a7609554cc716f2945650f)
(br 79
(k 7 20 0x1372fe36c224a699e3f473ccba7a6047787b0fe60cc78b10571de35ac78610fe65c888c11662353b0c7966294ba8ed2f42e66d98e30e22c9e88520c3f42f4a99debb8db8638c33b4bf0c322e294e7997176444468bd2dc20d0f)
(br 187
(k 6 21 0x9d8ef16f54c4185f1dea996b2761fa6097e0ef3b58f15331c62d970c61844ecb71375cc3bd61153444b28ae9ee2bac18e9b0e2c4c0959)
(br 80
(k 8 24 0x58a7a698c59de1a47b9191874ec7e8ab8792c6ae85fa6e2de3b4bb0a69deaa91105e99e1fabf9b637654cae9370f65bc608618e6276ac91121e628469691de2ba9d8b89621ec608bb21e5643995521434c314db1de1cc7f17b27a4ec9b9462aa3146353b26e2fc7b87f3063f458d5d2225649107aaa66ec7893d26e2c6b787f17e27ac084dd8b28c6ecfd0f643d970ef31c2a65a4788ef3148d9191fab986d8aa8db4ec698a698f4f43f98118e1ec879731fa3bd951552e62ec7b876a6e65c639110fe1cc83)
(k 9 45 0xae96ea99bb0ae8cebf876b1e166ab86309e8d65f8dd8b31da519bd1821ccdc8610ed2ba349590479594f4d69de12a62ca699d21e5659513d2ec46c76aaa37e5bcab94d5a406d2148d21e2cc1b98a29a3b5d315946433cac9fa0d63b422cb7376464d39972b26fc3799b4dc3bd8309e9daba82347aa623bc5d1630f54dd611bb344112468910b21e46fdb115721cdc9bd05a1cce08c127a69c2198b3063bc7e9592ba9d81646b0d25ac9d9ee1ad1632a6ae99e1749b9953065ecb08d12ea464ac8ef276c389e8ed1de175811531a23048c97a0a22ae46a221875fc3386897a33cdb06348d11b3bc1996110e2eced0ed17c30c691fa276ae8632ca1765b85d10a60c309bd0ef2f4519590ef5d44598122245c6d862b1e3d89884692a0ba3089bae221cfb9a938218c8c9933761a4ca8aaaca5845a53d31e6fcd784497e60cb59111de5745753b0ed604878fd6242ec6985b88936c4888b9e21cc7f0bf1da1b93bcbd2ea1fc5188796e6047e9590f63443c9111764dc7b8c79b655c83069aa65643f4f517a1fc5198921e2d2778d11ad2f62feaba762e234c73122588628fd1de4dc6885d1222fcc709db761644788516f1ec8c8b71de43c3f8c71375d43bd3d13d2ec4dd4d30260c7b87797a3f44ed5908d18a888779621741e4db2943b461cb1a6e62ce39113025b45b8ab96333cb287690e1fa588b1b1e6ecca9832aa5747b8d10cf5647790f2c246573)))))))))
(br 81
(br 69
(k 9 29 0x46ca98a6aba1ec68877a6e16e4f868ab636c41868a76056ac8628d1059224488be3564ec17d6f3324dc328a51fc5743455b0c34dc3d9730654cc3695e1ea59c9d9595845fc8d95d15e224658c314a56c9b89f1b654c8caaa0cf54c9e93711220c6d9db276cb8d68f30ef2c46793d07699e9d9970ed5c4a98db63c1de78859906ba8688c527619ea99590d11743057530e36d930a68f559ce99370c24447e82d1da2941bd553261deac8db3ae19ead95313e4788c8ed2f4574a693317f5649db021821a2998aaa764dc9e9812ac574b493b2660be5e8a6b0220c2a8811122c4ba8ada6e0ed31485067852578b793331eca830cef1ec3bc379821ea9e8ac9665083147e9424dc604f51cb4ec33d5906b184b283485322e5b87894a16ead8194fd36cd282b8f12a6448159660d242867161304665750b49da8887b0a51fc304bd254266769370da2cc428b4a760325587793e5d48b91917a5f8534c51822cc3d9592ca164288a51620a4488b2902574e093755c18b3b55318b3c51f)
(br 63
(k 6 25 0x9d94d2ba9e90f32a4cc57443a7656caf0895645ecd8aa60be4a8ba976174534571b615421eb797565c2789daae3623784394a0f60ac3bc670cb534b31b129a6285796e1fa8f937)
(br 157
(k 8 32 0x6d23246cc7ada6b87e9420aa628419192b619c9f0db18c4a8182e591b062634cf5fc3766655713ec98798678b23089994a1da3c41d95d14a4287eb0214235c8109510e5b85ba6e33e68863c5d91ebd8d88314cf574ac9bb10627c998de1572b220c8cada554bd9661da2c4bd0c11064656111917a4dc429592f66acaa91160cbb83622544496155cb493d3b47997e2f66947e8aa98a2cc4391926e2fcc18bd2b25782bcae85613ebd9192aa65d890af1ae5744f8f6095574ab)
(k 9 41 0x5b53d067aba6ccad94d30eb38609ae584ac85db723926d86ba322ced68b09311e23ccccae213d54d910d72541de60a662d25743bd335545b477afe1b932ccc8d72365287691126258478aea1ae1de998ba1823b498ae61693d47795d2dc2ea3595d2c231c289551761bcb7af61ea17a8d9a52b61e66b8b7232534bf087a9a29a999592c235c5b9662a6154d89192366282a6b69e20ac7aaae13354c8788d9822a6ac8d722e4442e8b329a60c7988db625ccd68c52ae36c182a9ad25559513318235c4197b37a60cd299b0c65647995d16e6ec5e86923256cb084f9de21e889875dc5b42a977344534bda3e1a23c477a6e09e97f54cab95b46cd684697643c3d4db2b23449b95d1e64448f8bf2144dc6d8cb11935ccc9c52e66b48f9110ba4ccab9312ee3b43bd4d6041bcb09ad09a27a3495d0d72c4678c709f1ac35d1914d604386b396e112ac877b0e1e2628769fa5dc56d372221624ccf323e5787784196e1e2349190d11743bca516263c438779664442ccf32ae1da6288d90f1730769de5993721e578b118a4689993112a5e82455b32a19c8c9ae3d8769cb1ea3c40c93319e3145b9610be694b283b0561a4609813065744386117e1ec3cd550af3449b956156a988f10636c3590f4c4c58c537e2ee3481122e4445798333e5fc788f310f266a6888aea56c8c9870c30f636d371332c436c8d9591e66248787995eae830c6b0c14cce58632ea3f5950f32ec46c850af31c19d570799de2a861d4d1fac087696615e8f83bd5333c3d53d11935ca1))))
(br 85
(br 187
(k 6 34 0x2ce3c533276744059a51666a4cb96112a18aae9750fd3d454d991535bcc19170ed2aa664c1a6e0954cca50f159454c7898e2aab98b734661c7984dd535648c8aa9ee1e55749b9c323660cbaabe1868f87b937604354b1)
(br 88
(k 6 31 0x32c598570e65fc368c535a634bd96f14234cd28bb18e60c34d3107e9b6315590f65ac578409ee1e2a68355375cc3dd330f519445c7a91a29a8f8a693d3cc438d1)
(br 143
(k 5 28 0x6ac6196f1da3044f97b2fe2a6c79d10f16b4aa8f73462cc799a93426bc418af3066ccd297514a604c390f)
(br 79
(k 7 45 0x3dd3b04622c26965102584348853ae6a4de85d35a76cc99913326ec9b8db16d3d433cc38bf54cdb8b69315344658108b1fc1da5f98f17c4dc67ae616d54d9507a8b312a6aab20c11e29d93722e30cc50f74cc4cca98b6abe63cb087f65c57d0f1370bf3dd551551da5746795f5d41ee4697a2d230cc71592765789d8db20c5546395f262658658f626e20c659e62763dcb29530fd23487)
(br 99
(k 6 28 0x314798b734a4dcac9330763548c98d302654b095d1ee61c5d8b319e0a42e8470b61fc57c5b919244618a98cf1aa508d1)
(br 87
(k 6 27 0x4f58d2ea9993711637e18a9993d254c38bd0d272c608f716e1ea1ea40b122ce34d1710e594e78fd14d46c58469aba0d531a9994a27a6789ea1e464574f11a22b21a2c686aaba4653b)
(br 186
(k 4 6 0x8127a27a7a8c12621a6ac981)
(br 65
(k 7 22 0x19554799591b62944a87aa66142b88b6971304b98d1099b6626645a9a2da5ec98ade2ce788b7b960db1acb29191e5b319e5bc879331aa09cc98632aa61cd882b232444af8f154c61c6aaba1425e8878790db21ccb15f21e36c9d90a1a23cc7b)
(k 9 44 0xcf0f75b48117a11aae9d113d07f354b357c2baaf96e0f75b59915d2fc625b906dabab886d98758430e7a8c30fe7683f49eace1d850b7a1e2c883d4db08d1e5590b6bca5846d89531a5748d9a61e2428698f62ba46c6186f17c34db70f172c1b6b3a1e17ed48679594c45a4ae8b717e59cd89b754c31eafa112da1dac69e51b66dcbf99116e5c4d197b34a4ec8798965c2ce2fcf51663dcbf99716d6942155915d2b2b08d196110a4a9ad39e1ec68cae8813426b45f8473f62145d9424656f0f727a2844a98736a72ce996f38e17ccc89e9b64c4ac8f56043c47a9531592cc5a4ed21e464e58d32de2e846cd331643c769a910a4443d87d1eec18244b68d517a1b6aca7a604e597f21e2fc5a4ed35217ed29ad2325754d0b32de3c4e898936253595048abe1aa9d8bf09dad263cb33026344ec6a8d3574cc869ab21ea3e8c12c243c6daca1fa564c38ddaa65bc43d4d32a6282fcd50a13d462c9508f2f436c6f2a611a768698e61da429af0ed314565ad0ed2a66e4c98c31a6074c115d5c43dcb8b2a1a62ed870c51aae785fd5d232605993961fa409a92c21ea5b8b34dc2d2699313321da9b8768fe1e2879ad39e694d488532a234888bb1112a6664ac9ad0ed2ec34ade1666087a96e29a5f83b0f5204d7878aba438ae8679e246c5f88c9aa57cb3ae618d1eeb495d2c2594b89952e654c87aaa3b61ea29a5656713d5b45bad2798d586297e1fcc79890c2574234f710e6047986097611a5e8851fa61c5b9194cc2666b478973222694dd98732a5956d2b245c5e8b71023d47986d8be1ec8c8672361ea699a227a46cac86aa661e29d867ae23cc438d13762f46d93729454c3b4b3ad2574dc9193b660cd28b4abe07c46d7335e6dcc099721e1744f4810d25642c8db14a3cc9985f982266aa88db2a344cb)))))))))
(br 82
(br 170
(k 8 37 0xb36345b8ef0b31ee9986889530c16dc1091204224af0c30642359309d9de3c919089236ba8798254795d4c519943c66448ab22de6242449d98d66433d1b6545fc9baca1331da3797a1aa2667998d16e3f83553757c4c573047986354154cf1062f55718f05d4dc4188b0f62ea5e95f0fe45c7993e1ee3bc8c93311226e4587797a3f2af86aab215f3b48708d14c6647906f314b982c9021548b8b19e65088b9992ea42855d3b2eaad84f95f2660d26a9761e66d86a8ef0da4649984aaea36caf8c516e594c1021437a76ab90f17f2b299ae21764dc43d632b20ec688bf2be56c8c91b11b5c46798e0c74ccc68d115e58ccb15f1633ccd723e1da2348f96f0c656c4297336e63cc599b2325c41b8c333a60cfc89f2b23046591b1ee244f48ef21e2f462aee11a58d4d)
(br 186
(k 6 34 0x5c43c8510aa464c68b395b1b63bd9918d2ecb99a31624446a5d515b2be61d7b0ba65cce99f37e2bc599813063dcab8c51e65944dd592ee27ac48f123e1ee988d7)
(br 98
(k 6 26 0xfd19958ccf07954c3d8d73c479898b3e31c4c5370f344455d931657844a9831823bcac85b9961da5d8e4abe1e66d8a121e4643454d)
(br 143
(k 2 1 0x508fd)
(br 202
(k 7 28 0x1423b4c0ac61faab94d6e56b3c47798333e45c7b9c3316444d1987176534c799d2b636c6a8d15b42ae9d99f35c35c55d3b4cc2667790f1b63446b94d5645643f90f18e27c8b9af1e21ae998acae24dcc695e2f63f4409572a65c4b68b79a2c8899ae60ed58cc799136208a8d8db1ae604cb0fd2da46d77)
(k 9 43 0xa685998d29ab68870f75945fd8916362c3dc590fd17cc9876b0629ab799708d3cc5b8114adb322e8534b29cd17659b0e27a268ef15757c1fa465572be29ac490f0ef5ec3c48f0b360ccf8650be18ccb95b3163cd8f08f0ef634b10ed13d58d3707b16ea982558d0b1604534350f76645353707917c2682c8f7224c985f8a62dccb89babe2ae06e29a769662dcbd8b60452445d15f56c799062ae1e2b188f33217cd59971e64588c9b629a4c4799421574ecd11375cc5bc6a8db29a3cc6bab217663cc690f157176b7917222144508a6ad6166c3877aa665c178db1ae27c4c5730d72fc5645d1a227aad8f331c3b47e8f331a6043457f176354d885d4cc0db5b5572f60795945d39203cd49a722e65cc79fd2623b4e88ab96534e66cc30be31c879ab17e1862fd530bf5ccc48b730617ead83fa6e2b63dc768f130e204d893737660c4f59162c1da9d9a23bc55cb6a662c6b78b19e60ba5ed595c42695f1da9d94d1a27d42e91713d1a4b99372220eccf8570c665ca99bd0321e48797b0ed2fc2f93318e60c8c87b16e31a7985f91956c5d877953106444cb919284534db2b2428a68b786dac63553d2ae35c999961de2be2053d0ef0fd1648caa62a663877a9a5ccde8a6a6e21e5b8ab9a229a6b88526656cbd14d159332b1872563276ad9913066bc58d8d13143c17aa695b4cc689731634dcaf16d1de09a5f85b9a24cc3c422ae213ebf9730db2e29b8afb021843bc8b3061625d89e9812846647e8ef11656cb99371862c4b8ab20395c46644536235cb18d121e658bd95e608196aba625ac508952b26047b8bd3126ac7791b1ae59c3fec698117a63cda97b14246c4c4f74ed77))))))
(br 79
(br 87
(k 8 31 0x8d23677899a9a33c658ed0f32daad8408891ec56d710d51bc19e9d8b33042b69d8d231c4dc6198a3f4c98778f31866f42796d3226545d8cf1161bc638c1119604888fd0d232d590d512a60cc39113fe13c5d9375dca10fe17c3b4810f21941a5591865341ac950ce2325d862ada46c3b57118e5cc5b4cb22e26ead8cf10a225550d52760f27995b2c25c56514d2b65883b5555d4112598952f41cc5e8f72764444a9751025b87b81b55b2363145eada2c4c09592ea5945b8f522e534d70c39de8791f)
(br 202
(k 8 32 0x2b65fcb58e09ad61c8b840a7a2b2cc88714d64435c7f10a0fe6d8fd35e14d5ed5714d27a1eaadb1e32c35d750c79ea4cc9eaa608b3bced0cf31d1b0fe2aeb493313d2ec658692c26346655319930e6343093d3f4c997515730c55cf710e45c608db31267c639c95b42246095723632c9e96d3123b4a98873264443e83997b2045087b18e418b498b3ca6bcb587b0fe3dc755572ea32c9e9c165c5b44ed8707f634c09cd3165348b9111ae2b69e99131254cd68cb2ea31cc78db5945fccc9572a632c7695b18eaa8bd8ed18a6ecb29872365849b8ef1fa376a98abaea31e6399722e444659815dc5ec998ef0f646caa9cf31263cb69751e66bc658871b65ad7313b08b1066747eaae1fc4dc76a6631c33cc51372dc798778ed31254d6905fa7635c7e93d63c3cab49775557123e2ee5550f)
(br 61
(k 6 20 0x10ca68730f12dc534b131263c3dcbd0ce2447e87babe2eaa991b15f2a69e86d89b9daad8258871aa3bc398b722c0832dcef4ec32cc713b33e4c4659992aa63c6397716954c46cc535c6650f)
(br 91
(k 7 27 0x2fe48ab630c2ccbfa663dc4cc98ae62f6c889b95b30eb08778fd266b8861d3311756d6b077a624eccc93755412a61d336343d4631961661eec1841a36af8ada223064cc9b841ab618cd488917e32c629ff1fa3d5770ef0db3f49990a54c3dc458fe1ae1ae2143f93325460aea1ee5c4534f32226b432d332c43544596b17f4ec7a85f19645caf8ba937266c183dd335dcd78fd1b6cb89e93143c3047b88b21e5d4bd0c52ec6391f)
(br 176
(k 7 32 0x5b44a876aae1deae859ad2266c383dcd51e430c3cb261663e8b131e18c3548318b1daba877aee1163b4870bf65c2cc7f0be1666b8ac9e630e4dd730d727a2ba9d95f60c61c598489da5d87993736c2b29ea1e182ad86b86191a464c50d731c574a693d2be6584ecef19e3cc6288d2365c4c18d71b657cba9595544ecab8d526eb291f)
(br 74
(k 9 38 0x9dc06b4877a9a11c46c6513117c11a3f57b644db85fa661deac8bd0910414f4ac9873046a4b498d5943c43990a2362cc830ef1da4390f17b1fa1aa16aae1de1769bae62be19e1067b9de4c47690f554244798bb0ed3f47a8bd05611cdc8850de2242f95532643c67077931574ac8abad20bec187690e20c5e96521e3e85f8c6137555750c11da628114cf0ef3549e877ab2276d08ab8ef5944f57521e5cc43b322be3cc2587b9066448d877b066a42fd4d0b320420c6521e1faab8ed09dba216c870f5594629732225d58f11b13b57c419a913b63c3dc5517621c279172ae444ba9652e63b48794d30ec0855cc7a76cb87e9b60aab1e778bf1ee664ae8832ea5342f8f14641e6778f530260c6d861a620e6419910c6314cb9191e26a4b997511b262a6b121e61cc2cd3b09620c2186f1b63142cc7929a3f833cf11b63b4baab61e21e6ac98e2ba3bc9b88db22664c09570ef20c348853ae3f4888f51da5642f9a13525ccad8632ea1da998b4b2e43c628c75dc2aebd8bf2be4dcad95d23231c7894d10e3143d4db54c214a6a3e1063dcd7)
(br 173
(k 6 18 0x2f661c4dd772b22ae508574f1186628db0cf1fc32cd71a557c3ccb107f31c55c9b93d19eba83f88b1825d4bd07f21cc08a6a3217e8d91f)
(br 65
(k 7 28 0x2aa9889daee2845ea663d46bada2767e860b262d6ba9890f746c2847d35a1e63c88d9022765889bae626e768c799630e5dc77aa616632c5e9531fc232b689da6ec08c79534f44ec2fcf71ea74caa9772ea46c408b31fa3b43d5573021fc9b8cb57c276c795f0f7554a99870bf55c799db0b6bd82387f2a617446cb49ea3cc2a8ed36c55498a1e1e63f4c707b91b2fc598a117a21d4d0a6aae22d1f)
(br 107
(k 5 18 0x2769e94d23645c7b89d9e62bebb8db3261b62fca6aae65c6397511e17aaa8c50bd54c2cd1f)
(br 143
(k 4 11 0x3b4bd3f47b98330e63c7a9892f66b4878f1)
(br 109
(k 6 31 0x3829b9fa75d5731632e1855308a33c8888537617cac87d18e01ca121e32c6049da7a19cb6865a320d27b8d52aa5347982998b1e63f8e08c527a6b48c88931a3dcae87f0ce6a4aa8f32da6c4d28d55fc43d65)
(br 63
(k 6 23 0xcf0bd5fcef157464bd9c30b35b4bb9111dacc8c722e594c48c535226eba8b69a119e9e865a9a2eaaf89eaa61ee3990f)
(br 99
(k 2 2 0x3b45e8d5)
(br 135
(k 3 3 0x15332e53454d3d)
(br 192
(k 6 24 0x31af2abe779192f69d93d11b5342be7797b32e4ccfe9871faac8ed8c61aa5d8a695f2e264cc69a931e65ce699159430e77b0615d355992621fa2e86a89babe588cb1873cc4dcc39895cc534ed13b5dcba911)
(br 88
(k 4 11 0x169276304de9332a62f433d592ae1bcbb911)
(k 9 44 0x2ae57433cc395d5b4e98c388b2223ccdc9b13f61cc408ed22e3f42cd3718760d6911926e2ba778be0f7266b6b1230e5759313307318633ce7a9ac585d8c616b4ec7790e2f663c439893f66b48dae62fe4dc77ae226e2764dcef10e74cb98bb16d2cc8d9571daaa87786aada554d6859af660c328433261bc5e87797e18c889b931e5cd6515726e1664dd8f15722c4ec8f0f111455c47137342fa9170ef2f45ad9307bad6269b117f624379ad0ef5ec63c9bbaa1aa7a855d6d35a3cd871552ba428aa9575c43bcaeb062da5543c8452bab285b55721c8882ed7b3b42f8630fd5cd9914d6a455c5ad5537275cc18410c31cc289f708ca76168789161dad088508e46c6789d89d966c787e8ef64c3ddad10e2f62f6abae618c8b9873526083c48b1693bcd69bb1e6116d1b2e0ed664779371164643188531e61c43aa6060b1e999961de5b46094d22e2cc8d98731e2a6678169554ec1866787305a144a98b20de3e82aa22464c518f11621cee84d34a204c991113b2f44286331660cb29cf3625fc5094d0f554c65a7ac697b1ea594249d32365fc3786a8ef1eac58c5b5a1653dd551912f62e84f4f51e43bc3d460986c98ab8779ee438ab8c17ec555b904906f46cb4b121421165f97633e6288da3227aa687b8ef20474c5f0cf2148b9111da1694ec4f45f9825943ddad5b43d49bbb618c2769e95535a35a2f46a9eec784ecaa942204fd9893261189d95d17f55c22da52222da7691732674c378812366b4ed8c52f6c389d9f335a6bcaab2e1af5ada92a65cc6598357c2841cc9988b26e1f48d9ea1972f6af97f2ca60cef15732c4dd530cf26e4086798a45c695111695543bcf310aac84c4f71e619cff9110963d4219531966a4239970be5cc3cd372b23144ecbb0b31da3dd3310e61d770a993d5b4ac89babe166c38631192ec2ccf30ed60c3bccb133176bb878aca44575)))))))))))))))))
(br 176
(k 9 56 0x3b5e30ef2bc465e10c620c4396f3363f430cbb3066c4da9bd0c2214488b135a46cd79cb3a23cc4dd591c303cab257c2f5f92cc3b44a95e464609b53ca63cf4b0213d2bc7a89164c26eac99b1aaee8a68b183b53b254b31ea4f458b1a1827545515f2b2d48b18f517c58c7698e18f534d69631a66e4d49dd342214c68fd39a184609930fa17cb59595b41fab490215f3bd0f099ab24f575087ab2cb83d4bfab23564389eb5212ab58588c6162cb95f0ef5a48886990a1de63877b0627a2f84a8c20b22e96d1e6154399b50fe1ea2fe9d95e2d24090f2ea4dc5d87d2dc744408d18b12f4cd8630fa3b46391b61c266d687153b555890d308cb5a9d93d2b22dee184918e1f43056b0ba43c769dd2da3f4bab2a069986b49d12be43c8d9971825b4ac9a2191554769755dc23c4dc7a96e33d530689626d85358927a63c409751a654c6390f2325dc609ae1d54f457cb315e658769372d254caf8db31e43cc18cb2d65b4aaae60cf554c79a12da1f4c48d735632c6d85d21e2da6f5532327146991b29a6284f4af2a6b885b9330ef2f421dcf3622cec19e90591e6d0857bf274c13cc52363f43bcc32de17cc98778b19ee60cb7aee2ee3cc5991b70c1e58103391a5dc79b6a1e65dd710952144ecd599e1aa5d8b19961e66989e83f9772bc4f4855b4255cb0bd15ede9731555fc444c70451745b5750b32045550f0fa36c8c94d1b10f23dcba98136a72cb88cb34666c2e8db29a34cd716d1b62f4c99812ead49872a6ae83548f18e1ea598879da36d5713b2ae624c59771a61fc688c521e2de4088daea1669baca2d21e47a8fd1a61eab885b2f616e5f8d12a65d4c38bd1064dcaf99b18e55cbb9192e65948d90f1daad91f)
(br 203
(br 143
(k 3 4 0xdb554bd9da1b6698d7)
(br 196
(k 7 40 0x17ee798b2dcad8459da1b5553523c4da9c33ba3d4338fd1550f62c65fae263c588419b60f74dcd30b16f4764b4aca2665559115335a17d8715333ec989db7e0d554d6d35e7145549dabe1fa4ec54d6d18e8d899ade2b6c18cb1692da9e8a98b2922d884dd555d44f5811535cc276ad9d31da6dc7b98d2fed190f)
(br 198
(k 8 44 0x36aa614c418b8a766ac3542920d1a4de8b4bb2276fe8a9a2250898b5a2e2e7836d6969c61ddb1ae1dedd88c98e1a63f8588fd23244533098942bd8988ba2762c57707f70c6ecbf1690ec54caa9715cc55d651a22aa774678bf39646cb88f72765b8d69575d42ee6ed550952dc6bafe2aa33e4ab2a16354c589690da9e90f13309155c9eb8a3163449e9bd2d2b6814261d3b55cbd90f1a2655a313d32c3545c4488d12c5a51572ca3b5810bf3cc54c48b621626b5a9)
(br 182
(k 6 34 0x35c836bc9898b33a6fce29c90da70c189a91e663c2a86bac61ae6099f3061e6638c505932c5657f2d634ab89772ca38ac08cf9b637eba8511a65cc7b8d1)
(k 9 58 0xd29b6509ea1445c46510227a3f5dd1063bc3488d2d63c417a30d9d16c0783b3e26fd0899134a24430c7b3762d62f43f8f71b65b9955a42145bb4233ed697f19d5ec56450a763324f51b0cdb72c0846cb72fc3c4c0b52142163285596f446c6d88d8f663822d8b0fe5bccd9b3276645c338a2b267c8db9e1d12be9e9952f65fd830da9a119e7bcc19f717e5ad5968c3bcf311907b27654cef4cc57cb4b623326e4ed1cf1da4dce98bf276bb8ac9d130246ce797734259c799b73760ec989cb266174d69f1332654c5aea2b21a3564f50b72fc4283d5596fc6e56b081162354d59cd22e684dc8ed2fecd8e0b5a4ec3d55336272ce293318e5dd5b0d52663b4fb96b35e59cec9cb3426048899336271c7b9e734a2b2ca9db2ee6d4799832be714d191b5cc2ea4dc9d9de0f6698cf0b754c1d86a8b75cc3555b22e26ecd85ec8d3b44cd9517b71454cdb36257d55058ad2604e29951a621cba9ad2ee1069999b22e2bea99cb3466b8a98f33c2464d78633220fcb99752fe44467836cb75547691b1ae3c458c7e88d1e29d8618ed5dc4eda31597142e69babe6c4c50b12763145a5fd3c66bcd49bb372444bf9633222546a8bf346654aa8d3137694ad85faf61a6c183f55c68cc08798db2365546b942658b8898aa66d454cb10ef2661555539e46cd68c5aea262d1865aee1821559535227ac085a48f2a6715b113b122d283f155266b9b1e15934a5545f85f93b664b7344554b18f11a633caf93143c4ec244ad85b17b54cc8983072314638791b35bc139cb36a444d696e1e261879b627147b9711532e26b4d1abe27aba8bab2a2beb386c5536bc315571811225d45d0c318a1540e88d0a42d278841aea604450db18a2441e5713f45a4bf1691625d57f0c51b41e4dc9696f42d25b9a22b2bb8ad953162b982348f0ca444798d163c2a67356955459ccb0ef43d65)))))
(br 178
(br 196
(k 8 48 0xae93d3b2674e08d33ae7c4fd98713b6644ecd70af18c3dd8317b72c45cfd0c5acecd85d040ad25889eafe2ba6889dac62be27a57ae20bf56ca68d715d59c6998a26e23db505d18a2c56b0b1a9ab78699b66dc4ddb335227ac989e8b729aca8408c08bd92a78b5e09519d4dd5d6345a49bb1e29ab690f0954c48891f09eb326c4b4aa627a638599632de5fcdf8290a24ec8d9f11aa5b4d486539e72cec9b91e659cd799530668cb591132647d910b10b1244989530be0f4d491f0b16ecc69990c2445bd1d526eb9846cef1e6224c899b36a5c4af96b2e659c2e8db23e54cd799321eaa8ae8af32c4f575)
(br 198
(k 7 48 0x3cca6ac6c1aba9d8ccbaa276f48988c63320f85787a1a22288f9e176c5bccf36e64cd99c5057b62fc868b3622e2e8aeb462aae68b1b726f42cc7d079a764181c94d604575dd0c5abaff8c8b0e3d421461aae26e2bab3931332174c5aee0f53556b13b29a16615ad21694dcabb2a262d48a69ae2ae63857a2226ec78ab9622ce2c5532e61a255498ada1ae54caeae22ba166574a98653c4699fa2a6ba8348b136c6590f)
(br 170
(k 6 42 0x31e654c1a0d38a144ed9f32b26e44dd993aa734e599b0c673c638bb35e5ac6b96723e45c6795f0d2644b690f0ba36ca997f2e632cad889326534d6957)
(br 182
(k 5 13 0x15e245817845796f66458c58b72302e68db08f5c48f97f2ee5cc68953)
(br 185
(k 4 12 0xd51b62fc6098f30656c439771fa5c48d8ef)
(k 9 49 0x276b1af646c6e5c50d31a433cb7b9611a4edef0b3236d18f0bb22defc8348951b96059b1b960c5645d17b2c64ed691830ef605f50fd0d526ebd9062f66e4b49632fc675ed37a15d4dc46d6f2c61142e97a19d5a5dd1692142f4469636d466cb3b222ba45c3d5990fd2f6c799b3965bd6b16343c888b393b26e4457f0f564c4eca69372c63cc2e8b4afe1a473d8113b6bc785d11636cc46dd313b644c9848b361a6da89db560d223dbd2de43cc79b122218d871593027e4de97f13163cdc8ffa762dc7896212238abd8c32b22c4c998f2fe43cc11595d443c63d5d734234788833a67dca693739a3bcba9916a430c5897f0fa73488859af6ab85888783d96e7785b17ea989d97b15d59c255571576a42bc451375d433c4133611ec388b0ce44461821ac61744c4b117b20c2f8ab90264c1ec798c35fc2cc7d11b18c6cdcd10a304879762de3f44c4b1af62f4319932ae3d65798e0b72fc5ec8f56c5ed1f0b136c4f4ad9533166b8c58489662c4ed87a94d116d18698ef7eca98bdb1e0f74edbf03c4b34ed870ef3042ba9eb520d54f5832221ea4dc9d8bf1165e87b8c08f53bc3bd8720c205b51ad35c0fd1e4b136c2cc7790a13d10647b2626e2f85fab6302b391f18e46c87abe33230eab869ab260cbd84a9b61665d8acade29ac785d07a35cba91f3260db2dd530cf56c33cc713b57c8791135262810cbd9312a61ea6d8c730263cd686bab60e42d8d33062cc798f723cdd9112fe0f42899917e1ae4ed5d5c41b9322c5ab2102ad8a698a27666d671f15fc56cc135e276ab95321e36c6b8b38ba47c4ed716543d4598bb3f23dcdf9ff3464c4c38450de35cb49b537a46cdd8fd2e264cac9575dc27631d593627942485d35e36caf99b29a55cb88ad81b91a588799ae64c145a923e43cc795334422e1deaf8af4f4ad8c73027045f9ad2225c4278c11a247c2e9772ae164245af18a54ccb))))))
(br 169
(k 9 34 0x1fa1a62ce50ad2254448c793d2aecc9a1171554ed89eb2a0ecdd8ac9955d45550f0ef332bb8aaaba56c2c53731eb595b133564e688529a554f19111da6acd79a122e6ccc397726ec584790f1622fcc50679ea35c658c52ba4dcdb05895d19eb197757c5bc3d4bf19e46c9e82c8b1244c589eabe5548b0451ea30c2d66191e31c78ada16f30c5f9110853b42d9871b643caf87787f17ebb99b0833042c45fac65b57b11b1622b2ad98b07f16c55d87133554df9933ce0ece38ef2ee5b4dd8d721e5ec3dafe1da1626a8872e23bcaa98719eb985eb5234434caf98b2d622c1de9b98a35c56d77137554a690f1a23563c5331692ea5886bae21eab68488b1ad2de8488e632c5f96e2d233cb79af2661625c58716976c4cc5bb2a0a133c7698b77c73c77ae62d2888d695564c58c99aea1866d87687e99ec78339111b645c4899629aaf8b1aba6a423d6d0d32366b90f0a14f5890cf1621e25757107b5a45ed6b39a2d6b790f0a15fc58d551c10ed665bd0a170c33c99b2a1633546793d2ae43db922e08f2c5872221822c4db0b1942ba82d98e35c2fd771a207f5746796f2be43c9ea112225d42e8bf2aa31cb896e1772845f95f1ae444cb17726233d7319912a17caf8590d35758f0b1072575a91715b58d1552f62aac694d2ba1b63c4b747c5ddb1)
(br 186
(k 7 42 0x674c52fe3bd37284578b71125bc418aeb5e2c6c08b7a6217457d551661865f8aa9da142b98aa98e0f32d29b9bf6542c5871716cc4f4d6af632a6791f16359cd08b1ad643c30caca6635a33d8916363c3d4aab2235a56c628d35b43d498b621023365e9551a6654d715b46c66c5c4b11a62d6ca9e235ac68b68b19fa564c39811ea34cca97b55c1deaa9ab312bb8af8ca9fa2c4cb)
(br 187
(k 8 50 0xf31833bcc79bf17b344c198f3361225e96338eae8aeb6a0489aaaab1a6f460c7b9821741e4a10de1de768d78b4b1263d950bf1762cdfb0d0ace228574af5c468c670c4aaa6c55f0f34445a57f06097a8c81e4ef1da628798bb64d3b1ae1e657ce19ab1827887b97b17a75cc886710e6dc3dd671761e41ad9d366154625a31371148d9933361eeee85b98a1defb84b1e261874cef33a3dcc18d76642bc15ada0b35b53317117c6bc1e65788d96eae85bbae77ce98871a27dcaf83d32221462857ada45c7898f0f72f412d6b11b6dc1fd932223b42f9db32a7ecc186362cd49730c32aa5b55b04b0611ee3ccd51ad8649885d22217a3788716935cc69b132666cdb9713221547697f3426e4999a533219c8c9fd32a63c8db0231e7e8f516d08355460d7b1faab8999635648f8d793331e6acd88ed2ae5acaf98d0ce58c789991eab7860d571de588b69372bec390f1551de638cb)
(br 173
(br 143
(k 0 0 0x0)
(br 171
(k 5 14 0x5747698f22e162678c732a1426997b2de444878d10fd122b68cb)
(br 185
(k 3 3 0x15f4dc7996d)
(k 9 51 0x1b62ecd71ea3f48b86299e0af23c291696f4e28468f11fc67cc3b6e2da48887bbe1871e5a3048962c785345b9e32c66b9061ea535a916956463c478ce1623c4850c531c8c96f2f612a68c4891931e5c41c95934476c5798735260c4896f0af5c4ac8fd62c61c5b137316354d314d07eaba794ac93321e579172de5c5a107f1aa45c2d85719e244b79591b619c8797b0d6cc8314af02d2c5110204f12c44a9996e43445789530c574b39c713d0da1a4a69c161cb78339a24448b90f5ac183695690954f4c79712ba43cac9cb2de61c8897b5fc6244896b0ce76ccc9a138263c2d9191aa3448b08d1621a21645792a63c679121ae34cb698f11668c2d8c32f60e48c8fd332784888c760423cc793729a6046d97117434416cd72f41225886a98643d5f0b19a235c8706d1fa354c104791a768c483fb3a5acc79a11a6276468b190233eea85d2b23cc4dcc535a19ee18af90a35ae59cf29a27631e6294d57433c7255f20c2ecd70db16323d7b0d343c30d33058b125346b9591162b26287ea76464af0fd31c36c7e8c7af63149b99d2321bcafb065082848d18a104e59ad39e3f45e846aba534c084690e0432bcc313b1743148b0af2764486b9223126787aabe35a428d116e1161d8c723243cbf0fd0af5ecbf8692ba63c6b84a96e61c4596d16223cdc91918e8d8578d71da60c5f9991592843f9b92321644285b18e6b42e8c121e36caf8d118a658534a110f1712c48895d17a699a5362214bf86b9330d72c4c50bd1426389e8f517c3146b88760c8b89da6e1ea5f87e9da3459b1591023d468cf6a0b3147e8b4bca7bc33d9d0ce2b2699172f63029e96b0cf31c658d730627abf8639b946c66c6a5ad1e24286288d6c45ec7e8ed30430c4794d5b42b2b1a1e3021aab493d21e62cbf8cb3526c48d8d11ae31c43b1e2da4ecb399b17b4dcc7ae2ca8af8628ed2f6b196f06b91ab695937a34c8791b36253555))))
(br 175
(br 143
(k 0 0 0x0)
(br 101
(k 3 5 0x45cb19591ea31c3b4db)
(br 99
(k 5 21 0x5b4a158c2ec913665cc2891b18a6b42e8d12ae59c705b130264cc49111ae3b45f955)
(br 91
(k 7 34 0xf55a43c9cf0ae94d255631cf7ec1e45514d6e4df84aab26d41ee6a8fa3023991104a99e2f48891720462c6307a8ef2548307ba76b384a90a276255871d317c2451b0832ec3d4db0d35b41485d15927611e9e9621af4ecc513730e17eaeb0643c4ec7a9ae1224dd551af5c456573)
(br 170
(k 5 21 0x7b684ef2842ecd70c32767696f30634cac90f2da2f4b997110a3448b8811b6464a68c5)
(br 185
(k 3 3 0x2b236c7a8b1)
(br 47
(k 5 21 0x634dc847a6e1fc6e4cf1da45c5d86f342244c79ad10a43cb38b1c360d65acbf1fa55c62983)
(k 9 46 0x21d9f7f4b79422ecb58f13a245ce797b29a72cd78535b558c4650199d37e3bc589af0fe5ad890b12142c4f505d9894f4aebb614268dad0f0b3adc8dc87a2f65c468c8b0523b6ae8eeb12174e88c59d13c65ecef14d6b44f56b2dec684ec78aba1fc3d9e513d58c58d9113d0f46b4c88f2176429112443bc5655d1eae183c55d1de40823cef6941161a67e9423bd8707a9ded883c9633b433a3048f12aab85c4779164dce186a9b63d43dafe1de1e5574464588ed2c69e8d31ea67b1e18b58da90b131e6b5830bb35c0c34ecb1ad229aae8c13860a4ac86a8f217b254ac91e1594ec5d1a31e2d48ae90a276f79171632ec438c5907af6b78488ef20468cd689ea326b8ae8489874f4d7ad61eac187aaae4443729d8853b43b4698ef13b624d79ad2ba4446bae2598ce82b2b4b161fd3b1766e4564f532245c6ad4d061942174f099e2bab58d7396444c7877afe3b4d49876045649e8fd322154398110bd3d46a89e8793ca599cb07b34c68dd108d3b41e5a50ba67c4edb907b214635af35a73c6b4f2ae2276d887ab062bac086a87a186ab96f352d0863cd78bb4ec4dd7f3144ecb597113b6243f86329a77c9b8d73966bc635630ef5ec3f43d0911941fdad3027dcab85d10e4186798d3026246b8831b6214d69872225a43129e9ea1874ec5a5592cc1e29d9621821e87bb261b15747bb1e1866c5b90cf314c898359c3b42ceae8fd35670cc78632845d87b1ea2c4bfa3626e688428bd07e8bd4f4ac9e937e59c4288c9863144ecef2de5897f3020cf4f46b98157433c5eb42312dc98322e4442f4f498f3067687e9a60f4d48f71b66b468ada13b0de1e4d18872841aa4f4ac9ad2ce9d96322c11e6a9822fe2cd571d310c1e48308235c3d4174219425d83b53b0de318768fd3143b5a93621676b4850cf46c6b56d1a25f8769671e25b50f))))))))
(br 143
(k 4 6 0x2caaa644cd90f3161623b581)
(br 196
(br 126
(k 4 11 0xa127a1427785938a3142e96d35231cc1933)
(br 184
(k 5 22 0xf2a664ec678cb21eaa8aab6261cb196d1a66342345088a4f44f5a318d344588f532231cb996f)
(br 202
(k 6 38 0x58c9d8b713773cfb8b390e1e66b99b22236c509ab16945ce38451e23d4699913aa70c5ed6f2e6674d184ab026bcd389bb5231cb58b499e774c38cb37a46c8793d)
(br 183
(k 5 14 0x5a53322e39e4f56d262664e699118e5acc98c523229a8d963)
(br 185
(k 3 4 0xaa9672fe35ab1937)
(br 192
(k 6 48 0x50ace73ce0a0517619efb9e133a15c8d9bd12269ce399b2fe6a5e50da154328612f6354e590f3ae60c2f94d30e6e4589a518e36ccc8d322e7349b9632222c6988ed1962da7a919)
(k 9 49 0xf6578d72327d4e391712233ca68d318f19eb19cd0a69665757f14d0d72546a9af66c58dd70d335e33a988f767c33c688c60893bc228ca057aba9d9317445545f1633d42e8b185a44533aae8d70be6cca685d17634c408cf05d4c4ea8d7b16262eb8999ea2bafa88ca2e2630c9421c14c4779cd3f26bc8b99d1634ec4c4999eac180ef285f13a217ceb97f22e35c699190ba33c8daba134ce9cd1633d5dd0998af534c693b39a6bc68b6a2ba362aa9b510260ced8c5262734e391b2f6d0829a79ad2c886a94d1a64c5bd08daba6ccc587f30629ab18f521c1e13cc41aaa574c8b961ae27633cbf8c51e66ac439bd39a644db9b93966d4c18d115d4dcef26234c8cb8a09895e05c4188707a16cd399b0ca174e89af0aa10ced98d236b38aeac66447a9171a614d235c1372b6822c5d8a695e46ceb9171a6b39373961554dca6ac60b65a45511b1747a96e2aa62cd79c537e33cda8dcafe644e48871a23d5a51372c43cc5b8f51626d8344b69e63bce1831232684ed91b38a6fcce8550cea766c4e09dd1aa6f4cd9c53427ec3bcb18d72855d06ab5a3beb39195ec3bc5f1dd69c58dd715d60c7a8d322ecc8a696731c1ae7b8a14440c3314e7ac6534fd9bf2ce6bcc88c723636c4389896d3c4ed0cdada2762bc4a8a133a4dd5d4f40cf99eb39c3436ae9a12364f4bf9b91de74c7a9b3162734da9913623b4e29a53063065ed31266c384a88d9425ec2ddc10b386433c871022ec888411b635c46cc52325fc639d73aa734999ab34a344e39ad3064dca69873226cc6988da622c48b8ed3962ce7ab460f54f4cb0b19e2878438af16e2ecd18f118a2042e899a622cc4ec314a123275c4a87b2d26646188a1228d822af66dc24422b4a0bede8c6b721a2889b519660c4c4c717f58c7a8b122e34c7690f322b58b596718f5ec9e98718e69c8b991346c99a9)))))))
(br 65
(br 95
(k 6 22 0xf73cc911a22bc2348108b104354650be1a2319810f267c218531ae1ee1ea35c912dc1aa578ed0be10d6d11b1631a4850f35c423c5d04132cab8c7)
(br 80
(k 7 31 0xe5ace9d99927a6ac889810ba21c449af0521e4988ed21e03d91a464af5ec3cc7308d166408c71ab1aa5887b8be11a3ba6a97a2764dcf51192ecb18fd2ae1194dcdb13b10e3dcd58bb1b68d83548d1e632c8793307a224409310621b4b89551761aa348fd1543dcd7)
(br 202
(k 6 31 0xaf3321de5baf65acde98719e2ec639632221766899317b634e08b19e2744255c50779aa6088c9ae15e5347885f33a67cb99932d621d6d08d2145549b93366c2bccb2e236c6fd0f3527747e957)
(k 9 41 0xd12da2d69d87f17643c6b9b916929a5bcc0ace302ac8b697b58c5a474d8f1e233cc6967276c8833d593f42bcac8951a21847e8291020fe6b8a22b2176d690e16f2cc10a58ac6cd8488d107b20429867302396ac96f33621cc884d3a66a5a10234692322455d30435c778fd3ca3445e8f53226c4445370fe6e599023440b7e578aa0c7ace5ea360950564884509558cd891b07b1342a8430d60a4438798ca13c338b61ea63ca696336674cd88dc9872ec3545b0b121c428a69a21aa8d99b2f63183546b92a0a423d6d1821eac661c6c4cf31a64458d3716774c2c5811196641ee59ade12a2883d01e12a39835c9114c0f86898243c2cc670b163c2c44090e03d9625b88612a308ac9fa1542551b10a2b84883bd3b2b22ec3f83bc8123caf08f1ae104318690e6794c6851236588851fa344490910f34dc98ae61622f64085317b2d64a84f08a61c2898f10e346f68f516b22c465d30b119c2451b17643c429730c6184cd8490b11b42a9631fa1fc790813b415e4686096e21ccd9b517a1e6b691937643c3cc853a658c3f8bb0ef33c4cd731aeaa8578d71ad58c9b8ed1fa1543f87691b2f43998e0fd2c46387f2ba6d81cd7b31e204b190f2d6154368230b6344318870cf634b6833c9166c769550b31222dcf30779165883998e2ec6d91218e1222c69d96257433c58b0226e3285108f1663c9b50b16342a8a68c617a535a101721c30877959664b988905643caa8798c73b41e8db174354588fd1da3d49b89164c35c354af2364c41196d0b6444688871fa36c278bd02195e2f4878851fa5641491a2f815e799111da2c48d18268c7e99b17a6589d8469812c4aa85d1da31d7109106b5c45b48107e77c4a83d112214fd88b0c26642a9550be32cb991b1a218cae97b0cf16c3d96f21e44557))))
(br 185
(k 7 27 0x15d176ae93362c7a98f3463145e9632621decc843aae34e638509b66bc3b4778a68c34dcc58ab95936d7b0ab9ea3bda123634a678778cf5b42bcabae20b13bcbd9823564c4cb13143cb387b8c51de564799991a2464ca9715542dac78c13266547a97119eb58fd)
(br 189
(k 9 43 0xb498759cbf9c338e7dccf98b10a644d885e962464e59830bd61cd5911534d6898a2e11b3bd3b05e8d353498ac608d6b49ebba13b56469b4a14d3bcc713343c34cf10af1692b2a6987204354619da1e234c4ed59314176b3b3a1a67e8a6aae12a534d1077ad24f4c58674dcd48d396f1314dcab8f323627ab1859b3629ac68fd276c780a15a5a30d54ecb59a5262344d488107662c359b90f5276e18c50ba6b4289112ae45c4290f56479b322b22764ccef3043bc76ae22095a45787f0be10cc59930aa332e28c332a31c8b90f29a46c1da4656332ac696f1bd232ac87697618e1da4a8f30ec30ce7879c1262846d9967c2848505315eb58234ed31e6748db7615e688664c695e11279ada2365a5711cf176332579fb18efb84889d942ab8d35541ee5bc66d4d266b38630be81cc199308667ce38fd1836ec59cf2b1a694aa9713561714ed3706f1aac786189d95ed886ab0e15e4291722209d9664685b3cc3cdcb0d88bf354bb1592625c57f0799a663ca6ac62da554b198e0af0793ccc79bb234c39b13061e66998a26ed484a9a22b2ab88157437ea696b14d1eab39992de6544c47baaa31cd485983c92aac87a90a0792cc1dada17c1ee9db161ea318b78b31fc15c14d6f22e62847ae2174888f30c329a344b10f312a5f96e3164c49b9551ee464799bf2da6a49e850afe63cdb)
(br 91
(k 8 32 0x2ba7b9910a62fd4d1830d535c7aace43c999e31630fe4cd591cb2c634c9887f22eb583f4b4ac643c3f5336542bc788cf3144cc35cb332c3d4db1331664ec70cd70d510c6d8bf3da3047e8571766e4f19951ea0f4acada0f62bc6d8571fa0ec5f8c616627699889564952da0863086983a37a629b50951543551b0fe61c0f4d709118c34d311fa21c409171594dc5d9111b63c8b58b3a765642cd993624c43bcd784d39e4082ccef60c044bd37632c9b88711258c3f8bb1a645c6b90f5541e426e6191a3d57113b0cb58cb89a932a5bc2cd6d1ea69c3d56b3cc15eb5878ac632c6d8c51e65c4c708d37e2e84a93b0c631c2687d17e23c850998468d7565691e358c608d536219e6d9812c44dc2983b05308c4386b9b632c5f)
(br 195
(k 8 38 0x3fe5a4b1848ada12a1f846b5a2bc319331da3ccfb9af1332d2d08e09f96c474da50f169c70cabb062c6d484cd4d2d2b78678af6ec1fa5eb6a0f334ab690226659cef076a764dcc507795e2f8769571ee3bc5e90a2ce45cb18d30fd4f4da848a3630595046962689ab21e276b5869850aae4f5710cf2ae59c609c121e3b42f8af27a2766b5632da3f58d0951d719e478c52da0fcdd9bf30610c2f99535643c689b61cf2ae468c52323bc9bb32336534699d732a60ce89811d33f4da9e132671cd48678a15c423dff13778c4ed9914d6ec218b3ade17c3dd3d1de6acd693315ec78284d312245cd28952620b45e8893a65fcd49713062c68c8b1a9a60434d370693f44290f0fd36c634ef3563455d05f0a12ecc7)
(br 74
(k 9 42 0x6849d91e5d9191163cad26bc7e9110c33b48d8ac8a13ca53591069ad2b1859b5213b1ee378612363cc7e8ed6042d24687b942cc83787e11e5e83699e1e61863546f2441cc30c9108b2bc8706b0509e6166678398de468fe186232cc8493f21a46999119e6742a9173ba6b4e7850b024f48d8fd6541fa4686f03ca766ac9b9dd0de464a12663dc1f9111dad184686b0e621c458ce1760de1ee4796658c2a88716346c14d9f1110f42aa575e50925e83cc6b10c4cdff07e0fd2858f088966338468d51ea1548db4a1762f8f629a4644c4b31a61e6b183f3522bc284989ea26629ab49da6948b8fd6341bc3546711e67c8883d0862c67985f0b32ec9988716c58cc71191fa332b487e8da0de2d8c58ce08a4381d0aa1fc3b4e591a176c9859b06444798a698a3162f9170d558c0ed1eca10b63d47eb1e27a6383cb4a4cc571591ee60c5f85734221cf293116b5a43cc911fa4ec58d5d08617c7695522413c3c8078367e4889ad06f6041fd7f062104284371a331eca80db061fa1c85ea6616c1e8778ae0fc3cc870322b21fa618a218f23c7b0ed2441e4bf34a22465155266067234f293d3262fc5d8693b47e9592362446390217a3b4850b31164dc0ad5527a1b4354790bd2440c8670bd21c3296322e21488889176314c114d1da34d0f0a11671fa9d8c53c44dc6289d9fa4642ccf10fd17c34c852226a4ae8c72b24cc6090f55c1eea6879aba444aa87e9021e44295918243c998c70ec3cc678509a64c4c19bb10243c5d8570b62fc1d88910a2443d8c611e604ac8f30365fcc58cf36c1825e93335c43cd1)
(br 99
(k 5 16 0x1e6c6a9a5bc6a9950fd6643ccef35a2de9b8d5a6617c7686595e2d63986a8b6344464bf)
(br 174
(k 9 41 0x3549987b9832cc7899f382778cd90e1fcc68cf0ae10c2e87e845285670cf71c4c56f0d09de1e4c508927a2f84690215e33c2f98f33e1b4e08bd10e6b846a9a444234b69a63328c8b5810c57b169d85358b17c3bc7911b3145bc8139a34c889ab2326181e667c408fd232c593319eb388521e70d5901e5a10915ad3b21e35c6585f29a4643f9ad2223cd810244b59de35d3369434c6bb9618d59ccc8853ba3f4408bd3021ee9d9762624642bd6d30646c1e4c118a174e39cd102694429b10c3176aa8b69fa72cd5afe29a8b84c4d33aa2f4fd94d232205370f336c6c41226a93b634ac8fd1b643c564c326e314a6ac61594dc9d845ac62c68d88115969445d6d19636c4ed8d5c4266564af33e634b68431fa43c6d981382204b88c534266c1aa579373c5a909e9422d6aa8f12761aac789893b5a432cf7b7e4443558310a276cd84dca16ec2ec6aafe196b688108d23234c5e9ae43c3bc6a9bf2763dc6b98f19e224dd86721e3048897f0cf635a50c3276d885d8fd17443cdb1376a5930a114d704878db55c43cd1)
(br 170
(k 7 32 0x6a8b37f4e49e32de674af232b48d58be5343cd6d0a12ec6e4c105d91ad89d135a73ce591b35e232ab83bca16346883446bb1a284629220913b4891a645c66c5d8f3199315370634af3bc5e90a0d59022f53332c3ccdb1990b60441e9b90aa1942f99333e18cb599d38266c58c6b8ef28469899ab215ed284cc8d2146c457a3632c6d8d518245c87991654186b485d0ae2ecca9b13a246c4496d3966bcc986d0b633c348cb1b663ce7862aae34d71)
(k 9 38 0x33a5fc8cad26c4dd981266174ee82f5816b4d29cb0ac9a69b83547ead27fd3b09e9e24dd630b7942768acb5214d3464dcbd2323c46587910217cb191755c0f2ac8f30a155cd68b4ade232d89cb34ad086dd636ac2045e8891e54ccff8b3afe2aee58f335258cb79ab5ac3ccd896f0678812aee0ad26a4c50ab9e21315b45e8c55a4850d1a7a8782848f0cf10a29a4dc8f5a4c190f07f6ec339b13525b4438cb0c26acdb16314234cde89db2273c8b9a536a214ab8b1b026acb59830af10cd78c50ef4dcd68d69b62de768b69e22da8c8509966c4f290f66409160c9b96f674b69ad27a58c6587798a45c878d71e23b4c10a12fe5bc8b8db4f4dba1135a72c2d9d737e684b68cf1cf4ec67c7aac62766b8b197f7744286956332c58dbd1373144ed571996a44ed335644ecf116f5ac769b135e43d9316929a0beac9170f52aecc9a2266316ea85a4c52849e89e8c546c2ec778c61942f84cd691fa579a9081644878bfb4a2364ed933562c65356f0c56c443cdb0f334c8b8c11ad3443025a56f1b66bce893d3563553765435c5889bad226ea69a522264cd59b1302142bf8c11da5bc5a4fd11910c2f8af1373ccd387a56d6546590f27a1a25a4ef6346c44ed690f3684d389eb1632c4f4af0f2214e38b4b4a6ac5a42d9026d470531352784768ef0bd604464db14d26632c698ef17e629370c56b4c989996926e33c9e8a1326464d5963352644b58c55bc284c115735aca84dca16644cd0f0b37444dcfd63c3467a850aae26e778b308d88a6089bb4e1a6c798d26672cbf8d70b13cc3cc9d967314564cc8779865f8ab99b684285af0f57943ccd10ce962788c69af44a2f4c088115eb68998fd6b4d585f9373b43bccb36243d71)))))))))))))))))))))))))))
(br 84
(br 166
(k 8 58 0xbe97a282c8857cd76943b8611412bc5b5bf0ed16c5b5a313e2643d8789967e4db9193861ea7796f1e95fc3d4b70c32ac644619121ea5187698e17abc9af2aa29c508769661ee8f9cb0f56243d5cf1a21ae529730d156c50495163634799852ae1863b478a662c6e88b18769e2c086196f2c634caf95b37a1f43787f18e294879572f2554d289f1e6bd87bb2a09319e2653d0de98643c5189f43a54cbd11e63cb997f30e3cc4a9d123e5e4ab9331a25686d8bf1622f49e8f30fe27cb0a6e1a23c4998499da4282bced31e2b44f8b114a1ae5e85ea82844e795530a744ad9a52e64448791f60c2322fcbd17416334cad162d685bca54d458cc50a30f72b531)
(br 87
(k 8 56 0x459da4ec32cb30c270c8d8088b2294df97f0ca1c4399793662dc8c9111f24d4c89551321d43c8971062fcbb9831ee1b417e624ed3446b87e8f92c43cc8f18e1425589d9de1820994ecd15844c4aa8ef29c21c7b0d70c723cbd0589ae5843c9a619e2ec588f11da1ae688d315a2f48887b314504688fd2ee56c3c815a67ac6284ed5bc27a6b93b312c083bca513b504468910cf254478f91a65bc8c89918e4f4344d71626947e8a126ac68688f32b627676a661190fd3c5631e6272628ed15a1e4c89352ea4cc599611a643c6393161c11a2767896f1f22dcba8a118e3dc4c8d15047795517a3149c8d3214344768ad26a2f47c8792b6b989d97f27a9b822c68a7238a588ad1da7a89d8ed1664ccb796b31a294608f734e5cc4ed7727a3d4419755ec2821e27a95535c9f)
(br 104
(br 88
(k 5 16 0x2ae528952fe744639330799eaad91f2f662cb58cb17622c5596f)
(br 183
(k 5 25 0x30cc595b0cb2fcbb8f722272cbd8730d62643d8c719e2acd88ef2be5548f96118a46c798c1)
(k 9 42 0x438b49553b41ea17cbf234304bb08d0873b48f1392643b47aabe1ea5385d0c31da4881d48d19443c77232276788469ee0de3cc36c5918a3c4a502ead23c477877222186aa8f7182294893b4cf6446985d11b3dc789bb0c321c4e4990a56d4d5847b263bc99878b1262c2390f2fa6b479b461ad3d433a053aa644c49330ee3dc77832aa61de3cca50ea29c4887b9e243c950f712a3d44884794a4cc268f30f52bead8c48ba43cc7af61ae3dc7ab0e2a62ceaa95b26e3143bae616963478861aa6b585acf31b612256ce6b12c187a8468f51ee5a56d2dc1eeaa865266294798aa9972c263d5b2a6bb8768f308da76378db23205c2fc0ba6673ccf9171390de18a99aee1dc3d49908d1643dc2b0f5232c38aa98d5c4b984b8f321c4645f91610e4cd0f1690b23ccbb9e21ae2e8b696e3bc63417e76a723c4dc8972326c4ca91154c2353728c3b41da608f52945b8f72ae43c830c4a762aa7b877aee14a4a8871ea26ea996b0ef4cc34c779161ee3d5a30f725c3dc750f126446c5d8ba39e3dca704ecd73058f10660c5b92608f3d47887a92e12a4887794643c7b82c8db21e528830d32dc2e98f1ec22e7a9960af8bf14a619da35c7a8d31963ccb30cc9ea634bea3e1ae4dc6798e1da5b4ad97d0ba2da529af3a247c889190cac282d2b182527628cc99773da3c4ed23623649848906194c389908a174c78c716e1de7b82e9ae272ca8b1aae14ac19171673cc8c8b6b4a34c6591f5042fc65ced1c908d55c129911b67a8b71de5ac295410b754c3c4990f35ccd28aab161b66087a9261ea538d6a3e17e6290f18e2548b91123234c658652143bca987690e43c339a52e6064b891112a1943b4f51a62dc1ea61a6614aa09a30f532c9b8830f52ccb587ab0624c2e9871e631c8f95603dada28cb18c530c6d8b711e20c4285d03e25cc38d319631c8f8c69e63dcad)))
(br 187
(k 8 47 0x30441a7275ce089911a3c48b9531532765558d1535acb089cac62ea22e7ab4a1626349115333e555690bd0b732c5197f31ac88c895b6142d27bb322768887a9e617c2363f8a317a16c4c98a11b27c2d98e0fe28c5dace162304b19873463dcb48ba97f55c3e4c508331cc291157c3be0ce6197a22e60858b6617acd854cc317c2f4ad9321d456da331e2d6cb97f22260c2e8f318a27c638b71465f875c8d1e2176b48615043d45b4c562429447cc118a4a8ad9356042ec7a87f0bb2046389122254c658c52842fc730c517e63c4086726261c4188712617479b2a1ea5990f35c9b97b10a3f4568ef2de29c3d8ab)
(br 98
(k 9 43 0x1462b6aa93935c972323b41ae4b8bf4ec8882fc9708633e6b87f5a4086bf9632aaca9af0530db2fc4a85d0751862fca322c3e4768ee1da7989da6617f4ec4a9bf16d35c56d7d34e45c8fb4a17d3f43486d16d3b49a9bf35e25499b122c646c9d8cf32a2a62f4d758454c99869346254dd8444974ec8c91b35e2a89d90f2320f925cd763c3b56b08f94a46c10861a1e10c3587f5ec4ec36c519aec186d8f31aec38798972fa464528f12ea4d43c48b0f92545d57b2222f44e4fd0cf10c3cd6135a3b48791f2a64cc8f07989897f3e48b9ae54c4b84b8f11fc1b43f21e3b48c8fd18e46c8f9950ea22c35c5f26a1da4a92607f2c435c950fa0ae4b8cb0c322c5902d9b60ccd39111021da4a89329c23c8f8f334c35c5188f1264cc2a85b1e234c658bd2ec3f4878ed26423c47d7f14624c6387f1ec3f4798619da488aa9350bd4e43b5631fa6b44c575076afebd97309d9fab88618fd6542447b05eafac190f13117a2e933133154659421fa0926195b30e464e099f13b5a4678cb17533e5a4d71392c6638911353c4c18771761fa4ed6713b254d887b2f634c498992222855f078a7612e19e499ae11c218bb14e094508d32c24cc3f4991da4444a9821864cc3053b3bc30c57ced2b64ec788ef4dc55417e6191b3b4699662ae3e4508fd2a6244c395f2225ac5887ea322aab09ad0bf4cc5e8789de19e3c4ed0a5182bd8ba94e4dc5d87b27c27c988bb0f632c8c8538f23c4698f30fe2cc4993313261c7795a1b730c6d9a51664ccab08d8d32fa2c5311dab787e89aa7656c85)
(br 89
(k 7 45 0x13268c568b12d62148f97f0a51e23f55f37e1dab78aaa6a2765587894214a4786b95527a4a857cb5ace2d85294161418e78b1e15f3c57509e9dac3878b2a2824eca70ed28c2946b96e46458d7310625c7b98101cced12a2fc6f5611ae9d867a6a5d44291b28219e8c8679321aee58e794e20c238971ee45cb996f55c4f5110ea4c43c8f51f260c33ccb1821ec3d4d30d74ccbd937)
(br 153
(k 7 40 0xcb1863e4cd85d2ea4ecd587b97527cc39112fe0c16347b975232444b10f730e488659ab30e584bf92e21e32cbf93b28c13b3dc8c9ae21d8b0bd2aa988b71af21e5fd530d731c448658f52843c47a92a1ae21c4988f0ca254d59872322dc9897965454da70d76249b9732f629c7788b1fa2b43d96f31e2ac42873)
(br 107
(br 121
(k 0 0 0x0)
(br 135
(k 1 0 0x163)
(br 196
(k 3 3 0x8d4f49a8cf)
(br 176
(k 7 28 0x4d47f11f5a468d570bf1b6bf91908faae6097113d386a98b49415ac3e4b72f454ce18c12648887709e858ad22dcf535a4687317515c58c5a53d32c2347903e9f26382ecf75543d4af96b0f556c245411322eae88ad8ba54cb385eb5a1ea6585740a5fcda8c72aa16c88b1e2761223e8aa1964d4a332a6344a8cf)
(br 188
(k 8 39 0x17f2a61143a9b536e25cd89a73fa2fd0189caaa3627c8528af97aba8264f50946bc4bb061cc406b39761312f4911536ac4e45e98e2da5044b98b3621ccdb91b3ce64c98b461536f5d31412765fcd1b323ce2fed19396043e4a0ab62bec28a095b272698645691ea5d4a998166c4647ab5a2723c4cb0b497a4e46096e0c336c248971ea54c659421ea2323e4c128c25c7a83e982c68b48589393d48c9851a61148b8c728233da50f1282b886097d4d45d595)
(br 202
(k 5 12 0x1d51e23791ac69bd55cc08c6b7268c4a878a621d4ba8cb)
(br 57
(k 3 2 0x1e21f42dc8d)
(br 198
(k 7 37 0xd8a6230c5c5d52947d1e23d45548d12a5fcbe8da4443053d16d5a43d43586202ecc8b70cf18236ca313916c2fa7c8b12221e22d8db60c3d4cb0be037234528556441289e8922d247c57c930da16c970bf31c22e3c4c133247c308c727cc2825c8f2bec08a98b1982c58abb4a0922185f8fe464698a135a2442e941)
(k 9 47 0x93386bfaae4f4d39ad1575d4438159862ec6ac2e27c85937a59c7355f56d9f0cf93227c3888f19e46425135272e8869d5b66c55c2f45293e5d48fb262aec187c8588bd4d49c8972b6d18194bd1263084d42c5393c65eb2217e1e2378ba2b617a3fb1619e17a6087f2ea4f59915734c3049e8aa1822b8aba222dc3d4ab9964c41fc6d85e9eaa98ab999262262a995b34632c3e53b5ac2f4911571672fe185910c16641b4d30f90945b4973b2724f299b0826d4b59b12a67e49885d2e246867c9c97ac28db2f48d95b15b62c0c99f37670c3887d2225ac1c43e9862ec1ee61afe1f22e84188f24c2369db366dc17aad89db46c287aae233e8f83d55b66468cabb2e12e66c5d9960f54f4b70468b72f49f1a527a3c8128ae19624c4b8aa07aee85e9b52ae1c4f891133624ce48b70aa6c4c897133268c618753ba0557526217a3e5530bf33c57c9ea32276408619e2b482fa468970c34ec788c10da21cb10c11c432c3d1a6664d685d222614128ee0b1386b689330e176418cb12e47c988b19e227c6d9190ee15541065897304788831a6638378479ea11cc389116e27a8c9e714a0862e8552363c4cb8592625046187a8f11861bc9f222204bf87718e1c43c85723e33c5b097182204478bb16e1b63f9110bb33c5d5d111a11e499311222366386088727c2f48313154c788550ee1e42b8cb2845f4ba82ea2fd5b11a6448b9b338a6fc67a724ec6d9352625e87b91b2845d4469024444e47713915c4ec9913923e3c8cb16954c4c4b704a155550368f13041c9550790f48c9671d15d446cb7142164c8847ad2614d685f0fe2fca085d132244888cf04a186d29462aa11a1ea6957d1e245c8f9a3092814ea95335a5883928224495)))))))))
(br 157
(k 8 52 0x2dac28f7332554be87ab4a1643b5bd2820cf67ccc94162c53861b2e214309b30fe23cdf89cb1e0fe3d53102fccf0f55fc2093d3b5951312640a755ced2fa11e5699128244498b1a0c135e7242cabed383c8c115421c630c31467bc2c87126e63c1e86510a3dc36835262744aa9112824a8b71e60653d4b11611f28c857d693bc186568ef27c17a7a9062623b4930f560c382768fd17a30c5088112627cca8a72325d8608679da2c48889339e614a09bd37e654319191de3cc9b99914663cc19a764c1821862f2bf9b6ab93916e62cc295f35a6ac9eb021da3b85d0e89da2fcab8a314e1b49891a1de59d6b1312ae28c7bb362362be2349c9da3dc539220c355c2fd5511ebd8618ef2ac0c14e4ed1b61ea7c8f33365283f45298b34a5ece89a730615c398c10c66343b9da4c48c8f31692c455b0e1692849a9e2162c487b)
(br 65
(k 7 43 0x989ab1f5ad30a624be96d3d42b8b73f66ec3f53d58c55d350bb61cdf8a993117cc6843b3e1cc4f9951ee0fd14aab9822a64c4ab0509ea4a8328ed2147985b4bf17a55cb1ab6262658608aa182aa9b631c7791911a5acb78f112259ca090f)
(br 170
(k 7 42 0x493b4bf8769462ec4c57d36264c2fd912e2714b491116d33c499191af43c558990ca584c499511a282b598f0a55bc3f8771ee6f45b8911962624e4ef0c10943b43d92a21436cd310f60c2f42f94135a29c7c9cf21e47833cef1562e8f3)
(br 66
(k 6 50 0xcd9972f268c4586f23e1ec4f56d0e64d469869b1a1642847d30e3dce88910ee614cc96f13e1949889a9fa2946796b0ad16c194ab16e3bc3b455316054888990ba2344987a9463cca086997a43c8c8c70f11ea658c1)
(br 121
(k 1 0 0xed)
(br 96
(k 7 30 0x7e87555c7b9574c4b49a50f159cd58ef1ee4f454c21c7b95a32d631572ec58c3bced21e2f5390ed272fe8de97935abe89a89a90e58c9c8b156c36c6596d25c1eeb192a13ebd84f96e1deb087794e2c69b9866d91f196134b899537e5bcb59792fe3dcd29d12c21240c81512a4dc8c86517a7c828478986498989320f155c8f0c31de58ca50ed1a621c6d95614e7158303c9531427e8f718e5ac318cb1466b4d290f1a65f4bf)
(br 85
(k 6 42 0x4dccb34c9c9871225cc4588d0f625cd89cb12647c3c8733d477911346694c197d1ee28ca089f1da294638c30ed33c4f4bb36e1322257f1532beb585ea6a2628781a64c49e9d154d8b2843b87692a1eaca981)
(br 71
(k 7 49 0xab9530c62dccb9bf31667c2fc7f0b6aa62c9d10432b45291f1534c4c38438bb6242a8570bb1e426e4f5632c42eca71534d4f50a987a6658d2de27a778528c21da3987712a2642e9110f50da46854c589ea7e87aad61624f9190f51f4788cf0f924c3d4f70d19b6a0856b2a05f3d4a30f131cad90f)
(br 202
(k 5 21 0x116678a9a1e5acb387e8c5ad2508f130e34c988769de1945b919282114658992222942e8f7)
(br 176
(k 7 52 0x17e4d4f531e5d53939a1ecb89c93061148d8b706d4f436d8b0b17441fc5b3ce61c4896f2823dc2c88f94e1ea778f92f42b8730ee0648885e4bf16359ced0f563434d370f51963e87a92a1ea5d87a91a17458c991261ea5190f13e0bf58ccf0ed2d24d4b996730257d6b0ed1122a8b198e1de8c879)
(br 173
(k 8 53 0xbe97e61ada2d2ab98f35a54c3198532e71c17a21ac634cdb0a17245ed9915312e1ec6508716447c5f92a0f525d7f0f51352f4b193d78c2fc9a96d31e2b85fa222fa4c85513712a5881624b9ea448284f574454c438fa1633b5c123216d3b54105897e5d83f4bd2dc2f458b0e2ae8d8772de2442d8f116903d98b34e219b66b44c8b11e2244b79961741f4af8ed2941a621ca99eaed82b4bd2342f47694633e62c3e97f07e2c4a985f30a1b47f0b124c1373b45086d3d49f0db2c6638284911e26790f)
(br 192
(k 7 44 0x2be76b0e664de97306f4dcc68a30fe1644a9c514e6943e9d13927a8f11261dc6790f2622ae4c48f8a31f22bec1aea19e46d6f047d575fc879311e233dcb2222ae4c85d0f50de43cb78f129433c9135669c55d6b16e0588f25d42e9cb0f65ec4b9b914a60c8daae4f89c95f32c4c476b1e3bcd698b3126148c979)
(br 194
(k 6 26 0x13d58ce98953161b6295311311e23f4f51635bc4dc9f0f519ec790f54cc18f72fa67c4f465abe16d57dfd15f2c6e887a8ef36269c4f95f3266345198f2de175790f561c9a84d4f54e45d8788aa2bed29a3)
(br 209
(k 6 35 0x9cbfabaaae4dc26a56b1a74c5acabb821b64f9ef0f5336ed8b3ba269c4c58f1321e22e8a523226a57ce897b6e42b9a50d32c455ccb15760c5b57d356186c587692a15a5b87a9262ce778b8b5a1dac387ab125e4a091b)
(br 204
(k 7 53 0xb18bd37278c6456d2e21641f85e8ce25c3e45331633c9e9b6186878b1882272e28329417243d4b70ed704c387a9a61f2b487a9415f43b4a3141262fe8c38c30ed1bd7b0a0ac6d29110ed2724c876ade16f5ec4c98716e66c518433929b86798e34a3b4911571eac189a8cf6343b56b0b49da468790cf0c33d45712611a3987a92a0bf2f4a516d1ad4c4ef1631ea2a87706f1de2e83bd6d17a4f89a8f562430c489413dc8c8f1)
(br 189
(k 7 36 0x3f9df1311bcc39a53d6714fe96d33631cc98a331e47cc18589a623e528aface2fe2a80d31949897aa996e16d30c9f1572ec30d0f0a121e1bc8f9110ba31d8d0b19dac4858ced2543b85f8765acb788d12246457cef1311ea7899f)
(br 155
(k 6 29 0x9e9ea0ea5e8cd97f3e4408891bd7f4bc85b1322bed787d0b127c3b45504f9422b4e898f13266cbcbc6234498b70fe1dc5185d18e61c528912de4d4788ef)
(k 9 48 0x13d0f15045bcef1ee0ef2c55f16f27abe85b47a962c68698ae1de3987a8aa162c4878a1e1ea6348f95f3b41ea5f97d12e43cc6ae62ea1b62f5411de3dc2a87323657ca10788a09dab18c59ea262b8b4a2bec185687aabecf87883dcc8898b1a61a82ab81b6054ed2ce114c489716267c4c9a50aa4645b8d3122618ef2be1847b9832223e47aba20f54c58707aaa6264b897d1de4f44b95f312c78988f54d417e768b48b3aae694f505315c30cb19a70e2694be8611e429d8716e3bc8d8f2a7a17ec685f8e61548787d0ed33c6b4bcb062c53915719647ca086db1a2fc5891b0a715c34d0f09a9dac197610e3b47794a1ea2d267c1bd8b31231658a7a29c5d877a822c62825099e1ea58d730fd2946bd0f2fa2da3d58d0ed0f554dd103f55f58da51672daab8a0ad62ea9a832ca9a7a3f8afb0e27a0864b99f1ee45cbe9a51e2c78ab880d6d59cd39b73a65cc7a87b0ed704af98314a5f43f86130e63cc48ef16343c5891b5e5b90131e221e779310ae25c3f98f30e3e4c18b72721e43a8a51762a67a8b124c1e4788f50c24c45286d9622f4186768de46432c970f560c3d89111a43cc38b727c54c8931a03cdf9793827240886506e1a4dd81f13e6f4b99191e260cdb9cf3c65f44c91121e61cd996f3bc3c436ced1de538bb0bd0a61ea3294214e2c4710ef1eac484f8ef2dc32ca50f51423f85089f1e434c509161de398b20d612e7a8a537626a54c790971ec78c0f21e7243d4553261644d4679732842d876b1626acf9833562a64c4b7054ced1426d8bb3c6294cf93e17a7b86795f61cb79191e21da4989886e17e468911695ac77afe1da1533b4f9176234789ab1fa43c7b9ad3121cc67867922464d28a517e1da77852b0e2dc2c9460ab9ea4d4ed17e2443c4b12542d25f85e9de2e85887d0673b4770619b619e47ced30e63c3b85d12a25cb78cb17e4f4c7))))))))))))))))))))))))))
(br 166
(k 9 47 0xda32d5726654c87b665fc4cd6f0bf9eeab89eb422cc5fd9131e362469532ce6a846cb15ccc8a663dcb995f0c278cdd9532ca5fcb394162c35c659db236c486a91b2842ae57d812ce1e855d8739c4cc5d16d20450439cc0ada5691916d302698afa6e2de578638811aab482c8cf26a43835d8165439c6f42956d5049b9a257431ac286a8f50aa284ad0b76042e9170815a46157d0b1624438a52ae65459cd12ba5ccbfac61023d446ca50c734499991132284c095615a1ee30a9e9aa4dcf28d126a26eab89ea1e1744088b94663c7395d5ec3bc2ccd113d33c2c95d14227c7391726a5387a91b2ae60435dd30af29446c9f2b65cc4cd890d561c448a12321ae6ad350795fc59cab1371aeaf86aa1e5f4505631021745188714e2b4aeb061aa4d4f31da19b5ec4596d3564dcee98926671c5389f0e261ce484908a604d996b11e1ccb18ab18e1327b98f1da9886888c9852c4b19b969434d5d59c739f92da1542e87114a2ec5588119e744d587b31229cb989f1aa0b42c95b3d2674b29791da2f6998ae946654d28d12be05a8d96926e62858cd11624f47790f1ce3b4853c430c1a5312fc605a90e72541f43ccd51266142686515619c878d11865e48c89919e35caf85d23621ce99cb23e6046396b19628cee9632ceac85f8d72ce316458aca625e8db)
(br 81
(br 101
(k 9 55 0x4e4f15d4c28cd8ae21c3f48315362cc999507a78c3e56917a21e55c650551244f57d0fd19cac85d23626a778c79423724c4adb0226a5d86b9532b646c7897127ab3866d351aeae83047698a3bd550c218233654cc7a6a5747c8d70bec68cb8aeaae26ab88f91425645d95522459c7a93160c3d5410d7464304564c50c52f4aaac20f121e9a87898d6cc4398b1392c4b09412aa18420cef13160c33cbb13560455d191f2b98ac90f0f2154459851f2554ae86b90625cca8890c2294590678c51167887a8ca1e224898b561e47c85710f27c55d592323781ea419da1866d8970aa2ec7c9551ae2842b9192ba40898825cc116217487ada1fa3a861b266b42c5911066142f87a8b236e5e89ab9e1e3304571412843f467232584ac8c51832b2ae91a1535744c5812aa2048c95926443c778ee21e35c9c98e1da8885e58b0c347cd59812b21767e8ef22231c9898d2bad28ab8a09534c47a90f29c59c6b856b161ea9e96615563cd98a9ace43cac95d142444b08591f2465330f526237ec89d12f26543085714a224c98bb2fa694ba98d30a6a44199f2b229c1795718a2ccaa8aca6a264888b3aba1de3b89a8f22aec0876ac22ae9987eb062d28f90f1f231c8c9175bc1847a8f11da2b4379730ce62c539192c2604ac83717a4444c8ef21ebb82445895d13261858a621b67a857478916569113023e4aa861142c48628db15b2b45e95d21418232a7890f34ab699f2ae4644495b0a220c4b8c723e2142e95d22e3e4888db1762cc5895934456c7886198a3044c96f05e4d41ae5e5554ccae9111674f45758114e284ac95e0f13f4214bd1424646b87695a1da628f922229caa8fe1531e47e888922304ac97523260c2b9812ae46cbf0f93c65749a9330ba5d41fd7700644454d890ae264588591411de688338ee31454c5292e26adb87898e43ced8af0d11de18298aaa2663d561062a624291930260c3bc61ab2694ab)
(br 107
(br 115
(k 0 0 0x0)
(br 135
(k 1 0 0xa5)
(br 160
(k 4 13 0x1ea9c8f72c26645f87aaea73cc78db1f255c3a895)
(br 192
(k 5 22 0x7142a8f52b65d43f85d31a4c4ae96130a664888f30f61844a83917e624c79a5)
(br 80
(k 6 32 0x27646c798588aa6144a8772aa30cb88bb2ea36c3c87ab2e264d9897182182ca9311661f44386527a20c408671ee1846398d)
(br 89
(k 3 2 0x3d4aa93b3c557)
(br 65
(k 6 41 0x715572b667c2c8f506e47cc29530f536c14d5904e64c2346d976094bc8972ea45c8d878a3214a3b9110be3c21747a93b0fa5b8490f51e43d4950f51fc304750b15a427c7b0956b49e9a50a52642dc6118e574b0847)
(k 9 61 0x1335b430cd14d48d23e5dd8f15b65c3883caf2186e288db9a2ee1386791b1cce983cc3691a47d8b016d8f2349abba352db8bc8ce1a25783c92a1a2288368926d5393422daac91708d91a2ee46d8f5a40b646b2a1e604a7c86795b3c4235691570344d4510922557d11f15e3b88d87d2b245c7ac2f0ba238469026b43ccf508f8f209430c8d11e5881b43c5352348d9191843c47a8ca18f22e3dc6d1624f82fa629350b1345391548882c51f2363c4b70f5157314788a61e23cc9a8ea15b0f52bd3913e3d814cad9e2cd8798b714a2c5850ab9e2b887a878adaa98e296d266e78be9321f23d29c860a6a254be9b10aa344619d32ae6a4298c1a364cca997f1762648c9595742ecdc8c735645ccd91118b65c7984b11e254c79cf3a622ef595d64c0c13c4be94a2c4305572a65a4308532223d57513b27216c1c8c33222ecca9b12d26dcdc9330a264c688f708c9a246c618bb5dc3a91f0f61e64f8ad98e2b63b88daf25c4e9899aa626454cb115d5d43e49506d1844e45526266d890ab93b5b4775990ea6b44e55d18e264db89cafa1e2b895913b464409850ca19c7b9753a64d428917222d28628c136c27c7983c58f2225895318f2fc970c99571e24c48d98a234ac8971ea3f82a63c9263d447897097234ac93339e6dccb848aae27c678992ce55462e031390b63cdcd0f515e2649508d1623f8b6b2219c8d8f7312464148510ca20430ac226a9e85888c846a6a608990ea444798b73aa1dcb49a52c25742f85d2661fc6190e336554c897135217c2d89f38660c4ed871975dc78c588abbbe15c309953869a8730f67143b97908e5d4c987f3125a4e991723e2645b9530f562c8c98535a2bc888f327a574b08c734a36d8d))))))))
(br 104
(k 9 57 0x16d3055934a17e3bd7706f33e258acb5211b3bc6e56d79c3cc7392e2eeb983688d5942f4490bd1da3bc610ed1548887b9776ac3bacc8abace65cb9878af6724f3965232444739ab64417e9d8ed6543b4770a20713c4798d22723d4670ed1e2d085f8bd2ec2aebd91e45c3bd3701e97a1de368c55f4236564ab9ea2e84697764c3dc9db061ea5dd870ab8ef3d48309512212a2a8e71de4dc850ac9ea5983689310a3b4599951ee6c47a87796e444af08d1de4487a8e71de232578c32643c43c46f1062aa599732ee2fc57869232564a50a51de3c43bcbd16e2ccd89373a61e2c5993356c28ab8f31da3bd410f29e2b887b94126ee784e48cbc65543782b3565ccc18528ba11a269b712a11a39d7b30a714579ad1a53bc799111324dcbe8b76345a4aa98730a6a4d297b0ef5645b5570c315e628629e61debb8c1ab61865b5cf2e2b0839cef2ae464478f10bd2ecad8a71664383d57b33a6948b93738224c79876aaa6c4ad84918a4645d8691122545288712e65c1d8572ae3d808230cef19e4ec79a723c4ab0778bd0ef3b4c32c23150f0468bf18a1673b55530643c9b9a51ee39d396243cc76a3e0bd4e4788999392365ecf516d55c8c89718a6c48faa60ef2da43cc32365656f11918a1244ed6d16d3c4215730ee1e2558650ab2de6ace986521e61cbdaee17eb889db122b2a9848aae15e4189b9021863382db0615e598ad90e276b08571121de3088d9ee6345d91f0a21542e9110e66c47c8f35743dc8c846c7b84f0c21ecc29b314e20c5e9412343c5194ec3c5910af60ce98ab96647cb790f2e64dcbd8ef0c625c559532b42b433ca50f11e63042a9393142156111b6e4559770f329cf28631ea1945e879aca694c18871ee5043d8af18b3bc4e5730ef19c8796f3264447391f2a6c78618ed31c2ba3153936c294738629412b62648d9891f263c7b8a52bcb1)
(br 187
(k 0 0 0x0)
(br 153
(k 0 0 0x0)
(br 87
(k 7 48 0xe222c7397a0e262ab65542f4c126a5d44486316e31c2ea568ca31e555950ea262529c70789cebc9cb3a65cc4edb30e29110c66786d0ca4f4398c7164419a531a2b6b799123e26439d613262c453850ab218a558771f21e47793711e2fc3d97b30646c7a8f7)
(br 89
(k 6 24 0xe755caa859ce75742ec2b3865cce997527a5647a8989de2ce2ed0f1c75bc608f93564dc3c87b2f660c7b91f)
(k 9 57 0x1572ea4f42e93b18d59cc888b282124204750c246c3f98f0be1824495a1864b8533325642c8cf9350c133c3b860a1e5642c9421861ea6d8a10e61643b91f1126348d96208b39c0ae0be619b6509750ba63cb29590b227d7f11b18b19e9a87f11f2ec33ca10a125c1dcabb2219ee386d8b21ea2b860b32594acae62fa272508ba9faca9110fd19131e568f617ab0876aaa26a0c6608fd29c1426790a11e54cbfa6e15b3f4990ad1413f5190f510e5b83f45e98630436ce72ba4442c87e8ba19c4c8852aa4a82b8f560c2b67e8bb0b71fa67b0e11915a738a708b43c6b1e61da0932ce1a4aaab28c8539621dac892217a5743c6608b112a54c7a85d2b45b51b14e2144c8592342f44390f31e25c9b9830b2234618b12ac2b48d87a9b6164cc8f32325644894a1622ae7a91927a276609412b627c46b4a14a26a7a820d572b4f70f714a5944f8731fa66c8d9192ba5044a96d21e29cf10c30953d47891b624182459532367787a85b48c8a130cc13e40aa3c5391fa3041dab6ab636c8d81b4f12c44c49908f1e430cb70589e24f84f8ee18654cab15756455c7f07f1da29c970a508f2acf90cf14e5681e4c32ecd887e8f1574574b4ae22aad689a9592622857518f23e3d8878d69dab08d690a2a6778d5b062729b98a0ad0fd27cc31562625298710a3cc244c51592847888d9de63833ead93b15b59ccb8892ae5849b93131a618f517d47c5587a8fe236c783b1e63c44888d1de1acc18f75ec08b1fa488ad2ea184a098f39c778609561d42b87798a29c3f8769ea3e49b8bb1e61e4bd98316e2148f90f1ee46cbf0cf0bb2362c4c69113125f4569754c4d6829a7a2362e8528fe47c5b89eb162b2398770a0ace558831312d2d5867b02282d289a95d1e2ad8ac95d26ac3867ac215322cf505e4dc7c8790f65ecc18f72323cd6f))))))))
(br 82
(br 170
(k 9 66 0x2ca58cb5a762dc50a0d2366f4ea84d12a276bb8f933e5d42a85b9355e42766b8ed21c5dd8b15f59c4d5331352bc4ccaf8e4a6ab68c713b2ac1b4990f256c5e8c52e629c8f9631b47697f1b646c489e518d1f44d476b32372c58308f226a9985f36e47c2667cab61d433a5fb7a2b657ca109a2f4ba9c506d9f26286d9020b48b86daf61ec2e9910fe6cc2c66b87c97e74c8b8ed0db284ad89db2611aca97b0fa4cccc8912ec2f4688ed2bc30c578bf26617aad8ed31c36ca70db5cc9b82bcd12cc3e46d9170c20da5e8910de2cc998af27c3566089132264c4385d3165d44f86323e284cf02d0f94d460cbbab605c6287f0f21ec63841b225cc398a72f67148fb2e1ee36a9aaf202e30c9a9561aea989a9d11771dac6b621333044896e1ee3b59b0af1da634994e458c6d8b30e229c998ccaeaac8468c50a21b1634418ab14e5fc2d93332a2dc911424dc439531325f4ba8bb62429c304ed1ee5d42a9160ed26a6099626a254889754c43dd6f1315c458d0f0d11334ecef0bd1da2844ec508f243cac8b218a0f2579e60c136c8508d50444919)
(br 87
(k 7 36 0x658b11aa3045053b0fd2fc30c6aae6232c78a0afa07d5046091a1ea4f56f16d1aac986093966433c730f129c354b30fd6443b4bd0fd16443c6a91e2727987698e1e69a9c30b99969987eb1a1e2988f70f52c6354bcab21da32c850cb2766345991117a438b1a6e2326884d5392b223c4b8ed17a2842c9892e64c4d98ad1193f4659b121e628acaf62ac354ef)
(br 94
(k 8 46 0xc33f4769650c23d435cbf3b47b84d2225c4cc9370825cc4988323e14cb18672a64b831c7e9422c86d8d71ea1658b0fd2a62327b90e15a2846b8f60fd304950f517e25c9b9850f724c3d8620c58da9ca7a1da26a4bada1da3f5b113b2322329a94e060abe9c9f21da6584d419c973f4989710d61048c85f9ee4083f8ed2320f69a93e2a6304b70ed43c46cef0f72723bc9116d08f09519c8f8f512e4d4c59fa2dc348911ae24c8c93d1f25ac4f8ef6444649890a1b631c878c30c725425d8f11b62c498b692227c8f8f91ee6149e86f2325ac778d750418276ade0914e4b30f710f5648c9371de5584e51b3143049a88d9ee2145f8c521e4647e8ef5dc314478438525043f85d15663cc095f19b4ec25c531261763d862aca26a5386d92a1869b89f27a2dc8c8369ee1bc7c83b1665bc4891618e1567a8a11da54c7791213b3dc3f8854cc304d1)
(br 96
(br 183
(k 3 5 0xef196619da3549b8d1)
(br 66
(k 5 19 0x1573c4779311b62dcc58bb0326f47c87914e5dc8c93327a56465953)
(br 85
(k 3 3 0x1533b49893b)
(br 79
(k 8 37 0xa630e3c47b8d723c35c932fe1fa4b87e9061e256c6b8831624649513b6644ec3516d5dc5b5730c74cc8789115735468c5091b17e2b48d0834ec9a8791aa234cd9bd0461b6ad9772f665c319190d75d4eb97f23624499aaec784693b0ac2b47e9161b6c586b9751bc768a708d32c31a4d53154c29c4685f9fa32d591572b22344ecfd15a262c686baea29c879731dac188c8c092a20cba97b3161a46588b2e22848f9733624c4ac90f13454d110d72dc3f4768f94f45649e9de1654c4ac89339a6c44884d11a18cb898f10e20c8b8c533222ca98ef14e464bb82b2221bc9e98b16e31cad8ed1e24cd37)
(br 186
(k 6 28 0x6badaab8abb3226ab883e96e0e44e50f31e1cc7e9310f15acbc8b195754c4f47b8fd25c4c57315362c54cc507d2dabb87b9315ec5f5591312324f47891621e6587ca6629c888999da1869b8ef)
(br 172
(k 5 16 0x3f49896d1162fa9c9171422fa468ef1aa5dcad9792e247c538d1)
(br 83
(k 0 0 0x0)
(br 119
(k 1 0 0x13d)
(br 185
(k 4 11 0x45ca9a621da439771aa46c4a8b6a7259c6898b)
(k 9 48 0x9c8f12323923c48ca6a2548789916d26a1b69c88c9ee67455c953fa7b4d59a734643d7d07eadac58768f15c44e4a11390fd6053d1222764f5029930148391f26743e97d27a8153b2b6b68618f725c3e58b23245c878ed23e4447e91a0d51b41f26b9067f424cf7366264b8891142254eb8613164449e89c91a3f4790bc99f63488917386134509671da6f4628c727a3f457c955ac1b69d90f2ca1fa4b8f117e5683e45f971142184768c53626cceb8ad1fa25431d8112eab9110c754d330931cf17ecf8ad1b62fa4a84a87a3d6c99172c62ae4ed67163664118cd87ea760b46316d276d788f91b386d9855c079ae4187693231a4649101e9ae1588b95b2841b4b1b4e16357d3d03e43c35cb198a4ccbb1712fa31a5e478a76458879710db4f4c6848aa622c6891f2f23dcb70d52b64e4b688c9631e27545899b0a61cc999a733e62cd597d16e5c4229951fa65c6286f33a9daf6062aae9d8b133a2ec3b4bf4dc36ccf97f23e11a5f89a9cd54c998990f12dcd88b88f15949b8489625f4c590f12a988c091926a3c4e788cafa36cb124cc0aae70c1c9f733e0acaf9df34e1d4634910d558cda89da322762b89915b25c4e47922e75cd70db6cc5e44baf61ae7148dbda27263878b563f41b69dafe0de4590f1174c45089d9315c4272be92a2f64e55313b2a6c586ba7a1a29989da6e1b654d1f222c781b63f5571da15a5da761fa9889ab4e43cc59112be2725b87c93b5b44ed3d60c3e44d4619b623e6b9960c657cc399539a2fe57cf701e31a69c78cf773c604730ed2648f8c692a65cd991716e62c8886baa66d45fce6ae221e6d5832c61aa508a9a622b431ccb2f64dc7eaee2722be1aeb69792ce3f4379d11962844b91955c8b9310bf1eebb8ad92a1fa1596b11f12a3dcf10fd6ac3c48b0e789536d531391ee488ad89322e588a9b161b65b8c09394f42fd3321e44487))))))))))
(br 101
(k 5 14 0x9c92e5bc678f33124646897714e4cc5598b18608d4e4c5)
(br 183
(k 6 35 0x588d5354ab986664d59850f12dca983b26e29c638d110a1ee438a9af65dc8c87f3061743d8c51563bc3551b08b62c3bd0f27a2fc399592223e479931)
(br 104
(k 6 33 0x5b5575b4b72be18c6388b3ae444d598936e614d897f3364dcbd9ee54c878ed0b360c628a715718e5f91926618e589711e606d2355913b2ac6d8ef)
(k 9 59 0xfd1193549a93903d1aa6d90f0552043dc61af61766286d8d522436c628a09aab68588a61aa3149a89a9b65b83147b8d52448f05048b3c58f141078962314bb5c42c5530c51aa1da30c56ada2343788f0c22dc879532625c4c08312c6464c78509e24b82c8ed1e2354a098d66421e5d8d50d557d831de0bb36c4e4c51de444309195d42845daee07f1aa504489e2314ba90f2621bc55c5d8293f4b30bb19e53878867a6226a6a98e06331c509390c527c3586dae2176bf84d07a17caf98d3662443b53d0fd23431c753460ac4984526a262cc8b3102444ca9770de23c5b8f72d63bc448992321b69d97e07f1ee354705631b433c9506d23c3548322e144a08f50d50f45b82ab322724d5891392842546115760ceb83dd352fe46c5b85507a284be9676346c519356272a9b4661ce29d107217c628bfb360f44ed673ae05f2ed770f716c2059316373ccb8be92a2724659f34e15cc789f11e72cc485116e45cc1941332284d585321e7a4638616444d48f983106814bc9df36e63c878b30f21346291916258caf98b5ac58d850b231a1fc508b718ab899503687d354c499934e0a48d91939a5c4298b722e75cc59ab6042ec329710d620ce691930a75cd595312eba84aa6236c5f91127a264d716d2ae594bb8c3afa2769a8b6ae627c58d9b32e7148d9b533a1cc298a70ca184c298b31a20cc79d13326ac4693d2822dcc09370de23c3387d166654458f71ea7c8614d527218e7b98f1164447ca6613954c6a95612e1ec1b48c9c13023e4b99ab30a62cde95b0a6284a98731fa23c9e8ad1124c43f5630f224c5390f2c4870db1ea0914ecf13324ccbb8990b2464b293132a3e43d9110f10c43c90f3163bc85062a727983d4539620b14c44789f2be5c4e89792ea1a4168a111a1345591931559))))))))
(br 87
(br 85
(k 9 57 0x244618fd59cbf873095204c48d5aee1443b8bb2de2b23f88b0fd1bc5f8a09061e4b99171da32c32c250fd1a4428488b1234e19952d64c47c98d0891da6093513143c345330fa27c9e91118e1865649e9aa1fa8c8f318a689b105920ce893512e0ac7984ab1a79424da9036114bf97d2321344587f2de34c4ed372f20d62d24a9192de25c6293d0d54d4bd0911f43b89bb0e106638aaae61a23d8b48d322424cd890e19c5650f0de45c5d8f910227c6593310a5d4988fd38eae8ac93b1fa5cc5656f2fe6fc3e8c71965d4408f926643c9896e0d318d1e6584fc989352734bb9852f24d4289370f608cbf87f1a66a8c72fa5d4879331765cce39315749c88510227c3e8ed2826448c8cb1843d40fe9daba3f4a086113e2dc8893204ecc498d186b49aa2255d2721aa588ed132644d28f92de5cd811812d227cf298d0bf234269952ee5fcb98270ee0ac498b13dc3b47a99e17b37e4ec4ec915747c98d21e4c44499130a5c45d8b110a5f42c87b32a3148c8cf0da34cc497527221c7a8811fa504a10a1262314659172fa5cc5b8f32f221cb790f34a204c49750f6344f10fd1555051f)
(br 198
(k 9 64 0x13d3a20ef4ed6d0f6b39dd10e7e4cc99f13b58c3a6b1b52262d59df1634dc24460b3a0cf17e9db82794999cd2e219ed286ab96464e38b704645cbcaba1643c47794216d58cb08e72666fce2b2638e59cb48b3b02684d59333526943b8bb0fe45cef96116e22cbdad61ff282b686d37e4ccd710a1374ece99ad4d48785a5673425849ab162d658c4ecbdace2c6c49b93421823f56118b27a9a8cca6643c448f92722826b92a1db59cbdaca19e5385745f8c10d2284bd878b02182998229ce464b48ae8f62ba2a86f09a794d538e77c505370c31dc7951121e21c4488514e4c49caee1391af59c5986f14e6fcf2861222214bd9334ec609a213b352ae82dca09aeb69c70f77742ddc321e29c4f4e726e6acd29352221a24c57b3664e4345710c1584999d31de6c4bcb0e47c58c738d75fc5757d16732c2f639c618c2aee794269191e66a8fd22e5fc4488523e21c349392e25f49890f1162ec6597919e4f86ab7a1a2ca82daaea7ab782ba6ba7a4d4c72e63b4608d72c2624cc9b9342094d99bf0e607ce59b72fe1343b8768d61da5086f4ecef97b0c130cea91137645c655372ca5f4355630c13443bc290d746c254b70b22c63b4991350dade87693e47c4d4cf1355cc255190c343c58d6f2721543d8d88cf21c658c713b4c4a08851e62243f8a71a6aa9912ea1a2588f5)
(br 192
(k 9 52 0x7b0fd4f4dc89513b3bc6988913b60c8b8f50ef162694b68c14e44edcb1872ce3f435da720c355b317f58c355890d32fe9b83bd5d1e530cdc95a0f75644ecf11de67caeafa2ba3ccb30f513b3bcbf96d07a694419112c62ba6783cb7272cd985eb4211e3b87ab0a5f445cbea7227644870d592ccc48b22da34c4ed5d5843c456d395d4574f91591de2b43f4f564c34c9d95b0d53d58f0991aa2d22c65b982308b19672fa684c198f3123ddaf26a161574789a9372784d99cb0d3625018b313b684b69c73321a6d78789125f4b89351f245c7a8fd0fd1629c88cb1e6943559d5ec3046b9612fe3cc9c93535e998788c309c9ea698e49de438598789ae684619cb1765c4cc9831f22c47a9392ea5f4c98ad99e63c779af11221c7e93e26e744999cf236624c79631ee6646b9b92fa2c4d29c70463f4438892ea3d4d48f31f24e435d5b5dc3545647ea7a3c56f15b09a9592ca814ce8b32d25fc2185999e64cd53421bc589b534a2f4f29854ecb885eb323727944edaf5ec7e8891a62b2b18ae9f25f4ba88715b5bc7aad60f54e59113717e64cc396b16335c9a9af31e6244f9910ef2b49c98e2b23d4a738a73c3790c8f66bcdb97b3ce59c4c8228b2184e58732c66e4ea8ac89a45cc39993061e270cac96634c7984199e2763bd8f0f76ccd51ea26ab789eb125d4be8bf0da1ea588fd11b31c7c99110e4e4a10a716b3bc7893515a8782baac8a104d5b4e791b0b116473c9f0b11ec4dcb734a1bcc48ad36243cd99911f23ccb18f53547e9161ea2ce568453066744f9a52e231cba97b3663e4bb98926a3dc77b2a0e0aba4d4b098b2b258cdc8b119e5b45749ab1e6ccc2a764e4565a51fa31c438d31335bc878a71ea5d4ca9915e4354568c115957470cef139624ba9190d7284d28c715929cbc89f2665dcd785934e4d4c89962f25dc639da26e56d730f547c35d31)
(br 170
(br 68
(k 3 3 0x11a31c812f46c4d3)
(br 121
(k 3 4 0x5d8850f21ae4a8cf)
(br 202
(k 4 6 0x14982182768de9aa4c4b88f7)
(br 160
(k 4 10 0x2547793b16e6c43497326e5d446885)
(br 105
(k 3 5 0x3bcac8852c69c8cf)
(br 196
(k 5 27 0x1da3a6469aa20c5b9d714e33cd886123e58c7b9dd2ea6941e8d13aa444f2937132464bd8810c72555d)
(br 76
(k 4 6 0x8c84a8963b46b8d7244689bb26e58cd5)
(br 67
(k 5 17 0x47b626889704a2144997515d4647b91f0e62843c96313e4dc5b87f)
(br 103
(k 3 3 0x9cab21aa7b8ed)
(br 91
(k 5 21 0x4a9ee608e721e594ea9713623e4988552fa5d4c888123e31cad96310a344254d7)
(k 9 46 0x2669d96734a76ce891b21e64ce99ef13b34a5ec2ed375dc8b9b9073a723bc3bd6925c406695773ee76c998951170dc988851ce43c5986f24c0e646c931765645991726e272cc89da6a6dce390f2f672d8307387b315911396cc0e2b39a112626a4191e1aeb18ae8aa2727688dae62ee894744b6aba4e424cd722e2b2db89cb662d2128550cf926ea89d8c6166c1846886272b287bb5e16624c8f0d7644769732c64c487b162346a9b140a7b4cc9b53766e40f84305925cb189a91e17a989933664653b2f6214128e7093254878bb97b3a625c429062d2c89652e6c7826e73a722cee185904a6dc8882cad20a26885ed992ce4a86290a2b24b8deb561ae62d8f15d464b991b56c23c3bc9126e594b18b491a354dc8ac90a1443c8730ee154128ed7945dc10a62a7223cc58b32e63b47f026b2260c998253261dc2a88336645c6448d1da18a3c89521e7b4c79110c2594b995958458cbd9393061aa7b99136e2f65dcc18431eecf98b0e62f63e87b9761aead87722e64c2c90f1da6cc3d8852b2154b99b95e42623dd5d5c412208ab68689f21bc218b69ee0e68883989a58c34aba164dc9733226d4b29712f243c2a8ed1021ec42917262276acad62c2262609595bc3b4304d51ce6cc304790aa5ccb788512a6dc9b8345395643b50f1694c44e47f0856443d8b4ae258c8b07b0c30e724c254bd095234c53623dce590f0c270cb191b29c4e51f13923656cc706fc3e9376f4bb98b2f23695d0f24c57d0c31aa65a325643282704a5ece49b5262774b297135a07c218232d664c3057d1311ce1a45991a1221587b9762b28883dd772d65c4f297b2364459f22e2b2355370b36c42442d15943c2347f0ee2222a87919620c408c31da47cc88852e622c6393e1674ccbb8c736e64cd98a72c64dc989712de5ace885931e46cd58652223dc4286292a465750c10f927c6182d14e5ecb791107791a6a8ed1ee31ca1)))))))))))
(br 189
(k 9 52 0x13b1e6c1ab21ecd49612ca27ad79eb1bb30ecf8be8c22ee9aa030fe2d2c48c1a362764f84ed591e64f58b0d15cc2b2dd9e764c4f5171a522434a6a93213b35468989396788b38d2ada27ac3b3a16e4ec9eb0a2eee387ba6e15918a234e729c2765dcc49aab58c59371a92b26a88110a29cb59392366e5019895e435a9b9892f21e6c39d736a3446293323660dab0c55c44ece79933424f43bd871e65ccc49ab33a694e1afe09d9e26aac627a6384f4df8453ba64ce188d34a2c23e9793163cc4fa76d88608d11aacc85f8d11aa17e7b9f234a34a6ece76443541b4d12c42fe102b3a762c4c19bb3f41de27273ab24dcd303698a5a46996118216d3146888d0fa43c4f973564788b695a4dd5b03553b3125acc291b30631c5656309aae95b1766e4be8b11594e4368850d52fc7e8ac9a60c5574a732243cb997128422e699592eeba870d3b1826247c99d2ee1944186114e5cc6a96326e5ac688f737a265950d51634f45097938660d8f06885eab62b4d31aa7a8575592366bc7c989366655018ad1e63c4ce9b131eb78689da1ea8f931)
(br 98
(br 135
(k 0 0 0x0)
(br 216
(k 2 2 0x1aeb1935)
(br 183
(k 3 2 0x11139c07d5b)
(br 101
(k 3 2 0x1626943bd59)
(br 177
(k 5 21 0xb89394ecb68cf17acf9193562155b2b21da564b2b5a2b2ba96115931c599af1fa186564d32d629cd9991)
(br 201
(k 5 23 0x77cc593b35e6fc59c9b8cca76b49891375d4c18acaee306289ab2f223cb591b31e3b48f8f91e22b4698c7)
(br 186
(k 5 24 0x9b9692ce284ca8f10d73ccc79893662b476a033da6ace19190a26b48d9112e233c59931)
(br 118
(k 3 3 0x7e8951392fc5b4c3)
(br 99
(k 5 17 0xb495930e33ce18a13566cc4f91915a6b4288551aa5c488989)
(br 176
(k 5 23 0xac9ad15d59cd796b1d112ac491116933c8b89ca6a5cc589b936e594ca9cb3522b2c38d323e6ccc8971)
(br 184
(k 5 23 0x88a7659c5755b15d5948b8ae9f22b62796b1e647cd398926a6bcc79730f64641899119e2d26b8f1)
(br 188
(k 6 31 0xcfb06ada763bd8f30e464d685885a27cbe98b0466dcac8b496d31e6a56516710a6ac6191704662c5891e17e1f59914e049ad24897a46c7e8ac99e1ab4ecb32222b2ca89c9a6624d79b33225ac7c973)
(k 9 55 0x932b2d299911b1ac349a11169c9bf1862667e87c8860f22c82508515456dab38a7448c8b736e3c43e410468a72214951e708d5647b0956242facf99d2c44cc7eb5a1fa2885a55911a11a61c259cb2fe1e53b0f3176279c517f2ce3d878a366246946d02f1446948b04578458845982464911ab169272bf9671f24b8388f3ace244618bf0f6754ce9ab23c1ce2fe22c23485564798934ecb30399e63b9110489194ecc48d28b15b4cf1390b12ce7441e8690ea24c8c9c50f60da4687339c1c485093144214f90ee2b6c491b1d123c114cf2222cc7f0fd0bbaba5b4be87b1de9d93e1891c4a10b3a76c882b6cf9ce33ce1a6a09a97ead95a2fa33daf22e2d21a22b6b69832fa9d8cf0c10b459c2f1776a45b5c711645cd693310a2b44b89f09e0948880317a3bc598e71fa6440fb1e08e2fcac98317625cf59e71166e4bf8b49621dce69af0f15f42b2738da27c509893966dcd593515a2f44798f3223e488a620dab3267c5d9f73b661c5b8bf35a70c79a76d98244589e605a778cf5ac0cf59cbfab263c8b8d11e65ac3d98935a2b4d59d12362dc7c9351e2ca8574b385997e60c6b9354e4779ab13e2724a8b70712c459daf2625ac288789a22b6b499522e2eec79190e8b3ed99113226b5650aeada3a6565a53961deb59b70bf35c5dc2918307c128b71a26ec8d88347916422cbb1695944d48f1ed1545647b1691ac2544313e6cc8c8269426e4da85f95a122618618ef3966d43d8ee6bc2fcb6b122366791112e5fcca8f93222f43c4b13541ad5fd3b29c39c2fc8d8f9356ad9a609aab6ac8460f30e2304018a11676845e9351660bcda8ef2fa654bf9175648dae608a34c5893519e18c5e9a112e5fc688a113e6dcaca3e17d39e5fd7317f6544e5b718b45c889ab366624e398f1f261c6988f15a6bc588ac93356d37)))))))))))))
(br 80
(k 7 27 0xb18f15748c9aa3049c87693132c574b33665ccc88ef0ae92217c65963232ac8488c11964d4ac9395dc9b8ad35e13ce48f93ca61c3f8953aa614ca9b32224643d96f0de164bf8ed3553323e23656cc7058a76464a09ae28256d0f)
(br 153
(k 7 36 0xbb848a76304d51ee5cd5d0d711a1fc7ca72182be84ecd74d42fc258d51bc39c8915b5d40d15653961c1766a9322761169cb661ce43836b222ee4dc8c8bb26a3d87790a1aeb8846b126a45383555d2b43bd0f0d563c3556f15b5fc3b8b09376542ecf32623b4658ac9ea26e638fd)
(br 96
(k 8 41 0x35e61c9c856d3b63c618610d227c0832f55d27a154e584a8cf4e471169272228ad93d09472c5106bad23784a86b9aab181926e1224c8368e627ab78272b497a598ae9770914d47715d3c456d0f09bab2bc8688ef2c645c4f82935e6ccd89791f263cd58b119e45823cef1666ec8d95b27a4dcd991131e464f286109a094588691e2166379b921e3c8618e72245a5710d75d47e86b91b31c5659513d2321229a8ef12e18c8b8fd1321de3284896925460db31626543f56f13b22cdc8b6ac64e4448252ea5c4be90f2fc1ce689372c62cc7c90e276988479592623bc851961fa4d4ed1392d25d4bc8f90f21b44489d9da5bc4f8252c660cb58b33266cc499b921e3dcad1591aab98768ef29c3c51f)
(br 104
(k 7 28 0x6b8f715b39c69848b061ce428699ea6e4d486d15d64c8789cb1e0975a4ef0f51ce448adafe0bd2ba7949b90f244bf0bf5ccb89911630da4ecae9a51394dc46dc10bd56c889950a26d4679c32325ad591591eabe85e85e95d186354915845649d9661591b4b12de31c658ed)
(br 172
(k 7 34 0x17d1ee204678b311643c438ef26e2b678cd32e21842f5611e62dc989c32c65bc8c85e92a06aabab38fd10e23c8c8813964c49b9610d756c1fa9bade58c799221de46c7a9121fabc86aad626e33e56d6d21ebb85e8cf2142725b4bd1deba87a8fd47c354c705f9aab985e94e27265995)
(br 185
(k 4 10 0x4e43d4cb2b6a09e23549a9371de39c3b531)
(br 183
(k 6 49 0xed0ba94e20c4298f052224fd30a589d537e734e1856ad214e459372ca23cca87b3661a4e28ed3c46a9a13a639ecc842966166639612ee60cbf9910c313263cbd2622365f8b09ce6747b8ef16b26eae91f2323e479935)
(br 202
(k 4 6 0x3c4ed1ea27a9d8c71a63555b)
(br 217
(k 3 4 0x11958cbd0cb2b4254d5)
(br 191
(k 6 24 0x26a5e86aaba17a588fd13539c2b51f2e243cbb9790d52fc5999335e214e197505e9ae10f35d635b49899114e3bc7b937)
(br 200
(k 5 24 0xbf3f46988727643c58ac63bc799c50d23e4dd98523e4f4e19192d65c47389c98f2e24f4bb90f67c6b8f7)
(br 89
(k 6 22 0x2625b50f12ce70fd3d4e38c31165e8ef2ee6fc658f10f270c6a8e391e1ee4edcf0cb31c4edd314e47c9a937)
(br 83
(k 3 4 0x9bb1e61c9893b)
(br 188
(k 6 26 0x1e29d95d16e162bb97a3b42c4cb2322b69a8698fd64c1e4610d71cce188c967162b0858b0e3bc35cc70fd5c435d9913e19e45873a6e078aceae9aa2c2b587895d3dc888f9)
(br 190
(k 6 31 0xb109e96261cd298f3fa5ad632ea6fc8f87d0fe27c4399d13278a822f49c8bf18e1e2989352ba1fa9d8f93323bc7b937)
(k 9 43 0x3c44a86a8f3574da8aeb3a14c7e8ceaea2765f89f0e70d71f2b687e9e5574bd0f516d2ba488b6b5e1e20f83bb727444e46d2ea3f43d4452321a4399891642b41e27a9a64489c95d0d346c2dd3b2320f2569a92ea1627e88d9ee4c4d7b160d3922124ad17e618ba81fa9d91b1f2445675744a8f535227cd59b916e0f2a09a570c30ca0830d4159d1f0ad1ea438788f316533c8b0cf21462c464b398958c4187e8fa22e354f09fb07a72cf79af386445a50d32248f8c793e214db93110e2fcba996489cf0827e48b8c335227c3d8f93aa47c4e4bd36246434c254bd2fc2885f996704889b92622244087a9fa5d443885664354ae8ad26234e5e8988d23dc4f88523221c9d8fe0fe5943d5892642d2b18593ae6bc419871e670ce388f10a72cdb93136274cda9751ea1fa5e8953927685743c4d75b498a1e27a4ec7aa6a2d20f14f55d2ce091354ad22e4444390f2ea2f43f4ed18647d6b063d5d0fe624889ad5b439c78a725aca086a8e7372744e196b33261da5131264ce97510a21c4653b26a2b63c47e89911633c3d8873921849a9c135e1e28d8b13d43f4ed15d3dd8509c95a754eb8f30ee43c6a82f46187f3c25ac799110d74ed6d574db8e5b0e26473c9cb0a282ba8f7262464dcb420d76ec35add9b112e6d46198b38e61c59db91ee45c8c88f0bd35c574d51836dc594990cb614f299935647c87ac674c4f8e737e4d59302b461ac6a093127661cf288f1ae47c5eae21672da4e4b197531e62cd715a32c2c49f0ed2642c5710bf5a456cfd15d3dcc98732322b64291111221d7715b1aa63c9a9774dc1962fd6712a79c5b89f30a6acd49a51e61dc9b9de1ae043ab6699ea3543f56736a5d4618b39de17eb28778e71fac486a99617ab889921e224768f926eb086255d11b4e4618ad95a4c4c7))))))))))))))))))))))
(br 79
(br 107
(k 9 56 0x693dc46c7c9392d2276cb9952e22ee32ada2b2c08cbaf218c2cc1f0b69a90827b9061664c9b90f71e430c77139114239312c26088d98e45c7398523e27631c738f356c3057515b25c7a85b47aaae7884ccab9aa2a95319618a4e4db06297e264c58cf1ce3e4aab2217e4087f0ab9aa2f47986092e46c8b88daa62cc4c9311421e4888db1ea588b483cc67d6912e744e199523669461adaad9530fe9e86089335e60cf69a33162dab5981056236638e71b61ea2fd5b0c51fcc8832aea2b29e87922e444ca8d18c533d7d0567b9b53b6134479933ae67cf29a10652f47c8c30f7694239d330a157354971621825f89ab0213b2cc6906b12c5b4831695841ac9918147c6957d0f95c47a8c7a7208e218b5af21e25ad912ee6b48b8cb0bd5d43c55b0fe096638ae9b62042344998a326314d88cf222355550f554d5f1b12ae2d65655f15d4cc7a88da725d4cf87389e9e2ad8db11b1ee2b6ae8c52764cd610c3182a9afe07c98a3dcc095f2ea54c7898208d5a53d05d4f7304c30f731c304db0bd2643c91b25425c25c99ab62ea63b1217aa0879846c912ea47cf71e22cc659412a6194738db1ec27a488f92b21a4989af2726445f97d2ea1f44087f3023d44c8cb2823cc8f8db0952f4b70f107e55f4f4ed9572fe39ccf836b026085906b26421878a32614588aeb5a27ad885b55746c6b49eac21ee4d5790fe31cde9530b12da6d8aeb125c4658f30d095d3be489612d2464239b73261fcf28b737a39c4c91b2a6aa8aab2a2363d8a9b224e4349752625f4a0b1a0f73042884308e164588772821344a9912ea1fc3191f30632c3d8f10aa1cc2f87931a2042b8bf22236c7998922e1f4ad8e72a617487)
(br 99
(k 6 41 0x1da6d9392fa7accf90f2be70cac9852c215c8c8f92aa6644985305e56c188910be644378f726e2043e9412222dc4b8bd30c6a8bf1623cc998cb)
(br 98
(k 7 49 0x359771762eed18ef1873ccc585b0c66dc7e8510ee2dc8f991102164379193ca1e62f8b108b3c42fc970bb1e2278ae8975842c4678c1254879172a6444af8bd2363b46197503e5f432e4e4a99fa6d85d90a2ac3d8588c332c46c7f0ba3e4569b1)
(br 195
(k 6 47 0x244679e22acac98f37a6b4d796d2c4be93712e1b48f98533274c3a997102214c594115b17c469ea3bcb99310fd2f4ba8f92ee17a5b95d1ce65433cc114e5843d5530db20c2cd330c6464878ad)
(br 187
(k 6 34 0x284f717e488bb1661dcca89916263c798cb0cb3d4cb876a821820f8693ae43c9897d322182ac8fd2a64e45397510a20c9b9191ce182438ad)
(br 189
(k 7 43 0xef574aa88d31216130559159664d49b90db4d4355a10db76cb98732a665c3055719f6ec3d55b09e982ca97d1da5b4304bf1374cc8784f4c12cc4f5910f560c3c47a9622da3d49a95a1e2798568d245c8f84aa622762b45d8f50c365cfd0c163c2b47aa7229c428831ce0ad30d75)
(k 9 48 0xbb4e47e89a93d3c425cad13362c564ef0bb1e2878a70f11965b848aaa5c4575370ad6242ba2b4f11022545747b10e264dc9c726e604ed9792ae5ccac96122e5c4239551f20cb6349b9766947e88d97e56c478b321e6148f88357c4dc7a8cb60c4c45690a17aba89c9b61e2355950d554c26a36c3c8cf574ef3626a4b697103c8d656850aaa6186108e22c5d8bf0bb39c319171da0ed5fc7b96b1de245310952aa3f4acb2a1ee336779315f42ec568cf0ad086469592aa1de7b89d97a18c8b8f932a348c5877a62ba85085f9da6bcc995f0c25ac7b8b497a17a4a9650aa2d65682b22e6ec779ad0c64f5970fd15a33cc58951f26bcd696b1ee3bd730ae986b083bcda93730c738ed4e432a1b4d53c41aacb85f9fa4b85e95f2b24e4329611de62c7c99615a0db5fcb5a62244af9db2726c45faa60f736c3bcd51e21b45b56b1bc119354ac9864c49318d2ea7ec118f91ee39cdb86127237ebf93712a2fcb30ef2623b4b59612a687833d9715a4182ea0aa989da9a9393162cc308930a220c4c9612ca3e4ae8952b22ec6b4971e23551f0769963bc4988313253813b284f72aa4dc4b9751666196e0d530c9b8e72629989e95d23e254db97f3622445f9752b23c55b0cf9964ec850aa9b623c398710da5fc9e8b721e2f44a8f72663bc598571e2355833043540f7354cb9392629d9821ecdf86a92a1ea9b86a9b61daba87a8c12be5689b94e276bf97323e1ea62d531e61ee9989b9ce464ad90f63c35e2364b98157ceb9bd32a1deac93123e6148b9b733265c5a5530cb29c5a5911025cc3d85f0ba12e5d867a721ee5e89da661aa4a87695560c4cc255552ba4458f0c343ca08acaea1844288f90e20c348609b63cc4ecae8db4dcab06d9ea4c4ba8971065cc538cb2f239c205bd1de7f45598916e62ca087aab612aac860ac22bed69852221825e8988c154c2dd330fd4647c8f327243cb1)))))))
(br 85
(br 98
(k 3 4 0x1312ba32caa959)
(br 88
(k 7 27 0x16d3c47aa6a354a987bab231c2b4d32624887a90a60c4ec6994e2d28886192e2826d8f91421414ec9c8850f53c4bb0f5186658608ca1ea2ec61a6e06e3046190e1ea2c8568f11aa3d860a661663bc659352de408a093b5dc798d1)
(br 195
(k 6 34 0x13b31a778830fa24c789d326a6995337e1bc78b165fcb985910a624b59830e6264d298d2fa6c4c093d169354688f31da7a89e9f210add84dd59276ae8a98f35dc4f4ae98231c87933)
(br 160
(k 6 25 0x16121e1ea9c8853061a2788ed26e2622ea7a92e1e4584c71e65947c9a50c22648d97717e4ec5d869aaa3dc8c8d5)
(br 109
(k 4 6 0x2f58f3f4f52ba6246a8d1)
(br 99
(k 5 15 0x2da608892b4508a71da3449a9532e65dc9b93312e1ee988cb)
(br 185
(k 4 7 0xfd2a62b2aa84ba621aa788950c13444c4bb)
(br 199
(k 5 21 0x2f47b8aeaaa4cc768953224e4428a70be3f4db8778f232c7a81f0ed21c54cd31315d487919)
(k 9 55 0x17a488fd326b39313d454cf119e2b2de86fd3923668c3db2e0c1565990f51dc4f46192e1f4bf8792223b427a5e9962646a87b9f22fe57dc711f2beb58dea320f20a1355594ec32c305691f24e4571536c42f4a70569ea5b87b8ad6544ec3555f2ccc4829d3d5f43d49d97f5c44f46a8ed346744c891f2fa43cde8a72326546598138e6649db1a1825f83c4768bd4f4bb1594d41a61825b4d53dc8f85a4f75643dc8f0f74444a86307b9de5e8619662feb086192e1a64985d0f11fc564af9962dcbe8f914e2fc5d917232ae86ed3d14e65c8b8b31ea5644aaea1863626a89935a0bd4f57b15f6043547ab966143f4791a32ecbe89d9da1da7c9bd39e1968d8d79595d4cc8aeafe4c4b891f36e6ecca917312d28634d526a694539b72fa644cc8b321e3f4cb9395e43d43dc7a8cc9963f4ba9e915a6143f5910fe65cbe9b131218c5b9bd32a9e9792364c48c8a995d59c2fdcf1b347cc0ade077aba9e86aab21bcdb9bb2a62769a85d2ea4448b8b72fa6644c97131229c3997f322654768fd2629b88104ecf1574ac89e9ea4e41bcb6a1e6544dd3114e5d44b8cb1643dc17e1227ba76564d52623b4539713125f4ba87f0ba2ec65aaa1374ecc69613624f4768a12de3f46597f17e1e27a97531219c87b061ea2ba3c4cc8450f647c5986f22e4d4b795312a2f4cb9953226a8cb20c57467865865ab29896f1843c4ae8ed1ee998988f517a428f311b1531227a8851f219c889831553b45543b0fd1f42b87314e6ec3046d26e164d793507f12e60c8893d2beae8284fd10a4a8609ee1dac68768f21da3b8a9860ace30876b2a2621e50f1374645bcbb17d2dc788ad2763cc4091f3124cc4588317e4385f93b36e5bc7a8d31322aa4a8488e58d530487ab247c799a21062ba6a8ed2a643cd58ae9e260c1fcf710a5d4798612623f577)))))))))
(br 80
(br 160
(k 7 55 0x2ecc59ea3b4df88f16243cc78c58c26fc2ec5f19616c339fa1e4538450ea45cd30d361c1b4930f52042fd730fa2cc1ea5e96e5ace88328795bc34ce708b1761b48d0c31ea7783f8bb0d662c539bf4ec3987735e35a488df8ae214c286f1ee17a678f923e186639770f735c6749cb123cc1c8551aa4f4c691932a38279555)
(br 66
(k 5 12 0x1da608cb0f65d8bf2c4254c50e75dc3d5590f526413d5521e31c2c919)
(br 101
(k 6 28 0x6d8f11622dcc487792e29c54d750b12cc2358333e194be90f0c211a9c86097e57ccb834d316047989aab631cbb8d50d71da2fcc18c726a9e86b8bf4cc5dc9c8f3564564bb)
(br 99
(k 6 29 0x35c6d2724f48fb0233c35d591e61fc5b97b1221f25d8a98ba20426e6aaee159355730bb43cb78ef13d6542f436d313f4c48354d72c42449e89e9aec685e8912fc3f4aa9572de4dc879662364c4ad95a26253933)
(br 83
(k 7 27 0x9e93b1e21ea9c91f19e1ceaa8f30de21c1da989821a6c78608f30755649117f1fa63cef0c50813f59505d9bb3aa5e89d98ac38698bb09e97a60b020699226296b0b639898a1e1da338388c11842b26085521e24cca9191fa60c4b87926e19c799391f459847cdb1ec30d330f5182c6848aee0b133c83)
(br 64
(k 7 34 0x58c3e97b366444a99bb2ea164c49912d6554878878a99e2989591ee1aeaf8f308a17a7a862b1e0bd35d770d723425c78b2a12e36d1f0ce1ce5996f15f1e26787a9060f23c4ac95d1da4dc4590e17a5f82ec6d26e1d4cb98f1064f4ad84d2f6254598870fa7c8ef)
(br 98
(k 8 34 0xfd13b0fd36d5d15d3c43c4574378d32449a9d560c30cdc8d637aca876ad626439c590f1234c88f91952c617a488f94e41a6489e62628f83c4d71aa1da608230d66748daee182674798f133c6093b23462c8b37a5ac1697917a2dc2c8cf0b647ce59632366444b99732aac859c78986304768972363cc879de1223542455911935cca8aa0f213123c698698c35e46d0b258c8887899e17ebd86b1de22c9b87f17a3cc7691f13b3f57d0952b25f4379913aa54c3982326625c768f310f2dc7e8ef26e6546db0e0ed3043f86f1e62624bae60f29163b4c12fa6744c4fd2ee3c58f0a985b9821ec8fa623c48d8fd2c6b78b19311861e6ac9d1222144ce99517a3f57509d9ce3b4778479823cc7895a2b23e45b8ba1a64e47896217e2deacabe23e35cac99d2b60c4c48ad17a63cca9771de3e571)
(br 187
(k 7 29 0x46cd717a182af9223bc5d9ee1ea438bda3e0f6a986aab62aa54d6f0d56144d49c98531e65cb191b754244bf07b95933a618d72c63c9910c11b43057d1975c43057515d6244d5730f54c43dc6b0f14dc7e8f315a3b41e4b1)
(br 153
(k 6 29 0xc38ef3047898635c8786baa65cc7a8a9b0a4e43d4870f162430d370f55f45556f0f61853c4ad1fa5c4ba9912623b4798b117e63c368bb)
(br 93
(k 9 58 0x7e8f507ea76b48c087a9fa34d391a327ab882e86205c1145911219eb18ada3e3021fabca6a07112a258c10fa4442181e6191e118950f556c1dc5904b64c56e030690f4db9cf0360a408c890c33dc2f4392c61f4df9110ac1dc7eafe15f23ed18ce11b3d43f4236cc2f47a8619fa46d0182c4f5634b585881e17a2c9110db5fc3f45d12e61c6b05a4cf3c46991a1ae0f726a589ea1794e4992bace867b762fa26a5695d2ce464b583108b08cff9fb36e77c56d63072234dd8673864ec888f91ec1a67e8bd2dc4e49d9d53023e42f4d718c7384d49c97a35c1e8ad1ce3e47f1811ae3d5850788db3d4610e71ea3c49107f1822ba4a93d0bd58c8885d2d219ceab320b195a2c55b24c3d47909daae1a6b39ab39626ab5847b7a77c498d70c62dccc99b1f26147391f35a5fc68da7376c889a95d4c455c35d5f60c8787a8db0f25ac988093425e4cc83d232644de84b12656cbe8489ce11e6090f5641a335cbd15a0466d86784e1e230c890cf19c0b86788f26412c590cf18c35c970ad6ec8f8550fe2b6b18e18d643c3c8b61fa4641ea6dabe15a4890613930258d5f2fe61cc191f0d74d47e9912f2635750bd27a304739831571ea9a90f2324444c8f915a19e9d9661392f458cc108615b57cd30c11f43080b12266c739bb23e43c43d3110619c59af62ea39c3d4989a6b784e59f1065fc9d8c34dc15757cb58450d6614dc9592f25bc5a4973d47b8790f62445706b2b619c3d48b0864f4788bd891564b8878ad62beb18739261e24198d0f21dc2b8552362dcb78f92222f83e4972326acb48b71ee19eb18d1a6e5bd730f1624798488fd1e2255950f52fc39c679351f22542c9890cf15c8789a922768c697506d4e4ae91f16e2fd55)
(br 88
(k 5 26 0x788bd08b4ec469bb0ca114599192f2174c187b16e634498d50fa20c7b86d09735c605391de3cc7c959)
(br 91
(k 9 44 0x1ea9c95d3126347b8731672be7886a95a6446d8e72ea091354b185e9ae184449820b636d871536ec57c7e90613d3c4608fd01b1dc418950626ec888e724c2be1aa789224686a8569e23044c86f30e20c8d87718c4d461a1e182b8845d534c41ae788f70c13f57f087aa62fc2b53b6547783c4f50f71829d8db33c2be254c10ba20c7b9950d534c6548d0f70c460cf92f24e4c89b337e624a99312ea5c4778cf15f3d45713113556d7d1535cc1ea9e9811fa20d6f0f70d718656cc12c61ea4387b1061755907c9ae3dc9a858d3d1fa2ba2ca762b4c886baa62fcba97d0ad21c244631de184188992625c4791352b22f4189832f65bce197332a3f47c90f2cc5eabe56cc18310ee6ec1bccf30e774db88326a664469e532a186ac85e9de45cdf8f915954cb985eb2e4c446cbf0f162457d912fa5c40d96f2f221c7a87895a5d4878fd5ac1ee9d9391f235c3b96f2e62b4ad8e72a617a6d9750be1743f9310f66547a97126e21c878fd1f41aa5ea3e07392a21cc11f24dcb797317b4c41287b8f61ee3f88cb721aeb88590c11e4354b3312154c897d2eaaa8f3)
(br 89
(k 6 27 0x4a86b15f33c3c9862f43f9831ee1da438590f66545f85d0c12447a9391e61a6354ad2e62aa70cb487aaaeb78aa88b47c22c4ba1e1ea1826aaf62c61b4398934dcc48fd)
(br 65
(k 6 28 0x11f3544389895a15c7690f23e6accf1f25ccb18db0ed57c2f87f1ea64433cf70ed1e458d6f0f61cc9b97b312164798fd)
(br 135
(k 5 11 0x1ae7eac65ac7797334624c2b225cc14c468cad15f3b4c495b)
(br 73
(k 9 53 0x4d418c61aba7b93709622c1a6464af88d4f4f10c121cb88ad9ea1ea9c86353d6e4355950c11b4798618f52b43d57d19917ac8835c910da655551353b4304aea620962fc2a8312ae45c13c6f0da1cc988591e61a65692e2ba15a789de304bd30269ccc9e711219c2584d1f256c2882f3061548b9793a218cd79192221942e8ad0f7244ab9d52620f53546b32225cca8ed26e164398ef1e6c389b89e9e23d430dd50f1614cd9e7222264c387512e5e4768c2b221a6389830be1849c8d726218cdc8f30ad3bc3685d05621c770911993dc438d717a17aac86b8da1e277878a723d413c2b1576543c5710ef1cc3c4348ca1823084b9321de98837a6e096c18f31f23e8619311ea8f87a8870f52fcacaa62b67386086b8fa14c739311e24a83695d1e23f83682444688b0ce56cc299132e6847a9aa35c3986a95a2547691732a47c2f8e730c7b0911ae1ae3791f0e7564309950d74644685d2723cc3d99130e63cc18ae9de0c64b86d2e254c9897d10e3d42c8ae0f117f3046b8f526246ca98970a6254c89862fc439190f647c790b197a2b63f8e73f41f2608fd2aa39c3c8571e6444c68ed5d435589)
(br 74
(k 8 49 0x36cdb3bccf304dc97513b19c2897f0b21f42f9110ba70cbd8cb92e186468778b6122aa8f70c33544f498baa2ba3f5630e7276ad839cd360c33d870ac92236d850b1986dd8ae8fd15c58d910d310e3f8b49ea1b68f8f907e88d34c678c14e46acbf9913725cc3784c47e9866087d2364f47c9395f430c7e845a625ac7b9872ea5f48f9d51cc244304d51dc07d3f4ea982564aa8c785a4c82d2be9ea0d4564e71de354aa82d0721cc2b9b92fe464dd8f90ce5cc9d8f62b65d4ea9c10965f48d9ae1754c59511f018cf9244d563415d4f47e9822647931211a2a8468da3b4788f3)
(br 75
(k 8 32 0x21c6b86a9ea182449992aa0de9889a8f9654354732c60c48c86a8aa1ac1ac76b1a17a1bc7e8fa1da3f47aaea1e24c4ad0ad9864885e8871163d84e4c11ae1821ac911dc4e51f15b23e1ad5307a9fa3dd73035c712e26097537aac8488d731e1facf86bb0634ce70c10914ec438fd0f64c4570489a64f47b97d1641bc568f712235c8c8f11b43dc8d8bf0d51ac3b8553a2654bf8710e662c8b87ea625d43697331a3b4568f10ae4447386f0fa3f856b121ea778f3)
(br 195
(k 4 7 0xea3d4d31da3d47898d32a678f3)
(br 126
(k 6 28 0x4dca99a662cd688d2ce17a9c96f2362449e9630f16344d595030c4334c9c85d0a22344896f31acb8618ae186378619da272be878ad634e57cbd9b94ecb997f09aa62778c78c347c2443f8b22fe3e989)
(k 9 46 0xed36da326a6d88f4ecce89a8aa1443786d9ee7744d51f30a64423d591695cc55c7d1594443b56b08f35c259861ae31833cd71da6a97f0d763c308368d32fc35c36a723d4e185f0ba3cc3f84ed691ea11f3055707739c5a55d0c15645a5730fe18c298cf8d34c42b4551e64580db22cc310e609311daaa83046b88b3544393115c1a64c4e59ce2b47b834ce74e42d9731da26a35cf1098916c788cac660c46c2b4f164423c630f13d430c7d1e6488236ae9a636c8c96b2de4c49d858cd53c43e8ed0de444a99c337619cb98632fe3d87955d26e864b79533961a334d310f2186c88570e67542a85b0ee3c4b89cf3725d4bf98f2e60c2368f50fa0ba458b48f51a6be86095a236c18ed1e67787688c9b65fc5f9551de1a6b18d727a18239d3965433c47cd32b657c7c8f51aa15421c7f0dca6256869ac62625f8f311f26aca8b1a322724dcef0489161b4218871da3cc6da7609c8c32f4d31ec4ec78b2244878856a620c134d5927633e8d9190ae1d41fcd719f58c799950be1bc3e93217130a05aacaba4e4bf83108b154115730789a63085d3963e4478438961aaaa8aeafa15c3191f077aba98822cc11b421d8303d4f730c319850ae63cd70553aa5f59715b0deb18698f63b4799912342fe57cab8369ee2fcc30f61b6438310ba1fc308f30c65f4ea9311da18621d551672beb789db0a27a5742a8f3332355a10ef26aca8bc955346824dd98117e3cdbd078a624f5530c306d4f43e93219e6b89aa3e262b98619ea182c183b4c11ce3e57513d15335591272c680ba4c44395b2c6634398573065a4c791f0f2ae9a609eabe459b313d56c3d8492f23bc8d97f372094a99e23cc309710ea36cbe97532a3b45913d2c64c49d8db31a3dcad8bf0c26ec2d86323e1fc7a83d4914e43c58f2fe5cc3e8f35ec35589)))))))))))))))))))))
(br 83
(k 8 35 0x7a8f127a17e4886d3024d4c7873962584cc8591f20dc3dc788851b639cd10ed1cc8c8ef0fd4ec58cf30d15fc244438d15742c43c4fd2fe5e43e9353022b4cf07a96259868ab223e2aec78bb1ee3449e97a1e22ae738ed0ea73c55cd127262c9b834498986bd8bdae61841622f53122c59848b1e2623c87692e0ed55ccb0c31a23b56311917a4289d9761e28f87896e6086d8769822f4c48b71662344c9191de3dc5d87a9a241831e698ed1532d6789ea39cae8c12323bd870ef1da54cae8b11fa5647398726e63ccb87b0fe4d4baaee17530455c5d91921c304ed5553154cef1865c42f859332204b988511a6c4be91b1da3c4ba96323e1fab5877b0617e60cbb22223e6d8b78f612e5e8458d31fc23cf913b3ccc7861996174c50b12b24c42eced1de2c645a1e1222de43ca991115a624c295526a21422d950765f47c8531261ec2e98f10e634c08830c261c5e97539c7aa661a636c6897718a32cc7)
(br 89
(br 98
(k 6 48 0x43c788d622cb782b23213cb98313ca30cc887d3765dc7e87721e654d59550b22542b2738313ca13c9707646cd88933123b4912d663c8f95f0f658c888bd19e26e6985f9761e2ba88f9e61747c87f18e1da658d5)
(br 86
(k 6 34 0x9933c3c4d33066fc34d8b0ea3bc4ed5f0cf2dc32c970cf654399c321e5dc8c9111a2162618aeb0a1a2bf8f918221e9985b26e17e7b8b193b4f439c792f6186638de8359866a88c9e62823551f)
(br 186
(k 6 18 0x3f4cf0c323cf1196879392ae0b46b97a304cb1da2146795d0b246d55095131305771635643bd3332a31cc49192224dcbd8f3)
(br 187
(k 6 27 0xf091718646c87a72196768f10f75747386097e1e48c8731671552766091b35481d6b0bd1864c4ac90f0f2378d58d3a7659c76ac626243c4896e1223dd7b1355bc3b5891de2ae5554126e3f42b26a8d731c3d4f3)
(br 74
(k 8 52 0xaf9e255cbd2721deb098f3567ecb79352be45cdf91f35e698789ee0313d4550721a4b287ab1a0253d5831595fc4f45b0bd70c1e27a8a21a6398af8c223e3a898ae62827697b0da24c1693713d354355890915742f50f23230c7c86a98231c99862c9d8f957c70d570e759cd993115d5f43dcc32661eaac85ad7f664574b71571cc8d98918e154a09ae27611a9891f1f25942a9892826e460d8d0e6644e186aab231cbd97d1daaa83f4bd2041aa35c789823d479073982888f305e9a61de7a85ea763046390a0d735595)
(k 9 39 0x1571e2688c30fa444389833166142d9ad37e43c7387516e564245b11a62ae244618973062dcb78bf1061b4c29b12fe47cb990f1ce7e83e8fd4d43c5812624647781fa9c93134c55cd70974ec1a64ed3958c7684288791a6891107b9ae3b57f0ed11a3e8b1b5635658d8309a8973f43f5c362c3f4b71a54f43dd732325e8245571da7c85887b9593457b0f91ce3f43e5311deae8738769a21da45a661a69b87918e26a26a35c77aba344d509da7262c4d4f71de26ab79712fa1bc2b98d04a1543c873312654638d51e66fc8c98f2d6aa8768d31aa21e354699312c40ad3d16e16cb996f0d31de2ec8dab22ae35c790d55ec4c48517b47c55cf71373f446cc73044e4768fd0ce614be9b739e604ca9bf0ea16c878971de3e4ac95d0d13043c8779aa31c3bd310f94d42c5ab0d74cc3b46b8d127210eaeaaa658a09550f95746091f0f11eab19b105db863b5570f52641ee609351d4304e70ed46c5858926e17a5b9191fa3bc3c8c71570d73045acbf23e3bca09aa0cf354aa933356584078c7186879261a2789ea2ae5e91b0c21e26588f2223e4b08750d725c7696704b9eeaa8ab9062fc3c8ab93d35435559058b1a778554ac9ae32c59cd55e4555890911fa5b8b38f70d9b22c391b3566b45b8ef312df86a8f1356b9878b0a0ef3dc5d8d51e23f4354ab9da182b886ab122ae8f9855a43543e4c11ee3b468b062762f2c1848ab26447e9852223b4d5b020bd32c5da1e1fa30a3dc7697a22c6a8fe19e1a24f4f52143557b0689ea574608fd1aa6987687b0f935c7e91b31c37e6aa6e0f158c23cc31824dc3d90f3126acaa91b5bd5f))))))
(br 170
(k 7 29 0x304639770699ae20c2a977186738738613e44a879264b49910bf22cb985513543cbb05f21439c870d519c16e48abe262b786aa361323996d19e1ce17a9d88b3bcd8830c5e91f25cf70d317665848899504c78448975d4768f3)
(br 96
(br 66
(k 4 13 0x1a22ec769222be498cb1e25d4638d32324f47c90f)
(br 183
(k 6 27 0x5fcaf9865d4564989622365f8571ce1da30c9e97626a32cbcab6186bd878b1e1da4193711b3145658b0ed58c4c5990c32dc62d330e760c2dd771aa1a6b08f918e1ee68919)
(br 176
(k 8 28 0x10e3e4d68cf1ee46cd70550da618891593441a25755726430cef0bf26e62d3321e0b11326b90610617661af616e564d09b92ca61c6049959c47c7793919e57c5fd591fa31487af22a659cbc99718a5948b97730e58c8795b23eb583f53b13234cd09372f61a4b29a911a7746887eac647c2c56d6341e4628911eec78abb1e6b9330e61443c90f09a184468f91592766298d2f65ac7793d1167ac9bafa0d531a5b47b8d12dd950bd18ab883bcc331c18a4f45b9aeba8bcae6162658ed)
(br 185
(k 6 39 0x1866d98106e6742b9a12b26945b99926e5fc4898b1ee1766289923257cd58f92666c4be8d12c62a69c8b3aee31cad8488438b12c6619962a6b5861af62b277898b5a17659cd516763c8d983)
(br 189
(k 6 34 0x738b123c7390f33654c7c89132a3b49a9172b246ccb8ef1aa6ec2997f1ee25c2d89916e4c4bb98606a2c43b93120c2ec5b91b23214c7c9970ce1a4268512c634cbf0ed1a6c189db1e47c318c5)
(br 98
(k 6 30 0x39c7897f3c66ec999ad2a6564b395f36243cbbab65ac0c8d522246c4891713233c5a48b08b1de5b48795b1e23e4b70991225d8ae88f1de568289313f4658ed)
(br 182
(k 9 59 0x2d268456d7d3f607c1b9cb4167accd9dd38614ce69b33766fc419571764d43c4f708b0ef21c8d13b4443c47118d58c4d4ed09caae574ee9352be162575793a22345f57108d1c4b19c32f43bc6d9311ce6ecdfb161624ec3c55b1223b5ab08f3e422d7f0cf1da4989db0e67423c389ae2728f81fa9e8ef1e25c4ad2ae47c1b4d77244647cb2a15d3bd6b0bd26a6ecbf9a132a634289632623c4888ab9da6b47b8fd6e42f44585531a0e4288471263f42d83f32a6fc6d91f1a627676b1e13d4e4bf98b31a1450f0db1ce1864593527a6a4d090f1daa983c89ead23e4d4919092654e88f12ba3f498877afe14c4198731e4445a4d75d41e2ad8ef1ae6386388f1263dda506d91935c970b12bec18778713ba594d693923e56cb888911aac8570c218e998488930e26a84883a9fa1de9d8ed1aa5f87397f23e35a6aaee66425c6396e08d39c0e4f116e11c9986d9da3bcac90f17e6946395331e34c6a9a227a2c4b397d3566ec8883f2d658cd69a71e25c4248fd2ba6bc1a9311060ef2b498aea2a6c784897e10ebb90f1a60dc3195918e60c6b9990c234499857176694cb)
(k 9 41 0xd71a658c878f123230c4b97935e17a4e4c09332ce6ec698ef26e5885a42b232ae83bc951e435c77afe1623447705e962574689262b63e4de85519c2d2d28d61e23086a8da0fa3444a93532e6ece48750a61dccc8610f220c2d9371de4cc3dcb7264574738ac8ef30c8b0c36e42c4730d33f435c35d692fc7fc56cb10d33f45b8bf0e724c788790c21543b90e07e8432453b1a2264890f10fd30c7c8ef54c3f41fa3c53b574c08abb4a17eb49a70f71aee183e8fd7f42c46d13d62c2c59b3662d29988b1692becb868bba2ae8789aaf22ba7787eb7a1a67c93910e684dc9536342ae5646a9ae8f8468b38cf3bcc38d72fe1cc1e90f26625d3109aab63f47b9871f247c5a5532ce1543b8730f2634288f12f211a5fae22d26343bcfd0ea55d950d716e2725890f0b14f4308832d64d42dcef0ae634459370d31ae9899517e26e2a8730f23c43bafa18635cc70bf3b43b6678ae8ed12a5a4bc82b0ee58c4481b26a4e458c791a23dc7783c93908d58cb49812b655d5f30c154f10e724c5e48317e18c698e683b95d1ee36c5fa769885f8e72bea98a98c307c30d1f0f72321e58713143c30c9c95f1de6384892e176998b489160cad0c58b14c49c95d1f2464c18d12665644c8bb1ae6585684c4ad34ab488d2b61ae7c9373422642326b8d55943f5711315f43e4989ad67433d8b0cf5fc4e58303e4bd35c3c8c724c3551f09116ccc8389a61ae658489da4cc68b1e0e713b60c3dd5913b66c2b8790aa4cccb98b2ce464da91b2d616cd70f1186a9995196196778468932fc988731da15f4ec6595a26a9b8fd1311ae6386b8e71a2c7aee1d54f47c9572b626e9887c8b72ae4c44e4f735c35cbf2222626586ba663b575))))))))
(br 98
(k 9 48 0xac93930c4ed310fe2622325e9c15a43e8c71ae1fae686dafe3446a9353621fa2446b8950489fab1863ac21e239d7b0711a43c5191aa4d45f96e3cc2c45e91a16e4c854cb732c12e788b618e1e8588c75dc2c56b08789c932738f11e65d85e8ba04c9867e8496547682c45fa762762ecc30f13544e4379b632c7693519e31cca8ef2b4369021c434dbb1de32ca99f93427742283d0ea1a6b49c93a24446a9ad0f116734d5d0b11a6468cfb120b134cbf09d9fa5e8488d31e21ada50911a64d5610d71ad2446a8bf58c4d44b8bf1e25d87798e1e2ca86acf11761ad770b134416e9c8ba276798878f13b56d1972ee5a4c899332a55c3c4d5afe35c2e85b11a34422c4512a565330b195930cc486daa66b48dae609d9765644a89709e488c70f13f458d394dc31c1323f90f1795a46a84b9ae5d84a9e26e4888254f113454d190f16544e4d310f1faab85d8ba3b467b321ce1de6993521e444999771da34485033cf133a34c9a9ae2b42b4fd63c0da39c970b13c41e22ed9912a2f46886d23662cd5a7219e1766bb822b235dad2d61aeb184c8f1654276788fe15abb8ab9da2da8797323e6c43c5352621da9b8569de3cc6398f196be83c89a9392c4458d30739224c9b30d758c25c6bb5a6aca989d90a262574ad1a96c43c4fd1315ec59d1b13b1e2be8bd1b66549b8ef2e63b4b0b0e1592765b8b10b15b434d8b13b58c4ed7d2c2654d68bf1995ecb996b13b2b4428bd2363bc7e93713b3b46d9112be6ad830fd1590cb3f5311e260cd499530e63cd896315b59c8d98b5bc19e7e96932a574b095917e47c779b11a64dc6590f2de3b4799355c435c4ccb195a2722dc5d17a7e4ca8851966bcc198f262744cc9ad0a2464d89572e23f57505e9763b439cad31631cf9)
(br 101
(k 7 35 0x6f2fc8d9c926a1746a9ea204f11ae1649a878aae1ea5f9c12fa45c8f8f3272589750624442d83bcad1aa4b8409b615c3cc9898e4cc1227e9da66416226a6b9aa2b49887a97a4c82c4d71da2b4f90999223d49c90a0fd3d5610f15c43d498ab213517a6baba1faca82dd392be704309b117e2043398f1da2f4d10974642442b4d51da2ba688d723e664c3)
(br 94
(br 106
(k 2 1 0x5b899)
(br 186
(k 7 36 0x2b254c205571627a85898611225cbf13163cc285fae22b24c5a10a09deb58abb525bc125c9159694cc8311ad56c2c5d12fe47c9c85babab095333a564e598333e70cd29a32b67b4af9352225acc396f2ae5fcd495d062644ddada162c08a09392c26d4d09ad34a564308b707a6c4cc95d05a164dc96b2de55d7927a15a6387e9da1f47b8f92ee4cc1f4d7)
(k 9 46 0x43c235312b260c9b97b0b647c2fac097d3d422ab217c379b91395b4244750fd2241229caf61b53d56908f6944e42fb06282b887ab0e2362c91131e698ac9de0568b103a0f4b99970c603cf5135176438588b2444739b63bc4090f25c4c45303f8589a64c4fd0bec583f4d324c55c76ad62821169c87f38224ccb9813c65acaf80f30a23e2e9c91622ec2345912e14cbf97321e5c5630e70f536c83061cdb2c43f4bf5840be698973dc046922504b13dc1b4f50b607cc588335c254ab8b12d21ea5d98330e604ac8b1a6eb7858c8d976bb812a20cd7244f905d8da20c878bf0ad34c1e9a21ab1b47b88d1f428261a321bb1b61225896130e6848d98f0fd2541b99d21e162498971ae0913f5590fd21c2c57115746424c5b0d7164d33521f4bb8532e62044191f1da3e468aa61ae15a7e85f9f23dcc70d11793dd3304d4e70bb21c8d963232569592ee1f45f8c72c21d4499331de15a7baba04a8449630926bc6d9fa16cb58830db5ec5f5812fe5bc2456926e0b4779ea39c3d9710ea1747b95d2b44383533a164ac87d1a25dc998c713935cb08f918407397623c6d1de2b5394f411e6b8f930263c3e90f0bf7043bd352f61eec587eaa61fa3483eab65acb89732de4cc7386bb0e1cebb89a8c720c564a08ba464149370825f4458d10ca3d43104b847897236699ea0954e46795f0b221c910975f423c930f54d4b99711a557434c710911ce54c9b96f5841b6244d30be604739321a27c873afe122bc90f23223e126699ae3bc564f70fd5ac3bc6baee2ba9e8738fa31c9996e08b12223c5f85b1a24ecc09771265ac39cd72dc574f92ae0be244492661263385dafa1ac2dcf70d48db3f44b0f74f42dc7d1da5b48c8ef66439c31d310ef34c85)))
(br 186
(k 7 56 0x1a6a98bb2be61cdd99e5fcc79370f61cc1496b0f27e4de9792b65b43897b3067d4798650ba214c09391ee24cb12ae0926d9110da43c9a8e708b1d43c4ed0f116c6b87697e1da7c84aac21e2ca9770f131c1ae618bf1da4b85d87d56431d5d3324cc8c861)
(br 204
(k 7 58 0x1a24f4971de754a99950720a43d91f0ee1e44ed352662babf8550d711ab58c0aee08cde90f1865b8a0ae6282d28698960f21887308a6a9711e645cf117e564c88b1a722b24287aada11a08a4c90e12459c1eab69a22643c89a16e638aeaae2ba3e86b8bb39cc785baf24441de22d3b12e35c5113d6e46357d16d2046d8fd26e3b48c931)
(br 107
(k 8 47 0x1325c4b48950f26b416893266588d19576343d4b18d62d211eb882eafab585bb06186bb8deace0aa4f4453423065058916d1b455d190c23443889a87a08d5949e9412645b49a8d2a7ac08ab94131c6b4b8af227a7389e8f718e47cbb9571631755d11b16c5044d4b765c5b51701b44a99eab8d52ce5e4db9cb26639c8b9892ee46cd6b220b74f48c85b6142f2ab96721c26a5b86b12ea981e93d2044d5951e67895905b9329c84bb161323c4d311963c988db)
(br 99
(k 6 39 0x2da6a98506674c6885b1026947e81b376164298572a624c1a83d9de6744a82b2664d47c91f23636c33ced12e1de9885d0fe3ccac86110a61c418bf)
(br 153
(k 6 30 0x5a4b7959372584bd8f92f2624889712fa654d99ab1da65cc887aa722ba3c97f2a65dc3c46f10a1fc3b4bf31e3f487931)
(br 187
(k 6 25 0x574b73161cc769910f3504ed264911ee4895a1ccc59972de63c9b9a215f58c8711f5c43d5530379e2c087f1ce276c38c5a6a0ad5747d15d4642ba39cc89953ca3b479976bc95921e4c4be8fd)
(br 195
(k 8 36 0x569aa4f49c8d307d12a4e4ad8db0f24f4bc9311fa1571652547b88d3b2789621fa2b5690f128222eb49631a2ea9ad23666c149bf3465fcaf8811066e4f11ee4d4989813fa6349e8b49b6be84e5416147785b85b9a6a985d93d0fa4d4d297935645c778f703ea7625cdb5c454c6a91730a1dc449732b6204b88d13066048f9355ac344779533865ccb599d34a4d4ab9370fa5c4bd9793066041b853262c786785a4b13f4458373465f43e8811a23bc7b95f3866049a91f5bc798ed3d42ece70f53e44c4689d15744e5610f51a3674c19b92faac90f)
(br 171
(k 8 29 0x2cab78f13067043c4f71062fcb895a272d88592c2564bc87f0f21f4c09351691e21e24a8f727225cde8d12c42c4698e72324458f056c459ea5897931e3b5a505d96d3d49a91b1dace89d95f2c65b4bf97937263c4191f26a6a8688ed3e47eace9a8fd2c4e187739677c0588336e5bcbd87f21e3b4ad85db066045f88b2223e4ac9bd31eb580f13dcad4ec989592a63f55d0a61634e4a091b2da5ac8c9351ce43ca986f13923e4bae619e1d92e6789ea1ea6886d21e0bb3d4bf0d17f412e7885d0faf58789061eacb87b92615a3f856af21ead8868aba3e4345bd0c260cc791922239d7d)
(br 65
(k 7 24 0xf522ccf67cbf2448f87ab3a4c4bb13733e59d9313131abe8e737e1e41aa7aaf60ef3f58f1e626e7b87aabe1ea22e7895f2f6b889e8f311f6f473b0209d9767eab24647c93501e25d9aa674dd97b4ecd29592be3455d0f127a12c5f97b31e5843f9e12f2604c293531a4c46a9532bab790f)
(br 74
(k 8 29 0xa08ad34a3bc6a95f0fd56c5f96122225c40858cf536c688f31ce574bd9350769a29c82824b9fa619190b196247cd29932a634c4ecd52ba444738811861e2688532c20d4910b12ba1aab49536740f53c4b10c33443d478aa60db3f5a51175ac0d47bafe6ec594590691226248b8d130a6a856ae60ad27a78afa0c43dc2c93d10230c1a4d517e3cc1283530646833cf11ee684f09d1141354b29815bc45c9ca3e5849a8618f35743c53109139cb715d5642c4769f226a07a9e2489aa3c898a1e0789eab495926a5743986d1ce204b09652722144c97d26236c7d)
(br 73
(k 7 29 0x7a8ed15b59cad06a164ce8310c2224cb9910f5167574b72a639cd10f15e43f9812624d45887886b13d09e9ee2fd5d30c7a8592820da5893532a39cd50b11e42980f1574d52b4588fa2ba2fc47cad1da23c358b110227a2c4890b16743e8cf0cf3f4739310f21b48d0f715d355a50fd5640d3244d543c2c58f)
(br 93
(k 8 52 0x1ea588ad67c7698668cb29830fd16468c9959c3f45f0bf6cc3f56135271cc09c30c35fc56cb711911e1a8619ce2fe339cb356694db98d26e162bc858b3a354584f737e1e2354354b11a2af80ed9f16357d9305909c9a6adaf62822be8d9635ac4e43f8fd132448768569e2345711830cf505730f127a57c30a21cf13d56f0568bf59c1ce3cd3956c9eb762821a2489f215a1e66a8e72d25848c8592e22dc7901ecd13d4850d55649a833c47839d67244349c109717c2e97122245cbf9cd2b4798610fe4d41326a97e464be8592c2214dd9830c65cc6d8fd5741863cd3947c2c5311350d53d439c67aba0c42c99d2fa6942b8852c25646d8fa19e0f72444b9a22fc8106f53d30d0f)
(k 9 58 0xd110c678b133667cd303a70c2e8630479623dc8b0f17943c48106e1aa2f8618689623b8788d50f419e3b8b615c1e25690e1a67985334639c2643c8db38a684db9e50ad3555b0f10f73443f48113b39c3cda308f65c1e86d336174148792221a4d08d52f64686d8fa1aa1a86886211e2c8610d321430c972c215a3443c42b49756c7787a8ef54c3d5610b10dc1a2488be1a2298688ae27a54d8d1aa1221a24b8620f7345a109d9a21a2788f61e42043f5856a45b5790d539c3e96e1de57d83059cf15049e87d272be89ca3e1e23dd730d543c988988d36ec3dc7eafe1aa21e6891209133c7e8d363c234588d56742726147b95a0b27e9a133a60cc78689eae88568d51ee3f5950f1272c0823cfd1aad287997e4d45b47a97d1ce1649883558b2b64dcbe847a824642e9a134a074b99f3614408310f734427ac5b221ea42858b3a1ccc08bf2c263cc19351e6b789e8bf18523c689673022243e9355ac2b434cf51a23dc3e9351b6585711f219e10f1a63bc59d633c4689864448b97f3761f4248811f25cce49cd07716e1f44b86708a734439792e6204f71e615c1a99d0ba5f46d91f0c21fc4f4fd2621a28c898b06164b09a510a63c5faba1faac8ed)))))))))))))))))))))))))))))))))))))
(pb 4
(vacF 132)
(up (k 0 0 0x0)))))
(vacT 129))

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1_H1

open OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1.H1 := by
  intro c hl hr h0 e133 e129 e132 hne hav
  exact useF (by decide) closedS (by simp [e133, e129, e132]) hl (hl.trans hr.symm) h0 hne (not_goal hav)

import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for Green14.W_3_17.R3.H2.R1.H1.R1.H2.R2.H1.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H1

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
theorem closedS : ClosedP 6 [(133, true)] (rootF 6) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(pb 4
(pb 5
(up (k 0 0 0x0))
(vacT 133))
(pb 5
(up (k 0 0 0x0))
(vacT 133)))
(pb 4
(pb 5
(up (br 80
(br 151
(k 5 15 0x4e4f132a3ccce99911a3044a8a510a9e8afa821d44c931)
(br 76
(k 7 40 0xb38529e2ac8952aa4d4ab9772d63eab38638b25bc5d87884a19e3f88eb1a182518678b62723b89e9027141696a2e43825a9813d43c48e9960f54f46090a12a5549ab2a54c9993128231a648429592344f59911d1f43d47885d146094e293126654cb793f1926f41e8cb2fe4d4bd15a15a2f55d0c911d26a788bd30c8f8aa8f21ae3d4c5)
(br 81
(k 9 48 0x4fcbeace4fd9b04e24c9b9a92f626ec783e8b52dc7387a95a5741659513d2a43cd350f369424c5691216aac86493a155166ad93f1cec382d4f51c29c86692a26e2f8910ee19a2dc8dafe1ce99873b062ce3d4bd0ea0b3254ad91b1352b468c970e12745fd6731c38c788669671eaaa9832d25644fcf312a1dc4993731e1d4bf93313acb8348f518e3cc9b95913a2543b8653064ccbfb0a1e62da8d8b717a6142f93950465c2b4ac8b127ead96731e6ecd189330617cc08a0afa31cbd91d1924ecc38f326e1dc4e87512a5fc989332d2c98439851533d49a88d141214d19a52aa574328ad8ea1cc2f89527e5fc989691e64dc499590a22743b93323c31c29ccf2fe4c425559236274648cd26654cb39790be608be91b0f5334ae870a3a1dc2f8c918e4d4b488f2622b47995e1c655816aad9312ce5e4cf15e5044e93f135554558c932c38c7a8cd2e416a708cd2ec1ce648b71e617a6393611a50419e4ed393c4608639ce324b49371364cc2f97e19e4e44e877266224578b71362445c8ab306234ce8c90ca5b4bb8c6a6a3049894112a5fcc30bd0e14f4668c10ca4c4488c71853d4c19672a6154288950ee63c7997f13a1d48e9331722ec3d8ad2ba4fc498b71925056b1351ea4dc3b8f30f62dc468952ba27455865136324498753064fc988c11762a48e98a16d4e51f)
(br 91
(k 8 40 0x9ba7a9b9ea34c4f4c12d48e91b23e2f24a89f08f92ab487a95313e47c71b061a6b58ca8be1024488e93d6144dd3f1891392c59111d6941e65a8a526c2959d18932ccc87a95a0953d45909532423a3c4b52a6c393118527a21d410528b55646097e23a3d46495727aaa84098512a2942a82523e4dcb905aa624e84f48eab25782fd3557454c4f44d82e9ae23a4a8a72f2324b79bd2ee2b465aae69455d5d14a5e82aa9e8b521c1967897e3243d49515e4fca095231435c790c530c4c533)
(br 74
(k 8 40 0x236b59af37e55cbf8af2a64e4f32626649a8750e127c7a8ab09891e5e866b0e19a5c8a915726e4d45c9af15254c71b062feb191f1315ec0d66989b91b3855b0499e6bb86993921414c98ade2620de5bc498853cd6713957c3853f0bd23a648668f52344fc298f131438c6997e13523a6b8c539a1bc648bd23e2fcc111d05d3d4af8b923e094998b32b2314c888d2724d4b10971353d4bb055a7a504bc93319a272ca86294e2feb98c90927745c93510e2345f9630d65bcbb82b23e2f4988c130c47455cae8bd2be5e4c134a54c7195539c384608f101a55ca5)
(br 71
(br 143
(k 2 2 0x15e70939)
(br 97
(k 6 30 0x1625a93513d2fc3b9790a25ec3586f0b557c24838a3a50456d5d0f11c24385d91a22e65caf11b5bc3c4931394ec2f48915b2b4558224e14dc21c279821c2bf9331362e44d4a5)
(k 9 54 0x3c4708691895053d0e12822c9310d71c2b188937616a698ad87aabe5f8528be23aec8cf90e27a32c78ace1c2ce85a8f50a54742fcd72442946713d23617e698da2be4fc730c22b646ca091715b4c4bf96722c3d4474e12a43d56f1675e44f47a8a50be6741489105a664bf8750e6428af95b39c4e4792764d47982b638d893b27344496d05a25c3997f1961e4e28912d48d979332674b79692624d459d3b0f52fd550c713d22e9c88d97e35c7393b0c24d47992611b2c65ecbf9bd07a6ecc0a7a67c4293517e5d8af873ab665caa99909755c3c8530e62a4428872764fc4e4f527413c9c91d0d73d4b48792622f24e4b164413c7884e9c22f44f59f2f26949a9d938a30a4e4b10bd4ec3848eb762c64193f12253838d6726aa981eab69412d49898d23a05d2d4a934a6045d82d2fa30a2696f0a54fcb499933aca81ce3c5391e658c28887276504afa7a13a7a8bf1224c4449351352c4cc99d2a63783d53910a2ecb39532de4fccc9351e63b86ba661e24e4ada6e0bd4e44291a1392ae45cd99b54f4a086904a2f446cf510a5e4458bb0f24dc988732fe294799352665684f4bd15b35c529331964d85a8f509a21cf19950ae5ecc08890ee39c56d9723a27a5696f2f22729d89ca6a2aa3a8528e61842945fafe1ae4d89e90a63c56d3713d2b6b486991a1ea3853f0f54c47988daa626e5385fa662ec4d4cb27c3d48d8a727e664658f127634cce8e71e62b4af1351e634cab0b39e639cb902d4930bd4d4348d70c229c379b317e272528914f42288eace0e72fc8e93b3464fd7f11a19956d9513d2a433d6b26254cb79331565e4c10bf2b63cc7088eace628438d706d384be8529821c64d87989eab67389e92227aab87093a2aeb789aaa627a9b9331372ac275991121c25d88d5640b113a39c4387327ec297a2ce628c113538d5d)))
(br 94
(k 7 31 0x9c9815f45a85d6144e4c29315b435ce71ea24c384ad0569e22d83a89e9c22f99d0b10ad39c69a6a1a63058711f4dc46d3b16b5bc2cd7f0c12822b46589115b4dc9d96f0ce6748f9bb0bdab64dc589a14d4a993e15232c9a97626e9988eaf2272558679862fe27a34cf11ea39c9bad226a384ce8f529c15a39d855746488d89a9965f88e98a2825289b)
(br 179
(k 7 29 0xb58e32365057d11661cc09913b25dcbc95a4dc7985391a0571c6ab8a74ec32cc51d92d69f88e93d57414e3cccd11d31cc90cb18e4e847c9e9a65c88d8d326e5d84f4f130c1964fccf5bc38c648b798e314b69175fc9985c866b122fe588e335c4cc9e8f226645c1ec34a7a4dc6396f12647c9885284a6086993b2d65a46193f19e5f8b493f18633d5f)
(br 67
(k 8 44 0x2bc8f91245d6b0ab996cc8cc8ea2b63d9812ee5e43c5852b24fc558aa93d57c32d6f18958c25c71aa61840e28d95f2f24fca991f22c488698e31dc32d9509e9969a8ec91d64430a718bf60c2fc6f0cf1c22ac9fb3a0f333c708be1e64993b1ce4dc55cad95f0f54dc3c8b69122f29d8ccb0223a3d87ab8225c489350d247c32c751265687393623a16a6687095a6184dccd23447c568e726a3d47995227a1ea9a8cd23a504334a91f424c7a9721e21a69a8bf23a2a44d91f304554555692626349b91f26aae89b859aae4d4789530f547c554cb0f326e52834d3723e6089b1724f8989552c6214448a50de38cce9911261ec2f8611565048f8e123a334ae8658b61625c85911a2a446cbf1372bc34d3b0fe30ca70f51963345f93a15533533)
(br 97
(k 6 22 0x23635d3113e9b8a733e4cc2784e98225c449630d732c6489895a26abb82c4f10c92b55b139236af81a4e112e224ce99911a4e54115f24c224a50b52fc8f89b)
(br 79
(k 8 32 0xcd236384d72fe27a9b8671393144755315b21435d3311b2ac2791f0cca7a6587a9a91c2ca8bd91b23a3d5850b7a6e9d93511f1ea9f8aa8aa9c21c262aba0cd1e24dcb6b3a4e4ae9123241ea66835ccd3cc8d18557c33c5289118a3d4bf0f326e4d8bd9ce1ce5c86d53d276654ae87898a4c4c68f30e74dc3cd352fe4cc4d95a06297e678f30cf2b49b95d0cf29c65c9bb1e0d64889bade5ec658ab0e75fc64d310e754c35cc713526c3cd7923e324998890cd294c10f523a1ea9d8b31222243e873a6a08e5393f09e102658510ad1ce1acc10251ea558b5a624cc3d5410e72e44689b14a3a8739350ea2243587d3265ec469311226345588523e4ccb79412aa32c7995318a29ca9)
(k 9 53 0x1625a8f517b3cc4282d112174c19a72c64089130e144348a50ee9e8e2a7e13d35c2713d39c39c56cd72744fd7f0699c69d89fade19a31d3713d4c41c26697619aae82db2a23a4dc7ab0a26e574ad96b1ce09c7891a0cd46c9bb3226e628adb3e14a9a91f0e11e25dc5296b0ee274c38f523e23e9b86504a26a4285f1356544f4f3137614b199f0b61745d93f26263c4888d13557462953116568708f323a4fc56834cac95e418ea1ae4981fca51c227824d3f27239c9eabe15a9984f48e9af18a18cc491f33c4f4cd1c2294cb09d2a655423a9e96a2bcae8ccb2a23ed082bcf31c6ea88db1e2bac295f09e174334cb0e30ba52845b3e58c32caf97616a2c93f12639c9ca822624dc2155523e3849f8930cb4d4c91391e63d44ecb326e274998e726a244719560f11352c4cf27e2bcae856cd72624e898aee2ae5985889e2ba5d8c48e15548f95311d236ac88d959332af8acb3a2b2628789961c2998528be4b846c5a9ae39c7886b9260cd2b4c70ad2944d4638f132cae8ab30a2ec2f8c523e4d88f8589e61e22c97726a23a6287a8ea1845d832d8f1fc4889a8be234cc95d13a1e21bc559a51ea6a4d198711265cbb88d2f2314cd06b1aebf99d0f34ecc18af1354fc554c91314cc5e43fa6e24ca717d26a504e095b0ee1e6b78bb0f32ac4893b2c64cc3c985272314bf98326e4fcaf8970ea2943cc931362748f8e72e419a3d40de15e4582e1dc8508e2ec4b86711a71ca0a3636a19a5a95a244ae9850be19a4e4ab0cb2e434c9315d3241386332a5dc324c52de4d419a67ad635c9b89b13a4cc7397e0ea294e38468a5784ae9390528c28850353d11a358c513609e6b8452621aebf88d97e1ce5d86993729c5989d0f324c38cab15b17eb78c919a27aaf878ad619aa99332f247cc106915513915a5553d3843c4e726e2e49a87111a30418e708ea3244e4931ea1ea55860a661ea504f318a54ca9))))))))))))
(br 77
(br 151
(k 4 10 0x3cc6a8811062a4c98a718230cac8c9)
(br 81
(k 9 46 0x6892a7a9551344dc5d0b56144fda316d1ac4fd9326a18c0ba1f4e756c2b2ae8f123a6348d9620be5b4c6b3e0a256c4b8b627e4e47995766c5545744aa6a5e46d0c216e2b65885f10a164b28d211b324cd85d1e21f4990d126e44812e9fa3a5c8ad8f54f44dc6895d2ae2c44b9222a4584ad9572a65e44b982362324bd0d11ce57425cbd20462cad87395e67c830af1ce574ba8bd65c26e798a73342ccc506aafe11cc718f1373d51f06119a2f446c5d0f12443685b96a0daaa81acd518a4c8c70e22364488d96120439d7932e2b61f87a9721aa328ac8f118c4f4c115b25c5497e23a1129b8f527a3cca985e8975741bd552364fc8f89f9972fc2f4810f117c6091e26e0de1d49e99f1167388eb4616c288610b72242dd931573d44285a8da77caa91b3361ce3cc970b522e4785a91712e62c30b2e0894dc5644aaba5788e9021665886511b3141aa7999a1aa5e88315b15b554fd9592ba474bf13f29c314aaaa647c8d016d3516a0be37955354354b71614742fcbd13f63c4fd8d0e755c62ce5b26194388688f32c42dc378fa1ce4185a8ee0f23f873aa62b23a93d1022e4668799921ce3d87998229c8f81d4af17e4746498e4e8b48c19611ea9f95318e5e4538a911e304bb16926a314aa9961662fc57a662ba1cead8b535a634b68f12362f48e8ad95e2445383d5375844d44b8b61a24086890626e2f8b691a2ec9e8c119a314324c726647c6595a1554dc3d48e97e47c3d82a98e67c62c79a7a6144f4c113d11a9a8474e32043cd330e31943cc830c732c3cc7913a23e568799762365e94a15a2b61ce3c9d34fcf18990fe2f4ba8f123a31c5b82249747c6590e23a39c9a8f5336574aa93916161423d9313a3cc488c526621c6588323e2ec2dc9c97a2fd7d0bf23e2fe3345d53523aad8cb18e4f45398614a32d310ab9c62bd41)
(br 82
(k 9 50 0x9c88d11630ceb9bb32e67c0f98f31a4dc7291f27e3cc58c5953f2dc3785b99361c47cb11551e231d9513f07196a5b99b302204ca91f5a42c44691d5bc38c9c8f354c554ad9810b73cd8b11f23abc8554b72be475890d51869d838c5498e3d85b8f32144f4354c733430c9f8f52fe33856d3d0c71ca3555f27e6589b8973242dc9f8cb1e653827a4e58f5546595f1e2c2823d3d26a324ad0a726e6fc9a8539372dca988530a65457cbf99665c4b98927662c56a6614e3546509b91b38c568afa7a23ac2969166a086591f11757c47c47cb711f23cc310a1945554119231c9d13d14e27a5b83e9e64187891f13d23c5b88b0ce60c5386f1e621c9915926e50456c5b9ca16e618a711a474b48c90ad33427a47b164cc418c2ade3cc8fafa1523cc7a98a11600596a9e8cb31c538b723e60832ce52ec4e41ea4e9a13aa7044486f2c646c8b9391824fcd51394d49e97d2ca5043097910225c228591962a44c86511a5f8aaa620b70fa4cce5112264ad97a0712349f)
(br 95
(k 9 40 0x2aab4a3667c5e9aa13b46c9913966c6bc6b4b35cc46d6311b184318a70d52e4264b10d54d42ccab0c91c44dc9a98e0789aaad8e71622acda8c910e2e4b799b37e564aaada5e45489d859aaa334248aa9ce4f40d93718e66c318c908a4e85984f53918a31cba9170c621cb19b531a75c8d9e23d48f05e91e324810f110219c8e91b2243349f0e719a31427659aaa5b8695392aaae82649f9ea1aa3685e8b75748eac21aa2643548e966604348a917a69ccf93d1375a43197531a618354b713a1353542d91d3d2739610fc3626a9371262645e836abe2b22188d90e236b086308b27e4785998626e2f56913558c3d49c9020be6389f97227c354cd1520b33555d06a9ce21c318b12c62e4228bd22423a7389d0fc6b08f159574b988735e4f4eb88b16e20c4f8c91721145ccc508f1ac5589da361ea328ae92a2c43d4991021046191f19a0fc8e91a1ea1eab4a664c44cc5587a9aa6584ec9a9aa6081c5a71ea21c0d8c323a3042f9331332345544496e32c970e75f439d41)
(br 97
(k 7 44 0x272439aa2442199f34e1a43383d23a4cc3293b1a22dc355690d52f42ccc51022b65a4b10d52e42747992a2ec4cca90d1334554adaf223a1fc5bae62d219cd69331224d43f0cd1e2608304f12b42faaaabe2aa6396115526e5586bac616e304cb0b71a10bd35d5f25c1e69b95b5742c41fc9519a648564669aa4f46bada095342614e55043044f94e14e2dcd08cd47c56c788c726e49931)
(br 96
(k 7 28 0x9e8f15a43cd1d38e4d44c84f4271e65a8ad13f24c3cd531352fe4889eada4cc5495706a9923c56f13f21c324cb13b0b14f4aeabe4c41266b93a11635c559592621b45989908a244a993b15a478658e331c15e6397a1324d49f09f5e45d91f)
(br 76
(k 8 26 0x46c65ab62cc6a8638e55748f832d5f2ae15663b1a2b635d9f0ae9aa474d48d70dece86595a196428578b522c4fcbb0e74c41661e4439170a26a91a26a24cbd0e74ec25479863b1a12ad099d15a4c4558bd0ba2a48f8f5282648558e726e32435d5910e4189f94e16a24413cc70f12c4ac96e2622dc6489318e2c4b91372629985a8d50b5564218872c64ec8d8ab1e22b42f8b91ac564c50d70f21ae4a8c92b21ac2785111d2ec20c8910e4cc3686f1164ec81)
(br 93
(k 8 33 0xc69caa98f51e64f4b686b91f58c3cc5a91e1e64dd6f07d2bc564afb362a625c570c929c5a48faca33e23e9fafe0d725d550d11ca4089e8971ea32c690589ae5648d0f324c25d3318a1969888d89727e4c479b061ce25c988d513112e47cb68af6145c8799021ea999c715223e6895f18ab987395a2ba4e4aa89fab29a88d88d9cabe89f91f21c5744ba7615e1ea3793d1a21a4438b110217c5e9652625e4be8ad152244478c523e24cb309531c4c49f)
(br 101
(k 8 32 0x68cd78d7a7e13f4f56933e6045655f1062d2be868b1218e47cb919b27ace841b761aa2b2b49f75cc5a4810c292e548aa95f5fc27e31d3d2444f5570d72c455478ab609d1ca2dcdaab25f42dc971555843c58113f634798a72bc2ad5d07d27a568589922ea32468af218e0aebf89eb1e2b69fa6a27a4fcc28f33765cca99352722b4ab9791aa47c224b12ba5f45f55b0f116464b162be56cb489707b2c4c515d2824d4575592ea5f4cfade2de5844082dafe4d5330b11562f49f8c94c44fc9f)
(br 83
(k 6 28 0x79992234c99531562dc2bcd119a2729f8b08975f42bdd713f2e45a51f0f31ac26e9f9260f53cc9f13f2442bc691024d454871a621ae9986b93a0f65e8688e331c43885)
(br 72
(k 7 26 0x16155cb0a6e26ead89ea6a68c35c6891b16aac88e8e55741cc4481ace74fc9d0e51944dc5e8da16e354510bd1ae46cb315b23a4f4344b32beaa8a98b32bea08b4a3e23e46c6a8af2be66c3547389323aad8574d523cc706d0b731cad15b06b3545a89315a4745e90a18e23e354951625c8588c72a416aac8bd15a2a4ca8b12da194574712aa24d7905e99535cac8e55f43945991d1624f8394d718e6284dcd54cc3cd31)
(br 153
(k 6 26 0x811ea474b88335373cc5589d2a66244788712657c5049bb0a1e25e86a972214cf93515227c7297d1624c45693b)
(br 152
(k 4 7 0x5499a46c4e8c516a27e7195b)
(br 88
(k 7 28 0x2fe9faba55c4f5693a61e24496d2366f48e91713f58c67c2cd7f56c2aec69692dab785a8c95f40fe6b86aab66683247896656c719161665486697216611c5490e1ae4183d48d9ae3249f0be9ae24c8d97a09b9aa6babe26e354ab18f0b511723d3509c91eac8b71755745c88d192504be8f32bc4d44d55b13946d7915d1ea3ccc515b0b33d51f)
(br 98
(k 4 6 0xf35642b4cd2764fc8e8e5)
(br 84
(k 5 9 0x933cccd27a21c558bd063a7a2366b89d0f64789c8d727c2b42b4c94d42ac85)
(br 86
(k 6 18 0xcd1662546386aab612a4983e90654c2be6392e12e4fc8f0cd19423cadaae2c256d630c71a43446497a0f23d440939192395350690c72549f13d2343451f)
(br 92
(k 6 23 0x395832da5e4b799f38216cb19712825f46682d96e55c4f48f0e554c3cc8b17a1e64e8bc8e54d456c7198e1ce4f91f)
(br 154
(k 7 42 0xc295d31a5942d96d1ae194b19a31924fcd52ea2eaad82291a2aecb82346b23c4fc9315731af08750793942243cb0e1664fc8736a0f22dd9f0e56542bd9b15b69c5b5af36231a1aeb79ad18ec185b98511a23cb69db2c61aa9f95620c60d8b1ea4f43249f1020579aa738c72f42ea6ab121eabc97d)
(k 9 48 0x1aeac9aa254798abac24dca98b7aaa58cc085bd5b5d44fcad91b64c35c6ab121ae298728d21e64085996d06f1ceab99b2ca15eaa95f2a658c38c3f126c683f97f0af6348daba4f4d71ce65cc186d0c9254358690e763c408412da24c46da70d768cb99412a658c3542bd9362cfd8554d516af09a102bc8d3356104996a6858917f0d70fac79ad2a658ccaaea2aa4dc4dce75745658114166c35d5f5a42d23247b17438c9b8274af1e65841f8572be10c2d4770ca7390a15e4183786d16c15e9b8b32ac4f46495918d65c3289eada12a2b86aab668c2e85a8d658ca989eb320d6b88174d521435c5313d1ec308ac8d215eae85990216c224ab25c4dc73af21664fcad90e16f2b66bb3e1928f8254acaaa6a42cce719a5bcb887a992272ae91d10238cb19a727a504c70ac87aa6e6b96315621c2885f2ba554c99751ca38caf939312be839cb523667cad95310622c8f8850b62ac9c88718e57ccb99b1124f835c47cc7224272639663949f8728c75e44fd8d2da09255ca991b2e63944391f22c2a66bb0e27e47c830b615747c970e619355c9d0e318e35c7995e2ae4987993e23655c798d127e31c4f8d192620c3cc9f90a71c1ed79272274c08e52da6242d88712e5a84e96916abe88f93f141395632dc0aca7e9e8c716611d3555b15b21cb513d25c5657933a584cc8610d257418e39d590792cc7a93a1cabe83c4d519435c9f10247ca091e18e6c45b84fc9d6342753d1c623ab483d86b8790ba9e95b2d42ea474d516a46cb89af2c24eda10b718e24cadb4e13d554b998f2b654c8f9a52c6c386253d0b360c8f9712ea24cad9690c26f591095276b78f50a99ce4756d0d515d4dd5f16f10a4187a93e5043297d6145f41ae738d55a4599bd17d56c2246a96a1ae4746691b324324850e721c234930655e427d3b13d4fcbd))))))))))))))))))))
(br 81
(br 151
(k 6 36 0x594a08b74f4598c12fa3c48dace1444c99136e27ce385939a1e49c96134a5c49993f3826046496d2fe564be996614629791862ec4e93115a2ac5f977)
(br 75
(br 143
(k 3 4 0xab56ca989b9aa78941)
(br 59
(k 5 26 0x9f9391e66a95526e2445894127a29c4f8e118a32c4089a9765f4f39572663c4ba88f15630c6fcc7)
(k 9 56 0x27a46cb4aae13e9c8791672643c5a30aa21475d4126e2dc27cb311a1e2799872624cc9f95311d27ac28658549eab08384bd24414e5e8b33044fc649aa06d3249baf203759cad88500627a2893b34a1d43c88d32a1bc18263c489bf59ca730e6b44993326e68c5897930a4d4ef93132218c368c72363cc6a89f66d6d0fa4e4ef8630de144c39a52d26b49d8b72360fa8e83eb8e1843c84908212c349332c26644388d12224c638751664dca99850d63cc708d55543246a91d27a1aa4c999122104ce8c10c64cc4f8c75644f4324535742dc6a98b1c22fa5e8be19627c9f98a1e256c4d5550ae2fa439950ea614c39390aa17c2686f26e234258913225643189f2621b43c8c5137354ae8f32c224c998ca19e384789872a61945885f2626145e8f32664dc3788d10a1fc5b8c11aa314a5059d570b54f43993b11a3144f4f50be1d4989790c27898d070b1e3149c91b554a985549a96aac8789aa27a5987a9e64fcb0863cd54dc5055d0a718c45d3323c1627a84759527a5a95d1c227c891170f359c9b8f511769c355890d2224529a50f54d43559b2664f4c29cb32e1ea638a917a56c3289f18a4c4950639aa27c678c116e504bb02f22e29c3cca0a7e27c478c12e416a474f115b4d46a8790aa1d49995d1261bcbc96112a324638b916e5dc9b98714a3ccc30ad9c6c189e89d9e31969c91b13d276264bd1354c4d693f0d54dc4f4951392344ecb72e26ccc6873d3b2b233d670f513138d832821652da6a8630ca2f4beac21c611e2596616a0524891226e32c6a8632e433c5e88d2a41664a8b292269ca085957423c35495304254bb1371ea38cc726627cbf16113756ca989eaba2826586493e3049887099e2ec629352b422e718f523a02e5b93d153133474cb2ac65ca98ac82443795923c3ab3ead89aaf21e2bb89310220c648cf97a23ac38591e64cc5d89f28260c5c93f16e4c4e7)))
(br 93
(k 7 34 0x26e39caa9225f8f511d2b2ba868a7a17e3d58904aab25a85f85d27ac28738ca15d4dcb10bf9553526a9753129a8324e726439c7095219e1f879937272408384e71a22765dd55102474b383f2364e89f8bf5ac1ea5f8b39e6b68d49c30e72fd6515515523cb68c513e5c8708ba9ea4f4a50d099abe87396e11a6182f89c9c230c8d96d17221c9f94e1ea5686797a504a985a9961ce2fcc10e720c8f931)
(br 101
(k 9 67 0x1aa194cf4d4269f132a7a4048d506a3442b9c510e5a9313225fcc08612ca1643c8412b26243a9e245c2a86918e1625f49133a2aa4c8a719a30c8e86aa662aef58be95227a2f878b266b41bf2d4b699e354d68772ee73c8d9170c677c539590b21543a835955332674438cd12279c8d9ff3121543a8772da474d69c6644c0ace1573c57107aa7a474989933aa334a50f52dac28b90b699e38c589850f21545787522e2e4639c50be294998aab5a0242c9952e25dcebad232e59c2c4554389c6614538913c45784734e72cc993950433c718d526a2e4ce80f1226142a93163c6489f010a20d574f4989cd066324bb93508e2ce5a5df17d46c265852e2184cf14a272354ab97b2e2614a09b734e5dcdf9cb64c2a8b3b1a27af589eb1e45c6391d0ea4ccd68a72f41aa7893a1c6bc89a99b314555532c238427c4e4cf2ac3447182bc472623e89939e5c4c997931e314559533044f4a98f1156584688d52b4334708ab5740ee5f8c12823842fc55891112624d54fc33c7089110a55c9889926a5991f)
(br 112
(k 9 52 0x8e8a7344f313d4e41f89334645c9993f0955845d45d537574474b08f226ed488e8e227e438850b627c0fcc50ba33c354bbab654c3cd9f10617c648648b52b44dc9105aa7a474b123623aa08648b52d246caa8c513e3ccbfb361aa4f4ea84f27e2366795b2a617c3b91e0d13226742398b1627545fcf32cc2f8ad19a3142e99b19229c8d85b10667ca99332824e82ccd52b2334178710be16c499a733e314cd95314e644ea94110e68c4f98d23623cc713d19a3cc3557f1222b6c19911772745893f11d306ae8a72a623ab086a98e17cce91b32ac485a8cf26e4f4638c960460c8d8f31aa57464aca19e4f48d8ad59c2d43255b5ac2d46291b386684ca9652d656c474e718e2ca64870ccd5557d1591aa33cca98107e54ca08ad0b621ccf9912ee60c3a86aab619abe96b0d559c998c70be24c8d8c927ecb84e4e32b660cb397718a5ac5891b26ecc8a085058f23664cb585f4f44dd390c7a72aa95214e2b4bd08eaaabc82f55d15a734b085128260cc896718e2a4a999914e46cbe91d6145546a937192528679861aa162564e72242aa4f4e32ea74ca997919227ccc93310a6145898310e2248e8c70c73cc618668c3314ab)
(br 97
(k 8 45 0x5fc9c93755427851352684b39b11325d44ed1b27a474c0899937126b48c71e655c538c109b9aac18870ce91d12612434aaa0da9a95710e18c638b10aa30426831132204c693d3522a49113916a26a6aaca0bf27ace8c52f4c98750bf23474cb49a30ae81cb89170e62243b8af2f6ad9cf302789330162b69b85a8c61552fcadaea17a40844b5223a638b110e64c469a72ae29c6087523c2f467af227a4dcad12a17e4f95d2fa26a9891f172584a08ab)
(br 85
(k 8 47 0xa99550c15d4ac9b732272cc691f1e27045a5851066249e91d2da4fc3d87716131e5689c93723e5a87048f22c4dcb093b73c27a6790211f304751c12c43c57913e1e2668c92360e33622d2aa8b5302664c687b08e2c4e99aa3348d9c32da72cba85a95a324788f522e47c4fafe17f354e797519274cbb8f51691695fd5566c3d46695227a112aa97226e3d49aafa17e628aa9374cc0e73166aafe4e4788aa9322aa5c8812665d4e99531065e4cc9c71522b45a91b23e3d4478c513e324951351ea2045c8831521d4bc8893426048f8c13964e43e98323a6145693d27e4ccbe87b2946fc7389e98d5544393b26627ccc9850f23245697d23a594b68f164c3543546b1e25545291f1ea1f49d26208339cf318f2f4564a987a98d2a618cb68870ea295bb15a66c5e8cd2624f44dd331e6638738f327246d41)
(br 71
(k 9 48 0x19e7185506f27a5f9790f26b4ce96d13939c4a8718e64cc34833d572cc294344b366423a4ccd50f24886a98e1aa46da919b14ac986a8f569c38c5990e0e73548d9622364e5d70d11e2548738b697e5787a93e0d556cb903d4cf67c8309ab36c793123e3cc3553702fd1b3c49c95b5f42768e89e94a1aa9a89e8ca27a3085531e4cc4f5371676b44d57111d2e45497923e4c4c102d2aa97e59c8eada62863c7897512a5e55716a1cc448a91022b64389d9726344f8be99e3cc988af10a47c998c5236272b58f52b41824d4e30569e2638f32b218c2c8910ee2947a89f18a5ac8f8ea2b62726786397e2aeb587530a0cf4f51b0372a45f4b935a59c499332622545291f18a3d4bd0d50d517a73ac234a2aa4dceb8631a2594d497e15a588bd2fa4c4b591b0bf4755d15d26e9f8608f516656cc082919b2d4b68e597f4d46653717a204988c51e65ac4f8628e3322d48d48d4b229c8564329ce4dc799cb13d2f5930e71c65849b8b61ce1ce598bf1c646c139061e6182718c55f44e47a8bd2a439c6789aab6294b59312b48f85fa7e262272ad88faaa4dc8b89f21c2d4718c51a24dcb10f31ce1ce7195e18a2d2738bf27e4f44f9371e4354628ea468b38af2d66a4c98890b54f47a95710e14a5c91f18e2b439c490ad1ce55c8b11d2c4604738c72f4166564e735a2f55d0bd1ce41879a364fc3a89f2fa4c49d19f0f30ab9c678b362b4d28af27e47c9b94e1812cecd828a7a0c717a6aa6e154498a926214a719612ba2e49f91b13e2f8ae8554799e22f4cf5044d49b9412aa4746285f2625ac8f91b2da27d53)
(br 86
(k 7 24 0x11d2ba6488e93d5f43b96d0e324c46cbf17d6149c91f07399231cd50cf5ac39c7893113f3043c53d1415ac39c9163c46cca95d15d3548d26623a4c456d3d2d424c638812d627a678d997e182348832b6448474f12825284f4e723a3c48d96b2825799d6446389f152214c68bd1926b4bc8ba97e10a9c8c8b0a0eea98a72625ac2f98314a4cc7aa6a11a4d4c5)
(br 78
(k 8 39 0x578d139c2cc6498e66c298cd2ce1fc1e2b689d9395645ec65cb3554d3811cd55744dcaaac226e3667aa3e05f2cc7899721439c890f535259cc70e21a23293d2fc1e66891b2042fd1b1e626a9c82912663c4599f1123348b99b0fe6a87b1621d46093d2ae54cc988123e4fc5e8c71921543e94a13711d1ac4cd550c19ceae8330ea324d513f1ea4c87315d1dc354930b355ca991f0579e2b58aa8f114c56caeb362ba3182d8e71122e82cce72d439d931024f43886516246c528f217e0ee738648af46ca990621c2d46897230a5389f0b35f4a0931)
(br 82
(k 8 57 0x3c4e28ada3a3d45fccd554b49d561c1495715b73c2fcc90cd1945891713b2bc3342f8221f45a831af224c335970f567c56c9cb4a1aa2dc4985f36e244e49a516a2bce386373427271cb39cf2ae35b22276c7835939254644990d89ff59cd99c30ca4e4e69df34a68c8b81138a65ccf8b11262bc4cb1a23ad396b34247c3d53f0cf54c46c718b1322664870cf3cc3c5810814dc4e4abaea1ec3c4ac93760c55422464b3a9a89b91f336c984ec8eaaa19e7999739261ce39930e247cba8990f6244cf9831ea684b593926a604589536241e66aa6612a26a678aa4c47a47907199b3345f93111d1f4c70b72e44cc9a9821d416a26ec18b130e64c579a21e66087510e4d43c8c71729e82547a9313c464a821e24f4bc9410d14e5850ab87aab6304cf9592f25dce326a2bcc288dad64e43d4c50cd47c61d932663cc9b8b95f423a5f8f527c4ec4e4cf23a4d4bd)
(br 94
(k 7 30 0x5acb49371374e44f58f0ca4dcf12ea2543d98f23a4c45b05a55b61d6d1812ba4c86a9721cec99ad1392dc16e3d4d52cab087a9622a4649570ea2d26381e27a84093562c988a935a604c69853665ec5c84712a31cbf2d2cd831cd559c0c727e7a9aa49847ccf5f499873a8254c2ce678bf29c5ac8f96718a4c579)
(br 92
(k 7 45 0xd539c7b27e2fe5a85b0c62aa3287d13f2444edbf0f359c2fa0734e7c4cf9a1064a36ad89fb061e6cd8a90aa2c25dd6d13d4e49a98113d17f0af2cd5563466c798e720c554b8aea15539cc3871b36c786493213556cc10a74cc38c9f95b54c2fcc72621c64e5411310fe5897d0bf93739d571415ac4fc870c727c6291f)
(br 72
(k 8 48 0x3164fc4fd6726e71cc98773061e4579a11611eaad82fdcf18a17eb38799556748daba19e2a8aa91d1c4314cc9a10554bf6b46d2641cead9162bad489f9592aa154a991b1e260c798cf65c1833d53f5b424cae98369c39c870c61ce5885755b4d439d570d51ce1a2314d196734e368f314e3629bafe1c62689b8cf63c4f85f96731c3c56b09f1d41c67a96607396e322ad9a118e5ac7a8b69b54d43989910e55c589a51e66a87531e18c5384d2a627cc98556244dc810f317e9e83d4738b716627cbf2544dc554e71ec99862a6211d314ad8e731a21c998af2ae4d4589060aa8e73555d2720bc1f89cada54cc787d32655c438751e629c418c726a5ac5993d0527b49989a93f4dc7a8af13e4c42a9b122410a688b15e4126474589592ce1942faba3cc5997926229cdc91b04a64c9e9352665acab9530b32244f9821c6314a904a89f97e6a88110627c3a93147ca097d)
(br 84
(k 6 26 0x2ce5dcc3a363347999e4dc9983d4812243a9310e326ea98334b52fe2a85f9311123287ab0a1ce2d49927224c4f4c396217eb58b090619ac98a0a7e1923c55b0f11ce4386698227c6291f)
(br 76
(k 8 45 0x154bd873ac23ccd51373d4474b70e39aaab89f91d29c574798f12c29c872cb091a474329821ce2bd930e7272ba8684d566c354aab0a789371ce67c4d57107b16c5548b0f355c2fdc51122bad986b31e644de8aeb4233e0a95906b64c3d5810c1614354552eaca89f97b041224609261ce3045d0448952caae8ea26a4758927a27e2ce564e2b5a67c2a89e8ea16cc98930ba5a89b8f147c4d47a95916a4389f9370b717e5a90619227a78ad61e21eac6aa617b1b4474c95040f6474e183da6e55cd51dc3249f0c14c438c9b8358af0eabf95708923a6096727a094438830b667ca984b1265ac8f94113e4c43f8b71f41f48e98e035aba6a8f518c05d0549a96b17e5a90211d39c609354cc39c5a8f52c431cc5)
(br 95
(k 9 32 0x565bf16d4e4272adafe3c93938a73c3d45d4f44f5751394dc3c45fcba9aab388b8b68822049c8ca13d24da70691eac08aa8aaacec689c8e22b66088e8f560c46c5797509539c4e4695744743d4950955743d5650e38d244b0a1aa554324f519a1aa348c615b354c18653663048e9695dc3357d16915b39c8e8712ea18cb88acace2b6c884ab0a1928d96509555439c579120e7104651695b43d444b022da6297d23eb095b46c74d5d27e24c57577095634eb99f07f1ac3c48913b2dc1acd09d733e74c328f162c3c89fada16e9e86691d2da4f5751371994fc8e93d59c272788c61c63897d3062f846c9e99e16a9c97f2ee1dc309831265744a8a723e1ea9f89fa6e18c448e716c24c409594cc39c7896750456cba8314f14e4c89b114e4f4be9e131a204c09832661aa5aa6a1e25053104cc66aaa788999921269e941302474b4863306634be8711821aa4a88d0ee5849f95d5ac17f2ce9d9c64e4b091f0af0d23896b26e4d462931182bc8aa8ccab624cd397730618cba99b272182ae85ab1a604305710b73425756709f9aacb86aada4d43556b16b4c43057d266505890811121c49a96d23e69c9e98e0c13348e8e716a3d49f)
(br 205
(k 7 30 0x55c449a10e267c9a86aa6e316608aaada15ee38c523a1c62ba67d7f18e5f43448122e4755b13561429c930e32c47985a87f182314138d507f5fd670cf2b6bc8ad8f51971128d8d51ce3cc56d370894d433d790aa60c850e719ed1856d550f159cbf98315b5e4ae8d56241c4608a70d556c449591025e479893346e79310df95e438bd8cf64c1392d2df9cf38d412d627c9993f)
(br 179
(k 6 26 0x1bc9e853a6e65c9891b04e45cc19572ee7fcd186a8fe3ae4189317f26e9f8aaad619f3cd410cd0b53547b1415b44f49fb261e216aaa96d2ae54c8715d56c8f9330c11a238cc7)
(br 98
(k 4 5 0x2b646d5d1aa4757f0f12628f8c7)
(br 74
(k 8 45 0x1370c134473ac2d6835b22634354590aa71c8d8c90f32363984dd7724c4fc208d21615a4449a11b41e6bdbf627ec988eb0a27e388739916244fc9baf24e44dcac96a17b355351ea1ce27271aae26e334ae98732aba89faa60c94fc5b0f313b3129b8f52a671c3cd8b0c94fc1fc68af21aa0d49c9890fe03c798e627ec989fa2e11cc28be0f39822242796539c408c914e554b484722e2e87189b95e3288d86a9cecb87189fa3a54c9c8b52ae24c8d8ee18323a234d530e1c49c8b533e194bc80f0ee22479015e609ce7193d23611cab86b56c35457864ac25e41a85b33e1542e8712363048e98e11d354474e72ea4e47a866a7a1391ad9302c9922e839cd56145d47105bafe324c713f14e2d878b122f24fd970cd20456c7726a3a8aea3e18e47d6b0e720c31c2e9571cea086317f4cc4f931)
(br 79
(k 2 2 0x19e7891f)
(br 99
(k 3 3 0x2c4d15fc8f889)
(br 143
(k 3 3 0x23a7893105d204f5)
(br 160
(k 4 7 0x16138d7b2ae8d88932e614b6939)
(k 9 49 0x2dc812cc345390b519a4483ccd129c0fcacb060ea5a4710cd1a45ddcf0af7ec39cac96d64ce38359822768d82246095ec383f9261775853f13f2fe16ae585ab164e4ba83f88e1d4359950d264c388499824d4448aa4dd3d61d7f0fa27a609c13f60c4c998122e24c998752ea18c3b8891161b42991d2da55c388358571164cc9c8931fc3cc66b162f8aa8b69923c8bb9613324d4f29592ea5ec3c98116164cc19170f55b49991b39e71da30e31822aac591b17439c9c8f55f41ec650b56142ccb113754c4e4ba93d2ae19a46d6133c4dc579871ad30e24c609cb23a6158b2a614e7993f75c3169bb3e13f26e5a9ef33a584ef8670c64cc329850d611c29cc91161a4258931372c4798b60e61aa33cb30d53d4324af071714348cd40618ce785d07e75cc285998222c9b82d4cf2364088dafa1ce2d8ac97d2c433c2c468902c988d9262c2164ce9373becfab61c60b556c18ce720439c4e5551542cd9113f46c4e57d161396ab8930cf63c2c5850b33043055333e4cd970e326e2fe8d866ac256c9c9351cebc8354b48aa88533c24d5b0a717424d852d4608354e722c6b59133a5842f89ba7ec489f8f3182614c68694c41c62aa11a7a97d35a54d3923a68c989850d25c4f78652c26793f1e639c830b10f33349a8b0b064e4c29591061c69e9791024c4be8a75744fc564c89ce3348d8711ea75467857bbe13c1d46514e0ca4588915b1c6c39fb064865215c50bb95b2d4c5af21c63cd831616a4475810e765c33cab873ac2c68932171ad78cfe97b23a22d7d13f4c42ee3793f63c55d5317d23a63466aea27e418ef8c916e23a9f9312a676cc198f75c4e4ad97f32a2dd891610fa3559f0599ce19a54d8b2f2354c10c132e18227e59ab6cc856ccf27e6d4988f51e6c987a8d56145a55d5942baad99f2a65e4c188105aab6ab87184e1744e57d0ea3f6798c1ac216c4993126617c870f127a5fd6b))))))))))))))))))))))))))
(br 76
(br 100
(k 8 33 0x1650f333c2fc4aaee17e988c726a12a558a083daaa2aaba96616a4288d93f26abf84bb3226a4ed5b1ce5994119e25caf9c12e2844ec9d51726f5570b30be23ab28730e75ec638ab16a498234f51e65d9a10e315a2fcb391d2824fd5d0ae91d1e2b39310b266c5598716a2e49ab0212a1fc9f13f2362369d95e1312545f8b0a7e20cd08bb0ee5ec4f8b915e5384a89a863a3a5f8af2943d4469832e65c4988638fa2d452b4a12a25c988d32f42fc38d1d17a5fc9a89f32c26a4a9612b62944b8bf15b4748fab22ee2942cda126225d3305692a3a89b93513b2fc9f8a513f2d4998a72621945e87515e47cc10d72ce1ce5f8a7342634608a527432c9a91d30c4c47a98a1aa5d52f)
(br 82
(k 9 58 0x16a16a684f54f423daf01a4d4638f30f33c427e5a95222406589e5aa7a1aa8eb221aa2a8729020e54f59f13f5dc56d6f0174b522e729a12b63555725e27a1ea38ccf22e1ecd0897a8213ac88c732ab387989d0b54f43d02d4c884d32cd09ea3c4cc8850de4ec3d8c732a3cc448693aa6742f8d50f34745b11d0e23c861419eb98134f538cb54f48e96e09c9961ea5aa7a4bccf98b3424fc5f8f309d3c4ab13d60c55c5a996734f69ab3925acc598d2b6392368670e31fc579830c65fc3d9c534a2cce50de31c0682d15717c5f9d52b23cc2699d26a3557505aa3a4e43c83911233c38d3d61c3546511d47c04b9969ea8221c448812ee2148f89d0da2bc3287b306474638f32b63e827ab19575044895a1e226a3e8ad6041f4638ad4dc31c568890ca3d47992619e12f3d53d22c55c9504ba7a0f46a8f115a2fcbb91f30c2545044e9ca0ca56aa611d2d4558bf27a5d82dc32ce32d45052f0439c61e96b2b20b4498bb0f6254b797723e2245980d3aa674a986326a1dcc39810b52a447cad26e1345f8651e6474789061550fac68aa87d39416ab3a3a2a456941322174458833024bd33058d412b26840081526a1fc9f95619e788af1122fe9d878906154a98f323a21c1686f17e254c08f2a6e31c328bb2665381562d4f14744e98219f6143e8b53820b4269772d654c4a88b26a56c5f9830f647c2a98126e35425c9d15a1948e8c11e631cb91811ea13c1b4c30aa6941687d23e5dcc38f12d654c2686526a254aa89d2b23048e8ea0678b54f5411e247c5c8c32de5dcde95309a194c39831262144e832c8f2a6488e396622c9d97f15e56c4483d0832fc9a89526631c6093723a5e85e8e34c4474c5)
(br 94
(br 98
(k 2 2 0x12a57c8d)
(br 99
(k 3 5 0x6a8e72a610444935)
(br 174
(k 5 25 0x2c4de9a11a155ce511a1ceb29d515e5dc618a738a354c29352f627e2e89e92a304bf9310da2fc4991d)
(br 72
(k 7 27 0x35d67236a084fce5584698394d32cc998bd95f6642ccc197b13d2d4af97355c2829fb361a6d18b0aee1a64980a85d1e23e87aa6217e8f97f16733a4c4f28b9332784ab893342ad87a9aa17e9a836a3a27a568b2aa611a9b8ad87a39c588c1)
(k 9 49 0x13f0d74f49b98b07a5ec9a9bb30235423c458d333a27c8f96f0d71ec4f55f0b51e2498baa6e2cab897b2762e55b08bab62bc4f9811394dcb9b2e1e233cc791f126ab89f9375dc27ea097b1045ed1d13d3047382b666c20d4133c57aea47c1e8333064d49d93f2e25bcd681127ab424d4ab9f11722b6d29830ce20c3d9ad31e6cce38410b6164b8ae66f48e89e95739c5c456d7515e6f4c79bb07a4d45d91d61c2fd770bf5ec56d373824089a95b2e2594448072de6ecbb9c13026f4c38d50724ec8e9370b1304738b915e1b4c187aad624c7d13715f2ee784d68412766cc8115763c4f8adad661d7f10225d412ca2d6618d33762363c5570cf634f48a0b6622c3c48523e5c4b7878b3a6f4f098113a1045953f1b30cf5acbf13f2e49b89330e5dc1e97f3824743693b1aa3056715b1a64dcc991f382664fc9e70822ec4e8852ee6ccc78b135a2bce199d33e5c4b797f3c2614e293f0fa6f41e98d1ce988ab95b26239c6a9e107a2d66795a102196678871ae2d627cbf26a4c4c393717b2ec2fcaf0da2f6498ad30647c5f04f4f11aab598f2ee2e498a5e0cf26aab85f2fe6949d87d1765dcbd8ad30a1395ecaf10625c55c9f16b2fc4786b926474d693f2623049798f08239cb30cf04155c4198113e1fc4e8af17670cf083d23a5fce283937a224bb93b30e694c28b327e4d4a705a8f156cb18a70f155c9787891e4fcbd8e725439d331410cf1392ccd31762bc3f88927e2fcbd9333c27347385d13d4bc6a9770723044e83d23a56d6101c9ea1042d87897b4f423d3526e29c9991d23434263d3d0aa166b081661a6478b938271d4133c4f96f3064ecf0aae72cc288915e2745d85994e2ce9f98113f1e2c39c307a47435ce726e27e608950f131a39d310cb10e3047d0872e69a8abafe5dc998932dc47c6b96138255c678b11962e4538c12625ac20840a8247553)))))
(br 96
(k 8 43 0x9aa7a35eb88d2aba166c386a8b55ec2e89e86a97e2f85ab8a2ba3cc650bf564498da25cd287b2de134bf98f0499ae318b31e61ae278718de104bd8008be1a46b0b554c3cc5a9220c7564574bf13d23a2686511e6742f839af66a4d89892a619c950870954d48e9062e413939d3d2ce25c248f330e65461cb7966245650f32ec46c8e88d91a236ae8870ce25cc59ad1e65784389d173474b711d048a6a9b8fa16a38c6a9392baba8788b91663cc9b97b106114d48b70d2104ae85f1126744284b27e4f85f93516e54c5c9650bf5ccc9ad616a4dc6a95630c5ec4e952166274a711d5841e29a86502a2cccb16b47c46d3113731497933)
(br 98
(k 6 34 0xe6a6e1a40a86f1ae6c49987d3aa2142f89333a1ec7a85d1e633c9891b19616426e355332ac5d4bf16a16734d6b27e0ae96272abe1bd2347a87d5941aeae92a1565485593531c9791d)
(br 174
(k 7 28 0x6a95713a244ac85655731c24d5b15a4fc7345684797e20cb584e90a57cabb3e33a5658d1022e618eadb062dc2d6aaace13934d1f07d32c1620d32c4b7126348912d6215410ad10a0d26ba7a15a30c3e85f1962342893e0e32c4658870fa274bf8e71ae2e858bca1622cca71730d511a6f463b9a61d8113b1ceb284d0ac91a4d5d50e72768e931)
(br 99
(k 7 34 0x17f2b24749998f1592444f49c8b7306b284dcb324c174771760aaab2474d0ab6578658cf0f12b55f0d55ac5cc5bace1c62f856ae227ac48512de15a32a4d4d28930b21753d1652548eb1a1d52d4b2a8226e5586aaa623a2089f1a11aa59cbf08e9ce4e8aaac22e4988a71ae46c9791f)
(br 83
(k 7 40 0x54d3d26aab9392f62cc23d610ea18c3952f2ee4dc4f84f8fe1dc2c87291a47c25c8112278433c46aaa1a6c18678733127649a9750fe54c8d9c51021f56505895533d3b0c2a7a2782c42f87d0fe4c4d099d0ee2044f98326e67cb0a7a428b388f10e3943f92f2f64c44289e91a18c4f8770b25c97f1372bc35d330d324c1625992f2ee2bc95059a7a614569861ca2ac9d07a89d2e5a50812ec4f53f046a6e59d590ad4744bcbf)
(br 97
(k 8 47 0x3aa5cd5b21c9b8d709a18cbf9710821442d88e8923545ad6713d15a5f8b59b367cd68a096b58c4e55f2762ead08268d56942cd831574cc474598bf25c56c9bb0202a1a6258d22444d49eb2a16b4f44085b35a60ca095f33e4ec6989e97e2788e88102a59cd685a9af394c696f0824ecaf840a82b28d088709e2fdcd0b3aaa4cd770bf27a4686a85991a1aec397115b6042cc79b0616a44844b3a55cb18810cf5dc35d9f2766648b8d309d9aa5f8698825d55908111d565611951962ca2ccd49ca2b4e68f34bc5d85983d15a27a5f9372ac3547291d1ae4987993717e4744b95f2e42cc479370bf3544988125e504558a90b62ec951811555d4bd9850f227a2e5650951d4558591224ccb88890b61aeac8cb2c24bc4b8bf0821a4268a923a4f89b9351e22cc5f9621e223a4b8b50b65ac4a8af2ee5b8259353262dce286d2ee624248934c44dd1f)
(br 73
(k 6 18 0x1a64749f8f32ca5043cd3d07aa7a474d70ad1ae9984b85f88fa3a6a89e2b23a8998bb1f447457af61aeab81ecd527634e278f30aa4fcab88f15a5993111f1ea3c4a90ad12e5b92f)
(br 93
(k 8 45 0x2d44699e224e19872f667cd09353766f4c09590c699eb387290a11659cac8391a64b99d0c62bcbb8e70fa4ecc18f31394dc5dd330e527c4f57f0d72541ca6b8429ea4cc59d7b2cc2e6594d516eb08139615552c29eb1216a272c683d0865ec57d3f0c62747393b26e0e4b099d12a2fc8318131a1948f9bb07262c1758533e594de8432f65fc7399d2c23544a97734a5649a9a95d413a6a8be23e564ab08d0ba2c4275352e416225433d67635530b11374f4599352b42364fcd523e5045b89724434c8f86592e4dc6b9020cb5052f0d74c435d1d)
(br 92
(k 7 30 0xcb25c9f95b0cb11e67a7a2823e827b06196bd96f2ee47ce087515b254bf89e9ae3cc6a819e9e9a6b584a8d526a4f48d06aaeab887393e1553d428246ad64f4bf0d512a56c65aa62aa4d5330d51a62bcb10d72742be58ce513a65cf09c14bc9891d)
(br 87
(k 8 35 0x5acd991d0ab3d4cc9712de23c4a94126e4d43548d0be2bebb85ab06104ce89c9522be5686a9e61a15ad6113b30626a568fa07d5542fd3511e56cc287923a39c4f0cb1d42ac788e50ee4d47993717e0fe569120ab2fc4f4b51224e8254b52d6724b791d2fe4fc4698332a3cc56856939584234d537a4ec9a97763c1ec57c9a9963ccb58aa8cb2fd7b0d54cc19e5ac719ca0872d657cc68bf11aaa87923a594df93f1167545cd1b2b627e4884b91e684d511d5d43948113d2255904fcd55ac355593428f86b9592c25b823aad9415ac4b87288f5648f96213d5553116116a2c4c189d1664c52f)
(br 79
(k 7 34 0x2e9ea56aea1162d833d3d6040e26b8da1a63793b0b126a2b55b05b60c57c77075134739a10e7164162678fa0b34f4850e50f534c950cb2dc1521ec9b93f394458be05b95278b3a47421d1f18f0e532d7b0cf2444dc8f9562f64743cc2696aac873afe0b53c44a9a11ce5f85b8cb1564ecac8b31e62542c8650f52fc2695f59434c5691212a16a549552b22fc8d0b719d10e568955842c5311610b533d2f)
(br 85
(k 7 62 0x2aa3c45a99e4fc2c84310a65c3a86108e0ac0a8710f61bc394ad0c6704ce9990ee34c2dc730ce2aa8d8718a2654dd91d2b222cc393b26a9e84889e2727a8e70da3cc5ccb302f8d64483fb7a27e4e98111a5c4b79772fe23a6a84d4f12fca9837a6e0d52cc659621e2c18d08b127e8f8ac8cb1ce99861478a7a2c45aa5e2aa4bd310d317e1cc95)
(br 95
(k 8 36 0x19e8e8ba9ea3549a85acb509d23a5b8e75543544e54125c1aa59a6609d354c18cb3ca2665988933a25d590a92362666a8e723433c4fc5b9ea4082a4695ec4b99633cb99eb3527547183906e2543299f2ea20c409a127e6048e9330ba59ca08411524c49e8b726e35c2744480d5645f1591312a439c7a902104d499d1622b4d39220812d6788b33864ecc59a934e4d4d798d0e7354a098523e5d48e99d2de664b898908217cafaca0b51aab398130670c998952ee6f4cb9b32b24c457ca94bc39d61)
(br 151
(k 6 40 0x18531a0ba3c56716e5ccc298d05a6441d85f3661945699e2e6e684bb1e60cc09950b26bd3d097274318771e65dc6a867ac21b49993b2fe234c39930de2549888b)
(br 206
(k 7 42 0xab95b27e5ace19e52ee2b41e2deb0210ed089aae26143c48532a4ec33d9713a11cc39370cb35c249330da1dc4497f0ad5bce51893548f86988732e5fd5911d1442ccad8d71aa1ec358512b21a63692a12a25cc78cf7841e267af60439650665dcd693b2e26549f96f30e214a933d9b0ad57c5d5a503795b10e03cbd93d2cc9f8d2ab2c1834c4bab2684ba97f13c98941)
(br 176
(k 6 37 0x39c792aa234b72764dc5958115770c2495f0811b43b8d72d62362ae5b98126e124c49cb386598892fe27e4185aca96542884f3c20f4c183693f254ad9a115f2143549d2665dc275850e75ec595591e6774d291d)
(br 91
(k 8 56 0x531962d41c99e2e66143c8e2548413e23d40a8490ce69cca96b0de35c9882b0c22e6c084d15a54c6349e91a1447984c53d22c33255d5572c2b4b30690f20ec5718510e35c988b21ae394750b502b165590aa9654f44f0ee2829f84c4de8ab8e664c1b86f23667cd08612b219c798d71161341745109e678b33c20cc209530ee47c9f9021352b5710e50832d48503b9626342c43d6942b5c31392aac3818458b1ab78789121622b57713d39c1965aa3a1661e46b8f111f5dc2d92a11e11e698b130a734459a53966849a96f38a67cc09592a668c799930ee05c9ca761ae1caaba6e0de35d8307512e4fc4283d4f12b44493109a4744a8be10e35cbb88527e4dc9d0cf1963e8739315fc39533)
(br 191
(k 5 19 0x11ec69ae4749e93f1961e24a83f1222aa8f96313957c2d8788ce16abb8850fe67c2e93b)
(br 74
(k 3 3 0x27e799ae2b42cc8f)
(br 193
(k 4 5 0x8f8e734da147c970b54fc9891b)
(br 178
(k 6 30 0x33da92cd7b0ba2a4c89850e61eaca820ccb4c44e479b1612ed58752762ceaf87297b39c2aac995f3fa56cc293537ac493f19160439d870ee5a867b327142d4b9b1a19e8e88ea3e1a42f8410fa07d564d5)
(br 72
(k 6 27 0x3953d33d593121944f55b13d20c3f86f2ee62c355af3621f49f9a123e2aa2685a9ea504554810be0fa996734469ca548739e66a456931)
(br 189
(k 7 36 0x6f1666a4c28d0b2668c2f93b32a4d45696b30e9e8f31ad1663cc6aace784d288d19b6042eaafb3e474b888e8b3564cf0821ce2789d0e319c3b93315b27a63cafa2e16a2c53107315239d730b51ea5ac9895923614c3390a1cea9937)
(k 9 39 0x5ab1e474a09a91061cc55c22aaa3d4354f326a6787726e4fc2b43951b23aad8c789a8f52c44d4792b2208474d716731e4786330e4dc3b93f276dd855caf941174adb4e05d1ea5a89e1812b647c8f5ac39c588fa03d35cad93f27661c9b9022c665c9d1352142ce56ccf0fa5cc4eade23a15f16a6bcca91f26a548430e6784a099e46c4e8770b535cb98ad13f16a27a9a91f28234c9711719eac8ac8b203d2d4504ad2044fd6f0b1214cb2829e89eaaa2aad58ba89e26a46dbf3c24e4f388d1536044f58d14169c1ce9e9556ec32c58b8a2824fd6b0ea2825ad9338627aaf8baa3e61cec8c9ae627469c47879ace46caf96b61418c851675bc5ad5b0e72729d84ba6ec583e2678f12ce134c08f523e4fce29532de0b4c397126e734b50fa4d49d8410ee1a6798d511ad082a4cb17c342b580f1ce69cd49a330a2b47197138e784d6833c6ba7ab393708f27439c770d723a8f89a92e4fc55c739a156c4f4b394113d5543387713a25c9b8589ce47c23ec6ab227ac28bab5a2b29fb2a26a63c6056b2b204c7991d13a208a08a0b5a1ce5658d15a69d8709d0568f212e439591414755717c2d6ab89d0e327e4b8fa16a3d47513d23a4d53b0ba91d30a5a90a1e619e78902598a089eb5e35c3b8679c910e61cdeaaa1621bd5f2762e29b8dd9ce5bc4d4ca872196218410fa27a56cb333215f31eaab161ea4083d4b535aba85f6944f432ce515f166568af93a26ad689a89e9352cc134459023cca989d3a2b989aac615ac093b1ce27a2720c999eaabba46cf51e26a4b89bd2a639cb18411aa4ec8e93f302c786b55526a474c099115ae686b4cf1527046a9cd1ced08b58be5bc2b5370e32aaca91f62435c2cc9a92e998554cf1ce4749d89dace2aaca856ad657c5d5a1266bb88d8ad1372c531)))))))))))))))))))))))))))
(br 82
(br 152
(k 6 38 0x588ba2a4f50729e8ab33e674568911924fc788672ee54c3d9791824d4b5860b0a1ea3f860b062f46191f2de2e49b93312a27c5d97f13a3147992f)
(br 94
(k 7 53 0xc48f13d55707a17c0686110a2b4cf0ea24c3d8a915673423c599c210a58d691656f4bb9812f25bcc39391766149f8b1a3e2eaa99a519a3445944f57530a12e34865b8e19ccc8558be1b44987f0c20dc4597710a54c669c53b25e4ce96f0d6604b484798e3c55f0f519432c9f1572e43c45a85937622c59986282449830b94ec18b32ce0a7a5f49d8ad2e61642f9c5112ad8688f15fc56caf17e4cc3451d1574dc6288e92a3249a8c1)
(br 78
(k 8 52 0x228aa9a29e84bcb52b259c709ca2d4c78b332cbb9b72d6654bf86f3061fc9b8693aa47cadb161373cc3d9261c2ce85f30e5bccc86727610e6a8f10a70f34f4c30972a42aa79a3a2b24488b0b32ec5ccaf93727a46c8f93b25e55846ccb0d220447ca93345cc334f323431c5389e99659c668f21551867292f27a2ac6396e27a2fa4f5852b61c2c48cd31a60d631374fc16a578e11e616cc88bb1124cc1a96714e47c9b90604a394538708fe428728cb27c061b3a788bb9224745b883366755552825f44087919a29c5497e1e2384650f11ea5ac3e8652c61ecad93f38255c8f8791c21b46397326e2a45b8cb27227cbe98a1e63d49eb022b24e47a93b30e2729b8f154c56c9f98126e6485f9333020f4348513ba25c5a93935e62cf28c92c6112c98e516229c3c8851026243a8832a64f53505a9963cc4697219247cc1)
(br 96
(k 7 34 0x2a49e85481a4d4c79a719a0f6ba857afe2dc4f48b0ce55c628f30acace538789731e6c589a8ca1e25689aad626aa98549964cc4d56f0b39c65fc5688b2e65d49c95326eaf83593717e5c832c2d2ae5a8f78ca4e43e8b108a7196b11a3549a8b90ce21c4a8ad26e2a46299526654c5b8a723c2723cd3d2ac7248e9350ca54c4a9222ec324c313e47cbc92f)
(br 95
(k 8 33 0x334af19a6aaaa19e9f8ab13f5dc548c72825cc8f9750cd4cc9b86334e4e4658f511d2b42b53505a55b4743355511b5f49a9261c62dc554c91ea19a658d55945d49a86aafe15a4a96f11b30c4e46310e204554b71061845595926e344355331964786d48d82f39e604589770e225cba9e24cc9b8893064d4475592725f46713927c1aa7184099a4692f09315b3d49f8b12d22dcc095914e9e83551d112164b18af2f25f4a0a0110220c554cd5ac34a7a98a0ad38c54972135554bb)
(br 79
(k 5 15 0xcf4f4c31ea1ec548cb0a925c2c4b90f531c3c4950f12245fd2f0b23146491d)
(br 93
(k 5 15 0x1a146cf50f54d45482d4cf1669e97f0e119a44870ad21ca4687992a266578c30f52724dcad1221866291d)
(br 75
(k 9 54 0x77152aa85ca3e27ab39370ea12c554e10b178c354f305c8f333ca701c8ab2be3cc9ba7ac487291b27e2ac8e86d14e4d4910e117c38c870a766454c7895a2720b395f55ce6a7a554559ab33e754d299530e6849c88730a65c5c95327e6791d5042e4558b394e4dc8f91622e3c42dc56a8254cc39852ee1fcd184f1724748311b2ae45c9f96718e1ec709813325649a95323a1ca5386532e4dc798b21c21023e97d1625042c95f5a45d49e8559aa4d4798a72b226e4588367411e638f130e384b299d2d25dc9f8f312646c3a86522e1dc8e93b69c07095f23d3d33c3dab61024f4850911e23548f95b1ca384950ad0a75645893d23a2548d0b38b70cf6145389eb1270cd29872d227acf9e30264fc3a8e11221e2cc9d50af8b12d4a915f1ea5045399f3ba3845932a54c5559711b2343c581139594bb89e90a2bed393513956c2ce6795a2be559c616e4e4830be12c7993733a2544997923ec586a91f60c4d42a4b10f326a4a99214e3cc568ce1521ecc50394b3a7a4eccf4bc59c29c8116a6f42895715f34248848b2e19cd29393222ac5385590e1e46f43707d714554830f62e40f45f2b62b63b8e09411d4ce9ca3262ace10b5654685594f423c5a8ab6bc554550e503416e6795a15a4287a8b22b6bb91f1aa4fcea85b85aaaa685853022fa2b57908715aa989ca6a5a47991d18a324cb0d50ac9751e629cb532c628c90864bc569372bc46c6591d30657c5a95b16247cbc8a91e2314bb98608d35533)
(br 86
(k 5 16 0x46c21d3925e3f9371c62446391d1666f4ad8af3029e8f326a3146a8e1)
(br 83
(k 9 62 0x23a22c788658c670cc098713d3cc47dc50e31b4c48aab0a0f116c2b14111ac585f18e27a4488e90a674498e11932cc27a9c94132e2244291d316784408752ac2ad2f2faa08873d21a4db96930a024fb9d537a624319dd112474c888116667c3286f3026743a8c723e6344986d30e46cac8f31c2b398312f5dc3c4689061843946715503416a9e96706667cc09390d6384bb92f4ec5d5791890d6071aaa4742b8714f5730a6154dd9bd33a55cd19a130667cb38110b21d4168312ee194bc93b6640343ccc71fc2145b8f119671cd088d3264bc338e130ebf8658f61e24f4b108f9caa987892a2829f89f93b3242aa798c72e455c388f11929a865a6607d1791ea3f9e62722da6e09e1221bcbf9853947988325e67cbc93507d3c4504e133a1843487183e8e35544395612f33d3b13b2241682721bd553448d13d2c42acb906898e9b93f09c91aa987aa3e1e28e87292a3369991e2724dc7998623a4d4c505baaa034bc93f106634c491f0d63843c57f14132c638591861fc998c926e668325552664dcaf)
(br 92
(k 6 21 0x196718b526659c2d48512f3548e838a4396f344f30e56743d55b0d515438cc7306254649350b71aa9b8930b730c588c5)
(br 97
(k 6 26 0x3cc78a6e33c669750d52d431d1b0d118e2d85ab1226e5586897d5e4c28589591e68e99f0ca1622d48f1850ab5544f04796a6592f09baae12265a820cd32c474f157c32d630ab25431cc90e524c2d51f)
(br 71
(k 9 51 0x9108e84f55432c8709e9622366593f504b496a38a5acaa8f12de4fcac91f1ac0ca9e8e5122ca9810b4b163c4449790555045d51d1e64bc498b364411a1ea64cd0a7a474b799e5a4328f35f4355990d50b139585055ccb27e5a4fb9ab2b276d3d10e2243788b23a714ea8751e21aa468430ce2ce3f865b4e4ecb785886e6043556b23e184cc89357c614269a33b65048d9f733c8e9811e27189c8de236458b3a7e1c6de9990ce1a43b8b30ea2042f8611260f48f87b09e58c9796f1aa0b47997901ac483798f2361f47995f2824bcb59971264fcac9850d5474850fb8031661a22e98f34e4fc1289338c7984f1b42aa504e31e67081acf588d36a604378d516e2c4e31e6654b79c53824fcb599b25e62478afe28208739471abe578aa94123ece89e865abe4749f91f39e236f187b01a754f587d1aa27acf9890de2dccb88da821c64396f0e5224458f311a6ec9d92f1665e4ab0f11e64a89e87a8e11911648b9d136669cca98f32e504f58310d2144309bd15e704c0a72154ea91d15546cdd8aa91d5643c43f86105a0e4198593aa654cf9810a25b89533a17ccc96f1123cc979791aa2ccc70a091d27e5aaa60aa9593948d9bb3026bcb532269c43a013aa47c244afa727ac378930f131c4f4b11392343c4b313d65464c3455f3842f93b1aa664ce9c52a62555b1af2ae3c5350950f359d3318a18e5f4408890ae69c9f9351ca1948f95b28220d37)
(k 9 49 0x1732247190e71cb99e2aa8f50d11dce991732a69c8d91f11f2fa9c88e8b219e9a8788e31b41a33458d19a4cc8e91b22e4ec4e4e364c166474c75fc21c38cb71ea6548d92a23e2b259c8f9a72d21646699ecb99b0952724d4d393726664d8b1551e64d48f91b2725f4ab1332fa4888e9922722ac272aa96e4d49989aa6e468bf93517d47c59d335ac2cc4d4cf18f47c6711d122628b788e8f326a6790626e5f4e10e317f59cb999f106314b78671c2714b593923eb282fe66975554a99c72d647c9c9a126a3d5891670c54dd3f05a82f9c64fc588d133c9a9391ea4dc8504289ca3e2ac9a99e0835553713538c8b09a9e659cbe8e123668c7193f22e2246691d60c328475550e3214564951062a43a97d11227e439330ce1ec798f52bc2aa8eb0a09b9652dc668772b261c8d81eaaa98b2dc799852143ccc70f32c43949b9126044385bb424d4b50f327655871879956cc89d8e57143cd830ca5ac9fa7a05d4f49c9852fa1c4c18c92f254c8e91b3ee14cc486b12a21c448b39163348f89e98eb184ecb391f46c9babe1e659c718af0ee17c8f9260955549e87b15e7349b98510261c559390e527263c3d8770ea69cf09910ba7dc4a8af26e60cd191b38c31e4dd573d4afa8216e5f46a9893464cc629791022252f0ab1122ccac8752ee16e9998132608939557086664639c51aa5fc31c598ab244308aa86696a4284f4cf37a45c1697738a4e43d9970ea2bc2444d112354ea9990c6194638590c2604ac8e321c1c69e8be16a614488612fa775690a08f50b65dc44aaab78b3a3e1aa708728d519c2d53f13f2b233553159165334b392f5e41ca9e87199e6142f15f1aa5dcc29596741065a9594d42ea55a3a15f21c5509e99e68c549672de4d4f31621c6648c532c4741f4f496a1cd2cc6bce32be9e99938a4d41c61cccb26abe866b3a26a2f8598ce23e4a86398a38464867a764dd5b))))))))))))))
(br 95
(br 151
(k 7 53 0xd52fab39653965a4d39393a63242f5312ce7a8690692a43c59136a704095690fe30c214873aa4ec328c92724fcb598558c3349f0b12be61c55b121bc498951722ec578c713a60c1e2b39a26f4c08669412243c5712fe6ccca96111a4cc599bb2de5dc629972f2304ac96d)
(br 174
(k 8 43 0x2f66b4ac9352724f42d8488a667c39cad2822365ec930698ad35449ace08d2447386a95e5884ed1b25c272609cf2fe4fc2c86b9ce5b8ad873ad267cd390e272cd8669962ce5dc5cd7f63439d6323e1355fc8d93927a505550d72aa474bb16729c9886948eb8ec28bd9410d55544f5cd1ae475750d39aa334c7056d690e767c389d526a4dc639aa478564d5155182ba8d21aa584ad93d2aa4e8b093d2e639cbb99f13d5fcc29752724d58313b2b226eaa975282b78668c15e45fc9c9a133e4fc6696727aaf83048d19214c588b72d260c4097919e68835cb718e5e8648e72ce4c46588e94eb289c8cb5f431cb093e30c6296b)
(br 97
(k 8 45 0xf224c598cd2ce2fe998650935a4e29370626a44e5d509119c578c917f16d6fd9703493ab988eb060cd5558d0488da3356513921c6593110269cc08bd27a34c6784cd390b74d4b392e17f11e6845e9a73526a89aad6b88d396b19e34c988c62c4bc89e84797a16a8eaea1962ce4ec688cf1a64c4b18af55466aee26a6cc6996b13967cc19732de604b198d1355dcd08b116e4c4bab1226a6d43499508614ce29792da4e4aa95913a314248cd2ee5c4598b75f4274a702d53d32c9ca821352244f53b2be504589560712d46289d2a42726788b96a5bcc194126e1ac5988916e4f8ad)
(br 181
(k 9 50 0x26a57cba9b111e34c18d6d03a6149d0d21e4679b107e7a46997534a59c6693d13d2c457867b1a7881a6afadad389fade2bec08668cf594bb89ca661624688d88f35c9889e98213a1aa7aae62be5d8438cd1ea4f8aa92a1e2bc8b902453f1627895a19e548ca8caace4ccc29c5362594c68a913e69cbb91f33a3044199718e2bc1f98110238a18cad2f24f51d13f266b089e8af93d16723cb991d2fe604569c12f22a4639312dead9612ee5e8304f12b2b188d8f526a5bccf89e982be83888f1ea4fc628cd266304b0ad227a4e41e46a8912c65f4b49bf57c5f5651a61224fd310ee5dcaa8b92c25e49995913e47c3c4ad1825bccb0cf9aa32c4e8c115a5ccc916d08eada6a9352d21eaaaae21ea2748f96723a5a4b88c92de27a588bca7e13acf8b91525f4609891674ccc18bd15a1dc4696113e35c24d312dc33cc28f533e59c6b89fac2225411551ea3345553d2822d247caa8d557c4a8c90cd27c4d531172234b08bb2f23057b)
(br 78
(k 8 42 0x1354dc795b42f9aa26e5b8ab0f565c3458916d62c314950d51e2448652661562665b99b0ca7849d95f3662eccbaaa1ce4187a8b72aa468aca3e0d546caa8853b273c930b708b4d5a71522b64dccc91f306b88b913f1352aa9c90e0f51725a93f58c39cad13333416eaa91f3024cd770f517f10e2bcd50be1649f8c60d53c460baa1aa0932ccf531c46caa93f2ee47c3186532e58c5c8a92e231d8d0ad2043549a9962da3d45b95527a2044686518e5ccbb9333b222456937366b38a711d27a126ad865a6a5e86bafa5042b63d4d727c2aa6a86a9ea2f4c0ac21374d4b69612aa6480b6b1aaa9e24fc999594e4b09991825043189f15a474228891022e4428cb1924b931)
(br 71
(k 9 47 0x4f51b33c568931672c259849b2e27ebf8a096235c2acbb26e27e578c709cb42ad86e4438d32721c4349991565bc3099d2ca67cf15f4204598d999e272be8951564dc6382e96e5e89e85aaaa56caf8bb22415e1265a8ad17a2ccb79712f245c4389526eada6a28256d3104e4f11eabe8b70c2194d991723e554638bb1122acb78d52c227a9a9962ced0abe56c38d750825e41484732e0e4ca9a50ee0da3486733210c2ce5b90a17a3285ba3e16ac89b30812ce57ce295b23e1b55511b5c46999d0f227256861112254318af26e584116ba9aa2aa5d53511a11f2dcb31352ec971a116a3544b8a91ae6ec9c93526e6cc5b9821962de6aa661ae25c474c133a18c698890da1aa598872c232cb884395e5e4c096f27647c9b8bb1560b546c8d1374cc4757513d5f5590d5169554554f51ae2342ad61314354ad8d72620d533cd327e5c81164ec67d1b0c61248e99e614559a910a3048b89515a4dc328930f218444867ab2788b71ce31c5c86f1765fc469330f535c9f)
(br 79
(k 7 39 0x19ebe867ad26a4c286f32a1844e575162644c097932e1e4638a70ee21cb893b3064dc3298d1122b4f11ce1eab08950ad1969a9331552dc334628d72c2224da8bb12e2548fab20f139d7f15f24c39c668f55ec39c66956156474b9)
(br 101
(k 8 34 0xb710e14e3445490a2246693f0cd094c08669356345d86315e31c6a85b89eab22a4d39410d52c4d288324419a438ad9412da0b4ac9af10671466a36be9792ee2aa9c84fcb731a33cad1591395f45d8c71a65a4bf85f2e21641c9632aa18ca08ad1aaaf8488cd3045546a9560c28d8d33025c42c53927e06c229bb33a7142f86515a788b91aa2248e9770c63345397f1565e4689b311b1a64e4b72f4354c91354cc38c5b84bafa3346097b0ca654c29b323a5544485399269cbc9595842a49a867aaab791f)
(br 152
(k 4 12 0x33cb728234c34aaa56c609c533e2acbf93f)
(br 75
(k 8 35 0x4f4b711a2cc339e333224c629c314e45cb693537a1a55513d322ad85baf21753557105b9aab389b8a932456d7715b38a4d4ad0b51ae5dce19c538e6749f9351aac186ab3e0d32825b8bd27e29c348652da35464ac231a27e4ed1b2aa5789f91d27aac88d88123a55447cc92ee67cd19373064f45484b2fa35d5f05e92217c3287728229cd09851721643c8691125b4c18a915e4fc468c51ac4ec2dd3d26a0866789caea58464979152608568d518c32446cf51e2204c70ad27e5d933)
(k 9 39 0x56ada2c2b2a7e0b29e86b0ca35c9c9851624dc272afafa2ac1a28eaf21a69a88d9393164d46aaea2cad9860863a365e43396530a794cb8532ee664c08bcaf664416a9ead2272af8559021e2b18cf0d56344e5752fa47d5902b478a3a2e43187736a649a110231cb997d0f54f46796d2eab38648714b6a7e0f156c2cd593668ea362369e84fcd568c56cd30ad2249b9771ae2ac7393524c9988d8c95042b24e4d510e16c638531a673cc6846a6a2fe99844972754ba96326e6245cd670ba236678a90d52d42ac9330a5f49e9415543346a8b296f10ab08b91ce4dc68464ae223a388baaee2aae28b0afe1e4334b491a11b504c49712fe644739c55cc555c32722c23d58509571ce79810bf99abd82aa78ac659d6d0894cccf8c117b1634749eab213d564b1049aaa5a8aa9615e4564bdb061ea2ad7d02da729a8b08b0a7e5696e13927e7a86aaaa236b49611764cc6097d152474638950cf35cc54e49f9ad10659c239973461acbd97327a134718d31ae2d433ca90aaa3a4f48926e69cbc85a92614c584b31592c41c46aab613f354af06aa366385aafa0cf3d45b98a2b64f4ad0f51aa24cb904a95b4e46989326e9a85b8b51ce1ac4dd351561a4689822c21aaaaa6616e46d412442b45b835cf55846a8698ad95f3c4930b75dc1565bafa224355350d518c2dd7918e4ccbd05d06699e47c34ce318a3d4bea3630438c9c91267c204aaace5dc57869ac21c65c860a6e27e304ad0b70b94e48d1371c6bf8b09921566388e8c611a9a93317a2eca7)))))))))))
(br 96
(br 143
(k 0 0 0x0)
(br 151
(k 4 7 0x5e8d11262b2b58f313e4c430cb7)
(br 181
(k 6 43 0x3345a9962cc3d9c3366594439590663cc0a86f11a24d3d2e65fc3c4a918a26a6a8bfaf666434423c2199e45d670f35c4344950d360c27c5d3ca324999312a62745d8b996e19eb195d2c22445c9872f21354f4d7)
(br 79
(k 8 42 0x13911d04d2d45e8b499e15c22c8f10a46c9d9cf1e264c33cad1372cc4d4c7ae21cc61aae2bcc29a334a18abd98738e7988b16e7841586742e19a279a315e23cd298730a5ec2b91b2762145d9652da314618f15fc1e25e8cfafa60c8eade1ce1065a91b2f6174ce98711a1cc568cd1122546293a4cc9893f05684f5354dd573522ec5793f04e594dc9a335a2dcb88cf2da6d4999a530e4c4b909b8d34f49894e2b631c8713754c3166b9652b646cae88735a564c2abe26e558a995f06b56cb79960d71ce1bcbd93f06556cd089d10a9eac21ce4f49113532439d79)
(br 78
(k 7 37 0x2d4ad96a4e53d18666c208bd15218e478630e724c2de9aaee3149f89fb5a11aae86292e1a28d82d4d757c2d4588b30a41a29eac616641953058ade5587395a1ae6483c48f194244bb2662b24f56109e8ad0fa9b8f159c2544797d2e439c688c921420c39c8f21c3c4cb19a1e253931)
(br 84
(k 6 19 0x29ccb0e72b53d08938c989ad2a64cc4e4b10c915a4a89aade3444d4c519a2ac9f81b4bea7ab0816e5ea7ab3979)
(br 100
(k 6 25 0x854fd1d26a2d45e8d31766b43064746b95318eaeac226eda84a98633c4b8ad96124c35d5f058a6a568ae8cd5c44d57d1355b44d4ab26615a5789a8ca32c98979)
(br 74
(k 8 31 0x4fd1d04a9b91a4693f1e29e8b50d76b4a988313759c4fd930c61ce498688e330a5d4218470d127e17ca99e508611c8d9124385a9a61225a455d1d0d346c9f91e16a34cb793f2fecd89f88f2e44ec4e48e96a3155f0bf9a25746b88d27e5ccbd15d236236af8ac9ce272ba8f32bc1ce5a85e9755a4639671a61742c46b8e757c2d4e48d31e6468afaae1aea9846972314970caad25d4b29a511d1b4ad89315d2bc9f85eace27e54dc513d57cac8c55840e4579772a6794208b935264cb393f2fe5ec7888311a1a25e8ca1e611d38cf11a65393727aae91b27264ce487d2b6714128f135e23a12e3c437214a988dabe1c656c4dd695d44f5350f320142246ce89390d3704b31e23684fc8f1e661cbf8b2926cf85d100a7a5c8578ca29c610b51393c4ad17f1e21a67199a4cc39cb78371ae5d85a8d330cbc931)
(k 9 47 0x57c9b8698cf27a3156115d5d4585392fa27a5f4b50bd0cf54cc709bae6354ba9615644f4ac91b10e664bb99b2d273c9b9710ce3620de9e91d5d42f55d19a3142cd7d3760949d961262ad838c738f313c5b8d338e13513c9719ed180ce3e827162578bd18a31cb99892fa12c678d70cf54c9891b1a6cb86a8ad8e72be1acaf0ab584cf8370bd1742997518ebf83ccafa7a54c438ab18a354b0873afe4fc9dac616625cba9533626e49d8bd19eb385987895635d6f13d26a162ad8f12761b46697b3be344dd8c51e67f4da9672de17cce96123a2ccbf98310eab89b869a7a5a4af91d15b574be84135a59cb099911d31460cbd2624885f53d2be21c6796318e27a4889bace1a2bf8af8b32ac3289baa627ab08c519a568738d727e2dc419760d133c2f45596157ccb26623a15a688cf1a62dc6b9862b234c9baf21ce3cc9c9b32ae2ae34d3508a3542bc4755f5d4b89c10cd126b38abafe4ccbc9312a62dcb78c51865c855d6709aaae62cf115a2acae9a52762449c9371370de35d7f137584bc8c326254c27a658c318e5e89a9264cc5d8af29c9e9850da124d59d332e0944699911210435967072718d127634c26a2d4e32b42f46baca26ace871b5a2cc38d5d0ad1844ed7105698e35c615690bebf8af95b1aa5785e9672dc2ccae93516e5f48d91d56479c3c53d2be5742c58b0ca19339d7b0c25a44b96706e9b8569862ec3269b95616a162719711575a45989a9566589b95d23a35d6f26215932c57ce34fc27a5a86a8b139c912f223a2fe2dcbd58455c1d45a9854f4b90e315a2f4c4971276694598ab1ae2ec48985346574b09790c25fc5793f26e538b389a9cea989aa663148f)))))))))
(br 173
(br 78
(k 8 43 0xb54f4e10b339cab881139684bf8c89222e24f5a908eb224f5a73c238a7286853d2f44f53713f326cd89a9395dc16a9e9813c220c9ab2a16d4d439c9aa7ac48589c55f411e6a91d1024489e91b7541ce5788f2b44fc9bace18e15e7390e33e1cec89d53b2714be8e127e21c354cb664354aa8f11ca4a82f4e7674ae831d392ae1e2cf89e97a30eae8872ee674b38670c72b44097d25c2d43d4b31e22f4399d5236c184b8f13145ac555371e2a9859873afe5bc5891f22c35c8d8d52ce47cb588123a5f44391a15a46c659521669d89e85a99d564be9572c65bccf8bd30214c8f88bada1a2b885a98e5748e93b30c4f44a9372fab08ab8cb0cb2bc8513d1a9236664ae99b23e4786395a1e2548f52e25bc46c639622364b873ac221c4293f15932c9f0be9ce3d4b906a9ce384c90c927e66931)
(br 79
(k 9 34 0x23a174d32f4cb1ae11e5a834d692cc5d5d51390d746d850e1236aa85ea6a2364749a91639c9b86599123647c9b99d1e25684786995a49865d3d13967c33d3f0bd7a43c59d0d61dc7395f59446c569351ea378b495557424c598aa99634266af626a684afafe27e26a6591d3242ba5889ba6a3248e98a0d72d44f4cd2da3249b91d1ce225590439962cc3c4ad19239cac92e13939c7a97226e0e53c45a95a1ae31d692aa1e446cc93422e4bd99b1ce1ae9892a27246c6597b2fe324324cd58434c3896f27e2b4ae93719247473b0e056b2e37ed39874f43c57f2d22eaaf8789ce2eab795d18a3249b865972584ac91f5f44f4be96f2e2594279a1346554c38c923a5fd3b06491f46c73b062b246c569990865ec578970ba5544596918a3242155d2625bcb88ab99a5f45c97f2345f45f4698d7166554dd89a96a9e8712de5e4a9842ab2071c5487f1126ec6399e9e9e2ce8428bd61c32c59af623a62878afe13d3846f0d760c3d48d2c24ec5c95d26e22c498e72444746288b32a58446917332684be8a93365a46682b53d32c4388d93723e599711375744e46f0ad4d418a65ada1e223d3b0cb25c2b4b9262324c3)
(br 92
(k 7 31 0xaf1262446b8ad23a4fc9e8684e51664748f0d515a5e4c29c16ec4f4952360913557333a1261e86898e1626696517934a5e89a91b2342f4cb135162bf88f9755541624a91b2da2bcc926222e61832d752c215a3d48eada5549885ebd2b789f93127661435d371ceb486489b8c92767a8e5186b389a8cb2762344589326e2bc8f8b0abe554c29315f4394be98a19633c638d718623d6b)
(br 71
(k 9 45 0xb491d0e74f44d4b32ae126af98b3c68142487126a3453d0c32bcb599505a5e4429c510e094739573762cc8f9811aa47457c49a7e19e1749fb2e0d7a7a6391b1a655cb391f19e32c4f4d767c25c5791a15f4f49513d1854e49fafe2ceb79712d459c728e131433c9e8ac9c63944382d11a344e28d71c227a0ba6a9c90ea7385a986574b10599aa2c4b38b54dc59d3b057ccf32c589c127e7345ad813a233aca88d91622ebf9850ca196349bb1061e2368419667acb791f38a1bc674e723a17c4e4c70b52364a9712f258457c9703d21c578c52764dca909fa3a575530b52d63c4638cea6a4ec6288d2ba59cad16b26a9882d478a7a16ab49970da30ccc9cd33a15f35caf3d65bcbc9bd07a17cbd88d2da11c568d52e2584ae8870934dca98e704695a9a93b0d73141ec5a92a2d25ac659660b68f67a4ae9bd0ea4ecb89792ca79cab96332e5a49b9024b8b491b2f69897a0de1752aa3855f2f61e234cc996d32a45daf32e66c438c326a674c086996677c46cc5993336624349a32b44986595e1e2674568712353d13d4ec4ed6111b614ae9372b247d7d)
(k 9 66 0x6799119a4e43aa55d751a23249f8cf3422445acaa8d1564565bb33a0653d4aa92a2aab482f4b35bc4e5b10ceab2468438952da6189b8d73621ac699a93345543d57559c5ad1d3542aa39d3926e59cb49532be47466af61ea57419e58a6a4749fb3e27e4189fa622b230c4fc3bad617c6b8e138a3cecb95733e59d3d15f4ec5d4bd9e919255c9d95923a54ccf9e127ab0860cb312e47c57c8b30a23ebd87291a3147091d27e2d49e8af055ce72cd390933344e4c32ce3c42cc4fd3d5ac9895a1aa6149a8bb95a6bcab8c923e1ce9f8b5b4e12ae09790c31aab488b8d766c474de9810f1334b495f62447cba93d68459456ae219ab0864aba1aeb3861b3e13c9885d5fc27a684b28af16258420d1d15525c638f51925c4a995746c7393b3360d29a8bd1394dc6b9520d32cc4f47396f2ce5e4de96123631cbf8c919a22c5e83092e1dc6198530e5698309e5649886995e0e2aa873a6e24caf91f1aebe82aa65c2f15e38e62cac8bd2d4038590be10659819a624fc565812ee5e4b887291d654c28aab12184cf0bd45c2d57f1172be6b83491d6442186bbce2b2cf8c70e51dce28d311d354394c523e1c65e49898111d5646a9890ba5c4ba9621622d4ad05d6bc2f57d15555c108673f6744168473d287c289c13de614b59d336e78c688ad32a60412a7a30c2cddf0b301ccb86113f804dd8abb2617c4fd9908609ece8c51aa18c3a91b3ce7fc3d8d323e2c4c88772ee6bcbd858a2e5fc63ace1574f44fc9718679c8b95509f9e2b58d75a44e4e109f922b78b3aa60569222f4e526a1d4244d318647c8716757447d61192334cb)))))
(br 113
(br 87
(k 8 43 0x9f9372ba1fc6b9730cd09c2ccc1b122aae09813325c4cd873b1627ed388daf621c4b9bf0aca365a8f12822e44093d04b92a2046b84b3022e43f91b38e5047897137e33cbd8d32e621c4996e1593545baea19e418c191b2a446c891375f457cbe89fafe6588d91d2723543555d2fa2a5850baaaa4dd790cb4d44fc9b91618757cbe9df2fe1943555d11b5ec468891e2568aa97b2fe4d4be856aea5cc6b8cb65c5844f465abe282aaada27e57c8f13f1c253825c8f1ea46cbc9622be63931)
(br 71
(br 152
(k 5 15 0x33d1b3d4329a716617ccb88908221c9f8d726a39c588ab)
(br 85
(k 6 25 0x1cac89bd36a704f898134239ce284933a7dcca98b30a9c8cb27e54c6a86793d5642d48d17b2cc4e4b113b2c244887)
(br 203
(k 5 12 0xf22b42a5852da21ccf84ed675f433d7b14127e588b1b4a5fc9a969)
(br 205
(k 7 48 0xba5a9ad1ea9eb5e6f4c99d30a27dc9d97b10677cb69c732a0de46ce123a39c568ab962106c28aaabe1ea21d9d1df16268c8b0d36041cad795f67c384589f738e554632e20a09966843196555caf99d1c2474438d359ccf0ea1ea33c65ad213c4ec9c91218f504d70cf23aae8d50c5aaed3827240856ace1bc8d8cb34e67b7616d18eb3ab215733c568e739e1a4548570da684419a730217c8d11b11a614952f224cbf935)
(br 180
(k 6 26 0xd14f49f96e1ea6798133a664ca9eb2ea1aa4b9710f55f44ec6b11235ca081e4b532c3c46897b19e5f4cf86b2b25fd9317f57c20887055c9535a1dcaca7a2ccbf9c51163447393f2e2354b10688cb2d5a716557455579)
(br 191
(k 2 2 0x39cab961)
(br 67
(k 5 11 0x1672c632ca095f1060b68d99f30a4e4d386d34caf8e72a456953)
(br 74
(k 5 21 0x7a98ec7825046244dd82d0962043e8853d64d4aa93b1ce17955cb31aa5ec468d1)
(br 189
(k 7 55 0x2fa0f4b531e7fc3d83326a7144e5df2ca16459d1716cd08ed91a6ec329a31961ea46d5f0d19624189ebee6641687f0af9523485aada2cc4f58132a2ea58caab4a0a9394de88206f3c4af88303e9e25882d07a654d296d24457c7a8f126ac28d78f12be684850ea2be20c319c20523c5a70f52241b51d0b32be7381e4b52be474dd9ff372604539351ea56835b3a1f76bc5f33e5c4bc8b3ab224c339531aa5842795d)
(k 9 59 0x13f19615a2cec5b423d46b9e91c246c37b1e0d6684deb1a18b59de33822ce398b3bee0dc55d1707315acc89db967142b46934e342af88d9a731c395a323a2be2ea6f4b532c2a42d0e558468c8b1a118c196bea6a4fc2d4709ad654d5a7a16719645c9c9a33be6b4459db27e2726991d37646cb08409e75042b5990ee9eb262ae0916b5391442fa3c49fa7ab69eb06939c3a87148da7a4e48eb0a1612ce684f79d30ca5b4c48e737a1449c91730a9e93b1e14d4ef9cb1ae7ace299935a6acd191d2bec089f89e152644d396d30a0f43193b0621c41f4691ce689530970114b3902a09a733e22ce29d13661bdaf27e2369d9eb05a1d4de9bb2a63842891d1a239cc093930a4d4b10394b1624d186ba362b4118290831943986b05a7142b8392765a872b2a4fc50585139384309b3356474cf0a20a255c630ee19e219990b2272738b29a22cede93503996a59c5baaa27e27e588de3ce2b438892316554ea9cd34e45cd09a33264749f9653a61dc249c50b20f4388d124462cb39a33e27dc379ab3be6142c8b726a69cde843382cf8afb022725d4198b70ee594d087137a344aa8d75b43a84f2a67acb089616d2c4d09121413955d1673542824d4af83930a46c3393b1ae6543f84b0fa5b48e8c70d2144aa8f1196678f527e2f8489572be45c6b8772c21acc0863312144569351eace8c49b117537a18cf49f755c39d9f36a6a4369352ba152d09612143c4a08a0b261ca30858bfe19cf787f05211c4fc830ae35cf595f3a61d42c8652aa3848e8b2b322c22295309e69c3b8c0b422242496d096144ce95d0be1b4428d126a39c6a91a1e24983849ca7a1ce568d5162598282be854aeab39555c426a5a8b131a34cd086c4b12ea35c2f99d2767dcb88891a6664c291d302354ae955126afb4a162bc88d96717d55cbc9533025d559))))))))))
(br 67
(k 7 46 0x32c4686994e214f49c534e66c57d810cb5c4ca8afb42276a987708e1acac86f09260c8b98915f3d466855cb327231c3e962224bc85bada1a22a44b8ce162328b6b0a19e36866aba2c68e87507e65c708d09aa39c31caf95a18e4985753d15231c5685311677cd19a134e67caca6a254354394cb2ac98937)
(br 84
(k 8 54 0x2e8b7336114c999942e604d68174788fa1942a9892d4698b91ae714b09851a29e99e4c46386d1c217c6685a916224598c295a11b1743c96104a32c9890a1a20daaba7210a3a85c92a1c2bf8c91ea12e2b5370ee11b15a0dccf0815dd5f0d71664980ba5b9ca5cc8b8d134e74cc887307f29c1759d36a7dc2dd950a62e6338afb36166169bb06b19422aae61c569611ae9e85391a0ba318c71ea4dc3a83d2ee54c9c86d0ee224bc9312fe22c70893244418648f14fc7380469e267aae3d4419313466153d4d43266053d262504c297513f22c4488526e5886793f26e4ec498f11ce57c589312ac57d83)
(br 152
(k 4 6 0x23629c851721928d99e5749a93f)
(br 101
(k 7 32 0xce95527e6046a8ab2e605aaea27aaa92eb382f4f4c99bd082326aa96514eab8770ea16a2ac3b9a727eb486ab3212ec286913d2ae569af18e3843c4cd1392241ca55ac227eb88a0aba324224574b39225885893f65c29c9f8c95fc584aaaee2cebc82d4aaa7a9a8278c734c34c4b)
(br 85
(k 6 33 0x19e9e98333e39c7a9530d563425c9b90226e4186aaea1944f4711395f44f5892da3243491d2d216a7884a9161e2bc84a8d61b42394116112a568e113b2b2324d317f19eaf8c1b9e1aa588cd)
(br 72
(k 8 53 0x354bb8d33364eccb8853165e4d38f11a212e7084286b1724746a99e1a2cc8e705ba7a5885048e962ae827e4a96a1aa2f9a732639ca08e22c2bd80c4e51ae3848e99726e39c32872972be87393f60c0fa588da19e1ca3f8ce0fedd85c93f5fc2d4699392ae35c1983d3320ba688650ee5e4369830d21d4cf97f31e5849b8e12a61848e89512e11c4987f2ba31ca70b12363444e47096a25cae96626e2d4890679e227a5b9a532a6644497f2f239caa8792bab685b93f2fe31c8d8469e2504beb3a1aa4583b0ae7a4339773be6ac1e9a52d20f2aa86f04a68cc395910a4fc5c99e14c3b8932a678cfb9a733a5843f99923a254cb8690c61c42295d1a217c9b86d1c211c3584f1ce22c6b95f112418ca91d17d16a728a09ea038afa728f21a64a9792a639c31d5d11624cad)
(k 9 54 0x157070a7a4e4a092e19e5993f0b99552825f4e19c52ea8db0e27e5c9811552ae3557713f65c5cdbb33e2364495326a20c9b8e703c42157538e1c41e5410461d53d26a67c9b9811ae12cb51725dca98892e2094348e71926746a96e19e24da71670b92dc9caf246c9710a4dcca9c32ca334ea99b3466ec8e82535661c2586f396694b1997332604b899d2f25dc2f86137a67ca98690824d4739916243544313d2c64fcaa88330e4e4951371dc1aa4b8c95845045655514159cb0ada0b525c16e4a82551b2d46a8931c23358f27e2b2c98772c2b482aab1a7a5d4d396712663cb08691aa5b58511b1e2394668930b725473af61e24e58304a97b27a5b8c9574354648cd11d2d4d30d52365d41e25b9671724fca093b2fa3453d1ae39c449792a611c9a8679925dc9b96223627ab093727e5055f05a8793d42dc952b26dcc09c333e34ccc9712f63443a88d926224788730ee39ca995d0d22c4af9772f24d4fb93732e6ecc18a719a6382353d01aaceae8b534e2ba598644cf55c4f49fb261ca448c8ae216abc8679ea2ae4e4b0ada2da19e64d8f66c4f44b8b30c66147391d30e5e4e597527264cbb95d5f411a67af61e2ce88b0cf2ce2ee8b89357c2ee698a713f2cc9515d16633c2daab9126384b93f60c4e5352b41925d51b11b192538e091b2eeab8e71c21626a8ad0b70d51ae648e75841aa1bd372ce6bcb0b061aa2aa5b8e527e5c8568d62c25a4144c711a384c086719a46c6b58b0d65c4bc9a56842dcb4afa15a3184fd1b1aa458324a71395556d0b509c2cdc70b52c261d9333657d7f)))))))))
(br 75
(br 78
(k 8 34 0xa950429ce11335549d98732e54c3b9350d5564418c52be1123ccb507f27cb689ca3e4dc3786d12625e4d48e95d1532662dca0ace3429e98e0b72ccb393d25e314950c760c1125a8f32bc06a5e9722343849a90216a5649d89f26a588e707993d41e474d09a334e4d4d2b0a31e54c8f11f64c0fe9bb3639c9996d13e1aac1849972272cc98715558c2d4c511a2045795f04f8feab9ae27658c9b8b39665dcb98671772bc5dd5f0b5166978af8875b424cb930c30c6592f1ce64931)
(br 86
(k 8 35 0x589a64dcae85f1e232c3a87d2c60fe648c791d31c5758d13727e4e472b0623a548b6b3a4c45843955d12630ac8a7a20c196728638f22c49796e1264dc3c4cb21c33cc28b118e5b4af8912ba6f458cf55f44dd790f523a62897a761e63c47285f10a1d47a93f13d2dc4f53111f2ac9791e1c226257c49a82324a996a25e1eac697516a5789e8f510e4bc9f2664d42442bcf30f531c951771bd31eb395d0b54eca98c71aa2145c85a9925e43544396e272b68b391e31e448470be1d4628773064cc7889326a4dc4f89555c574bb93b11e224428750c76c45a99126a27c4fd2f26626a4f4b3aae1aa4984fada4c4b313f2ae458e7)
(br 74
(k 8 30 0x1532ce2345895323d8f2363249c8e50be5dc628d29573543149e9521ae3548d847b0ad38c28d56a45dd352764fc354e716927a4ec47d9327e1e647d7713769c3cc9f9122ee47c7a93f1d4548728811aac481bcb138ac289fb062f45cd350e74cc31cc530e5988d8e71e623c5d8bd16a4d47a93d276559310b34bc4bc870a71693145993315f554548c90924ec9893530c4fc4d5372be2d47288e91e4bc9d95e0249e66b91f27c394b489e9ae27a599350e56143553f0e714c3cc9f0af22c988c325e314b90584baaae0ea479a6614d28af2aa5643c96330e2c45d89f2f21aa8e9531865749887d1e64cc9f8e716a314b7)
(br 71
(k 9 54 0x394678679ae12d630cf2624bd930810bad085118b6f4384891ef694384853222ce5b85ab2a71c1c985504bc9cf38a1c2ce8ab0b7067ace5a9691061a455aaa17a8e86ba7267c27e2e8bea5e1ca2786106e1cc459e32360e48e97957c13135cb514c2045852f1b42ce6b8de7ac58467931236698708b71e435c9c91a16a3b93b15e2be2dd370458bb2766f4d99022d46998625e6283953d31aae89ba3e1394f5590b6ab24bcd50728f2a989ea6a16e57c97b4e13950435cf311d574ac9c52a626e2d4d50f32ac20c7990a1e262d2f14145c9a8b72622bcb1015220a5e31e16ab49e21241c9710e6474709950be31c3d99622c3787530216a20c8d9ae34c32c790b577cb688babe27a9c9eb26a54c8f8afab21e22783c91a0d62d4de9532c231c69999072114f5b52354618c52ba2be3b8979625e49d93755c55c244ab8f21ea548b127e3cc98840a5e598cb8d716e674c48af2764d497a662b22c4e70b18d339400f2f435a7ab48cf27e3549a8b6a3e26e318d707226a5891d26630ca99310af39cb9)
(br 92
(k 8 25 0x17647c3265b9ca5dc2ec45a7e12f354354bd2343949fb2e1ca4f8488b12bc23e7a8cf31c354648f52d46a8f223e5893711a474638b50721b49797d13e3b9ca5c44589e88227e3586b95e2f43693711a4741c89f1ce328aaa6612632caa88716e17a698c72fa27c5888d8da1cac6b0a09f55cb197d11f2dc97b061ca629310cb2aa9a84fa7617a3cc73aa60d73943e93f18a30a57d2f11a39c799521922dcc30b38d72c25dcc28890c24ec578770722a4499830be2ecf323e4bca7)
(br 91
(k 8 65 0x58da1504aa85501627ac99ff06e5c48dace152b08598a66949c8418922aae68b38a22ece59a732a3549a8ab8f171c354aa8b35b44f5911610fc4bc5f0b32ac1745ea626049f8b0b862ae3a8aaaee2aabc9f723e474638d332c798c900baa083123e70c9a8fa69c438812ee324bc93f10a5b4cb1e44e463cdf97755cd293f23ecf847c4099eb485545d0f2c28354b5224c398311f1663cd590de4ec474c50f32342cc8f98618a578598d32c41e2438891a63cc9888d54c21c9e8b118aae89793e25e998e7)
(br 88
(k 7 34 0x31e9eaae574c19c52a63c45595926e214bc93b1523949c97718a4fc978ab8f518a62c4893b1525988d8c925e2a4830f52ce354978b32f4474504f325e3d58506999e35c8f8a92e2574388e523455c9b89c89335d5f13d0f53cc8fafa26e47c9f0c51ca6186b9372bc4dd3308527e58ca997639c98935)
(br 169
(k 5 14 0x2b2614b513732e5591f28226a5e98313727c9f8c915262c73931)
(br 84
(k 8 59 0xde9025041862ca7343d98f38a554cb4f4f09990ce6f48e9813c61357d2e25844f53908d9e72ae65b26614ce98b36a554fa87137a6b4b0a7a4742c91718e78cd79812e230c9c83d2cac686591d65435c1e25a8d732c5503e91b0d6282d08a72be0f46b9614f49104b1d4318891a61ae3786d0ee3cc7a89315625e598832f22c259d3f035cca91723a1bc268ab0f69eafa1d49f1920d32f5310e117a5789798527e12c789bd26234c4f83faae1bc498af0da6445f06b96a6348b1395dc4e4c518d27ac387993f60c33d3b0f32348f93510e4cc9b8e7)
(k 9 68 0xbd0ab19e6b8f109e19e5e9a33e21ace98a09b1346c59a92da2ea9c879956224cf96a1e6318b293527245c5137a644ca8709416244286b8de06646c5e9ca2ea55c610cf30c33c708821ae46861957156cc8988f32aa5b4bb38a10ace867b02282c2a7a5c4bb9331331a139a9eab22b2bc85593117c4d4559311a44bc671263544bc55985584354e712f2cc1572c69e8852b26f4bb98511267851176104348672c217c498e726646c830f225e6485b46b8850de2cc3a8c333a5845d91d0c2645730f217c349791924cc739bf3a64d48b0d499e35c5eb0e1aa3b8d3073ae65782d58b2aa5846a8c92e2214bc9331555dc2e2aab4627aab86d11a22c8d8e757c4bd8313d4dc564b093126e9f83122e96d2bea0aba17d554b692f16a4749b93131423a78a3e4ec14e1e279cf53561fc5999330e5a99f0d76342a8670ee644c097935220c3a8651261ec619e31766547086b4b2aea72872ae25dc2f9832364fc4fc5b53d35263caa9172ee214cf98157c4f4890f247c8e9592c2104ce9991a62be629332ba3542cc79a6e2369d83942be728ba4743a8c730e4c49f8931c246d3d6242b29e9412be6346257d1a6c28690764b532c29caf8912ca4bc9f91b11a60cc09610be9e8c930a1268e8358ce0f132d310815748f9871a64dc9d9770c92cc629331aa5eace0af99668d3d26e2629793e10a1750aeaf95515527e2e957302614bb8533225e4e68268bd35e194b89bd27e564c499130a224f133a16a4296d0913cc224490bd4c4204aaad26543085908231c3485f2ba4742ccaf156584708d332c2d4d50d5166998ac91a32e4fd3511f1bc4986aa6e1664f93b1ce1e487))))))))))
(br 174
(br 143
(k 5 20 0xb28b33063429c93727e6b4ba9632f62ec3f9e715e124bf89d10e32cc2893)
(br 78
(k 6 45 0x2e6564b338216c4187538a71c299d330268c4f8ad2827dc9f866b126fca985d33e194f296d1624745dc9f95715abf85b94e1e6c597d0b360c5e839d3723cb199b2be1ce6b89b90e5ac8d8cb0d52c264859866afab3931)
(br 79
(k 7 41 0x34267cb49a50921f43f9ab0f668c3b86b27e29c2729e91a5c4c098715e27ac6857a36262c297b18626e558728a226e5d89faf215639d7f0e731c8e8798cf262aa8b590e15a2357d08d1c433c912b21592ac6998a2623ccb596923a55c4596219a9d834cb360c46cc9)
(k 9 43 0x3cc55ce71922f40de4a9a60c92dcc50cd1b46783ccb326a3149d95613135c599861c21cc9cb522c660c35ccd69c2cc9f93b5945fdbd1375ec2dc6b8589aa474e997f0d630c6793167d572c65ec20895102674599e53025a4d195926e1cc9d8c30da5b43b98317a2245d93f0f35fc8e8e129c2b2728d332c2cc1a29bae629cb58cb21c1cabd87294e2443988927a5acc19170ca1b42dcd30c933c29d9f0a712a5e9d51e52c45056523a4c4cd8cb59c3065fce714e166559631861a6659652da5ad891732a633a5384f4e51e1234e6b1630c438589aa1b4629813124ec8e8bb93159c34dd52d6344334c90b31cec195a16734c594e50911924d45dcad2fe5985895660c988e7272564b4afa06b1312eeb792a1e634ca70ee2f6bf8cb09526239c3b8b313d674ab2b2ba8bd975276564394b12ce66cb699d2ca4c4c1af219e46cb38558cd1a6538699ae2ee4e58d13d19ab4856ad627e4a8699864c4bf98365c08935473877162624e39d527a3449889895a4a8d734e6f4c096d2ca5aca086b97a244658799a61a6b39630aa966d18a0b2e2a64d57933633c34ca7167474be98e16b27e59d8f24c4744a834d371a230c9c8f32cc9f96307392aa089fafe1551e57d0cf2b4b693113169c394b105e9a635cc709fa6e4386bad612227e559964789e89eaf654cc399b2fe634b09832c629c9d91d0f359c3555511d1a6394568aa9c2628b9ad613f2acac9961566186a9cd68460caa88eb4abc8b3afa5b498b0a0d55cc5697526232c8d8b101c97a3956b16b5ec628ac9922b2be97923a3165ac558c91e62455513f24c4fca713d4ecaf0aa9125a49f96b1925f48d93b2da60d5f))))
(br 78
(k 9 41 0xac89e9e21ce728b9abe19a9b8bd23e5f42cc729861ce4fcbbb160e50d52dcbb9e239c5fd370ba21ccd95f55c5042ccc32542dc2f4579e2b584bcc324c4fd530635ad37668c468910ba62cd29a90a66a84fce54f453a6a16e224ab96d0a73ccb98cb0b34d4a9857b3626a8b870afa1943349ab8a16c8e94110639c3cd3d0e70cb1fd890891ce3784746a84a8492dc739cd3162ecb78f52cd850f11676153311f24c614b38f319a7545495731a1fc499171765ad990cb174afaaa1ce5c84dc9c9864fc658bd2665b4b082a9ce2ec584ad0ba16c4399b12a282a995f33e4789b93d5ccb88795592242899d2ee5bc4dd6726a0f34dd8315a69c5b8f52cc548b916746c1bd6b0f50f429c5b0b732ccd873a822aa39c5d1572c45bd5333e21c6692f2be2f48f98e16632cc08aa8cb27e4dc3d98323e20ce511d54ccd8c70ca21caf85d25e5b47a8b913767c7393e26e4e4d78d12ae1fcd088123e5f44f98933a07f2d53d1393941e4b70d546cc08b90e73429a8a911b2f42f4cb126334588f535c4fc618852f661cb088f2825b45c93b1ceb183cd372da4cc5a83ca722b4c098333e6841c57d0b68f29a82d53731c4589c85326a4a8564c19ca4f85b08d20c2d51d0ba194b18d71722a45e92f2a657cc51894c44c4c9)
(br 79
(br 67
(k 6 23 0x27a47c47d3713f29c4dd9f0f32542186b16d46c2ccab0cb31c54cad08d9a6b0878ccf57c4f48d0e51a6c189e9372624ccb08711ca5548d87724433ca909fa6e5d8b093761c5553b1721a67392f)
(k 9 56 0x34c5895f1ae1dcc69a315e2be358590da1cc468a725e624d69810de60c3f88b37a6543887b2fe2fe57cb54f433cad19f0f363cb72de39c9f86991f19665cb589132a29c35ac223eb88698b50da234dd91f1ea1c47987725e20cb797116e2c43d97f32a1bcc18e72a4bc8afb0e0e123eaf96909e2d4dd8a72f2704588bd32e55859976282585530d71ce4993b2663142c45a84796624cc58f10f53162cd752f266c4196f35a4cca995f15a39c548af1565ed37097a7a594bf865a3e585850caa7a1ae4dcb513d2c44ddc11372ecbd9532ea5e48fab223623ab086ba6e4bc709920b74dc2f4891572b4af8a9196324c30b79ae32c568a914e1bcc18c52f20bd34c892c219e5593919224c978b726639cc70f30e50b52f47a8c74f53526235a754bd8619ca2eceb9410ba33c8f9332e21e6cb89c90618a9a86b91b2bc1ca7a96e0cf4f49892219a5486b4cf66c34cbd93330e5ac35ac219a564cb1561712d233c8d86b33433cf52622a56f17b39c4d42353154c4dc3955328216c548548ea1945ed9b0a924c4597132e1b45acaf0cd30c99846ab215e9d86b0f31e2bf87088a244478711564d49c8e718e474890b51661b48eb0a2824c56d0852b26486593957d5516916a4c48e93d09f97a738ab962192af93b30a2ec538c323e3d4979722ae3cc47c851ea01a34d612f22de35c8fb122c2cf86bb2e4ec3c57f1ce244478710d32c43c45d0b096e729851760d346c7397a1a64dd392f64fc1c2b298a1ae31535079912cd87397226e35c739313243cc738892664e4ab2be16655c8f95a0af16a5644491d0d673cc29662b4989860ba29c5e9650962ec499353a66a4cb86b91268cd29611564e4628c93365ec334e12b2474af98e4bc95))
(br 72
(br 83
(k 8 52 0x3444282d34665c3cd8f0e16445cc8b0b95f4318671392a45b5991ae6788f13d5a41a25b8e21ca3097923e0fa395590ab1d44bc5302d31c18e678da0d11ea9e9591521e8b48fe3aa988bb1863144c5332ee2bc0da9ea6e27a395350b50e52147a9620ab1b43d4b52624bc78b1226e4e4ab9611dc085204b28b92f25542f88b2ee47ccf11a4e4249372662bc558cb1c2344b08ca0fa4c4950e531655d8302dcd333c978af4ec19e6896518a348ac8e516261c709a52764bd7f1692da664c89950c22ecd08692626746182d2c2448a096d3624e470aa6166314708650852044a8894741ae1aeb18c9ace5a49d99f11211c309a13d254cbb9c52f268ccc9352b2344328671962c47999e47c9b9832fe1fc998752824bc8e8950b14c45d17d1c227a64cfc9f739a04c638c30d2654548f32f218cc799d3d20f44287317250423ce134ca99351765dc5789a98a4dc9c91d1e2224ad11d15e498b388e95932d3f)
(k 9 52 0xbd1ea3544f58932e3449998b186234ca8e72f22aa3c53111f5dc4d49e99e2fa2c55f07096a38873ac20874f4988b12bc3cc588da16935d591593141e2254af0895647096711ace80f65b8e75a462a7627a9f85a91f15939c504f15b41a69e8b12148e87886b9893a60c409f9026796a1eab59952c457dc510e9e8b917631c6986bb42164b7979266314bb87926a4c4a98d52b247c7286a8e2262b2869b3a13132e504f11a63545caaa0e54f45f2c2384cb0af878b424e4e19892760b41e8e11a61ecca99727e61ca08c34f4298771764743a97f1723d43696f2a63cc8f98318e5dcbc96111a27e33c4790e1729886588f4d4254af11d24c4f4831ce27a50473962314a913d13d1675f4c69e25a4bc9314bc5ac870f2ab9a716d684e38a09e66a432a9eb2e2aae791f3d2694279c539a47411e9cab225471d7f2fa6443c4c30d372c21caf13d664348c52f25bc5fdad1394cc2d4890d318f4f4bf8af2a419e9e8af0a231c3c8cb2fa734629a52da72c8b8892b2b084a8ea16a16a2dc9c8f34f5890e51b434cbf85a96133d3b1262c24f479a6e2b2bb8548c54d41b420c73d732de1d4709c70daab9cb0cf4ecd19791865fc9b88d85216e4488db0e2828f8932ee314d293315e2ecbd0b539c4e4ac89cb121b4498e10f239c8e96216e39a8fb062c24f49b9354fc3952f13d4c4b30ecace3547093b2c24dc19e3957d1e20a4b6a7a04d394790bea7a1e89f8699ea368930b716a2f48916d1963289795e39c3c4952622a69a95a34227e19ed09690d26645696d3b21c4cb8751121e4d78570ca1445a5550b222cc388722e9e8bb1aa5e4b79b3266474619352ee34c8d89b8890ca45c428c319e5ec3c9652c62aa9a88b25e144beab22344f49527639c368bbb0622e32cb992f2da4cc7382fb0627e569662d24fc6f0cb2c4196aaaa6282474aaa3e25e9888e93d24cab))
(br 71
(br 86
(k 6 44 0x17d3d48f95335e6993f13d26e58d812de69cb8867b221143b8588c61d44fc892f222c3f88f98612c4f4c7126664e68952da3544dc871a23c4b592f2f60d311d64d572cc559332621e28b9352fe39c5795f)
(br 85
(k 7 29 0x1662344a8d31261bc2e91f22e23eb189790e1aa1e88b8ce67c2bcbd07b2ec47d9b27239447d3f08bad224cd59c70ce6a49788b1764ed5f13d166548659061a22cc359ce06647cb799e0cf555350ff8cba825d4eb88babe9e93515f4dc4ab1623e4dc5eaa60aca7a658f326e2cc999622aa54d31)
(br 87
(k 6 28 0x8f8f51aa27aac869082194258af97a66cd48bb11a0fc8b88b15f0f66b8c513d11d564b10f52a43d49527239432d3f1374ec2ccc326a266988a7)
(br 175
(k 6 32 0xb39ae5a46a847cc599e788430da2e47088f91a594354d316733e55ce58d54bcce95516a2e4699553a658cbaa7a3d43b9531a22c42988b11a4744989506e1b4378872ae47c418b39ae548628d327e2f8baa6639cb093b)
(br 115
(k 5 16 0x2cd7f2543cc932724cc148499ae1125885899e66ca988310e5b432931)
(br 84
(k 7 43 0x6b4aa9af59cf132274ccaa7a4d4504d71766eca98c71c234ccf0cb2623180fa1a43799f3029e9350c61ac2693133ca988932a2b832cf13444c48d1554e44d5791261ec8f85e8b72821c4b79791a68e86d1e63d4418a9a7e23e3cc8713f1dc5c93b26e5844a97f0b510e3d47991d06f25433c670ee23a3088db0a1fc3885bad620c9a91713d32cbf8931a24fc988b125e59834caaafa62933)
(k 9 50 0x14e1664a88d88d8b31ea4744688727220cbd8bcb3e6a4a98f63447289e8baace6785b8ee354b50c53aeb5859ade19e9f85a45984990e4ec9b8cb9ae54c345790935c4b584b0f10d32cc952de1dc2793f2d427e4a8b6584ce8690be134810b89e624c8e8610d2344bc93b26e5bcc09c11aa17cb587f34e664c297b09e2549c8ca03f87323a5396a4489e87b0b6164a084f0b324cd59790860943d44d0ee69ce299d19d2243996f0fe1148f97b1aa5acc09570fa1844582e92a3949f972166998bd89327e9a82ccd319e22cd58728c269cb796b2f24d4998d50d32548511f13d2cc5b8b38be634685710f32e445dab2d620c1e89b9ae16ed398111762c47dcf2723949a83f2a619431d6f27e33cbb0a088729c176698d70ca0f4a992a4fcbd32655cb19d7392734b28bb63c8f87990e31c4e5d116372c35ce513d71c46dbd34a60447d71157166d488b965176dd8b18de654ce9ab0f35ec4e59f0cf5ac555791aa4cc345910ee5843086a89b8b53227a91f1ca5c8498951ae3558b2a65bc9a93f6241e21e254cd329c8f95926a5ec6aada236988cf96f19e6185982dce993f20cf14bc1a63949f93316ccb06791b10e5a84aa5e1a6658c313d67cca9c50cf4ec0d135d1b2e273c978f118672c729812342185c8be2363c59d2f22368f89dab23142e53904e12cb79352664dc32caca7e354b5b360e527a624b587f33cc691d32222c1ea19678a825b48f9c91164e55727e71447d590564cf3c5850788e530a5aade1ca3889faf210c624b31393845c9331761dc6295313f3544f46aa6e26e9a93b0b334458d312c42eac78892ca55c4dcb32e22f4b79631aa1e25899f2b212a9a96108b39430d391555b45648527e2aa6591f15566cb59a725e4c57f)))))))
(br 86
(k 7 26 0x17d33d1d2ea4bc2295f18e2a5412722fa7280e11e6698cb29ccf4f42ce729860c928246b1a1614f434d7d4ec999371375e44fc9312a22c34d311ce0955048e93f1614f4b689f956344234e111d5e43848717a12a588728d533a62899b0e1a64598509e99e7393117624c4fd372cc4fc9793330631c31d5f2765dcaf09baae5dc9fafe17755d35)
(br 83
(br 159
(k 4 7 0x1568f9965fcb693523a4c42ad87)
(br 101
(k 7 57 0x1af1e640bce7243d9b327245ce59990b201c319cd4065b57333a1ca599c70c21043385f2e225e558a9302644bc9853161e4ca98f0f3174cf0d23343b93307e1ca3f84393954c3a8aa8cd23a164b89af2a6654be9415a4555771752824e43e97d2c42aa78a6a2664d4c51534c4504bb0b131c16cd71c21ca698698c55842b2789862c2578c9)
(br 99
(k 6 28 0x589c74f4499412f21a45c91b11d3c42d8c533634c9c9770935b44f5590934cc46d9326a54c3d4cf15347c618cd17a2665797d)
(br 87
(k 3 2 0x2664dc3953b)
(br 94
(k 7 43 0x33d573127c4de9312a611a4397b2dc2386b172344c582829e9e2428428d21d455d7905aa7a344d1ad22c6c29a508361c628429622eccb97f0fe2824a9611122d24f53711b4742258308318cbb8aba6a2accd9331263849d8c3)
(br 182
(k 7 28 0x54c47cc698958cb526a5544f55913d1a2f28448fa2ce2f8692621e266868885172474c50f332435c8d1552dcf52e2614a98c5266194c897d2fe4c4bd8c913d3cc468ab26a565931416742aab991f1734f48e90e10210e2d4f5192cb87a8cd5843ccbb05924c6192f)
(br 154
(k 5 22 0x2d4f13cc62872afe4c47a83f9722a668c7290e24c6186916266c3b98530e5e4558bb3064ccbb939)
(br 93
(k 4 10 0xb334c988d71864747085b90e20c2d92f)
(br 199
(k 7 34 0x2723c4ab95923a184348c92e25045e4cd1375843ccb90691949d8459a13943c47990a0de1913cda12a43cc750f360c5cc3d4f364c116678c623abb84f4cf66c07aace9e9e615c5584707e6f4359772f24749c9a611d3cc7ab0a1e62245588561c3cc1fccd54c71c8e9c21612ae7285d0a64ec3e8b62824e51f26224c9992f)
(br 169
(k 5 13 0x2ce64aaa2c67a9a92765949b87aa6223a7993332e4e470985)
(k 9 55 0x1ae5b9810e25c4589416b48d8d723e7143c93922e04c3787b1a23ce8e8c68389395f45c91a11ac88670d306d11ad79521673262ce34d5733a714339c325e474e39bd4f45d1410b3957504c9afa5887284e5732359512f0baac6d79a137a62cceb4607b59d9f1ad139554df91f2ae1b82353923670cf19bf1e667cde8b2b1611c97997346694cd8d11ae4743cd910e6cc80712d4f55f57119519d234c90a9272308714b50b519a8d85d0b6328b293908d2721cc5aaae67cb890a2721cab3b0216e2e48b9812725c4e19a519219279ac21391cb505632ac2a4691c26789e8ea24c19e312b3b5e7f4e18653c65f4d29db0592366b85f38a6f45958b0d219e504b11552ac3b99f2c22aac88aab461d449866a3a47cc09951926644748fae2b488d8f32726ecce8c9126714cd9c333e684558b11c21e697b0e1cabc82d4c4a7a384b494161417cce9c51554e46b9611925e4d091d0825d44e47123eac847c7996a0f34f48523a0f6db8b1b0e0decd98111d5644758911d7143484294133447d711391a2398a08ca1591cd970e51eac289eb3e0cd235610ee18c584978d619c3c4c92ea5e43a8935ec4bc19cd360c4bc7aaee2b24bcc50d79a60d34f4f30c94bc62897b3a6143485f07a9a662ccf9813365c86892f3467ec3e83b3024380fcf364433d870cf1ac3cd1d06e18c499772369d8bda6e4cc46c378f35fc2e411c45cf319a2e47092f2cc7f0b71e66184285d062d6933d3d27225ec18668d219ecb9770669a69d85aafe126cd878b0216c505a11ca23a589a50d35d4335870612ac4bc7f0ce9e69b8698cf2eecf89c8ca25e655591c21a63a9331552b23958511f16218cb49971553447085b2b267c5c4ac99a1fd7b0b7584334c32243949c92f1924ec999371621f446cd70649ea1ae68afe0b734c688d726e1123955564c3cd7b0e5174628c99c21a64288eb0a4a846ca0ac64bd31)))))))))))
(br 179
(k 9 43 0x11d0d726eaa8bc9ea4a8a0af62825a9dd0f51265d98136ab486508e92ac288fb7a07f3d4b90aa9a64289bb9e5c4c196b0f52a4b19311ca46c31c8da7a4ec2cc6145e96e394cf0b91661413cccf1a21a65bd3b1aa605650cf079a622de3cccf23a5b854b3260c3a85ab0a3c43844991b31c4dd7b0922c4b4afa13754d770b31261cab78b51625ec3b91f5645052f020d3d262788d323e6589b9690e51555a51f1a21e65488e9265ac989772361ae9e9592664bcc588f996c98b78b71693cc7891711d33c4f52f17732c588b917a6189e9310cb33c97b361ca11d254c719e6285a42c2aa8e54dcd697d2e21248b9653b62c4d59932cc5d9a30a9236c288faee26e23854b0616aac86505b1e22a4c58652f435d9b0ce4c4b18cb10a5ac97afe2a619e4dca088d96a4ec5daaa74cee9f1346214ce99b2d6564709631ca1555a57f34219e9e867b262dec28bf96219eed8bfaf660c4dcbd3aa67c8e92f23ec38658cf4fc4748f8cb23619667abe18e35d6d)
(br 209
(k 7 42 0x6bb162a45056b37e69c418f52ccea9a90b61eacf8b9a36604de97d16258c5c8931ca47c554d68d10ea5e4de98134e9c88fb3623e3288532611b555310b4a6e738709632f4394c51614bc0cccb30e34c334b199d23a4f46992f23e6795f06399a474728f52c657c65997162664978c3262bb89e8cb4fc20c21cb34ec27a24d594d439c2155f60c47d6d)
(br 74
(k 9 44 0x47c2c47a85db4a3cc54d571aa4cd730fa18c1e66690666c358730da57c1d99318e6b91b2d674c4389316526e8f88d9e25e43d53b5a4548e51863849c84756127a5fc32a47cdf9695bce88ca8de0f14cc7f55431cc31a11aa7293909b9553ccb515713d1162f5932d25c88f9a11ea548c98c1a6655873a761ca5d83355527ac3815d375dc47c930d313735c738b797a6d4db8933762ace393323a4187a846a3e4387a83fa7ac28ba9620cd276aa9331eabc9661a647c5e8699ce57c851372723d439cb313b354618bd2be578554c19669a85fc64d372ca4f4428732f647c9c8b126a18e46ce29932d4b304f45f1735a4b31ca5ecba9a126a47d95057aaa46dc7135266bc835d3d614328770ba67cafab207aa6e22cb597f2c659435d3d2b25b8bb16230c548ab0af34a5e85ea726885b8b30412bcc50e74fc654ab8d52c25dc5043c53d1aa4e4d089e9526b4bd8bb2761895553716a276e3871155614c98579264d4b31370fc1665cd551063249a9172ca684c18bd07e5583f838a6e6882d5555e464d9f0b73142e95327e26e5885b8d747c35d632bec584dc798ab22e4ccb316a2d28d8cea721e61ae59a7a15edf88daf223ac289b9ca2369d8a909993b2cd770f33444dc5648d31447cc913d1744d4bd16258ca999f27ecb88d8d70fe5e45997f1ce9892f)
(br 70
(k 8 49 0x15e6b866a6e4f42364fc9e9332ee474af2b239d7f05991b584a091f3525b4b29631e26849c96f5f427a2ccab60c4dc6891d07e4286b8aa2662ad732be27e33c6b85b8854f43f8e706a58c2a91f2725c860c6f2764cccb9170961fc2f90e27a1ae5a8ba23a2d59f06799aa986b8728f31e25a4af186b58aa93d13b3cc9b95330616cb19396644dc334d719447c6b8a619e47c668f528224c6b0729aeab9664f4368af09a66c3183f0ce1ccbd86b1721dcd69833423d49d97f12620c3a89baee4fc19e599562ec684c313765ca99631651ea8f99930239c788b5266194af873a72214a90af1ae13f2bc4996e394bb95f1aa5e8ac8c917a9a89f89c8af2d49e9711e63887991b27e58caf8d533e35c2e8b51376c49a8bd0e2324299572726281ae9e9265b4394af2e265c559352c43c44dcf31669892f)
(k 9 46 0x5548e912344cd11221c5dd99336684cb8669022aa8b8599ea27a429ad30a1745588faa619abd89b95e58c9893507099e65859a5e196328bba764fca908f870966ba8cd25e32cbb0b327a5058302cd75066aea44867a7a5484f2762664592f1534fc9896b2e44bc549930be3845793b0af0ba66b161314f44f5572721569a8511531b454c4730a4ec578b92c41564ecb306999abb8a9b021a65d89ea7e2e6979a52d662cbd87130e614998e75844dc34d6125e704bc85dc8955c239a53365f4739332624d49db3e1664c49f8651ce33cbd0a925e2c4c91552664bcab86d31434c448f323e1a66589ea6e1ce1f89eb1a0426486d18a1c4639ae1964f4599372de166668449911eab08c52fa4bc9dad20cf68446d6b38a12cc498d3025c4bc9652fa14cab9a90ea1dc5d5691163246293327639c9f93757c3c41d4a0956196989771a62e46855f0cd5a42784708b35c6489798a2f4c30b312f26a449aa0af4dc2c51f26239c32866955354278c30f32d447d9723615e4388f8b12ac2bcc511f2145a55f2761e69f92f24c4dc9f8e70891265988f8932c447c49b2e192ce95711f35cb593b25e23a6587399eac839c558c93121c48b91f2662ecb484f2cc4f53f15532c55cc716267cbb92f0bb912af8afad611d2244f46b564224d50d74c42dcc55fc0de5595313f47c58849a7a69cdd92f0d358447c49b125f44f4b1a824c4262474cb2ee6796b1ce0b362cd711f55d6d)))))))))))))))))))))))
(vacT 133))
(up (k 0 0 0x0)))))
(pb 2
(pb 3
(pb 4
(up (k 0 0 0x0))
(pb 5
(up (br 118
(k 7 28 0xbfa9a51cf53bc9d1961f4c69911626acc196b186314ab8a95d4408b738a085535710ab2725c450b0e2ea4e455d4716e2944697f3ba5ec308d12e65acd99771022a58f09c9470f2ba91231669da118b2f409f62dc16b41965e8b11c26fcc08a12f6614c797f35663470d47342ca8a994d5b464967)
(br 160
(k 8 58 0x713d4c4969159704468cb17e5ccf99bf3326e4268a70722d4708c7b3a27c7999b1667142f5a118f64c62cab16f69c5843d46cade5b857d6969458de516f21cd98b196f15a274c496917e664b99a15fc9b84e8b53425cc269b50f5365913060d96b4569992ea585870b196f0921a4c49e90ca6ccbf9e5332264558392a621c5c9ea704315591c26fcc98ba95a27c539c5322cb87095939c2d2af8d90d95bc5f9766bc2f456af22c2564b48c533a7645d9913665e42f4d926e578274d315b2f45ab0a0d32be4e8aa2b25e535079ab2408b19620f3564a11632a42a45e8a12b24d858cf536a5cc548b53da1ccd399138a61c2ab3e15f3127a8c50aa1bc6594a35a3c86d0a32de6e4db9c96347793b)
(br 157
(k 5 14 0x15d39c5e8a516128cc68931f22dc2e9ab2fe19a2745c99b1696345e9862ba799a7)
(br 142
(k 0 0 0x0)
(br 176
(k 7 33 0x9e9c231c578d913a2dc5d8c515f3cc5657526e69cc38d6aee204368ab1362f4574799ad2ea6683cd7d38a21ccd8b33421fc6386b156334970f960c5656f15967cad8334e134262c5997d1e6bc8ac8489c2574d2b322c6334b10b186906a668c52b25286c97312a724559992f62bcb795d2fa294c7b1a3bc9a969)
(br 175
(k 9 48 0x2c6594d31695bcbc97f3065cc5bc7918920ce487b0be30e538872f64dcee862afa204798853421fc4595916339a1fcbc9734225647082a42eaaebe89914e704b90b50b930ca10f91b2564bf0d30b530c754b918e24c5fcae9426086c95911a2d453996097316a9870afa684d29c51f2285ad0b2862ab23855727c4f4ad19d56c7387c8a91e656c5c8b1b2e60c22dab17a61cd397b1cecf85a8ac93a304da8ab92627c798f91722f49b9361a615b3d4a998e645750f513a5fc4d8bf2ea6b4658b515a284564c72f24dc628e72fa69cbb19d07a17e32cd934a61c738871c2362d68d095a154384b2a7a1ea3e4659833561559f15917a4d9370e15f458ca16542fc2a4d30f52f4d699f30621c738cb36a29c509ab34e2b2be8ad604163564d799517a62cc88552ae54c548619c26c8ac8a62b2458acb2e1e4468b50e11b23cd8f10e2b4538c13343b231d592a663c5388f19e2a6ba87b0da2fc4f88b1e630cc193715a2d44997910e5f45e9812cc1bf2759d1c26b45e94a2fa58c5f87f19a2c6c095b2c40f962d5718b5bc6c89d39211c2689f2f6174f287f38e624738cb16638a9e8714d95745f8ab976284574708f91b42547a95a302be8adb3e31458983116294bab1a2b256cd68b32a675c2758b26e5ec5f8bd18239cc19ab1f2bb8ef)
(br 173
(k 7 29 0x334c32a6b79932c62c4548ad16325c5bda71632a61b47316324c69c790669867945094a2a65a9990bf17714aa9b0e27c384c08a30c534cb493d5fc594c08bf98f2a66c96f5e41f2b7b3e2b258c9b165366558b78cb11e438659ce26eab8bdb4a1ea9a983)
(br 109
(k 7 37 0x17e172678d918a39c6048734a6449e8891821c27c8b72fa07c8cf34c5eaa6314609522c661c5eaee1764086c99a1b2334acaea5fcc99c12ba14c4186b14e2a45697519a264e29893422dcd38bf34cc68c72741bc4f58b1cc65869ccd13a5086086f26c182274269af3de2f45487734c1fc8766c54c7093e1762fc6189d17a368698e725c6d4b1b3e0e65984e8a909761d371593424dcc38c11722ccbc8bd2943d5350b92a6c18ef)
(br 178
(k 8 44 0xc796a74cd88af17231c8b85a8cd364658ae9422ba4089ebca1e6628b7af618a268cdb1219a368f90c291e568c794e6b454cb31531b362c56aea36668579058cee8b3174f52f42b49e8bd19a608dcb062a665cb9869b3a6b57f1361572f67a8e14dc3049e823d5d3645a8bd2dc55c1bdb316e366ec98f61c55c0c666ab24f87c85e56334cbf0b51e6134568b316ebe8ae8f92e611e699761b2738c58739796147c87d0e22645e8a10cd1b4d48b317e1a6799833565d4d6b02066b163143fade45c7397b3022dc5d8932ac62c6c8e72e6d38ef8da9855a4bf97917639cc09992e615ed9866b722d2538bf96f2ccc18abbae27c764ab0f9aa6c389b066adecd85eaf626425dad34e31c564a10f34f41e66996e4dd950c5aae1829baee0cd54c62cad166874f488711630ccd89717e3ccc495d1562dc7c97d302c68ef)
(br 151
(k 0 0 0x0)
(br 103
(k 8 43 0x6c9ea26cc998910e6945a96331616c5f8c791e19a5c8699631861a4d589b2fe1b46f18217e675b50c727c3cca934e152cc9ad1f21e69e8b1afa31615923d5729c574bb97d5e41c35bd5960c31cab8d32ec58c2455923430c4191767c33458cbd0e15f4235991364dcc199f2ee4f4d6989654364ac999604322d98851ce558cb17d095564ad1622a6564cb8a916a6cc2bd8b17366c5c88f1763e43a8c11ce6e4ca98134e5085e4a12944f434d5363423c2e56f2fa2b426c609b25b8ab9594d4778c5)
(br 79
(k 8 44 0x31c79ab224c5c85298618c5d8638b22a4d68b3306604e699b1822d44198f16e69c5e8bf2f614d2aed797f31ca98cb31e1745285b3647989baf61e63f8b6b2a26ecc88d15a29c548bf16a2f4b8947032ae61ccc58c33ca3cc51ca993614cd097b306694b89cf2d25b43197f14e2fcef0830b232c798778c71723cca987f1967a93a14d5a42d9cd35a5eccf9a52da4e58709b9532e6bf8c397e67cda84927222c4e8c117b63c3b99516a51c5e8ce2f6192b99a12ea51cab0de95710a5c45f8c739e2e5592da5d84dcef2a621c55cc315331c970bb0e1365a709b9b25983144b9de5b4b74cc55c31c618951769991e04d30c565373e42e4708f08e1534d687712e5b4b48b70b261cd38850fe304bf9ce31e4ccb6b1a19a1b2a9ace1cf37aab8cbaa6304738b330663c7c8b735a69c5db8e4d49e97d)
(br 77
(k 8 51 0x79ab22bc27477922274798d62244e4a6857ab25c4a1063a6e3986388b19c4e4ac8fe1421fc790a61743bc5918729c3cc7785b62c14d89070aba5a49c8632a42bcad08d6344dcb10bf66c2fc8702595e3d4b31710ef5a45996a13a5646cb021023cd990bf264356b889b8fe58cc396932415e63809cbf364c505799a28e6a98b1666b58f05399a274b90639ded38de8830cd2fcc307796b17e5b4bf98310e5c4cd0ef51cac8ad1862e57506397e498274ac9de2fca50bf1a45644e4bf2a620c9507f16221c4686a97e2a45689930437e7783f34e2fcbb06c8733ae5dce18c537e215591862544584734e5a46098d30e2ec9c96318e2d45e96e998bf8cb2722fc6f0778bf2e2304639a71621fc5b8bb4cc8b8c51861a44a8b310e73c3792e18e1e62ba618bb3029c8af2d6152a394d23c30c479790ca6b45f99b10a664c68c919629a6a8bd3e4384ab26a5f49e8e7)
(br 154
(k 6 36 0xe73022a4559b118a224d59ad2a62f4be9892fe1f4eb85716e6947c97b15e17f2ba7aa721964e5791ab1cf575470c111a51cd1147302694e188d69cca89caea3a65e4731592fc5884e9473244e587189534b88b5)
(br 198
(k 7 34 0x7a952334a98b311e5b4bb8b69de1a6b785fb1e1a6608c7b3271c58c950a919a32cc316f1cc1e669b3e1ea4885ad7f2f269ce18b335a3e4568bf604334bb14d26434d950cd68434d750beb2a9ca660cb3bcb718f2fa67ca997129a2accaa7a2ba4e4a6b121c22a63856b31671c6549539c55cb78cd2bab383bdb915e5086597727258ca50f54dc54c499c334e6b4c48a11f23045f8e730622cd9)
(br 190
(k 7 22 0x2a64e44e56f3844396958c39cc511761cb39a70f52b262d7f0f52ec1c2ae93d354574d109cab255cb39875d42babf9592de61cca8ad13a6acc91622a6b5832d392fc54c6d1572feb88ac8b551c346a395d1aacf8ae8a39c2a696d)
(br 158
(k 7 39 0xd61fcc28af1aa25c8f2c65fc338c0ad63858f181624574f30b72cc6586d09a59c3059f1392fce88d1ada77cdc8da96a6b45e9172a627254c6056b6443162bd571cc568b11b938e54cc9356302c397118b2a65c4a918f15954d9304291e3e4d19392ec565951561e6a6947)
(br 82
(k 7 45 0x4cd5929a2dc618f50fa60c629a72a65d4c79990b21bc17c4188b10a724cc9531521fc9d28e0fe348ac9de1993345d4ef58c0c71e64cccd4e59507999a4b8d69321867c8a690e0625345653923c3349c91230a534659952de1fd890ef3043bcb114e1c25f8798d91c22a4d10b7aa62e6a6ada1124e4ad0cd29a5d8c08d12ac54d6713939c384b683ea8e5c8b511a254648bd)
(br 192
(k 9 43 0x1bf5644b97b1bcb78e598522e9c8a690a1a6368d10a951c3f8e717a2725644baf20cd2bca71bd29a334a114d6ac5a8df87aafeae855c60ab2778a69772c433467502a725f89b8739b234c5c8268cd18a22c4b8754121f4d9a722d4549913562c4caaea07caae74cd28ef33e5ed5973c5a49cb263165bd6315918e0ef5653717e272da9ab2c616ab58830b11d44dc6c94226e37b7226e34c9c8b7169272b78bd1526ace786f2c645c564bf1de1ec5899323c1eaae87ca6e6ac3654d18a2e4ca93227231cab8ae97f1462e45e88b1522dc509ab0ee5a44b9b50e09f2ab87cac61fcd915774c3e51717e26eca8638622c45a8c5b363bc659260cd534689910ca133335373562725a8a3ba22bad09cf2c63e4dc995172614e10a68cd1de1bc73ab21c132a5ccb49933653960c2e6a68b7a724dcc18e717a2d4ab16f2ae58cc59c91a251cb59c53562d4c196963c5fc2bd3718a22c658bf22e73c5c9a51de25c5d8f930628e519d11826545898f17a2d4ba9b93266d4b79636b4137156ac8b71c25fc5c87d1521c29c8f913224c738b517a5dcc18b33569995a1ce142134b987cb062b4baa6658c45d8f137264675471335ec689791526b4778b517f1ad51d5d6641f2574a6ab22c634c34c348ef0625a5bd4e5890a69a62ea9bae20ef5fc1a6ae8ab51cb798f32a5dda7055a9a2ae334c7332b68aeace2d6384d68779423aae688b34615ce58ad2e25e44b8b196e66c7acb30e15b4609ab3822d45e99519663cb797522e39ccc95d2ce60c5f98915669d87)
(br 179
(k 6 27 0x54c4e8b932a2447c8b7ad22d4ab9891822d2c78d295362c54ca11622de639831695c4618bb2fe58c569ad34e5ccc38b7)
(br 80
(k 9 55 0x3424096b35620cbd9830ca18c6a86111229cd89b33721dc6089bb2e54c25aba16c5a8793ae334308cc8532643d89336618622d9f0c33e4f09631967346097b2e65fc1e64e8519f260c3e84d3ba22ca9879b262d5028bf3b234ab19b30c25fc498b30f632cf0a7219a24cccb5e15edc8e2b5a6acd89a7051ab21dcbfa9a19a5c82cd591fc534a91b31636749c8a93062d4d38f93725accd999182bc9b21961e66689551c3848707f1824e4d59cf18e182355851027782982de478bf32616cf29471964e8533326c89363c2de4dcc329a2fc498cb0f61fc24dc510e2a42c8c51de45c5a9471324b89c96b1162245c8a712e3d43f8aca9a2cc3b9471a45ac18d392340fe2e4d915229c3ccaf16a1d43c89511e1ea4c90a35a21c65c668d51264e88d65458815e4e8f94e45c8aca9a2cc5f8850fe354b713735a7e4548b1982b88785592723d4ab18f1b2575870cd05d116664d9a662fe4e98717e2a4e889332a10c558b10d22345c9b122e5c4d58b535a69cbb07999a5cc539a517660c618c734e54ccc8c50ba2544798935e6ccca9b931e61c558b91f22a4575633245341f48b0af1724a9b32fe2ec5b89730e2d4c79950b7304e715d2f454cad)
(br 204
(k 8 43 0x3125d55d1636cc709d72e61863cd9b0e72e62dce18bf1e6d09ab11a6b4548b53be18e2b2b7a720c54e4ab34e19f5d42353963cdc8b91531533656d16eac8950da684d68832ae5d4659a715230cc78853aa67cb99ab322324608f936658cdc99b172bb8ba95a185564cd073ab22b4558cd5fc2ae54cb1aba63d791a109d2ba54cd935419a39d392ec54c73a2e2a61dcba8f52ae1b25b58f10a1fcd68b514e2a4d39732fe2e4d999f17658cdc9af11a2b4bcad61594e57b15937a2545496d2f2ca8738469726bd690ae8cd3262acca8b915a354bf9d32f6734b58f92d2acb061792ee9cb0e28eb88ef)
(br 93
(k 7 27 0xbf96e619392bc3f86993a28c4dd9513764c4087a99631c1a6334638ad34a5acbd88b5656f0c717f2dcef09b8cd5649c8ef60c3d4bcb5a1aab68698861a6589170cb2725989c8d526e624d68ab16660c77b0e2f439d710a93244dca697e1b2d39ab)
(br 196
(k 8 53 0x5fd3316b62c4dcf55743b93a6bd773ae8142a8bf1c234cb985fa9a74cd99a30fe2fe5bd633c2342d58aea2e1644dd5316322c4dd6b3b2342d68ae9a26c42c69992615e4dce71ad266c989c97215d4dc973642e49caf269c535870b7939704eb8b1b06764658b7b8629cbc88b36621cbf9171726b4d89ab33661cc99691ce69cb5b3e153275750c52a654867d3965467d108c51c24dcc39ab1965e4ee9ad0fe21cd39953666d4cd9af34a6fcc98e777c2de54c9b99f3658f0c7ab25bd7b14d2725585acb4aba5a85797f3623441f8ab3667c45b98f2e65a4619dd33e6fcd29922c43d5b90f50734d363d392ba5e81eab4b1eb68548b52b477971)
(br 84
(k 7 35 0xef1a67b47c8b517a1dce39a730a2444c8970ef28c3f86396623c5bccb33e22cb18699622dec78ae8f31de5f84993730c126364c7ad24a83f96e0ef5349d0d9177335950cd314e687097f2de2dc4b88715e4dcd299b33e2c4628f31de30c5f9834e40dea985c9262c455b7a2ba18677877a72608ad040ae25a4c9)
(br 184
(k 6 27 0x1cf2c662c699691e60772bcb7957342bb8bbb66614dc8b10cd5d4574b48d32dc62d7f0d35b43cca3b4e2d2ca8ad12a1e6498b90cd146674439662eac38f911e63c378e7)
(br 71
(k 8 55 0x28e5d45e8c12721eaa98a9b6615e398b331e4598f28c3d9ef0be5ac2d9af1a6654a38990b328ef186ab6a1e44482d0da184d9ab245cbc8b4a9a2d42c8c914d6b4d59b90f35b4a9861972172738bd3641ea698aba7239c8b8d519277c448b51661bc3cc6b24c1ce4e46389c9773d4649ab39a6b4dc873b1e6cb260932727a90a2ba3d456539112154d794d2045882ba7aade2e4d69b116a6bcdc91717a534b70c715934dd70a9aba535a71472a65386b5392341869c95a2b22b26c97e15e2b2699c20d34e44c9792ba272364aeab245cb59d11aa2fccf94d58c2ba9b9531aa6b4d38b11a15dc4087b17a15364462a8e6ac4c88d2c6324d10c10bd51ca996b29a344628e70bd2fc870e70d12ee3545c9865acd399b36653453470ac6c185e8d11472546487716a24c3086f04674cf18b334e6c4a69950fe22c70993186558ef)
(br 211
(k 4 6 0x1535e43bd9531667ca68bf)
(br 188
(k 8 36 0x2ae3142bc9916a1ea6093937e324cd8a998e2b2778574d31aa538acbb26acb4917057932234d59692daa68c2b2a27234cb10698d9334bd1391b25c89c8d6b2266c3d4c137e784778a9ada6bcd98b1172655d10991dec1855ca3a6633ea68e72da2d4a98ef62c4e47796e2d24e563062aba64c5b8f327229c658ef09a2accd88d24c09a668d92d255cca8651622e4d98ab16e4e45a4b6afe34ab785bac60b2c2837ba2cb8739a56e45a4a6ad62b466c9c9a12ae5ecb187394e3bccb8c737214e9b8b122e654b496b356ba866939147364709ab1262646a9ad63c63c675392ba58c6851761c564798b717e60cd68b515d534c30d90f533eae93932a2c4b49ab26e3147785ca9a45ce78c730e60cb18c325c534f9)
(br 214
(k 2 2 0x574798ef)
(br 197
(k 8 44 0x1462cc2bcb72a65dc70cc316f1de6385f14e21434c9319d6541b4699c277c5a5b33566f4d88b135e2e45e8b52c65fccd30cd93c214c4484abda304364b73be0bee18579321b434d910f66cc5bd7537229c65cef22e1f2b18234f965434c9b9262b23bc69b0a6bc588b517a6f4d59530795fc5ca72153564ad03b2999869cb061b32ba9b9533441eaac8ac8e117d9b0c895e70ccf8334af4dcc18b50ad1de7abba0b330c778b717263cc98e12c65fccf8ad30ab587989b9de67ccb8f93da6ccdb8b116660cd5899085244bf840b7a396b18ad2a60de5c877b0a3365b94716325c5657b0f514cd8a9a0af3349b819d6f05c95e9985f11224c7c9a51669c91717a51cab0a695e2b45b9691de54c3657f1536ac5e8b52c65acc9ada29a3424e4ef22ec381a2698f09021ec598d7aee4dcc7885564e7)
(k 9 50 0xe74dc39c9d0af65cd93b26bc5bc8b36663cf09b52c6335593626ac5a9690d32342fd9b1693e454cbd046ab260854cd321c3d4799533545bcabaf61372bce696319ac182f666ab2dc8468f517a334658be1ce26e7a92e27254cef039d774dcb9865b2217cd9a8e0cd4e45e8e16544dcb4869a72538335395d41029c96226e17a34d8f24c0c12bc738b331e254d796319d3bc5fab25b8a9866ab21a66298322e264739771373545a9561c30c111645c7c8f50be24d3709e3bcb185998e366d78cb2f6ac98609d272e195332e5ec5e95714e6e4428ab11a24c564d317b51c438b116a67cd183e5593144e4cb1aa3bc3c963794322ae96932434c5e972183166a99371861945c963192354d10c79ce384668a71a665cbd8cb2e63e4dc88d2d226e778931476545dcb11322e43bcbd33e2d46dd635ac18e34c268a7564ba9b12d2194da8ab0da2d4c28b917a3725b9911022b25f9831de714d2857b1e5eca396b1923446a9ab1e639d7f1851751a66144aab25681ce6c8a31723ccbd95e2eeb49ab2c62d27a8f90d55fca98b49562eed885f92e164614ef5342d61dea9ad26945b9cd3a225cae8c9306384738d51695bd8715737263c695471531532cd911c32d43159708b2f45356314d66c564a69ab3422d45e98e2a6b59952f619abf9871866156d)))))))))))))))))))))))))))))))))
(vacT 133)))
(pb 4
(up (k 0 0 0x0))
(pb 5
(up (br 78
(br 83
(k 8 49 0x51d355f448912ce88330a57c388a30fa6543c88d2821dc368cb1da6241b51d2ba2b4669a61645f5591f61665a47c91d0cb164ab16a0b53e4f305c8b35a4a78596343e45591d27a22c418b32ba166669831462d4bb1361da638798ed25c3347f0cb2fc3047b0f32bc9b9770911963047989922e31cac85935409c9aa2dc5589715e5c4d33d4448bf26e504598691361ecbb8fb1765646385910a1545493528e3b4950b90d35a4669920aea766a9860d232ca518118e5e80ee9d99f34cba8cb3026284f89d9f2b083b4c7204334a1)
(br 102
(k 9 43 0x24c9d96b2cc9b9b53321c4c88a91572824d98f04db164dc831562d2b1836479ad25c89daee13ec98b10f360c999a906993e2ba499b3316a985eca09531e4b596359c504518831a661a051da0f55a4aeae204b8d6b48471361f54f07d9b2a3820c5b9661664f9bf2e253c0f6c89670c65dc971372ac8b88b0ed34c2cca093b30c20cae92228e388a315d156bf84baae2344d8472c643d590971472cc768af31a55c6155d0fe474408672b24dc5197f32231c619d140a1c43d89b2eeba82e4b48fa2f4c593718b26c458a78e22cec68a32fe3ed970b49ea3b451d771f6196578471062d24f8bb8fe2eeb187695756425c8b09730c565530972ac4893b21c5a4b58b5aea51c4d97116253c768c313b7045653756c1872ccea8d50af51c51cb90d626c5b86a8b62765198331e799b518556461d6715f15e5acf287d30c1aa799b52ce60c9b99f36620c1549f2d663cf89590fb2e44693910acc857bd2144e78d321e56cb89572c65d45888b2a653d610ed1b2648658d59471da5dcae9f65f85c8ed10f5744d8b32b25d82b29c9aa43c7682bcd564c2bc2b0c71fc1a5473161e6a98a330e2441fc8795620c458bd0c7324ad8564c75c44288d0ed21c3b4bf1622e45d94f2844ccb18ed0ed5646add92a65d42186590e1846187688e4ec488630d263c448670b327c5f87d9261da4b8af916196518ac8e20a32cd8b0bf20c5655b0bf2ec5788d21e2c46494f2945c4599472c2324509372b2354c10d32b41b22b265c9f3061f42693331619cc397f34e0c42cd5d1562344397728e26c4598f1465c4ba9371422dc1f94f3ccc5)
(br 118
(k 9 54 0xbf836865b32244abaea196bb9a938669cfe9632be2fa3c6ad8912f45643a46b5cc18e6096e2a653dd50b94dc11e639362b2122699062ee1736643280135267c249a6c78e89ea26a5889b93519b7b4afae20da2e8698ee60c2fa74b0e2666757b06593e5d4c397338658c2289b0ee7a4d39373066fcc79c53ca6943295f3523d4b88832f653ceab2213634d951352b4c489cb1634a5c4af99b14a4dcc19732b6c28c59561e42d634d351f4798fb2822825f4639522b632d3b19d1f6724a097130ac685f8cb30c11e26d591d22445c8a317a654588790d26f4c598739a5f4799911f63d43a54151c635673043696f2d658c2e4e92ce6fc27d4f3921a4d381d11a1cd2e4971675dc2d9e91462145898f0e215921c22b3a294c195f1392f43053b1563ece29951ea0da4e57d08f2ee3b8ad8a51e43e8f30c72a40e9172a38ac8b94d4c11f63d57109c9a6c58332acaae3a4af8b138a684a786931669cad93b1eac285283ecc131cb3af615926a60936196618beb5218ec498d6043d43d4b9a7260c2d89b38618c519870826145f4230f543c2e97f15a1dc3c99531a624c587d1562e4b897b18e2a49b8fb28230cbb07d9ce43c810a93244a8a1)
(br 97
(k 9 52 0xbd164f298f11e4ece583300a09cb31aa1aa699e62e4528628a61944684a8c71e4504a922e11c5f8b49f615e0ae2bc3f98e3ed5d19d2ba644448470ca2345f91735e60c3393331e5ec5485932a3ed9915d69c15ece8b92f64eca795d1f65b87cac62b2ab8b11592ae1fc5c99517ebb85c9821f6574930ae9b2604499352ee55c60ac21b22ccde94f1416accb847ac6282bd8d51376042827c9261f6c19bf3b25ccce9990a91f6ab8a7b1259c589332ee4d4aeb1a1823ccc914114116eac85659d23a754c09bb37e6ac5498d31ca78b9182508528bd1622346288326a18c54869172174a786a97e4d84789f32c31c7d8a794258c4697727618c6087f13634c5f8cb2ac664b4959132ad85b91609b961192628b93643a87923a1344748918e18a5585c8fe2b25f8acb061b450852a9e23431d770955744d8c103f17ead88b196518e195d12a5842dc7d0823b2c18208c62345e87d8d22ac4c98122e13731d770762a4285570f326e05cd3abe22e3384a96a3866586995d26e634af86f07e18cab91d1372841d8ab2bc5847c95d11c2c27dac62c432cc90cb2944986598a26c3ecbf18253cad92e1a62d662afa1a63148714118eb8831cd54f43245caea2ec5690f)
(br 80
(br 100
(k 3 3 0x6c9e61d2b88f9)
(br 88
(k 2 1 0x354c7)
(br 84
(k 5 15 0x3126046599f2beae85d29e1f4634b93645f86910e3e43e535)
(br 70
(k 4 13 0x3148b17a54c7c8532822145d8fb3221fc5c91d)
(br 93
(k 3 2 0x17231c25cc5)
(br 92
(k 6 34 0x25d8d272604ac8752e20fc7991d12a7395b0e64ecc58fb3865ecc398f0f6be8798d930e5c4a098a0c112a498b364c15f31d7d51c31c5b0b728cb784f58112e5f8799061e6a787d0cb18c578f90d222cb18bd)
(br 198
(k 6 34 0xae95b2beaeaa643c418d5a66266298850f61eacc8999462a6eca053c258ca784b90e21e459af32663c9d9972ce32cca8ad18a55cde9713025f4348f9)
(br 94
(k 5 13 0x302639ea204b88c09391a4e8849922504ca8c51e6224b18f9)
(br 201
(k 7 32 0x354cc9b26047a95b0b625c6956f18169c309d10a616f56cab11d54c5fc9c8f521c21c6cb2a0d52bd8f13d61c3488909ea728789c8975043a57106d21e3826c86932a5c58916f1824583a8451d2144b894112e2049e90f0d2254428af2fc43c5f8af3142acf91f61aa3e5630f91aa3cd670f90e76058b)
(k 9 46 0xe73547d574b31961229a860b3668c24d992de26c1ec5dc433cc3cc7392e2720cb39d59332bd84747321ec281f55d2723c8bf8c714c56c6087d2ac0792ccd90c7304bd86d156204308b53d45fcf91f607d4e57d0f29390a23cd593d208e4b87aaf66bccd8afafa3ec70d470f23e44dcb715611eccbb211d1562dcaf9aa2fe79b06312266a99733a21e4b795721ec583055912e3e4c504d98e184c4ae219631c878b61362ac39cb51e65bc364cb1d260c7cb2e1ce3cc830378f531cc58fb2fa4f4b88ab0f91ea6090f0b71fc9a87b28c3ec8e8911ea3cc5197d61c0f2ae8564d92dc7cace18e3d56317d2b42be4cc5b9ce3cc4b99f15f32c3cc830b728c3a56f0d92ac7c8ad2c6c08b387d23a61445c971f265c4f5812fa1e6519872e258d8f0ad97f1aa158b712a54c1f8772de59c4084d91e16c4b8852c632cb890f1f25f85983783c8fa6c8bf1963cc3f8c60ab2b61824b9ce3cd4f0c107d114cb83f0ee1b2558b7a9e2fcc3874ac6102cc9a30452142dc530fb16c365890d90ac2e97d1463d42dcf30d91e4418ad1f223c890cb0afa725f49e98eca8738cb1a427251c6c9aa0d910f4e4d56647d9351392e26248e9735bc43d3711e2440cb2049765c2dd8308912e51d8b18b3141667397e1b432c69059ab29d8b8b0e58c569811560b751cf910653caf0e721e18e32c629372fe5bc379470a6244c58831ea2ac3489b14643c5b9633048706757b2de6c98728e6644398327a3ecb88692c63154103f2ae1ce438670d21829a85d31210e5a96712e60c409a30fa65c2996f28e53cd787f1e61aa4f44b9ea20cc78890e64eca088f0f6214318a32c63e48b))))))))))
(br 93
(br 86
(k 5 22 0x1ea1f4b888515e61c8e9811164dc408c72ce5047c8a31522ac5b89927a3ec2e4bf)
(br 81
(k 3 3 0x9f1f6282878c7)
(br 84
(k 6 39 0x24d1d1bc2d9952a6184c199f2f659c219173325d432c4393e1f2628578c66345f4bf0f23245c9410f91743d4570ce21e32c990b71f4408b310f2943d860aee31c9b88d26a1a44d8ab)
(br 85
(k 3 4 0xbf1ea3ec33967)
(br 95
(k 6 29 0x2a639c9d8d191e5bc4c9d23ec5a97128258c328cb22e2cc1bc589bb2ea5045c95e196c68c705b1ce428970c72ce52863a6e166878879023243e49b0632549a867)
(br 64
(k 6 29 0xc51bdc755ccb18e78c32cb318527c4989992e18ab08e39324dc9a865b562d4a0a1e3562cd830e72c40fc630cb20c9d8851f258c298c92ce5bc7d91d)
(br 82
(k 7 43 0xc527a879ce614c48573223d49a9970ca0bec585b0c22644b96110f61c564791f6234159810c75fc17cb70c726c3e89e8970e71dc6905c98e428749620fa448628e918e4f87db06282b7873a76282b382f8b314c7c9630c619c648af)
(br 87
(k 6 34 0x2145c8f52de7c89f3222dc588bd21e1043288d0fb39c1e87d097282b8873a6a276ae97b0692446586591212e4ec3e8c62763e4c90f926425d6109aab223cb887321e598bf8f60c539d770ce26c9b983)
(k 9 39 0x25c58ad207d32cb31572444e5350e72ae4586507b2547d859ad60cb27c6310f61c1ce3dafe1533d4531354ec1a67a8c723c3383d87497a428638cb26c3d4f903548f1bc23c5f30e5acbd84792e2724281d0c221c4a8bd0c64ec39d350378f93d56705e91e2085e8ca5dc4d98213523a5c4b5aae4ec6393709f25cb704a8eb93e31c8b8fb0535fd5f0cb1d23d43187d26e5ed570b159c4788b1363e4b90d309143cab88b0f21728e848b220ec298b72ba1f24d93730e1b43e84116219c31c972764d4b50879823a45a89f0fa5dc9a8b718e4c8b911e172b49a66441e8672f61f4458fb0c13142e88b8f239ec28be8ee1963d9710e75ac2d8af96a4dc55cc709f2dc3d4f9136654ba9a32eec085985c8de25cbb8bf98a182478beaea5043043db462fac086aace18a5b87496a0fa4293526e1726382cc7d18a3c8609361727cab20e734cbd0c60cc5d18210f3d4598de26a4a89a86f1ec26a3789a996328b98379a62d87a8a6122bd86713526632c7316911735595153196ba85c55712e17cba9952dc32c2cce75642cc9a85d2640de698fa2a6a08791690995dcb50254e73166a87e1ea7c873a6e171304850954745c89b2240d216e1ea878de16e7c99f06607e238cb10e16ec689717a68c319411414d4b89a616e8e89d91d1221f4c50bd1ea2dc8522e31c3e4b10915dc3d9370f52e47dade1851f22d2ab865082124589372a66045e89308e244bb91726a22cee9ea12e6291d0f63047d91a05e9d21ea4989a93218d0f11723c9d88b10f564c88478fa0ba398b50e76042f45707b2342c46f0ce14c4d9372ce3e48306915d304af8953122be4481e97a17a428abaea132a98b9b0e282b58afb022fe3387d96e2fa4755915d5c42f49b5844ecb88cb2a62a68785b98226cba99209f2a61f42ccf50ee61c4b88513616c2b8b50f218cc48b10ce7393b302634a0b062de2fe7a8fb19631d63)))))))))
(br 84
(br 86
(k 0 0 0x0)
(br 100
(k 3 3 0x11d33a574d9)
(br 67
(k 6 25 0x20c479f23cc18ccb92e08a06c6d17517423c990972fc2645790a1ea3c87ca821e644812d5727c23cbd34c27c798c1314064690ce1ecbb8a50fe2044d8ab)
(br 77
(k 5 21 0x10f1ea5f9632ac798ad9662b69a8f90734dcc78c4a7a28e4488b29e184ab9710ba1e4ba86f0b1182be917)
(br 96
(k 5 22 0x27c7a86d10f23cb388d08a11e5e8c71666982292a26a448a38d21ec2ccab0f93ecbd86717e3143f8a5)
(k 9 46 0xd98c6b3216ebf9a710a1c45a40f9062fe3e88e8c21b2e68b3ba210c2dc52a2e16e598c6ab616e4c9351f60dfb125baba17214c8b20d2a649827d6931453c6c97317263d811694f43cc598c50fe18c3d8fb2ac54c7a841ade5e85280295d364a0b220c2a82166aeb7e24caf8bd3b25785c98f33a294c893527a54d570f51e62727c8ab0d2be854d411ea614c097d1bf1a42bcf91573ec25c6b0fe4cc458b31e627ad3b2616e9b87d8f30931ea2e43a93326a59ccf9872c66242e8793e455d992f66444c95d15d2cc17a7a85e8b69e85b871166428a78f976434c8b89f64c314ab14f2be64cc88f654c65ca78ce43c52b161692c654c8b85d32e6a48787927aa09892245f477c8b97f1f664ccc9732c6644878692ba2cc64cf539a6acab9a72b66bcd31564d5710f91b25f47a8750f61a64b90f3222ccad93d2be4a8b487a8a554c9e87dac61b2ad95731c5287b332b49810aa314bd8748ba5fcc58490e218c358fb3a23e453caf2ae0bab884b935574615630ae9b23a85298e1f432c574e964414a614cb06e6442e87519c4e4479321693144526e0d923c638d35ac3a57d0d31ea57c3c8452fa3143b8f956c5f4638fe1e631c3393b1bc2f4890d907d31cad8891ea25c699660f32ac951b4282282b88c6a9e3ecad83d26a69c2e9d123a5743e49918d1eab399f2a643c32c6d1696542dcb3141644d30d22ac5291a0f35a4c99531f62cc3186b06e4dcab86f0fb31cad93d0af214468792e24d47c8f52fa4084b8f910f254428f51664dca08790f6294b10830b93a44c8a52fc34c3d4d92fa5c54707a8f35742a6b498e4dc5c95f2fa2fcb897f28e1d2c98f919d2729e98f11a27a58aee2c654ca394f3021d2ae8c08be56c6ad5714f13e34879b1e1392e4f50f91741f458b2216e5f8589563229a87b14a5ec3f9372ee20575))))))
(br 86
(k 7 41 0x5057d2b22448e9610be3eca38493aa2245b834a6a2fa22587306714ca87ab1a4f42cce09aa614354af0c127261d5f2820f231c6092e15616eac90f26c1a43cae20a23148313d16a4c8b909962c23a7ab122144a8b139c43c7f0d528c648f92ce1a6604f3)
(br 100
(k 7 26 0x1f61a67c87d2047d9830fe17a5b9e62bac887daae33ab191d13b1f2748798f94f42d274afa4dc29e5dce486917a65a1e1a61b27cab61e653cab86138e6bcc49d11f664cfc8bd32a51cd5ae221ea98699620f916a699bd1e653cb9028caf3e4b4aea18a2bcbf09f1963ec7c99726a59c9b96f21e2fcc10ac9d243c9a94a14726cc7)
(br 99
(br 177
(k 5 26 0x5297f172604c89ab2de634c987f15e4749e869a823ecba8c10b95c4e88abac2564438bf16a31458899)
(br 82
(k 9 49 0x32ccb1e67ab0a5cc5bcb30be102ef9a71bd654505cd0ee2b2bf88707f1b4329350f243c504abb1a34e314910f359c0dcbd1f62d256432ce757c2b27395f26a615770ac9b26347a90a1ea2f6acb562b2474b39d116e69c3289126a60824d412ae5645984d356ba86597551c304b48810de25c3694716e1dc3c9ab2fe308608ac8cb3649901e9693924d4d59cd39cba8b31721e4c6853604272738fa19d5641fcce9ce6359116939a1b2c69593be6549a87d3222147d90f16614d610930fe4cc3e8c519613c3d4b90a66acb08c126c1cea39372c21cea997510e1843e9560b35a4565412c26ac3b85b3221b43289f15632c4c95e1826744e5a126a17a408ab1f651c5a58b0f563454dab1666457d1590b257c5c84897a184578b71327345fd8d3226acc09611f6c484d44c9825653d0a993d26a23aea8811ea5844e57509325c475a71752a6be8c9b361b2ab8be93d5dc2cc910552a6b4843b122ac5e9ce2dce78532de59d5b0479265fc6291d2fa17cc68812e62bcd99410962443f93732251c1b4b315626cbf1810592f4188932b225c4f95717e0a2164c113251cc48770fe6ac7a89b1c4312b485cab251cc88570b6474c686d1025044d8af1592643c87d2d458454d9d1475044d87d2b2518798ad91e17aaf8810aa4d40c8511662ac4d916059304b1)
(br 87
(k 7 36 0x3645a95f2ea17a1b4c6a0f6cca097b3761aa658772de1bc518b94f5334e44f5bb3a227acc91d1856543d5750d90742386a91e282d98998f22e24f5371f616a6cc991712ba3658d0791b46fc4cb0207a5c58b0bf1b22d46294125439cba93364c4f5610991dc43ca303bab20f25a8992e21ad4706ca8e2656f07b1325c8239962143f96613d4cc5190e1964f89e9561ce698b1)
(br 77
(k 7 45 0x15f1ea1142b9612ea1566582cb6a2fac885f88266cd39d50aa474d58aca8e1f4c599730213c7d873a7a272389410d51dc282b4ae268c1ac7f17a3562f4b90ca266ab88707e26667c9716e16c086244e714717ec99572ea2f45c99754c2cc9990a1846f4ba9f30ee2dcd59472ba4cc3d46d12a604308fb1561fc3a96a16b3ecc115f22c16ca3)
(br 184
(k 7 29 0x17a34cb93022ac3f8470e2654c899d34a5ed692b21ec4f46ab32282d58c68f21ce166ae9a12d2504ce8ab1f62f42390f0e269cb098a2d2565570d52fa1d51d26aba8592e42e5691aa54c5ed5d11627a4289eb4e738ac8ca6445f4acac214c5583a88e172b384d0e72c41ac7f2de3ec5e871304304a319d0cb2e4bf)
(br 81
(k 6 24 0x1b2a0b3aac95b2ccbe9573b254c5a59727a27c1f90f0c52ac3648f1261ea368cb1622f41bc7a8b13041f479ac221cba8bf)
(br 95
(k 6 30 0x4922c599222e42e4752cc3a86134611c2289f0febf9950876442e5850b3342c686a95d2ea6acd38fb172bd8b10e2166c48608ca5dc304498499664c8154b932c314ab0b12042e485282739670b62f44b8d3)
(br 186
(k 7 39 0x574368f354cad90f34e6acf79b539e45c658f310f266b991d15b5fc5745aa8e21e3b8a989f2ac22c7f1475ac704ceabe3a23a8ae8dea72432268993ea2bed0947356408fb1812ee32cad97b55cc59690b35045a4574c123ab087ab221ea1e45cb0a2723885c9621223d45c97a2b61b4cc9ab1724d4c2b1a7387985c9eac484b85c9822ccab8713222c8a38c114756cab87118a298c495b3025f4ca99d1e6b7967)
(br 160
(k 7 29 0xceae6b09c732acc9ab09757c64da71595bc6358537a1e66755309111c4746749359c5bc8b1691845bcaf90f204cb86c89738e3d4af93e1ce369cf0d91225584b97a1223d59116f51c364991691c42f53d1692b24742a98d2d43d4b1)
(br 85
(k 6 27 0x745f0fe5986a8fa0fe589d3153386c582e87e1841fc9916f11c32dd90c165c3d5671f61cea38254d95845bc4a8e20fa4b84c842312c28870cb1224f8850d92f4664a39590de14c8106f10e304c5)
(br 88
(k 5 21 0x9539cad90f12e16c4298d2ae1bcc287f26a6f43885995311725cf53561aa3c88132a51c4e4b9)
(br 79
(k 7 29 0x1e61246d34c328658ea1e6b997b06c9ea4a87a90a272b787a92e5843791d0d94dcca87a9d110e565530551ea4585b1f61b23ed473122643e851ce70fa5f4c08870ca2649e8fb2e44741ecb963423a574b49b53161043887d1e66143a98d06e16c369ce264b50fb1b2408b38fe2d23d479)
(k 9 42 0xc12b6ac93d1821e6489351164cc7d94706f1c42b8d32cc3545f15d68c6047915b66c2cc5ccea8570de4ccb599d28e6d4e79aabb9571a72dc2baac8fb0698ad92673b021ead1857559204564f35fc06f21e4896ecc8408d565c1b259b2a2ba0fa6c88e9823aaafac215b2cc7984b96ac682ccd921e1029eb16097196ac96126a56c4590f5bc644488f53a255cca9471e65bcccaa60f536567056c5b8fb2a66455d23a62cb09b2c486595b0f351c8e87b1475eccc9cd33665c2086508e634c59533225bcca96726625c9a8fb27a764ab85d16a0ea609322ee3d44c8fb1e64384b89316c51c628970fc056798872ee624c68472ce124998a38861ce4b8fe0c09ea624b72f611c3085b0e21662ba738f51f63e8531162049e90a1e62dc0a2c09eac284886095b3d44c8931e65e89c93503a1543290f3163eca393d1ea060b4273afa10e5ed770932d43d56f0c53aa1d44295f2642d95317d624b384b97a16e2645e9591fc3647d1165c83d4599970b656ccd99d0fe478bb9615fc3d59117d2ee73c2d8713567f4ea94735e5a84ccb32645fcc0b3221e3d4810bba1ebd88796b5cc2cc7aade1ea1e6c091612e43cb7b1611d584be98b3a66acc484739e22c389a931a4f58508f1eab38530d93ed9302b67a98b2cc2384392e7cd3927a1025a8439f610e1b5b53fa1b723a7ab0a1ea3ec713aa0f62049119d0d54e5951b359c25d970b50d33649997764c39c7f2f61eabe84091660439c684f52a621cc105acf54e4205531f65e8c093d584354a9b3215b6249c9593aa27ac6899aa6166bb8bfae62b6c0879ac222cb79671f61f4b90ab8b94e4ad9731592dc2996f0aa5ecb391d302754cc8fb31569)))))))))))))
(br 192
(br 177
(k 6 23 0x5c5355f4e68b12fe4ec3d53d0862ac4c95d2b6116cc9f30f52aeba85795b64c3e559135584c19771362943d8cb)
(br 77
(k 7 41 0xac98b39ca39610ba1bc9c85f84725c99879a9e33a7c87cb2212ecd8518bf1ced1839d5964cca8b08c163c29e73b4e1f2278b48b328e3b87c8369cecc87c8fa1825a4e90f91e45a5971692e453d8d16956c2cc5327a2c4be86110e5d4b88f519655c45917)
(br 186
(k 7 27 0x62cb78aeafa4d44d4b90d326a294bd17d32659d8f18b2b28e89aa6e2e2ac93533274cc595d26e608770fa474d98fb68c2d85c8a39a62949a87316e2aca313926ac889a89715d3049b98b332d48c58972bc25c658ab5dc2c4215593e40992d47a8b113562cb38fb17a2acbf99b14667cf93cc4e4cc95d584575830f96540f53e54f62459c7f)
(br 204
(k 8 33 0x1164755910e2ac21cfb07f6bc51da70624e4d18f31ea16cec8a527a32c4b8998d32e45dca31595acab8698cb5bc294f932ad799d0320a48e90a9d26543d8a315660cb79910b7294e08f326a5ac7d98909a59c3f8f515d1e4288f95f434c9b9392fa2ac528852bc5bc5f93d33a27ac297f1e62fa559a73126543b8af1163e57b0cb2de69ce28ab1a65acd49873063658f15717f2e6ae93962c157304d31b24e4d296f5842fa2e47498264cce8af3aa63cc398b0f2654c496f2ce4dcd287f1ea3e571)
(br 211
(k 7 37 0xd35f4599470c26cd0d8b5336644bf9d338265c5596f172294fa87f1961a439daf2c222e5858516169434c3e57d6346844dcf573c5bc51d6123ac78615611f2e883e57d654724dd8bf272ce8b0b260fe1b334d5d5c43658317162460c64d575dc5853d)
(br 187
(k 7 32 0x792b65bcaf97f1f65cc9d9a930e59cb482c8cb1d2be87d1723d42de5b9e626e574798ee2dec189b8bf2e663cec8b91f6c489b95e16c4b85983055d365610bf21c2b2beb261b245c57aae2e69e8be9696442b2799f2634b88b1)
(br 95
(k 7 26 0xf92d223ab08b4aba4ccc98272d192239d7d0b315e305370749f23186cb7a1fc39c9a94722c68c7390e15d3658314708739cab0f92ba4cc5eabe272588584d30e91c5850cf92639d7115b0d934d8d0be9d2b386c9720af364971714f4304b78bd1ce25ccb0d921439ca5)
(br 193
(k 5 20 0x33a5c9825742dd3b3261e439d970a61dc2cd672de17a7c8ae8962ba9a88eb2a23a5198d1f64f4588f5)
(br 184
(k 7 35 0x5bc5188723cc58c52ce45c5c9a63ecb987732a73cfc93534a614c688506998228cb705ca8e564b30b31fc388ad8fa1722c4af09f16e3c84cc749825e83047aafa5bcae93567451cf90f92ac3e4a79e60f912e5b8ba0b932d7b15b4741cc43a6e26a4f589)
(br 202
(k 5 17 0x43b1a69ac22cc7a8e91a3674ac9c13b22b23a57d1852c28e93727a2c4a3991)
(br 196
(k 6 24 0x1b3161584adafa4e46cd6b1ea2acd336e16153d8f17d29eda8acba62c2d18acaf62fa8e9d90e74dc25cfb27a1b24f4559b362c2767c9590d94d57319d294574b79e11ec2cc574d96ac56d93)
(br 198
(k 6 15 0x3e4d96843e5612fa272798fb19726aae8adace166c88d097d3a45ad3307492e5886ca3a1b2d587aa7a26a56d37)
(br 176
(k 5 13 0x304e48a31b25a4f48f4b8a4744e47cb0a59c3657b17d5741664b96216636591)
(k 9 40 0x26a3cc3d55d30a2f47d8b98bd30ab48dfb2e51c1b49713330a346ae86996671cdb9b535e4dc558d1a8e4d4cb8aeae6c5823a6c9375749913733a7d4d78fb2e651c9a96f1ead489a9472b22cdd90b49a626ab795f10a1f2798fb21c2feae83dabe25cec8ac99d32ee78b7bca1ddcb05fd5d15957ca78831e61e6f38ac9f26987b26e24cbd8a6135364a50e48e72dcd18f52be25c5a4ac9a653c9a8ab6442b26989ab0a294e991d3b26dc564ab59c57c6287d26e2deac8db9f2d587395d28e2bab48acb3ed9825cf516659d3d0f286096f20c7c9d258857d5d079abacd8773b268c17cf974439cb495d1fc2f4c29960d20a7b46609d22cccea1128e5bce69d13561fcb982a93518ad08ab3662bc3c8f50a209f314f926e1f2c882c49a9a6b387c9b328e7987aaf60c539ca55f457c24c20c9f0be3ec5896709e7645194727a25c4f4f5132574d31561fc3d98514a21c8b04dde52727349dab27a45653d3421eac28c2ba62fad48beb8a18b59dd113d6aca38c2abe2644f485069a6ad98a39621fc40ab496f32c5f57b63c342be93d14f28e2cc3ed5f62cc8967147196d989eb1e18ae98aeba25cc9bb0e2de2b2a393927a21467d3739e2acbf8a39f259c5f5b33a66155b09a8ad9f2be9721962d25ccd31b27bcc88fb1375accd96735663cc3b2651dc31e66f5089eb3de6fcb38d0ba64dc27ca30f347427dc71352b24f5bb3562d26bcb70a393e558be95e33e5f5b313d7c432ede9ab17d59d8f0f9754364c591d31ef09a91372b251c9e8cb76432dcd16968c5649917d2d2a7851d3d18b28ebe89916939c2655f1f3754d189eb562aca7b962be2aeac8beade28e559f53667545191d7444dc9ab8a13530451cf91b2754e29cd0da2bc558d198a29ee98fb23a4dc9713526e4745a58b6446748e9ab12667c5c88ea6e1d26753d1962de5589cba26fca39a329ee78a393538abf8d196f3661d2e793756c5649bb0a61da5))))))))))))))
(br 95
(k 9 48 0x2b2aea724cc7d89dae629eec97b30664c575470420dc3e4bd30a2de3185656b5042bd3d0d919c9b93515915e738122c695d36436ac20911f639c749b25745acc124c2bc498822b25748e93316e104449021ce3e4b7ab61a6d38738af5f43ec24c7d9ce04534d9b23a5f49e8b734e56c950932fa6349b8fb6f453ca087dac260c219350ce2049e9a72fa574adac61472b22d45a59108a5bc1b83307e16c2091d366304b195f3b2654c695b34e66c5b9b536577039d3326e64c1695b3364d4c112a51cb79161a64b8364d32e43f85e8609ce2fab98a78be60cc89410fe1164a93d0c22fa5a87387f1143a89f2de58c4089720c3a41166a9ce5cc1a6ac8da51cd3824aba106bb83a4f95bc3551d067204c28630fe25cde96354c5042d95b3065645a8c50de58c9a849aa60869b84f163204cd89716e1749e88d2fa28c9988b07e20ca78b926c27d0f04d4e710607c9b12e27c459531462048790a0578c139cd92b61dc3787f0b627c428832de58c7c8a32ac1a64ecd513e53c4c8e710a25c39c8312a2ac8703196f0b931a749a6b387395d30a6849b8b70ba26c188810933e4b78b90e258cc496712e19c518fb28e5dc9a8ab2c22157509d9a620c8e99308a644a997b11e5d4998bd13e53c408b928225ca38851ce588304d326651c7c9d12ea504b798d32a2145a4b915628cb097726a4dc30ae2093364588c110f1a64f93516e2acb096332c06d1ce2144d4368b145ccb304a5)
(br 88
(k 7 32 0x7d12219620c244b30b31961c43793e0de23d7f3a42cc3b96363c428194693d434c48b1a1f643d770cb4d44c83d83e96614cd598f6241c47a8f226aca8f917213d17a5c8f525c02d304b3172b093709951c43c4ba8217a43caf09a9ea558a38973cc9c8c115e4ec3a85313e5f4c78bd1066243b87d3a42dcf31720fca7245ca99713a4f90e90a61dcc495b2d42e56126e23c3d8ab28251c9a8f52540ce2994a1aa408608fe1823ec9b)
(br 85
(k 9 41 0x1e6a9a1e1664f9670bf8f632c63171074308530f31bc564799f24dc3d54111d21439c4709163c328398e21043d45b8b52547d83ec9158462c5b07e26c43834845c9a9ea4744a8b52b226c591f6cb85058f2e26d4b098b18f26cad9a92b24dc9c8c153c53c1665b9e60c6658fb13e5f48102cccb3d4488d51f665c9906f1d91363cc731f243c3cc8732e264c50e721e2cc4b86f24c21e474ad9ce1a64a8970d55f4bd86aace2fa238b3b2e0fcb098d0d92043d4850c121c21cc50f51e6b886a8a621ebb8931f226c7db2614f5fc3c9c3326654239d935e65cc79172b63d4b8a8e18a4580fcb716a584378f30ce5dc408fa04f966658fe09b0d66c87c8fa60c25d0f26e4ec574fb0c21e634c3d9120d956577132214239470c632caf0f31f21c4488c10d923a304c528c3e4a087d10a69cb893d18211c3387b2ee2648b9612ba54c4387f13622c488812b23ed630cb16627ca399926a6247d97b3065dc4089b2de1bc7c87f2b22441acf32ce58d75054d692ee1944487f16926cd92e662c36436ac20fe238598de17a428579f21844593b18228c7d879a8e16e4897510e1f49e8632c65f43894a07b0b319ca38453645783f9f6182468658c629e2382d0fa5f4428612ea07cb88a31121044d93d10e22c4a8f916a244b386f0a658c83)
(br 81
(br 64
(k 6 23 0x4e5593543f96e16a659971260fc7c88791266c2cc6593e196298659061b44693d2e254c439752fa0a43895b)
(br 69
(k 5 18 0xd368c6a91e2f4265350b75049b84309f20c5c8851e621c3d89b0fe294b0947)
(br 176
(k 6 29 0x6c89c9f25e8691a65989b6348e9372ee1b4439712ea1ec529570a65ec9a94f3065643f87cafa4f4878c12c6214ad8cb)
(br 186
(k 6 23 0x68d41305a33d4ad848a8e19c288ab8ea2bc56d8d05d1bc2e4790c53e41e4b71533cc2f4850f62fa51ca50bd26c43d7726e1fc7d935)
(br 101
(k 7 30 0x10634c7a88d0d354cc994f0ce644328d085985213e5c86a8ee47849b5e1d23c8878e633a578cea821a62bd870fa0933d55d0a217d2cc5d15d51c3543cae20ba3f89d8a531a3541987f29e3d4870a52143d45297a12610a6c9322a64d8c68a09b29a963)
(k 9 48 0xd316e08d17c3cc5b95e1665e84a8ba1664c8b533e314d18490f6504a3ad666c9d8831692825649f08911c125af1a3574c2b1674c7dd9b09e16c1e96b0d66bc3a8611aa2b2574f33b2166c48798af08e664c491723a19c3e9120cc259370e6478354d32ae6bc5b9261b21e6598c595727c3e99b09f45c3397b0f61cc9b8c60d52821f29a8f334c1f98908f4ec1345d1267643d87327a3b89c94727a5045058b19d74445d9b3224dccf97b26a264c487b65c135564d327a51d950d930a3e42b21ecd9254448f22f63cc9e94761c3d45b8b31aaad87994716927c4d55b2ae45c7db261af39e63cf360c5045a53d1f6264c39472e4182b495b53c166644ef85f2b63056930645d530488b755cad8124579b2ae9971531eccd9370e65eca7b1a0d53d45b8bd13215c49a1e166474ae9f132a6d42e58d11a11c2699706224c9e8513264dc878732f660c3d8af0d92f4850d50d52dc9b13326a55cc59410378790a2764e99a653cb70d911ec485b11264c5746a8d2282c2874cd32e44c98d09f56c8784f8c61a321e47b2e54c399371265ecc189b106214530fb5dc17253d6931a20ca989f17a56c9a947282b88598f91826848b8fb0f955cb8869b2260c3cd9307a9f2c689d9571a42ccbd2f61d24ed5b0f64dcbb89b0a251c9aafa0b93e47d87c8b73d46459711718c2248532611c3e4c88d260c645870f9266c48432a61443d89b2ba264bb88329e56c87ac60f30fa3e4bf9850f22bc8bad25c4e98531f643c57426a7a1f2c48bd0a217443d4f0f6264bd94105d2243e5632724dcbb87313651c9a8da0b32dc7f03b8830a6628991f61d4348630ca17c6085b9724d42687b26e5dc2e94109f16e7996b2c62f43f88513656ca390e1f654ca5))))))
(br 96
(br 77
(k 4 7 0x1f621ca986f3261fcac8f5)
(br 82
(k 7 35 0x4e5a332cb9afa17aa985311a1d2bd98710f2e44e55f2fe1d29e85a95959c2348534e2ee17a738b50a654cd392e05213e74a010c6214bd9cd1724747a95f34e645750c5184364331592649b9472c23e43598b0de2443f9832c63ec3888b)
(br 176
(k 6 29 0x1255d2ea342b48a3ad62d6c385cb8a1229b8489321fcbd86c92e55c7d9ce1726596f13943c32d4f1b560c25cbe90f0fe3ecb71375c41962455d66451c9c91d5645f44e4b94f42f4871f258c36967)
(br 177
(k 5 18 0x2d2564bd93321e5c43684311a1ec3387f2ba5dcad94f15d4d4438cb)
(br 76
(k 6 22 0x17c5b8b91663794f18a25cd30b31a40e9a70f657c2e4699262bab78599961b25e8b597562c3f9670964d47c8fb)
(br 92
(k 6 24 0x9d88916a2be9c84913953cd393513926aba85b90a1a65d49126e3ec5f5470fe16e2d2599b20d3234a789f18c1f65b9395bc6143ecb75dc5fc498b72d6438b48d959c28ebeaa62fa3285b9753e424c749471123e48b)
(br 197
(k 8 46 0x378b71261bcd184907e664ee861266764cbad25aca98289ce74417aaeae20a427cc5024a764e4451a311c4e46b0b89332764f8bd1b42be7a8c513c5f43993913b2a65f4592ccd30f61660f516eb4b9e338d18e723463cafae61ce35e5f4f543c5a48e97161426609f364f53a654cdaad24e42dcf925c2cc2cc910e63489b8a7abe5aca997332e10c23b0e2fa34a3785996e1eab8859aa61ecb9837b2e20c0e9dd11a4485bb061224cc7d824a3a6bccf84f2e660c9b86711a11c359b51f243cd48b329eb787c8b706d2de18cb5b46438775cf3a2575751714d41a13d474ad25c47d90a3ca57c7d90f3b25c4a99752fa4d56709a9cebd84b9572765ccd489ab46364bd97f37a5bc7d87b37e685930b72bebb947)
(k 9 37 0x34c4f4932e6a994f30615d2cd7f73cad8470f655c1b4be8e0ae2f28710bd22c3f86592e0deb7935075664f528e5641bce911a2de13e3a4d30d61bc870d90599ea6987a9ce428738214479964388a1b20f51692cc732ba25cd326660c428872dc56c20c8721e1b4e798a1cebd8a388713e3a45f46327645cf90f50f296f22e14c008890ce55c388472e22145b9ea3a43d54f0f913e5a824882b49dd26a1d2ae83555909a17c7aa8e1aa21cc50b71ec3f97b1b24a862873cc99713d4d359c5f45b8ef9ea5c4a998f062afa658f92de59d770458f52dd370e728e7d8da8e939cd7a664ec565670e756c2a82d46f18c564358a65ec19428aea0de2487106f1d42cd831a364c2a659ae63422a69d8b31b439e4f8d216e5f4f905b9a69a821939036a6a5997a1673d45a9992761ac7390e1b211c6705b88b565370b31ec2ccfb1d11aa9e8599262342345e87b1f2418598beaa618c7d89e2fe574baa8e166bb87f2442de7a89c97d10a1a4a78bd0e7b22ae9d315d67c5754715d474c39711392a62ae59d7d30e13eb989eb262a6cc90f0d274c59d9f1aa5ac23cbd5a4704d799d386745850bd1ea4b8cf96f5d4d310f1ec21d7708719c1153526e3ed97))))))))
(br 184
(k 9 44 0x15b3860a4219ce5f4ff8691063e44f9673261b4fc8f3312312a79532de172a088b869966504a99966442bd955a4d39ab1410892e4879c90d2ba864d592fa63c7999d32a5d48e9d93fe27cc89892a657599199196bd87c84a96e5743490f22e5ec3f8670867e4379a732656c25c8b106b1839c3a5af3a66985d29e172635412e619c505930699aa4cc208596443559934e27c2cd1d2f66558b0a99d2ab93503826a54134d6916964c5b8413ea474d09570da5649a95b3142be39c4f9b32e65f4ad857b422e6fe96f3da694219ff19619c4395d08e53d6915d5d4999531416542d5932f61fc4d5571671f2368e918a474bd1733162e65e98f2de59c238950aa184d2899b32654ce89f0fe1c41b84d3fe5ecad87d2fe1e43e5592ae574851912c617268c658871e6254505a53a2282ca8a0afe47429885224cc86738e69cd58878d79ce1f442887332654388c511661c7c85325c2d55b2f62d2ab8b4aa64d5970e92ae7d8e887996a505470b51aa3d85d4cb5dc2f4629360c539c5a9412ae21cc69ab204b0937)
(br 77
(k 8 37 0x8913319d354f332611c8e86b2ae10c9a8cb0f9584584833226c99934e14c3f9370bd21e4dcac8d52c25b88d0c396e50441893306184218e928e18c3494a21e224b90cb56ca993539cb588f1ea7343c8753222945c89328e0cc5746f0f34742e86c8e20c51e6a095d6340dc4090f0be6fcc18710ba1d4c8833276584a386f14aac83e91d2147c887ab6234279330a61fc43cb72cc3656306a8be56c3b8bd17271ca795710f65c3085e9060e6b185d14a2b64683da8e15e7c9371573ec3f84725c8b865aea27215e65afa22c4393d)
(br 82
(k 8 44 0x1592de09727d5332caf8991121943586f3121f4239370e72cc6342d1575cc314348da1bf3cca7b061c92dd9109b91d2a643c3798916a65d595dc53cafafe30a5a4af34e3122bec28f362c1415a5c100225c168b526a3c8b48c5b0aca9b21722bc4098b18c27639c7a9b2ad96e2d926794e89a732a7e4009893662cea78c6af6184d59912fe11c4b8a9a66214c589111a0ac388b98f30f354c238b90e2629371324d4bb87d61c2d23ccbb81118a56cd92f453c7f0d958c564f91571e67d9cd0f917a3cc599533161e6319353d21fcac8890fa56cb396358416e4b8632b63cd4705795726e74aea0cb3a57d0b54f445887)
(br 67
(k 7 38 0x254b715913b564b55a4f90e9314878e71691b43d44934e698b7b562b2354e8941356c28be9931e662c23cf52be66441941356115890b71eaba8228b724c4d46908611716e5d4f92e42766995b1f257c23b0e13ea9824ce2ad27d8634d517c1532d4f918a4c8878c525c1f25c8b216e4584f99608f16eb48f91d224c659671f64ec399ab04325c2f9572f43e423cbd5846344790f11765cb5ac619c17a3e4ac96134c8515d1ea2e5470f61fcbb881)
(br 186
(k 7 35 0xc52b63a47a91243c5ccaf153112c59ab34e31a564b312e17224ccb1856841859115918b21e9c9322d65659711d34ab787d04b9e69a8e998d17f21e5aace13e298ea829a9e61cb71590be2f43c857afa69c8e98764c0e92dc4c8cb224a998d12eb18ce8b555c55c2cd4151c2d25c90a1d23a839d695845645658557451c599612de4d55b0b495e2e59934c4e4fb0f55dc2d47b1991fc9b881)
(br 69
(k 7 40 0x1852dcf556c23cf926a314b99872be12c8b84709e124244ae9663fe1d4d08f30c23e88d31a1328e83f0b31b439c9705b91e2983cc74afa7bc4c9a723a5643e93b12e5c8ad96b276b39411f61e62e41f4b565c3142d4f527c50426a5e93e59c4a8fb64c1e63e4bd1722f84f8f512a6541f91d2d625c5c8c60f912e5b87d9661a42cc9eb42c8825cf522eb184b92610f3d48509a96656cac98521e2145cac21e6a39a61fc4087b)
(br 190
(k 8 32 0xac8d50b54e4f938239c5996f0b954cc28c28f96ac3a55909f64c4d4750b51b4b39a609f5a4f30f96441b48788789cb1a599833264dca98511e64d416e6a9f24b89c81fb5e3d57309c8f5106698cb13e4d4ca869332ce85a93d30a16612aae9852dc354f31260b34e4f91061f24f97b2e66449ab160da43d610af26a584ec9c1266794ce9991e65645a82292e59c2e8aca3a19c5b9370a262862845d692d45c9c71575ccbd98334e59cc78752a656c9b91d3224ec9ab2e19d39c32cb51ec2ccac8b520415327a7a8cb27664c5a95b2c255c62ad226aae8698b72b6584b31025ec368e90ce1ec498292f45743547395ebb86355723a2ccfb0d327653cce9672b2314d387b0ce474c297732210cb09d12a645cc98fb26a2ba4093958ca387f)
(br 187
(k 8 41 0x9b98b36426aacb1e64c4d5910d96643c85bd9147454da328e26e3cd7f1575ec45c87ab60799aa62c8b8bd23a2bcd915332cc9b12137272ac95f3c26448791726ac283c8a9a1e57d871536545ccc4a0b3565a58d05baba51c9a85b4ec147244e715d1ce244af2b6b088b90f59c2bcb48ae9355642bd9931a64cc59950e75842053b0ba2c2a38b4a3a2764e42385d31e51cca9355fcb398a28e4ed971590d9584b9169172ac8af31e1c4239e10ba6c9473a21dc9a98912e6bcda9d33222dcca8b5147474c69cb27656c2d87f2ae2447a98705665c6f06ecc195e6aa7a1063d4f91352ae51cfb1b52c26647a91a2be43d63)
(br 92
(k 8 40 0x1a6ad8afa8212eef86516120c585b326e1e6148c78e76fc4f41b86f1264a8da8b093d25d8b0c5282cd86c93927a4d56b11d1d42f4578c21a62985b0691ec1e61ed6924467c2487b1a64f57f0fa0d234cfb0664f534c8913d59cde87d88939a6342997311d5ac9aaae2b60f6a097b07e1d4e098713d664d596f26e1843e8b48d33ccb38531126f5930d91a618534c972b661cd5a9e199584a790f2b6c18afa660bf9a69e96f1574dc9cab22b22b6a798b2ae4dcbf96b0fa69c3a8fb65c55c634c495723a699bf0cb14cacaa617a26a4f83791e56425c9332e0b6b3873a6e1d42bc7b1354f434d5b0c22b2a787d0a63187a9331412dcac9f202d21e5842e96732c7f09517a3643d4f9196b18c59572b2734448fb34a2bc1694f2fe5ec3b87f34e7c49b8c52c65bc7c91d2d45848ea8e2b261499)
(br 66
(k 7 33 0x31e3e43a9b52d616cd593335e53cab9472b20cb1a63a4b328e504ca98f26423cd328e664a0ade23a37837af617aab9b321e17a738a78fe7644a8551f61ecb70c4ab6d388eac21592cd830d32be3a45e9472c22c2c79a32e6166c185b8fe6543a5595fc1ea598f324c3d4811613165fc5304a9669b85e99d31a6f4e6b2665cb187d95e1844693d)
(br 201
(k 7 31 0x3689f1f22051d26a9d9416347c8739e64ccb306aab2d086c8f613534d9939a4f443c6993562c23c488f912ecb8b3b5613ecd81f24f85339a4f4c591e2d887a6e31aab84dcb31ceb9832c34cd5564af18d0fc56ca0b0e1b23f83ccad879a82b497a332d38c6af617a30a578973ba624e88c530e63ce693d3166ac3557310f14cbd9a134e6649b97f68c7d82f47d84c8d92cc449670a66990f58417ac296151c2f47c8fb22e20563)
(br 87
(k 9 29 0x4e4a087ab1a3156f33218d6904f9b24b84b8892341aa6c91e1d42d26590202e418798ab96e7d8a38ae9f658c51c8308e1d29c9572f43e4aebb21f66747b09517a9e83985b9b2738564d36cc3144a92612e878b79b331e6547c96b06917f574b7a8e28ec39d911a3d46353d15943ca08e193e28e5e879922266478fb1125987c9854d453c2dc8f35e634574c513b5fc57d3d27a354c89dd2deb498536e2dca7ad616687935266282cb8c2b8e14f1664ec7d9855a58f04498d2662d56955c35eb4989282b9831557664505630931aa1f29a88e14153c5058d27a644488b32760deab9330fa6659528ec58ae95915968419c4715965c2cc7112223c5758d0f953c2cc930ca1045647d0f92dc2cd3515955c2ccbd159654b18fb0b33d4990d30699f2da8410fa51c124bd16b6243649906a88a3188926a4f4879591966148e963584504b78bd1f212c65c9932217ac488d1122dc6958708e3ec565990e72b29d86a8c629e8e8b0a6a58c9eb061cf1f45651d2664f41f87b32a61cb794f12265cec85b0861b4349e51ea68cdd9571f29b8364cb17a24c7f)
(br 203
(k 6 22 0x574f50fa4f45a58b0f9634d39850d50c22f8a38d26548e89706122e27ccb10f14c43c7b19d2049b9993065ec9a991)
(br 176
(k 6 24 0x2ba59ad21a4a98991955747d51da108255cd38cb0aa6c85b29e4d42dc6c98919620c5eab668c6a57b0b3966574e686360c365ab0b717a56c349531ec32c7f2b24f42b269a1e3e4c2963)
(br 163
(k 5 15 0x15d23a69cc39d90fe2f4659352a6654d92b66147a96b)
(br 204
(k 7 28 0xac95d3159d62d5d2664dc54cc515d5fc9a87a92e3e42d2aeb1a1f2cd8aeb0e6c88eb2a0b31eab48cb63c2cc48ab60f93649a94118a1449b87f23a204950d312439cfb0d555c43c998a0b0e6444a99d1f23d5830d912e2d82648f12a32c7d8d09aa5ac4b8c611d34c629062aebd87ab46122315390d358c4ed3d)
(br 177
(k 5 24 0xd3675690f556c17d732be54c468832f61a41f98d0fe204c193312618cd793d21e1b45bc2f50f32c219a7)
(br 68
(k 8 42 0x951f28b96b2761b27c8de5ec79815ab62de4ed8706f074238710d96d4565d113d654c283651717c34d5f0fb10c3e4630aa12a9a8410d250426a7d82f9ea5e85b89117a17a6c84532222e7c8ba17a2ba5ba9e02b2cc6d1852342cd1d07e16c2cc7d8fe0f323a6a8d932c16e4a9170fa3e43f9ab30a2342193b26e60c3e57368c32c878450be3ec7b0adb0a4f47947d18f475a703f96643c659022ba32c6a9591a34749910f11e25c7c91d1962ba3caa61a617c144910fa2d21488d0ca6d4af9851023e4ac8790b71bc09e5b8a617a3f87daf61968e87a8b617ac18878d60da9e87b26e4f8244d316a47483)
(k 9 40 0x54ce72cc799351416245e9415fcb3272cf83b0ee31ad99330d63ec3193e0e754c930b321e9e8ad9594dc3e5a30f953c1f86995b14c565571572b213b23a6c9663144dce70f92f43d461082764a0874a9e3ecb70699223d48d13b2de6847c95b27a54c81074ab63e49b87927a122629061351264cc168811d2564b332c0910d33e55936487869aa624c208d0a3a1aa3486c8b532c34c5b0d368c308b5aae53c4694126ac886587396e43c7b0a99963f832d5d07c9666990f6ac39ca09bf07c93e77d5911a2de5b87f1f62d2ab93527a43cd59a329ec784982dc6349f126699f2cd86288b85996e6c90f14f2a67386117a24c97153069ab69cb4e16f2724793d03c8b70b516ee18933e4ae86d0d22ae45d6b0378738b727a9d9a6322b59412cc3388126616763c33aa608f34d0f0b331eec9735a43647b3a24d4d5b162e614139e4ecb312e1a6999bf07e1a629879ab21ce3388e8f268ca785b2ae1172ae56c329f225c355590ce5bad21f24689d93923ac887b1573ec3f8cb34e4dce097f3564d49eb2a057c379a6598e909217cbf87918a56499869b56ae84b9e653cab8e78f52d47c89eb5e3ec3f94131e474ca93209dad23ecec8470c62d4e88691f267c8788332a62caf88eaa616c7a9b24f49a9a334e56ca7b062de356658991aa4cccd93931e2b69b8f934e2443e55f0b31149e9ff2ae3ecc6af608796656c8b87b1cf2dc2dc65b467a87a9411694e58d13b17a7485a55329e55d8f0d3153504f91f64f4ac9356140de3d4798e92cc7c85307e16a1585a88e16c27a11cb325c34c6139a1fc8e8798e926a5e8bf825cd556cb70c2abad59330799a65a487a9e17f5a5af1532822a67993d63c56cc2ba21ea6344886f3b25fc9e97b3161fca798f32a4cc8e9af18a4c8a78b9abad2854cc7966d981e65a4b3365830368f927ab49853166cc87b464dc27ab49853ed87)))))))))))))))))))))))))))))))))))
(br 102
(br 96
(k 7 37 0xbc97b162244ab1f62dc2449333e224f29a310e1a4af9570499f65c9da272a785eb622b4688bcad21f657c1da9d95f34d670539563d47d8d162c2ad5d0d3172b58628fb26c28cb31a335456462d995c4344a9aee11a27ca10ed0ca3447d97128e5746295230c9b85086d33cb08af)
(br 82
(k 9 37 0x58c1fcf30b719cab8fb11626c628598790f314c4593e3566355f0b71e643d870a98be19cab89b2be2cc9d9372fe2a445ab61410d6768c522e0ecd58ab21e56c7d87f25c2045497e1a23ec344cb1e65785dd3913e104589912c2504c28791f62ec878bf5d47a5049b513e61c5d8931e62bc32d5915b584ba8b106a20c4589121e3445990a17e0fb4e4e11a226cad8799412a47132c799a72ea344459872f655cc19950826b4bb8bb8b256c3cd61176136c28baabe2fc389331841964f8baabe674688610e22bcc78b7306244319331562fcc38c329c3cc7d8b31963445f9c52767a4458a72f41fc2cccb0cb27c7d83f94e4ecd58c50f32bc505e509f26c3b55f17a1c45f8a951c4ec6c8ed0ca69c5395f2b66fc879e930e634bcada18a3ec7989f2b61e62995714e43c2b8559862ec690af17e3b44e4cb16e2a4458bb2b6724618a72242de599852be5dc5e99d2da2ac55d752c616e4d99b12e63c3650f2661a4c3b1628255cd68890f35843f9771f60ce6ad7f17f5ac62d8f18d60c1e6c28b36ccba87695218ab18658a92fc6356d0d2282c39332be2f4adace0d1664b19572ea50445ad214756ca0868ad2a78578851e6678658cc8be18e3f86593e63caf8bcb0e1f65789c91a1f64b87d9060daf283d922332b687d93602420d4717e1da448708bb62c29c4199e1da33c51caf30e798998bf18437aaca9e19e0a6638af29e51c8b17a19e31cc30d21c4a109d963384539693243ccb18671163ec205571391dc5389c8ae51c4b8b718643c639752da1a4ad941161224ad)
(br 79
(br 95
(k 4 7 0x18ec394138431c97152344698b3)
(br 180
(k 7 50 0xf3326764c19a33225ec439a53365bcc29c917a30e238a332a4cc8e86333a2ac306d998d2cac7818d675642cc6d15e05e96679af21b234c57b2e19634c610b71ac564c30d32d42047a8ab2a42ac448f50b35cccbafe1e64d8658af1ec365df0f55c454c698f52c41ecc50d933c34c54c93322764ce97508e5fcb08c532a30cacabe1a24587998e16e5d863ab61523e84b2ae15e648a7)
(k 9 45 0x21b2ea2bccf92e38420d5b0af0ac615710a6214284670f35ecb68bd8e11daaf87091a26e2597f2ae18c54c4ba8e2f41e45787d07e5b4ae8290c2234a38651c26fcab8850ee26cbf85314249867b1e2ea518ba9221c25a84b9672c43cd3b0f31463b4891670cb3cc3644b8b134a2255b089384c793761c28c6598612e26c1424099e4593305513731e5045199ec58518cf32421e314ab34c688344811991a22bcf31372244dca30962f45a8cf15914c3186c972282b685a8c38f2488a984734a25dad18756c5757f14143c574214af0baaf8e7ae21373cc931a136633cc9b161e64d9331623b23d5471915d4698c92cc2347988926e0a2488610961ac3487d10618c698650b618a8794f19e57c4dc679872bc22440afe11ab6859bc20b315679b1619e5644995f2ce5c432b9e3245e8b105b2e42441e4b926e1acc195d0fe4b88511655c4d8c72ea192a3ac21a219c358413ca26cb698335a2e4bf8b50d15ecb39712ae1f45895f29e5d44b93311651c3cc8931631c3d8c90f23d4ad040abe43cef8690be59cb09d937a53c6285913b3b2708b11a61943cd7f0816441e4912e219e9b99313755c998c70c21a6458c315f2ca76859aea1da4d82cc5c87698e2ac6ca725fc35876a6e59cb68210ba244a78caac25c46198319ead82e95a161364d16342ea638b39e60f33b49715e244458639863246996e09732c4d83d9e62045c83c8e131c568cf08362c34cb715e19e649521533843b4cb15319e1dc6887d1a65c4bf8871626ecbd9333663d4b32ec2cca7)))
(br 84
(k 8 27 0x4dc658c732e32e5389b1ea1965e8a09624cc2b663aea344505710c35a45a54f1162be798599970639634e4baab65a4799261a63647996e1da32ec2977106644b997f16660c61879b1e28c708bf0c64ec458fb2ac1e6638fb2ae5c4af94f17a2b49998f14e509ea4cc3d8a32ce2f4c39171f64ec6289b14e25c45a091e62dce88d13225d55d0d30b725c769771532cccc8a1276c585e8f30f3574bb98f2ae3d4a795e2b659456cb2a7623ab499215d2822fcba96616cab8691da68c998a71a622caf85587925ce18c515d2bead87a95a12ecb94f51c2725695718e4dcba8c51563242b47995e2dccf)
(br 80
(br 94
(k 2 1 0x7995d)
(br 167
(k 5 20 0x2b2b2a8226ce789328e1e4bd8b121e29cca97117259cb68971923ccc38ed)
(br 100
(k 6 38 0x11caf51c6193b04225cc791716218c4183515a1c4429660fc2d9570ba0c6cb8650c233cd390f14e164299670cf54c3658b1562e433d5b0bb61c76963)
(br 163
(k 5 20 0x1025cd71354a98931c32ac3189110a2e4448a72cc70c9719965c2cc8d0f362c164691da2aead8b1)
(br 184
(k 4 8 0x4dd5d2b6674d7ab255cad95d664d0985)
(k 9 43 0x798e118e1ec6a9370c71aa459671366793b09c3f83fae669c765af23a2ec3cc890636e43cc9b1ea0272bd5f13720c1fc8d2ce1641fc6d05d916a98911534cc8796619e3286387f29c3ccb188b15e4b8598f324c1fc878891e43cc26e408fb384690b30f525c7993b266bd80083149b8a6cc95f2ae3d4ad09daee139354f314e658598f31864ec658bb37226c9997b2fe58c2047a946558458d7ac62cc4497f0c62d4569830ee57c31cf50ce4ed5b0d91ea33c639335b4504638fb15e1a42a97b1e61266a87da7659cb68971365fcb18a762c5043856b1aa30c23843d532cc5e59b0af32cbd9a33b25b49d85d8ee3423c97f0cf2fc3b61e47ab32ad8678ca1ea3ccbf96d15e15e9d95616b354a71b31735accb8c314e744d29912da2fcbd9832be66d7715b754b38fb26607f6849715b58cf0b1a1263ccad8fb61c614ab8afaa6504b983e95a15e3c8204e11fc0feccb2a282d28a995630a5cd630cc99e328634cf68c33caf89bb4a794348af22454ca0b1615ebd97f2ce4cc2bc519bd2be20c7a94e2e66442e99d2824dd0f0c324c33d6d30e1663cccb63c24c684d52c42c6678b188b2666949d8792be43cc39b132a62cd598f15e20ca09c222456ccb12e29c148f31624282ccaf2768148e9d916f2d4ad85317e0f22bc8b11d224cf8ccb4e2d6b181e4ec95656c2999b60c33aac99f34ed08599c33422c8564ab196cb8c6840ac6b38b2b9a2b233c6a93611a22cfb1992b6bf8ee95b30a734db91d31a644b593b5ec1ea67aae0672cc931970f2d583ecd517e4b83f85939a53833d8d1f61e479917386564691392c422c469951e67a45798f3562c4a098a0b34e5330acb3255c53a0b36669cbd8c52661a4365a531a66ce697f162bb85653b079504adada2ae58cd09c32ce694eab161e6272adb0ec9843cd531a504bc93b09e214538b119631c5587f2b62fcb90810fb45ced))))))
(br 86
(k 7 32 0x2046a93b2667145c8acb1e5c4649791e61949b8790408fe3d4af13b55c2cc452be15e4984998618a4ecb8ab615e2ac48a8e0fb30a579162b24d87a92e29c116698fb2dc2047d0d528eb680e59931a6f45d95931c19e579572661fcc38b91121f54f1395d43ccd1)
(br 77
(k 8 30 0x45c354bf0c72bc8798731e32c628768d52b2b8816e7996631d7f0fb18eab86a8ed0ed224798f61e626e5787db262fcb19872a6498659623262d29d879aa66487a8689b23b4a0a8e17e2bc6388b22e3286384997e43d750f30fe4cc6a86a97e43c43ced1a255a822cc4b9530527243e9470cb63c3099f2b214c2e50f0f32727688d116644b88c316a2c4baaf21da18a578f31aacb86386acf326626e7d9930c67ccaf0ed43c43d5730621ccf97562c5dcbc88b3162bce48c90c22444197332e6fcc196b18a214bf8b715643cb494e1aa2147989119222cb899e15e3cc5f8cc94127260cae88561c57c8d0a22c44590f10e29ca985d2ea32cb88bb2ae33d6119d2be4dc6a8c916a344a397f2c64ec618bf067364b48b356c62d4f)
(br 83
(k 6 17 0x3ec7f1ea4dcac9661121e45892e0f26483d98a1a6b08b712212e5587a8c22763326aad218a2154f19935a60ca79a10a09a67a99e1666186a8fb1a62e4af)
(br 100
(k 6 26 0x5d946598610be54c7a8532245e86396a1aa31c970ca2e48785d9a623a2bc3d4b917eb49751792b27684b8d30f6ad8bb95b58c43d9715b27661834cb32c456c7aaae17ea78cf)
(br 87
(k 8 38 0xf31ea054d68b709a3845e8931b32cc1e624c3d5ac564b086b1ea77cab9371a62e45b8c528c5889bae22824dd912ea58c932ea4cccb9ad21e5cc6185f0ca234589c12e20a45e9571c2bd8319615b40beb19b31e655d8b1410b31ed7f08b95658d5d0c50b962d4f16919e1e453c972e64dc109b311a348468cf1842d6c58b59661e4b996d2ea55c5895d08e1c44689b9c230c890679c2458ac8cb0fb2e47f16b117384bf0b31ea4dc6ccf31f6bb87a90a112688a09772ae1aab498529e1c2678b10d522c2e4d310a5d468abe14f2c270cc69cf18a60c35a8212ccc863326384bb93361c172ac9b311a654b698d322184ae9832c60fc8b88933a21c458770fe65c5f8c30d33849b97716e344429571621ac55a760a32ba35ab095707670cd916e21cb99b32e2594468653321e66286a8e22fc3585198e21468c8b32e18458879aea53c55a8e1ea2acab93b12e24cbb)
(br 195
(k 7 25 0xbf1a63ec5eb422b69cade1f6e685f9161f6cf8a993b354cb8a0ad6199574ad973694b68c529e3449984b8fb09732c43ad21ea43c7dabe1665aca096d36a4cc53d6915d3657f1412ba5a5710d316e53d8f07a92e2ccb49d918a2e2bbaea2ce0972f4fb16eb083b46b1c2c59370fb1752ccf3)
(br 85
(k 7 28 0x3656f0ed1f656cb91763145a862a6e11a239731c21e6488b10d24ec388b497e51c629da5dcb68b12ba584c197317662cd29373223ecbf9672825a5751a208d1fc7a93737a24c234fb17a1a45a87d18a2c43895b3b24ec70824cd15d45f9660672fc630c70ed1fc5a4bf22c43c598b530c3ec5b8c29da0fe798b12fe65cc68c52a6c7824cf31f643c83045cd325c5fa9e10a3546c8a30c22ecb489708b2fccf)
(br 188
(k 8 30 0x1b2ccab62f4cd9651e61413b4b71a615b3b5530f360c998adad609731d470e20ed196172c292e2cd750c20af9da4749986134a5841f972458b2ada11aac88b8ada1e628ac8b30fb25cba9c92fc16259b661b22cc34d5b2d65b4d99472b26dcd097f36a18caf97567458cc2ae21e609a1dcc71a65a82727695f25c57cf31622cc3199b2e64ccc88b52e23843097f3665acacaee1e62c66cad21a616a3b4b72b2314af99363c21e4bb2e30c1724b9571c2314cf)
(br 184
(k 7 27 0x504c58fb3925c8bb3066ccb09a12661c45bcf30b31f64dcbf1612f456c6116a166b99631172c46656d09997234cc510f63c1665e9a32da16c999570f62045f9632f6147345771625ccad8d516a5b8c3069b32ae85199e0f350569)
(k 9 31 0xad8972d62d4999370975dc2dced0baa72bd8b7ace1842cdb132e392c8876b4a5b434d411410c73cd691412ee6c8878c89da634b69411c23ed630930d33d5570699721667087aad2588565731a20ae565752821a6b48ac8ed3cc43d9715b69ce1b261a62dc5647daee3cc68b1e12231445d671daa78599412d63843848b1a66b47a95b51c0fe372ba9931f63846a8852cc5748b1a653cab95b2d218cb59630d51c25890f584594564971c26783f8599ea3841aa7a87f172ad97b29e314b198331e25c54ced0f3584344d90ed15b2c2345633222cc7d93b5dc34cc306c97e5d46299e1aa9b86c8e11da4ecbb28c21e499630cb28c5f8c195b35657c9b9c22d21fd9110f6cc34c49afe28225da71635dc43c5bb1e1663ec798b1b66b08699411b2d087daae1b2a38ed0588f618c409770ca2cd750f31612ccba99e19ecb84ba9ec28688b30f225c17cc70e165c2cd7f1f655c9b8ca8f35d433daf03c972c2859b663b45d5770ed31e33c5bada2be498a7a8e6449db160e4b22c98a999e614768c2ab674cec83f99d2c656c678f531abb84bb860b717e314fb1e6c18ad8acb2218cd0995076354e18d3172614e495d7043cc6785998e6184dca366c51c709836cc4987d8f312633c879471a6126c7ae61b22ee5049132632c4995b1413d43d50f1da66cab9635ac315971770c72fc651e531a1a13856f0f325c55ced1ea1b4adace08b1f64b8384fb2cc7a9a3306282b1859a760c71fcf31416757b06994631c878f50b35746958f1931a6c89a306760ccb85b1760cebb87dac63b4ab865336bf8ac8b330a56c698cf0ca59cd99572c2ba85c8b79665d4688b0aee3549d8fb28e5fd8b03fb3a2e4d98c319e43cad8bf5a41fc9d84b9da56c7a9935b599)))))))))))))))
(br 84
(br 96
(k 9 48 0x24c518538ba8ba97a17a475651722ae9e9352e22ae4d48e9a927aa385c8bd5f5b929d471562dccd9e92666743a8293465acf296f40a67c429352c65c45caf21da4d4b297559c7455d17528e5e55b3d4d30fe2765f85591a1da4b8b2a6e2c47d8234931da7487b0f518e1ea338530ea5bcae8b8af211e3498708f58c4f5912f61d2b995b03a04b18e698beabeb387a94618eb584786925c3f8bf2ee1ec688a711a6582ac539711a23a4ed2d2628638bd106344b287126e3ec248651564d84286f17a53c258b73a2172ba9c918a4d4cf0559ea54c6589caba1947c93d26e5dc4b8c718a0f45f88d1364c8498731393d4950c7272574a113519e578c095d2b65d4bc96510660c9d8a32ee5a4c78c294e2ec318972be1ecbd87f12a314388fb2d624c9b89b17e2847c8af0d2264b31371da18e6889530c33a3b5390934ec3f84bb92172bd8c32ea4dcb98234cb4d44589f17619e4d8b706d0c6734bd0bd1943893d1f21a4308ab1ea3eca389912a3445794a1a657423d6915e1fc4d8bf2ee4dcbd8f91423ec5991d12a64827cd30d329c8788b3924f41497b0fe5cc3a8bb12e3144d9371f22bc3287b11a4ec648fb17e284658c323a2ccad)
(br 69
(k 8 38 0x2ac2244b85e8f52dc2d416c5f9721f42e8e11461cc2991e3141c2a993e1ea2e425c772ac9e95b0ba254418591c26648b9872665a4a09123b40658124445c64cf95ac25d9708f13e214b988729c38419cbf17c22e7c9762721c2ad95a2d2878d115b21e45c708a731e51cc98bf096314b30f911d10f2cd693240ab25d5314e63c345812c42824f47090a3cc2446297a2cc558b119212ccf34c3247b0599d240862a6e1633a4a094215643c7489330c2e49b1cd294218af)
(br 70
(k 9 49 0x172478af2c653d392664749e89505790eb48970bf4ec4183b9e63e4b916f1dcfa88534e5ecd586106a594689d10f52d44887cb0e12c339832e61d44c9d917e4ec4196e09ca6a2dcd317e4f813d33ce14e4ad0fe1392e49d93532a674998b71321646898719612cbd87f0da2bc5f93d29c2d48785a99e3845f96616e56cb18e110653c5684317e2cce88cf15e6449a91251c5c4a98b8a8e4d448aba1d22d42e8e10853e4598a097e0caa387f27a61c398b7132244a307097e45ccb9472ce3e44b88f1e658816e384b932c7b0b919ebb89c8659d24085b8f31f24ec8e8b128e33c409560392824f56b16e4d4bb065a725087a8f306b25cbb8ad14e2845d91d1f21a44896527651cbd0f327a3847a95b0da6545199d2a61724f8c5a7624416e699061c25d87f0a99571062bcb929c54d5f15b4742e41e97a57434cb10d32b427d471021ec508b324c43c558e92ba6184e56f2ba29cfb16f19e384a509e92e7b49a94129e76937)
(br 186
(k 7 40 0x2ba68a7254cce97928e28c8b8a70ea67c9a8c31322c47d95710a504628e9165474314c711d664768d104898e3d46597d0d230ccf8d123a5a55b32217a5f4c2aba26a23aad8f96342722aeb292e504ad0531f25d85784797a55ccf0cf1da3e4c909c9ea2ac7c9666987697e1da9b868aee2043d8a5)
(br 86
(k 6 47 0x6798f1221cc9e85d10e4cc419ab1321b45f8a11f6744cd9af26a53cbe8c34e4768972762f49b87913932c3b4b70d361c43c7aace16ac885e95e7243b4930321ea4497118a3cc649471021947c8d1)
(br 118
(k 4 8 0x2fa6394a57c5d8932827b4102638b717220d5b)
(br 68
(k 8 38 0x2ba5955d2fa4f45cad22e2c48748fe07a2f4870d9164504913a24d434c1b4f556c5ac799b36443a5ab03691e5987a8d91bc102a995728228c9e87b2c66242cc8726a2145c9760da5c4438b930a2e85c45b9a63c85f4cb5dc54c5a4c48d915e5c4c99ea56c9e8811f6558879361b24a8364b930c3cca0a6e29c2ba9c94127a4dc5c99e27a08abe9f215d364bf13b1b2708709892fa2bc398a72ee0746196526e3ecd788131e3e49e9390722e4799d5282cc87a870a7a688ae94133a1e67b47b4f5664ad95736a8e87a8ce91d3649e9d126a6246f57d332ca887a0d27a5f4709992942bac4867a1e50947)
(br 82
(k 7 34 0xcf5f412a9e98e9c9791b223aa08c090a13331a6c8f513d5f56912e9e89339a2bc8e8870d662c3787f12a60c9b9731ea54c830299964f8658749b25e87da763cc43c57879a3aa782d4c72c417a2183e98e3d49d89f2fa4d8690b905ca3a3ccd91f6c38276c69961e6638cf2fa628588cf14131cbf0d90c75f48e9560cc9727498606d2f4f9169324a38d1)
(br 104
(k 6 28 0x11e34cc72cc878b7192326798c515d6445758b14e1e65c858aae63c3cd691362fc6187092a27c3294f2c64cc9a9411762bc3cccf)
(br 103
(k 7 22 0x17a54d5d172b198d23a1c29e89aafa0cb23a6c96e1b21029c9421a66185ac5048f284c706b2fa474f30950f34e4be8aba7acc8574749a62e4b307d1021d2428bd1e65786c9922829b89a94131a47454d710fe30cb29372fa3254f0cb8c90a6594d32c6628a08d923a4dc6395611d15e7493609babaab8911f22d4c08c529e4f4a7)
(br 87
(k 7 43 0x17a4747995f30e1e43b8952f65fc5a57d0f51943a55d169324b98bb0f329e3d85c8ea192c8836b321fc3d5710f51f29e84b0f912e53c8114e1564c8a116226c8783e8c532c364b78950de1ad7714f60c55cbe8c91ea604b88a72ee27d02b260b91926993530e5cc4c8cb5ac3a4bf0e9214364c315d4dc638e117709b9b23d55d2cc162604bbaba50547)
(br 91
(k 7 37 0x4e49a89734c63aae3244d459aba11d23d4f30612e9d86390e0f56045190f2f24ecab0c951c1663e4be94739a074d59d930a2f4f559453cae9263ec1d43e9e61f6408b48d92ba2045a8ada1ec387c8fe1b21547b26e1d23c8b487992ea0869b1a1a6588574d927a428474f566434c4b95b0f64f8658d319c32c878c75dc34c43d4f2d62e47c9410f6b88598879d2664a10c91f22ccc30b929c3cc4b8539663a49510f2ec214bf)
(k 9 44 0x21e272ada3a34cb186cad2174359d110f60434d7d0e166cc8899ae227a9a8fb31c1c263abe166348708ce1c245c830fb4dc34ce90c925c4d4699621812cc3a55d6ac2c45f4ab24427aad9a71321ac3d44b9564d49b95f0748f2599261562ccb18d93221a4c48670c932ca10bf99f2fa9c85d27a5c4b48e91061949a8cc95b4dc1e8fb61423a3d8ab1f65c86493604f55b34cb79970d22045d97710a3ec8e9331561fcc89372c6708e91424385989710e61845ce15045fd3b0b315b0c728c428b13225ccd59b13c632cda98b2a65bc489932666985f1062044d87b0ce18cbd8fb2ee505470d93e434c31cb31021948786910a27a7c84a9561a6589330b930c365691363244b9372fc3ec364e921e6286c88e89734c7ca9e0b79f66c8d31565f443cf528e324bd17d17a79853c7c8fb25d8f0d316a3d42fcbd23a5745885912631c59cb48c932cb988521e54c1d23e4559bd1066ecca9a937e1d4cf870aa618a4884c91d2ae74ca317a2be51cf5272698698f531c3a4b10962baa784799243c154364ab25c40ab61ac1e49b0d91763e47b0c730c5fc3c8fe0f2509371724f817e4b9b20aa1ea384d30e61fc7c93d27202cd38793664f90f166634488bb28228e2ac8796228eaf8a989724c2f4588e121c34c5a4975c42fc43cb91bc2f48789728e31440977142be86987c93ec788e88121e4f465ad609736487b1613e43d7f09726c9b85c9e6c38384c993b1062eca08878fa5982ccf55a451c9e9f22143f9371375dc4f8811422f4368c526a2fca7)))))))))))))
(br 118
(br 121
(k 2 1 0x4f4a5)
(br 198
(k 7 45 0xdad195325c428bc94a35a5d5773a21165898e29c31cb71a32eabd9b51af4dc2a852b8e1c2488631064cc6b57d0ce1a4749c31a61a638e529952eeaf8709866c4df9a515b16e2c4d68ab17e6a49a9c3146dc9830ab94abf8bbb221a66941b579624c7834d6567456d811936acc59411f661c9d94f)
(br 197
(k 7 43 0x1791469aaca9e99d16f4e4344a70d1172c78ce91a774feaae6c44cc7b1655cc2e4bb10661c588e926e43c1cc6bd3954c30ea393b5ec272bcb46372b1873a9e15a27c3591260c3a4ba8c72a6b885c9852f25d4c99535b42e47d9366087d14228e5289eace1824f4a994757c1a69c8748b214abaafa272bb89a992254a09891022ee43ce1)
(br 167
(k 8 55 0x1532fa314ac9351122fc564b79e321ce28acb722342a8b7b4a6ece388baae26ab88479327f445d6312e1fcc13a611e314b90b92dc45dab15326c2e2aca8e2b2605851393d424c9a9421355656d0c0ab2688698bf02674c6285511a344d38912da2943589b14243cc30d32de73cd587b1427247a96d10a4ccc796330a6dc44afe069a726088513615932d6f6a45d473af62ea9b9950bd60c5f49b98310a74ca70ae17f2c6608d11395bcc797130a3d4e98a10d12e4ca98326e1fc4d9563363e8ab93559c5f42ae36a724dcb1b22182604b89b93065f4bd93714259c68b0e302b285e99235ec48811c25043b895)
(br 179
(k 7 47 0xd293313b5cc5c89d98625c6cd631bf2b411c4513b6acdb863ba614ae08f5372314bab0243c3a4abae27143489eafa5e427cb713b6b45f49d8da98e3ed651332aec78bcb622c4412ac8990f653887ada27ac98acaee1645d4bd3ae66cc385d55764456cc99352c671418942324b593711260caf953)
(br 195
(k 7 32 0x10f5e4f5314cb56c32d5f30434cdf9122be5382f2a99826bd8f0b967c4cd730b95ac56da50e91fc4e4b5af61a6bf86596e272dc8a11f62e65d4999c351c2ca2e58175432d6313d5c443c5710f624724baada2547088128234464937)
(br 112
(k 6 40 0x6f1b454dad27a624588bf1325ec5d9330526388d092674489d50aa1fc538670a54dcf698308a13e7b41e9373be55d6517263c7488315a57c314250b96946993b3563ec61941)
(br 160
(k 2 2 0x2acce9ad)
(br 82
(k 9 61 0x196c0936ad9961941c8812ee70cdf9c53fa71c54d7d26621eb99e91332141e55727a0432159d0c51c4348be8bd1f466c87b2e2a65885c8be996bd83048f4dc3d46f1933ec0ddab1d219c1966397623539159176488998c520c23c5695b3261f44086f1622ec3b93d22c2728795618c31ca31592f22b6705532e61c4378fb3565ec9b89134e5fc468b10c620c348f5116b78d68bd8c539d8f13d1c531cbc95f0d216c3b88b0c663c551990830de9e85951c2047f0428738da65a762ea1264ccbf8a31d26ac9d88d0fe3ec9ea721dc2d8b93d26744186328e1a43390f17a5f85f9932ee5385d442b325b81cc6597f27a7a4188b72f6ac96f34407931c31c5917a1ac5c9821dca38872fe1cc0f2638bd28c11c9993616c2b83c90217e3187f0c12443148b11a63c28c738ce18a348bb14e1825b8d127c2d64dcd12fac186393d2f20cc3f8572fe244418631022aca991731e1a49d8ba9a21bc7dac604897a63b2a0621647d8710de1fcce90f2fe2dc458bd2de0347a97d2a67a585013e3a4cb1b53916218c0d23a4ab9966b4a31590c44085b2f62345d8ad0c1031d39132104468da65af22667d8ba92e6547554716f614565e90cb1f43bb22196244ce8fb0ce58d89055996618a99815b44f4428bd28444895)
(br 64
(k 5 24 0x62b3e6596f26e57cce9c32665f42c4a317758c749ab10660c9d98f0ce2fc2a9910d23ec4a8a7)
(br 74
(k 2 1 0xbc8e9)
(br 196
(k 4 6 0x56d5322cb18639a66e49b99d)
(br 200
(k 6 29 0x382564488a71ea01ace8e916f2345f4690e926cf4826c63ab26898307a98eb58beaf20fb07a4caca17ebd9b126e3daba89c89c9ea5944d8973065cc9d88d17e57d530d16a4c10c32843b87d30a5b4b88c9)
(br 62
(k 5 25 0x2ea4b99f39e2ea3688316e26cdc9a507b4dc338e93065dce19632fe5ec5c836b02ad8891f66ac53855)
(br 190
(k 7 30 0x31cba9bd3062ded0b326b4e095b13d604bb83927617a5685e89758c58832c6299d0deac8fb2ac20ce19f72de1a6f29a333e5fc5659d266225470890ab18eac946272b581d49caea2e5533621535d49b98f362685148b109a164d297317a67571091172684bb94e1d22b64496526c32ca1304305792da614648f5)
(br 80
(k 3 6 0xda5ec9999630c5e8b7)
(br 77
(k 6 48 0x1ea57cc13366144cd732c614ce381d15a3149d9351a20f22c99d15628c2b85d1760e64699518610e3487516e65cc78a732c3157f0f54dc2e4890c61dc4185b0de1ac4586392e19c4890f1f60f625c449ce182588c9)
(br 100
(k 2 1 0x51cf5)
(br 83
(k 6 28 0x3144886311a5fc4286f1561743b98332a0b2c28c0a8e0ab564a993b10668832c55b3254dcb13b28e5dc329bf27ab6863af61eab88b717e276438bb0853ec2b8691714dc3d8b9)
(br 59
(k 4 12 0xbe63865aee4b8871125fc2a9173564dc7489f)
(br 191
(k 8 45 0x15a5c8bd40e6d42b8690c65bc619bd31e4ecd18608ca0c42e98308e17e344a313b2aee49953620d239d7917332670ce087b0ca5ac9cb3e18ebd94711a3ec7482f4c71b469c74ae21cebb8638fb1fc2dc688b21725d8ba9634cc31d5f0ce1ea1b41ccad2e29b83a4738931724786f37e7144d5a51a26c4de8b8b921e4d68650c1704ca8ad1ea5e4c782653957c33873a6e13d57da30fe0a3302c9a8e1a6998bb1473ecc193e05cb5e3a47daea4dc8913b0f54e4a39733623145f9371865ec5c8fb0f660c9995605caea88c3199340a1bc169b136a4ec2a9170ce63cc18a33561fccaa724f4b88fb15651ce087dade2ec3d9c92c451c6e5815b413ecc8c71d22e585)
(br 97
(k 4 8 0x3447493908f38e658c51564ec5f84d)
(br 184
(k 6 25 0x19d614c986d2f657c735a92ee68c51c1e9c1604328ce88522428cbb1f67f4e19e53066b4b18368e94f41d5531625e4b68bd)
(k 9 41 0x1e4738b91a61724ccc717233e7d86290e3d49f1595e417e4c9962011a24fb526c426a5cb7a4ec1c824d0f266558abb7e1961374e57363c32cad97936234c830ab2ae2384f8d20c712269b8221e26655aee16e21e4dcd39b531e3ece99bf27a4fb4618e3445f8629964cd7b10f3a431c4c869b1e2fc7d94613316e28cb998e4dc369b55ac43c698cb18c39c698cb2ec56c9e89e9372655f18127a3ecd895f26618c2c9772cab68d19931ad0d2b98b72d61225d862b962aec79771f64cc9b8e91352765e4a31395ec5e4bbbfa714d89651755b56f0d3196114188d11d21ac67d4710f5ccc78ba93e2ea999b12da234af8bf54c1967a93d0a2124b59371462da488d12f4314344c98310ca6f49a95f17e28c4596f0f66c4bc9723d58310f04d5644e53d0d627a3457734e5b4ab98f3622ecbd8fb1d22f443d532be60d630659723a4228690da18e559830bf58c51d5f0c64ecc78b1ade1c4269a90c72f42e5532da3ec9bb0a172134339b137212622c8717a3d43142f4d32de1ccbd9995e431c438bf58c32c6989128cc184384798e2a65e98f126b58638bd2f2bb8ba9852ee54d6d1991850a65e47a9b15d53708f1f6314bb97619634cbc89117aaf85c842569821464d411eada721fc3593d05957c3ec4993335657da304290e1e4390b7982b18c29764ec3d4bd0bd13e43cab0c71352b29c97530a154388fb5dc5bc6388f11c5e4baaa61a654c690f565411e698b918a5bc910468c532c7d8e90d251d7b10f302594c29772a6b682b4b909f54c83306172122628489a6c78438c61725f8748da4dc971352722da5593b31e1fc10ecca8e7a42b85d17e68c329c311a25c568dc97a57cca9b53626b4c29e527a60cbd8fb26e2e4890b985caf26544ec970aa7b4cba052c670cda8fb16e2ac3f93311a2b4519b93020b4d898f35655c9ea72224c189caf6344e494730a5b4b1))))))))))))))))))))))))
(br 82
(br 86
(k 8 51 0x2be22e349531f66385f0bd3a27748b3220f67a877136234d5858a1e17e508b74e45ac6790f0ee16c998bf1562345b85d14226c7d91e15331cdf97b17657cc79592ae7b4488fb2141a5cd23a0c11f674d394f431c458fb31e1dc5b9d32f60d2478de0c5176878ae2f2b69470cb2e4bf823c8317274c4d823cc117a4593e17e2ac99a9e15633c304bb60c31c608cf2bc08131c6d11a3d4488b163423c3150f15e24493063972c58304c561c26e5787f0ce7150089132231cd10bf97618a5d49995931c588fa15e11e2f433a1e4ccc29370965ac7a88d13e6442b85117e5e4589661962aca9a7617a315410a11ea2e58905798e4c89b88f384398a31e63e4b38c92c622461895)
(br 70
(k 7 43 0x6733c5b9ce4e4269d530a32c32c9732e6741a43695619e458b6aa61163d89c92a0d2308329360aa5d89bace2c43c9821964d4631391d21fcda9590f2bc8254e721e57839ac615c408b0b1a2d22c8a9946182b78ce8b5384194c30e71dc5bc74a822cc384f51e63e47d889)
(br 198
(k 7 31 0xb68614c71373645bd6d14e2da658850d92ac5f95e2e457c5d2a60f512a5bd3918a4586c9461164dcd10c2ada3d5630c0a7a708af8cd93736567169272ad8b69351f69d88e972738e130629c4a88b3564dc5f8e937e6bc5d891366654d09ad36a7647987aaa65f49eb0e1634ec9eac20b4a82c2baa9e8c515343cf48a71a24ecb398933a7e4618f33062144c83c8af5b4c39633163eca09cf30a5845fd6923a6445fb322c643c9caea2a63ecf9)
(br 112
(k 7 41 0x7046d2b643ce18f52de2fad69c14e443d371391e4998ac9ad25469c991392bec58831cf1425583e94e17ea9859b320fa4f4cb15737a43cf08a71765dc5898a16b4f56732a0dab08ceaf219c2d43e95f2fe62cd09a33a4449911f23ec9d9471a253cc394110a754648d9)
(br 177
(k 7 44 0x17d3da5d4bd4d4498a12ce53c2d8890e6174bf95f16a6043c85539a4eca08772f64cc3e98932a324e916931c2786f30e1068787db222ac5056d09c982658b69353d44ec8e9353442726790e21e2e53d0c12fc2825587d3462c4179932d64e44d8b93e43ed61)
(br 95
(k 8 57 0xe92be56cbd85538e754d588526e1bc208c532624428a72264e71063444e56107f1a4345690638993058509b9cea7868b0627a4f8812826242d85d0ee2dc27c6719e2f44dd0f06719ebc80a26098e3a48e98319e5089bace00ce608b14e43f8cf2c21557d0d253cc19cea98558e961c19e879360ce24c4ca7615332c6309f0bd31d6d0c70c257cb483d30a5f43d8810ee29c319d517a1944f89916e1a49d8ab1f65c82a6368b515e6594625c20c5c8e921e5d82f4cb5bc4f495186224648f9)
(br 93
(k 8 36 0x30a5a4608508fb4740041588b8435d4bd1352645e5ad0c117abf863a7a6242f46383c9962645c87d2d2c0812a4b9821e89c85eaea598878c61b25d45700b5391e4810d91855d4b50bea1e5fd6b13d09f3048506c9ce214ba8c15b423abaa820bd364a98ce09f3a56f13911d66443d693026cc9eb060b90de608d92da102338c733c13245cc118a43833c879d25a44386713225443c8118a2e48b08326633c31c998cf564c196e35a0aca3a6ca6e26a564c119219e9e95e1b22ea6788111d5b4a30d92a6314e39a114665c4f56d0fb5bcbf9af61c6ec5b96f2fe28c475a730e4ec5e9561cd0fb302b69b232d611ad0e927c2dd6d19e4d45596118a4f4baace0aa1723ecd92d2584b69861827c8a7)
(br 85
(k 9 41 0xc7ab25fce716d5847d8999362eaa79852b62da878f5062aa60a6cead22d23ed730e74ec7c85a8bd0c714cb70af1b29c8368cb13669cdd97f1e65cc3f9832763d57d17237a2d49c8b94f41b45a8ba2723ec3e54f1e42d4368d11bc664b78ccb1e22e578364c51e423c6f0fe18c348a33123e4649370e24f4970fb2243046c8f315e1ea9d8970c6224ca9ad0d11fcbe87934e6fc398712c24f49c9732f61b2639222724a8b68b71ce43c4a9ad17a5849c97d1f24f4319832cc5d4ad95329e1f6be8630dec3851d610a323ab49e327664c5c8f93063ec3199b12a1b24497332e4dc9e9392fac585b82f4c132c798c70f218e378c911753c388891f228c10d7515e428d99172b65fc54d470e25cc7d983312564ba8952fa5847c8c907f0e4564af5e45385851d0d95b49e8612de678578a3b0e4ecb78a318e6649e8631f2a088784c8d1272266478853043c8772de4ec8b0b4941364628f91f64ed6709b1f237e7998618e322688cb0852bc2e857b0e16cc49612e61fc7c89114e2dca088b2ce5bc379471465e47d93b1124382d46598e3e86091d0ac953364be93929e2a6679830cf2cc3cd6f0693ec488633124f4b38da73cea89c97a2541a88932a1f4618609723e4ce9e1072324a1)
(br 103
(k 9 41 0x1531ce0c632ab22dd009a73c63d40e93535a608f317a27226a74aea302b68b6ade3245b4d9060d754e46c9995a41975a5532bec58a70344c722cb308b5044488e92a2722e69e8a7162284599952da504088951a431c2d575204664b4840a722c49e87d3022dc5385d32a3cc6713d1754e46c89e8ce27ac88c0b1614c3082193627a878950b6214a096d32a6242e87d16a224a306f1162046396d10f2cc518d10811a4ba89b91218ec486719629c6495e1d218e6c8651621744a8a130221b54c4aa6a3425056913923a658531e65642a88132a324539992dabc8a9a724d44e5793a4578910ce664638a10c1564cea010e95ccf48551961ce8e8c1b4e2dc4f4b91693245d4f50ba2242b881166624538612da1f4304b51e6be89e89a8eda7a60ace051a726086c95312e72c4d96f196254318a1356734b68112f42d85714e2dc589671e6224f08c91721f4c49950ba55c8e94153c4e44f445982475610474c129e60cb48371362e42e9732ee184e698b35a254b68cb39c798d13141a24586722e11c098533c276c605670fa7544e57514623abc845979196ad85f5392b24756f0d93025d44a9995ac6f46395b1b2755770832bc2fa9ead2584449412da29c878b518a15cc3)
(br 83
(k 0 0 0x0)
(br 101
(k 9 40 0x31cb695323a4ec1b9a726a07398e2e44b98218eba93e063a7a3a4ad9a72f23142856d06e3244b8653045888e9b24ec8f07d0d943d8f0331723483c8ae30c27cba9662eaa086c8b53022f463ace18c23a4f45e9c331e608f334431c6c9021b239c670999b227ac0975162324b38890fa504bd90f27612e749396441e45b1756242d43055361c5d43056d1722845e9a130243d4f0c72dc61cba87918243ca095b1d2b797a3147493d0c167453cb4b0a26aa39e91855644f49ab82126588749362bebc8608a20e943d9316e18e3141e85b06e26c3b8650ae2dc418aa182b68672760bd37a5ccb694735a6649a982a985ab1e17a3483689a939382674c791d2f219ce727c2e58710f5bc54c5a966182b38609ea21e3186099222e618f30ba62444afa0d930c1f4c3ada344af05c9ea5041987908531c8793927a564628d128e5f45f4a39352765e42a93d1b4a313d13d23a638bd2da264d385ea6a6549d94704e14ccc86713327c2e84d0ae2245b9891021dc688b30b659cb787d28261c7983689f28c5786321c39c1b4d917547561)
(br 167
(k 5 23 0xb491d5845c87908665cab86d049a72be86c8a62d22e8632a659c518acade1fc6487d2b65047c8c3)
(br 68
(k 5 16 0x1ceb0a723cca986c97216c519d528e5d4458392fa21c508f90688b939d1d)
(br 190
(k 7 48 0x5e89a98254c6d2b213cf698a9c8e0a7a4742685d0fa35aad8b70b52043b98b1c15a447450b0a5dc74860906254e70b993d3054715927218acf85912e7f4c59692a61745e9a75d42dd830254c131c649532c4318332639a12f29c9662d2b68629e61d24e59113512a7a89cb1216a3049b0609cec79871855844e4692ce5bc39d3b1463e4338c3)
(br 173
(k 6 25 0x153564365610d94e4b493b1621169e873860a7a314d99db2a65e5991756241f5c30c1324748330ce1b2604b48572be6fcb3306166c38f92ce18ce796f14630c2cc83)
(br 194
(k 7 41 0x564b4a6eb4a8235ea989732a59cc78ccaf260cd585cbaa5dcfa8cc89a16431ded05d4d4174fb16d5bc3042ea1e2d45e8c0b4261c66cd185d57c7b4ccb3a0c66049912a6c825599624564b49166b454c6ca721820b72855907a254d5a7a2824e4b798728e6ccbf9ed1e64f4af93769c4e4505a32b2ba817a6c98eb08584e71a4604b098f16e43c3496927257c499ad266254c311d2727487a8c39f67c8b1)
(k 9 45 0x5b4474b6ad26c8b49a21472bd9534e7542f468ac23021c82f49c8b4ada1e98a1644f4532a630230236873a3a624d39912723449b94138a6d4ca93d35a584ea99b0c6cc89caea272272c99a119d3148b1392c44a8f90e08994f4d695f21e1949c81323ec8e9b263ada2f44a8ac8792fe704e197716a4e4b0ad21b2748b68e754c31468aea1372dd830f52c412a63ade3e4318a33045a44dd992ea1b22f4c1272146a9863b221d24593d1f24b8215990c705a474c10fa3cc2d860aea6249c8bd1163e4b917316d51cd69bd2ee4cc458fb2a64f42dcf361c54c598664d95043d53930e3cca39350d95847c9595e47d982364c784712a2442b8870a625cd384f21e21e458f50d957c9d85b2821743b86c96660c3187b10619c5886c98a2b2b798916d54cea8aca3a2a6c3862b2a3e47494218123a3d4d928232a61d692721f6304bd07f63c1f66392e16a3a48b0c51a24e49baea28c54c49b2e3e4799362ea5b45c8770b20ec408f934e66cb49a338a6542e9831ea65c2d8a112a15cce897322624c39412a626c9e96f1463487993d3240c09d2579ad3644f4f30df95e3cc670e91e43ec7492616d3ccc506c95e314798d22da504a10c12e44597521e6183ccd10f5364578f91f6102748691753143b822cb52e439c22d1d1d51b4550b09ce18ec9a8e2da4f4a10639162e8b689a8fb3643453d0ba26c3a5752723e4d688e9e63d59908b0fe0fa35a8e85d36479073abec389c8b49ce5bcaf87b54c2bc8798b39e54c498f30f261c5c98127a20ca38a316e326508f90ae5987499223a1b49527c30c5b4f32c254c2d2608b531d67)))))))))))))))))
(br 93
(br 184
(k 8 43 0x67ad227c8e8fb12e6a93716e134d396f06d3d4588bd3563e423c9b8971aaab82688d34e744d68f554c55d79192608ae95326ec187a8b489bab22e4c15d4644738cb1aa578b48f963427ad09810ce6b48e9a53325fc7d82915e55c9995d5dc55ca9ac630e43ccc8f930255d7b0609ea2347d8af284ca8574f52ac5a45b8f93065dc770bd22e354d09af2d23e4c50c110f2f29baca0b312e5bcc119645c4a8ab0ce6bcbf8c515334c3b98d19258c7c9ab2ca3ecbf0cb16a5387d90f19e3e43e9950864d83047d9ce5687c8ae9ea2e89b8b51f26888e87918a344e28bf2fe3e44693d16e2b54105a559304c30f531c4dcae9c22d243c810568c09ce608c534ab683ecc11866844f8b71f210c6286726a51961)
(br 81
(k 8 43 0xbd3465f53926e2fc5c91d18a4f487887b024cc5387d96e1dc498730fb31c3a4cb067174c48e116218231c3d9321863d473d571f24f47d8bf1c221c398b91621e56305526a5a86396363438561063aa64f4608a10c7254b306cac62f47c902272086b190a13d2fd7b1892a64d56d0bf18ebf84d4ac91d3649e8e121ec183d4c10e62dcbf85598e2f49f11a2b43843229c9b23e8b68b512a4d45e8b312e2dc7e4e95041b2ae887a82c38408b34ec30575)
(br 91
(k 8 38 0x3ec20c4b9a658c7cc738fb37657814c9716a0cc6f0f916359579047a7ab685ab0a47434d3b0bd15e4f8628e72841966990f2642646a9820f534c7c8af21439c63a6e196204670d91a61a6478cb13326e4f8bf90231c3ecb19331264b8be2d6276b791607a9a6478354f5254214a133c55cbf837ac65bcd796d32a3e43389f13232c5088531234c3c96226e4ec639a2b787f1426f41b88513e6543b8933465e42e9bf13d45c7d8d10e65fc7c8992da4ec5ad8935e5958d0fb0cf2c6345592fe19c9d87726c26e9db0e1c74ec3e55919e3ecab13707d4e5750e915d364629752de2ba9d8f560c33c6995930e27c638e750423c354f51962ac589812f25fc3e98d0ab214b28790ab25cc387f13622c6288126e3ec4c8c721c314608fb19661c9e8f919eb08ab95918a4cc3f8a1282468a08e72b43144593b12a6186083e89f5fca7)
(br 79
(br 99
(k 3 4 0x5e89519626432cd9)
(br 64
(k 6 40 0x1963ec509353224dc4c9673726743f8851365fcb69a30b6272999530d26145a49109755c3288719229c5f8ab11e3846788b27a5f45a97511a2c4688f9)
(br 95
(k 5 15 0x469a63a44989d966046ab2b4aa6614304b90cf30e5a85f05899e9b8ae8e75d434c62afa25464897)
(br 191
(k 7 18 0x19f4dd73364b6b062e6438be9416cc6cc8f0c533e60c9bb462e42766cb1a2826882e4c12343649a95d62c23c9b92607a9829e93b59c17a608f62da5757516d1b23d4c59ad34a2f4c69a72ba3249e8fb2ea5a9334dd6123cb798d1621fc1398516a1ec508b91365ec3e8e132a4cd57)
(k 9 46 0x27659cca91d41e7ccc49ad2c2c59831422c44d9b923ca08e71836ec9e859a6e26e678478f6276458dd8fe2de4dda30d124c34d731672e633c7db662c26587a9333ae59caf8770f63a4488b398a384d696114e26c9a93754c0a1364e998119e368e70ca30c538b79d23ec9e8e16143045e8911ea468698a993327232c6791e24c618608a74dc75caf1f626c6b4a998a4f4c1b2e2ae2ae9baf60732349c97226e4e430ccf09984932569282614499950d33449e8af2f61fc2d8f92c215e3e8c50ee29c7d85711a26c5c92a27a564b98cb1594ec33d830d93244986c9f65043f84dcfb5ec364b9594172a99bb61c18243ce19663e4678d336623c5056f08f55cd18b7a6630a32449aa621e55d970f90c9574c50c930c4d47706cb0ac1b4e11d5a43ed6d19e19c2455325c1ceac8b48c954c708f92c22e4384b10d30be6884ed5d6042de33b0e34eb98ac91a29cab1412e6172499351426f4d195319e18a7489ca66132619370d925412a6cb0a21e4d583048aba5888b63423ad99591922bcca8f92c2342b685d32e344c38b915626c7d87498a504bd8a731a30d751850f527a47873a6e2e4e58ac8fa302b49e31593143051d32a594af98d2822acb08a71f6182688e121c08f126048b96843842126a1744f46908f3e49b89a99e19eb68d1b7e272cc8fb16d564c28b492a272c882724a982bc8678fb60c245890c119e32c3048f1563e4b388b3065b45c8a12c4314738a126c3045e9862d22f49aac21ea6498d5f44d48e88737229cc696d11a3d44987d0625941f247afa1922097b07b6cc6184793268c588b914226c9b9830fe22c7d93d12e43c34c34cb333cb5)))))
(br 83
(k 6 31 0xf92d4d3059244609850d51b42648308522c2d5410b5234568950c94d44e5750e12ac32d590f62044d97717a1c26387f17e584629831862849b8fb)
(br 85
(k 7 22 0x5934cbfb7669c43c8712e1f64ec4b91e2b445cbf0e754c2d42f9a211eb38998f609154c738d0a8223473d590c61c2338dd95e25c5699e2fe1c24d4379a63e869ccf1fc43cae8b7aa65e87a93b1593847c8bfb4ec08384ddaa626e385595f42847d8e11f223c364cf1a24087d8a11c243cc30e117e33cc7062aa618aac88f1f2324bd98114158d75)
(br 99
(k 7 32 0x45a1e33c23c6f2cce19612de1846489b9b268cab8650b63ec1663c92e0fc204d596234643cbb9730fe4c8ab93d57c4e4cb0f55d408cbd1392d22549e8d950423c3848b2be32ca10a117224c2c4e158c3546c96310e1cc4c9360910f6458e12fc2c4504ba899a7a2eab4966bf8679a21aa3d4244c52b426e6c96917a26cc3)
(br 97
(k 6 28 0x135116ac9412bc498c517245c7c93d366584398d11c20fb2bc9b9321c257460afa19eb386c8fb2844dcb10cf2fe5a86a8fb5b423d330e91c29d860aea2b48788d)
(br 86
(k 5 15 0xba93917a708d31163d4d509724cb193b1f64dc34c5e92a12a23cc1142314688f9)
(br 77
(k 8 42 0x19e4f43188b9963ec3e43e4c169c54d650cf2442b8a9b2a2a6ab96d0af35422e6a8de26e6287c8f238633cb30d919e43c8f07c99e2ae65c7925c17e354d91f62e49eac63864dc4dd5313739c5c87327615e3193d60c2f4364d52ae5b49d88511e2e57f0bd6043d4878a11f615473afa0e95642545eac614c9e887aae474b69811f63249d9352fa3e8a990f26a61c3e9371ce4589a90f1ceba8995645f8650820ec4185f07e184c08f93122542c85312658c7a97d11645c9e9750b61fc428cb12e284a099519c2f4628b2aa64ecac9572d21fc6586cb025d44597d1724743688f18258c678c91f2b087c8d512a204d10cf0ce61cda93b1f61aa4b8cb22e22cc097f1724f46897d2ea58c7cb1a17f3ed331390f5304b11851965a47d96a1ea468c18ee0e743cb18cb21c39c2f961172234b69352fe1cc5d)
(br 80
(k 7 25 0x26a2cc7c8578d9254469872761666584490250426eae98a1f63b8ae8e72a62ba6292e067a723a4d958c1966c96a26a58cd98b914161cbf8fb2762544985ca7a1dc7d18723a1f4282a999d11232cb799eb69d23145a9892821f43c97b08e1dcc38892ce5b4479631f219c9987315d3848b0628e9574c909ea7258862afa1963a4bd)
(br 88
(k 8 39 0x1829e90f13755c1f91704a1a63b8b322cb782516b61c5f93554c304830fb21ebd848b1a2ee1bc5b1372147c84890219e3f99523a12abc84a8671264b8698fa1a62988d08d2e44e4608f21822fc408651ec39cbc9320e754c6787f22e634408bf5d454c4c87732c2f460b0210f2cc5f9791723ecab89712a2f49a9751023e5610489d2305630c12a6b387a90f23c34cb38e11f262c4796f0b619cb18fb0811fcb50f5324354698b517eb684dd0f16aa08d1)
(br 103
(k 8 33 0x1ecae922344879666442cd8d07b65c2d9a32e605cde8650c22fc5a86706a922364409833464dc3f89aa1e1ec5f82396a474468651a24a86c8af16ac2857ada16b43d770e907a91e59aea16a2986a87e32c1b2698af1964b86893d2ea5bd8105c95e234255733043645787ab1a4749b9652ba1f2b08652ee664d897d18260470af216a64820c5a92a1643d99f34e5e48e9370fe344a98331821a62988e93d25c34d950975b43e5610b55dcba88d3023855706ecd32d65a95d2ae6049b9770fe2045f9591d26641126092e5d42f85b196584468e159c36425c9e96a3045788131a1eaae96111a38563)
(br 90
(k 6 27 0x7389321e32d851355dc4f5b510f62c57daf26e60411e6c9023ec4d43e4932eaac87c9160da138aeafa10e4a87c98a1752fd6316355c8e87d0bf1f217e6a8bd0fe5b465ad21aa1ec498f924443c971921f232cd1)
(br 104
(k 3 3 0x1823645f8e1)
(br 160
(k 6 26 0x4d4b95ac7a9d526e6cc69495364749af33a6f4a9973159474474b69592de164da99d5a4614b4aca59c708314b92f26f43691d63432d6310e1a61f57506997a4589bb3217a4693d)
(br 74
(k 7 30 0x1bb1ea2b2b08b923a1f4264390ba68cb78430aa26a4e4870d52442cc8798a17a2b85b0b93e42ba6990f23c3e46cb1a1f6b188b84c9cea98138ee1aa2e49b88f25c43d671391615647c91a27a4dc7b0f91fc364488872fc43cc913b12e3e4a98890f62143f96f11e32481)
(br 180
(k 8 28 0xfb4f4699bf31a15713d1ecaf62c665950af19cc085cb121aac1849b0e0cb2bd6b0d32da4587c8fe2da5f848b221264e57904f4af73c6599710f55d730d516655d6703d9f2b18364b91ea174c6b0a0d32d6598cb1f65e8c18498d32e6598fb5fc2e43797f17e5ccf497710a17a408fb5bc3043ecc69b2214ca88b30a664dc96d312474879872d64f56105e8f54e5750c12da4747a95f0975744297917a12e408652de23cb19972ce6543086717e1fc7c91a1ea364c9)
(k 9 43 0x3542bcc11f26cc12259aee116cb849af2366cf9371e33ec328d98b21262e96d09e9a6ab8d98a62ded387c8379665dc4388d0e71fc3693725c43c469cf1393ae5755715d69d730608d92ccaeafe0b326e7389737a74c7a95707e194cb8bf0be4cc3848b31223c7c85cb1a172d189e88f6744756f2dac082cc9759c1ce244698c91b23d4b31162aebc85face27acf859ac2116328abb1a1222c8698a631ad185d21eb582cc8919c3243e45bd5d2c2474c09171c219cb6ab21926c93b34ec1826e59aba5843250f3325b47cb0e0c125c2ccf90f65ad5309310f25c1f4c511e1ec3f860996192b398317b68cb78bf3126357513b30e1392a66c93b5dc39d3d11655cba87f322166648871f24084698d1b231ab699d2fa112ae85cb025d4c496f1d2135851372c2244c499f0661042c88b07e1ec6a8598fb204354610fb5bc4eda30725d42e87f2a6102659672f42cc379aa3a4298da0ec4ec232f610472c6918569cb399702a3ec9e85986731a384930b608343c7910f62c54cf90c690eb684192e5e421ea99ea0ca21e39b022feab8878ae09334c6293321e478708698f53645d0f51825b48526a1f639cbd0911c2574459351ea3a487ade0f523c748bf32c1aaac8d30d517ab085e8f55bc428cb116578ae86f0935641ceae9c20ecab98d1f24d4b387c97e1822c8830c154c304870c11f6458be166304b905dcb32da54cd921e4d47d13715f54c7489aaaeba87a8cb1fc21e224a99ce3ec4885710f25c4187d97a2b255c7d2ea23c9e8871161645c9351f24087d9531824dcc92643ec3a49717a2aeb397b0fe5d44696d1ea32c5b4810d9634298590f61f563)))))))))))))))))))
(br 86
(br 124
(k 0 0 0x0)
(br 100
(k 1 0 0xf3)
(br 97
(k 2 1 0x60939)
(br 121
(k 5 21 0x344bc8f519659c6787a9a62246a8830c626c519871264ec3987f29e2844a897)
(br 74
(k 7 53 0x1b46f35e244be8c134630ab086084b64ce295b18d4d4cf0f66443286aa6e1c253870b361d43845704b6243988b2ee21c3f8c714f2dc9986791226c384609661e44f85b0ba1dc9d86a8851824b84490216631c9923a51cb39711a24f4498bd17e5647d8e7)
(br 81
(k 6 31 0x2e4608e126631c9d9c50c14d42ad8704f982498a113621c3986510225c539770f64dc31cd52c22723f94727a344b68bf18a3ec4e559)
(br 104
(k 7 49 0x2eeda8b90792664d49e96d12227cbb8cf23c638652e49d8c98ab4dcb9837306126598c5af6134258308ce11c1a45588d314244499811b467cc08fe11a4585c98b084c10b91742e487902654c38e131216c1e436936166c885ca821cc538cb2ce58cc68b11322f46a8b7)
(br 75
(k 8 42 0x34c9a93321e1ec9b9771425ece28be23c628910911ea59869a76474a393d13957c17c770389a62e87d0911b4498248b91225a8ac97919659591060aeab883e8b31aa55ce19a332e4f49d85d28e448678fe11624c478f51121dc318b32f21a4a10c715f2cc3486329ebd8284608b3734bc9621822258b0b5504e709c87934d6f037982c385a94e07f284628b327c17a698b51932667ab122a665c5a8459aa4d8b085a9aac68678d32bc2b2738b526456c7a9772ca2cca098710e33cb896e2724d47302e8d52f28793b10ac189c8bea6a5c49d98d28220d632ce1aa304c088e18e7d8bf)
(k 9 51 0x172a089b9c20b302b9662fa9995f0e2738cf31c114d315b55c385810c727c354ab95e1726586a95931e19c2098b15e4cc9e8631065f46587126d390af4d4634a0b7a7045a9351c9634bd99b0d363c31c69b4a31ac185a93e68c1bc7b0cb4cc418ac9331c2c09950b2902fa96f2be1a67a431316234bc94115e9c91d15b6b43998a1725383229c9ce5f89c95b4ec27287a9e15b34c34d750f5205470678489aa638cb0c7604a10b30b334c69073ab610a6982e9665e83a2368cb1352ccc71aa384b106998b2be1a6ada722e45383f26e53c58947136c38c08f5102b682445acc72f44097d0bd5d4b78adaee0f2bc99f0e660cd1991316634c38acb3261436ac20d52b69c8d324c2e47a8be98a5d5710ac9a65d56706a9ce7d85c8489354e41b5750bc9812ae59462a727443193b30657ca787a89db022ae64491332be87a95b2ac59449165084e28de8698f21a4c28cb09227c9aab229e6b45f423cbd244cc97958467c678cb0cf24462b1e27233d3d1c130a8e89a88d2eaa3832d592c233cc0ada26a5858b1390f23081c8489a65c9ce2ea1664745f45caea61ce196d39c57d8b16245c5e97b2e660d710b90ce4dc388f517a4ecab8a11224985a8e61354e4ba94e2f627c564870be65c489ad17a614c398b1726444287f2ca70c4193b30610ea788d27a33c328632bc595670bd1622b25c86389113e629f626cc1181063966504ba8d34e4385d90af4cc209c50b35642d58b1754746056d14e1843d4baa8e1c23f840ace16a9d869a9e1ce7d8690be1c2588b92ae4d4990ab16a2cc6a84d87b39c998af2dc17a17a4887398255c9997d4e40969c96a2642d47310e5dc9e96d28e5649b85a9aa116408a723a1965782d4d316cb387f17e2847d8e12242f46a8ab1262dc4686922e2c44c90f23a5f49d98d10a2047089ca6a2fcb69672b260c3f96118a21c4d8fb2824f563)))))))))
(br 97
(br 135
(k 4 12 0x45ccf18e2c6378d11a6314b89ad172504c68a7)
(br 186
(k 6 21 0x699691963cc628b90c13243045eac61d24c874aee1372f48bab61d24d82e4d324c18e698ba29cb68689561a2b289cb1a2fcb0999)
(br 101
(k 6 35 0x3155d2fa2f48e8872ce74cb985732a2bc3b96b3121f44c8b11925c4d393316e5eca098d1e62ac2e53d14e5846bd631a23846a8bf)
(br 70
(k 6 34 0xa78af33c34985142224bd84b16a654319af2d216a6a9d216a2c4c50d326ead834cc16642724788e1221d2699372be12c2a9a71f64cc4b8af27c2e98d0ee2fc34c932c25b4688679c226a55870a8226c538b3)
(br 182
(k 7 29 0x2995d26a5e85f96a11e5989a9a1264c28d51353244d8488d56642cc891991aa5099d0b0a82b28b09412bad386a9261aa4d4c113b56c8e8a0ad613e3cc5f97207d34cb713b5dcd90608b32ee6fcb29b26385aa7a16a458cca661a6be971)
(br 184
(k 6 24 0xaf1aa4d4d319e3cc5c8ab2ca5ec2e98d2ee2cc6386249b98e354649c229c4d87097e344b086918a5040963495b2c65e4bd)
(br 198
(k 8 34 0x698fb26a6c8f30cf5045c8b73563e49e8748f919d25c930ab2c41e4b30fe4dc6044f55b0fb55cbc96331c33c6c96f2f2504cb98123ac28aba661f23cc6ad3b26c34c6794e1b222c9a9331d24f4af9412c619ca109c9c228c688692f65bcc18a71626545c9331d23cc3cd3b5dc5047c8474d925c3553d1622cc638d10d52ac3cca713760c365772bc2d4931b2598971162b69a8d10d320c318b10d629c1b49f0d965456d790c726c504490d34ccc187dace12eab87f2c663c25ca30d51043cc9eaee1665c83cd392be63c2698130628cb197759434c691f22ac990b199e34c56d7d2665054f)
(br 80
(k 8 43 0x6c87d98228c7c87d0ee5acb186c8ae0139b23e87711e4743642536258c5749e85a182c095e1b25c89c8e94d4998ae8e9324254b19372fac488e85a89a5f57909711e15c519892663cc18caf12418eae87999e654709673020143b87d1924cc6531c678f912e13cbe8250d60ac23c290b21242b98908a1c42e96734e19e31d632661c259831946368748f326c5889e95d26425c931810793848704d8433049f16317305a3ece91e605d1c2355592f26c93332a1c24c89e9260721753500a6044d8b966411eac8c130226c9a9560b21827d8990af3cc8301b4b199f10e80c7931c3e8832f613e2b95f3121824bab604c9a54e4d52c626c4b8269d222e519af26a63c648931561dc8b1390b192a3ccd953c16a3548e9b21dc798b72b628c4d93319c53827d5d272304890f90954ecbf0d9504604bd0831a4474c5)
(br 204
(k 8 36 0xd913957455c973721fc689a736674c365631c22642b2224d95dc255913aa27ab086c8688fb564e196665430479b060649c25dc9a8c5322ac8891aab586caf615d3cc7c9b930658c6497b2fa305650698c73656713d63cd788b8c1172122474d95a44ec5f91716931c7c8b927a5588e8ae9e6538ae98a3044997f3869d9b934e6ccbd82d2ae4e4c48a71362645c93310e654688e131e3e43cc7f1161949e8c727c5acbb8d526a2fcf299b32234c629656b41d25f49527a314ea9951724dd5b0c10d51e66c859a7267831cab9832fe2655d23abc88e8d31f2c0941)
(br 85
(k 5 14 0xe11327d89758cc78f31a63e49e97d14e31cad8c10c72cc3cc8b)
(br 95
(k 7 30 0x2c6ac8b716a33d5d0fb4d42559136620c378d1069ad67c85cae61f23a53d0f91d25957d0b918ac08518d519c5846997d2bc33c871e71d233c8b0d91f27145c9a71264f45b8fb3222543289927c5387d9361f6bb87d8fe2c2599372f6324998b1)
(br 83
(k 3 4 0x488cf3cc628c7)
(br 77
(k 3 4 0xfb1d25f49e8f3)
(br 79
(k 7 40 0x6c9f25bc349a108a0949b8bd1b356c438570ba1dc4c87d3a43f96529e74c7986b0f931472caf15b5846886087d2dc3648e99219d36541137182448358ca0e91a6478c533c34c344448793cc709161823e4be9a71924ec9eb061d21cc9704f1bb304b30d926eb989baf626e9983046791d2662dc2a8c90866c8e131c364b9)
(k 9 54 0x3146a8b30d94e42cd7f3021fc7089335a4d4272ab9f24f434d6126e3462d2364698433a4c113518ad983ccb71a35f45fc5bade1b2cd860b4e624dc961302384bcad61b23e48b99b0a60ccd39f335e4cc709bf3a66cc2555765c2dc34c5b9aa4dd7304ecd93049a8f360c3043548e9e6bd8254c111d3644f4e12661a56302bab0939266475573647996b2f56923a27aac8370526b4ec8570f21fccd9c10ce6e4d799504a6442a8608da5acbc8390923242e89934e14c2c82a8d21b23b8f92be584c09651c21f4498ca0b7137564ab86f1c245cd93064ccd68aba6a4f57709b857ac26c87f0de5ccce8b75042bcd10c11b22f47986f2e406c9264796e2e49b96b0feb38688c12821dc7d85d1321f45e89721c304b10930ee4599f04dd5d1394f4d39af0d95a4a08a08a625cb30535f42d5810ca16a504591ab2bad981588b1ac1f9352ae2c4688d30c9304304bd2c6638b491d2fa1b24e58f1175fcc08ae9325ecc19a70c65aca08b10749e65e8574b722c3f9371c259460a9e02f58130619cbc9623026c9a52b25dcd59852d258c298370ea3846a9d21b25c853d391742bd6116a18e598c533c5643846cad65f46484333a24cbf86f23a4dc4f4b718e2cc4f47cad212a9d97b56c45c2bc7c8fa4743489a89b8e25e86c8bd1f2c183e4fb1fc1224a91d19417a7db0a12a34d890f919e29874a7a0f9314672f60913e5810bd1b23b833c95224364699a218a45c2c88ea6e17aeb9bb30a19cbd93b16a1e4e99830aa324b29771e62b27d92e0d9304730e11aa4dc9316226434cb704ba725e47dac20ae1d22dcd356c2f42dcd322c2dc5d1611a6a08224b70fe5c85c87c91e4dd330478fa3142b8cf12e438698da15e23a7d8c131ca3)))))))))))))))
(br 99
(br 77
(k 9 48 0x39c6c86098a2accd8cb8e762c305850c11843245126a18232a0b0916342cca13265b4365470d522e39c3a93528e15cb289e902ab873b5633c2d87d9460e75a47d8a12f443c3c8cf69c4e4af98d5043246092e18243c33651cc157c679950fa16d9f0af1823f81f4f53a21826494117aa982acd91b5304851961824385d17d27a1f6a095358c2be4e45796615eb48e798221cc28bd1964f42d96314633c8eac20e1ab2664a994132e6149c85baae2f42b87398a5ac1f59f1266c81e4e75cc575610fb58c365951534746582f4d92662cccf91d28e324438cb2c228cacb265f42a84a89c98a6e4d599f6342eaf218a25c4e4c12be67c3656919e28cb1b021b2192ac9530c92cc9eb120af39cb915309caba634c50aa51ccb99b34624cc5885172ba850ae20b3364608c5344364679350c154cca8d29921a243cab1961723ed4731219e3e847b1a5c4325612fa4f43285d10e272ba8b70b64f82ba2acb3364ba8d121e4f42e8c926a28c5c8d297a4c835427c8e9a326e1accb977304f511e1745b89919e16c4e575137344b48baabe2bab089c8fa5c44e58906a9826486c9461aab195956c2f435491142304a38551724cc648a32e21fcbc9630c26044f9410489664c88522c4e4a70ae88e9b25983f92658cb88a70b62ac1f8b912e21c9e8cb1922844e4c11464ccbf021c7a8a09a2474f79bf31262d931aa2eed585cb0a27238849b9e2eaa39c30cb2ac56d5713e0f64a8ad9322ba2c85b17a738b71423046489726658cb5)
(br 80
(br 100
(k 1 0 0x7d)
(br 160
(k 3 3 0x855b48e963)
(br 94
(k 4 4 0x2e256d39574739ea60963)
(br 85
(k 6 28 0x182368b7b164cc5991d08e1d4dc98113d166428a705390a4f86096e3143846090e16c22c7705992249845b1216e408428fe1663049916332c2447d1595c433c7d8990cb1147095e2c422cf3)
(k 9 37 0x2fa5642cd1d2f211e3683f2ae31436afe55cb69473aeb985715b2043858b0c121ea98f3047a1e4b825c384d51af5f5592f256d5f09c8d9304bf1391c225cb6ade2b22cc6099e139354244f329c36412a6a86c982ac97934665c7d8e111e578ac93927ac982bccf12625cad8d56344f4b90f31ea5ec5f8971f64d56715b15930571122ac86c8e60c4bd97f0f31e41e48714e43c2f8bf2722e43d53d0f363417de905d25c2cdc309a5bcb38e10ca3ed810af05995e799390561393548b1f45c4609530aa564bd8bf0923644cce12142cc6a8293222bcb10851c21b45b15f12e2bc474439826580031ace29ce3ec5c982174c68871c216c578cf0252a6174998970fe3ec7991615e588a708f087304bf0f34f4314cb0af1f49f0ab879b3a5788b3aa23ccb99b14e5fc0185109751cc987aada1021485753932e43cbfb1a6041e45917212ead86d09724c1b4bf009304428cb1f64d4b88b128c3641e44298b09727c3e8b10a255c999ce23c7d8f30cf2bc2d8771965b81b4c10b3254304850b628c2d4e1097634538b1139654304b70c123c2bc7f07d24c3855b1724d49901686d0911349c9823842145d0b31dc1b4810fa16c21eb591670cd78ad91e1167990498a0f35bc9716f0fc5fd5716f54c3cc608c99165184b94e16609a6096e16a1b4738c11b25f8878e132c10a2c86a9223042e85b356678ccada11d3055f15d19e2046c98b3561dc538bf2be7545a83b0b63ec3049910e5ec428b719665c4789f32a64c5651d30255cb695e27a5b48e97208b15eae9816345e5715945bc5787ab3e15e23daf33657c2cdab23a1c2c0870af22baec829cf365c5758b0b35ecd397f266162272489461aab38ad92619ebb83e8b5264665c303f9663a86a8721eab68799961849a89b9b23ec4b8b72e2c4836860aba19e3d53d1b24cc4b93519657c4c8872da3ed63)))))
(br 83
(k 8 39 0x6788b2722042e26495e4cc2d55f0b9614c68b10d31c24e47906d68430a708b20fc2f9773320ce9574e4ac86509e0448e9672a61ea2e5692ee04c1983733c910d306b166488e10f24289eb2a1c23542c939332bd83d5390f65dccd97b172518698d11224f8cb09517206d34cc0922272bd8b13045cc648c12ac5742bd591823cc6489c8ab992b486093e16d7f05c45599e304d30cf564c08711e6bc85989113d304c09933221f4578c50f65646586d0b65dcce9792ca1656d0798f6122698ee2723cc9b8c55d42bc488f35841227a89e9821b4ac8ae9e6a38398f5356744c899d26a4dcbd947272385410ab1921ea6a92e1e615e4e47b1fc244799323ec5e8bf)
(br 79
(k 9 48 0x8f0da2d23169c89cafa2d2b384aaf26443087f0ab926bd8871535b4dc8850ca5c43453d2c208a125593041e47d099916408e1868ad257cf30d1624344e10cf50417caf06b05f304ab0ba98a23ccb0a98793d4379610ca124bd96f1c262436847996504689671e61ecb102c495304459413ec474558cb0ca22cb887396254c9b9410fa2d46792e1b25f41747d8b21b24997a2fa57467d9733a754e39b9042684e89a93224e4c096526e2042c48b09a2acac97b0922bcc49990873ecca96127a3845f4cf614182699350f61f47085d1025d4578ab17a2c47d99219947460870a7a18245860ade1943f8971673ecb08c2879174364bd1925caae54cd39931966d45e8ada6a1a69e84785e182b082f49362cb29413221963d5b93fe23ab78279926fc1d97b3761c42f9333862b6cc8699f632eb985b0ba1f4409f716221c3587f15e1f617c971c22ad470791f6344364bd0f53042f5851620d9305330e155c364c90689eaba87d86511e4086c8c12e41f43ecd325cb882d8e151c384cb28c304182999ce2be2e49319659c6893d1621942d4699c2324bf055c605470de57c3ed853422c4d30fe2bc13a2b08e13c67c930d628eba97b0d14d4095684b89b92be2c4b483f39cc517a0d64cd370d31f6b28a38e71ea24d7309a9a6bc84790e07555c6c94627a5c8ab3042e98d0c10871b4bd8f556c1727396d1a24dc9e97e27a5a5673123cc709415fc34c5fc579ce17c23d6f3865842e4c51023ec2d85d28225c3d4a31e632c4596e1ce32c5c8af0863844a8792ce4d4799410ae1c43e87f19234499)
(br 81
(k 9 48 0x974f45ec99ab218aab8fb4f46791d066764c48972b6144878d15a44e462b3e1b24d56115b1942d8578da1a2428acb461352cc99aa61f62a64a8c522c4f59307a98d4e59504b96ecd857b2e6e40c468b0215b1ac930d90da25c288732f64ccb088522e122458fb2f436479ada0af1ec598971dc1e4578bd3242ba6285f0ca5b47d8bd21c2cc56d5d51c1472ccc891d1bc56d3710e67ca990f07e0cc2c85b2ae1844986517a66cb689726a2dc648fb26415928e55d9d1f6578652b65b4cd8971924d45e9535dc7d42f4f50be25c9a86c96e2727dac60f333a9c8f55f44e42553d0cf56cda83b9161c4c699532654cb68a9b161c22457d0c512e4989aac26e454c8797a60443947192264ab16d07d6949c9653b23ec9b96923a54c1ea6c99e1a6cd8b48aa1ead79b917a22c3857d0af1b43158d10e43d790629c21f63d4d91a21325796d2e41c2364e792a644c484a9320b4d69470ca24cb186c9721eaad93532e5b43ecab1396343ec553021f64585bb3617a87855afa21c1b53d61455c7a96219e55c649932de22cd19851b256c8e9d522e714d699b0523ec3a9d13722c4be8552da162325530fb5ec2cc250d35e49a834c391b43548713217ac08512c22ac6054718a564688b9304166708c132c28e2ad5d11666c2d89321e6bccf9890ca7cce78cb2f66049a8b906264c389b917a0dcb189c92e5a46498d26e2723693d1a254cb697e17a4e4c696d1352e4bd999132644878bf27a21ccd88b1962c4689470daa083229c8d13cc60aea09534d71)
(br 76
(br 177
(k 2 1 0x9e8fb)
(br 186
(k 7 34 0x9cab2474fb8d0af275c4759b162164d79b917255c7d8ad97a1a739d9732a64c5dd6d0f317e6555316d2725758b05eafe3ccb70bf2fe69cb298b2662dcd78971e6195990bd2668785f8c52ac4e5912820bd2d5850f36246493540659cb798d)
(k 9 51 0x62c5ccc58c2afe5e4b287b0923422e9af3223aa9e8c90f24e4159f13ca674f08810e20562e9c75747d8510662fc6291d1161ec2492a2bab688e92218a6599516d64c15b6bc3d82519662cdc99534a4ccc9a8e4e58115f5ec3641642f92232ca990a17e5586089143c314cc8ae13934262cb08c935a5ec9b97f574ad8cb5bcb320b27a3eca9ace4d4244f30e71562b623d1d10e4b8599532da67c2a9ab2f24d4439811925fd890e723a2fe21c1ccd356c614fb0e7254258cb1e619639d9315b15c5656d1810ae5e56713928ea985b2f62ac428812de3249a96a0852cc4b8369825883b8cb1f654c4b8c9086654488810ba1942f8d155c1ce4790f2de5b832cbf83316a21c9c9a727a184409a313d2dcad88eaf6182af8650592acab87116d2c46ac308ee2a6c88598d92544f58b0c15e4e709632456c479a321e57ce10fb2cab78385991740e6cc9e66242d9355dc162244c2aba4746c84891d4dccd9670b6194bd9930c2104dc96d2662d4f09ab2ee2144e5791391264b98116e4d47d8ccaaec684885a90a3f86045fd5b2f24ccfa98b5748e9af32a4dc9e8c91f643c10aae97322e6b4dcaee54c2cd890d79371c27cc9e8d52722144985d1e44916d2ee4f57b0d364c2d83f2ae2725589c96221c3d85f0b21944087f26a3e806c608b50de23c6997931221c388fb0b53843ec772cc6586526a3321b48e9e616c1f8571856341ce4747993d28e2d4b331a4d46892a1ced185dc8e9472cc2d9a332e1e6c29ad07e1043287126a1dc688872dab78302608d92da59985372204bc99536664c9a8fb0414e58b15d1843446c8fe1a25b8b10fb2ac39d572bc4e40b255d81304b915b0871f66097a13d10a5b45b88b0e2164438b91622ac5f96521e59cec8d12cd41)))
(br 85
(k 8 33 0x2a61666f4b52cc9b8fb0fa4f4911c725c36433a3e9221f83d4d919e2d48110f2debb83588e1a239d751330d554d8b08b2a6b685fc69ab25e4beace2eab887395334a5eccd9b331a385410911393656106c92a3156313712e33d970fb2fe3b8698910eec084a8e1116648308c506d684c10e71a25884dc4cc6cafe7a8e734e2dca09971e64983d8932ce21c4b85a9162d8624459a259c169392f25f43b8931c21f47f0739263842f99616a304438f32ea0ee4589992625c658e107f56c62a8e12222c4a95e15b5fcd787d2ce6244594123a6643b8c928e584999590cf58c2446f0cf196708f31f61963f84887e2bc850c507f0e74cc7b1c256c1ed892e2126b28210be254b18d6b9e16ca09bb1a2122385531965f80be4b92a1f65f860926324bd)
(br 188
(k 9 32 0x2f4d951c9a9b51725a89c870ab633ca998a17adc9b10bd0b72e5d50acaea5ec879d53164d4d8b260da5745a96210a3885a89765c56caeafe2bab38aea6615d17a7aac62c623aa995f55c2c6aeb1a28e2e4cb87731617c329812ae5d50088b2be4ccd0ada0b199e9cafa1b27d8b185b966bb8ba89b9b254cb588b32e2c4be99308617c1a8fb3240f2214268b112e254e717a364b186c9921547d8b93041e458c7096ab88678c11352f419299aee2bab999531216ab886c9e64e465d4109336e55d6d0b364c6ac7a91d26abe870b762723b96331a32caf1572a65d4c68baada1b2ce8e0966754bb8a99820f54e4d19a95746759b153282635731392facf8a9b225ec505672b6654c08c95a41ea744b985ab3a67cd5963336ae8bd3023d24e56915d5d44e5892ce5045c9950b9474384beab207092aaebaa2ba3898d2e2c286c8af28e5acec8cb302304368d598d384304c93e658cc298932a6e4ac9932e206d1f57d23ab089b95f28e272579751965ac2cd7f1e366c5e8ae97f2fa60995075644cb88e97d64c2bd891753025c860ace2721c2c0aee18b2be6bc5d5972ee304da9953be2fac999b4e4ac9671926046bd7333c4e5411412a65f5691892bab18a9ae25b5650b32b256cb085898273c658125595746496312e31ab897e19214724cab8a3a823ecb185c95e614678952e6644d910e22c3d53915d2e6b084ab2a2bac08579472da3cd7d2e275599)
(br 101
(k 7 32 0x2b62996a10f2b65c85510e4b8cca8e1b23f8664b35ac2ccd115f1a669c6cada12eb88ccb7e16ad59350b51395d5850d95dc25d8907e12e5b8baade3842f85b0ca1395d4d59621332ccaf17a9e9533aa6a44755d3860fc108370be5dc308d133a51c4b8bd34e5c4b09590c091d57c589ab2b2674429a72c264ccb82305e2f4870e75943296737e4d4b78af3326085e8c116a5d4a0ac60b1304bf)
(br 179
(k 7 27 0x22c4a89121e2be604d912eac9661b26780331610c604b931a1eab489eac61c20fc6a95f2ee25cc51575b44dd9115f1a23846987aa7aa082ccd911d1f4475f554c324ae9620935a42c4f3356b88aeac21995a47f4c0ae22be365533046cc69aea1a654ca0995086194648fb1b22e43f97a16a56cbf)
(br 88
(k 7 39 0x15d5f4913153939cc99b517d4d4c685b3720b46e5c135a744b889cb022143f80e8792a67a87ab0a1ea3d89cb2230a9b96f32a1a60b45a98b0fe114bd9610b257c2d9c22d2c489c95e1ea8e9ab1721f62e4ae8650e74e46287b1391b4bd0bd16aa08714a9aba724ba93532a634b599737a66cc09710da644a09895b43845cac608f4e431412470aba2f4a086539cbf1a251c2d4c9)
(br 169
(k 8 40 0x7b2721690f54e4e38570ee504e71c21ec6a86f2cc4e5bd15b51c474b902058d2546898528e4743b86f36421e4087719eb683f0b618a4796a3c8d93a66acc584739c2cce133a15cc89890ee22c1f8650c2244b987123a3442d9470fe34c9305aa723649a85b0827cca096d0de5a42cd752fc272488be05ab26738b92b65dc3f92e2fa2726787aaeaaf85a4951a224cc911d1595f4b68da98a57c57da71d54d421c5a97e2eeb987b2de62cd59472c20fc649820b33d43f9772b2305bf15d2ee2fcf99891595a48e94115b3841f8f35c44e49b9733565c4c88d128e11cb791d2663243d8e1086584ca9992ee6fc6a8d955c23c3049312e3247087b1a251c304d51b2cb870ac61ea3242e4971b2304bd)
(br 94
(k 6 18 0xaf0b50952bccf09125c15e6789758c3cd7719519410e4a9822ae15e69aea18a3687f09516a304850c910a1925aae21ce5f8c12bccf8bf2ae214c09850620cc879ab2ea21c2187f17225c93)
(br 173
(k 8 33 0x5cc6d2ba5cc5649cb02614be8be9720c09ce9ead22ba9a87f2e21934e4c2b4e6541f48e9d75ec244570c15dc4e462b1a1a23658915d0fa28e7aaea59867b3627301869aae1942d82048f25c13934cb32e61a6c697d08e2055f13d16ed18575392b2b78489811c25f8708af8773aa67c1b4d1a8e2ead392665c125850bf4d443c36b3616c24c4f4c109175412935139714ae9892ee6148f10f6e439c7138673c4dccf12a63447436aae1cc24c69ad21472ccd50e73864b87396e2b2b796a0fa27a7095958c304584d9312564bd9932de43cb4ada2e2304c9)
(br 184
(k 8 43 0x2e40f6b48d54f42d5373726b49a90f17e1c45657d0d57443a8293963d43f2b4972194c132a166408ce8a39355f5931691723e9ce0e62f89b94735ab296f34e18224c6a9923265a4f30c115e55ccf03ec9993507214c0099d0b262cd68c912a574879773046796acb83545a4e71f6564c125c0aa2d56936a594a39752ae6b40c57d32a1945fb220cf5a46a8ba1925d4431815b42ae60ac619e708599691dc384ba8f519116ab496f10269cb2b0a2d2c69891ff2eaa0961)
(br 194
(k 7 34 0x17f352ae8d9624d52bc388bf08121c3046cbe6272dd8afb3e182ec99b0d97c4305b905a82f254e10c11b2d5860b461b22bccf0b525c5b9971691b25cab24d41f63646a9a72ee62ce71163855713d654b185fd393d4574b4b1a27ab68b6a823164ccb9ade1822d5470c5b9e47561068c5c98273aea0933847a9692723ed81)
(br 177
(k 5 23 0xcf2ae3844b90f3a283c999c30ee19eaf97d0d32be648365574d45f9612ea5bcac95d2ee314438fb)
(br 171
(k 7 44 0x172459a25a4a387f096084e19d10ea5acaf98b3561a15a4950c15b4ca86539e5799134e5d451d650b20e42d8330a611ce71ea1723d4d307a96e3249706d4d474c368fa16e2e849b3e0935643a95f2d23542896d1ea1f44a85d3226acb795d1925a89e87b634314488d912e4089e834a7acd391e2e53938a4d42585741e0a4be9ea3242d55f09705c365952b20beb69b92c2474cb9750b66784d5335dc3b8e1)
(br 198
(k 6 30 0x3cabe2bed083caee332cd99734e71cd79954162fc709611692e44b97b3565d4b79b92ca6cc7d9352fa604de9930b53145b4d9)
(br 189
(k 7 28 0x35e3ec3553d28e5f4933561fcfb9951b22faae96614739c8506493317275ce297721e9e864b124e58b1732becf9c70fb65c2dc9713d33a51c4296532a5dcd985d2fc354e116b16551cc5b2617728e5ac6cab2cc85c9593142ba6c8aea72d38bb97d23a694c5ade2ba9b88e9591c2b08b4a8213d302609771ea324cb8810ee674be9612825a56d0ac941159314b695d39d75)
(br 185
(k 8 31 0x1a2db8f3574be9af07f182af9cb3e666c3e8cf5646485995f3d434273b4e15f304b90e764cd6860a8e1e64e4d90b565c3659504aafa5fcf49e33b27e4c0841574e596136a754c9ab2364b49d332e7cce38b932a628574b32d273c2baac926ba849859a7ab685fc7b19e69cc994705a8f63c9ad192364e10af21e71cafb163562d66ac24cc12d29e8f50e117c4d59518b664d199b35a16c2fcaf9a665c6c9af67c3425d55919e654c08d139e2e4b096d5bc2b2be8d12da69cd99613323d4c5b122da5d4cd8f52be4e541)
(br 59
(k 6 24 0x2ee5acb099d5acbb90f245b30d36fcd19c70c21b43d8a670c3f8bbb363ec5f88b192356c884bb2e18ab786a8be192428699c207f2cc649752bc36495)
(k 9 39 0x1b919e37ad590f1266bcaf8acbc61b42bdd50ba34ce19c70e2133182bb9610ba1e45dda33926a45647d0ca3ed810afb465c89c87387da8e608d58ac9e6ae8c92663d45755f386bf8d98bba6668c7d85a9c24d4648b907e1942e97e16c68c6056b16e45857c7e56b2cc3853308b3ec564b934616cdc8ae8cf3d4499a72c2c48d1860aee4b81f69b9472c2ac8970f222c9a8b92fe3047aade2fa0b35757f19d5bcf98beb4a272c08d33726d45746d3523445c9d92c214c9a85a8d91c221c799b50ba4cd4715d69c2d8a392e6289cb2a34218a6797732a2b2be8678b66e4574e108e2fc21b3627257cbb8c92c21b499935362664a38cd8bfac26cb160beaba5fc2559907e2dc30865316324428fb0e6579b915967c5649c8f21b28e8b934616ccd86c92e3d48116f2ba5dd97069afe5ac6bc8b3a6166798cf15951cb099119262cc48f55d427a5bcb313d5dc239c70b66c4ca93521e3d4cd8b532e28ec088b2fa62467ada2da2d5411612722ea5fcb507089c9ce43c9aab2bb84ba6666cca8bfbd269c385911812b24584bb121c2d79ad12a5bc648d51473644f56d13962c7ab26324ac8d33d5890af17c62d1d0af714272c58da1e4624dab023aafe8bbb2e16a4e4b90521943d4610b92fc2da7a1662e99b15f25c4587f0c0ab23257d1392044f4bb96e2eedc8bbada1cec98d932a6cc628ac96d5045056f141664505612eab48ae9810d79b25dd913aa1f6cd9bd32a2c2c59b91392d4649690579a651d971612e42ba3ed6b6241925f5691726055f069abe498575772fa1f43c9e91595a45f5a10ceaba708a3b362d2dc8d7926342af99516f5845a4c90b6bf85fd392c251cc58b921e6b4d89693146acd9851caf356bb9612045649b9615d434c248c08fb304b49393362e42d8970fe324ba97e1ea28ec08d964ca08a39995b565)))))))))))))))))))))))
(br 83
(br 95
(k 4 14 0x43cc08ab29e4dc3f97b26632c3197130a504a3893)
(br 94
(k 2 1 0x7c90f)
(br 80
(k 1 0 0xe1)
(br 64
(k 1 0 0xe1)
(br 100
(k 5 24 0x8e8b319e574519870621545c8af2ea2c4a79b126e1ec6597712e26c3f8d528e4d41a6ae82acd3474c1)
(k 9 52 0x15d29e33d532fa396999a51cb4ecb9855afe32e53d4126a354f532a10a2dd590cf1646f4e11413ce3459f16957cd30be1a2d086533227223caf2c21a433cc52f61d506aad23142587333e7c99908a734d086d34c9a8d135a1e6b69610be194b397b266c993703b8f515e0e4d89bd1a21e4b52e4384fb0b51f2bc82ad5d2a653c87b0e0f94e4055691ea4dc9a86d2da27c5b9791a22e4b13064744d85c86513e13cce8679f21b4c186726a2c4448930ee1cc9d8fb2f64cc9b8ab20c4c8214385390d5574d309f1dcc98c50da4d42c8712b23cc4e45a8f313e3e48905a9c24743c9990be1cc4f8892547d8689324dcbd8931622dcb31391393e45848913618a2c8298691e44e487a8211e2f9350ee19414cb10e161c3846a966122cc8fb08f21e428b4869a72bc85a9721a64c86996e4dcc197b0e6518578f907c85d29e1b45a4ae99e2a628cb32e645cc38b4abe2fabf9a61f25797b0e11dc43cb13a227cb50f33ec1e59926e0f2b091d1360fc348990be4d5850d30d52d4cb0f52ba2e43ccd118a1ea7c96d2f66acbc93732655c9a8fb23ab88598f63822c47c9873561841d8730420dc9d99b19645c689dd38a2d4d69a511d2e44298537259c2c4a7ada0d24f8791162724f49988b06e0746599b34a2c4ab049aa6418dc93d5f459d830955e43d858b264dc355711321229a97b15e0aa4d982182a3819e5c57d07c9393d48d3421945c4c123a57453c9914f59c589a63ec3689eb12166e783d4d322c2d45917d5b44d89ca6a1565f59916b56457c770b34ec9b98318a1a42e43264e44589f2d25ccc495f162634b53e4f30e13326589b947182bc87c8f330a194cc8855843db020f523a4ccac94f0be194878af0b31743e879aba0fa679a10af6643e4b134c9c83c8af3143e5350f64dc7d9615d42d2609710f26049a8b10d528e798851172e4418390b2174628b526e5ec7d9592f2504b09752a660c970fe23a6ad77))))))
(br 79
(br 91
(k 8 36 0x39cd12e42d8971467644e5610ea43c4e4b6a821b2d398b17a61c364878699e62645bd7f18a1e69a96537eae8738ca2daba8ae9623244dcf50609a5684564e72d2282b287f1621cec184790a15c648a353c61c66457ad23e48106096134c64afa15d34cb50e721e1613e4d09a64a8648c50f33e4a10e71a65f839d4f26c6846890f1f23241ea609a6585711392de4dcb08bf13628c408b922c4cc7c82fd5d2cce593d2ce674b88fb63434c3e8478e71cc684b910222c4d895146a38458b09a623a4f57b16a16cc68670ee2147a8d1ade1cc584f914626c9bab62fa75c9c88d31a584dd8609732e4a397109e2e69b869962284bd8a30b11b25cc6b10226d5702f87334c4a9712b2234ba9473b224c739872c21f22cd371463ec5886517e4f45cb0a0e63644787930a1fcba8b5136224428951163ec7b0af1a6234648531a24cca38bf2c239c338c523a2f4cb)
(br 95
(k 9 45 0x33c49b4e8eb9e1ce9a9930e75f434c73aca50434d4f0e73424c8f927a60c3d86b17a1c22f48b0e904b384631372de3e4be9531bc0f9346b79a62159b1b30b664cfb0bd182154890d19c24684896243c658a115326c2144a8b324c8f1935ccc38688469a618c708ca0ca364674be8cb1127093d0ba2f43053728c5748790223a234b90d913b1663e44699b32233c4288b08a3ec9e9a6284659870ca4dc61c2d9ce2e58d0ad9610e964ccd8452fa39c8f1621821386b0f66fc2f8a130626c364fb17a61cb988e9022e57f05b0813ec698f917a504878cb16161c5c88b5b43ec65af61720fb3044588139c70a6610f32c6986f1f64744497f09aaba7397b146385710739333043e4d910243c588933722dedf873b765ccde98710617c318cb17d26c9e8b90b92f439d710bd1725185e8e75841226088b2fe3ec4d87b19e5c49e97d19417a6c92ab482f45096726e53c6785b2a62642e9412d21bc408cb31a43cd9043254468c510e384459560679ce12ca38892ca73cb78551a217c19449a6a60840a1e1ce6596d2c26444c97b1f62ac5c98d1f228d7503b9964b8c9)
(br 191
(br 77
(k 6 29 0x1dc3596623c7999f364328c389617a3e8b48de174d1a0b09e16c7c8c91d22349e97d2ea21ccd9332b64e4a3957)
(br 80
(k 5 14 0x6291e60885192504c697d2de13cd193312659cab8f9)
(br 171
(k 6 34 0x29e4d4be8f90f956c14d970f5224688ae97a2345f4e1a726544d5b319339c5f4a7aea2da3158d0c56e459d8f0c118a4993d0ae98a1b5610c69eac295f23c57ce115e6ec589a65cc2786b1931ec40937)
(k 9 52 0x39c7967c7c8573123247a8b08ab0fca78611593cc1385b08eb3e6ec890ab61c2244f0851b4c2834d611f217a474df8af39cac93228e3e4cc99d1ce325a71692b2e283e4558f35bcb507ca8e4a85ab2224c708709695f42ac9caea2fa748c2aba1fc2accfae21476053d079956bd8578f611eaf8798d62ba9b85e96d2fa5d4da9a734a5e4ae8e92d22bab78cf8ab78c5a4489122c24ecc908f1d2a7865ce763c475711f228e5753d0ab5ec5ed5f13d2ba9b87c8e91ea5187f0932bcc113d1a23a43687d0ee1acbd9851c20c2648ca1352d4cf8579825ec3f95f1263a49b8f30b51e63a45d0ee30aae8598d64681829a8e90b31f251c318991f616ac28731d25c4328ba2bc259a609c3f9370d61ec7095f21c26a51c5f5591325c4ba8fb33267cd30c95746e4ceb0a2fa27834d7d3a42ad4134e14f5f4730c99a6c385e8ae1ac258270fe5ec499372be3859b14716a2829c8b49b20bed295f17169c344e11355f457cf513765c2ac791374f42acc90ca1e67495d5cc2ccaf8af9b21ec9b9936341ce608c514f574c28e10d664c6896215e2be51c6c8e12726342d97d2ea6143289929e174e70fa2f4439720ce21c3e42db3e0acde971382594ba8bd31a1c2be84b07624c279730e609e5a96f0ca07e34ecc97d3d423ce0a9e5ec3f8598c528c314dd99257c23cb08ae1563045196209a9b269939366748b93c61ec35ab611d199564b328e574c28a31ea4e4b986d1f256c279021e11126997d1ce14721c51874ade60860aea5743ed850a39a6ce8b11374f41ce43abe09e4dd7b1371f6b989eb1a0fa648be9c21ce40b4633e62c9e8d91e65e4c99733326749b86b192384575474cc4e4c699d2fa234ae8e2ade57c9995b2da5d4b893d60c2c22d2be8b7b161eacc8b10963ecd30f388c56e0b15f1943f8c92ba4cc9b86b0f62045c97b3065d567))))
(br 81
(k 9 54 0x3c654cad995326154c2981322634dc8489ea2a69985744d164d185b0c20fc4399729e12c878892ae4dc578369560fa344790d322c3d862d3b266604bc93911a5842acaf30430468996196c38659320951223a47c9b24289b9261962ac770e94f42ac418cb25c122254e91f224c4b8ca1353644595d0fe1ecc39cb11a43c438c11262bc4d4ab12e1944c8cb2f43cc379621ea4f57106589a9ea2f4d32c2594c68e10e10cb34c9a98a17479afa08d17a1e42595d23c9a8ac90e1c2dc837b022bac687aada19ee389ab9e45cdf8a9b961eabe8c50c124c5887b15e0c534c1b9561f21a2ad8873961f2c898519d504c691d1ea2a6c787caae2a64984b38e1fc3587b3462c4b28c14ec56c598ee0d355d3d08f0aa3cd3312e1a6c38992d43425a48f1f25949e9570ca33c9a8bd2c2124ac8990aa2bc9b975162344c90c10f518d07d624e922e0dc5e87a86d2b2be8570f56144ecf318525cd30d3264dc8658ab33c5884b37e74ce38b2a6e3844dc7c8f32f2498689121a62fa4ccf926e5d4bc89338ec587a87496ab8870899aae9e83d5351f25d4ac9fb3324ccdc9cf3a63cc5f53919ecf8304d30f32ac2e8ca27a254678cb18a3a4d694f2663449a9921ea344384cb1e64ccbab0e2dea0b3621e53c798749825743b88b27666cc39330a63849e8652fa1bd830699e614ccd8e13ec3cd7b066cc50fa32c5599332e20c428d108d3e4e39532b610aa78ae912196d187c97a266314931626987dada12c1b2254e11542ad412f6196ba85f0f9174c38990f622c648af12e18254c6551c3641543e9e63849e90f2e4674c286f0679e62e87d2fa234459572ea21c8e8990da1ec7c9471f64f4b88b12041e473)
(br 100
(k 8 42 0xc103097a2645a55d3323845d43d59956c55d730c10fc1cd873464d4695ad29e6983992e1c2b887b0ab2043f8cf15e1c29e87aa6e11ec181cc6796a4cc5585d2da38444afa0f92fa5d4bd8970624ccb29b90825ab221b923ccb89d96a4cca797134610a9e9870c20fc748dc9964dc4c9996244745e8b519e4586962cbc85b1c256ce884931e6e41585f1f24f42d57d08510c23c770b55d4d6847b321c2d19bb32261c2797326a2bc4b8991bc32c550d90349ea674ac9911324d4b291e11e678553464dc3d97b0fe2042b85b0ee61c9507487a96a63c388570ee20c2d8530d22cceb93d266204cd91e3e49b9261c22bc65ac228e5f4305613ec3d44a8551323286c98a1b2508658d32c433c575371531949b0b31c2688b9)
(br 101
(k 9 36 0x9c85651c9c9021c22cc3650f2ac2bcd31651dc3047a91e1b2688ce85b26c7994114133ca78b68cf33ea9860bce1825e467aae2c2505cb0508c168446b223324f4bc91d1a21ea2048d1ce58593193193305331396544744cda5060ade54d3963c684aeabe31e172bc99130e29ebd96d0ca1dc68d9b2be4cc7a9950f35bd6906c95e26a69b1209e26c1b5355c45c44d9352c24cc4785997211a4f56d1351dca789dad23a4b78990f512d810991124d4409711c253cc493933a3a43056916d564304d3a7a2b6234e0936272b085c8ee6f58507a9c93041b47a98151c4c8a12c22bc408e10fa1dc2b89b1e61342d87f19e2e48707a8c11d21c299989302344d91e657cbd9b510e4f4b085b0961f446ace0e73047a9621ea087305391361f4bd0e90aeade4d4d3322624b49950ae6d4578b90ea474688cf0d15643b8578fa2042d9611e65046297b2ceba87487927a6149c96912626ccc82a94233cbd862972624ac87d15e16c2b9611e620470afa1ea102558b91742d2ae96d10a59ccf9b534e23cc89892fa26cc98cf0ce604ab96130a234364a12e239c4386527a2c4999751a21758d)
(br 77
(k 6 27 0xb49ce13d8121e665930bd16c509851121e48e8ccab633c2bd570ca3a418aac97218a4785aa7a15e5888d2fa0f91d29a84b3041821f5935d43042bc2722c43c8714f17499947)
(br 171
(k 8 47 0x3e8e13a65d4af91e27217d564650ba1f42b8b51b2654c796d18a0acf28e12e251c604b48998de26a5bcf91b333c3e5391392f467d9719121c2da2e9a21f2ca8be95d19ecd8b4ae269c26ad991d2ca5b442a9e6c95932e1dc458290fa16c328572ea43cc887139e57c998d10aa10a2e9711ced08c8874afadc81f4bd1d22d2b89122ba17d574b523a3c80fcc10d3982a982a9f22248d07738426a51d7d56ce983d5cf3723858513918256c5e9264786e49dad264cba985266dd87aa7a182474ba8468488e66286d58433c688e90d956d8d07a8e64b832993116584b134c23cb9883386365370478e922c6b0a988f17364caf916508458e12e43647b10210637e57cc78b505625c588870ca4f48799d0fe11c6ed930ce1e4448951ea214709ce71cb293b28e5bc698359a22e6bd8772bc54cd295909225cd094f1ce26ab08a988f3146046893918a39c4195b6645085f0d61ec9e8b91024dc99)
(br 88
(k 7 38 0x534d5390c15e4c291d147604c187ab2e634304290f515445c2b1165c4a08b510616c478aea7a3ec56ca38cf57c2bc43cc1584384990749a6b3873ada1c2bd86f0ab1fc1a67399319e73d690af06534c51d934cc4081f86524c3c87b142344798b9)
(br 92
(k 7 37 0x5794106e5796a8795b0b66243286107e76cb293b0fe5e4c788912e614bd9931c2504a385a9b21743e8c09332d24e4af9a30de1fc9eb0e182a99ce23a7d8770af0491e4f30d90c54758d0252f41e43eaea19eb385e9320c6458f9)
(br 76
(k 8 50 0x2ccb698f614ad80eab2372d09a33365ccc38ac8ac8b551c952820d951cc6b261846ec771614d42083b08a1a22483e48f4cc2d4c79594e42d53d1f60fc51c9a8fb2f4799a60f31f66982287711c5e90a1f2a787cb2e2c2254688692f24cc2193508e4e4748699ea3c86b26e05588f21e5042a8493263ecc799123a6c9391e659859a6e1c27483b0c2166358378a216c1f84127acc834d5b22c2f45f0ca26e3e4af06f0e61c47483998a4dc9701e48f2cc5a870aa60fc3285f156418379352ca634b6841061174d09991ce3cc4b8fb18aba87b0af1c2448a10ad9793427a8fb3264e439d3d1352f44b85f0f61ceb081b4d93e43286b1422244683795e4dcc1015182384358571352f47390e28e0f515b23a2f4b691e61c449b23cc4b8e92ea2bc2a8ab0ea21c9e9a61530aa3ec878e934c7098a3e80ce2ac5a8f326653ce73143e8f507d43c810629663ec688611062587f)
(br 104
(k 8 39 0x55a8e14cce97316664c4dd5911d26eaf85aae228ec393b13756c17a6cac23842c2ac91a54ccc93d0c3b1216ccd9973021e4b299d33257cc8846ab2ae95939cf294f2ce0ac2786130657c1f8830f21ac2885b3225049d88b3324f4b888d0923e4798e122461c738fe3421ea468f19bb56c6f0d31f22ac9511d16a26a33d5d6342ccad85b116254b795f28ebd87c93d2ba1fcb989521e5c4254e70f364c36479aa6384c6a6627621ca08b536a0fc679931ea11ac7879a7a122b09752e62f5691371711ccb09db0a65ec3588b0b66343f8e124c5a42f55d1941ea6c91d10e1a4a783f1c22247c9021826ecaf)
(br 163
(k 7 35 0x731813d5791f26e4cc959153474364be8fa26a2b8a9ab61ead287c8e95d49e9412c23c67387a95671c56c772e60eec38ac9121f27089718b2c22ac708b530a4ccd997337e504c38c52ea3a4ac9532b639ce3966699ce3d4b28873b2174cc9b13a60fcd19f7386604b998727a16ccd83b0ca56ccb88d0be25499b261565786b05586519dbb0ab32678c7b15b2042ac579421fc64d7b)
(br 176
(k 8 52 0x1ce33cd487737e774c08692b61bc6b58f2a660cc89c53c2654da9651261870da63c149b2e6849bb2272288479062727c84a8b66e43288115d1a6578578f325c15b102368973654f0f60d315e62b324dc3f88d11611a878678c5384ac93d0f247433c6c9932a656ca788b0ca2b22bd351f21b4c10609693266c96f2b621e468811f259c8e8e15ecb881eccc9b23ccac9b934660c3c9871f263cc989cb2a3057905b470897314d96345647091d6142bc12cc121c2d2698798af182204c50daba8609370fe61c7086997a3cd7d)
(br 87
(k 6 31 0xf63cc7d16633d6f02111cc285f1c21fcc79931693328e8f50c65c4be97514f26e6087993757c304890832343ed872763265e93d0ca21e4589310a1dc3c8d3)
(br 73
(k 6 38 0x9a9713d4c134cca989102478adb021ea39c379cf3025959117165c34c8937e086d189ab4a0f534da10ae16ccd8770c10e65e8f90d34f4358608a65043d97330e3ec7989112e1e69b87f14222cbd865)
(br 64
(k 5 24 0x67aba5997b6643f9a70be3eca098f26a6441f9852da2247a8598e653c9c87d2be1a4d9)
(br 50
(k 6 28 0x951d21b47488d27a5cc2a84d3044d4ac875254b284b23a1242e9a650443d371e616c7d8e12f66343b8570fa1fc3d86b)
(br 68
(k 7 44 0x56c8f1b2a993b2823ecaf99f266614b313916cb997b30e25c189370823a4508bea7a17a4186109e1ac3f87b23a1bc3a9993225643c83f0a61544597111a0ce93326a699ea2842724790e2722a83f2ca6a48e93730633cac88e9b517a7495f0b312c34d730d63ec33c7f03a25cdd883092234bd9821564a8e1)
(k 9 49 0x3e44747d9b239caf8f531a16a364c683eb7643c258e963c16a6c90f1ea23499ada60c3cd7302bec59666cb423723d49d8e11f66857d15917c34cbe8f913515633c419cb30a5d58f1d25e81f633c8f2a63a4d3276cb85586342592a6c8f22d2b883a54f1ea17c2ad3b0f25c5812f60b385f54d591d23d46789cafa15c7981f0be74cef8452ce63c2d86123c5f5a505f71c1d9a322e0bedf8478e60fc7c82fb2e2fa299733026847084b1f65c4d364c564558d92da59c4d5533066cc8e85f17a2babe8bab025ec8789a9ea12cb8ab617d1cf10a4ed391e65047d8f915d564d32da4741bc8d1396045d5b93062faad85045d2b6d38c795953cbd9715941ea429330f25c4ba92e0ad97a3a49aafa9e86b0f61fc9b83be6984898a69cc787b3265b42f88711a5ecbe87f282599396645b4629420bd16a56c4293323c7d85a8de10c5091d27a4dc3d87f0c221c2f87911a6643591613554cac8acb3672cd09b337274cd28c52ea26a398a98bd64c565670f521464c9a8aa2e212d8b15d17a214d691d3a65d4dc9676042b26996634e1f2c9ae61ce3a45987360c34c21c5cd1d3767391a2b23e4c59cb2e6794be969326b687a846ab2bc8fb06655d5bc54d8b1426c4e58970c66a4c884d3066cc179850bd5f4d186b0f61fcb69973723e47d91d1354dd3b07a84b5f46c8e7ab2156469b90c23ecb897963c3d49baf62da23c0a8bd0e65f48e97126e6fcbd90f56c2446c8be896b2825abe3c62fa739bb0beaba108b488e2b23a5351a116a1cc830e93e44cd7109e25c3f86b38e60c5087b26e5ccbd88d34637841857c8f34d3d30456c0ea7a8d92b63e4a788d0fe104ba87d18a5585e9d221e2a84b33e4dc458fb2be38587))))))))))))))))))))
(br 77
(br 46
(k 2 1 0x59939)
(br 67
(k 5 21 0xb521e194348af9aa45c7d88132a1342191d0fa16ca098d17e1dcb093b06339c2f547)
(br 190
(k 6 29 0x578f91722844995330e3244a85e96a39c54cab0cf2cc2ac811636247d96d32a13453d610b51549b8f52ca3543ed471e64cc8e93b)
(br 186
(k 4 11 0x1824dc688ab1e63eccb9b5172474a398d)
(br 198
(k 7 31 0x5793718767cd0a821aac48a0b32142bc848ac2644504990ca16cde8a9ab62825b87d8af4e4504b515b53c2847a83996ac282fd1d28c1326286d17e66c328fb1aa4a9810f33e44759319e1aa3e47dac613b574b68d12b6ab8166ccad2614e49726c85a962196b88a79164cc3a53d)
(br 121
(k 7 32 0x30a5dcaf14764c7c9bd2d217c3983f11e60c9995916e65c559158d517217c4dd835fc4e58f0b69873e474a9e0f6ce86b08e95e63ca0b321fc15e2e5870f2474da9832b2284cc87b1061fca799728c2dc8505995e64c3f8d133628c9986d25416eae87b0be6649a87f3266482f42da82574ce8ab32e4d4c08a126e17ccc8a325c112578c50fa6595333e05b53ccf)
(br 176
(k 7 38 0xaf0c13ec2f4ae93961c61d892ca3063ed9918554c2ccb68da43c2eeae9535a430aa3b02cc85b3120fc4a8531a274ce39e33ae7142389337e68c5ba0b0f643c41ab613518a6ca9e1827c82f4f933c3eca31472a6ed8b92c61f66483f8cf2f2254da8b92b6ab86949c9832b61cc7c97a624f487919254cb499133228c9b97921e67d9311a2724595923a4f4588cb)
(br 192
(k 6 43 0x17323a17ccb847276594c19f32be615592b69b98b31e194d386ca8e45cd184f29e16c7c89b99e3d4365570c89cecf8678ab25c6ad390aa2c4b888b14658c659332d213939cb911a4f42f4e9)
(br 101
(k 5 25 0x4d3d4648b70ee8e8cf26a234498670f24f4c987f2822f487857b2217aca9653125b45884295621e688e7)
(br 153
(k 1 0 0xd9)
(br 59
(k 4 13 0x1a4218972be2a6878b927655c8b88d1ea1fc9e8af)
(k 9 42 0x219665790f0fb356608598fa16b2a6b4b26386a384d5533240c12bc879535cd573360e9305a310f15619814cf521e45835668c7a87d336314f0855316ae95737e4f42d87f28273932182468558431663e4a098928ed384dd5325c39c1d260aa64189a90f1cc1cc4196e0c114257d531924749e9710fe0c93d4ab0e64ecfb8c558c07d54c5a4d50b34dce71e43a46a9622824dc069ad27a182b682dc8795e5e93510f66c225a30d969c254bf0d522c2bd890d954cb89471f2324b907a96928255cd92c63e45a4d53443d438e6658f1a157462cb6aee82cb989534e3443c86a9922dcd90fb22c3ec7d2d62343a53d0d94dc4ec732e2c186085b0c13e4459692bead8365392da3049b9a734215330423aae1aa23a6c942156e08559532ae4dc7c85532a684ac91d5e4b88d698934260c688371565c48e8530d939d5d07b1f243c60aee66c3044f4d530621eae873b461ce2a887b2a2a6e28473366249b9713424b86a9c123a3e49e9d30a60f4df87528223591132053304b10b19b2ad87398a2d26482bcab1e4338fb27651d970c99d23547d8e70b65c4a08b927a2043e85711a2ba3c87367c1f23645e9aa1841eac5aa61f6c48e1b3e27a4199b1161693d5711020cf4dc7d0ce1f6368a9a821b26889928e2c44687310a1e4878c51725187d90f0d53044a99715620c588c92c656ca0845aa63e4b515d2a628ca387daf212ead8b10bf324b893d1ea2349b8f90fa58c3785ba1e11ccbb0e0c5abe61c5954726e70ce73124e42bc6b09e1fd0599b1823445e9ad36e3a4e39a536262cc39a726a78ccbaba6c8738bd34e64ddb19956c2acb98b60bd2fd630fb68c588c90d928c468ada1e3d49e9575fc17a474e91ce684354a30ce2c4e78c50e65c45a97f28e324ab8c1b0e1e54f15d27262cd19690b321ea98a99a24eca787f0bf21e474ab36a4f48b8c916258c7a84f153134468f917a30493))))))))))))
(br 80
(br 100
(k 4 10 0x7d3847a8971e631487877574748f9)
(br 121
(k 6 32 0x28e5bab29c9023e41f87f34e1ecc19411066bc4286b0be194354cb31e1b4354cf1560dacc99f0f96042bc4097219e5fc953261aa2dd8d15919eb38930cf53c62953)
(br 69
(k 7 33 0xb50ab39cb510e6855d3548e89c91a2e6315810f525c564532de185254e90e92f426a7395618aa385590a112b68478c51ea0142696510a164559713ca6e499af21f6b188e97215e1ac7304d12a2ac7906286726a2543f8e90be1ace724c2fc469332da2e49d8932ca21ca30f52cc3d46293260867b1216a4085ab1a1f67c8b10ba1f470941)
(k 9 46 0x4dc3547d96612abd8ab22eac94128e175e527a384d797b31e6e4cd8970ee55c182bb9f6cc8d28af1f4cb99514727ac99670ae9aab694f19916d2443eaa61823484aab60af16a644a78fb5744b8c161c3045590f0b2474a9af20c624da30d93e4474a0b1616e4186090e0595b4bc91d2e40e716e4e4915753504287d4dca39d130a4d49c8f922e2e44756d6041c3574b59b2b78558ae8ba304a31ea3060ce12ae49fd1ea18c2290611709a219562be9e9b909547457441b4623aa0828caf11e665790812242d45b0ab63ccd96709b8ab2bd730c12fc23dab13d156c989eb2a3e4504dcada1465b89e9723663e58103d96d2bcb306caba2243287b23a3e8518b321c304690ba6782de4a95b364879531415b443d9515d23a6bc608aea1e64c3495b33265427b4e23a5c88729e1f2c087d98f30aaf86ca764cc498730f21dc4cac62b64e4575531a569c5759931e6bcc99810e15bc39cb710e504ca96d0af2accb09d935364a09932ca6847a8664a799e32d391aa4f42bd8105f9c27d8691f2c682bc5f9b22e42c98126a2dc9b9af07d25419ccf0af28c2bd6f08a0b33553d0b332c3d4c187d1461ceb693d31e69cc59412ce164a98930ee4cc449560cc98130a73adac98cc9f61f617e4aac60cf0fa4aa9e3168e83e9f2c487a8f921e2ac2d4d5282204c68e10ba1dc7dae20ba1ce6c87b11d3041565c55d0cf3846d06d604a08f93142ba7487485120c438cb18a5e4b68ab166be8488658e71221965188710a2ac628429793165bcb32da608811ea634a085b0fa1dc8d0d528212a5a95b2c419c23a738d51466088792611e2b85d0ca1aaa38b90ee1ac6285b1622045f9411563ecbd))))
(br 85
(br 103
(k 8 26 0x27a4746c853cc15b45a46c8e159c4e45d0f51c2ae8354d921ec186891219919c3e4b92cc64d37039d692723e4c122c2e45b0fa29e27aac96d26a3644d55d23a5a87a86f2c41c23e9693242e4cc8952ba1c2458f517e184589771f226a378c92de58d7d0d9167224cb0478d93049a84f4c134c5f4b50f91f4a08cb2c22c4a308e92a73c1ac7d21e4dc598209161ea5188d07d504b7068a7a62ca784723a1ea3e8369b23043d8cb2bc1bd4e55d2d26345786c95b2dcb08c10e22fcbe87cab22b2475815e43642e46c8b521e7a86d0b93046487a91632c970bf0c11ce7aaea16a304c515d1ce3849b9751624f4b48f916656c5b8bf11222c81)
(br 95
(k 7 41 0x344338b091631424c872e24d419d530c553c5dd5b0fe0d9354652de60881264b786533623cb49172b60e2b28831260fcd49af29e654a98613c26d45c9892142bcbd0b35043553d08b2fa5c41caf2126354b10af634b38cb0de324b18e10af2b61ec6896730a54ca79c518a4a8738b617a384a30ad8fb2d23386f26e2e842aea1b27c90f)
(br 72
(k 9 41 0x268ea479350e71f25b8be499370f919424c630f91e43e45315d26a458b495d6642786f1351b43e53313564c2e55909d9ce1ce879321722ba688ba0f317d7b0f31ec2d273b061a639d7302dcf55a47d2ee06b34c11e6097aa38fb07c9a62dc3e88b27a51c8787b2541827395d0932f4519bf2765bcb19731f2a985c95d2342dc4d4878a9aee2b29d94739c2dcf92f624c3d9731f63ccb30798f922e2646a9f3266674d927a1f6609832a664cb983f26e12687ace0da2f4ae93932217a2e44296d0fa7a8f30c15dd7514734a5a44c9d935e1743c95d27660c1726aab25ec5796f2c65cc9b96727a0ec2d8950892dc378f90c21f2798970f63ecb50b33020faa79992de5cc3796308e1b4349d31f259c5195322e15934d0f27a4dd5b0459f336a5b53512a5a49d8af08e594388451aa1b47d85a9ea59c5949e8b93cc4f56326e1f2bbafa1f21b45749527a22cbe86908f2bc2ccb50f65d47db1a11e584798b90ce5bc1d93b27253c1688b2c65f4328870de24c3e93d11a6348b8b31f63f87ccd109543c318bda2e3e4b78730de14c518652ce5f4b18990fa5d49e82d1161745a88711a6349d8fb20c43c3c9910de3d45797d2ea21c459670ca2342385327a53c3e8b52c63e43655b2043ccb105a9a63e4e1)
(br 96
(k 9 36 0x5a49e8bd1a21eac0822b9e184ce8a990a2d4ac83f8f54747c9372ba3ec3985a48f3022e54f09b94723cf98d52b654c8d1350b723c9c8e228e1cc63d792722388e98a0e764cbf9bb10a3ecb493b27a61c878f5316574a78b72bc2a634cf532428e1cc9d9ce1fcbc8af172458ac87f11a73cae8b326e54d730368d32a62e4f55bc332dc8579121fc7d98526a5e4ac8c5272574b9afa15d4ec7c8fb1921b465ac62ba23a0fc3d95308e194348af364ba8b52f61fca790f26a3e453c6d1bc3147a8b9177234428c92de58c238690c64745654f2a6c187a91d1f61b46594629e5d445caca7a15eae97d0b93d41ea9eb1e2ba4b85c98a58c338bbad20d6b98ba8de196518bd0d33241ac7f14f54c7c96f1f65e57105c8d90da5d4d31f6b386c94f10a27a87849ad218aba862afa2f46496f0de5c4bc8a32c659ca98f90dab084e4498d5196dc8b6ab25745fd770b51eaba8be96d0d114c108cb0f662832cbf9ce2e48513347411ea788e2669b869a7621eb386f06b1cc43c2714f2dc4187395e106b0897116196b786594658ca39731f21fc870e71814e4c89772fe2642bd7910a324c18a30ca59cb99372de58cb08fb11a1fcb1)
(br 125
(k 4 12 0x798530ce1c4ce8a31aa1bc9c8e11325bc7cd17)
(br 65
(k 5 15 0x1c2878c79ce224b18c55a4af28e28c378999f25f43e93d11a22cba887)
(br 69
(k 6 29 0x4cc428c52cc1ea5a9123cc2f8b108525c21cf922e698af0d30fc2e47c8c20d32d4bd05a9ce318ad86f11c56d7b18515ec19730b49392ce61cb99c737623458b1ec98810861fc9b8579a2324a387b)
(br 186
(k 7 42 0x614ad8b5164229330de3cc7c8be95e2b6bf87396266c0f279ade1eab8862d4f2b6c08598f9614bc8beaba15e4c83cb420f234887ace10a218970af45cd30b55dc345830af5cc3456314121ed885c8af5ec3d4beb1a17a1f85795320443cc90b351c43d610af1fc2cd1d3324dc2f87b)
(k 9 46 0xf32bcb69b264c4a9f30e74ec299c10ea1f44693714f6346a9332b26046491d27a2da62cd98c907995e5e90f3264749d9f30ba4f4b506c9f24c8628891a2614e0aba1a63659d1692b27cc9b93d21e3d43d55d2c24d48509522ea3853d695c4708879471375657708f1fc1ea32c5e8d118a15e338f9364810990a39b21b2b09590f9314970fe4dc87af23c623cae9b330a5c4b49810d312e5b8c92ee1a6bc9591f212e3fab60f52dc5b4f91e64dc999470a64f41f98131a2343e5795cc3cc3997128e174ae87c90a1a64b9771025ec9b8430da1fc498e10c611cc091718a19c6f02d4f50f31f44b84918a19c3198d0d210cc99612665c4b990f34c8e8e159c5bc7c98521e272bb8a32e230e9d8a791a0e49e9670de4d4428c92b6c18738878a0ade16e378a092e63c43d5904798a4a85b8e763451d7108e45cd30d92042dc9326e5dc3f8f91e6384b305c93918d1eab48430e7564b09173422bc4b9a63e42ca9c9e61121f8698be1c2bd8ad95d32423c87ace192bb8738fe1ce40859a3a27a349830e75cd7d1a7033b162b6e1a9e35e06cb69412e2598472ce15c53d872e608f3c6739593225b4648172e6584e684732e384c58cb63c2998310f6ec61c9abe622eb786f0971b27986c90222ea39771463e4df87f0be4755303cc7c91e6243186b3647b07a87913922e6993b5745fca9ada26ebd8a9b5e276b48798f61cea387f0b72fea083cd6922e579710891726886891728c4e47392a17243c7ab1e3e46753d0bc95e10a599172ee4685cafacc83e44f43e9332fa4756934cb889cb0216eae84a92e1fc34c8797a10c384810e131469c7b10f5dca991758c07aa1e19cb31f22dc4f45b9e628c16ab485a8f91bc890890478892d4af65c2bd730851a426a3c85c98a21887ace18ad0887b325841e4628b20fc15c5f12e51cb1842a2e6990e26a43c3cc7c96a3445c8810de3d4b1)))))))))
(br 88
(k 9 48 0x9106a9a6498c510f1cc354af0c112eb88a991a2ba3053b070aba31ab892a1712a6698fa1f2304aebca59c5c5770a99a65c4608735bc39c2f4d35fc34cba8b8b1ac98698c12eac791d0c126ebc8698c158434c4b85e9824c8ae86a9a651839c679a62985f88e8653047f0c11e4126628fb3cc314244304e73a42bd1d0913cc6a49e99e15e5a86a97e23adc84f58d5cc3f8be93b1ce3e4a796710f63434ab61e63c86a8c15c409a5ab0a1aab19755a434c6795b17a4dd9504d49734c1a6709263e45e8f30f20653a4cf21439c2f23e4cf1461ecb396f23a4cc4c8bd30443cd36042a6738cf0cf2bc3c8f931a1ec9a88534e604ca9a127a3ec4f4f36f41a639c608cf3545c5611e65b8bc9ea16a784cf22c298711ea1062c8a9ac2182e185fb2619e43867ab627a3c87a93d63c33c890f55bc3284a8aa27a9d8850de2343d4a30ee1ec7999523a1f42d87f1c2634b18f91262647d91e07d9aa4f45e9a662c33cb70a61d24c8f32e253c999ab0fb25c4e58f32a604bb9791ea1fcba8a31062143d8f926a4dcb088f6242f48785e9821fc218498a35f4bd9953022341ea8bade3146247aac6182b098d15e2dc3c8531e6384cb00308723c4a8971a6234e191d0521ec4296f0d32fc5b89c93212ac689eb2a1dcb39810d3584c497b1464dc11e609221eac78f919e3cc3f87d1c25983a49115e24c999892d21ce4b9750892643d8a31e61aac287f2ee23cb18fb2e430254cb088d05a31454c6d0e75dc39d5732e0daf298334e6b4f99ab29e6f4ba96b2f233c9a982099304b70b3634b889e8fa59c2bcfb1721945196f0f61dc8b8f93121fcb18c99e6b6835ea999634cb084795e1dc3e85b1f2384798b92f61fc3d8a30f3355470d31f216a608f532434c5c89db1a14cbf9cd27a2643d8693662cc328e11f6a087a8489d22e4228bf26a324b895320434cd1)
(br 95
(br 100
(k 2 2 0x1f6578c1)
(br 186
(k 6 31 0x2bc878249225c4448630fe17cc497b1721ac378710b523a68821cb35b4b08cf0b619e4b8771f228cb19672de204a098d0ba3ec33cd3)
(br 182
(k 7 31 0xb52f66a9bd0d35bc9994f2bc1aa578f96442cc5d2b66e4a98a98d121c584a0b4e166468b49161f63286c96e29e665650d933c3659b1932dec088e9614f417a7daf22822bc7c94617a112739721812cd7d0fb58c2bd710f959c878cb)
(br 184
(k 6 35 0x1bc21d593146a8448b92fab486a93713422d4f09320c23d350fb29ec385caca614ad8852a616e3f8d321e59cbc8cf12e28cb18cb3047c85d31a5bc302698f938439c652c22045e941)
(br 75
(k 6 21 0x59c3188e97220c2359911d644a78578e95746586cb1a2ba5b85c88a2ba4a93d0d35f42cd5b0c11544396526e22c3050f)
(br 91
(k 5 13 0xfb172264204b30995e4be8410bd2d43586c98a43c2cc6090e1724a8cb)
(br 190
(k 7 33 0x7396a674d505a28c9a9a72f670cd696112a3e45c9632ce1d22e4a9ae65bc575891396341229c9c22b2a384985c9a6c0860af20af664c0a6e33a3a4c08ba2f43f90f19e1ce1ce4499606e4ec3590f0fe5bcb1989196384c68b917a174bd9870ee16c7c9471f6bb881)
(br 101
(k 3 3 0x1822d4518e7)
(br 81
(k 7 26 0x698ba354d90af2d42d57910f60c2d48316f64c43d7726a3447c9b905a95e5e88e8e9276468478cf3141c26359d2fe20533056cd3575472f636a27a3784b3266e4b195328e5843888526a344a08c561c34cae98d08956c4594111a3443f9530da43c9909119e3e4651723042cc468c119ec081d2ad9c2a7937)
(k 9 36 0x3e4d95844f4da95f1a2585690c12d266cb287f26a51c354d9664475a70d528e6058704aa7ace81259310a1aa504d94dc564475615e41ce5e84691d5a553276e79390932d44587f0f60b09aa579821732ce170b377c2cc910fb2f4584d1137214604c517354c1666a8b52a6b4857c8f5e426e48b4e1a6f28d08b4b0a0fc3d9793026446285d10e69ca38695945a59b0d11949aaba2724f41bd5d2f26bc4f48eac21c2c985989669ca09350ba54c2bcbd60c5cc9c9810d916a73995045a7264da70e766c2cdbd0739c24a93517a2c24f4f90318b539d690bd16a2e5831c30c12cc73b0e182094bf99911a78cdc9952ca69ccd9590aa33a7caf21723f86507ead82fe5a4adaba2f47085f30e738f953c54cb08bd15324c018fb172b3816660981276684de9a726a1822185f36a4f4b086930e57ce710a15d364d89f33664ccc3841a8e6fc9e88517a5786517256c3f85b5dc1c29c93b15d5645654f0ee0961f9410fe6e4428bd26a2e4bc99328e34e235991f63e57b0354d32cc574af1f223ada99b2ce654c0873a9e4d4de83f27a2e43281955d1ec3f9336342ba5849a82d1063ecaf0d26bcc985f12a634585691472f4d383707e6d4a082a93728e4885d06a96639eb098d282cc88e97259c23c8519354c7c95b29e408168e11b2304b0847b861fc2188329e2149a8bd18a204bb9811a21b23dac6089364276599473544cd530b6184c183b2c65ccd183f0ca53c5c9411821827c8851392f43e47d94f0ca664b9ad215e408709411ec51d7708e9c211e3ecd931a53cbd98337a3149996908a3058106e1322f4d10c11fc2cc749064dc9aade166878244cc9b20f9364b51ce304cf))))))))))
(br 91
(br 179
(k 7 21 0x16a1e66c859a6e5bc5a97923cc10749825c893102182a787b0fe2d22ba5999616f34d5b0b50a79ea608b95f41ea608b91f26342d941254304b486092e26a6c8b30ce204bc85b32a32ca099e18225433d4160c2666993531a7e47987b196504c18b35c41a22e4d328263459aea09992e6c98a1593cca0ac22fe3ed77)
(br 101
(k 6 18 0xd92bc268d10ee24c61cc515d51c2057d0b187925d5b0d35c4c085aaea07927a4b96612e5e85bc9721411e6c88b95e344990ae95e1e4264e75842d487)
(br 76
(k 8 30 0xd32f4d923a1b2399125c9a61fcce8af22e4d4b78f93043049990f61c25c5b0799a6458699463ec2ccc90e7272ba8e90749665dc43d7f57413362c459ce1727ca9e16b172738459a21d27c8609ea182519772f660c2f87f1926749bab61a21a29b8ce1661667990f2b63e4811611a22345cb1a2ae43c9d89ba662c23cc4b9b222c5e98a1821ea6c8e96143cc7392a0d33d4408c52b63ec3d4c10fb4dc1b2609ce5a80443996a25c6096121c2045c8d92ba58563)
(br 89
(k 7 33 0x62ce951cf55bcdc9853a64f46297b16b39c11e48afe43cbb860b060be338beb6621e34cf98878971f26cac20c11a6479a21ce9b9730fe11e798798b961c3ec3cc39922df84e4b68f534c8793750421e738a32dead8738fb5c43d44b8a32042ba6c86ca82c686a88f1a63d48d05c98239c9b9470d32443f92a0b91b27fd39282564688c53560b49b977192354cf0f5147214799711021fc4593718a80cac8772663ec26897282634870799b256c93)
(br 173
(k 7 29 0x1464f49a8c69355e4ac91d26e312b98b4afa5b4675652c23445e5710bd20439c570d31ce5a84b8a32c607cb28d536e5a42bb0611d146585631a335577169146ba85c9921d23d4b091712226e51b020b89df254d312e82c438c93b658c34d351462f4930d32c26fcba8c939a3445bd6b27ac387aa761d221e498a30f521c3d58d34e2dea798338278c3f8810f65d57f0971d239c459b736615c4aa8e1ce24cc50b55ec34473)
(br 184
(k 7 24 0x2d224c51cf912e7391d2ea0e69e89baba5cc3457b2da5dc5e9650f53541d2c787f0d51721cd4f10e5d467ad21a6354c93045dcab9375e443c7c9811062148e8cf26e7e49a8c52ca5e4b68fb1f44f4f311d5042d24488510655ca38fb34e1d49a87b1dc2667cb1a1ea3cc7d8ba13d5a47c96d2ba5dc799792b24747d8ae306b0881)
(br 103
(k 8 33 0xe94e4ae85d0fe3446c85b31a11d3049e92e10f254d509e0b62f8304976041486cb2a020c8f1a20440985715e2243a8373d46a8e92546c9cb0d325c279412443647995d60c3d9d24591e674d585f30643cae98d0ba0833d49514f68c5f5790d96442789eb32182648488d96548e8cea8212a5a8872e6344acac60e925d750bd1b23cc9a9955dc1ac6706ca6e2e4d693d10e5d42787f06e1ac2e97d1925e4b488531a19cb28d529e3e4479021820d63a46c9aa6042e88d2f23cc3f8878832044288728c5e43648f1aa28d6d0e931430561)
(br 177
(k 6 30 0x17b11e488b52fe7a97910a7ccca98331261c439a70e66b4b787929e5046c89eada0d368d5d0c143c2e58d08f3443d9770fe20462961)
(br 198
(k 5 18 0x9e8f92ba5046c8e721e2f29986cad61a6bf85cae618ab09b323a1ec4ecae9f61fc68975)
(br 187
(k 5 23 0xfb2bc4b9390ee5a49d9a73065b49e87f33a5f4648f91aa5fcc38a32de21c7a8ac95d18a344f3)
(br 71
(k 8 35 0x7aa72b49ab26e2d29e9790f67544b93b1f60f33d41266992a4ed5d15d29eb2834c9551c27a7c8e75642f50f0952141a61b8f90fe364c490f6644d43d8c91d425c0c25a8c92545d02c9aa3d4428fb2ba4685a4879572bc1ccc110a17c3c8fb2f21d4a390e06e25c748e700e07cda8831223543987d1124ec9b85728e16c6c87b21e3785c86c97d2f5810d35041725e8d51f61ec3c86f0fa4ccac93b2ca6642e4e75b43656122e1a626e4a8b52de1a6ce8d53442d4689a13e65bc228270ca0c2489610f90d6364970972342550f0d11723ec3dada126438730ee2248b8a60c12724743e95d34c24cd15d46bc4b87921e4084f43e9063e47db0630a1aa5e95d3ce3444cd3d0af5ac4f5410f6182c18810ae16a2e8698fb5b42e5473025848b14f2ba664d699d3865e4ed9b70ee754b29ab34e72ccd9352fe51cab93b17a3ccc5)
(k 9 44 0x1f23443d4d50ee36453d1d07d9aaae8c90e717221d7931212a3e87d8d913922c3ed5d58434c5c8ae1727986085854f25c7d97f0ee3d42c98270c34c9123a1a6c882cbba7f42e8652b21725e849af677c3e5990e7594629d93aa1ce418aeb12182bc86709a584799950ae4a87f06b12a688a7b0e2bac18c9077276ce86896ab48608fb1ec25c878b51f22548108e8f93643650f332a08d38d51b22d24ed8b2f2584585ad0b0a82c3887ade2d24757d0f91692556528e172c0821c955743ec4d0fb60c35a69b3a1fd850d30b90bd584c15d41a6609730b615c7a9793126044e47d0ee1d415eb08b08971724a82690e276c385733ab483e48e95e4e54117d2bac189c8bd35a574b29e728e23ab09d50fe6541298133a1c47a97909a5bc43b0a04baba4a8ba2720fe3a4c12344087d8f61d2ba8c917c474305390f523a4a95d0c91ec4690a29e2e45e8d689e84b3044b92a1b22e853cd322c4dd4111a3166883eaea1cc6648110a1ea878a7b065846287b28c2d4798d31f61ec364b90c525c2eaa39df26ac3860b0a1e63554f2fa5e56d))))))))))))
(br 195
(k 9 41 0x9e8d5322654369cd08e7149997523a25cbc9d118a1fc2cc3faa64d44e49eac21a6585930d36f47d859a8e06d31ab093d6941f669ae20d1584bb9bf2664ecc88d52f26f4e288b2d2634c19893264d49eada27a5fc5e56d66418f126af9662e254cd337a3ecd296d35e2c2a38a9aea11c3f8f93045ac304499aa1c2b0828e58495354af18d30a54c5cd612642ccbf9a22a651c49b7a2c2bd8ddba62a6f293515f5dc43cb486ab42628a395f67c5fdab07d11c3f83f0af3cc18c6506f1a62bc973460be3cd8309771ccdaba584429df2ba2ba4099d2f26342a9b536451d3d0be28e468ae9c266c1f57b1655c4368d12ea5dc399831ea54ccf8c12662a63850f28c2645c857a8e174d38672662764693d1c334e5a887ae61cecf9af0d9674b88bd2ea1b2a98354af0d9584a31a22be438b08d121e609961a63ec384a39bb04664c51c6595d2fe79831aa08d11ccd33465a45e48711a1f251cb906d10c51d8f1471ac51d772e22142d4b0aea3ecaf11635e32cc12a660c99870a1eb789d8b916954cbc97f316634dc821d5328cca8aeaf6314d08c6ae21c2e396d0bd584d29990cb6bc5c5470dd9ceba9b30af60c1229c9752c262470b262a6408f915d3cd7d1930585473647c9b131e27ab49af326579752a64cc878d13242042bc9721ecb8c793d26a2ca6c9bd3265e4d999733227a2e4b69853263e479979584aeb020be8892bcd30c532c5fda517d6342e5810e70de14c970f374c6487994660cb68e153c1a63e4be8bd1226742395e25cd386c90212ec687f116b1843c87ae6594bc9752bebf99732a6349d9772f675cd093529e5f470cc13360ecd18a7b4e17d2cd811161fc3283f39c3147314606539cba98d3d64e4409f30c653c970e72fec9887ade60cb19cf1923e55b0cb0e922e3846890eb3937)
(br 184
(k 9 43 0xda254d32b27e4c09633563247a85f56933cb2873a8e5bc388d50c291e29eb48952bc2fa7aa3a26abc84a8fe0d503c971a53e47d9772f64dc4dc24c99afa25c3e467b261cec184aae612e126689660b93421b49538a674b98b362c5f54708b1ec4dcbd1a316a53cd515964439c5e8f554c16a67ade6b415b354b48b4afa54c3f9ce16a6787497a15e56d97336166d58b4b027455d08f11625c298bd1942be344b35dc1a22b24a8d6172354b312ebd80af3d53d33d630cf5e454c8b84f27a1e45c8cf2f617a6649732c39cae85cad25e5651351ea5dc4aace28e7d87a9926082d6684e595b31e64cbd9573061ec67a6e51c69887aa62e40e622d4f1a2b49ce1ce2b99509a87d2ba5a99339e164659673a6654219f933260cd08d12d25ecbbaea1d2d68748b60826a815e5991a348b4aca182b78bd2c6324c5135172a79590a2674e195b11a1c4d296f2ae5d4d882d26a54c355472d433d790b51843d8ad8b626a348bd0f5172429950b531433c7f1a25942f4578f51f29b86a8e63ecbd9461ea11a5c98f18a1a28e9b10f64dcbd96734e54d088832ee6ac7d9932ca23aba9791f2c686995d15d2ca608a30ca624d28891535643e8c91f6172beada0c0a8e5787a92a2f46891d1af28eb295d2da4d4f30e91ea146574d52da0d4fc87b23a20c4a8c53561ea4b887aa617aa39370fe5e47d9a71f25dc770f50f543c5d0e72042ba69824d7d4f4e105d33a7448e8e12f26a4b69372f64d4d394727aa0961)
(br 81
(br 103
(k 9 52 0x3649b826eb58de4884a86e6e44dda313d614149b50c216c688878aea6e4589b9121ea2f59706caba9a8634d197729e6aafa1b23882388b20c34c4191a159365410af1fc2bc8506c97a3e4c691d2fa2149e86987e23a4685a9122b6c19372ee1fc8b8d10962fa3091e0e91aa4893966434c4dcb308f58c5305e9b23282f48f5d44e4c29d10ca43cda8b523a60ca09591d25dc44b360d933a7a860d3d5a43d57d0e91944698216623c7c8e90e92f42347a982194870bd0d534c4dcc105736465c533622a6c784e57755c54c9bade0fa32868b2a15d4dd9113964c26e7aafa0af34d8d0d950434d4f0d35d56508f0d95049e8d55b4112364aea724f42d47a8913544389ab3e122cc89a8da344879c7068aae578a9b7e1944f45ab362a6d189abae18f5a48523a17a6342fa821aa5056f034cbd25457a9e2ae9b8a990f16353d831410d2b681aa5f4d32d4530ab95e68d771371f266cab8655d427a7a84735254cb19dd0a226e4f5a517d1942987a90e5d43ca47ba253cdc96d11a474d1935112344c162c2aeae8f911a58c8e88737273c709912fa1393d47c9692d45759b1533cc575590f5282b28a0ada11d3658d0c15d57913726a2bc689921932f4244609b21d2699690ce6345749bafa1b2b6860aea1c2878beac6c08878af26a354565372da17aa08cc8a65f41486d27a2242d48d2ea66c1b86891621c1f4f920417a6c8d10c91aa698c15848f22e0d4ca9893066b4ef95d0d905ccf87f0f67ec0e90f09e71c3288910a1642d99939e0bcc294f3c6474c08713464d468d372ea144799530725644396131a5b43688d2f2204a092e05995e6a8ab8e14dc6098a16a304cb)
(k 8 43 0x2ea34c9d9470f357451d330fb5ec489413065988eb3216c7a864aae132c081c4bd24c1f8ce95d4f417a3e4c09e64187c9a21063ed770d3224315630bd1cc3690f05a966504c087d18a2e4cb10f2ba51c9d83f0b524c448c95f4584b790a23a5758d0f31fc0d52d48f0d5574389811f62145e90f2ee11c408830fe468798f95d43295e15ea78c5aa614c2f469ab60fa11e43cb51e657443cd11a31743e5750f96343cc6d0be164cd95b17a15e65874ac61a6b0868c8f21e4d479b0221e4c85790f17a42844a9e11e575470e6194bb8810fe4382bccb1221f2439820bd3042a69c8d934c4898121e62c7c94125c6043c9e13323d815c8f1e6314648532b645937))
(br 100
(k 8 41 0x87816d32cb345c970791f225c575473cc7a9ad6743f8ceaf61aa2297f2d66e4ab8aea6a10c2cc6f0b3384b98e927a43c2a9b30d324c7d8b4afa304225990c1214c195e21e2d45d08b8b523a51cd18832fe3cc1f9731f616c3b8892b6154b29991c26992a4dc26e4795312e678354b32a6174419af1352d4608bd27a53cb18fb12a4dc9905516907d6b4df97339a264bf84f2cc2999f30654cb389535e56c6794f2c655cb288521e305610798184af34cb55d443c2bcc122c1966c8ca15b4f48797222e43cd1)
(br 101
(k 8 28 0x7f19e4b8d30af0992d46cc265536341647d0af2242d42d26a069264f30349e6b087993b28ebd87f10a33cb306a9b327a5cc689992bcb0ad233a16a599261722d46c89eb1a5844754727654d770b90d32d57d05a9472cc4e5331a24383382d48796669ab628234cb687f1a233c4c86528e58479aea07996a6997a059126599392e4e095d09331e57c3faa62c25e8270967384c98a126bd9c707f3a423c21cbd21e3d4970b965c17a5743396509a73a9e26a2f41ce438da5857d07e33c33d6f0ca3645798216a354709612724ec69975126304a984397ab18c08f51c218267860b321aabd8608ca5ccb093b31a3cd67)
(br 177
(k 8 33 0x2e47c90f23a5f4cf02d4f51aa9e98259cb7887a6a21e39860926584564d92f212e3658d07a8972fa614cf18d3559d0689a6b687aaea31a3e4708ee1c261433c57ad6ae86793d15e2e4b088710a5e4218579d25e85a98d08725d330d3126364ae98a1aa4e4cb9ef32a624a796b31a11e2f9175fc13d3e43e95e4c8748e13ec0d9254cf05f46c92a1a4cf2e4b989331a5fc7d8430ee12cb095d0be4cda70278d52bc479af2ca564be8e127a57443a760459724b8f616a16abe85f3325ccc68932fe10c338730ee5b4ca86d2766dcae91d33a6fcb08f922ead83a4c117a31468969306644ba98d2ce6fc2585f2e6bb95d25c298912b659c4584a8be5cc1b82929e6442688d18a21c6a99908e344ac97d0d95a49e8853265b4b08f92ea2a6ce90215e25cb49611f24f42bc870f65b4be9c7326654c897333a12c4099931a11c7f)
(br 103
(br 179
(k 6 28 0xd934cf52d457d8108d68455db30f91143684307e11cb9867096644688e11691b25984dd8d5e41824aad60bd2d42e4f35f44086cb3226e3055d0b3584345750d917c2d8c5)
(br 96
(k 6 21 0x1a65f42d11a2f48e92a11c268670da1c46884b0ca2d60f65c95e5d420c69aba30a574bb98b0671aca9ae608e1b2748be1ce1d25798a13d2bd6d08326a26e5a8b95e41a22e47c90634d61)
(br 167
(k 6 31 0x5c9d2be8beac257c365e109121c63c710da67cda9ab4e4a08ae91a6546ac4e4b96341a657b2204796a3649566c34cc690a15ec08c6aca4742bd6d0ae4dcc18810fe5d46887b)
(k 9 57 0xe9364698689aa11626e5bcd19930aa35a5c9851161b44f58d2bc355a70d91a65a887b063448e87b254574878b2aae7647383934e68cdf99f32a63c409b13565bcc18c2a8235e63d690b977c3a47b3261aaa986a8ba4741b8d162c54cc69572b226e459930da19c3d91d5e44dc9c84e5572442c9b52f25a4a09536642cc2450f0952d4ae9375f40be4595f32a564dc97d35e55c1f81723a4dd5b0674bd22c3391d27a2ba2f57d3ce17d5ad8d0867ac199d334e64c3a9951aa4a86c8b51b43c6a9ade1222f84a99f114575a109eabaac81e91215c2723e8d209e92a7386923aad9b90ae966c883f05f53d3d5570956642d25cb463a4d30b91843f8d10f612cc19371024784785f0953ccc28470bc95eae9b91a21b22c83333e26ea08abb1a69ccc86905c9a61952545e90674874b6a0af565a315960cc984e48b106a995b65c16623a6c95ebb8ae8574d32d4c68b795eba85f4d366c2e45049e91e3556d07f1b24dc62cba90f2ccd19972ba5e42786731a5b58109c9a64f411e6996a2987cc59ae615ec599f0da1662e89b8b565ca999b2b6184c296f0d2644b69792825a4409773460ce56d8332604f2d47b0af1fc799950a63e42d29e95d0da19c8f0e9224664471a24683a4911a22d8368ae9af24465012a6997d31a9c8812e45a87b21e5749b832aea1fc468564d322c9709108f15e5e84e45a95723ce288d1d96acea97309e16a338530b54d44f5590856544d59130a1b4bb83b0f615c2a92a0864584789615e2cd3705e8b52548e96d2ca6e4ca9e334268c2a99f2ee56433af20ce40857491664172488b201b97247b2e16a7c83d48f3cc2d86515721e20c971a21723545f0fe4384e4489a64f44389e95e172ab86c92e2f2c095923a27ab685cafa1226644bab621ebaac20e9172584b315e43c2e85308f25c34cd51c21aa9b87b1a23e4c5))))
(br 187
(k 9 51 0xbfab21f42797532274cda9f336239eaf8f32661e65fd6b0914d4664d5b7a1ab5fd4710f5ec3f857031539564a3851d59364355b10d955c1d86c8ca1592cc7d0ac9664085cb2e2663f8fb27628e28e5fd5d3cc8786c95d2fa9a8ac8aeb321fcc8a0b4dc1e6598d104e794d694737e45c3e8e92d24ccbe8469722fade8770ae1949eb02068ab27390f6241bc4c84d37643c8505ea8e4dc9caea578871cc8787d3726fcca9851aa13cd485f08e5cc999393be332b58acb221e6b6879af216a9a88784e6f4dd9b51ea376af8429472662e4af93d3a26ec9c8f517a4a86aafa6244f56927621ebd87f0ae59c8bb3e10611279b4627651d6f06ca6628e2cc68d3b0fe3d4f325c2d45c89510e16b67d3331e1b43e9753a219d23c5a9221827a96d0c60acdd8c7b161ea43c9dbb66d44ed7d0f325cb384385f22e6ed5f2de15c3f97b14c2ba08f355592cce115f0c09826ec354af1022146c9cb32e575590d15d45d45d07615c2596f1ea62c9a96717a3848b96d276c186cb1a27a57da706946c8bd39c3cd9d2fa598fb0f319443cd50ae77c4a8bea7269cc48f53165bcb49972da45c4d55727a66cb38e131ac982444c8609721f4fd86f2c2224c497510a1e66891d0ee63c5e8c9a8e2baef860afa0dc58451c735ac5f53b15945c8f0b921e2f83e9c215cb787b2e61fcdf95f54c20c3147d8f50fe604da98d322474f316c51c419f20fa5ed5b)
(br 173
(k 8 49 0xb90e123c5755333e2ba4c86989233e4188b15d384264691e117c468ae9aa272e99f342e4784f1392e4c29bd09e95d2cc9a8992545a5951a72a6cb86a9a151c2e44c9695d41324797d55c1471f4b553c43de305f48f17a5ac062f233eab92e06f70d830e13863d870af61b29b833e609a64dc2b90f2d25ecf189705760cbeb020d911657cc091e5f4ae8f542e5cc6a8633765d44b9570d180c4ed9729e1ecf19832f64dd8d08f172344218970becd81a24795328e604b568c34cbe90f1c247460547346254bd89a939406c6849aae2facd89db060dc3d97311669c2f5371471a64b9bf1eac98478951722d82fe69a7a6740debf8d35742cdb910f13cc48771c278cc69752ca69c6c96d16d64c25e030f621e3657b0e122ccd85732e55cd185b26ecc9ce15f25c6509c90e3983645e92e1f8bf90f204575670fe5bc7c9cf)
(br 89
(br 63
(k 0 0 0x0)
(br 121
(k 6 24 0x6656d3023e4c193536633ab78a097a1742d49533e4e41dcbf9d33062d439ddf26a5ccb5981272ae8585412de604c788936ab484b8a62bac69670b20dc428afa6e54c7a8d1)
(br 124
(k 5 22 0x1c2b08550f25f4459990e24ccb498d1d23d49e891172304cf8852a65d49a9a7)
(br 179
(k 2 1 0xe12f4f5)
(br 64
(k 7 30 0x2f55d28e584dc96d2be183122474c895e34ad22f4ae8770667cccf83734e5e4c199116a1c49c95f5ac574da90f6344ec9707954c6848e9c217a43c851ea21c1bc5c8e121e4a85b53b28e57c8e8fa2c2be88b2ea2342553d)
(br 186
(k 6 27 0x11ea98f53227fc51d652d49c87d12635e628770a9b1e6bd692be68417a60ac216a2b8d798569c18a60b322bebf862a6e0ea57d5d13921ec685eb0628ebd8268f67396f)
(br 183
(k 6 27 0x33a614365592765cc4384796a31ac98390ba54ccf85318a7bc218850b25a4488f51821d2878bd26a5b468981)
(br 190
(k 7 26 0xbd4e4449b72f66ec4a98b37e5acd088785a4747955d30221e488dc9ea1f42e816a6a6242b8e134e182af8af95d16954cb689ab122c2ac86ab322c2b59c70d56747084e56164c51d850e26e47d8ae848ab25787395928e69cae8e1122b28b085e922b99a61692d46acd38e92458d)
(k 9 35 0x28212a9e8afa721dce08f50af9ce4b9a737a6b41f470a8e23a5b49913d6742bc6842feac9aa7390f37a5ecc19730f6794d3aba1a72da6f4ae9ce51d5315d0acac22c8b512a488aea6a2ba2c2a394132a2d47482d1f6474f29af37a6e43b9653061f46297b1725a4bd0e92a66f4cc8331ea5ecb69730f64d44889a97a0bc358e128e17c2b8b922c4f4332acbca4d4b087396a244459a715d2f43e85a8ba3ec2d4e10ae51c4b90e2a61aa73d5d0bd5a4d115f3c61c2a983b8d0abad38afafe0ba488970ae498dc9352c22d2b698b35a2da4989a8f65ec4591d34a384564af1615cca393d64c4e4a09171ea51c2c2b9965594e09b53a6384e688d3ae6dc7489937e6b4ed93334ec59c714128e594ed9a71ea6a4bdb0a23aca9b90da738608354b534c585853721dc7a96563c9a8578a39cec98a093966437a5eaf21b234d6d14767463cc2aa6b586155d15d364a98ae91a2ba3d83c8fa6b4ca86cb1e266df854cd92f45ed833162a6c988ea829b854ccc9ab376c7887bbe6244393b34221eb09831a20d32feb5aba16a43c8b13b342b68a09a131e488d0a6a1ab364930b48b49d215c4b9330c66bce4a1739e5fc8e9a123c57b26266bd8878f60d31e44ab7a4dd8d0609392ba684ca8830062f45acd908d4f423c1708714cbc9832f623a182379320913643a8ba1323e85b535224de811cd91324d41c86f10e4a86c90f27a498aea8e1b25a4770d122c11e6c92e7387b2140fa708b98999d33b2644349c94f4a39851a627ab09a72f22c24d468aba2be51c970531f45856d1792c251c7496d22c23aa3834b16c996939c4f58d1731b24ed9d15f3d581)))))))))
(k 9 45 0x364254449ce64cb78673225fc238fb2b21ceb686d28e474ae97321e1f24484a92e584e6879364735352b21d42a90f0d1574c88bc86d2ba3668e89ab2a2b2c99c3322cb89caca1f2a383a47c95d5a57f0491a2b685ea7a0d22242e4f92442f49c8972642e4d996a07d9b27c96d5cc5bc7c88792e43843c972343cc7c90f03d39c8503649525cb59652de5b58d11d37a64c999590ea1e4429cd31a65cbc95d2da4f44693b0c6345831165785a49e8830f92647d99110e4e423c8d3721aac685e90a5ecc194111624c8795ece84a83a49512e674c486d072655089b92761c4e89734e41a64bb421ce349c10d357443c59322172b085d1025e4a39355f4d385a4b905c9e66a8f64dc43d670d51b270823c798c6a6a66cc19732ce1543c8750d35b42e88b0ca1ecac9f20b92f45a92e11e25c36afa69cae9376042ba689396640408d2738d30aa1245a9990f21024a97d11a5781f6469a62d4d3879afa1742c87b1026645c9f216a6888b09343c4c9371c26287984f2b25e4b699f2ce194389571d222cd38674d35a42d5855d422e4b9472ea6b48e96d33264cb79670be4d4ce90f54c574530e917d3322444f55d15d5b43455f17a29ec58b9afe234dd9932761b2a3874b222e6b285cb022144486513270c132254be91e45c2284b08636a459a109a214d393917a0fc328691816644b9a617d2b247af23425747a8d53864ecbf9853264e43d95f10a6ec4496517a9b85c95d2fa45c4caea0de355830d91167d86988d2d21142697d0ce4dcae9392f23645e9830c53ec1c98534e1ed6108f09523a5c8b208d2ba4793534e5843483f36a4e45e89754c08512e47972299ce5bc7c9821823447f)))))))))))))))))))))))))))))
(vacT 133))))
(pb 3
(pb 4
(pb 5
(up (k 0 0 0x0))
(vacT 133))
(pb 5
(up (br 166
(k 9 47 0xe15ed5d61c7c899afa71c5a56313329c408bf1336341ceab95a2b2c296137216955c578ce93a548998e7316684679b90ee2a4bd98d37a474f99ad60463899b4615e4cc9f0e71e4d59352226f8b4a6e15e28a7092a624515bb27a302302549336442fd6b0a91be688739fe3bc5289b9571be384384618d35cc37c5fac626e568619a21a2d58a998a1fe3846f9521c23fcd48ad35661cb9b022e41861ec5f9c539614d372ec4dca30e11422144e85d18e6047d1662ba3bcc38c358434d6d18711a34c73d691be588c094a1be4b86b4ac8813d22a4dd9c14dc618a32dc678db2b632c8b9673340be8f9515572b66987d1363444f8813465ace38ef1963346ad371262cc4a91d14a504b9b3604fb0e2c4d58d114e28d373ca80ce3a0710e67ccb8530f62dc659850ce734be89b1aa62c478f92a658c599cf2da29473b061a661cd599f2f61643987d11e2bcf30e12d6644518c510a564409452a65b45d95714e2dc5899b1a258c4e8a5196bb89b97715d3845985312a73cd498b15a294ca96330e67cd69532aebf8699451de3fcbc8d12da24c9a8f9132294409891c26147397d1361bc58869952604598cb2fe5dcb188f3d413a574519a62d6778bb111164385770e24d44f89710224cbe8c51f232c3e8b714a39cbd0cd1815dc6f97d28232c8b9c30d328ac38bb0d35cc354a50ff2544b8ef1264f4dd8bd1663d4b395b2ac37c4a8d3436734388991aa4d4549971020973fcb718d294be9c719624c4d8870f62cc4791735636c5f8c72da504ad8cf27a18eb397f23a5dcb1b4e4bcaf965)
(br 106
(k 9 64 0x738f910e5757b31e62c31c30af25c42b2124cd2bcd589b8f61e65c47d1372b4c6857ada122378991452e4628c11ce28a478cfb0e1826f5b31be3e4398d14cc334a28df30e10eb9b4619a1ce6f9621825ec2c4a99bec28304870cd2bcdd8891a261c638730fa66cca88b1f25c44dcc32cc4dcb998b12a19a598698df30c688b12744dc698779ea654d999b30e1a65797b2da37c650a29bd1122746b57b0c59a65986fae23444cab26ac889851822e4c687330e5b5a50a993351462d371ea4d8ae8a29be5a86f8f322213361c449e11e62547a9b53466bcb996f16671c4c8f93526144e97b362c7b261534dd770af1e634c2e4df1ea648b4a3a07aa8ab4ac61675a4999a52ee264638e115a3e4d19631865cc4a8f31ea5bc648b3222cc8378e733c4dd7f0df2a6d38578ae91739d5b0a133a13a2fc3d91d07273b221bd0c732a2bcd3564b896733e1ec4d8c12f62ba4798534e3447c9992fe1ccb69635ac30c2bcd31ce9e8a98739a6334578ee1de5b84b9262f62d639c6fa8a5d8c78d98278f913ab98cd126698e732c5646fb0617217e739b60ef63d3b0e11a65e8668df584979892ca2949a95f)
(br 104
(br 151
(k 0 0 0x0)
(br 142
(k 0 0 0x0)
(br 82
(k 6 50 0x27654c5c8a906230c429cf2ea595393aa1545b89336620c349110fe684c999932a1ac4a99b2e62cc3096b2ee55cbd95915a3245e8ef3823fc678cb26a59c799bd2b63046d937)
(k 9 56 0x2ae2d20b495ec796f1969c9bd38213a2e49bafa2a6f98668df65c5dab2272f08bab1a272d59a309ba72cf870823cf54e4951370cd1829c9866c43a69c89c8b3334779ad17665c67d8d0e737c30d7d0d26c470b2269c2daa99376843d431caf1726c4c68b31f2384d289918628ce09ad3a64dc499c536a5f45b8ef6542726f8cd2b42de39eabab24dc658c71e66b4558b797ebd89b9730ef5f45eaca1c237c2e8b71763227a8c692a33c778810c8ae6669690cd67d99312137335711335fc0b34dccd5ac55c9c96a133564ba97d166272c98bd1762d43356b19f24c6586faca19ac69a7312784d5aba1691beab95d17e54c7096117a3286f9fe2b25ccba8df146704618e132624c5c8ad1961945e93756c34d412761692fc998e71665c45e9f31862ec6597322e74c7793726ac1879870ade4dcd68c7b4a9c9750d26ac1984d1a5574888c534c378f917a784de9b116a3aea98df0acad2cd89cac269cef97f18227c678ef15d1be738ae93967c5bc8b97f34a70c608cf0d6584b68e764c4dcc8b421372ae9c97605bbe654cd35ac37d891375c44dc9cb1a2729a86985ea72be859b061be7f93b282c58cf8709ea7845a9413126aca98952ca2f4ae8c717632cbe8c3126196c18ff276af8be87f95e4ec34d41366266b089315b69456c5f2e22ec5c87ab161a6af83353355c5847999336e5bcbfad6c383353b1ea2c254c57a662ccaf8b719624cb88ad2a44dd770a08e12fa2b23d55f2d22a4ab98733e5fcc18bb3ca6444e85888737c2fd3b4e43498d13233cb88c1196b186f87a99a274d49a517a0e6599ad0e76c4cc866b2256c5b8c6a212644f8ef312574be8ab98636256da716364c37ca30da33c4099f3065fc9b8cb1fe6d86f9530d3564b19921ea2de669633322dc799771c230d67))))
(br 175
(br 119
(k 3 3 0x282564c0987)
(br 179
(k 2 1 0x13b5accb)
(br 151
(k 4 5 0x6d9b6a08a097622cc58c5)
(br 193
(k 6 33 0x45c7eac61c2ae9df0e61dc4f8c3956714d499d34239c39d590c3b822a4bb15d32430cf90c3adaad96b1632b262cd58f931abe830d595ec5b4c3b0216a3e4ff16630e8e9112ee6145e89526e2c67a973)
(br 187
(k 4 6 0x58ca98be5f5d726e5bc6195b)
(br 172
(k 6 37 0x19a6e4d28713858b1725d4cb9a30be6d44286105a0e7575730df1ce568c59761a66d86993a4ec7f96317e12a4c86f98e10ec099f0df5f44f89b0952c4bf89d9631b458c810f5644498a5)
(br 127
(k 2 2 0x186668e1)
(br 192
(k 5 21 0x6446f8be9fa39cad8adaf62945589b23a61ce09630c138658ccf9b535ac7854b92444c29ab2d6634b895d)
(br 77
(k 6 16 0xb1ab6a08baadac78b1afa0cb58d9733627aab8b68bf2ae505910c130ec685f56331c2fd9d1562762d8a097617ed08e7)
(br 82
(k 6 28 0x2a4771966749d8cd09a33c3f4a13422823f58b3be16a608b09793ce3f4ba97d64442a724447a8932e61ac36cbd12a4dc58cc913b1faad840a3a2cc55985)
(br 103
(k 6 29 0xc71a6b18db142644e299b2fe2ecef99d2c26344f89910a73c7a8910b9254599f33422f4b98c79632e65b42a57d2f25fc4f96f0fa11c3086d0f667c1d8811822f4b0b161823353b0e12fc62cab)
(br 124
(k 4 11 0x1c25a9ea1f4d088517631430cad2b667c6093b)
(br 208
(k 7 42 0xa98794e4ae91117618c3b8cb12e7343798909217ab49a6276d189d9be1a62f69c93730c2e6668b227ae889e96965c34cb99bb674334708c93127cc56b222764c867cc927c09e1bcf51fa3349d0f51892f5c11b931e334ab16171c3f57f0f55ac30d8513d5d46288b1912fc638c113d5b44f57109d9fa3d57d2b65bc4ed41)
(br 183
(k 5 18 0x15d58cbea722aec58c7141324f998d13230c31e709662fa5d87e90e7d455d6b2226146095b)
(br 173
(k 2 1 0x6d98f)
(br 96
(k 4 12 0x4f4b693b1165ec3e89112639c558619733249b91d)
(br 85
(k 4 5 0x7abe6c395d18e2ea648c3)
(br 224
(k 6 28 0x17e63db934a79c569b518e2a41a5911c966c724c30b56242a49d196392629a630ec686fb2e2345a454b3a27a4c8fab5217ebf870af627c408e718f67c3e93b)
(br 93
(k 8 31 0x1ce264bd3f467d4119216b3d5630d330c1a67e91e2c64e45c93a1cebf8a088d6343d4b596a1fabe866ae21ce408be8e75ec10c598852d625cad073a726593b1be10e36c6f93e22c324ba98a1ea3f44e8c52a40a4649691391a6b18651162d46696b2c414eb18c69be6384a8c39be3c855c7b11eb191d1392c4e48993f439d7f0fa29c1b58d1c95c49d88b10237c504649721be5a89f0c333e37c4a97316a6387a93d2a41ea699661b6b58324df32c3c8c52844f5850cd2fc48911)
(br 89
(k 6 23 0x378debd8bd30e324479110b51fabeb16698c70e12a476ccb2ea2ae8e8abad630ec28c5a8227c4593b17e5c45c4c3)
(k 9 39 0xa12f26997332279ccb899186b193b171171644bf850ad22a45f58916529c3355d30e5844e4be9715e44f858d3d5d45756b3f4fd34625c2f88532e244a99873121fce38c897d5e4f99c52d657488893376324b099b13e5fc73937276ef836ccf8b1b229c8df0aa214285873860bc9fa5094e5844f55d1323b64b8cd17327c7146f9161eacd96b1892d25857b15d5c48889131c574384cf98f4e4bd8bc99a1c2be9c52d6444b08e733625cb89372765f85e8a09fa63ccf8cd5b4644c48faaf22f2bf84ab9612acb89f1321b64b8cd3a22bab993b192276b884e57961cb08b885ebeab689c95d2f25b5c50e718627a64af644436c9eafa2ba4e5e76943222f27e9c9132585af346324ba85313e61c8e9712ba54c53b520e111e4ed6361455cb996d2765043f58723a6159d1751753d25f4fd13e5fc488cd1395b44587aad62fc8893b1be17a6486bd637544756113d6143355d27433430c5d54137c8e9371ce2ea5c8739222c6d68951bb5ec888e12d61574e57d3145049c9c72e25849d891141272c786f89c98e6586993930e5049716b6a45ad7b0738db284bf1395942ca7a93227c27aabaea23a2849d0fd5f4575851395b48886d6341b65e41b4bd4e42e95327609730c6f94e15d2c67eb1210ad8827a7a9fa29c993525848e8628a72d277c2a87092a26424c8f1ea39c3e8872c437c9f036a112da4dd3913272ce897334e17cd496123a27c9d99737e774468e71921ea5893a1bb34cc884b99254834c8f0fe1526f85d10239c4f89d2b4bf87e93728230e3f4952fe6e4d497311a39c649721a64e44b96a0df272674569891746193b5ec30e694588df35e708589fa3d4ae89d33a3248e8e713ebe87087e97227a5a8ad3ba1ecd19c32823344f5631392143d4991ad5944f48d1795b436b1a27223c910be92a29cbd9732c2644b489118a37911157282b589e96361437cae8b95c58b)))))))))))))))))))))
(br 100
(br 103
(k 0 0 0x0)
(br 119
(k 6 39 0xbcab25745f97318673437cb996b2de6cd8b14e2de5d8750df174d58aeb3e5843349d175644214b70de17e2d8e71265fc2998717a23cd384eada3845299918a32ccd93530a5f4d297b)
(br 127
(k 0 0 0x0)
(br 121
(k 2 1 0x69953)
(br 82
(k 6 35 0x4f4be8bb276cc8a330e7a44296519a6e4b59cf16255c308bd37a4dcd08ab8c35845cc7d0df3145cd9d0db2cc4dd7b1820db4dc9f13725cbb9851567249a933)
(br 74
(k 3 4 0x1a71c239c479a5)
(br 187
(k 5 18 0x9e9c2ab98317263cd88cd26659c608c52fa58c978a31865d44e96f)
(br 189
(k 6 34 0x1bed993713b63c4dcb134e6c4bc99b2e22f4b58c115230c31ccd26615d39d7f1335d45749d133614d69a333e2fac184ed671ceb489d9562d2ad8bf16958c4cd732de5643f92f)
(br 78
(k 6 25 0x23a4ecb39a711d63c638b6b3a4444cd730df5fc5389d9425045c8bd3066145f96f27a5ac30e9d8c33ca41a36d5b3521b6609c916e31c888972d62d4b798b17245c5e97358c6695d25e2d239d59)
(k 9 45 0x23d411ce2f49996b30e26429d7f14126c55d5b0d32ae3d56516e614ce85ea6a4ec2a4af13d2344ccb2b061bd1ce9d93726a4ccce869a7a2c6c296b09359c4cc8d2c41ce579662824ecce96530c2dccd11d16750437d3b06fa764d899b22266d189dac22824ed9515726626657b161522d5a513b2ce618ab98f26639d7f16e2662bccf9372d61546197f16756d830df15e56c1a861a766686daca1c356c8e991614ea8bd0b5a7a598579412ca56cc75a45fc3859d2ce1b666ae626a2667e8578c331626c5bac62656f09996d2ca4f4b48b3a760f24789998a26ed1862986504c298317a7e93e2d255859cdb35e23cb48834bc2c49d866aca7944d56707a2665687eafa1ec2bc9b1562dc4985b18e32c1be699b62d24cd732de1528e8453066b4c294125e3145e87a9871535fcd287b0c624cbc8cb3aa16c2a58f0e12bc4f56b13b3345c8c52661628b8450fd2f436cb4a5e1a633458ae62a6b78b4973614e48b758ca109e8b32ce32c5696d2de5cc8e8b2a6a24cb089b2f25c4a98738b34ec4f49993b30c36c4ccad9be66aae60c285632824bc188ab25c5395315a6a461d7d0d67244b9853e6b19bb2ae734dc9c33363349b91d18f56c8886faca2f2d2899987132204d29dd4064bcb48af38636c9b91d3525859138e26e31e54cfd2c277cd292f62c266a99c360c154b497d1c271cd68990522b44dde12ca6ecab942266598a0a7a4d437cb3a76266628999653866189996527a0dee1afe2d25599d13e2dca30df1a628c9e869aca314d69a32de31c6d91d0d327a204bf96518e154629a327610c578b1136b19853423344d57316e69c27d6b05b60c3c8ab25e5d8384a996f2b661cc285f0d6594498af1865cc5bac66749d93513e2cc7392f1764f49b97e23a2a49d9633044ec67d6b2ca2d6c19530bb5fc595790df25c5a4a311e5f45cd6713b30c74535183314b793306da3aba89997e58cdeaba18258d59))))))))))
(br 78
(br 82
(k 6 43 0x18a6297e28cd185b26e66cb988f0fa614308992de224459bd16220c3f98d10a1ac5a93d25e5ac488ff5045e8f932224cc09352b22ac888f32f63d459957)
(br 102
(k 7 33 0x54daf1525f9873bd3312a0a94cd951fe1ec4dc9f08128a634bab4a2bab397f09656c1759927a136ab8c718f1de152408c72fe54cd598b37c5b56113926ec18a98d18a9a665b45d8cb3d4bd1592c45ac5e96f58c0b137d53444979770c34ec37cdb0971f45991d)
(br 119
(k 2 1 0x9d8c5)
(br 151
(k 2 2 0x2d266563)
(br 127
(k 2 2 0x4ccb1967)
(br 89
(k 5 23 0xac98f39c5bc951f228c2dcc515a36c798a917e204499771671b64f8c32fe26c5053b306574638ab)
(br 172
(k 7 35 0x172699a673869aae2baa9a8a0ea9d87d0db29c5a4cb11227c7049d8c360c5f4592661ec2e88e8bf20426c5c90a1cebf8ba97d2bc272be8f215309c4d9560ba27d950d328c4cc7711d18a4f4ad26a5846391137c64cf30c12724a8650c2afa7a991)
(br 81
(k 8 42 0x28a2e461aae63cd33122444d9cb26a2b4a086390a26a268890fa4dc2d8770b926a7a8610c32ce498831960a163c62d8113955c9b97f0fa54c2d8cb0c2664449b617e4d479aba1ec4f8704df0916645b55d6741ea7cb220c7ade2bc468cb27a5fc5387b3d4bd1633a62bcc68e9b361dcbd89caae2b4b38850ae314bf91d10626c3d89f0a213c30cf31221f4b08bf26a574950db16ac18a08e614137c810b11b64c817a7a9a62c636d391e64ccb705a8a13d4499561f23f53b0d344437cbb0d327260977)
(br 193
(k 5 28 0x9d9ce608bf98662d3917a634c99d5342254bb91139a6447989f3364dcb996b38a674ae96f1ea4749a933)
(br 187
(k 2 1 0x64caf)
(br 191
(k 5 21 0x2e639c3f58f33a5acd58f915664ccd96f222604bd8bb2ba6448e95726a1ce7a937)
(br 121
(k 5 18 0x1cea29392fa67cd98530fe24cb099726e474d293522256cae93d)
(br 77
(k 6 28 0x1c939cc537c37cb130214c5a8c333620cce8bb1815bc4999118e2c65e95d1562ea609112d62dc54d5726a4dc4a933)
(br 196
(k 6 29 0x2bcbd1762e4fd0db31437dc93ca664c087a92eb193d0fa4dcdf99d13e16d3d4f927631637cab13b6bc9a8e72c25acae98d16f2c699911)
(k 9 50 0x1f2614a088f34a4e42b8a706093937cdb05f63c29c6f1675ec3b8c7a6a1824697317327c64c6338e1ec9d89a98a141614cb0738df2e5330df09b9727cbca1424882351d13b315990459ce27cb515368c34d9d05391d2824e4df31e1f22f85b3e628ad286fb861f4b998711227c3d8c526a4ecd197b11a24436d9916a4cd8b0df0a288f55cd32824dcbb050972474589525ac0df6349b93555c2787aa6668cc29a72e64ec6596b14e2d4d5837c379415149a93315227c9d97359cc30f516955ce889cb026a43d59908529c34ccb0b61625a93b0f65ac30d332e6b18698df31c0fd18e588539b65083b1762a6c380ba1944b1b65c8da1624686b2ea20cce85b18a4dc4888e8de1829d9351ce5cc4f96b2665f813cd331e59c1487f18e1ce4f87c8c32fc9307c96226a618bb126214d087b13e1f27a8cb0ee5ac6395e19f34c5f8af23a4c83f4d32ae2fa3d49a9a306f58cd39861ea5d86f9571746087b2e6694b59372a661c4cade1333e47e8a914e4746fb221be88859cab93d07a1ecd19171f2244b599723c4f8164d327ac798715e4446096f10a4ecbd0e71ea30c5798f33644454da10b15cc1e99130a4d42989da6e4f44185f13224cb58738fe5bc7c8bd20439c55d332ce11e6d999322266d18698e20e6168671161ea6387c8b91d42f4910e75ec62d9d2a62d6b785c95a23a6086d98a11e2bca71391b65ac459330be5ec279861ec4f8609620d315e7e89f2de5d86997e1b6408738fa4449a93b2545144f5391ce4d49b9331b61f44087917e27c9d8f918a2c65d96e1be34c6191d30224c538c516e2fc548c732a27257956172504a99a93025ecad9350f926a628951322dc409371221f4888bd13939c58d1d0df31c4ccab11d61c39d911415bcb5ac218a135314d313339d5d)))))))))))))))
(br 94
(k 9 57 0x36c1a6bc97e9c91d2ae1165c8738b21ce7a89b87f1842fdbb0b525444839d7f2640a451b3a31e6587ab8e0bf33ea0873afe3d4308770d21b6b49332a64744e4b918f32cd09421ce64cc09753522648e96113934d910c711e4085f8a085a9467e9752a410a4e4258c79ea6991a1ce0fe474fd25c10e5f94e26655867cd35743225d4229853ea64cce8a110e61c4684b0c265c8b8b11325ccc099b2ca6ccdf9612ba2a4559a6c58c795b33ebd9110a326e9a824c5f9a628cb70fd266618c796619f63ccd4e5635d4129852ca604b699d17d56c459bb0461fc358cf9461ec384c7366282df8411351a43b8ba90e126b48b99575fc5d44396e16a308709662044c91d1635745d48514e444548cd2bc58c272cf8b155cbb07eaae31ea0ae21fa39c2ecdb60c6bcab85d1b658cba97d17e9e87d0d33061fab198a1b65b4a08f526a33eae9832f66049e87d0d35d45d95b18a2dc47ad610255c549692e62ccc08851722ac6698334e5acae97b23a2dc628a9a66595670c78d887aa72699cf19a59c3f4a930a7cd633162ce5b8b69562c64b9a51635d4cd9a12661c28e969222584c08594e12a6ab971153574214384af2cc629831024d45dade0a0ac6574c299338628c4e57d1025c46196d31c6598f2c220c9998b0fa2cc4a98127a66cba89711a2446286db7e2ac579571ce4d45b8bb26c2e6b198b26e31c6d9351866782ac658a14e44291d0b25acda93330255c5a97b2ea59c5d8b926a25ca50bb18727a316a089e97e4dcc08b32ae25c30d912c29c9f219f39d3b0c526624ca08a32ea4f8708c519abb86d8c330417e6da5e3fc5a4ef)
(br 82
(k 8 60 0x548a12cab18c72a6684fc98935217eb683c91a65438899376134b08589222762fca31fe628890bf14253850b7a152349850fe0c537caf0a13e4428284f92d49783c8a91faba836c9762c13e3e43e4af2c26245f47c8af2845884d11a674df112618588588fd284548b510e4582bcc724c15e708a31ac18931ce15ac16a2bc2989f2fe2a4e15cc36659ce12ac3845592a05f98b37d454745b8b08519b65d8629451425c8b388508231c318db33c58cbe9c916a7a93d0639c23e86da6e17336d571571b6c082a6559c266831ce126e598c39de5ec385330a12666089c88156479935)
(br 90
(br 151
(k 0 0 0x0)
(br 96
(k 5 14 0x13915e37c4f9831562dc5f44b9f231c4d9352de4447f8c3)
(br 181
(k 6 27 0xa29c22e4bc8b131e58c5756923a644b295b2da1c29e870a8226c4cc7b0fd2dc5049f0f32645057f1372ec678ff3065dc40935)
(br 76
(k 6 28 0xe72829c9332f60f4628bf0f930c4f5630bf2ec3a88123a27cbb8b113625c7f9830da32cae8c71524449a93b)
(br 73
(k 7 44 0x16334ce11ce31ed79c536a0a44399b1755949b8beb221cea99713be1fa11631d3d0fd2c446b262b63f5810bf18abf89b17f1dc14cc307093734d570c54742723f4cb98d0ee5e44394558cbf87b18a0a4e287f3362148e95716e54cba94617262c4291d2b43d4890da28263ca90c759c4f87eaba31ebb8ae95632c30c7d1333cc39cbb12e4449a8ff27628259881)
(br 136
(k 2 1 0xb1935)
(br 87
(k 8 46 0x1ea3e4cf8811225a4309810d35d4c29cf09e0379a66f8fd11ac787098a15a5c87d1ce1a65984090a4d42e429c40a8ab8862b0e1fabf858ae6058a7239cd32547caf2634f98a10fe5ec4283b0f621c538912ea224bf9c337e4f4328b912a39c599710c34ec2d9352e61ce309372fc17e3f473a72c187c9360bf2c4514cf32c2826192e2b660cab17d2ea5155d0509f27f82c4e722c6685993e3cc2ccab8cd18f07a5c49a9851bc6f87f30216c4487716311a7c8abb0e26a7e8b49221844b89b17227c3987d306624458f32fe2ac478ff26e998ae8e75dc13d30c599e93aa474b69851e6184e12ca5743d85b17222c4d89f2ee2ac6798e1a63e4b7)
(k 9 49 0x3d4d314635e0e734d8b63c1f2a2ace1c262873a661ea588658ab27648865b4e1f219eab9335c43f48b26a1fa1c23d47e94134c9d93530c63ccf8851021ec3e93b0fe474bd91726a1a67e8cb156504a70d315629d8707090e33ca29660d33d46f98e2ce63c9a9e61ea38467867b1eb981cebe9a61dcad8c31624ec214cf26a4749515b33e59d891391392dec7aca2fa3855d0c30e737d7f15d2665bcd787730ec18519fe2ba668ab93d1ea19e518cd04a9a6c7870972162629351fe10e39c3f4a319e15aa0ace1fa21c9113309a9beab98627230cd698718eb28738791a66589996534a67d891332fac1834d455748e9421be39ca295719a4d80a134c599c7282bea8a3e46698f2b631cc49872fe29ca98ad98f26c30c6593728c5756526a1864a83ca7633c7f97e0a337c618bf0ff1ce5893d3223d4b98cd2ae2549706349a9a6ab8c319a2ac4b97318e4dc2ea6faba5d815337cb12b62a4c50a2aea4387f0e128cb98c7966644458f527a20c468cf1863345f8f91e64f873aee385391225ecb686986270cc984334e5d47c99f0ea6343691d2e237c3d57930e0f242861942186999730a12c413933c419730b6c794e142438518fe34e174732fe13922c6993331c28c7b1652042e4ff19a4ec0c34ec4287b37cb989d9732c4679752fc0df56ca99752fd8303f53b2ca205411a655c6697312a6287d08f17e18aa98f51061be6187d11655c399332ea2146685526c282589332ca4b8678b79861625f89732c3c25f4d3604514699572ec56d5d2eeb1833c73850ac628cb38a923a5f4618873d4628f926a4ecbf8ff1361d4b7))))))))
(br 93
(k 9 60 0x4ccd99b527a5b4d497937a20c3e87b28a45cbe93b26a6b4c29713563f44d4df3462b22b2588b35ec1829aac269c1beac8952442e4570df29c37da51023fc548f92fe2765f8468df17e36c548778af5a47c88b1962b2ba8ff19a628c59372f64786f8f515e2047f8cb35a5ec3995d34e3145393358c19a698b311669c5fade1a63147e89bad25d49987e92a19ad287eae61a62b4678ae1faca8698df224b085794e2a47787d34e2049d97f1223e47f98626ec19890b9ac61deb7a820ab9ce7e8cd26c4dca09461b6102738ff2763bc6592e05098a3f4b912e2d2608912b273c30d331ea2cc30d6f26a1b6b987a95d6242de7eb061bebf8cd14633c7face1fe26673993166674548910fa3e4d387caae4d49b95d28262434cc51362bac18a32dec38b38c1ade58c9d8cf1fe3e4b706f8cd2bab789a84aa66b38971022dc538bf2823e4b09892fe314c18a91463bcab0db1ce564ba8a0ac2254b798716e624b89a70cd2c6ae8b330a0cd3d4cf0b76344d81a539304335930fd2ac36cbf13728c35eacae619e658ff1de3e48e9675942fcc39330ac8535cc588632da214ef22e2666f94113630c0b66d873a6637c65aae2a45b8f919e4f8b18bf16619a4b8ab31c88836cd317e1411ea7e95e5fc36c9f24c1b6669651fe60c779411ce2fd910e70bf34c4f8f906a1e45187c95e32cac9612225bc679911024c8c393310e5943895718623c639671322a5770b92662fc7794132208d17e3d4ca9712c664ccd56488869aceb592f)
(br 96
(k 9 45 0x778699b637c1b62acc55a425c7c86213c37c8f0d35f408b9be4795a25cb90c511d3f49b89b9223e46797f2b62fc9f11d0e734c1fe66ad23f46587d26e5387f91d2763f4a908e9a636c7792a19a2b299b0619a13312cfd2bc1b6699861ce3bcb70df31ccd11a55c6d9c90627b4678ad1c16f4d68751f21fa698a91352e43fc7eb1a1ce9e87e86f99a36d5d0df69cc2834ccd1fe4dcadae21bec187d08d1fe3f57d1331fa5784f4db26e2e4d58f930c36c7c8751fe30c970ff1f24a86f98e2fe51455ce715e8e87e96e5085f4df1b65b4bf98731a5d47f8ef15d4747c9675941a631466a8a4e437cbf2e2272ba9852da27c2358d0d79b6b983a912186538ac956186bf87e92a3fc779c51f22dcb0935306d286d8df18e4d8a28d30c7aae31c30c9f1366d9261fabb83997f2665b428aac9feb58619391391b6668b4a3a29c6385b16e614d68619fa25432da70d324c998a2aba1f4c197712226cbf8ff2d64ec5797358c978698bf13716e469460bea8a214b68bf332594bf98535a584b18f930669ce39ab2a662cdf23a2dd6f0df44434c678af26426e62c588890ce2442488b392634b09652a64d4c18992fe61cfd1b64ecb3)
(br 76
(k 6 29 0x2a6488fd2ce28c559333d4bd9592de3cc1e89c8fd3143e92f2ee26c7f89f1de2047c87e98e32cb095d1524ec8e991)
(br 85
(br 151
(k 0 0 0x0)
(br 119
(k 0 0 0x0)
(br 187
(k 4 6 0x1cebe9462ccb99c24cc6f559)
(br 73
(k 3 6 0x4ccb38fd2b65049e8c7)
(k 9 47 0x1372d23d4a09730fe3cc3fd6f0df21c2e4970731fe21c6f8cb33433c6f99a2c56f3de6cc5389f0df5ecc28b90ea4d47e8372da3e49e9713123fc4b9c730c2826f97e1be4d93b1590d33344ccbf2825783348b93d35a6ec1a699a6e39c23d9126aac85b4cd2bd8b1750f24e57d1330df334adac213534c34ccd27666c5157109da8ac098b3125f43eb0e1753d47e87a99a2fc618669e627c7c93b1feb286693b32665c9e9b72f66047c99d0b24dc7f8f526a5958d0e70cd3844a93d102184be9d72822b43b82311a284b283337622cd998717e3fc7993b13630c7c91719e5985eccd1fe10a708d311e3e4679520458cd37cd30c5ade9984f9e63e44cca915931e19c31a032e63ccad99b11e5ec9eb26594c68ff27608361c9997e4d4b08cf59c5bc334df15a15e99b0610619aa99592b68e82fc569be5d473afe26e2b25f97f30619a19a6996706a4f43fd8716f54cc698338434cb313725c3a9351525d55d057ab215e4e4f319e23a4093b1c2628b79692f25d47f8912ca1f433d6723a37c37cbf0ea4d42bc7098a2b4c70644956fc6687f17d5a48b87d0ea75cdc96d2ce174b88cb39625c5491d2ca624a99751f24f45a4df0af15ac787310227c7f93b0e11be4e54118b5842147f93b2fc5043fce160c1fe5f95b2765057f0cd1fa628708df33ca315915a33434c9517e17e4593b15e1a6b48c5061122479a304dd595bcc30d32cc2043790e2823f57f1c3196234f31fe17e31c399a31f23cc3f865322624308df4cc1be5bd590bf63c7f870a664ec4dd7b2da1cc309463264cc4dcb4ade5ecc88f30ee2cc7cb06102116594a095a448b48669a6548204e12825bc1e4df1375fc6799315960cd18acb225a4308ff1ea3cd7d1831be4cc9b0cd1be475750d319a28aa0b1a10237c970d34f45653566457454d374443f46687514e32c2f9172824d4628669524443f4a10e7584409832765fc5f8c71363fcc891d1f233cb7)))))
(br 87
(br 151
(k 1 0 0xb3)
(br 103
(k 6 31 0x2b23849a8ad2ba184739c30b14dc78ca313d624335710df5043151d2fa26a548be8ca1f48897727626c3d8812d622c4f8ff2fe32c638b7)
(br 73
(k 6 27 0x12a4746991e1a6c59c23d434cc726a272ac8830fd25c2c4a90d32dc1a4610ad17ec897f05257434cae8c530c385770e727c25c469023bc7f87d2762cc798f9)
(br 181
(k 6 30 0x1de4d87a9a622cc38a90c22ccba8bf17230cc69772e231e2c45fa8a58c3854126a1c2b2870ab65fcb09830a09a69e89ba222f2798f911e1f43bcb7)
(k 9 37 0xf515a564d30df1fa618618e11ce5f83e5452b24d4adae226a0bf3f4c5266565610bf2b2314c784397212434cb115958411c62b262049d87d1123e4954d4ba9ad0e14cc4e5590fd58428a69b1a0c52355d11721c34d6d0b12043b87b0fa4ec7cae627656cb999332e5bcd9b12069a8a26cac9c2c88610f5070b22584fd136638998c326ebf89d9de272799771fe0ff0ad17e34d8f2e2ac869aba5d41deeb90e1c28b98d159272b085f98e5b42553d0ad6643cc672ee2ee1397f0bf37cad91d2763f4cd2220e73f47c87a8ef334b70a11f231c3f97723a4ec538ba8f519a698ad18a6589b8629a64d47f84099a26c4dc8b0d332cc993b06999a5b9110fa5482c2ac84e5731175749e98111e32c308f92ea27ac8afa1f2b48a934c30cf50cd2dc30c8b0fa3fcbb89b3124ec4087b22219abfac60c698639cdf1de3e4308739374cd8307398a1730e708a379c25f9851a63e43b8f508b17e30c4887b102194a30f522464458b160c534c9517d6742fc6998e0d358d970e10f96440c88930a5a4a90ad1841a69c9726843d4b0aea3bc9b8f316e3fc9e87d5041ce7ccbf3661ccc698b0ee5bc1fa7098627a6997518356434c612e61be6688eae219a3d495061a82c88709961a66387e96e444504ff16f3cc778f92eeb285cc4b26a699624f4de8ef28211cc49632ca2b4b78691523e45b8871021ec9b93b1e616e3cccd0b11721f41f85b116448ac92227239c669360811166297e14e6587a86694137cc305d4e7136628b7112ae8162ac9e63d46fb224443092e26e4cc3855908f5bc4296923a27a3d99114132c4dd7711d112084971335c439d8715d3223489c8c25d4408a914160c1ecc70d33344cd7f11d1f47c8ff276444798c32cc4dcac87f0c232cb682716e574bd8c714656c266c197339c9f)))))
(br 73
(k 8 42 0x438b90e6a09466744f48b10a172569fa2a69997108a5d4b09690ce08f0de508c097e58829ca16649a81244797f05250aba0fd284c508b17e4f86390209e9fa19c9a9425482fc309fa4882c62fd4138469b220de2fc6993526e618699960509a67e89baba186cb83faae684409352e25848e99932264c3b85b0e627c2396918a5b43097f2340e131d411722347d139564b385c87f39c31cb306193e4b8739935dc1725fc5f8c331c9b05face798699632dc4dd2f1de3fc7c93b)
(br 204
(br 136
(k 0 0 0x0)
(br 154
(k 0 0 0x0)
(br 158
(k 2 1 0x678df)
(br 151
(k 2 2 0xc750563)
(br 186
(k 4 9 0x739571fe30c1e4b28813347c840b225dc3891d)
(br 84
(k 7 37 0xe137ca10f6568890fe20c6697e3bcae98926e1ccc98ff0aa27c9985f98e1fa32d85070b1e3fc8f0e163431c950db62c438266709fab989c99e3e45998113355c7a8f30cd06f1b6214439be4cc628f93123d4399a61de272474669a6bd87eaee2fa4e4d18c310a3fce491d2d223cd298530260ca99772661fe62ade08b3f4a08b331e634c18f3322b58b7)
(br 200
(k 6 30 0x1a668c639532b270965163504c98399662824f8a08e73264d81b4f519ad28beb921fabf87e92a17f3f57317d6343356b09baca4cd6f0d35b437cb1b0a1fa4b86699e2dcbb8f305d0fd4dd391f22deb4971)
(br 91
(k 3 4 0x36cfd19e3cccd)
(br 190
(k 7 34 0xc532cbf504738569065ec468adb0a2cc9b8c7a764cc34c619412c620c3f5871f227c5996531eb38c99ea5ac4e56f0e10e137d8313926e39d7f0d19fa60cad8c75c41027eb520d3385590d30c528439c9b2de25c2c96b30614cd297133a58d810590ad34c6502b48d13e70ae60812fc504b32e61646391d10627cb68fe0df2b4890e696318e68cb58c53023d4a11125c59503ca8a4cc4f97f2ae31d690c717f4e43cb1a272798611fe3bc67977)
(k 9 40 0x4dca118a58cc98810c24ecc58cd1f218a1be79c66a8a1fa478c72cab49a506f7344a9590c32725656f1bb68c3f5b91595ec5049c9fe2ca778f30c51fa998ac86799ab68ac95d7245bc62d592f65a44385f8fd63c1c2aca6619a575c90d314e1956d18f19ad28b7a3a18621c4b8e631ec98f90873cc778ff276b9822e619be4dc37d3327c4dcb19691ce4cd7f0fd0fd2b44e4df614284a08c523a4cd890c506f986334ab9a3514678f90c23fc7796f2da4cd712ee18a0c727ce111a0a67389706e33a398f92f669c1bc739a61ce7f8eaade33ed1866ae22d2779c91e61464dcbf8ff4ccbbb0e0c79c239cdf336734ae9590fd32c669692ee3e4799732f63bc8eb061ce04f13b3f5411ce31c658730c727cc512a55c308831ea1fc448cd0bf4dcbb86fade3bc7f9590df4cc798cf1f24d89c9410cd61ccb9c930619ae78d0b2a5fc4d8a0bbe19ae6853167254ec99d3121852caa09420d44787fade1b6519771e12f2624b6957146c78b9af625cb88ef23a5a4798f92664dd8d18f03790e39ccf2fe23a5f8999363e4c18cb1e627c619771fe4ecb30cf0b987eaca699c25dc33ce70fd614dc89723a58c6589f2da624c19711367249d8ef1fe37cb38f90d351431d876042fc628cf99a2b2b99cd0a9a72b784396633e34d8f0df28263da519f1be4d8ff1de3cc3153318728221c62bae1373358d09d9fa4a812a764e13f5890cd6a430267cae9fa4cca2bca145284505e572431421c9b99aca8a0afe2cec287a8c5073334d499f2b21455658130a3cc778ff266474e697f2dece84e4df60c2041a66f99a504799955a44dc67ae23e5c509b96f3f413d732fe27c408ff1de62cbb8611f25b4c78cf0ad26c514cd1e65656b))))))))))
(br 91
(k 7 38 0x16f3d42fccd0cd33cc197d34a56cb096b0e72f6b38b7876162a093d1610bec38ac8ea32c3982ca2e31c2fcc31021f48e8db0db1395bc63c6699e1e44087d31a4cc438970e6b1833cd32a436d5d2fe26c334c513e0cb2fcef0b198e979772223e47f93b)
(br 136
(k 4 4 0x1e63846f95d13716f54ca9)
(br 79
(k 6 32 0x59c6da033527398a4ec6586fa662e2ac83cb02694e399126e25425d730db12e548ff0fd28c7786399a266b5873af613361ca095b60c6188d0fd2fc31eba8db2cc234cf0c73cc7c92f)
(br 75
(k 8 35 0x12a698d321cad88f3146d8a31e61c47c84d0e719c39c890ca1b6c086b10611cb98bf0549b61cc9b8f32b211c7c95a22c778479ea5bc7f89999a272b1860ce714558c549671fe1be6d95935e17239cd30fe3d42e26f9d710e5b4b388b33437d6f0a91fa5f8952c40da3f54515260cd798926e594778450625ecab8f5021cd33f47a97326e60c7f97217163c459331de3fc4099a07e89b514669be3fd6f0db2fc1fe6d8ef2f622c238cd17ed287aa3a23a3355d0e732c489421be2fcb28891724d47f9332b25cc778911e66382c4669412b2508b910260c4d87d0c532c998c71fe30a5056526a4dc1f26297e0f5142698cd2ba2fc8b1632d25b53b0549a62fc8d0f52241fea09221b64a8b793326a7987f8669e6b986994e6185c96f1fe4ec468c318e5989998f18137c2ae6f8f33ae5887b1963fc9d8ef17e19a37c8d1375843349b0db2cc3a86f11e5f4a098526a39c7c9656443092f)
(br 77
(k 7 31 0x17e7e98b2c61022e45f95d0ee62ca107918f17eb18488bf4ec5a59d0e722c284a90e1146b28b88bf5d4ab9813366284ecc50bf9c337d4130cbb8a133658d8f70cdf0e661c3b8f50fa1842a9a1316214c29695bc2fa5fab24ccb593512a3bc9b8508bf1be254d08db28a58ccd1662662fca089b8bf36c6198e19b28d2f062a82678629fe1b67c8f3)
(br 89
(k 7 34 0x18f6446693718f564e11b62de2b47718a12c509a622ceb93d1066cc1c47a8771065844596926a19a4488533c1cc999f263cdf97138e7ccb59db0ea1ec5184f3beab9331961bc40989282574a73060fec397f07f1a6638ac98b5ec5bd752ee19e7386996f2fc4ccc325e3fc9d8f3)
(br 84
(k 8 41 0x23ac79692767e9a70c63e4679420de69837d6710254c2a84918e61c7c98a17e669730508fd19a6f8c72c21fc7c8be98a54cb4ade1fa1f228aa094244821c449fa23437ccd19e2c8a086d8c534d9d0d31fa3024ecc322c284669731fa22c3fb2617334d7b07097e5880f4a8a569c2c787f10e604c68630865ecb98c71f22e46192210aba87309118a4ec3d97b0e629c1f8c723c0df4e58f3021cc3d99b2ce7748e93b1fac58f50fa1fa9b834cb79c232c9e86dad21a666aba1ea1467e8f925456c6144ecfd2e6a08f938a5c49bafe2827785fad61861b651a5e5dc22cff1e61730875f47a8c714e62c479a61f4c38fd0e63fcd299b2ee5fc3f9611de4dd3317d2664dcc8837d392c4628cb2ce08d37d450be9c2ae86298e28aba8aead618a8e87b2fe2043f97727618e778639faab935)
(br 80
(br 177
(k 8 34 0x1691b5793f4f94e57d0d316c1869c9061542fa7e92a31e4f5971694cc3d4c713d0d35f4ad2ee282b78a08d321c1a67e8ad32ce88a087a962c88b4ae21fa515570629bee482e4df6342fa69b0a15a7f8610db3165c4c68cb2ae6689c8f53927a49997f0f6594b49d12e21dcc598d1f255c438cb0d336c67ae610e2f2be8c3063afa32d570496345a5851797bc6346988769c6b5ab13d72455d970c26447f8cd17d5cc69d6f2ee0cd2fd7f6941f23d4259a62b6ab96530621ca98ad12231cac99114533437ccb17d784bf869ae62049d8ff64c5bc7d1391591a6b4b021c21c2a293b18a55cb2891302184659851728e817d504489fa6e5ad3223e46786910e7248e98132e59cbd9952ca60c7f87eb0a5dcc687d0c24cd8906f2ca2e4bd9a30fa32c488f91fe23cc58c52ee55cc4993306604acad60fd5cd5d05a4a336d2f)
(k 9 42 0x16933462862ae23cc9997326a624c28f51ce69828a54c6d2666997e56cbf98d1de1ec3793b2ee5ac7f86182297e09238479969314778cf19a19a33c9b8ca19e3d8a9b1216f385851571ea4ec738e156c3f4478e11e639d950ef1c2b58b486799a488738cf26ebf8618e10d31e6628ae18639c7e8de1de5a46f90a0ca3664297135639c7c8810ae5fc799530de3bc67ae63fc18137c479a6399161f45f4cf83d2f2694628aba6e2a6ae87aae24d44e5590fe0fe5f87eb121ec4086f1de5fcc187d2e65ac738ff36c133564b397139e36cc317e17ec7867b1a15c3e8ff1022143797726a4ec7c87f16239c7792a4bc60416237d9f2fcd99332a618c489351335dc9d95731614c738f50ee1cc3e92f61c1be709731e60e64a98911e64cbe85d073ab234cc52d63fc778f92ce5c4c892f2ee4d5650cf86db12df9d70c55741586d90a1a63b9ef0ae59c5f5a71221549a8cf08a5c4ac87d2d65dc778cd0de4bc798d58d32ee998df1fe6386f8e11ce57461cf50ae31c3a9891223bc33cbf26a27261861af61c2254c39171f272cc69532ba16c8d0fd614c186d88b3663f43f8e75cc7f8ae9592a6b286fa763ca4187d0fd2042ae37ccf16b23ca987f0b6c58738f61ea79840aee1bc9794e28a30845c4a9a6334538630a71fec38e5aa6186c19771e65ac12a69ade26e3784a87921c234911335fc21c610d316c67861ae61ec3d467cc512a18cb593330e1fa7089b90a1f4bf8810b6594799730f63fc9d86f2a6244309161be4ccc725e0a3514b48cd1ce5f84eca99813f45f9770c2c487a9f25c807236cc88cd10a6e4a99af172002e48292d269a8a29c738abafe4ed1d0b9b5a7e85f95a0e4419dd08a7e4ca8553aa2247ca8a5fc468872d220420d1d25e4f433c9131a5c4c49833425acd283856f2e6618638fa3fc3853b1de3cc538611725954103e4d314636cbb8ff1e4cb))
(k 9 41 0x2a62fa998732b623aab8a0b26106678be8fa28261823cbf6442c92f26e5ac4cd731e63d44a9773163e42e21bea295d13728acf8438c22455719e54ca0867ae617244830c5398ace85e44793d2b5910c7a6e0fe4a99a0d621cbf1960478cb515571ea54c9e85f90a504c98f319a33d6713914537ca09f310e32cc49533463cc7a87cb2663c6686112aad8738df15763c55d9f3566bc7c9851ea2fced9890f94f44dd7b09556c239672cab4832cfd2ca5747988f5acd30bf0e72ae6f93b0df17e668379610c64f4b88890d359d8113360cc585f8df36c2ae698db5f41bc770b11cc3fc950b12762389db5e1f23e8f52b65dc97b0e0ad11e33ce10f937c34c7a98f3161e4c098535a4d43d0bf5acce85f99613c37c591de16c4087b3061f4799690c20bf2b4cd17d14137c7eaca5dcc38ff25eb789533cf531e12ab28f918a0e155c99aba1863589ba6a2debd88eac22b2468c797d5b42b47f1335c4314479653461bebdab626a36cbe88b64c3159d0f567c4ccb7b121712b5910a715a2e48907eafab389ca821b667d8709ca8a589a65dc4097f1de4bc7f93b0c32fc34ccb0fa1cca3033cc31710e15f4ad2c261c589730db179594bf08505d3d5a708f21c7c9a6316c086d9960ea19e1fcf51f232c590b917e63c37ccf0bf33455cc330211ecb85fb4e5840b2c7ae61dc6594e1b62fc4e5570b23e4c50cd1ec3229cb122faae85f4e11869d83153b5fc1f2a09022bab587d1fe5dc97ac60b78cd30cf50f93143d9831fe504c493b1962fc0f54dce10df5eca09710e6254d38892fe60c799771de32ca705f9a633d73157266ba8628bf11a2687d06f98a7387ea6a1861659105f98a5f4a08f319e4e4c487d1f21cc4725e6bda50628fd23a36c489b32d2162cf8bf1966987b2ee5fc979911de3fc3e8811be334c7))))))))))))))))))))))))))
(vacT 133)))
(up (k 0 0 0x0)))))

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H1

open OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2.H1 := by
  intro c hl hr h0 e133 hne hav
  exact useF (by decide) closedS (by simp [e133]) hl (hl.trans hr.symm) h0 hne (not_goal hav)

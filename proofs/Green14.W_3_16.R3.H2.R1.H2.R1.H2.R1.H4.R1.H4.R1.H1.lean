import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @wholien. Verifier and solve_one from @GusEllerm PR #357525,
-- based on @bigdegenenergy / Michael Siebert. New mirror-aware search trees for 91–98.
namespace Mirror238
def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 90 => 0x3ffffffffffffffffffffff7fffffffffffffbffffffffffffffffffffff
  | 91 => 0x3ffffffffffffffffffffffbfffffffffffff7ffffffffffffffffffffff
  | 92 => 0x3ffffffffffffffffffffffdffffffffffffefffffffffffffffffffffff
  | 93 => 0x3ffffffffffffffffffffffeffffffffffffdfffffffffffffffffffffff
  | 94 => 0x3fffffffffffffffffffffff7fffffffffffbfffffffffffffffffffffff
  | 95 => 0x3fffffffffffffffffffffffbfffffffffff7fffffffffffffffffffffff
  | 96 => 0x3fffffffffffffffffffffffdffffffffffeffffffffffffffffffffffff
  | 97 => 0x3fffffffffffffffffffffffeffffffffffdffffffffffffffffffffffff
  | _ => 0

def Sym (P0 N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, x < 238 → x ≠ P0 → x ≠ 237 - P0 → c x = c (237 - x)

private lemma F0_lt {P0 : Nat} (hP : P0 < 119) : F0 P0 < 2 ^ 560 := by
  have hall : ∀ p : Fin 119, F0 p.val < 2 ^ 240 := by decide +kernel
  exact lt_trans (hall ⟨P0, hP⟩) (Nat.pow_lt_pow_right (by decide) (by decide))

private lemma F0_ok {P0 x : Nat} (hP : P0 < 119) (hx : x < 238) (h : (F0 P0).testBit x = true) :
    x ≠ P0 ∧ x ≠ 237 - P0 := by
  have hall : ∀ p : Fin 119, ∀ y : Fin 238, (F0 p.val).testBit y.val = true → y.val ≠ p.val ∧ y.val ≠ 237 - p.val := by
    decide +kernel
  exact hall ⟨P0, hP⟩ ⟨x, hx⟩ h

def Goal (P0 N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym P0 N c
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
    (hj : j < 2 ^ g) {P0 : Nat} (hn : ¬ Goal P0 N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn; left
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
        exfalso; apply hn; left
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
      exfalso; apply hn; left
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
    (hj : j < 2 ^ g) {P0 : Nat} (hn : ¬ Goal P0 N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) {P0 : Nat} (hn : ¬ Goal P0 N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- Add the mirror images of all marked cells except the single unequal pair (P0, 237 - P0). -/
def foldM (P0 g _M m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) (tiles g (F0 P0)))
lemma foldM_fact {P0 N g j m : Nat} {c : Nat → Bool} {v : Bool} (hP : P0 < 119) (hj : j < 2 ^ g)
    (hs : Sym P0 N c) (hf : Fact N c v j m) : Fact N c v j (foldM P0 g (tiles g (low N)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    have hFx : Bit (F0 P0) x := (tile_bit g (F0_lt hP) hj (by omega)).mp hF
    obtain ⟨hne1, hne2⟩ := F0_ok hP hx hFx
    rw [hs x hx hne1 hne2]
    exact hc
def step (P0 g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (foldM P0 g M s.1) M
  let b := Nat.land (foldM P0 g M (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (P0 g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance P0 g M n (step P0 g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {P0 N g j : Nat} (hP : P0 < 119) (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal P0 N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step P0 g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym P0 N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM P0 g M s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hP hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM P0 g M (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hP hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {P0 N g j : Nat} (hP : P0 < 119) (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal P0 N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance P0 g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hP hN hj hn k (step P0 g (tiles g (low N)) s) (step_sound hP hN hj hn hs)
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
def reject (P0 N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance P0 g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
def ClosedState (P0 N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal P0 N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma reject_sound {P0 N : Nat} (hP : P0 < 119) (hN : N ≤ 279) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject P0 N g r0 height code s = true) :
    ClosedState P0 N s := by
  intro c hn fr fb
  unfold reject at hchk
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
  let s0 := advance P0 g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hP hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) (tiles g (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {P0 N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState P0 N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState P0 N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState P0 N s := by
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

namespace Case90
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject 90 238 g 8 h c s = true := by decide +kernel) : ClosedState 90 238 s :=
  reject_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 90 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 90 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 90 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem part1 : ClosedState 90 238 (0x10000040000000000000000000000, 0x8000080888800000000000000000000000000) :=
  br 131 (k 6 15 0x5989b93b2dc5684fcb325e2f4c31e61863cd0f1f224a30c568bd1c62ccd310921e27e4ec87a328191b13d26612e52d1f25611f4cd3511e2ac4ecad13246c819ca17a27a8d8479ee43c618849668e87b9032e43dcd1) (k 8 22 0x1522568f89a92b11f3a50f15a25c4e884a264c48086990f162404c30d321e1a643cf318618634cad2ec2b48990f10f2ec809a205b9a68f8928a743c47c69a662c44bd2120242cbf11d17a51c498c914e2ac808c31d2598849f22e40d12bd0f1f28b85788ea5e2cc58c9593d25a4bc25c579664e427225cb70a4a7225d1d2564bcf913928e48c7c9d28b87ca7e1264b46985b9f228e79a3e6089893f236097a329692b27e46d1726e2f45088d92f2e45388c8b912346cbf12d13127a4bc5ea3648c27a8da3a598978bd18a474bb1521826485691327a689013944bc51440a322e48991b12f28a4ec5c9312327189d1522c443c9b9311723e49989d29c46cb327a147304bd0e31862cc588c12fcf10c11f24044a4978a720225e908c31214f48d98a13d46c809ee1c6484808c343d03)

set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 90 238 (0x10000040000000000000000000000, 0x8000080880800000000000000000000000000) :=
  br 111 (k 6 11 0x24a24c908ad1662e415e274b942c27e9e9371e62e4274ad216649010a52622847991d25e1422dd2b20223e85a1e2562cc55855a1e474394b90bf42d07) part1

set_option maxHeartbeats 8000000 in
private theorem part3 : ClosedState 90 238 (0x10000040000000000000000000000, 0x8000080800800000000000000000000000000) :=
  br 115 (k 6 14 0x28c9692312d4bc51c9192d25e8e93d0991f24b4989622625e8978b917e7b8969432764ac9784992f3a4918f92526287b8b718a6487ba162ec4cc978bd12f2ccfd) part2

set_option maxHeartbeats 8000000 in
private theorem part4 : ClosedState 90 238 (0x10000040000000000000000000000, 0x8000080800000000000000000000000000000) :=
  br 107 (k 7 14 0x4247b84292d46c4248d90713937d250f730c29d131191564b45397225644c46c89a3223246d2340c29c8c895a4a4dc91891a065d8588bb3d41464bc8e92b4b47392312313946d030b946448cbb45c484558a50af48c2ad0721285901) part3

set_option maxHeartbeats 8000000 in
private theorem part5 : ClosedState 90 238 (0x10000040000000000000000000000, 0x8000080000000000000000000000000000000) :=
  br 119 (k 5 14 0x12f44c5089ca2e1ee9188b95e3cc5e8538ad40c3a49c8bb43c8087b90f4748c8519231593ccc1) part4

set_option maxHeartbeats 8000000 in
private theorem part6 : ClosedState 90 238 (0x10000040000000000000000000000, 0x8000000000000000000000000000000000000) :=
  br 127 (k 5 14 0xd524646c588b70b7314798518f33bc4b4928bd3d47c90b0f322e42c71a1e40414326e929f2404d3) part5

set_option maxHeartbeats 8000000 in
private theorem part7 : ClosedState 90 238 (0x400000040000000000000000000000, 0x8120080030040000000000000000000000000) :=
  br 107 (k 6 14 0x32d1f25e2228b88b8cb4b4424568988f545d211be2227b84ad1723e4fc739422223f456a2a43408f4ad1526e47cf31111ee5c901) (k 8 20 0x11b14a2bc46d310969234444f85ca5e2c44c450a368387b97e1424b42ac52a562fc4c49b84dd112fcb912d41cfd052a561114ac5fa0e25621d1b15a2e515152156264548b90b93f48e98a15a51c528912664544f8ab18a5d84994525a4846a9e64044045693922a11146c8e8a93dc4749ea426789795912f20e918839362c448d0d09b10721a9192b4444349da362462c451d0d2ac7991f0f72462c44acf32941e6444a523a4c486a426c84ac8912b26e7984c9424049c898a4214b2064e52b24246c4dd314447b888888a6246c7b8951424051f12d1352624e51b1522ed1711110311a2046593913545cc12b44ec8f89788fa728d90111726e40c7ba6214a9099e0a127286a3a2862248e94726229c9b879a662628f88895a33c8da2a848425152764cc8e851a3e2622245092d15a28c4f98204788926288a2a4cc8f88898295897a462564bc5da2e404f5)

set_option maxHeartbeats 8000000 in
private theorem part8 : ClosedState 90 238 (0x400000040000000000000000000000, 0x8120080030000000000000000000000000000) :=
  br 102 (k 6 15 0x1ea26c9d91d25645c4252114a31c6f88f89f22e25c4893713b28e50c9b97625a485153a43d48e9b214e3d44d9031d231c6b8fd2e483901) part7

set_option maxHeartbeats 8000000 in
private theorem part9 : ClosedState 90 238 (0x400000040000000000000000000000, 0x8120080010000000000000000000000000000) :=
  br 113 (k 6 25 0x7aa2e22e1a4b88730fe54c4187529e4ec4ba662444d8a50f54349691f15a0f545c6798223e4344344d95a4848ea2a25e2bc8ba4640433c80a0e12b474454b915641cdf) part8

set_option maxHeartbeats 8000000 in
private theorem part10 : ClosedState 90 238 (0x400000040000000000000000000000, 0x8100080010000000000000000000000000000) :=
  br 137 (k 6 15 0x13629698a0e46c6690318a18245c569a61a646cf90ad12d46cf50ad21e6b87b84d95a3145c9be26a47c879e621240c7b93112f23e38c4b8f72628d99e1fa2822964b8a73ccbb) part9

set_option maxHeartbeats 8000000 in
private theorem part11 : ClosedState 90 238 (0x400000040000000000000000000000, 0x8000080010000000000000000000000000000) :=
  br 140 (k 7 23 0x408d723e10235d2f12f23c3a49594a84879a421052b474a2a4b49889592f1ae5191d22648c8091109791f444899ca43c27c5591d1923dc2e479a2a6f82ae9993f1422ac918bf2026f898a2a08728480a1e8389683ba62296509410559be958a092b1169986fa462564ed1d26e41c809131472264fc80a42454e309993120e8a85688fa7231c55a123dccf) part10

set_option maxHeartbeats 8000000 in
private theorem part12 : ClosedState 90 238 (0x400000040000000000000000000000, 0x8000000010000000000000000000000000000) :=
  br 127 (k 6 14 0x2ac7c90d15a12f3e51d22e15a3e51924625e48c8ca2a354588f304d9392fc8f88e8ab2468684bd1d424d913128220e5185192b3d45689898e3cc50c978a34251b) part11

set_option maxHeartbeats 8000000 in
private theorem part13 : ClosedState 90 238 (0x100000040000000000000000000000, 0x8001084410040100000000000000000000000) :=
  br 107 (k 7 16 0x9793f15d13a5290116211a4d44d475a5e29a4f4b12028a89d89da524bc9590141c25aa184bd152029aa2622a44c9ba222569288a8b11968c8948788a0a7e9289589726e2cd1914f1394dc9584f92926e8c93f46cd90a3959276448ac93d4fc4f44492d25c9a89aa260fe25c4ea6e1128c90125612e5049584d91926a4ad1b27e4dc92a0641d1f13b29653c9789a94747c1fc5453511a47d3725224a4dc8d8b340d0b) (k 8 29 0x11e9692f1c6899710e6214508978e324c44c4649d9ee8d8b127e1ca38c8da2e4e41f246cf722e5383dcc32a49e83dcc32664ec8996e25e5d85b8c311b12d4fc25a8da5e27e90a2645d1509714d4b490896a324fc99844d2518650ca49352564a454a2e27e52c8ba2a889010f70f744cd10f713330c27c59a2e6c812640cb716230c8aa2e22645c8ca5e7589d92b2664bc4a44792f1354ec95a5a25a4fc979350f12cc72a263e49089089f9d68588193318e3e49085d8e344cc32028386188c92b12a5249c9f20f7464af2b229c3dcc116e13e4cc4b92b1ee305031a21868890107ca3615e4fc718c13dd131013ad1f061a224eca892123e53c4649093e23e484a7166344808e30f92028d88f9d62368989992b0a928a8f91b242252444c311f14e4a4e31d67b84793f2764ac3c5130a6a064cc7ca3218644d2141ca5)

set_option maxHeartbeats 8000000 in
private theorem part14 : ClosedState 90 238 (0x100000040000000000000000000000, 0x8001084410040000000000000000000000000) :=
  br 92 (k 6 11 0x4fc9784692f3e4549010a49333e480a2e126404548808932668b99620232cd90e318a40cf704d9133dc4a5032028385089a94a44ca189a9154a44a90110132c26a469b241cd7) part13

set_option maxHeartbeats 8000000 in
private theorem part15 : ClosedState 90 238 (0x100000040000000000000000000000, 0x8001080410040000000000000000000000000) :=
  br 122 (k 6 17 0x4b451d2f2764f45b853d5125a4fc24c5798a588959451262cca38f925e899331130e22c4a987ca7e4ec918a51464f462a362f4908a393f13f2568b93312348489a2242c4e44b8ad25a42cd7) part14

set_option maxHeartbeats 8000000 in
private theorem part16 : ClosedState 90 238 (0x100000040000000000000000000000, 0x8000080410040000000000000000000000000) :=
  br 132 (k 7 19 0x5092f1324948c91111535c4549f11925e6c8e50f71ce909010cb1ae3dc9092f42c4b431cd71b227c858f74ac27c4452d26a4bc99a2e206202638992222227a8d71ee5c8979411b230c4f52b27210b2729a9012568b8c71ce8d84789f0f519642d032724648d9230b723299891933484284819114ac7b94a26a39450c9b92f2964d499a4224681881a32404958979332568a8958d92bd07) part15

set_option maxHeartbeats 8000000 in
private theorem part17 : ClosedState 90 238 (0x100000040000000000000000000000, 0x8000080410000000000000000000000000000) :=
  br 102 (k 7 20 0x13345c818469172065b93b25e4e445caf09725a4f85798e27225c5249189123463823c97915244c51965985b94a12e12e968c744c454969231b22a4d5049a4a40c9d93709726e6590747c718bb0c511a2528888196e27c8f9d61663ac738e342c50c888b714a4844f8c521635509) part16

set_option maxHeartbeats 8000000 in
private theorem part18 : ClosedState 90 238 (0x100000040000000000000000000000, 0x8000000410000000000000000000000000000) :=
  br 127 (k 7 26 0x12511f4e49b87f10e23c4a8ad27655c4d94b11f2964dccb13928a27ca592f29c3ac9b8b74fc3acc52664b44ac32ca092b30c8fa0625a4ac7890304ba4a4acbd3dc5c85285292532d0f0c346c3c4658a51864bc9191b1ee334b31192466a901) part17

set_option maxHeartbeats 8000000 in
private theorem part19 : ClosedState 90 238 (0x1000000040000000000000000000000, 0x41008048200510001000000000000000000000000) :=
  br 165 (k 8 23 0x1a238c8b8d72b435c7c90d2dc44c5b91d19e3fc8fa2223e44c858d741c0d11c645cad1172dc3fc8691f44447c6b913216838ce2a99f0b321a19e7c9010b31ae3e513216162314ff11f1fe8888f90b41c4f11d23238c43453a4623248cff12342c4ad1312b41c4a49592345c4ac94a3e1f247c9490b2029d8838d722647c7c90d4dc3446b86ba2e4052f03267cc984f9232322567190121a47c47d0b1192167f8948b145c8388b9ae44d8110a13e404738e32462224351f1193fc4750b11f41c4147a92b45c4dc828cb24689b1a184df0b916616e7c90d0b721a6b90112f42c35c85a2626a42d0712b24630c809fe21a42c618b310b44c7f8f50d74bd1704d9961966aa3e13e39c808f90bf1ce33d1f0988bf47d0b0b31ae8b88891922e7f895a0e14e39c868f948c4f4858cb246899fa9f933) (k 8 22 0x39c5346b96628e23ca18d713e58891a6a20a5f89f8a71923d51f1f222219624c71a3e4dc32d232622dccf20223a5247192326e4bc5b901464444a193b27e4dc5689f24a2ac2c4c30c323a598b92022865e9fe15a8587f93b1664dca1888a0a2324c47fa5e11a8989a9132c444cd11291322c51f41c4945c8f91862cc35c59a2642c7a86b8899ce4652f16216e7f98a276494978f51fe1fe3e5191234448391710b1323e47a91147c9488ba0a1323e4949112168e89792322e42c658bd44c8084f91d20244c7c9194acdf12b2322dc8f8888b7324808e30cb1c648ccf1ae42c4448c8b31ae4bc8990b23e8385088397a7f91709f1624bc9893711126e4c459a2620e8f8b9094a2648c8f9ea1ce5f8d720223e7c86aa1620a4649aa2e11d47c9b9231c635c8591733c2c4629fe2796f1be99957)

set_option maxHeartbeats 8000000 in
private theorem part20 : ClosedState 90 238 (0x1000000040000000000000000000000, 0x1008048200510001000000000000000000000000) :=
  br 162 (k 7 21 0xa7046a2226c9489f2623d51f11d4dc9592f0b731445c588bd3242262fc9b96e7189a8b10cb256869ae42c27c538b11351622651f1a26a8838ad24a16e629fe4041ce35c7ca261c64351721613e2c46b90b41c41c8890b47c7f8869191f291aae1ce2245893517e4646b86592320a4ad0d1c642c4bd1709f1ae4bc8591f35441c568c53fc808b731a5bd33) part19

set_option maxHeartbeats 8000000 in
private theorem part21 : ClosedState 90 238 (0x1000000040000000000000000000000, 0x1008048000510001000000000000000000000000) :=
  br 129 (k 8 25 0x1254644948c9964aca38b31723e4808c92162023e4648ab2169793710b246464ff1ce07b2dcd711345c32c8c8b341c2045884688e96e868f50b73e480826cb735c898919fe22227ca19292268385b91331432c5993712941c8b8ff4644bd0b6043d48084d52535c5c898a1a16e435112262467f84d9432264a5070cb1724dc59894a0e3fd1918a25e85b3e61c2dc538cb23242c808c910b23a4accf1ce2268b8929371ea44c959ae21648c8b9193fc24a8894322646494a0e36883a3e4e945) part20

set_option maxHeartbeats 8000000 in
private theorem part22 : ClosedState 90 238 (0x1000000040000000000000000000000, 0x1008040000510001000000000000000000000000) :=
  br 135 (k 7 17 0xd51ae48c264739232764f50d1071968f8838cb2c48c84c51922626cb30c31fe2c4868e745c7c9012165bc1a24047c95a1862f473a2223e8386b88ca2e434b752c20242cad1172025b8538b123e4bd070931723d48c8b744545) part21

set_option maxHeartbeats 8000000 in
private theorem part23 : ClosedState 90 238 (0x1000000040000000000000000000000, 0x8040000510001000000000000000000000000) :=
  br 156 (k 8 30 0x23e8e89b1322ac2168f9f24ec9492f26e4ac6188e8cf2328890104750d47c9d92925e404889ce48c8988690135c8386884790b38c598d7226628588a73fc1f235c8ca2e3fcb708691d32c5592b25238c8c84993d10e4c47c8cf42c9792320244c9b8948bf22247c47488a1a404e71ae2564d4285051f244d1720e26a4acff10b2021a23e4bf1011f24749590b33c9b88e93121a4448091339c6b8958d745c8389a92b3fc370e72523e49a8bf2561ce889192021ea3e48592b33c6b8719052268b9070b323e404ff13ccc841489a2e41c7f96e458929132563d45f8bd0c516e7c88f8b91ea8889b8a98f92568b99e4648084051f26244c9189b97e33c8ba1641c47c9793117214e8e91920e2dcff5bc26a868e72464dc9592f0b335c8391318a22e7c90b202256404ff25c13e374b10b91fe9a89a91d4348c8a398a15629c8b8e742c7c90109ba1640462a5222e35c7f8e72025ba1e55c6f903) part22

set_option maxHeartbeats 8000000 in
private theorem part24 : ClosedState 90 238 (0x1000000040000000000000000000000, 0x8040000510000000000000000000000000000) :=
  br 96 (k 8 26 0x28e4dc8289f092937414a708d4ac27c9b2b213d14e8689b2e4498ab0d711d20a6792332c5989b8b730c2dcc920223a30c5b8c938c2fc80a161ae9789889526e43433ccb1c644c80a3e16247c2fd0b39c24c4c4a716244c6885b8b14150712f16e354618bd09b27e47c8c962404ff10b1c62c47a90d0b725639d053142163e48899e23e42c9194e2dc33c979372026b8719052162cd1720e17a738948b120247c5b9fe26a3e46790b2fc14a718b31a2444899010b113e4345b90125e294d70e320242d1f20e216738958bd2622cc808b73fc33c7f8f52165fade9c8df) part23

set_option maxHeartbeats 8000000 in
private theorem part25 : ClosedState 90 238 (0x1000000040000000000000000000000, 0x8000000510000000000000000000000000000) :=
  br 138 (k 6 23 0x73a3e23ea18ab26e2b491856a2617a524e31ae4046788f9233fc2263e4ad1fe8582652f16235d0707c95a6285690112941c7fa321963fc8b9132dc8b1be55c9994b) part24

set_option maxHeartbeats 8000000 in
private theorem part26 : ClosedState 90 238 (0x4000000040000000000000000000000, 0x8000001530810000000000000000000000000) :=
  br 88 (k 6 12 0x47c5d8878931522ad1522e4041ee43d2542c2744cc6fa2e22a87a2222267837d1121e47cff0ff1511be454a1917444c1) (k 8 29 0xa38524a7a52979230f72528e83dd2310e4e88e923129266888f745c23a7b8fe1292467ba8a1fa3dc9493629e2529787ba2e5149f89b22c2864a4fd1ee2222a4ae8df23a8ba422461ee9088b29437c9f14f26e26c9787ba2e484ab15e1fa9c89f92926e45c3f43f5212224752333c4e46f9292842649896e40423c9092f15228480a2a26e444948bb0bb434808f74242dc4cccb0b7272294808919012cc65a122222dcf742c12a5b8a90992824a521146212638bf0d333c80852d2516627c809393447b8998bf37cbd03dcb734442cb92022624a46fa227f888843a464c44bc9992315e8b8c71094842124e49992332c8b9a233c494908cf18e37c5593309b1128597a8782769fa3a3fc5591111d1564f8fd10b12f26e888bf3dc25e6589693d2fd150992460974bc91996628888c715a27d0913113d28c28c4fa1231c50c264a33fc6f8f747cc1)

set_option maxHeartbeats 8000000 in
private theorem part27 : ClosedState 90 238 (0x4000000040000000000000000000000, 0x8000001530800000000000000000000000000) :=
  br 100 (k 6 18 0x1265b91f25e33c25a4cc9798e47c67a1e1154bc9b923424234a295121611a1a44390b2be5b44093d4cc9b92d23e48ce510b21e394679112c4808444919ca6288a8ad19634d1b) part26

set_option maxHeartbeats 8000000 in
private theorem part28 : ClosedState 90 238 (0x4000000040000000000000000000000, 0x8000001510800000000000000000000000000) :=
  br 113 (k 6 16 0xa391f11f11b2b44dc9791b15289a2a11a294a191f2462dcbf16614a2dd2d1462ac45cbb2021926789292311322a28d1b176848ff) part27

set_option maxHeartbeats 8000000 in
private theorem part29 : ClosedState 90 238 (0x4000000040000000000000000000000, 0x8000001510000000000000000000000000000) :=
  br 107 (k 6 12 0x12119e8791715a4e424287a222cc15687a161963144949693723a8598221e13149459a1625e4e51b13e24a4c48797684901) part28

set_option maxHeartbeats 8000000 in
private theorem part30 : ClosedState 90 238 (0x40000040000000000000000000000, 0x8000185511900000000000000000000000000) :=
  br 92 (k 5 11 0x4c929304989171fa4ec57837d192fc15e6f8f932426c2049793b4b4549130af37c5f84d8fd2ed07) (k 8 24 0x2dd311531be51517037cc322e98a6625e8d860a1a11627444489133434a29251fa46c991172ec9e88d91e28a2249293121a29aa195e21a37ca112123622e3f53115e236508a926c1314b486a325288c93711933c4dd3b22e222608bb2fc444998c129c28627498a5e2bc9b8df13326e14a988af4344d92123a1fa4bcc12cc1524a49b8a5a8a6189f8971be24c94a3a27c3f4b714315226a5284b8b727e52c9b8a94753b0a513730cc12f447c558bb0ab33cb111b14725c9b9212b64cc98919111262578a194d25a8f88f9311374653f2da29a29a988a91765385d93e2c413711e54a2286823c9092d4348c9fa15e2424b499a220a74453111143495a2e64848452d1d16e8f87ea6e4ac28e9491f11f2948e9824ec5685098a0c323e609927189991b1422645291f15e37c4952b1312b48687c976262262548cf24229457a2207123e26c9f92525a4dc67a222ed1d0bb133236484f913125a2a51132507)

set_option maxHeartbeats 8000000 in
private theorem part31 : ClosedState 90 238 (0x40000040000000000000000000000, 0x8000185511800000000000000000000000000) :=
  br 104 (k 5 10 0x1822564946f9072bc41c46c54a22528b3121121266838af26e26e4b51111143494a2620e37cb9) part30

set_option maxHeartbeats 8000000 in
private theorem part32 : ClosedState 90 238 (0x40000040000000000000000000000, 0x8000105511800000000000000000000000000) :=
  br 127 (k 5 11 0x15652c5c92d1fa16e5f8b30a146c2dc598c12f42cccf09d9332dc8d8998df2c49b89d99e2cd0b) part31

set_option maxHeartbeats 8000000 in
private theorem part33 : ClosedState 90 238 (0x40000000000000000000000, 0x8011105551810000000000000000000000000) :=
  br 124 (k 8 16 0x16e23642d1511b2b45192b11f0a74ac8a9fa29e42c9d92f11b4547e99e0ee4bc9485192f2dca78a726e33d3113b0ad23e8a8959fa8e84a94d2524ac4ac9696e33c8a8bf13325227e4cd3b11d2ae4b499a562ac639be61831cc32ec46c978af13f2844fd2111d15e6f84ec4c94722a4fc949fa1be8e9862ac4c46f9a25c88593b16e43448cfd0989721be48cc32ed0713123a22a4c4b91866289693b24a4ac495070df24a4a4989370a39fa4944c90d4ad192460df4ac4ad252526891f22e474ff) (k 8 18 0x5892109321e8c84cc4e907464638b12425f8b715a24247c878ad14e678868ab2322ec5f89d8ab21a879722460ee534978aba662745789b27a48c87a522522751d11915e2329199e2dc2545192523a5898a26214228e5795722e2dc2accd4ac24466a3e27e5f9350cd23a638b913f26a27e4851d0ab2bc2acb941c20e578bd33d0b04ccb3098a46868c713d45c4d8d51230ee24643d2912321e638d521a4b5190969474646a96213627e2ac9996241cd137cff)

set_option maxHeartbeats 8000000 in
private theorem part34 : ClosedState 90 238 (0x40000000000000000000000, 0x8011105551800000000000000000000000000) :=
  br 100 (k 7 13 0x12b25a4e49f8969331766789f98e27242c6389b2b426a2bd0b41c28c8797209d2e51912525e4645d92b13f2728589f15227227ccf2466288697a11f19e42cb715a23e31c4d49593918e47ccf0c72b426e63a328d831d1f2469091711b41cf9) part33

set_option maxHeartbeats 8000000 in
private theorem part35 : ClosedState 90 238 (0x40000000000000000000000, 0x8001105551800000000000000000000000000) :=
  br 136 (k 7 27 0x4492b1661424845194a47431c8e82253f0894b49593914e31cab24247d0b12b03e8894ad0b22a2ccff37c18e5889c8c742c42c588c73fccd10b23424228ca514b18e6691d13f23e85a921fa4c4c505092b23a2566290f1172cc25a8b8b33fcdf30c26247cdf33c9783349ba3e23e8c90d0ab19e8585890d45d3313213f2664a49ca32434b916e51426e47d0d12b23e4350b10d2e48b854a3264907) part34

set_option maxHeartbeats 8000000 in
private theorem part36 : ClosedState 90 238 (0x40000000000000000000000, 0x8000105551800000000000000000000000000) :=
  br 132 (k 6 19 0x9488d98e2bc5d86396e2ac23c968bb41c41ccf0af1562528690724a48c4351d3fce311d2621567f84e4ab9828692d14e6286391707196e4548d91d3fd0b11b19e45d2b27a4bc618918b726e31c8b90d44c8891f) part35

set_option maxHeartbeats 8000000 in
private theorem part37 : ClosedState 90 238 (0x40000000000000000000000, 0x8000105511800000000000000000000000000) :=
  br 114 part32 part36

set_option maxHeartbeats 8000000 in
private theorem part38 : ClosedState 90 238 (0x40000000000000000000000, 0x8000005511800000000000000000000000000) :=
  br 128 (k 0 0 0x0) part37

set_option maxHeartbeats 8000000 in
private theorem part39 : ClosedState 90 238 (0x40000000000000000000000, 0x8000005510800000000000000000000000000) :=
  br 108 (k 7 24 0x53c86898a662222328991b4a44794308ca525293d13629c9591f0c32dc9d88d89989991b435111251668f843511464bf09d93d26c8f92b21a21a88a0e2b42664945f9861866498a14a6885f8ad20e5c88d90d3fcf72021762624cd1321211b44cf709f90944c9992f1422768d8b320225e4052141c4bd0b12114627e4e499a268f88498a2563dc2c50b21245cff03dc9a93f46c9796e1ee588bb23e1627f9012fce3) part38

set_option maxHeartbeats 8000000 in
private theorem part40 : ClosedState 90 238 (0x40000000000000000000000, 0x8000005510000000000000000000000000000) :=
  br 107 (k 8 24 0x47c8391d12a4a456825d1f15a41d1111f23a2b48397633c13d1128f92921a8d8ad12923633c97a228c8ab0bb156465230cf0d526a5596225a4bc46d292462ec5885da0e689ee2dc9c91511f09094223e45490a0e23e7ba322dc47c8c9960ab17e8f92512141c8aa166f82ac8a9a2668859193144649a8c717a42c2f4cb44c46c69846cf746446c94a1a1ee91858a1604f9ee8d91d2168f84d45c90b0f723e61a364a53710a23e4dc8e93226a26e4ad192466590f2424e4898c516e6c901) part39

set_option maxHeartbeats 8000000 in
private theorem part41 : ClosedState 90 238 (0x40000000000000000000000, 0x8000001510000000000000000000000000000) :=
  br 122 part29 part40

set_option maxHeartbeats 8000000 in
private theorem part42 : ClosedState 90 238 (0x40000000000000000000000, 0x8000000510000000000000000000000000000) :=
  br 120 part25 part41

set_option maxHeartbeats 8000000 in
private theorem part43 : ClosedState 90 238 (0x40000000000000000000000, 0x8000000410000000000000000000000000000) :=
  br 116 part18 part42

set_option maxHeartbeats 8000000 in
private theorem part44 : ClosedState 90 238 (0x40000000000000000000000, 0x8000000010000000000000000000000000000) :=
  br 118 part12 part43

set_option maxHeartbeats 8000000 in
private theorem part45 : ClosedState 90 238 (0x40000000000000000000000, 0x8000000000000000000000000000000000000) :=
  br 112 part6 part44

private theorem closed_90 : ClosedState 90 238 (0x40000000000000000000000, 0x8000000000000000000000000000000000000) := part45
end Case90
namespace Case91
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject 91 238 g 8 h c s = true := by decide +kernel) : ClosedState 91 238 s :=
  reject_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 91 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 91 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 91 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem part1 : ClosedState 91 238 (0x20000000080000000000000000000000, 0x4008504848000000000000000000000000000) :=
  br 134 (k 7 23 0x2122129b89ba66374498979f222c4bd2b1364c44244da52534a19230b94748889992b26225e8e92322226c50a0e45ca385492d12d38c698919311528e98228655ca29372624b48b91b1312222847c91b474f10d31823c43accb1fe5d8608bb1fe31513) (k 8 22 0x29495897a4225e4b49097a47412a5e9662527588e9f22122b47489526a2128e93124626a2b4bb109266578eb444176848b91d61d68e9920b5484958b90f125a7c8b330c5247c8b51662e442471a3a6085249ba722b43ac4992727244d210eb0fa48448453a5e4e489895464a192b078a325c89796624e464949213e48f93d13d14926e968f91e2609111d21c612a49c3ca724a449d2b1391669e941474c51170b314a45c8f99644c7484bc9e8b547c94a122864a48f9173e4dd06e92942449c9893d25e7c8849311f23751b12f25249c7ca3e48c15a9487d26e252848dd26248c15a8493d2aa4d51f4443c45390916a4bd190f92324451712915a9584ac569112328489e931212284b310914e5e8c5474d5)

set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 91 238 (0x20000000080000000000000000000000, 0x4008104848000000000000000000000000000) :=
  br 130 (k 5 11 0x9ba5a55c45cdd2262e48c8608dd2325d89088c9213047fa122422e48c91720e718608b91c644d0d) part1

set_option maxHeartbeats 8000000 in
private theorem part3 : ClosedState 91 238 (0x20000000080000000000000000000000, 0x4008100848000000000000000000000000000) :=
  br 122 (k 6 19 0x82849d2b27271846ce324e909411d23fc9d8ad17225a48c6b9391764ec56a3224e48cbf19641c898718dd17241c8991d2f4538b3) part2

set_option maxHeartbeats 8000000 in
private theorem part4 : ClosedState 91 238 (0x20000000080000000000000000000000, 0x4008100840000000000000000000000000000) :=
  br 111 (k 6 15 0x4c429d1f11f1ea948988951d2a48b516225e4c44bd351623d4b912b2722b45e8bb12125e5394923a3a4aa895424224908569d61425ca26212262425214144249989b1372624244da422aa3ac4bd2d48c948909233250d) part3

set_option maxHeartbeats 8000000 in
private theorem part5 : ClosedState 91 238 (0x20000000080000000000000000000000, 0x4000100840000000000000000000000000000) :=
  br 135 (k 8 21 0x41c46c9ca2e22e23a4d48b8992829793723644d0d11d20e23a23a608c94353110722e8c850489931434fd1d220e23a4bd0d42426e264ad22e504849192bc4bc8e8f120e5248c84b92f25a4651744422e60844849a2e96850d2d32c4e4529d24c4898dd26a4248c84492d0449414b48495a10aa19131ba86a421364d4578c51ba4647ea560ad26a4ad0d12f4b4849072623cc8e853a229989393320e4c44d4989fa2927485145a8a53a4989354848489a921444bd) part4

set_option maxHeartbeats 8000000 in
private theorem part6 : ClosedState 91 238 (0x20000000080000000000000000000000, 0x4000100040000000000000000000000000000) :=
  br 119 (k 6 17 0x13327a4842a4a18a18a5484e909ea428b89515a28489862966474484948a312144c5fa6232c2bc9e92125e2cd1920a2264acdd0549133050d) part5

set_option maxHeartbeats 8000000 in
private theorem part7 : ClosedState 91 238 (0x20000000080000000000000000000000, 0x4000100000000000000000000000000000000) :=
  br 114 (k 7 16 0xb90f11729488ea624849e849c989394745c9ea1ea8f8989da1364f4938f125a2fc538b30eb166568949723b4c30972422b25c91b1e23b44d48da3a8b8305191e22624cd1d43c2cc9993116223e4acb93f428aa49350fe29a9388b25646c4a8cd08b2364acb92623c507) part6

set_option maxHeartbeats 8000000 in
private theorem part8 : ClosedState 91 238 (0x20000000080000000000000000000000, 0x4000000000000000000000000000000000000) :=
  br 128 (k 7 19 0x4e52b2621469684cccd1da8887293726225a4c45491133459a3e12b334568b30ad16672a320ab2526f91f4746b89793719a4a5170cb14d2b2224549112524c4508952f49a9371392564645e9353146b91d48c3944ccbd19a848a092d21215e4bc4a94d4ac8e91122e1be59943246868f9) part7

set_option maxHeartbeats 8000000 in
private theorem part9 : ClosedState 91 238 (0x800000080000000000000000000000, 0x4000020004842800000000000000000000000) :=
  br 137 (k 6 15 0x12118a4c447c9d9431524c446d2118a868578a91f2838d11d22aa354508ab9360e626d452963048f84991f28a9893513f26647c949312368688d93121a90a060a14b49593312f26a9e8c52427e8f5) (k 8 27 0x2652d272272314f91171f2908a72965044d48b94129e5549ba162544d46289893553ca189526e5540ee2144c52111a96890a862248b9414053b13b2165889312d2744ec4b50b10114a909392962427c9522b425a4e5011f28f87c9663a42a4628989a24a4314f9162404d519613145c5191f16609328a9892d354314c11622a44b50b3dc564998f315645c8f9be26241c394c11622a46f8569f23a42448d89912625a9c921345150a08e54a49c93d26e2c44c47e8e915a8f9072162161d250c3cd4b28a2747b9568889591b0e927a9b9314841a24e5312422c4748ad455031390ad196182a09763a43e474a2a2a432c8a921272254949ee40d0d09d26e29a504ad2422624dcc11621434e44c48d8932728a851a3e126959a222a1f2978959a2659010b141ce7)

set_option maxHeartbeats 8000000 in
private theorem part10 : ClosedState 91 238 (0x800000080000000000000000000000, 0x4000020004842000000000000000000000000) :=
  br 95 (k 7 22 0x428a727a12941c5150d2ae10aa19351ca50931107504142819524dc6284fca1136292948949331368696113f26a5549490d4c44a8c509d41d131372627e88388393d266142a089740cb10972864f4a093125628a40ce532c2c4868c522632cf912b1524a4558c514232c8390d1c6808e91112723a48993720e688f5) part9

set_option maxHeartbeats 8000000 in
private theorem part11 : ClosedState 91 238 (0x800000080000000000000000000000, 0x4000020004802000000000000000000000000) :=
  br 102 (k 7 17 0x27424c524a94a45152d1aa25a4c93508fa2a4d4296748a913a94a062922a47490709b27a3552d1333f51309b252252899034745044a94326e13d25d131b25d88a9214ac2cc7e8a346c286908b311d25a7498a23e46c9b91723a25a909153444544b51b14120e4ac8f91b44c29ca0a427a89c88d9394b42162552d272998a09392162a52b10b4844849ba2e2365986891b25a2369c8a947d01) part10

set_option maxHeartbeats 8000000 in
private theorem part12 : ClosedState 91 238 (0x800000080000000000000000000000, 0x4000020004800000000000000000000000000) :=
  br 97 (k 7 18 0x4e92114a454548879153444552f1662564749e9212524cc578d144c508a892f29e4844bc9d12143c5084b4cd44cf5099a5a4d45f92f1423d459a0222a7c8404cd10b4550722225a4ac488952724bc8e866a5223a7c887a2a6f88a9e621e4744e91122a344e5) part11

set_option maxHeartbeats 8000000 in
private theorem part13 : ClosedState 91 238 (0x800000080000000000000000000000, 0x4000020004000000000000000000000000000) :=
  br 107 (k 6 13 0x1be2642952f13a27e484c31964046688c88f21e2cc98a2619a504518a50a53d48c8cb2265885050f42c7990d) part12

set_option maxHeartbeats 8000000 in
private theorem part14 : ClosedState 91 238 (0x800000080000000000000000000000, 0x4000020000000000000000000000000000000) :=
  br 110 (k 6 24 0x1129695514e47ca328223e948949522849b90722e27c5690d17e35c25e8a91f23a688b105491f4a49588fa623547aa264647c8e9) part13

set_option maxHeartbeats 8000000 in
private theorem part15 : ClosedState 91 238 (0x200000080000000000000000000000, 0x4080824824010000000000000000000000000) :=
  br 101 (k 6 11 0x919212524b448d051492d4254a292916a66887a3a1e640c5148e94325e668818cd2d51911d0990f329a9992d28a504b920a26a48cd9081935474535330992664a9052d50d) (k 8 29 0x29d272725049b8f34341d2939452725344e53543c29c5a941214b1874a62524264939371d24a814e5a9371d28687492a5243a5314cca783a4d9266524a7931284206868868e94750511d27c264528a1a663649a8868954152108926e4d4504a6a064348290f404968459332824d4498970af4044a84c49c93211e28c4994e14e67a0a21a8185050d20a20a8099a5c829c4d9272722724a9374742e42e4a71428289c90529e2825c99a27ca483351d4c44b4434991165549c82650510d4b53713710d4e4952a64fc4e53d2664c46684590512a4dd1d4051b0e920224e868749727e85294525a126539311460854d457a0214a4d51b1011d28e891a0a848a6899a4e4d48490113d202668fd17216a74a3214d27a30d010933a44751b26619a8288e874a326c9091fa59812a9b9332324f50113324e4b4e91666389992d1fa2d44988ca1e202334bf11d40c8484dcbb35d2f)

set_option maxHeartbeats 8000000 in
private theorem part16 : ClosedState 91 238 (0x200000080000000000000000000000, 0x4080820824010000000000000000000000000) :=
  br 122 (k 6 14 0x1054d4968ad13532c29d231354746f89e9051464c49b9234248c89a8a78ad464db143156414bb14914a4c46d93d1428a8b3) part15

set_option maxHeartbeats 8000000 in
private theorem part17 : ClosedState 91 238 (0x200000080000000000000000000000, 0x4080820824000000000000000000000000000) :=
  br 100 (k 6 13 0x37c6684cd1128237d1d0df414848e90df1272624b4f331c2823a44991d3348296622a37cbb0ad19a2cc829b224e2124b4a088f4bc53c49966474f5) part16

set_option maxHeartbeats 8000000 in
private theorem part18 : ClosedState 91 238 (0x200000080000000000000000000000, 0x4080820804000000000000000000000000000) :=
  br 113 (k 6 13 0x13127a29c50c9aa123f4658c712322a474c91312524e4a28a720a6c87e9821fa4548e9312d43f48e88e96a8c84d4a293911e9393123a4b46593322a4150d) part17

set_option maxHeartbeats 8000000 in
private theorem part19 : ClosedState 91 238 (0x200000080000000000000000000000, 0x4000820804000000000000000000000000000) :=
  br 139 (k 7 13 0x5192320612649c234669462924b54126a21e4d5234c44844849ca0a2e42b53738c28cfd0a70a728c2949aa1e1414e446c9a93125a91a0a28a2369c931139414f943428c90853ca726e4e497a1e37c7ca3226e4fca785c9034c44c5352324b48a9d22a628c4689889338c818a295527249c91848a427e89c8ad41513) part18

set_option maxHeartbeats 8000000 in
private theorem part20 : ClosedState 91 238 (0x200000080000000000000000000000, 0x4000020804000000000000000000000000000) :=
  br 131 (k 7 19 0x14122653c27e44d3d4cc508cd10319a9386c9134b44bca692d28a4dc8189799a8c91b2622824c443cc348424e4dc499164b49891924244d15127236484d711113f464a084dcc31b2668888cd414444499331b2899152cc226948bb3d44444c488a2a4a50912f27e4dc4890512f1362553122a2aa4144b9154842349090528e898b31372528189792926e26e90890929515193144a498894a362222627aa1e26690909088a1e48484a32314a7) part19

set_option maxHeartbeats 8000000 in
private theorem part21 : ClosedState 91 238 (0x200000080000000000000000000000, 0x4000020800000000000000000000000000000) :=
  br 110 (k 7 24 0x26a5145a84b92741c4b4978a14448489193713249c9a9311e654899937474222474a716a87843c74a3225cb58b290a37ca08799490f310f2042f97931a1acc29491495753d4449895514646c50851a864cc5290923a5984449da1220e5252d24e212999311324649192931c21e8c92d074a324dd290969d24a53120e454c5) part20

set_option maxHeartbeats 8000000 in
private theorem part22 : ClosedState 91 238 (0x2000000080000000000000000000000, 0x4024520a04008000000000000000000000000) :=
  br 124 (k 5 12 0x11d47c588b926e3d44dc7a98612b4b4b508f9554749592926e48c8c8b5222628d1) (k 8 21 0x51448d3f27a246818d109e941514688a52f427a4c49f92343c8f98a14d2aa3148186ca8a988a2a3e7b92b08b22213d2ca2249f8d928a3954143c3dcd114b27a2ac4f45c93f26c9c89fa223444f468a0662a5223e3dc91a6a2464dc9494228a50c8f8a292234439481a6a2069b89a98a28a2948590322e6696a0bd0b52669b8a13645585e8ab3444fc4c89fa22294988b51a26689394512a554689313952110314533418a40d31394514a493d2862ac6c9111ca90a5a27a504918ab1112622628f8894cc28a4cc98a227b92916223e5549b94e0a79224fc98a5227c449391363dc8f98a0ab1368f8cb3451d05aa0648440d0b0d92222ccf70949ee8ea3209f93d444b3a424c450937172242968a713f2628f8b11660a394f23e98a1e688bf1867a85293d11140c4449e9ea26e5744996529a42d210f546449c9092a25c989330f54b45c829521111242858b93347b87296221648c48d3310b246668f7474d3)

set_option maxHeartbeats 8000000 in
private theorem part23 : ClosedState 91 238 (0x2000000080000000000000000000000, 0x4024520a04000000000000000000000000000) :=
  br 99 (k 8 23 0x4ed2b10622c4b450ca79224cd270915242454527a1495549993b0aa8894aca4a5a5149c8969491429393d1335344b511424264a48a393a51499895a125c84b448a4e11a4acb931420c8b91108f22e919ee40c27e4251118a40cab14927a274274a791614f22c5093f09129227e95a2293888a1224e224a588b29e20cad9094b49c93139c49c9993f25a26249d4314327e5147a92725a13f53c7aa6222e40c96a7a88a1e2223d52109d1b23dc5588b903222668e72cc4cc958f52063951908c94949c3d52116632c729171112e4f9) part22

set_option maxHeartbeats 8000000 in
private theorem part24 : ClosedState 91 238 (0x2000000080000000000000000000000, 0x4004520a04000000000000000000000000000) :=
  br 137 (k 6 17 0x13222c9093118629e5a82c44792745490a5a29c244619660931c69393913250488919093a2a9692308b29a30cb314e7a8a48b51312462d5151154b44b4f50932cccd14525a4d44d4b52223e443cf52f4688c5) part23

set_option maxHeartbeats 8000000 in
private theorem part25 : ClosedState 91 238 (0x2000000080000000000000000000000, 0x4004420a04000000000000000000000000000) :=
  br 128 (k 4 5 0x4dc48cc540c4f47c92d31c4b4d3) part24

set_option maxHeartbeats 8000000 in
private theorem part26 : ClosedState 91 238 (0x2000000080000000000000000000000, 0x4000420a04000000000000000000000000000) :=
  br 134 (k 7 17 0x831f21ee889010459ee32c8089512e4d92117a2224ac4c8bd2025f93708314f4a44a4951474ac4b9332025c84c8a28952725244ca3e4dc26521246454598bf3344e49192925a2848884c92d2ec7c91513f25aa792b44c5389993514a25c8e9011392665152b1332568a92d2423dc48496923335090909ee44cd1) part25

set_option maxHeartbeats 8000000 in
private theorem part27 : ClosedState 91 238 (0x2000000080000000000000000000000, 0x4000020a04000000000000000000000000000) :=
  br 130 (k 6 14 0x8b2963d49592712b1372d51114b2562848591126a4a45aa3213a50485a3e48d0313d2324b48891d10323a5c8889568490d) part26

set_option maxHeartbeats 8000000 in
private theorem part28 : ClosedState 91 238 (0x2000000080000000000000000000000, 0x4000020a00000000000000000000000000000) :=
  br 110 (k 6 17 0x5087715248c8f89894112e1ca434989524dc58899474264919372722845391d4a44e4a289d1322a45e95e252628b52261ee48c9c93311d4344f49b93f4a48992d16a6684a450d2d23a2d50f4448c905) part27

set_option maxHeartbeats 8000000 in
private theorem part29 : ClosedState 91 238 (0x80000080000000000000000000000, 0x4000022a4a100020000000000000000000000) :=
  br 92 (k 5 10 0x898a70cd41c5e91d2363e44accb0f930c4e49a8a792d2224dc9a9133e509) (k 8 21 0x2649c8b527a29c46d1f15a236589491563e44d4a19051627f87f93716a146608b112f12f47c5193d0b530449d213e4c712b12d4844dc4493b1f28a8a320a22a7f91d15a618538ff11f4144848a962132454c3334292938534878b54552d096a2a9796112f3fc608a113214f25e9592d07fa564ecc112b43d190ff23224450861a3624d3923a25e28c8791b16a4751f1151414bc8f91d232272474c12564f4f911d27a47c3045191f43c28ce329d1304f4828dd4849589594e878a690f25e16a58a2a30c7191332c236988a691b24e9e89899a4e42624dc50d3d46c9388d99a9092d12623e2428da0a2625688799626e4649e8a320a20a32ccd15a5389ea261424e44e44f451a6e8d92d24e14249cad0ad12a4b4c91968a8989152724844dc9a9392428d93d13924e649053e50914927a29c9891f17e3fc828b128228425687a2223623643c5791148412a9891b21e4851f4245048890944cd5)

set_option maxHeartbeats 8000000 in
private theorem part30 : ClosedState 91 238 (0x80000080000000000000000000000, 0x4000022a4a000020000000000000000000000) :=
  br 104 (k 7 21 0x254848a51224c47f89a9591ba4f52325a14a9394112d1fea185aa2212d2625289e92d42449d114544248d89b13b454539461094b45a893a2a3751312d2628389391b1274f4a092327250c899071394d51f10911b2868f898a4e828828a127248c6e8518dd2d4bf09692719225a498a12228aa5621246c93848c99212968a789513649c9690912246d3111b2629a8989352368f89392d26a46d0511120a588658b14550f) part29

set_option maxHeartbeats 8000000 in
private theorem part31 : ClosedState 91 238 (0x80000080000000000000000000000, 0x4000022a48000020000000000000000000000) :=
  br 109 (k 5 9 0x11525e534a18b920e28629e5389c93147c48cd522a8482bc9ca1247c9591123a41cd1) part30

set_option maxHeartbeats 8000000 in
private theorem part32 : ClosedState 91 238 (0x80000080000000000000000000000, 0x4000022a48000000000000000000000000000) :=
  br 89 (k 6 14 0x14254c4893929a30c4bd4112613944c889fe11e3fcd11f227240429c859392029189c90b27a8984a91327227280a3e21688825c88a4644d0710b2228a86a8cb22656885a0a3e509) part31

set_option maxHeartbeats 8000000 in
private theorem part33 : ClosedState 91 238 (0x80000080000000000000000000000, 0x4000022a08000000000000000000000000000) :=
  br 114 (k 7 17 0x13516223e30458a2a16a5f8b311d2365c85599a21e26a6098627222c478ad26a4a42c4bb0b930c2f458a2a6d8a68a4a864e49e8375294ac55c5993d0b34e52321e49c8d895895a528aa1615d28e234a0932534514a79514bc9493512f16a98897a3247490897a2a2522745393122a80894927344cb) part32

set_option maxHeartbeats 8000000 in
private theorem part34 : ClosedState 91 238 (0x80000080000000000000000000000, 0x4000022a00000000000000000000000000000) :=
  br 111 (k 6 12 0x588bd19a29e5149794125a3347b98619a2523dcc32e45141ac4aa624a49c8f71392524d47b97215666a122fc46501) part33

set_option maxHeartbeats 8000000 in
private theorem part35 : ClosedState 91 238 (0x40000000080000000000000000000000, 0x2004000a22ac2860000000000000000000000000) :=
  br 94 (k 7 15 0x98891a1213523a5c8ad212648a49391352729389c8ad4b4524539392fc4b49793923a84848a2623a4e44bd3111d4d523344638918519a24250d10912d095424a793914e49c8990d42d2113921a48c908869a26286291d2cc2aa4e45ca6212f172989393448685c921454e3) (k 8 21 0x93893a4224e4b48b92f12d22631456a5624e4bc95a2a858951532724f49d1391414f44f51722a22a49c95a166e842cdd2a42926e94e12e4544b45191542ca884b91527442ca909691542d270518a9344a894e2724544ccd124e7f9470858a313a49d131fe62a1a25651453889857a568588598e2549991721a5c828a4bc9a90b44cb92924346e9a625a4e49392112712e9588b896a566e9471a6454548a289511345c4e889a2a4f4549728c86e90d1124848a8a325a2a4848b92ac34c2ecc529422e898569522e4698d11492acbf12b22a1ba2a42749e9152565ca322ac48d0d23a34cb312d26a10a9493126e2467f84f427caf2723fd2b24e2464b4ab42c49c948978a334484a1a27a28a9584e97261868a2a2fce3)

set_option maxHeartbeats 8000000 in
private theorem part36 : ClosedState 91 238 (0x80000000000000000000000, 0x2004000a22ac2860000000000000000000000000) :=
  br 126 part35 (k 8 21 0x8c893a1a1a28a829d4904e927435151412664d519115232689920b543421a8a992344bd0c92169e88991b2e44b42e44c93747c6888f8d144c22a8996a4acad1562724d45a8b92fc27a8a88a97a4b48d8ad2ec2aca691b2862168a93d24222a6491d17226a4e4959134350907184fa5247427c9192f23a8588593127a5a91923e24e48c98a1a8489b16244c608c73fc3a88b0a196a2749993925627e344c90d12f48686490b4f45f84e91b2e447c688b521a4ac5f95a4c444c6192d1825d88e8b921a849221a62268e8bb11d4645793d17229444cd115a1922e48e97a24e25c47d130974750d51c22a93898a6e1494e49490d24e4acbf1922364c4959132e46187c9ba4b445464919344c5)

set_option maxHeartbeats 8000000 in
private theorem part37 : ClosedState 91 238 (0x80000000000000000000000, 0x4000a22ac2860000000000000000000000000) :=
  br 157 (k 6 18 0x4b49a8969354ac8a83449ca26454dd0dd424a388a8dd49c29d3114a12212a8491347c424b33f421222a37484a267e9722724849e890a3e4ac47d1514a2e43f4dd31448495890a264f444c8a93d1525c8b34648e90d) part36

set_option maxHeartbeats 8000000 in
private theorem part38 : ClosedState 91 238 (0x80000000000000000000000, 0x4000a22ac2840000000000000000000000000) :=
  br 101 (k 5 10 0x47c968d131c48d0921a2464bc5d91931423a2bc9792b23e44c629c66e8b5) part37

set_option maxHeartbeats 8000000 in
private theorem part39 : ClosedState 91 238 (0x80000000000000000000000, 0x4000a22ac2800000000000000000000000000) :=
  br 102 (k 6 17 0x9190923a2463748e90944c21289a567e844c959fa61848c8e9fa1fa6198a1132327e92b4542fc9593609ea564546291d3f48c9a2152345312422bc4a48491321a2724c49aa168f8cb) part38

set_option maxHeartbeats 8000000 in
private theorem part40 : ClosedState 91 238 (0x80000000000000000000000, 0x4000a22a82800000000000000000000000000) :=
  br 114 (k 8 19 0x12d22a2ac9d8a909692b23e7c9312e42728f848d1f2628a9ba11f45cfd0fd07d1c68a9662ae4e4538a927a27a4cd2316a2528f8918b538c29c998b52465888f88f9f26288f8b118a7e97e27a47ccd1571574547e8918fd27a8d820cf92a49c88a85c9fa9494f1492d45688d92110624ca721e17243c7ca3a0831225c8919f262849cf92bcc30489452d48e89f952264638ad18a17e7188b8a94c4264998998994d4878b08952aa21e9aa524b450d450a1a8a4ccb507b26a26a9792d21e6291d0c538d1932c454948b919a49c6e81527fa562e4fd2221364d4878ae935222106574a18cb4bc32c9a89b43c9e9662864bc94a4645c8aa326882569c91528696896a422b47f87f85092d42d272922a445c939822362a4569561623fccd1171522c4bf12b23a256878879561528596625e24268890899216939311522cc2a51d32d0d) part39

set_option maxHeartbeats 8000000 in
private theorem part41 : ClosedState 91 238 (0x80000000000000000000000, 0x4000222a82800000000000000000000000000) :=
  br 131 (k 7 20 0x53c9994916625a4844ea32242898b511f26a2ccd118a8d8599172e48693d09126644c8892d24e48448489a622265c8b321a69847c9a8ad49c504ae94516a988b094b14e2d44a84aa628e92d13523a6682b52d24e27e98a6624e2a50d16226225686a362369089689391b43449d2142c282988b11423345e9722624cc4c52123e46c5248f92125a938a093323e5c9f272885a2a0d33e4dd) part40

set_option maxHeartbeats 8000000 in
private theorem part42 : ClosedState 91 238 (0x80000000000000000000000, 0x4000022a82800000000000000000000000000) :=
  br 129 (k 8 26 0x4a49c91323e4c4588c128a2d44c4958988c125649d1d2529a89aa7a11d38d0913127a5d897871a421c65992b27a474d513d15a24e4ac8d9aa484a50e327a1f28e87c9334c45aa2215a47c959070f923e6493131c46c8f9132224544f48d898a2a32c9094a52cc512b25e4c48e9a24ec5c8cd091a964cc52cad272514539290a51464544d49491f1628e9f20f94ac9191d0b921e4e48ea3e6889c8ad1a2475170ad25627262a266f84fc4b8a14ac43d1722625226c95895a468ea3225e2468789aa6234489a1a28a38c5a9312762b423e7c93145c27a4d97227a5349f92b0b92f45a88d8b92b62364acad96a50a0e22e2a48e90744468828a9c93316a8e89ca2e14b45ca711d2cc6885993546c49c9493322e4751146429a8890b1331423051d434e5) part41

set_option maxHeartbeats 8000000 in
private theorem part43 : ClosedState 91 238 (0x80000000000000000000000, 0x4000022a80800000000000000000000000000) :=
  br 109 (k 8 20 0x13b2724ac949210972424a51922a2fc868a092b13945c4ac16c958c521a9b8d31464f4a2a524548c931152668af0a114e4344551723226a2a49791918a8ea0625e45c8493525a4348ea1610d4ac8390323e45451481881a62206868b10b14848a91f4b428a5351125e3049592d23e18247c589526689c94d22a4b49890f11519a4b52b25e40c5351b13129a1b2a09aa13641c4e46a9425ea462465046f8cb23e598a710f2062a4978a712f21e598c118e206919867b8979231763049b8889aa42c46c90a062224b4444d546432c56881a8a8a8818c32fc3448e915434f9) part42

set_option maxHeartbeats 8000000 in
private theorem part44 : ClosedState 91 238 (0x80000000000000000000000, 0x4000022a80000000000000000000000000000) :=
  br 107 (k 8 42 0x3e5210ca56c3789892a564a0a3e18c47d3510b2941c69a8fe57c3a94f0e345c2424dcdf22e9687111e47438c8f91d4f44c49e92d23a4587e93a1214c53b2861f242cc310b2cc3e4a3056a3e4748c88c91d45c858e344c2429788525a28c9a929226226719a62121c642c9aa2e47422c628a091d344848689fa8f88f91d1f242494a261f29089e94123a27e475294650313913d1372bca6943344569192421f244c9090912114a5348e9a24650318a58871a1a12d10b2269a846a6247494a1240cb91961862326490b2d4838c1098a1642489a1e1f280822e899093f4ff) part43

set_option maxHeartbeats 8000000 in
private theorem part45 : ClosedState 91 238 (0x80000000000000000000000, 0x4000022a00000000000000000000000000000) :=
  br 115 part34 part44

set_option maxHeartbeats 8000000 in
private theorem part46 : ClosedState 91 238 (0x80000000000000000000000, 0x4000020a00000000000000000000000000000) :=
  br 121 part28 part45

set_option maxHeartbeats 8000000 in
private theorem part47 : ClosedState 91 238 (0x80000000000000000000000, 0x4000020800000000000000000000000000000) :=
  br 117 part21 part46

set_option maxHeartbeats 8000000 in
private theorem part48 : ClosedState 91 238 (0x80000000000000000000000, 0x4000020000000000000000000000000000000) :=
  br 119 part14 part47

set_option maxHeartbeats 8000000 in
private theorem part49 : ClosedState 91 238 (0x80000000000000000000000, 0x4000000000000000000000000000000000000) :=
  br 125 part8 part48

private theorem closed_91 : ClosedState 91 238 (0x80000000000000000000000, 0x4000000000000000000000000000000000000) := part49
end Case91
namespace Case92
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject 92 238 g 8 h c s = true := by decide +kernel) : ClosedState 92 238 s :=
  reject_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 92 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 92 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 92 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem part1 : ClosedState 92 238 (0x400000100000000000000000000000, 0x2000400082050000000000000000000000000) :=
  br 126 (k 6 16 0x156156958a39292763e49b92d47c728558a32d4839150cb1563dc939072064ccbf1371f247d2f0a31662d5171e628e2962a51f27a4bc47d3123a1565a8f71661c68a89e91d41d19) (k 8 22 0x41c3cc999ba13528481a1a2b43cc9312a1421667fa3e2361e67f88da1a41cab14620e26a4bd1b2d495846c9595625e504cf23e28246c978cf2d44985a8ab41c2061264b94b2d46792912b2ac8f9e6285111312822cc9987fa0e40d2d09a93d0dd4ac6789f89f1273fca09462ac27c4f49399e4ac55a222564bc9389f13b33d0736428d331e65f8819370bf5048d91f25a28e4fc4b8932965a8598f3206678978cf23e2824bc5193346c4b4999667f98e14a41c6e8958a31111468ea0609d09d4b53909325a28ca99965046c93311b25e6e98e8587992f11b40c2624e425c52a5e81897a363cd110979314444c88890346d0d23a42cfb1291293747d8cf1e68b83f89728641c8591715a25a2d449cbf2168a9c612723a6793b21638c7d9111aa8c8a0849c9589f40d0725e47c6291b2161f66388d88195631cb311f2165048a8a524e474988b330ce5)

set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 92 238 (0x400000100000000000000000000000, 0x2000400082040000000000000000000000000) :=
  br 100 (k 5 13 0x7b849a1645c3dd1d25230cd51fe2b4474839fa3cc7c8cf) part1

set_option maxHeartbeats 8000000 in
private theorem part3 : ClosedState 92 238 (0x400000100000000000000000000000, 0x2000400082000000000000000000000000000) :=
  br 102 (k 6 16 0x2667e899096a76838a31432664fc9d89da0e13a4751508d12e52c41d3b13a5984ba2649c8f9e61ee41c9a8a19071ee9d8fd13b3cd1b1154ac12d2664d52946c9d92b1be3cd171f212d27a8e89b11a4ac8f8d91823e50b) part2

set_option maxHeartbeats 8000000 in
private theorem part4 : ClosedState 92 238 (0x400000100000000000000000000000, 0x2000400002000000000000000000000000000) :=
  br 115 (k 6 17 0x13528247c9590710728252c8591725647c9392f44c8e89a89a93329a859071072864ccff25e608f921a13249c979371551324dd3d32c598c3) part3

set_option maxHeartbeats 8000000 in
private theorem part5 : ClosedState 92 238 (0x400000100000000000000000000000, 0x2000000002000000000000000000000000000) :=
  br 130 (k 6 14 0x9392b2764342ad1f25a45c4bc8f8fb31c5991311343c22a9790f42c1f663a222924bc93849cc74447f91321a47cf3) part4

set_option maxHeartbeats 8000000 in
private theorem part6 : ClosedState 92 238 (0x400000100000000000000000000000, 0x2000000000000000000000000000000000000) :=
  br 109 (k 6 14 0x25241c4348589f2669b8b288891a1ec9e94d1463e499929216968a593321635c8b89d9291f22768b9822764ad073345f8e7) part5

set_option maxHeartbeats 8000000 in
private theorem part7 : ClosedState 92 238 (0x1000000100000000000000000000000, 0x2002480482000000000000000000000000000) :=
  br 121 (k 7 18 0x2624844c85050326612e8897a2c45288890314a5b89092529c8d84993b22251c9b84193729c4f4a092e29e998a493b26a4452524213648492a1e28229d1b0852224dca389b14125d2b4342ec5ea2626e26e4d51b1414ac8892f34c47c928a394b27e89881a1e11a4dd0945c4cc498a713e29e868a69624848b92f14d25611a9792144d15) (k 8 20 0x528bb12622a8988991517638cc512b12d23e89a7225e2ac27e8984e9f26293b2dc3e5350a995712622c5394126e4b47ca4a2ec2ec5ea267d824caf26615e7c8fd0df1565693d3044ac9a91b16e0b738d171f66184d92b18625a898c11150c145cf94244d45e93d15a14a5b9b21f26687c890890a5e24c69a2a14658c7189f8e32544d9132660fe44c970d314351c95a2a8f88a89092b44c38d1f37c8184689b27e50c718d9256878b512d3ec3e47d89987f12e81881a1e5b82c4df30d110fd2364948c92107da4a30447c938c33f42c4cd45c3ec3ed2128246c4cc4da3e28e47c4da56464928b54450d)

set_option maxHeartbeats 8000000 in
private theorem part8 : ClosedState 92 238 (0x1000000100000000000000000000000, 0x2000480482000000000000000000000000000) :=
  br 133 (k 7 25 0x50c4492f12f4e44694112627ca38f92622624bca0a4223c3a8d323629c3f471851a26938649211133f44b4908f92649a88f31c6c8c312f22629ca512d23649c8a8a51154850d0498e32269683b91315626d390f921425ea39a640c51c9fa8625e51c9c8ab3f4868a50a329cbd0a197a364cd) part7

set_option maxHeartbeats 8000000 in
private theorem part9 : ClosedState 92 238 (0x1000000100000000000000000000000, 0x2000400482000000000000000000000000000) :=
  br 127 (k 6 17 0x40d3524e4dc979431431fa95855898927464969331fa294708b145c3cc9a91746c8788ba122964ec9788d10a4cc7d8f328640c958a50f345c2953547c2649a91b24e2f49b8cd11b262698fd42c2128f9192823f515) part8

set_option maxHeartbeats 8000000 in
private theorem part10 : ClosedState 92 238 (0x1000000100000000000000000000000, 0x2000400480000000000000000000000000000) :=
  br 109 (k 6 14 0x21a4cc84879a56086a4a5293f1e68d9190f34544ac8191b4bc28c4dc4a8a32624ac9989d3cc9d8958af1463cc819334bd1f11b2420a728c6997a10329650d1f4bd0b11f22a2ac4bc4fa163cd1312f16e42ccd) part9

set_option maxHeartbeats 8000000 in
private theorem part11 : ClosedState 92 238 (0x1000000100000000000000000000000, 0x2000400400000000000000000000000000000) :=
  br 115 (k 7 16 0x9e9352824ac9391918214e2964eca3a3e33cd312110926e4ac9f93b28e1469793326a8f9b61463049784a9432dd0f04e4a51328d90f0cf49c26a518d32f50b08c8b115e7e8bb21e21e60a2e11249c4bca389f4044051f256314c913d23644c50c9ea564bc6991924e13e5348c9272a451c8c92743511) part10

set_option maxHeartbeats 8000000 in
private theorem part12 : ClosedState 92 238 (0x1000000100000000000000000000000, 0x2000000400000000000000000000000000000) :=
  br 130 (k 7 20 0x4bc4f8ab2724b4a18d31e64ac27c898a31a68891b24e24e46ca712f22238d210f319614e8d931242222938b74345349391b0a590d25a4d4559262965196e34c2dc8d94a2c4898e345c146888a711149c9b853a4221a3cc9d89f2224dcb709f9372dd173648788892126e45c978d31c60d34ac979e61a689a2a27e27c51d2d12543450c86a6e3cc4dca31211464c492a1e44d01) part11

set_option maxHeartbeats 8000000 in
private theorem part13 : ClosedState 92 238 (0x10000000100000000000000000000000, 0x2000081408000000000000000000000000000) :=
  br 114 (k 7 17 0x25a25a9793b1e61564cd250ab24e908909b64ac9489492116e2b51b17a16e10626ca18db14349c929332424a51b17a8c85585596a16e8ca2e1823cc969194544b49492f2564ec8a921232828748b72365f82f48a9d241cc9) (k 8 21 0xa7a3a4bc46c24cb53cc25e26a7997e294a0879a2a6d88a8db2428c88a92f2424cc578db18626e7999622a2324a4db17e3ccb715604e94149c6d9372328a89f07493724e4051515627cad23a32c5b99211a24a648809132d455a1625e4b4474c314a2dc6d90b3ec24a8d88d93f2844fc8d9762ac2ac7996a46427e465212762dcfb162324c512517624e51c9094347427e8d929314494438bb26e4cc589172522fcc30629332328da2236c649ce0c32161f624c94a4a45c30cbb46c46cdb1e632507057a1644ca18d516e22679a0a2762769a93324a4a45d9132562bc8586088d9ea2bcb51134544949a852c95a4a96931252454899ae2224ec5891322a4151711513749c5b97e24a2ec8b91341cd30a1097a2224c5293b25a4fcbf20a2dc494c92323ecbd)

set_option maxHeartbeats 8000000 in
private theorem part14 : ClosedState 92 238 (0x10000000100000000000000000000000, 0x2000001408000000000000000000000000000) :=
  br 127 (k 5 11 0x20e4942dd1d34c8985692515328647c9d92b1522d51723a44cf7) part13

set_option maxHeartbeats 8000000 in
private theorem part15 : ClosedState 92 238 (0x10000000100000000000000000000000, 0x2000001400000000000000000000000000000) :=
  br 111 (k 7 15 0x52d2f25a2947b8528959ee558a58f72565b8f312928e49c474a39290b34ec7ba3e8c8509191e68a88c93b1564cc8a9374446989292d1272568c9fe24a256698ab0ab4b451d110889568f9151352d50b055a4225a8f890a4e2624a48f9271472ed191fe42d07) part14

set_option maxHeartbeats 8000000 in
private theorem part16 : ClosedState 92 238 (0x100000100000000000000000000000, 0x20004114d4010040000000000000000000000) :=
  br 99 (k 6 11 0x11b4344352b1034bc8b8cb13519634cbf04690310327e88a4a26628d1721a4849789284e8a345d290a92fd0f) (k 8 23 0x4dc24ca0a3a1429a84ed334044d413236cbf04ca3a4bd374352112f26a4dc2662769b92f4351d09d9354dd211324050912a1332fc2fca0a4221a54490886a5e2644aa124b8a315614112e868db1464c4a396226a21a8089a9414845193e2cc2562769ba125b8474589a665825d2f26a50c4253726625e4dd0d13e2864dca595713e4ccab256212504809312562428689f474509293545e82825596e2846985092912f34d0740c25c25ca918211f4949c854a3a24a47d3d25e3049d09fa4a13a8f92f40c8384693b23652c438a391127a11aa5a4a25c4949d09fa4a819072cc12e4d91b09912e9784b91f4cc2a51d24a2668384fd254a50d11b13a25c4784ea3a3642551109d2364ecb320e5d89288e9072225d8ab93b23a49483a1a69a1e08d4946594120e26213a88892a064a49c9331828786c8c114a26e8390f34cc5)

set_option maxHeartbeats 8000000 in
private theorem part17 : ClosedState 92 238 (0x100000100000000000000000000000, 0x2000411454010040000000000000000000000) :=
  br 115 (k 5 14 0x11108489f5050714e4cc9284b883a122a52f04b93d50492a3e4749492b12f21e60917) part16

set_option maxHeartbeats 8000000 in
private theorem part18 : ClosedState 92 238 (0x100000100000000000000000000000, 0x2000411454010000000000000000000000000) :=
  br 90 (k 6 16 0x12122e28251c8b8911464ec81897242668528cd34c26a84a2a28e24c998d30b322a2650f10f1262a4a092e40c5299636c43c25d03090a6a40d092026a88892114a4fc4f8b322e304e7) part17

set_option maxHeartbeats 8000000 in
private theorem part19 : ClosedState 92 238 (0x100000100000000000000000000000, 0x2000411454000000000000000000000000000) :=
  br 100 (k 6 16 0x4696a404908909274fd150468a7454ad15632c4049592133c4345344b93a5b84b92113a24e638275212528688a9292dd0f10f35433c538b139c5e917) part18

set_option maxHeartbeats 8000000 in
private theorem part20 : ClosedState 92 238 (0x100000100000000000000000000000, 0x2000011454000000000000000000000000000) :=
  br 130 (k 6 18 0x9484ed1549c9788195728e10251c8d15a25e9aa360ad4544ea262ac444b113212b13927a21d3f40cb71271491464c4888974ac8d88aa5e6984e8c124a25e69a3a41c46c92a0209f29e9a9252f44d4cf) part19

set_option maxHeartbeats 8000000 in
private theorem part21 : ClosedState 92 238 (0x100000100000000000000000000000, 0x2000011450000000000000000000000000000) :=
  br 110 (k 5 13 0x44c6085189ca6a49c82a522dc13a9291724e46c569432264cc81a1e21e2c4bf12923a4cccf) part20

set_option maxHeartbeats 8000000 in
private theorem part22 : ClosedState 92 238 (0x100000100000000000000000000000, 0x2000011440000000000000000000000000000) :=
  br 112 (k 4 12 0x608cb09992f12e8d97e3745b8d518a2c45e8db) part21

set_option maxHeartbeats 8000000 in
private theorem part23 : ClosedState 92 238 (0x100000100000000000000000000000, 0x2000011400000000000000000000000000000) :=
  br 114 (k 6 13 0x2824c44e8a096646c2724ccdd09743d1f0ff2d447c8192b45c52ca192721e89907093a6e2ac6e8c92ec4fc49494a1e45cc711b2622664d899a4a2c42748f88fa664ed0f20e31cbf) part22

set_option maxHeartbeats 8000000 in
private theorem part24 : ClosedState 92 238 (0x4000000100000000000000000000000, 0x2002011502200000000000000000000000000) :=
  br 96 (k 6 12 0x9a8bb1be30c4846f89790f27e484a923249d1111d15230cdd0fd09f4747f93541c49449c99a3a25e8c9111fe4b44e87f854a3a5d9f621e3dc4c89093312143c9399626650d070f73ecc5) (k 8 26 0xfd21a1fa908fb1114ad170fd0fd4843f51721a3ecb50fb0fb2568ba6e1f64353b12b10d1f65a93b0cb45d4d1265044ac8b94e0df14a45d11117484538a389fa427d95212b1f68b9274b43f4ad16e2422cc7d94613f37c24c909f633cbf129222434a793526e5049d8b10ea4847d98609d18a2cc9d8ad30c4bc45cb326a958628c33eca08a093b2566797a23e23e7e87da3a2449387d96623a5d93b2561f61fa4ccc3314e509591f30c7d9ba2562647f91d26a45c1fa9083f5212c4b316e5043f486a762661d45894121a4bc8e91724a7d8cb41c4949389f92745c41cb10a322241c53865a2e5d99a12520e878a09074d44a85050f097a824c94f26e2849594d23a6791f25219e5a91712928e43c9b91f27649c8b9ee11f2fc5b93519e7087b98644513)

set_option maxHeartbeats 8000000 in
private theorem part25 : ClosedState 92 238 (0x4000000100000000000000000000000, 0x2000011502200000000000000000000000000) :=
  br 133 (k 7 22 0x9c88104a5432967b89313e51d1314a374469272561121ec9c84f87ba725992b2262344a4dd14a5b93523a25a4e4528529394d49f896a3a13a294b513527e4ccff46c5e89a92525a2a50708f27249d1103d9354944952b27e49c50c9291b24e4cc9a9462724ac9292732c2dc51a3e878cf) part24

set_option maxHeartbeats 8000000 in
private theorem part26 : ClosedState 92 238 (0x4000000100000000000000000000000, 0x2000011502000000000000000000000000000) :=
  br 105 (k 7 16 0x5290712f44446c8394e14a4cc2952524e32c5192d0c119687852a26858928928a342c42c50a4e32c7e853a0e598a08a58fd4a4528a59074948c84b907232504ad1074e44e48392543c899330a521e4e50b2f47b83f4992824d4888a089726a4447ea5220e2a51b24e3dc41d0f2ec41ca092914147c9d856a4e21e49cbb0a094d24e25cad44ccf) part25

set_option maxHeartbeats 8000000 in
private theorem part27 : ClosedState 92 238 (0x4000000100000000000000000000000, 0x2000011500000000000000000000000000000) :=
  br 109 (k 6 16 0x24a84813b2cca6a724950947c8e92b17628e47c9a92511d2525d93b21683883a2644497917052a724ac9294d25254ca592f15228e272979251668c88ca4245cf7) part26

set_option maxHeartbeats 8000000 in
private theorem part28 : ClosedState 92 238 (0x40000100000000000000000000000, 0x2000415502000000000000000000000000000) :=
  br 127 (k 6 17 0x14312628c9b12b45c2c50f17a31c4945a92b2fc20c8f92917e2ac62a261265cc9494d13e2525051b25e4cc8784990f27a4bd1524e21e959372268588f931282305030a18a12564dd1312b42cfd) (k 8 25 0x2044d91f09e94b27e8f9334949d8ab2562d4608c713912e504a194711d2dc24cb312930c46430d1d49c9585fa664fc9b88ca5e2f45793b11b40ce10b712e49c8f8989867e8559031761213f49c8a094b47c5b903262618908d924e4ec958bd15e2dc609f66288b99a25a4ec3ecbf11f25609f4b450a423848e9be0df474c311d45428e8a92b21e2ac7d8c34a4c9090a722949588a89f2569f8b51390a32b4fb21e1822364bca522a2365984fd3944c2ccfb30c4e45352b28e4bc9993f13f44c9e8b53f44545988a8b343cb742c2ac4ed25055a3a51c9da361dc2ad3d12513b2ad2b09591b4c49eaa61569b90f09724a8f87d96a4cca192d04d9262dc26d1b25647c26cb51f68187d9034bc8984b51d23e44cfd11b1fa44c9392f2ec25a2d5212364dc7d8b742cd5)

set_option maxHeartbeats 8000000 in
private theorem part29 : ClosedState 92 238 (0x100000000000000000000000, 0x2001415542060000000000000000000000000) :=
  br 125 (k 8 19 0x9793312656451897a3a0934754713f25e5292714113a4b48698a25a598c33044345fa0e21a2fcb717a12114a8b8ad1822423050d051d2b23646497a1a83a060951121b4a793314a978b30968ab4bc948529294850d05096e2ec6799214e40c94881a5649d07107095a8e41d1f16e29e2628f8b74bc4b89592f4b44c496a8623e41c4b92f286538b522628c4c4a913526628c899274851d12f13325e4c52123e4ac5188fa8e28e28d1d2262d447c93893a3a83a167e8ff) (k 8 20 0xa593b20609723e8c9664f447ca39392764c85094a12e23259a561665a89691712940c45cc335420e8b9762664bc23e49c999868b90333c47c968cf17640d3514726a12b4c49f89730c2669884ba962965b92b13325647c98a32818254a6a5a47c6190341c5d97e12f47c958a71332b2434a5a0e0691764cca1a5a2aa458a720613f272a393547c29c81a5614326251c418a74b48fa0e23e9297e23e40c9291a11a2fc485072d50b09590310343413e948a52562bc9d90345c8389892b206859be7f8818598bb16a8b8bf10316a85830cdf21614630cb317e7f98e5044bc4e51f25623e9a88f94b4948a85b88aa168e8968a123e6284550b0a109f4b452a2e5d88e98633c4ac928a126e2566189591942c3f48c8979a28a91d19e1868b91f1567f9290a325e30c8b96a12d42c8b88e98618642cff354c9)

set_option maxHeartbeats 8000000 in
private theorem part30 : ClosedState 92 238 (0x100000000000000000000000, 0x2001415542040000000000000000000000000) :=
  br 101 (k 8 19 0x9090b097a3630d0d28e12d46c6190d31412e2ad2f232272484c540c33c9090b4742ac9d855a5247490881a1a23a4cc9090d103266558c742c4cca38cf2624a48ea3212251c9493921a8b9fa11d2ac5984e8b312e4ed191191569991513b4dc28452c999394651719e42c4ec598ab26626224d1d21630c979173851f0ab23228c598c70c742c2fc55a0645d2b16e5041164fc4794514d4b51723227629a8b8c34ac8e852a4212e45cbd11724247ccf21623a4c48c92f25226e474bd22e2dce13244ec998b327243433c908c742c19e85a265a8978979374348c89322e4c48591f24a474d5) part29

set_option maxHeartbeats 8000000 in
private theorem part31 : ClosedState 92 238 (0x100000000000000000000000, 0x2001415542000000000000000000000000000) :=
  br 102 (k 6 15 0x4ed2b22a45c8f90d2266f89791d22e22a2568691d3fcd90959b247c59a161b226a8f89a90b2668e89999e5594117624e47c42cb122e658276515294ac8e88ea0644cd5) part30

set_option maxHeartbeats 8000000 in
private theorem part32 : ClosedState 92 238 (0x100000000000000000000000, 0x2000415542000000000000000000000000000) :=
  br 132 (k 7 22 0x8390f10725a25a5d9550bb294678cd45c9793b11720e6188796e252464569070a52528b9fe25e2dc529212fcfd043d3125a4bc5d91d3f50b067a0e42d3513921e4748b90b32c638295110a545c4448e92514e8584d52922e83a5625642c8385291f20e6288b99e898d9) part31

set_option maxHeartbeats 8000000 in
private theorem part33 : ClosedState 92 238 (0x100000000000000000000000, 0x2000415502000000000000000000000000000) :=
  br 114 part28 part32

set_option maxHeartbeats 8000000 in
private theorem part34 : ClosedState 92 238 (0x100000000000000000000000, 0x2000015502000000000000000000000000000) :=
  br 130 (k 8 19 0x9945c8c88ba2241c45d1b25e4949891d13520e4bc8e9252628688690724a4748b96215633c9591d23630c46d2f10349c4e4889271828b89d4849690b0fb3fc8490f1211373ec9691d0af49c4dc9c9211f64bc8ea361f69d88c91b1192944852742c4dc8e88c91d46c85a0627246cb321e12f3ec8a90323a43c598978a521e40c59a165885697a0974748d91f21e49c50c42d2b17e46c979272ed0713713b24228d1d24e2cc879192ac2cc8d8ab3fce5) part33

set_option maxHeartbeats 8000000 in
private theorem part35 : ClosedState 92 238 (0x100000000000000000000000, 0x2000015500000000000000000000000000000) :=
  br 109 (k 8 25 0x15641c8d92126e14a41d1f13b18241d0f1251364ac43c92a362649091f4a42f5193dc4dc6991b23226e35469a2e2ec2f4ab21e8188f8929074645d9332821ee8191b09b2068795a1254dc488ad28224a4a48ca0e24a24a8d92f40c9992113a242242839561424848d92512541c8199a4ac9f11f16625e2cd0f2064246095e17a1368790322e13947c6c91b2568498e1390f74849493725a4fd1b1212528386aa3e4c48a89d8bd20e8c90f24a45d0511a33c9a91117e44c8583dd2f14a4eca38832622cc4cc9d93114a2cd2526a4644950512526a414528b345c859112264746785691911915a7b90d40ce1) part34

set_option maxHeartbeats 8000000 in
private theorem part36 : ClosedState 92 238 (0x100000000000000000000000, 0x2000011500000000000000000000000000000) :=
  br 122 part27 part35

set_option maxHeartbeats 8000000 in
private theorem part37 : ClosedState 92 238 (0x100000000000000000000000, 0x2000011400000000000000000000000000000) :=
  br 116 part23 part36

set_option maxHeartbeats 8000000 in
private theorem part38 : ClosedState 92 238 (0x100000000000000000000000, 0x2000001400000000000000000000000000000) :=
  br 124 part15 part37

set_option maxHeartbeats 8000000 in
private theorem part39 : ClosedState 92 238 (0x100000000000000000000000, 0x2000000400000000000000000000000000000) :=
  br 120 part12 part38

set_option maxHeartbeats 8000000 in
private theorem part40 : ClosedState 92 238 (0x100000000000000000000000, 0x2000000000000000000000000000000000000) :=
  br 118 part6 part39

private theorem closed_92 : ClosedState 92 238 (0x100000000000000000000000, 0x2000000000000000000000000000000000000) := part40
end Case92
namespace Case93
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject 93 238 g 8 h c s = true := by decide +kernel) : ClosedState 93 238 s :=
  reject_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 93 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 93 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 93 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem part1 : ClosedState 93 238 (0x800000200000000000000000000000, 0x1114110080900000000000000000000000000) :=
  br 139 (k 6 19 0x978a1a3a27c9989d92e4d49489e92946c5a92d11b04793521260a52668a324a25a9884ec8e92925a849be3fc7286f86fa123fcc914924a15a8e8c92523fce1) (k 8 23 0x9927a4ac489452664e4968b3096a521451363ed29048a5a9aa264dcf315a4ec4a49a8ab1f623626a4eca296e3ec5589544d0316a129276252568ab3651d143252236899ee12e26cb394911a27c4c89514a1327089689d1324f4a08e11928e870a7213e9a8d909d106474a092d2921d24f8c911a23caf879891142a28a71469487089d9e627a9484fa6a8d92b14914914e4b4899c21c29c88d9322944a84889927e294e91b25ba1e29220c4a93528a26e548f71b21e69383a52d0e928651c9e92d2949393543c2652b2262761d250537152534668c91321929a92b14127d1b08ea762442353312f17e8192d11e25c648cd2364d47b89f4a42064ed1b14a3dc93956848558f30f70e947495a1225a4249e92723a3cc92a266f87988e8ab40c5244c92923a40ca0927162668e51c2638ff)

set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 93 238 (0x800000200000000000000000000000, 0x1110110080900000000000000000000000000) :=
  br 134 (k 6 13 0x549294248a9310e90e94ec4c8ab13b424519822762649c9ee14a4c4b50f7236236848b53247f8d912f22615a6c9291fe2fcfb) part1

set_option maxHeartbeats 8000000 in
private theorem part3 : ClosedState 93 238 (0x800000200000000000000000000000, 0x1110110080100000000000000000000000000) :=
  br 107 (k 4 7 0x928fd0e14548790d25224e4a4878989623fd09) part2

set_option maxHeartbeats 8000000 in
private theorem part4 : ClosedState 93 238 (0x800000200000000000000000000000, 0x1110110000100000000000000000000000000) :=
  br 115 (k 3 4 0x1fe6092906693d30509) part3

set_option maxHeartbeats 8000000 in
private theorem part5 : ClosedState 93 238 (0x800000200000000000000000000000, 0x1100110000100000000000000000000000000) :=
  br 136 (k 7 18 0x25c958a2a0a20a949a63f45149f8a318e4a48e9ca1fa3dc34d2f18e9392d1052dc2524b5091ca2d45189392d27242505314424424b127c4bc8e93d24e26c8299e286294f309792934c295270c72fc86a061b24a46984c92921228d171622124f85152f1324f4518d933cc11371451468b89f12f33c434434ad40cfb095a2a4a4848c512b18a5149c93d304f5) part4

set_option maxHeartbeats 8000000 in
private theorem part6 : ClosedState 93 238 (0x800000200000000000000000000000, 0x1100010000100000000000000000000000000) :=
  br 128 (k 6 18 0x4dc7e92514b0974949888d4b44dc991d22a45844c93123c978b31292628b8f509992b3f51d09da622649593d1524744cc8e9352628b9291ea848978992128688488da5a14a94894a2e25245ca31174950f092a1e43505) part5

set_option maxHeartbeats 8000000 in
private theorem part7 : ClosedState 93 238 (0x800000200000000000000000000000, 0x1000010000100000000000000000000000000) :=
  br 140 (k 7 24 0x1224cc4a92726a23c828b12628492d1464945349892725e7e89393112f26249d0531c494f512514a454938e71a64eccd1ca29a24a6684aa1249c4d4e52626489992d133294988b51927987e90919a23c539054044ac5692721e7d884884a664545184eca512a4e48a9d24147a8f71f6868ff) part6

set_option maxHeartbeats 8000000 in
private theorem part8 : ClosedState 93 238 (0x800000200000000000000000000000, 0x1000010000000000000000000000000000000) :=
  br 104 (k 6 15 0x4b51124a414565193dc2acd911d25646480a1e20626a4ac49a0a4447d87091924a414ab1491b222c9593319a3ec4d911475150ab1252624f52d1254cc6c9111464bc748f72022024e474a1e608ff) part7

set_option maxHeartbeats 8000000 in
private theorem part9 : ClosedState 93 238 (0x800000200000000000000000000000, 0x1000000000000000000000000000000000000) :=
  br 124 (k 6 18 0x2562564ec4aa224b49e8fd0fd4945591d0bf4bc3f4b512536c2fc7a98e28225447951095266244aca5624e9892d27e4f4538db1ce4948a9863fc4244d492a3689917) part8

set_option maxHeartbeats 8000000 in
private theorem part10 : ClosedState 93 238 (0x80000200000000000000000000000, 0x1001010842008000000000000000000000000) :=
  br 102 (k 7 16 0x13926a35441d2b09920a9293124e4b44d44f853a628d89c8c120e236354a72e427a514bd27227e254ae8a092e52448a4a49c9891b25a25a48d073a44e4968a724a1452724c51f46c588ff1e28c8748ff26a26a8d92324e1fe95a2228224e48d111e246517) (k 8 29 0x1331334f48384e95520e4cd2328a4dc53878a8211a16283829d072a491a5259c27a4cc91929444fd0a916641d3909a9e23f5250fd22c5589a878a4a9687e888a0e2cc78a3a28413a1d69591d26e4a51127241c27a919292227ea1a10d2727e8eb1232a4539861233f44d441d293c4989190919333f51131412b18a50453a524c44d4949fa22e4c4a93549289c89fa824a4838fd33c19e7ea325e8788b323a20e868a71164644648898a2f505052529444558888b348c9b92b1232224a45f92b4349f8bd1864148b9c23fc0b33f5111562228b8ff1114345e84fc9b8ff444869621fe45ce120a938e909f17a2a47e8ff12d23225a5c8ff23a7084fc5f8fd27a5484cc7ea7a4dd3509509d4cc9e8fd4ac7fa222562564fc7f93526e5e9ae13220a27a8e9c228a3f49e9352664151145d1b)

set_option maxHeartbeats 8000000 in
private theorem part11 : ClosedState 93 238 (0x80000200000000000000000000000, 0x1001000842008000000000000000000000000) :=
  br 124 (k 5 13 0x26623e3849d13227e9d92326a1c247d252720953cc438919f64952d23a44444517) part10

set_option maxHeartbeats 8000000 in
private theorem part12 : ClosedState 93 238 (0x80000200000000000000000000000, 0x1000000842008000000000000000000000000) :=
  br 132 (k 7 14 0x9291913e2368388d92d22241d0f2462363a48888d9114d425474935236445072a46b8838fd2224f4828b52cc2a69e89e98221e5447ea322764944ca8a16a2a67e93d19a3053115224a4c5051361fa59898a0e5e87e8b924e3348388c92d3a50d0b7222304f9) part11

set_option maxHeartbeats 8000000 in
private theorem part13 : ClosedState 93 238 (0x80000200000000000000000000000, 0x1000000802008000000000000000000000000) :=
  br 114 (k 6 13 0x8d84d4c145c464fd1174ec4b4464fd2e455c3051712322e7e97e4a4758b1051a32474988b124e3f4cf1fe28a26c9b9171e226a4747e91746d11) part12

set_option maxHeartbeats 8000000 in
private theorem part14 : ClosedState 93 238 (0x80000200000000000000000000000, 0x1000000802000000000000000000000000000) :=
  br 99 (k 7 16 0x9392937c5b9621272528b88ba66494588ff125162668e5444708564fd146256668f71fe3ed1909d2924949e8a91663ec4447da3a7987d8bd11f17e939170910e91c293a4a22e889f21be2b29594b2a652447d370df4c437d191361be948bf26611a8892511f29e4c494933314f1) part13

set_option maxHeartbeats 8000000 in
private theorem part15 : ClosedState 93 238 (0x80000200000000000000000000000, 0x1000000800000000000000000000000000000) :=
  br 109 (k 6 20 0x991374e44893113f26a7584ca12276424a28eb4647e8a1a664b447cb109a8d347cb322a4145f8454949fa62845c949fa252849aa1464744a5072e47c8ff) part14

set_option maxHeartbeats 8000000 in
private theorem part16 : ClosedState 93 238 (0x2000000200000000000000000000000, 0x1009000880008800000000000000000000000) :=
  br 108 (k 6 17 0x14a4d45490113d3c44c44d5194943c49b2162849491111f232444598a528a9389e90146c5c8ad13313347c50452852a3293923202838ff) (k 8 32 0x13113515726a969928c872936262b586308f9f25187f1355544993d11912d44d070ab1324f496a7e20e9484a48393f44c8fa6e2323e4ad09a90744c4d4949f21ca20e7ca325a87b94212941c9aa461ca928ff0e512529423ca111328a4944da6a1364fc9294312514325cbd0e512e9a84b925295270fe1ee2944e96624a7c89f15e2e47f9961ca3fc3dc899254dc3dc5295a3548f8c324686827a4fcf74a4a1894a261ee4e4a19134945691f1aa24a4448f88f9253250d0d5464559a22447093307ba3e11f394c908fa322842768c8a94dc505232266784d486a3e2cc55a160973e45994913e48c649373847fa3621a25a8f8ff40414e44cbd13d2664fd1115a3fc8c8a094926a25a9893f26644c2a51941c44c5389f2324a4d109909948c9e8a52721524e44fc9b27a5e82649b4b468919434f1)

set_option maxHeartbeats 8000000 in
private theorem part17 : ClosedState 93 238 (0x2000000200000000000000000000000, 0x1001000880008800000000000000000000000) :=
  br 135 (k 7 14 0x13f29228a294e12623c44fd111111e246c3c4889314fc9f0bd41c8188d92d28a2545a93f14a28a2545aa2641cb312924e444929a23e448c4c84c8974b48d8789450972649e93b2728f8a29392462649691b44c7f897a6e0af126898969452728f8991e223e9b8ff49412a6496641d0d) part16

set_option maxHeartbeats 8000000 in
private theorem part18 : ClosedState 93 238 (0x2000000200000000000000000000000, 0x1000000880008800000000000000000000000) :=
  br 132 (k 6 13 0x2a48c852897a0e939110a11c2444af0a515e928cd0b527c294918529314945689794124e4650740c2b4335111c2688819b63942665448791925e838505074b48091b24a2950d) part17

set_option maxHeartbeats 8000000 in
private theorem part19 : ClosedState 93 238 (0x2000000200000000000000000000000, 0x1000000880000800000000000000000000000) :=
  br 99 (k 7 21 0x8796613a254928a92922925c90309da7e66887a7a88893a6a1422b42852716e7c89499e394808a692f13a24e66901354524508e326a21e4fd2720289853887992988988a91921aa818899ca1ca7c86aa1a8c8918b32261324ccd515a788e1) part18

set_option maxHeartbeats 8000000 in
private theorem part20 : ClosedState 93 238 (0x2000000200000000000000000000000, 0x1000000880000000000000000000000000000) :=
  br 95 (k 7 18 0xf121e46c8484e8f12223fc8d883a128689b923137444295091fe548294a92ba1e2968ff19e1424b49d24641c8d90936c3c47f91b21e5988889792913a838a4911334c71110a741c6390d3942849a8c12223dcf909f1663e4fb0a121e4348894914e41cd1) part19

set_option maxHeartbeats 8000000 in
private theorem part21 : ClosedState 93 238 (0x200000200000000000000000000000, 0x1048042880000000000000000000000000000) :=
  br 103 (k 5 10 0x1f65b9390d91f65f84ad33099274a08b71c28889f8b7414504548db2f44e4d1) (k 8 20 0x1327c8a126a3ec44c40cfb1313e4c5089a064dc24ca58af2267096e2b25048f8f92060d93e47da4a2e4ad092a5e28c5c93f13e14e2dcd91253e5191030b93e495843846a8a44c7092b27e3e45494113d29cbd32c5244fc8192b25a2a51115d2824fc9592d2264cc9f11113e28a2a4648a540d2526230c44496896a322225049e9372324c52529c4bc4bd3f0da53ca287d12f27e8c93312540c4b481a268b88189529e2945893f28227a53896a2650c9984b51345cb341c0934cc8b88c9434b494a0e23223296a5e48c29c52453a5a504948509352644d4a304ca5a9790347c2444c92922e8989f42c7f85193314210347c9195a2dc7fa0226650c3e44095a3645584c8f93249b8528a7404708d11fe5f8519350a6a7e27e4d92f26e29c969394944fc969354c44c4495393e44bc4e93522e4dcb90528992824e5252468191d2222225989692f12f4744b4a29031f29196216645d0713936d05)

set_option maxHeartbeats 8000000 in
private theorem part22 : ClosedState 93 238 (0x200000200000000000000000000000, 0x1048002880000000000000000000000000000) :=
  br 126 (k 7 23 0x4744747da222b24451f21a20a9285252520e47d1722622614a8691726a9185e9c61b645c588e34644348f9072322fc6da621fe3848e91920e414898929132328b90d11d3447c8bd1b6c088f8c517e36c7fa525a4c69932de52c9c85c87da223fc29c8fa164648385290b23e41c8c8b945c21c7f91923e41cb10f91a25f89a8f94142f445d0b44c414b311315a434859b696933) part21

set_option maxHeartbeats 8000000 in
private theorem part23 : ClosedState 93 238 (0x200000200000000000000000000000, 0x1008002880000000000000000000000000000) :=
  br 138 (k 8 26 0x14914e8091d1661fa4bd0509491a41497a2229236c95a1a3e450c2844f9f233c29cdb2f47d8ff12f26e2c4a1a0e2924ac8e929262254838f917a648499132464a48c8ff21a41c978a142c3ec7f9074942e48e891a0a4347191112f21a4447197a25e465071fe38438c8e9311c26487f91921a44c83a1622241c688e14a58d0d11fe3548f88f9c63ec4c46a8e3415171490a7414718bd19242c868fb22e3fc4649e9052268387c8e117a3fc83a221f63fd251292022f44148f98a23e8388b92f42c7f8e11191fe3847c90d2e448d133f58114d10e2865e92f17e0a113e5e9f21f2628918b14142f5010db256678ff11726e4bca1a0e3ec4d48e90d42c898a493d14e2947c8fb1a23fc97a321f644c3ec6497e17a6da621263fc7d907226465250f91f641c6891317e4447fa5217a42c6490121a414628fb1fe25e4f489a0e1f23847f8bd20e8887f8fb4946fb025a427aba244a2933) part22

set_option maxHeartbeats 8000000 in
private theorem part24 : ClosedState 93 238 (0x200000200000000000000000000000, 0x1000002880000000000000000000000000000) :=
  br 135 (k 6 24 0x41d351424c49b92b1723248e8ff10730c709050ff23a414839661c24444c9132f42dc7d9194347c8569b61326896914911e4ec9a8b92624645990b1f63e5172749c945) part23

set_option maxHeartbeats 8000000 in
private theorem part25 : ClosedState 93 238 (0x8000000200000000000000000000000, 0x1000002a92100000000000000000000000000) :=
  br 97 (k 6 15 0x3e496a2e928a311f22e7e87ea6231c28c7c8fd44c9b88f9822265044544f94126428d172623042544f9392627e97213223e8ba5e24e4bc919312822825e8f912f3047ea0a182414cf) (k 8 24 0x3e4579370f948c29c918f94744d9270a71f26084ac53a621422468ea267e86395a24e1829191d0f944c7e98a1fa2268a844cf945cbd1fe23e454578c11623fcb705598229ca183f51d28e6484d8b512d25649cfd2e42e4ad0ab23e46c5a84b8ad2622d4b912344cf93545043e5150fd4742c48f92f14e3f52924e3fc4a47c89496a5c85092923e4747f92f24641c7e9828283fc82a5223a50c5a8fd3244c49c92b2a64bc829828689789a8972364a4518c727e23c7e94f16a8f89b11f1fa4387e91516a26c9315e2fc4b45f9f235446c9491f14d23e29483a4e4b4538fd0fd29e46c7193f285130d525e4142649d92f46c9488296a474898fd43446c6f92713f1f2898af31449c8b94321a21c6a9151431aa578f92dd11)

set_option maxHeartbeats 8000000 in
private theorem part26 : ClosedState 93 238 (0x8000000200000000000000000000000, 0x1000002a92000000000000000000000000000) :=
  br 104 (k 7 14 0x45c46d0d18e4fc4952b1fa11149494888a1a5a8d5097911434af1272222223552d22e4544450d2528989e84f49c92b44c5a9fa5c8958979234549a94110749c8d92912725246c97a1a82897889a46454264a09354145784f8a720a60896a1a8c8ff) part25

set_option maxHeartbeats 8000000 in
private theorem part27 : ClosedState 93 238 (0x8000000200000000000000000000000, 0x1000002a82000000000000000000000000000) :=
  br 112 (k 7 16 0x14142c4fd4511222e515232622bc5e89f9532462f49695a27a48c56a362d450c9892f28a4b44bd0b24e27242c4e49a8994bc93a322725048ca368282151b0a9a369e89e9134e44f4a88a32cc4d8a728a4b427226ca2a3644d23055a369585051b3145aa3a24e25623c3e8a324e9190511d2468984791314d2b24e52325e49d0b3f44ac9e91f1fa2368b8608ad46525) part26

set_option maxHeartbeats 8000000 in
private theorem part28 : ClosedState 93 238 (0x200000000000000000000000, 0x1000a8aaa2050000000000000000000000000) :=
  br 126 (k 8 26 0x6b855905494292494524912ba21d3129a53c49482a4e4d42a6989354b4978a5a864e51f093a0a495151252624bc29254d3125a25e9294d41454c262a9a5ead8991364d44f8a542423c5489b11a1565a92522a424b113926645428ca51a61422d484869a3e4550b0d34f445484a0a65884895a3e2624bc9592742c47c85a227d8554a59155245793511125a25a559152c4455271310d14ac5493524e70854a5e12d4c48a92725e8290914a5f828c698939094151116227a4248f8bf08fa56569f6598888444b542c558a0897a16136544a49334944bd292227084b4a09252b48fa128688e95526a2d44b48e9152c4454849960d125a4e52b26a4dc888b33ec4c42629792926e7084a8b544484a1a5c84c5054641154151f2124a4938bf1a22dc5c88292330cc5) (k 7 15 0x1232664b44bcb110d44451822297a1a8e91912d26e48c8e9191194ad051372224749f0869ae5b8a492f27a4e4a084dc5c95e8284f92d20a8898a25a14925a4bc9e9411468ba3a598979112f446c9691111f2dc5385491b1664acad056a3e8c8948ad2d42b4bf20a2222b4829a20b3a6e969192825149988f16e26e4cc97a362924bcbf43509)

set_option maxHeartbeats 8000000 in
private theorem part29 : ClosedState 93 238 (0x200000000000000000000000, 0x1000a8aaa2040000000000000000000000000) :=
  br 100 (k 7 18 0x9991f24e42c344bf13324e4e449d2523a4251713d26a4e48491124e08924e8890945cb90bf1112125048ea2e22e5c94a0870a327a8ba468c89594924e1a2918918d14745e91945447c888b92126789a89991b272495112124645f8b90b92624645f9a21fa4250d22e7d88891b2cc424424cf4fc2825348e89f14a8b90b1352e42e4cf09f24623c4dc4794145c9a8529172a46890d444849194b44b895) part28

set_option maxHeartbeats 8000000 in
private theorem part30 : ClosedState 93 238 (0x200000000000000000000000, 0x1000a8aaa2000000000000000000000000000) :=
  br 102 (k 6 13 0x18214a8491112728229c9c88d93f26a49496a224651713122e4248e8cb34428296896a564fc8d8a09321329888d9254244b492a923248c8649092fd0d) part29

set_option maxHeartbeats 8000000 in
private theorem part31 : ClosedState 93 238 (0x200000000000000000000000, 0x1000a8aa82000000000000000000000000000) :=
  br 113 (k 7 23 0x13344c47d2512523e8c92922e02a48fa4a89a2a4a44551714228d2726222a9a89291f156568569722c4284628c92fc2e45f99617a6b8af1c208725444d250a71f6568648e12fc2dc28c9292f3ec3ecbf45cc10cb2364745a8b715e18a829a61314b45a89493525a4c50912d2964744f9331424251111117e8a8988a10a12544c52730c52c978a12524b42844aa322d49288c92724a8a8cb2f4fd) part30

set_option maxHeartbeats 8000000 in
private theorem part32 : ClosedState 93 238 (0x200000000000000000000000, 0x100028aa82000000000000000000000000000) :=
  br 131 (k 7 19 0x4d49284393527e47d1917245c89829e999294b45a8899562265c9174244c48492713323e4c493a3227a4b45a87ca624248c9722465985e92d45c48c4b49b9232128ba267e87e87e92f24e49519172304d713d29625a8491316658891898a5a2465885896a26249d0522e44d0b12d2565a44b46894b26a5752312d4149b92728224ea48c912b12d48d0912d226345171668e82e48ba128884645a89693d4c4b921242ccf10524e14a4a4b119246515) part31

set_option maxHeartbeats 8000000 in
private theorem part33 : ClosedState 93 238 (0x200000000000000000000000, 0x100008aa82000000000000000000000000000) :=
  br 129 (k 7 18 0x4948989c93347c47c84a4e2125585595a284324c71111114d4608b52fc8b88e91522e47c45c5051f2dcd73e49b8b921646446c2724fa2e14e3051908da3e2b50909f1124bc8d9292464d489a2243c2724d493a2e1828c8888b123691a0a7088488da464649491119a4150d) part32

set_option maxHeartbeats 8000000 in
private theorem part34 : ClosedState 93 238 (0x200000000000000000000000, 0x100000aa82000000000000000000000000000) :=
  br 127 (k 0 0 0x0) part33

set_option maxHeartbeats 8000000 in
private theorem part35 : ClosedState 93 238 (0x200000000000000000000000, 0x1000002a82000000000000000000000000000) :=
  br 123 part27 part34

set_option maxHeartbeats 8000000 in
private theorem part36 : ClosedState 93 238 (0x200000000000000000000000, 0x1000002a80000000000000000000000000000) :=
  br 109 (k 7 19 0x12d47c25e9692511e21d0d22a1328d8b311520e46c86a0a25a28c638a723e5148d88d939414c312b20e464b90b945c7f9ee43c6c8728c712f18e8e91920a24a4a48d9193543046a9923647f9f20a54b48493323214a454a712b2664d452a3a22625625629d134748c8849666a8ad0529423248489b9292264ccbf22a6285590722e464f711323a4948b8ad0c94344ad0742cdf) part35

set_option maxHeartbeats 8000000 in
private theorem part37 : ClosedState 93 238 (0x200000000000000000000000, 0x1000002880000000000000000000000000000) :=
  br 117 part24 part36

set_option maxHeartbeats 8000000 in
private theorem part38 : ClosedState 93 238 (0x200000000000000000000000, 0x1000000880000000000000000000000000000) :=
  br 121 part20 part37

set_option maxHeartbeats 8000000 in
private theorem part39 : ClosedState 93 238 (0x200000000000000000000000, 0x1000000800000000000000000000000000000) :=
  br 115 part15 part38

set_option maxHeartbeats 8000000 in
private theorem part40 : ClosedState 93 238 (0x200000000000000000000000, 0x1000000000000000000000000000000000000) :=
  br 119 part9 part39

private theorem closed_93 : ClosedState 93 238 (0x200000000000000000000000, 0x1000000000000000000000000000000000000) := part40
end Case93
namespace Case94
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject 94 238 g 8 h c s = true := by decide +kernel) : ClosedState 94 238 s :=
  reject_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 94 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 94 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 94 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem part1 : ClosedState 94 238 (0x100000400000000000000000000000, 0x800900245804800000000000000000000000) :=
  br 113 (k 5 13 0x9792104a93b24223d193d49193d2262dc859110a123244ccf) (k 8 22 0xa484ea861e45584ea7627a9b89f9f613624a90a16216a7842d0f49c9784e8fb1ce5484e97228e52451c24d45494988fb147264b78878e149c9b90b1ce8987d94727a13e4bca390f39c8591324e8d83f939226484939251522e47d94e28e4cca193727e42cef0a19da24a49cfb1264f49889294311e2ac7da4227a4bca3843d3d2c220c9c9310fe49cef46c53850c9fa1e21e4c4b79611068d93524e156928aba4289a5a1de588a394525629c508a389da6a89846ca111b21689a4214244c44d212663449294a2e47a8ab9432260f550c514a389944d2109f93d26c89a46286286908594a3a4252451a2648d250972ae4fc9094914744c9ea362869984fd252669ba1e13544c9b9de8685149284693a13a5da1e21e21e9b9311f68591310b24613a4dcbb1f613698a7a2c4538cf1de888a792f14e14e9b84ba5626625d211063d429cd112f14e51c9d8b12167d8cb24e3bcc3)

set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 94 238 (0x100000400000000000000000000000, 0x800100245804800000000000000000000000) :=
  br 131 (k 4 12 0x2745588f4850f1723ec95887a4e38c85919) part1

set_option maxHeartbeats 8000000 in
private theorem part3 : ClosedState 94 238 (0x100000400000000000000000000000, 0x800100245804000000000000000000000000) :=
  br 95 (k 5 10 0x15624a678a093113b33d331c2146444929370a524a27c4da628589895e29c588e3) part2

set_option maxHeartbeats 8000000 in
private theorem part4 : ClosedState 94 238 (0x100000400000000000000000000000, 0x800100241804000000000000000000000000) :=
  br 110 (k 3 4 0x13114712e29cc3) part3

set_option maxHeartbeats 8000000 in
private theorem part5 : ClosedState 94 238 (0x100000400000000000000000000000, 0x800100201804000000000000000000000000) :=
  br 114 (k 7 23 0x2764cca89532c225c13687a8624a9e93909b4d44cc87a6e23a7c8a98e32bc25d2125e24a53ca189f9454dd2704b93f26c8e8e348c958c108f08f1c69088111a4ec56d3527246c878af1728989f92b24643c7c84c897a5a5d9aa24624a9992b23644cdd11111d14a3e5330970af38d272364bcc3) part4

set_option maxHeartbeats 8000000 in
private theorem part6 : ClosedState 94 238 (0x100000400000000000000000000000, 0x800100201800000000000000000000000000) :=
  br 98 (k 5 17 0x9592513a50c54cc312b12b474f90f748c3dcc90f72327f8ef12518648c778dd32c9893720e3447d8f5) part5

set_option maxHeartbeats 8000000 in
private theorem part7 : ClosedState 94 238 (0x100000400000000000000000000000, 0x800000201800000000000000000000000000) :=
  br 128 (k 4 11 0x3bc9987795e15e89a3645c44cff1723ec838bf) part6

set_option maxHeartbeats 8000000 in
private theorem part8 : ClosedState 94 238 (0x100000400000000000000000000000, 0x800000001800000000000000000000000000) :=
  br 117 (k 7 19 0x14e4cc4f53f1432669b8a2a8e1391264d89b94e8d853a5a24651ca29411529589ba4226e4ac4cc9b935404bf0bf4bc938958809331628e9fe28e4cc9a8a38a94ac5f8ff0ff49d1113b28e50c4f52329e4c42751b26e2fc93a1e14e4dc9085049889f4fcbf09893d2fc9ba1e4bc93a1621e42d130990af156595351363fc51ca18ff2629790b09b4fc9e93325643c93a0e0a7a8e56c9789b1fe4d499a0e4dc958ad88326224c9c99242d17) part7

set_option maxHeartbeats 8000000 in
private theorem part9 : ClosedState 94 238 (0x100000400000000000000000000000, 0x800000000800000000000000000000000000) :=
  br 108 (k 7 13 0x13715613e29d2349449d0b23621629c495231e28b826227c9b93926653a2e6189991709f29e46c9b1232dcf70a72622628b9272364ac759fe24e4cc9f9232162ac2ac85a6e3c490a1e13627c9992721e36c51c8b9334650704d93f43cef) part8

set_option maxHeartbeats 8000000 in
private theorem part10 : ClosedState 94 238 (0x100000400000000000000000000000, 0x800000000000000000000000000000000000) :=
  br 107 (k 6 12 0x7a8979352264dccf0a119ea38ff09388d4f49d1271fe464b113b0cf4d44d52f28e26a4bd1912f21a9ba164044d49b92b09e89749c46d372568c85292742c42c9fa4a0ff29e9a8b748cd9) part9

set_option maxHeartbeats 8000000 in
private theorem part11 : ClosedState 94 238 (0x1000000400000000000000000000000, 0x804104104000000000000000000000000000) :=
  br 101 (k 7 19 0x9792b13a2764ac4ea522424aca92121524244bc84a0e638a493f2562a46394e2424cc5390950c2662cd0749c8d8908a709b2364d52b286878488a193a50493893a2a29c9e9332125f89c8a91666f89a93f21237c9091b17e43c979f63bc3bc22c908a12726f93318e7184e8df44c4ac4e4fd1de44c3bcfb0e343cb9) (k 8 18 0xd924e13287a262845c92b1272262bce31de26e364484e3071a262c4bf1de568878af1de44c3bcf93044e4988979371668192b1c63bc40ca73143e49084e50b2fc94898a464dc254599274ac8b8ef12d24628624c9c91724e859331da12d28685976475133f449c5ac9985c9fa899352624ac628ef31c25e51c99a2e11345cd117e3bd091131b22ec7787c9032263bd1710f1de60897931252176899fa7d84d92b2863f42cc9e94e2ac4a44d53d0fd3ec2523ed3d4c51b1522528485d89493d29cad92b1323850f13311b126274b313243c58a4e21e4fc9594313649cd91432663846992b45450c7e90f0b321e9387e96231ca10df13326225a4552b4244843ec6fa56598999b28b8819491564cc40d172122662ac4cd17454ad13125e53c4e91713246c24ca724e2864fd2942cd5)

set_option maxHeartbeats 8000000 in
private theorem part12 : ClosedState 94 238 (0x1000000400000000000000000000000, 0x804104100000000000000000000000000000) :=
  br 110 (k 7 16 0x2669889c94e4a44bcb10a748c47494a122124a48ea1614e3bc7d8968ef1f649d2b12b1da97877a166087791d27a524538fb4544e49794b29e28ea193d17e28e2fc9c94327a5384193d4a48489ca4e2128a88d92f3ed1122e25e50c454a71094cc9584c90946c4cd1724e42d07) part11

set_option maxHeartbeats 8000000 in
private theorem part13 : ClosedState 94 238 (0x1000000400000000000000000000000, 0x804100100000000000000000000000000000) :=
  br 122 (k 7 16 0x4c8a18fd4a44d8a71521be2562566f9668b9272461563f4c123a26e26e51c9927e29e4fc53a5248c9391713930429c94a0e8584e8a725625629d071472862c51b24e14e46d0b3344a49189f24e314c911326e48c8d9a622e1fa9592f266424504ad83592e51c22ca3945424a793344d15) part12

set_option maxHeartbeats 8000000 in
private theorem part14 : ClosedState 94 238 (0x1000000400000000000000000000000, 0x800100100000000000000000000000000000) :=
  br 134 (k 7 20 0x12b04d52721e4dd3947439c8793f1264d89c84ed4349cf913926e1f22fc9ba4e8589b8f94b44ac4fc9b216908ef212454998778e30e34ac4d8a52168b92309928e4d45485889b48c4e48e92b12b28e4749912b4cd271de8884fd2b1331369e92712b24e7c8ef12726a4dd0b3044e4998549f239c4dc538cb48c272939232428584b92315224c6393945cfd) part13

set_option maxHeartbeats 8000000 in
private theorem part15 : ClosedState 94 238 (0x1000000400000000000000000000000, 0x800000100000000000000000000000000000) :=
  br 128 (k 7 22 0x13f26e4cca78a72424a49585089ca1640c42d21246678ef10b3fc8a91310d43c26c50c48c9ba5a1f4a3a2653c988931424e49093313722650d0b2562167f90304687d2868993327248cf51de56899a3a28642c9592f1134dc8788599e3bcc1) part14

set_option maxHeartbeats 8000000 in
private theorem part16 : ClosedState 94 238 (0x40000400000000000000000000000, 0x800101184014000000000000000000000000) :=
  br 101 (k 7 15 0x4548d848905136939291212364546f88aa5e4a4519334dc53c9f87f15a13635d3312f45490a0e1154dc6f933242718cd04892721e83a3a091286939152662cc7187ca3a2864cc8a8b343d250a30914cc53c50c971ae46d271272cc9b89989114646c6b8a51372cd2f14916625c25d372669f86b86ba4e2ccdf1de2664dc8d89b9668789b9c626649c878f9474c3) (k 8 17 0x6096631c5a84a4938a949497826c539332dd0f3ec6f85a8919f681849cb712548c4950f4742045392b14b14e9290f15511e2c44ea4e21e9984d84d90a4cd2325e1f66089389f1723ed0311d2466fa0e13e4dc9292f0ad41cbb0ad1be41c29c8e96626e24283a362e42e5034144ac9f89b20e0a1a6e50a2a29241c6f92146c20e4bc57a0a2cc8a8fd2e44dc26e919fa8e88a89197e928838a124211e4b4998a1a0637c9091d494b538c54c9e8a712f4dc37c9ea4e25e26c938df4842249e92924222a9b92f14e8d827d1b40c35c4d90f3bc3f452cef22a10a4dc9e9152866b97204fa5243d1b12d15329c9091b13e4a4ad17270848cfd474166608af1272422e4fd12327a4dd1d3e4c3)

set_option maxHeartbeats 8000000 in
private theorem part17 : ClosedState 94 238 (0x40000400000000000000000000000, 0x800001184014000000000000000000000000) :=
  br 128 (k 6 15 0x10f25616e8d8ad14e414908879052bc4d48791b2946c828483a1e35d2312f28646c4dcd721e2e51922a12543c29c91a3270929) part16

set_option maxHeartbeats 8000000 in
private theorem part18 : ClosedState 94 238 (0x40000400000000000000000000000, 0x800001184010000000000000000000000000) :=
  br 98 (k 6 13 0x918919b21364e4979211332064845694e48cc3090a3228a5b9f64ac27e2dd230508b11b24fd233ec48cc340450c998978df2724cd1932c3ec659de2222e4618928c3474e3) part17

set_option maxHeartbeats 8000000 in
private theorem part19 : ClosedState 94 238 (0x40000400000000000000000000000, 0x800001104010000000000000000000000000) :=
  br 115 (k 6 11 0xfb12f1be8c84d499a321be9098a25645c8d8fb0fb30d151170fd1f66197e2322327d92b0fd45cb90df25e474b314314e26e4d8b309b13a46491a2e1464ac599174844bc8b92b4550104b89b30d0f) part18

set_option maxHeartbeats 8000000 in
private theorem part20 : ClosedState 94 238 (0x40000400000000000000000000000, 0x800001104000000000000000000000000000) :=
  br 100 (k 7 14 0xfd1421fa5f84b4fd2067688d9273e423c4b93714627423c71a4226a3f51b11b49c3e460a66658af92d29211e4b87da42236878bf14611e889032cc2649f89f21e2fc778fb0bf1f67e8e32e44fc4b9231b21463f4bb1de3ec7189089d1c64cccb45c23c4b93716648c4e49921e31c27ca18fb304e7) part19

set_option maxHeartbeats 8000000 in
private theorem part21 : ClosedState 94 238 (0x400000000000000000000000, 0x41c1010117dc0e000800000000000000000000) :=
  br 85 (k 6 23 0x24e4aa4a26c42d292aa4f4b38859de10b3b4b98939ce59c9b94625228d3b2561464949b88d13e49c4ec85a1213d4249b1621de94a361c42167792923649884a7e214ac92f1722a423651c5092721677a262364950f) (k 8 25 0x28c495292763d41254a50f26e28c4ea26234b089289d12946ca18a324e428948ed092a2628d1b43443c8d84d9472ce5549b88f14244cef42c5049b93b0a14a428c51c9f1424a5270a113b26e8d92943c28a4a4a128e23693a2613b49c878ef1271274f49ca368692513711b24e4f89b92528c8785189f2cc4951342d090a38831591ce8d9da14213728a8493946d0d13b122a1856c9da7223ca291b058509252a296d0e21e4ad88910a51cb295528676a2610d1668d95513611b2aa2124b9da899430d62853d24a1de8595a21614643d090978cd424cf08f21633d291de5c84bc8792728e284ef1292367a96214221a4dc50a1221a9392b08d89f1328488524e8985292743c9289c8508a284691b33d134249295a1de5c84792f13e43c519370a149cf52a414f13e28d2513b24e94a1213e2251315a2a45890f10b21e86889a36458868b512521a49cb311651ca58ad1620a3256146879de8491b0ef34493)

set_option maxHeartbeats 8000000 in
private theorem part22 : ClosedState 94 238 (0x400000000000000000000000, 0x41c1010117dc0c000800000000000000000000) :=
  br 97 (k 5 13 0x33c588508a31224cc4bd2b1091ce4ed0d246778b30a31da33c9499a2525a84accd46c3bd0b) part21

set_option maxHeartbeats 8000000 in
private theorem part23 : ClosedState 94 238 (0x400000000000000000000000, 0x41c1010117dc0c000000000000000000000000) :=
  br 83 (k 7 20 0xa31ce13623628d1327624c4ed2921a878a393f14626c46d0f1264a4898cf42c42c948ef2c442c86885a265149489b50c2368792910b3bcab0e724a4c46797223633c948ef30c42d370ef1ce568498a3252434528ab2322e48510f2462364acc32a43bd27) part22

set_option maxHeartbeats 8000000 in
private theorem part24 : ClosedState 94 238 (0x400000000000000000000000, 0x41c1010117d40c000000000000000000000000) :=
  br 107 (k 6 12 0x12544c49494a162ad0f0ed4245887799e12512942d0914e1a62ad0f19e2c4f51860a2a26122515293bc9188c9ce42cad0d321e09f3d48792f12521e4bcd3232858c925233cc1) part23

set_option maxHeartbeats 8000000 in
private theorem part25 : ClosedState 94 238 (0x400000000000000000000000, 0x41c1010117d404000000000000000000000000) :=
  br 99 (k 7 23 0x2749884592f27e4cc9b84dd194c477a3649c5b825e999de1de8c94626c46c4692711624e46d1911b1de9888da4a4ad0911b1364f88c8b509ba122d51b1ce6785b9260ad4254308da4e4ad3b11929c2dc77a1e1da424b914108b27253ca288f1428484789f28e4bc84a4a08f4251b21e13b26e84a1a21a9389791b21e99a260d33bcd7) part24

set_option maxHeartbeats 8000000 in
private theorem part26 : ClosedState 94 238 (0x400000000000000000000000, 0x41c1010117d400000000000000000000000000) :=
  br 98 (k 6 24 0x5144893d16251c519290509da899230a30ed44ca18b32462c50d2b622c3bcab136554478a71a2274928c312335c638f5) part25

set_option maxHeartbeats 8000000 in
private theorem part27 : ClosedState 94 238 (0x400000000000000000000000, 0x1c1010117d400000000000000000000000000) :=
  br 150 (k 7 23 0x10f0ef424212858858ab43cb1a6e56449484884a164dd130de2265488d252212628a712310942c9b83b50944c2124dc55a16878a718a4a5050e222c1de8485c9250ef42c98a1e1c44688594e216494c526e44ca31091ae3148998e27a28c5989b90f3446b98221e31c9b92728645c8d9864bc9590d) part26

set_option maxHeartbeats 8000000 in
private theorem part28 : ClosedState 94 238 (0x400000000000000000000000, 0x1c10101175400000000000000000000000000) :=
  br 111 (k 8 18 0x26645448c4551943c448ad25a2dc9b85890f2cc2c50912628e4cc9d93925e1224bc9196628a28a2bd4725e4249193325295859a4a25e2464cd2b091a32232959664dc639ea628262a38a14ac4fd2325e1314645ca2a2cc48c464b343c48c508b145c51c579392524bc9590f0a3a564bd19424ef059a1e2627a94e22e4bc8787a88ba324bc8797212343c2cc91a2e8489195286893917055a1e45d0935c49493892a1e4b449496a0a28c5348293b1224dc9289b8ad12f4cca33149184bced24a6989693912d4cc9b90924645ccf13715a434498d7454c9091891a625390f22e25a53c50844a4e43c4b49c9a63152b0a121e45d4304249692f21e98a4a49c8b9ae08922e5793512249c5189693a14e4b44495724a9184bd2325a45cd344c2d445d134350b) part27

set_option maxHeartbeats 8000000 in
private theorem part29 : ClosedState 94 238 (0x400000000000000000000000, 0x1810101175400000000000000000000000000) :=
  br 142 (k 7 23 0x15a494538f544c4a4971132243d5230a38a945cc313f12930c932b626c9e8498a714648c24c5192322e9289f91744c739a21be2a48c96a4ec44c858f535c28c9193712311742d132524652d0988a3a464fc9391742cb11131ea6390d0d722626268a1e1ae43c918b112b42d09) part28

set_option maxHeartbeats 8000000 in
private theorem part30 : ClosedState 94 238 (0x400000000000000000000000, 0x810101175400000000000000000000000000) :=
  br 144 (k 7 15 0x1ae26d09166434519151372864ac928c31371ae69a3637c9782cc37d153d49888c8f535c9288ca126289e94722a2ac958b70ab19e84895a3613d46ca707a99e454d729a4a4cd09325a4bc9392513929ca79431274ac86a1610b45d13) part29

set_option maxHeartbeats 8000000 in
private theorem part31 : ClosedState 94 238 (0x400000000000000000000000, 0x800101175400000000000000000000000000) :=
  br 136 (k 7 24 0x8a82453714628a6b8a08d745428d271154ac45493a628482cc4d8a54bd3d0a32564bc5053d46c928b92321371224a49892b14635cef3145389e93916a6793324212228c4c52311528e4ec4c451a4e4252b12321228c4252b45c244999292724ac48c51c93a564a4ef4644848a91924e424d7123434fd23a13147484898972272868ef42c2ec45c82a6633c85a2622a2764e4699233444cc4792924631d2b0b14650f) part30

set_option maxHeartbeats 8000000 in
private theorem part32 : ClosedState 94 238 (0x400000000000000000000000, 0x800101155400000000000000000000000000) :=
  br 113 (k 8 24 0x52c9293707f29622c9993724a8d92d1371373d4a109b9ce938978ef15e2d422a5a9ea8693d1274ac23c938738a793727e998aa9372669788da4e8a8a389d13f2668a8e711b2d4cf046d2719e4fd1525e9289789fa4a9e8999de89849493a26908478b318e33c1fc9f93b11e554554a9256454909ce27c7798626e33c4dc869de1522dd13186888979392224dc2764cd2f39c9287a91125e495211de2c4898c33144642d50d1292dc77a162ac52c8892d24a4cc3e91711720c509191253247797214b2224b49b89d1ce8a9172265f848c8998e6b85088f15e4c4554549314ac4c45992b08351c9fa4610e51c50d2b25a4645b93126e8e89893911d23228498a464cc52a2208ea862749ba464945d93b16a1de8ca2a4348284952719e444494869312bc4449897225a4c50542cfd) part31

set_option maxHeartbeats 8000000 in
private theorem part33 : ClosedState 94 238 (0x400000000000000000000000, 0x800101155000000000000000000000000000) :=
  br 106 (k 8 24 0x8da862ac568c51362cc26c879312664bc3d44d8bb23643d291623150908da664c4959411665384d44d8d322e7a99e18a2c45493d09b16286894a1e29c5597216226c5986099e9d87a97e1ea43c43c3d51b21a4bc5b976176558c51728292d16a1ea474539050509622d48e8a7898a568792d20a5989192d3142624ad2912b2524b4c534c4245499e25629c938b310945c829766f89592709148c5d8f542c13f475271274b453c829272ec678b32124985d98e21e2762ac4ba0a474849231332124a48e9053142a45c90921e679151052ed1922209526626c5990d10d2842a49f8cf30c49486a4e18690a364145c84cc4a9431421424fd31464435272522322ac599274842bcb93f4e3) part32

set_option maxHeartbeats 8000000 in
private theorem part34 : ClosedState 94 238 (0x400000000000000000000000, 0x800101145000000000000000000000000000) :=
  br 112 (k 8 20 0x5da1249c8d89ba5229c4bc4bc92a422c44cc4c4a7a52485110a724249c2852515a899fa25209726e4cd214bc4bc928a289126e949271628495e12937c4a5132e411b2125d95a29cc312f0bb2522b5192263f4e70908b92b449c4b484a5625649c98a424bc4bc988cb2e448c9092744cfd1ce858a393124e39c25e948b134c8585892712b4a48490b3f507091a8e49c51c4b94e24c2c498a6625649d2914726228e919271ce4a50b13325e42ccb13112629c9489496a838548e72528991927a1621be9486f91142cd32fc3549d91311226244c839334744d8479371aa4cd251824b420e20e9994e8889a93a24a6988884ea0e6186f9622ec32c4c4df42d0f13d09b92e52d2527e4cc5991324e2c45684b8a712644c5044ba6e4cc26692a5a2c4938a114d26e44c99a368785698615a858a2897a7a4c4cb3bc6288c848447a327a8478a925a4a49096e27c6290b20e2fce3) part33

set_option maxHeartbeats 8000000 in
private theorem part35 : ClosedState 94 238 (0x400000000000000000000000, 0x800001145000000000000000000000000000) :=
  br 128 (k 7 27 0x504a393b07793628499a464ac9b8778a92465b9312220b32621669292b43c494878932664e53728e444569821de618778c11664645695e42c4687799e055a5615628c94a3677a120ab0ef43485a12628a70284a1a4a45c86919196779ae3548e91324245428c9294f12942c778a90a31522cc7794f4649b90523a2ec9591522e44c5044793322e97823c9492524284a0e7a825a4ccb712532ccd0b734cfb) part34

set_option maxHeartbeats 8000000 in
private theorem part36 : ClosedState 94 238 (0x400000000000000000000000, 0x800001144000000000000000000000000000) :=
  br 108 (k 8 18 0x25643c4ad1d24a1464bc858bf3142cc87a1a09709726691a3a24633c8796617e8ba3213f22e47485a4a464d70d722a27e28c28d3713f4cd171154bc86a2624647448c879664ad0709aa2e13d4fc8d92724623284a0e20e8782254726e4d4214a99472de4cc9b94f4bc589070b14a4879133f4e108b9c280842c4d93727e9292b085a4a8b91504da4a4ad21097a2a45c494d744c4dc518df2564848993d22e98850c8722625e2ac898a327e4f4b71251626b9150d718e8b97e41c4e4899212163545f96a24e2428b9c27c85584d93746c12b4c49b8b33f46397222a2cd2f11b3ec4a44d93d14629c9992f49426c9993f09526a8a87e92527e598b12463ed0f11b13f29c494878a712e9493328e16646d2f1be898b512923627246c8996a2e4cf09b94328a9789ba364549388d9154ac8988da6223649c8992933d0910f42ced) part35

set_option maxHeartbeats 8000000 in
private theorem part37 : ClosedState 94 238 (0x400000000000000000000000, 0x800001104000000000000000000000000000) :=
  br 114 part20 part36

set_option maxHeartbeats 8000000 in
private theorem part38 : ClosedState 94 238 (0x400000000000000000000000, 0x800001100000000000000000000000000000) :=
  br 110 (k 8 31 0x22a1de50877a4a56c458778e2246558950ef5544948f1234dc4951723a22a4b48b91d246678768979232649d93724a33cd714e146454869251565a9070978a32622e4ed1091724546b99e29c62a3214228c48ccf18a212578b5232598424518b325e769821de5884c4979da648779a232c80885929097a163145399612e4c4959da21245c65a027d849c92a7222497844a2a4cca19471ae266589070971ae50c514a72624bc519154644bcc9172156688fb166226809ea38c2627688a899a2649c959232166784bd1523a45c9190d4243b4a18ab14e22a849824646b82ad2f2724ac5a89793344c8b85aa16719b212526e5f92b11d2cc53ca192b09728624c539662866b98225a4cc8d8bf11d23659a2616e23a899f211d44c9392f2463046ba0645c4cca18b31ae1ae8a91736cf7) part37

set_option maxHeartbeats 8000000 in
private theorem part39 : ClosedState 94 238 (0x400000000000000000000000, 0x800000100000000000000000000000000000) :=
  br 120 part15 part38

set_option maxHeartbeats 8000000 in
private theorem part40 : ClosedState 94 238 (0x400000000000000000000000, 0x800000000000000000000000000000000000) :=
  br 116 part10 part39

private theorem closed_94 : ClosedState 94 238 (0x400000000000000000000000, 0x800000000000000000000000000000000000) := part40
end Case94
namespace Case95
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject 95 238 g 8 h c s = true := by decide +kernel) : ClosedState 95 238 s :=
  reject_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 95 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 95 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 95 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem part1 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x6024902c0082400000000000000000000000) :=
  br 98 (k 6 15 0x2244893d27e4e411a27d49272252989414945492d12d252768988994544ac9e8a90969624d51534c424d50d310945452a0224a27c9a90125241ce1) (k 8 26 0xa995928a5243b5154b413a7788a9aa90876ad622a3b5310ed27c41d39115244af88aa4612f4843b51524629a48ca285252d454d542454c4ed152621da425230ed4bd4f13f1da1125144ca5a4c448491a122123b50726c48c3b5211091154849893d13d48c7693b41d3514512d1428a92327222a848ab2424d4a915325e41c28a27d211aa848a913d1da9189e93b4d4a504c93727e768a90a94252506aa12212768a914a26692a562764fc2aa9d92113a7694509d4dc4fd310a125a2744f9452428394309d28a4842bc90a0e8a8b1046a923b4b74a4514ab8992822b64cd3b0a9494979310989454b476a420a93349292b4244a50738412b41d091351aa42470a2a8084c52528a48ca093b15e4244dcbb12309b2ec988e12124f92b26a2624cc5c84cc9693b2644992143c709352128a85ca02137424709233b511)

set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x4024902c0082400000000000000000000000) :=
  br 141 (k 5 10 0x16252c5293515240425e8492926a8a92d097139314e104bcfb48425a4e5174a4cd) part1

set_option maxHeartbeats 8000000 in
private theorem part3 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x4024902c0002400000000000000000000000) :=
  br 103 (k 7 15 0x2464849989d94a3b414a909234241368491a21292849509404404769250ed4ec518a54d44eca29211523341f49ca8228a9aa362424244249b26a4ec779aa12528a4cca08d5424266a294146d2b0d52864947694f16294911) part2

set_option maxHeartbeats 8000000 in
private theorem part4 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x4004902c0002400000000000000000000000) :=
  br 133 (k 5 10 0x13b2222229285292b22e84884a362ec2ac5291b22248535121262444ed0b714a868d5) part3

set_option maxHeartbeats 8000000 in
private theorem part5 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x4004802c0002400000000000000000000000) :=
  br 124 (k 5 15 0x8aa024fca284e90148c9084993b50c9593122233c5b88d9c2294384c5) part4

set_option maxHeartbeats 8000000 in
private theorem part6 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x400480240002400000000000000000000000) :=
  br 115 (k 6 23 0x4891a5248b89f2625349c88da764cc5289926a5042aa524524a69224c5174a49292324225e27c4bd173842ba4844ea2a8890719e27218a4cc9c93d4c50b) part5

set_option maxHeartbeats 8000000 in
private theorem part7 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x400480240000400000000000000000000000) :=
  br 97 (k 5 12 0x528b118a18a7084ec99a6e3eced13b1563b50b09f1da42cd51091aa42ccf22239c948f9) part6

set_option maxHeartbeats 8000000 in
private theorem part8 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x400080240000400000000000000000000000) :=
  br 130 (k 5 12 0x26c9d8af25236c7a897846a5613a9191b262405152864946189791911546c2b52324a8484a4a0a3641d0b) part7

set_option maxHeartbeats 8000000 in
private theorem part9 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x400080240000000000000000000000000000) :=
  br 94 (k 5 15 0x4fc9c9451234c424cfb0a2a824950d15e39c5050b22e29a384928498e121627c4ca8a4dd112324047c905) part8

set_option maxHeartbeats 8000000 in
private theorem part10 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x400000240000000000000000000000000000) :=
  br 127 (k 5 13 0x12e28c96896a2e1522364b4515254a50f129404869072321b6828878cf4445e8ed) part9

set_option maxHeartbeats 8000000 in
private theorem part11 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x400000200000000000000000000000000000) :=
  br 114 (k 7 16 0x13928a46c4fca08a297a13e11a2e2989414952914a879210a50ff4ac2c4548cd494908669254a50d1f20f654c7c935141514908af08d12625a2354b2be3e4a989d26a9890d07d23e4349d93528a484a54444d44850d41c4c49091b2563345ca2a23e26233458a2a3e4c513714547c4448f9f24a44c4a092517a3e4c5111434c3) part10

set_option maxHeartbeats 8000000 in
private theorem part12 : ClosedState 95 238 (0x2000000800000000000000000000000, 0x400000000000000000000000000000000000) :=
  br 117 (k 7 17 0x25a4f49a8a51354844cc4f8b112d1334d5012f4928598b14644d447cff4445049b90104e9015051f27a4e429488a4227a5051b1371829a91911126a92a1a29a4344f91b1214c45b85ba2224a948a0931145444bd43c4ec9293515a8488d9352422624d44c49d2f42f4cd42c4ac8492512b26e4950d4142c4808979312028292922229d15) part11

set_option maxHeartbeats 8000000 in
private theorem part13 : ClosedState 95 238 (0x200000800000000000000000000000, 0x402082082002000000000000000000000000) :=
  br 103 (k 7 16 0x4e49393116248492892a061554fc4fd432664d44d44fa3628c20c958991464d499a4e28e9292112712726a9593913e485034444ec5050f25646c9089991b444e111b1464c4276a388326a938d724a236495113e47685189914527ea09331273e51f) (k 8 21 0x7c8899fa26c9989094d2663f47ca2a4a43e49f1151f246d3b0f94c445498a6a1f24ec8896e16e3e4d311b2124ac898899fa7087e9150f932537056a2a2dc3f4949c226a3f49989996e8896a23629490853a2224e4e4888bb3847c99a3b438c9491b0ad0ad46cb11fa252938948fd1f28a87c92f4242c4968fd22a4a4c909b0f94249f1291f24543e44d92943cab0992123247c96e6b825e878f90ad21e5aa222c43e4669923b41cc9496d2764e44f9411f2282938504949274950f09d44c9092b415030f926626c5a82c4a28912649394113e4cc284a18a524e7c8c9454968889c2095a2a889a61f24447099a1f244c3e5112527e827d114d44c49793540d1f)

set_option maxHeartbeats 8000000 in
private theorem part14 : ClosedState 95 238 (0x200000800000000000000000000000, 0x402082082000000000000000000000000000) :=
  br 97 (k 5 10 0x9a886a4e13e66a22424334869c224e2c52f1da266514769fa16e2523bc939fa444f9) part13

set_option maxHeartbeats 8000000 in
private theorem part15 : ClosedState 95 238 (0x200000800000000000000000000000, 0x402082080000000000000000000000000000) :=
  br 109 (k 5 13 0xfd0949fa90894a4a1fa8c9091132624cd150df2329a8d90b126a40d0d1332f47689692514a44d05) part14

set_option maxHeartbeats 8000000 in
private theorem part16 : ClosedState 95 238 (0x200000800000000000000000000000, 0x402082000000000000000000000000000000) :=
  br 115 (k 6 12 0x1331fa4a5151764d4504a389c8a549c9aa1a2664551110121a8291909993e2b49c89924e37c6b98215a4a4c9) part15

set_option maxHeartbeats 8000000 in
private theorem part17 : ClosedState 95 238 (0x200000800000000000000000000000, 0x400082000000000000000000000000000000) :=
  br 133 (k 7 20 0x2744c49ca6a2725289d93f4a44a49a85092930c6ca1e1b65a89c84fa36236939012428685189514a50428d3513a1ea9489aa4e40c3a8295394342553d2624042549ea125e880933176274c91da4544b48a8969272722449897a242454c9113404fd) part16

set_option maxHeartbeats 8000000 in
private theorem part18 : ClosedState 95 238 (0x200000800000000000000000000000, 0x400002000000000000000000000000000000) :=
  br 127 (k 7 15 0x25a514948979292c47685194e36436494a1e42c42c568ed4244044049496242c28d3547c4e45690112d2c51b0ed13e47c808d126a4a515159132286a38a0a5a40c29d1911925e4f9091352128f84f909455111331663b525) part17

set_option maxHeartbeats 8000000 in
private theorem part19 : ClosedState 95 238 (0x80000800000000000000000000000, 0x400042202400000000000000000000000000) :=
  br 133 (k 6 17 0x4e852a5a4949885293e2844888b92525a27c9914726a549230a529a2849aa721472469a8a93fc5a8999472723fc5aa22236534888ed1412763843ed111da9c898a8e1c24449c8dd1da5492931c648d7) (k 8 25 0xa52a43952110e1353dc908a509d2a493a362ba4e44694715255872a4a0a3a36909321529785392128e9e84cd1b0a949c92a46262264889fe2464bc9a88d9763fcf91da1521ee46c9385a9528889ca822821464cd11484768ac92f13a4dc9d856a4e4e44f8bb22224e769f28a8908dd12d242768568bb1da7c8f72cc394598ab1f214a49d152f429c1f45385388b10e8d93d1ba48d1125e13d46c8894714a48c979262644f5252821ca5984a4f725e264a09252f44a4978a91368a84ed351394944bcc73e476a2624246c29e568a523e2849093d1154a4989f211b4845e9ca1ca3e4c931425a15290a4624a4b4918bb3e449ca3a5e04fa36909352528b85389925e4946091744c24690a227d8728729923e47099e22e1165949c91724e3ed211565246e90d17a4a47ca0a2463143dc45ca51252cca687b9728990d12328e4c4a691125a4bc628b317a33ce11323b49d8d71fe3e4c3)

set_option maxHeartbeats 8000000 in
private theorem part20 : ClosedState 95 238 (0x80000800000000000000000000000, 0x400042200400000000000000000000000000) :=
  br 109 (k 4 7 0xad12f2a42b5131f2484888b7) part19

set_option maxHeartbeats 8000000 in
private theorem part21 : ClosedState 95 238 (0x80000800000000000000000000000, 0x400042200000000000000000000000000000) :=
  br 106 (k 6 20 0x25a4dc4f89926a4c4828ff22e11b13e4d5212e427c92a764345e8ed16625a4d48b90526248d0b22644470901) part20

set_option maxHeartbeats 8000000 in
private theorem part22 : ClosedState 95 238 (0x80000800000000000000000000000, 0x400002200000000000000000000000000000) :=
  br 126 (k 5 10 0x2425c894a2e14a4e44844e9522ac7d84a89d48d1111f1312a4928cb09d1ca444b94648a88a92125241d01) part21

set_option maxHeartbeats 8000000 in
private theorem part23 : ClosedState 95 238 (0x8000000800000000000000000000000, 0x404082280004000000000000000000000000) :=
  br 136 (k 7 19 0x998f90fd26a4e489a622748d9150f94844d89a889a625347e89d22a1fa9089b24c6681424d9474c4454a519a4b427496a264850720609d524908a525a40cb512d24249c819da1aa5148a8a08a949c4d45493913a8989a94a3351f0a4883244558ed29a3344c466952262818f92dc2749889aa6e22c26698a5a3b44c4fd09fa626c845896a62898971351354c49694533444c9a9311fa7c92516a19a49ca28f947cc3) (k 8 24 0xed091a2609ea624dc4e92d44c4d8ed45427aa09354850714126a5a86aa3e20e708a90d51c28788992124614148ce146c1c2919370558b548c385150b54850721e47c4e4838fb1621f691a368288d8a291316a2c4fb0e1454878bd1da18282a5223e25a47d2314d2b2294939354841f691a2624e829fa23e26a8989a9152424a45ca362427e9f211b24e4a49e9313e48388da0a8189c92309128246c5144ed4148c41891a9a14148d511492ba46ca093b1c2989aa2464ec8d96249c4e88d26a292244a09352465e8a913515235491a1e147524589451524c4b30fb20e768fd1452362849594117a3b5031311727c96e2260c93f52323e29e50464a5224692892a1e17a3250326a1473f43f5230fd2cc4f8ab0fd4b42749e92747c9a8a5226494f912326237d05076a4617249d25384c3)

set_option maxHeartbeats 8000000 in
private theorem part24 : ClosedState 95 238 (0x8000000800000000000000000000000, 0x404082280000000000000000000000000000) :=
  br 98 (k 5 12 0x4e4668b117a3b45d85b93909ea428d9f640c7c870a262822f470870a4a3e51905ea322ecfd) part23

set_option maxHeartbeats 8000000 in
private theorem part25 : ClosedState 95 238 (0x8000000800000000000000000000000, 0x400082280000000000000000000000000000) :=
  br 134 (k 6 17 0x4d94d142528d51310a54ed1b1da1da9092716224a49d292062065349c9291da89846cb12668b8899171aa6689489093924e8d88da066b88189390332cc3) part24

set_option maxHeartbeats 8000000 in
private theorem part26 : ClosedState 95 238 (0x8000000800000000000000000000000, 0x400002280000000000000000000000000000) :=
  br 127 (k 6 17 0x12946c4a49c8b911b44c628bd4544a4a0a1a14d4c44b881057d294c4a28815049c9351522d48691717221a45c5c9621665ea4a24a48c8988f8ab45cf9) part25

set_option maxHeartbeats 8000000 in
private theorem part27 : ClosedState 95 238 (0x8000800000000000000000000000, 0x40200a2b2000000000000000000000000000) :=
  br 101 (k 6 14 0xa496a4e4468989622a451c4893314a4e4589312e44c44b84ba464ac9992730c2c5090a91a648c2a51933449c9c8a093124e958bb21277848d310b94ac668919332564c487a328185e85151f48c2749193346513) (k 8 23 0x1252522945793124e2065884992d15621e94a322724bc9389f94d28a49c4d8a921e9492d1332528f8a524a12930c939624547685e89299a6ca2e23e4a48b92720622e21e819866a86a88f94a4b4294b121e232978959074a49a89492d21e2c48c9da4950909512e2622f50324e1624c440d152327790f12b16129a9691f21e464819aa0954ac56895a0e3349a9a65c89489893529a4ac528a39094b49397225a6284a495a122ac49d173b4bb12525a4cc958aa92b2664d9190c33544b49792514a24a4bc968a547c4e48ca663b44ccb10d93551716511e2445290f24a514979151aa30d2305792b132455230a51aa8b8ed2ecc912922e41c4a49b26222e2ec94a1213a29a8b915324314899291192528f92540d05)

set_option maxHeartbeats 8000000 in
private theorem part28 : ClosedState 95 238 (0x8000800000000000000000000000, 0x40200a2b0000000000000000000000000000) :=
  br 109 (k 6 11 0x131232444848548588a930c4a5093142529091512945c61a0e135444494839866c8bb8d92664fcaa90722a13a464959334444dc6a91925614a90a2e4bd13) part27

set_option maxHeartbeats 8000000 in
private theorem part29 : ClosedState 95 238 (0x8000800000000000000000000000, 0x40000a2b0000000000000000000000000000) :=
  br 133 (k 8 21 0x1aa4d44d414e969aa918770ea40c5245793920648c9a97a45c484969231392f5270871aa48c9a9272065885c9350b926a588b51261728fa221728a89693520627e4b49aa222d48b89a9031328a93617a2e45896e17226a49cb11364954f2022224848085789d4d448c958a1a5a8386aa2e49448d1544c5249689694341ca09170a4a628f94f2062dc8991511520e5a9ae23e4142f44ca4628e4d49c92312347d1122e2866399a2464b4889051352dc8b8db1352c509) part28

set_option maxHeartbeats 8000000 in
private theorem part30 : ClosedState 95 238 (0x8000800000000000000000000000, 0x40000a2a0000000000000000000000000000) :=
  br 112 (k 7 13 0x47c5492f11f24e8384d51f48c4ac9691f25e84843c9ca622a4969234444bc54a264144ac43d1f1274b44e4838b548c2a49c92325a8891312d4250b13124615a8291110b0a348c9aa262d4849762164444cc9aa2680849480a1241cb3) part29

set_option maxHeartbeats 8000000 in
private theorem part31 : ClosedState 95 238 (0x8000800000000000000000000000, 0x40000a280000000000000000000000000000) :=
  br 113 (k 6 17 0x16a4a42744ad2d1324a44ad272628f88f92748c4e4568bb45425a485231225148a8a51464d448d31292246618528919374c44c4c347d110af22229476a1225a4548c92513f25a98a0a12f2529291112535d03) part30

set_option maxHeartbeats 8000000 in
private theorem part32 : ClosedState 95 238 (0x800000000000000000000000, 0xe000aa2a8840000001800000000000000000) :=
  br 100 (k 6 14 0xad2564ec4c93513b26a9f93313f35424aa0892897126264aa95a3552912526a554a08b14c42a4539451568692140ced) (k 8 20 0x93919252434ed42455844490895a8a1329489491924e868d5424558af2b4276868b124a2e43b50b15e12128e21a8c9274245c95a4d4559112a43b43b4b909f25628a4cc95a1a49448c5d85c8bb266868b124a9393544425e9489092926a2c50d246246889254243b50b0889da5588593124e48c4c45aa2227444491a124d8938b912b09b1724ad2744414249c928ad2e48892b4349090935461a0616225a948d11022743b4d51562dc2846a99e26c619033142128584b5110ce222518bb1524a4ab0cb2b42b45d909354424568d540c4f83b5032125c93b18a63824e464869da84841ced10942c424cb2a658c3a92b2bc424858af222548ab1472564446a8af2b425650c5492925a2ac5b8d51a27698a10942c222769562b41964b4ad2126a93b13e314c71472525144452b13e2a493884a1a2ac638a19452524b44f9333146a9764d49c94a0ed4245791118e36501)

set_option maxHeartbeats 8000000 in
private theorem part33 : ClosedState 95 238 (0x800000000000000000000000, 0xe000aa2a8840000001000000000000000000) :=
  br 71 (k 0 0 0x0) part32

set_option maxHeartbeats 8000000 in
private theorem part34 : ClosedState 95 238 (0x800000000000000000000000, 0xe0002a2a8840000001000000000000000000) :=
  br 127 (k 7 20 0x48c5044f84c95a49c6aa2a22aa9848c9689b13e8a9522466786a98a22a9a89c8ad12545c93896a2a4344949f12659891884a1a2bc6292926a618ab0838a93b50b1922c444c918b1098a722729a8ad2463451522e24e3448b92321a8491940c88901) part33

set_option maxHeartbeats 8000000 in
private theorem part35 : ClosedState 95 238 (0x800000000000000000000000, 0xe0002a2a8800000001000000000000000000) :=
  br 102 (k 7 24 0x12728227c5992128c8185788aa062e4909aa20615240d292dc13a54d0725a25a4a8aa96649c9b9490a71262749ea2650454854a4a28c8198612916e77a2e4bc4544552126e4ec8c8b70b72326c92942c117232519de35509156444868ff) part34

set_option maxHeartbeats 8000000 in
private theorem part36 : ClosedState 95 238 (0x800000000000000000000000, 0xe0002a2a8800000000000000000000000000) :=
  br 72 (k 0 0 0x0) part35

set_option maxHeartbeats 8000000 in
private theorem part37 : ClosedState 95 238 (0x800000000000000000000000, 0x60002a2a8800000000000000000000000000) :=
  br 143 (k 0 0 0x0) part36

set_option maxHeartbeats 8000000 in
private theorem part38 : ClosedState 95 238 (0x800000000000000000000000, 0x40002a2a8800000000000000000000000000) :=
  br 141 (k 0 0 0x0) part37

set_option maxHeartbeats 8000000 in
private theorem part39 : ClosedState 95 238 (0x800000000000000000000000, 0x40002a288800000000000000000000000000) :=
  br 113 (k 8 23 0x48c5d92d02351b25aaa8969351324ec9395a4249c8bb4549e84dd2725248cb702b51b26a8a8b71234251115624a2ec5151540425684a1a15a4e4578bb12f2722bc90a222dc8090d090a2249c86a127689287693d1424a4588438a128e4a49588d21a8da1227627c418ad45428446d0d252455271766289a92511b0a74bcc71763147699225e57cac93b14a4e46289195e44c31cb52f444c2c64a49f93949428c9fa265e89a8bd4546288da1224a314b5364494938ab15e4ac9192f10913e53c929351624bd111091568b91f20244c2869892f12f1468f91328a2569a90910949c8ba067f8c3) part38

set_option maxHeartbeats 8000000 in
private theorem part40 : ClosedState 95 238 (0x800000000000000000000000, 0x40002a288000000000000000000000000000) :=
  br 107 (k 5 16 0x4bc8f913172115314bb1862dc4a49091f11322e2f52540c2428b85b972699f22d42dcdb1a241c8d8ff) part39

set_option maxHeartbeats 8000000 in
private theorem part41 : ClosedState 95 238 (0x800000000000000000000000, 0x40000a288000000000000000000000000000) :=
  br 125 (k 8 22 0x14724c2f52b14e12f47c588b3464a98ab14342c91847c68a12888c90971521524951f0a723e848979111562228fa322224645aa16668888cd30446c84898909222668d127a25e2e48596a5d84892d1722b429a2452525a2ed092322f4f908496e444569b612d2b45249789b13e50d1b13d25a12249cad4a44a5390cd25a9a91310f46451c9292b15a2ec9e8bd3e48098a1254244c49d90913513650c988a92129299a2128c89889b126494c91312661526489f25619297a362364bcf924612520269a5242c28224d2322643c9490b15a5d84f92f2428884f8ad1252364bc7199a464859291928ba1a09125e49c8c895a3e25649cb34244a4c109f2122b49da1a4444244d48890947c4ed0d3348b90b3544f49289ea12524838ab15e48c41d0b10912346cbb0af11b484938c319241d170bb25e4ec9191922e71895925246246909491863e489a1a36d050519212322dccd21a444ed) part40

set_option maxHeartbeats 8000000 in
private theorem part42 : ClosedState 95 238 (0x800000000000000000000000, 0x40000a280000000000000000000000000000) :=
  br 111 part31 part41

set_option maxHeartbeats 8000000 in
private theorem part43 : ClosedState 95 238 (0x800000000000000000000000, 0x400002280000000000000000000000000000) :=
  br 123 part26 part42

set_option maxHeartbeats 8000000 in
private theorem part44 : ClosedState 95 238 (0x800000000000000000000000, 0x400002200000000000000000000000000000) :=
  br 115 part22 part43

set_option maxHeartbeats 8000000 in
private theorem part45 : ClosedState 95 238 (0x800000000000000000000000, 0x400002000000000000000000000000000000) :=
  br 117 part18 part44

set_option maxHeartbeats 8000000 in
private theorem part46 : ClosedState 95 238 (0x800000000000000000000000, 0x400000000000000000000000000000000000) :=
  br 121 part12 part45

private theorem closed_95 : ClosedState 95 238 (0x800000000000000000000000, 0x400000000000000000000000000000000000) := part46
end Case95
namespace Case96
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject 96 238 g 8 h c s = true := by decide +kernel) : ClosedState 96 238 s :=
  reject_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 96 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 96 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 96 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem part1 : ClosedState 96 238 (0x400001000000000000000000000000, 0x215154000000000000000000000000000000) :=
  br 99 (k 6 18 0x2627f898a8629ca69291434950326e41c40c8f8a52b493881a562722b42950348c48cf71f615a09d20e40d394c47ba162463ecf3) (k 8 26 0x11e52c9684792d4dca19331467d89684792d25292896a6a28a27c94a3e4cc1948fad650c4e8fb0fb3dd1308326e4cc519134ac28c5794313e4a415e504539434947d9291ee89a422d42864a4bb14526a898f724a508ad12f24a4f4a18a3252146878a12564cc5a85d9ee62853c9993914e9691727650c7b87b9f65c81f4509ee2466295609727a10e9d8a28a110e20c518a28874a52d096a523ed170a148c45d3311310628d1f14a878949372761364ec26d3544d213cc10e4d8a51e64e49585593b2864d48f84593a1354ecaf95711f49421c98a829488d2562b51311313e4c4fb14f2c24945388f12913e7d89b9562523ec55a26908b51311f6919b22824cc9a91713a24a22e5795613126c8f8a32428189b9ee12d4dc4ec7493a878b9344246878f707d1062244393727e2764ac9fa2624a50c9f89f4a49192740c3dd0b41c40cff)

set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 96 238 (0x400001000000000000000000000000, 0x215114000000000000000000000000000000) :=
  br 126 (k 0 0 0x0) part1

set_option maxHeartbeats 8000000 in
private theorem part3 : ClosedState 96 238 (0x400001000000000000000000000000, 0x215110000000000000000000000000000000) :=
  br 122 (k 5 11 0x4e47fa624dc99a1622e9384e93323e878968879352665350b1fe41d2312b1fe5d913) part2

set_option maxHeartbeats 8000000 in
private theorem part4 : ClosedState 96 238 (0x400001000000000000000000000000, 0x215100000000000000000000000000000000) :=
  br 124 (k 4 10 0x24a898a584594b23e4dcad0ad49c4b5232168a8fd) part3

set_option maxHeartbeats 8000000 in
private theorem part5 : ClosedState 96 238 (0x400001000000000000000000000000, 0x205100000000000000000000000000000000) :=
  br 136 (k 7 15 0x1452724b445d211be13e4544fc91a624bc48c958ad49c5da062962629390322a4e49492123e50c5649091520649d2f08f1568b9ee12325e819152423dd0b0819394c491881a5e47c40c4fa4225227c9c94345ce10529272621124c52b2168a871917484f5) part4

set_option maxHeartbeats 8000000 in
private theorem part6 : ClosedState 96 238 (0x400001000000000000000000000000, 0x204100000000000000000000000000000000) :=
  br 132 (k 8 17 0x958a354c7c89b9e626a38ca121e26e2629590f266908958428a12ac4ac5192738c27c55a6e27643c719332ed171432622621568b9374ac4c4a112b40c52c5091749c1c68ba42888658ab17622e4ed0f1312424f5034a423c25d291454849a8819352764ac90a6249c4fa2609b4f44accd0fa21e50a3e27226649ce923e8a89e9031452069092713b45c8888198e20622e7994a09b14a455032964cc5143288f2662cd3b47c3cc8b91f18e9584f89ea8a3f48192b26a49d134bc4e49e89da3e26e4d4889274bc4cc4f92f26a49d1311f43c909ea0ab2729393313947c4c51713b4a44ec8191f4bcff) part5

set_option maxHeartbeats 8000000 in
private theorem part7 : ClosedState 96 238 (0x400001000000000000000000000000, 0x200100000000000000000000000000000000) :=
  br 134 (k 7 18 0x9f1364cc9ca3e45c38d2726e1364dc8b9271c69d89393b4c47b89891723e2722b5271c6658a1933262424bb09ea1228c4b884a8247c8a9e61964ec45427d1f276848bb2628189d8a726225e27d1f0b08735045ba66262819271ee2065da260cb262819151d25c84bc92a662648984b92f32c4849f890a5e44c91a0645cfb) part6

set_option maxHeartbeats 8000000 in
private theorem part8 : ClosedState 96 238 (0x400001000000000000000000000000, 0x200000000000000000000000000000000000) :=
  br 128 (k 7 14 0x1311e62cc514a887b1453cc86a5e0b74eca19331432ad172163f44ac858a31c61c642d212661c642d2d0af4a44b49992928428c9992945c2765992b2664e49690b47d0f02352d27645c83a1e9189d9430ab4849488ba6627645c90a1e13b2cc998a31568f843cc54acd3) part7

set_option maxHeartbeats 8000000 in
private theorem part9 : ClosedState 96 238 (0x4000001000000000000000000000000, 0x221000620500000000000000000000000000) :=
  br 130 (k 4 9 0x2751926a4ac928ff1f62864451705da2e47d0f) (k 8 29 0x1332421430ab4ccf70a1933445211fa1453dc7ea568b87b8998fd4ac15623c499432568894b45cb08ab8df13e32c99a6a1334ac9a93a254a98a192b2ed0f0959ee22e22e88a1e1ee43d331fa978a28a594550c9b86f9374ac37d1727a5a87e89d21e9d87e89aa1e26645c2748b92143c6f8b54452309a92b15687a5a1565b87e89a89a88f32c55888a564850f1450ab43c7e9233dcc313725e48c9389f92d24a30c5d865a6a879463a44dc939231fa3cc3dc79a2e8e85490f13530c3f48793932cff0a49451fe4bc8e88f14a4c44aa4e3dc39497a2e4cc12745d1125e37c5b8f74ac5649789791627e24c57a6625a22c99a2e2925a8a592f27e27c51851a664ed1d3cc1f4b295b2a64b499945116116978f71fe6198e25612b4d4ab1432ec928fd0458a114a4fc7ba324e44e495a664945a98e1867f8f32f41394bc3951f2562469092d46450c474f745c2749b86f92148c8e93125e4648ba223fcfb)

set_option maxHeartbeats 8000000 in
private theorem part10 : ClosedState 96 238 (0x4000001000000000000000000000000, 0x221000620100000000000000000000000000) :=
  br 106 (k 5 12 0x4946f93311f4d443cab1352568b91d12535c7f93b13d21e3f44f49b94345c9a8ff48c3f4fb) part9

set_option maxHeartbeats 8000000 in
private theorem part11 : ClosedState 96 238 (0x4000001000000000000000000000000, 0x201000620100000000000000000000000000) :=
  br 137 (k 7 18 0x12f25a4e44d49e9452724ed331334646a8ff12f23295a1e0a3494968ff15a08f26e51d2f25a24c7fa322764bc7fa66474c71391494748a89993727231cc32567b84cd151151327ba3e22a2b49c91f1ee9389784bd1526e4e52726a3348f9e623a1ee4753325e26e5152725627c7f9960a326630cf724e3fcfb) part10

set_option maxHeartbeats 8000000 in
private theorem part12 : ClosedState 96 238 (0x4000001000000000000000000000000, 0x201000420100000000000000000000000000) :=
  br 117 (k 7 16 0x4d44d4ab13526e4ec5592d4948e8aa87d11e0fa27ca6a663f43f5352862b2568a68fd1329187e94d28693996106196479332464e49aa3226a2aca69231964bc4c9192562722651f43c25427ca925a2dc8e8bd44c49c8789390f4ad0512d0a526a829271562e47e89a92343cc5) part11

set_option maxHeartbeats 8000000 in
private theorem part13 : ClosedState 96 238 (0x4000001000000000000000000000000, 0x201000420000000000000000000000000000) :=
  br 104 (k 7 16 0x4e491865a4e45cf712d26a4dc9f93314713f4cc9f1374e44dca1a46262939173c44944c5351391334c49a8ff32c74a1e27a3dc9c8939310a14e44e4a947427a998a51fe14a559271ca4e5114543c4d509c9072867890f2f443d05) part12

set_option maxHeartbeats 8000000 in
private theorem part14 : ClosedState 96 238 (0x4000001000000000000000000000000, 0x200000420000000000000000000000000000) :=
  br 132 (k 8 18 0x13e43c4dca58ab27227a6b855a1e92887887a6a26e32c87a16918758a120a978998fd0ab43c82a3214a35c4fa4e2664e49292f1964dc4946593e648a99131134ccd51471aa276a28a9a3249c998a993324e9e90f08f4e44f4879562322acad13d21e4649792535c2b29789f262758a38ab1e24f48789e9ae11e9ca1644d1f04ec8c94a27ca289da962ac99a3e23e50c99a0e32c82899a4643d2109288f4ec4f8ab27225e4e51926649c4bc479472668989ca163cc4c49392f44515) part13

set_option maxHeartbeats 8000000 in
private theorem part15 : ClosedState 96 238 (0x4000001000000000000000000000000, 0x200000400000000000000000000000000000) :=
  br 113 (k 7 17 0x5784e95d26621ca1a3e1392a44ed3708722c8c92513313b464f345429a8e93b17a4bc5b8f349c2748f9f626e26e9d8fb097a2a55c4793b13225c74a4e25e4dd332464ac50c8e93f2ed1711722a8889793323223e5b8bf097a2a93a2622a26a45451a4a29256c9b9152264e49da4e12e51c499352662d49b92548d09) part14

set_option maxHeartbeats 8000000 in
private theorem part16 : ClosedState 96 238 (0x100001000000000000000000000000, 0x200424404010400000000000000000000000) :=
  br 102 (k 7 21 0x24c9193639448c9e94b272275312d6254978a593915648c72a2e1f44b89795512e54c25e498951468ba5a2b65544b52925e4f44a4969363dca989492f52c4e9394749985087889b22e428951ca8584991d0ab42d2110b2422e4559a62121568b89da163944eceb242528e30aba5a28c908d31e225a4b896a663dc4f52314a25e4dc5189b24614a99a3a38ccf) (k 8 24 0x13313e28e4bca70f74344348b1762cc3dc9b16221a29c3e5332564848ea5a25629d3107b8a743459820cf73e49598612b3dc9087b9210bb4753313b30c538ab93329671a6e2824ac9691912329c2949594127227c9aa3a758949231294b44a4a388aa764ac4d9374647ba4e23a28c93829c4f9332568e895a962e4939ee3ad170a993125e4acf126e25c4bc9191d434474528cf4842bc7c8b90af47515095a3a2e51740413e25d0d12b28a3ad2f2b225e4d875112464294a12ca14a1428e88ea5e998a092f26e1d52326208c91d4352f2665389992f0a54352112b36c4a8af945232434978a70a1475150539372665589b9e22e447453a2a8b88a8b914b29c9ba4e848948a118a2ac7887b87b93611a78a4e2329082ac9f13749c46921424718538f71c6484cf13b14e5243c5092422668b97e8587b89d21627a4bc8592745c4dc538b324e61829d17256849211b625225e27c949622564a51945503)

set_option maxHeartbeats 8000000 in
private theorem part17 : ClosedState 96 238 (0x100001000000000000000000000000, 0x200424400010400000000000000000000000) :=
  br 110 (k 6 14 0x4bc5389590114e998948ad8b34fca593323a4041368e8a73dd170f704d9ee8ea46202939030eb24e4b45390330c45c8e93925a4cd0f) part16

set_option maxHeartbeats 8000000 in
private theorem part18 : ClosedState 96 238 (0x100001000000000000000000000000, 0x200424400000400000000000000000000000) :=
  br 100 (k 6 16 0x24e26a9688c92714e4b52f45425e8a9f236c49c9d1764dc4850d1d61664645d93127645438ca719e7b8a38a9a422ac7894f1f22cc7b99a21e3dcdd) part17

set_option maxHeartbeats 8000000 in
private theorem part19 : ClosedState 96 238 (0x100001000000000000000000000000, 0x200424400000000000000000000000000000) :=
  br 94 (k 7 22 0x538a096328ca98b115a1d64f451a7e27e22ca0a662822b4a392b14e4cd2d13f2724cd3712e27626652a4215e24c868eb44c15e3ac9c91311325c4f84993727299a1a12e44c4994713e90a1e2d44d44d49d93f26e8692121e6884350b46443cf704fa322345a90b13a1367ba0625a29c9592710324e8c9133742267b9c61464cc4bc518952569689d2261fe9090314a1464b48992133cdb) part18

set_option maxHeartbeats 8000000 in
private theorem part20 : ClosedState 96 238 (0x100001000000000000000000000000, 0x200404400000000000000000000000000000) :=
  br 125 (k 5 11 0x5144d92f2121364bc204558932bc7c8978f92665f87189d26e8b8d343c898ff) part19

set_option maxHeartbeats 8000000 in
private theorem part21 : ClosedState 96 238 (0x100001000000000000000000000000, 0x200004400000000000000000000000000000) :=
  br 130 (k 7 14 0x26e4ac9385391927a4ac4f49d12b3fc4653747c4a49389ba3e858538ff48d0309f93921a29d2323a15e899e215e4ec20453a5e11a29d2308d40c9584acaf25e8985392924e44c9592f4648e8db4542724f5150c749c4ac93a3228a4644d8f14bc4bc85a3a48d09) part20

set_option maxHeartbeats 8000000 in
private theorem part22 : ClosedState 96 238 (0x1000001000000000000000000000000, 0x222404500404000000000000000000000000) :=
  br 109 (k 6 13 0x28612b3fd1d23217e4ad2f14a3f4928a192b0831564ad29276294568d32668f89c8bf4342949792b2622cc8f90d16e878578a692d27a26284a1a43d23) (k 8 23 0x4d44f4a08a748c48c53a325641332544649aa4e8684a93e58844453a46578ab0a7a464ac939f61f69b8a088ca222227d99a24e13514349d0d13e8889eab24e45092d0e24dc558a194143c4ac9e90f16a7d97e27e53452851a1e21e9188e8a193743cfb0fb464b71191f62565f8af2b44645a8bf11124a7d96624e44430c4689d8929462c42851d49c7d89a8fb22299a1a718fd13723a0fb23a86a5630c988b310d48c658ad4244fc9493921e5044ac4ac9f29c998b5141266568569333ec968e31fa2228489589993f5044f89f92725a24e5192b266504e3434bd13f1fa2344d92f25a4e45454309527250d272523ec4cc9484a92d1524a52b4749187d92b43c4a5191294241dc949351294acab9431422724a4a18a1444468a192949c4a4539563ec979331432624a5092f4ff)

set_option maxHeartbeats 8000000 in
private theorem part23 : ClosedState 96 238 (0x1000001000000000000000000000000, 0x220404500404000000000000000000000000) :=
  br 133 (k 7 17 0x13909513e2ad2d28613e4c52909538c4b49c94a34c2ccdb0429014643e4a089f1a64c480a3e9784c44e53512a8f8a51f24bc6da4e23e4ec26253a524bc29ca192f2768c8e311f2948099a2324049492712a2528f8a721e7f89a8af1fe49c528579b65f8fd0a723e28c47c47c53a7a939231272fc9b88f91d36d0d) part22

set_option maxHeartbeats 8000000 in
private theorem part24 : ClosedState 96 238 (0x1000001000000000000000000000000, 0x200404500404000000000000000000000000) :=
  br 137 (k 5 10 0x12f22242453c4f8b322257896899a223ecbf09525e2647d89497e668fd11d14f4a45796e11d2dcf9) part23

set_option maxHeartbeats 8000000 in
private theorem part25 : ClosedState 96 238 (0x1000001000000000000000000000000, 0x200404500400000000000000000000000000) :=
  br 98 (k 7 13 0x19a5392d13926e26e48c9aa1e868b309526a2948490f2c414e51853c91a8228c528a743c29d2949428c24e9c9092664ad0d3e448ca48a51024ac4b52513a1374e4ad0a51468789193725a14a58a1a7d84a8948a743c43cfb1627f8fd) part24

set_option maxHeartbeats 8000000 in
private theorem part26 : ClosedState 96 238 (0x1000001000000000000000000000000, 0x200404500000000000000000000000000000) :=
  br 106 (k 7 16 0xa70fa3ec7e93311f4243f4999091094d4a192d2ac27c7d92b49c4a44d8af49449ca187ea661294cc848af4d51913f2664b47e92724a5084c9271a64948c9fe24a26c999351372668492915615e3ed2b31445c8c9272528589990924a4b4c90a724a2ac8994312946429cad89947c9588c9423ed0f) part25

set_option maxHeartbeats 8000000 in
private theorem part27 : ClosedState 96 238 (0x1000001000000000000000000000000, 0x200004500000000000000000000000000000) :=
  br 130 (k 7 15 0x26a29424a93a0e21227a4b493a528989291343c4748892d2724fc4692714a43cb112b212568539721424b453923087a7225a4e45390f48d2512d2c44b495a0e4251709514a4fc9c91d14e23a4f45289594d4452712d24a4d414a96a7249d1712b23a4949a8a343c4949390f15e29c9e8cb48d0d1472864ec254af21a21a9e89693d14a23d390918a349494a1e25a4f49490f44cdb) part26

set_option maxHeartbeats 8000000 in
private theorem part28 : ClosedState 96 238 (0x10001000000000000000000000000, 0x200405524004000000000000000000000000) :=
  br 101 (k 6 9 0x44d0924215613a8c92f242878998b92064646695e3f437c878ab2fc44c4f5372464b44b51925e27a27456a424750d) (k 8 18 0x1293dc9584849c9ee8987ba662944e8574e52265a84a4e5176818a391324a2d451c9b4242068ca5a23e49c4a48ca1223e7ba0e3f42aca291f0ab23e8c8890c34ac5149593a4e49992d12513744c61a42226698fd43c4ac8c8af1272964e49095313e4a48f9ee212464579331ee87890a0621e365131fa568a99252865149492715a2749084989b2323f5072065c892892a562aca19291294247e8848fd0fd3dc25484a529387ea6629255c518ab2663f5131331568785192913e3f44c50f2ec266879274b4252908ab2562d48995a1fa28a49c7e9ee5c97e28644c998898ab2668e91925621e28230c4fa564949b91342443c9593328630c4dc9714325625c49a4a44c4cc87913475211fa2663f421499a422944ac8ea124648995a2824cc4e8a194a4bc8c8fd2e44ac4cd0f0a52325685ba46578899210ad1564652340ccf)

set_option maxHeartbeats 8000000 in
private theorem part29 : ClosedState 96 238 (0x10001000000000000000000000000, 0x200005524004000000000000000000000000) :=
  br 130 (k 6 12 0x4352b2268c88ca4e48d0308c92b40d091fa28a4dc29497911434818528a315a4348e90327e91881a3226e434699192dd2111d12725e8c88ca4223a30c9790348cf7) part28

set_option maxHeartbeats 8000000 in
private theorem part30 : ClosedState 96 238 (0x10001000000000000000000000000, 0x200005504004000000000000000000000000) :=
  br 113 (k 5 11 0x1431464ac9b8b31762564a51d4242964cc93929425070959a686903) part29

set_option maxHeartbeats 8000000 in
private theorem part31 : ClosedState 96 238 (0x10001000000000000000000000000, 0x200005504000000000000000000000000000) :=
  br 98 (k 7 17 0x519231364dc28c4d93752c9f89ba5e44448c4092f2221269b95e222222a1888a729e8a193f38c1dcaf93d1c65b86592d172275051432a64144bd291c68e89b92f13649424d2d12525e8e8a093a2824dc24d2d2564bd0d1c62864e4a392f25a65a1e1112b29e94924e20a5d8b925e176948d51c681828c4d91d27a9092517240cf7) part30

set_option maxHeartbeats 8000000 in
private theorem part32 : ClosedState 96 238 (0x1000000000000000000000000, 0x140200545514272400000000000000000000000) :=
  br 79 (k 5 11 0x7b9231271234348b91541c4348b9032ec48c4d89391522e8388d26e2ecb71664ac49c949231274350b) (k 8 27 0x47493a2a24e455250f714e49c4dc7ba3a9187b91527622a49d1d24624681831d0352c538454e323a9ba2e1ee28c9d871a4626c4993526e14f22e9d86b136534ac93513b1ee29c91a3a49c3dc93a4a8a94b28e3f849d171174748192522c2468a91d2a42761c6919ee26e2349389da3a106475234554510326e29c9185192524e8a91d12718e2e4f742c44849d251371372768ea2e48c8588e846a4624e48d0b4549d0a322a4dc9992707b90b474a38a722a8192312723a71a1a026d254ec26d274743dc91a1a45c8a89191542c14911a919334941ca92a4e42c8191721a71a0e2462468591720624649429ca1a0e40c40d1d3e4bb103117103434434548a342cc71161dc38cf70e348c3dc7196a22eac885a8a1c62469ba3a568454a392340c2468b91d206939590819f28388391d2ec9f8ad10323a42cf72cc43440cbb0f72b45991709d24e14e569210f724e8b90d38cb1)

set_option maxHeartbeats 8000000 in
private theorem part33 : ClosedState 96 238 (0x1000000000000000000000000, 0x140200545514272000000000000000000000000) :=
  br 94 (k 5 10 0x3dc5d8a48b531c538ad0f940c24e8a88a96e5294514924e40ccf086a064850b) part32

set_option maxHeartbeats 8000000 in
private theorem part34 : ClosedState 96 238 (0x1000000000000000000000000, 0x140200545514270000000000000000000000000) :=
  br 97 (k 7 25 0x15b2d6ab94b14324a4d52307f13648ca2a6648426e4d52328e4ccc711222c22a7c95b2cc31cbd0c714b4dc948e323e85885a9a1662f49f1412864dc8d12123e4e871a1a216435390ad94324a728a5a3e1ee6791527293850d151769d92b10b21a2cc8fa5e23e83842c679ca41d03) part33

set_option maxHeartbeats 8000000 in
private theorem part35 : ClosedState 96 238 (0x1000000000000000000000000, 0x140200545514260000000000000000000000000) :=
  br 100 (k 7 18 0x24227e48499a4a20648492a3a14e4746c92528e41cc711209b92531cf930c27e52c468a3494839191254552711d2324949088aa4ea2846492a2a09b45451a4ea689c9272421768385398e0b122a40ca71528e8c339431c28c908a914b4fc2445498e9297a0a94745d8b51864f84cc5d92b39423e4e49293f14e49d153e50d0bf0a723a8a85394524e4544f98623e4545fa064ec929072cc29c455270a717a49c8a90d364a289f16630cad) part34

set_option maxHeartbeats 8000000 in
private theorem part36 : ClosedState 96 238 (0x1000000000000000000000000, 0x140200545514240000000000000000000000000) :=
  br 101 (k 8 22 0x12f0ad4dd190569334dc8c89b93323271a3e1c64cc4d91925e8988c9131c6868898899c62764bc89a1a9088992f2665f8899162661228f88f91944c5f91228e5149091f27229c99852d1f4644cd2f2cc4dc43459a323e4d113a4ac26e25c9aa3e22c3dcad11251c4e929266272858b14542268e90b12b24247485a1a19e61a0615a4cc9090d10d3948198a16609723c8f93744c2524dd1f30c568c52161924650d0e513543462867986818b118e9382b4858bb22e4cc619c65c89f) part35

set_option maxHeartbeats 8000000 in
private theorem part37 : ClosedState 96 238 (0x1000000000000000000000000, 0x140200445514240000000000000000000000000) :=
  br 128 (k 7 17 0x1431334644644ec909c69184cd192cc24a91827d2348494891a328388393a2324844944e88d48c71a062664a4cb1230b3464ad09e94d0b723271a4640c83a2a08f394c509922e48c818e34343dc528b722a434bd1031aa2f46290d42c4545b87192f2464346387196e8190722e42cbf0e31b212f2327191d31c2427191535440c90a1a2f4c9) part36

set_option maxHeartbeats 8000000 in
private theorem part38 : ClosedState 96 238 (0x1000000000000000000000000, 0x40200445514240000000000000000000000000) :=
  br 152 (k 7 18 0x12b24621a818b317622e4ac599232a44588b92310d40c9b96e256444598888888b122a8ea6a19e27cb507b99e454d91162dc9799250c4843dcb71034343dd1713221a45ccb16222e5988b9114548e9134044e88990d13325e43489a2213d19e48ce5364a198647c474868bb052a2a48493a264cc26c4f84d91d49490972125242454f736c628b31866a90b) part37

set_option maxHeartbeats 8000000 in
private theorem part39 : ClosedState 96 238 (0x1000000000000000000000000, 0x40200445514200000000000000000000000000) :=
  br 102 (k 7 26 0x7b8a5933465291291564cd1f0a29ee8988c9621eeb58a513a1ca8388108f9ca929430f726644cad09d94f12541d012e44cc4c91f1863545c99e1aa53828486925286728a7166628678c35044dc5989497228480a16131266898b322e5f84993328612930d1f18a42c45c3dd33133276948949334bc4a44798625230d1f13a27c85a022e45899628c5d8f9) part38

set_option maxHeartbeats 8000000 in
private theorem part40 : ClosedState 96 238 (0x1000000000000000000000000, 0x200445514200000000000000000000000000) :=
  br 150 (k 6 13 0x16e15a4348ca3e16e434618db4cc28c5b85b99e4650b45429a4cd1f484f922614e4944cc9a91f46429d233546c917) part39

set_option maxHeartbeats 8000000 in
private theorem part41 : ClosedState 96 238 (0x1000000000000000000000000, 0x200445514000000000000000000000000000) :=
  br 105 (k 7 25 0x9984b93748c90892a4e4544545da3a20e4544d52523a48d0309ba4a41cb111d11d40c41d272cc26c8aa9a2066788a88ea064cc90840c59a3a9388199e494a11122764cc9192924e2764e45992747447493a5624e47495a1a41c4cc8e9760d547453a068b88a8958d922a9288a92b24a49d0d06ca4a455071666488b88ba06474938c932c26e28c59a4a40c2551522e2ec8ea1643c9889f1862b48f901) part40

set_option maxHeartbeats 8000000 in
private theorem part42 : ClosedState 96 238 (0x1000000000000000000000000, 0x200045514000000000000000000000000000) :=
  br 130 (k 8 27 0x24e4dc2cd232761868389192910749c8e91f42c08f25e5049193b4648ea162cc42d0717a8a88a91d20e30cb10c326a49c8f92333c2848f91d15a48c8689190d4642468691f42ca589187ba16465072ec2849191d27a4346190724e5188f8b316241c678bb1468789a8ad12726e8c90d21e48ccb09e88f2524652321a2328388c9074844ec4ed212ae2545290d47c8e88f9074548790b4044e88b25a25649c8584688f2761ee8587ba4e4ac94a3228e2524dd192168f87b9722fc4444e52b13d2568c91d2164d48f9234344589d22a4850324a45c69913) part41

set_option maxHeartbeats 8000000 in
private theorem part43 : ClosedState 96 238 (0x1000000000000000000000000, 0x200005514000000000000000000000000000) :=
  br 126 (k 0 0 0x0) part42

set_option maxHeartbeats 8000000 in
private theorem part44 : ClosedState 96 238 (0x1000000000000000000000000, 0x200005504000000000000000000000000000) :=
  br 112 part31 part43

set_option maxHeartbeats 8000000 in
private theorem part45 : ClosedState 96 238 (0x1000000000000000000000000, 0x200005500000000000000000000000000000) :=
  br 110 (k 6 16 0x26216695892a4649c26a95a1e23a8b859a2a35c5e89591724e23e48d0540c2ac6c91544c4a49d894a2a1364a48aa464cc8792742c4cca19291292568791713920a8a9b67b8fd0938a915a8f92910922647c62996414e1) part44

set_option maxHeartbeats 8000000 in
private theorem part46 : ClosedState 96 238 (0x1000000000000000000000000, 0x200004500000000000000000000000000000) :=
  br 120 part27 part45

set_option maxHeartbeats 8000000 in
private theorem part47 : ClosedState 96 238 (0x1000000000000000000000000, 0x200004400000000000000000000000000000) :=
  br 116 part21 part46

set_option maxHeartbeats 8000000 in
private theorem part48 : ClosedState 96 238 (0x1000000000000000000000000, 0x200000400000000000000000000000000000) :=
  br 122 part15 part47

set_option maxHeartbeats 8000000 in
private theorem part49 : ClosedState 96 238 (0x1000000000000000000000000, 0x200000000000000000000000000000000000) :=
  br 118 part8 part48

private theorem closed_96 : ClosedState 96 238 (0x1000000000000000000000000, 0x200000000000000000000000000000000000) := part49
end Case96
namespace Case97
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject 97 238 g 8 h c s = true := by decide +kernel) : ClosedState 97 238 s :=
  reject_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 97 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 97 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 97 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem part1 : ClosedState 97 238 (0x800002000000000000000000000000, 0x100800100020000000000000000000000000) :=
  br 126 (k 6 12 0xa59423944852b15a1254a4848939f28e8598f943c425050f94544b4958aa92b424214a4a424f4928ad3241f24a51523a5c89292123a4bc2845f92d2cd01) (k 8 23 0x12511e45425652496a1e4dc7ba422b4494bf0f72d44bc929422924ac8f8859151154ac93937484928929274e4d70929393345051539c4845f8e724e242828f74c441487a5226249453c4892f27a4ac8f93123a8584b4d11492424b52543cfb0929a27f85a8bf1423850d09f9412962bc54921252928928b33ec25a879ea42c6b8ab1ba49c978f732447c468b514924e34505276434949311f644c7a89c8fb2822d49491d26244cf72e44ac8f82a52d1f6284b71ce35c9a8878d71ce19a9ba4224a5991d25e2e50110121a284558c917e374919273e42825247a8a91ca9783fd2f49c15249d2f1ee8684f527414aa82250d20a3744346ea3e9c93511f4c447c7aa5a25e25e549052628a8a49272663748693947437449c6ea1a21a9b8f714e4149693d2623d5210ad22a4dc509552629590f047a5e8988f92b40509)

set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 97 238 (0x800002000000000000000000000000, 0x100800000020000000000000000000000000) :=
  br 116 (k 6 18 0x27a13d4dd2125a0a14dd1d11d4ac8a9310a690924e8a92f14e4c450937252495050950a14dc284bf26a4e49491520a8691f1f63fc8990b) part1

set_option maxHeartbeats 8000000 in
private theorem part3 : ClosedState 97 238 (0x800002000000000000000000000000, 0x100800000000000000000000000000000000) :=
  br 101 (k 6 24 0xa691f24e24e9c88312750448c959274c424e919412724c4bf2922629e9290939fa8287ea022824c45f9c62025793721a494978868a79564b4e50ab1422fc91a163a4738fb) part2

set_option maxHeartbeats 8000000 in
private theorem part4 : ClosedState 97 238 (0x800002000000000000000000000000, 0x100000000000000000000000000000000000) :=
  br 131 (k 6 20 0x4f45388912a3e4949311311f2285270fd47424e989290fd44c3f51d14e5c8ad1ba494868e91a20a93a4988dd1a28a88e92d26a5549e9251f28791105092533501) part3

set_option maxHeartbeats 8000000 in
private theorem part5 : ClosedState 97 238 (0x8000002000000000000000000000000, 0x124000900100000000000000000000000000) :=
  br 125 (k 7 12 0x5693917225a2e5251e21352b4f50894741722b5210932464a49ea4a15a5e8919212722f4569313d4c109915a4d4628f10b74750f20612510348c56a2e2522e49aa3e15a87a0226a4e44c89c94348c81881a4e15a2e51b23a40505) (k 8 19 0xa58ad14b15215296a4a12e46d0113328626a9491f11b16e294468bd0b725a25d1112926d0143c638f115612d24a152558f14444b50122a7c89691f15243c808ab11116a7c8f1314494558c523e4a50313d1e20f1494c520247c405031213f4b91171392dc2e4fd0bd25a23e5c93122e7188f9254447897e18224e56894894a3e5c85ca423e47e8a19270ad136a48fd2068888d82951b22a8f859894a3e8888fa468087c8fd222989ae286246294a8a824d494891a4226a2a45c85ca424c478a2e17245c78a3a24a5449c8b31e214f2024bd2926a999311313f48e89891d4dc4d44d5332628ba2224a5048b89aa664c478a1e1362dc78a2a1e22a49b94313128612e4c49aa22878fd22a21e4551f304f5)

set_option maxHeartbeats 8000000 in
private theorem part6 : ClosedState 97 238 (0x8000002000000000000000000000000, 0x104000900100000000000000000000000000) :=
  br 137 (k 7 16 0x3849488d8e113e4d51527e4842068da624b426646c7d9ea5184c49a9f63d4bf13324e4a49691d0952664753f12d26a2a5314443044d4988a9444f91211f650c7a8e30819451ea539331f24c496a226287c91524e3847a8bf2e448427a909722fca4896933444fd) part5

set_option maxHeartbeats 8000000 in
private theorem part7 : ClosedState 97 238 (0x8000002000000000000000000000000, 0x104000900000000000000000000000000000) :=
  br 104 (k 6 10 0x13248c4a50312315e17297897a0a7d89e8fb25a26e9a88a89ea464d496a422cc4b51144c25e4f49a9414a4628c70851224cc94a464b525) part6

set_option maxHeartbeats 8000000 in
private theorem part8 : ClosedState 97 238 (0x8000002000000000000000000000000, 0x104000800000000000000000000000000000) :=
  br 116 (k 7 16 0x2544687f24a3c42d478a6625a5053126e0974dd1f0999563e45a8f145c8d85491716a4949491f40c8588893726212a28a968ab4a48d8889212627ca26286286948bb2363c425a948f912d29c4d4a312a46c9892144c5ba2a1311f24d53728a3c44d8a089747c5b89a94125a2b628d3d23e2dca58e345cbf) part7

set_option maxHeartbeats 8000000 in
private theorem part9 : ClosedState 97 238 (0x8000002000000000000000000000000, 0x100000800000000000000000000000000000) :=
  br 134 (k 6 15 0x2164cc8d89095a1a246d1122e182558f11372723c4e707891b1524c496a224dcb50f3096a224dcb51112ac73a521e24a50f0931ea13a49d112fc22485a0a24e20a888415114a45588897e39cd9) part8

set_option maxHeartbeats 8000000 in
private theorem part10 : ClosedState 97 238 (0x80002000000000000000000000000, 0x100028800014000000000000000000000000) :=
  br 116 (k 6 13 0xa8a562625447f16e28c5485493115a5451b176152494f90a888d4ac518f917647d0d1372624949090d22a848a292b212828cb) (k 8 21 0x26e274af92b11b4d45b9412924e4988b31f21432aa958959524c49a8a31352622a52f20a65825c459434e413295931444ff20225e2c49f939152202908f90a126e16e9c8f946c2724b501374c704c9054845ca1a1720a127290a2a24286894894a1a12a95a22252454ff2027e89b8a112f2864dc989524b44d8df24a22c3f5210fd15a46c988a914613746c25c992823f52147c2923f4ad0a347c3f5214341429790d15228c292284a546d1502822852329a8fa722a4a494526a4b49091516e37d0105693147d0534c4aca195511e25c9a82a52b37c9c92d2624948e89fa522ec28c7e8b714e4750112f13526680a12159202569211fa5243f4ac9494a454a2a12326a658fd1464750d3c41be484b112116e26d151fe26a9c89a850d392623f4bd2566084ed312a446c46d352622864c4a91212362a49c93147c1fa8fa1a84846c989524accb1f23c4cd)

set_option maxHeartbeats 8000000 in
private theorem part11 : ClosedState 97 238 (0x80002000000000000000000000000, 0x100028800004000000000000000000000000) :=
  br 100 (k 7 16 0x9285b8ff28c2352d26e24a4987492526e24aa492d4ac3fca4936256548a38ff22a4e4a18a946c2724eca94d446ca089c93b2a44ec9792b1528aa1e1528888788f2824b423cad26e2e49291534c2a484911404514889250b7454549231ba2fce3) part10

set_option maxHeartbeats 8000000 in
private theorem part12 : ClosedState 97 238 (0x80002000000000000000000000000, 0x100028800000000000000000000000000000) :=
  br 98 (k 6 18 0xf10b13f45089595247c9b88f90d2649891d0a943c3f42567ea525c847cfd4846b8949310fd11a4352b15a43c6ba22256444445290ad2a22aa949521522851d26a2348f90526e2ec5ca023247c8e9) part11

set_option maxHeartbeats 8000000 in
private theorem part13 : ClosedState 97 238 (0x80002000000000000000000000000, 0x100008800000000000000000000000000000) :=
  br 125 (k 5 12 0x958a6a5a4e49891120a09913a8d9761454851f18a44c868b3) part12

set_option maxHeartbeats 8000000 in
private theorem part14 : ClosedState 97 238 (0x2000002000000000000000000000000, 0x104018880008000000000000000000000000) :=
  br 93 (k 6 17 0x1562a4a090906995e40c2869695a47c2bca927a25a4f45691f152558818ad27a9ba0e26e2a42a4ad3c441d0b1451362b48490b38464829456a0e3ec8996a1e22845a89b92d4247090b2265b8ff) (k 8 25 0x12527a1e28888b92724a58888ab62225582228b9293fc93a5a2544d8971462524dd3b1171464b49d94e1e25489a9571121174c43f8f1444438971525049d92725616a9484dcb508b2722245aa2e92a062b44a4988a71b24dd1b1c220627c7d8a7135131294588f115e8b89b8a7135142224958b540c78a4a8489893727a1314f458a1240c7d88193915212940ca122e92a1626229c5484cc9795e849371ba4f47d92713b04aa5a4f4978fb45d2911726e22e849b22523ed0b41c4cc589171173ec5984f9e214245d0b1961662c4629ba21242d0747413649d0314e13940d371274ac4eca78910fe26e2853513550440d291294acd110b4bca189389b16229c688b31fe92849c94a6e4f4a18a1137252958a71fe888a092f16a24e81943256495092622168e9074141c446c8d11b29c40c9b13726a858859622b4a18a1081a7a4dca292b2d48393123a4451f10527624e578e10ad29d13)

set_option maxHeartbeats 8000000 in
private theorem part15 : ClosedState 97 238 (0x2000002000000000000000000000000, 0x104008880008000000000000000000000000) :=
  br 124 (k 4 9 0x11f22642c5b91120e3145f905) part14

set_option maxHeartbeats 8000000 in
private theorem part16 : ClosedState 97 238 (0x2000002000000000000000000000000, 0x100008880008000000000000000000000000) :=
  br 134 (k 6 14 0x12d47c47c859f24ac9a89a92b1f24b850a6e26e25c96907484418569330a52568d852a42594968969aa8482846aa125f8529451521428e91b26a48429d2d2227885149ba3e828dd) part15

set_option maxHeartbeats 8000000 in
private theorem part17 : ClosedState 97 238 (0x2000002000000000000000000000000, 0x100008880000000000000000000000000000) :=
  br 99 (k 7 16 0x12f25a25a4c54316e29646c4b52b49c2b48d93129c90826696a5646c4ad2f12b49c4789e91b2623c4a74247d89493b25e3249888996a2a4698fb13b1e2968648a9485070a1a0e2a45882a4d534c4d51b12e4842a49a9e26783852d28644cf912f21214e8d91326241c588f941434c46c95a0a41cd9) part16

set_option maxHeartbeats 8000000 in
private theorem part18 : ClosedState 97 238 (0x8002000000000000000000000000, 0x10010a8a0800000000000000000000000000) :=
  br 101 (k 7 12 0x45c9485c8d919a3fc2a4878b91fe8b9294ac4f425cb908b25a2a517054a2e589031173fc93a261424ac5492912b2fc878544488a317e9f9292565c8a392925662a3e23e4b4a089196a0a949cf12063750d1692aa3fc8f8cd10f1ba4a45c90d49d31) (k 8 18 0x2428386290d2cc8a89526243c4548b9ba11741c9890f21a8489890d0a916a4f46e9091664c5072e4172435292625048b891917375030f125243c4a4989729d8879091721e243c849ba5688b88a9722a48792110f36484a4a0d943c37448c6e8f14a4c52125889585ca12162948d92422524c4699232428386c92924234d0d16a21a87a3e2824e44e52d13f2724f52524e2729590924212d48484a0e28249c9c9092b44bc4f9271aa27625c9390745c4bc8ba1227650c4f4d524e20e62a425c84b45c96245cdd09d13d24e908d51fe8a84946e90745cd93243649289484393936454a6215a4b4959254244aca38ad27236451d312e440c5ca0e2722a49583e9392669289c95a3545ca263c4bf)

set_option maxHeartbeats 8000000 in
private theorem part19 : ClosedState 97 238 (0x8002000000000000000000000000, 0x10010a8a0000000000000000000000000000) :=
  br 107 (k 6 15 0x4ca3e2dc4c492898a3e8488b9274444944e4928ff45c8390922247493893a2a6488985243fa5227e4f8a314b5443b8a4a821cc898bf13d17e62a4a47d03) part18

set_option maxHeartbeats 8000000 in
private theorem part20 : ClosedState 97 238 (0x8002000000000000000000000000, 0x10010a880000000000000000000000000000) :=
  br 113 (k 6 13 0x8f8b52e449d4924a4c4494f113d14b1424c499a3e3c51112527a4fc93891a3e8a88fa1a23e49c2d5211512524c44c49ea4291a0e24624e869113fc10a41c9f93b4c49091523a49505) part19

set_option maxHeartbeats 8000000 in
private theorem part21 : ClosedState 97 238 (0x8002000000000000000000000000, 0x10000a880000000000000000000000000000) :=
  br 128 (k 6 15 0x1112828990f0971a622e2a51304b9424250f0c94452b14f1524f44ad114b442487a4a0d345d2108ba0644d1d11d35456850887a0e4445046a97e4b4b318e23a454f1) part20

set_option maxHeartbeats 8000000 in
private theorem part22 : ClosedState 97 238 (0x2000000000000000000000000, 0x92008a8b8880000024000000000000000000) :=
  br 101 (k 6 14 0x94a7e5144692715a2650f10f10f49cd9094a4a55481894a7e2069692713f24a5549392d2b42845692743c55487a6a838968a721e2b4b11432e4f1) (k 8 22 0x4b4ad8c526e2a4a4a428390f1074f4484524a721e26454a4a2728e89290f11724243c5fa0e8486891d20e5c89093921e3448e89b8a941c84a0620e424b512d2161a28792517221e1e22e5074245a92120660868962131206878c510f3443f92d0a4a4e4d468a7a52cad84e88d25a57c8589a8d143cad8b530427493a8627e224a793710f40c40c5249d90312e9ea0e928b117e5989088392542c9f8839a628c588b52361e25c8cd20663827a4c46893f45442c54915485072961a24550f13122a484b51072e43c48a9210f1345090969212622a50721e20e8498a22a6087896220e5f9352525689083c51b4945487f10e1e24b8b305292d2564689696e2a50f12112d43c92a1634c42c9797211e42c879b21e24ac858ad4d42bca493523636466a2a26a24a858b9212364bf18a41d01)

set_option maxHeartbeats 8000000 in
private theorem part23 : ClosedState 97 238 (0x2000000000000000000000000, 0x92008a8b8880000004000000000000000000) :=
  br 77 (k 0 0 0x0) part22

set_option maxHeartbeats 8000000 in
private theorem part24 : ClosedState 97 238 (0x2000000000000000000000000, 0x92008a8b8880000000000000000000000000) :=
  br 74 (k 0 0 0x0) part23

set_option maxHeartbeats 8000000 in
private theorem part25 : ClosedState 97 238 (0x2000000000000000000000000, 0x92008a8a8880000000000000000000000000) :=
  br 112 (k 7 19 0x525252729692925627425a929392b48e894853a4a2b44a51723a8389a8b323a27e4c4928ad1724750722e888950b115a2e4889821252c45a8929aa6985693120e20e88883a4a45c60883a1287887887a3a4a45c8d320e68825a4d44da4a24a26c9a95a4e44c87893a4f45c98a2d42d50921e21e45c5c9a25d8838948a324624683a2209518a41d1143c305210d5424d908795a25451d2b13e2222b52526a4a44950923a2e48b89190f36501) part24

set_option maxHeartbeats 8000000 in
private theorem part26 : ClosedState 97 238 (0x2000000000000000000000000, 0x92008a8a8800000000000000000000000000) :=
  br 103 (k 7 21 0x3c429c418a94b41425392d22a8d88a92d4849583c490a365c846c4f92d26a78a222221374e49591142c469492465f89593714e42c4f93f15250c5f91131428c4e44e44ca562a48ea2248c6296a18a2fd090a118a424cd07897e29c4ac9190b26223a5aa223048a8d321e8189b252117206475110cb2462c487982708888589822fca1860a1e4a850887a5a1428e92910f4845c8cb0b930425a9aa125689d8d91a64c49191710f304d5) part25

set_option maxHeartbeats 8000000 in
private theorem part27 : ClosedState 97 238 (0x2000000000000000000000000, 0x12008a8a8800000000000000000000000000) :=
  br 143 (k 6 12 0x4f49a8ad12f3448b89e895142344568569aa8482d469a0e1a6568b947434c878d9404fb049883a7e344808878ad46c8b9f6658cf) part26

set_option maxHeartbeats 8000000 in
private theorem part28 : ClosedState 97 238 (0x2000000000000000000000000, 0x10008a8a8800000000000000000000000000) :=
  br 137 (k 4 10 0xa71663448b8d92021b24050f17e70907) part27

set_option maxHeartbeats 8000000 in
private theorem part29 : ClosedState 97 238 (0x2000000000000000000000000, 0x10008a8a8000000000000000000000000000) :=
  br 107 (k 6 17 0x9a89b2868b9231174445693123a494838569251726083645c982444628d515a4c50d08da1a23643462a069089292115a8488490734438501) part28

set_option maxHeartbeats 8000000 in
private theorem part30 : ClosedState 97 238 (0x2000000000000000000000000, 0x10000a8a8000000000000000000000000000) :=
  br 127 (k 8 27 0x25a4a4a189495129a4bcac92d4949893716a2528e88885393723a949252c424a4c4959e24451709a88923a4bc939e226e2fc88a521e225cb143c4a84b92722245c4a91d41c20e8e92b21e494889a213145c8e97205aa567890b24a41cc115111a26c50c50cb31454ad1b1292364ad0b09591a42d0f22245c83a0210746c8782bc5ca0e629251251254750b34c29c4bcd11720af4bc9190b4248d8848c11a292878a5228c8785790f236808979091a230480a0e63849d1d1311314744c52722e888c12124550323e3248290d) part29

set_option maxHeartbeats 8000000 in
private theorem part31 : ClosedState 97 238 (0x2000000000000000000000000, 0x10000a888000000000000000000000000000) :=
  br 113 (k 7 17 0x46c7d923123236529214545147892d172454495212d448446c50525246141494548b92d51508da2a4f498a6e8988d8b91f642cbd12d0c945490a020b512d3c47da36678809132fc2dcd705b9d66285e8f132c344928929762924848fa462162748f9422ac5a852490a368990d1231924850127a24a434fb20a838dd) part30

set_option maxHeartbeats 8000000 in
private theorem part32 : ClosedState 97 238 (0x2000000000000000000000000, 0x10000a880000000000000000000000000000) :=
  br 111 part21 part31

set_option maxHeartbeats 8000000 in
private theorem part33 : ClosedState 97 238 (0x2000000000000000000000000, 0x100008880000000000000000000000000000) :=
  br 121 part17 part32

set_option maxHeartbeats 8000000 in
private theorem part34 : ClosedState 97 238 (0x2000000000000000000000000, 0x100008800000000000000000000000000000) :=
  br 115 part13 part33

set_option maxHeartbeats 8000000 in
private theorem part35 : ClosedState 97 238 (0x2000000000000000000000000, 0x100000800000000000000000000000000000) :=
  br 123 part9 part34

set_option maxHeartbeats 8000000 in
private theorem part36 : ClosedState 97 238 (0x2000000000000000000000000, 0x100000000000000000000000000000000000) :=
  br 119 part4 part35

private theorem closed_97 : ClosedState 97 238 (0x2000000000000000000000000, 0x100000000000000000000000000000000000) := part36
end Case97

private lemma single_fact {f : ℕ → Bool} {v : Bool} {q : ℕ} (hq : f q = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 q) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 q) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - q = 0 := by
    cases hd : x - q with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = q by omega]
  exact hq

private lemma solve_one (P0 : Nat) (hP : P0 < 119)
    (hcl : ClosedState P0 238 (Nat.shiftLeft 1 P0, Nat.shiftLeft 1 (237 - P0)))
    (r : ℕ → Prop) (hrp : ¬ r (P0 + 1))
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      ∃ i < 3, ¬ r (min (a + i * d) (239 - (a + i * d))))
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 →
      (∃ i < 16, r (min (a + i * d) (239 - (a + i * d)))) ∨
        ((∃ i < 16, a + i * d = P0 + 1) ∧ (∃ i < 16, a + i * d = 239 - (P0 + 1))))
    (hx : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      (∃ i < 3, a + i * d = P0 + 1) →
      ∃ i < 3, a + i * d ≠ P0 + 1 ∧ ¬ r (min (a + i * d) (239 - (a + i * d)))) : False := by
  classical
  let c : ℕ → Bool := fun x =>
    if x = P0 then true
    else decide (r (min (x + 1) (238 - x)))
  have hcP : c P0 = true := by simp [c]
  have hcM : c (237 - P0) = false := by
    have hne : 237 - P0 ≠ P0 := by omega
    have hmin : min (237 - P0 + 1) (238 - (237 - P0)) = P0 + 1 := by omega
    simp [c, hne, hmin, hrp]
  have hsym : Sym P0 238 c := by
    refine ⟨rfl, fun x hxlt hne1 hne2 => ?_⟩
    have h2 : 237 - x ≠ P0 := by omega
    have hmin : min (x + 1) (238 - x) = min (237 - x + 1) (238 - (237 - x)) := by omega
    simp [c, hne1, h2, hmin]
  have hn : ¬ Goal P0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        by_cases hhit : ∃ i < 3, (a + 1) + i * d = P0 + 1
        · obtain ⟨i, hi, hne, hnr⟩ := hx (a + 1) d (by omega) hd (by omega) hhit
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ P0 := by omega
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
        · obtain ⟨i, hi, hnr⟩ := h3 (a + 1) d (by omega) hd (by omega)
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ P0 := by
            intro heq; exact hhit ⟨i, hi, by omega⟩
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        rcases h16 (a + 1) d (by omega) hd (by omega) with ⟨i, hi, hri⟩ | ⟨⟨i, hi, hip⟩, _⟩
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          by_cases hP' : a + i * d = P0
          · simp [c, hP'] at hci
          · have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
            simp only [c, hP', if_false, hmin, decide_eq_false_iff_not] at hci
            exact hci hri
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          have hP' : a + i * d = P0 := by omega
          simp [c, hP'] at hci
    · exact hns hsym
  exact hcl c hn (single_fact hcP) (single_fact hcM)

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 91 ∨ p = 92 ∨ p = 93 ∨ p = 94 ∨ p = 95 ∨ p = 96 ∨ p = 97 ∨ p = 98 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_one 90 (by decide) (by simpa [Nat.shiftLeft_eq] using Case90.closed_90) r hrp h3 h16 hx
  · exact solve_one 91 (by decide) (by simpa [Nat.shiftLeft_eq] using Case91.closed_91) r hrp h3 h16 hx
  · exact solve_one 92 (by decide) (by simpa [Nat.shiftLeft_eq] using Case92.closed_92) r hrp h3 h16 hx
  · exact solve_one 93 (by decide) (by simpa [Nat.shiftLeft_eq] using Case93.closed_93) r hrp h3 h16 hx
  · exact solve_one 94 (by decide) (by simpa [Nat.shiftLeft_eq] using Case94.closed_94) r hrp h3 h16 hx
  · exact solve_one 95 (by decide) (by simpa [Nat.shiftLeft_eq] using Case95.closed_95) r hrp h3 h16 hx
  · exact solve_one 96 (by decide) (by simpa [Nat.shiftLeft_eq] using Case96.closed_96) r hrp h3 h16 hx
  · exact solve_one 97 (by decide) (by simpa [Nat.shiftLeft_eq] using Case97.closed_97) r hrp h3 h16 hx

end Mirror238

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 :=
  Mirror238.result
